/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Clause Elimination & Biased Measure Core (`Cook '20`)

This module formalizes the foundational Boolean-promise, normalized DNF, product-measure,
and greedy small-clause elimination core of Joshua Cook, *Size Bounds on Low Depth Circuits
for Promise Majority*, **FSTTCS 2020**, LIPIcs Vol. 182, pp. 19:1–19:14
(`https://doi.org/10.4230/LIPIcs.FSTTCS.2020.19`), covering Section 2.4 and Section 3.1
(`Lemma 13`) together with machine-checked repairs of four published defects
(`[Cook20-E1]`–`[Cook20-E4]`):

1. **Promise Majority & De Morgan Duality (`Section 1`):**
   - Defines Boolean vectors `BoolVec n := Fin n → Bool`, Hamming weight `hamWeight`, promises
     `MajZero n eps` and `MajOne n eps`, and `ComputesPromiseMaj n eps f`.
   - Proves exact De Morgan duality (`computesPromiseMaj_dual`) showing `Σ₃` and `Π₃` promise-
     majority lower bounds are equivalent.
2. **Normalized Clauses, DNFs, Restrictions, & `[Cook20-E1]` Repair (`Section 2`):**
   - Represents normalized clauses as `Clause n := Fin n → Option Bool` (automatically eliminating
     contradictory `{x_i, ¬x_i}` and duplicate literals) and normalized DNFs as `Finset (Clause n)`.
   - Defines raw DNFs (`RawDNF n`) and normalization `normalizeRawDNF`, proving semantic
     equivalence and modeling restrictions as `Restriction n := Fin n → Option Bool` (`restrictDNF`).
3. **Biased Product Measure `D_ε` & Elementary Chebyshev `Bin(n, q)` Tail (`Section 3`, `[Cook20-E3]`):**
   - Defines `dEpsExpect` and `dEpsProb` over `BoolVec n`, splitting identities, and an
     elementary variance/Chebyshev tail (`dEps_chebyshev_upper`, `dEps_maj0_chebyshev_half`).
4. **Published Defect Counterexamples & Repaired `Lemma 13` (`Section 4`):**
   - Exhibits finite `[Cook20-E1]`–`[Cook20-E4]` witnesses (`e1_contradictory_raw_clause_witness`,
     `e1_duplicate_clause_witness`, `e2_published_log_eps_negative`,
     `e3_nonmonotone_zero_only_witness`, `e3_nonmonotone_4var_witness`,
     `e4_neg_clause_zero_fix_witness`) and defines the repaired positive width `cor14Width`.
   - Proves `greedy_elim_all_small_by_vars`, deriving `lemma13_greedy_elim` and its monotone
     zero-only refinement `lemma13_monotone_zero_only`. Companion covering (`Corollary 14`,
     `Lemma 15`, `Corollary 16/17`, `Lemma 18`) and adaptive martingale bounds (`Lemma 19`)
     live in `PNP.C20AdaptiveElimAndWitnessProjCore`.
-/

set_option autoImplicit false

namespace PNP.C20SmallClauseAndGreedyElimCore

open scoped BigOperators
open Finset

/-! ## Section 1: Promise Majority, Hamming Weight, & De Morgan Duality -/

section PromiseMajority

/-- Boolean input vector on `n` coordinates. -/
abbrev BoolVec (n : ℕ) : Type := Fin n → Bool

/-- Hamming weight (number of `true` coordinates) of `x : BoolVec n`. -/
def hamWeight {n : ℕ} (x : BoolVec n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = true).card

/-- Hamming weight equals the indicator sum `∑ i, if x i then 1 else 0`. -/
theorem hamWeight_eq_sum {n : ℕ} (x : BoolVec n) :
    hamWeight x = ∑ i : Fin n, if x i = true then 1 else 0 := by
  unfold hamWeight
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Hamming weight is at most `n`. -/
theorem hamWeight_le {n : ℕ} (x : BoolVec n) : hamWeight x ≤ n := by
  simpa [hamWeight] using Finset.card_filter_le Finset.univ (fun i : Fin n => x i = true)

/-- Complementing every coordinate sends Hamming weight `W(x)` to `n - W(x)`. -/
theorem hamWeight_not {n : ℕ} (x : BoolVec n) :
    hamWeight (fun i => !(x i)) = n - hamWeight x := by
  have hsum : hamWeight x + hamWeight (fun i => !(x i)) = n := by
    rw [hamWeight_eq_sum, hamWeight_eq_sum, ← Finset.sum_add_distrib]
    trans ∑ _i : Fin n, (1 : ℕ)
    · refine Finset.sum_congr rfl fun i _ => ?_
      cases x i <;> rfl
    · simp
  omega

/-- The `0`-promise set `Maj_ε^0 = {x ∈ {0,1}^n | W(x) ≤ ε n}`. -/
def MajZero (n : ℕ) (eps : ℝ) (x : BoolVec n) : Prop :=
  (hamWeight x : ℝ) ≤ eps * (n : ℝ)

/-- The `1`-promise set `Maj_ε^1 = {x ∈ {0,1}^n | (1 - ε) n ≤ W(x)}`. -/
def MajOne (n : ℕ) (eps : ℝ) (x : BoolVec n) : Prop :=
  (1 - eps) * (n : ℝ) ≤ (hamWeight x : ℝ)

/-- Predicate asserting that `f : BoolVec n → Bool` solves `ε`-promise majority. -/
def ComputesPromiseMaj (n : ℕ) (eps : ℝ) (f : BoolVec n → Bool) : Prop :=
  (∀ x : BoolVec n, MajZero n eps x → f x = false) ∧
  (∀ x : BoolVec n, MajOne n eps x → f x = true)

/-- Monotonicity of `ComputesPromiseMaj` with respect to smaller promise threshold `ε' ≤ ε`. -/
theorem computesPromiseMaj_mono {n : ℕ} {eps eps' : ℝ} {f : BoolVec n → Bool}
    (hle : eps' ≤ eps) (hf : ComputesPromiseMaj n eps f) :
    ComputesPromiseMaj n eps' f := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨fun x hx => hf.1 x ?_, fun x hx => hf.2 x ?_⟩
  · exact hx.trans (mul_le_mul_of_nonneg_right hle hn)
  · have h1 : (1 - eps) * (n : ℝ) ≤ (1 - eps') * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hn
    exact h1.trans hx

/-- Complementing inputs flips `MajZero` to `MajOne` and vice versa. -/
theorem majZero_not_iff_majOne {n : ℕ} (eps : ℝ) (x : BoolVec n) :
    MajZero n eps (fun i => !(x i)) ↔ MajOne n eps x := by
  unfold MajZero MajOne
  rw [hamWeight_not]
  have hle : (hamWeight x : ℝ) ≤ n := by exact_mod_cast hamWeight_le x
  have hcast : ((n - hamWeight x : ℕ) : ℝ) = (n : ℝ) - (hamWeight x : ℝ) := by
    exact_mod_cast Nat.cast_sub (hamWeight_le x)
  rw [hcast]
  constructor <;> intro h <;> linarith

/-- Complementing inputs flips `MajOne` to `MajZero`. -/
theorem majOne_not_iff_majZero {n : ℕ} (eps : ℝ) (x : BoolVec n) :
    MajOne n eps (fun i => !(x i)) ↔ MajZero n eps x := by
  have h := majZero_not_iff_majOne eps (fun i => !(x i))
  simp only [Bool.not_not] at h
  exact h.symm

/-- De Morgan duality for promise majority: `f` solves `ε`-promise majority iff `x ↦ !(f (!x))`
solves `ε`-promise majority. -/
theorem computesPromiseMaj_dual {n : ℕ} {eps : ℝ} {f : BoolVec n → Bool}
    (hf : ComputesPromiseMaj n eps f) :
    ComputesPromiseMaj n eps (fun x => !(f (fun i => !(x i)))) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hx1 : MajOne n eps (fun i => !(x i)) := (majOne_not_iff_majZero eps x).mpr hx
    simp [hf.2 _ hx1]
  · have hx0 : MajZero n eps (fun i => !(x i)) := (majZero_not_iff_majOne eps x).mpr hx
    simp [hf.1 _ hx0]

/-- Integer zero-count characterization of `MajOne`: `W(x) ≥ (1 - ε) n` iff the number of zeros
`n - W(x)` is at most `ε n`. -/
theorem majOne_iff_zeros_le {n : ℕ} {eps : ℝ} (x : BoolVec n) :
    MajOne n eps x ↔ ((n - hamWeight x : ℕ) : ℝ) ≤ eps * (n : ℝ) := by
  have h := (majZero_not_iff_majOne eps x).symm
  unfold MajZero at h
  rw [hamWeight_not] at h
  exact h

end PromiseMajority

/-! ## Section 2: Normalized Clauses, DNFs, Restrictions, & `[Cook20-E1]` Repair -/

section ClausesAndDNFs

/-- A normalized conjunction clause over `n` Boolean variables: `some true` denotes `x_i`,
`some false` denotes `¬x_i`, and `none` denotes an absent variable. Contradictory literals
`{x_i, ¬x_i}` and duplicate literals are ruled out by representation (`[Cook20-E1]`). -/
abbrev Clause (n : ℕ) : Type := Fin n → Option Bool

/-- The empty (constantly `true`) clause. -/
def Clause.top {n : ℕ} : Clause n := fun _ => none

/-- Evaluate a normalized clause `C` on `x : BoolVec n`. -/
def Clause.eval {n : ℕ} (C : Clause n) (x : BoolVec n) : Bool :=
  decide (∀ i : Fin n, ∀ b : Bool, C i = some b → x i = b)

/-- `Clause.eval C x = true` iff every literal present in `C` matches `x`. -/
theorem Clause.eval_eq_true_iff {n : ℕ} (C : Clause n) (x : BoolVec n) :
    C.eval x = true ↔ ∀ i : Fin n, ∀ b : Bool, C i = some b → x i = b := by
  simp [Clause.eval]

/-- `Clause.eval C x = false` iff some literal in `C` is falsified by `x`. -/
theorem Clause.eval_eq_false_iff {n : ℕ} (C : Clause n) (x : BoolVec n) :
    C.eval x = false ↔ ∃ i : Fin n, ∃ b : Bool, C i = some b ∧ x i ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
  push Not
  rfl

/-- The empty clause `Clause.top` always evaluates to `true`. -/
@[simp] theorem Clause.eval_top {n : ℕ} (x : BoolVec n) : (Clause.top : Clause n).eval x = true := by
  rw [Clause.eval_eq_true_iff]
  intro i b hb
  cases hb

/-- Set of active variable indices appearing in `C`. -/
def Clause.vars {n : ℕ} (C : Clause n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (C i).isSome

/-- Width (number of literals) of a normalized clause `C`. -/
def Clause.width {n : ℕ} (C : Clause n) : ℕ :=
  C.vars.card

/-- A clause has width `0` iff it is `Clause.top`. -/
theorem Clause.width_eq_zero_iff {n : ℕ} (C : Clause n) : C.width = 0 ↔ C = Clause.top := by
  unfold Clause.width Clause.vars
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    have hi := h (Finset.mem_univ i)
    cases hCi : C i <;> simp [hCi] at hi ⊢
    rfl
  · intro h i _
    subst h
    simp [Clause.top]

/-- Positive (monotone) clause predicate: no negative literals (`¬x_i`) appear. -/
def Clause.IsMonotone {n : ℕ} (C : Clause n) : Prop :=
  ∀ i : Fin n, C i ≠ some false

/-- A normalized DNF over `n` variables, represented as a `Finset (Clause n)` so duplicate
clauses are eliminated upfront (`[Cook20-E1]`). -/
abbrev NormDNF (n : ℕ) : Type := Finset (Clause n)

/-- Evaluate a normalized DNF `F` on `x : BoolVec n` (disjunction of clause evaluations). -/
def evalDNF {n : ℕ} (F : NormDNF n) (x : BoolVec n) : Bool :=
  decide (∃ C ∈ F, C.eval x = true)

/-- `evalDNF F x = true` iff some clause in `F` evaluates to `true`. -/
theorem evalDNF_eq_true_iff {n : ℕ} (F : NormDNF n) (x : BoolVec n) :
    evalDNF F x = true ↔ ∃ C ∈ F, C.eval x = true := by
  simp [evalDNF]

/-- `evalDNF F x = false` iff every clause in `F` evaluates to `false`. -/
theorem evalDNF_eq_false_iff {n : ℕ} (F : NormDNF n) (x : BoolVec n) :
    evalDNF F x = false ↔ ∀ C ∈ F, C.eval x = false := by
  rw [Bool.eq_false_iff, ne_eq, evalDNF_eq_true_iff]
  push Not
  simp only [Bool.not_eq_true]

/-- Empty normalized DNF evaluates to `false`. -/
@[simp] theorem evalDNF_empty {n : ℕ} (x : BoolVec n) : evalDNF (∅ : NormDNF n) x = false := by
  simp [evalDNF]

/-- Monotonicity of `evalDNF` under sub-DNF inclusion `F ⊆ G`. -/
theorem evalDNF_mono_subset {n : ℕ} {F G : NormDNF n} (hFG : F ⊆ G) (x : BoolVec n)
    (hFx : evalDNF F x = true) : evalDNF G x = true := by
  rw [evalDNF_eq_true_iff] at hFx ⊢
  rcases hFx with ⟨C, hCF, hCx⟩
  exact ⟨C, hFG hCF, hCx⟩

/-- Contrapositive of `evalDNF_mono_subset`: `G x = false` implies `F x = false`. -/
theorem evalDNF_false_of_subset {n : ℕ} {F G : NormDNF n} (hFG : F ⊆ G) (x : BoolVec n)
    (hGx : evalDNF G x = false) : evalDNF F x = false := by
  by_contra hF
  have hFt : evalDNF F x = true := Bool.eq_true_of_not_eq_false hF
  have hGt := evalDNF_mono_subset hFG x hFt
  simp [hGt] at hGx

/-- A normalized DNF is monotone iff all its clauses are monotone. -/
def IsMonotoneDNF {n : ℕ} (F : NormDNF n) : Prop :=
  ∀ C ∈ F, C.IsMonotone

/-- Semantic monotonicity of `IsMonotoneDNF`. -/
theorem evalDNF_monotone {n : ℕ} {F : NormDNF n} (hF : IsMonotoneDNF F) {x y : BoolVec n}
    (hxy : ∀ i : Fin n, x i = true → y i = true) :
    evalDNF F x = true → evalDNF F y = true := by
  rw [evalDNF_eq_true_iff, evalDNF_eq_true_iff]
  rintro ⟨C, hCF, hCx⟩
  refine ⟨C, hCF, (Clause.eval_eq_true_iff C y).mpr fun i b hb => ?_⟩
  have hxb := (Clause.eval_eq_true_iff C x).mp hCx i b hb
  cases b with
  | false => exact absurd hb (hF C hCF i)
  | true => exact hxy i hxb

/-- A DNF `F` has width at most `w` iff every clause in `F` has width `≤ w`. -/
def HasWidthLe {n : ℕ} (F : NormDNF n) (w : ℕ) : Prop :=
  ∀ C ∈ F, C.width ≤ w

/-- Raw (unnormalized) conjunction clause as a list of signed literals `(i, b)`. -/
abbrev RawClause (n : ℕ) : Type := List (Fin n × Bool)

/-- Raw (unnormalized) DNF as a list of raw clauses. -/
abbrev RawDNF (n : ℕ) : Type := List (RawClause n)

/-- Evaluate a raw clause on `x : BoolVec n`. -/
def RawClause.eval {n : ℕ} (C : RawClause n) (x : BoolVec n) : Bool :=
  C.all fun lb => x lb.1 == lb.2

/-- Evaluate a raw DNF on `x : BoolVec n`. -/
def evalRawDNF {n : ℕ} (R : RawDNF n) (x : BoolVec n) : Bool :=
  R.any fun C => RawClause.eval C x

/-- Normalize a raw clause by dropping duplicate literals and rejecting contradictory pairs
`{x_i, ¬x_i}` (`none`). -/
def normalizeRawClause {n : ℕ} : RawClause n → Option (Clause n)
  | [] => some Clause.top
  | (i, b) :: rest =>
      match normalizeRawClause rest with
      | none => none
      | some C =>
          match C i with
          | none => some (fun j => if j = i then some b else C j)
          | some b' => if b == b' then some C else none

/-- Normalize a raw DNF by dropping contradictory clauses and deduplicating clauses into a
`Finset (Clause n)` (`[Cook20-E1]`). -/
def normalizeRawDNF {n : ℕ} (R : RawDNF n) : NormDNF n :=
  (R.filterMap normalizeRawClause).toFinset

/-- Normalization of a raw clause preserves exact Boolean evaluation. -/
theorem normalizeRawClause_spec {n : ℕ} (C : RawClause n) (x : BoolVec n) :
    (match normalizeRawClause C with
     | none => false
     | some C' => C'.eval x) = RawClause.eval C x := by
  induction C with
  | nil => simp [normalizeRawClause, RawClause.eval]
  | cons lb rest ih =>
      rcases lb with ⟨i, b⟩
      simp only [normalizeRawClause, RawClause.eval, List.all_cons]
      cases hrec : normalizeRawClause rest with
      | none =>
          rw [hrec] at ih
          simp only [RawClause.eval] at ih
          rw [← ih, Bool.and_false]
      | some C' =>
          rw [hrec] at ih
          simp only [RawClause.eval] at ih
          cases hCi : C' i with
          | none =>
              simp only [hCi]
              by_cases hxb : x i = b
              · have hxbeq : (x i == b) = true := beq_iff_eq.mpr hxb
                rw [hxbeq, Bool.true_and, ← ih]
                apply Bool.eq_iff_iff.mpr
                rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
                constructor
                · intro h j b' hj
                  by_cases hji : j = i
                  · subst hji; simp [hCi] at hj
                  · exact h j b' (by simpa [hji] using hj)
                · intro h j b' hj
                  by_cases hji : j = i
                  · subst hji; simp only [↓reduceIte, Option.some.injEq] at hj; rw [← hj, hxb]
                  · simp only [hji, ↓reduceIte] at hj; exact h j b' hj
              · have hfl : (x i == b) = false :=
                  Bool.eq_false_iff.mpr (by simpa [beq_iff_eq] using hxb)
                rw [hfl, Bool.false_and, Clause.eval_eq_false_iff]
                exact ⟨i, b, by simp, hxb⟩
          | some b' =>
              simp only [hCi]
              by_cases hbb' : b = b'
              · subst hbb'
                simp only [beq_self_eq_true, ↓reduceIte, ← ih]
                by_cases hCev : C'.eval x = true
                · have hx : x i = b := (Clause.eval_eq_true_iff C' x).mp hCev i b hCi
                  simp [hCev, hx]
                · have hCf : C'.eval x = false := Bool.eq_false_of_not_eq_true hCev
                  simp [hCf]
              · have hne : (b == b') = false :=
                  Bool.eq_false_iff.mpr (by simpa [beq_iff_eq] using hbb')
                simp only [hne, Bool.false_eq_true, ↓reduceIte, ← ih]
                symm
                rw [Bool.and_eq_false_iff]
                by_cases hCev : C'.eval x = true
                · have hx : x i = b' := (Clause.eval_eq_true_iff C' x).mp hCev i b' hCi
                  left
                  exact Bool.eq_false_iff.mpr (by simpa [beq_iff_eq, hx] using Ne.symm hbb')
                · right
                  exact Bool.eq_false_of_not_eq_true hCev

/-- Normalization of a raw DNF preserves Boolean evaluation identically on all inputs. -/
theorem evalDNF_normalizeRawDNF {n : ℕ} (R : RawDNF n) (x : BoolVec n) :
    evalDNF (normalizeRawDNF R) x = evalRawDNF R x := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalDNF_eq_true_iff, normalizeRawDNF, List.mem_toFinset, List.mem_filterMap,
    evalRawDNF, List.any_eq_true]
  constructor
  · rintro ⟨C', ⟨C, hCR, hnorm⟩, hC'x⟩
    refine ⟨C, hCR, ?_⟩
    have hsp := normalizeRawClause_spec C x
    rw [hnorm] at hsp
    exact hsp.symm.trans hC'x
  · rintro ⟨C, hCR, hCx⟩
    have hsp := normalizeRawClause_spec C x
    cases hnorm : normalizeRawClause C with
    | none => rw [hnorm, hCx] at hsp; cases hsp
    | some C' =>
        rw [hnorm] at hsp
        exact ⟨C', ⟨C, hCR, hnorm⟩, hsp.trans hCx⟩

/-- Restriction on `n` Boolean variables (`none` = unrestricted, `some b` = fixed to `b`). -/
abbrev Restriction (n : ℕ) : Type := Fin n → Option Bool

/-- The empty restriction fixing zero variables. -/
def emptyRestr {n : ℕ} : Restriction n := fun _ => none

/-- Extend a restriction `ρ` by fixing variable `v` to `b`. -/
def setVar {n : ℕ} (ρ : Restriction n) (v : Fin n) (b : Bool) : Restriction n :=
  fun i => if i = v then some b else ρ i

/-- Compose two restrictions: `composeRestr ρ σ` applies `ρ` first and `σ` on remaining
unrestricted variables (`none`). -/
def composeRestr {n : ℕ} (ρ σ : Restriction n) : Restriction n :=
  fun i => match ρ i with | some b => some b | none => σ i

/-- A restriction is zero-only iff it never assigns `some true`. -/
def IsZeroOnlyRestr {n : ℕ} (ρ : Restriction n) : Prop :=
  ∀ i : Fin n, ρ i ≠ some true

/-- Force all fixed coordinates of `ρ` to `false` (`[Cook20-E3]` monotone clamping). -/
def clampZeroRestr {n : ℕ} (ρ : Restriction n) : Restriction n :=
  fun i => match ρ i with | none => none | some _ => some false

/-- Set of coordinates fixed by `ρ`. -/
def fixedVars {n : ℕ} (ρ : Restriction n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (ρ i).isSome

/-- Set of coordinates left free by `ρ`. -/
def freeVars {n : ℕ} (ρ : Restriction n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (ρ i).isNone

/-- Size `|ρ|` (number of fixed variables) of a restriction `ρ`. -/
def restrSize {n : ℕ} (ρ : Restriction n) : ℕ :=
  (fixedVars ρ).card

/-- `fixedVars ρ` and `freeVars ρ` partition `Fin n`. -/
theorem restrSize_add_freeVars_card {n : ℕ} (ρ : Restriction n) :
    restrSize ρ + (freeVars ρ).card = n := by
  have hdisj : Disjoint (fixedVars ρ) (freeVars ρ) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [fixedVars, freeVars, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    cases hρi : ρ i <;> simp [hρi] at h1 h2
  have hunion : fixedVars ρ ∪ freeVars ρ = Finset.univ := by
    ext i
    simp only [fixedVars, freeVars, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    cases ρ i <;> simp
  have h := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- Size of `emptyRestr` is `0`. -/
@[simp] theorem restrSize_empty {n : ℕ} : restrSize (emptyRestr : Restriction n) = 0 := by
  simp [restrSize, fixedVars, emptyRestr]

/-- Size of `setVar ρ v b` increases by `1` when `ρ v = none` and stays unchanged otherwise. -/
theorem restrSize_setVar {n : ℕ} (ρ : Restriction n) (v : Fin n) (b : Bool) :
    restrSize (setVar ρ v b) = if (ρ v).isNone then restrSize ρ + 1 else restrSize ρ := by
  unfold restrSize fixedVars setVar
  by_cases hv : (ρ v).isSome
  · have hnone : (ρ v).isNone = false := by cases h : ρ v <;> simp_all
    simp only [hnone, Bool.false_eq_true, ↓reduceIte]
    congr 1
    ext i
    by_cases hi : i = v
    · subst hi; simp [hv]
    · simp [hi]
  · have hnone : (ρ v).isNone = true := by cases h : ρ v <;> simp_all
    simp only [hnone, ↓reduceIte]
    have hnot : v ∉ Finset.univ.filter (fun i : Fin n => (ρ i).isSome) := by simp [hv]
    have heq : (Finset.univ.filter fun i : Fin n => (if i = v then some b else ρ i).isSome) =
        insert v (Finset.univ.filter fun i : Fin n => (ρ i).isSome) := by
      ext i
      by_cases hi : i = v
      · subst hi; simp
      · simp [hi]
    rw [heq, Finset.card_insert_of_notMem hnot]

/-- Size of `composeRestr ρ σ` is at most `restrSize ρ + restrSize σ`. -/
theorem restrSize_composeRestr_le {n : ℕ} (ρ σ : Restriction n) :
    restrSize (composeRestr ρ σ) ≤ restrSize ρ + restrSize σ := by
  unfold restrSize
  have hsub : fixedVars (composeRestr ρ σ) ⊆ fixedVars ρ ∪ fixedVars σ := by
    intro i hi
    have hi' : (composeRestr ρ σ i).isSome = true := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_union]
    simp only [fixedVars, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold composeRestr at hi'
    cases hρ : ρ i with
    | some _ => left; simp
    | none => right; rw [hρ] at hi'; exact hi'
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- `clampZeroRestr ρ` is zero-only and has the same size as `ρ`. -/
theorem clampZeroRestr_spec {n : ℕ} (ρ : Restriction n) :
    IsZeroOnlyRestr (clampZeroRestr ρ) ∧ restrSize (clampZeroRestr ρ) = restrSize ρ := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold clampZeroRestr
    cases ρ i <;> simp
  · unfold restrSize fixedVars clampZeroRestr
    congr 1
    ext i
    cases hρ : ρ i <;> simp [hρ]

/-- Complete a restriction `ρ` using coordinates of `y : BoolVec n` on unrestricted positions. -/
def fillRestr {n : ℕ} (ρ : Restriction n) (y : BoolVec n) : BoolVec n :=
  fun i => (ρ i).getD (y i)

/-- `fillRestr emptyRestr y = y`. -/
@[simp] theorem fillRestr_empty {n : ℕ} (y : BoolVec n) :
    fillRestr (emptyRestr : Restriction n) y = y := rfl

/-- `fillRestr (setVar ρ v b) y` agrees with `Function.update (fillRestr ρ y) v b` whenever
`ρ v = none`. -/
theorem fillRestr_setVar_of_none {n : ℕ} {ρ : Restriction n} {v : Fin n} (hv : ρ v = none)
    (b : Bool) (y : BoolVec n) :
    fillRestr (setVar ρ v b) y = Function.update (fillRestr ρ y) v b := by
  funext i
  by_cases hi : i = v
  · subst hi; simp [fillRestr, setVar]
  · simp [fillRestr, setVar, hi, Function.update]

/-- `fillRestr (setVar emptyRestr v b) y = Function.update y v b`. -/
theorem fillRestr_single {n : ℕ} (v : Fin n) (b : Bool) (y : BoolVec n) :
    fillRestr (setVar emptyRestr v b) y = Function.update y v b := by
  simpa using fillRestr_setVar_of_none (ρ := emptyRestr) rfl b y

/-- `fillRestr` commutes with restriction composition:
`fillRestr (composeRestr ρ σ) y = fillRestr ρ (fillRestr σ y)`. -/
theorem fillRestr_composeRestr {n : ℕ} (ρ σ : Restriction n) (y : BoolVec n) :
    fillRestr (composeRestr ρ σ) y = fillRestr ρ (fillRestr σ y) := by
  funext i
  unfold fillRestr composeRestr
  cases ρ i <;> rfl

/-- Under `clampZeroRestr ρ`, `fillRestr (clampZeroRestr ρ) y ≤ fillRestr ρ y` coordinatewise. -/
theorem fillRestr_clampZero_le {n : ℕ} (ρ : Restriction n) (y : BoolVec n) (i : Fin n) :
    fillRestr (clampZeroRestr ρ) y i = true → fillRestr ρ y i = true := by
  unfold fillRestr clampZeroRestr
  cases h : ρ i with
  | none => intro hy; exact hy
  | some b => intro hy; simp at hy

/-- A clause `C` is killed (`≡ 0`) by `ρ` if `ρ` sets some variable appearing in `C` to the
opposite Boolean value. -/
def Clause.killedBy {n : ℕ} (C : Clause n) (ρ : Restriction n) : Bool :=
  decide (∃ i : Fin n, ∃ b c : Bool, C i = some b ∧ ρ i = some c ∧ b ≠ c)

/-- `C.killedBy ρ = true` iff some variable has conflicting literal in `C` and value in `ρ`. -/
theorem Clause.killedBy_eq_true_iff {n : ℕ} (C : Clause n) (ρ : Restriction n) :
    C.killedBy ρ = true ↔ ∃ i : Fin n, ∃ b c : Bool, C i = some b ∧ ρ i = some c ∧ b ≠ c := by
  simp [Clause.killedBy]

/-- Restrict a surviving clause `C` by dropping variables fixed by `ρ`. -/
def Clause.restrict {n : ℕ} (ρ : Restriction n) (C : Clause n) : Clause n :=
  fun i => if (ρ i).isSome then none else C i

/-- Restriction of a clause can only shrink or preserve its width. -/
theorem Clause.width_restrict_le {n : ℕ} (ρ : Restriction n) (C : Clause n) :
    (C.restrict ρ).width ≤ C.width := by
  unfold Clause.width Clause.vars Clause.restrict
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_cases hs : (ρ i).isSome
  · simp [hs] at hi
  · simpa [hs] using hi

/-- Every surviving literal in `C.restrict ρ` lies in `freeVars ρ`. -/
theorem Clause.restrict_vars_subset_freeVars {n : ℕ} (ρ : Restriction n) (C : Clause n) :
    (C.restrict ρ).vars ⊆ freeVars ρ := by
  intro i hi
  have hi' : (C.restrict ρ i).isSome = true := (Finset.mem_filter.mp hi).2
  simp only [freeVars, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold Clause.restrict at hi'
  cases hρ : ρ i with
  | none => rfl
  | some _ => simp [hρ] at hi'

/-- Monotonicity is preserved under clause restriction. -/
theorem Clause.isMonotone_restrict {n : ℕ} (ρ : Restriction n) {C : Clause n}
    (hC : C.IsMonotone) : (C.restrict ρ).IsMonotone := by
  intro i
  unfold Clause.restrict
  split_ifs with h
  · simp
  · exact hC i

/-- Semantic identity for clause restriction: if `¬C.killedBy ρ`, then
`(C.restrict ρ).eval y = C.eval (fillRestr ρ y)`. -/
theorem Clause.eval_restrict {n : ℕ} {C : Clause n} {ρ : Restriction n}
    (hk : C.killedBy ρ = false) (y : BoolVec n) :
    (C.restrict ρ).eval y = C.eval (fillRestr ρ y) := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  constructor
  · intro h i b hb
    unfold fillRestr
    cases hρ : ρ i with
    | none =>
        have h' : (C.restrict ρ) i = some b := by simp [Clause.restrict, hρ, hb]
        exact h i b h'
    | some c =>
        by_contra hne
        have hkill : C.killedBy ρ = true :=
          (Clause.killedBy_eq_true_iff C ρ).mpr ⟨i, b, c, hb, hρ, Ne.symm hne⟩
        simp [hkill] at hk
  · intro h i b hb
    unfold Clause.restrict at hb
    by_cases hs : (ρ i).isSome
    · simp [hs] at hb
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hb
      have hnone : ρ i = none := by cases hρ : ρ i <;> simp_all
      simpa [fillRestr, hnone] using h i b hb

/-- If `C.killedBy ρ = true`, then `C.eval (fillRestr ρ y) = false` for all `y`. -/
theorem Clause.eval_fillRestr_of_killed {n : ℕ} {C : Clause n} {ρ : Restriction n}
    (hk : C.killedBy ρ = true) (y : BoolVec n) :
    C.eval (fillRestr ρ y) = false := by
  rw [Clause.eval_eq_false_iff]
  obtain ⟨i, b, c, hC, hρ, hne⟩ := (Clause.killedBy_eq_true_iff C ρ).mp hk
  exact ⟨i, b, hC, by simpa [fillRestr, hρ] using Ne.symm hne⟩

/-- Restrict a normalized DNF `F` by `ρ`, removing killed clauses and simplifying surviving
clauses (`[Cook20-E1]`-clean). -/
def restrictDNF {n : ℕ} (ρ : Restriction n) (F : NormDNF n) : NormDNF n :=
  (F.filter fun C => !C.killedBy ρ).image (Clause.restrict ρ)

/-- Exact semantic identity for DNF restriction: `evalDNF (restrictDNF ρ F) y = evalDNF F (fillRestr ρ y)`. -/
theorem evalDNF_restrictDNF {n : ℕ} (ρ : Restriction n) (F : NormDNF n) (y : BoolVec n) :
    evalDNF (restrictDNF ρ F) y = evalDNF F (fillRestr ρ y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalDNF_eq_true_iff, restrictDNF, Finset.mem_image, Finset.mem_filter,
    Bool.not_eq_true']
  constructor
  · rintro ⟨C', ⟨C, ⟨hCF, hk⟩, rfl⟩, hC'y⟩
    exact ⟨C, hCF, (Clause.eval_restrict hk y).symm.trans hC'y⟩
  · rintro ⟨C, hCF, hCy⟩
    by_cases hk : C.killedBy ρ = true
    · have hfalse := Clause.eval_fillRestr_of_killed hk y
      simp [hfalse] at hCy
    · have hkf : C.killedBy ρ = false := Bool.eq_false_of_not_eq_true hk
      exact ⟨C.restrict ρ, ⟨C, ⟨hCF, hkf⟩, rfl⟩, (Clause.eval_restrict hkf y).trans hCy⟩

/-- Restriction never increases clause count. -/
theorem restrictDNF_card_le {n : ℕ} (ρ : Restriction n) (F : NormDNF n) :
    (restrictDNF ρ F).card ≤ F.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

/-- Restriction preserves monotonicity of a DNF. -/
theorem isMonotoneDNF_restrictDNF {n : ℕ} (ρ : Restriction n) {F : NormDNF n}
    (hF : IsMonotoneDNF F) : IsMonotoneDNF (restrictDNF ρ F) := by
  intro C' hC'
  simp only [restrictDNF, Finset.mem_image, Finset.mem_filter] at hC'
  rcases hC' with ⟨C, ⟨hCF, _⟩, rfl⟩
  exact Clause.isMonotone_restrict ρ (hF C hCF)

/-- Restriction never increases maximum clause width. -/
theorem hasWidthLe_restrictDNF {n : ℕ} (ρ : Restriction n) {F : NormDNF n} {w : ℕ}
    (hF : HasWidthLe F w) : HasWidthLe (restrictDNF ρ F) w := by
  intro C' hC'
  simp only [restrictDNF, Finset.mem_image, Finset.mem_filter] at hC'
  rcases hC' with ⟨C, ⟨hCF, _⟩, rfl⟩
  exact (Clause.width_restrict_le ρ C).trans (hF C hCF)

/-- Restricting by a zero-only restriction never drops literals of a monotone clause. -/
theorem Clause.restrict_eq_self_of_monotone_zeroOnly {n : ℕ} {C : Clause n} {ρ : Restriction n}
    (hC : C.IsMonotone) (hρ : IsZeroOnlyRestr ρ) (hk : C.killedBy ρ = false) :
    C.restrict ρ = C := by
  funext i
  unfold Clause.restrict
  split_ifs with hsome
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
    cases hCi : C i with
    | none => rfl
    | some b =>
        cases b with
        | false => exact absurd hCi (hC i)
        | true =>
            cases c with
            | true => exact absurd hc (hρ i)
            | false =>
                have hk' : C.killedBy ρ = true :=
                  (Clause.killedBy_eq_true_iff C ρ).mpr ⟨i, true, false, hCi, hc, by decide⟩
                simp [hk'] at hk
  · rfl

/-- Zero-only restriction preserves minimum clause width for monotone DNFs. -/
theorem monotone_zeroOnly_preserves_min_width {n : ℕ} {F : NormDNF n} {ρ : Restriction n}
    (hF : IsMonotoneDNF F) (hρ : IsZeroOnlyRestr ρ) {w : ℕ} (hmin : ∀ C ∈ F, w ≤ C.width) :
    ∀ C' ∈ restrictDNF ρ F, w ≤ C'.width := by
  intro C' hC'
  simp only [restrictDNF, Finset.mem_image, Finset.mem_filter, Bool.not_eq_true'] at hC'
  rcases hC' with ⟨C, ⟨hCF, hk⟩, rfl⟩
  rw [Clause.restrict_eq_self_of_monotone_zeroOnly (hF C hCF) hρ hk]
  exact hmin C hCF

/-- Restriction preserves sub-DNF inclusion. -/
theorem restrictDNF_subset {n : ℕ} (ρ : Restriction n) {F G : NormDNF n} (hFG : F ⊆ G) :
    restrictDNF ρ F ⊆ restrictDNF ρ G := by
  intro C' hC'
  simp only [restrictDNF, Finset.mem_image, Finset.mem_filter] at hC' ⊢
  rcases hC' with ⟨C, ⟨hCF, hk⟩, rfl⟩
  exact ⟨C, ⟨hFG hCF, hk⟩, rfl⟩

/-- Restriction composes functorially: `restrictDNF σ (restrictDNF ρ F) = restrictDNF (composeRestr ρ σ) F`. -/
theorem restrictDNF_composeRestr {n : ℕ} (ρ σ : Restriction n) (F : NormDNF n) :
    restrictDNF σ (restrictDNF ρ F) = restrictDNF (composeRestr ρ σ) F := by
  have hk_iff : ∀ C : Clause n,
      (C.killedBy ρ = false ∧ (C.restrict ρ).killedBy σ = false) ↔
        C.killedBy (composeRestr ρ σ) = false := by
    intro C
    have hnot : ∀ b : Bool, b = false ↔ b ≠ true := fun b => by cases b <;> simp
    rw [hnot, hnot, hnot]
    simp only [ne_eq, Clause.killedBy_eq_true_iff, not_exists, not_and]
    constructor
    · rintro ⟨hk1, hk2⟩ i b c hC hcomp hne
      unfold composeRestr at hcomp
      cases hρ : ρ i with
      | some c' =>
          rw [hρ] at hcomp
          have hcc : c' = c := Option.some.inj hcomp
          subst hcc
          exact hk1 i b c' hC hρ hne
      | none =>
          rw [hρ] at hcomp
          exact hk2 i b c (by simp [Clause.restrict, hρ, hC]) hcomp hne
    · intro hcomp
      refine ⟨fun i b c hC hρ hne => ?_, fun i b c hCr hσ hne => ?_⟩
      · exact hcomp i b c hC (by simp [composeRestr, hρ]) hne
      · unfold Clause.restrict at hCr
        by_cases hs : (ρ i).isSome
        · simp [hs] at hCr
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hCr
          have hnone : ρ i = none := by cases hρ : ρ i <;> simp_all
          exact hcomp i b c hCr (by simp [composeRestr, hnone, hσ]) hne
  have hcl : ∀ C : Clause n, (C.restrict ρ).restrict σ = C.restrict (composeRestr ρ σ) := by
    intro C
    funext i
    unfold Clause.restrict composeRestr
    cases ρ i <;> simp
  ext C''
  simp only [restrictDNF, Finset.mem_image, Finset.mem_filter, Bool.not_eq_true']
  constructor
  · intro h
    rcases h with ⟨C', ⟨⟨C, ⟨hCF, hkρ⟩, hC1⟩, hkσ⟩, hC2⟩
    rw [← hC1] at hkσ hC2
    exact ⟨C, ⟨hCF, (hk_iff C).mp ⟨hkρ, hkσ⟩⟩, (hcl C).symm.trans hC2⟩
  · intro h
    rcases h with ⟨C, ⟨hCF, hkc⟩, hC2⟩
    have h12 := (hk_iff C).mpr hkc
    exact ⟨C.restrict ρ, ⟨⟨C, ⟨hCF, h12.1⟩, rfl⟩, h12.2⟩, (hcl C).trans hC2⟩

end ClausesAndDNFs

/-! ## Section 3: Biased Distribution `D_ε` & Elementary Chebyshev `Bin(n, q)` Tail (`[Cook20-E3]`) -/

section ProductMeasure

/-- Single-bit `Bernoulli(ε)` probability weight. -/
def bernWeight (eps : ℝ) (b : Bool) : ℝ :=
  if b then eps else 1 - eps

/-- Product distribution weight `D_ε(x) = ∏_i bernWeight ε (x i)` on `BoolVec n`. -/
def dEpsWeight (n : ℕ) (eps : ℝ) (x : BoolVec n) : ℝ :=
  ∏ i : Fin n, bernWeight eps (x i)

/-- Expectation of `g : BoolVec n → ℝ` under `D_ε`. -/
def dEpsExpect (n : ℕ) (eps : ℝ) (g : BoolVec n → ℝ) : ℝ :=
  ∑ x : BoolVec n, dEpsWeight n eps x * g x

/-- Probability of predicate `P : BoolVec n → Bool` under `D_ε`. -/
def dEpsProb (n : ℕ) (eps : ℝ) (P : BoolVec n → Bool) : ℝ :=
  dEpsExpect n eps fun x => if P x then 1 else 0

/-- `bernWeight eps b` is nonnegative whenever `0 ≤ eps ≤ 1`. -/
theorem bernWeight_nonneg {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps ≤ 1) (b : Bool) :
    0 ≤ bernWeight eps b := by
  cases b <;> simp [bernWeight] <;> linarith

/-- Sum of `bernWeight eps b` over `b : Bool` is `1`. -/
@[simp] theorem sum_bernWeight (eps : ℝ) : ∑ b : Bool, bernWeight eps b = 1 := by
  simp [bernWeight]

/-- `dEpsWeight n eps x ≥ 0` whenever `0 ≤ eps ≤ 1`. -/
theorem dEpsWeight_nonneg {n : ℕ} {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps ≤ 1) (x : BoolVec n) :
    0 ≤ dEpsWeight n eps x :=
  Finset.prod_nonneg fun i _ => bernWeight_nonneg h0 h1 (x i)

/-- Total mass of `dEpsWeight` over `BoolVec n` equals `1`. -/
@[simp] theorem sum_dEpsWeight (n : ℕ) (eps : ℝ) : ∑ x : BoolVec n, dEpsWeight n eps x = 1 := by
  unfold dEpsWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) b => bernWeight eps b)]
  simp [bernWeight]

/-- `dEpsExpect` of a constant `c` equals `c`. -/
@[simp] theorem dEpsExpect_const (n : ℕ) (eps c : ℝ) :
    dEpsExpect n eps (fun _ => c) = c := by
  unfold dEpsExpect
  rw [← Finset.sum_mul, sum_dEpsWeight, one_mul]

/-- Linearity of `dEpsExpect`: addition. -/
theorem dEpsExpect_add (n : ℕ) (eps : ℝ) (f g : BoolVec n → ℝ) :
    dEpsExpect n eps (fun x => f x + g x) = dEpsExpect n eps f + dEpsExpect n eps g := by
  unfold dEpsExpect
  simp only [mul_add, Finset.sum_add_distrib]

/-- Linearity of `dEpsExpect`: subtraction. -/
theorem dEpsExpect_sub (n : ℕ) (eps : ℝ) (f g : BoolVec n → ℝ) :
    dEpsExpect n eps (fun x => f x - g x) = dEpsExpect n eps f - dEpsExpect n eps g := by
  unfold dEpsExpect
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `dEpsExpect`: scalar multiplication. -/
theorem dEpsExpect_const_mul (n : ℕ) (eps c : ℝ) (f : BoolVec n → ℝ) :
    dEpsExpect n eps (fun x => c * f x) = c * dEpsExpect n eps f := by
  unfold dEpsExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Monotonicity of `dEpsExpect`. -/
theorem dEpsExpect_mono {n : ℕ} {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps ≤ 1) {f g : BoolVec n → ℝ}
    (hfg : ∀ x, f x ≤ g x) : dEpsExpect n eps f ≤ dEpsExpect n eps g := by
  unfold dEpsExpect
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (dEpsWeight_nonneg h0 h1 x)

/-- Nonnegativity of `dEpsExpect` on nonnegative functions. -/
theorem dEpsExpect_nonneg {n : ℕ} {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps ≤ 1) {f : BoolVec n → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ dEpsExpect n eps f := by
  simpa using dEpsExpect_mono h0 h1 hf

/-- Monotonicity of `dEpsProb` under implication. -/
theorem dEpsProb_mono {n : ℕ} {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps ≤ 1) {P Q : BoolVec n → Bool}
    (hPQ : ∀ x, P x = true → Q x = true) : dEpsProb n eps P ≤ dEpsProb n eps Q := by
  apply dEpsExpect_mono h0 h1
  intro x
  split_ifs with hP hQ
  · exact le_rfl
  · exact absurd (hPQ x hP) hQ
  · exact zero_le_one
  · exact le_rfl

/-- `0 ≤ dEpsProb` and `dEpsProb ≤ 1`. -/
theorem dEpsProb_bounds {n : ℕ} {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps ≤ 1) (P : BoolVec n → Bool) :
    0 ≤ dEpsProb n eps P ∧ dEpsProb n eps P ≤ 1 := by
  constructor
  · exact dEpsExpect_nonneg h0 h1 fun x => by split_ifs <;> norm_num
  · calc dEpsProb n eps P ≤ dEpsExpect n eps (fun _ => 1) :=
        dEpsExpect_mono h0 h1 fun x => by split_ifs <;> norm_num
      _ = 1 := dEpsExpect_const n eps 1

/-- Complement law: `dEpsProb n eps (fun x => !(P x)) = 1 - dEpsProb n eps P`. -/
theorem dEpsProb_not {n : ℕ} (eps : ℝ) (P : BoolVec n → Bool) :
    dEpsProb n eps (fun x => !(P x)) = 1 - dEpsProb n eps P := by
  unfold dEpsProb
  rw [← dEpsExpect_const n eps 1, ← dEpsExpect_sub]
  congr 1
  funext x
  by_cases hP : P x = true <;> simp [hP]

/-- Union bound over a finite index set `S` for `dEpsProb`. -/
theorem dEpsProb_any_le {n : ℕ} {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps ≤ 1)
    {ι : Type*} (S : Finset ι) (P : ι → BoolVec n → Bool) :
    dEpsProb n eps (fun x => decide (∃ i ∈ S, P i x = true)) ≤ ∑ i ∈ S, dEpsProb n eps (P i) := by
  unfold dEpsProb
  have hpt : ∀ x : BoolVec n,
      (if decide (∃ i ∈ S, P i x = true) = true then (1 : ℝ) else 0) ≤
        ∑ i ∈ S, (if P i x = true then (1 : ℝ) else 0) := by
    intro x
    by_cases h : ∃ i ∈ S, P i x = true
    · rcases h with ⟨i, hiS, hPix⟩
      have hlhs : (if decide (∃ j ∈ S, P j x = true) = true then (1 : ℝ) else 0) = 1 := by
        simp [show ∃ j ∈ S, P j x = true from ⟨i, hiS, hPix⟩]
      have hi1 : (if P i x = true then (1 : ℝ) else 0) = 1 := by simp [hPix]
      calc (if decide (∃ j ∈ S, P j x = true) = true then (1 : ℝ) else 0)
          = 1 := hlhs
        _ = (if P i x = true then (1 : ℝ) else 0) := hi1.symm
        _ ≤ ∑ j ∈ S, (if P j x = true then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun j => if P j x = true then (1 : ℝ) else 0)
              (fun j _ => by split_ifs <;> norm_num) hiS
    · have hlhs : (if decide (∃ j ∈ S, P j x = true) = true then (1 : ℝ) else 0) = 0 := by
        simp [h]
      rw [hlhs]
      exact Finset.sum_nonneg fun j _ => by by_cases hj : P j x = true <;> simp [hj]
  calc dEpsExpect n eps (fun x => if decide (∃ i ∈ S, P i x = true) = true then 1 else 0)
      ≤ dEpsExpect n eps (fun x => ∑ i ∈ S, if P i x = true then 1 else 0) :=
        dEpsExpect_mono h0 h1 hpt
    _ = ∑ i ∈ S, dEpsExpect n eps (fun x => if P i x = true then 1 else 0) := by
        unfold dEpsExpect
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]

/-- Markov's inequality for nonnegative real functions under `dEpsExpect`. -/
theorem dEps_markov {n : ℕ} {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps ≤ 1) {f : BoolVec n → ℝ}
    (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    dEpsProb n eps (fun x => decide (t ≤ f x)) ≤ dEpsExpect n eps f / t := by
  rw [le_div_iff₀ ht]
  calc dEpsProb n eps (fun x => decide (t ≤ f x)) * t
      = dEpsExpect n eps (fun x => if t ≤ f x then t else 0) := by
        unfold dEpsProb
        rw [mul_comm, ← dEpsExpect_const_mul]
        congr 1; funext x; split_ifs <;> simp_all
    _ ≤ dEpsExpect n eps f := by
        apply dEpsExpect_mono h0 h1
        intro x
        split_ifs with h
        · exact h
        · exact hf x

/-- Coordinate-splitting equivalence: `BoolVec n ≃ Bool × (Fin n \ {v} → Bool)` or directly
via `Function.update` splitting `dEpsExpect`. -/
theorem dEpsExpect_split {n : ℕ} (eps : ℝ) (v : Fin n) (g : BoolVec n → ℝ) :
    dEpsExpect n eps g =
      eps * dEpsExpect n eps (fun x => g (Function.update x v true)) +
      (1 - eps) * dEpsExpect n eps (fun x => g (Function.update x v false)) := by
  have heq_part : ∀ b : Bool,
      dEpsExpect n eps (fun x => g (Function.update x v b)) =
        ∑ y : {y : BoolVec n // y v = b},
          (∏ j ∈ Finset.univ.erase v, bernWeight eps (y.1 j)) * g y.1 := by
    intro b
    unfold dEpsExpect
    have hsplit : ∀ x : BoolVec n,
        dEpsWeight n eps x = bernWeight eps (x v) * ∏ j ∈ Finset.univ.erase v, bernWeight eps (x j) := by
      intro x
      unfold dEpsWeight
      exact (Finset.mul_prod_erase Finset.univ (fun j => bernWeight eps (x j)) (Finset.mem_univ v)).symm
    have hsum_upd : ∀ (b' : Bool),
        (∑ x ∈ Finset.univ.filter (fun x : BoolVec n => x v = b'),
          dEpsWeight n eps x * g (Function.update x v b)) =
        bernWeight eps b' * ∑ y : {y : BoolVec n // y v = b},
          (∏ j ∈ Finset.univ.erase v, bernWeight eps (y.1 j)) * g y.1 := by
      intro b'
      rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun x hx => ⟨Function.update x v b, by simp⟩)
        (fun x _ => Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ h => ?_)
        (fun y _ => ?_)
        (fun x hx => ?_)
      · simp only [Subtype.mk.injEq] at h
        funext i
        by_cases hi : i = v
        · subst hi
          have hx1 := (Finset.mem_filter.mp hx₁).2
          have hx2 := (Finset.mem_filter.mp hx₂).2
          exact hx1.trans hx2.symm
        · have hi' := congrFun h i
          simpa [Function.update, hi] using hi'
      · refine ⟨Function.update y.1 v b', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
        ext i
        by_cases hi : i = v
        · subst hi; simp [y.2]
        · simp [Function.update, hi]
      · have hxv : x v = b' := (Finset.mem_filter.mp hx).2
        have hprod : (∏ j ∈ Finset.univ.erase v, bernWeight eps (Function.update x v b j)) =
            ∏ j ∈ Finset.univ.erase v, bernWeight eps (x j) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hjv : j ≠ v := (Finset.mem_erase.mp hj).1
          simp [Function.update, hjv]
        rw [hprod, hsplit x, hxv]
        ring
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : BoolVec n => x v = true)]
    have hnot : (Finset.univ.filter fun x : BoolVec n => ¬(x v = true)) =
        Finset.univ.filter (fun x : BoolVec n => x v = false) := by
      ext x; simp
    rw [hnot, hsum_upd true, hsum_upd false, ← add_mul]
    have hb : bernWeight eps true + bernWeight eps false = 1 := by simp [bernWeight]
    rw [hb, one_mul]
  rw [heq_part true, heq_part false]
  unfold dEpsExpect
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : BoolVec n => x v = true)]
  have hnot : (Finset.univ.filter fun x : BoolVec n => ¬(x v = true)) =
      Finset.univ.filter (fun x : BoolVec n => x v = false) := by
    ext x; simp
  rw [hnot]
  have hbranch : ∀ b : Bool,
      (∑ x ∈ Finset.univ.filter (fun x : BoolVec n => x v = b), dEpsWeight n eps x * g x) =
        bernWeight eps b * ∑ y : {y : BoolVec n // y v = b},
          (∏ j ∈ Finset.univ.erase v, bernWeight eps (y.1 j)) * g y.1 := by
    intro b
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
      (fun x _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ h => by simpa using h)
      (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
      (fun x hx => ?_)
    have hxv : x v = b := (Finset.mem_filter.mp hx).2
    have hsp : dEpsWeight n eps x = bernWeight eps (x v) *
        ∏ j ∈ Finset.univ.erase v, bernWeight eps (x j) := by
      unfold dEpsWeight
      exact (Finset.mul_prod_erase Finset.univ (fun j => bernWeight eps (x j))
        (Finset.mem_univ v)).symm
    rw [hsp]
    simp only [hxv]
    ring
  rw [hbranch true, hbranch false]
  simp [bernWeight]

/-- Probability splitting on a single coordinate `v`. -/
theorem dEpsProb_split {n : ℕ} (eps : ℝ) (v : Fin n) (P : BoolVec n → Bool) :
    dEpsProb n eps P =
      eps * dEpsProb n eps (fun x => P (Function.update x v true)) +
      (1 - eps) * dEpsProb n eps (fun x => P (Function.update x v false)) :=
  dEpsExpect_split eps v (fun x => if P x then 1 else 0)

/-- Marginalization over a single coordinate for functions independent of `v`: if `g` ignores `v`,
averaging `g (Function.update x v b)` over `x ~ D_ε` gives `dEpsExpect n eps g`. -/
theorem dEpsExpect_update_const {n : ℕ} (eps : ℝ) (v : Fin n) (b : Bool) (g : BoolVec n → ℝ)
    (hind : ∀ x : BoolVec n, g (Function.update x v b) = g x) :
    dEpsExpect n eps (fun x => g (Function.update x v b)) = dEpsExpect n eps g := by
  congr 1; funext x; exact hind x

/-- Factorizing expectation of a product of coordinate functions `∏ i, f i (x i)`. -/
theorem dEpsExpect_prod_coords {n : ℕ} (eps : ℝ) (f : Fin n → Bool → ℝ) :
    dEpsExpect n eps (fun x => ∏ i : Fin n, f i (x i)) =
      ∏ i : Fin n, (eps * f i true + (1 - eps) * f i false) := by
  unfold dEpsExpect dEpsWeight
  have hmul : ∀ x : BoolVec n,
      (∏ i : Fin n, bernWeight eps (x i)) * (∏ i : Fin n, f i (x i)) =
        ∏ i : Fin n, bernWeight eps (x i) * f i (x i) := by
    intro x
    exact (Finset.prod_mul_distrib).symm
  simp_rw [hmul]
  rw [← Fintype.prod_sum (fun i b => bernWeight eps b * f i b)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [bernWeight]

/-- Single-coordinate expectation: `𝔼[f v (x v)] = ε * f v true + (1 - ε) * f v false`. -/
theorem dEpsExpect_coord {n : ℕ} (eps : ℝ) (v : Fin n) (f : Bool → ℝ) :
    dEpsExpect n eps (fun x => f (x v)) = eps * f true + (1 - eps) * f false := by
  have h := dEpsExpect_prod_coords (n := n) eps (fun i b => if i = v then f b else 1)
  have hl : (fun x : BoolVec n => ∏ i : Fin n, if i = v then f (x i) else 1) =
      fun x => f (x v) := by
    funext x
    simp
  have hr : (∏ i : Fin n, (eps * (if i = v then f true else 1) +
      (1 - eps) * (if i = v then f false else 1))) = eps * f true + (1 - eps) * f false := by
    have hterm : ∀ i : Fin n,
        (eps * (if i = v then f true else 1) + (1 - eps) * (if i = v then f false else 1)) =
          if i = v then eps * f true + (1 - eps) * f false else 1 := by
      intro i
      split_ifs <;> ring
    simp_rw [hterm]
    simp
  rw [hl, hr] at h
  exact h

/-- Two-distinct-coordinate expectation factorization (`i ≠ j`). -/
theorem dEpsExpect_two_coords {n : ℕ} (eps : ℝ) {i j : Fin n} (hij : i ≠ j)
    (f g : Bool → ℝ) :
    dEpsExpect n eps (fun x => f (x i) * g (x j)) =
      (eps * f true + (1 - eps) * f false) * (eps * g true + (1 - eps) * g false) := by
  have h := dEpsExpect_prod_coords (n := n) eps
    (fun k b => if k = i then f b else if k = j then g b else 1)
  have hl : (fun x : BoolVec n =>
      ∏ k : Fin n, (if k = i then f (x k) else if k = j then g (x k) else 1)) =
      fun x => f (x i) * g (x j) := by
    funext x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    simp only [hij.symm, ↓reduceIte]
    have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
        if k = i then f (x k) else if k = j then g (x k) else 1) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk1, hk2]
    rw [hrest, mul_one]
  have hr : (∏ k : Fin n, (eps * (if k = i then f true else if k = j then g true else 1) +
      (1 - eps) * (if k = i then f false else if k = j then g false else 1))) =
      (eps * f true + (1 - eps) * f false) * (eps * g true + (1 - eps) * g false) := by
    have hterm : ∀ k : Fin n,
        eps * (if k = i then f true else if k = j then g true else 1) +
          (1 - eps) * (if k = i then f false else if k = j then g false else 1) =
          if k = i then eps * f true + (1 - eps) * f false
          else if k = j then eps * g true + (1 - eps) * g false else 1 := by
      intro k
      split_ifs <;> ring
    simp_rw [hterm]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    simp only [hij.symm, ↓reduceIte]
    have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
        if k = i then eps * f true + (1 - eps) * f false
        else if k = j then eps * g true + (1 - eps) * g false else 1) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk1, hk2]
    rw [hrest, mul_one]
  rw [hl, hr] at h
  exact h

/-- Probability of a single normalized clause `C` evaluating to `true` under `D_ε`. -/
theorem dEpsProb_clause_true {n : ℕ} (eps : ℝ) (C : Clause n) :
    dEpsProb n eps (fun x => C.eval x) =
      ∏ i ∈ C.vars, if C i = some true then eps else 1 - eps := by
  have heq : (fun x : BoolVec n => if C.eval x = true then (1 : ℝ) else 0) =
      fun x => ∏ i : Fin n,
        match C i with | none => 1 | some b => if x i = b then 1 else 0 := by
    funext x
    by_cases hC : C.eval x = true
    · simp only [hC, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      cases hCi : C i with
      | none => rfl
      | some b => simp [(Clause.eval_eq_true_iff C x).mp hC i b hCi]
    · have hCf := Bool.eq_false_of_not_eq_true hC
      simp only [hC]
      obtain ⟨i₀, b₀, hCi₀, hne⟩ := (Clause.eval_eq_false_iff C x).mp hCf
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hCi₀, hne]
  unfold dEpsProb
  rw [heq]
  have hp := dEpsExpect_prod_coords (n := n) eps
    (fun i b => match C i with | none => 1 | some b' => if b = b' then 1 else 0)
  rw [hp]
  have hterm : ∀ i : Fin n,
      (eps * (match C i with | none => 1 | some b => if true = b then 1 else 0) +
       (1 - eps) * (match C i with | none => 1 | some b => if false = b then 1 else 0)) =
        if i ∈ C.vars then (if C i = some true then eps else 1 - eps) else 1 := by
    intro i
    cases hCi : C i with
    | none => simp [Clause.vars, hCi]
    | some b =>
        cases b <;> simp [Clause.vars, hCi]
  simp_rw [hterm]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- When `0 ≤ ε ≤ 1/2`, every normalized clause `C` has `Pr[C(D_ε) = 1] ≥ ε^{C.width}`. -/
theorem dEpsProb_clause_ge_pow {n : ℕ} {eps : ℝ} (h0 : 0 ≤ eps) (hhalf : eps ≤ 1 / 2)
    (C : Clause n) :
    eps ^ C.width ≤ dEpsProb n eps (fun x => C.eval x) := by
  rw [dEpsProb_clause_true]
  calc eps ^ C.width = ∏ _i ∈ C.vars, eps := by rw [Finset.prod_const, Clause.width]
    _ ≤ ∏ i ∈ C.vars, if C i = some true then eps else 1 - eps := by
        gcongr with i _
        split_ifs <;> linarith

/-- Expectation of Hamming weight under `D_q` equals `q * n`. -/
theorem dEpsExpect_hamWeight (n : ℕ) (q : ℝ) :
    dEpsExpect n q (fun x => (hamWeight x : ℝ)) = q * (n : ℝ) := by
  have hsum : (fun x : BoolVec n => (hamWeight x : ℝ)) =
      fun x => ∑ i : Fin n, (if x i = true then (1 : ℝ) else 0) := by
    funext x
    rw [hamWeight_eq_sum]
    push_cast
    rfl
  rw [hsum]
  unfold dEpsExpect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin n,
      (∑ x : BoolVec n, dEpsWeight n q x * if x i = true then (1 : ℝ) else 0) = q := by
    intro i
    have hc := dEpsExpect_coord (n := n) q i (fun b => if b = true then (1 : ℝ) else 0)
    unfold dEpsExpect at hc
    simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero] at hc
    exact hc
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Centered variance of Hamming weight under `D_q`:
`𝔼[(W(x) - q n)^2] = q (1 - q) n ≤ q n` for `0 ≤ q ≤ 1` (`[Cook20-E3]`). -/
theorem dEpsExpect_hamWeight_var (n : ℕ) (q : ℝ) :
    dEpsExpect n q (fun x => ((hamWeight x : ℝ) - q * n) ^ 2) ≤ q * (n : ℝ) := by
  let Z : Fin n → Bool → ℝ := fun _ b => (if b = true then 1 else 0) - q
  have hdiff : (fun x : BoolVec n => ((hamWeight x : ℝ) - q * n) ^ 2) =
      fun x => ∑ i : Fin n, ∑ j : Fin n, Z i (x i) * Z j (x j) := by
    funext x
    have hhw : (hamWeight x : ℝ) - q * n = ∑ i : Fin n, Z i (x i) := by
      rw [hamWeight_eq_sum]
      push_cast
      simp [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]
    rw [hhw, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hdiff]
  have hswap1 : dEpsExpect n q (fun x => ∑ i : Fin n, ∑ j : Fin n, Z i (x i) * Z j (x j)) =
      ∑ i : Fin n, ∑ j : Fin n, dEpsExpect n q (fun x => Z i (x i) * Z j (x j)) := by
    unfold dEpsExpect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  rw [hswap1]
  have hpair : ∀ i j : Fin n,
      dEpsExpect n q (fun x => Z i (x i) * Z j (x j)) = if i = j then q * (1 - q) else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsq : dEpsExpect n q (fun x => Z i (x i) * Z i (x i)) =
          dEpsExpect n q (fun x => (fun b => (Z i b) ^ 2) (x i)) := by
        congr 1; funext x; ring
      have hc := dEpsExpect_coord (n := n) q i (fun b => (Z i b) ^ 2)
      rw [hsq, hc]
      simp only [Z, ↓reduceIte, Bool.false_eq_true]
      ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hij), dEpsExpect_two_coords q hij (Z i) (Z j)]
      have h0 : q * Z i true + (1 - q) * Z i false = 0 := by
        simp only [Z, ↓reduceIte, Bool.false_eq_true]; ring
      rw [h0, zero_mul]
  simp_rw [hpair]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then q * (1 - q) else 0) =
      (n : ℝ) * (q * (1 - q)) := by
    simp [Finset.mem_univ]
  rw [hdiag]
  have hqn : 0 ≤ (n : ℝ) * q ^ 2 := by positivity
  nlinarith

/-- **Elementary 5-Line Chebyshev Upper Tail for `Bin(n, q)` (`[Cook20-E3]`):**
For `0 ≤ q ≤ 1` and `δ > 0`, `Pr_{D_q}[W(x) ≥ q n + δ] ≤ q n / δ^2`. -/
theorem dEps_chebyshev_upper (n : ℕ) {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ : 0 < δ) :
    dEpsProb n q (fun x => decide (q * n + δ ≤ (hamWeight x : ℝ))) ≤ q * (n : ℝ) / δ ^ 2 := by
  have hsub : ∀ x : BoolVec n,
      decide (q * n + δ ≤ (hamWeight x : ℝ)) = true →
        decide (δ ^ 2 ≤ ((hamWeight x : ℝ) - q * n) ^ 2) = true := by
    intro x hx
    simp only [decide_eq_true_eq] at hx ⊢
    have h1 : δ ≤ (hamWeight x : ℝ) - q * n := by linarith
    nlinarith
  calc dEpsProb n q (fun x => decide (q * n + δ ≤ (hamWeight x : ℝ)))
      ≤ dEpsProb n q (fun x => decide (δ ^ 2 ≤ ((hamWeight x : ℝ) - q * n) ^ 2)) :=
        dEpsProb_mono hq0 hq1 hsub
    _ ≤ dEpsExpect n q (fun x => ((hamWeight x : ℝ) - q * n) ^ 2) / δ ^ 2 :=
        dEps_markov hq0 hq1 (fun _ => sq_nonneg _) (sq_pos_of_pos hδ)
    _ ≤ q * (n : ℝ) / δ ^ 2 := by
        gcongr
        exact dEpsExpect_hamWeight_var n q

/-- **Chebyshev `MajZero` Concentration (`[Cook20-E3]`):**
If `0 ≤ q ≤ 1`, `q < ε'`, and `2 * q ≤ (ε' - q)^2 * n`, then `Pr[D_q ∈ MajZero n ε'] ≥ 1 / 2`. -/
theorem dEps_maj0_chebyshev_half {n : ℕ} {q eps' : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hlt : q < eps') (hn_pos : 0 < n) (hcheb : 2 * q ≤ (eps' - q) ^ 2 * (n : ℝ)) :
    (1 / 2 : ℝ) ≤ dEpsProb n q (fun x => decide ((hamWeight x : ℝ) ≤ eps' * (n : ℝ))) := by
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hδ : 0 < (eps' - q) * (n : ℝ) := mul_pos (sub_pos.mpr hlt) hn_r
  have hup := dEps_chebyshev_upper n hq0 hq1 hδ
  have hle_half : q * (n : ℝ) / ((eps' - q) * (n : ℝ)) ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hδ) (by norm_num)]
    have hid : q * (n : ℝ) * 2 ≤ 1 * ((eps' - q) * (n : ℝ)) ^ 2 ↔
        (n : ℝ) * (2 * q) ≤ (n : ℝ) * ((eps' - q) ^ 2 * (n : ℝ)) := by
      constructor <;> intro h <;> nlinarith
    rw [hid]
    exact mul_le_mul_of_nonneg_left hcheb hn_r.le
  have hcomp : dEpsProb n q (fun x => decide (eps' * (n : ℝ) < (hamWeight x : ℝ))) ≤ 1 / 2 := by
    have hm : dEpsProb n q (fun x => decide (eps' * (n : ℝ) < (hamWeight x : ℝ))) ≤
        dEpsProb n q (fun x => decide (q * (n : ℝ) + (eps' - q) * (n : ℝ) ≤ (hamWeight x : ℝ))) := by
      apply dEpsProb_mono hq0 hq1
      intro x hx
      simp only [decide_eq_true_eq] at hx ⊢
      linarith
    exact hm.trans (hup.trans hle_half)
  have hnot : (fun x : BoolVec n => !(decide (eps' * (n : ℝ) < (hamWeight x : ℝ)))) =
      fun x => decide ((hamWeight x : ℝ) ≤ eps' * (n : ℝ)) := by
    funext x
    by_cases h : (hamWeight x : ℝ) ≤ eps' * (n : ℝ)
    · have hn : ¬(eps' * (n : ℝ) < (hamWeight x : ℝ)) := not_lt.mpr h
      simp [h, hn]
    · have hl : eps' * (n : ℝ) < (hamWeight x : ℝ) := lt_of_not_ge h
      simp [h, hl]
  rw [← hnot, dEpsProb_not]
  linarith

end ProductMeasure

/-! ## Section 4: Published Defect Counterexamples (`[Cook20-E1..E4]`), Repaired `Lemma 13`, & `Corollary 14` -/

section GreedyElimination

/-- **`[Cook20-E1]` Counterexample 1 (Contradictory Raw Clause):**
The raw clause `[(0, true), (0, false)]` has `RawClause.length = 2` yet normalizes to `none` and
evaluates to `false` identically, violating `Pr[C(D_{1/4}) = 1] ≥ (1/4)^2`. -/
theorem e1_contradictory_raw_clause_witness :
    let R : RawDNF 2 := [[(0, true), (0, false)]]
    normalizeRawDNF R = ∅ ∧
      dEpsProb 2 (1 / 4) (fun x => evalRawDNF R x) < (1 / 4 : ℝ) ^ 2 := by
  intro R
  have hnorm : normalizeRawDNF R = ∅ := by decide
  have hzero : ∀ x : BoolVec 2, evalRawDNF R x = false := by decide
  refine ⟨hnorm, ?_⟩
  have hprob : dEpsProb 2 (1 / 4) (fun x => evalRawDNF R x) = 0 := by
    unfold dEpsProb
    simp [hzero]
  rw [hprob]
  norm_num

/-- **`[Cook20-E1]` Counterexample 2 (Duplicate Clauses Without Deduplication):**
Three identical raw copies of `(x_0)` satisfy `Pr[R(D_{1/4}) = 0] = 3/4 > (3/4)^3 = 27/64`, and
equivalently `3/4 < exp(-(1/4)^3 * 1 / 9)`, falsifying un-normalized raw `w = 3` counting. -/
theorem e1_duplicate_clause_witness :
    let R : RawDNF 2 := [[(0, true), (0, true), (0, true)]]
    (normalizeRawDNF R).card = 1 ∧
      ((3 / 4 : ℝ) ^ 3 < dEpsProb 2 (1 / 4) (fun x => !(evalRawDNF R x)) ∧
        dEpsProb 2 (1 / 4) (fun x => !(evalRawDNF R x)) < Real.exp (-(1 / 4 : ℝ) ^ 3 * 1 / 9)) := by
  intro R
  have hcard : (normalizeRawDNF R).card = 1 := by decide
  have hnot : ∀ x : BoolVec 2, (!(evalRawDNF R x)) = !(x 0) := by
    intro x
    cases h0 : x 0 <;> simp [R, evalRawDNF, RawClause.eval, h0]
  have hprob : dEpsProb 2 (1 / 4) (fun x => !(evalRawDNF R x)) = 3 / 4 := by
    have h0 : dEpsProb 2 (1 / 4) (fun x => !(evalRawDNF R x)) =
        dEpsProb 2 (1 / 4) (fun x => !(x 0)) := by
      congr 1; funext x; exact hnot x
    rw [h0]
    unfold dEpsProb
    have hc := dEpsExpect_coord (n := 2) (1 / 4 : ℝ) 0 (fun b => if !b = true then (1 : ℝ) else 0)
    simpa using hc.trans (by norm_num)
  refine ⟨hcard, ?_, ?_⟩
  · rw [hprob]; norm_num
  · rw [hprob]
    have hexp := Real.add_one_le_exp (-(1 / 4 : ℝ) ^ 3 * 1 / 9)
    linarith

/-- Positive integer clause-width threshold for `Corollary 14` (`[Cook20-E2]`), replacing the
inverted base `log_ε` formula (`log_{1/ε}` gives a positive width for large `n`). -/
noncomputable def cor14Width (n : ℕ) (eps : ℝ) : ℕ :=
  Nat.floor (Real.logb (1 / eps) (eps * (n : ℝ) * (Real.log eps) ^ 2 / (Real.log (n : ℝ)) ^ 5))

/-- Auxiliary lower bound `1 / 2 ≤ Real.log 2` from `1 / 2 ≤ exp (-1 / 2)`. -/
theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have hinv : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h
    have hexp_pos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hhalf : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
    calc Real.exp (1 / 2 : ℝ) = ((Real.exp (1 / 2 : ℝ))⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hhalf
      _ = 2 := by norm_num
  have hlog := Real.log_le_log (Real.exp_pos _) hinv
  rwa [Real.log_exp] at hlog

/-- Auxiliary upper bound `Real.log 10 < 4` from `10 < 2^4 ≤ exp 4`. -/
theorem log_ten_lt_four : Real.log (10 : ℝ) < 4 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h10 : (10 : ℝ) < Real.exp 4 := by
    calc (10 : ℝ) < (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := by gcongr
      _ = Real.exp (4 * (1 : ℝ)) := (Real.exp_nat_mul 1 4).symm
      _ = Real.exp 4 := by ring_nf
  have hlog := Real.log_lt_log (by norm_num) h10
  rwa [Real.log_exp] at hlog

/-- **`[Cook20-E2]` Sign Inversion Witness:**
At `n = 10^9` and `ε = 1/4`, the published base-`ε` width `log_ε(ε n (ln ε)^2 / (ln n)^5)` is
strictly negative, whereas our repaired `cor14Width n ε` is strictly positive (`≥ 1`). -/
theorem e2_published_log_eps_negative :
    let n : ℕ := 10 ^ 9
    let eps : ℝ := 1 / 4
    let arg : ℝ := eps * (n : ℝ) * (Real.log eps) ^ 2 / (Real.log (n : ℝ)) ^ 5
    Real.logb eps arg < 0 ∧ 1 ≤ cor14Width n eps := by
  intro n eps arg
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := half_le_log_two
  have hlog_eps_sq : (1 : ℝ) ≤ (Real.log eps) ^ 2 := by
    have h4 : (Real.log eps) = -(2 * Real.log 2) := by
      simp only [eps, show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv,
        Real.log_pow, Nat.cast_ofNat]
    rw [h4, neg_sq]
    nlinarith
  have hlog_n_pos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    norm_num [n]
  have hlog_n_lt : Real.log (n : ℝ) < 36 := by
    have hn : ((n : ℕ) : ℝ) = (10 : ℝ) ^ 9 := by norm_num [n]
    rw [hn, Real.log_pow, Nat.cast_ofNat]
    linarith [log_ten_lt_four]
  have hpow5_le : (Real.log (n : ℝ)) ^ 5 ≤ 36 ^ 5 := by gcongr
  have hpow5_pos : (0 : ℝ) < (Real.log (n : ℝ)) ^ 5 := pow_pos hlog_n_pos 5
  have h4_le_arg : (4 : ℝ) ≤ arg := by
    dsimp only [arg]
    rw [le_div_iff₀ hpow5_pos]
    have hnum : (4 : ℝ) * (Real.log (n : ℝ)) ^ 5 ≤ eps * (n : ℝ) * 1 := by
      have h36 : (4 : ℝ) * 36 ^ 5 ≤ (1 / 4 : ℝ) * ((10 ^ 9 : ℕ) : ℝ) := by norm_num
      calc (4 : ℝ) * (Real.log (n : ℝ)) ^ 5 ≤ (4 : ℝ) * 36 ^ 5 := by gcongr
        _ ≤ eps * (n : ℝ) * 1 := by simpa [eps, n] using h36
    have hmul : eps * (n : ℝ) * 1 ≤ eps * (n : ℝ) * (Real.log eps) ^ 2 := by
      have hen : (0 : ℝ) ≤ eps * (n : ℝ) := by norm_num [eps, n]
      nlinarith
    linarith
  have hlog_arg_pos : 0 < Real.log arg := Real.log_pos (by linarith)
  have hlog_eps_neg : Real.log eps < 0 := Real.log_neg (by norm_num [eps]) (by norm_num [eps])
  have hneg : Real.logb eps arg < 0 := by
    rw [Real.logb]
    exact div_neg_of_pos_of_neg hlog_arg_pos hlog_eps_neg
  have hone_le_logb : (1 : ℝ) ≤ Real.logb (1 / eps) arg := by
    rw [Real.logb]
    have hinv_eq : (1 / eps : ℝ) = 4 := by norm_num [eps]
    rw [hinv_eq]
    have hden_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hden_pos, one_mul]
    exact Real.log_le_log (by norm_num) h4_le_arg
  exact ⟨hneg, Nat.floor_pos.mpr hone_le_logb⟩

/-- **`[Cook20-E3]` Counterexample 1 (Width-1 Non-Monotone Clauses Resist Zero-Only Killing):**
For `F = {(¬x_0), (x_1)}`, `Pr[F(D_{1/4}) = 0] = 3/16 > 0`, yet NO zero-only restriction `ρ` can
eliminate all clauses of `F` without forcing `F ↾ ρ ≡ 1` (`Pr[=0] = 0`). -/
theorem e3_nonmonotone_zero_only_witness :
    let c0 : Clause 2 := fun i => if i = 0 then some false else none
    let c1 : Clause 2 := fun i => if i = 1 then some true else none
    let F : NormDNF 2 := {c0, c1}
    dEpsProb 2 (1 / 4) (fun x => !(evalDNF F x)) = 3 / 16 ∧
      ∀ ρ : Restriction 2, IsZeroOnlyRestr ρ →
        dEpsProb 2 (1 / 4) (fun x => !(evalDNF (restrictDNF ρ F) x)) > 0 →
          restrictDNF ρ F ≠ ∅ := by
  intro c0 c1 F
  have hev : ∀ x : BoolVec 2, (!(evalDNF F x)) = (x 0 && !(x 1)) := by
    intro x
    by_cases h0 : x 0 = true <;> by_cases h1 : x 1 = true <;>
      simp [F, c0, c1, evalDNF, Clause.eval, h0, h1]
  have hprob : dEpsProb 2 (1 / 4) (fun x => !(evalDNF F x)) = 3 / 16 := by
    have h01 : dEpsProb 2 (1 / 4) (fun x => !(evalDNF F x)) =
        dEpsProb 2 (1 / 4) (fun x => x 0 && !(x 1)) := by
      congr 1; funext x; exact hev x
    rw [h01, dEpsProb_split (1 / 4) 0]
    have ht : (fun x : BoolVec 2 => (Function.update x 0 true) 0 && !((Function.update x 0 true) 1)) =
        fun x => !(x 1) := by
      funext x; simp [Function.update]
    have hf : (fun x : BoolVec 2 => (Function.update x 0 false) 0 && !((Function.update x 0 false) 1)) =
        fun _ => false := by
      funext x; simp [Function.update]
    rw [ht, hf]
    have hnot1 : dEpsProb 2 (1 / 4) (fun x : BoolVec 2 => !(x 1)) = 3 / 4 := by
      unfold dEpsProb
      have hc := dEpsExpect_coord (n := 2) (1 / 4 : ℝ) 1 (fun b => if !b = true then (1 : ℝ) else 0)
      simpa using hc.trans (by norm_num)
    have hf0 : dEpsProb 2 (1 / 4) (fun _ : BoolVec 2 => false) = 0 := by
      unfold dEpsProb; simp
    rw [hnot1, hf0]
    norm_num
  refine ⟨hprob, fun ρ hzero hpos hemp => ?_⟩
  have hk0 : c0.killedBy ρ = false := by
    by_contra h
    have hkt : c0.killedBy ρ = true := Bool.eq_true_of_not_eq_false h
    rcases (Clause.killedBy_eq_true_iff c0 ρ).mp hkt with ⟨i, b, c, hCi, hρi, hbc⟩
    by_cases hi : i = 0
    · subst hi
      simp only [c0, ↓reduceIte, Option.some.injEq] at hCi
      subst hCi
      cases c with
      | false => exact hbc rfl
      | true => exact hzero 0 hρi
    · simp [c0, hi] at hCi
  have hmem : c0.restrict ρ ∈ restrictDNF ρ F := by
    simp only [restrictDNF, Finset.mem_image, Finset.mem_filter, Bool.not_eq_true']
    refine ⟨c0, ⟨?_, hk0⟩, rfl⟩
    simp [F]
  rw [hemp] at hmem
  exact Finset.notMem_empty _ hmem

/-- **`[Cook20-E3]` Counterexample 2 (`NC_C20_03`):**
For `G = (x_0 ∧ x_1) ∨ (¬x_0 ∧ x_2) ∨ (¬x_0 ∧ x_3)` at `ε = 1/4`, setting `x_0 = 1` strictly beats
setting `x_0 = 0` (`3/4 > 9/16`), refuting the zero-only restriction claim for non-monotone `G`. -/
theorem e3_nonmonotone_4var_witness :
    let c0 : Clause 4 := fun i => if i = 0 then some true else if i = 1 then some true else none
    let c1 : Clause 4 := fun i => if i = 0 then some false else if i = 2 then some true else none
    let c2 : Clause 4 := fun i => if i = 0 then some false else if i = 3 then some true else none
    let G : NormDNF 4 := {c0, c1, c2}
    dEpsProb 4 (1 / 4) (fun x => !(evalDNF (restrictDNF (setVar emptyRestr 0 true) G) x)) = 3 / 4 ∧
      dEpsProb 4 (1 / 4) (fun x => !(evalDNF (restrictDNF (setVar emptyRestr 0 false) G) x)) = 9 / 16 := by
  intro c0 c1 c2 G
  have hG_eval : ∀ y : BoolVec 4, evalDNF G y = (c0.eval y || c1.eval y || c2.eval y) := by
    intro y
    apply Bool.eq_iff_iff.mpr
    simp only [evalDNF_eq_true_iff, G, Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true]
    constructor
    · rintro ⟨C, rfl | rfl | rfl, hCy⟩
      · exact Or.inl (Or.inl hCy)
      · exact Or.inl (Or.inr hCy)
      · exact Or.inr hCy
    · rintro ((h0 | h1) | h2)
      · exact ⟨c0, Or.inl rfl, h0⟩
      · exact ⟨c1, Or.inr (Or.inl rfl), h1⟩
      · exact ⟨c2, Or.inr (Or.inr rfl), h2⟩
  have htrue : ∀ x : BoolVec 4,
      (!(evalDNF (restrictDNF (setVar emptyRestr 0 true) G) x)) = !(x 1) := by
    intro x
    rw [evalDNF_restrictDNF, fillRestr_single, hG_eval]
    have hc0 : c0.eval (Function.update x 0 true) = x 1 := by
      rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff]
      constructor
      · intro h; simpa [c0, Function.update] using h 1 true (by decide)
      · intro h1 i b hi
        fin_cases i <;> simp_all [c0, Function.update]
    have hc1 : c1.eval (Function.update x 0 true) = false := by
      rw [Clause.eval_eq_false_iff]; exact ⟨0, false, by decide, by simp [Function.update]⟩
    have hc2 : c2.eval (Function.update x 0 true) = false := by
      rw [Clause.eval_eq_false_iff]; exact ⟨0, false, by decide, by simp [Function.update]⟩
    rw [hc0, hc1, hc2]; cases x 1 <;> rfl
  have hfalse : ∀ x : BoolVec 4,
      (!(evalDNF (restrictDNF (setVar emptyRestr 0 false) G) x)) = (!(x 2) && !(x 3)) := by
    intro x
    rw [evalDNF_restrictDNF, fillRestr_single, hG_eval]
    have hc0 : c0.eval (Function.update x 0 false) = false := by
      rw [Clause.eval_eq_false_iff]; exact ⟨0, true, by decide, by simp [Function.update]⟩
    have hc1 : c1.eval (Function.update x 0 false) = x 2 := by
      rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff]
      constructor
      · intro h; simpa [c1, Function.update] using h 2 true (by decide)
      · intro h2 i b hi
        fin_cases i <;> simp_all [c1, Function.update]
    have hc2 : c2.eval (Function.update x 0 false) = x 3 := by
      rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff]
      constructor
      · intro h; simpa [c2, Function.update] using h 3 true (by decide)
      · intro h3 i b hi
        fin_cases i <;> simp_all [c2, Function.update]
    rw [hc0, hc1, hc2]; cases x 2 <;> cases x 3 <;> rfl
  constructor
  · have heq : dEpsProb 4 (1 / 4)
        (fun x => !(evalDNF (restrictDNF (setVar emptyRestr 0 true) G) x)) =
        dEpsProb 4 (1 / 4) (fun x => !(x 1)) := by
      congr 1; funext x; exact htrue x
    rw [heq]
    unfold dEpsProb
    have hc := dEpsExpect_coord (n := 4) (1 / 4 : ℝ) 1 (fun b => if !b = true then (1 : ℝ) else 0)
    simpa using hc.trans (by norm_num)
  · have heq : dEpsProb 4 (1 / 4)
        (fun x => !(evalDNF (restrictDNF (setVar emptyRestr 0 false) G) x)) =
        dEpsProb 4 (1 / 4) (fun x => !(x 2) && !(x 3)) := by
      congr 1; funext x; exact hfalse x
    rw [heq, dEpsProb_split (1 / 4) 2]
    have ht2 : (fun x : BoolVec 4 =>
        !((Function.update x 2 true) 2) && !((Function.update x 2 true) 3)) = fun _ => false := by
      funext x; simp [Function.update]
    have hf2 : (fun x : BoolVec 4 =>
        !((Function.update x 2 false) 2) && !((Function.update x 2 false) 3)) = fun x => !(x 3) := by
      funext x; simp [Function.update]
    rw [ht2, hf2]
    have hf0 : dEpsProb 4 (1 / 4) (fun _ : BoolVec 4 => false) = 0 := by
      unfold dEpsProb; simp
    have hnot3 : dEpsProb 4 (1 / 4) (fun x : BoolVec 4 => !(x 3)) = 3 / 4 := by
      unfold dEpsProb
      have hc := dEpsExpect_coord (n := 4) (1 / 4 : ℝ) 3 (fun b => if !b = true then (1 : ℝ) else 0)
      simpa using hc.trans (by norm_num)
    rw [hf0, hnot3]
    norm_num

/-- **`[Cook20-E4]` Counterexample (`NC_C20_04`):**
Fixing a variable in every clause to `0` (`false`) does NOT falsify the negative clause
`¬x_0 ∧ ¬x_1`, which evaluates to `true` at `(false, false)`. -/
theorem e4_neg_clause_zero_fix_witness :
    let C : Clause 2 := fun _ => some false
    evalDNF ({C} : NormDNF 2) (fun _ => false) = true := by
  decide

/-- Empty restriction has empty `fixedVars`. -/
@[simp] theorem fixedVars_empty {n : ℕ} : fixedVars (emptyRestr : Restriction n) = ∅ := by
  ext i
  simp [fixedVars, emptyRestr]

/-- Fixing a variable updates `fixedVars` by `insert`. -/
@[simp] theorem fixedVars_setVar {n : ℕ} (ρ : Restriction n) (v : Fin n) (b : Bool) :
    fixedVars (setVar ρ v b) = insert v (fixedVars ρ) := by
  ext i
  unfold fixedVars setVar
  rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  by_cases hi : i = v
  · subst hi; simp
  · simp [hi]

/-- Restricting a DNF by `emptyRestr` leaves it unchanged. -/
@[simp] theorem restrictDNF_empty {n : ℕ} (F : NormDNF n) :
    restrictDNF (emptyRestr : Restriction n) F = F := by
  ext C
  simp only [restrictDNF, Finset.mem_image, Finset.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨D, ⟨hDF, _⟩, rfl⟩
    have hDeq : D.restrict (emptyRestr : Restriction n) = D := by
      funext i; simp [Clause.restrict, emptyRestr]
    rwa [hDeq]
  · intro hCF
    have hk : C.killedBy (emptyRestr : Restriction n) = false := by
      by_contra h
      have hkt := Bool.eq_true_of_not_eq_false h
      rcases (Clause.killedBy_eq_true_iff C emptyRestr).mp hkt with ⟨i, b, c, _, hρ, _⟩
      simp [emptyRestr] at hρ
    have hDeq : C.restrict (emptyRestr : Restriction n) = C := by
      funext i; simp [Clause.restrict, emptyRestr]
    exact ⟨C, ⟨hCF, hk⟩, hDeq⟩

/-- Extending a finite coordinate subset `S` to a restriction maximizing `dEpsProb n eps Q`. -/
theorem dEpsProb_exists_extension {n : ℕ} {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps ≤ 1) :
    ∀ (S : Finset (Fin n)) (Q : BoolVec n → Bool),
      ∃ φ : Restriction n, fixedVars φ = S ∧
        dEpsProb n eps Q ≤ dEpsProb n eps (fun x => Q (fillRestr φ x)) := by
  intro S
  induction S using Finset.induction with
  | empty =>
      intro Q
      exact ⟨emptyRestr, by simp [fixedVars, emptyRestr], by simp⟩
  | @insert v S' hv ih =>
      intro Q
      let Q_t : BoolVec n → Bool := fun x => Q (Function.update x v true)
      let Q_f : BoolVec n → Bool := fun x => Q (Function.update x v false)
      have hsp := dEpsProb_split (n := n) eps v Q
      by_cases hcmp : dEpsProb n eps Q_t ≤ dEpsProb n eps Q_f
      · obtain ⟨φ', hfix', hle'⟩ := ih Q_f
        have hnone : φ' v = none := by
          by_contra hsome
          have hmem : v ∈ fixedVars φ' := by
            simp only [fixedVars, Finset.mem_filter, Finset.mem_univ, true_and]
            cases h : φ' v <;> simp_all
          rw [hfix'] at hmem
          exact hv hmem
        refine ⟨setVar φ' v false, ?_, ?_⟩
        · simp [fixedVars_setVar, hfix']
        · calc dEpsProb n eps Q
              = eps * dEpsProb n eps Q_t + (1 - eps) * dEpsProb n eps Q_f := hsp
            _ ≤ eps * dEpsProb n eps Q_f + (1 - eps) * dEpsProb n eps Q_f := by
                have := mul_le_mul_of_nonneg_left hcmp h0
                linarith
            _ = dEpsProb n eps Q_f := by ring
            _ ≤ dEpsProb n eps (fun x => Q_f (fillRestr φ' x)) := hle'
            _ = dEpsProb n eps (fun x => Q (fillRestr (setVar φ' v false) x)) := by
                congr 1; funext x
                simp only [Q_f, fillRestr_setVar_of_none hnone false x]
      · have hcmp' : dEpsProb n eps Q_f ≤ dEpsProb n eps Q_t := le_of_not_ge hcmp
        obtain ⟨φ', hfix', hle'⟩ := ih Q_t
        have hnone : φ' v = none := by
          by_contra hsome
          have hmem : v ∈ fixedVars φ' := by
            simp only [fixedVars, Finset.mem_filter, Finset.mem_univ, true_and]
            cases h : φ' v <;> simp_all
          rw [hfix'] at hmem
          exact hv hmem
        refine ⟨setVar φ' v true, ?_, ?_⟩
        · simp [fixedVars_setVar, hfix']
        · calc dEpsProb n eps Q
              = eps * dEpsProb n eps Q_t + (1 - eps) * dEpsProb n eps Q_f := hsp
            _ ≤ eps * dEpsProb n eps Q_t + (1 - eps) * dEpsProb n eps Q_t := by
                have h10 : 0 ≤ 1 - eps := by linarith
                have := mul_le_mul_of_nonneg_left hcmp' h10
                linarith
            _ = dEpsProb n eps Q_t := by ring
            _ ≤ dEpsProb n eps (fun x => Q_t (fillRestr φ' x)) := hle'
            _ = dEpsProb n eps (fun x => Q (fillRestr (setVar φ' v true) x)) := by
                congr 1; funext x
                simp only [Q_t, fillRestr_setVar_of_none hnone true x]

/-- Single-clause elimination under `D_ε`: if `Q x = false` whenever `x` matches `a` on nonempty
`S`, some restriction `φ` with `fixedVars φ = S` kills the agreement (`∃ i ∈ S, φ i = some (!(a i))`)
and boosts `dEpsProb` by factor `(1 - ∏_{i ∈ S} bernWeight ε (a i))⁻¹`. -/
theorem dEpsProb_elim_clause {n : ℕ} {eps : ℝ} (h0 : 0 ≤ eps) (h1 : eps ≤ 1) (a : BoolVec n) :
    ∀ (S : Finset (Fin n)), S.Nonempty → ∀ (Q : BoolVec n → Bool),
      (∀ x : BoolVec n, (∀ i ∈ S, x i = a i) → Q x = false) →
      ∃ φ : Restriction n, fixedVars φ = S ∧ (∃ i ∈ S, φ i = some (!(a i))) ∧
        dEpsProb n eps Q ≤ (1 - ∏ i ∈ S, bernWeight eps (a i)) *
          dEpsProb n eps (fun x => Q (fillRestr φ x)) := by
  intro S
  induction S using Finset.induction with
  | empty =>
      intro hne _ _
      exact absurd hne Finset.not_nonempty_empty
  | @insert v S' hv ih =>
      intro _ Q hQ
      by_cases hS' : S'.Nonempty
      · let Q_good : BoolVec n → Bool := fun x => Q (Function.update x v (a v))
        let Q_kill : BoolVec n → Bool := fun x => Q (Function.update x v (!(a v)))
        have hQg : ∀ x : BoolVec n, (∀ i ∈ S', x i = a i) → Q_good x = false := by
          intro x hx
          apply hQ
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · simp [Function.update]
          · have hne : i ≠ v := fun heq => hv (heq ▸ hi')
            simp [Function.update, hne, hx i hi']
        obtain ⟨φ1', hfix1', hkill1', hle1'⟩ := ih hS' Q_good hQg
        obtain ⟨φ2', hfix2', hle2'⟩ := dEpsProb_exists_extension h0 h1 S' Q_kill
        have hnone1 : φ1' v = none := by
          by_contra hsome
          have hmem : v ∈ fixedVars φ1' := by
            simp only [fixedVars, Finset.mem_filter, Finset.mem_univ, true_and]
            cases h : φ1' v <;> simp_all
          rw [hfix1'] at hmem; exact hv hmem
        have hnone2 : φ2' v = none := by
          by_contra hsome
          have hmem : v ∈ fixedVars φ2' := by
            simp only [fixedVars, Finset.mem_filter, Finset.mem_univ, true_and]
            cases h : φ2' v <;> simp_all
          rw [hfix2'] at hmem; exact hv hmem
        let φ1 := setVar φ1' v (a v)
        let φ2 := setVar φ2' v (!(a v))
        have hφ1_fix : fixedVars φ1 = insert v S' := by simp [φ1, fixedVars_setVar, hfix1']
        have hφ2_fix : fixedVars φ2 = insert v S' := by simp [φ2, fixedVars_setVar, hfix2']
        have hφ1_kill : ∃ i ∈ insert v S', φ1 i = some (!(a i)) := by
          rcases hkill1' with ⟨i, hiS', hiφ⟩
          have hiv : i ≠ v := fun heq => hv (heq ▸ hiS')
          exact ⟨i, Finset.mem_insert_of_mem hiS', by simp [φ1, setVar, hiv, hiφ]⟩
        have hφ2_kill : ∃ i ∈ insert v S', φ2 i = some (!(a i)) :=
          ⟨v, Finset.mem_insert_self v S', by simp [φ2, setVar]⟩
        have heq1 : dEpsProb n eps (fun x => Q_good (fillRestr φ1' x)) =
            dEpsProb n eps (fun x => Q (fillRestr φ1 x)) := by
          congr 1; funext x; simp only [Q_good, φ1, fillRestr_setVar_of_none hnone1 (a v) x]
        have heq2 : dEpsProb n eps (fun x => Q_kill (fillRestr φ2' x)) =
            dEpsProb n eps (fun x => Q (fillRestr φ2 x)) := by
          congr 1; funext x; simp only [Q_kill, φ2, fillRestr_setVar_of_none hnone2 (!(a v)) x]
        rw [heq1] at hle1'
        rw [heq2] at hle2'
        have hsplit : dEpsProb n eps Q =
            bernWeight eps (a v) * dEpsProb n eps Q_good +
            bernWeight eps (!(a v)) * dEpsProb n eps Q_kill := by
          cases hav : a v
          · simp [bernWeight, Q_good, Q_kill, hav, dEpsProb_split (n := n) eps v Q]; ring
          · simp [bernWeight, Q_good, Q_kill, hav, dEpsProb_split (n := n) eps v Q]
        have hwv0 : 0 ≤ bernWeight eps (a v) := bernWeight_nonneg h0 h1 (a v)
        have hwnv0 : 0 ≤ bernWeight eps (!(a v)) := bernWeight_nonneg h0 h1 (!(a v))
        have hwnv_eq : bernWeight eps (!(a v)) = 1 - bernWeight eps (a v) := by
          cases a v <;> simp [bernWeight]
        have hprod : (∏ i ∈ insert v S', bernWeight eps (a i)) =
            bernWeight eps (a v) * ∏ i ∈ S', bernWeight eps (a i) :=
          Finset.prod_insert hv
        by_cases hM : dEpsProb n eps (fun x => Q (fillRestr φ1 x)) ≤
            dEpsProb n eps (fun x => Q (fillRestr φ2 x))
        · refine ⟨φ2, hφ2_fix, hφ2_kill, ?_⟩
          have h1S : 0 ≤ 1 - ∏ i ∈ S', bernWeight eps (a i) := by
            have hle_one : ∀ T : Finset (Fin n), (∏ i ∈ T, bernWeight eps (a i)) ≤ 1 := by
              intro T
              induction T using Finset.induction with
              | empty => simp
              | @insert u T' hu ihT =>
                  rw [Finset.prod_insert hu]
                  have hu0 : 0 ≤ bernWeight eps (a u) := bernWeight_nonneg h0 h1 (a u)
                  have hu1 : bernWeight eps (a u) ≤ 1 := by
                    cases a u <;> simp [bernWeight] <;> linarith
                  have hT0 : 0 ≤ ∏ i ∈ T', bernWeight eps (a i) :=
                    Finset.prod_nonneg fun i _ => bernWeight_nonneg h0 h1 (a i)
                  nlinarith
            linarith [hle_one S']
          have hstep1 : dEpsProb n eps Q_good ≤
              (1 - ∏ i ∈ S', bernWeight eps (a i)) * dEpsProb n eps (fun x => Q (fillRestr φ2 x)) :=
            hle1'.trans (mul_le_mul_of_nonneg_left hM h1S)
          have h1mv : 0 ≤ 1 - bernWeight eps (a v) := by rw [← hwnv_eq]; exact hwnv0
          calc dEpsProb n eps Q
              = bernWeight eps (a v) * dEpsProb n eps Q_good +
                (1 - bernWeight eps (a v)) * dEpsProb n eps Q_kill := by rw [hsplit, hwnv_eq]
            _ ≤ bernWeight eps (a v) *
                  ((1 - ∏ i ∈ S', bernWeight eps (a i)) *
                    dEpsProb n eps (fun x => Q (fillRestr φ2 x))) +
                (1 - bernWeight eps (a v)) * dEpsProb n eps (fun x => Q (fillRestr φ2 x)) := by
                  gcongr
            _ = (1 - ∏ i ∈ insert v S', bernWeight eps (a i)) *
                  dEpsProb n eps (fun x => Q (fillRestr φ2 x)) := by
                  rw [hprod]; ring
        · have hM' : dEpsProb n eps (fun x => Q (fillRestr φ2 x)) ≤
              dEpsProb n eps (fun x => Q (fillRestr φ1 x)) := le_of_not_ge hM
          refine ⟨φ1, hφ1_fix, hφ1_kill, ?_⟩
          have hstep2 : dEpsProb n eps Q_kill ≤ dEpsProb n eps (fun x => Q (fillRestr φ1 x)) :=
            hle2'.trans hM'
          have h1mv : 0 ≤ 1 - bernWeight eps (a v) := by rw [← hwnv_eq]; exact hwnv0
          calc dEpsProb n eps Q
              = bernWeight eps (a v) * dEpsProb n eps Q_good +
                (1 - bernWeight eps (a v)) * dEpsProb n eps Q_kill := by rw [hsplit, hwnv_eq]
            _ ≤ bernWeight eps (a v) *
                  ((1 - ∏ i ∈ S', bernWeight eps (a i)) *
                    dEpsProb n eps (fun x => Q (fillRestr φ1 x))) +
                (1 - bernWeight eps (a v)) * dEpsProb n eps (fun x => Q (fillRestr φ1 x)) := by
                  gcongr
            _ = (1 - ∏ i ∈ insert v S', bernWeight eps (a i)) *
                  dEpsProb n eps (fun x => Q (fillRestr φ1 x)) := by
                  rw [hprod]; ring
      · have hS_empty : S' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS'
        subst hS_empty
        let φ := setVar (emptyRestr : Restriction n) v (!(a v))
        refine ⟨φ, by simp [φ, fixedVars_setVar],
          ⟨v, Finset.mem_insert_self v ∅, by simp [φ, setVar]⟩, ?_⟩
        have hzero : ∀ x : BoolVec n, Q (Function.update x v (a v)) = false := by
          intro x
          apply hQ
          intro i hi
          have hiv : i = v := Finset.mem_singleton.mp (by simpa using hi)
          subst hiv
          simp [Function.update]
        have hsp := dEpsProb_split (n := n) eps v Q
        have hfill : (fun x => Q (Function.update x v (!(a v)))) =
            fun x => Q (fillRestr φ x) := by
          funext x; rw [fillRestr_single]
        simp only [Finset.prod_insert (Finset.notMem_empty v), Finset.prod_empty, mul_one, ← hfill]
        cases hav : a v
        · have h0_prob : dEpsProb n eps (fun x => Q (Function.update x v false)) = 0 := by
            unfold dEpsProb; simp [hav ▸ hzero]
          rw [hsp, h0_prob]
          simp only [bernWeight, Bool.false_eq_true, ↓reduceIte]
          ring_nf; exact le_rfl
        · have h0_prob : dEpsProb n eps (fun x => Q (Function.update x v true)) = 0 := by
            unfold dEpsProb; simp [hav ▸ hzero]
          rw [hsp, h0_prob]
          simp only [bernWeight, ↓reduceIte]
          ring_nf; exact le_rfl

/-- Single greedy step at width `w` (`1 ≤ w`): killing one width-`w` clause `C ∈ F ⊆ G` boosts
`Pr[G(D_ε) = 0]` by `exp(ε^w)` while fixing `w` variables. -/
theorem greedy_elim_single_clause {n : ℕ} {eps : ℝ} (heps0 : 0 ≤ eps) (heps_half : eps ≤ 1 / 2)
    {F G : NormDNF n} (hFG : F ⊆ G) {C : Clause n} (hCF : C ∈ F) (hCw : 1 ≤ C.width) :
    ∃ φ : Restriction n,
      fixedVars φ = C.vars ∧
      restrSize φ = C.width ∧
      C.killedBy φ = true ∧
      Real.exp (eps ^ C.width) * dEpsProb n eps (fun x => !(evalDNF G x)) ≤
        dEpsProb n eps (fun x => !(evalDNF (restrictDNF φ G) x)) ∧
      dEpsProb n eps (fun x => !(evalDNF G x)) ≤
        dEpsProb n eps (fun x => !(evalDNF (restrictDNF φ G) x)) := by
  have heps1 : eps ≤ 1 := by linarith
  let a : BoolVec n := fun i => (C i).getD false
  have hS_ne : C.vars.Nonempty := Finset.card_pos.mp hCw
  have hfalse : ∀ x : BoolVec n, (∀ i ∈ C.vars, x i = a i) → (!(evalDNF G x)) = false := by
    intro x hx
    have hCx : C.eval x = true := by
      rw [Clause.eval_eq_true_iff]
      intro i b hCi
      have hi : i ∈ C.vars := by simp [Clause.vars, hCi]
      have hxi := hx i hi
      simp [a, hCi] at hxi
      exact hxi
    have hGx : evalDNF G x = true := (evalDNF_eq_true_iff G x).mpr ⟨C, hFG hCF, hCx⟩
    simp [hGx]
  obtain ⟨φ, hfix, hkill, hle⟩ :=
    dEpsProb_elim_clause heps0 heps1 a C.vars hS_ne (fun x => !(evalDNF G x)) hfalse
  have heval : (fun x => !(evalDNF G (fillRestr φ x))) =
      fun x => !(evalDNF (restrictDNF φ G) x) := by
    funext x; rw [evalDNF_restrictDNF]
  rw [heval] at hle
  have hprod_ge : eps ^ C.width ≤ ∏ i ∈ C.vars, bernWeight eps (a i) := by
    calc eps ^ C.width = ∏ _i ∈ C.vars, eps := by rw [Finset.prod_const, Clause.width]
      _ ≤ ∏ i ∈ C.vars, bernWeight eps (a i) := by
          gcongr with i _
          cases a i <;> simp [bernWeight]
          linarith
  have hprob_nonneg : 0 ≤ dEpsProb n eps (fun x => !(evalDNF (restrictDNF φ G) x)) :=
    (dEpsProb_bounds heps0 heps1 _).1
  have h1m_le : 1 - ∏ i ∈ C.vars, bernWeight eps (a i) ≤ 1 - eps ^ C.width := by linarith
  have hexp_bound : 1 - eps ^ C.width ≤ Real.exp (-eps ^ C.width) := by
    have := Real.add_one_le_exp (-eps ^ C.width)
    linarith
  have hmul_exp : dEpsProb n eps (fun x => !(evalDNF G x)) ≤
      Real.exp (-eps ^ C.width) * dEpsProb n eps (fun x => !(evalDNF (restrictDNF φ G) x)) :=
    hle.trans (mul_le_mul_of_nonneg_right (h1m_le.trans hexp_bound) hprob_nonneg)
  have hboost : Real.exp (eps ^ C.width) * dEpsProb n eps (fun x => !(evalDNF G x)) ≤
      dEpsProb n eps (fun x => !(evalDNF (restrictDNF φ G) x)) := by
    have hexp_pos : 0 < Real.exp (eps ^ C.width) := Real.exp_pos _
    calc Real.exp (eps ^ C.width) * dEpsProb n eps (fun x => !(evalDNF G x))
        ≤ Real.exp (eps ^ C.width) *
            (Real.exp (-eps ^ C.width) * dEpsProb n eps (fun x => !(evalDNF (restrictDNF φ G) x))) :=
          mul_le_mul_of_nonneg_left hmul_exp hexp_pos.le
      _ = (Real.exp (eps ^ C.width) * Real.exp (-eps ^ C.width)) *
            dEpsProb n eps (fun x => !(evalDNF (restrictDNF φ G) x)) := by ring
      _ = dEpsProb n eps (fun x => !(evalDNF (restrictDNF φ G) x)) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hmono : dEpsProb n eps (fun x => !(evalDNF G x)) ≤
      dEpsProb n eps (fun x => !(evalDNF (restrictDNF φ G) x)) := by
    have hone : (1 : ℝ) ≤ Real.exp (eps ^ C.width) := by
      have := Real.add_one_le_exp (eps ^ C.width)
      have hp : 0 ≤ eps ^ C.width := pow_nonneg heps0 _
      linarith
    have hgn : 0 ≤ dEpsProb n eps (fun x => !(evalDNF G x)) :=
      (dEpsProb_bounds heps0 heps1 _).1
    calc dEpsProb n eps (fun x => !(evalDNF G x))
        = 1 * dEpsProb n eps (fun x => !(evalDNF G x)) := (one_mul _).symm
      _ ≤ Real.exp (eps ^ C.width) * dEpsProb n eps (fun x => !(evalDNF G x)) :=
          mul_le_mul_of_nonneg_right hone hgn
      _ ≤ dEpsProb n eps (fun x => !(evalDNF (restrictDNF φ G) x)) := hboost
  have hCkilled : C.killedBy φ = true := by
    rw [Clause.killedBy_eq_true_iff]
    rcases hkill with ⟨i, hi, hiφ⟩
    have hCi_some : (C i).isSome = true := by
      simp only [Clause.vars, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hCi_some
    refine ⟨i, b, !(a i), hb, hiφ, ?_⟩
    simp [a, hb]
  refine ⟨φ, hfix, ?_, hCkilled, hboost, hmono⟩
  unfold restrSize Clause.width
  rw [hfix]

/-- Composition of zero-only restrictions remains zero-only. -/
theorem isZeroOnlyRestr_compose {n : ℕ} {ρ σ : Restriction n}
    (hρ : IsZeroOnlyRestr ρ) (hσ : IsZeroOnlyRestr σ) : IsZeroOnlyRestr (composeRestr ρ σ) := by
  intro i
  unfold composeRestr
  cases h : ρ i with
  | some b =>
      have hri := hρ i
      rw [h] at hri
      exact hri
  | none => exact hσ i

/-- Variable-eliminating small-clause elimination (`[Cook20-E2]`): eliminates ALL clauses of
current width `≤ w` (including clauses that shrink during earlier greedy steps). -/
theorem greedy_elim_all_small_by_vars {n : ℕ} {eps : ℝ} (heps0 : 0 < eps)
    (heps_half : eps ≤ 1 / 2) (w : ℕ) (hw : 1 ≤ w) :
    ∀ k : ℕ, ∀ (G : NormDNF n) (E : ℝ),
      0 ≤ E →
      (G.biUnion Clause.vars).card ≤ k →
      Real.exp (-E) ≤ dEpsProb n eps (fun x => !(evalDNF G x)) →
      ∃ ρ : Restriction n,
        (eps ^ w / (w : ℝ) ^ 2) * (restrSize ρ : ℝ) ≤ E ∧
        (∀ C ∈ restrictDNF ρ G, w < C.width) ∧
        dEpsProb n eps (fun x => !(evalDNF G x)) ≤
          dEpsProb n eps (fun x => !(evalDNF (restrictDNF ρ G) x)) := by
  intro k
  induction k with
  | zero =>
      intro G E hE hcard hprob
      have hG_empty : G = ∅ := by
        by_contra hne
        rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨C, hCG⟩
        have hCv : C.vars = ∅ := by
          have hsub : C.vars ⊆ G.biUnion Clause.vars := Finset.subset_biUnion_of_mem _ hCG
          rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)] at hsub
          exact Finset.subset_empty.mp hsub
        have hCall : ∀ x : BoolVec n, C.eval x = true := by
          intro x; rw [Clause.eval_eq_true_iff]
          intro i b hCi
          have hi : i ∈ C.vars := by simp [Clause.vars, hCi]
          rw [hCv] at hi; exact absurd hi (Finset.notMem_empty _)
        have hGall : ∀ x : BoolVec n, evalDNF G x = true := fun x =>
          (evalDNF_eq_true_iff G x).mpr ⟨C, hCG, hCall x⟩
        have hprob0 : dEpsProb n eps (fun x => !(evalDNF G x)) = 0 := by
          unfold dEpsProb; simp [hGall]
        rw [hprob0] at hprob
        exact absurd hprob (not_le_of_gt (Real.exp_pos _))
      subst hG_empty
      exact ⟨emptyRestr, by simpa using hE, fun C hC => by simp at hC, by simp⟩
  | succ k ih =>
      intro G E hE hcard hprob
      by_cases hall : ∀ C ∈ G, w < C.width
      · exact ⟨emptyRestr, by simpa using hE, fun C hC => hall C (by simpa using hC), by simp⟩
      · push Not at hall
        rcases hall with ⟨C, hCG, hCw_le⟩
        have hCw1 : 1 ≤ C.width := by
          by_contra h0
          have hw0 : C.width = 0 := by omega
          have hCall : ∀ x : BoolVec n, C.eval x = true := by
            intro x; rw [Clause.eval_eq_true_iff]
            intro i b hCi
            have hi : i ∈ C.vars := by simp [Clause.vars, hCi]
            rw [Finset.card_eq_zero.mp hw0] at hi
            exact absurd hi (Finset.notMem_empty _)
          have hGall : ∀ x : BoolVec n, evalDNF G x = true := fun x =>
            (evalDNF_eq_true_iff G x).mpr ⟨C, hCG, hCall x⟩
          have hprob0 : dEpsProb n eps (fun x => !(evalDNF G x)) = 0 := by
            unfold dEpsProb; simp [hGall]
          rw [hprob0] at hprob
          exact absurd hprob (not_le_of_gt (Real.exp_pos _))
        obtain ⟨φ, hφ_fix, hφ_sz, _, hboost, hmono⟩ :=
          greedy_elim_single_clause heps0.le heps_half Subset.rfl hCG hCw1
        have heps1 : eps ≤ 1 := by linarith
        have hGφ_le_one : dEpsProb n eps (fun x => !(evalDNF (restrictDNF φ G) x)) ≤ 1 :=
          (dEpsProb_bounds heps0.le heps1 _).2
        have hE'0 : 0 ≤ E - eps ^ C.width := by
          have hexp_le : Real.exp (eps ^ C.width - E) ≤ 1 := by
            calc Real.exp (eps ^ C.width - E)
                = Real.exp (eps ^ C.width) * Real.exp (-E) := by
                    rw [← Real.exp_add, sub_eq_add_neg]
              _ ≤ Real.exp (eps ^ C.width) * dEpsProb n eps (fun x => !(evalDNF G x)) :=
                  mul_le_mul_of_nonneg_left hprob (Real.exp_pos _).le
              _ ≤ dEpsProb n eps (fun x => !(evalDNF (restrictDNF φ G) x)) := hboost
              _ ≤ 1 := hGφ_le_one
          linarith [Real.exp_le_one_iff.mp hexp_le]
        have hprob' : Real.exp (-(E - eps ^ C.width)) ≤
            dEpsProb n eps (fun x => !(evalDNF (restrictDNF φ G) x)) := by
          calc Real.exp (-(E - eps ^ C.width))
              = Real.exp (eps ^ C.width) * Real.exp (-E) := by
                  rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (eps ^ C.width) * dEpsProb n eps (fun x => !(evalDNF G x)) :=
                mul_le_mul_of_nonneg_left hprob (Real.exp_pos _).le
            _ ≤ dEpsProb n eps (fun x => !(evalDNF (restrictDNF φ G) x)) := hboost
        have hsub_lt : ((restrictDNF φ G).biUnion Clause.vars).card ≤ k := by
          have hsub : (restrictDNF φ G).biUnion Clause.vars ⊆ G.biUnion Clause.vars := by
            intro i hi
            rw [Finset.mem_biUnion] at hi ⊢
            rcases hi with ⟨D', hD', hiD'⟩
            simp only [restrictDNF, Finset.mem_image, Finset.mem_filter] at hD'
            rcases hD' with ⟨D, ⟨hDG, _⟩, rfl⟩
            refine ⟨D, hDG, ?_⟩
            have hiD'' : ((D.restrict φ) i).isSome = true := (Finset.mem_filter.mp hiD').2
            simp only [Clause.vars, Finset.mem_filter, Finset.mem_univ, true_and]
            unfold Clause.restrict at hiD''
            by_cases hs : (φ i).isSome <;> simp_all
          have hne_sub : (restrictDNF φ G).biUnion Clause.vars ⊂ G.biUnion Clause.vars := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨hsub, ?_⟩
            intro heq
            rcases Finset.card_pos.mp hCw1 with ⟨v, hvC⟩
            have hvG : v ∈ (restrictDNF φ G).biUnion Clause.vars := by
              rw [heq]; exact Finset.mem_biUnion.mpr ⟨C, hCG, hvC⟩
            rw [Finset.mem_biUnion] at hvG
            rcases hvG with ⟨D', hD', hvD'⟩
            simp only [restrictDNF, Finset.mem_image, Finset.mem_filter] at hD'
            rcases hD' with ⟨D, _, rfl⟩
            have hv_free := Clause.restrict_vars_subset_freeVars φ D hvD'
            have hv_fix : v ∈ fixedVars φ := by rw [hφ_fix]; exact hvC
            simp only [fixedVars, freeVars, Finset.mem_filter, Finset.mem_univ, true_and] at hv_fix hv_free
            cases h : φ v <;> simp [h] at hv_fix hv_free
          have hlt := Finset.card_lt_card hne_sub
          omega
        obtain ⟨ρ', hE', hwide', hmono'⟩ := ih (restrictDNF φ G) (E - eps ^ C.width) hE'0 hsub_lt hprob'
        refine ⟨composeRestr φ ρ', ?_, ?_, ?_⟩
        · have hw2_pos : (0 : ℝ) < (w : ℝ) ^ 2 := by positivity
          have hCw_div : (C.width : ℝ) / (w : ℝ) ^ 2 ≤ 1 := by
            have hCw_le_r : (C.width : ℝ) ≤ (w : ℝ) := by exact_mod_cast hCw_le
            have hw1_r : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
            have hw_le_sq : (w : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith
            exact (div_le_one hw2_pos).mpr (hCw_le_r.trans hw_le_sq)
          have heps_pow : eps ^ w ≤ eps ^ C.width :=
            pow_le_pow_of_le_one heps0.le heps1 hCw_le
          have hstep : (eps ^ w / (w : ℝ) ^ 2) * (C.width : ℝ) ≤ eps ^ C.width := by
            calc (eps ^ w / (w : ℝ) ^ 2) * (C.width : ℝ)
                = eps ^ w * ((C.width : ℝ) / (w : ℝ) ^ 2) := by ring
              _ ≤ eps ^ w * 1 := mul_le_mul_of_nonneg_left hCw_div (pow_nonneg heps0.le w)
              _ ≤ eps ^ C.width := by linarith
          have hsz_sum : (restrSize (composeRestr φ ρ') : ℝ) ≤
              (C.width : ℝ) + (restrSize ρ' : ℝ) := by
            have h1 := restrSize_composeRestr_le φ ρ'
            rw [hφ_sz] at h1
            exact_mod_cast h1
          have hcoeff : 0 ≤ eps ^ w / (w : ℝ) ^ 2 := by positivity
          calc (eps ^ w / (w : ℝ) ^ 2) * (restrSize (composeRestr φ ρ') : ℝ)
              ≤ (eps ^ w / (w : ℝ) ^ 2) * ((C.width : ℝ) + (restrSize ρ' : ℝ)) :=
                mul_le_mul_of_nonneg_left hsz_sum hcoeff
            _ = (eps ^ w / (w : ℝ) ^ 2) * (C.width : ℝ) +
                (eps ^ w / (w : ℝ) ^ 2) * (restrSize ρ' : ℝ) := by ring
            _ ≤ eps ^ C.width + (E - eps ^ C.width) := by linarith
            _ = E := by ring
        · rw [← restrictDNF_composeRestr]; exact hwide'
        · rw [← restrictDNF_composeRestr]; exact hmono.trans hmono'

/-- **Repaired `Lemma 13` (General Normalized DNF Clause Elimination, `[Cook20-E1]`):**
For any normalized DNFs `F ⊆ G` with `HasWidthLe F w`, `0 < ε ≤ 1/2`, and `M ≥ 0`: if
`Pr[G(D_ε) = 0] ≥ exp(-ε^w * M / (max w 1)^2)`, then there exists a restriction `ρ` with
`restrSize ρ ≤ M` such that `F ↾ ρ = ∅` and `Pr[(G ↾ ρ)(D_ε) = 0] ≥ Pr[G(D_ε) = 0]`. -/
theorem lemma13_greedy_elim {n : ℕ} {eps : ℝ} (heps0 : 0 < eps) (heps_half : eps ≤ 1 / 2)
    (w : ℕ) (F G : NormDNF n) (M : ℝ) (hM : 0 ≤ M) (hFw : HasWidthLe F w) (hFG : F ⊆ G)
    (hprob : Real.exp (-eps ^ w * M / (max (w : ℝ) 1) ^ 2) ≤
      dEpsProb n eps (fun x => !(evalDNF G x))) :
    ∃ ρ : Restriction n,
      (restrSize ρ : ℝ) ≤ M ∧
      restrictDNF ρ F = ∅ ∧
      dEpsProb n eps (fun x => !(evalDNF G x)) ≤
        dEpsProb n eps (fun x => !(evalDNF (restrictDNF ρ G) x)) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have hF_empty : F = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨C, hCF⟩
      have hCw : C.width = 0 := Nat.eq_zero_of_le_zero (hFw C hCF)
      have hCall : ∀ x : BoolVec n, C.eval x = true := by
        intro x; rw [Clause.eval_eq_true_iff]
        intro i b hCi
        have hi : i ∈ C.vars := by simp [Clause.vars, hCi]
        rw [Finset.card_eq_zero.mp hCw] at hi; exact absurd hi (Finset.notMem_empty _)
      have hGall : ∀ x : BoolVec n, evalDNF G x = true := fun x =>
        (evalDNF_eq_true_iff G x).mpr ⟨C, hFG hCF, hCall x⟩
      have hprob0 : dEpsProb n eps (fun x => !(evalDNF G x)) = 0 := by
        unfold dEpsProb; simp [hGall]
      rw [hprob0] at hprob
      exact absurd hprob (not_le_of_gt (Real.exp_pos _))
    subst hF_empty
    exact ⟨emptyRestr, by simp [hM], by simp, by simp⟩
  · have hmax : max (w : ℝ) 1 = (w : ℝ) := max_eq_left (by exact_mod_cast hw)
    rw [hmax] at hprob
    let E := eps ^ w * M / (w : ℝ) ^ 2
    have hE0 : 0 ≤ E := by positivity
    have hprobE : Real.exp (-E) ≤ dEpsProb n eps (fun x => !(evalDNF G x)) := by
      simpa [E, neg_mul, neg_div] using hprob
    obtain ⟨ρ, hρE, hwide, hmono⟩ :=
      greedy_elim_all_small_by_vars heps0 heps_half w hw (G.biUnion Clause.vars).card
        G E hE0 le_rfl hprobE
    have hF_empty : restrictDNF ρ F = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨C, hCF⟩
      have hgt := hwide C (restrictDNF_subset ρ hFG hCF)
      have hle := hasWidthLe_restrictDNF ρ hFw C hCF
      omega
    have hcoeff_pos : 0 < eps ^ w / (w : ℝ) ^ 2 := by positivity
    have hmul : (eps ^ w / (w : ℝ) ^ 2) * (restrSize ρ : ℝ) ≤
        (eps ^ w / (w : ℝ) ^ 2) * M := by
      have : (eps ^ w / (w : ℝ) ^ 2) * M = E := by dsimp [E]; ring
      linarith
    exact ⟨ρ, (mul_le_mul_iff_of_pos_left hcoeff_pos).mp hmul, hF_empty, hmono⟩

/-- **`Lemma 13` (Monotone Zero-Only Variant, `[Cook20-E3]`):**
When `G` is a monotone DNF, the restriction `ρ` in `Lemma 13` can be taken strictly zero-only. -/
theorem lemma13_monotone_zero_only {n : ℕ} {eps : ℝ} (heps0 : 0 < eps) (heps_half : eps ≤ 1 / 2)
    (w : ℕ) {F G : NormDNF n} {M : ℝ} (hG : IsMonotoneDNF G) (hM : 0 ≤ M)
    (hFw : HasWidthLe F w) (hFG : F ⊆ G)
    (hprob : Real.exp (-eps ^ w * M / (max (w : ℝ) 1) ^ 2) ≤
      dEpsProb n eps (fun x => !(evalDNF G x))) :
    ∃ ρ : Restriction n,
      IsZeroOnlyRestr ρ ∧
      (restrSize ρ : ℝ) ≤ M ∧
      restrictDNF ρ F = ∅ ∧
      dEpsProb n eps (fun x => !(evalDNF G x)) ≤
        dEpsProb n eps (fun x => !(evalDNF (restrictDNF ρ G) x)) := by
  obtain ⟨ρ, hsz, hemp, hmono⟩ := lemma13_greedy_elim heps0 heps_half w F G M hM hFw hFG hprob
  let τ := clampZeroRestr ρ
  obtain ⟨hτ_zero, hτ_sz⟩ := clampZeroRestr_spec ρ
  have hFτ_empty : restrictDNF τ F = ∅ := by
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨C', hC'⟩
    simp only [restrictDNF, Finset.mem_image, Finset.mem_filter, Bool.not_eq_true'] at hC'
    rcases hC' with ⟨C, ⟨hCF, hkτ⟩, _⟩
    have hC_mono : C.IsMonotone := hG C (hFG hCF)
    have hnot_killed : C.killedBy ρ = false := by
      by_contra hk
      have hkt := Bool.eq_true_of_not_eq_false hk
      rcases (Clause.killedBy_eq_true_iff C ρ).mp hkt with ⟨i, b, c, hCi, hρi, hbc⟩
      have hb_true : b = true := by
        cases b with
        | false => exact absurd hCi (hC_mono i)
        | true => rfl
      have hkτ_true : C.killedBy τ = true := by
        rw [Clause.killedBy_eq_true_iff]
        exact ⟨i, true, false, hb_true ▸ hCi, by simp [τ, clampZeroRestr, hρi], by decide⟩
      simp [hkτ_true] at hkτ
    have hmem_ρ : C.restrict ρ ∈ restrictDNF ρ F := by
      simp only [restrictDNF, Finset.mem_image, Finset.mem_filter, Bool.not_eq_true']
      exact ⟨C, ⟨hCF, hnot_killed⟩, rfl⟩
    rw [hemp] at hmem_ρ
    exact Finset.notMem_empty _ hmem_ρ
  have hprob_mono : dEpsProb n eps (fun x => !(evalDNF (restrictDNF ρ G) x)) ≤
      dEpsProb n eps (fun x => !(evalDNF (restrictDNF τ G) x)) := by
    apply dEpsProb_mono heps0.le (by linarith)
    intro x hx
    rw [evalDNF_restrictDNF] at hx ⊢
    by_contra hnot
    have htrue : evalDNF G (fillRestr τ x) = true := by
      cases hval : evalDNF G (fillRestr τ x) <;> simp_all
    have htrue_ρ := evalDNF_monotone hG (fillRestr_clampZero_le ρ x) htrue
    simp [htrue_ρ] at hx
  exact ⟨τ, hτ_zero, by rw [hτ_sz]; exact hsz, hFτ_empty, hmono.trans hprob_mono⟩

end GreedyElimination

end PNP.C20SmallClauseAndGreedyElimCore
