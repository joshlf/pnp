/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PudlakCuttingPlanesLowerBound
import PNP.BussFregePHPPolyProof

/-!
# Semantic vs. Syntactic Cutting Planes (`CP ⊊_p SemCP`) & Monotone Real Interpolation

This module formalizes Filmus, Hrubeš, and Lauria (*Proc. 33rd STACS*, LIPIcs Vol. 47,
35:1–35:13, 2016) on the power and limitations of Semantic Cutting Planes (`SemCP`):

## Main Results

1. **Semantic Cutting Planes (`SemCPStep`, `SemCPProof`, `semanticCPSystem`):**
   - Formalizes both CNF-level semantic refutations (`SemCPProof`, packaged as `semanticCPSystem`)
     and inequality-system refutations (`SemCPLineqProof`, `SyntacticCPLineqProof`).
   - Proves soundness (`semCP_sound`, `semCPLineq_sound`) and polynomial simulation of
     syntactic Cutting Planes (`semCP_p_simulates_cp`).

2. **Monotone Real Feasible Interpolation & `Clique–Coloring` Lower Bound for `SemCP`
   (FHL16 Claim 6, Theorem 3, Corollary 5):**
   - Generalizes Pudlák's monotone real feasible interpolation to **arbitrary** 2-premise
     semantic Cutting Planes proofs over split inequality systems `SplitCPLineqs nA nB nZ`
     (`semCP_extracts_monotone_real_interpolant_ineqs`, `semCP_extracts_monotone_real_interpolant`).
   - Constructs an explicit `MonotoneRealCircuit nZ` of size `≤ max 1 (maxZNonzero L.ineqsA) * π.size + 1`
     and deduces unconditional `2 ^ Ω(n ^ (1/8))` and superpolynomial `SemCP` lower bounds on
     `cliqueColoringSplitCNF` (`semCP_clique_coloring_exp_lb`, `semCP_clique_coloring_superpoly_lb`).

3. **Proof Composition, Reindexing & Linear Equations in `SemCP` (FHL16 Proposition 7):**
   - Exposes reusable syntactic/semantic proof composition (`cpLineqCompose`, `semCPCompose`),
     CNF/inequality equivalence (`cpProofToLineqProof`, `lineqProofToCPProof`), and variable
     reindexing (`cpReindex`, `semCP_reindex`).
   - Shows that any unsatisfiable system of `m` integer linear equations admits an `O(m)`-line
     `SemCPLineqProof` by exponential-weight aggregation `M = 1 + max_j (|b_j| + ∑_i |a_{j,i}|)`
     (`unsat_linEqs_semCP_linear`), with polynomial-bit-length coefficients
     (`aggLinEq_coeff_and_rhs_bound`) and single-equation refutation (`aggLinEq_semCP_single_eq`).

4. *(Continued in `PNP.SemanticVsSyntacticCPSeparation`: FHL16 Proposition 8 slack elimination
   and Sections 4.2 & 5 — `fhl16T`/`S`/`F`, Claim 11, Lemmas 9–10, Theorem 12 `CP ⊊_p SemCP`,
   Corollary 13 single-equation separation, and `k`-ary `KSemCPProof` / Open Problems 14–16.)*

## References

- Yuval Filmus, Pavel Hrubeš, and Massimo Lauria, *Semantic versus syntactic cutting planes*,
  in Proc. 33rd STACS, LIPIcs Vol. 47, pp. 35:1–35:13, 2016.
- Pavel Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone computations*,
  Journal of Symbolic Logic 62(3):981–998, 1997.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SemanticVsSyntacticCuttingPlanes

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakCuttingPlanesLowerBound
open PNP.BussFregePHP
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Semantic Cutting Planes (`SemCPStep`, `SemCPProof`, `semanticCPSystem`) -/

private theorem intSum_nonneg_local {α : Type} {l : List α} {f : α → Int}
    (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ intSum l f := by
  induction l with
  | nil => simp only [intSum_nil, Int.le_refl]
  | cons a xs ih =>
      rw [intSum_cons]
      have ha := h a List.mem_cons_self
      have hxs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      omega

private theorem intSum_le_local {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ a ∈ l, f a ≤ g a) : intSum l f ≤ intSum l g := by
  induction l with
  | nil => simp only [intSum_nil, Int.le_refl]
  | cons a xs ih =>
      rw [intSum_cons, intSum_cons]
      exact Int.add_le_add (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem intSum_zero_local {α : Type} {l : List α} {f : α → Int}
    (h : ∀ a ∈ l, f a = 0) : intSum l f = 0 := by
  have hz : intSum l (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
  rw [← hz]
  exact intSum_congr h

private theorem intSum_single_local {α : Type} {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) {f : α → Int} (hz : ∀ w ∈ l, w ≠ a → f w = 0) :
    intSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      rw [intSum_cons]
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | hmem
      · have hxs := intSum_zero_local (l := xs) (f := f) fun w hw =>
          hz w (List.mem_cons_of_mem _ hw) (fun heq => hnot (heq ▸ hw))
        rw [hxs, Int.add_zero]
      · have hx0 := hz x List.mem_cons_self (fun heq => hnot (heq ▸ hmem))
        rw [hx0, Int.zero_add, ih hnd' hmem (fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne)]

private theorem list_getD_append_eq {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Negate a linear inequality `∑ c_i x_i ≥ rhs` into `∑ (-c_i) x_i ≥ -rhs` (so `l` and
`cpNegate l` together encode the equation `∑ c_i x_i = rhs`). -/
def cpNegate {n : Nat} (l : CPLineq n) : CPLineq n :=
  ⟨fun v => -l.coeffs v, -l.rhs⟩

/-- Evaluation of `(cpNegate l).lhs a` equals `-(l.lhs a)`. -/
@[simp] theorem cpNegate_lhs {n : Nat} (l : CPLineq n) (a : Assignment n) :
    (cpNegate l).lhs a = -(l.lhs a) := by
  dsimp only [CPLineq.lhs, cpNegate]
  rw [← intSum_neg]
  exact intSum_congr fun v _ => by cases a v <;> rfl

/-- Assignment `a` satisfies both `l` and `cpNegate l` iff `l.lhs a = l.rhs`. -/
theorem cpLineq_eval_and_negate_iff {n : Nat} (l : CPLineq n) (a : Assignment n) :
    (l.eval a = true ∧ (cpNegate l).eval a = true) ↔ l.lhs a = l.rhs := by
  rw [CPLineq.eval_eq_true_iff, CPLineq.eval_eq_true_iff, cpNegate_lhs]
  dsimp only [cpNegate]
  omega

private def cpLineqEqBool {n : Nat} (l₁ l₂ : CPLineq n) : Bool :=
  (List.finRange n).all (fun v => l₁.coeffs v == l₂.coeffs v) && (l₁.rhs == l₂.rhs)

private theorem cpLineqEqBool_eq_true_iff {n : Nat} (l₁ l₂ : CPLineq n) :
    cpLineqEqBool l₁ l₂ = true ↔ l₁ = l₂ := by
  dsimp only [cpLineqEqBool]
  rw [Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hc, hr⟩
    cases l₁; cases l₂; simp only [CPLineq.mk.injEq]
    refine ⟨funext fun v => ?_, hr⟩
    exact of_decide_eq_true (by simpa using hc v (List.mem_finRange v))
  · intro h; subst h
    exact ⟨fun v _ => by simp, rfl⟩

/-- Decidable equality on `CPLineq n` via pointwise check over `Fin n`. -/
instance instDecidableEqCPLineq {n : Nat} : DecidableEq (CPLineq n) := fun l₁ l₂ =>
  if h : cpLineqEqBool l₁ l₂ = true then
    isTrue ((cpLineqEqBool_eq_true_iff l₁ l₂).mp h)
  else
    isFalse (fun heq => h ((cpLineqEqBool_eq_true_iff l₁ l₂).mpr heq))

/-- Single step in a Semantic Cutting Planes proof over `n` Boolean variables:
variable non-negativity (`x_v ≥ 0`), upper bound (`-x_v ≥ -1`), axiom inequality/clause,
or arbitrary sound 2-premise semantic inference over `{0, 1} ^ n`. -/
inductive SemCPStep (n : Nat) where
  | axiomNonneg (v : Fin n)
  | axiomUpper (v : Fin n)
  | axiomIneq (l : CPLineq n)
  | semInfer (i j : Nat) (concl : CPLineq n)

/-- Extract the linear inequality produced by a `SemCPStep`. -/
def SemCPStep.ineq {n : Nat} : SemCPStep n → CPLineq n
  | .axiomNonneg v => ⟨fun w => if w == v then 1 else 0, 0⟩
  | .axiomUpper v => ⟨fun w => if w == v then -1 else 0, -1⟩
  | .axiomIneq l => l
  | .semInfer _ _ concl => concl

/-- Semantic validity of a `SemCPStep` relative to base inequality list `base` and
previously derived lines `prev`. -/
def SemCPStep.Valid {n : Nat} (base : List (CPLineq n)) (prev : List (CPLineq n)) :
    SemCPStep n → Prop
  | .axiomNonneg _ => True
  | .axiomUpper _ => True
  | .axiomIneq l => l ∈ base
  | .semInfer i j concl =>
      i < prev.length ∧ j < prev.length ∧
      ∀ a : Assignment n,
        (prev.getD i (.zero n)).eval a = true →
        (prev.getD j (.zero n)).eval a = true →
        concl.eval a = true

/-- Execute a list of `SemCPStep`s, accumulating all derived inequalities. -/
def semCPRun {n : Nat} (prev : List (CPLineq n)) : List (SemCPStep n) → List (CPLineq n)
  | [] => prev
  | s :: ss => semCPRun (prev ++ [s.ineq]) ss

/-- Length of `semCPRun prev ss` equals `prev.length + ss.length`. -/
theorem semCPRun_length {n : Nat} (prev : List (CPLineq n)) (ss : List (SemCPStep n)) :
    (semCPRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [semCPRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- `semCPRun` distributes over list append of step lists. -/
theorem semCPRun_append {n : Nat} (prev : List (CPLineq n)) (s₁ s₂ : List (SemCPStep n)) :
    semCPRun prev (s₁ ++ s₂) = semCPRun (semCPRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, semCPRun, ih]

/-- Prefix lines `i < prev.length` remain unchanged in `semCPRun prev ss`. -/
theorem semCPRun_prefix_getD {n : Nat} (prev : List (CPLineq n)) (ss : List (SemCPStep n))
    {i : Nat} (hi : i < prev.length) :
    (semCPRun prev ss).getD i (.zero n) = prev.getD i (.zero n) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hi' : i < (prev ++ [s.ineq]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [semCPRun, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Sequential validity predicate for a list of `SemCPStep`s against `base` and `prev`. -/
def semCPStepsValid {n : Nat} (base : List (CPLineq n)) (prev : List (CPLineq n)) :
    List (SemCPStep n) → Prop
  | [] => True
  | s :: ss => s.Valid base prev ∧ semCPStepsValid base (prev ++ [s.ineq]) ss

/-- `semCPStepsValid` splits across list concatenation `s₁ ++ s₂`. -/
theorem semCPStepsValid_append {n : Nat} (base : List (CPLineq n)) (prev : List (CPLineq n))
    (s₁ s₂ : List (SemCPStep n)) :
    semCPStepsValid base prev (s₁ ++ s₂) ↔
      (semCPStepsValid base prev s₁ ∧ semCPStepsValid base (semCPRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [semCPStepsValid, semCPRun]
  | cons s ss ih =>
      simp only [List.cons_append, semCPStepsValid, semCPRun, ih, and_assoc]

/-- Any `SemCPStep` at index `k < steps.length` equals `(semCPRun [] steps).getD k (.zero n)`. -/
theorem semCPRun_getD_eq_step {n : Nat} (steps : List (SemCPStep n)) {k : Nat}
    (hk : k < steps.length) :
    (semCPRun [] steps).getD k (.zero n) = steps[k].ineq := by
  have go : ∀ (ss : List (SemCPStep n)) (prev : List (CPLineq n)) (i : Nat)
      (hi : i < ss.length),
      (semCPRun prev ss).getD (prev.length + i) (.zero n) = (ss[i]'hi).ineq := by
    intro ss
    induction ss with
    | nil => intro prev i hi; cases hi
    | cons s rest ih =>
        intro prev i hi
        rw [semCPRun]
        cases i with
        | zero =>
            rw [Nat.add_zero]
            have hi' : prev.length < (prev ++ [s.ineq]).length := by
              rw [List.length_append, List.length_singleton]; omega
            rw [semCPRun_prefix_getD _ _ hi', list_getD_append_eq]
            rfl
        | succ i' =>
            have hi' : i' < rest.length := by simp at hi; exact hi
            have hidx : (prev ++ [s.ineq]).length + i' = prev.length + (i' + 1) := by
              rw [List.length_append, List.length_singleton]; omega
            rw [← hidx]
            exact ih (prev ++ [s.ineq]) i' hi'
  simpa using go steps [] k hk

/-- Semantic Cutting Planes refutation of a list of linear inequalities `base`. -/
structure SemCPLineqProof {n : Nat} (base : List (CPLineq n)) where
  -- Sequence of semantic Cutting Planes steps.
  steps : List (SemCPStep n)
  -- Every step is semantically valid from preceding lines and `base`.
  valid : semCPStepsValid base [] steps
  -- Refutation contains at least one line.
  nonempty : steps ≠ []
  -- Final line is a syntactic contradiction `0 ≥ b` with `b ≥ 1`.
  last_contra : ((semCPRun [] steps).getD (steps.length - 1) (.zero n)).isContradiction = true

/-- Number of lines in a `SemCPLineqProof`. -/
def SemCPLineqProof.size {n : Nat} {base : List (CPLineq n)} (π : SemCPLineqProof base) : Nat :=
  π.steps.length

/-- Semantic Cutting Planes refutation of a `CNF n` (defined over `cnf.map clauseToCPLineq`). -/
abbrev SemCPProof {n : Nat} (cnf : CNF n) :=
  SemCPLineqProof (cnf.map clauseToCPLineq)

private theorem axiomNonneg_eval_true {n : Nat} (v : Fin n) (a : Assignment n) :
    (SemCPStep.axiomNonneg v).ineq.eval a = true := by
  rw [CPLineq.eval_eq_true_iff]
  dsimp only [SemCPStep.ineq, CPLineq.lhs]
  refine intSum_nonneg_local fun w _ => ?_
  cases a w <;> cases (w == v) <;> decide

private theorem axiomUpper_eval_true {n : Nat} (v : Fin n) (a : Assignment n) :
    (SemCPStep.axiomUpper v).ineq.eval a = true := by
  rw [CPLineq.eval_eq_true_iff]
  dsimp only [SemCPStep.ineq, CPLineq.lhs]
  have hsingle := intSum_single_local (List.nodup_finRange n) (List.mem_finRange v)
    (f := fun w => if a w then (if w == v then (-1 : Int) else 0) else 0)
    fun w _ hne => by
      have hbf : (w == v) = false := decide_eq_false hne
      cases a w <;> simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  rw [hsingle]
  have hvv : (v == v) = true := decide_eq_true rfl
  simp only [hvv, ↓reduceIte]
  cases a v <;> omega

private theorem semCPStep_sound {n : Nat} {base : List (CPLineq n)} {prev : List (CPLineq n)}
    {s : SemCPStep n} (hs : s.Valid base prev) {a : Assignment n}
    (hbase : ∀ l ∈ base, l.eval a = true)
    (hprev : ∀ i < prev.length, (prev.getD i (.zero n)).eval a = true) :
    s.ineq.eval a = true := by
  cases s with
  | axiomNonneg v => exact axiomNonneg_eval_true v a
  | axiomUpper v => exact axiomUpper_eval_true v a
  | axiomIneq l => exact hbase l hs
  | semInfer i j concl => exact hs.2.2 a (hprev i hs.1) (hprev j hs.2.1)

private theorem semCPSteps_sound_inv {n : Nat} (base : List (CPLineq n))
    (steps : List (SemCPStep n)) :
    ∀ (prev : List (CPLineq n)) (a : Assignment n),
      (∀ l ∈ base, l.eval a = true) →
      semCPStepsValid base prev steps →
      (∀ i < prev.length, (prev.getD i (.zero n)).eval a = true) →
      ∀ i < (semCPRun prev steps).length,
        ((semCPRun prev steps).getD i (.zero n)).eval a = true := by
  induction steps with
  | nil => intro prev a _ _ hprev i hi; exact hprev i hi
  | cons s ss ih =>
      intro prev a ha hval hprev i hi
      apply ih (prev ++ [s.ineq]) a ha hval.2
      · intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prev.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          exact hprev k hlt
        · have heq : k = prev.length := by omega
          subst heq
          rw [list_getD_append_eq]
          exact semCPStep_sound hval.1 ha hprev
      · exact hi

/-- **Soundness of Semantic Cutting Planes over Inequalities (`semCPLineq_sound`, `[propext, Quot.sound]`):**
Any inequality system `base` admitting a `SemCPLineqProof base` has no `0/1` satisfying assignment. -/
theorem semCPLineq_sound {n : Nat} {base : List (CPLineq n)} (π : SemCPLineqProof base)
    (a : Assignment n) : ∃ l ∈ base, l.eval a = false := by
  by_contra hnone
  have hall_true : ∀ l ∈ base, l.eval a = true := fun l hl => by
    cases hv : l.eval a with
    | true => rfl
    | false => exact False.elim (hnone ⟨l, hl, hv⟩)
  have hall := semCPSteps_sound_inv base π.steps [] a hall_true π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (semCPRun [] π.steps).length := by
    rw [semCPRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hev := hall (π.steps.length - 1) hlt
  have hcontra := CPLineq.isContradiction_unsat π.last_contra a
  rw [hev] at hcontra
  cases hcontra

/-- **Soundness of CNF Semantic Cutting Planes (`semCP_sound`):**
Every `CNF` refutable in `SemCPProof` is unsatisfiable. -/
theorem semCP_sound {n : Nat} {cnf : CNF n} (π : SemCPProof cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨l, hl, hlf⟩ := semCPLineq_sound π a
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      have hct := clauseToCPLineq_sound c a ((CNF.eval_eq_true_iff cnf a).mp ha c hc)
      rw [hct] at hlf
      cases hlf

/-- Semantic Cutting Planes packaged as a `CNFProofSystem` (measured by line count `SemCPLineqProof.size`). -/
def semanticCPSystem : CNFProofSystem where
  Proof := SemCPProof
  size := SemCPLineqProof.size
  sound := semCP_sound

/-- Syntactic Cutting Planes step over an arbitrary list of base inequalities `base : List (CPLineq n)`. -/
inductive CPLineqStep (n : Nat) where
  | axiomNonneg (v : Fin n)
  | axiomUpper (v : Fin n)
  | axiomIneq (l : CPLineq n)
  | add (i j : Nat)
  | scale (k : Nat) (i : Nat)
  | div (d : Nat) (i : Nat)
  deriving DecidableEq

/-- Compute the `CPLineq` produced by a `CPLineqStep` given prefix `prev`. -/
def CPLineqStep.ineq {n : Nat} (prev : List (CPLineq n)) : CPLineqStep n → CPLineq n
  | .axiomNonneg v => ⟨fun w => if w == v then 1 else 0, 0⟩
  | .axiomUpper v => ⟨fun w => if w == v then -1 else 0, -1⟩
  | .axiomIneq l => l
  | .add i j => (prev.getD i (.zero n)).add (prev.getD j (.zero n))
  | .scale k i => (prev.getD i (.zero n)).scale k
  | .div d i => (prev.getD i (.zero n)).div d

/-- Validity predicate for a `CPLineqStep` against inequality list `base` and prefix `prev`. -/
def CPLineqStep.isValid {n : Nat} (base : List (CPLineq n)) (prev : List (CPLineq n)) :
    CPLineqStep n → Bool
  | .axiomNonneg _ => true
  | .axiomUpper _ => true
  | .axiomIneq l => decide (l ∈ base)
  | .add i j => decide (i < prev.length) && decide (j < prev.length)
  | .scale _ i => decide (i < prev.length)
  | .div d i =>
      decide (i < prev.length) && decide (0 < d) &&
      (List.finRange n).all (fun v => (prev.getD i (.zero n)).coeffs v % (d : Int) == 0)

/-- Execute a list of `CPLineqStep`s, accumulating all derived inequalities. -/
def cpLineqRun {n : Nat} (prev : List (CPLineq n)) : List (CPLineqStep n) → List (CPLineq n)
  | [] => prev
  | s :: ss => cpLineqRun (prev ++ [s.ineq prev]) ss

/-- Length of `cpLineqRun prev ss` equals `prev.length + ss.length`. -/
theorem cpLineqRun_length {n : Nat} (prev : List (CPLineq n)) (ss : List (CPLineqStep n)) :
    (cpLineqRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [cpLineqRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Prefix lines `i < prev.length` remain unchanged in `cpLineqRun prev ss`. -/
theorem cpLineqRun_prefix_getD {n : Nat} (prev : List (CPLineq n)) (ss : List (CPLineqStep n))
    {i : Nat} (hi : i < prev.length) :
    (cpLineqRun prev ss).getD i (.zero n) = prev.getD i (.zero n) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hi' : i < (prev ++ [s.ineq prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [cpLineqRun, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Check sequential validity of a list of `CPLineqStep`s against `base` and `prev`. -/
def cpLineqStepsValid {n : Nat} (base : List (CPLineq n)) (prev : List (CPLineq n)) :
    List (CPLineqStep n) → Bool
  | [] => true
  | s :: ss => s.isValid base prev && cpLineqStepsValid base (prev ++ [s.ineq prev]) ss

/-- `cpLineqRun` distributes over append. -/
theorem cpLineqRun_append {n : Nat} (prev : List (CPLineq n)) (s₁ s₂ : List (CPLineqStep n)) :
    cpLineqRun prev (s₁ ++ s₂) = cpLineqRun (cpLineqRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, cpLineqRun, ih]

/-- `cpLineqStepsValid` splits across append. -/
theorem cpLineqStepsValid_append {n : Nat} (base : List (CPLineq n)) (prev : List (CPLineq n))
    (s₁ s₂ : List (CPLineqStep n)) :
    cpLineqStepsValid base prev (s₁ ++ s₂) =
      (cpLineqStepsValid base prev s₁ && cpLineqStepsValid base (cpLineqRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.cons_append, cpLineqStepsValid, cpLineqRun, ih, Bool.and_assoc]

/-- Syntactic Cutting Planes refutation of an arbitrary list of linear inequalities `base`. -/
structure SyntacticCPLineqProof {n : Nat} (base : List (CPLineq n)) where
  -- Sequence of syntactic Cutting Planes inference steps.
  steps : List (CPLineqStep n)
  -- Sequential validity of all steps against `base`.
  valid : cpLineqStepsValid base [] steps = true
  -- Proof is non-empty.
  nonempty : steps ≠ []
  -- Final line is a syntactic contradiction `0 ≥ b` with `b ≥ 1`.
  last_contra : ((cpLineqRun [] steps).getD (steps.length - 1) (.zero n)).isContradiction = true

/-- Number of lines in a `SyntacticCPLineqProof`. -/
def SyntacticCPLineqProof.size {n : Nat} {base : List (CPLineq n)}
    (π : SyntacticCPLineqProof base) : Nat :=
  π.steps.length

/-- Translate a `CPStep n` at prefix `prev` to a `CPLineqStep n`. -/
def cpStepToLineqStep {n : Nat} : CPStep n → CPLineqStep n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomClause c => .axiomIneq (clauseToCPLineq c)
  | .add i j => .add i j
  | .scale k i => .scale k i
  | .div d i => .div d i

/-- Translate a `CPStep n` (with prefix `prev`) into a `SemCPStep n`. -/
private def cpStepToSem {n : Nat} (prev : List (CPLineq n)) : CPStep n → SemCPStep n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomClause c => .axiomIneq (clauseToCPLineq c)
  | .add i j => .semInfer i j ((prev.getD i (.zero n)).add (prev.getD j (.zero n)))
  | .scale k i => .semInfer i i ((prev.getD i (.zero n)).scale k)
  | .div d i => .semInfer i i ((prev.getD i (.zero n)).div d)

private def cpStepsToSem {n : Nat} (prev : List (CPLineq n)) :
    List (CPStep n) → List (SemCPStep n)
  | [] => []
  | s :: ss => cpStepToSem prev s :: cpStepsToSem (prev ++ [s.ineq prev]) ss

private theorem cpStepsToSem_length {n : Nat} (prev : List (CPLineq n)) (ss : List (CPStep n)) :
    (cpStepsToSem prev ss).length = ss.length := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [cpStepsToSem, List.length_cons, ih]

private theorem cpStepsToSem_spec {n : Nat} (cnf : CNF n) :
    ∀ (steps : List (CPStep n)) (prev : List (CPLineq n)),
      cpStepsValid cnf prev steps = true →
      semCPStepsValid (cnf.map clauseToCPLineq) prev (cpStepsToSem prev steps) ∧
      semCPRun prev (cpStepsToSem prev steps) = cpRun prev steps := by
  intro steps
  induction steps with
  | nil => intro prev _; exact ⟨trivial, rfl⟩
  | cons s ss ih =>
      intro prev hv
      simp only [cpStepsValid, Bool.and_eq_true] at hv
      have hs_eq : (cpStepToSem prev s).ineq = s.ineq prev := by
        cases s <;> rfl
      have hs_val : (cpStepToSem prev s).Valid (cnf.map clauseToCPLineq) prev := by
        cases s with
        | axiomNonneg _ => trivial
        | axiomUpper _ => trivial
        | axiomClause c => exact List.mem_map_of_mem (of_decide_eq_true hv.1)
        | add i j =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            exact ⟨hv.1.1, hv.1.2, fun a h1 h2 => CPLineq.add_sound h1 h2⟩
        | scale k i =>
            exact ⟨of_decide_eq_true hv.1, of_decide_eq_true hv.1,
              fun a h1 _ => CPLineq.scale_sound k h1⟩
        | div d i =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, beq_iff_eq] at hv
            exact ⟨hv.1.1.1, hv.1.1.1,
              fun a h1 _ => CPLineq.div_sound hv.1.1.2 hv.1.2 h1⟩
      have hih := ih (prev ++ [s.ineq prev]) hv.2
      simp only [cpStepsToSem, semCPStepsValid, semCPRun, cpRun, hs_eq]
      exact ⟨⟨hs_val, hih.1⟩, hih.2⟩

/-- Compile any syntactic `CPProof cnf` into a `SemCPProof cnf` with identical line count. -/
def cpProofToSemCP {n : Nat} {cnf : CNF n} (π : CPProof cnf) : SemCPProof cnf :=
  have hsp := cpStepsToSem_spec cnf π.steps [] π.valid
  { steps := cpStepsToSem [] π.steps
    valid := hsp.1
    nonempty := fun h => π.nonempty (by
      have := congrArg List.length h
      rw [cpStepsToSem_length, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero this)
    last_contra := by
      rw [cpStepsToSem_length, hsp.2]
      exact π.last_contra }

/-- **`SemCP` `p`-simulates Syntactic `CP` (`semCP_p_simulates_cp`, `[propext, Quot.sound]`):**
Every syntactic Cutting Planes refutation embeds into `semanticCPSystem` with zero size overhead. -/
theorem semCP_p_simulates_cp : PSimulates semanticCPSystem cuttingPlanesSystem := by
  refine ⟨1, 1, fun {n cnf} π => ⟨cpProofToSemCP π, ?_⟩⟩
  show (cpProofToSemCP π).steps.length ≤ 1 * (π.steps.length + cnfSize cnf + n + 2) ^ 1
  dsimp only [cpProofToSemCP]
  rw [cpStepsToSem_length, Nat.pow_one, Nat.one_mul]
  omega

/-- Embed a `CPLineqStep` derivation step into `SemCPStep` at prefix `prev`. -/
def lineqStepToSem {n : Nat} (prev : List (CPLineq n)) : CPLineqStep n → SemCPStep n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomIneq l => .axiomIneq l
  | .add i j => .semInfer i j ((prev.getD i (.zero n)).add (prev.getD j (.zero n)))
  | .scale k i => .semInfer i i ((prev.getD i (.zero n)).scale k)
  | .div d i => .semInfer i i ((prev.getD i (.zero n)).div d)

/-- Translate a list of `CPLineqStep`s into `SemCPStep`s preserving exact length. -/
def lineqStepsToSem {n : Nat} (prev : List (CPLineq n)) :
    List (CPLineqStep n) → List (SemCPStep n)
  | [] => []
  | s :: ss => lineqStepToSem prev s :: lineqStepsToSem (prev ++ [s.ineq prev]) ss

/-- Length preservation for `lineqStepsToSem`. -/
theorem lineqStepsToSem_length {n : Nat} (prev : List (CPLineq n))
    (ss : List (CPLineqStep n)) : (lineqStepsToSem prev ss).length = ss.length := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [lineqStepsToSem, List.length_cons, ih]

/-- Soundness & output preservation for `lineqStepsToSem`. -/
theorem lineqStepsToSem_spec {n : Nat} (base : List (CPLineq n)) :
    ∀ (steps : List (CPLineqStep n)) (prev : List (CPLineq n)),
      cpLineqStepsValid base prev steps = true →
      semCPStepsValid base prev (lineqStepsToSem prev steps) ∧
      semCPRun prev (lineqStepsToSem prev steps) = cpLineqRun prev steps := by
  intro steps
  induction steps with
  | nil => intro prev _; exact ⟨trivial, rfl⟩
  | cons s ss ih =>
      intro prev hv
      simp only [cpLineqStepsValid, Bool.and_eq_true] at hv
      have hs_eq : (lineqStepToSem prev s).ineq = s.ineq prev := by
        cases s <;> rfl
      have hs_val : (lineqStepToSem prev s).Valid base prev := by
        cases s with
        | axiomNonneg _ => trivial
        | axiomUpper _ => trivial
        | axiomIneq l => simp only [lineqStepToSem, SemCPStep.Valid]; exact of_decide_eq_true hv.1
        | add i j =>
            simp only [CPLineqStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            exact ⟨hv.1.1, hv.1.2, fun a h1 h2 => CPLineq.add_sound h1 h2⟩
        | scale k i =>
            exact ⟨of_decide_eq_true hv.1, of_decide_eq_true hv.1,
              fun a h1 _ => CPLineq.scale_sound k h1⟩
        | div d i =>
            simp only [CPLineqStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, beq_iff_eq] at hv
            exact ⟨hv.1.1.1, hv.1.1.1,
              fun a h1 _ => CPLineq.div_sound hv.1.1.2 hv.1.2 h1⟩
      have hih := ih (prev ++ [s.ineq prev]) hv.2
      simp only [lineqStepsToSem, semCPStepsValid, semCPRun, cpLineqRun, hs_eq]
      exact ⟨⟨hs_val, hih.1⟩, hih.2⟩

/-- Embed any `SyntacticCPLineqProof base` into `SemCPLineqProof base` with equal size. -/
def syntacticToSemCPLineq {n : Nat} {base : List (CPLineq n)}
    (π : SyntacticCPLineqProof base) : SemCPLineqProof base :=
  have hsp := lineqStepsToSem_spec base π.steps [] π.valid
  { steps := lineqStepsToSem [] π.steps
    valid := hsp.1
    nonempty := fun h => π.nonempty (by
      have := congrArg List.length h
      rw [lineqStepsToSem_length, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero this)
    last_contra := by
      rw [lineqStepsToSem_length, hsp.2]
      exact π.last_contra }

/-- Soundness of syntactic `SyntacticCPLineqProof`: if `π : SyntacticCPLineqProof base`, then
`base` has no `0/1` satisfying assignment. -/
theorem syntacticCPLineq_sound {n : Nat} {base : List (CPLineq n)}
    (π : SyntacticCPLineqProof base) (a : Assignment n) : ∃ l ∈ base, l.eval a = false :=
  semCPLineq_sound (syntacticToSemCPLineq π) a

/-! ## Section 2: FHL16 Claim 6, Theorem 3, & Corollary 5 (Monotone Real Interpolation for `SemCP`) -/

/-- A split system of linear inequalities `L₁(x, z) ∪ L₂(y, z)` with disjoint private variables
`x : Fin nA`, `y : Fin nB` and shared variables `z : Fin nZ`. -/
structure SplitCPLineqs (nA nB nZ : Nat) where
  -- Linear inequalities depending only on `(x, z)`.
  ineqsA : List (CPLineq (nA + nB + nZ))
  -- Linear inequalities depending only on `(y, z)`.
  ineqsB : List (CPLineq (nA + nB + nZ))
  -- Private `y`-variables have zero coefficient in `ineqsA`.
  onlyXZ : ∀ l ∈ ineqsA, ∀ j : Fin nB, l.coeffs (splitVarY nA nB nZ j) = 0
  -- Private `x`-variables have zero coefficient in `ineqsB`.
  onlyYZ : ∀ l ∈ ineqsB, ∀ i : Fin nA, l.coeffs (splitVarX nA nB nZ i) = 0

/-- Combined inequality list `L₁ ∪ L₂`. -/
def SplitCPLineqs.toList {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ) :
    List (CPLineq (nA + nB + nZ)) :=
  L.ineqsA ++ L.ineqsB

/-- Satisfaction of the `A`-part `L.ineqsA` under `(x, z)` (independent of `y`). -/
def SplitCPLineqs.evalA {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ)
    (x : Assignment nA) (z : Assignment nZ) : Prop :=
  ∀ l ∈ L.ineqsA, l.eval (splitAssign x (fun _ => false) z) = true

/-- Satisfaction of the `B`-part `L.ineqsB` under `(y, z)` (independent of `x`). -/
def SplitCPLineqs.evalB {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ)
    (y : Assignment nB) (z : Assignment nZ) : Prop :=
  ∀ l ∈ L.ineqsB, l.eval (splitAssign (fun _ => false) y z) = true

/-- Monotonicity condition of FHL16 Theorem 3: every shared `z`-variable has non-negative
coefficient in every `A`-inequality `l ∈ L.ineqsA`. -/
def SplitCPLineqs.zNonnegInA {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ) : Prop :=
  ∀ l ∈ L.ineqsA, ∀ k : Fin nZ, 0 ≤ l.coeffs (splitVarZ nA nB nZ k)

private theorem lhsY_eq_zero_of_onlyXZ {nA nB nZ : Nat} {l : CPLineq (nA + nB + nZ)}
    (h : ∀ j : Fin nB, l.coeffs (splitVarY nA nB nZ j) = 0) (y : Assignment nB) :
    lhsY l y = 0 :=
  intSum_zero_local fun j _ => by cases y j <;> simp [h j]

private theorem lhsX_eq_zero_of_onlyYZ {nA nB nZ : Nat} {l : CPLineq (nA + nB + nZ)}
    (h : ∀ i : Fin nA, l.coeffs (splitVarX nA nB nZ i) = 0) (x : Assignment nA) :
    lhsX l x = 0 :=
  intSum_zero_local fun i _ => by cases x i <;> simp [h i]

/-- Lift a `SplitCNF nA nB nZ` into a `SplitCPLineqs nA nB nZ` via `clauseToCPLineq`. -/
def splitCNFToCPLineqs {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : SplitCPLineqs nA nB nZ where
  ineqsA := S.clausesA.map clauseToCPLineq
  ineqsB := S.clausesB.map clauseToCPLineq
  onlyXZ := by
    intro l hl j
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    have hac := List.all_eq_true.mp (S.onlyXZ c hc)
    dsimp only [clauseToCPLineq]
    refine intSum_zero_local fun lt hlt => ?_
    have hnotY := hac lt hlt
    have hne : lt.var ≠ splitVarY nA nB nZ j := by
      intro heq
      rw [heq] at hnotY
      dsimp only [isVarY, splitVarY] at hnotY
      have h1 : decide (nA ≤ nA + j.val) = true := decide_eq_true (by omega)
      have h2 : decide (nA + j.val < nA + nB) = true := decide_eq_true (by omega)
      rw [h1, h2] at hnotY
      cases hnotY
    have hbf : (lt.var == splitVarY nA nB nZ j) = false := decide_eq_false hne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  onlyYZ := by
    intro l hl i
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    have hbc := List.all_eq_true.mp (S.onlyYZ c hc)
    dsimp only [clauseToCPLineq]
    refine intSum_zero_local fun lt hlt => ?_
    have hnotX := hbc lt hlt
    have hne : lt.var ≠ splitVarX nA nB nZ i := by
      intro heq
      rw [heq] at hnotX
      dsimp only [isVarX, splitVarX] at hnotX
      rw [decide_eq_true i.isLt] at hnotX
      cases hnotX
    have hbf : (lt.var == splitVarX nA nB nZ i) = false := decide_eq_false hne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]

/-- Combined inequality list of `splitCNFToCPLineqs S` matches `S.toCNF.map clauseToCPLineq`. -/
theorem splitCNFToCPLineqs_toList {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    (splitCNFToCPLineqs S).toList = S.toCNF.map clauseToCPLineq := by
  dsimp only [SplitCPLineqs.toList, splitCNFToCPLineqs, SplitCNF.toCNF]
  rw [List.map_append]

/-- Positive shared-variable condition `S.zPosOnlyInA` implies `(splitCNFToCPLineqs S).zNonnegInA`. -/
theorem splitCNFToCPLineqs_zNonnegInA {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hpos : S.zPosOnlyInA) : (splitCNFToCPLineqs S).zNonnegInA := by
  intro l hl k
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
  dsimp only [clauseToCPLineq]
  refine intSum_nonneg_local fun lt hlt => ?_
  by_cases heq : lt.var = splitVarZ nA nB nZ k
  · have hbt : (lt.var == splitVarZ nA nB nZ k) = true := decide_eq_true heq
    have hz : isVarZ nA nB nZ lt.var = true := by
      rw [heq]; dsimp only [isVarZ, splitVarZ]; exact decide_eq_true (by omega)
    simp only [hbt, ↓reduceIte, hpos c hc lt hlt hz]
    omega
  · have hbf : (lt.var == splitVarZ nA nB nZ k) = false := decide_eq_false heq
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.le_refl]

/-- Satisfying `S.evalA x z` implies `(splitCNFToCPLineqs S).evalA x z`. -/
theorem splitCNFToCPLineqs_evalA {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    {x : Assignment nA} {z : Assignment nZ} (h : S.evalA x z = true) :
    (splitCNFToCPLineqs S).evalA x z := by
  intro l hl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
  exact clauseToCPLineq_sound c _ ((CNF.eval_eq_true_iff S.clausesA _).mp h c hc)

/-- Satisfying `S.evalB y z` implies `(splitCNFToCPLineqs S).evalB y z`. -/
theorem splitCNFToCPLineqs_evalB {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    {y : Assignment nB} {z : Assignment nZ} (h : S.evalB y z = true) :
    (splitCNFToCPLineqs S).evalB y z := by
  intro l hl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
  exact clauseToCPLineq_sound c _ ((CNF.eval_eq_true_iff S.clausesB _).mp h c hc)

/-- List of shared `z`-variables with nonzero coefficient in `l`. -/
def nonzeroZVars {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) : List (Fin nZ) :=
  (List.finRange nZ).filter fun k => decide (l.coeffs (splitVarZ nA nB nZ k) ≠ 0)

/-- Maximum number of nonzero shared `z`-coefficients in any inequality of `ineqs`. -/
def maxZNonzero {nA nB nZ : Nat} (ineqs : List (CPLineq (nA + nB + nZ))) : Nat :=
  ineqs.foldl (fun acc l => max acc (nonzeroZVars (nA := nA) (nB := nB) (nZ := nZ) l).length) 0

private theorem length_nonzeroZVars_le_maxZNonzero {nA nB nZ : Nat}
    {ineqs : List (CPLineq (nA + nB + nZ))} {l : CPLineq (nA + nB + nZ)} (hl : l ∈ ineqs) :
    (nonzeroZVars (nA := nA) (nB := nB) (nZ := nZ) l).length ≤
      maxZNonzero (nA := nA) (nB := nB) (nZ := nZ) ineqs := by
  suffices h : ∀ (ls : List (CPLineq (nA + nB + nZ))) (init : Nat),
      (∀ d ∈ ls, (nonzeroZVars (nA := nA) (nB := nB) (nZ := nZ) d).length ≤
        ls.foldl (fun acc l' => max acc (nonzeroZVars (nA := nA) (nB := nB) (nZ := nZ) l').length) init) ∧
      init ≤ ls.foldl (fun acc l' => max acc (nonzeroZVars (nA := nA) (nB := nB) (nZ := nZ) l').length) init from
    (h ineqs 0).1 l hl
  intro ls
  induction ls with
  | nil => intro init; exact ⟨(fun _ h => by cases h), Nat.le_refl init⟩
  | cons d ds ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init (nonzeroZVars (nA := nA) (nB := nB) (nZ := nZ) d).length)
      refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 x hmem

private theorem nonzeroZVars_clauseToCPLineq_le {nA nB nZ : Nat} (c : Clause (nA + nB + nZ)) :
    (nonzeroZVars (nA := nA) (nB := nB) (nZ := nZ) (clauseToCPLineq c)).length ≤
      (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length := by
  have hsub : ∀ k ∈ nonzeroZVars (nA := nA) (nB := nB) (nZ := nZ) (clauseToCPLineq c),
      k ∈ zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c := by
    intro k hk
    dsimp only [nonzeroZVars] at hk
    rw [List.mem_filter, decide_eq_true_eq] at hk
    have hnz := hk.2
    by_contra hnot
    apply hnz
    dsimp only [clauseToCPLineq]
    refine intSum_zero_local fun lt hlt => ?_
    by_cases heq : lt.var = splitVarZ nA nB nZ k
    · exfalso
      apply hnot
      clear hnot hnz hk
      induction c with
      | nil => cases hlt
      | cons x xs ih =>
          dsimp only [zVarsOfClause]
          rcases List.mem_cons.mp hlt with rfl | hxs
          · have hval : lt.var.val = nA + nB + k.val := congrArg Fin.val heq
            have hge : nA + nB ≤ lt.var.val := by omega
            simp only [hge, ↓reduceDIte, List.mem_cons]
            left; exact Fin.ext (by dsimp only; omega)
          · split_ifs
            · exact List.mem_cons_of_mem _ (ih hxs)
            · exact ih hxs
    · have hbf : (lt.var == splitVarZ nA nB nZ k) = false := decide_eq_false heq
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  have hnd : (nonzeroZVars (nA := nA) (nB := nB) (nZ := nZ) (clauseToCPLineq c)).Nodup :=
    List.Nodup.filter _ (List.nodup_finRange nZ)
  calc (nonzeroZVars (nA := nA) (nB := nB) (nZ := nZ) (clauseToCPLineq c)).length
      = (nonzeroZVars (nA := nA) (nB := nB) (nZ := nZ) (clauseToCPLineq c)).toFinset.card :=
          (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).toFinset.card :=
          Finset.card_le_card (fun k hk => List.mem_toFinset.mpr (hsub k (List.mem_toFinset.mp hk)))
    _ ≤ (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length :=
          List.toFinset_card_le _

/-- Notice for `SplitCNF S`, `maxZNonzero (splitCNFToCPLineqs S).ineqsA ≤ maxZLiterals S.clausesA`. -/
theorem maxZNonzero_splitCNF_le {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    maxZNonzero (nA := nA) (nB := nB) (nZ := nZ) (splitCNFToCPLineqs S).ineqsA ≤
      maxZLiterals S.clausesA := by
  suffices h : ∀ (cs : CNF (nA + nB + nZ)) (init : Nat),
      init ≤ maxZLiterals S.clausesA →
      (∀ c ∈ cs, c ∈ S.clausesA) →
      (cs.map clauseToCPLineq).foldl
        (fun acc l => max acc (nonzeroZVars (nA := nA) (nB := nB) (nZ := nZ) l).length) init ≤
        maxZLiterals S.clausesA from
    h S.clausesA 0 (Nat.zero_le _) (fun _ hc => hc)
  intro cs
  induction cs with
  | nil => intro init hinit _; exact hinit
  | cons c rest ih =>
      intro init hinit hmem
      simp only [List.map_cons, List.foldl_cons]
      apply ih
      · refine Nat.max_le.mpr ⟨hinit, ?_⟩
        exact le_trans (nonzeroZVars_clauseToCPLineq_le c)
          (length_zVarsOfClause_le_maxZLiterals (hmem c List.mem_cons_self))
      · exact fun d hd => hmem d (List.mem_cons_of_mem _ hd)

private def allAssignments : (m : Nat) → List (Assignment m)
  | 0 => [fun i => Fin.elim0 i]
  | m + 1 =>
      let prev := allAssignments m
      (prev.map fun a i => Fin.cases false a i) ++
      (prev.map fun a i => Fin.cases true a i)

private theorem allAssignments_complete {m : Nat} (a : Assignment m) : a ∈ allAssignments m := by
  induction m with
  | zero =>
      refine List.mem_singleton.mpr ?_
      funext i; exact Fin.elim0 i
  | succ m ih =>
      have hsub : (fun i : Fin m => a i.succ) ∈ allAssignments m := ih _
      have heq : (fun i : Fin (m + 1) => Fin.cases (a 0) (fun j => a j.succ) i) = a := by
        funext i; exact Fin.cases rfl (fun _ => rfl) i
      cases h0 : a 0
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hsub, by simpa [h0] using heq⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hsub, by simpa [h0] using heq⟩)

private def ineqAbsBound {n : Nat} (l : CPLineq n) : Nat :=
  1 + l.rhs.natAbs + ((List.finRange n).foldl (fun acc v => acc + (l.coeffs v).natAbs) 0)

private theorem foldl_abs_ge_elem {α : Type} (xs : List α) (f : α → Int) (init : Nat) :
    ∀ a ∈ xs, (f a).natAbs ≤ xs.foldl (fun acc x => acc + (f x).natAbs) init ∧
      init ≤ xs.foldl (fun acc x => acc + (f x).natAbs) init := by
  induction xs generalizing init with
  | nil => intro a ha; cases ha
  | cons y ys ih =>
      intro a ha
      rw [List.foldl_cons]
      have hy_ge : init ≤ init + (f y).natAbs := Nat.le_add_right _ _
      rcases List.mem_cons.mp ha with rfl | hmem
      · by_cases hemp : ys = []
        · subst hemp; simp
        · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil ys hemp
          have hz_ge := (ih (init + (f a).natAbs) z hz).2
          omega
      · obtain ⟨ih1, ih2⟩ := ih (init + (f y).natAbs) a hmem
        exact ⟨ih1, le_trans hy_ge ih2⟩

private theorem intSum_abs_le {α : Type} (xs : List α) (f : α → Int) :
    (intSum xs f).natAbs ≤ xs.foldl (fun acc x => acc + (f x).natAbs) 0 := by
  have go : ∀ (l : List α) (init : Nat),
      init + (intSum l f).natAbs ≤ l.foldl (fun acc x => acc + (f x).natAbs) init := by
    intro l
    induction l with
    | nil => intro init; simp [intSum_nil]
    | cons x xs ih =>
        intro init
        rw [intSum_cons, List.foldl_cons]
        have htri : (f x + intSum xs f).natAbs ≤ (f x).natAbs + (intSum xs f).natAbs :=
          Int.natAbs_add_le _ _
        have ih' := ih (init + (f x).natAbs)
        omega
  simpa using go xs 0

private theorem lhs_natAbs_le_ineqAbsBound {n : Nat} (l : CPLineq n) (a : Assignment n) :
    (l.lhs a).natAbs + l.rhs.natAbs < ineqAbsBound l := by
  dsimp only [ineqAbsBound, CPLineq.lhs]
  have h1 := intSum_abs_le (List.finRange n) (fun i => if a i then l.coeffs i else 0)
  have h2 : (List.finRange n).foldl (fun acc i => acc + (if a i then l.coeffs i else 0).natAbs) 0 ≤
      (List.finRange n).foldl (fun acc i => acc + (l.coeffs i).natAbs) 0 := by
    have go : ∀ (ls : List (Fin n)) (a₁ a₂ : Nat), a₁ ≤ a₂ →
        ls.foldl (fun acc i => acc + (if a i then l.coeffs i else 0).natAbs) a₁ ≤
        ls.foldl (fun acc i => acc + (l.coeffs i).natAbs) a₂ := by
      intro ls
      induction ls with
      | nil => intro a₁ a₂ h; exact h
      | cons i rest ih =>
          intro a₁ a₂ h
          simp only [List.foldl_cons]
          apply ih
          cases a i <;> simp <;> omega
    exact go (List.finRange n) 0 0 le_rfl
  omega

private theorem lhsX_lhsY_lhsZ_natAbs_le {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ))
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) :
    (lhsX l x).natAbs + l.rhs.natAbs < ineqAbsBound l ∧
    (lhsY l y).natAbs + l.rhs.natAbs < ineqAbsBound l ∧
    (lhsZ l z).natAbs + l.rhs.natAbs < ineqAbsBound l := by
  have hx := lhs_natAbs_le_ineqAbsBound l (splitAssign x (fun _ => false) (fun _ => false))
  have hy := lhs_natAbs_le_ineqAbsBound l (splitAssign (fun _ => false) y (fun _ => false))
  have hz := lhs_natAbs_le_ineqAbsBound l (splitAssign (fun _ => false) (fun _ => false) z)
  have hx_eq : l.lhs (splitAssign x (fun _ => false) (fun _ => false)) = lhsX l x := by
    rw [cpLineq_lhs_split]
    have h0 : lhsY l (fun _ => false) = 0 := intSum_zero_local fun _ _ => rfl
    have h1 : lhsZ l (fun _ => false) = 0 := intSum_zero_local fun _ _ => rfl
    omega
  have hy_eq : l.lhs (splitAssign (fun _ => false) y (fun _ => false)) = lhsY l y := by
    rw [cpLineq_lhs_split]
    have h0 : lhsX l (fun _ => false) = 0 := intSum_zero_local fun _ _ => rfl
    have h1 : lhsZ l (fun _ => false) = 0 := intSum_zero_local fun _ _ => rfl
    omega
  have hz_eq : l.lhs (splitAssign (fun _ => false) (fun _ => false) z) = lhsZ l z := by
    rw [cpLineq_lhs_split]
    have h0 : lhsX l (fun _ => false) = 0 := intSum_zero_local fun _ _ => rfl
    have h1 : lhsY l (fun _ => false) = 0 := intSum_zero_local fun _ _ => rfl
    omega
  rw [hx_eq] at hx; rw [hy_eq] at hy; rw [hz_eq] at hz
  exact ⟨hx, hy, hz⟩

private def proofAbsBound {n : Nat} (steps : List (SemCPStep n)) : Nat :=
  steps.foldl (fun m s => max m (ineqAbsBound s.ineq)) 2

private theorem ineqAbsBound_le_proofAbsBound {n : Nat} (steps : List (SemCPStep n)) :
    ∀ s ∈ steps, ineqAbsBound s.ineq ≤ proofAbsBound steps := by
  suffices h : ∀ (ss : List (SemCPStep n)) (init : Nat),
      (∀ s ∈ ss, ineqAbsBound s.ineq ≤ ss.foldl (fun m s' => max m (ineqAbsBound s'.ineq)) init) ∧
      init ≤ ss.foldl (fun m s' => max m (ineqAbsBound s'.ineq)) init from
    (h steps 2).1
  intro ss
  induction ss with
  | nil => intro init; exact ⟨(fun _ h => by cases h), Nat.le_refl init⟩
  | cons s rest ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init (ineqAbsBound s.ineq))
      refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 x hmem

private theorem two_le_proofAbsBound {n : Nat} (steps : List (SemCPStep n)) :
    2 ≤ proofAbsBound steps := by
  have go : ∀ (ss : List (SemCPStep n)) (init : Nat),
      init ≤ ss.foldl (fun m s' => max m (ineqAbsBound s'.ineq)) init := by
    intro ss
    induction ss with
    | nil => intro init; exact le_rfl
    | cons s rest ih =>
        intro init
        exact le_trans (le_max_left _ _) (ih _)
  exact go steps 2

private theorem lhsX_natAbs_lt_of_step {nA nB nZ : Nat} (steps : List (SemCPStep (nA + nB + nZ)))
    {k : Nat} (hk : k < steps.length) (x : Assignment nA) :
    (lhsX steps[k].ineq x).natAbs < proofAbsBound steps := by
  have hb := ineqAbsBound_le_proofAbsBound steps steps[k] (List.getElem_mem hk)
  have h1 := (lhsX_lhsY_lhsZ_natAbs_le steps[k].ineq x (fun _ => false) (fun _ => false)).1
  omega

private theorem lhsY_natAbs_lt_of_step {nA nB nZ : Nat} (steps : List (SemCPStep (nA + nB + nZ)))
    {k : Nat} (hk : k < steps.length) (y : Assignment nB) :
    (lhsY steps[k].ineq y).natAbs < proofAbsBound steps := by
  have hb := ineqAbsBound_le_proofAbsBound steps steps[k] (List.getElem_mem hk)
  have h1 := (lhsX_lhsY_lhsZ_natAbs_le steps[k].ineq (fun _ => false) y (fun _ => false)).2.1
  omega

private def foldlMaxRat {nA : Nat} (f₁ f₂ ft : Assignment nA → Int) (M_inf : Int)
    (u₁ u₂ : ℚ) : ℚ :=
  (allAssignments nA).foldl
    (fun best x =>
      if decide ((-((f₁ x : Int) : ℚ)) ≤ u₁) && decide ((-((f₂ x : Int) : ℚ)) ≤ u₂) then
        max best (-((ft x : Int) : ℚ))
      else best)
    (-((M_inf : Int) : ℚ))

private theorem foldlMaxRat_mono {nA : Nat} (f₁ f₂ ft : Assignment nA → Int) (M_inf : Int)
    {u₁ u₁' u₂ u₂' : ℚ} (h1 : u₁ ≤ u₁') (h2 : u₂ ≤ u₂') :
    foldlMaxRat f₁ f₂ ft M_inf u₁ u₂ ≤ foldlMaxRat f₁ f₂ ft M_inf u₁' u₂' := by
  suffices hgen : ∀ (xs : List (Assignment nA)) (b₁ b₂ : ℚ), b₁ ≤ b₂ →
      xs.foldl (fun best x =>
        if decide ((-((f₁ x : Int) : ℚ)) ≤ u₁) && decide ((-((f₂ x : Int) : ℚ)) ≤ u₂) then
          max best (-((ft x : Int) : ℚ))
        else best) b₁ ≤
      xs.foldl (fun best x =>
        if decide ((-((f₁ x : Int) : ℚ)) ≤ u₁') && decide ((-((f₂ x : Int) : ℚ)) ≤ u₂') then
          max best (-((ft x : Int) : ℚ))
        else best) b₂ from
    hgen (allAssignments nA) (-((M_inf : Int) : ℚ)) (-((M_inf : Int) : ℚ)) (le_refl _)
  intro xs
  induction xs with
  | nil => intro b₁ b₂ hb; exact hb
  | cons x rest ih =>
      intro b₁ b₂ hb
      simp only [List.foldl_cons]
      apply ih
      by_cases h1x : -((f₁ x : Int) : ℚ) ≤ u₁ <;> by_cases h2x : -((f₂ x : Int) : ℚ) ≤ u₂
      · have h1x' : -((f₁ x : Int) : ℚ) ≤ u₁' := le_trans h1x h1
        have h2x' : -((f₂ x : Int) : ℚ) ≤ u₂' := le_trans h2x h2
        simp only [h1x, h2x, h1x', h2x', decide_true, Bool.and_self, ↓reduceIte]
        exact max_le_max hb (le_refl _)
      · simp only [h1x, h2x, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact le_trans hb (le_max_left _ _)
        · exact hb
      · simp only [h1x, h2x, decide_false, decide_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact le_trans hb (le_max_left _ _)
        · exact hb
      · simp only [h1x, h2x, decide_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact le_trans hb (le_max_left _ _)
        · exact hb

private def foldlMaxInt {nA : Nat} (f₁ f₂ ft : Assignment nA → Int) (M_inf : Int)
    (c₁ c₂ : Int) : Int :=
  (allAssignments nA).foldl
    (fun best x => if decide (-f₁ x ≤ c₁) && decide (-f₂ x ≤ c₂) then max best (-ft x) else best)
    (-M_inf)

private theorem foldlMaxRat_eq_cast_foldlMaxInt {nA : Nat} (f₁ f₂ ft : Assignment nA → Int)
    (M_inf c₁ c₂ : Int) :
    foldlMaxRat f₁ f₂ ft M_inf (c₁ : ℚ) (c₂ : ℚ) = ((foldlMaxInt f₁ f₂ ft M_inf c₁ c₂ : Int) : ℚ) := by
  suffices hgen : ∀ (xs : List (Assignment nA)) (b : Int),
      xs.foldl (fun best x =>
        if decide ((-((f₁ x : Int) : ℚ)) ≤ (c₁ : ℚ)) && decide ((-((f₂ x : Int) : ℚ)) ≤ (c₂ : ℚ)) then
          max best (-((ft x : Int) : ℚ))
        else best) (b : ℚ) =
      ((xs.foldl (fun best x =>
        if decide (-f₁ x ≤ c₁) && decide (-f₂ x ≤ c₂) then max best (-ft x) else best) b : Int) : ℚ) by
    have h0 := hgen (allAssignments nA) (-M_inf)
    simpa only [Int.cast_neg, foldlMaxRat, foldlMaxInt] using h0
  intro xs
  induction xs with
  | nil => intro b; rfl
  | cons x rest ih =>
      intro b
      simp only [List.foldl_cons]
      have hd1 : decide ((-((f₁ x : Int) : ℚ)) ≤ (c₁ : ℚ)) = decide (-f₁ x ≤ c₁) := by
        by_cases h : -f₁ x ≤ c₁
        · have hq : (-((f₁ x : Int) : ℚ)) ≤ (c₁ : ℚ) := by exact_mod_cast h
          rw [decide_eq_true h, decide_eq_true hq]
        · have hqf : ¬ ((-((f₁ x : Int) : ℚ)) ≤ (c₁ : ℚ)) := by exact_mod_cast h
          rw [decide_eq_false h, decide_eq_false hqf]
      have hd2 : decide ((-((f₂ x : Int) : ℚ)) ≤ (c₂ : ℚ)) = decide (-f₂ x ≤ c₂) := by
        by_cases h : -f₂ x ≤ c₂
        · have hq : (-((f₂ x : Int) : ℚ)) ≤ (c₂ : ℚ) := by exact_mod_cast h
          rw [decide_eq_true h, decide_eq_true hq]
        · have hqf : ¬ ((-((f₂ x : Int) : ℚ)) ≤ (c₂ : ℚ)) := by exact_mod_cast h
          rw [decide_eq_false h, decide_eq_false hqf]
      rw [hd1, hd2]
      split_ifs
      · have hmx : max (b : ℚ) (-((ft x : Int) : ℚ)) = ((max b (-ft x) : Int) : ℚ) := by
          exact_mod_cast rfl
        rw [hmx, ih]
      · exact ih b

private theorem foldlMaxInt_le_of_mem {nA : Nat} (f₁ f₂ ft : Assignment nA → Int) (M_inf : Int)
    (c₁ c₂ : Int) {x : Assignment nA} (hx : x ∈ allAssignments nA)
    (h1 : -f₁ x ≤ c₁) (h2 : -f₂ x ≤ c₂) :
    -ft x ≤ foldlMaxInt f₁ f₂ ft M_inf c₁ c₂ := by
  have hmono : ∀ (zs : List (Assignment nA)) (b' : Int), b' ≤ zs.foldl (fun best z =>
      if decide (-f₁ z ≤ c₁) && decide (-f₂ z ≤ c₂) then max best (-ft z) else best) b' := by
    intro zs
    induction zs with
    | nil => intro b'; exact le_refl _
    | cons w ws ihw =>
        intro b'
        simp only [List.foldl_cons]
        split_ifs
        · exact le_trans (le_max_left _ _) (ihw _)
        · exact ihw _
  suffices hgen : ∀ (xs : List (Assignment nA)) (b : Int),
      x ∈ xs → -ft x ≤ xs.foldl (fun best y =>
        if decide (-f₁ y ≤ c₁) && decide (-f₂ y ≤ c₂) then max best (-ft y) else best) b ∧
      b ≤ xs.foldl (fun best y =>
        if decide (-f₁ y ≤ c₁) && decide (-f₂ y ≤ c₂) then max best (-ft y) else best) b from
    (hgen (allAssignments nA) (-M_inf) hx).1
  intro xs
  induction xs with
  | nil => intro b hmem; cases hmem
  | cons y ys ih =>
      intro b hmem
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hg : (decide (-f₁ x ≤ c₁) && decide (-f₂ x ≤ c₂)) = true :=
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true h1, decide_eq_true h2⟩
        simp only [hg, ↓reduceIte]
        exact ⟨le_trans (le_max_right _ _) (hmono ys _), le_trans (le_max_left _ _) (hmono ys _)⟩
      · by_cases hg : (decide (-f₁ y ≤ c₁) && decide (-f₂ y ≤ c₂)) = true
        · have ⟨ih1, ih2⟩ := ih (max b (-ft y)) hrest
          simp only [hg, ↓reduceIte]
          exact ⟨ih1, le_trans (le_max_left _ _) ih2⟩
        · have hgf : (decide (-f₁ y ≤ c₁) && decide (-f₂ y ≤ c₂)) = false :=
            Bool.eq_false_iff.mpr hg
          have ⟨ih1, ih2⟩ := ih b hrest
          simp only [hgf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ih1, ih2⟩

private theorem foldlMaxInt_cases {nA : Nat} (f₁ f₂ ft : Assignment nA → Int) (M_inf : Int)
    (c₁ c₂ : Int) :
    foldlMaxInt f₁ f₂ ft M_inf c₁ c₂ = -M_inf ∨
    ∃ x : Assignment nA, -f₁ x ≤ c₁ ∧ -f₂ x ≤ c₂ ∧ foldlMaxInt f₁ f₂ ft M_inf c₁ c₂ = -ft x := by
  suffices hgen : ∀ (xs : List (Assignment nA)) (b : Int),
      (b = -M_inf ∨ ∃ x : Assignment nA, -f₁ x ≤ c₁ ∧ -f₂ x ≤ c₂ ∧ b = -ft x) →
      let res := xs.foldl (fun best y =>
        if decide (-f₁ y ≤ c₁) && decide (-f₂ y ≤ c₂) then max best (-ft y) else best) b
      res = -M_inf ∨ ∃ x : Assignment nA, -f₁ x ≤ c₁ ∧ -f₂ x ≤ c₂ ∧ res = -ft x from
    hgen (allAssignments nA) (-M_inf) (Or.inl rfl)
  intro xs
  induction xs with
  | nil => intro b hb; exact hb
  | cons y ys ih =>
      intro b hb
      simp only [List.foldl_cons]
      apply ih
      by_cases hg : (decide (-f₁ y ≤ c₁) && decide (-f₂ y ≤ c₂)) = true
      · simp only [hg, ↓reduceIte]
        have hg' := Bool.and_eq_true_iff.mp hg
        have hy1 : -f₁ y ≤ c₁ := of_decide_eq_true hg'.1
        have hy2 : -f₂ y ≤ c₂ := of_decide_eq_true hg'.2
        by_cases hle : b ≤ -ft y
        · rw [max_eq_right hle]
          exact Or.inr ⟨y, hy1, hy2, rfl⟩
        · rw [max_eq_left (Int.le_of_not_le hle)]
          exact hb
      · have hgf : (decide (-f₁ y ≤ c₁) && decide (-f₂ y ≤ c₂)) = false :=
          Bool.eq_false_iff.mpr hg
        simp only [hgf, Bool.false_eq_true, ↓reduceIte]
        exact hb

private def foldlMinInt {nB : Nat} (g₁ g₂ gt : Assignment nB → Int) (M_inf : Int)
    (d₁ d₂ : Int) : Int :=
  (allAssignments nB).foldl
    (fun best y => if decide (d₁ ≤ g₁ y) && decide (d₂ ≤ g₂ y) then min best (gt y) else best)
    M_inf

private theorem foldlMinInt_le_of_mem {nB : Nat} (g₁ g₂ gt : Assignment nB → Int) (M_inf : Int)
    (d₁ d₂ : Int) {y : Assignment nB} (hy : y ∈ allAssignments nB)
    (h1 : d₁ ≤ g₁ y) (h2 : d₂ ≤ g₂ y) :
    foldlMinInt g₁ g₂ gt M_inf d₁ d₂ ≤ gt y := by
  have hmono : ∀ (zs : List (Assignment nB)) (b' : Int), zs.foldl (fun best z =>
      if decide (d₁ ≤ g₁ z) && decide (d₂ ≤ g₂ z) then min best (gt z) else best) b' ≤ b' := by
    intro zs
    induction zs with
    | nil => intro b'; exact le_refl _
    | cons z zs ihz =>
        intro b'
        simp only [List.foldl_cons]
        split_ifs
        · exact le_trans (ihz _) (min_le_left _ _)
        · exact ihz _
  suffices hgen : ∀ (ys : List (Assignment nB)) (b : Int),
      y ∈ ys →
      ys.foldl (fun best w =>
        if decide (d₁ ≤ g₁ w) && decide (d₂ ≤ g₂ w) then min best (gt w) else best) b ≤ gt y ∧
      ys.foldl (fun best w =>
        if decide (d₁ ≤ g₁ w) && decide (d₂ ≤ g₂ w) then min best (gt w) else best) b ≤ b from
    (hgen (allAssignments nB) M_inf hy).1
  intro ys
  induction ys with
  | nil => intro b hmem; cases hmem
  | cons w ws ih =>
      intro b hmem
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hg : (decide (d₁ ≤ g₁ y) && decide (d₂ ≤ g₂ y)) = true :=
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true h1, decide_eq_true h2⟩
        simp only [hg, ↓reduceIte]
        exact ⟨le_trans (hmono ws _) (min_le_right _ _), le_trans (hmono ws _) (min_le_left _ _)⟩
      · by_cases hg : (decide (d₁ ≤ g₁ w) && decide (d₂ ≤ g₂ w)) = true
        · have ⟨ih1, ih2⟩ := ih (min b (gt w)) hrest
          simp only [hg, ↓reduceIte]
          exact ⟨ih1, le_trans ih2 (min_le_left _ _)⟩
        · have hgf : (decide (d₁ ≤ g₁ w) && decide (d₂ ≤ g₂ w)) = false :=
            Bool.eq_false_iff.mpr hg
          have ⟨ih1, ih2⟩ := ih b hrest
          simp only [hgf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨ih1, ih2⟩

private theorem foldlMinInt_cases {nB : Nat} (g₁ g₂ gt : Assignment nB → Int) (M_inf : Int)
    (d₁ d₂ : Int) :
    foldlMinInt g₁ g₂ gt M_inf d₁ d₂ = M_inf ∨
    ∃ y : Assignment nB, d₁ ≤ g₁ y ∧ d₂ ≤ g₂ y ∧ foldlMinInt g₁ g₂ gt M_inf d₁ d₂ = gt y := by
  suffices hgen : ∀ (ys : List (Assignment nB)) (b : Int),
      (b = M_inf ∨ ∃ y : Assignment nB, d₁ ≤ g₁ y ∧ d₂ ≤ g₂ y ∧ b = gt y) →
      let res := ys.foldl (fun best w =>
        if decide (d₁ ≤ g₁ w) && decide (d₂ ≤ g₂ w) then min best (gt w) else best) b
      res = M_inf ∨ ∃ y : Assignment nB, d₁ ≤ g₁ y ∧ d₂ ≤ g₂ y ∧ res = gt y from
    hgen (allAssignments nB) M_inf (Or.inl rfl)
  intro ys
  induction ys with
  | nil => intro b hb; exact hb
  | cons w ws ih =>
      intro b hb
      simp only [List.foldl_cons]
      apply ih
      by_cases hg : (decide (d₁ ≤ g₁ w) && decide (d₂ ≤ g₂ w)) = true
      · simp only [hg, ↓reduceIte]
        have hg' := Bool.and_eq_true_iff.mp hg
        have hw1 : d₁ ≤ g₁ w := of_decide_eq_true hg'.1
        have hw2 : d₂ ≤ g₂ w := of_decide_eq_true hg'.2
        by_cases hle : gt w ≤ b
        · rw [min_eq_right hle]
          exact Or.inr ⟨w, hw1, hw2, rfl⟩
        · rw [min_eq_left (Int.le_of_not_le hle)]
          exact hb
      · have hgf : (decide (d₁ ≤ g₁ w) && decide (d₂ ≤ g₂ w)) = false :=
          Bool.eq_false_iff.mpr hg
        simp only [hgf, Bool.false_eq_true, ↓reduceIte]
        exact hb

private def stepC1NegVal {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ)
    (M_inf : Int) (z : Assignment nZ) (prev : List (CPLineq (nA + nB + nZ))) (acc : List Int)
    (s : SemCPStep (nA + nB + nZ)) : Int :=
  match s with
  | .axiomNonneg _ => 0
  | .axiomUpper v => if v.val < nA then 1 else 0
  | .axiomIneq l => if l ∈ L.ineqsA then lhsZ l z - l.rhs else 0
  | .semInfer i j concl =>
      let l₁ := prev.getD i (.zero _)
      let l₂ := prev.getD j (.zero _)
      foldlMaxInt (lhsX l₁) (lhsX l₂) (lhsX concl) M_inf (acc.getD i 0) (acc.getD j 0)

private def stepC2Val {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ)
    (M_inf : Int) (z : Assignment nZ) (prev : List (CPLineq (nA + nB + nZ))) (acc : List Int)
    (s : SemCPStep (nA + nB + nZ)) : Int :=
  match s with
  | .axiomNonneg _ => 0
  | .axiomUpper v => if nA ≤ v.val ∧ v.val < nA + nB then -1 else 0
  | .axiomIneq l => if l ∈ L.ineqsA then 0 else l.rhs - lhsZ l z
  | .semInfer i j concl =>
      let l₁ := prev.getD i (.zero _)
      let l₂ := prev.getD j (.zero _)
      foldlMinInt (lhsY l₁) (lhsY l₂) (lhsY concl) M_inf (acc.getD i 0) (acc.getD j 0)

private def evalC1NegList {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ)
    (M_inf : Int) (z : Assignment nZ) :
    List (SemCPStep (nA + nB + nZ)) → List (CPLineq (nA + nB + nZ)) → List Int → List Int
  | [], _, acc => acc
  | s :: ss, prev, acc =>
      evalC1NegList L M_inf z ss (prev ++ [s.ineq]) (acc ++ [stepC1NegVal L M_inf z prev acc s])

private def evalC2List {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ)
    (M_inf : Int) (z : Assignment nZ) :
    List (SemCPStep (nA + nB + nZ)) → List (CPLineq (nA + nB + nZ)) → List Int → List Int
  | [], _, acc => acc
  | s :: ss, prev, acc =>
      evalC2List L M_inf z ss (prev ++ [s.ineq]) (acc ++ [stepC2Val L M_inf z prev acc s])

private theorem evalC1NegList_length {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ)
    (M_inf : Int) (z : Assignment nZ) (ss : List (SemCPStep (nA + nB + nZ)))
    (prev : List (CPLineq (nA + nB + nZ))) (acc : List Int) :
    (evalC1NegList L M_inf z ss prev acc).length = acc.length + ss.length := by
  induction ss generalizing prev acc with
  | nil => exact (Nat.add_zero _).symm
  | cons s rest ih =>
      dsimp only [evalC1NegList]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem evalC2List_length {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ)
    (M_inf : Int) (z : Assignment nZ) (ss : List (SemCPStep (nA + nB + nZ)))
    (prev : List (CPLineq (nA + nB + nZ))) (acc : List Int) :
    (evalC2List L M_inf z ss prev acc).length = acc.length + ss.length := by
  induction ss generalizing prev acc with
  | nil => exact (Nat.add_zero _).symm
  | cons s rest ih =>
      dsimp only [evalC2List]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem evalC1NegList_prefix_getD {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ)
    (M_inf : Int) (z : Assignment nZ) (ss : List (SemCPStep (nA + nB + nZ)))
    (prev : List (CPLineq (nA + nB + nZ))) (acc : List Int) {i : Nat} (hi : i < acc.length) :
    (evalC1NegList L M_inf z ss prev acc).getD i 0 = acc.getD i 0 := by
  induction ss generalizing prev acc with
  | nil => rfl
  | cons s rest ih =>
      dsimp only [evalC1NegList]
      rw [ih _ _ (by rw [List.length_append, List.length_singleton]; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem evalC2List_prefix_getD {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ)
    (M_inf : Int) (z : Assignment nZ) (ss : List (SemCPStep (nA + nB + nZ)))
    (prev : List (CPLineq (nA + nB + nZ))) (acc : List Int) {i : Nat} (hi : i < acc.length) :
    (evalC2List L M_inf z ss prev acc).getD i 0 = acc.getD i 0 := by
  induction ss generalizing prev acc with
  | nil => rfl
  | cons s rest ih =>
      dsimp only [evalC2List]
      rw [ih _ _ (by rw [List.length_append, List.length_singleton]; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem add_mul_nonneg_mono_rat {c : ℚ} (hc : 0 ≤ c) :
    ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → a + c * b ≤ a' + c * b' := fun _ _ _ _ ha hb =>
  add_le_add ha (mul_le_mul_of_nonneg_left hb hc)

private def buildPosZLinGates {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ)) :
    List (Fin nZ) → List (MRCGate nZ) × MRCWire nZ → List (MRCGate nZ) × MRCWire nZ
  | [], st => st
  | k :: ks, (gAcc, wAcc) =>
      let c_k : ℚ := ((max (0 : Int) (l.coeffs (splitVarZ nA nB nZ k)) : Int) : ℚ)
      have hc_nn : 0 ≤ c_k := by
        have h0 : (0 : Int) ≤ max 0 (l.coeffs (splitVarZ nA nB nZ k)) := le_max_left _ _
        dsimp only [c_k]
        exact_mod_cast h0
      let g : MRCGate nZ := .binary (fun a b => a + c_k * b) (add_mul_nonneg_mono_rat hc_nn) wAcc (.var k)
      buildPosZLinGates l ks (gAcc ++ [g], .gate gAcc.length)

private theorem mrc_append1_gates_valid {n : Nat} {gs : List (MRCGate n)} {g : MRCGate n}
    (hgs : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true)
    (hg : g.valid gs.length = true) :
    let gs1 := gs ++ [g]
    ∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid i = true := by
  intro gs1 i hi
  dsimp only [gs1] at hi ⊢
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]; exact hgs i hlt
  · have heq : i = gs.length := by omega
    subst heq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact hg

private theorem buildPosZLinGates_spec {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ))
    (zs : List (Fin nZ)) (hnn : ∀ k ∈ zs, 0 ≤ l.coeffs (splitVarZ nA nB nZ k)) :
    ∀ (gAcc : List (MRCGate nZ)) (w0 : MRCWire nZ) (base : Assignment nZ → Int),
      w0.valid gAcc.length = true →
      (∀ (i : Nat) (hi : i < gAcc.length), gAcc[i].valid i = true) →
      (∀ z : Assignment nZ, w0.eval z (evalMRCGates z gAcc []) = (base z : ℚ)) →
      let res := buildPosZLinGates (nA := nA) (nB := nB) (nZ := nZ) l zs (gAcc, w0)
      res.1.length = gAcc.length + zs.length ∧
      (∀ z k, k < gAcc.length → (evalMRCGates z res.1 []).getD k 0 = (evalMRCGates z gAcc []).getD k 0) ∧
      res.2.valid res.1.length = true ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      (∀ z : Assignment nZ,
        res.2.eval z (evalMRCGates z res.1 []) =
          ((base z + intSum zs (fun k => if z k then l.coeffs (splitVarZ nA nB nZ k) else 0) : Int) : ℚ)) := by
  induction zs with
  | nil =>
      intro gAcc w0 base hw0 hwf hev
      refine ⟨(Nat.add_zero _).symm, fun z k hk => ?_, hw0, hwf, fun z => ?_⟩
      · rfl
      · simpa [buildPosZLinGates, intSum_nil] using hev z
  | cons k ks ih =>
      intro gAcc w0 base hw0 hwf hev
      have hck : 0 ≤ l.coeffs (splitVarZ nA nB nZ k) := hnn k List.mem_cons_self
      let c_k : ℚ := ((max (0 : Int) (l.coeffs (splitVarZ nA nB nZ k)) : Int) : ℚ)
      have hc_nn : 0 ≤ c_k := by
        have h0 : (0 : Int) ≤ max 0 (l.coeffs (splitVarZ nA nB nZ k)) := le_max_left _ _
        dsimp only [c_k]
        exact_mod_cast h0
      let g : MRCGate nZ := .binary (fun a b => a + c_k * b) (add_mul_nonneg_mono_rat hc_nn) w0 (.var k)
      have hg_valid : g.valid gAcc.length = true := by
        dsimp only [g, MRCGate.valid]; rw [hw0]; rfl
      have hwf1 := mrc_append1_gates_valid hwf hg_valid
      have hw1 : (@MRCWire.gate nZ gAcc.length).valid (gAcc ++ [g]).length = true := by
        simp only [MRCWire.valid, List.length_append, List.length_singleton]
        exact decide_eq_true (Nat.lt_succ_self _)
      have hck_eq : c_k = ((l.coeffs (splitVarZ nA nB nZ k) : Int) : ℚ) := by
        dsimp only [c_k]; rw [max_eq_right hck]
      have hev1 : ∀ z : Assignment nZ,
          (@MRCWire.gate nZ gAcc.length).eval z (evalMRCGates z (gAcc ++ [g]) []) =
            ((base z + (if z k then l.coeffs (splitVarZ nA nB nZ k) else 0) : Int) : ℚ) := by
        intro z
        dsimp only [MRCWire.eval]
        rw [evalMRCGates_snoc_getD]
        dsimp only [g, MRCGate.eval]
        rw [hev z, hck_eq]
        change (base z : ℚ) + (l.coeffs (splitVarZ nA nB nZ k) : ℚ) * boolToRat (z k) = _
        cases z k
        · simp [boolToRat]
        · simp [boolToRat, Int.cast_add]
      have hih := ih (fun k' hk' => hnn k' (List.mem_cons_of_mem _ hk'))
        (gAcc ++ [g]) (.gate gAcc.length)
        (fun z => base z + (if z k then l.coeffs (splitVarZ nA nB nZ k) else 0)) hw1 hwf1 hev1
      dsimp only [buildPosZLinGates]
      refine ⟨by rw [hih.1, List.length_append, List.length_singleton, List.length_cons]; omega,
        fun z idx hidx => ?_, hih.2.2.1, hih.2.2.2.1, fun z => ?_⟩
      · have hidx' : idx < (gAcc ++ [g]).length := by
          rw [List.length_append, List.length_singleton]; omega
        rw [hih.2.1 z idx hidx']
        have hlen : (evalMRCGates z gAcc []).length = gAcc.length := by
          rw [evalMRCGates_length, List.length_nil, Nat.zero_add]
        rw [evalMRCGates_append]
        dsimp only [evalMRCGates]
        exact evalMRCGates_prefix_getD z [g] _ (hlen ▸ hidx)
      · rw [hih.2.2.2.2 z, intSum_cons, Int.add_assoc]

private theorem lhsZ_eq_intSum_nonzeroZVars {nA nB nZ : Nat} (l : CPLineq (nA + nB + nZ))
    (z : Assignment nZ) :
    lhsZ l z = intSum (nonzeroZVars l) (fun k => if z k then l.coeffs (splitVarZ nA nB nZ k) else 0) := by
  dsimp only [lhsZ, nonzeroZVars]
  have go : ∀ (ks : List (Fin nZ)),
      intSum ks (fun k => if z k then l.coeffs (splitVarZ nA nB nZ k) else 0) =
      intSum (ks.filter fun k => decide (l.coeffs (splitVarZ nA nB nZ k) ≠ 0))
        (fun k => if z k then l.coeffs (splitVarZ nA nB nZ k) else 0) := by
    intro ks
    induction ks with
    | nil => rfl
    | cons k rest ih =>
        rw [List.filter_cons, intSum_cons]
        by_cases hnz : l.coeffs (splitVarZ nA nB nZ k) ≠ 0
        · simp only [decide_eq_true hnz, ↓reduceIte, intSum_cons, ih]
        · have hz : l.coeffs (splitVarZ nA nB nZ k) = 0 := not_not.mp hnz
          have hf : decide (l.coeffs (splitVarZ nA nB nZ k) ≠ 0) = false := decide_eq_false hnz
          simp only [hf, Bool.false_eq_true, ↓reduceIte, hz]
          cases z k <;> simp [ih]
  exact go (List.finRange nZ)

private def semCPInterpStep {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ) (M_inf : Int)
    (st : List (MRCGate nZ) × List (MRCWire nZ) × List (CPLineq (nA + nB + nZ)))
    (s : SemCPStep (nA + nB + nZ)) :
    List (MRCGate nZ) × List (MRCWire nZ) × List (CPLineq (nA + nB + nZ)) :=
  let gs := st.1
  let ws := st.2.1
  let prev := st.2.2
  match s with
  | .axiomNonneg _ => (gs, ws ++ [.const 0], prev ++ [s.ineq])
  | .axiomUpper v =>
      let w : MRCWire nZ := if v.val < nA then .const 1 else .const 0
      (gs, ws ++ [w], prev ++ [s.ineq])
  | .axiomIneq l =>
      if l ∈ L.ineqsA then
        let res := buildPosZLinGates l (nonzeroZVars l) (gs, .const (-((l.rhs : Int) : ℚ)))
        (res.1, ws ++ [res.2], prev ++ [s.ineq])
      else
        (gs, ws ++ [.const 0], prev ++ [s.ineq])
  | .semInfer i j concl =>
      let l₁ := prev.getD i (.zero _)
      let l₂ := prev.getD j (.zero _)
      let w₁ := ws.getD i (.const 0)
      let w₂ := ws.getD j (.const 0)
      let g : MRCGate nZ := .binary (foldlMaxRat (lhsX l₁) (lhsX l₂) (lhsX concl) M_inf)
        (fun _ _ _ _ h1 h2 => foldlMaxRat_mono _ _ _ M_inf h1 h2) w₁ w₂
      (gs ++ [g], ws ++ [.gate gs.length], prev ++ [s.ineq])

/-- Extract a monotone real circuit interpolant `MonotoneRealCircuit nZ` from any
`SemCPLineqProof L.toList` over a split inequality system `L : SplitCPLineqs nA nB nZ`
(Filmus–Hrubeš–Lauria 2016 Theorem 3). -/
def extractSemCPRealInterpolant {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ)
    (π : SemCPLineqProof L.toList) : MonotoneRealCircuit nZ :=
  let M_inf : Int := 4 * (proofAbsBound π.steps : Int)
  let st := π.steps.foldl (semCPInterpStep L M_inf) ([], [], [])
  let wFinal := st.2.1.getD (π.steps.length - 1) (.const 0)
  let gShift : MRCGate nZ := .unary (fun a => a + 1) (fun _ _ h => add_le_add h (le_refl 1)) wFinal
  { gates := st.1 ++ [gShift]
    output := .gate st.1.length }

private theorem semCPInterpSteps_inv {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ)
    (hnn : L.zNonnegInA) (M_inf : Int) :
    ∀ (steps : List (SemCPStep (nA + nB + nZ)))
      (gs0 : List (MRCGate nZ)) (ws0 : List (MRCWire nZ)) (prev0 : List (CPLineq (nA + nB + nZ)))
      (cs0 : Assignment nZ → List Int),
      ws0.length = prev0.length →
      (∀ z, (cs0 z).length = prev0.length) →
      (∀ w ∈ ws0, w.valid gs0.length = true) →
      (∀ (i : Nat) (hi : i < gs0.length), gs0[i].valid i = true) →
      (∀ z i, i < prev0.length →
        (ws0.getD i (.const 0)).eval z (evalMRCGates z gs0 []) = (((cs0 z).getD i 0 : Int) : ℚ)) →
      semCPStepsValid L.toList prev0 steps →
      let st := steps.foldl (semCPInterpStep L M_inf) (gs0, ws0, prev0)
      let gs := st.1
      let ws := st.2.1
      let prev := st.2.2
      prev = semCPRun prev0 steps ∧
      gs.length ≤ gs0.length + max 1 (maxZNonzero (nA := nA) (nB := nB) (nZ := nZ) L.ineqsA) * steps.length ∧
      ws.length = prev.length ∧
      (∀ w ∈ ws, w.valid gs.length = true) ∧
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) ∧
      (∀ z i, i < prev.length →
        (ws.getD i (.const 0)).eval z (evalMRCGates z gs []) =
          (((evalC1NegList L M_inf z steps prev0 (cs0 z)).getD i 0 : Int) : ℚ)) := by
  intro steps
  induction steps with
  | nil =>
      intro gs0 ws0 prev0 cs0 hwp hcp hwfW hwfG hev _
      refine ⟨rfl, by simp, hwp, hwfW, hwfG, hev⟩
  | cons s ss ih =>
      intro gs0 ws0 prev0 cs0 hwp hcp hwfW hwfG hev hval
      dsimp only [semCPStepsValid] at hval
      have hval1 := hval.1
      have hval2 := hval.2
      let stepRes := semCPInterpStep L M_inf (gs0, ws0, prev0) s
      let gs1 := stepRes.1
      let ws1 := stepRes.2.1
      let prev1 := prev0 ++ [s.ineq]
      let cs1 : Assignment nZ → List Int := fun z =>
        cs0 z ++ [stepC1NegVal L M_inf z prev0 (cs0 z) s]
      have hprev1_eq : stepRes.2.2 = prev1 := by
        cases s <;> dsimp only [stepRes, semCPInterpStep, prev1]
        all_goals (try split_ifs)
        all_goals rfl
      have hstep_props :
          gs1.length ≤ gs0.length + max 1 (maxZNonzero (nA := nA) (nB := nB) (nZ := nZ) L.ineqsA) ∧
          ws1.length = prev1.length ∧
          (∀ w ∈ ws1, w.valid gs1.length = true) ∧
          (∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid i = true) ∧
          (∀ z i, i < prev1.length →
            (ws1.getD i (.const 0)).eval z (evalMRCGates z gs1 []) = (((cs1 z).getD i 0 : Int) : ℚ)) := by
        cases s with
        | axiomNonneg v =>
            refine ⟨Nat.le_add_right _ _, by simp [ws1, stepRes, semCPInterpStep, prev1, hwp],
              fun w hw => ?_, hwfG, fun z i hi => ?_⟩
            · simp only [ws1, stepRes, semCPInterpStep, List.mem_append, List.mem_singleton] at hw
              rcases hw with hw | rfl
              · exact hwfW w hw
              · rfl
            · rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i < prev0.length
              · have hltw : i < ws0.length := hwp ▸ hlt
                have hltc : i < (cs0 z).length := (hcp z) ▸ hlt
                simp only [ws1, stepRes, semCPInterpStep, cs1, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left hltw, List.getElem?_append_left hltc]
                exact hev z i hlt
              · have heq : i = prev0.length := by omega
                subst heq
                have hwr : (ws0 ++ [MRCWire.const 0]).getD prev0.length (.const 0) = .const 0 := by
                  rw [← hwp, list_getD_append_eq]
                have hcr : (cs1 z).getD prev0.length 0 = 0 := by
                  dsimp only [cs1, stepC1NegVal]; rw [← hcp z, list_getD_append_eq]
                dsimp only [ws1, stepRes, semCPInterpStep]
                rw [hwr, hcr]; rfl
        | axiomUpper v =>
            refine ⟨Nat.le_add_right _ _, by simp [ws1, stepRes, semCPInterpStep, prev1, hwp],
              fun w hw => ?_, hwfG, fun z i hi => ?_⟩
            · simp only [ws1, stepRes, semCPInterpStep, List.mem_append, List.mem_singleton] at hw
              rcases hw with hw | rfl
              · exact hwfW w hw
              · split_ifs <;> rfl
            · rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i < prev0.length
              · have hltw : i < ws0.length := hwp ▸ hlt
                have hltc : i < (cs0 z).length := (hcp z) ▸ hlt
                simp only [ws1, stepRes, semCPInterpStep, cs1, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left hltw, List.getElem?_append_left hltc]
                exact hev z i hlt
              · have heq : i = prev0.length := by omega
                subst heq
                have hwr : (ws0 ++ [if v.val < nA then MRCWire.const 1 else .const 0]).getD
                    prev0.length (.const 0) = if v.val < nA then .const 1 else .const 0 := by
                  rw [← hwp, list_getD_append_eq]
                have hcr : (cs1 z).getD prev0.length 0 = if v.val < nA then 1 else 0 := by
                  dsimp only [cs1, stepC1NegVal]; rw [← hcp z, list_getD_append_eq]
                dsimp only [ws1, stepRes, semCPInterpStep]
                rw [hwr, hcr]
                split_ifs <;> rfl
        | axiomIneq l =>
            by_cases hlA : l ∈ L.ineqsA
            · have hsp := buildPosZLinGates_spec l (nonzeroZVars l)
                (fun k _ => hnn l hlA k) gs0 (.const (-((l.rhs : Int) : ℚ))) (fun _ => -l.rhs)
                rfl hwfG (fun _ => rfl)
              let res := buildPosZLinGates l (nonzeroZVars l) (gs0, .const (-((l.rhs : Int) : ℚ)))
              have hgs1_eq : gs1 = res.1 := by simp [gs1, stepRes, semCPInterpStep, hlA, res]
              have hws1_eq : ws1 = ws0 ++ [res.2] := by simp [ws1, stepRes, semCPInterpStep, hlA, res]
              have hlen_z : (nonzeroZVars l).length ≤ max 1 (maxZNonzero L.ineqsA) :=
                le_trans (length_nonzeroZVars_le_maxZNonzero hlA) (le_max_right _ _)
              refine ⟨by rw [hgs1_eq, hsp.1]; omega,
                by rw [hws1_eq]; simp [prev1, hwp],
                fun w hw => ?_, hgs1_eq ▸ hsp.2.2.2.1, fun z i hi => ?_⟩
              · rw [hws1_eq, List.mem_append, List.mem_singleton] at hw
                rcases hw with hw | rfl
                · exact MRCWire.valid_mono (by rw [hgs1_eq, hsp.1]; omega) (hwfW w hw)
                · exact hgs1_eq ▸ hsp.2.2.1
              · rw [List.length_append, List.length_singleton] at hi
                by_cases hlt : i < prev0.length
                · have hltw : i < ws0.length := hwp ▸ hlt
                  have hltc : i < (cs0 z).length := (hcp z) ▸ hlt
                  rw [hws1_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left hltw,
                    ← List.getD_eq_getElem?_getD]
                  have hc_eq : (cs1 z).getD i 0 = (cs0 z).getD i 0 := by
                    dsimp only [cs1]
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hltc]
                    rfl
                  rw [hc_eq, ← hev z i hlt]
                  have hwv := hwfW (ws0.getD i (.const 0)) (by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltw, Option.getD_some]
                    exact List.getElem_mem hltw)
                  rw [hgs1_eq]
                  cases hw : ws0.getD i (.const 0) with
                  | const _ => rfl
                  | var _ => rfl
                  | gate idx =>
                      dsimp only [MRCWire.eval]
                      have hidx : idx < gs0.length := by
                        rw [hw, MRCWire.valid, decide_eq_true_eq] at hwv; exact hwv
                      exact hsp.2.1 z idx hidx
                · have heq : i = prev0.length := by omega
                  subst heq
                  rw [hws1_eq, ← hwp, list_getD_append_eq]
                  have hcr : (cs1 z).getD ws0.length 0 = lhsZ l z - l.rhs := by
                    rw [hwp]
                    dsimp only [cs1, stepC1NegVal]
                    rw [← hcp z, list_getD_append_eq]
                    simp only [hlA, ↓reduceIte]
                  rw [hcr, hgs1_eq, hsp.2.2.2.2 z, ← lhsZ_eq_intSum_nonzeroZVars l z]
                  have hint : ((-l.rhs + lhsZ l z : Int) : ℚ) = ((lhsZ l z - l.rhs : Int) : ℚ) := by
                    congr 1; omega
                  exact hint
            · have hgs1_eq : gs1 = gs0 := by simp [gs1, stepRes, semCPInterpStep, hlA]
              have hws1_eq : ws1 = ws0 ++ [.const 0] := by simp [ws1, stepRes, semCPInterpStep, hlA]
              refine ⟨by rw [hgs1_eq]; exact Nat.le_add_right _ _,
                by rw [hws1_eq]; simp [prev1, hwp],
                fun w hw => ?_, hgs1_eq ▸ hwfG, fun z i hi => ?_⟩
              · rw [hws1_eq, List.mem_append, List.mem_singleton] at hw
                rcases hw with hw | rfl
                · rw [hgs1_eq]; exact hwfW w hw
                · rfl
              · rw [List.length_append, List.length_singleton] at hi
                by_cases hlt : i < prev0.length
                · have hltw : i < ws0.length := hwp ▸ hlt
                  have hltc : i < (cs0 z).length := (hcp z) ▸ hlt
                  rw [hws1_eq, hgs1_eq]
                  dsimp only [cs1, stepC1NegVal]
                  simp only [hlA, Bool.false_eq_true, ↓reduceIte,
                    List.getD_eq_getElem?_getD, List.getElem?_append_left hltw,
                    List.getElem?_append_left hltc]
                  exact hev z i hlt
                · have heq : i = prev0.length := by omega
                  subst heq
                  rw [hws1_eq, ← hwp, list_getD_append_eq]
                  have hcr : (cs1 z).getD ws0.length 0 = 0 := by
                    rw [hwp]
                    dsimp only [cs1, stepC1NegVal]
                    rw [← hcp z, list_getD_append_eq]
                    simp only [hlA, Bool.false_eq_true, ↓reduceIte]
                  rw [hcr]; rfl
        | semInfer i j concl =>
            let l₁ := prev0.getD i (.zero _)
            let l₂ := prev0.getD j (.zero _)
            let w₁ := ws0.getD i (.const 0)
            let w₂ := ws0.getD j (.const 0)
            let g : MRCGate nZ := .binary (foldlMaxRat (lhsX l₁) (lhsX l₂) (lhsX concl) M_inf)
              (fun _ _ _ _ h1 h2 => foldlMaxRat_mono _ _ _ M_inf h1 h2) w₁ w₂
            have hi_lt : i < prev0.length := hval1.1
            have hj_lt : j < prev0.length := hval1.2.1
            have hiw : i < ws0.length := hwp ▸ hi_lt
            have hjw : j < ws0.length := hwp ▸ hj_lt
            have hw₁_val : w₁.valid gs0.length = true := hwfW w₁ (by
              dsimp only [w₁]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw,
                Option.getD_some]; exact List.getElem_mem hiw)
            have hw₂_val : w₂.valid gs0.length = true := hwfW w₂ (by
              dsimp only [w₂]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjw,
                Option.getD_some]; exact List.getElem_mem hjw)
            have hg_val : g.valid gs0.length = true := by
              dsimp only [g, MRCGate.valid]; rw [hw₁_val, hw₂_val]; rfl
            have hwf1 := mrc_append1_gates_valid hwfG hg_val
            have hgs1_eq : gs1 = gs0 ++ [g] := by rfl
            have hws1_eq : ws1 = ws0 ++ [.gate gs0.length] := by rfl
            refine ⟨by
                rw [hgs1_eq, List.length_append, List.length_singleton]
                exact Nat.add_le_add_left (le_max_left _ _) _,
              by rw [hws1_eq]; simp [prev1, hwp], fun w hw => ?_, hgs1_eq ▸ hwf1, fun z idx hidx => ?_⟩
            · rw [hws1_eq, List.mem_append, List.mem_singleton] at hw
              rcases hw with hw | rfl
              · exact MRCWire.valid_mono
                  (by rw [hgs1_eq, List.length_append]; exact Nat.le_add_right _ _) (hwfW w hw)
              · rw [hgs1_eq, MRCWire.valid, List.length_append, List.length_singleton]
                exact decide_eq_true (Nat.lt_succ_self _)
            · rw [List.length_append, List.length_singleton] at hidx
              by_cases hlt : idx < prev0.length
              · have hltw : idx < ws0.length := hwp ▸ hlt
                have hltc : idx < (cs0 z).length := (hcp z) ▸ hlt
                rw [hws1_eq, List.getD_eq_getElem?_getD, List.getElem?_append_left hltw,
                  ← List.getD_eq_getElem?_getD]
                have hc_eq : (cs1 z).getD idx 0 = (cs0 z).getD idx 0 := by
                  dsimp only [cs1]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hltc]
                  rfl
                rw [hc_eq, ← hev z idx hlt, hgs1_eq]
                have hwv := hwfW (ws0.getD idx (.const 0)) (by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltw, Option.getD_some]
                  exact List.getElem_mem hltw)
                exact MRCWire.eval_append z gs0 [g] hwv
              · have heq : idx = prev0.length := by omega
                subst heq
                rw [hws1_eq, ← hwp, list_getD_append_eq]
                have hcr : (cs1 z).getD ws0.length 0 =
                    foldlMaxInt (lhsX l₁) (lhsX l₂) (lhsX concl) M_inf ((cs0 z).getD i 0) ((cs0 z).getD j 0) := by
                  rw [hwp]; dsimp only [cs1, stepC1NegVal]; rw [← hcp z, list_getD_append_eq]
                rw [hcr, hgs1_eq]
                dsimp only [MRCWire.eval]
                rw [evalMRCGates_snoc_getD]
                dsimp only [g, MRCGate.eval]
                rw [hev z i hi_lt, hev z j hj_lt]
                exact foldlMaxRat_eq_cast_foldlMaxInt _ _ _ M_inf _ _
      have hcp1 : ∀ z, (cs1 z).length = prev1.length := fun z => by
        dsimp only [cs1, stepC1NegVal, prev1]; rw [List.length_append, List.length_append, hcp z]
        simp only [List.length_singleton]
      have hih := ih gs1 ws1 prev1 cs1 hstep_props.2.1 hcp1 hstep_props.2.2.1 hstep_props.2.2.2.1
        hstep_props.2.2.2.2 hval2
      have hstep_fold : (s :: ss).foldl (semCPInterpStep L M_inf) (gs0, ws0, prev0) =
          ss.foldl (semCPInterpStep L M_inf) (gs1, ws1, prev1) := by
        change ss.foldl (semCPInterpStep L M_inf) (gs1, ws1, stepRes.2.2) = _
        rw [hprev1_eq]
      rw [hstep_fold]
      refine ⟨hih.1, le_trans hih.2.1 ?_, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, fun z k hk => ?_⟩
      · have hle := hstep_props.1
        rw [List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
      · rw [hih.2.2.2.2.2 z k hk]
        rfl

private theorem semCP_dual_bounds {nA nB nZ : Nat} (L : SplitCPLineqs nA nB nZ)
    (steps : List (SemCPStep (nA + nB + nZ))) (hval : semCPStepsValid L.toList [] steps) :
    let M_inf : Int := 4 * (proofAbsBound steps : Int)
    ∀ z : Assignment nZ,
      let cs1 := evalC1NegList L M_inf z steps [] []
      let cs2 := evalC2List L M_inf z steps [] []
      (∀ i (hi : i < steps.length),
        -(proofAbsBound steps : Int) ≤ -(cs1.getD i 0) ∧
        -(proofAbsBound steps : Int) ≤ cs2.getD i 0 ∧
        (steps[i].ineq.rhs - lhsZ steps[i].ineq z ≤ -(cs1.getD i 0) + cs2.getD i 0) ∧
        (∀ x, L.evalA x z → -(lhsX steps[i].ineq x) ≤ cs1.getD i 0) ∧
        (∀ y, L.evalB y z → cs2.getD i 0 ≤ lhsY steps[i].ineq y)) := by
  intro M_inf z
  have hgo : ∀ (ss : List (SemCPStep (nA + nB + nZ)))
      (prev : List (CPLineq (nA + nB + nZ))) (acc1 acc2 : List Int),
      prev.length = acc1.length →
      prev.length = acc2.length →
      (∀ s ∈ ss, ineqAbsBound s.ineq ≤ proofAbsBound steps) →
      (∀ i < prev.length,
        (∀ a : Assignment (nA + nB + nZ),
          ((prev.getD i (.zero _)).lhs a).natAbs + (prev.getD i (.zero _)).rhs.natAbs < proofAbsBound steps) ∧
        -(proofAbsBound steps : Int) ≤ -(acc1.getD i 0) ∧
        -(proofAbsBound steps : Int) ≤ acc2.getD i 0 ∧
        ((prev.getD i (.zero _)).rhs - lhsZ (prev.getD i (.zero _)) z ≤ -(acc1.getD i 0) + acc2.getD i 0) ∧
        (∀ x, L.evalA x z → -(lhsX (prev.getD i (.zero _)) x) ≤ acc1.getD i 0) ∧
        (∀ y, L.evalB y z → acc2.getD i 0 ≤ lhsY (prev.getD i (.zero _)) y)) →
      semCPStepsValid L.toList prev ss →
      ∀ i < (semCPRun prev ss).length,
        -(proofAbsBound steps : Int) ≤ -((evalC1NegList L M_inf z ss prev acc1).getD i 0) ∧
        -(proofAbsBound steps : Int) ≤ (evalC2List L M_inf z ss prev acc2).getD i 0 ∧
        (((semCPRun prev ss).getD i (.zero _)).rhs - lhsZ ((semCPRun prev ss).getD i (.zero _)) z ≤
          -((evalC1NegList L M_inf z ss prev acc1).getD i 0) +
          (evalC2List L M_inf z ss prev acc2).getD i 0) ∧
        (∀ x, L.evalA x z →
          -(lhsX ((semCPRun prev ss).getD i (.zero _)) x) ≤
            (evalC1NegList L M_inf z ss prev acc1).getD i 0) ∧
        (∀ y, L.evalB y z →
          (evalC2List L M_inf z ss prev acc2).getD i 0 ≤
            lhsY ((semCPRun prev ss).getD i (.zero _)) y) := by
    intro ss
    induction ss with
    | nil =>
        intro prev acc1 acc2 _ _ _ hinv _ i hi
        have h := hinv i hi
        exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    | cons s rest ih =>
        intro prev acc1 acc2 hpa1 hpa2 hssb hinv hvs
        have h2pb := two_le_proofAbsBound steps
        have hsb := hssb s List.mem_cons_self
        have hrestb : ∀ s' ∈ rest, ineqAbsBound s'.ineq ≤ proofAbsBound steps :=
          fun s' hs' => hssb s' (List.mem_cons_of_mem _ hs')
        let v1 : Int := stepC1NegVal L M_inf z prev acc1 s
        let v2 : Int := stepC2Val L M_inf z prev acc2 s
        have hs_nat : ∀ a : Assignment (nA + nB + nZ),
            (s.ineq.lhs a).natAbs + s.ineq.rhs.natAbs < proofAbsBound steps := fun a =>
          lt_of_lt_of_le (lhs_natAbs_le_ineqAbsBound s.ineq a) hsb
        have hs_xyz : ∀ x y z',
            (lhsX s.ineq x).natAbs + s.ineq.rhs.natAbs < proofAbsBound steps ∧
            (lhsY s.ineq y).natAbs + s.ineq.rhs.natAbs < proofAbsBound steps ∧
            (lhsZ s.ineq z').natAbs + s.ineq.rhs.natAbs < proofAbsBound steps := fun x y z' => by
          have h := lhsX_lhsY_lhsZ_natAbs_le s.ineq x y z'
          omega
        have hs_prop :
            -(proofAbsBound steps : Int) ≤ -v1 ∧
            -(proofAbsBound steps : Int) ≤ v2 ∧
            (s.ineq.rhs - lhsZ s.ineq z ≤ -v1 + v2) ∧
            (∀ x, L.evalA x z → -(lhsX s.ineq x) ≤ v1) ∧
            (∀ y, L.evalB y z → v2 ≤ lhsY s.ineq y) := by
          cases s with
          | axiomNonneg v =>
              have hx_nn : ∀ x, 0 ≤ lhsX (SemCPStep.axiomNonneg v).ineq x := fun x =>
                intSum_nonneg_local fun i _ => by
                  dsimp only [SemCPStep.ineq]; cases x i <;> cases ((splitVarX nA nB nZ i) == v) <;> decide
              have hy_nn : ∀ y, 0 ≤ lhsY (SemCPStep.axiomNonneg v).ineq y := fun y =>
                intSum_nonneg_local fun j _ => by
                  dsimp only [SemCPStep.ineq]; cases y j <;> cases ((splitVarY nA nB nZ j) == v) <;> decide
              have hz_nn : 0 ≤ lhsZ (SemCPStep.axiomNonneg v).ineq z :=
                intSum_nonneg_local fun k _ => by
                  dsimp only [SemCPStep.ineq]; cases z k <;> cases ((splitVarZ nA nB nZ k) == v) <;> decide
              have hv1_eq : v1 = 0 := rfl
              have hv2_eq : v2 = 0 := rfl
              dsimp only [SemCPStep.ineq] at hz_nn
              refine ⟨by rw [hv1_eq]; omega, by rw [hv2_eq]; omega,
                by rw [hv1_eq, hv2_eq]; dsimp only [SemCPStep.ineq]; omega,
                fun x _ => by have := hx_nn x; rw [hv1_eq]; omega,
                fun y _ => by have := hy_nn y; rw [hv2_eq]; omega⟩
          | axiomUpper v =>
              have hxy_eval : ∀ x y z', (SemCPStep.axiomUpper v).ineq.lhs (splitAssign x y z') =
                  if splitAssign x y z' v then -1 else 0 := fun x y z' => by
                dsimp only [SemCPStep.ineq, CPLineq.lhs]
                rw [intSum_single_local (List.nodup_finRange _) (List.mem_finRange v)
                  (fun w _ hne => by
                    have hbf : (w == v) = false := decide_eq_false hne
                    cases splitAssign x y z' w <;> simp only [hbf, Bool.false_eq_true, ↓reduceIte])]
                simp
              have hxb : ∀ x, lhsX (SemCPStep.axiomUpper v).ineq x =
                  if h : v.val < nA then (if x ⟨v.val, h⟩ then -1 else 0) else 0 := by
                intro x
                have he := hxy_eval x (fun _ => false) (fun _ => false)
                rw [cpLineq_lhs_split] at he
                have hy0 : lhsY (SemCPStep.axiomUpper v).ineq (fun _ => false) = 0 :=
                  intSum_zero_local fun _ _ => rfl
                have hz0 : lhsZ (SemCPStep.axiomUpper v).ineq (fun _ => false) = 0 :=
                  intSum_zero_local fun _ _ => rfl
                rw [hy0, hz0] at he
                by_cases h1 : v.val < nA
                · simp only [splitAssign, h1, ↓reduceDIte, Int.add_zero] at he
                  rw [he]; simp only [h1, ↓reduceDIte]
                · by_cases h2 : v.val < nA + nB
                  · simp only [splitAssign, h1, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Int.add_zero] at he
                    rw [he]; simp only [h1, ↓reduceDIte]
                  · simp only [splitAssign, h1, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Int.add_zero] at he
                    rw [he]; simp only [h1, ↓reduceDIte]
              have hyb : ∀ y, lhsY (SemCPStep.axiomUpper v).ineq y =
                  if h : nA ≤ v.val ∧ v.val < nA + nB then
                    (if y ⟨v.val - nA, by omega⟩ then -1 else 0)
                  else 0 := by
                intro y
                have he := hxy_eval (fun _ => false) y (fun _ => false)
                rw [cpLineq_lhs_split] at he
                have hx0 : lhsX (SemCPStep.axiomUpper v).ineq (fun _ => false) = 0 :=
                  intSum_zero_local fun _ _ => rfl
                have hz0 : lhsZ (SemCPStep.axiomUpper v).ineq (fun _ => false) = 0 :=
                  intSum_zero_local fun _ _ => rfl
                rw [hx0, hz0] at he
                by_cases h1 : v.val < nA
                · have hno : ¬ (nA ≤ v.val ∧ v.val < nA + nB) := by omega
                  simp only [splitAssign, h1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
                    Int.zero_add, Int.add_zero] at he
                  rw [he]; simp only [hno, ↓reduceDIte]
                · by_cases h2 : v.val < nA + nB
                  · have hyes : nA ≤ v.val ∧ v.val < nA + nB := ⟨Nat.le_of_not_lt h1, h2⟩
                    have hcond : (nA ≤ v.val ∧ v.val < nA + nB) = True := eq_true hyes
                    simp only [splitAssign, h1, h2, ↓reduceDIte, Int.zero_add, Int.add_zero] at he
                    rw [he]; simp only [hcond, ↓reduceDIte]
                  · have hno : ¬ (nA ≤ v.val ∧ v.val < nA + nB) := by omega
                    simp only [splitAssign, h1, h2, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte,
                      Int.zero_add, Int.add_zero] at he
                    rw [he]; simp only [hno, ↓reduceDIte]
              have hzb : -1 ≤ lhsZ (SemCPStep.axiomUpper v).ineq z := by
                have he := hxy_eval (fun _ => false) (fun _ => false) z
                rw [cpLineq_lhs_split] at he
                have hx0 : lhsX (SemCPStep.axiomUpper v).ineq (fun _ => false) = 0 :=
                  intSum_zero_local fun _ _ => rfl
                have hy0 : lhsY (SemCPStep.axiomUpper v).ineq (fun _ => false) = 0 :=
                  intSum_zero_local fun _ _ => rfl
                rw [hx0, hy0] at he
                cases splitAssign (fun _ => false) (fun _ => false) z v <;> simp at he <;> omega
              refine ⟨by dsimp only [v1, stepC1NegVal]; split_ifs <;> omega,
                by dsimp only [v2, stepC2Val]; split_ifs <;> omega,
                ?_, fun x _ => ?_, fun y _ => ?_⟩
              · dsimp only [v1, v2, stepC1NegVal, stepC2Val, SemCPStep.ineq]
                by_cases h1 : v.val < nA
                · have h2 : ¬ (nA ≤ v.val ∧ v.val < nA + nB) := by omega
                  have hz0 : lhsZ (SemCPStep.axiomUpper v).ineq z = 0 :=
                    intSum_zero_local fun k _ => by
                      have hne : (splitVarZ nA nB nZ k == v) = false := decide_eq_false (by
                        intro heq; have := congrArg Fin.val heq; dsimp only [splitVarZ] at this; omega)
                      cases z k <;> simp only [SemCPStep.ineq, hne, Bool.false_eq_true, ↓reduceIte]
                  dsimp only [SemCPStep.ineq] at hz0
                  simp only [h1, h2, ↓reduceIte, hz0]
                  omega
                · by_cases h2 : v.val < nA + nB
                  · have hyes : nA ≤ v.val ∧ v.val < nA + nB := ⟨Nat.le_of_not_lt h1, h2⟩
                    have hz0 : lhsZ (SemCPStep.axiomUpper v).ineq z = 0 :=
                      intSum_zero_local fun k _ => by
                        have hne : (splitVarZ nA nB nZ k == v) = false := decide_eq_false (by
                          intro heq; have := congrArg Fin.val heq; dsimp only [splitVarZ] at this; omega)
                        cases z k <;> simp only [SemCPStep.ineq, hne, Bool.false_eq_true, ↓reduceIte]
                    dsimp only [SemCPStep.ineq] at hz0
                    simp only [h1, hyes, Bool.false_eq_true, ↓reduceIte, hz0]
                    omega
                  · have hno : ¬ (nA ≤ v.val ∧ v.val < nA + nB) := by omega
                    simp only [h1, hno, Bool.false_eq_true, ↓reduceIte]
                    have := hzb
                    dsimp only [SemCPStep.ineq] at this
                    omega
              · rw [hxb x]; dsimp only [v1, stepC1NegVal]; split_ifs <;> omega
              · rw [hyb y]; dsimp only [v2, stepC2Val]; split_ifs <;> omega
          | axiomIneq l =>
              by_cases hlA : l ∈ L.ineqsA
              · have hlim := (hs_xyz (fun _ => false) (fun _ => false) z).2.2
                dsimp only [SemCPStep.ineq] at hlim
                have hv1_eq : v1 = lhsZ l z - l.rhs := by simp [v1, stepC1NegVal, hlA]
                have hv2_eq : v2 = 0 := by simp [v2, stepC2Val, hlA]
                refine ⟨by rw [hv1_eq]; omega, by rw [hv2_eq]; omega,
                  by rw [hv1_eq, hv2_eq]; dsimp only [SemCPStep.ineq]; omega, fun x hxA => ?_, fun y _ => ?_⟩
                · have hev := hxA l hlA
                  rw [CPLineq.eval_eq_true_iff, cpLineq_lhs_split,
                    lhsY_eq_zero_of_onlyXZ (L.onlyXZ l hlA)] at hev
                  rw [hv1_eq]; dsimp only [SemCPStep.ineq]; omega
                · dsimp only [SemCPStep.ineq]
                  rw [hv2_eq, lhsY_eq_zero_of_onlyXZ (L.onlyXZ l hlA)]
              · have hlB : l ∈ L.ineqsB := by
                  have hm := List.mem_append.mp hvs.1
                  exact hm.resolve_left hlA
                have hlim := (hs_xyz (fun _ => false) (fun _ => false) z).2.2
                dsimp only [SemCPStep.ineq] at hlim
                have hv1_eq : v1 = 0 := by simp [v1, stepC1NegVal, hlA]
                have hv2_eq : v2 = l.rhs - lhsZ l z := by simp [v2, stepC2Val, hlA]
                refine ⟨by rw [hv1_eq]; omega, by rw [hv2_eq]; omega,
                  by rw [hv1_eq, hv2_eq]; dsimp only [SemCPStep.ineq]; omega, fun x _ => ?_, fun y hyB => ?_⟩
                · dsimp only [SemCPStep.ineq]
                  rw [hv1_eq, lhsX_eq_zero_of_onlyYZ (L.onlyYZ l hlB)]
                  omega
                · have hev := hyB l hlB
                  rw [CPLineq.eval_eq_true_iff, cpLineq_lhs_split,
                    lhsX_eq_zero_of_onlyYZ (L.onlyYZ l hlB)] at hev
                  rw [hv2_eq]; dsimp only [SemCPStep.ineq]; omega
          | semInfer i j concl =>
              have hi_lt : i < prev.length := hvs.1.1
              have hj_lt : j < prev.length := hvs.1.2.1
              have hsnd := hvs.1.2.2
              let l₁ := prev.getD i (.zero _)
              let l₂ := prev.getD j (.zero _)
              have hinv_i := hinv i hi_lt
              have hinv_j := hinv j hj_lt
              have hv1_def : v1 = foldlMaxInt (lhsX l₁) (lhsX l₂) (lhsX concl) M_inf
                  (acc1.getD i 0) (acc1.getD j 0) := rfl
              have hv2_def : v2 = foldlMinInt (lhsY l₁) (lhsY l₂) (lhsY concl) M_inf
                  (acc2.getD i 0) (acc2.getD j 0) := rfl
              have hv1_lb : -(proofAbsBound steps : Int) ≤ -v1 := by
                rcases foldlMaxInt_cases (lhsX l₁) (lhsX l₂) (lhsX concl) M_inf
                    (acc1.getD i 0) (acc1.getD j 0) with hinf | ⟨x0, _, _, hxeq⟩
                · rw [hv1_def, hinf]
                  dsimp only [M_inf]
                  omega
                · rw [hv1_def, hxeq]
                  have hlim := (hs_xyz x0 (fun _ => false) z).1
                  dsimp only [SemCPStep.ineq] at hlim
                  omega
              have hv2_lb : -(proofAbsBound steps : Int) ≤ v2 := by
                rcases foldlMinInt_cases (lhsY l₁) (lhsY l₂) (lhsY concl) M_inf
                    (acc2.getD i 0) (acc2.getD j 0) with hinf | ⟨y0, _, _, hyeq⟩
                · rw [hv2_def, hinf]; dsimp only [M_inf]; omega
                · rw [hv2_def, hyeq]
                  have hlim := (hs_xyz (fun _ => false) y0 z).2.1
                  dsimp only [SemCPStep.ineq] at hlim
                  omega
              have hdual : concl.rhs - lhsZ concl z ≤ -v1 + v2 := by
                have hlim_z := (hs_xyz (fun _ => false) (fun _ => false) z).2.2
                dsimp only [SemCPStep.ineq] at hlim_z
                rcases foldlMaxInt_cases (lhsX l₁) (lhsX l₂) (lhsX concl) M_inf
                    (acc1.getD i 0) (acc1.getD j 0) with hinf1 | ⟨x0, hx1, hx2, hxeq⟩
                · rw [hv1_def, hinf1]
                  have := hv2_lb
                  dsimp only [M_inf]
                  omega
                · rcases foldlMinInt_cases (lhsY l₁) (lhsY l₂) (lhsY concl) M_inf
                      (acc2.getD i 0) (acc2.getD j 0) with hinf2 | ⟨y0, hy1, hy2, hyeq⟩
                  · rw [hv1_def, hxeq, hv2_def, hinf2]
                    have hlim_x0 := (hs_xyz x0 (fun _ => false) z).1
                    dsimp only [SemCPStep.ineq] at hlim_x0
                    dsimp only [M_inf]
                    omega
                  · have hsat1 : l₁.eval (splitAssign x0 y0 z) = true := by
                      rw [CPLineq.eval_eq_true_iff, cpLineq_lhs_split]
                      have hi_sum := hinv_i.2.2.2.1
                      change l₁.rhs - lhsZ l₁ z ≤ -(acc1.getD i 0) + acc2.getD i 0 at hi_sum
                      omega
                    have hsat2 : l₂.eval (splitAssign x0 y0 z) = true := by
                      rw [CPLineq.eval_eq_true_iff, cpLineq_lhs_split]
                      have hj_sum := hinv_j.2.2.2.1
                      change l₂.rhs - lhsZ l₂ z ≤ -(acc1.getD j 0) + acc2.getD j 0 at hj_sum
                      omega
                    have hconcl := hsnd (splitAssign x0 y0 z) hsat1 hsat2
                    rw [CPLineq.eval_eq_true_iff, cpLineq_lhs_split] at hconcl
                    rw [hv1_def, hv2_def, hxeq, hyeq]
                    omega
              refine ⟨hv1_lb, hv2_lb, hdual, fun x hx => ?_, fun y hy => ?_⟩
              · exact foldlMaxInt_le_of_mem _ _ _ M_inf _ _ (allAssignments_complete x)
                  (hinv_i.2.2.2.2.1 x hx) (hinv_j.2.2.2.2.1 x hx)
              · exact foldlMinInt_le_of_mem _ _ _ M_inf _ _ (allAssignments_complete y)
                  (hinv_i.2.2.2.2.2 y hy) (hinv_j.2.2.2.2.2 y hy)
        have hih := ih (prev ++ [s.ineq]) (acc1 ++ [v1]) (acc2 ++ [v2])
          (by simp [hpa1]) (by simp [hpa2]) hrestb (fun k hk => by
            rw [List.length_append, List.length_singleton] at hk
            by_cases hlt : k < prev.length
            · have hk1 : k < acc1.length := hpa1 ▸ hlt
              have hk2 : k < acc2.length := hpa2 ▸ hlt
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
                List.getElem?_append_left hk1, List.getElem?_append_left hk2]
              exact hinv k hlt
            · have heq : k = prev.length := by omega
              subst heq
              have hr0 : (prev ++ [s.ineq]).getD prev.length (.zero _) = s.ineq := list_getD_append_eq _ _ _
              have hr1 : (acc1 ++ [v1]).getD prev.length 0 = v1 := by
                rw [hpa1]; exact list_getD_append_eq _ _ _
              have hr2 : (acc2 ++ [v2]).getD prev.length 0 = v2 := by
                rw [hpa2]; exact list_getD_append_eq _ _ _
              rw [hr0, hr1, hr2]
              exact ⟨hs_nat, hs_prop⟩) hvs.2
        dsimp only [evalC1NegList, evalC2List, semCPRun]
        exact hih
  have hall := hgo steps [] [] [] rfl rfl (fun s hs => ineqAbsBound_le_proofAbsBound steps s hs)
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) hval
  intro _ _ i hi
  have hi' : i < (semCPRun [] steps).length := by
    rw [semCPRun_length, List.length_nil, Nat.zero_add]; exact hi
  have hres := hall i hi'
  have hget : (semCPRun [] steps).getD i (.zero _) = steps[i].ineq := semCPRun_getD_eq_step steps hi
  rw [hget] at hres
  exact hres

/-- **Filmus–Hrubeš–Lauria (2016) Theorem 3 — Monotone Real Feasible Interpolation for
Semantic Cutting Planes over Split Inequality Systems
(`semCP_extracts_monotone_real_interpolant_ineqs`, `[propext, Quot.sound, Classical.choice]`):**
Given `L : SplitCPLineqs nA nB nZ` with `L.zNonnegInA` and any `π : SemCPLineqProof L.toList`,
`extractSemCPRealInterpolant L π` is a well-formed `MonotoneRealCircuit nZ` of size
`≤ max 1 (maxZNonzero L.ineqsA) * π.size + 1` separating `{ z | ∃ x, L.evalA x z }` (`≥ 1`)
from `{ z | ∃ y, L.evalB y z }` (`≤ 0`). -/
theorem semCP_extracts_monotone_real_interpolant_ineqs {nA nB nZ : Nat}
    (L : SplitCPLineqs nA nB nZ) (hnn : L.zNonnegInA) (π : SemCPLineqProof L.toList) :
    let I := extractSemCPRealInterpolant L π
    I.WellFormed ∧
    I.size ≤ max 1 (maxZNonzero (nA := nA) (nB := nB) (nZ := nZ) L.ineqsA) * π.size + 1 ∧
    SeparatesMRC I
      (fun z => ∃ x : Assignment nA, L.evalA x z)
      (fun z => ∃ y : Assignment nB, L.evalB y z) := by
  let M_inf : Int := 4 * (proofAbsBound π.steps : Int)
  have hinv := semCPInterpSteps_inv L hnn M_inf π.steps [] [] [] (fun _ => [])
    rfl (fun _ => rfl) (fun _ h => by cases h)
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
    (fun _ _ hi => False.elim (Nat.not_lt_zero _ hi))
    π.valid
  obtain ⟨hprev_eq, hgs_le, hwp, hwfW, hwfG, hev⟩ := hinv
  let st := π.steps.foldl (semCPInterpStep L M_inf) ([], [], [])
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.steps.length - 1 < st.2.2.length := by
    rw [hprev_eq, semCPRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hlast_w : π.steps.length - 1 < st.2.1.length := hwp ▸ hlast_lt
  let wFinal := st.2.1.getD (π.steps.length - 1) (.const 0)
  have hwFinal_mem : wFinal ∈ st.2.1 := by
    dsimp only [wFinal]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_w, Option.getD_some]
    exact List.getElem_mem hlast_w
  have hwFinal_val : wFinal.valid st.1.length = true := hwfW wFinal hwFinal_mem
  let gShift : MRCGate nZ := .unary (fun a => a + 1) (fun _ _ h => add_le_add h (le_refl 1)) wFinal
  have hgShift_val : gShift.valid st.1.length = true := hwFinal_val
  have hout_val : (@MRCWire.gate nZ st.1.length).valid (st.1 ++ [gShift]).length = true := by
    simp only [MRCWire.valid, List.length_append, List.length_singleton]
    exact decide_eq_true (Nat.lt_succ_self _)
  have hcontra := π.last_contra
  dsimp only [CPLineq.isContradiction] at hcontra
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hcontra
  obtain ⟨hcoeffs0, hrhs1⟩ := hcontra
  let lFinal := (semCPRun [] π.steps).getD (π.steps.length - 1) (.zero _)
  have hlFinal_eq : lFinal = π.steps[π.steps.length - 1].ineq :=
    semCPRun_getD_eq_step π.steps (Nat.sub_lt hpos Nat.one_pos)
  have hlhsX0 : ∀ x, lhsX lFinal x = 0 := fun x =>
    intSum_zero_local fun a _ => by
      have hc := hcoeffs0 (splitVarX nA nB nZ a) (List.mem_finRange _)
      change (if x a then lFinal.coeffs (splitVarX nA nB nZ a) else 0) = 0
      dsimp only [lFinal]; rw [hc]; cases x a <;> rfl
  have hlhsY0 : ∀ y, lhsY lFinal y = 0 := fun y =>
    intSum_zero_local fun b _ => by
      have hc := hcoeffs0 (splitVarY nA nB nZ b) (List.mem_finRange _)
      change (if y b then lFinal.coeffs (splitVarY nA nB nZ b) else 0) = 0
      dsimp only [lFinal]; rw [hc]; cases y b <;> rfl
  have hlhsZ0 : ∀ z, lhsZ lFinal z = 0 := fun z =>
    intSum_zero_local fun k _ => by
      have hc := hcoeffs0 (splitVarZ nA nB nZ k) (List.mem_finRange _)
      change (if z k then lFinal.coeffs (splitVarZ nA nB nZ k) else 0) = 0
      dsimp only [lFinal]; rw [hc]; cases z k <;> rfl
  have hdual := semCP_dual_bounds L π.steps π.valid
  refine ⟨⟨hout_val, mrc_append1_gates_valid hwfG hgShift_val⟩, ?_, ?_, ?_⟩
  · dsimp only [extractSemCPRealInterpolant, MonotoneRealCircuit.size, SemCPLineqProof.size]
    rw [List.length_append, List.length_singleton]
    have hgs0 : ([] : List (MRCGate nZ)).length = 0 := rfl
    change st.1.length + 1 ≤ max 1 (maxZNonzero L.ineqsA) * π.steps.length + 1
    dsimp only [st] at hgs_le ⊢
    rw [hgs0, Nat.zero_add] at hgs_le
    omega
  · intro z ⟨x, hx⟩
    have hdz := hdual z (π.steps.length - 1) (Nat.sub_lt hpos Nat.one_pos)
    have hx_le : 0 ≤ (evalC1NegList L (4 * (proofAbsBound π.steps : Int)) z π.steps [] []).getD
        (π.steps.length - 1) 0 := by
      have h1 := hdz.2.2.2.1 x hx
      rw [← hlFinal_eq, hlhsX0 x] at h1
      omega
    dsimp only [extractSemCPRealInterpolant, MonotoneRealCircuit.eval, MRCWire.eval]
    rw [evalMRCGates_snoc_getD]
    dsimp only [MRCGate.eval]
    change wFinal.eval z (evalMRCGates z st.1 []) + 1 ≥ 1
    dsimp only [M_inf, wFinal, st] at hev ⊢
    rw [hev z (π.steps.length - 1) hlast_lt]
    have hq : (0 : ℚ) ≤ ((evalC1NegList L (4 * (proofAbsBound π.steps : Int)) z π.steps [] []).getD
        (π.steps.length - 1) 0 : ℚ) := by
      exact_mod_cast hx_le
    linarith
  · intro z ⟨y, hy⟩
    have hdz := hdual z (π.steps.length - 1) (Nat.sub_lt hpos Nat.one_pos)
    have hy_le : (evalC2List L (4 * (proofAbsBound π.steps : Int)) z π.steps [] []).getD
        (π.steps.length - 1) 0 ≤ 0 := by
      have h1 := hdz.2.2.2.2 y hy
      rw [← hlFinal_eq, hlhsY0 y] at h1
      exact h1
    have hsum : 1 ≤ -((evalC1NegList L (4 * (proofAbsBound π.steps : Int)) z π.steps [] []).getD
        (π.steps.length - 1) 0) +
        (evalC2List L (4 * (proofAbsBound π.steps : Int)) z π.steps [] []).getD (π.steps.length - 1) 0 := by
      have h1 := hdz.2.2.1
      have hr : 1 ≤ lFinal.rhs := hrhs1
      rw [← hlFinal_eq] at h1
      rw [hlhsZ0 z] at h1
      omega
    have hc1_ge1 : 1 ≤ -((evalC1NegList L (4 * (proofAbsBound π.steps : Int)) z π.steps [] []).getD
        (π.steps.length - 1) 0) := by
      omega
    dsimp only [extractSemCPRealInterpolant, MonotoneRealCircuit.eval, MRCWire.eval]
    rw [evalMRCGates_snoc_getD]
    dsimp only [MRCGate.eval]
    change wFinal.eval z (evalMRCGates z st.1 []) + 1 ≤ 0
    dsimp only [M_inf, wFinal, st] at hev ⊢
    rw [hev z (π.steps.length - 1) hlast_lt]
    have hq : ((evalC1NegList L (4 * (proofAbsBound π.steps : Int)) z π.steps [] []).getD
        (π.steps.length - 1) 0 : ℚ) ≤ -1 := by
      exact_mod_cast (show (evalC1NegList L (4 * (proofAbsBound π.steps : Int)) z π.steps [] []).getD
        (π.steps.length - 1) 0 ≤ -1 by omega)
    linarith

private theorem castSemCPLineqProof_size {n : Nat} {b₁ b₂ : List (CPLineq n)}
    (h : b₁ = b₂) (π : SemCPLineqProof b₁) :
    (h ▸ π : SemCPLineqProof b₂).size = π.size := by
  subst h; rfl

/-- **Filmus–Hrubeš–Lauria (2016) Theorem 3 (CNF Form — `semCP_extracts_monotone_real_interpolant`):**
For any `SplitCNF nA nB nZ` with `S.zPosOnlyInA`, every `SemCPProof S.toCNF` yields a well-formed
`MonotoneRealCircuit nZ` of size `≤ max 1 (maxZLiterals S.clausesA) * π.size + 1` separating
`{ z | ∃ x, S.evalA x z = true }` from `{ z | ∃ y, S.evalB y z = true }`. -/
theorem semCP_extracts_monotone_real_interpolant {nA nB nZ : Nat}
    (S : SplitCNF nA nB nZ) (hposA : S.zPosOnlyInA) (π : SemCPProof S.toCNF) :
    let L := splitCNFToCPLineqs S
    let π' : SemCPLineqProof L.toList := (splitCNFToCPLineqs_toList S).symm ▸ π
    let I := extractSemCPRealInterpolant L π'
    I.WellFormed ∧
    I.size ≤ max 1 (maxZLiterals S.clausesA) * π.size + 1 ∧
    SeparatesMRC I
      (fun z => ∃ x : Assignment nA, S.evalA x z = true)
      (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  intro L π' I
  have h := semCP_extracts_monotone_real_interpolant_ineqs L (splitCNFToCPLineqs_zNonnegInA S hposA) π'
  have hmax : max 1 (maxZNonzero (nA := nA) (nB := nB) (nZ := nZ) L.ineqsA) ≤
      max 1 (maxZLiterals S.clausesA) := by
    have hm := maxZNonzero_splitCNF_le S
    dsimp only [L]
    omega
  have hsz_eq : π'.size = π.size := castSemCPLineqProof_size (splitCNFToCPLineqs_toList S).symm π
  refine ⟨h.1, ?_, fun z ⟨x, hx⟩ => h.2.2.1 z ⟨x, splitCNFToCPLineqs_evalA S hx⟩,
    fun z ⟨y, hy⟩ => h.2.2.2 z ⟨y, splitCNFToCPLineqs_evalB S hy⟩⟩
  calc I.size ≤ max 1 (maxZNonzero (nA := nA) (nB := nB) (nZ := nZ) L.ineqsA) * π'.size + 1 := h.2.1
    _ ≤ max 1 (maxZLiterals S.clausesA) * π.size + 1 := by
        rw [hsz_eq]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hmax) 1

/-- **Filmus–Hrubeš–Lauria (2016) Corollary 5 — Exponential `2 ^ Ω(n ^ (1/8))` Semantic Cutting
Planes Lower Bound for `Clique–Coloring` (`semCP_clique_coloring_exp_lb`):**
For every `t ≥ 2` and `n ≥ 2048 * t ^ 8`, every 2-premise semantic Cutting Planes refutation
`π : SemCPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF` has size `2 ^ t ≤ π.size + 1`
(and `2 ^ t - 1 ≤ π.size`). -/
theorem semCP_clique_coloring_exp_lb {t n : Nat}
    (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n)
    (π : SemCPProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ t ≤ π.size + 1 ∧ 2 ^ t - 1 ≤ π.size := by
  let S := cliqueColoringSplitCNF n (t ^ 2 + 1)
  have hinterp := semCP_extracts_monotone_real_interpolant S (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1)) π
  have hmax1 : max 1 (maxZLiterals S.clausesA) = 1 :=
    Nat.max_eq_left (cliqueColoringSplitCNF_maxZLiterals_le_one n (t ^ 2 + 1))
  obtain ⟨_, hsz, hA, hB⟩ := hinterp
  rw [hmax1, Nat.one_mul] at hsz
  let I := extractSemCPRealInterpolant (splitCNFToCPLineqs S) ((splitCNFToCPLineqs_toList S).symm ▸ π)
  have hsep : SeparatesMRCCliqueColoring n (t ^ 2 + 1) I :=
    ⟨fun K hK => hA (cliqueAssign K) (cliqueColoringSplitCNF_evalA_of_clique hK),
     fun col => hB (coloringAssign col) (cliqueColoringSplitCNF_evalB_of_coloring col)⟩
  have hlow := monotone_real_circuit_clique_coloring_exp_lb ht hn
    (strictlySeparatesMRCCliqueColoring_of_separates hsep)
  change I.size ≤ π.size + 1 at hsz
  exact ⟨Nat.le_trans hlow hsz, by omega⟩

/-- **Superpolynomial Semantic Cutting Planes Lower Bound for `Clique–Coloring`
(`semCP_clique_coloring_superpoly_lb`):**
For every degree `d` and constant `A`, for sufficiently large `n` there exists `k ≤ n` such that
every `SemCPProof (cliqueColoringSplitCNF n k).toCNF` has size strictly exceeding `A * n ^ d`. -/
theorem semCP_clique_coloring_superpoly_lb (A d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧
        ∀ π : SemCPProof (cliqueColoringSplitCNF n k).toCNF, A * n ^ d < π.size := by
  obtain ⟨N, hN⟩ := monotone_real_circuit_clique_coloring_superpoly (A + 1) d
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨k, hkn, hbound⟩ := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  refine ⟨k, hkn, fun π => ?_⟩
  let S := cliqueColoringSplitCNF n k
  have hinterp := semCP_extracts_monotone_real_interpolant S (cliqueColoringSplitCNF_zPosOnlyInA n k) π
  have hmax1 : max 1 (maxZLiterals S.clausesA) = 1 :=
    Nat.max_eq_left (cliqueColoringSplitCNF_maxZLiterals_le_one n k)
  obtain ⟨_, hsz, hA, hB⟩ := hinterp
  rw [hmax1, Nat.one_mul] at hsz
  let I := extractSemCPRealInterpolant (splitCNFToCPLineqs S) ((splitCNFToCPLineqs_toList S).symm ▸ π)
  have hsep : SeparatesMRCCliqueColoring n k I :=
    ⟨fun K hK => hA (cliqueAssign K) (cliqueColoringSplitCNF_evalA_of_clique hK),
     fun col => hB (coloringAssign col) (cliqueColoringSplitCNF_evalB_of_coloring col)⟩
  have hlt := hbound I (strictlySeparatesMRCCliqueColoring_of_separates hsep)
  have hnd : 1 ≤ n ^ d := Nat.pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one
    (Nat.le_trans (Nat.le_max_right _ _) hn))
  have h1 : A * n ^ d + 1 ≤ (A + 1) * n ^ d := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  change I.size ≤ π.size + 1 at hsz
  omega


/-! ## Section 3: Proof Composition, Reindexing, Linear Equations & Slack Elimination
    (Filmus–Hrubeš–Lauria 2016 Section 4.1: Propositions 7 & 8) -/

/-- Extensionality for `CPLineq n`. -/
theorem cpLineq_ext {n : Nat} {l₁ l₂ : CPLineq n}
    (hc : l₁.coeffs = l₂.coeffs) (hr : l₁.rhs = l₂.rhs) : l₁ = l₂ := by
  cases l₁; cases l₂; simp only [CPLineq.mk.injEq]; exact ⟨hc, hr⟩

/-- Translate a `CPProof cnf` into a `SyntacticCPLineqProof (cnf.map clauseToCPLineq)` of the
exact same line count. -/
def cpProofToLineqProof {n : Nat} {cnf : CNF n} (π : CPProof cnf) :
    SyntacticCPLineqProof (cnf.map clauseToCPLineq) :=
  let steps' := π.steps.map cpStepToLineqStep
  have hspec : ∀ (ss : List (CPStep n)) (prev : List (CPLineq n)),
      cpStepsValid cnf prev ss = true →
      cpLineqStepsValid (cnf.map clauseToCPLineq) prev (ss.map cpStepToLineqStep) = true ∧
      cpLineqRun prev (ss.map cpStepToLineqStep) = cpRun prev ss := by
    intro ss
    induction ss with
    | nil => intro prev _; exact ⟨rfl, rfl⟩
    | cons s ss ih =>
        intro prev hv
        simp only [cpStepsValid, Bool.and_eq_true] at hv
        have heq : (cpStepToLineqStep s).ineq prev = s.ineq prev := by cases s <;> rfl
        have hval : (cpStepToLineqStep s).isValid (cnf.map clauseToCPLineq) prev = true := by
          cases s with
          | axiomNonneg _ => rfl
          | axiomUpper _ => rfl
          | axiomClause c =>
              dsimp only [cpStepToLineqStep, CPLineqStep.isValid]
              exact decide_eq_true (List.mem_map_of_mem (of_decide_eq_true hv.1))
          | add i j => exact hv.1
          | scale k i => exact hv.1
          | div d i => exact hv.1
        have hih := ih (prev ++ [s.ineq prev]) hv.2
        simp only [List.map_cons, cpLineqStepsValid, cpLineqRun, cpRun, heq,
          Bool.and_eq_true, hval, true_and]
        exact hih
  have hsp := hspec π.steps [] π.valid
  { steps := steps'
    valid := hsp.1
    nonempty := fun h => π.nonempty (List.eq_nil_of_map_eq_nil h)
    last_contra := by
      dsimp only [steps']
      rw [List.length_map, hsp.2]
      exact π.last_contra }

private def findClauseForIneq {n : Nat} : CNF n → CPLineq n → Clause n
  | [], _ => []
  | c :: cs, l => if clauseToCPLineq c == l then c else findClauseForIneq cs l

private theorem findClauseForIneq_spec {n : Nat} {cnf : CNF n} {l : CPLineq n}
    (hl : l ∈ cnf.map clauseToCPLineq) :
    findClauseForIneq cnf l ∈ cnf ∧ clauseToCPLineq (findClauseForIneq cnf l) = l := by
  induction cnf with
  | nil => simp at hl
  | cons c cs ih =>
      simp only [List.map_cons, List.mem_cons] at hl
      dsimp only [findClauseForIneq]
      by_cases heq : clauseToCPLineq c = l
      · have hbt : (clauseToCPLineq c == l) = true := beq_iff_eq.mpr heq
        simp only [hbt, ↓reduceIte]
        exact ⟨List.mem_cons_self, heq⟩
      · have hbf : (clauseToCPLineq c == l) = false := beq_false_of_ne heq
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hmem : l ∈ cs.map clauseToCPLineq := hl.resolve_left (fun h => heq h.symm)
        have hih := ih hmem
        exact ⟨List.mem_cons_of_mem _ hih.1, hih.2⟩

private def lineqStepToCPStep {n : Nat} (cnf : CNF n) : CPLineqStep n → CPStep n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomIneq l => .axiomClause (findClauseForIneq cnf l)
  | .add i j => .add i j
  | .scale k i => .scale k i
  | .div d i => .div d i

/-- Translate any `SyntacticCPLineqProof (cnf.map clauseToCPLineq)` back into a `CPProof cnf`
with identical line count. -/
def lineqProofToCPProof {n : Nat} {cnf : CNF n}
    (π : SyntacticCPLineqProof (cnf.map clauseToCPLineq)) : CPProof cnf :=
  let steps' := π.steps.map (lineqStepToCPStep cnf)
  have hspec : ∀ (ss : List (CPLineqStep n)) (prev : List (CPLineq n)),
      cpLineqStepsValid (cnf.map clauseToCPLineq) prev ss = true →
      cpStepsValid cnf prev (ss.map (lineqStepToCPStep cnf)) = true ∧
      cpRun prev (ss.map (lineqStepToCPStep cnf)) = cpLineqRun prev ss := by
    intro ss
    induction ss with
    | nil => intro prev _; exact ⟨rfl, rfl⟩
    | cons s ss ih =>
        intro prev hv
        simp only [cpLineqStepsValid, Bool.and_eq_true] at hv
        have heq : (lineqStepToCPStep cnf s).ineq prev = s.ineq prev := by
          cases s with
          | axiomNonneg _ => rfl
          | axiomUpper _ => rfl
          | axiomIneq l =>
              dsimp only [lineqStepToCPStep, CPStep.ineq, CPLineqStep.ineq]
              exact (findClauseForIneq_spec (of_decide_eq_true hv.1)).2
          | add _ _ => rfl
          | scale _ _ => rfl
          | div _ _ => rfl
        have hval : (lineqStepToCPStep cnf s).isValid cnf prev = true := by
          cases s with
          | axiomNonneg _ => rfl
          | axiomUpper _ => rfl
          | axiomIneq l =>
              dsimp only [lineqStepToCPStep, CPStep.isValid]
              exact decide_eq_true (findClauseForIneq_spec (of_decide_eq_true hv.1)).1
          | add _ _ => exact hv.1
          | scale _ _ => exact hv.1
          | div _ _ => exact hv.1
        have hih := ih (prev ++ [s.ineq prev]) hv.2
        simp only [List.map_cons, cpStepsValid, cpRun, cpLineqRun, heq,
          Bool.and_eq_true, hval, true_and]
        exact hih
  have hsp := hspec π.steps [] π.valid
  { steps := steps'
    valid := hsp.1
    nonempty := fun h => π.nonempty (List.eq_nil_of_map_eq_nil h)
    last_contra := by
      dsimp only [steps']
      rw [List.length_map, hsp.2]
      exact π.last_contra }

@[simp] private theorem cpLineq_scale_one {n : Nat} (l : CPLineq n) : l.scale 1 = l := by
  cases l
  refine cpLineq_ext (funext fun v => ?_) ?_ <;> dsimp only [CPLineq.scale] <;> omega

/-- Relocate a `CPLineqStep` from base `base₂` after a derivation prefix of length `off` that
already contains each `l ∈ base₂` at index `idx l`. -/
def shiftLineqStep {n : Nat} (idx : CPLineq n → Nat) (off : Nat) :
    CPLineqStep n → CPLineqStep n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomIneq l => .scale 1 (idx l)
  | .add i j => .add (off + i) (off + j)
  | .scale k i => .scale k (off + i)
  | .div d i => .div d (off + i)

private theorem list_getD_append_right {α : Type} (a b : List α) (k : Nat) (d : α) :
    (a ++ b).getD (a.length + k) d = b.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

private theorem cpLineqRun_shift_spec {n : Nat} (base₁ base₂ : List (CPLineq n))
    (pre : List (CPLineq n)) (idx : CPLineq n → Nat)
    (hidx : ∀ l ∈ base₂, idx l < pre.length ∧ pre.getD (idx l) (.zero n) = l) :
    ∀ (steps : List (CPLineqStep n)) (prev : List (CPLineq n)),
      cpLineqStepsValid base₂ prev steps = true →
      cpLineqStepsValid base₁ (pre ++ prev) (steps.map (shiftLineqStep idx pre.length)) = true ∧
      cpLineqRun (pre ++ prev) (steps.map (shiftLineqStep idx pre.length)) =
        pre ++ cpLineqRun prev steps := by
  intro steps
  induction steps with
  | nil => intro prev _; exact ⟨rfl, rfl⟩
  | cons s ss ih =>
      intro prev hv
      simp only [cpLineqStepsValid, Bool.and_eq_true] at hv
      have hs_eq : (shiftLineqStep idx pre.length s).ineq (pre ++ prev) = s.ineq prev := by
        cases s with
        | axiomNonneg _ => rfl
        | axiomUpper _ => rfl
        | axiomIneq l =>
            have hi := hidx l (of_decide_eq_true hv.1)
            dsimp only [shiftLineqStep, CPLineqStep.ineq]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi.1,
              ← List.getD_eq_getElem?_getD, hi.2, cpLineq_scale_one]
        | add i j =>
            dsimp only [shiftLineqStep, CPLineqStep.ineq]
            rw [list_getD_append_right, list_getD_append_right]
        | scale k i =>
            dsimp only [shiftLineqStep, CPLineqStep.ineq]
            rw [list_getD_append_right]
        | div d i =>
            dsimp only [shiftLineqStep, CPLineqStep.ineq]
            rw [list_getD_append_right]
      have hs_val : (shiftLineqStep idx pre.length s).isValid base₁ (pre ++ prev) = true := by
        cases s with
        | axiomNonneg _ => rfl
        | axiomUpper _ => rfl
        | axiomIneq l =>
            have hi := hidx l (of_decide_eq_true hv.1)
            dsimp only [shiftLineqStep, CPLineqStep.isValid]
            rw [decide_eq_true_eq, List.length_append]
            omega
        | add i j =>
            dsimp only [shiftLineqStep, CPLineqStep.isValid]
            simp only [CPLineqStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.length_append] at hv ⊢
            exact ⟨by omega, by omega⟩
        | scale k i =>
            dsimp only [shiftLineqStep, CPLineqStep.isValid]
            simp only [CPLineqStep.isValid, decide_eq_true_eq, List.length_append] at hv ⊢
            omega
        | div d i =>
            dsimp only [shiftLineqStep, CPLineqStep.isValid]
            simp only [CPLineqStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, beq_iff_eq, List.length_append] at hv ⊢
            refine ⟨⟨by omega, hv.1.1.2⟩, fun v hv_mem => ?_⟩
            rw [list_getD_append_right]
            exact hv.1.2 v hv_mem
      have hih := ih (prev ++ [s.ineq prev]) hv.2
      simp only [List.map_cons, cpLineqStepsValid, cpLineqRun, hs_eq, Bool.and_eq_true,
        hs_val, true_and]
      rw [← List.append_assoc] at hih
      exact hih

/-- Compose a prefix syntactic derivation of `base₂` from `base₁` with a syntactic refutation
`pi2 : SyntacticCPLineqProof base₂`, yielding a `SyntacticCPLineqProof base₁` of size
`preSteps.length + pi2.size`. -/
def cpLineqCompose {n : Nat} {base₁ base₂ : List (CPLineq n)}
    (preSteps : List (CPLineqStep n)) (hpre : cpLineqStepsValid base₁ [] preSteps = true)
    (idx : CPLineq n → Nat)
    (hidx : ∀ l ∈ base₂,
      idx l < (cpLineqRun [] preSteps).length ∧
      (cpLineqRun [] preSteps).getD (idx l) (.zero n) = l)
    (pi2 : SyntacticCPLineqProof base₂) : SyntacticCPLineqProof base₁ :=
  let pre := cpLineqRun [] preSteps
  let shifted := pi2.steps.map (shiftLineqStep idx pre.length)
  have hsp := cpLineqRun_shift_spec base₁ base₂ pre idx hidx pi2.steps [] pi2.valid
  { steps := preSteps ++ shifted
    valid := by
      rw [List.append_nil] at hsp
      rw [cpLineqStepsValid_append, hpre, Bool.true_and]
      exact hsp.1
    nonempty := fun h => pi2.nonempty (by
      have hm := List.append_eq_nil_iff.mp h
      exact List.eq_nil_of_map_eq_nil hm.2)
    last_contra := by
      rw [List.append_nil] at hsp
      rw [cpLineqRun_append, hsp.2]
      have hlen_pre : pre.length = preSteps.length := by
        dsimp only [pre]; rw [cpLineqRun_length, List.length_nil, Nat.zero_add]
      have hlen_sh : shifted.length = pi2.steps.length := List.length_map _
      have hpos : 0 < pi2.steps.length := List.length_pos_of_ne_nil pi2.nonempty
      rw [List.length_append, hlen_sh, ← hlen_pre]
      have hsub : pre.length + pi2.steps.length - 1 = pre.length + (pi2.steps.length - 1) := by omega
      rw [hsub, list_getD_append_right]
      exact pi2.last_contra }

/-- Length of a `cpLineqCompose` refutation equals `preSteps.length + pi2.size`. -/
theorem cpLineqCompose_size {n : Nat} {base₁ base₂ : List (CPLineq n)}
    (preSteps : List (CPLineqStep n)) (hpre : cpLineqStepsValid base₁ [] preSteps = true)
    (idx : CPLineq n → Nat)
    (hidx : ∀ l ∈ base₂,
      idx l < (cpLineqRun [] preSteps).length ∧
      (cpLineqRun [] preSteps).getD (idx l) (.zero n) = l)
    (pi2 : SyntacticCPLineqProof base₂) :
    (cpLineqCompose preSteps hpre idx hidx pi2).size = preSteps.length + pi2.size := by
  dsimp only [cpLineqCompose, SyntacticCPLineqProof.size]
  rw [List.length_append, List.length_map]

/-- Relocate a `SemCPStep` from `base₂` after a derivation prefix of length `off` containing
every `l ∈ base₂` at `idx l`. -/
def shiftSemCPStep {n : Nat} (idx : CPLineq n → Nat) (off : Nat) : SemCPStep n → SemCPStep n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomIneq l => .semInfer (idx l) (idx l) l
  | .semInfer i j concl => .semInfer (off + i) (off + j) concl

private theorem semCPRun_shift_spec {n : Nat} (base₁ base₂ : List (CPLineq n))
    (pre : List (CPLineq n)) (idx : CPLineq n → Nat)
    (hidx : ∀ l ∈ base₂, idx l < pre.length ∧ pre.getD (idx l) (.zero n) = l) :
    ∀ (steps : List (SemCPStep n)) (prev : List (CPLineq n)),
      semCPStepsValid base₂ prev steps →
      semCPStepsValid base₁ (pre ++ prev) (steps.map (shiftSemCPStep idx pre.length)) ∧
      semCPRun (pre ++ prev) (steps.map (shiftSemCPStep idx pre.length)) =
        pre ++ semCPRun prev steps := by
  intro steps
  induction steps with
  | nil => intro prev _; exact ⟨trivial, rfl⟩
  | cons s ss ih =>
      intro prev hv
      dsimp only [semCPStepsValid] at hv
      have hs_eq : (shiftSemCPStep idx pre.length s).ineq = s.ineq := by
        cases s <;> rfl
      have hs_val : (shiftSemCPStep idx pre.length s).Valid base₁ (pre ++ prev) := by
        cases s with
        | axiomNonneg _ => trivial
        | axiomUpper _ => trivial
        | axiomIneq l =>
            have hi := hidx l hv.1
            refine ⟨by rw [List.length_append]; omega, by rw [List.length_append]; omega,
              fun a h1 _ => ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi.1,
              ← List.getD_eq_getElem?_getD, hi.2] at h1
            exact h1
        | semInfer i j concl =>
            obtain ⟨hi, hj, hsnd⟩ := hv.1
            refine ⟨by rw [List.length_append]; omega, by rw [List.length_append]; omega,
              fun a h1 h2 => ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD] at h1 h2
            exact hsnd a h1 h2
      have hih := ih (prev ++ [s.ineq]) hv.2
      simp only [List.map_cons, semCPStepsValid, semCPRun, hs_eq]
      rw [← List.append_assoc] at hih
      exact ⟨⟨hs_val, hih.1⟩, hih.2⟩

/-- Compose a prefix semantic (or lifted syntactic) derivation of `base₂` from `base₁` with a
`SemCPLineqProof base₂`, giving a `SemCPLineqProof base₁` of size `preSteps.length + pi2.size`. -/
def semCPCompose {n : Nat} {base₁ base₂ : List (CPLineq n)}
    (preSteps : List (SemCPStep n)) (hpre : semCPStepsValid base₁ [] preSteps)
    (idx : CPLineq n → Nat)
    (hidx : ∀ l ∈ base₂,
      idx l < (semCPRun [] preSteps).length ∧
      (semCPRun [] preSteps).getD (idx l) (.zero n) = l)
    (pi2 : SemCPLineqProof base₂) : SemCPLineqProof base₁ :=
  let pre := semCPRun [] preSteps
  let shifted := pi2.steps.map (shiftSemCPStep idx pre.length)
  have hsp := semCPRun_shift_spec base₁ base₂ pre idx hidx pi2.steps [] pi2.valid
  { steps := preSteps ++ shifted
    valid := by
      rw [List.append_nil] at hsp
      exact (semCPStepsValid_append base₁ [] preSteps shifted).mpr ⟨hpre, hsp.1⟩
    nonempty := fun h => pi2.nonempty (by
      have hm := List.append_eq_nil_iff.mp h
      exact List.eq_nil_of_map_eq_nil hm.2)
    last_contra := by
      rw [List.append_nil] at hsp
      rw [semCPRun_append, hsp.2]
      have hlen_pre : pre.length = preSteps.length := by
        dsimp only [pre]; rw [semCPRun_length, List.length_nil, Nat.zero_add]
      have hlen_sh : shifted.length = pi2.steps.length := List.length_map _
      have hpos : 0 < pi2.steps.length := List.length_pos_of_ne_nil pi2.nonempty
      rw [List.length_append, hlen_sh, ← hlen_pre]
      have hsub : pre.length + pi2.steps.length - 1 = pre.length + (pi2.steps.length - 1) := by omega
      rw [hsub, list_getD_append_right]
      exact pi2.last_contra }

/-- Length of a `semCPCompose` refutation equals `preSteps.length + pi2.size`. -/
theorem semCPCompose_size {n : Nat} {base₁ base₂ : List (CPLineq n)}
    (preSteps : List (SemCPStep n)) (hpre : semCPStepsValid base₁ [] preSteps)
    (idx : CPLineq n → Nat)
    (hidx : ∀ l ∈ base₂,
      idx l < (semCPRun [] preSteps).length ∧
      (semCPRun [] preSteps).getD (idx l) (.zero n) = l)
    (pi2 : SemCPLineqProof base₂) :
    (semCPCompose preSteps hpre idx hidx pi2).size = preSteps.length + pi2.size := by
  dsimp only [semCPCompose, SemCPLineqProof.size]
  rw [List.length_append, List.length_map]

/-- Reindex the variables of a `CPLineq n₁` along an equivalence `e : Fin n₁ ≃ Fin n₂`. -/
def cpReindex {n₁ n₂ : Nat} (e : Fin n₁ ≃ Fin n₂) (l : CPLineq n₁) : CPLineq n₂ :=
  ⟨fun v => l.coeffs (e.symm v), l.rhs⟩

private theorem intSum_finRange_equiv {n₁ n₂ : Nat} (e : Fin n₁ ≃ Fin n₂) (f : Fin n₂ → Int) :
    intSum (List.finRange n₁) (fun i => f (e i)) = intSum (List.finRange n₂) f := by
  have hpt : ∀ j ∈ List.finRange n₂,
      f j = intSum (List.finRange n₁) (fun i => if e i == j then f (e i) else 0) := by
    intro j _
    rw [intSum_single_local (List.nodup_finRange n₁) (List.mem_finRange (e.symm j))
      (fun i _ hne => by
        have hne' : e i ≠ j := fun heq => hne (by simp [← heq])
        simp only [beq_false_of_ne hne', Bool.false_eq_true, ↓reduceIte])]
    simp only [Equiv.apply_symm_apply, beq_self_eq_true, ↓reduceIte]
  rw [intSum_congr hpt, intSum_comm]
  refine intSum_congr fun i _ => ?_
  rw [intSum_single_local (List.nodup_finRange n₂) (List.mem_finRange (e i))
    (fun j _ hne => by
      have hne' : e i ≠ j := fun heq => hne heq.symm
      simp only [beq_false_of_ne hne', Bool.false_eq_true, ↓reduceIte])]
  simp only [beq_self_eq_true, ↓reduceIte]

/-- Reindexing preserves linear-form evaluation `lhs`. -/
theorem cpReindex_lhs {n₁ n₂ : Nat} (e : Fin n₁ ≃ Fin n₂)
    (l : CPLineq n₁) (a : Assignment n₂) :
    (cpReindex e l).lhs a = l.lhs (fun i => a (e i)) := by
  dsimp only [CPLineq.lhs, cpReindex]
  rw [← intSum_finRange_equiv e (fun v => if a v then l.coeffs (e.symm v) else 0)]
  refine intSum_congr fun i _ => ?_
  simp only [Equiv.symm_apply_apply]

/-- Reindexing preserves inequality evaluation `eval`. -/
theorem cpReindex_eval {n₁ n₂ : Nat} (e : Fin n₁ ≃ Fin n₂)
    (l : CPLineq n₁) (a : Assignment n₂) :
    (cpReindex e l).eval a = l.eval (fun i => a (e i)) := by
  dsimp only [CPLineq.eval]
  rw [cpReindex_lhs]
  rfl

private theorem cpReindex_isContradiction {n₁ n₂ : Nat} (e : Fin n₁ ≃ Fin n₂)
    {l : CPLineq n₁} (hc : l.isContradiction = true) :
    (cpReindex e l).isContradiction = true := by
  dsimp only [CPLineq.isContradiction, cpReindex] at hc ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hc ⊢
  exact ⟨fun v _ => hc.1 (e.symm v) (List.mem_finRange _), hc.2⟩

/-- Reindex a `SemCPStep n₁` along `e : Fin n₁ ≃ Fin n₂`. -/
def SemCPStep.reindex {n₁ n₂ : Nat} (e : Fin n₁ ≃ Fin n₂) : SemCPStep n₁ → SemCPStep n₂
  | .axiomNonneg v => .axiomNonneg (e v)
  | .axiomUpper v => .axiomUpper (e v)
  | .axiomIneq l => .axiomIneq (cpReindex e l)
  | .semInfer i j concl => .semInfer i j (cpReindex e concl)

private theorem SemCPStep.reindex_ineq {n₁ n₂ : Nat} (e : Fin n₁ ≃ Fin n₂) (s : SemCPStep n₁) :
    (s.reindex e).ineq = cpReindex e s.ineq := by
  cases s with
  | axiomNonneg v =>
      refine cpLineq_ext (funext fun w => ?_) rfl
      dsimp only [SemCPStep.reindex, SemCPStep.ineq, cpReindex]
      by_cases h : w = e v
      · subst h; simp
      · have h1 : (w == e v) = false := decide_eq_false h
        have h2 : (e.symm w == v) = false := decide_eq_false (fun hs => h (by simp [← hs]))
        simp [h1, h2]
  | axiomUpper v =>
      refine cpLineq_ext (funext fun w => ?_) rfl
      dsimp only [SemCPStep.reindex, SemCPStep.ineq, cpReindex]
      by_cases h : w = e v
      · subst h; simp
      · have h1 : (w == e v) = false := decide_eq_false h
        have h2 : (e.symm w == v) = false := decide_eq_false (fun hs => h (by simp [← hs]))
        simp [h1, h2]
  | axiomIneq _ => rfl
  | semInfer _ _ _ => rfl

/-- Transport any `SemCPLineqProof base` along variable equivalence `e : Fin n₁ ≃ Fin n₂`
with identical line count. -/
def semCP_reindex {n₁ n₂ : Nat} (e : Fin n₁ ≃ Fin n₂) {base : List (CPLineq n₁)}
    (π : SemCPLineqProof base) : SemCPLineqProof (base.map (cpReindex e)) :=
  let steps' := π.steps.map (SemCPStep.reindex e)
  have hspec : ∀ (ss : List (SemCPStep n₁)) (prev : List (CPLineq n₁)),
      semCPStepsValid base prev ss →
      semCPStepsValid (base.map (cpReindex e)) (prev.map (cpReindex e))
        (ss.map (SemCPStep.reindex e)) ∧
      semCPRun (prev.map (cpReindex e)) (ss.map (SemCPStep.reindex e)) =
        (semCPRun prev ss).map (cpReindex e) := by
    intro ss
    induction ss with
    | nil => intro prev _; exact ⟨trivial, rfl⟩
    | cons s ss ih =>
        intro prev hv
        dsimp only [semCPStepsValid] at hv
        have hs_val : (s.reindex e).Valid (base.map (cpReindex e))
            (prev.map (cpReindex e)) := by
          cases s with
          | axiomNonneg _ => trivial
          | axiomUpper _ => trivial
          | axiomIneq l => exact List.mem_map_of_mem hv.1
          | semInfer i j concl =>
              obtain ⟨hi, hj, hsnd⟩ := hv.1
              refine ⟨by rw [List.length_map]; exact hi, by rw [List.length_map]; exact hj,
                fun a h1 h2 => ?_⟩
              have h1' : (prev.getD i (.zero n₁)).eval (fun v => a (e v)) = true := by
                have hg : (prev.map (cpReindex e)).getD i (.zero n₂) =
                    cpReindex e (prev.getD i (.zero n₁)) := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
                  cases prev[i]? <;> rfl
                rw [hg, cpReindex_eval] at h1
                exact h1
              have h2' : (prev.getD j (.zero n₁)).eval (fun v => a (e v)) = true := by
                have hg : (prev.map (cpReindex e)).getD j (.zero n₂) =
                    cpReindex e (prev.getD j (.zero n₁)) := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
                  cases prev[j]? <;> rfl
                rw [hg, cpReindex_eval] at h2
                exact h2
              rw [cpReindex_eval]
              exact hsnd (fun v => a (e v)) h1' h2'
        have hih := ih (prev ++ [s.ineq]) hv.2
        have hmap : prev.map (cpReindex e) ++ [cpReindex e s.ineq] = (prev ++ [s.ineq]).map (cpReindex e) := by
          simp
        simp only [List.map_cons, semCPStepsValid, semCPRun, SemCPStep.reindex_ineq, hmap]
        exact ⟨⟨hs_val, hih.1⟩, hih.2⟩
  have hsp := hspec π.steps [] π.valid
  { steps := steps'
    valid := hsp.1
    nonempty := fun h => π.nonempty (List.eq_nil_of_map_eq_nil h)
    last_contra := by
      dsimp only [steps']
      have hnil : ([] : List (CPLineq n₁)).map (cpReindex e) = [] := rfl
      rw [List.length_map, ← hnil, hsp.2]
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (semCPRun [] π.steps).length := by
        rw [semCPRun_length, List.length_nil, Nat.zero_add]
        exact Nat.sub_lt hpos Nat.one_pos
      have hg : ((semCPRun [] π.steps).map (cpReindex e)).getD (π.steps.length - 1) (.zero n₂) =
          cpReindex e ((semCPRun [] π.steps).getD (π.steps.length - 1) (.zero n₁)) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
        rfl
      rw [hg]
      exact cpReindex_isContradiction e π.last_contra }

/-- Exact size preservation for `semCP_reindex`. -/
theorem semCP_reindex_size {n₁ n₂ : Nat} (e : Fin n₁ ≃ Fin n₂) {base : List (CPLineq n₁)}
    (π : SemCPLineqProof base) : (semCP_reindex e π).size = π.size := by
  dsimp only [semCP_reindex, SemCPLineqProof.size]
  exact List.length_map _

/-- Expand a list of equations `eqs` into pairs `[e ≥, cpNegate e]` encoding `e.lhs = e.rhs`. -/
def eqsToIneqs {n : Nat} (eqs : List (CPLineq n)) : List (CPLineq n) :=
  eqs ++ eqs.map cpNegate

/-- Every `l ∈ eqsToIneqs eqs` holds under `a` iff every `e ∈ eqs` satisfies `e.lhs a = e.rhs`. -/
theorem eqsToIneqs_eval_iff {n : Nat} (eqs : List (CPLineq n)) (a : Assignment n) :
    (∀ l ∈ eqsToIneqs eqs, l.eval a = true) ↔ (∀ e ∈ eqs, e.lhs a = e.rhs) := by
  constructor
  · intro h e he
    have h1 := h e (List.mem_append_left _ he)
    have h2 := h (cpNegate e) (List.mem_append_right _ (List.mem_map_of_mem he))
    exact (cpLineq_eval_and_negate_iff e a).mp ⟨h1, h2⟩
  · intro h l hl
    rcases List.mem_append.mp hl with he | hneg
    · exact (cpLineq_eval_and_negate_iff l a).mpr (h l he) |>.1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hneg
      exact (cpLineq_eval_and_negate_iff e a).mpr (h e he) |>.2

/-- Unsatisfiability predicate for a system of integer linear equations over `{0, 1} ^ n`. -/
def eqSystemUnsat {n : Nat} (eqs : List (CPLineq n)) : Prop :=
  ∀ a : Assignment n, ∃ e ∈ eqs, e.lhs a ≠ e.rhs

/-- Sum of absolute values of all coefficients of a linear form over `Fin n`. -/
def intSumAbs {n : Nat} (f : Fin n → Int) : Nat :=
  (List.finRange n).foldl (fun acc v => acc + (f v).natAbs) 0

private theorem natAbs_lhs_le_intSumAbs_aux {n : Nat} (l : CPLineq n) (a : Assignment n)
    (vs : List (Fin n)) (init : Nat) :
    (intSum vs (fun i => if a i then l.coeffs i else 0)).natAbs + init ≤
      vs.foldl (fun acc v => acc + (l.coeffs v).natAbs) init := by
  induction vs generalizing init with
  | nil => simp only [intSum_nil, List.foldl_nil]; omega
  | cons v vs ih =>
      rw [intSum_cons, List.foldl_cons]
      have htri : ((if a v then l.coeffs v else 0) +
          intSum vs (fun i => if a i then l.coeffs i else 0)).natAbs ≤
          (l.coeffs v).natAbs + (intSum vs (fun i => if a i then l.coeffs i else 0)).natAbs := by
        cases a v <;> omega
      have hih := ih (init + (l.coeffs v).natAbs)
      omega

/-- Triangle inequality bound `|(l.lhs a)| ≤ intSumAbs l.coeffs`. -/
theorem natAbs_lhs_le_intSumAbs {n : Nat} (l : CPLineq n) (a : Assignment n) :
    (l.lhs a).natAbs ≤ intSumAbs l.coeffs := by
  have h := natAbs_lhs_le_intSumAbs_aux l a (List.finRange n) 0
  dsimp only [CPLineq.lhs, intSumAbs]
  omega

private theorem natAbs_coeff_le_intSumAbs {n : Nat} (f : Fin n → Int) (v : Fin n) :
    (f v).natAbs ≤ intSumAbs f := by
  suffices h : ∀ (vs : List (Fin n)) (init : Nat),
      (v ∈ vs → (f v).natAbs ≤ vs.foldl (fun acc w => acc + (f w).natAbs) init) ∧
      init ≤ vs.foldl (fun acc w => acc + (f w).natAbs) init from
    (h (List.finRange n) 0).1 (List.mem_finRange v)
  intro vs
  induction vs with
  | nil => intro init; exact ⟨(fun hv => False.elim (List.not_mem_nil hv)), Nat.le_refl _⟩
  | cons w ws ih =>
      intro init
      rw [List.foldl_cons]
      have hih := ih (init + (f w).natAbs)
      refine ⟨fun hv => ?_, le_trans (Nat.le_add_right _ _) hih.2⟩
      rcases List.mem_cons.mp hv with rfl | hmem
      · exact le_trans (Nat.le_add_left _ _) hih.2
      · exact hih.1 hmem

/-- Base `M = 1 + max_j (|b_j| + ∑_i |a_{j,i}|)` for Filmus–Hrubeš–Lauria Proposition 7. -/
def linEqAggBase {n : Nat} (eqs : List (CPLineq n)) : Nat :=
  1 + eqs.foldl (fun acc e => max acc (e.rhs.natAbs + intSumAbs e.coeffs)) 0

private theorem linEqAggBase_spec {n : Nat} {eqs : List (CPLineq n)} {e : CPLineq n}
    (he : e ∈ eqs) :
    e.rhs.natAbs + intSumAbs e.coeffs < linEqAggBase eqs := by
  suffices h : ∀ (es : List (CPLineq n)) (init : Nat),
      (∀ d ∈ es, d.rhs.natAbs + intSumAbs d.coeffs ≤
        es.foldl (fun acc l => max acc (l.rhs.natAbs + intSumAbs l.coeffs)) init) ∧
      init ≤ es.foldl (fun acc l => max acc (l.rhs.natAbs + intSumAbs l.coeffs)) init by
    have := (h eqs 0).1 e he
    dsimp only [linEqAggBase]; omega
  intro es
  induction es with
  | nil => intro init; exact ⟨(fun _ hd => False.elim (List.not_mem_nil hd)), Nat.le_refl _⟩
  | cons d ds ih =>
      intro init
      rw [List.foldl_cons]
      have hih := ih (max init (d.rhs.natAbs + intSumAbs d.coeffs))
      refine ⟨fun x hx => ?_, le_trans (Nat.le_max_left _ _) hih.2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (Nat.le_max_right _ _) hih.2
      · exact hih.1 x hmem

private theorem one_le_linEqAggBase {n : Nat} (eqs : List (CPLineq n)) :
    1 ≤ linEqAggBase eqs := by
  dsimp only [linEqAggBase]; omega

/-- Weighted accumulation helper `∑ M^j · eqs[j]` matching sequential `add` + `scale`. -/
def aggLinEqFold {n : Nat} (M : Nat) : Nat → List (CPLineq n) → CPLineq n → CPLineq n
  | _, [], acc => acc
  | w, e :: es, acc => aggLinEqFold M (w * M) es (acc.add (e.scale w))

/-- Aggregated single linear equation `∑_{j=0}^{m-1} M^j · eqs[j]` from Proposition 7. -/
def aggLinEq {n : Nat} (eqs : List (CPLineq n)) (M : Nat) : CPLineq n :=
  aggLinEqFold M 1 eqs (.zero n)

private theorem aggLinEqFold_negate {n : Nat} (M : Nat) :
    ∀ (w : Nat) (es : List (CPLineq n)) (acc : CPLineq n),
      aggLinEqFold M w (es.map cpNegate) (cpNegate acc) = cpNegate (aggLinEqFold M w es acc) := by
  intro w es
  induction es generalizing w with
  | nil => intro acc; rfl
  | cons e es ih =>
      intro acc
      simp only [List.map_cons, aggLinEqFold]
      have hstep : (cpNegate acc).add ((cpNegate e).scale w) = cpNegate (acc.add (e.scale w)) := by
        refine cpLineq_ext (funext fun v => ?_) ?_ <;>
          dsimp only [cpNegate, CPLineq.add, CPLineq.scale] <;> ring
      rw [hstep]
      exact ih (w * M) (acc.add (e.scale w))

private def aggResidual {n : Nat} (M : Nat) : List (CPLineq n) → Assignment n → Int
  | [], _ => 0
  | e :: es, a => (e.lhs a - e.rhs) + (M : Int) * aggResidual M es a

private theorem aggLinEqFold_lhs_sub_rhs {n : Nat} (M : Nat) (a : Assignment n) :
    ∀ (w : Nat) (es : List (CPLineq n)) (acc : CPLineq n),
      (aggLinEqFold M w es acc).lhs a - (aggLinEqFold M w es acc).rhs =
        (acc.lhs a - acc.rhs) + (w : Int) * aggResidual M es a := by
  intro w es
  induction es generalizing w with
  | nil =>
      intro acc
      dsimp only [aggLinEqFold, aggResidual]
      rw [Int.mul_zero, Int.add_zero]
  | cons e es ih =>
      intro acc
      simp only [aggLinEqFold, aggResidual]
      rw [ih (w * M) (acc.add (e.scale w))]
      have hadd : (acc.add (e.scale w)).lhs a = acc.lhs a + (w : Int) * e.lhs a := by
        dsimp only [CPLineq.lhs, CPLineq.add, CPLineq.scale]
        have hmul : (w : Int) * intSum (List.finRange n) (fun i => if a i then e.coeffs i else 0) =
            intSum (List.finRange n) (fun i => if a i then (w : Int) * e.coeffs i else 0) := by
          rw [intSum_mul_left]
          exact intSum_congr fun v _ => by cases a v <;> simp
        rw [hmul, ← intSum_add]
        exact intSum_congr fun v _ => by cases a v <;> simp
      have hrhs : (acc.add (e.scale w)).rhs = acc.rhs + (w : Int) * e.rhs := rfl
      rw [hadd, hrhs]
      push_cast
      ring

private theorem aggResidual_eq_zero_iff {n : Nat} {M : Nat} (_hM : 1 ≤ M) (a : Assignment n) :
    ∀ es : List (CPLineq n),
      (∀ e ∈ es, (e.lhs a - e.rhs).natAbs < M) →
      aggResidual M es a = 0 →
      ∀ e ∈ es, e.lhs a = e.rhs := by
  intro es
  induction es with
  | nil => intro _ _ e he; cases he
  | cons e es ih =>
      intro hlt hzero d hd
      dsimp only [aggResidual] at hzero
      have hde : (e.lhs a - e.rhs).natAbs < M := hlt e List.mem_cons_self
      have hR0 : aggResidual M es a = 0 := by
        by_contra hnz
        have hpos : 1 ≤ (aggResidual M es a).natAbs := Int.natAbs_pos.mpr hnz
        have heq : (e.lhs a - e.rhs) = -((M : Int) * aggResidual M es a) := by omega
        have hnat : (e.lhs a - e.rhs).natAbs = M * (aggResidual M es a).natAbs := by
          rw [heq, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
        have hmul : M ≤ M * (aggResidual M es a).natAbs := Nat.le_mul_of_pos_right M hpos
        omega
      have he0 : e.lhs a - e.rhs = 0 := by
        rw [hR0, Int.mul_zero, Int.add_zero] at hzero
        exact hzero
      rcases List.mem_cons.mp hd with rfl | hrest
      · omega
      · exact ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hR0 d hrest

/-- If `eqSystemUnsat eqs` and `M = linEqAggBase eqs`, then `aggLinEq eqs M` has NO `0/1`
assignment satisfying `(aggLinEq eqs M).lhs a = (aggLinEq eqs M).rhs`. -/
theorem aggLinEq_unsat {n : Nat} {eqs : List (CPLineq n)} (hunsat : eqSystemUnsat eqs) :
    ∀ a : Assignment n, (aggLinEq eqs (linEqAggBase eqs)).lhs a ≠
      (aggLinEq eqs (linEqAggBase eqs)).rhs := by
  intro a heq
  let M := linEqAggBase eqs
  have hdiff : (aggLinEq eqs M).lhs a - (aggLinEq eqs M).rhs = 0 := sub_eq_zero.mpr heq
  dsimp only [aggLinEq] at hdiff
  rw [aggLinEqFold_lhs_sub_rhs] at hdiff
  have hz0 : (CPLineq.zero n).lhs a - (CPLineq.zero n).rhs = 0 := by
    have hl : (CPLineq.zero n).lhs a = 0 := intSum_zero_local fun v _ => by cases a v <;> rfl
    have hr : (CPLineq.zero n).rhs = 0 := rfl
    omega
  rw [hz0, Int.zero_add, Int.natCast_one, Int.one_mul] at hdiff
  have hlt : ∀ e ∈ eqs, (e.lhs a - e.rhs).natAbs < M := fun e he => by
    have h1 := natAbs_lhs_le_intSumAbs e a
    have h2 := linEqAggBase_spec he
    have htri : (e.lhs a - e.rhs).natAbs ≤ (e.lhs a).natAbs + e.rhs.natAbs := by omega
    dsimp only [M]
    omega
  have hall := aggResidual_eq_zero_iff (one_le_linEqAggBase eqs) a eqs hlt hdiff
  obtain ⟨e, he, hne⟩ := hunsat a
  exact hne (hall e he)

private theorem aggLinEqFold_coeff_natAbs_le {n : Nat} {M : Nat} (hM : 1 ≤ M) (v : Fin n) :
    ∀ (es : List (CPLineq n)) (w : Nat) (acc : CPLineq n),
      (∀ e ∈ es, (e.coeffs v).natAbs ≤ M - 1) →
      ((aggLinEqFold M w es acc).coeffs v).natAbs ≤
        (acc.coeffs v).natAbs + w * (M ^ es.length - 1) := by
  intro es
  induction es with
  | nil => intro w acc _; dsimp only [aggLinEqFold, List.length_nil]; omega
  | cons e es ih =>
      intro w acc hb
      have he_le : (e.coeffs v).natAbs ≤ M - 1 := hb e List.mem_cons_self
      have hih := ih (w * M) (acc.add (e.scale w)) (fun d hd => hb d (List.mem_cons_of_mem _ hd))
      have hstep : ((acc.add (e.scale w)).coeffs v).natAbs ≤
          (acc.coeffs v).natAbs + w * (M - 1) := by
        dsimp only [CPLineq.add, CPLineq.scale]
        have htri : (acc.coeffs v + (w : Int) * e.coeffs v).natAbs ≤
            (acc.coeffs v).natAbs + ((w : Int) * e.coeffs v).natAbs := by omega
        have hmul : ((w : Int) * e.coeffs v).natAbs = w * (e.coeffs v).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hle : w * (e.coeffs v).natAbs ≤ w * (M - 1) := Nat.mul_le_mul_left w he_le
        omega
      have hpow_pos : 1 ≤ M ^ es.length := Nat.pow_pos (by omega)
      have hpow_id : w * (M - 1) + w * M * (M ^ es.length - 1) = w * (M ^ (e :: es).length - 1) := by
        have hm1 : w * (M - 1) + w = w * M := by
          calc w * (M - 1) + w = w * (M - 1) + w * 1 := by rw [Nat.mul_one]
            _ = w * ((M - 1) + 1) := by rw [Nat.mul_add]
            _ = w * M := by rw [Nat.sub_add_cancel hM]
        have hm2 : w * M * (M ^ es.length - 1) + w * M = w * M ^ (e :: es).length := by
          calc w * M * (M ^ es.length - 1) + w * M
              = w * M * (M ^ es.length - 1) + w * M * 1 := by rw [Nat.mul_one]
            _ = w * M * ((M ^ es.length - 1) + 1) := by rw [Nat.mul_add]
            _ = w * M * M ^ es.length := by rw [Nat.sub_add_cancel hpow_pos]
            _ = w * (M * M ^ es.length) := by rw [Nat.mul_assoc]
            _ = w * M ^ (e :: es).length := by rw [← Nat.pow_succ', List.length_cons]
        have hpow_pos2 : 1 ≤ M ^ (e :: es).length := Nat.pow_pos (by omega)
        have hsub : w * (M ^ (e :: es).length - 1) + w = w * M ^ (e :: es).length := by
          calc w * (M ^ (e :: es).length - 1) + w
              = w * (M ^ (e :: es).length - 1) + w * 1 := by rw [Nat.mul_one]
            _ = w * ((M ^ (e :: es).length - 1) + 1) := by rw [Nat.mul_add]
            _ = w * M ^ (e :: es).length := by rw [Nat.sub_add_cancel hpow_pos2]
        omega
      dsimp only [aggLinEqFold]
      omega

private theorem aggLinEqFold_rhs_natAbs_le {n : Nat} {M : Nat} (hM : 1 ≤ M) :
    ∀ (es : List (CPLineq n)) (w : Nat) (acc : CPLineq n),
      (∀ e ∈ es, e.rhs.natAbs ≤ M - 1) →
      (aggLinEqFold M w es acc).rhs.natAbs ≤
        acc.rhs.natAbs + w * (M ^ es.length - 1) := by
  intro es
  induction es with
  | nil => intro w acc _; dsimp only [aggLinEqFold, List.length_nil]; omega
  | cons e es ih =>
      intro w acc hb
      have he_le : e.rhs.natAbs ≤ M - 1 := hb e List.mem_cons_self
      have hih := ih (w * M) (acc.add (e.scale w)) (fun d hd => hb d (List.mem_cons_of_mem _ hd))
      have hstep : (acc.add (e.scale w)).rhs.natAbs ≤ acc.rhs.natAbs + w * (M - 1) := by
        dsimp only [CPLineq.add, CPLineq.scale]
        have htri : (acc.rhs + (w : Int) * e.rhs).natAbs ≤
            acc.rhs.natAbs + ((w : Int) * e.rhs).natAbs := by omega
        have hmul : ((w : Int) * e.rhs).natAbs = w * e.rhs.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hle : w * e.rhs.natAbs ≤ w * (M - 1) := Nat.mul_le_mul_left w he_le
        omega
      have hpow_pos : 1 ≤ M ^ es.length := Nat.pow_pos (by omega)
      have hpow_id : w * (M - 1) + w * M * (M ^ es.length - 1) = w * (M ^ (e :: es).length - 1) := by
        have hm1 : w * (M - 1) + w = w * M := by
          calc w * (M - 1) + w = w * (M - 1) + w * 1 := by rw [Nat.mul_one]
            _ = w * ((M - 1) + 1) := by rw [Nat.mul_add]
            _ = w * M := by rw [Nat.sub_add_cancel hM]
        have hm2 : w * M * (M ^ es.length - 1) + w * M = w * M ^ (e :: es).length := by
          calc w * M * (M ^ es.length - 1) + w * M
              = w * M * (M ^ es.length - 1) + w * M * 1 := by rw [Nat.mul_one]
            _ = w * M * ((M ^ es.length - 1) + 1) := by rw [Nat.mul_add]
            _ = w * M * M ^ es.length := by rw [Nat.sub_add_cancel hpow_pos]
            _ = w * (M * M ^ es.length) := by rw [Nat.mul_assoc]
            _ = w * M ^ (e :: es).length := by rw [← Nat.pow_succ', List.length_cons]
        have hpow_pos2 : 1 ≤ M ^ (e :: es).length := Nat.pow_pos (by omega)
        have hsub : w * (M ^ (e :: es).length - 1) + w = w * M ^ (e :: es).length := by
          calc w * (M ^ (e :: es).length - 1) + w
              = w * (M ^ (e :: es).length - 1) + w * 1 := by rw [Nat.mul_one]
            _ = w * ((M ^ (e :: es).length - 1) + 1) := by rw [Nat.mul_add]
            _ = w * M ^ (e :: es).length := by rw [Nat.sub_add_cancel hpow_pos2]
        omega
      dsimp only [aggLinEqFold]
      omega

/-- Coefficient and constant-term magnitude bound for `aggLinEq eqs (linEqAggBase eqs)`:
every coefficient and RHS has absolute value `< (linEqAggBase eqs) ^ eqs.length`
(so bit-length is at most `eqs.length * ⌈log2 (linEqAggBase eqs)⌉`, polynomial in system size). -/
theorem aggLinEq_coeff_and_rhs_bound {n : Nat} (eqs : List (CPLineq n)) :
    let M := linEqAggBase eqs
    (∀ v : Fin n, ((aggLinEq eqs M).coeffs v).natAbs ≤ M ^ eqs.length - 1) ∧
    (aggLinEq eqs M).rhs.natAbs ≤ M ^ eqs.length - 1 := by
  intro M
  have hM := one_le_linEqAggBase eqs
  have hc : ∀ e ∈ eqs, ∀ v : Fin n, (e.coeffs v).natAbs ≤ M - 1 := fun e he v => by
    have h1 := natAbs_coeff_le_intSumAbs e.coeffs v
    have h2 := linEqAggBase_spec he
    dsimp only [M]; omega
  have hr : ∀ e ∈ eqs, e.rhs.natAbs ≤ M - 1 := fun e he => by
    have h2 := linEqAggBase_spec he
    dsimp only [M]; omega
  dsimp only [aggLinEq]
  refine ⟨fun v => ?_, ?_⟩
  · have h := aggLinEqFold_coeff_natAbs_le hM v eqs 1 (.zero n) (fun e he => hc e he v)
    have h0 : ((CPLineq.zero n).coeffs v).natAbs = 0 := rfl
    rw [h0, Nat.zero_add, Nat.one_mul] at h
    exact h
  · have h := aggLinEqFold_rhs_natAbs_le hM eqs 1 (.zero n) hr
    have h0 : (CPLineq.zero n).rhs.natAbs = 0 := rfl
    rw [h0, Nat.zero_add, Nat.one_mul] at h
    exact h

private def aggAccumSideSteps {n : Nat} (M : Nat) (useNegate : Bool) :
    Nat → Nat → List (CPLineq n) → Nat → List (CPLineqStep n)
  | _, _, [], _ => []
  | w, curIdx, e :: es, len =>
      let eIneq := if useNegate then cpNegate e else e
      let stepAx : CPLineqStep n := .axiomIneq eIneq
      let stepSc : CPLineqStep n := .scale w len
      let stepAdd : CPLineqStep n := .add curIdx (len + 1)
      [stepAx, stepSc, stepAdd] ++ aggAccumSideSteps M useNegate (w * M) (len + 2) es (len + 3)

private theorem aggAccumSideSteps_length {n : Nat} (M : Nat) (useNegate : Bool) :
    ∀ (w curIdx : Nat) (es : List (CPLineq n)) (len : Nat),
      (aggAccumSideSteps M useNegate w curIdx es len).length = 3 * es.length := by
  intro w curIdx es
  induction es generalizing w curIdx with
  | nil => intro _; rfl
  | cons e es ih =>
      intro len
      dsimp only [aggAccumSideSteps]
      rw [List.length_append, List.length_cons, List.length_cons, List.length_singleton,
        ih (w * M) (len + 2) (len + 3), List.length_cons]
      omega

private theorem aggAccumSideSteps_spec {n : Nat} (base : List (CPLineq n))
    (M : Nat) (useNegate : Bool) :
    ∀ (es : List (CPLineq n)) (w curIdx : Nat) (prev : List (CPLineq n)) (acc : CPLineq n),
      (∀ e ∈ es, (if useNegate then cpNegate e else e) ∈ base) →
      curIdx < prev.length →
      prev.getD curIdx (.zero n) = acc →
      let ss := aggAccumSideSteps M useNegate w curIdx es prev.length
      let finalIdx := if es.isEmpty then curIdx else prev.length + 3 * es.length - 1
      cpLineqStepsValid base prev ss = true ∧
      finalIdx < (cpLineqRun prev ss).length ∧
      (cpLineqRun prev ss).getD finalIdx (.zero n) =
        aggLinEqFold M w (if useNegate then es.map cpNegate else es) acc := by
  intro es
  induction es with
  | nil =>
      intro w curIdx prev acc _ hlt heq
      refine ⟨rfl, ?_, ?_⟩
      · simpa only [List.isEmpty_nil, ↓reduceIte, aggAccumSideSteps, cpLineqRun] using hlt
      · dsimp only [aggAccumSideSteps, cpLineqRun, List.isEmpty]
        simp only [↓reduceIte, List.map_nil]
        cases useNegate <;> exact heq
  | cons e es ih =>
      intro w curIdx prev acc hmem hlt heq
      let eIneq := if useNegate then cpNegate e else e
      have he_mem : eIneq ∈ base := hmem e List.mem_cons_self
      let s1 : CPLineqStep n := .axiomIneq eIneq
      let s2 : CPLineqStep n := .scale w prev.length
      let s3 : CPLineqStep n := .add curIdx (prev.length + 1)
      let p1 := prev ++ [eIneq]
      let p2 := p1 ++ [eIneq.scale w]
      let p3 := p2 ++ [acc.add (eIneq.scale w)]
      have hp1_len : p1.length = prev.length + 1 := by
        dsimp only [p1]; rw [List.length_append, List.length_singleton]
      have hp2_len : p2.length = prev.length + 2 := by
        dsimp only [p2]; rw [List.length_append, List.length_singleton, hp1_len]
      have hp3_len : p3.length = prev.length + 3 := by
        dsimp only [p3]; rw [List.length_append, List.length_singleton, hp2_len]
      have hg_cur : p2.getD curIdx (.zero n) = acc := by
        dsimp only [p2, p1]
        rw [List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD, heq]
      have hg_s1 : p1.getD prev.length (.zero n) = eIneq := list_getD_append_eq _ _ _
      have hg_s2 : p2.getD (prev.length + 1) (.zero n) = eIneq.scale w := by
        have h := list_getD_append_eq p1 (eIneq.scale w) (.zero n)
        rwa [hp1_len] at h
      have hpre_run : cpLineqRun prev [s1, s2, s3] = p3 := by
        dsimp only [cpLineqRun, CPLineqStep.ineq, s1, s2, s3]
        change cpLineqRun p1 [s2, s3] = p3
        dsimp only [cpLineqRun, CPLineqStep.ineq, s2]
        rw [hg_s1]
        change cpLineqRun p2 [s3] = p3
        dsimp only [cpLineqRun, CPLineqStep.ineq, s3]
        rw [hg_cur, hg_s2]
      have hpre_val : cpLineqStepsValid base prev [s1, s2, s3] = true := by
        simp only [cpLineqStepsValid, CPLineqStep.isValid, s1, s2, s3, cpLineqRun,
          CPLineqStep.ineq, decide_eq_true he_mem, Bool.and_eq_true, decide_eq_true_eq,
          List.length_append, List.length_singleton]
        refine ⟨trivial, by omega, ⟨by omega, by omega⟩, trivial⟩
      have hidx2 : prev.length + 2 < p3.length := by rw [hp3_len]; omega
      have hacc2 : p3.getD (prev.length + 2) (.zero n) = acc.add (eIneq.scale w) := by
        have h := list_getD_append_eq p2 (acc.add (eIneq.scale w)) (.zero n)
        rwa [hp2_len] at h
      have hih := ih (w * M) (prev.length + 2) p3 (acc.add (eIneq.scale w))
        (fun d hd => hmem d (List.mem_cons_of_mem _ hd)) hidx2 hacc2
      rw [hp3_len] at hih
      dsimp only [aggAccumSideSteps]
      change cpLineqStepsValid base prev ([s1, s2, s3] ++
          aggAccumSideSteps M useNegate (w * M) (prev.length + 2) es (prev.length + 3)) = true ∧ _
      rw [cpLineqStepsValid_append, cpLineqRun_append, hpre_run, hpre_val, Bool.true_and]
      refine ⟨hih.1, ?_, ?_⟩
      · cases es with
        | nil =>
            dsimp only [aggAccumSideSteps, cpLineqRun, List.isEmpty] at hih ⊢
            simp only [↓reduceIte, Bool.false_eq_true, List.length_singleton] at hih ⊢
            omega
        | cons hd tl =>
            have hne : (e :: hd :: tl).isEmpty = false := rfl
            have hne' : (hd :: tl).isEmpty = false := rfl
            simp only [hne, hne', Bool.false_eq_true, ↓reduceIte] at hih ⊢
            have hadd_eq : prev.length + 3 * (e :: hd :: tl).length - 1 =
                prev.length + 3 + 3 * (hd :: tl).length - 1 := by
              simp only [List.length_cons]; omega
            rw [hadd_eq]
            exact hih.2.1
      · have hfold_eq : aggLinEqFold M w (if useNegate then (e :: es).map cpNegate else e :: es) acc =
            aggLinEqFold M (w * M) (if useNegate then es.map cpNegate else es)
              (acc.add (eIneq.scale w)) := by
          cases useNegate <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons,
            aggLinEqFold, eIneq]
        rw [hfold_eq]
        cases es with
        | nil =>
            dsimp only [aggAccumSideSteps, cpLineqRun, List.isEmpty] at hih ⊢
            cases useNegate <;> simpa [hp3_len] using hih.2.2
        | cons hd tl =>
            have hne : (e :: hd :: tl).isEmpty = false := rfl
            have hne' : (hd :: tl).isEmpty = false := rfl
            simp only [hne, hne', Bool.false_eq_true, ↓reduceIte] at hih ⊢
            have hadd_eq : prev.length + 3 * (e :: hd :: tl).length - 1 =
                prev.length + 3 + 3 * (hd :: tl).length - 1 := by
              simp only [List.length_cons]; omega
            rw [hadd_eq]
            exact hih.2.2

/-- Construct a syntactic derivation of both `aggLinEq eqs M` and `cpNegate (aggLinEq eqs M)`
from `eqsToIneqs eqs` in `6 * eqs.length + 2` steps (when `eqs ≠ []`). -/
def aggLinEqSyntacticSteps {n : Nat} (eqs : List (CPLineq n)) (M : Nat)
    (hne : eqs ≠ []) : List (CPLineqStep n) :=
  let e0 := eqs.head hne
  let initSteps : List (CPLineqStep n) := [.axiomIneq e0, .scale 0 0]
  let geSteps := aggAccumSideSteps M false 1 1 eqs 2
  let leSteps := aggAccumSideSteps M true 1 1 eqs (2 + 3 * eqs.length)
  initSteps ++ geSteps ++ leSteps

/-- Exact step count of `aggLinEqSyntacticSteps`: `6 * eqs.length + 2`. -/
theorem aggLinEqSyntacticSteps_length {n : Nat} (eqs : List (CPLineq n)) (M : Nat)
    (hne : eqs ≠ []) :
    (aggLinEqSyntacticSteps eqs M hne).length = 6 * eqs.length + 2 := by
  dsimp only [aggLinEqSyntacticSteps]
  rw [List.length_append, List.length_append, aggAccumSideSteps_length,
    aggAccumSideSteps_length, List.length_cons, List.length_singleton]
  omega

/-- Soundness & output locations of `aggLinEqSyntacticSteps`: derives `aggLinEq eqs M` at index
`3 * eqs.length + 1` and `cpNegate (aggLinEq eqs M)` at index `6 * eqs.length + 1`. -/
theorem aggLinEqSyntacticSteps_spec {n : Nat} (eqs : List (CPLineq n)) (M : Nat)
    (hne : eqs ≠ []) :
    let ss := aggLinEqSyntacticSteps eqs M hne
    let pr := cpLineqRun [] ss
    cpLineqStepsValid (eqsToIneqs eqs) [] ss = true ∧
    3 * eqs.length + 1 < pr.length ∧
    pr.getD (3 * eqs.length + 1) (.zero n) = aggLinEq eqs M ∧
    6 * eqs.length + 1 < pr.length ∧
    pr.getD (6 * eqs.length + 1) (.zero n) = cpNegate (aggLinEq eqs M) := by
  let e0 := eqs.head hne
  have he0_mem : e0 ∈ eqsToIneqs eqs := List.mem_append_left _ (List.head_mem hne)
  have hzero_eq : e0.scale 0 = CPLineq.zero n := by
    refine cpLineq_ext (funext fun v => ?_) ?_ <;> dsimp only [CPLineq.scale, CPLineq.zero] <;> omega
  let initSteps : List (CPLineqStep n) := [.axiomIneq e0, .scale 0 0]
  have hinit_run : cpLineqRun [] initSteps = [e0, .zero n] := by
    dsimp only [initSteps, cpLineqRun, CPLineqStep.ineq]
    simp only [List.nil_append, List.getD_cons_zero, hzero_eq]
    rfl
  have hinit_val : cpLineqStepsValid (eqsToIneqs eqs) [] initSteps = true := by
    simp only [initSteps, cpLineqStepsValid, CPLineqStep.isValid, decide_eq_true he0_mem,
      List.nil_append, List.length_singleton, Nat.zero_lt_one, decide_true, Bool.and_self]
  let p1 := cpLineqRun [] initSteps
  have hp1_len : p1.length = 2 := by dsimp only [p1]; rw [hinit_run]; rfl
  have hp1_idx : p1.getD 1 (.zero n) = .zero n := by dsimp only [p1]; rw [hinit_run]; rfl
  have hge := aggAccumSideSteps_spec (eqsToIneqs eqs) M false eqs 1 1 p1 (.zero n)
    (fun e he => List.mem_append_left _ he) (by rw [hp1_len]; omega) hp1_idx
  rw [hp1_len] at hge
  have hne_emt : eqs.isEmpty = false := by cases eqs with | nil => exact False.elim (hne rfl) | cons _ _ => rfl
  simp only [hne_emt, Bool.false_eq_true, ↓reduceIte] at hge
  have hpos_m : 1 ≤ eqs.length := List.length_pos_of_ne_nil hne
  have hge_idx : 2 + 3 * eqs.length - 1 = 3 * eqs.length + 1 := by omega
  rw [hge_idx] at hge
  let geSteps := aggAccumSideSteps M false 1 1 eqs 2
  let p2 := cpLineqRun p1 geSteps
  have hp2_len : p2.length = 2 + 3 * eqs.length := by
    dsimp only [p2]; rw [cpLineqRun_length, hp1_len, aggAccumSideSteps_length]
  have hp2_idx1 : p2.getD 1 (.zero n) = .zero n := by
    dsimp only [p2]; rw [cpLineqRun_prefix_getD p1 geSteps (by rw [hp1_len]; omega), hp1_idx]
  have hle := aggAccumSideSteps_spec (eqsToIneqs eqs) M true eqs 1 1 p2 (.zero n)
    (fun e he => List.mem_append_right _ (List.mem_map_of_mem he))
    (by rw [hp2_len]; omega) hp2_idx1
  rw [hp2_len] at hle
  simp only [hne_emt, Bool.false_eq_true, ↓reduceIte] at hle
  have hle_idx : 2 + 3 * eqs.length + 3 * eqs.length - 1 = 6 * eqs.length + 1 := by omega
  rw [hle_idx] at hle
  let leSteps := aggAccumSideSteps M true 1 1 eqs (2 + 3 * eqs.length)
  have hrun_all : cpLineqRun [] (initSteps ++ geSteps ++ leSteps) = cpLineqRun p2 leSteps := by
    rw [cpLineqRun_append, cpLineqRun_append]
  have hval_all : cpLineqStepsValid (eqsToIneqs eqs) [] (initSteps ++ geSteps ++ leSteps) = true := by
    rw [cpLineqStepsValid_append, cpLineqStepsValid_append, hinit_val, Bool.true_and]
    exact Bool.and_eq_true_iff.mpr ⟨hge.1, hle.1⟩
  have hge_pres := cpLineqRun_prefix_getD p2 leSteps (i := 3 * eqs.length + 1) (by rw [hp2_len]; omega)
  have hge_get : (cpLineqRun p2 leSteps).getD (3 * eqs.length + 1) (.zero n) = aggLinEq eqs M := by
    rw [hge_pres]; exact hge.2.2
  have hle_get : (cpLineqRun p2 leSteps).getD (6 * eqs.length + 1) (.zero n) = cpNegate (aggLinEq eqs M) := by
    have hneg_zero : cpNegate (.zero n) = .zero n := by
      refine cpLineq_ext (funext fun _ => by simp [cpNegate, CPLineq.zero]) (by simp [cpNegate, CPLineq.zero])
    have h := hle.2.2
    rw [← hneg_zero, aggLinEqFold_negate] at h
    exact h
  dsimp only [aggLinEqSyntacticSteps]
  rw [hrun_all]
  refine ⟨hval_all, ?_, hge_get, hle.2.1, hle_get⟩
  rw [cpLineqRun_length, hp2_len, aggAccumSideSteps_length]
  omega

/-- **Filmus–Hrubeš–Lauria (2016) Proposition 7 (`unsat_linEqs_semCP_linear`):**
Every unsatisfiable system `eqs : List (CPLineq n)` of `m = eqs.length` integer linear equations
has a Semantic Cutting Planes refutation `SemCPLineqProof (eqsToIneqs eqs)` of size `6 * m + 3` (`O(m)` lines). -/
def unsat_linEqs_semCP_linear {n : Nat} (eqs : List (CPLineq n))
    (hunsat : eqSystemUnsat eqs) : SemCPLineqProof (eqsToIneqs eqs) :=
  have hne : eqs ≠ [] := by
    intro h
    obtain ⟨e, he, _⟩ := hunsat (fun _ => false)
    rw [h] at he
    cases he
  let M := linEqAggBase eqs
  let syn := aggLinEqSyntacticSteps eqs M hne
  have hsp := aggLinEqSyntacticSteps_spec eqs M hne
  have hsem := lineqStepsToSem_spec (eqsToIneqs eqs) syn [] hsp.1
  let idxGe := 3 * eqs.length + 1
  let idxLe := 6 * eqs.length + 1
  let contra : CPLineq n := ⟨fun _ => 0, 1⟩
  let finalStep : SemCPStep n := .semInfer idxGe idxLe contra
  have hcontra_val : finalStep.Valid (eqsToIneqs eqs) (semCPRun [] (lineqStepsToSem [] syn)) := by
    rw [hsem.2]
    refine ⟨hsp.2.1, hsp.2.2.2.1, fun a h1 h2 => ?_⟩
    exfalso
    rw [hsp.2.2.1] at h1
    rw [hsp.2.2.2.2] at h2
    have heq := (cpLineq_eval_and_negate_iff (aggLinEq eqs M) a).mp ⟨h1, h2⟩
    exact aggLinEq_unsat hunsat a heq
  { steps := lineqStepsToSem [] syn ++ [finalStep]
    valid := (semCPStepsValid_append (eqsToIneqs eqs) [] _ _).mpr ⟨hsem.1, ⟨hcontra_val, trivial⟩⟩
    nonempty := fun h => by
      have hm := List.append_eq_nil_iff.mp h
      cases hm.2
    last_contra := by
      rw [semCPRun_append]
      have hlen : (lineqStepsToSem [] syn).length + [finalStep].length - 1 =
          (semCPRun [] (lineqStepsToSem [] syn)).length := by
        rw [semCPRun_length, List.length_nil, Nat.zero_add, List.length_singleton]; omega
      rw [List.length_append, hlen]
      dsimp only [semCPRun]
      rw [list_getD_append_eq]
      dsimp only [finalStep, SemCPStep.ineq, contra, CPLineq.isContradiction]
      simp }

/-- Size of the Proposition 7 refutation is `6 * eqs.length + 3`. -/
theorem unsat_linEqs_semCP_linear_size {n : Nat} (eqs : List (CPLineq n))
    (hunsat : eqSystemUnsat eqs) :
    (unsat_linEqs_semCP_linear eqs hunsat).size = 6 * eqs.length + 3 := by
  dsimp only [unsat_linEqs_semCP_linear, SemCPLineqProof.size]
  rw [List.length_append, List.length_singleton, lineqStepsToSem_length,
    aggLinEqSyntacticSteps_length]

/-- The single aggregated equation `aggLinEq eqs (linEqAggBase eqs)` (`=`) has a `3`-line
`SemCPLineqProof` whenever `eqSystemUnsat eqs` (used in Filmus–Hrubeš–Lauria Corollary 13). -/
def aggLinEq_semCP_single_eq {n : Nat} (eqs : List (CPLineq n)) (hunsat : eqSystemUnsat eqs) :
    SemCPLineqProof [aggLinEq eqs (linEqAggBase eqs), cpNegate (aggLinEq eqs (linEqAggBase eqs))] :=
  let E := aggLinEq eqs (linEqAggBase eqs)
  let contra : CPLineq n := ⟨fun _ => 0, 1⟩
  let steps : List (SemCPStep n) := [.axiomIneq E, .axiomIneq (cpNegate E), .semInfer 0 1 contra]
  { steps := steps
    valid := by
      refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
        ⟨by simp, by simp, fun a h1 h2 => ?_⟩, trivial⟩
      exfalso
      have h1' : E.eval a = true := h1
      have h2' : (cpNegate E).eval a = true := h2
      exact aggLinEq_unsat hunsat a ((cpLineq_eval_and_negate_iff E a).mp ⟨h1', h2'⟩)
    nonempty := List.cons_ne_nil _ _
    last_contra := by
      dsimp only [steps, semCPRun, SemCPStep.ineq, contra, CPLineq.isContradiction]
      simp }

end PNP.SemanticVsSyntacticCuttingPlanes
