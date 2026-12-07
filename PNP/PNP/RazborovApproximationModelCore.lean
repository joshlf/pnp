/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximation Models and the Soundness of Razborov's Method of Approximations

This module sets up the general framework of Alexander A. Razborov's paper *On the method of
approximations* (*Proceedings of the Twenty-First Annual ACM Symposium on Theory of Computing*,
STOC 1989, pp. 167–176, `doi:10.1145/73007.73023`), in which the approximation arguments used
for monotone circuit lower bounds (Razborov 1985; Alon–Boppana 1987) are abstracted into a
single combinatorial quantity.

1. **Approximation models (`ApproxModel`):** A model over the cube `Point n = Fin n → Bool`
   consists of a finite family `sets` of *legitimate* subsets of the cube together with two
   arbitrary binary operations `meet` and `join` (Razborov's `⊓` and `⊔`) under which `sets`
   is closed. The family must contain `∅`, the full cube, and all `2 * n` literal half-cubes
   `lit i b = {x | x i = b}`; this is the non-monotone setting, in which negated literals are
   legitimate.

2. **Error sets (`meetErr`, `joinErr`, `IsErrorSet`):** Replacing an exact gate by its
   approximate counterpart costs the symmetric difference `(A ∩ B) ∆ (A ⊓ B)` or
   `(A ∪ B) ∆ (A ⊔ B)`. The covering form of the method asks for a legitimate `A` such that
   `f ∆ A` is covered by few error sets (`IntCoverable`); the distributional form measures
   everything with a nonnegative weight `w` on the cube, writing `approxDist 𝓜 w g` for the
   least weight of `g ∆ A` over legitimate `A` and `ErrBound 𝓜 w ε` for "every error set has
   weight at most `ε`".

3. **De Morgan circuits as straight-line programs (`Circuit`):** Wires are numbered; wires
   `0` and `1` hold the constants, wires `2 + 2 * i` and `3 + 2 * i` hold `x i` and `¬x i`, and
   every gate appends the conjunction or disjunction of two earlier wires. Gates may share
   subcircuits, so `Circuit.size` is genuine circuit size, not formula size.

4. **Soundness (`approx_method_lower_bound`, `approx_method_distributional_lower_bound`):**
   Running a circuit with every gate replaced by its approximate operation produces a
   legitimate set `A` whose disagreement with the computed function is covered by the error
   sets of the individual gates. Hence every circuit computing `f` has at least as many gates
   as the least number of error sets in a cover, and for every weight `w` satisfying
   `ErrBound 𝓜 w ε`, `approxDist 𝓜 w f ≤ C.size * ε`. These are the two forms in which the
   method of approximations produces circuit lower bounds.

The companion modules `PNP.RazborovSymmetricAndArbitraryBarrier` and
`PNP.RazborovApproxBarrierVsMonotoneEscape` prove Razborov's limitation theorem: neither form
can ever certify more than `O(n)` (distributional) or `O(n ^ 2)` (covering) gates.
-/

open scoped symmDiff

namespace PNP.RazborovApproximationModelCore

/-! ## The cube, literals, and approximation models -/

/-- A point of the Boolean cube `{0, 1}^n`. -/
abbrev Point (n : ℕ) := Fin n → Bool

/-- The literal half-cube `{x | x i = b}`: the positive literal `x i` for `b = true` and the
negated literal `¬x i` for `b = false`. -/
def lit {n : ℕ} (i : Fin n) (b : Bool) : Finset (Point n) :=
  Finset.univ.filter (fun x => x i = b)

/-- Membership in a literal half-cube. -/
@[simp] theorem mem_lit {n : ℕ} (i : Fin n) (b : Bool) (x : Point n) :
    x ∈ lit i b ↔ x i = b := by
  simp [lit]

/-- The two literals of a variable are complementary. -/
theorem lit_false_eq_compl {n : ℕ} (i : Fin n) : lit i false = (lit i true)ᶜ := by
  ext x
  simp [mem_lit]

/-- A non-monotone approximation model in the sense of Razborov (1989).

The family `sets` of legitimate sets contains the two constants and all `2 * n` literals and is
closed under the arbitrary approximate operations `meet` (`⊓`) and `join` (`⊔`). No relation
between `meet` and `∩`, or between `join` and `∪`, is assumed: how badly the approximate
operations deviate is measured only through the error sets. -/
structure ApproxModel (n : ℕ) where
  -- The finite family of legitimate (approximator) sets.
  sets : Finset (Finset (Point n))
  -- The approximate conjunction `⊓`.
  meet : Finset (Point n) → Finset (Point n) → Finset (Point n)
  -- The approximate disjunction `⊔`.
  join : Finset (Point n) → Finset (Point n) → Finset (Point n)
  -- The empty set (constant `0`) is legitimate.
  empty_mem : ∅ ∈ sets
  -- The full cube (constant `1`) is legitimate.
  univ_mem : Finset.univ ∈ sets
  -- Every positive and every negated literal is legitimate.
  lit_mem : ∀ (i : Fin n) (b : Bool), lit i b ∈ sets
  -- Legitimate sets are closed under `⊓`.
  meet_mem : ∀ A ∈ sets, ∀ B ∈ sets, meet A B ∈ sets
  -- Legitimate sets are closed under `⊔`.
  join_mem : ∀ A ∈ sets, ∀ B ∈ sets, join A B ∈ sets

variable {n : ℕ}

/-- The error set of one approximate conjunction: `(A ∩ B) ∆ (A ⊓ B)`. -/
def meetErr (𝓜 : ApproxModel n) (A B : Finset (Point n)) : Finset (Point n) :=
  (A ∩ B) ∆ 𝓜.meet A B

/-- The error set of one approximate disjunction: `(A ∪ B) ∆ (A ⊔ B)`. -/
def joinErr (𝓜 : ApproxModel n) (A B : Finset (Point n)) : Finset (Point n) :=
  (A ∪ B) ∆ 𝓜.join A B

/-- `E` is a legitimate error set: the error set of one approximate gate applied to two
legitimate sets. -/
def IsErrorSet (𝓜 : ApproxModel n) (E : Finset (Point n)) : Prop :=
  ∃ A ∈ 𝓜.sets, ∃ B ∈ 𝓜.sets, E = meetErr 𝓜 A B ∨ E = joinErr 𝓜 A B

/-- The covering form of the method of approximations: some legitimate set `A` disagrees with
`f` only inside the union of at most `t` legitimate error sets. Razborov's distance
`ρ(f, 𝓜)` is the least such `t`. -/
def IntCoverable (𝓜 : ApproxModel n) (f : Finset (Point n)) (t : ℕ) : Prop :=
  ∃ A ∈ 𝓜.sets, ∃ S : Finset (Finset (Point n)),
    S.card ≤ t ∧ (∀ E ∈ S, IsErrorSet 𝓜 E) ∧ f ∆ A ⊆ S.sup id

/-- Coverability is monotone in the number of allowed error sets. -/
theorem IntCoverable.mono {𝓜 : ApproxModel n} {f : Finset (Point n)} {s t : ℕ}
    (h : IntCoverable 𝓜 f s) (hst : s ≤ t) : IntCoverable 𝓜 f t := by
  obtain ⟨A, hA, S, hS, hE, hcov⟩ := h
  exact ⟨A, hA, S, hS.trans hst, hE, hcov⟩

/-- Every legitimate set has covering distance `0` from the model. -/
theorem intCoverable_of_mem {𝓜 : ApproxModel n} {f : Finset (Point n)} (hf : f ∈ 𝓜.sets) :
    IntCoverable 𝓜 f 0 :=
  ⟨f, hf, ∅, by simp, by simp, by simp⟩

/-! ## Elementary symmetric-difference estimates -/

/-- Replacing both arguments of `∩` moves the result only inside the two individual
discrepancies. -/
theorem inter_symmDiff_inter_subset {α : Type*} [DecidableEq α] (a b a' b' : Finset α) :
    (a ∩ b) ∆ (a' ∩ b') ⊆ (a ∆ a') ∪ (b ∆ b') := by
  intro x hx
  simp only [Finset.mem_symmDiff, Finset.mem_inter, Finset.mem_union] at hx ⊢
  tauto

/-- Replacing both arguments of `∪` moves the result only inside the two individual
discrepancies. -/
theorem union_symmDiff_union_subset {α : Type*} [DecidableEq α] (a b a' b' : Finset α) :
    (a ∪ b) ∆ (a' ∪ b') ⊆ (a ∆ a') ∪ (b ∆ b') := by
  intro x hx
  simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
  tauto

/-- The triangle inequality for symmetric difference, as a `Finset` inclusion. -/
theorem symmDiff_subset_union {α : Type*} [DecidableEq α] (a b c : Finset α) :
    a ∆ c ⊆ (a ∆ b) ∪ (b ∆ c) :=
  symmDiff_triangle a b c

/-! ## De Morgan circuits as straight-line programs -/

/-- A gate of a De Morgan circuit, referring to two earlier wires by number. -/
inductive Gate where
  -- The conjunction of wires `i` and `j`.
  | conj (i j : ℕ)
  -- The disjunction of wires `i` and `j`.
  | disj (i j : ℕ)

/-- Exact semantics of one gate, given the current wire values. -/
def Gate.exact (g : Gate) (v : ℕ → Finset (Point n)) : Finset (Point n) :=
  match g with
  | .conj i j => v i ∩ v j
  | .disj i j => v i ∪ v j

/-- Approximate semantics of one gate: `∩` and `∪` are replaced by `⊓` and `⊔`. -/
def Gate.approx (𝓜 : ApproxModel n) (g : Gate) (v : ℕ → Finset (Point n)) : Finset (Point n) :=
  match g with
  | .conj i j => 𝓜.meet (v i) (v j)
  | .disj i j => 𝓜.join (v i) (v j)

/-- The error set incurred by approximating one gate on the current approximate wire values. -/
def Gate.err (𝓜 : ApproxModel n) (g : Gate) (v : ℕ → Finset (Point n)) : Finset (Point n) :=
  match g with
  | .conj i j => meetErr 𝓜 (v i) (v j)
  | .disj i j => joinErr 𝓜 (v i) (v j)

/-- Write value `a` to wire number `len`, leaving every other wire unchanged. -/
def push {α : Type*} (v : ℕ → α) (len : ℕ) (a : α) : ℕ → α :=
  fun k => if k = len then a else v k

/-- Exact evaluation of a gate list: gate number `t` writes wire `len + t`. -/
def runExact : (ℕ → Finset (Point n)) → ℕ → List Gate → ℕ → Finset (Point n)
  | v, _, [] => v
  | v, len, g :: gs => runExact (push v len (g.exact v)) (len + 1) gs

/-- Approximate evaluation of a gate list. -/
def runApprox (𝓜 : ApproxModel n) : (ℕ → Finset (Point n)) → ℕ → List Gate → ℕ → Finset (Point n)
  | v, _, [] => v
  | v, len, g :: gs => runApprox 𝓜 (push v len (g.approx 𝓜 v)) (len + 1) gs

/-- The error sets collected while evaluating a gate list approximately. -/
def runErrs (𝓜 : ApproxModel n) :
    (ℕ → Finset (Point n)) → ℕ → List Gate → Finset (Finset (Point n))
  | _, _, [] => ∅
  | v, len, g :: gs => insert (g.err 𝓜 v) (runErrs 𝓜 (push v len (g.approx 𝓜 v)) (len + 1) gs)

/-- Approximate evaluation keeps every wire legitimate. -/
theorem runApprox_mem (𝓜 : ApproxModel n) :
    ∀ (gs : List Gate) (v : ℕ → Finset (Point n)) (len : ℕ), (∀ k, v k ∈ 𝓜.sets) →
      ∀ k, runApprox 𝓜 v len gs k ∈ 𝓜.sets
  | [], v, _, hv, k => hv k
  | g :: gs, v, len, hv, k => by
    refine runApprox_mem 𝓜 gs _ (len + 1) ?_ k
    intro k'
    unfold push
    split_ifs
    · cases g with
      | conj i j => exact 𝓜.meet_mem _ (hv i) _ (hv j)
      | disj i j => exact 𝓜.join_mem _ (hv i) _ (hv j)
    · exact hv k'

/-- At most one error set is collected per gate. -/
theorem runErrs_card_le (𝓜 : ApproxModel n) :
    ∀ (gs : List Gate) (v : ℕ → Finset (Point n)) (len : ℕ), (runErrs 𝓜 v len gs).card ≤ gs.length
  | [], _, _ => by simp [runErrs]
  | g :: gs, v, len => by
    simp only [runErrs, List.length_cons]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (runErrs_card_le 𝓜 gs _ _))

/-- Every collected error set is a legitimate error set, provided the wires start legitimate. -/
theorem runErrs_isErrorSet (𝓜 : ApproxModel n) :
    ∀ (gs : List Gate) (v : ℕ → Finset (Point n)) (len : ℕ), (∀ k, v k ∈ 𝓜.sets) →
      ∀ E ∈ runErrs 𝓜 v len gs, IsErrorSet 𝓜 E
  | [], _, _, _, E, hE => by simp [runErrs] at hE
  | g :: gs, v, len, hv, E, hE => by
    simp only [runErrs, Finset.mem_insert] at hE
    rcases hE with rfl | hE
    · cases g with
      | conj i j => exact ⟨v i, hv i, v j, hv j, Or.inl rfl⟩
      | disj i j => exact ⟨v i, hv i, v j, hv j, Or.inr rfl⟩
    · refine runErrs_isErrorSet 𝓜 gs _ (len + 1) ?_ E hE
      intro k'
      unfold push
      split_ifs
      · cases g with
        | conj i j => exact 𝓜.meet_mem _ (hv i) _ (hv j)
        | disj i j => exact 𝓜.join_mem _ (hv i) _ (hv j)
      · exact hv k'

/-- One approximate gate moves its output only inside the input discrepancies and its own error
set. -/
theorem Gate.exact_symmDiff_approx_subset (𝓜 : ApproxModel n) (g : Gate)
    (v v' : ℕ → Finset (Point n)) (U : Finset (Point n)) (hU : ∀ k, v k ∆ v' k ⊆ U) :
    g.exact v ∆ g.approx 𝓜 v' ⊆ U ∪ g.err 𝓜 v' := by
  cases g with
  | conj i j =>
    simp only [Gate.exact, Gate.approx, Gate.err, meetErr]
    intro x hx
    have h1 := symmDiff_subset_union (v i ∩ v j) (v' i ∩ v' j) (𝓜.meet (v' i) (v' j)) hx
    rcases Finset.mem_union.1 h1 with h | h
    · rcases Finset.mem_union.1 (inter_symmDiff_inter_subset _ _ _ _ h) with h' | h'
      · exact Finset.mem_union_left _ (hU i h')
      · exact Finset.mem_union_left _ (hU j h')
    · exact Finset.mem_union_right _ h
  | disj i j =>
    simp only [Gate.exact, Gate.approx, Gate.err, joinErr]
    intro x hx
    have h1 := symmDiff_subset_union (v i ∪ v j) (v' i ∪ v' j) (𝓜.join (v' i) (v' j)) hx
    rcases Finset.mem_union.1 h1 with h | h
    · rcases Finset.mem_union.1 (union_symmDiff_union_subset _ _ _ _ h) with h' | h'
      · exact Finset.mem_union_left _ (hU i h')
      · exact Finset.mem_union_left _ (hU j h')
    · exact Finset.mem_union_right _ h

/-- **Gate-by-gate error propagation.** If the exact and approximate wires initially differ only
inside `U`, then after running a gate list every wire differs only inside `U` together with the
collected error sets. -/
theorem run_symmDiff_subset (𝓜 : ApproxModel n) :
    ∀ (gs : List Gate) (v v' : ℕ → Finset (Point n)) (len : ℕ) (U : Finset (Point n)),
      (∀ k, v k ∆ v' k ⊆ U) →
      ∀ k, runExact v len gs k ∆ runApprox 𝓜 v' len gs k ⊆ U ∪ (runErrs 𝓜 v' len gs).sup id
  | [], v, v', _, U, hU, k => by
    simpa [runExact, runApprox, runErrs] using hU k
  | g :: gs, v, v', len, U, hU, k => by
    have hstep : ∀ k', push v len (g.exact v) k' ∆ push v' len (g.approx 𝓜 v') k' ⊆
        U ∪ g.err 𝓜 v' := by
      intro k'
      unfold push
      split_ifs
      · exact g.exact_symmDiff_approx_subset 𝓜 v v' U hU
      · exact (hU k').trans Finset.subset_union_left
    have ih := run_symmDiff_subset 𝓜 gs _ _ (len + 1) _ hstep k
    simp only [runExact, runApprox, runErrs, Finset.sup_insert, id]
    intro x hx
    rcases Finset.mem_union.1 (ih hx) with h | h
    · rcases Finset.mem_union.1 h with h' | h'
      · exact Finset.mem_union_left _ h'
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h')
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)

/-- The initial wires of a De Morgan circuit: `0 ↦ ∅`, `1 ↦ univ`, `2 + 2 * i ↦ x i`,
`3 + 2 * i ↦ ¬x i`, and `∅` on every wire beyond the leaves. -/
def leaf (n : ℕ) (k : ℕ) : Finset (Point n) :=
  if k = 0 then ∅
  else if k = 1 then Finset.univ
  else if h : (k - 2) / 2 < n then lit ⟨(k - 2) / 2, h⟩ ((k - 2) % 2 == 0)
  else ∅

/-- Every leaf wire is legitimate in every approximation model. -/
theorem leaf_mem (𝓜 : ApproxModel n) (k : ℕ) : leaf n k ∈ 𝓜.sets := by
  unfold leaf
  split_ifs
  · exact 𝓜.empty_mem
  · exact 𝓜.univ_mem
  · exact 𝓜.lit_mem _ _
  · exact 𝓜.empty_mem

/-- The leaf wire `2 + 2 * i` carries the positive literal `x i`. -/
theorem leaf_pos (i : Fin n) : leaf n (2 + 2 * i.val) = lit i true := by
  unfold leaf
  have h1 : (2 + 2 * i.val - 2) / 2 = i.val := by omega
  have h2 : (2 + 2 * i.val - 2) % 2 = 0 := by omega
  simp only [show 2 + 2 * i.val ≠ 0 by omega, show 2 + 2 * i.val ≠ 1 by omega, ite_false, h1,
    i.isLt, dite_true, h2]
  rfl

/-- The leaf wire `3 + 2 * i` carries the negated literal `¬x i`. -/
theorem leaf_neg (i : Fin n) : leaf n (3 + 2 * i.val) = lit i false := by
  unfold leaf
  have h1 : (3 + 2 * i.val - 2) / 2 = i.val := by omega
  have h2 : (3 + 2 * i.val - 2) % 2 = 1 := by omega
  simp only [show 3 + 2 * i.val ≠ 0 by omega, show 3 + 2 * i.val ≠ 1 by omega, ite_false, h1,
    i.isLt, dite_true, h2]
  rfl

/-- A De Morgan circuit over `{∧, ∨}` with literal leaves, given as a straight-line program:
gate number `t` writes wire `2 * n + 2 + t`, and `out` names the output wire. -/
structure Circuit (n : ℕ) where
  -- The gates, in evaluation order.
  gates : List Gate
  -- The output wire.
  out : ℕ

/-- The number of gates of a circuit. -/
def Circuit.size (C : Circuit n) : ℕ := C.gates.length

/-- The set of inputs accepted by a circuit. -/
def Circuit.eval (C : Circuit n) : Finset (Point n) :=
  runExact (leaf n) (2 * n + 2) C.gates C.out

/-- The legitimate set obtained by evaluating a circuit with approximate gates. -/
def Circuit.approxEval (𝓜 : ApproxModel n) (C : Circuit n) : Finset (Point n) :=
  runApprox 𝓜 (leaf n) (2 * n + 2) C.gates C.out

/-- The error sets incurred by the approximate evaluation of a circuit. -/
def Circuit.errs (𝓜 : ApproxModel n) (C : Circuit n) : Finset (Finset (Point n)) :=
  runErrs 𝓜 (leaf n) (2 * n + 2) C.gates

/-- The approximate output of a circuit is legitimate. -/
theorem Circuit.approxEval_mem (𝓜 : ApproxModel n) (C : Circuit n) :
    C.approxEval 𝓜 ∈ 𝓜.sets :=
  runApprox_mem 𝓜 C.gates _ _ (leaf_mem 𝓜) _

/-- A circuit incurs at most one error set per gate. -/
theorem Circuit.errs_card_le (𝓜 : ApproxModel n) (C : Circuit n) :
    (C.errs 𝓜).card ≤ C.size :=
  runErrs_card_le 𝓜 C.gates _ _

/-- Every error set incurred by a circuit is a legitimate error set. -/
theorem Circuit.errs_isErrorSet (𝓜 : ApproxModel n) (C : Circuit n) :
    ∀ E ∈ C.errs 𝓜, IsErrorSet 𝓜 E :=
  runErrs_isErrorSet 𝓜 C.gates _ _ (leaf_mem 𝓜)

/-- The exact and approximate outputs of a circuit differ only inside its error sets. -/
theorem Circuit.eval_symmDiff_approxEval_subset (𝓜 : ApproxModel n) (C : Circuit n) :
    C.eval ∆ C.approxEval 𝓜 ⊆ (C.errs 𝓜).sup id := by
  have h := run_symmDiff_subset 𝓜 C.gates (leaf n) (leaf n) (2 * n + 2) ∅ (by simp) C.out
  simpa [Circuit.eval, Circuit.approxEval, Circuit.errs] using h

/-- **Soundness of the method of approximations (covering form).** If a De Morgan circuit
`C` computes `f`, then `f` is within `C.size` error sets of some legitimate set. Equivalently,
Razborov's distance `ρ(f, 𝓜)` is a lower bound on the circuit size of `f`, for every
approximation model `𝓜`. -/
theorem approx_method_lower_bound (𝓜 : ApproxModel n) (C : Circuit n) {f : Finset (Point n)}
    (hC : C.eval = f) : IntCoverable 𝓜 f C.size :=
  ⟨C.approxEval 𝓜, C.approxEval_mem 𝓜, C.errs 𝓜, C.errs_card_le 𝓜, C.errs_isErrorSet 𝓜,
    hC ▸ C.eval_symmDiff_approxEval_subset 𝓜⟩

/-! ## Weights, distributional distance, and error budgets -/

/-- The weight `∑_{x ∈ S} w x` of a set of points. -/
def wt (w : Point n → ℝ) (S : Finset (Point n)) : ℝ := ∑ x ∈ S, w x

/-- Weights of sets are nonnegative under a nonnegative weight function. -/
theorem wt_nonneg {w : Point n → ℝ} (hw : ∀ x, 0 ≤ w x) (S : Finset (Point n)) : 0 ≤ wt w S :=
  Finset.sum_nonneg fun x _ => hw x

/-- Weight is monotone under inclusion. -/
theorem wt_mono {w : Point n → ℝ} (hw : ∀ x, 0 ≤ w x) {S T : Finset (Point n)} (h : S ⊆ T) :
    wt w S ≤ wt w T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => hw x

/-- Weight is subadditive over unions. -/
theorem wt_union_le {w : Point n → ℝ} (hw : ∀ x, 0 ≤ w x) (S T : Finset (Point n)) :
    wt w (S ∪ T) ≤ wt w S + wt w T := by
  unfold wt
  rw [← Finset.sum_union_inter]
  have : 0 ≤ ∑ x ∈ S ∩ T, w x := Finset.sum_nonneg fun x _ => hw x
  linarith

/-- The empty set has weight `0`. -/
@[simp] theorem wt_empty (w : Point n → ℝ) : wt w ∅ = 0 := by simp [wt]

/-- Weight as a sum over the whole cube of a membership indicator. -/
theorem wt_eq_sum_ite (w : Point n → ℝ) (S : Finset (Point n)) :
    wt w S = ∑ x, if x ∈ S then w x else 0 := by
  unfold wt
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The weight of a union of a family is at most the sum of the weights of its members. -/
theorem wt_sup_le {w : Point n → ℝ} (hw : ∀ x, 0 ≤ w x) (S : Finset (Finset (Point n))) :
    wt w (S.sup id) ≤ ∑ E ∈ S, wt w E := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (wt_union_le hw _ _).trans (by simpa using ih)

/-- The distributional distance from `g` to the model under the weight `w`: the least weight of
`g ∆ A` over legitimate sets `A`. -/
def approxDist (𝓜 : ApproxModel n) (w : Point n → ℝ) (g : Finset (Point n)) : ℝ :=
  𝓜.sets.inf' ⟨∅, 𝓜.empty_mem⟩ (fun A => wt w (g ∆ A))

/-- The distributional distance is at most the distance to any particular legitimate set. -/
theorem approxDist_le (𝓜 : ApproxModel n) (w : Point n → ℝ) (g : Finset (Point n))
    {A : Finset (Point n)} (hA : A ∈ 𝓜.sets) : approxDist 𝓜 w g ≤ wt w (g ∆ A) :=
  Finset.inf'_le _ hA

/-- The distributional distance is attained by some legitimate set. -/
theorem exists_approxDist_eq (𝓜 : ApproxModel n) (w : Point n → ℝ) (g : Finset (Point n)) :
    ∃ A ∈ 𝓜.sets, approxDist 𝓜 w g = wt w (g ∆ A) :=
  Finset.exists_mem_eq_inf' _ _

/-- The distributional distance is nonnegative under a nonnegative weight. -/
theorem approxDist_nonneg (𝓜 : ApproxModel n) {w : Point n → ℝ} (hw : ∀ x, 0 ≤ w x)
    (g : Finset (Point n)) : 0 ≤ approxDist 𝓜 w g := by
  obtain ⟨A, _, hA⟩ := exists_approxDist_eq 𝓜 w g
  rw [hA]
  exact wt_nonneg hw _

/-- Legitimate sets are at distributional distance `0`. -/
theorem approxDist_of_mem (𝓜 : ApproxModel n) {w : Point n → ℝ} (hw : ∀ x, 0 ≤ w x)
    {g : Finset (Point n)} (hg : g ∈ 𝓜.sets) : approxDist 𝓜 w g = 0 :=
  le_antisymm (by simpa using approxDist_le 𝓜 w g hg) (approxDist_nonneg 𝓜 hw g)

/-- An error budget: every legitimate error set has weight at most `ε` under `w`. -/
def ErrBound (𝓜 : ApproxModel n) (w : Point n → ℝ) (ε : ℝ) : Prop :=
  ∀ A ∈ 𝓜.sets, ∀ B ∈ 𝓜.sets, wt w (meetErr 𝓜 A B) ≤ ε ∧ wt w (joinErr 𝓜 A B) ≤ ε

/-- Under an error budget, every legitimate error set has weight at most `ε`. -/
theorem ErrBound.wt_le {𝓜 : ApproxModel n} {w : Point n → ℝ} {ε : ℝ} (h : ErrBound 𝓜 w ε)
    {E : Finset (Point n)} (hE : IsErrorSet 𝓜 E) : wt w E ≤ ε := by
  obtain ⟨A, hA, B, hB, rfl | rfl⟩ := hE
  · exact (h A hA B hB).1
  · exact (h A hA B hB).2

/-- **Covering implies distributional closeness.** If `f` is within `t` error sets of the model,
then under every error budget `ε` its distributional distance is at most `t * ε`. -/
theorem IntCoverable.approxDist_le_mul {𝓜 : ApproxModel n} {f : Finset (Point n)} {t : ℕ}
    (h : IntCoverable 𝓜 f t) {w : Point n → ℝ} (hw : ∀ x, 0 ≤ w x) {ε : ℝ}
    (hε : ErrBound 𝓜 w ε) : approxDist 𝓜 w f ≤ t * ε := by
  obtain ⟨A, hA, S, hS, hE, hcov⟩ := h
  have hε0 : 0 ≤ ε := by
    have := (hε ∅ 𝓜.empty_mem ∅ 𝓜.empty_mem).1
    exact (wt_nonneg hw _).trans this
  calc approxDist 𝓜 w f ≤ wt w (f ∆ A) := approxDist_le 𝓜 w f hA
    _ ≤ wt w (S.sup id) := wt_mono hw hcov
    _ ≤ ∑ E ∈ S, wt w E := wt_sup_le hw S
    _ ≤ ∑ _E ∈ S, ε := Finset.sum_le_sum fun E hES => hε.wt_le (hE E hES)
    _ = S.card * ε := by simp
    _ ≤ t * ε := by
      apply mul_le_mul_of_nonneg_right _ hε0
      exact_mod_cast hS

/-- **Soundness of the method of approximations (distributional form).** If a De Morgan circuit
`C` computes `f`, then for every nonnegative weight `w` under which every error set has weight
at most `ε`, the distributional distance of `f` from the model is at most `C.size * ε`. Thus
exhibiting `w` with `approxDist 𝓜 w f > s * ε` proves that `f` needs more than `s` gates; this is
the error-counting form used in the monotone lower bounds of Razborov and Alon–Boppana. -/
theorem approx_method_distributional_lower_bound (𝓜 : ApproxModel n) (C : Circuit n)
    {f : Finset (Point n)} (hC : C.eval = f) {w : Point n → ℝ} (hw : ∀ x, 0 ≤ w x) {ε : ℝ}
    (hε : ErrBound 𝓜 w ε) : approxDist 𝓜 w f ≤ C.size * ε :=
  (approx_method_lower_bound 𝓜 C hC).approxDist_le_mul hw hε

/-! ## Concrete circuits -/

/-- The single-gate circuit `x i ∧ ¬x j`. -/
def andNotCircuit (i j : Fin n) : Circuit n :=
  ⟨[.conj (2 + 2 * i.val) (3 + 2 * j.val)], 2 * n + 2⟩

/-- The circuit `andNotCircuit i j` computes `x i ∧ ¬x j` with one gate. -/
theorem andNotCircuit_eval (i j : Fin n) :
    (andNotCircuit i j).eval = lit i true ∩ lit j false := by
  simp [andNotCircuit, Circuit.eval, runExact, push, Gate.exact, leaf_pos, leaf_neg]

/-- Instantiating soundness: `x i ∧ ¬x j` is within one error set of every model. -/
theorem andNot_intCoverable_one (𝓜 : ApproxModel n) (i j : Fin n) :
    IntCoverable 𝓜 (lit i true ∩ lit j false) 1 :=
  approx_method_lower_bound 𝓜 (andNotCircuit i j) (andNotCircuit_eval i j)

end PNP.RazborovApproximationModelCore
