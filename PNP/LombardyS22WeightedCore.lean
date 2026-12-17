/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ang87DFAMyhillNerodeCore
import PNP.RS59FiniteAutomataCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Automata, Conjugacy, Morphisms, and Congruences (Lombardy & Sakarovitch 2022, Core)

This module formalizes Sections 2 and 3.1–3.2 (up to Remarks 3.10 and 3.11) of
Sylvain Lombardy and Jacques Sakarovitch, *"Morphisms and Minimisation of Weighted Automata"*,
*Fundamenta Informaticae* 186(1-4):195–218, 2022 (`doi:10.46298/fi.8870` /
`doi:10.3233/FI-222126`; `arXiv:2112.09387v5`).

## Main Components

1. **Matrix Algebra & Weight Semirings:**
   - Finite-state vector/matrix operations (`matMul`, `rowVecMul`, `matColMul`, `dotProd`,
     `idMat`, `charVec`) over arbitrary `[Semiring K]` (with no commutativity or additive
     cancellation assumptions).
   - `BoolWeight` (the Boolean semiring `𝔹`) and `ZeroSemiringUnit` (the trivial zero semiring
     `1 = 0`).
2. **Weighted Automata (`KAutomaton`) & Augmented Automata (`augment`):**
   - Formalizes `KAutomaton K α Q = ⟨I, E, T⟩`, word transition matrices `wordMat`, behavior
     series `|A|(w)`, and state futures `Fut_A(p)(w)` (`Proposition 3.8`).
   - Formalizes the augmented alphabet `AugSym α = α ∪ {$}`, augmented states
     `AugState Q = {i} ∪ Q ∪ {t}`, and augmented automaton `augment A`, proving `|Ã| = $ |A| $`.
3. **Conjugacy, Amalgamation Matrices, Morphisms, & Congruences:**
   - `IsConjugate` (`Definition 3.1`), `conjugate_behavior_eq` (**Proposition 3.2**),
     `amalgamationMat` (`X_φ`), `selectionMat` (`Y_φ`, with `Y_φ · X_φ = I_R`), and
     `IsMorphism` (`Definition 3.3`).
   - Finite equivalences `FinEquiv Q` and the equivalence between kernel congruences
     (`Definition 3.4`) and the outgoing class-sum / final-weight equations (**Proposition 3.5**),
     plus future invariance (**Proposition 3.8**).
4. **Boolean Specialization, Augmented Repairs, & DFA/NFA Bridges:**
   - **Remark 3.10** (four Boolean morphism conditions) and **Remark 3.11** (augmented
     morphisms and congruences), together with explicit counterexamples showing why `IsEq10`
     (`{i} ∈ P ∧ {t} ∈ P`) and `Nonempty Q` (`|Q| ≥ 1`) are required: a 1-state dead automaton
     over `ℤ` collapsing `{i, p}` and a trivial-zero-semiring automaton collapsing `{i, t}`.
   - Exact behavior-preserving embeddings from `Ang87DFAMyhillNerodeCore.AngDFA`,
     `RS59FiniteAutomataCore.RS59DFA`, and `RS59FiniteAutomataCore.RS59NFA` into
     `KAutomaton BoolWeight`, connecting congruences directly to `NerodeEquiv`.
-/

set_option autoImplicit false

namespace PNP.LombardyS22

open PNP.Ang87DFAMyhillNerodeCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Finite Matrix Algebra and Reference Semirings -/

/-- Matrix product `M · N` for finite-dimensional matrices over a semiring `K`. -/
def matMul {Q R S K : Type} [Fintype R] [Semiring K]
    (M : Q → R → K) (N : R → S → K) : Q → S → K :=
  fun q s => ∑ r : R, M q r * N r s

/-- Row-vector times matrix `v · M` over a semiring `K`. -/
def rowVecMul {Q R K : Type} [Fintype Q] [Semiring K]
    (v : Q → K) (M : Q → R → K) : R → K :=
  fun r => ∑ q : Q, v q * M q r

/-- Matrix times column-vector `M · u` over a semiring `K`. -/
def matColMul {Q R K : Type} [Fintype R] [Semiring K]
    (M : Q → R → K) (u : R → K) : Q → K :=
  fun q => ∑ r : R, M q r * u r

/-- Dot product `∑ q, u q * v q` of two `Q`-indexed vectors over `K`. -/
def dotProd {Q K : Type} [Fintype Q] [Semiring K] (u v : Q → K) : K :=
  ∑ q : Q, u q * v q

/-- Identity matrix `I_Q` over a semiring `K`. -/
def idMat {Q K : Type} [DecidableEq Q] [Semiring K] : Q → Q → K :=
  fun p q => if p = q then 1 else 0

/-- Characteristic vector `I_p` of a state `p : Q` (`1` at `p`, `0` elsewhere). -/
def charVec {Q K : Type} [DecidableEq Q] [Semiring K] (p : Q) : Q → K :=
  fun q => if q = p then 1 else 0

/-- Associativity of matrix multiplication `(M · N) · L = M · (N · L)`. -/
theorem matMul_assoc {Q R S T K : Type} [Fintype R] [Fintype S] [Semiring K]
    (M : Q → R → K) (N : R → S → K) (L : S → T → K) :
    matMul (matMul M N) L = matMul M (matMul N L) := by
  funext q t
  simp only [matMul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Associativity `(v · M) · N = v · (M · N)` for row vectors. -/
theorem rowVecMul_matMul {Q R S K : Type} [Fintype Q] [Fintype R] [Semiring K]
    (v : Q → K) (M : Q → R → K) (N : R → S → K) :
    rowVecMul (rowVecMul v M) N = rowVecMul v (matMul M N) := by
  funext s
  simp only [rowVecMul, matMul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Associativity `(M · N) · u = M · (N · u)` for column vectors. -/
theorem matMul_matColMul {Q R S K : Type} [Fintype R] [Fintype S] [Semiring K]
    (M : Q → R → K) (N : R → S → K) (u : S → K) :
    matColMul (matMul M N) u = matColMul M (matColMul N u) := by
  funext q
  simp only [matColMul, matMul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Inner-product adjointness `(v · M) · u = v · (M · u)`. -/
theorem dotProd_rowVecMul {Q R K : Type} [Fintype Q] [Fintype R] [Semiring K]
    (v : Q → K) (M : Q → R → K) (u : R → K) :
    dotProd (rowVecMul v M) u = dotProd v (matColMul M u) := by
  simp only [dotProd, rowVecMul, matColMul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Right identity law `M · I_R = M`. -/
@[simp] theorem matMul_idMat {Q R K : Type} [Fintype R] [DecidableEq R] [Semiring K]
    (M : Q → R → K) : matMul M idMat = M := by
  funext q r
  simp only [matMul, idMat, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hb; rw [ite_eq_right_iff]; intro h; exact (hb h).elim
  · intro hr; exact (hr (Finset.mem_univ r)).elim

/-- Left identity law `I_Q · M = M`. -/
@[simp] theorem idMat_matMul {Q R K : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (M : Q → R → K) : matMul idMat M = M := by
  funext q r
  simp only [matMul, idMat, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb; rw [ite_eq_right_iff]; intro h; exact (hb h.symm).elim
  · intro hq; exact (hq (Finset.mem_univ q)).elim

/-- Left identity law `I_Q · u = u` on column vectors. -/
@[simp] theorem idMat_matColMul {Q K : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (u : Q → K) : matColMul idMat u = u := by
  funext q
  simp only [matColMul, idMat, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb; rw [ite_eq_right_iff]; intro h; exact (hb h.symm).elim
  · intro hq; exact (hq (Finset.mem_univ q)).elim

/-- Evaluating `I_p · M` returns row `p` of `M`. -/
@[simp] theorem charVec_rowVecMul {Q R K : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (p : Q) (M : Q → R → K) : rowVecMul (charVec p) M = M p := by
  funext r
  simp only [rowVecMul, charVec, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb; simp [hb]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

/-- Dot product against `I_p` extracts entry `p`. -/
@[simp] theorem charVec_dotProd {Q K : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (p : Q) (u : Q → K) : dotProd (charVec p) u = u p := by
  simp only [dotProd, charVec, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb; simp [hb]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

/-- The two-element Boolean semiring `𝔹 = ({false, true}, ||, &&, false, true)`. -/
structure BoolWeight where
  -- Underlying Boolean truth value.
  val : Bool
  deriving DecidableEq, Repr

/-- Extensionality for `BoolWeight`. -/
@[ext] theorem BoolWeight.ext {a b : BoolWeight} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp_all

instance : Fintype BoolWeight where
  elems := {⟨false⟩, ⟨true⟩}
  complete x := by cases x with | mk b => cases b <;> simp

instance : Zero BoolWeight := ⟨⟨false⟩⟩
instance : One BoolWeight := ⟨⟨true⟩⟩
instance : Add BoolWeight := ⟨fun a b => ⟨a.val || b.val⟩⟩
instance : Mul BoolWeight := ⟨fun a b => ⟨a.val && b.val⟩⟩

/-- The multiplicative identity of `BoolWeight` is `⟨true⟩`. -/
@[simp] theorem BoolWeight.one_val : (1 : BoolWeight).val = true := rfl

/-- The additive identity of `BoolWeight` is `⟨false⟩`. -/
@[simp] theorem BoolWeight.zero_val : (0 : BoolWeight).val = false := rfl

/-- Addition in `BoolWeight` is logical disjunction. -/
@[simp] theorem BoolWeight.add_val (a b : BoolWeight) : (a + b).val = (a.val || b.val) := rfl

/-- Multiplication in `BoolWeight` is logical conjunction. -/
@[simp] theorem BoolWeight.mul_val (a b : BoolWeight) : (a * b).val = (a.val && b.val) := rfl

instance : Semiring BoolWeight where
  zero := ⟨false⟩
  one := ⟨true⟩
  add a b := ⟨a.val || b.val⟩
  mul a b := ⟨a.val && b.val⟩
  nsmul := nsmulRec
  npow := npowRec
  add_assoc a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a with | mk a => cases a <;> rfl
  add_zero a := by cases a with | mk a => cases a <;> rfl
  add_comm a b := by cases a with | mk a => cases b with | mk b => cases a <;> cases b <;> rfl
  left_distrib a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a with | mk a => cases a <;> rfl
  mul_zero a := by cases a with | mk a => cases a <;> rfl
  mul_assoc a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a with | mk a => cases a <;> rfl
  mul_one a := by cases a with | mk a => cases a <;> rfl

/-- A `Finset` sum over `BoolWeight` equals `1` iff some element has value `1`. -/
theorem sum_boolWeight_eq_one_iff {ι : Type} (s : Finset ι) (f : ι → BoolWeight) :
    (∑ i ∈ s, f i) = 1 ↔ ∃ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
      intro h; have := congrArg BoolWeight.val h; simp at this
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      constructor
      · intro h
        have hv : (f a).val = true ∨ (∑ i ∈ s, f i).val = true := by
          have := congrArg BoolWeight.val h
          simpa [Bool.or_eq_true] using this
        rcases hv with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, BoolWeight.ext h1⟩
        · obtain ⟨i, hi, hfi⟩ := ih.mp (BoolWeight.ext h2)
          exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩
      · rintro ⟨i, hi, hfi⟩
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · apply BoolWeight.ext
          simp [hfi]
        · have hs : (∑ j ∈ s, f j) = 1 := ih.mpr ⟨i, hi', hfi⟩
          apply BoolWeight.ext
          simp [hs]

/-- A `Finset` sum over `BoolWeight` equals `0` iff all summands equal `0`. -/
theorem sum_boolWeight_eq_zero_iff {ι : Type} (s : Finset ι) (f : ι → BoolWeight) :
    (∑ i ∈ s, f i) = 0 ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      constructor
      · intro h i hi
        have hval := congrArg BoolWeight.val h
        simp only [BoolWeight.add_val, BoolWeight.zero_val, Bool.or_eq_false_iff] at hval
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact BoolWeight.ext hval.1
        · exact ih.mp (BoolWeight.ext hval.2) i hi'
      · intro hall
        apply BoolWeight.ext
        have ha0 : f a = 0 := hall a (Finset.mem_insert_self a s)
        have hs0 : (∑ j ∈ s, f j) = 0 := ih.mpr fun j hj => hall j (Finset.mem_insert_of_mem hj)
        simp [ha0, hs0]

/-- Trivial one-element zero semiring where `1 = 0`. Used to demonstrate why `{i} ∈ P` and
`{t} ∈ P` must be enforced explicitly in Remark 3.11. -/
inductive ZeroSemiringUnit : Type where
  -- Unique element representing both `0` and `1`.
  | zero
  deriving DecidableEq, Repr

instance : Fintype ZeroSemiringUnit where
  elems := {.zero}
  complete x := by cases x; simp

instance : Semiring ZeroSemiringUnit where
  zero := .zero
  one := .zero
  add _ _ := .zero
  mul _ _ := .zero
  nsmul _ _ := .zero
  npow _ _ := .zero
  add_assoc _ _ _ := rfl
  zero_add x := by cases x; rfl
  add_zero x := by cases x; rfl
  add_comm _ _ := rfl
  left_distrib _ _ _ := rfl
  right_distrib _ _ _ := rfl
  zero_mul _ := rfl
  mul_zero _ := rfl
  mul_assoc _ _ _ := rfl
  one_mul x := by cases x; rfl
  mul_one x := by cases x; rfl

/-! ## Section 2: Weighted Automata, Behavior Series, Futures, and Augmentation -/

/-- A `K`-automaton `A = ⟨I, E, T⟩` over input alphabet `α` and state space `Q`. -/
structure KAutomaton (K α Q : Type) where
  -- Initial weight vector `I : Q → K`.
  init : Q → K
  -- Labeled transition weight function `E : Q → α → Q → K`.
  trans : Q → α → Q → K
  -- Final weight vector `T : Q → K`.
  final : Q → K

namespace KAutomaton

section Basic

variable {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]

/-- Single-letter transition matrix `E(·, a, ·) : Q → Q → K`. -/
def letterMat (A : KAutomaton K α Q) (a : α) : Q → Q → K :=
  fun p q => A.trans p a q

/-- Word transition matrix `E^w : Q → Q → K` accumulating path weights labeled by `w`. -/
def wordMat (A : KAutomaton K α Q) : List α → Q → Q → K
  | [] => idMat
  | a :: w => matMul (A.letterMat a) (A.wordMat w)

/-- `wordMat` on the empty word is the identity matrix. -/
@[simp] theorem wordMat_nil (A : KAutomaton K α Q) :
    A.wordMat [] = idMat := rfl

/-- `wordMat` on `a :: w` multiplies `letterMat a` on the left by `wordMat w`. -/
@[simp] theorem wordMat_cons (A : KAutomaton K α Q) (a : α) (w : List α) :
    A.wordMat (a :: w) = matMul (A.letterMat a) (A.wordMat w) := rfl

/-- `wordMat` distributes multiplicatively over word concatenation `u ++ v`. -/
theorem wordMat_append (A : KAutomaton K α Q) (u v : List α) :
    A.wordMat (u ++ v) = matMul (A.wordMat u) (A.wordMat v) := by
  induction u with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, wordMat_cons, ih]
      exact (matMul_assoc (A.letterMat a) (A.wordMat u) (A.wordMat v)).symm

/-- `wordMat` on a single letter `[a]` equals `letterMat a`. -/
@[simp] theorem wordMat_singleton (A : KAutomaton K α Q) (a : α) :
    A.wordMat [a] = A.letterMat a := by
  simp [wordMat]

/-- Behavior series `|A| : List α → K` realized by `A`, mapping `w` to `I · E^w · T`. -/
def behavior (A : KAutomaton K α Q) (w : List α) : K :=
  dotProd A.init (matColMul (A.wordMat w) A.final)

/-- Future series `Fut_A(p) : List α → K` of a state `p : Q`, equal to `I_p · E^w · T`. -/
def fut (A : KAutomaton K α Q) (p : Q) (w : List α) : K :=
  matColMul (A.wordMat w) A.final p

/-- `fut A p w` equals `dotProd (charVec p) (matColMul (A.wordMat w) A.final)` (Eq. (1)). -/
theorem fut_eq_charVec_behavior (A : KAutomaton K α Q) (p : Q) (w : List α) :
    A.fut p w = dotProd (charVec p) (matColMul (A.wordMat w) A.final) := by
  simp [fut]

/-- Behavior of `A` decomposes as the `init`-weighted sum of state futures. -/
theorem behavior_eq_sum_init_fut (A : KAutomaton K α Q) (w : List α) :
    A.behavior w = ∑ p : Q, A.init p * A.fut p w := rfl

/-- Future on the empty word equals the final weight `T_p`. -/
@[simp] theorem fut_nil (A : KAutomaton K α Q) (p : Q) :
    A.fut p [] = A.final p := by
  simp [fut]

/-- Future on `a :: w` unfolds via outgoing transitions on `a`. -/
theorem fut_cons (A : KAutomaton K α Q) (p : Q) (a : α) (w : List α) :
    A.fut p (a :: w) = ∑ q : Q, A.trans p a q * A.fut q w := by
  unfold fut
  rw [wordMat_cons, matMul_matColMul]
  rfl

end Basic

end KAutomaton

/-- Augmented alphabet `A_$ = A ∪ {$}` formed by adjoining a boundary marker `marker` (`$`). -/
inductive AugSym (α : Type) where
  -- Original input symbol `a ∈ α`.
  | letter (a : α)
  -- Boundary marker `$`.
  | marker
  deriving DecidableEq, Repr

private def augSymEquivOption (α : Type) : AugSym α ≃ Option α where
  toFun
    | .letter a => some a
    | .marker => none
  invFun
    | some a => .letter a
    | none => .marker
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance {α : Type} [Fintype α] : Fintype (AugSym α) :=
  Fintype.ofEquiv (Option α) (augSymEquivOption α).symm

/-- Augmented state space `Q ∪ {i, t}` with dedicated initial state `i` and final state `t`. -/
inductive AugState (Q : Type) where
  -- Dedicated initial state `i`.
  | initState
  -- True state `q ∈ Q` from the original automaton.
  | trueState (q : Q)
  -- Dedicated final state `t`.
  | finalState
  deriving DecidableEq, Repr

private def augStateEquivOption (Q : Type) : AugState Q ≃ Option (Option Q) where
  toFun
    | .initState => none
    | .finalState => some none
    | .trueState q => some (some q)
  invFun
    | none => .initState
    | some none => .finalState
    | some (some q) => .trueState q
  left_inv x := by cases x <;> rfl
  right_inv x := by
    cases x with
    | none => rfl
    | some y => cases y <;> rfl

instance {Q : Type} [Fintype Q] : Fintype (AugState Q) :=
  Fintype.ofEquiv (Option (Option Q)) (augStateEquivOption Q).symm

/-- Sum over `AugState Q` splits into `.initState`, true states `Q`, and `.finalState`. -/
theorem sum_augState {Q M : Type} [Fintype Q] [AddCommMonoid M] (f : AugState Q → M) :
    (∑ s : AugState Q, f s) = f .initState + (∑ q : Q, f (.trueState q)) + f .finalState := by
  rw [← Equiv.sum_comp (augStateEquivOption Q).symm f]
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [augStateEquivOption, Equiv.coe_fn_symm_mk]
  rw [add_assoc, add_comm (f .finalState), ← add_assoc]

/-- The augmented automaton `Ã = (Q, i, Ẽ, t)` associated with `A = ⟨I, E, T⟩` (Eq. (2)). -/
def augment {K α Q : Type} [Semiring K] (A : KAutomaton K α Q) :
    KAutomaton K (AugSym α) (AugState Q) where
  init s := match s with | .initState => 1 | _ => 0
  final s := match s with | .finalState => 1 | _ => 0
  trans s₁ sym s₂ :=
    match s₁, sym, s₂ with
    | .initState, .marker, .trueState q => A.init q
    | .trueState p, .letter a, .trueState q => A.trans p a q
    | .trueState p, .marker, .finalState => A.final p
    | _, _, _ => 0

@[simp] private theorem augment_init_init {K α Q : Type} [Semiring K] (A : KAutomaton K α Q) :
    (augment A).init .initState = 1 := rfl
@[simp] private theorem augment_init_true {K α Q : Type} [Semiring K] (A : KAutomaton K α Q)
    (q : Q) : (augment A).init (.trueState q) = 0 := rfl
@[simp] private theorem augment_init_final {K α Q : Type} [Semiring K] (A : KAutomaton K α Q) :
    (augment A).init .finalState = 0 := rfl
@[simp] private theorem augment_final_init {K α Q : Type} [Semiring K] (A : KAutomaton K α Q) :
    (augment A).final .initState = 0 := rfl
@[simp] private theorem augment_final_true {K α Q : Type} [Semiring K] (A : KAutomaton K α Q)
    (q : Q) : (augment A).final (.trueState q) = 0 := rfl
@[simp] private theorem augment_final_final {K α Q : Type} [Semiring K] (A : KAutomaton K α Q) :
    (augment A).final .finalState = 1 := rfl
@[simp] private theorem augment_trans_init_letter {K α Q : Type} [Semiring K]
    (A : KAutomaton K α Q) (a : α) (s : AugState Q) :
    (augment A).trans .initState (.letter a) s = 0 := by cases s <;> rfl
@[simp] private theorem augment_trans_final {K α Q : Type} [Semiring K]
    (A : KAutomaton K α Q) (sym : AugSym α) (s : AugState Q) :
    (augment A).trans .finalState sym s = 0 := by cases sym <;> cases s <;> rfl
@[simp] private theorem augment_trans_to_init {K α Q : Type} [Semiring K]
    (A : KAutomaton K α Q) (s : AugState Q) (sym : AugSym α) :
    (augment A).trans s sym .initState = 0 := by cases s <;> cases sym <;> rfl
@[simp] private theorem augment_trans_true_letter_true {K α Q : Type} [Semiring K]
    (A : KAutomaton K α Q) (p q : Q) (a : α) :
    (augment A).trans (.trueState p) (.letter a) (.trueState q) = A.trans p a q := rfl
@[simp] private theorem augment_trans_true_letter_final {K α Q : Type} [Semiring K]
    (A : KAutomaton K α Q) (p : Q) (a : α) :
    (augment A).trans (.trueState p) (.letter a) .finalState = 0 := rfl
@[simp] private theorem augment_trans_init_marker_true {K α Q : Type} [Semiring K]
    (A : KAutomaton K α Q) (q : Q) :
    (augment A).trans .initState .marker (.trueState q) = A.init q := rfl
@[simp] private theorem augment_trans_init_marker_final {K α Q : Type} [Semiring K]
    (A : KAutomaton K α Q) :
    (augment A).trans .initState .marker .finalState = 0 := rfl
@[simp] private theorem augment_trans_true_marker_true {K α Q : Type} [Semiring K]
    (A : KAutomaton K α Q) (p q : Q) :
    (augment A).trans (.trueState p) .marker (.trueState q) = 0 := rfl
@[simp] private theorem augment_trans_true_marker_final {K α Q : Type} [Semiring K]
    (A : KAutomaton K α Q) (p : Q) :
    (augment A).trans (.trueState p) .marker .finalState = A.final p := rfl

/-- True-state submatrix of `wordMat (augment A)` along a mapped word `w.map .letter`. -/
theorem augment_wordMat_map_letter {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (A : KAutomaton K α Q) (w : List α) :
    ∀ s₁ s₂ : AugState Q,
      (augment A).wordMat (w.map .letter) s₁ s₂ =
        match s₁, s₂ with
        | .trueState p, .trueState q => A.wordMat w p q
        | _, _ => if w = [] ∧ s₁ = s₂ then 1 else 0 := by
  induction w with
  | nil =>
      intro s₁ s₂
      cases s₁ <;> cases s₂ <;> simp [KAutomaton.wordMat, idMat]
  | cons a w ih =>
      intro s₁ s₂
      rw [List.map_cons, KAutomaton.wordMat_cons]
      change (∑ r : AugState Q, (augment A).trans s₁ (.letter a) r *
          (augment A).wordMat (w.map .letter) r s₂) = _
      rw [sum_augState]
      cases s₁ with
      | initState => simp
      | finalState => simp
      | trueState p =>
          cases s₂ with
          | initState =>
              have hr : ∀ q : Q, (augment A).wordMat (w.map .letter) (.trueState q) .initState = 0 :=
                fun q => by rw [ih (.trueState q) .initState]; simp
              simp [hr]
          | finalState =>
              have hr : ∀ q : Q, (augment A).wordMat (w.map .letter) (.trueState q) .finalState = 0 :=
                fun q => by rw [ih (.trueState q) .finalState]; simp
              simp [hr]
          | trueState q =>
              have htrue : ∀ r : Q,
                  (augment A).wordMat (w.map .letter) (.trueState r) (.trueState q) =
                    A.wordMat w r q := fun r => ih (.trueState r) (.trueState q)
              simp only [augment_trans_true_letter_true, augment_trans_to_init,
                augment_trans_true_letter_final, zero_mul, zero_add, add_zero, htrue]
              rfl

/-- Augmented behavior identity: `|Ã|($ w $) = |A|(w)` for every `w : List α`. -/
theorem augment_behavior_bracket {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (A : KAutomaton K α Q) (w : List α) :
    (augment A).behavior ([.marker] ++ w.map .letter ++ [.marker]) = A.behavior w := by
  unfold KAutomaton.behavior dotProd matColMul
  rw [sum_augState]
  simp only [augment_init_init, augment_init_true, augment_init_final,
    zero_mul, Finset.sum_const_zero, add_zero, one_mul]
  rw [List.append_assoc, List.singleton_append, KAutomaton.wordMat_cons]
  have hfin : (∑ s : AugState Q,
      (matMul ((augment A).letterMat .marker)
        ((augment A).wordMat (w.map .letter ++ [.marker]))) .initState s *
      (augment A).final s) =
      (matMul ((augment A).letterMat .marker)
        ((augment A).wordMat (w.map .letter ++ [.marker]))) .initState .finalState := by
    rw [sum_augState]
    simp only [augment_final_init, augment_final_true, augment_final_final,
      mul_zero, Finset.sum_const_zero, zero_add, mul_one]
  rw [hfin]
  unfold matMul
  rw [sum_augState]
  have hm_i : (augment A).letterMat .marker .initState .initState = 0 := by
    change (augment A).trans .initState .marker .initState = 0; simp
  have hm_f : (augment A).letterMat .marker .initState .finalState = 0 := by
    change (augment A).trans .initState .marker .finalState = 0; simp
  simp only [hm_i, hm_f, zero_mul, add_zero, zero_add]
  rw [KAutomaton.wordMat_append]
  have hm_t : ∀ p, (augment A).letterMat .marker .initState (.trueState p) = A.init p :=
    fun _ => rfl
  simp_rw [hm_t, matMul, sum_augState]
  have hmw : ∀ p,
      (augment A).wordMat (w.map .letter) (.trueState p) .initState *
        (augment A).wordMat [.marker] .initState .finalState = 0 := by
    intro p; rw [augment_wordMat_map_letter]; simp
  have hmw_f : ∀ p,
      (augment A).wordMat (w.map .letter) (.trueState p) .finalState *
        (augment A).wordMat [.marker] .finalState .finalState = 0 := by
    intro p; rw [augment_wordMat_map_letter]; simp
  have hm_end : ∀ q, (augment A).wordMat [.marker] (.trueState q) .finalState = A.final q :=
    fun q => by rw [KAutomaton.wordMat_singleton]; rfl
  simp_rw [hmw, hmw_f, hm_end, zero_add, add_zero]
  have hmw_t : ∀ p q,
      (augment A).wordMat (w.map .letter) (.trueState p) (.trueState q) = A.wordMat w p q :=
    fun p q => augment_wordMat_map_letter A w (.trueState p) (.trueState q)
  simp_rw [hmw_t]

/-- An augmented transition matrix vanishes on any word leaving `.trueState` or re-entering
`.initState`, so `|Ã|` vanishes outside `$ A^* $`. -/
theorem augment_wordMat_initState_eq_zero {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (A : KAutomaton K α Q) :
    ∀ (u : List (AugSym α)) (s : AugState Q), u ≠ [] → (augment A).wordMat u s .initState = 0 := by
  intro u
  induction u with
  | nil => intro _ h; exact (h rfl).elim
  | cons sym u ih =>
      intro s _
      rw [KAutomaton.wordMat_cons]
      unfold matMul
      rw [sum_augState]
      cases u with
      | nil =>
          simp only [KAutomaton.wordMat_nil]
          have hterm : ∀ r : AugState Q,
              (augment A).letterMat sym s r * idMat r .initState = 0 := by
            intro r
            cases r with
            | initState =>
                have hid : (idMat : AugState Q → AugState Q → K) .initState .initState = 1 := rfl
                change (augment A).trans s sym .initState *
                  (idMat : AugState Q → AugState Q → K) .initState .initState = 0
                rw [hid, mul_one]
                simp
            | trueState q =>
                have hid :
                    (idMat : AugState Q → AugState Q → K) (.trueState q) .initState = 0 := rfl
                rw [hid, mul_zero]
            | finalState =>
                have hid : (idMat : AugState Q → AugState Q → K) .finalState .initState = 0 := rfl
                rw [hid, mul_zero]
          simp only [hterm, Finset.sum_const_zero, add_zero]
      | cons sym' u' =>
          have h0 : ∀ r, (augment A).wordMat (sym' :: u') r .initState = 0 :=
            fun r => ih r (List.cons_ne_nil _ _)
          simp [h0]

/-- `wordMat (augment A)` out of `.finalState` vanishes for any nonempty word. -/
theorem augment_wordMat_from_finalState_eq_zero {K α Q : Type} [Fintype Q] [DecidableEq Q]
    [Semiring K] (A : KAutomaton K α Q) :
    ∀ (u : List (AugSym α)) (s : AugState Q), u ≠ [] →
      (augment A).wordMat u .finalState s = 0 := by
  intro u
  cases u with
  | nil => intro _ h; exact (h rfl).elim
  | cons sym u =>
      intro s _
      rw [KAutomaton.wordMat_cons]
      unfold matMul
      rw [sum_augState]
      change (augment A).trans .finalState sym .initState * _ +
        (∑ q, (augment A).trans .finalState sym (.trueState q) * _) +
        (augment A).trans .finalState sym .finalState * _ = 0
      simp

/-- If a word `ws : List (AugSym α)` is not of the form `[.marker] ++ w.map .letter ++ [.marker]`,
then `(augment A).behavior ws = 0`. -/
theorem augment_behavior_vanishes {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (A : KAutomaton K α Q) (ws : List (AugSym α))
    (hnot : ¬ ∃ w : List α, ws = [.marker] ++ w.map .letter ++ [.marker]) :
    (augment A).behavior ws = 0 := by
  unfold KAutomaton.behavior dotProd matColMul
  rw [sum_augState]
  simp only [augment_init_init, augment_init_true, augment_init_final,
    zero_mul, Finset.sum_const_zero, add_zero, one_mul]
  rw [sum_augState]
  simp only [augment_final_init, augment_final_true, augment_final_final,
    mul_zero, Finset.sum_const_zero, zero_add, mul_one]
  cases ws with
  | nil => simp [idMat]
  | cons sym₀ rest =>
      cases sym₀ with
      | letter a =>
          rw [KAutomaton.wordMat_cons]
          unfold matMul
          rw [sum_augState]
          change (augment A).trans .initState (.letter a) .initState * _ +
            (∑ q, (augment A).trans .initState (.letter a) (.trueState q) * _) +
            (augment A).trans .initState (.letter a) .finalState * _ = 0
          simp
      | marker =>
          cases rest using List.reverseRecOn with
          | nil =>
              rw [KAutomaton.wordMat_singleton]
              rfl
          | append_singleton mid lastSym =>
              cases lastSym with
              | letter b =>
                  have hsplit : AugSym.marker :: (mid ++ [AugSym.letter b]) =
                      (AugSym.marker :: mid) ++ [AugSym.letter b] := by simp
                  rw [hsplit, KAutomaton.wordMat_append]
                  unfold matMul
                  rw [sum_augState]
                  have hmid_fin : ∀ r,
                      (augment A).wordMat [AugSym.letter b] r .finalState = 0 := by
                    intro r
                    rw [KAutomaton.wordMat_singleton]
                    cases r <;> change (augment A).trans _ (.letter b) .finalState = 0 <;> simp
                  simp [hmid_fin]
              | marker =>
                  have hhas_marker : ∃ u v, mid = u ++ [.marker] ++ v := by
                    by_contra hnone
                    have hall : ∀ sym ∈ mid, ∃ a, sym = .letter a := by
                      intro sym hmem
                      cases sym with
                      | letter a => exact ⟨a, rfl⟩
                      | marker =>
                          obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hmem
                          exact (hnone ⟨u, v, by simp⟩).elim
                    have hex_aux : ∀ l : List (AugSym α),
                        (∀ sym ∈ l, ∃ a, sym = .letter a) → ∃ w : List α, l = w.map .letter := by
                      intro l hl
                      induction l with
                      | nil => exact ⟨[], rfl⟩
                      | cons x xs ih =>
                          obtain ⟨a, rfl⟩ := hl x List.mem_cons_self
                          obtain ⟨w, hw⟩ := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
                          exact ⟨a :: w, by simp [hw]⟩
                    obtain ⟨w, rfl⟩ := hex_aux mid hall
                    exact hnot ⟨w, by simp⟩
                  obtain ⟨u, v, rfl⟩ := hhas_marker
                  have hsplit : AugSym.marker :: (u ++ [.marker] ++ v ++ [.marker]) =
                      ([.marker] ++ u ++ [.marker]) ++ (v ++ [.marker]) := by simp
                  have hvne : v ++ [AugSym.marker] ≠ [] := by simp
                  have hfrom_f := augment_wordMat_from_finalState_eq_zero A (v ++ [.marker])
                    .finalState hvne
                  have hmid_i :
                      (augment A).wordMat ([.marker] ++ u ++ [.marker]) .initState .initState =
                        0 :=
                    augment_wordMat_initState_eq_zero A _ _ (by simp)
                  have hmid_t : ∀ q,
                      (augment A).wordMat ([.marker] ++ u ++ [.marker])
                        .initState (.trueState q) = 0 := by
                    intro q
                    have hi0 :
                        (augment A).wordMat ([.marker] ++ u) .initState .initState = 0 :=
                      augment_wordMat_initState_eq_zero A _ _ (by simp)
                    have hm_t : ∀ p,
                        (augment A).wordMat [.marker] (.trueState p) (.trueState q) = 0 :=
                      fun p => by rw [KAutomaton.wordMat_singleton]; rfl
                    have hm_f :
                        (augment A).wordMat [.marker] .finalState (.trueState q) = 0 := by
                      rw [KAutomaton.wordMat_singleton]; rfl
                    rw [KAutomaton.wordMat_append]
                    unfold matMul
                    rw [sum_augState]
                    simp only [hi0, hm_t, hm_f, zero_mul, mul_zero,
                      Finset.sum_const_zero, add_zero]
                  rw [hsplit, KAutomaton.wordMat_append]
                  unfold matMul
                  rw [sum_augState]
                  simp only [hfrom_f, hmid_i, hmid_t, zero_mul, mul_zero,
                    Finset.sum_const_zero, add_zero]

/-! ## Section 3: Conjugacy, Amalgamation Matrices, Selection Matrices, and Morphisms -/

/-- `A` is conjugate to `B` by transfer matrix `X : Q → R → K` (Definition 3.1, Eq. (3)):
`I · X = J`, `E · X = X · F` for every letter, and `T = X · U`. -/
def IsConjugate {K α Q R : Type} [Fintype Q] [Fintype R] [Semiring K]
    (A : KAutomaton K α Q) (B : KAutomaton K α R) (X : Q → R → K) : Prop :=
  rowVecMul A.init X = B.init ∧
  (∀ a : α, matMul (A.letterMat a) X = matMul X (B.letterMat a)) ∧
  A.final = matColMul X B.final

/-- Reflexivity of conjugacy via the identity matrix `idMat`. -/
theorem conjugate_refl {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (A : KAutomaton K α Q) : IsConjugate A A idMat := by
  refine ⟨?_, ?_, ?_⟩
  · funext r
    simp only [rowVecMul, idMat, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hb; simp [hb]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  · intro a; simp
  · simp

/-- Transitivity of conjugacy along matrix product `X · Y`. -/
theorem conjugate_trans {K α Q R S : Type} [Fintype Q] [Fintype R] [Fintype S] [Semiring K]
    {A : KAutomaton K α Q} {B : KAutomaton K α R} {C : KAutomaton K α S}
    {X : Q → R → K} {Y : R → S → K}
    (h1 : IsConjugate A B X) (h2 : IsConjugate B C Y) :
    IsConjugate A C (matMul X Y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← rowVecMul_matMul, h1.1, h2.1]
  · intro a
    rw [← matMul_assoc, h1.2.1 a, matMul_assoc, h2.2.1 a, ← matMul_assoc]
  · rw [h1.2.2, h2.2.2, matMul_matColMul]

/-- Conjugacy lifts from single letters to arbitrary words `E^w · X = X · F^w`. -/
theorem conjugate_wordMat {K α Q R : Type} [Fintype Q] [Fintype R]
    [DecidableEq Q] [DecidableEq R] [Semiring K]
    {A : KAutomaton K α Q} {B : KAutomaton K α R} {X : Q → R → K}
    (h : IsConjugate A B X) (w : List α) :
    matMul (A.wordMat w) X = matMul X (B.wordMat w) := by
  induction w with
  | nil => simp
  | cons a w ih =>
      simp only [KAutomaton.wordMat_cons]
      rw [matMul_assoc, ih, ← matMul_assoc, h.2.1 a, matMul_assoc]

/-- **Proposition 3.2:** If `A` is conjugate to `B` by `X`, then `A` and `B` have identical
behavior series (`|A| = |B|`). -/
theorem prop3_2_conjugate_behavior_eq {K α Q R : Type} [Fintype Q] [Fintype R]
    [DecidableEq Q] [DecidableEq R] [Semiring K]
    {A : KAutomaton K α Q} {B : KAutomaton K α R} {X : Q → R → K}
    (h : IsConjugate A B X) : A.behavior = B.behavior := by
  funext w
  unfold KAutomaton.behavior
  calc
    dotProd A.init (matColMul (A.wordMat w) A.final)
      = dotProd A.init (matColMul (A.wordMat w) (matColMul X B.final)) := by rw [h.2.2]
    _ = dotProd A.init (matColMul (matMul (A.wordMat w) X) B.final) := by
        rw [matMul_matColMul]
    _ = dotProd A.init (matColMul (matMul X (B.wordMat w)) B.final) := by
        rw [conjugate_wordMat h w]
    _ = dotProd A.init (matColMul X (matColMul (B.wordMat w) B.final)) := by
        rw [matMul_matColMul]
    _ = dotProd (rowVecMul A.init X) (matColMul (B.wordMat w) B.final) :=
        (dotProd_rowVecMul A.init X (matColMul (B.wordMat w) B.final)).symm
    _ = dotProd B.init (matColMul (B.wordMat w) B.final) := by rw [h.1]

/-- Amalgamation matrix `X_φ : Q → R → K` of a map `φ : Q → R`, having entry `1` at
`(q, φ q)` and `0` elsewhere. -/
def amalgamationMat {Q R K : Type} [DecidableEq R] [Semiring K] (φ : Q → R) : Q → R → K :=
  fun q r => if φ q = r then 1 else 0

/-- Selection matrix `Y_σ : R → Q → K` associated with a right-inverse section `σ : R → Q`,
having entry `1` at `(r, σ r)` and `0` elsewhere. -/
def selectionMat {Q R K : Type} [DecidableEq Q] [Semiring K] (σ : R → Q) : R → Q → K :=
  fun r q => if σ r = q then 1 else 0

/-- Left cancellation identity `Y_σ · X_φ = I_R` whenever `σ` is a section of `φ`. -/
theorem selectionMat_mul_amalgamationMat {Q R K : Type} [Fintype Q] [DecidableEq Q] [DecidableEq R]
    [Semiring K] (φ : Q → R) (σ : R → Q) (hsec : ∀ r, φ (σ r) = r) :
    matMul (selectionMat (K := K) σ) (amalgamationMat φ) = idMat := by
  funext r₁ r₂
  simp only [matMul, selectionMat, amalgamationMat, idMat, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ r₁)]
  · simp [hsec r₁]
  · intro q _ hq; simp [hq.symm]
  · intro hmem; exact (hmem (Finset.mem_univ (σ r₁))).elim

/-- Composition law for amalgamation matrices: `X_φ · X_ψ = X_{ψ ∘ φ}`. -/
theorem amalgamationMat_comp {Q R S K : Type} [Fintype R] [DecidableEq R] [DecidableEq S]
    [Semiring K] (φ : Q → R) (ψ : R → S) :
    matMul (amalgamationMat (K := K) φ) (amalgamationMat ψ) = amalgamationMat (ψ ∘ φ) := by
  funext q s
  simp only [matMul, amalgamationMat, ite_mul, one_mul, zero_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (φ q)]
  · simp
  · intro r _ hr; simp [hr.symm]
  · intro hmem; exact (hmem (Finset.mem_univ (φ q))).elim

/-- Row-vector multiplication by `X_φ` sums entries over each fiber `φ⁻¹(r)`. -/
theorem rowVecMul_amalgamationMat {Q R K : Type} [Fintype Q] [DecidableEq R] [Semiring K]
    (v : Q → K) (φ : Q → R) (r : R) :
    rowVecMul v (amalgamationMat φ) r = ∑ q ∈ Finset.univ.filter (fun q => φ q = r), v q := by
  simp only [rowVecMul, amalgamationMat, mul_ite, mul_one, mul_zero, Finset.sum_filter]

/-- Left multiplication of `u` by `X_φ` replicates `u` along `φ`: `(X_φ · u)_q = u (φ q)`. -/
@[simp] theorem matColMul_amalgamationMat {Q R K : Type} [Fintype R] [DecidableEq R] [Semiring K]
    (φ : Q → R) (u : R → K) :
    matColMul (amalgamationMat φ) u = fun q => u (φ q) := by
  funext q
  simp only [matColMul, amalgamationMat, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (φ q)]
  · simp
  · intro r _ hr; simp [hr.symm]
  · intro hmem; exact (hmem (Finset.mem_univ (φ q))).elim

/-- Right multiplication of `M` by `X_φ` sums columns in each fiber `φ⁻¹(r)`. -/
theorem matMul_amalgamationMat_right {Q R K : Type} [Fintype Q] [DecidableEq R] [Semiring K]
    (M : Q → Q → K) (φ : Q → R) (p : Q) (r : R) :
    matMul M (amalgamationMat φ) p r = ∑ q ∈ Finset.univ.filter (fun q => φ q = r), M p q := by
  simp only [matMul, amalgamationMat, mul_ite, mul_one, mul_zero, Finset.sum_filter]

/-- Left multiplication of `N` by `X_φ` replicates row `φ p`: `(X_φ · N)_{p, s} = N_{φ p, s}`. -/
@[simp] theorem amalgamationMat_matMul_left {Q R S K : Type} [Fintype R] [DecidableEq R]
    [Semiring K] (φ : Q → R) (N : R → S → K) (p : Q) (s : S) :
    matMul (amalgamationMat φ) N p s = N (φ p) s := by
  simp only [matMul, amalgamationMat, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (φ p)]
  · simp
  · intro r _ hr; simp [hr.symm]
  · intro hmem; exact (hmem (Finset.mem_univ (φ p))).elim

/-- Selection matrix times column vector extracts values at section representatives `σ r`. -/
@[simp] theorem matColMul_selectionMat {Q R K : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (σ : R → Q) (u : Q → K) :
    matColMul (selectionMat (K := K) σ) u = fun r => u (σ r) := by
  funext r
  simp only [matColMul, selectionMat, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ r)]
  · simp
  · intro q _ hq; simp [hq.symm]
  · intro hmem; exact (hmem (Finset.mem_univ (σ r))).elim

/-- Selection matrix multiplication on the left picks row `σ r`. -/
@[simp] theorem selectionMat_matMul_left {Q R S K : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (σ : R → Q) (M : Q → S → K) (r : R) (s : S) :
    matMul (selectionMat (K := K) σ) M r s = M (σ r) s := by
  simp only [matMul, selectionMat, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (σ r)]
  · simp
  · intro q _ hq; simp [hq.symm]
  · intro hmem; exact (hmem (Finset.mem_univ (σ r))).elim

/-- A morphism `φ : A → B` of `K`-automata (Definition 3.3, Eq. (4)): a surjective map
`φ : Q → R` whose amalgamation matrix `X_φ` witnesses conjugacy `A ⇒_{X_φ} B`. -/
def IsMorphism {K α Q R : Type} [Fintype Q] [Fintype R] [DecidableEq R] [Semiring K]
    (A : KAutomaton K α Q) (B : KAutomaton K α R) (φ : Q → R) : Prop :=
  Function.Surjective φ ∧ IsConjugate A B (amalgamationMat φ)

/-- Identity map is an automaton morphism `A → A`. -/
theorem morphism_id {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (A : KAutomaton K α Q) : IsMorphism A A id := by
  refine ⟨Function.surjective_id, ?_⟩
  have h : amalgamationMat (K := K) (id : Q → Q) = idMat := by
    funext p q; simp [amalgamationMat, idMat]
  rw [h]
  exact conjugate_refl A

/-- Composition of two morphisms `φ : A → B` and `ψ : B → C` is a morphism `ψ ∘ φ : A → C`. -/
theorem morphism_comp {K α Q R S : Type} [Fintype Q] [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S] [Semiring K]
    {A : KAutomaton K α Q} {B : KAutomaton K α R} {C : KAutomaton K α S}
    {φ : Q → R} {ψ : R → S}
    (h1 : IsMorphism A B φ) (h2 : IsMorphism B C ψ) :
    IsMorphism A C (ψ ∘ φ) := by
  refine ⟨h2.1.comp h1.1, ?_⟩
  rw [← amalgamationMat_comp φ ψ]
  exact conjugate_trans h1.2 h2.2

/-- Every quotient `B` of `A` preserves the behavior series `|A| = |B|` (Prop 3.2 + Def 3.3). -/
theorem morphism_behavior_eq {K α Q R : Type} [Fintype Q] [Fintype R]
    [DecidableEq Q] [DecidableEq R] [Semiring K]
    {A : KAutomaton K α Q} {B : KAutomaton K α R} {φ : Q → R}
    (h : IsMorphism A B φ) : A.behavior = B.behavior :=
  prop3_2_conjugate_behavior_eq h.2

/-! ## Section 4: Finite Equivalences, Congruences (Prop 3.5), and Futures (Prop 3.8) -/

/-- A decidable equivalence relation on a finite state type `Q`, representing a partition
into non-empty disjoint classes. -/
structure FinEquiv (Q : Type) where
  -- Underlying equivalence relation.
  rel : Q → Q → Prop
  -- Equivalence axioms.
  iseqv : Equivalence rel
  -- Decidability of `rel`.
  dec : DecidableRel rel

attribute [instance] FinEquiv.dec

namespace FinEquiv

variable {Q : Type}

/-- Coercion to the standard Lean `Setoid Q`. -/
def toSetoid (P : FinEquiv Q) : Setoid Q where
  r := P.rel
  iseqv := P.iseqv

/-- Quotient state type `Q / P`. -/
abbrev Quot (P : FinEquiv Q) : Type := Quotient P.toSetoid

instance (P : FinEquiv Q) : DecidableEq P.Quot := by
  intro a b
  refine Quotient.recOnSubsingleton₂ a b fun x y =>
    if h : P.rel x y then isTrue (Quotient.sound h)
    else isFalse fun hq => h (Quotient.exact hq)

instance [Fintype Q] (P : FinEquiv Q) : Fintype P.Quot :=
  Fintype.ofSurjective (Quotient.mk P.toSetoid) Quotient.exists_rep

/-- Extensionality for `FinEquiv`: two equivalences are equal iff their relations agree. -/
@[ext] theorem ext {P R : FinEquiv Q} (h : ∀ p q, P.rel p q ↔ R.rel p q) : P = R := by
  cases P with
  | mk r1 e1 d1 =>
    cases R with
    | mk r2 e2 d2 =>
      have hr : r1 = r2 := by funext p q; exact propext (h p q)
      subst hr
      have hd : d1 = d2 := Subsingleton.elim _ _
      subst hd
      rfl

/-- Equivalence class of `q : Q` under `P` as a `Finset Q`. -/
def classOf [Fintype Q] (P : FinEquiv Q) (q : Q) : Finset Q :=
  Finset.univ.filter (fun r => P.rel q r)

/-- Set of all classes (partition blocks) of `P`. -/
def classes [Fintype Q] [DecidableEq Q] (P : FinEquiv Q) : Finset (Finset Q) :=
  Finset.univ.image P.classOf

/-- Membership in `P.classOf q` is `P.rel q r`. -/
@[simp] theorem mem_classOf [Fintype Q] (P : FinEquiv Q) (q r : Q) :
    r ∈ P.classOf q ↔ P.rel q r := by
  simp [classOf]

/-- Every state belongs to its own equivalence class. -/
theorem mem_classOf_self [Fintype Q] (P : FinEquiv Q) (q : Q) :
    q ∈ P.classOf q :=
  (P.mem_classOf q q).mpr (P.iseqv.refl q)

/-- `P.classOf p = P.classOf q` iff `P.rel p q`. -/
theorem classOf_eq_iff [Fintype Q] (P : FinEquiv Q) (p q : Q) :
    P.classOf p = P.classOf q ↔ P.rel p q := by
  constructor
  · intro h
    have hp : p ∈ P.classOf p := P.mem_classOf_self p
    rw [h] at hp
    exact P.iseqv.symm ((P.mem_classOf q p).mp hp)
  · intro h
    ext r
    simp only [mem_classOf]
    exact ⟨fun hr => P.iseqv.trans (P.iseqv.symm h) hr, fun hr => P.iseqv.trans h hr⟩

/-- Two states lie in the same class `C ∈ P.classes` iff `P.rel p q`. -/
theorem mem_same_class_iff [Fintype Q] [DecidableEq Q] (P : FinEquiv Q) {p q : Q} {C : Finset Q}
    (hC : C ∈ P.classes) (hp : p ∈ C) : q ∈ C ↔ P.rel p q := by
  rw [classes, Finset.mem_image] at hC
  obtain ⟨r, _, rfl⟩ := hC
  rw [mem_classOf] at hp
  rw [mem_classOf]
  exact ⟨fun hq => P.iseqv.trans (P.iseqv.symm hp) hq, fun hq => P.iseqv.trans hp hq⟩

/-- Every class in `P.classes` is nonempty. -/
theorem classes_nonempty [Fintype Q] [DecidableEq Q] (P : FinEquiv Q) {C : Finset Q}
    (hC : C ∈ P.classes) : C.Nonempty := by
  rw [classes, Finset.mem_image] at hC
  obtain ⟨q, _, rfl⟩ := hC
  exact ⟨q, P.mem_classOf_self q⟩

/-- Distinct classes of `P.classes` are pairwise disjoint. -/
theorem classes_pairwiseDisjoint [Fintype Q] [DecidableEq Q] (P : FinEquiv Q) :
    (↑P.classes : Set (Finset Q)).PairwiseDisjoint id := by
  intro C₁ h₁ C₂ h₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro q hq₁ hq₂
  apply hne
  rw [Finset.mem_coe, classes, Finset.mem_image] at h₁ h₂
  obtain ⟨p₁, _, rfl⟩ := h₁
  obtain ⟨p₂, _, rfl⟩ := h₂
  dsimp only [id] at hq₁ hq₂
  rw [mem_classOf] at hq₁ hq₂
  exact (P.classOf_eq_iff p₁ p₂).mpr (P.iseqv.trans hq₁ (P.iseqv.symm hq₂))

/-- The disjoint union of all classes in `P.classes` covers `Finset.univ`. -/
theorem biUnion_classes [Fintype Q] [DecidableEq Q] (P : FinEquiv Q) :
    P.classes.biUnion id = Finset.univ := by
  ext q
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨P.classOf q, Finset.mem_image_of_mem P.classOf (Finset.mem_univ q), P.mem_classOf_self q⟩

/-- Summing a function over `P.classes` equals summing over `Q`. -/
theorem sum_classes_eq_sum_univ [Fintype Q] [DecidableEq Q] {M : Type} [AddCommMonoid M]
    (P : FinEquiv Q) (f : Q → M) :
    ∑ C ∈ P.classes, ∑ q ∈ C, f q = ∑ q : Q, f q := by
  have h1 := Finset.sum_biUnion (f := f) P.classes_pairwiseDisjoint
  simpa only [biUnion_classes, id_eq] using h1.symm

/-- Every class `C` of `P` equals the Quotient fiber `{q | ⟦q⟧ = c}` for its Quotient image. -/
theorem classOf_eq_fiber [Fintype Q] (P : FinEquiv Q) (q : Q) :
    P.classOf q = Finset.univ.filter (fun r => (⟦r⟧ : P.Quot) = ⟦q⟧) := by
  ext r
  simp only [mem_classOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => Quotient.sound (P.iseqv.symm h), fun h => P.iseqv.symm (Quotient.exact h)⟩

/-- Identity equivalence (singleton classes, finest equivalence). -/
def idEquiv (Q : Type) [DecidableEq Q] : FinEquiv Q where
  rel p q := p = q
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  dec p q := inferInstanceAs (Decidable (p = q))

/-- Universal equivalence (single class `Q`, coarsest equivalence). -/
def univEquiv (Q : Type) : FinEquiv Q where
  rel _ _ := True
  iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  dec _ _ := isTrue trivial

/-- Kernel equivalence of a map `φ : Q → R`. -/
def kernelEquiv {R : Type} [DecidableEq R] (φ : Q → R) : FinEquiv Q where
  rel p q := φ p = φ q
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  dec p q := inferInstanceAs (Decidable (φ p = φ q))

/-- `P` is finer than or equal to `R` (`∀ p q, P.rel p q → R.rel p q`). -/
def IsFinerThan (P R : FinEquiv Q) : Prop :=
  ∀ p q : Q, P.rel p q → R.rel p q

/-- `R` is coarser than or equal to `P` (Definition in Section 3.2: every class of `P` is
included in a class of `R`). -/
abbrev IsCoarserThan (R P : FinEquiv Q) : Prop :=
  IsFinerThan P R

/-- `IsCoarserThan` is equivalent to class inclusion (`∀ C ∈ P.classes, ∃ D ∈ R.classes, C ⊆ D`). -/
theorem isCoarserThan_iff_subset [Fintype Q] [DecidableEq Q] (R P : FinEquiv Q) :
    IsCoarserThan R P ↔ ∀ C ∈ P.classes, ∃ D ∈ R.classes, C ⊆ D := by
  constructor
  · intro h C hC
    rw [classes, Finset.mem_image] at hC
    obtain ⟨p, _, rfl⟩ := hC
    refine ⟨R.classOf p, Finset.mem_image_of_mem R.classOf (Finset.mem_univ p), fun q hq => ?_⟩
    exact (R.mem_classOf p q).mpr (h p q ((P.mem_classOf p q).mp hq))
  · intro h p q hpq
    obtain ⟨D, hD, hsub⟩ :=
      h (P.classOf p) (Finset.mem_image_of_mem P.classOf (Finset.mem_univ p))
    have hpD : p ∈ D := hsub (P.mem_classOf_self p)
    have hqD : q ∈ D := hsub ((P.mem_classOf p q).mpr hpq)
    exact (R.mem_same_class_iff hD hpD).mp hqD

/-- Two equivalences that are mutually coarser are equal. -/
theorem eq_of_isCoarserThan_antisymm {P R : FinEquiv Q}
    (h1 : IsCoarserThan P R) (h2 : IsCoarserThan R P) : P = R :=
  FinEquiv.ext fun p q => ⟨fun hp => h2 p q hp, fun hr => h1 p q hr⟩

private noncomputable def chooseRep {Q : Type} [Fintype Q] [DecidableEq Q]
    (P : FinEquiv Q) (C : P.classes) : Q :=
  (P.classes_nonempty C.2).choose

private theorem chooseRep_mem {Q : Type} [Fintype Q] [DecidableEq Q]
    (P : FinEquiv Q) (C : P.classes) : chooseRep P C ∈ C.1 :=
  (P.classes_nonempty C.2).choose_spec

/-- Any refinement (`IsFinerThan P' P`) has at least as many classes as `P`, and equality holds
only when `P' = P`. -/
theorem classes_card_le_of_isFinerThan [Fintype Q] [DecidableEq Q] {P' P : FinEquiv Q}
    (h : IsFinerThan P' P) : P.classes.card ≤ P'.classes.card := by
  let f : P'.classes → P.classes := fun C =>
    ⟨P.classOf (chooseRep P' C), Finset.mem_image_of_mem P.classOf (Finset.mem_univ _)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨D, hD⟩
    rw [classes, Finset.mem_image] at hD
    obtain ⟨p, _, rfl⟩ := hD
    let C : P'.classes := ⟨P'.classOf p, Finset.mem_image_of_mem P'.classOf (Finset.mem_univ p)⟩
    refine ⟨C, ?_⟩
    have hrel_p : P.rel p (chooseRep P' C) := h _ _ ((P'.mem_classOf p _).mp (chooseRep_mem P' C))
    apply Subtype.ext
    dsimp only [f]
    exact (P.classOf_eq_iff _ _).mpr (P.iseqv.symm hrel_p)
  simpa using Fintype.card_le_of_surjective f hsurj

/-- Strict refinement strictly increases the number of partition classes. -/
theorem classes_card_lt_of_strict_finer [Fintype Q] [DecidableEq Q] {P' P : FinEquiv Q}
    (h : IsFinerThan P' P) (hne : P' ≠ P) : P.classes.card < P'.classes.card := by
  have hle := classes_card_le_of_isFinerThan h
  refine Nat.lt_of_le_of_ne hle fun heq => hne ?_
  apply FinEquiv.ext
  intro p q
  refine ⟨fun hpq => h p q hpq, fun hpq => ?_⟩
  let f : P'.classes → P.classes := fun C =>
    ⟨P.classOf (chooseRep P' C), Finset.mem_image_of_mem P.classOf (Finset.mem_univ _)⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨D, hD⟩
    rw [classes, Finset.mem_image] at hD
    obtain ⟨x, _, rfl⟩ := hD
    let C : P'.classes := ⟨P'.classOf x, Finset.mem_image_of_mem P'.classOf (Finset.mem_univ x)⟩
    refine ⟨C, ?_⟩
    have hrel_x : P.rel x (chooseRep P' C) := h _ _ ((P'.mem_classOf x _).mp (chooseRep_mem P' C))
    apply Subtype.ext
    dsimp only [f]
    exact (P.classOf_eq_iff _ _).mpr (P.iseqv.symm hrel_x)
  have hcard_eq : Fintype.card P'.classes = Fintype.card P.classes := by
    simpa using heq.symm
  have hinj : Function.Injective f := ((Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨hsurj, hcard_eq⟩).1
  let Cp : P'.classes := ⟨P'.classOf p, Finset.mem_image_of_mem P'.classOf (Finset.mem_univ p)⟩
  let Cq : P'.classes := ⟨P'.classOf q, Finset.mem_image_of_mem P'.classOf (Finset.mem_univ q)⟩
  have hfeq : f Cp = f Cq := by
    have h1 := h _ _ ((P'.mem_classOf p _).mp (chooseRep_mem P' Cp))
    have h2 := h _ _ ((P'.mem_classOf q _).mp (chooseRep_mem P' Cq))
    apply Subtype.ext
    dsimp only [f]
    exact (P.classOf_eq_iff _ _).mpr (P.iseqv.trans (P.iseqv.symm h1) (P.iseqv.trans hpq h2))
  have hcls : P'.classOf p = P'.classOf q := congrArg Subtype.val (hinj hfeq)
  exact (P'.classOf_eq_iff p q).mp hcls

/-- Upper bound on the number of classes: `P.classes.card ≤ Fintype.card Q`. -/
theorem classes_card_le_card [Fintype Q] [DecidableEq Q] (P : FinEquiv Q) :
    P.classes.card ≤ Fintype.card Q := by
  simpa [classes] using Finset.card_image_le (f := P.classOf) (s := Finset.univ)

/-- The identity equivalence has exactly `Fintype.card Q` classes. -/
theorem idEquiv_classes_card [Fintype Q] [DecidableEq Q] :
    (idEquiv Q).classes.card = Fintype.card Q := by
  rw [classes, Finset.card_image_of_injective]
  · simp
  · intro p q h
    have hp : p ∈ (idEquiv Q).classOf p := (idEquiv Q).mem_classOf_self p
    rw [h] at hp
    exact ((idEquiv Q).mem_classOf q p).mp hp |>.symm

end FinEquiv

/-- **Definition 3.4:** `P` is a kernel congruence on `A` iff `P` is the kernel equivalence of
some morphism `φ : A → B`. -/
def IsKernelCongruence {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (A : KAutomaton K α Q) (P : FinEquiv Q) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (B : KAutomaton K α R) (φ : Q → R),
    IsMorphism A B φ ∧ ∀ p q : Q, P.rel p q ↔ φ p = φ q

/-- **Proposition 3.5 Congruence Equations (Eqs. (6)–(7)):** `P`-equivalent states have equal
class-sum outgoing transition weights to every class `C ∈ P.classes` and equal final weights. -/
def IsCongruenceEqs {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (A : KAutomaton K α Q) (P : FinEquiv Q) : Prop :=
  (∀ p q : Q, P.rel p q → ∀ (a : α) (C : Finset Q), C ∈ P.classes →
    ∑ r ∈ C, A.trans p a r = ∑ r ∈ C, A.trans q a r) ∧
  (∀ p q : Q, P.rel p q → A.final p = A.final q)

/-- Explicit quotient automaton `⟨I · X_P, Y_σ · E · X_P, Y_σ · T⟩` constructed from a
congruence `P` and a right-inverse section `σ : P.Quot → Q`. -/
def quotientAutomatonOfSection {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (A : KAutomaton K α Q) (P : FinEquiv Q) (σ : P.Quot → Q) :
    KAutomaton K α P.Quot where
  init := rowVecMul A.init (amalgamationMat (Quotient.mk P.toSetoid))
  trans r a s :=
    matMul (selectionMat σ)
      (matMul (A.letterMat a) (amalgamationMat (Quotient.mk P.toSetoid))) r s
  final := matColMul (selectionMat σ) A.final

/-- Noncomputable canonical quotient automaton using `Quotient.out` as section. -/
noncomputable def quotientAutomaton {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (A : KAutomaton K α Q) (P : FinEquiv Q) : KAutomaton K α P.Quot :=
  quotientAutomatonOfSection A P Quotient.out

/-- Whenever `IsCongruenceEqs A P` holds and `σ` is a section of `Quotient.mk`, `Quotient.mk`
is a morphism from `A` onto `quotientAutomatonOfSection A P σ`. -/
theorem quotientAutomatonOfSection_morphism {K α Q : Type} [Fintype Q] [DecidableEq Q]
    [Semiring K] (A : KAutomaton K α Q) (P : FinEquiv Q) (hP : IsCongruenceEqs A P)
    (σ : P.Quot → Q) (hsec : ∀ c : P.Quot, (⟦σ c⟧ : P.Quot) = c) :
    IsMorphism A (quotientAutomatonOfSection A P σ) (Quotient.mk P.toSetoid) := by
  refine ⟨Quotient.exists_rep, rfl, ?_, ?_⟩
  · intro a
    funext p c
    rw [amalgamationMat_matMul_left]
    change matMul (A.letterMat a) (amalgamationMat (Quotient.mk P.toSetoid)) p c =
      (matMul (selectionMat σ)
        (matMul (A.letterMat a) (amalgamationMat (Quotient.mk P.toSetoid)))) ⟦p⟧ c
    rw [selectionMat_matMul_left]
    rw [matMul_amalgamationMat_right, matMul_amalgamationMat_right]
    have hrel : P.rel p (σ ⟦p⟧) := Quotient.exact (hsec ⟦p⟧).symm
    obtain ⟨q0, hq0⟩ := Quotient.exists_rep c
    subst hq0
    have hfib : Finset.univ.filter (fun r => (⟦r⟧ : P.Quot) = ⟦q0⟧) = P.classOf q0 :=
      (P.classOf_eq_fiber q0).symm
    rw [hfib]
    exact hP.1 p (σ ⟦p⟧) hrel a (P.classOf q0)
      (Finset.mem_image_of_mem P.classOf (Finset.mem_univ q0))
  · funext p
    rw [matColMul_amalgamationMat]
    dsimp only [quotientAutomatonOfSection]
    rw [matColMul_selectionMat]
    exact hP.2 p (σ ⟦p⟧) (Quotient.exact (hsec ⟦p⟧).symm)

/-- **Proposition 3.5:** An equivalence `P` on `Q` is a kernel congruence iff it satisfies
the outgoing class-sum and final-weight congruence equations (`IsCongruenceEqs A P`). -/
theorem prop3_5_congruence_iff {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (A : KAutomaton K α Q) (P : FinEquiv Q) :
    IsKernelCongruence A P ↔ IsCongruenceEqs A P := by
  constructor
  · rintro ⟨R, hFR, hDR, B, φ, hmor, hker⟩
    refine ⟨?_, ?_⟩
    · intro p q hpq a C hC
      rw [FinEquiv.classes, Finset.mem_image] at hC
      obtain ⟨r₀, _, rfl⟩ := hC
      have hC_eq : P.classOf r₀ = Finset.univ.filter (fun r => φ r = φ r₀) := by
        ext r
        simp only [FinEquiv.mem_classOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hker r₀ r).trans eq_comm
      rw [hC_eq]
      have hp' := congrFun (congrFun (hmor.2.2.1 a) p) (φ r₀)
      have hq' := congrFun (congrFun (hmor.2.2.1 a) q) (φ r₀)
      rw [matMul_amalgamationMat_right, amalgamationMat_matMul_left] at hp' hq'
      have hφpq : φ p = φ q := (hker p q).mp hpq
      change (∑ r ∈ Finset.univ.filter (fun r => φ r = φ r₀), A.letterMat a p r) =
        ∑ r ∈ Finset.univ.filter (fun r => φ r = φ r₀), A.letterMat a q r
      rw [hp', hq', hφpq]
    · intro p q hpq
      have hp' := congrFun hmor.2.2.2 p
      have hq' := congrFun hmor.2.2.2 q
      rw [matColMul_amalgamationMat] at hp' hq'
      exact hp'.trans ((congrArg B.final ((hker p q).mp hpq)).trans hq'.symm)
  · intro hP
    refine ⟨P.Quot, inferInstance, inferInstance, quotientAutomaton A P, Quotient.mk P.toSetoid,
      quotientAutomatonOfSection_morphism A P hP Quotient.out Quotient.out_eq, ?_⟩
    intro p q
    exact ⟨Quotient.sound (s := P.toSetoid), Quotient.exact⟩

/-- **Proposition 3.8 (Future Invariance):** Congruent states have identical future series
(`p ~_P q → Fut_A(p) = Fut_A(q)`). -/
theorem prop3_8_congruence_fut_eq {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    {A : KAutomaton K α Q} {P : FinEquiv Q} (hP : IsCongruenceEqs A P)
    {p q : Q} (hpq : P.rel p q) : A.fut p = A.fut q := by
  have hmor := quotientAutomatonOfSection_morphism A P hP Quotient.out Quotient.out_eq
  let B := quotientAutomaton A P
  have hfinal_eq : A.final = matColMul (amalgamationMat (Quotient.mk P.toSetoid)) B.final :=
    hmor.2.2.2
  have hcw : ∀ w : List α,
      matMul (A.wordMat w) (amalgamationMat (Quotient.mk P.toSetoid)) =
        matMul (amalgamationMat (Quotient.mk P.toSetoid)) (B.wordMat w) :=
    fun w => conjugate_wordMat hmor.2 w
  funext w
  unfold KAutomaton.fut
  calc
    matColMul (A.wordMat w) A.final p
      = matColMul (A.wordMat w)
          (matColMul (amalgamationMat (Quotient.mk P.toSetoid)) B.final) p := by
          rw [← hfinal_eq]
    _ = matColMul (matMul (A.wordMat w) (amalgamationMat (Quotient.mk P.toSetoid))) B.final p := by
          rw [matMul_matColMul]
    _ = matColMul (matMul (amalgamationMat (Quotient.mk P.toSetoid)) (B.wordMat w)) B.final p := by
          rw [hcw w]
    _ = matColMul (amalgamationMat (Quotient.mk P.toSetoid))
          (matColMul (B.wordMat w) B.final) p := by
          rw [matMul_matColMul]
    _ = matColMul (B.wordMat w) B.final (⟦p⟧ : P.Quot) := by
          rw [matColMul_amalgamationMat]
    _ = matColMul (B.wordMat w) B.final (⟦q⟧ : P.Quot) := by
          rw [Quotient.sound (s := P.toSetoid) hpq]
    _ = matColMul (amalgamationMat (Quotient.mk P.toSetoid))
          (matColMul (B.wordMat w) B.final) q := by
          rw [matColMul_amalgamationMat]
    _ = matColMul (matMul (amalgamationMat (Quotient.mk P.toSetoid)) (B.wordMat w)) B.final q := by
          rw [← matMul_matColMul]
    _ = matColMul (matMul (A.wordMat w) (amalgamationMat (Quotient.mk P.toSetoid))) B.final q := by
          rw [← hcw w]
    _ = matColMul (A.wordMat w)
          (matColMul (amalgamationMat (Quotient.mk P.toSetoid)) B.final) q := by
          rw [← matMul_matColMul]
    _ = matColMul (A.wordMat w) A.final q := by
          rw [← hfinal_eq]

/-! ## Section 5: Boolean Automata (Rem 3.10) and Augmented Reductions (Rem 3.11) -/

/-- **Remark 3.10 (Morphisms of Boolean Automata):** Over `BoolWeight`, `φ : Q → R` is a
morphism `A → B` iff it satisfies the four classical locally-surjective Out-morphism conditions
`(i)`–`(iv)`. -/
theorem remark3_10_boolean_morphism_iff {α Q R : Type} [Fintype Q] [Fintype R] [DecidableEq R]
    (A : KAutomaton BoolWeight α Q) (B : KAutomaton BoolWeight α R) (φ : Q → R) :
    IsMorphism A B φ ↔
      Function.Surjective φ ∧
      (∀ r : R, (∃ q : Q, φ q = r ∧ A.init q = 1) ↔ B.init r = 1) ∧
      (∀ q : Q, A.final q = B.final (φ q)) ∧
      (∀ (a : α) (p q : Q), A.trans p a q = 1 → B.trans (φ p) a (φ q) = 1) ∧
      (∀ (a : α) (p : Q) (s : R), B.trans (φ p) a s = 1 →
        ∃ q : Q, φ q = s ∧ A.trans p a q = 1) := by
  constructor
  · rintro ⟨hsurj, hinit, htrans, hfinal⟩
    refine ⟨hsurj, ?_, ?_, ?_, ?_⟩
    · intro r
      have hr := congrFun hinit r
      rw [rowVecMul_amalgamationMat] at hr
      rw [← hr, sum_boolWeight_eq_one_iff]
      simp
    · intro q
      have hq := congrFun hfinal q
      rw [matColMul_amalgamationMat] at hq
      exact hq
    · intro a p q hpq
      have hrow := congrFun (congrFun (htrans a) p) (φ q)
      rw [matMul_amalgamationMat_right, amalgamationMat_matMul_left] at hrow
      have hs : (∑ r ∈ Finset.univ.filter (fun r => φ r = φ q), A.trans p a r) = 1 :=
        (sum_boolWeight_eq_one_iff _ _).mpr ⟨q, by simp, hpq⟩
      exact hs ▸ hrow.symm
    · intro a p s hbs
      have hrow := congrFun (congrFun (htrans a) p) s
      rw [matMul_amalgamationMat_right, amalgamationMat_matMul_left] at hrow
      have hs : (∑ q ∈ Finset.univ.filter (fun q => φ q = s), A.trans p a q) = 1 :=
        hrow.trans hbs
      obtain ⟨q, hqf, hqa⟩ := (sum_boolWeight_eq_one_iff _ _).mp hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqf
      exact ⟨q, hqf, hqa⟩
  · rintro ⟨hsurj, hi, hii, hiii, hiv⟩
    refine ⟨hsurj, ?_, ?_, ?_⟩
    · funext r
      rw [rowVecMul_amalgamationMat]
      cases hbr : (B.init r).val
      · have hbz : B.init r ≠ 1 := by intro h; simp [h] at hbr
        have h0 : ∀ q ∈ Finset.univ.filter (fun q => φ q = r), A.init q = 0 := by
          intro q hqf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqf
          cases haq : (A.init q).val with
          | false => exact BoolWeight.ext haq
          | true =>
              exfalso
              exact hbz ((hi r).mp ⟨q, hqf, BoolWeight.ext haq⟩)
        exact ((sum_boolWeight_eq_zero_iff _ _).mpr h0).trans (BoolWeight.ext hbr).symm
      · exact ((sum_boolWeight_eq_one_iff _ _).mpr (by
          obtain ⟨q, hq1, hq2⟩ := (hi r).mpr (BoolWeight.ext hbr)
          exact ⟨q, by simp [hq1], hq2⟩)).trans (BoolWeight.ext hbr).symm
    · intro a
      funext p s
      rw [matMul_amalgamationMat_right, amalgamationMat_matMul_left]
      cases hbs : (B.trans (φ p) a s).val
      · have h0 : ∀ q ∈ Finset.univ.filter (fun q => φ q = s), A.trans p a q = 0 := by
          intro q hqf
          cases hpaq : (A.trans p a q).val with
          | false => exact BoolWeight.ext hpaq
          | true =>
              exfalso
              have h1 := hiii a p q (BoolWeight.ext hpaq)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqf
              rw [hqf] at h1
              simp [h1] at hbs
        exact ((sum_boolWeight_eq_zero_iff _ _).mpr h0).trans (BoolWeight.ext hbs).symm
      · exact ((sum_boolWeight_eq_one_iff _ _).mpr (by
          obtain ⟨q, hq1, hq2⟩ := hiv a p s (BoolWeight.ext hbs)
          exact ⟨q, by simp [hq1], hq2⟩)).trans (BoolWeight.ext hbs).symm
    · funext q
      rw [matColMul_amalgamationMat]
      exact hii q

/-- Lift a state map `φ : Q → R` to `augMap φ : AugState Q → AugState R` fixing `i` and `t`. -/
def augMap {Q R : Type} (φ : Q → R) : AugState Q → AugState R
  | .initState => .initState
  | .trueState q => .trueState (φ q)
  | .finalState => .finalState

@[simp] private theorem augMap_initState {Q R : Type} (φ : Q → R) :
    augMap φ .initState = .initState := rfl
@[simp] private theorem augMap_trueState {Q R : Type} (φ : Q → R) (q : Q) :
    augMap φ (.trueState q) = .trueState (φ q) := rfl
@[simp] private theorem augMap_finalState {Q R : Type} (φ : Q → R) :
    augMap φ .finalState = .finalState := rfl

private theorem augMap_fiber_initState {Q R : Type} [Fintype Q] [DecidableEq Q] [DecidableEq R]
    (φ : Q → R) :
    Finset.univ.filter (fun s : AugState Q => augMap φ s = (.initState : AugState R)) =
      {.initState} := by
  ext s; cases s <;> simp

private theorem augMap_fiber_finalState {Q R : Type} [Fintype Q] [DecidableEq Q] [DecidableEq R]
    (φ : Q → R) :
    Finset.univ.filter (fun s : AugState Q => augMap φ s = (.finalState : AugState R)) =
      {.finalState} := by
  ext s; cases s <;> simp

private theorem augMap_fiber_trueState {Q R : Type} [Fintype Q] [DecidableEq Q] [DecidableEq R]
    (φ : Q → R) (r₀ : R) :
    Finset.univ.filter (fun s : AugState Q => augMap φ s = (.trueState r₀ : AugState R)) =
      (Finset.univ.filter (fun q : Q => φ q = r₀)).map
        ⟨AugState.trueState, fun _ _ h => by cases h; rfl⟩ := by
  ext s
  cases s with
  | initState => simp
  | finalState => simp
  | trueState q =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        augMap_trueState, AugState.trueState.injEq]
      exact ⟨fun h => ⟨q, h, rfl⟩, by rintro ⟨q', h1, h2⟩; cases h2; exact h1⟩

/-- **Remark 3.11 (Forward):** If `φ : A → B` is a morphism, then `augMap φ : Ã → B̃` is a
morphism on augmented automata. -/
theorem remark3_11_augment_morphism {K α Q R : Type} [Fintype Q] [Fintype R]
    [DecidableEq Q] [DecidableEq R] [Semiring K]
    {A : KAutomaton K α Q} {B : KAutomaton K α R} {φ : Q → R}
    (h : IsMorphism A B φ) : IsMorphism (augment A) (augment B) (augMap φ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s'
    cases s' with
    | initState => exact ⟨.initState, rfl⟩
    | finalState => exact ⟨.finalState, rfl⟩
    | trueState r =>
        obtain ⟨q, rfl⟩ := h.1 r
        exact ⟨.trueState q, rfl⟩
  · funext s'
    rw [rowVecMul_amalgamationMat]
    cases s' with
    | initState =>
        rw [augMap_fiber_initState, Finset.sum_singleton]; rfl
    | finalState =>
        rw [augMap_fiber_finalState, Finset.sum_singleton]; rfl
    | trueState r =>
        rw [augMap_fiber_trueState, Finset.sum_map]
        change (∑ x ∈ Finset.univ.filter (fun q => φ q = r),
            (augment A).init (.trueState x)) = (augment B).init (.trueState r)
        simp
  · intro sym
    funext p' s'
    rw [matMul_amalgamationMat_right, amalgamationMat_matMul_left]
    cases p' with
    | finalState =>
        have h0 : ∀ r ∈ Finset.univ.filter (fun r : AugState Q => augMap φ r = s'),
            (augment A).letterMat sym .finalState r = 0 :=
          fun r _ => by change (augment A).trans .finalState sym r = 0; simp
        rw [Finset.sum_eq_zero h0]
        change (augment B).trans (augMap φ .finalState) sym s' = 0
        simp
    | initState =>
        cases sym with
        | letter a =>
            have h0 : ∀ r ∈ Finset.univ.filter (fun r : AugState Q => augMap φ r = s'),
                (augment A).letterMat (.letter a) .initState r = 0 :=
              fun r _ => by change (augment A).trans .initState (.letter a) r = 0; simp
            rw [Finset.sum_eq_zero h0]
            change (augment B).trans (augMap φ .initState) (.letter a) s' = 0
            simp
        | marker =>
            cases s' with
            | initState =>
                rw [augMap_fiber_initState, Finset.sum_singleton]
                change (augment A).trans .initState .marker .initState =
                  (augment B).trans .initState .marker .initState
                simp
            | finalState =>
                rw [augMap_fiber_finalState, Finset.sum_singleton]
                change (augment A).trans .initState .marker .finalState =
                  (augment B).trans .initState .marker .finalState
                simp
            | trueState r₀ =>
                rw [augMap_fiber_trueState, Finset.sum_map]
                have hinit := congrFun h.2.1 r₀
                rw [rowVecMul_amalgamationMat] at hinit
                exact hinit
    | trueState p =>
        cases sym with
        | letter a =>
            cases s' with
            | initState =>
                rw [augMap_fiber_initState, Finset.sum_singleton]
                change (augment A).trans (.trueState p) (.letter a) .initState =
                  (augment B).trans (.trueState (φ p)) (.letter a) .initState
                simp
            | finalState =>
                rw [augMap_fiber_finalState, Finset.sum_singleton]
                change (augment A).trans (.trueState p) (.letter a) .finalState =
                  (augment B).trans (.trueState (φ p)) (.letter a) .finalState
                simp
            | trueState r₀ =>
                rw [augMap_fiber_trueState, Finset.sum_map]
                have htr := congrFun (congrFun (h.2.2.1 a) p) r₀
                rw [matMul_amalgamationMat_right, amalgamationMat_matMul_left] at htr
                exact htr
        | marker =>
            cases s' with
            | initState =>
                rw [augMap_fiber_initState, Finset.sum_singleton]
                change (augment A).trans (.trueState p) .marker .initState =
                  (augment B).trans (.trueState (φ p)) .marker .initState
                simp
            | trueState r₀ =>
                rw [augMap_fiber_trueState, Finset.sum_map]
                change (∑ x ∈ Finset.univ.filter (fun q => φ q = r₀),
                    (augment A).trans (.trueState p) .marker (.trueState x)) =
                  (augment B).trans (.trueState (φ p)) .marker (.trueState r₀)
                simp
            | finalState =>
                rw [augMap_fiber_finalState, Finset.sum_singleton]
                have hf := congrFun h.2.2.2 p
                rw [matColMul_amalgamationMat] at hf
                exact hf
  · funext s
    rw [matColMul_amalgamationMat]
    cases s <;> rfl

/-- Eq. (10) isolation invariant for an equivalence on `AugState Q`: `{i}` and `{t}` are
singleton classes (`{i} ∈ P ∧ {t} ∈ P`). -/
def IsEq10 {Q : Type} [Fintype Q] (P : FinEquiv (AugState Q)) : Prop :=
  P.classOf .initState = {.initState} ∧ P.classOf .finalState = {.finalState}

/-- Equivalence form of `IsEq10`: `i` and `t` are related only to themselves. -/
theorem isEq10_iff {Q : Type} [Fintype Q] (P : FinEquiv (AugState Q)) :
    IsEq10 P ↔
      (∀ s, P.rel .initState s → s = .initState) ∧
      (∀ s, P.rel .finalState s → s = .finalState) := by
  constructor
  · rintro ⟨hi, ht⟩
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have hmem : s ∈ P.classOf .initState := (P.mem_classOf .initState s).mpr hs
      rw [hi] at hmem
      exact Finset.mem_singleton.mp hmem
    · have hmem : s ∈ P.classOf .finalState := (P.mem_classOf .finalState s).mpr hs
      rw [ht] at hmem
      exact Finset.mem_singleton.mp hmem
  · rintro ⟨hi, ht⟩
    refine ⟨?_, ?_⟩
    · ext s
      simp only [FinEquiv.mem_classOf, Finset.mem_singleton]
      exact ⟨hi s, fun h => h ▸ P.iseqv.refl .initState⟩
    · ext s
      simp only [FinEquiv.mem_classOf, Finset.mem_singleton]
      exact ⟨ht s, fun h => h ▸ P.iseqv.refl .finalState⟩

/-- An augmented congruence on `Ã` is an equivalence satisfying both Eq. (10) (`{i} ∈ P ∧
{t} ∈ P`) and the outgoing class-sum Eq. (11) (`IsCongruenceEqs Ã P`). -/
def IsAugCongruence {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (Ã : KAutomaton K (AugSym α) (AugState Q)) (P : FinEquiv (AugState Q)) : Prop :=
  IsEq10 P ∧ IsCongruenceEqs Ã P

/-- Lift an equivalence `P` on `Q` to `AugState Q` isolating `{i}` and `{t}`. -/
def liftEquivToAug {Q : Type} (P : FinEquiv Q) : FinEquiv (AugState Q) where
  rel s₁ s₂ :=
    match s₁, s₂ with
    | .initState, .initState => True
    | .finalState, .finalState => True
    | .trueState p, .trueState q => P.rel p q
    | _, _ => False
  iseqv := by
    refine ⟨fun s => ?_, fun {s₁ s₂} h => ?_, fun {s₁ s₂ s₃} h1 h2 => ?_⟩
    · cases s <;> simp [P.iseqv.refl]
    · cases s₁ <;> cases s₂ <;> first | exact False.elim h | exact h | exact P.iseqv.symm h
    · cases s₁ <;> cases s₂ <;> cases s₃ <;>
        first | exact False.elim h1 | exact False.elim h2 | exact P.iseqv.trans h1 h2 | trivial
  dec s₁ s₂ := by
    cases s₁ <;> cases s₂ <;>
      first | exact isTrue trivial | exact isFalse id | exact P.dec _ _

/-- `liftEquivToAug P` always satisfies Eq. (10). -/
theorem liftEquivToAug_isEq10 {Q : Type} [Fintype Q] (P : FinEquiv Q) :
    IsEq10 (liftEquivToAug P) := by
  rw [isEq10_iff]
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩ <;> cases s <;> first | rfl | cases hs

/-- True-state classes of `liftEquivToAug P` are the images of classes of `P`. -/
theorem liftEquivToAug_classOf_trueState {Q : Type} [Fintype Q] (P : FinEquiv Q) (p : Q) :
    (liftEquivToAug P).classOf (.trueState p) =
      (P.classOf p).map ⟨AugState.trueState, fun _ _ h => by cases h; rfl⟩ := by
  ext s
  cases s with
  | initState => simp [liftEquivToAug]
  | finalState => simp [liftEquivToAug]
  | trueState q =>
      simp only [FinEquiv.mem_classOf, liftEquivToAug, Finset.mem_map]
      exact ⟨fun h => ⟨q, h, rfl⟩, by rintro ⟨q', h1, h2⟩; cases h2; exact h1⟩

/-- Restrict an equivalence satisfying Eq. (10) on `AugState Q` back to `Q`. -/
def restrictAugEquiv {Q : Type} (P : FinEquiv (AugState Q)) : FinEquiv Q where
  rel p q := P.rel (.trueState p) (.trueState q)
  iseqv :=
    ⟨fun p => P.iseqv.refl (.trueState p),
     fun h => P.iseqv.symm h,
     fun h1 h2 => P.iseqv.trans h1 h2⟩
  dec p q := P.dec (.trueState p) (.trueState q)

/-- Under Eq. (10), lifting the restriction recovers the original equivalence on `AugState Q`. -/
theorem lift_restrictAugEquiv {Q : Type} [Fintype Q] {P : FinEquiv (AugState Q)}
    (h10 : IsEq10 P) : liftEquivToAug (restrictAugEquiv P) = P := by
  rw [isEq10_iff] at h10
  apply FinEquiv.ext
  intro s₁ s₂
  cases s₁ with
  | initState =>
      cases s₂ with
      | initState => simp [liftEquivToAug, P.iseqv.refl]
      | trueState q =>
          simp only [liftEquivToAug, false_iff]
          intro h; have := h10.1 _ h; cases this
      | finalState =>
          simp only [liftEquivToAug, false_iff]
          intro h; have := h10.1 _ h; cases this
  | finalState =>
      cases s₂ with
      | initState =>
          simp only [liftEquivToAug, false_iff]
          intro h; have := h10.2 _ h; cases this
      | trueState q =>
          simp only [liftEquivToAug, false_iff]
          intro h; have := h10.2 _ h; cases this
      | finalState => simp [liftEquivToAug, P.iseqv.refl]
  | trueState p =>
      cases s₂ with
      | initState =>
          simp only [liftEquivToAug, false_iff]
          intro h; have := h10.1 _ (P.iseqv.symm h); cases this
      | finalState =>
          simp only [liftEquivToAug, false_iff]
          intro h; have := h10.2 _ (P.iseqv.symm h); cases this
      | trueState q => rfl

/-- **Remark 3.11 (Repaired Congruence Correspondence):** A partition `P` on `Q` is a congruence
of `A` iff `liftEquivToAug P` is an augmented congruence (`IsAugCongruence` = Eq. (10) + Eq. (11))
of `augment A`. Conversely, any `P'` satisfying Eq. (10) and Eq. (11) on `augment A` restricts to a
congruence on `A`. Notice Eq. (11) alone already encodes final-weight equality `A.final p = A.final q`
via outgoing `.marker`-transitions to `{.finalState}`. -/
theorem remark3_11_augCongruence_iff {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (A : KAutomaton K α Q) (P : FinEquiv Q) :
    IsCongruenceEqs A P ↔ IsAugCongruence (augment A) (liftEquivToAug P) := by
  constructor
  · intro hP
    refine ⟨liftEquivToAug_isEq10 P, ?_, ?_⟩
    · intro s₁ s₂ hs sym C hC
      rw [FinEquiv.classes, Finset.mem_image] at hC
      obtain ⟨s₀, _, rfl⟩ := hC
      cases s₁ with
      | initState => cases s₂ <;> first | rfl | cases hs
      | finalState => cases s₂ <;> first | rfl | cases hs
      | trueState p =>
          cases s₂ with
          | initState => cases hs
          | finalState => cases hs
          | trueState q =>
              cases sym with
              | letter a =>
                  cases s₀ with
                  | initState =>
                      have hcls : (liftEquivToAug P).classOf .initState = {.initState} :=
                        (liftEquivToAug_isEq10 P).1
                      rw [hcls, Finset.sum_singleton, Finset.sum_singleton]
                      simp
                  | finalState =>
                      have hcls : (liftEquivToAug P).classOf .finalState = {.finalState} :=
                        (liftEquivToAug_isEq10 P).2
                      rw [hcls, Finset.sum_singleton, Finset.sum_singleton]
                      simp
                  | trueState r₀ =>
                      rw [liftEquivToAug_classOf_trueState, Finset.sum_map, Finset.sum_map]
                      exact hP.1 _ _ hs a (P.classOf r₀)
                        (Finset.mem_image_of_mem P.classOf (Finset.mem_univ r₀))
              | marker =>
                  cases s₀ with
                  | initState =>
                      have hcls : (liftEquivToAug P).classOf .initState = {.initState} :=
                        (liftEquivToAug_isEq10 P).1
                      rw [hcls, Finset.sum_singleton, Finset.sum_singleton]
                      simp
                  | trueState r₀ =>
                      rw [liftEquivToAug_classOf_trueState, Finset.sum_map, Finset.sum_map]
                      change (∑ x ∈ P.classOf r₀,
                          (augment A).trans (.trueState p) .marker (.trueState x)) =
                        ∑ x ∈ P.classOf r₀,
                          (augment A).trans (.trueState q) .marker (.trueState x)
                      simp
                  | finalState =>
                      have hcls : (liftEquivToAug P).classOf .finalState = {.finalState} :=
                        (liftEquivToAug_isEq10 P).2
                      rw [hcls, Finset.sum_singleton, Finset.sum_singleton]
                      exact hP.2 _ _ hs
    · intro s₁ s₂ hs
      cases s₁ <;> cases s₂ <;> first | rfl | cases hs
  · rintro ⟨_, h11, _⟩
    refine ⟨?_, ?_⟩
    · intro p q hpq a C hC
      rw [FinEquiv.classes, Finset.mem_image] at hC
      obtain ⟨r₀, _, rfl⟩ := hC
      have hsub := h11 (.trueState p) (.trueState q) hpq (.letter a)
        ((liftEquivToAug P).classOf (.trueState r₀))
        (Finset.mem_image_of_mem (liftEquivToAug P).classOf
          (Finset.mem_univ (.trueState r₀ : AugState Q)))
      rw [liftEquivToAug_classOf_trueState, Finset.sum_map, Finset.sum_map] at hsub
      exact hsub
    · intro p q hpq
      have hsub := h11 (.trueState p) (.trueState q) hpq .marker
        ((liftEquivToAug P).classOf (.finalState : AugState Q))
        (Finset.mem_image_of_mem (liftEquivToAug P).classOf
          (Finset.mem_univ (.finalState : AugState Q)))
      rw [(liftEquivToAug_isEq10 P).2, Finset.sum_singleton, Finset.sum_singleton] at hsub
      exact hsub

/-- **Remark 3.11 Converse:** Under `IsEq10 P`, `IsAugCongruence (augment A) P` iff Eq. (11) holds,
and `restrictAugEquiv P` is a congruence on `A`. -/
theorem remark3_11_eq11_of_eq10 {K α Q : Type} [Fintype Q] [DecidableEq Q] [Semiring K]
    (A : KAutomaton K α Q) {P : FinEquiv (AugState Q)} (h10 : IsEq10 P) :
    (IsAugCongruence (augment A) P ↔
      ∀ s₁ s₂, P.rel s₁ s₂ → ∀ (sym : AugSym α) (C : Finset (AugState Q)), C ∈ P.classes →
        ∑ r ∈ C, (augment A).trans s₁ sym r = ∑ r ∈ C, (augment A).trans s₂ sym r) ∧
    (IsAugCongruence (augment A) P → IsCongruenceEqs A (restrictAugEquiv P)) := by
  have hlift : liftEquivToAug (restrictAugEquiv P) = P := lift_restrictAugEquiv h10
  refine ⟨?_, ?_⟩
  · constructor
    · intro haug; exact haug.2.1
    · intro h11
      refine ⟨h10, h11, fun s₁ s₂ hs => ?_⟩
      rw [isEq10_iff] at h10
      cases s₁ with
      | initState => cases h10.1 s₂ hs; rfl
      | finalState => cases h10.2 s₂ hs; rfl
      | trueState p =>
          cases s₂ with
          | initState => cases h10.1 _ (P.iseqv.symm hs)
          | finalState => cases h10.2 _ (P.iseqv.symm hs)
          | trueState q => rfl
  · intro haug
    rw [← hlift] at haug
    exact (remark3_11_augCongruence_iff A (restrictAugEquiv P)).mpr haug

/-- **Remark 3.11 Counterexample 1 (Dead-State Collapse over `ℤ`):**
Consider the 1-state `ℤ`-automaton `A_dead` with `I = 0`, `E = 0`, `T = 0`. The partition
`{{i, p}, {t}}` satisfies `IsCongruenceEqs (augment A_dead)` (hence IS a kernel congruence of
`augment A_dead`!), yet violates Eq. (10) because `{i}` is merged with the true state `p`. -/
def deadStateAut : KAutomaton ℤ Bool Unit where
  init _ := 0
  trans _ _ _ := 0
  final _ := 0

/-- Partition `{{i, p}, {t}}` on `AugState Unit` collapsing `i` and `p`. -/
def deadStateCollapseEquiv : FinEquiv (AugState Unit) where
  rel s₁ s₂ :=
    match s₁, s₂ with
    | .finalState, .finalState => True
    | .finalState, _ => False
    | _, .finalState => False
    | _, _ => True
  iseqv := by
    refine ⟨fun s => ?_, fun {s₁ s₂} h => ?_, fun {s₁ s₂ s₃} h1 h2 => ?_⟩
    · cases s <;> simp
    · cases s₁ <;> cases s₂ <;> exact h
    · cases s₁ <;> cases s₂ <;> cases s₃ <;> first | exact h1 | exact h2 | cases h1
  dec s₁ s₂ := by cases s₁ <;> cases s₂ <;> first | exact isTrue trivial | exact isFalse id

/-- Proof that `deadStateCollapseEquiv` is a valid congruence on `augment deadStateAut` yet
violates Eq. (10) (`{i} ∉ P`). -/
theorem remark3_11_dead_state_ce :
    IsCongruenceEqs (augment deadStateAut) deadStateCollapseEquiv ∧
    IsKernelCongruence (augment deadStateAut) deadStateCollapseEquiv ∧
    ¬ IsEq10 deadStateCollapseEquiv := by
  have hce : IsCongruenceEqs (augment deadStateAut) deadStateCollapseEquiv := by
    refine ⟨?_, ?_⟩
    · intro s₁ s₂ hs sym C hC
      have hz : ∀ (s : AugState Unit) (sym : AugSym Bool) (r : AugState Unit),
          (augment deadStateAut).trans s sym r = 0 := fun s sym r => by
        cases s <;> cases sym <;> cases r <;> rfl
      simp [hz]
    · intro s₁ s₂ hs
      cases s₁ <;> cases s₂ <;> first | rfl | cases hs
  refine ⟨hce, (prop3_5_congruence_iff (augment deadStateAut) deadStateCollapseEquiv).mpr hce, ?_⟩
  intro h10
  have hmem : AugState.trueState () ∈ deadStateCollapseEquiv.classOf .initState := by
    simp [deadStateCollapseEquiv]
  rw [h10.1] at hmem
  simp at hmem

/-- **Remark 3.11 Counterexample 2 (Trivial-Zero-Semiring `{i, t}` Collapse):**
Over `ZeroSemiringUnit` (`1 = 0`), even on an arbitrary 1-state automaton, the partition
`{{i, t}, {p}}` satisfies `IsCongruenceEqs (augment A)` because `T̃_i = 0 = 1 = T̃_t`, yet
violates Eq. (10). -/
def zeroSemiringAut : KAutomaton ZeroSemiringUnit Bool Unit where
  init _ := .zero
  trans _ _ _ := .zero
  final _ := .zero

/-- Partition `{{i, t}, {p}}` collapsing `i` and `t`. -/
def initFinalCollapseEquiv : FinEquiv (AugState Unit) where
  rel s₁ s₂ :=
    match s₁, s₂ with
    | .trueState _, .trueState _ => True
    | .trueState _, _ => False
    | _, .trueState _ => False
    | _, _ => True
  iseqv := by
    refine ⟨fun s => ?_, fun {s₁ s₂} h => ?_, fun {s₁ s₂ s₃} h1 h2 => ?_⟩
    · cases s <;> simp
    · cases s₁ <;> cases s₂ <;> exact h
    · cases s₁ <;> cases s₂ <;> cases s₃ <;> first | exact h1 | exact h2 | cases h1
  dec s₁ s₂ := by cases s₁ <;> cases s₂ <;> first | exact isTrue trivial | exact isFalse id

/-- Proof that `initFinalCollapseEquiv` is a congruence on `augment zeroSemiringAut` yet
violates Eq. (10) (`{i} ∉ P` and `{t} ∉ P`). -/
theorem remark3_11_zero_semiring_ce :
    IsCongruenceEqs (augment zeroSemiringAut) initFinalCollapseEquiv ∧
    ¬ IsEq10 initFinalCollapseEquiv := by
  have hsub : ∀ a b : ZeroSemiringUnit, a = b := fun a b => by cases a; cases b; rfl
  refine ⟨⟨fun _ _ _ _ C _ => hsub _ _, fun _ _ _ => hsub _ _⟩, ?_⟩
  intro h10
  have hmem : AugState.finalState ∈ initFinalCollapseEquiv.classOf .initState := by
    simp [initFinalCollapseEquiv]
  rw [h10.1] at hmem
  simp at hmem

/-- **Empty-State Witness (`Nonempty Q` Requirement for `P₀ = {{i}, Q, {t}}`):**
When `Q = Empty`, the true-state subset `{s : AugState Empty | ∃ q, s = .trueState q}` is
empty, violating the partition axiom that every class is nonempty. Thus partition-refinement
algorithms require `[Nonempty Q]` (`|Q| ≥ 1`). -/
theorem p0_empty_state_ce :
    (Finset.univ.filter (fun s : AugState Empty =>
      (match s with | .trueState _ => true | _ => false) = true)) = ∅ := by
  ext s
  cases s with
  | initState => simp
  | finalState => simp
  | trueState q => exact Empty.elim q

/-! ## Section 6: Clean Bridges to `AngDFA`, `RS59DFA`, and `RS59NFA` -/

/-- Embed any `AngDFA α Q` into a Boolean-weighted `KAutomaton BoolWeight α Q`. -/
def angDFAToKAutomaton {α Q : Type} [DecidableEq Q] (M : AngDFA α Q) :
    KAutomaton BoolWeight α Q where
  init q := ⟨decide (q = M.start)⟩
  trans p a q := ⟨decide (M.step p a = q)⟩
  final q := ⟨M.accept q⟩

/-- Word transition matrix of `angDFAToKAutomaton M` is the indicator of `M.runFrom p w = q`. -/
theorem angDFAToKAutomaton_wordMat {α Q : Type} [Fintype Q] [DecidableEq Q]
    (M : AngDFA α Q) (w : List α) (p q : Q) :
    (angDFAToKAutomaton M).wordMat w p q = ⟨decide (M.runFrom p w = q)⟩ := by
  induction w generalizing p with
  | nil =>
      simp only [KAutomaton.wordMat_nil, idMat, AngDFA.runFrom_nil]
      apply BoolWeight.ext
      by_cases hpq : p = q <;> simp [hpq]
  | cons a w ih =>
      simp only [KAutomaton.wordMat_cons, matMul]
      have hterm : ∀ r : Q,
          (angDFAToKAutomaton M).letterMat a p r * (angDFAToKAutomaton M).wordMat w r q =
            if r = M.step p a then ⟨decide (M.runFrom (M.step p a) w = q)⟩ else 0 := by
        intro r
        rw [ih r]
        by_cases hr : r = M.step p a
        · subst hr; apply BoolWeight.ext; simp [KAutomaton.letterMat, angDFAToKAutomaton]
        · apply BoolWeight.ext
          have hif : (if r = M.step p a then
              (⟨decide (M.runFrom (M.step p a) w = q)⟩ : BoolWeight) else 0) = 0 := by
            simp [hr]
          have hne : M.step p a ≠ r := fun h => hr h.symm
          rw [hif]
          simp [KAutomaton.letterMat, angDFAToKAutomaton, hne]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ (M.step p a)]
      rw [AngDFA.runFrom_cons]
      simp

/-- Exact behavior preservation: `(angDFAToKAutomaton M).behavior w = ⟨M.eval w⟩`. -/
theorem angDFAToKAutomaton_behavior {α Q : Type} [Fintype Q] [DecidableEq Q]
    (M : AngDFA α Q) (w : List α) :
    (angDFAToKAutomaton M).behavior w = ⟨M.eval w⟩ := by
  unfold KAutomaton.behavior dotProd matColMul
  have h1 : ∀ p : Q,
      (angDFAToKAutomaton M).init p *
        ∑ q : Q, (angDFAToKAutomaton M).wordMat w p q * (angDFAToKAutomaton M).final q =
      if p = M.start then
        ∑ q : Q, (angDFAToKAutomaton M).wordMat w M.start q * (angDFAToKAutomaton M).final q
      else 0 := by
    intro p
    by_cases hp : p = M.start
    · subst hp; apply BoolWeight.ext; simp [angDFAToKAutomaton]
    · apply BoolWeight.ext; simp [angDFAToKAutomaton, hp]
  simp_rw [h1, Finset.sum_ite_eq' Finset.univ M.start, Finset.mem_univ, ite_true]
  have h2 : ∀ q : Q,
      (angDFAToKAutomaton M).wordMat w M.start q * (angDFAToKAutomaton M).final q =
      if q = M.run w then ⟨M.eval w⟩ else 0 := by
    intro q
    rw [angDFAToKAutomaton_wordMat]
    by_cases hq : q = M.run w
    · subst hq
      apply BoolWeight.ext
      simp [AngDFA.eval, AngDFA.run, angDFAToKAutomaton]
    · apply BoolWeight.ext
      have hif : (if q = M.run w then (⟨M.eval w⟩ : BoolWeight) else 0) = 0 := by simp [hq]
      rw [hif]
      have hne : M.runFrom M.start w ≠ q := fun h => hq h.symm
      simp [hne]
  simp_rw [h2, Finset.sum_ite_eq' Finset.univ (M.run w), Finset.mem_univ, ite_true]

/-- Future of a state `p` in `angDFAToKAutomaton M` equals `⟨M.accept (M.runFrom p w)⟩`. -/
theorem angDFAToKAutomaton_fut {α Q : Type} [Fintype Q] [DecidableEq Q]
    (M : AngDFA α Q) (p : Q) (w : List α) :
    (angDFAToKAutomaton M).fut p w = ⟨M.accept (M.runFrom p w)⟩ := by
  unfold KAutomaton.fut matColMul
  have h2 : ∀ q : Q,
      (angDFAToKAutomaton M).wordMat w p q * (angDFAToKAutomaton M).final q =
      if q = M.runFrom p w then ⟨M.accept (M.runFrom p w)⟩ else 0 := by
    intro q
    rw [angDFAToKAutomaton_wordMat]
    by_cases hq : q = M.runFrom p w
    · subst hq; apply BoolWeight.ext; simp [angDFAToKAutomaton]
    · apply BoolWeight.ext
      have hif : (if q = M.runFrom p w then
          (⟨M.accept (M.runFrom p w)⟩ : BoolWeight) else 0) = 0 := by simp [hq]
      rw [hif]
      have hne : M.runFrom p w ≠ q := fun h => hq h.symm
      simp [hne]
  simp_rw [h2, Finset.sum_ite_eq' Finset.univ (M.runFrom p w), Finset.mem_univ, ite_true]

/-- **Myhill–Nerode Congruence Bridge:** Any congruence `P` on `angDFAToKAutomaton M`
induces Myhill–Nerode equivalence `NerodeEquiv M.lang` whenever `P.rel (M.run u) (M.run v)`. -/
theorem angDFA_congruence_imp_nerodeEquiv {α Q : Type} [Fintype Q] [DecidableEq Q]
    (M : AngDFA α Q) {P : FinEquiv Q} (hP : IsCongruenceEqs (angDFAToKAutomaton M) P)
    {u v : List α} (huv : P.rel (M.run u) (M.run v)) :
    NerodeEquiv M.lang u v := by
  intro z
  have hfut := congrFun (prop3_8_congruence_fut_eq hP huv) z
  rw [angDFAToKAutomaton_fut, angDFAToKAutomaton_fut] at hfut
  have hval := congrArg BoolWeight.val hfut
  simpa only [AngDFA.lang, AngDFA.eval_append] using hval

/-- Embed any `RS59DFA Q α` into a Boolean-weighted `KAutomaton BoolWeight α Q`. -/
def rs59DFAToKAutomaton {Q α : Type} [DecidableEq Q] (A : RS59DFA Q α) :
    KAutomaton BoolWeight α Q where
  init q := ⟨decide (q = A.start)⟩
  trans p a q := ⟨decide (A.step p a = q)⟩
  final q := ⟨A.accept q⟩

/-- Exact behavior preservation: `(rs59DFAToKAutomaton A).behavior w = ⟨A.acceptsBool w⟩`. -/
theorem rs59DFAToKAutomaton_behavior {Q α : Type} [Fintype Q] [DecidableEq Q]
    (A : RS59DFA Q α) (w : List α) :
    (rs59DFAToKAutomaton A).behavior w = ⟨A.acceptsBool w⟩ := by
  let M : AngDFA α Q := ⟨A.start, A.step, A.accept⟩
  have hA : rs59DFAToKAutomaton A = angDFAToKAutomaton M := rfl
  have hev : ∀ u, M.eval u = A.acceptsBool u := by
    intro u
    have hrun : ∀ q u, M.runFrom q u = A.evalFrom q u := by
      intro q u
      induction u generalizing q with
      | nil => rfl
      | cons a u ih => exact ih (A.step q a)
    simp only [AngDFA.eval, AngDFA.run, RS59DFA.acceptsBool, RS59DFA.eval, hrun]
    rfl
  rw [hA, angDFAToKAutomaton_behavior, hev]

/-- Embed any `RS59NFA Q α` into a Boolean-weighted `KAutomaton BoolWeight α Q`. -/
def rs59NFAToKAutomaton {Q α : Type} (N : RS59NFA Q α) :
    KAutomaton BoolWeight α Q where
  init q := ⟨N.start q⟩
  trans p a q := ⟨N.step p a q⟩
  final q := ⟨N.accept q⟩

/-- Word transition matrix of `rs59NFAToKAutomaton N` equals `1` iff `N.reaches p w q`. -/
theorem rs59NFAToKAutomaton_wordMat_eq_one_iff {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (w : List α) (p q : Q) :
    (rs59NFAToKAutomaton N).wordMat w p q = 1 ↔ N.reaches p w q := by
  induction w generalizing p with
  | nil =>
      simp only [KAutomaton.wordMat_nil, idMat, RS59NFA.reaches_nil]
      by_cases hpq : p = q
      · subst hpq; simp
      · simp only [hpq, iff_false]
        intro h
        have hval := congrArg BoolWeight.val h
        simp at hval
  | cons a w ih =>
      simp only [KAutomaton.wordMat_cons, matMul, sum_boolWeight_eq_one_iff,
        Finset.mem_univ, true_and, RS59NFA.reaches_cons]
      constructor
      · rintro ⟨r, hr⟩
        have h1 : (rs59NFAToKAutomaton N).letterMat a p r = 1 ∧
            (rs59NFAToKAutomaton N).wordMat w r q = 1 := by
          have hv := congrArg BoolWeight.val hr
          simp only [BoolWeight.one_val, BoolWeight.mul_val, Bool.and_eq_true] at hv
          exact ⟨BoolWeight.ext hv.1, BoolWeight.ext hv.2⟩
        exact ⟨r, congrArg BoolWeight.val h1.1, (ih r).mp h1.2⟩
      · rintro ⟨r, hstep, hreach⟩
        refine ⟨r, BoolWeight.ext ?_⟩
        have h1 : ((rs59NFAToKAutomaton N).letterMat a p r).val = true := hstep
        have h2 : ((rs59NFAToKAutomaton N).wordMat w r q).val = true :=
          congrArg BoolWeight.val ((ih r).mpr hreach)
        simp [h1, h2]

/-- Exact language preservation for `RS59NFA`: `N.accepts w` iff `(rs59NFAToKAutomaton N).behavior w = 1`. -/
theorem rs59NFAToKAutomaton_accepts_iff {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : RS59NFA Q α) (w : List α) :
    N.accepts w ↔ (rs59NFAToKAutomaton N).behavior w = 1 := by
  unfold RS59NFA.accepts KAutomaton.behavior dotProd matColMul
  simp only [sum_boolWeight_eq_one_iff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q₀, q₁, h0, hreach, hacc⟩
    refine ⟨q₀, BoolWeight.ext ?_⟩
    have hm : (∑ r : Q, (rs59NFAToKAutomaton N).wordMat w q₀ r * (rs59NFAToKAutomaton N).final r) = 1 := by
      rw [sum_boolWeight_eq_one_iff]
      refine ⟨q₁, Finset.mem_univ q₁, BoolWeight.ext ?_⟩
      have hr1 := congrArg BoolWeight.val ((rs59NFAToKAutomaton_wordMat_eq_one_iff N w q₀ q₁).mpr hreach)
      have ha1 : ((rs59NFAToKAutomaton N).final q₁).val = true := hacc
      simp [hr1, ha1]
    have hi1 : ((rs59NFAToKAutomaton N).init q₀).val = true := h0
    simp [hi1, hm]
  · rintro ⟨q₀, hq0⟩
    have hv := congrArg BoolWeight.val hq0
    simp only [BoolWeight.one_val, BoolWeight.mul_val, Bool.and_eq_true] at hv
    have hm : (∑ r : Q, (rs59NFAToKAutomaton N).wordMat w q₀ r *
        (rs59NFAToKAutomaton N).final r) = 1 := BoolWeight.ext hv.2
    rw [sum_boolWeight_eq_one_iff] at hm
    obtain ⟨q₁, _, hq₁⟩ := hm
    have hv1 := congrArg BoolWeight.val hq₁
    simp only [BoolWeight.one_val, BoolWeight.mul_val, Bool.and_eq_true] at hv1
    exact ⟨q₀, q₁, hv.1,
      (rs59NFAToKAutomaton_wordMat_eq_one_iff N w q₀ q₁).mp (BoolWeight.ext hv1.1), hv1.2⟩

end PNP.LombardyS22
