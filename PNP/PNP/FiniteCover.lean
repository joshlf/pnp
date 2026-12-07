import PNP.FiniteObstruction
import PNP.ObjectLogic

/-! The finite rectangular cover from §8.1 of the full follow-up.
The object-language theorem below is an actual PA theorem for arbitrary finite
families of one-variable arithmetic formulas. The controller corollary is a
separate extensional statement; it does not invent a PA proof of its premises. -/

namespace PNP.FiniteCover

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- Classical choice of one failed test for each failed candidate proves the
rectangle equivalence. In the application the index type is finite. -/
theorem rectangle_iff {I X : Type*} (R : I → X → Prop) :
    (∀ x : I → X, ∃ i, R i (x i)) ↔ ∃ i, ∀ x, R i x := by
  classical
  constructor
  · intro h
    by_contra hn
    push Not at hn
    choose x hx using hn
    obtain ⟨i, hi⟩ := h x
    exact hx i hi
  · rintro ⟨i, hi⟩ x
    exact ⟨i, hi (x i)⟩

/-- Every candidate gets its own independent bound variable. -/
def matrix {n : Nat} (A : Fin n → ArithmeticSemisentence 1) :
    ArithmeticSemisentence n :=
  (List.ofFn fun i : Fin n => (A i) ⇜ (fun _ => #i)).disj

/-- Universal closure `∀ x_0 ... x_{n-1}, ⋁_i A_i(x_i)` asserting that every tuple hits at least one formula `A i`. -/
def rectangle {n : Nat} (A : Fin n → ArithmeticSemisentence 1) :
    ArithmeticSentence := ∀¹* (matrix A)

/-- Disjunction `⋁_i ∀ x, A_i(x)` asserting that some single index `i` satisfies `A i` universally. -/
def cover {n : Nat} (A : Fin n → ArithmeticSemisentence 1) :
    ArithmeticSentence := (List.ofFn fun i => ∀¹ (A i)).disj

/-- Tarskian evaluation of `matrix A`: holds at tuple `x` iff `A i` holds at `x i` for some `i : Fin n`. -/
lemma matrix_eval {V : Type*} [Tarski.Structure ℒₒᵣ V] {n : Nat}
    (A : Fin n → ArithmeticSemisentence 1) (x : Fin n → V) :
    (matrix A).Eval x Empty.elim ↔ ∃ i, (A i).Eval ![x i] Empty.elim := by
  simp [matrix, Semiformula.eval_substs, Function.comp_def,
    Matrix.constant_eq_singleton]

/-- Tarskian evaluation of `rectangle A`: holds in `V` iff every tuple `x : Fin n → V` satisfies some `A i (x i)`. -/
lemma rectangle_eval {V : Type*} [Tarski.Structure ℒₒᵣ V] {n : Nat}
    (A : Fin n → ArithmeticSemisentence 1) :
    (rectangle A).Eval (M := V) ![] Empty.elim ↔
      ∀ x : Fin n → V, ∃ i, (A i).Eval ![x i] Empty.elim := by
  simp [rectangle, matrix_eval]

/-- Tarskian evaluation of `cover A`: holds in `V` iff some `i : Fin n` satisfies `∀ x : V, A i x`. -/
lemma cover_eval {V : Type*} [Tarski.Structure ℒₒᵣ V] {n : Nat}
    (A : Fin n → ArithmeticSemisentence 1) :
    (cover A).Eval (M := V) ![] Empty.elim ↔
      ∃ i, ∀ x : V, (A i).Eval ![x] Empty.elim := by
  simp [cover]

/-- Equations (22) and (23) are PA-provably equivalent, including the empty
family. This is not a disjunction property for classical arithmetic. -/
theorem pa_rectangle_iff_cover {n : Nat}
    (A : Fin n → ArithmeticSemisentence 1) :
    Peano ⊢ rectangle A 🡘 cover A := by
  apply complete.{0} Peano _
  intro V _ _
  simpa [models_iff, rectangle_eval, cover_eval] using
    rectangle_iff (fun (i : Fin n) (x : V) => (A i).Eval ![x] Empty.elim)

/-- A proof of the rectangle supplies the single object-language disjunction
required by finite candidate combination. -/
theorem pa_cover_of_rectangle {n : Nat}
    (A : Fin n → ArithmeticSemisentence 1) (h : Peano ⊢ rectangle A) :
    Peano ⊢ cover A := by
  have he := pa_rectangle_iff_cover A
  cl_prover [he, h]

/-- The cover and actual PA branch proofs give a PA theorem of the combined
conclusion. Constructing the solver and its branch runtime proofs remains a
separate computational obligation. -/
theorem pa_finite_candidate_conclusion {n : Nat}
    (A : Fin n → ArithmeticSemisentence 1) (C : ArithmeticSentence)
    (h : Peano ⊢ rectangle A)
    (branches : ∀ i, Peano ⊢ (∀¹ A i) 🡒 C) : Peano ⊢ C := by
  apply PNP.ObjectLogic.classicalFiniteCases Peano _ C (pa_cover_of_rectangle A h)
  intro B hB
  simp only [List.mem_ofFn] at hB
  obtain ⟨i, rfl⟩ := hB
  exact branches i

/-- A fixed finite range plus challenged success yields a rectangle over
independent tests, by extending a finite lookup table to a challenger. This
metatheorem alone does not assert PA-provability of that range or rectangle. -/
theorem rectangle_of_finite_controller {n : Nat}
    (candidates : Fin n → Nat) (hinj : Function.Injective candidates)
    (F : (Nat → Nat) → Nat) (R : Nat → Nat → Prop)
    (range : ∀ g, ∃ i, F g = candidates i)
    (success : ∀ g, R (F g) (g (F g))) :
    ∀ x : Fin n → Nat, ∃ i, R (candidates i) (x i) := by
  classical
  intro x
  let g := Function.extend candidates x (fun _ => 0)
  obtain ⟨i, hi⟩ := range g
  refine ⟨i, ?_⟩
  have hs := success g
  rw [hi] at hs
  simpa [g, hinj.extend_apply] using hs

end PNP.FiniteCover
