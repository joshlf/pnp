import PNP.StandardRoot
import Foundation.FirstOrder.Syntax.Classical.Rew

/-!
Explicit closing and recovery of the finitely many free parameters of an
arithmetic induction matrix (`ArithmeticSemiproposition 1`).

An `ArithmeticSemiproposition 1` has one bound variable (`#0`) and finitely many
free variables, all with indices strictly below `A.fvSup`. Closing `A` replaces
each occurring free variable `&i` with a fresh bound variable `#(i + 1)` to form
an `ArithmeticSemisentence (A.fvSup + 1)`, and substituting `openTerms A.fvSup`
back recovers `A` as an exact syntactic equality of encoded formulas.
-/

namespace PNP.CloseParameters

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- Put the distinguished bound variable first and its finitely many occurring
free parameters after it. Unused free variables at or above `A.fvSup` are
replaced by zero without affecting `A`. -/
def closeRew (A : ArithmeticSemiproposition 1) :
    Rew ℒₒᵣ Nat 1 Empty (A.fvSup + 1) :=
  Rew.bind (fun _ => #0)
    (fun i => if h : i < A.fvSup then #⟨i + 1, by omega⟩ else ‘0’)

/-- The parameter-closed semisentence obtained by applying `closeRew A` to `A`.
Its `A.fvSup + 1` bound slots hold the original bound variable `#0` followed by
the free parameters `0, ..., A.fvSup - 1`. -/
def closeBody (A : ArithmeticSemiproposition 1) :
    ArithmeticSemisentence (A.fvSup + 1) := closeRew A ▹ A

/-- Substitution vector that keeps `#0` bound and maps each trailing bound slot
`#(i + 1)` (`i < k`) back to the free variable `&(i.val)`. -/
def openTerms (k : Nat) : Fin (k + 1) → ArithmeticSemiterm Nat 1 :=
  #0 :> fun i : Fin k => &(i.val)

/-- Recover the original matrix by embedding the closed syntax into `Nat`-indexed
free variables and restoring its parameters with `openTerms A.fvSup`. This is
syntactic equality of encoded formulas, not merely logical equivalence. -/
theorem recover (A : ArithmeticSemiproposition 1) :
    (Rewriting.emb (closeBody A) : ArithmeticSemiproposition (A.fvSup + 1)) ⇜
      openTerms A.fvSup = A := by
  unfold closeBody Rewriting.emb Rewriting.subst
  rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app]
  apply Semiformula.rew_eq_self_of
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [closeRew, openTerms, Rew.comp_app]
  · intro i hi
    have hlt := Semiformula.lt_fvSup_of_fvar? hi
    simp [closeRew, openTerms, Rew.comp_app, hlt]

end PNP.CloseParameters
