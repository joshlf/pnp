import PNP.StandardRoot
import Foundation.FirstOrder.Syntax.Classical.Rew

/-! Explicit closing and recovery of the finitely many free parameters of an
actual arithmetic induction matrix. All equalities here are syntactic. -/

namespace PNP.CloseParameters

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- Put the distinguished bound variable first and its finitely many occurring
free parameters after it. Unused free variables may safely be replaced by zero. -/
def closeRew (A : ArithmeticSemiproposition 1) :
    Rew ℒₒᵣ Nat 1 Empty (A.fvSup + 1) :=
  Rew.bind (fun _ => #0)
    (fun i => if h : i < A.fvSup then #⟨i + 1, by omega⟩ else ‘0’)

def closeBody (A : ArithmeticSemiproposition 1) :
    ArithmeticSemisentence (A.fvSup + 1) := closeRew A ▹ A

def openTerms (k : Nat) : Fin (k + 1) → ArithmeticSemiterm Nat 1 :=
  #0 :> fun i : Fin k => &(i.val)

/-- Recover the original matrix by embedding the closed syntax and restoring
its parameters. This is equality of encoded formulas, not merely equivalence. -/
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
