import PNP.FiniteDiagonal
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.PartrecCode

/-!
# Primitive Recursiveness of the Bounded Diagonal Language (`PNP.PrimitiveDiagonal`)

This module proves that the bounded finite-diagonal membership predicate and
its binary-word language from `PNP.FiniteDiagonal` are uniformly primitive
recursive whenever the underlying bounded-run evaluator `run : Runs` is binary
primitive recursive.

Main results:
- `firstTrigger_primrec`: uniform primitive recursiveness of the inclusive
  bounded search `OracleTrigger.firstTrigger` over any `[Primcodable A]`
  parameter.
- `fastTest_primrec`, `member_primrec`, `decode_primrec`, `language_primrec`:
  primitive recursiveness of the channel test, indexed membership function,
  binary channel parser `FiniteDiagonal.decode`, and word language
  `FiniteDiagonal.language`.
- `language_program_compiler`: extracts a computable compiler
  `compile : Nat → Nat.Partrec.Code` via currying such that `compile p`
  terminates on every encoded Boolean word with `language run p xs`.

**Scope boundary:** The sole computational hypothesis is `Primrec₂ run`. This
module does not assume diagonal correctness, claim polynomial runtime for the
compiled `Nat.Partrec.Code`, or claim that `Nat.Partrec.Code.evaln` measures
physical machine steps.
-/

namespace PNP.PrimitiveDiagonal

open PNP.OracleTrigger PNP.FiniteDiagonal

/-- Uniform primitive recursiveness of the inclusive bounded search
`firstTrigger (test a) n` for any `[Primcodable A]` parameter and binary
primitive-recursive predicate `test`. -/
theorem firstTrigger_primrec {A : Type} [Primcodable A]
    (test : A → Nat → Bool) (ht : Primrec₂ test) :
    Primrec₂ (fun a n => firstTrigger (test a) n) := by
  let initial := fun a => if test a 0 then some 0 else none
  let advance := fun a (p : Nat × Option Nat) =>
    match p.2 with
    | some q => some q
    | none => if test a (p.1 + 1) then some (p.1 + 1) else none
  have hi : Primrec initial := by
    exact (Primrec.cond (ht.comp Primrec.id (Primrec.const 0))
      (Primrec.const (some 0)) (Primrec.const none)).of_eq
        (by intro a; simp [initial, Bool.cond_eq_ite])
  have hsuc : Primrec (fun p : A × (Nat × Option Nat) => p.2.1 + 1) :=
    Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
  have hnone : Primrec (fun p : A × (Nat × Option Nat) =>
      if test p.1 (p.2.1 + 1) then some (p.2.1 + 1) else none) := by
    exact (Primrec.cond (ht.comp Primrec.fst hsuc)
      (Primrec.option_some.comp hsuc) (Primrec.const none)).of_eq
        (by intro p; simp [Bool.cond_eq_ite])
  have ha : Primrec₂ advance := by
    exact (Primrec.option_casesOn (Primrec.snd.comp Primrec.snd) hnone
      (Primrec.option_some.comp Primrec.snd).to₂).of_eq
        (by intro p; cases hs : p.2.2 <;> simp [advance, hs])
  exact (Primrec.nat_rec hi ha).of_eq (by
    intro a n
    induction n with
    | zero => rfl
    | succ n ih => simpa only [Nat.rec_add_one, ih] using (show
        advance a (n, firstTrigger (test a) n) = firstTrigger (test a) (n + 1) from rfl))

/-- Uniform primitive recursiveness of `FiniteDiagonal.fastTest run` in
`((p, e), n)` whenever `run` is binary primitive recursive. -/
theorem fastTest_primrec (run : Runs) (hr : Primrec₂ run) :
    Primrec (fun a : (Nat × Nat) × Nat => fastTest run a.1.1 a.1.2 a.2) := by
  exact Primrec.and.comp
    (Primrec.nat_le.decide.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.option_isSome.comp (hr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

/-- Joint primitive recursiveness of `FiniteDiagonal.member run` in the family
parameter `p`, channel index `e`, and input parameter `n`. -/
theorem member_primrec (run : Runs) (hr : Primrec₂ run) :
    Primrec (fun a : Nat × (Nat × Nat) => member run a.1 a.2) := by
  have hsearch : Primrec (fun a : Nat × (Nat × Nat) =>
      firstTrigger (fastTest run a.1 a.2.1) a.2.2) :=
    (firstTrigger_primrec (fun (pe : Nat × Nat) n => fastTest run pe.1 pe.2 n)
      (fastTest_primrec run hr).to₂).comp
        (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have hlast : Primrec (fun a : Nat × (Nat × Nat) => decide (run a.2.1 a.2.2 = some false)) :=
    (Primrec.eq.comp (hr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.const (some false))).decide
  have hsome : Primrec (fun a : (Nat × (Nat × Nat)) × Nat =>
      decide (a.2 = a.1.2.2) && decide (run a.1.2.1 a.1.2.2 = some false)) :=
    Primrec.and.comp
      (Primrec.eq.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).decide
      (hlast.comp Primrec.fst)
  have hcase := Primrec.option_casesOn hsearch (Primrec.const false) hsome.to₂
  exact (Primrec.and.comp
    (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) Primrec.fst).decide hcase).of_eq
      (by intro a; cases hs : firstTrigger (fastTest run a.1 a.2.1) a.2.2 <;> simp [member, hs])

/-- Checking whether every bit in a Boolean word is `false` is primitive
recursive. -/
theorem allFalse_primrec : Primrec (fun xs : List Bool => xs.all (! ·)) := by
  have hstep : Primrec₂ (fun (_ : List Bool) (p : Bool × Bool) => !p.1 && p.2) :=
    (Primrec.and.comp (Primrec.not.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr Primrec.id (Primrec.const true) hstep).of_eq
    (by intro xs; induction xs <;> simp_all)

/-- The binary channel parser `FiniteDiagonal.decode` is primitive recursive. -/
theorem decode_primrec : Primrec PNP.FiniteDiagonal.decode := by
  let step := fun p : Bool × List Bool × Option (Nat × Nat) =>
    if p.1 then p.2.2.map (fun q => (q.1 + 1, q.2))
    else if p.2.1.all (! ·) then some (0, p.2.1.length) else none
  have hmap : Primrec (fun p : Bool × List Bool × Option (Nat × Nat) =>
      p.2.2.map (fun q => (q.1 + 1, q.2))) :=
    Primrec.option_map (Primrec.snd.comp Primrec.snd)
      ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd)).to₂
  have hfalse : Primrec (fun p : Bool × List Bool × Option (Nat × Nat) =>
      if p.2.1.all (! ·) then some (0, p.2.1.length) else none) := by
    exact (Primrec.cond (allFalse_primrec.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.option_some.comp ((Primrec.const 0).pair
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.const none)).of_eq (by intro p; simp [Bool.cond_eq_ite])
  have hs : Primrec step := (Primrec.cond Primrec.fst hmap hfalse).of_eq
    (by intro p; simp [step, Bool.cond_eq_ite])
  exact (Primrec.list_rec Primrec.id (Primrec.const none)
    (hs.comp Primrec.snd).to₂).of_eq (by
      intro xs
      induction xs with
      | nil => rfl
      | cons b xs ih =>
          have ih' : List.recOn xs none (fun b l r => step (b, l, r)) =
              PNP.FiniteDiagonal.decode xs := ih
          change step (b, xs, List.recOn xs none (fun b l r => step (b, l, r))) = _
          rw [ih']
          cases b <;> rfl)

/-- Joint primitive recursiveness of the Boolean-word diagonal language
`FiniteDiagonal.language run` in `(p, xs)`. -/
theorem language_primrec (run : Runs) (hr : Primrec₂ run) :
    Primrec (fun a : Nat × List Bool => language run a.1 a.2) := by
  have hsome : Primrec₂ (fun (a : Nat × List Bool) (q : Nat × Nat) => member run a.1 q) :=
    ((member_primrec run hr).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  exact (Primrec.option_casesOn (decode_primrec.comp Primrec.snd)
    (Primrec.const false) hsome).of_eq (by
      intro a
      cases hs : PNP.FiniteDiagonal.decode a.2 <;> simp [language, hs])

/-- Computability corollary of `language_primrec`. -/
theorem language_computable (run : Runs) (hr : Primrec₂ run) :
    Computable (fun a : Nat × List Bool => language run a.1 a.2) :=
  (language_primrec run hr).to_comp

/-- Compiles the family index `p` computably into a `Nat.Partrec.Code` that
halts on every encoded `xs : List Bool` with `Encodable.encode (language run p xs)`.
Establishes code-level totality and extensional correctness, with no
polynomial-time bound. -/
theorem language_program_compiler (run : Runs) (hr : Primrec₂ run) :
    ∃ compile : Nat → Nat.Partrec.Code, Computable compile ∧ ∀ p (xs : List Bool),
      Nat.Partrec.Code.eval (compile p) (Encodable.encode xs) =
        Part.some (Encodable.encode (language run p xs)) := by
  obtain ⟨template, ht⟩ := Nat.Partrec.Code.exists_code.mp (language_computable run hr)
  refine ⟨Nat.Partrec.Code.curry template,
    (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const template) Primrec.id).to_comp, ?_⟩
  intro p xs
  rw [Nat.Partrec.Code.eval_curry, ht]
  simp

end PNP.PrimitiveDiagonal
