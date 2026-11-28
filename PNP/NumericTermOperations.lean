import PNP.NumericIntuitionisticSyntax
import Foundation.Syntax.Predicate.Rew

/-! Jointly numerical term rewriting with Foundation's unchanged term codec.
Replacement codes are emitted once, rather than traversed again. This module
is term infrastructure; it does not prove whole-validator computability. -/
namespace PNP.NumericTermOperations
open FFL FFL.FirstOrder Encodable
open scoped FFL.FirstOrder
open NumericIntuitionisticSyntax

/-- Source argument codes for a function node, with its outer successor removed. -/
def children (d : Nat) : List Nat := Nat.natToList d.unpair.2.unpair.2.unpair.2

theorem child_lt (d a : Nat) (ha : a∈children d) : a<d+1 := by
  have h := mem_natToList_lt d.unpair.2.unpair.2.unpair.2 a ha
  exact lt_of_lt_of_le h (Nat.le_succ_of_le (le_trans (Nat.unpair_right_le _)
    (le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _))))

/-- Numerical simultaneous bound/free replacement. Invalid outer tags return
zero; scope and signature validation are supplied by `rewriteParsed` below. -/
def rewriteCode (b f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d+1 =>
    if d.unpair.1=0 then b d.unpair.2
    else if d.unpair.1=1 then f d.unpair.2
    else if d.unpair.1=2 then
      Nat.pair 2 (Nat.pair d.unpair.2.unpair.1 (Nat.pair d.unpair.2.unpair.2.unpair.1
        (listCode ((children d).attach.map fun a => rewriteCode b f a.val)))) + 1
    else 0
termination_by e => e
decreasing_by exact child_lt _ _ a.property

/-- Course-of-values table used only in the PR proof, not as an extra input. -/
def table (b f : Nat → Nat) (e : Nat) : List Nat :=
  (List.range e).map (rewriteCode b f)

@[simp] theorem table_length (b f : Nat → Nat) (e : Nat) : (table b f e).length=e := by simp [table]
theorem table_getD (b f : Nat → Nat) (e j : Nat) (hj : j<e) :
    (table b f e).getD j 0 = rewriteCode b f j := by
  simp [table, List.getD, List.getElem?_map, List.getElem?_range hj]

def step (b f : Nat → Nat) (T : List Nat) : Nat :=
  if T.length=0 then 0 else
    let d := T.length-1
    if d.unpair.1=0 then b d.unpair.2
    else if d.unpair.1=1 then f d.unpair.2
    else if d.unpair.1=2 then
      Nat.pair 2 (Nat.pair d.unpair.2.unpair.1 (Nat.pair d.unpair.2.unpair.2.unpair.1
        (listCode ((children d).map fun a => T.getD a 0)))) + 1
    else 0

theorem step_table (b f : Nat → Nat) (e : Nat) : step b f (table b f e)=rewriteCode b f e := by
  cases e with
  | zero => simp [step, rewriteCode]
  | succ d =>
    simp only [step, table_length, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel,
      rewriteCode]
    split_ifs <;> try rfl
    congr 4
    rw [List.attach_map_val]
    apply congrArg listCode
    apply List.map_congr_left
    intro a ha
    exact table_getD b f (d+1) a (child_lt d a ha)

@[primrec] theorem children_primrec : Primrec children := by unfold children; primrec

theorem rewriteCode_primrec {α : Type*} [Primcodable α] (b f : α → Nat → Nat)
    (hb : Primrec₂ b) (hf : Primrec₂ f) : Primrec₂ (fun a e => rewriteCode (b a) (f a) e) := by
  have hs : Primrec₂ (fun a T => step (b a) (f a) T) := by
    unfold step
    primrec
  exact Primrec.nat_strong_rec _ (g := fun a T => some (step (b a) (f a) T))
    (Primrec.option_some.comp hs) fun a e => congrArg some (step_table (b a) (f a) e)

@[simp] theorem listCode_ofFn {k : Nat} (v : Fin k → Nat) :
    listCode (List.ofFn v)=Matrix.vecToNat v := by
  induction k with
  | zero => simp [listCode, Matrix.vecToNat]
  | succ k ih => rw [List.ofFn_succ, listCode, ih]; exact (Matrix.encode_succ _ _).symm

/-- Agreement with an arbitrary typed rewriting, provided its two variable
maps have the stated numerical presentations. Function symbols are preserved. -/
theorem rewriteCode_encode {n m : Nat} (ω : Rew ℒₒᵣ Nat n Nat m) (b f : Nat → Nat)
    (hb : ∀ i : Fin n, b i=encode (ω #i))
    (hf : ∀ x : Nat, f x=encode (ω &x)) (t : Semiterm ℒₒᵣ Nat n) :
    rewriteCode b f (encode t)=encode (ω t) := by
  induction t with
  | bvar i => simpa [Semiterm.encode_eq_toNat, Semiterm.toNat, rewriteCode] using hb i
  | fvar x => simpa [Semiterm.encode_eq_toNat, Semiterm.toNat, rewriteCode] using hf x
  | func g v ih =>
    simp only [Semiterm.encode_eq_toNat, Semiterm.toNat, rewriteCode, Nat.unpair_pair]
    simp only [show (2:Nat)≠0 by decide, show (2:Nat)≠1 by decide, ite_false, ite_true]
    rw [show children (Nat.pair 2 (Nat.pair _ (Nat.pair _ (Matrix.vecToNat (fun i => Semiterm.toNat (v i)))))) =
        List.ofFn (fun i => Semiterm.toNat (v i)) by
      simp [children, ← Nat.natToVec_eq_some_iff]]
    simp only [List.attach_map_val]
    rw [List.map_ofFn, listCode_ofFn]
    simp only [Rew.func, Semiterm.toNat, Function.comp_apply]
    congr 4
    apply congrArg Matrix.vecToNat
    funext i
    exact ih i

/-- Parser-result convention: zero is failure; successful transformed codes
are incremented by one. The source scope is a numerical parameter. -/
def rewriteParsed (n e : Nat) (b f : Nat → Nat) : Nat :=
  let a := termEntry (ζ := Nat) n e
  if a=0 then 0 else rewriteCode b f (a-1)+1

theorem rewriteParsed_primrec {α : Type*} [Primcodable α]
    (n e : α → Nat) (b f : α → Nat → Nat)
    (hn : Primrec n) (he : Primrec e) (hb : Primrec₂ b) (hf : Primrec₂ f) :
    Primrec fun a => rewriteParsed (n a) (e a) (b a) (f a) := by
  have ht := (primrec_termEntry (ζ := Nat)).comp hn he
  have hr := (rewriteCode_primrec b f hb hf).comp Primrec.id
    (Primrec.nat_sub.comp ht (Primrec.const 1))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (Primrec.const 0)
    (Primrec.nat_add.comp hr (Primrec.const 1))

theorem rewriteParsed_eq {n m : Nat} (ω : Rew ℒₒᵣ Nat n Nat m) (b f : Nat → Nat)
    (hb : ∀ i : Fin n, b i=encode (ω #i))
    (hf : ∀ x : Nat, f x=encode (ω &x)) (e : Nat) :
    rewriteParsed n e b f=encode ((decode e : Option (Semiterm ℒₒᵣ Nat n)).map ω) := by
  cases he : (decode e : Option (Semiterm ℒₒᵣ Nat n)) with
  | none => simp [rewriteParsed, termEntry, he]
  | some t => simp [rewriteParsed, termEntry, he, rewriteCode_encode ω b f hb hf t]

/-- Literal Foundation variable constructors. -/
def boundCode (i : Nat) : Nat := Nat.pair 0 i+1
def freeCode (i : Nat) : Nat := Nat.pair 1 i+1
@[primrec] theorem boundCode_primrec : Primrec boundCode := Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id)
@[primrec] theorem freeCode_primrec : Primrec freeCode := Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 1) Primrec.id)

@[simp] theorem encode_bound {n : Nat} (i : Fin n) :
    encode (#i : Semiterm ℒₒᵣ Nat n)=boundCode i := rfl
@[simp] theorem encode_free {n : Nat} (i : Nat) :
    encode (&i : Semiterm ℒₒᵣ Nat n)=freeCode i := rfl

/-- De Bruijn bound-variable lift; free variables are unchanged. -/
def liftCode (k e : Nat) : Nat := rewriteCode (fun i => boundCode (i+k)) freeCode e
/-- LJ free-variable shift by k; bound variables are unchanged. -/
def shiftCode (k e : Nat) : Nat := rewriteCode boundCode (fun i => freeCode (i+k)) e

@[primrec] theorem liftCode_primrec : Primrec₂ liftCode := by
  exact rewriteCode_primrec (fun k i => boundCode (i+k)) (fun _ i => freeCode i) (by primrec) (by primrec)
@[primrec] theorem shiftCode_primrec : Primrec₂ shiftCode := by
  exact rewriteCode_primrec (fun _ i => boundCode i) (fun k i => freeCode (i+k)) (by primrec) (by primrec)

theorem liftCode_encode {n : Nat} (k : Nat) (t : Semiterm ℒₒᵣ Nat n) :
    liftCode k (encode t)=encode (Rew.bShiftAdd k t) := by
  apply rewriteCode_encode
  · intro i; simp
  · intro i; simp

theorem liftCode_one_encode {n : Nat} (t : Semiterm ℒₒᵣ Nat n) :
    liftCode 1 (encode t)=encode (Rew.bShift t) := by
  apply rewriteCode_encode
  · intro i; simp
  · intro i; simp

theorem shiftCode_encode {n : Nat} (k : Nat) (t : Semiterm ℒₒᵣ Nat n) :
    shiftCode k (encode t)=encode (Rew.rewriteMap (fun i => i+k) t) := by
  apply rewriteCode_encode
  · intro i; simp
  · intro i; simp

theorem shiftCode_one_encode {n : Nat} (t : Semiterm ℒₒᵣ Nat n) :
    shiftCode 1 (encode t)=encode (Rew.shift t) := by
  apply rewriteCode_encode
  · intro i; simp
  · intro i; simp

/-- The variable-map update when descending under one formula binder. The new
bound zero is fixed; every old replacement term is bound-lifted exactly once. -/
def qBound (b : Nat → Nat) (i : Nat) : Nat :=
  if i=0 then boundCode 0 else liftCode 1 (b (i-1))
def qFree (f : Nat → Nat) (i : Nat) : Nat := liftCode 1 (f i)

theorem qBound_primrec {α : Type*} [Primcodable α] (b : α → Nat → Nat)
    (hb : Primrec₂ b) : Primrec₂ (fun a i => qBound (b a) i) := by unfold qBound; primrec
theorem qFree_primrec {α : Type*} [Primcodable α] (f : α → Nat → Nat)
    (hf : Primrec₂ f) : Primrec₂ (fun a i => qFree (f a) i) := by unfold qFree; primrec

theorem qBound_correct {n m : Nat} (ω : Rew ℒₒᵣ Nat n Nat m) (b : Nat → Nat)
    (hb : ∀ i : Fin n, b i=encode (ω #i)) (i : Fin (n+1)) :
    qBound b i=encode (ω.q #i) := by
  cases i using Fin.cases with
  | zero => simp [qBound]
  | succ i => simp [qBound, hb, liftCode_one_encode]

theorem qFree_correct {n m : Nat} (ω : Rew ℒₒᵣ Nat n Nat m) (f : Nat → Nat)
    (hf : ∀ i : Nat, f i=encode (ω &i)) (i : Nat) :
    qFree f i=encode (ω.q &i) := by simp [qFree, hf, liftCode_one_encode]

theorem rewriteCode_q_encode {n m : Nat} (ω : Rew ℒₒᵣ Nat n Nat m) (b f : Nat → Nat)
    (hb : ∀ i : Fin n, b i=encode (ω #i))
    (hf : ∀ x : Nat, f x=encode (ω &x)) (t : Semiterm ℒₒᵣ Nat (n+1)) :
    rewriteCode (qBound b) (qFree f) (encode t)=encode (ω.q t) :=
  rewriteCode_encode ω.q (qBound b) (qFree f) (qBound_correct ω b hb) (qFree_correct ω f hf) t

/-- A numerical simultaneous substitution supplied as a finite list of term
codes. The result follows the parser-result convention (failure=0). -/
def substParsed (n : Nat) (v : List Nat) (e : Nat) : Nat :=
  rewriteParsed n e (fun i => v.getD i 0) freeCode

theorem substParsed_primrec : Primrec fun a : Nat × List Nat × Nat =>
    substParsed a.1 a.2.1 a.2.2 := by
  apply rewriteParsed_primrec <;> primrec

theorem substParsed_eq {n m : Nat} (v : Fin n → Semiterm ℒₒᵣ Nat m) (e : Nat) :
    substParsed n (List.ofFn (fun i => encode (v i))) e =
      encode ((decode e : Option (Semiterm ℒₒᵣ Nat n)).map (Rew.subst v)) := by
  apply rewriteParsed_eq
  · intro i
    simp [List.getD, i.isLt]
  · intro i; simp

/-- Opening follows Foundation's `Rew.free`: the last bound variable becomes
free zero, and old free variables shift by one. This is not bound-variable lift. -/
def openCode (n e : Nat) : Nat :=
  rewriteCode (fun i => if i=n then freeCode 0 else boundCode i) (fun i => freeCode (i+1)) e

@[primrec] theorem openCode_primrec : Primrec₂ openCode := by
  exact rewriteCode_primrec (fun n i => if i=n then freeCode 0 else boundCode i)
    (fun _ i => freeCode (i+1)) (by primrec) (by primrec)

theorem openCode_encode {n : Nat} (t : Semiterm ℒₒᵣ Nat (n+1)) :
    openCode n (encode t)=encode (Rew.free t) := by
  apply rewriteCode_encode
  · intro i
    cases i using Fin.lastCases with
    | last => simp
    | cast i => simp [ne_of_lt i.isLt]
  · intro i; simp

/-- Closing a free parameter is the inverse variable rearrangement `Rew.fix`. -/
def fixCode (n e : Nat) : Nat :=
  rewriteCode boundCode (fun i => if i=0 then boundCode n else freeCode (i-1)) e

@[primrec] theorem fixCode_primrec : Primrec₂ fixCode := by
  exact rewriteCode_primrec (fun _ i => boundCode i)
    (fun n i => if i=0 then boundCode n else freeCode (i-1)) (by primrec) (by primrec)

theorem fixCode_encode {n : Nat} (t : Semiterm ℒₒᵣ Nat n) :
    fixCode n (encode t)=encode (Rew.fix t) := by
  apply rewriteCode_encode
  · intro i; simp
  · intro i; cases i <;> simp

/-- Replace free zero and decrement all other free indices, exactly as the
checker rewriting `Rew.rewrite1`; inserted terms are not rewritten again. -/
def rewriteOneCode (u e : Nat) : Nat :=
  rewriteCode boundCode (fun i => if i=0 then u else freeCode (i-1)) e

@[primrec] theorem rewriteOneCode_primrec : Primrec₂ rewriteOneCode := by
  exact rewriteCode_primrec (fun _ i => boundCode i)
    (fun u i => if i=0 then u else freeCode (i-1)) (by primrec) (by primrec)

theorem rewriteOneCode_encode {n : Nat} (u t : Semiterm ℒₒᵣ Nat n) :
    rewriteOneCode (encode u) (encode t)=encode (Rew.rewrite1 u t) := by
  apply rewriteCode_encode
  · intro i; simp [Rew.rewrite1]
  · intro i; cases i <;> simp [Rew.rewrite1]

end PNP.NumericTermOperations
