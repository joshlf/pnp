import PNP.NumericIntuitionisticSyntax
import Foundation.Syntax.Predicate.Rew

/-!
# Primitive Recursive Term Rewriting on Encoded Arithmetic Terms

This module implements simultaneous bound- and free-variable substitution
(`rewriteCode`) directly on Foundation's `Semiterm ℒₒᵣ Nat n` Gödel codes,
proves it primitive recursive via course-of-values recursion
(`rewriteCode_primrec`), and proves agreement (`rewriteCode_encode`) with typed
`Rew ℒₒᵣ Nat n Nat m` applications.

Building on `rewriteCode`, the module supplies primitive recursive numerical
versions of all standard term-level operations used by the formula rewriter and
sequent-rule validator:
- `liftCode` (`Rew.bShiftAdd` / `Rew.bShift`),
- `shiftCode` (`Rew.rewriteMap (· + k)` / `Rew.shift`),
- `qBound` / `qFree` (pushing a rewriting under a quantifier binder, `ω.q`),
- `substParsed` (`Rew.subst` with scope parsing),
- `openCode` (`Rew.free`), `fixCode` (`Rew.fix`), and `rewriteOneCode`
  (`Rew.rewrite1`).

## Scope

`rewriteCode` performs single-pass syntactic replacement (emitted replacement
codes are not traversed again) and returns `0` on invalid outer tags. Scope and
signature checking are handled separately by `rewriteParsed` and downstream
descriptor validators.
-/
namespace PNP.NumericTermOperations
open FFL FFL.FirstOrder Encodable
open scoped FFL.FirstOrder
open NumericIntuitionisticSyntax

/-- Extracts the encoded argument-term list from a decremented function-term
node `d` (outer tag `2`, followed by arity, function symbol, and argument-vector
code). -/
def children (d : Nat) : List Nat := Nat.natToList d.unpair.2.unpair.2.unpair.2

/-- Every argument-term code in `children d` is strictly smaller than `d + 1`,
providing the termination measure for `rewriteCode`. -/
theorem child_lt (d a : Nat) (ha : a∈children d) : a<d+1 := by
  have h := mem_natToList_lt d.unpair.2.unpair.2.unpair.2 a ha
  exact lt_of_lt_of_le h (Nat.le_succ_of_le (le_trans (Nat.unpair_right_le _)
    (le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _))))

/-- Single-pass numerical simultaneous substitution on term codes, applying `b`
to bound-variable indices (tag `0`), `f` to free-variable indices (tag `1`), and
recursing over function arguments (tag `2`). Invalid outer tags map to `0`;
scope validation is deferred to `rewriteParsed`. -/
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

/-- Course-of-values table `[rewriteCode b f 0, ..., rewriteCode b f (e - 1)]`
used solely to express `rewriteCode` by `Primrec.nat_strong_rec`. -/
def table (b f : Nat → Nat) (e : Nat) : List Nat :=
  (List.range e).map (rewriteCode b f)

/-- The course-of-values table `table b f e` has length `e`. -/
@[simp] theorem table_length (b f : Nat → Nat) (e : Nat) : (table b f e).length=e := by simp [table]

/-- Looking up an in-range index `j < e` in `table b f e` returns
`rewriteCode b f j`. -/
theorem table_getD (b f : Nat → Nat) (e j : Nat) (hj : j<e) :
    (table b f e).getD j 0 = rewriteCode b f j := by
  simp [table, List.getD, List.getElem?_map, List.getElem?_range hj]

/-- Course-of-values step function computing `rewriteCode b f T.length` from the
table `T` of all strictly smaller term codes. -/
def step (b f : Nat → Nat) (T : List Nat) : Nat :=
  if T.length=0 then 0 else
    let d := T.length-1
    if d.unpair.1=0 then b d.unpair.2
    else if d.unpair.1=1 then f d.unpair.2
    else if d.unpair.1=2 then
      Nat.pair 2 (Nat.pair d.unpair.2.unpair.1 (Nat.pair d.unpair.2.unpair.2.unpair.1
        (listCode ((children d).map fun a => T.getD a 0)))) + 1
    else 0

/-- `step b f (table b f e)` equals `rewriteCode b f e` for every `e`. -/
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

/-- `children` is primitive recursive. -/
@[primrec] theorem children_primrec : Primrec children := by unfold children; primrec

/-- Whenever the parameter-indexed variable maps `b` and `f` are primitive
recursive, `(a, e) ↦ rewriteCode (b a) (f a) e` is primitive recursive. -/
theorem rewriteCode_primrec {α : Type*} [Primcodable α] (b f : α → Nat → Nat)
    (hb : Primrec₂ b) (hf : Primrec₂ f) : Primrec₂ (fun a e => rewriteCode (b a) (f a) e) := by
  have hs : Primrec₂ (fun a T => step (b a) (f a) T) := by
    unfold step
    primrec
  exact Primrec.nat_strong_rec _ (g := fun a T => some (step (b a) (f a) T))
    (Primrec.option_some.comp hs) fun a e => congrArg some (step_table (b a) (f a) e)

/-- `listCode (List.ofFn v)` coincides with Foundation's vector code
`Matrix.vecToNat v`. -/
@[simp] theorem listCode_ofFn {k : Nat} (v : Fin k → Nat) :
    listCode (List.ofFn v)=Matrix.vecToNat v := by
  induction k with
  | zero => simp [listCode, Matrix.vecToNat]
  | succ k ih => rw [List.ofFn_succ, listCode, ih]; exact (Matrix.encode_succ _ _).symm

/-- `rewriteCode b f` agrees with any typed term rewriting `ω : Rew ℒₒᵣ Nat n Nat m`
whose action on bound variables `#i` and free variables `&x` matches `b` and `f`. -/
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

/-- Scope-checked wrapper around `rewriteCode`: first decodes `e` at scope `n`
via `termEntry`, returning `0` on parse failure and `rewriteCode b f (a - 1) + 1`
on success. -/
def rewriteParsed (n e : Nat) (b f : Nat → Nat) : Nat :=
  let a := termEntry (ζ := Nat) n e
  if a=0 then 0 else rewriteCode b f (a-1)+1

/-- `rewriteParsed` is primitive recursive whenever its scope, input code, and
variable maps depend primitive recursively on `a : α`. -/
theorem rewriteParsed_primrec {α : Type*} [Primcodable α]
    (n e : α → Nat) (b f : α → Nat → Nat)
    (hn : Primrec n) (he : Primrec e) (hb : Primrec₂ b) (hf : Primrec₂ f) :
    Primrec fun a => rewriteParsed (n a) (e a) (b a) (f a) := by
  have ht := (primrec_termEntry (ζ := Nat)).comp hn he
  have hr := (rewriteCode_primrec b f hb hf).comp Primrec.id
    (Primrec.nat_sub.comp ht (Primrec.const 1))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (Primrec.const 0)
    (Primrec.nat_add.comp hr (Primrec.const 1))

/-- `rewriteParsed n e b f` computes the encoded `Option` obtained by decoding
`e` at scope `n` and mapping the typed rewriting `ω`. -/
theorem rewriteParsed_eq {n m : Nat} (ω : Rew ℒₒᵣ Nat n Nat m) (b f : Nat → Nat)
    (hb : ∀ i : Fin n, b i=encode (ω #i))
    (hf : ∀ x : Nat, f x=encode (ω &x)) (e : Nat) :
    rewriteParsed n e b f=encode ((decode e : Option (Semiterm ℒₒᵣ Nat n)).map ω) := by
  cases he : (decode e : Option (Semiterm ℒₒᵣ Nat n)) with
  | none => simp [rewriteParsed, termEntry, he]
  | some t => simp [rewriteParsed, termEntry, he, rewriteCode_encode ω b f hb hf t]

/-- Numerical code of bound variable `#i` in Foundation's `Semiterm` encoding. -/
def boundCode (i : Nat) : Nat := Nat.pair 0 i+1

/-- Numerical code of free variable `&i` in Foundation's `Semiterm` encoding. -/
def freeCode (i : Nat) : Nat := Nat.pair 1 i+1

/-- `boundCode` is primitive recursive. -/
@[primrec] theorem boundCode_primrec : Primrec boundCode := Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id)

/-- `freeCode` is primitive recursive. -/
@[primrec] theorem freeCode_primrec : Primrec freeCode := Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 1) Primrec.id)

/-- Encoding bound variable `#i` produces `boundCode i`. -/
@[simp] theorem encode_bound {n : Nat} (i : Fin n) :
    encode (#i : Semiterm ℒₒᵣ Nat n)=boundCode i := rfl

/-- Encoding free variable `&i` produces `freeCode i`. -/
@[simp] theorem encode_free {n : Nat} (i : Nat) :
    encode (&i : Semiterm ℒₒᵣ Nat n)=freeCode i := rfl

/-- Adds `k` to every bound-variable index in term code `e`, leaving free
variables unchanged. -/
def liftCode (k e : Nat) : Nat := rewriteCode (fun i => boundCode (i+k)) freeCode e

/-- Adds `k` to every free-variable index in term code `e`, leaving bound
variables unchanged. -/
def shiftCode (k e : Nat) : Nat := rewriteCode boundCode (fun i => freeCode (i+k)) e

/-- `liftCode` is primitive recursive. -/
@[primrec] theorem liftCode_primrec : Primrec₂ liftCode := by
  exact rewriteCode_primrec (fun k i => boundCode (i+k)) (fun _ i => freeCode i) (by primrec) (by primrec)

/-- `shiftCode` is primitive recursive. -/
@[primrec] theorem shiftCode_primrec : Primrec₂ shiftCode := by
  exact rewriteCode_primrec (fun _ i => boundCode i) (fun k i => freeCode (i+k)) (by primrec) (by primrec)

/-- `liftCode k` agrees with `Rew.bShiftAdd k` on encoded terms. -/
theorem liftCode_encode {n : Nat} (k : Nat) (t : Semiterm ℒₒᵣ Nat n) :
    liftCode k (encode t)=encode (Rew.bShiftAdd k t) := by
  apply rewriteCode_encode
  · intro i; simp
  · intro i; simp

/-- `liftCode 1` agrees with `Rew.bShift` on encoded terms. -/
theorem liftCode_one_encode {n : Nat} (t : Semiterm ℒₒᵣ Nat n) :
    liftCode 1 (encode t)=encode (Rew.bShift t) := by
  apply rewriteCode_encode
  · intro i; simp
  · intro i; simp

/-- `shiftCode k` agrees with `Rew.rewriteMap (· + k)` on encoded terms. -/
theorem shiftCode_encode {n : Nat} (k : Nat) (t : Semiterm ℒₒᵣ Nat n) :
    shiftCode k (encode t)=encode (Rew.rewriteMap (fun i => i+k) t) := by
  apply rewriteCode_encode
  · intro i; simp
  · intro i; simp

/-- `shiftCode 1` agrees with `Rew.shift` on encoded terms. -/
theorem shiftCode_one_encode {n : Nat} (t : Semiterm ℒₒᵣ Nat n) :
    shiftCode 1 (encode t)=encode (Rew.shift t) := by
  apply rewriteCode_encode
  · intro i; simp
  · intro i; simp

/-- Updates a bound-variable replacement map `b` when descending under one
quantifier binder: `#0` stays `#0`, and `#(i + 1)` maps to `liftCode 1 (b i)`. -/
def qBound (b : Nat → Nat) (i : Nat) : Nat :=
  if i=0 then boundCode 0 else liftCode 1 (b (i-1))

/-- Updates a free-variable replacement map `f` when descending under one
quantifier binder by lifting all bound variables in `f i` by `1`. -/
def qFree (f : Nat → Nat) (i : Nat) : Nat := liftCode 1 (f i)

/-- `qBound` preserves primitive recursiveness of parameterized bound maps. -/
theorem qBound_primrec {α : Type*} [Primcodable α] (b : α → Nat → Nat)
    (hb : Primrec₂ b) : Primrec₂ (fun a i => qBound (b a) i) := by unfold qBound; primrec

/-- `qFree` preserves primitive recursiveness of parameterized free maps. -/
theorem qFree_primrec {α : Type*} [Primcodable α] (f : α → Nat → Nat)
    (hf : Primrec₂ f) : Primrec₂ (fun a i => qFree (f a) i) := by unfold qFree; primrec

/-- `qBound b` presents the bound-variable action of `ω.q` whenever `b` presents
`ω`. -/
theorem qBound_correct {n m : Nat} (ω : Rew ℒₒᵣ Nat n Nat m) (b : Nat → Nat)
    (hb : ∀ i : Fin n, b i=encode (ω #i)) (i : Fin (n+1)) :
    qBound b i=encode (ω.q #i) := by
  cases i using Fin.cases with
  | zero => simp [qBound]
  | succ i => simp [qBound, hb, liftCode_one_encode]

/-- `qFree f` presents the free-variable action of `ω.q` whenever `f` presents
`ω`. -/
theorem qFree_correct {n m : Nat} (ω : Rew ℒₒᵣ Nat n Nat m) (f : Nat → Nat)
    (hf : ∀ i : Nat, f i=encode (ω &i)) (i : Nat) :
    qFree f i=encode (ω.q &i) := by simp [qFree, hf, liftCode_one_encode]

/-- Applying `rewriteCode (qBound b) (qFree f)` to an encoded term agrees with
applying the binder-lifted rewriting `ω.q`. -/
theorem rewriteCode_q_encode {n m : Nat} (ω : Rew ℒₒᵣ Nat n Nat m) (b f : Nat → Nat)
    (hb : ∀ i : Fin n, b i=encode (ω #i))
    (hf : ∀ x : Nat, f x=encode (ω &x)) (t : Semiterm ℒₒᵣ Nat (n+1)) :
    rewriteCode (qBound b) (qFree f) (encode t)=encode (ω.q t) :=
  rewriteCode_encode ω.q (qBound b) (qFree f) (qBound_correct ω b hb) (qFree_correct ω f hf) t

/-- Scope-checked simultaneous bound-variable substitution taking replacement
term codes from list `v`, following the parser convention (`0` on failure). -/
def substParsed (n : Nat) (v : List Nat) (e : Nat) : Nat :=
  rewriteParsed n e (fun i => v.getD i 0) freeCode

/-- `substParsed` is primitive recursive in `(n, v, e)`. -/
theorem substParsed_primrec : Primrec fun a : Nat × List Nat × Nat =>
    substParsed a.1 a.2.1 a.2.2 := by
  apply rewriteParsed_primrec <;> primrec

/-- `substParsed n (List.ofFn (encode ∘ v)) e` agrees with decoding `e` at
scope `n` and applying `Rew.subst v`. -/
theorem substParsed_eq {n m : Nat} (v : Fin n → Semiterm ℒₒᵣ Nat m) (e : Nat) :
    substParsed n (List.ofFn (fun i => encode (v i))) e =
      encode ((decode e : Option (Semiterm ℒₒᵣ Nat n)).map (Rew.subst v)) := by
  apply rewriteParsed_eq
  · intro i
    simp [List.getD, i.isLt]
  · intro i; simp

/-- Numerical version of `Rew.free` at scope `n + 1`: replaces the outermost
bound index `n` with free variable `&0` and shifts existing free variables up by
`1`. -/
def openCode (n e : Nat) : Nat :=
  rewriteCode (fun i => if i=n then freeCode 0 else boundCode i) (fun i => freeCode (i+1)) e

/-- `openCode` is primitive recursive. -/
@[primrec] theorem openCode_primrec : Primrec₂ openCode := by
  exact rewriteCode_primrec (fun n i => if i=n then freeCode 0 else boundCode i)
    (fun _ i => freeCode (i+1)) (by primrec) (by primrec)

/-- `openCode n` agrees with `Rew.free` on encoded terms of scope `n + 1`. -/
theorem openCode_encode {n : Nat} (t : Semiterm ℒₒᵣ Nat (n+1)) :
    openCode n (encode t)=encode (Rew.free t) := by
  apply rewriteCode_encode
  · intro i
    cases i using Fin.lastCases with
    | last => simp
    | cast i => simp [ne_of_lt i.isLt]
  · intro i; simp

/-- Numerical version of `Rew.fix` at scope `n`: binds free variable `&0` to
bound index `n` and decrements all positive free-variable indices by `1`. -/
def fixCode (n e : Nat) : Nat :=
  rewriteCode boundCode (fun i => if i=0 then boundCode n else freeCode (i-1)) e

/-- `fixCode` is primitive recursive. -/
@[primrec] theorem fixCode_primrec : Primrec₂ fixCode := by
  exact rewriteCode_primrec (fun _ i => boundCode i)
    (fun n i => if i=0 then boundCode n else freeCode (i-1)) (by primrec) (by primrec)

/-- `fixCode n` agrees with `Rew.fix` on encoded terms of scope `n`. -/
theorem fixCode_encode {n : Nat} (t : Semiterm ℒₒᵣ Nat n) :
    fixCode n (encode t)=encode (Rew.fix t) := by
  apply rewriteCode_encode
  · intro i; simp
  · intro i; cases i <;> simp

/-- Numerical version of `Rew.rewrite1 u`: substitutes term code `u` for free
variable `&0` and decrements all other free-variable indices by `1`, without
re-traversing `u`. -/
def rewriteOneCode (u e : Nat) : Nat :=
  rewriteCode boundCode (fun i => if i=0 then u else freeCode (i-1)) e

/-- `rewriteOneCode` is primitive recursive. -/
@[primrec] theorem rewriteOneCode_primrec : Primrec₂ rewriteOneCode := by
  exact rewriteCode_primrec (fun _ i => boundCode i)
    (fun u i => if i=0 then u else freeCode (i-1)) (by primrec) (by primrec)

/-- `rewriteOneCode (encode u)` agrees with `Rew.rewrite1 u` on encoded terms. -/
theorem rewriteOneCode_encode {n : Nat} (u t : Semiterm ℒₒᵣ Nat n) :
    rewriteOneCode (encode u) (encode t)=encode (Rew.rewrite1 u t) := by
  apply rewriteCode_encode
  · intro i; simp [Rew.rewrite1]
  · intro i; cases i <;> simp [Rew.rewrite1]

end PNP.NumericTermOperations
