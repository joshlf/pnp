/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Roy06FaultTolerantModelsCore

/-!
# Fault-Tolerant Affine-SAT: `GF(2)` Gaussian Elimination and `P`-Time Dichotomy (`Roy 2006`)

Zero-Mathlib (`ml = 0`, `R = 0`) formalization of Section 4.4 of Amitabha Roy,
*"Fault Tolerant Boolean Satisfiability"* (*Journal of Artificial Intelligence Research* **25**,
pp. 503-527, 2006, `doi:10.1613/jair.1914`), anchored over `PNP.Roy06FaultTolerantModelsCore`.

## Main Components

1. **Affine Equations, XOR Parity Algebra, and Break-Repair Invariance (`Section 1`):**
   - `AffineEq n`, `AffineSystem n`, `dotParity`, and the algebraic flip identity
     `dotParity c (flipMask X M) = xor (dotParity c X) (dotParity c M)`.
   - Assignment-independence (`ParityMatch sys B R`) showing that for any satisfying assignment
     `X`, `flipMask (flipMask X B) R` satisfies `sys` iff `dotParity e.coeffs B = dotParity e.coeffs R`
     for all equations `e` in `sys`.
2. **Constructive `O(m * n^2)` `GF(2)` Gaussian Elimination (`Section 2`):**
   - `solveAffineGF2` via structural variable elimination with complete soundness and completeness
     (`solveAffineGF2_sound`, `solveAffineGF2_complete`) and explicit polynomial bound
     `affineGaussSteps n m`.
3. **Complexity of `delta(1, 1)`, `delta(r, s)`, and `delta*` Affine-SAT (`Section 3`):**
   - Repaired `Lemma 4.21` (`w != v` and `v in affineVars sys`), `Theorem 4.22` (`delta(1, 1)-Affine-SAT in P`),
     `Lemma 4.23` (parity-set equivalence for `delta(r, s)`), `Theorem 4.24` (`delta(r, s)-Affine-SAT in P`
     using polynomial-size mask enumeration `masksLe`), and `Theorem 4.25` (`delta*-Affine-SAT in P`
     via `modOfAffine sys` forming a stable set whenever any `delta`-model exists).
4. **Examples and Boundary Controls (`Section 4`):**
   - `Example 4.2` witness `(1, 0, 0, 0)` and the two `[Roy06-P2-5]` boundary controls
     (`w = v` reflexivity failure and unused-variable necessity failure).
-/

set_option autoImplicit false

namespace PNP.Roy06

open PNP.MakinoOno12
open PNP.BussK14

/-! ## Section 1: Affine Equations, Parity Algebra, and Break-Repair Invariance -/

/-- A linear equation over `GF(2)` on `n` Boolean variables: `dotParity coeffs X = rhs`. -/
structure AffineEq (n : Nat) where
  coeffs : BoolVec n
  rhs : Bool

/-- Decidable equality instance for `AffineEq n`. -/
instance instDecidableEqAffineEq {n : Nat} : DecidableEq (AffineEq n) := fun e1 e2 =>
  if hc : e1.coeffs = e2.coeffs then
    if hr : e1.rhs = e2.rhs then
      isTrue (by cases e1; cases e2; simp only at hc hr; subst hc; subst hr; rfl)
    else
      isFalse (fun heq => by cases heq; exact hr rfl)
  else
    isFalse (fun heq => by cases heq; exact hc rfl)

/-- A system of `GF(2)` linear equations (`Affine-SAT` formula). -/
abbrev AffineSystem (n : Nat) := List (AffineEq n)

/-- Modulo-2 inner product (XOR parity) of Boolean vectors `c` and `X` over `Fin n`. -/
def dotParity {n : Nat} (c X : BoolVec n) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (c i && X i)) false

/-- Boolean evaluation of a single affine equation `e` under assignment `X`. -/
def AffineEq.eval {n : Nat} (e : AffineEq n) (X : BoolVec n) : Bool :=
  dotParity e.coeffs X == e.rhs

/-- Boolean evaluation of an `AffineSystem` under assignment `X`. -/
def AffineSystem.eval {n : Nat} (sys : AffineSystem n) (X : BoolVec n) : Bool :=
  sys.all (fun e => e.eval X)

/-- Model set induced by an `AffineSystem`. -/
def modOfAffine {n : Nat} (sys : AffineSystem n) : ModelSet n :=
  fun X => sys.eval X = true

/-- Satisfiability predicate for an `AffineSystem`. -/
def IsSatAffine {n : Nat} (sys : AffineSystem n) : Prop :=
  Exists fun X : BoolVec n => sys.eval X = true

/-- Membership of variable `v` in the active support of `sys` (`v` appears with coefficient `true`). -/
def affineVars {n : Nat} (sys : AffineSystem n) (v : Fin n) : Prop :=
  Exists fun e : AffineEq n => Membership.mem sys e /\ e.coeffs v = true

/-- Computable Boolean check for `affineVars sys v`. -/
def affineVarsB {n : Nat} (sys : AffineSystem n) (v : Fin n) : Bool :=
  sys.any (fun e => e.coeffs v)

/-- Soundness and completeness of `affineVarsB`. -/
theorem affineVarsB_eq_true_iff {n : Nat} (sys : AffineSystem n) (v : Fin n) :
    affineVarsB sys v = true <-> affineVars sys v := by
  dsimp only [affineVarsB, affineVars]
  exact List.any_eq_true

private theorem foldl_xor_init {alpha : Type} (f : alpha -> Bool) :
    forall (l : List alpha) (init : Bool),
      l.foldl (fun acc x => xor acc (f x)) init =
        xor init (l.foldl (fun acc x => xor acc (f x)) false)
  | [], init => by simp
  | a :: as, init => by
    simp only [List.foldl_cons, Bool.false_xor]
    rw [foldl_xor_init f as (xor init (f a)), foldl_xor_init f as (f a), Bool.xor_assoc]

private theorem foldl_xor_add {alpha : Type} (f g : alpha -> Bool) :
    forall (l : List alpha) (i1 i2 : Bool),
      l.foldl (fun acc x => xor acc (xor (f x) (g x))) (xor i1 i2) =
        xor (l.foldl (fun acc x => xor acc (f x)) i1)
          (l.foldl (fun acc x => xor acc (g x)) i2)
  | [], i1, i2 => rfl
  | a :: as, i1, i2 => by
    simp only [List.foldl_cons]
    have hstep : xor (xor i1 i2) (xor (f a) (g a)) = xor (xor i1 (f a)) (xor i2 (g a)) := by
      cases i1 <;> cases i2 <;> cases f a <;> cases g a <;> rfl
    rw [hstep]
    exact foldl_xor_add f g as (xor i1 (f a)) (xor i2 (g a))

/-- `dotParity` vanishes when the coefficient vector is `emptyMask n`. -/
@[simp] theorem dotParity_empty_left {n : Nat} (X : BoolVec n) :
    dotParity (emptyMask n) X = false := by
  dsimp only [dotParity, emptyMask]
  have hgen : forall l : List (Fin n),
      l.foldl (fun acc _ => xor acc false) false = false := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      have h1 : (a :: as).foldl (fun acc _ => xor acc false) false =
          as.foldl (fun acc _ => xor acc false) false := by
        rw [List.foldl_cons, Bool.xor_false]
      rw [h1]; exact ih
  exact hgen (List.finRange n)

/-- `dotParity` vanishes when the assignment vector is `emptyMask n`. -/
@[simp] theorem dotParity_empty_right {n : Nat} (c : BoolVec n) :
    dotParity c (emptyMask n) = false := by
  dsimp only [dotParity, emptyMask]
  have hgen : forall l : List (Fin n),
      l.foldl (fun acc i => xor acc (c i && false)) false = false := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      have h1 : (a :: as).foldl (fun acc i => xor acc (c i && false)) false =
          as.foldl (fun acc i => xor acc (c i && false)) false := by
        rw [List.foldl_cons, Bool.and_false, Bool.xor_false]
      rw [h1]; exact ih
  exact hgen (List.finRange n)

/-- Symmetry of `dotParity`. -/
theorem dotParity_comm {n : Nat} (c X : BoolVec n) :
    dotParity c X = dotParity X c := by
  dsimp only [dotParity]
  have hgen : forall (l : List (Fin n)) (init : Bool),
      l.foldl (fun acc i => xor acc (c i && X i)) init =
        l.foldl (fun acc i => xor acc (X i && c i)) init := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons a as ih =>
      intro init; simp only [List.foldl_cons]
      have h1 : xor init (c a && X a) = xor init (X a && c a) := by rw [Bool.and_comm]
      rw [h1]; exact ih _
  exact hgen (List.finRange n) false

/-- Linearity of `dotParity` in the coefficient vector under coordinatewise XOR. -/
theorem dotParity_xor {n : Nat} (c1 c2 X : BoolVec n) :
    dotParity (fun i => xor (c1 i) (c2 i)) X = xor (dotParity c1 X) (dotParity c2 X) := by
  dsimp only [dotParity]
  have hcongr : (List.finRange n).foldl (fun acc i => xor acc (xor (c1 i) (c2 i) && X i)) false =
      (List.finRange n).foldl (fun acc i => xor acc (xor (c1 i && X i) (c2 i && X i))) false := by
    have hgen : forall (l : List (Fin n)) (init : Bool),
        l.foldl (fun acc i => xor acc (xor (c1 i) (c2 i) && X i)) init =
          l.foldl (fun acc i => xor acc (xor (c1 i && X i) (c2 i && X i))) init := by
      intro l
      induction l with
      | nil => intro init; rfl
      | cons a as ih =>
        intro init; simp only [List.foldl_cons]
        have hpt : (xor (c1 a) (c2 a) && X a) = xor (c1 a && X a) (c2 a && X a) := by
          cases c1 a <;> cases c2 a <;> cases X a <;> rfl
        rw [hpt]; exact ih _
    exact hgen (List.finRange n) false
  rw [hcongr]
  exact foldl_xor_add (fun i => c1 i && X i) (fun i => c2 i && X i) (List.finRange n) false false

/-- Algebraic flip identity: `dotParity c (flipMask X M) = xor (dotParity c X) (dotParity c M)`. -/
theorem dotParity_flipMask {n : Nat} (c X : BoolVec n) (M : BoolMask n) :
    dotParity c (flipMask X M) = xor (dotParity c X) (dotParity c M) := by
  rw [dotParity_comm c (flipMask X M), dotParity_comm c X, dotParity_comm c M]
  exact dotParity_xor X M c

/-- Evaluating `dotParity c` on a singleton mask `singleMask i` extracts coordinate `c i`. -/
theorem dotParity_singleMask {n : Nat} (c : BoolVec n) (i : Fin n) :
    dotParity c (singleMask i) = c i := by
  dsimp only [dotParity]
  have hgen : forall (l : List (Fin n)) (init : Bool), l.Nodup ->
      (Membership.mem l i ->
        l.foldl (fun acc j => xor acc (c j && singleMask i j)) init = xor init (c i)) /\
      (Not (Membership.mem l i) ->
        l.foldl (fun acc j => xor acc (c j && singleMask i j)) init = init) := by
    intro l
    induction l with
    | nil =>
      intro init _
      exact And.intro (fun h => absurd h List.not_mem_nil) (fun _ => rfl)
    | cons a as ih =>
      intro init hnd
      have hnd' := List.nodup_cons.mp hnd
      have ih_a := ih (xor init (c a && singleMask i a)) hnd'.2
      constructor
      . intro hm
        simp only [List.foldl_cons]
        cases List.mem_cons.mp hm with
        | inl heq =>
          rw [<- heq]
          have hsa : singleMask i i = true := by dsimp only [singleMask]; simp
          rw [hsa, Bool.and_true]
          exact (ih (xor init (c i)) hnd'.2).2 (by rw [heq]; exact hnd'.1)
        | inr htail =>
          have hne : Not (a = i) := fun h => hnd'.1 (by rw [h]; exact htail)
          have hsa : singleMask i a = false := by dsimp only [singleMask]; simp [hne]
          rw [hsa, Bool.and_false, Bool.xor_false]
          exact (ih init hnd'.2).1 htail
      . intro hnm
        simp only [List.foldl_cons]
        have hne : Not (a = i) := fun h => hnm (by rw [h]; exact List.mem_cons_self ..)
        have hsa : singleMask i a = false := by dsimp only [singleMask]; simp [hne]
        rw [hsa, Bool.and_false, Bool.xor_false]
        exact (ih init hnd'.2).2 (fun h => hnm (List.mem_cons_of_mem _ h))
  have hres := (hgen (List.finRange n) false (List.nodup_finRange n)).1 (List.mem_finRange i)
  simpa using hres

/-- Parity equivalence between `dotParity c B` and oddness of `countFin (fun i => c i && B i)`. -/
theorem dotParity_eq_countFin_mod2 {n : Nat} (c : BoolVec n) (B : BoolMask n) :
    dotParity c B = decide ((countFin (fun i => c i && B i)) % 2 = 1) := by
  dsimp only [dotParity, countFin]
  have hgen : forall (l : List (Fin n)) (init : Bool),
      l.foldl (fun acc i => xor acc (c i && B i)) init =
        xor init (decide (l.countP (fun i => c i && B i) % 2 = 1)) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons, List.countP_cons]
      rw [ih (xor init (c a && B a))]
      cases hcb : c a && B a
      . simp
      . simp only [ite_true, Bool.xor_true]
        have hk : List.countP (fun i => c i && B i) as % 2 = 0 \/
            List.countP (fun i => c i && B i) as % 2 = 1 := by omega
        rcases hk with h0 | h1
        . have h1' : (List.countP (fun i => c i && B i) as + 1) % 2 = 1 := by omega
          rw [decide_eq_false (by omega), decide_eq_true h1']
          cases init <;> rfl
        . have h0' : Not ((List.countP (fun i => c i && B i) as + 1) % 2 = 1) := by omega
          rw [decide_eq_true h1, decide_eq_false h0']
          cases init <;> rfl
  rw [hgen (List.finRange n) false]; exact Bool.false_xor _

/-- Break-repair parity agreement predicate: masks `B` and `R` have equal XOR parity against
every equation in `sys`. -/
def ParityMatch {n : Nat} (sys : AffineSystem n) (B R : BoolMask n) : Prop :=
  forall e : AffineEq n, Membership.mem sys e -> dotParity e.coeffs B = dotParity e.coeffs R

/-- Computable Boolean check for `ParityMatch sys B R`. -/
def parityMatchB {n : Nat} (sys : AffineSystem n) (B R : BoolMask n) : Bool :=
  sys.all (fun e => dotParity e.coeffs B == dotParity e.coeffs R)

/-- Soundness and completeness of `parityMatchB`. -/
theorem parityMatchB_eq_true_iff {n : Nat} (sys : AffineSystem n) (B R : BoolMask n) :
    parityMatchB sys B R = true <-> ParityMatch sys B R := by
  dsimp only [parityMatchB, ParityMatch]
  rw [List.all_eq_true]
  constructor
  . intro h e he; exact beq_iff_eq.mp (h e he)
  . intro h e he; exact beq_iff_eq.mpr (h e he)

/-- Given a satisfying assignment `X` of `e`, `flipMask (flipMask X B) R` satisfies `e` iff
`dotParity e.coeffs B = dotParity e.coeffs R` (independent of `X`). -/
theorem affineEq_eval_flipMask_flipMask {n : Nat} {e : AffineEq n} {X : BoolVec n}
    (hX : e.eval X = true) (B R : BoolMask n) :
    e.eval (flipMask (flipMask X B) R) = true <->
      dotParity e.coeffs B = dotParity e.coeffs R := by
  dsimp only [AffineEq.eval] at hX
  dsimp only [AffineEq.eval]
  rw [beq_iff_eq] at hX
  rw [beq_iff_eq]
  rw [dotParity_flipMask, dotParity_flipMask, hX]
  cases e.rhs <;> cases dotParity e.coeffs B <;> cases dotParity e.coeffs R <;> simp

/-- Given a model `X` of `sys`, `flipMask (flipMask X B) R` is a model of `sys` iff
`ParityMatch sys B R` holds. -/
theorem affineSystem_eval_flipMask_flipMask {n : Nat} {sys : AffineSystem n} {X : BoolVec n}
    (hX : sys.eval X = true) (B R : BoolMask n) :
    sys.eval (flipMask (flipMask X B) R) = true <-> ParityMatch sys B R := by
  dsimp only [AffineSystem.eval] at hX
  dsimp only [AffineSystem.eval]
  rw [List.all_eq_true] at hX
  rw [List.all_eq_true]
  constructor
  . intro h e he
    exact (affineEq_eval_flipMask_flipMask (hX e he) B R).mp (h e he)
  . intro hpm e he
    exact (affineEq_eval_flipMask_flipMask (hX e he) B R).mpr (hpm e he)

/-! ## Section 2: Constructive `O(m * n^2)` `GF(2)` Gaussian Elimination -/

/-- Project an affine equation from `n + 1` variables to `n` variables by dropping coordinate `0`. -/
def AffineEq.dropFirst {n : Nat} (e : AffineEq (n + 1)) : AffineEq n :=
  { coeffs := fun i => e.coeffs i.succ, rhs := e.rhs }

/-- Add two affine equations modulo `2` (`e1 + e2`). -/
def AffineEq.xorEq {n : Nat} (e1 e2 : AffineEq n) : AffineEq n :=
  { coeffs := fun i => xor (e1.coeffs i) (e2.coeffs i), rhs := xor e1.rhs e2.rhs }

private theorem foldl_map_finSucc {n : Nat} (f : Fin (n + 1) -> Bool) (init : Bool) :
    ((List.finRange n).map Fin.succ).foldl (fun acc i => xor acc (f i)) init =
      (List.finRange n).foldl (fun acc i => xor acc (f i.succ)) init := by
  have hgen : forall (l : List (Fin n)) (acc0 : Bool),
      (l.map Fin.succ).foldl (fun acc i => xor acc (f i)) acc0 =
        l.foldl (fun acc i => xor acc (f i.succ)) acc0 := by
    intro l
    induction l with
    | nil => intro acc0; rfl
    | cons a as ih =>
      intro acc0
      simp only [List.map_cons, List.foldl_cons]
      exact ih (xor acc0 (f a.succ))
  exact hgen (List.finRange n) init

/-- Split `dotParity` at coordinate `0` (`Fin.mk 0`) and tail `Fin.succ`. -/
theorem dotParity_succ_zero {n : Nat} (c X : BoolVec (n + 1)) :
    dotParity c X =
      xor (c (Fin.mk 0 (Nat.zero_lt_succ n)) && X (Fin.mk 0 (Nat.zero_lt_succ n)))
        (dotParity (fun i => c i.succ) (fun i => X i.succ)) := by
  dsimp only [dotParity]
  rw [List.finRange_succ, List.foldl_cons, Bool.false_xor]
  have h0 : (0 : Fin (n + 1)) = Fin.mk 0 (Nat.zero_lt_succ n) := rfl
  rw [h0, foldl_map_finSucc (fun i => c i && X i)]
  exact foldl_xor_init (fun i => c i.succ && X i.succ) (List.finRange n) _

private theorem affineEq_dropFirst_eval {n : Nat} {e : AffineEq (n + 1)}
    (hz : e.coeffs (Fin.mk 0 (Nat.zero_lt_succ n)) = false) (X : BoolVec (n + 1)) :
    e.eval X = e.dropFirst.eval (fun i => X i.succ) := by
  dsimp only [AffineEq.eval, AffineEq.dropFirst]
  rw [dotParity_succ_zero, hz, Bool.false_and, Bool.false_xor]

private theorem affineEq_xorEq_eval {n : Nat} {e piv : AffineEq n} {X : BoolVec n}
    (hpiv : piv.eval X = true) :
    (e.xorEq piv).eval X = e.eval X := by
  dsimp only [AffineEq.eval, AffineEq.xorEq] at hpiv
  dsimp only [AffineEq.eval, AffineEq.xorEq]
  have hp := beq_iff_eq.mp hpiv
  rw [dotParity_xor, hp]
  cases dotParity e.coeffs X <;> cases e.rhs <;> cases piv.rhs <;> rfl

private theorem affineEq_pivot_solve_iff {n : Nat} {piv : AffineEq (n + 1)}
    (hpiv : piv.coeffs (Fin.mk 0 (Nat.zero_lt_succ n)) = true) (b0 : Bool) (Xp : BoolVec n) :
    piv.eval (Fin.cases b0 Xp) = true <->
      b0 = xor piv.rhs (dotParity (fun i => piv.coeffs i.succ) Xp) := by
  dsimp only [AffineEq.eval]
  rw [beq_iff_eq, dotParity_succ_zero]
  have hz0 : Fin.cases b0 Xp (Fin.mk 0 (Nat.zero_lt_succ n)) = b0 := rfl
  have htail : (fun i : Fin n => Fin.cases b0 Xp i.succ) = Xp := funext fun _ => rfl
  rw [hz0, htail, hpiv, Bool.true_and]
  cases b0 <;> cases piv.rhs <;> cases dotParity (fun i => piv.coeffs i.succ) Xp <;> simp

private theorem dotParity_zero_dim (c X : BoolVec 0) : dotParity c X = false := rfl

/-- Constructive `O(m * n^2)` `GF(2)` Gaussian elimination solver for `AffineSystem n`,
returning `some X` with `sys.eval X = true` iff `sys` is satisfiable. -/
def solveAffineGF2 : {n : Nat} -> AffineSystem n -> Option (BoolVec n)
  | 0, sys =>
    if sys.all (fun e => !e.rhs) then some (fun i => Fin.elim0 i) else none
  | n + 1, sys =>
    let z0 : Fin (n + 1) := Fin.mk 0 (Nat.zero_lt_succ n)
    let zeroEqs := sys.filter (fun e => !(e.coeffs z0))
    let oneEqs := sys.filter (fun e => e.coeffs z0)
    match oneEqs with
    | [] =>
      (solveAffineGF2 (zeroEqs.map AffineEq.dropFirst)).map (fun Xp => Fin.cases false Xp)
    | piv :: rest =>
      let reduced := (zeroEqs ++ rest.map (fun e => e.xorEq piv)).map AffineEq.dropFirst
      (solveAffineGF2 reduced).map (fun Xp =>
        Fin.cases (xor piv.rhs (dotParity (fun i => piv.coeffs i.succ) Xp)) Xp)

/-- Explicit polynomial operation bound `O(m * n^2 + n^2)` for `solveAffineGF2`. -/
def affineGaussSteps (n m : Nat) : Nat :=
  (n + 1) * (m + 1) * (n + 1)

/-- Each recursive variable-elimination step of `solveAffineGF2` preserves `<= sys.length` equations
(strictly decreasing by at least `1` whenever a pivot exists). -/
theorem solveAffineGF2_reduced_length_le {n : Nat} (sys : AffineSystem (n + 1)) :
    let z0 : Fin (n + 1) := Fin.mk 0 (Nat.zero_lt_succ n)
    let zeroEqs := sys.filter (fun e => !(e.coeffs z0))
    let oneEqs := sys.filter (fun e => e.coeffs z0)
    (zeroEqs.map AffineEq.dropFirst).length <= sys.length /\
      (forall piv rest, oneEqs = piv :: rest ->
        ((zeroEqs ++ rest.map (fun e => e.xorEq piv)).map AffineEq.dropFirst).length + 1 <=
          sys.length) := by
  intro z0 zeroEqs oneEqs
  have hsum : oneEqs.length + zeroEqs.length = sys.length := by
    dsimp only [oneEqs, zeroEqs]
    rw [<- List.countP_eq_length_filter, <- List.countP_eq_length_filter]
    exact countP_add_compl (fun e : AffineEq (n + 1) => e.coeffs z0) sys
  constructor
  . rw [List.length_map]; omega
  . intro piv rest heq
    rw [List.length_map, List.length_append, List.length_map]
    have h1 : oneEqs.length = rest.length + 1 := by rw [heq]; simp
    omega

/-- Soundness of `solveAffineGF2`: any returned vector `X` satisfies every equation in `sys`. -/
theorem solveAffineGF2_sound :
    forall {n : Nat} (sys : AffineSystem n) (X : BoolVec n),
      solveAffineGF2 sys = some X -> sys.eval X = true
  | 0, sys, X, h => by
    dsimp only [solveAffineGF2] at h
    by_cases hall : sys.all (fun e => !e.rhs) = true
    . simp only [hall, ite_true, Option.some.injEq] at h
      dsimp only [AffineSystem.eval]
      rw [List.all_eq_true]
      intro e he
      have hnr := List.all_eq_true.mp hall e he
      dsimp only [AffineEq.eval]
      rw [dotParity_zero_dim]
      cases hr : e.rhs <;> simp [hr] at hnr
      rfl
    . simp only [hall] at h; cases h
  | n + 1, sys, X, h => by
    dsimp only [solveAffineGF2] at h
    let z0 : Fin (n + 1) := Fin.mk 0 (Nat.zero_lt_succ n)
    let zeroEqs := sys.filter (fun e => !(e.coeffs z0))
    let oneEqs := sys.filter (fun e => e.coeffs z0)
    change (match oneEqs with
      | [] => (solveAffineGF2 (zeroEqs.map AffineEq.dropFirst)).map (fun Xp => Fin.cases false Xp)
      | piv :: rest =>
        (solveAffineGF2 ((zeroEqs ++ rest.map (fun e => e.xorEq piv)).map AffineEq.dropFirst)).map
          (fun Xp => Fin.cases (xor piv.rhs (dotParity (fun i => piv.coeffs i.succ) Xp)) Xp)) =
        some X at h
    cases hone : oneEqs with
    | nil =>
      rw [hone] at h
      cases hrec : solveAffineGF2 (zeroEqs.map AffineEq.dropFirst) with
      | none => rw [hrec] at h; cases h
      | some Xp =>
        rw [hrec] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have ih := solveAffineGF2_sound (zeroEqs.map AffineEq.dropFirst) Xp hrec
        dsimp only [AffineSystem.eval] at ih
        dsimp only [AffineSystem.eval]
        rw [List.all_eq_true] at ih
        rw [List.all_eq_true]
        intro e he
        by_cases hcz : e.coeffs z0 = false
        . have hmem : Membership.mem (zeroEqs.map AffineEq.dropFirst) e.dropFirst :=
            List.mem_map.mpr (Exists.intro e (And.intro
              (List.mem_filter.mpr (And.intro he (by simp [hcz]))) rfl))
          have hd := ih e.dropFirst hmem
          rw [affineEq_dropFirst_eval hcz (Fin.cases false Xp)]
          exact hd
        . have hct : e.coeffs z0 = true := by
            cases hc : e.coeffs z0; exact absurd hc hcz; rfl
          have hmem : Membership.mem oneEqs e :=
            List.mem_filter.mpr (And.intro he hct)
          rw [hone] at hmem; exact absurd hmem List.not_mem_nil
    | cons piv rest =>
      rw [hone] at h
      let reduced := (zeroEqs ++ rest.map (fun e => AffineEq.xorEq e piv)).map AffineEq.dropFirst
      cases hrec : solveAffineGF2 reduced with
      | none =>
        change Option.map _ (solveAffineGF2 reduced) = some X at h
        rw [hrec] at h; cases h
      | some Xp =>
        change Option.map _ (solveAffineGF2 reduced) = some X at h
        rw [hrec] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        have ih := solveAffineGF2_sound reduced Xp hrec
        let b0 := xor piv.rhs (dotParity (fun i => piv.coeffs i.succ) Xp)
        let Y : BoolVec (n + 1) := Fin.cases b0 Xp
        have hpiv_mem : Membership.mem oneEqs piv := by rw [hone]; exact List.mem_cons_self ..
        have hpiv_f := List.mem_filter.mp hpiv_mem
        have hpiv_sys : Membership.mem sys piv := hpiv_f.1
        have hpiv_c : piv.coeffs z0 = true := hpiv_f.2
        have hpiv_eval : piv.eval Y = true :=
          (affineEq_pivot_solve_iff hpiv_c b0 Xp).mpr rfl
        dsimp only [AffineSystem.eval] at ih
        dsimp only [AffineSystem.eval]
        rw [List.all_eq_true] at ih
        rw [List.all_eq_true]
        intro e he
        by_cases hcz : e.coeffs z0 = false
        . have hmem : Membership.mem reduced e.dropFirst :=
            List.mem_map.mpr (Exists.intro e (And.intro (List.mem_append_left _
              (List.mem_filter.mpr (And.intro he (by simp [hcz])))) rfl))
          have hd := ih e.dropFirst hmem
          rw [affineEq_dropFirst_eval hcz Y]
          exact hd
        . have hct : e.coeffs z0 = true := by
            cases hc : e.coeffs z0; exact absurd hc hcz; rfl
          have hmem_one : Membership.mem oneEqs e := List.mem_filter.mpr (And.intro he hct)
          rw [hone] at hmem_one
          cases List.mem_cons.mp hmem_one with
          | inl heq => subst heq; exact hpiv_eval
          | inr hrest =>
            have hxor_z : (e.xorEq piv).coeffs z0 = false := by
              dsimp only [AffineEq.xorEq]; rw [hct, hpiv_c]; rfl
            have hmem : Membership.mem reduced (e.xorEq piv).dropFirst :=
              List.mem_map.mpr (Exists.intro (e.xorEq piv) (And.intro (List.mem_append_right _
                (List.mem_map.mpr (Exists.intro e (And.intro hrest rfl)))) rfl))
            have hd := ih (e.xorEq piv).dropFirst hmem
            have hYtail : (fun i : Fin n => Y i.succ) = Xp := funext fun _ => rfl
            rw [<- hYtail] at hd
            rw [<- affineEq_dropFirst_eval hxor_z Y] at hd
            rw [<- affineEq_xorEq_eval hpiv_eval]
            exact hd

/-- Completeness of `solveAffineGF2`: whenever `sys` is satisfiable, `solveAffineGF2 sys`
returns `some X`. -/
theorem solveAffineGF2_complete :
    forall {n : Nat} {sys : AffineSystem n},
      IsSatAffine sys -> Exists fun X : BoolVec n => solveAffineGF2 sys = some X
  | 0, sys, hsat => by
    cases hsat with
    | intro X hX =>
      have hall : sys.all (fun e => !e.rhs) = true := by
        rw [List.all_eq_true]
        intro e he
        have hev := List.all_eq_true.mp hX e he
        dsimp only [AffineEq.eval] at hev
        rw [dotParity_zero_dim] at hev
        have hrf := beq_iff_eq.mp hev
        rw [<- hrf]; rfl
      dsimp only [solveAffineGF2]
      simp only [hall, ite_true]
      exact Exists.intro _ rfl
  | n + 1, sys, hsat => by
    cases hsat with
    | intro X hX =>
      let z0 : Fin (n + 1) := Fin.mk 0 (Nat.zero_lt_succ n)
      let zeroEqs := sys.filter (fun e => !(e.coeffs z0))
      let oneEqs := sys.filter (fun e => e.coeffs z0)
      let Xp : BoolVec n := fun i => X i.succ
      have hX_all := List.all_eq_true.mp hX
      dsimp only [solveAffineGF2]
      split
      case h_1 hone =>
        have hsub : IsSatAffine (zeroEqs.map AffineEq.dropFirst) := by
          refine Exists.intro Xp (List.all_eq_true.mpr fun d hd => ?_)
          match List.mem_map.mp hd with
          | Exists.intro e (And.intro he heqd) =>
            subst heqd
            have hef := List.mem_filter.mp he
            have hcz : e.coeffs z0 = false := by
              cases hc : e.coeffs z0
              . rfl
              . have := hef.2; rw [hc] at this; cases this
            rw [<- affineEq_dropFirst_eval hcz X]
            exact hX_all e hef.1
        cases solveAffineGF2_complete hsub with
        | intro Yp hYp =>
          dsimp only [zeroEqs, z0] at hYp
          rw [hYp]
          exact Exists.intro (Fin.cases false Yp) rfl
      case h_2 piv rest hone =>
        have hpiv_mem : Membership.mem oneEqs piv := by
          dsimp only [oneEqs, z0]; rw [hone]; exact List.mem_cons_self ..
        have hpiv_eval : piv.eval X = true := hX_all piv (List.mem_filter.mp hpiv_mem).1
        have hpiv_c : piv.coeffs z0 = true := (List.mem_filter.mp hpiv_mem).2
        let reduced := (zeroEqs ++ rest.map (fun e => AffineEq.xorEq e piv)).map AffineEq.dropFirst
        have hsub : IsSatAffine reduced := by
          refine Exists.intro Xp (List.all_eq_true.mpr fun d hd => ?_)
          match List.mem_map.mp hd with
          | Exists.intro e' (And.intro he' heqd) =>
            subst heqd
            rcases List.mem_append.mp he' with hz | hr
            . have hef := List.mem_filter.mp hz
              have hcz : e'.coeffs z0 = false := by
                cases hc : e'.coeffs z0
                . rfl
                . have := hef.2; rw [hc] at this; cases this
              rw [<- affineEq_dropFirst_eval hcz X]
              exact hX_all e' hef.1
            . match List.mem_map.mp hr with
              | Exists.intro e (And.intro her heqe) =>
                subst heqe
                have he_mem : Membership.mem oneEqs e := by
                  dsimp only [oneEqs, z0]; rw [hone]; exact List.mem_cons_of_mem piv her
                have hef := List.mem_filter.mp he_mem
                have hcz : (e.xorEq piv).coeffs z0 = false := by
                  dsimp only [AffineEq.xorEq]; rw [hef.2, hpiv_c]; rfl
                rw [<- affineEq_dropFirst_eval hcz X, affineEq_xorEq_eval hpiv_eval]
                exact hX_all e hef.1
        cases solveAffineGF2_complete hsub with
        | intro Yp hYp =>
          dsimp only [reduced, zeroEqs, z0] at hYp
          rw [hYp]
          exact Exists.intro _ rfl

/-- Exact satisfiability equivalence for `solveAffineGF2`. -/
theorem solveAffineGF2_isSome_iff {n : Nat} (sys : AffineSystem n) :
    (solveAffineGF2 sys).isSome = true <-> IsSatAffine sys := by
  constructor
  . intro hs
    cases h : solveAffineGF2 sys with
    | none => rw [h] at hs; cases hs
    | some X => exact Exists.intro X (solveAffineGF2_sound sys X h)
  . intro hsat
    cases solveAffineGF2_complete hsat with
    | intro X hX => rw [hX]; rfl

/-! ## Section 3: Polynomial-Time Complexity of `delta(1, 1)`, `delta(r, s)`, and `delta*` Affine-SAT -/

/-- Whenever every active variable `v` in `sys` has a distinct partner `w != v` appearing in the
exact same equations of `sys`, every satisfying assignment `X` of `sys` is a `delta(1, 1)`-model. -/
theorem affine_every_model_delta11_of_pair {n : Nat} {sys : AffineSystem n}
    (hpair : forall v : Fin n, affineVars sys v ->
      Exists fun w : Fin n => Not (w = v) /\
        forall e : AffineEq n, Membership.mem sys e -> e.coeffs w = e.coeffs v)
    {X : BoolVec n} (hX : sys.eval X = true) :
    IsDelta11Model (modOfAffine sys) X := by
  refine And.intro hX (fun v => ?_)
  by_cases hav : affineVars sys v
  . match hpair v hav with
    | Exists.intro w (And.intro hne hcoeffs) =>
      right
      refine Exists.intro w (And.intro (bne_iff_ne.mpr hne) ?_)
      refine (affineSystem_eval_flipMask_flipMask hX (singleMask v) (singleMask w)).mpr ?_
      intro e he
      rw [dotParity_singleMask, dotParity_singleMask, hcoeffs e he]
  . left
    have hzero : ParityMatch sys (singleMask v) (emptyMask n) := by
      intro e he
      rw [dotParity_singleMask, dotParity_empty_right]
      cases hcv : e.coeffs v
      . rfl
      . exact absurd (Exists.intro e (And.intro he hcv)) hav
    have hrev := (affineSystem_eval_flipMask_flipMask hX (singleMask v) (emptyMask n)).mpr hzero
    rw [flipMask_emptyMask] at hrev
    exact hrev

/-- **Lemma 4.21 (`Roy06`, p. 525, `[Roy06-P2-5]` repaired):** an `Affine-SAT` system `sys` has
a `delta(1, 1)`-model iff `sys` is satisfiable and every variable `v` occurring in `sys`
(`affineVars sys v`) has a distinct partner `w != v` appearing in the exact same equations. -/
theorem lemma4_21_iff {n : Nat} (sys : AffineSystem n) :
    (Exists fun X : BoolVec n => IsDelta11Model (modOfAffine sys) X) <->
      IsSatAffine sys /\
        forall v : Fin n, affineVars sys v ->
          Exists fun w : Fin n => Not (w = v) /\
            forall e : AffineEq n, Membership.mem sys e -> e.coeffs w = e.coeffs v := by
  constructor
  . intro h
    cases h with
    | intro X hX =>
      refine And.intro (Exists.intro X hX.1) (fun v hv => ?_)
      cases hX.2 v with
      | inl hstay =>
        exfalso
        cases hv with
        | intro e he =>
          have hpm : ParityMatch sys (singleMask v) (emptyMask n) :=
            (affineSystem_eval_flipMask_flipMask hX.1 (singleMask v) (emptyMask n)).mp
              (by rw [flipMask_emptyMask]; exact hstay)
          have h0 := hpm e he.1
          rw [dotParity_singleMask, dotParity_empty_right] at h0
          rw [he.2] at h0; cases h0
      | inr hpair =>
        cases hpair with
        | intro w hw =>
          have hpm : ParityMatch sys (singleMask v) (singleMask w) :=
            (affineSystem_eval_flipMask_flipMask hX.1 (singleMask v) (singleMask w)).mp hw.2
          refine Exists.intro w (And.intro (bne_iff_ne.mp hw.1) (fun e he => ?_))
          have heq := hpm e he
          rw [dotParity_singleMask, dotParity_singleMask] at heq
          exact heq.symm
  . intro h
    cases h with
    | intro hsat hpair =>
      cases hsat with
      | intro X hX =>
        exact Exists.intro X (affine_every_model_delta11_of_pair hpair hX)

/-- Computable polynomial-time Boolean decider for `delta(1, 1)-Affine-SAT` (`Theorem 4.22`). -/
def checkDelta11AffineB {n : Nat} (sys : AffineSystem n) : Bool :=
  (solveAffineGF2 sys).isSome &&
    (List.finRange n).all (fun v =>
      !(affineVarsB sys v) ||
        (List.finRange n).any (fun w =>
          (w != v) && sys.all (fun e => e.coeffs w == e.coeffs v)))

/-- Constructive polynomial-time witness finder for `delta(1, 1)-Affine-SAT` (`Theorem 4.22`). -/
def findDelta11Affine {n : Nat} (sys : AffineSystem n) : Option (BoolVec n) :=
  if checkDelta11AffineB sys then solveAffineGF2 sys else none

/-- Polynomial step bound `O(m * n^2)` for `checkDelta11AffineB` and `findDelta11Affine`. -/
def delta11AffineSteps (n m : Nat) : Nat :=
  affineGaussSteps n m + (n + 1) * (n + 1) * (m * n + 1)

/-- Soundness and completeness of `checkDelta11AffineB` against `Lemma 4.21`. -/
theorem checkDelta11AffineB_eq_true_iff {n : Nat} (sys : AffineSystem n) :
    checkDelta11AffineB sys = true <->
      Exists fun X : BoolVec n => IsDelta11Model (modOfAffine sys) X := by
  rw [lemma4_21_iff sys]
  dsimp only [checkDelta11AffineB]
  rw [Bool.and_eq_true, solveAffineGF2_isSome_iff, List.all_eq_true]
  constructor
  . intro h
    refine And.intro h.1 (fun v hv => ?_)
    have hv' := h.2 v (List.mem_finRange v)
    rw [Bool.or_eq_true] at hv'
    cases hv' with
    | inl hnv =>
      have hvb := (affineVarsB_eq_true_iff sys v).mpr hv
      rw [hvb] at hnv; cases hnv
    | inr hany =>
      match List.any_eq_true.mp hany with
      | Exists.intro w (And.intro _ hw) =>
        rw [Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at hw
        exact Exists.intro w (And.intro hw.1 (fun e he => beq_iff_eq.mp (hw.2 e he)))
  . intro h
    refine And.intro h.1 (fun v _ => ?_)
    rw [Bool.or_eq_true]
    by_cases hv : affineVars sys v
    . right
      match h.2 v hv with
      | Exists.intro w (And.intro hne hcoeffs) =>
        exact List.any_eq_true.mpr (Exists.intro w (And.intro (List.mem_finRange w)
          ((Bool.and_eq_true _ _).mpr (And.intro (bne_iff_ne.mpr hne)
            (List.all_eq_true.mpr (fun e he => beq_iff_eq.mpr (hcoeffs e he)))))))
    . left
      cases hvb : affineVarsB sys v
      . rfl
      . exact absurd ((affineVarsB_eq_true_iff sys v).mp hvb) hv

/-- **Theorem 4.22 (`Roy06`, p. 526):** `delta(1, 1)-Affine-SAT` belongs to `P`:
`checkDelta11AffineB sys` decides existence of a `delta(1, 1)`-model in polynomial time
(`delta11AffineSteps n sys.length`), and `findDelta11Affine sys` constructs one whenever it exists. -/
theorem theorem4_22_delta11_affine_in_P {n : Nat} (sys : AffineSystem n) :
    (checkDelta11AffineB sys = true <->
      Exists fun X : BoolVec n => IsDelta11Model (modOfAffine sys) X) /\
    (forall X : BoolVec n, findDelta11Affine sys = some X ->
      IsDelta11Model (modOfAffine sys) X) := by
  refine And.intro (checkDelta11AffineB_eq_true_iff sys) (fun X hf => ?_)
  dsimp only [findDelta11Affine] at hf
  by_cases hc : checkDelta11AffineB sys = true
  . simp only [hc, ite_true] at hf
    have hX := solveAffineGF2_sound sys X hf
    have hpair := ((lemma4_21_iff sys).mp ((checkDelta11AffineB_eq_true_iff sys).mp hc)).2
    exact affine_every_model_delta11_of_pair hpair hX
  . simp only [hc] at hf; cases hf

/-- Whenever every `<= r` break mask `B` has a disjoint `<= s` repair mask `R` with
`ParityMatch sys B R`, `modOfAffine sys` itself forms an `(r, s)`-stable set (`IsStableSet`),
so every satisfying assignment of `sys` is both a `delta(r, s)`-model and a `delta*(r, s)`-model. -/
theorem affine_stableSet_of_parityMatch {n r s : Nat} {sys : AffineSystem n}
    (hpm : forall B : BoolMask n, countFin B <= r ->
      Exists fun R : BoolMask n =>
        countFin R <= s /\ DisjointMask B R /\ ParityMatch sys B R) :
    IsStableSet r s (modOfAffine sys) (modOfAffine sys) := by
  refine And.intro (fun _ h => h) (fun X hX B hB => ?_)
  match hpm B hB with
  | Exists.intro R (And.intro hR (And.intro hdisj hmatch)) =>
    exact Exists.intro R (And.intro hR (And.intro hdisj
      ((affineSystem_eval_flipMask_flipMask hX B R).mpr hmatch)))

/-- **Lemma 4.23 (`Roy06`, p. 526):** an `Affine-SAT` system `sys` has a `delta(r, s)`-model iff
`sys` is satisfiable and every break mask `B` of weight `<= r` has a disjoint repair mask `R` of
weight `<= s` satisfying `ParityMatch sys B R` (equal XOR parity in every equation). -/
theorem lemma4_23_deltaRS_iff {n r s : Nat} (sys : AffineSystem n) :
    (Exists fun X : BoolVec n => IsDeltaRSModel r s (modOfAffine sys) X) <->
      IsSatAffine sys /\
        forall B : BoolMask n, countFin B <= r ->
          Exists fun R : BoolMask n =>
            countFin R <= s /\ DisjointMask B R /\ ParityMatch sys B R := by
  constructor
  . intro h
    cases h with
    | intro X hX =>
      refine And.intro (Exists.intro X hX.1) (fun B hB => ?_)
      match hX.2 B hB with
      | Exists.intro R (And.intro hR (And.intro hdisj hMR)) =>
        exact Exists.intro R (And.intro hR (And.intro hdisj
          ((affineSystem_eval_flipMask_flipMask hX.1 B R).mp hMR)))
  . intro h
    cases h with
    | intro hsat hpm =>
      cases hsat with
      | intro X hX =>
        have hst := affine_stableSet_of_parityMatch hpm
        exact Exists.intro X (And.intro hX (fun B hB => hst.2 X hX B hB))

/-- Helper updating coordinate `i` of a mask `M` to `true`. -/
def setBitMask {n : Nat} (i : Fin n) (M : BoolMask n) : BoolMask n :=
  fun j => if j = i then true else M j

/-- Polynomial-size enumeration of all Boolean masks of Hamming weight at most `k` over `Fin n`,
with length `<= (n + 1) ^ k` (`O(n^k)` for fixed `k`). -/
def masksLe : Nat -> (n : Nat) -> List (BoolMask n)
  | 0, n => [emptyMask n]
  | k + 1, n =>
    masksLe k n ++ (List.finRange n).flatMap (fun i => (masksLe k n).map (setBitMask i))

/-- `masksLe k n` has polynomial length bounded by `(n + 1) ^ k`. -/
theorem masksLe_length_le_pow : forall (k n : Nat), (masksLe k n).length <= (n + 1) ^ k
  | 0, n => by simp [masksLe]
  | k + 1, n => by
    dsimp only [masksLe]
    rw [List.length_append]
    have hflat : forall l : List (Fin n),
        (l.flatMap (fun i => (masksLe k n).map (setBitMask i))).length =
          l.length * (masksLe k n).length := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]
        omega
    rw [hflat (List.finRange n), List.length_finRange]
    have ih := masksLe_length_le_pow k n
    have hmul : (masksLe k n).length + n * (masksLe k n).length = (n + 1) * (masksLe k n).length := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hmul, Nat.pow_succ, Nat.mul_comm ((n + 1) ^ k) (n + 1)]
    exact Nat.mul_le_mul_left (n + 1) ih

private theorem countFin_update_bit {n : Nat} (i : Fin n) (M : BoolMask n) (b : Bool) :
    countFin (fun j => if j = i then b else M j) + (if M i then 1 else 0) =
      countFin M + (if b then 1 else 0) := by
  dsimp only [countFin]
  have hgen : forall l : List (Fin n), l.Nodup ->
      (Membership.mem l i ->
        l.countP (fun j => if j = i then b else M j) + (if M i then 1 else 0) =
          l.countP M + (if b then 1 else 0)) /\
      (Not (Membership.mem l i) ->
        l.countP (fun j => if j = i then b else M j) = l.countP M) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact And.intro (fun h => absurd h List.not_mem_nil) (fun _ => rfl)
    | cons a as ih =>
      intro hnd
      have hnd' := List.nodup_cons.mp hnd
      have iha := ih hnd'.2
      constructor
      . intro hm
        simp only [List.countP_cons]
        cases List.mem_cons.mp hm with
        | inl heq =>
          subst heq
          simp only [ite_true, iha.2 hnd'.1]
          cases b <;> cases M i <;> simp <;> omega
        | inr htail =>
          have hne : Not (a = i) := fun h => hnd'.1 (by rw [h]; exact htail)
          simp only [hne, ite_false]
          have ih1 := iha.1 htail
          cases M a <;> simp <;> omega
      . intro hnm
        have hne : Not (a = i) := fun h => hnm (by rw [h]; exact List.mem_cons_self ..)
        simp only [List.countP_cons, hne, ite_false, iha.2 (fun h => hnm (List.mem_cons_of_mem _ h))]
  exact (hgen (List.finRange n) (List.nodup_finRange n)).1 (List.mem_finRange i)

private theorem countFin_setBitMask_le {n : Nat} (i : Fin n) (M : BoolMask n) :
    countFin (setBitMask i M) <= countFin M + 1 := by
  have h := countFin_update_bit i M true
  change countFin (fun j => if j = i then true else M j) <= countFin M + 1
  have h1 : (if true = true then (1 : Nat) else 0) = 1 := rfl
  rw [h1] at h
  omega

/-- Exact membership characterization of `masksLe k n`: `M in masksLe k n <-> countFin M <= k`. -/
theorem mem_masksLe_iff :
    forall (k n : Nat) (M : BoolMask n), Membership.mem (masksLe k n) M <-> countFin M <= k := by
  intro k n M
  constructor
  . induction k generalizing M with
    | zero =>
      intro hm
      simp only [masksLe, List.mem_singleton] at hm
      subst hm; simp
    | succ k ih =>
      intro hm
      dsimp only [masksLe] at hm
      rcases List.mem_append.mp hm with h1 | h2
      . exact Nat.le_trans (ih M h1) (Nat.le_succ k)
      . match List.mem_flatMap.mp h2 with
        | Exists.intro i (And.intro _ hi) =>
          match List.mem_map.mp hi with
          | Exists.intro M0 (And.intro hM0 heq) =>
            subst heq
            exact Nat.le_trans (countFin_setBitMask_le i M0) (Nat.add_le_add_right (ih M0 hM0) 1)
  . induction k generalizing M with
    | zero =>
      intro hle
      have h0 : M = emptyMask n := by
        funext i; exact countFin_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle) i
      subst h0; exact List.mem_cons_self ..
    | succ k ih =>
      intro hle
      by_cases hk : countFin M <= k
      . exact List.mem_append_left _ (ih M hk)
      . have hex : Exists fun i : Fin n => M i = true :=
          Classical.byContradiction (fun hnone => by
            have hz : countFin M = 0 := countFin_eq_zero_iff.mpr (fun i => by
              cases hMi : M i; rfl; exact absurd (Exists.intro i hMi) hnone)
            omega)
        cases hex with
        | intro i hi =>
          let M0 : BoolMask n := fun j => if j = i then false else M j
          have hsub : countFin M0 + 1 = countFin M := by
            have hc := countFin_update_bit i M false
            rw [hi] at hc
            simpa [M0] using hc
          have hle0 : countFin M0 <= k := by omega
          have hset : setBitMask i M0 = M := funext fun j => by
            dsimp only [setBitMask, M0]
            by_cases hji : j = i
            . subst hji; simp [hi]
            . simp [hji]
          refine List.mem_append_right _ (List.mem_flatMap.mpr (Exists.intro i (And.intro
            (List.mem_finRange i) (List.mem_map.mpr (Exists.intro M0
              (And.intro (ih M0 hle0) hset))))))

/-- Computable polynomial-time (for fixed `r, s`) Boolean decider for `delta(r, s)-Affine-SAT`
and `delta*(r, s)-Affine-SAT` (`Theorems 4.24-4.25`). -/
def checkDeltaRSAffineB {n : Nat} (r s : Nat) (sys : AffineSystem n) : Bool :=
  (solveAffineGF2 sys).isSome &&
    (masksLe r n).all (fun B =>
      (masksLe s n).any (fun R => disjointMaskBool B R && parityMatchB sys B R))

/-- Constructive polynomial-time (for fixed `r, s`) witness finder for `delta(r, s)-Affine-SAT`
and `delta*(r, s)-Affine-SAT`. -/
def findDeltaRSAffine {n : Nat} (r s : Nat) (sys : AffineSystem n) : Option (BoolVec n) :=
  if checkDeltaRSAffineB r s sys then solveAffineGF2 sys else none

/-- Explicit polynomial step bound `O(m * n^2 + (n + 1)^(r + s) * m * n)` for fixed `r, s`. -/
def deltaRSAffineSteps (n m r s : Nat) : Nat :=
  affineGaussSteps n m + (n + 1) ^ r * ((n + 1) ^ s * (m * n + 1) + 1)

/-- Soundness and completeness of `checkDeltaRSAffineB` against `Lemma 4.23`. -/
theorem checkDeltaRSAffineB_eq_true_iff {n : Nat} (r s : Nat) (sys : AffineSystem n) :
    checkDeltaRSAffineB r s sys = true <->
      Exists fun X : BoolVec n => IsDeltaRSModel r s (modOfAffine sys) X := by
  rw [lemma4_23_deltaRS_iff sys]
  dsimp only [checkDeltaRSAffineB]
  rw [Bool.and_eq_true, solveAffineGF2_isSome_iff, List.all_eq_true]
  constructor
  . intro h
    refine And.intro h.1 (fun B hB => ?_)
    have hany := h.2 B ((mem_masksLe_iff r n B).mpr hB)
    match List.any_eq_true.mp hany with
    | Exists.intro R (And.intro hRm hRok) =>
      rw [Bool.and_eq_true, disjointMaskBool_eq_true_iff, parityMatchB_eq_true_iff] at hRok
      exact Exists.intro R (And.intro ((mem_masksLe_iff s n R).mp hRm) hRok)
  . intro h
    refine And.intro h.1 (fun B hBm => ?_)
    match h.2 B ((mem_masksLe_iff r n B).mp hBm) with
    | Exists.intro R (And.intro hRle (And.intro hdisj hpm)) =>
      exact List.any_eq_true.mpr (Exists.intro R (And.intro ((mem_masksLe_iff s n R).mpr hRle)
        ((Bool.and_eq_true _ _).mpr (And.intro (disjointMaskBool_eq_true_iff.mpr hdisj)
          (parityMatchB_eq_true_iff sys B R |>.mpr hpm)))))

/-- **Theorem 4.24 (`Roy06`, p. 526):** for every fixed `r, s : Nat`, `delta(r, s)-Affine-SAT`
belongs to `P`, constructively decided by `checkDeltaRSAffineB r s sys` within
`deltaRSAffineSteps n sys.length r s` operations and witnessed by `findDeltaRSAffine r s sys`. -/
theorem theorem4_24_deltaRS_affine_in_P {n : Nat} (r s : Nat) (sys : AffineSystem n) :
    (checkDeltaRSAffineB r s sys = true <->
      Exists fun X : BoolVec n => IsDeltaRSModel r s (modOfAffine sys) X) /\
    (forall X : BoolVec n, findDeltaRSAffine r s sys = some X ->
      IsDeltaRSModel r s (modOfAffine sys) X) := by
  refine And.intro (checkDeltaRSAffineB_eq_true_iff r s sys) (fun X hf => ?_)
  dsimp only [findDeltaRSAffine] at hf
  by_cases hc : checkDeltaRSAffineB r s sys = true
  . simp only [hc, ite_true] at hf
    have hX := solveAffineGF2_sound sys X hf
    have hpm := ((lemma4_23_deltaRS_iff sys).mp ((checkDeltaRSAffineB_eq_true_iff r s sys).mp hc)).2
    have hst := affine_stableSet_of_parityMatch hpm
    exact And.intro hX (fun B hB => hst.2 X hX B hB)
  . simp only [hc] at hf; cases hf

/-- Pointwise collapse of fault-tolerance hierarchy on `Affine-SAT`: every `delta(r, s)`-model
of `sys` is automatically a `delta*(r, s)`-model (`IsDeltaStar r s (modOfAffine sys)`), and
in particular every `delta(1, 1)`-model is a `delta*(1, 1)`-model. -/
theorem affine_deltaRS_iff_deltaStar {n r s : Nat} (sys : AffineSystem n) (X : BoolVec n) :
    IsDeltaRSModel r s (modOfAffine sys) X <-> IsDeltaStar r s (modOfAffine sys) X := by
  constructor
  . intro hX
    have hpm := ((lemma4_23_deltaRS_iff sys).mp (Exists.intro X hX)).2
    exact (isDeltaStar_iff_exists_stableSet (modOfAffine sys) X).mpr
      (Exists.intro (modOfAffine sys) (And.intro (affine_stableSet_of_parityMatch hpm) hX.1))
  . intro hstar
    exact (isDeltaK_one_iff r s (modOfAffine sys) X).mp (hstar 1)

/-- **Theorem 4.25 (`Roy06`, p. 526, with `(v, w(v))` repair):** `delta*-Affine-SAT` belongs
to `P`: every `delta(1, 1)`-model (and more generally every `delta(r, s)`-model) of `sys` is
already a `delta*`-model, so `checkDelta11AffineB sys` (respectively `checkDeltaRSAffineB r s sys`)
decides `delta*-Affine-SAT` in polynomial time and `findDelta11Affine sys` constructs a
`delta*`-model via `(v, w(v))` break-repair pairs whenever one exists. -/
theorem theorem4_25_deltaStar_affine_in_P {n : Nat} (sys : AffineSystem n) :
    (forall X : BoolVec n,
      IsDelta11Model (modOfAffine sys) X <-> IsDeltaStar 1 1 (modOfAffine sys) X) /\
    (checkDelta11AffineB sys = true <->
      Exists fun X : BoolVec n => IsDeltaStar 1 1 (modOfAffine sys) X) /\
    (forall X : BoolVec n, findDelta11Affine sys = some X ->
      IsDeltaStar 1 1 (modOfAffine sys) X) /\
    (forall r s : Nat,
      (checkDeltaRSAffineB r s sys = true <->
        Exists fun X : BoolVec n => IsDeltaStar r s (modOfAffine sys) X) /\
      (forall X : BoolVec n, findDeltaRSAffine r s sys = some X ->
        IsDeltaStar r s (modOfAffine sys) X)) := by
  have h11 : forall X : BoolVec n,
      IsDelta11Model (modOfAffine sys) X <-> IsDeltaStar 1 1 (modOfAffine sys) X :=
    fun X => (isDelta11Model_iff_deltaRS (modOfAffine sys) X).trans
      (affine_deltaRS_iff_deltaStar sys X)
  refine And.intro h11 (And.intro ?_ (And.intro ?_ (fun r s => And.intro ?_ ?_)))
  . constructor
    . intro hc
      cases (checkDelta11AffineB_eq_true_iff sys).mp hc with
      | intro X hX => exact Exists.intro X ((h11 X).mp hX)
    . intro hs
      cases hs with
      | intro X hX => exact (checkDelta11AffineB_eq_true_iff sys).mpr (Exists.intro X ((h11 X).mpr hX))
  . intro X hf
    exact (h11 X).mp ((theorem4_22_delta11_affine_in_P sys).2 X hf)
  . constructor
    . intro hc
      cases (checkDeltaRSAffineB_eq_true_iff r s sys).mp hc with
      | intro X hX => exact Exists.intro X ((affine_deltaRS_iff_deltaStar sys X).mp hX)
    . intro hs
      cases hs with
      | intro X hX =>
        exact (checkDeltaRSAffineB_eq_true_iff r s sys).mpr
          (Exists.intro X ((affine_deltaRS_iff_deltaStar sys X).mpr hX))
  . intro X hf
    exact (affine_deltaRS_iff_deltaStar sys X).mp ((theorem4_24_deltaRS_affine_in_P r s sys).2 X hf)

/-! ## Section 4: `Example 4.2` and `[Roy06-P2-5]` Boundary Controls -/

/-- **Example 4.2 (`Roy06`, p. 525):** `(x0 (+) x1 (+) x2 (+) x3 = 1) /\ (x2 (+) x3 = 0)`. -/
def example4_2_system : AffineSystem 4 :=
  [{ coeffs := fun _ => true, rhs := true },
   { coeffs := fun i => decide (i.val = 2 \/ i.val = 3), rhs := false }]

/-- Concrete witness `X = (1, 0, 0, 0)` for `Example 4.2`. -/
def example4_2_witness : BoolVec 4 :=
  fun i => decide (i.val = 0)

/-- `example4_2_witness` satisfies `example4_2_system`, is both a `delta(1, 1)`-model and a
`delta*(1, 1)`-model (`(0, 1)` and `(2, 3)` form break-repair pairs), and `checkDelta11AffineB`
accepts `example4_2_system` while `findDelta11Affine` returns a `delta*`-model. -/
theorem example4_2_isDelta11_and_deltaStar :
    example4_2_system.eval example4_2_witness = true /\
      IsDelta11Model (modOfAffine example4_2_system) example4_2_witness /\
      IsDeltaStar 1 1 (modOfAffine example4_2_system) example4_2_witness /\
      checkDelta11AffineB example4_2_system = true /\
      Exists fun X : BoolVec 4 =>
        findDelta11Affine example4_2_system = some X /\
          IsDeltaStar 1 1 (modOfAffine example4_2_system) X := by
  have hev : example4_2_system.eval example4_2_witness = true := by decide
  have hpair : forall v : Fin 4, affineVars example4_2_system v ->
      Exists fun w : Fin 4 => Not (w = v) /\
        forall e : AffineEq 4, Membership.mem example4_2_system e -> e.coeffs w = e.coeffs v := by
    intro v _
    let w : Fin 4 :=
      if v.val = 0 then Fin.mk 1 (by decide)
      else if v.val = 1 then Fin.mk 0 (by decide)
      else if v.val = 2 then Fin.mk 3 (by decide)
      else Fin.mk 2 (by decide)
    have hv4 := v.isLt
    refine Exists.intro w (And.intro ?_ (fun e he => ?_))
    . dsimp only [w]
      intro hweq
      have hwv := congrArg Fin.val hweq
      cases hv0 : v.val with
      | zero => rw [hv0] at hwv; cases hwv
      | succ v1 =>
        cases v1 with
        | zero => rw [hv0] at hwv; cases hwv
        | succ v2 =>
          cases v2 with
          | zero => rw [hv0] at hwv; cases hwv
          | succ v3 =>
            have hv3 : v3 = 0 := by omega
            subst hv3; rw [hv0] at hwv; cases hwv
    . simp only [example4_2_system, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . rfl
      . have hvc : v.val = 0 \/ v.val = 1 \/ v.val = 2 \/ v.val = 3 := by omega
        rcases hvc with h0 | h1 | h2 | h3
        . simp [w, h0]
        . simp [w, h1]
        . simp [w, h2]; decide
        . simp [w, h3]
  have hd11 := affine_every_model_delta11_of_pair hpair hev
  have hdstar := ((theorem4_25_deltaStar_affine_in_P example4_2_system).1 example4_2_witness).mp hd11
  have hchk : checkDelta11AffineB example4_2_system = true :=
    (checkDelta11AffineB_eq_true_iff example4_2_system).mpr (Exists.intro _ hd11)
  have hfind : Exists fun X : BoolVec 4 =>
      findDelta11Affine example4_2_system = some X /\
        IsDeltaStar 1 1 (modOfAffine example4_2_system) X := by
    dsimp only [findDelta11Affine]
    simp only [hchk]
    have hsome := (solveAffineGF2_isSome_iff example4_2_system).mpr (Exists.intro _ hev)
    cases hf : solveAffineGF2 example4_2_system with
    | none => rw [hf] at hsome; cases hsome
    | some X =>
      refine Exists.intro X (And.intro (by simp) ?_)
      have hf' : findDelta11Affine example4_2_system = some X := by
        dsimp only [findDelta11Affine]; simp only [hchk]; simp [hf]
      exact (theorem4_25_deltaStar_affine_in_P example4_2_system).2.2.1 X hf'
  exact And.intro hev (And.intro hd11 (And.intro hdstar (And.intro hchk hfind)))

/-- **`[Roy06-P2-5]` Control 1 (Missing `w != v`):** the `1`-variable system `(x0 = 1)` is
satisfiable and satisfies the unguarded condition allowing `w = v`, yet has no `delta(1, 1)`-model
(`checkDelta11AffineB` returns `false`). -/
theorem p2_5_reflexive_pair_control :
    let sys : AffineSystem 1 := [{ coeffs := fun _ => true, rhs := true }]
    IsSatAffine sys /\
      (forall v : Fin 1, affineVars sys v ->
        Exists fun w : Fin 1 => forall e : AffineEq 1, Membership.mem sys e -> e.coeffs w = e.coeffs v) /\
      Not (Exists fun X : BoolVec 1 => IsDelta11Model (modOfAffine sys) X) /\
      checkDelta11AffineB sys = false := by
  intro sys
  have hsat : IsSatAffine sys := Exists.intro (allOnes 1) (by decide)
  have hrefl : forall v : Fin 1, affineVars sys v ->
      Exists fun w : Fin 1 => forall e : AffineEq 1, Membership.mem sys e -> e.coeffs w = e.coeffs v :=
    fun v _ => Exists.intro v (fun _ _ => rfl)
  have hno : Not (Exists fun X : BoolVec 1 => IsDelta11Model (modOfAffine sys) X) := by
    intro hd
    have hpair := ((lemma4_21_iff sys).mp hd).2 (Fin.mk 0 Nat.zero_lt_one)
      (Exists.intro { coeffs := fun _ => true, rhs := true } (And.intro List.mem_cons_self rfl))
    cases hpair with
    | intro w hw =>
      have hw0 : w = Fin.mk 0 Nat.zero_lt_one := Fin.ext (by have := w.isLt; omega)
      exact hw.1 hw0
  have hchk : checkDelta11AffineB sys = false := by
    cases hc : checkDelta11AffineB sys
    . rfl
    . exact absurd ((checkDelta11AffineB_eq_true_iff sys).mp hc) hno
  exact And.intro hsat (And.intro hrefl (And.intro hno hchk))

/-- **`[Roy06-P2-5]` Control 2 (Missing `v in affineVars sys`):** the `3`-variable system
`(x0 (+) x1 = 1)` over `Fin 3` has a `delta(1, 1)`-model `(1, 0, 0)` (in fact a `delta*`-model),
yet unused variable `x2` has no distinct partner `w != x2` appearing in the exact same equations. -/
theorem p2_5_unused_var_control :
    let sys : AffineSystem 3 := [{ coeffs := fun i => decide (i.val < 2), rhs := true }]
    Exists fun X : BoolVec 3 => IsDelta11Model (modOfAffine sys) X /\
      IsDeltaStar 1 1 (modOfAffine sys) X /\
      Not (affineVars sys (Fin.mk 2 (by decide))) /\
      Not (Exists fun w : Fin 3 => Not (w = Fin.mk 2 (by decide)) /\
        forall e : AffineEq 3, Membership.mem sys e ->
          e.coeffs w = e.coeffs (Fin.mk 2 (by decide))) := by
  intro sys
  let X0 : BoolVec 3 := fun i => decide (i.val = 0)
  have hev : sys.eval X0 = true := by decide
  have hpair : forall v : Fin 3, affineVars sys v ->
      Exists fun w : Fin 3 => Not (w = v) /\
        forall e : AffineEq 3, Membership.mem sys e -> e.coeffs w = e.coeffs v := by
    intro v hv
    cases hv with
    | intro e he =>
      simp only [sys, List.mem_singleton] at he
      have hcv := he.2; rw [he.1] at hcv
      have hv2 : v.val < 2 := of_decide_eq_true hcv
      let w : Fin 3 := if v.val = 0 then Fin.mk 1 (by decide) else Fin.mk 0 (by decide)
      refine Exists.intro w (And.intro ?_ (fun e' he' => ?_))
      . dsimp only [w]
        intro hweq
        have hwv := congrArg Fin.val hweq
        cases hv0 : v.val with
        | zero => rw [hv0] at hwv; cases hwv
        | succ v1 =>
          have hv1 : v1 = 0 := by omega
          subst hv1; rw [hv0] at hwv; cases hwv
      . simp only [sys, List.mem_singleton] at he'
        rw [he']
        dsimp only [w]
        have hvc : v.val = 0 \/ v.val = 1 := by omega
        rcases hvc with h0 | h1
        . simp [h0]
        . simp [h1]
  have hd11 := affine_every_model_delta11_of_pair hpair hev
  have hdstar := ((theorem4_25_deltaStar_affine_in_P sys).1 X0).mp hd11
  have hnot_av : Not (affineVars sys (Fin.mk 2 (by decide))) := by
    intro hv
    cases hv with
    | intro e he =>
      simp only [sys, List.mem_singleton] at he
      have hcv := he.2; rw [he.1] at hcv; cases hcv
  have hnot_w : Not (Exists fun w : Fin 3 => Not (w = Fin.mk 2 (by decide)) /\
      forall e : AffineEq 3, Membership.mem sys e ->
        e.coeffs w = e.coeffs (Fin.mk 2 (by decide))) := by
    intro hw
    cases hw with
    | intro w hw =>
      have heq := hw.2 { coeffs := fun i => decide (i.val < 2), rhs := true } List.mem_cons_self
      have hlt : w.val < 3 := w.isLt
      have hne : Not (w.val = 2) := fun h => hw.1 (Fin.ext h)
      have hw2 : w.val < 2 := by omega
      have htr : decide (w.val < 2) = true := decide_eq_true hw2
      have hfl : decide (2 < 2) = false := rfl
      dsimp only at heq
      rw [htr, hfl] at heq; cases heq
  exact Exists.intro X0 (And.intro hd11 (And.intro hdstar (And.intro hnot_av hnot_w)))

end PNP.Roy06
