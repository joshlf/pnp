/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Max-Plus Automata, Tropical Semirings, and PSPACE Reductions

This module develops the foundational tropical semirings, matrix semigroups, path-idempotent
flattening, max-plus automaton semantics, PSPACE reductions (`Proposition 3.3`, `Lemma 3.5`,
`Proposition 3.4`), and `M_{A,B}` semigroup generators for:
- Laure Daviaud, David Purser, and Marie Tcheng, *"The Big-O Problem for Max-Plus Automata is
  Decidable (PSPACE-Complete)"*, *Logical Methods in Computer Science* **21**(3):3:1-3:35 (2025),
  `doi:10.46298/lmcs-21(3:3)2025` (extended version `arXiv:2304.05229v4`).

## Main Components

1. **Constructive Finite Utilities (Section 1):**
   - Pure ASCII membership (`MemL`, `NotMemL`), duplicate-free lists (`NoDup`), pigeonhole
     length bound (`noDup_length_le`), `allFin`, `finMax`, and decidable `Fin` equality.
2. **Tropical Semirings and Morphism Laws (Section 2):**
   - `NMax` (`Nat union {-infty}`), `OmegaBar` (`{-infty, 0, 1}`), and `Omega`
     (`{-infty, 0, 1, infty}`), with `(max, +)` laws and Lemma 4.2 projection homomorphisms.
3. **Tropical Matrices, Path-Idempotents, and Semigroup `M_{Q,d}` (Section 3):**
   - `Mat alpha m n`, `Mat.mul`, `Mat.stab`, `Mat.flat`, unconditional `Mat.flat_le_stab`
     (`M^b <= M^#`), and `SemigroupElem qSize d alpha` with finite `OmegaBar` enumeration.
4. **Max-Plus Automata, Big-O Problem, and Polynomial Reductions (Section 4):**
   - `MaxPlusAutomaton`, deterministic automata, `IsBigO`, Proposition 3.3 (totalization over
     nonempty alphabets and determinization via `max` over initial weights), Lemma 3.5 (NFA
     universality to cofiniteness), Proposition 3.4 (with `c = max 1 L`), and `MBar_{A,B}`/`M_{A,B}`.
5. **Inline Kufleitner (2008) Factorization Forest Theorem (Section 5):**
   - Self-contained finite-semigroup Green's relations (`Rle`, `Lle`, `Jle`), Stability lemma,
     `E(x) x R(x) -> J(x)` cardinality bound, and constructive `H <= 3|S| - 1` tree builder.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

/-! ## Section 1: Constructive Finite and List Utilities -/

/-- Pure ASCII list membership predicate equivalent to `Membership.mem`. -/
abbrev MemL {alpha : Type} (x : alpha) (xs : List alpha) : Prop := Membership.mem xs x

/-- Pure ASCII list non-membership predicate. -/
abbrev NotMemL {alpha : Type} (x : alpha) (xs : List alpha) : Prop := Not (Membership.mem xs x)

/-- Rewrites an `if-then-else` expression to its true branch under a true guard. -/
theorem ite_eq_left {alpha : Type} {p : Prop} [h : Decidable p] {a b : alpha} (hp : p) :
    (if p then a else b) = a := by
  cases h with | isTrue _ => rfl | isFalse hnp => exact absurd hp hnp

/-- Rewrites an `if-then-else` expression to its false branch under a false guard. -/
theorem ite_eq_right {alpha : Type} {p : Prop} [h : Decidable p] {a b : alpha} (hnp : Not p) :
    (if p then a else b) = b := by
  cases h with | isTrue hp => exact absurd hp hnp | isFalse _ => rfl

/-- Duplicate-free predicate on lists. -/
inductive NoDup {alpha : Type} : List alpha -> Prop where
  | nil : NoDup []
  | cons {x : alpha} {xs : List alpha} : NotMemL x xs -> NoDup xs -> NoDup (x :: xs)

/-- Removes at most one occurrence of `x` from a list. -/
def eraseOne {alpha : Type} [DecidableEq alpha] (x : alpha) : List alpha -> List alpha
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseOne x ys

private theorem mem_eraseOne_ne {alpha : Type} [DecidableEq alpha] {x z : alpha}
    (hne : Not (z = x)) : forall {ys : List alpha}, MemL z ys -> MemL z (eraseOne x ys) := by
  intro ys h; induction ys with
  | nil => cases h
  | cons y ys ih =>
    simp only [eraseOne]; by_cases hy : y = x
    . rw [ite_eq_left hy]; cases List.mem_cons.mp h with
      | inl hzy => exact absurd (hzy.trans hy) hne | inr hz => exact hz
    . rw [ite_eq_right hy]; cases List.mem_cons.mp h with
      | inl hzy => rw [hzy]; exact List.mem_cons_self | inr hz => exact List.mem_cons_of_mem y (ih hz)

private theorem length_eraseOne_of_mem {alpha : Type} [DecidableEq alpha] {x : alpha} :
    forall {ys : List alpha}, MemL x ys -> (eraseOne x ys).length + 1 = ys.length := by
  intro ys h; induction ys with
  | nil => cases h
  | cons y ys ih =>
    simp only [eraseOne]; by_cases hy : y = x
    . rw [ite_eq_left hy]; simp [List.length_cons]
    . rw [ite_eq_right hy]; cases List.mem_cons.mp h with
      | inl hxy => exact absurd hxy.symm hy | inr hx => have ih' := ih hx; simp only [List.length_cons]; omega

/-- Constructive pigeonhole length bound: a duplicate-free subset list has length at most `ys.length`. -/
theorem noDup_length_le {alpha : Type} [DecidableEq alpha] :
    forall (xs ys : List alpha), NoDup xs -> (forall z, MemL z xs -> MemL z ys) ->
      xs.length <= ys.length := by
  intro xs; induction xs with
  | nil => intro ys _ _; exact Nat.zero_le _
  | cons x xs ih =>
    intro ys hnd hsub; cases hnd with | cons hnot hnd_xs =>
      have hx : MemL x ys := hsub x List.mem_cons_self
      have hlen := length_eraseOne_of_mem hx
      have hle := ih (eraseOne x ys) hnd_xs (fun z hz =>
        mem_eraseOne_ne (fun hzx => hnot (by rw [hzx] at hz; exact hz))
          (hsub z (List.mem_cons_of_mem x hz)))
      simp only [List.length_cons]; omega

private def allFinAux : (k n : Nat) -> k <= n -> List (Fin n)
  | 0, _, _ => []
  | k + 1, n, hk => Fin.mk k hk :: allFinAux k n (Nat.le_of_succ_le hk)

private theorem mem_allFinAux {n : Nat} :
    forall (k : Nat) (hk : k <= n) (i : Fin n), i.val < k -> MemL i (allFinAux k n hk) := by
  intro k; induction k with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro hk i hi; simp only [allFinAux]; by_cases heq : i.val = k
    . have hieq : i = Fin.mk k hk := Fin.ext heq; rw [hieq]; exact List.mem_cons_self
    . exact List.mem_cons_of_mem _ (ih (Nat.le_of_succ_le hk) i (by omega))

private theorem val_lt_of_mem_allFinAux {n : Nat} :
    forall (k : Nat) (hk : k <= n) (i : Fin n), MemL i (allFinAux k n hk) -> i.val < k := by
  intro k; induction k with
  | zero => intro _ i hi; cases hi
  | succ k ih =>
    intro hk i hi; simp only [allFinAux] at hi; cases List.mem_cons.mp hi with
    | inl h => rw [h]; exact Nat.lt_succ_self k
    | inr h => exact Nat.lt_trans (ih (Nat.le_of_succ_le hk) i h) (Nat.lt_succ_self k)

private theorem noDup_allFinAux {n : Nat} : forall (k : Nat) (hk : k <= n), NoDup (allFinAux k n hk) := by
  intro k; induction k with
  | zero => intro _; exact NoDup.nil
  | succ k ih =>
    intro hk; simp only [allFinAux]
    exact NoDup.cons (fun hm => Nat.lt_irrefl k (val_lt_of_mem_allFinAux k _ _ hm)) (ih _)

/-- Complete duplicate-free list of all elements of `Fin n`. -/
def allFin (n : Nat) : List (Fin n) := allFinAux n n (Nat.le_refl n)

/-- Every `i : Fin n` belongs to `allFin n`. -/
theorem mem_allFin {n : Nat} (i : Fin n) : MemL i (allFin n) := mem_allFinAux n (Nat.le_refl n) i i.isLt

/-- `allFin n` is duplicate-free. -/
theorem noDup_allFin (n : Nat) : NoDup (allFin n) := noDup_allFinAux n (Nat.le_refl n)

private theorem length_allFinAux {n : Nat} : forall (k : Nat) (hk : k <= n), (allFinAux k n hk).length = k := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih => intro hk; simp only [allFinAux, List.length_cons, ih (Nat.le_of_succ_le hk)]

/-- Length of `allFin n` equals `n`. -/
theorem length_allFin (n : Nat) : (allFin n).length = n := length_allFinAux n (Nat.le_refl n)

private def decForallFinAux {n : Nat} (P : Fin n -> Prop) [hP : forall i, Decidable (P i)] :
    forall (k : Nat), k <= n -> Decidable (forall i : Fin n, i.val < k -> P i)
  | 0, _ => isTrue (fun _ hi => absurd hi (Nat.not_lt_zero _))
  | k + 1, hk => match hP (Fin.mk k hk), decForallFinAux P k (Nat.le_of_succ_le hk) with
    | isTrue hp, isTrue hrest => isTrue (fun i hi => by
        by_cases h : i.val = k
        . have hieq : i = Fin.mk k hk := Fin.ext h; rw [hieq]; exact hp
        . exact hrest i (by omega))
    | isFalse hnp, _ => isFalse (fun hall => hnp (hall (Fin.mk k hk) (Nat.lt_succ_self k)))
    | _, isFalse hnrest => isFalse (fun hall => hnrest (fun i hi => hall i (Nat.lt_succ_of_lt hi)))

/-- Decidable `forall i : Fin n, P i` whenever `P` is pointwise decidable. -/
def decForallFin {n : Nat} (P : Fin n -> Prop) [forall i, Decidable (P i)] : Decidable (forall i : Fin n, P i) :=
  match decForallFinAux P n (Nat.le_refl n) with
  | isTrue h => isTrue (fun i => h i i.isLt)
  | isFalse hn => isFalse (fun hall => hn (fun i _ => hall i))

/-- Decidable equality for functions `Fin n -> alpha` given `[DecidableEq alpha]`. -/
instance instDecidableEqFinFun {n : Nat} {alpha : Type} [DecidableEq alpha] : DecidableEq (Fin n -> alpha) :=
  fun f g => match decForallFin (fun i => f i = g i) with
    | isTrue h => isTrue (funext h)
    | isFalse hn => isFalse (fun heq => hn (fun i => by rw [heq]))

/-- Auxiliary fold over `[0, ..., k - 1]` of `Fin n`. -/
def finFoldAux {alpha : Type} {n : Nat} (init : alpha) (step : Fin n -> alpha -> alpha) :
    (k : Nat) -> k <= n -> alpha
  | 0, _ => init
  | k + 1, hk => step (Fin.mk k hk) (finFoldAux init step k (Nat.le_of_succ_le hk))

/-- Folds `step` over all `Fin n` indices. -/
def finFold {alpha : Type} (n : Nat) (init : alpha) (step : Fin n -> alpha -> alpha) : alpha :=
  finFoldAux init step n (Nat.le_refl n)

/-- Maximum of `f : Fin n -> alpha` using bottom element `bot` and join `join`. -/
def finMax {alpha : Type} (n : Nat) (bot : alpha) (join : alpha -> alpha -> alpha) (f : Fin n -> alpha) : alpha :=
  finFold n bot (fun i acc => join acc (f i))

/-- Constructive duplicate-free deduplication of a list. -/
def dedup {alpha : Type} [DecidableEq alpha] : List alpha -> List alpha
  | [] => []
  | x :: xs => let rest := dedup xs; if MemL x rest then rest else x :: rest

/-- `dedup xs` has no duplicates. -/
theorem noDup_dedup {alpha : Type} [DecidableEq alpha] (xs : List alpha) : NoDup (dedup xs) := by
  induction xs with
  | nil => exact NoDup.nil
  | cons x xs ih =>
    simp only [dedup]; by_cases hx : MemL x (dedup xs)
    . rw [ite_eq_left hx]; exact ih
    . rw [ite_eq_right hx]; exact NoDup.cons hx ih

/-- Membership in `dedup xs` coincides with membership in `xs`. -/
theorem mem_dedup_iff {alpha : Type} [DecidableEq alpha] (xs : List alpha) (z : alpha) :
    MemL z (dedup xs) <-> MemL z xs := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    simp only [dedup]; by_cases hx : MemL x (dedup xs)
    . rw [ite_eq_left hx]; constructor
      . intro hz; exact List.mem_cons_of_mem x (ih.mp hz)
      . intro hz; cases List.mem_cons.mp hz with | inl hzx => rw [hzx]; exact hx | inr hzs => exact ih.mpr hzs
    . rw [ite_eq_right hx]; constructor
      . intro hz; cases List.mem_cons.mp hz with
        | inl hzx => rw [hzx]; exact List.mem_cons_self | inr hzs => exact List.mem_cons_of_mem x (ih.mp hzs)
      . intro hz; cases List.mem_cons.mp hz with
        | inl hzx => rw [hzx]; exact List.mem_cons_self | inr hzs => exact List.mem_cons_of_mem x (ih.mpr hzs)

/-- Enumerates all functions `Fin k -> alpha` with outputs in `vals`. -/
def allFinFuns {alpha : Type} (vals : List alpha) : (k : Nat) -> List (Fin k -> alpha)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 => (allFinFuns vals k).flatMap fun f => vals.map fun v =>
      fun i : Fin (k + 1) => if h : i.val < k then f (Fin.mk i.val h) else v

/-- Every function `g : Fin k -> alpha` whose codomain is covered by `vals` lies in `allFinFuns`. -/
theorem mem_allFinFuns {alpha : Type} (vals : List alpha) (hvals : forall a : alpha, MemL a vals) :
    forall (k : Nat) (g : Fin k -> alpha), MemL g (allFinFuns vals k) := by
  intro k; induction k with
  | zero =>
    intro g; simp only [allFinFuns]
    have hg : g = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
    rw [hg]; exact List.mem_cons_self
  | succ k ih =>
    intro g; let f : Fin k -> alpha := fun i => g (Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))
    let v : alpha := g (Fin.mk k (Nat.lt_succ_self k))
    have hgf : g = (fun i : Fin (k + 1) => if h : i.val < k then f (Fin.mk i.val h) else v) := by
      funext i; by_cases hi : i.val < k
      . simp only [hi, dite_true, f]
      . have heq : i.val = k := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi)
        have hieq : i = Fin.mk k (Nat.lt_succ_self k) := Fin.ext heq
        rw [hieq]; have hnk : Not (k < k) := Nat.lt_irrefl k; simp only [hnk, dite_false, v]
    rw [hgf]; simp only [allFinFuns, List.mem_flatMap, List.mem_map]
    exact Exists.intro f (And.intro (ih f) (Exists.intro v (And.intro (hvals v) rfl)))

/-! ## Section 2: Tropical Semirings (`NMax`, `OmegaBar`, `Omega`) and Lemma 4.2 -/

/-- Tropical semiring `NMax = Nat union {-infty}` with `(max, +)`. -/
inductive NMax : Type where | negInf : NMax | fin (n : Nat) : NMax deriving DecidableEq, Repr

namespace NMax
/-- Semiring addition (`max`) in `NMax`. -/
def max : NMax -> NMax -> NMax | .negInf, y => y | x, .negInf => x | .fin a, .fin b => .fin (Nat.max a b)
/-- Semiring multiplication (`+`) in `NMax`. -/
def add : NMax -> NMax -> NMax | .negInf, _ => .negInf | _, .negInf => .negInf | .fin a, .fin b => .fin (a + b)
/-- Natural ordering on `NMax`. -/
def le : NMax -> NMax -> Prop | .negInf, _ => True | .fin _, .negInf => False | .fin a, .fin b => a <= b
instance (x y : NMax) : Decidable (le x y) := match x, y with
  | .negInf, _ => isTrue trivial | .fin _, .negInf => isFalse (fun h => h)
  | .fin a, .fin b => inferInstanceAs (Decidable (a <= b))
/-- Natural scalar multiplication `c * x` in `NMax`. -/
def scale (c : Nat) : NMax -> NMax | .negInf => .negInf | .fin n => .fin (c * n)
/-- Reflexivity of `NMax.le`. -/
theorem le_refl (x : NMax) : le x x := by cases x with | negInf => trivial | fin n => exact Nat.le_refl n
/-- Transitivity of `NMax.le`. -/
theorem le_trans {x y z : NMax} (h1 : le x y) (h2 : le y z) : le x z := by
  cases x with | negInf => trivial | fin a => cases y with | negInf => cases h1 | fin b =>
    cases z with | negInf => cases h2 | fin c => exact Nat.le_trans h1 h2
/-- Antisymmetry of `NMax.le`. -/
theorem le_antisymm {x y : NMax} (h1 : le x y) (h2 : le y x) : x = y := by
  cases x with
  | negInf => cases y with | negInf => rfl | fin _ => cases h2
  | fin a => cases y with | negInf => cases h1 | fin b => exact congrArg NMax.fin (Nat.le_antisymm h1 h2)
/-- `x <= max x y`. -/
theorem le_max_left (x y : NMax) : le x (max x y) := by
  cases x with
  | negInf => trivial
  | fin a => cases y with | negInf => exact Nat.le_refl a | fin b => exact Nat.le_max_left a b
/-- `y <= max x y`. -/
theorem le_max_right (x y : NMax) : le y (max x y) := by
  cases x with
  | negInf => exact le_refl y
  | fin a => cases y with | negInf => trivial | fin b => exact Nat.le_max_right a b
/-- `max x y <= z`. -/
theorem max_le {x y z : NMax} (hx : le x z) (hy : le y z) : le (max x y) z := by
  cases x with | negInf => exact hy | fin a => cases y with | negInf => exact hx | fin b =>
    cases z with | negInf => cases hx | fin c => exact Nat.max_le.mpr (And.intro hx hy)
/-- `max x y` equals `x` or `y`. -/
theorem max_eq_cases (x y : NMax) : max x y = x \/ max x y = y := by
  cases x with | negInf => exact Or.inr rfl | fin a => cases y with | negInf => exact Or.inl rfl | fin b =>
    by_cases h : a <= b
    . exact Or.inr (congrArg NMax.fin (Nat.max_eq_right h))
    . exact Or.inl (congrArg NMax.fin (Nat.max_eq_left (Nat.le_of_not_le h)))
/-- Commutativity of `NMax.add`. -/
theorem add_comm (x y : NMax) : add x y = add y x := by cases x <;> cases y <;> simp [add, Nat.add_comm]
/-- Associativity of `NMax.add`. -/
theorem add_assoc (x y z : NMax) : add (add x y) z = add x (add y z) := by
  cases x <;> cases y <;> cases z <;> simp [add, Nat.add_assoc]
/-- Left identity `0 + x = x`. -/
theorem zero_add (x : NMax) : add (.fin 0) x = x := by cases x <;> simp [add]
/-- Right identity `x + 0 = x`. -/
theorem add_zero (x : NMax) : add x (.fin 0) = x := by cases x <;> simp [add]
/-- Left distributivity of `add` over `max`. -/
theorem add_max (x y z : NMax) : add x (max y z) = max (add x y) (add x z) := by
  cases x with | negInf => rfl | fin a => cases y with | negInf => simp [add, max] | fin b =>
    cases z with
    | negInf => simp [add, max]
    | fin c => simp only [add, max]; exact congrArg NMax.fin (Nat.add_max_add_left a b c).symm
/-- Right distributivity of `add` over `max`. -/
theorem max_add (x y z : NMax) : add (max x y) z = max (add x z) (add y z) := by
  rw [add_comm, add_max, add_comm z x, add_comm z y]
/-- Monotonicity of `NMax.add`. -/
theorem add_le_add {a b c d : NMax} (hab : le a b) (hcd : le c d) : le (add a c) (add b d) := by
  cases a with | negInf => trivial | fin _ => cases b with | negInf => cases hab | fin _ =>
    cases c with
    | negInf => trivial
    | fin _ => cases d with | negInf => cases hcd | fin _ => exact Nat.add_le_add hab hcd
/-- Monotonicity of `NMax.scale`. -/
theorem scale_le_scale {c : Nat} {a b : NMax} (hab : le a b) : le (scale c a) (scale c b) := by
  cases a with
  | negInf => trivial
  | fin _ => cases b with | negInf => cases hab | fin _ => exact Nat.mul_le_mul_left c hab
end NMax

/-- Three-element projection semiring `OmegaBar = {-infty, 0, 1}`. -/
inductive OmegaBar : Type where | negInf : OmegaBar | zero : OmegaBar | one : OmegaBar deriving DecidableEq, Repr

namespace OmegaBar
/-- Semiring addition (`max`) in `OmegaBar`. -/
def max : OmegaBar -> OmegaBar -> OmegaBar
  | .negInf, y => y | x, .negInf => x | .zero, y => y | x, .zero => x | .one, .one => .one
/-- Semiring multiplication (`+`) in `OmegaBar`. -/
def add : OmegaBar -> OmegaBar -> OmegaBar
  | .negInf, _ => .negInf | _, .negInf => .negInf | .zero, y => y | x, .zero => x | .one, .one => .one
/-- Linear order on `OmegaBar`. -/
def le : OmegaBar -> OmegaBar -> Prop
  | .negInf, _ => True | .zero, .negInf => False | .zero, _ => True | .one, .one => True | .one, _ => False
instance (x y : OmegaBar) : Decidable (le x y) := match x, y with
  | .negInf, _ => isTrue trivial | .zero, .negInf => isFalse (fun h => h) | .zero, .zero => isTrue trivial
  | .zero, .one => isTrue trivial | .one, .one => isTrue trivial
  | .one, .negInf => isFalse (fun h => h) | .one, .zero => isFalse (fun h => h)
/-- Reflexivity of `OmegaBar.le`. -/
theorem le_refl (x : OmegaBar) : le x x := by cases x <;> trivial
/-- Transitivity of `OmegaBar.le`. -/
theorem le_trans {x y z : OmegaBar} (h1 : le x y) (h2 : le y z) : le x z := by
  cases x <;> cases y <;> cases z <;> simp_all [le]
/-- Antisymmetry of `OmegaBar.le`. -/
theorem le_antisymm {x y : OmegaBar} (h1 : le x y) (h2 : le y x) : x = y := by cases x <;> cases y <;> simp_all [le]
/-- `x <= max x y`. -/
theorem le_max_left (x y : OmegaBar) : le x (max x y) := by cases x <;> cases y <;> trivial
/-- `y <= max x y`. -/
theorem le_max_right (x y : OmegaBar) : le y (max x y) := by cases x <;> cases y <;> trivial
/-- `max x y <= z`. -/
theorem max_le {x y z : OmegaBar} (hx : le x z) (hy : le y z) : le (max x y) z := by
  cases x <;> cases y <;> cases z <;> simp_all [le, max]
/-- `max x y` equals `x` or `y`. -/
theorem max_eq_cases (x y : OmegaBar) : max x y = x \/ max x y = y := by cases x <;> cases y <;> simp [max]
/-- Associativity of `OmegaBar.add`. -/
theorem add_assoc (x y z : OmegaBar) : add (add x y) z = add x (add y z) := by cases x <;> cases y <;> cases z <;> rfl
/-- Monotonicity of `OmegaBar.add`. -/
theorem add_le_add {a b c d : OmegaBar} (hab : le a b) (hcd : le c d) : le (add a c) (add b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [le, add]
end OmegaBar

/-- Four-element asymptotic semiring `Omega = {-infty, 0, 1, infty}`. -/
inductive Omega : Type where | negInf : Omega | zero : Omega | one : Omega | infty : Omega deriving DecidableEq, Repr

namespace Omega
/-- Semiring addition (`max`) in `Omega`. -/
def max : Omega -> Omega -> Omega
  | .negInf, y => y | x, .negInf => x | .infty, _ => .infty | _, .infty => .infty
  | .zero, y => y | x, .zero => x | .one, .one => .one
/-- Semiring multiplication (`+`) in `Omega`. -/
def add : Omega -> Omega -> Omega
  | .negInf, _ => .negInf | _, .negInf => .negInf | .zero, y => y | x, .zero => x
  | .infty, _ => .infty | _, .infty => .infty | .one, .one => .one
/-- Linear order on `Omega`. -/
def le : Omega -> Omega -> Prop
  | .negInf, _ => True | .zero, .negInf => False | .zero, _ => True | .one, .negInf => False
  | .one, .zero => False | .one, _ => True | .infty, .infty => True | .infty, _ => False
instance (x y : Omega) : Decidable (le x y) := match x, y with
  | .negInf, _ => isTrue trivial | .zero, .negInf => isFalse (fun h => h) | .zero, .zero => isTrue trivial
  | .zero, .one => isTrue trivial | .zero, .infty => isTrue trivial | .one, .negInf => isFalse (fun h => h)
  | .one, .zero => isFalse (fun h => h) | .one, .one => isTrue trivial | .one, .infty => isTrue trivial
  | .infty, .infty => isTrue trivial | .infty, .negInf => isFalse (fun h => h)
  | .infty, .zero => isFalse (fun h => h) | .infty, .one => isFalse (fun h => h)
/-- Projection `Omega -> OmegaBar` mapping `infty` to `1`. -/
def bar : Omega -> OmegaBar | .negInf => .negInf | .zero => .zero | .one => .one | .infty => .one
/-- Embedding `OmegaBar -> Omega`. -/
def ofBar : OmegaBar -> Omega | .negInf => .negInf | .zero => .zero | .one => .one
/-- Scalar stabilisation `x^#`. -/
def stab : Omega -> Omega | .negInf => .negInf | .zero => .zero | .one => .infty | .infty => .infty
/-- Reflexivity of `Omega.le`. -/
theorem le_refl (x : Omega) : le x x := by cases x <;> trivial
/-- Transitivity of `Omega.le`. -/
theorem le_trans {x y z : Omega} (h1 : le x y) (h2 : le y z) : le x z := by
  cases x <;> cases y <;> cases z <;> simp_all [le]
/-- Antisymmetry of `Omega.le`. -/
theorem le_antisymm {x y : Omega} (h1 : le x y) (h2 : le y x) : x = y := by cases x <;> cases y <;> simp_all [le]
/-- `x <= max x y`. -/
theorem le_max_left (x y : Omega) : le x (max x y) := by cases x <;> cases y <;> trivial
/-- `y <= max x y`. -/
theorem le_max_right (x y : Omega) : le y (max x y) := by cases x <;> cases y <;> trivial
/-- `max x y <= z`. -/
theorem max_le {x y z : Omega} (hx : le x z) (hy : le y z) : le (max x y) z := by
  cases x <;> cases y <;> cases z <;> simp_all [le, max]
/-- `max x y` equals `x` or `y`. -/
theorem max_eq_cases (x y : Omega) : max x y = x \/ max x y = y := by cases x <;> cases y <;> simp [max]
/-- Associativity of `Omega.add`. -/
theorem add_assoc (x y z : Omega) : add (add x y) z = add x (add y z) := by cases x <;> cases y <;> cases z <;> rfl
/-- Monotonicity of `Omega.add`. -/
theorem add_le_add {a b c d : Omega} (hab : le a b) (hcd : le c d) : le (add a c) (add b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [le, add]
/-- `bar` commutes with `max`. -/
theorem bar_max (x y : Omega) : bar (max x y) = OmegaBar.max (bar x) (bar y) := by cases x <;> cases y <;> rfl
/-- `bar` commutes with `add`. -/
theorem bar_add (x y : Omega) : bar (add x y) = OmegaBar.add (bar x) (bar y) := by cases x <;> cases y <;> rfl
/-- `bar` is monotone. -/
theorem bar_mono {x y : Omega} (h : le x y) : OmegaBar.le (bar x) (bar y) := by
  cases x <;> cases y <;> simp_all [le, bar, OmegaBar.le]
/-- `bar (stab x) = bar x`. -/
theorem bar_stab (x : Omega) : bar (stab x) = bar x := by cases x <;> rfl
/-- `ofBar (bar x) <= x`. -/
theorem ofBar_bar_le (x : Omega) : le (ofBar (bar x)) x := by cases x <;> trivial
/-- `bar (ofBar x) = x`. -/
theorem bar_ofBar (x : OmegaBar) : bar (ofBar x) = x := by cases x <;> rfl
/-- `ofBar` is monotone. -/
theorem ofBar_mono {x y : OmegaBar} (h : OmegaBar.le x y) : le (ofBar x) (ofBar y) := by
  cases x <;> cases y <;> simp_all [OmegaBar.le, ofBar, le]
/-- `ofBar` commutes with `max`. -/
theorem ofBar_max (x y : OmegaBar) : ofBar (OmegaBar.max x y) = max (ofBar x) (ofBar y) := by
  cases x <;> cases y <;> rfl
/-- `ofBar` commutes with `add`. -/
theorem ofBar_add (x y : OmegaBar) : ofBar (OmegaBar.add x y) = add (ofBar x) (ofBar y) := by
  cases x <;> cases y <;> rfl
end Omega

/-- Projection `NMax.bar : NMax -> OmegaBar` (Lemma 4.2 scalar map). -/
def NMax.bar : NMax -> OmegaBar | .negInf => .negInf | .fin 0 => .zero | .fin (_ + 1) => .one

/-- Lemma 4.2(1): `a <= b` in `NMax` implies `bar a <= bar b`. -/
theorem lem4_2_le {a b : NMax} (h : NMax.le a b) : OmegaBar.le (NMax.bar a) (NMax.bar b) := by
  cases a with | negInf => trivial | fin x => cases b with | negInf => cases h | fin y =>
    cases x with | zero => cases y <;> trivial | succ x' => cases y with
      | zero => simp only [NMax.le] at h; omega | succ _ => trivial

/-- Lemma 4.2(2): `bar (a + b) = bar a + bar b` from `NMax` to `OmegaBar`. -/
theorem lem4_2_add (a b : NMax) : NMax.bar (NMax.add a b) = OmegaBar.add (NMax.bar a) (NMax.bar b) := by
  cases a with | negInf => cases b <;> rfl | fin x => cases b with | negInf => cases x <;> rfl | fin y =>
    cases x with | zero => cases y <;> rfl | succ x' => cases y with
      | zero => simp [NMax.add, NMax.bar, OmegaBar.add]
      | succ y' => have hnz : x' + 1 + (y' + 1) = (x' + y' + 1) + 1 := by omega
                   simp only [NMax.add]; rw [hnz]; rfl

/-- `NMax.bar` commutes with `max`. -/
theorem nmax_bar_max (a b : NMax) : NMax.bar (NMax.max a b) = OmegaBar.max (NMax.bar a) (NMax.bar b) := by
  cases a with | negInf => rfl | fin x => cases b with | negInf => cases x <;> rfl | fin y =>
    cases x with | zero => cases y <;> rfl | succ x' => cases y with
      | zero => simp [NMax.max, NMax.bar, OmegaBar.max]
      | succ y' =>
        have hge : Nat.max (x' + 1) (y' + 1) = Nat.max x' y' + 1 := by
          by_cases h : x' <= y' <;> simp [Nat.max_def, h] <;> omega
        simp only [NMax.max, hge, NMax.bar, OmegaBar.max]

/-- `NMax.bar a = OmegaBar.negInf` iff `a = NMax.negInf`. -/
theorem nmax_bar_eq_negInf_iff (a : NMax) : NMax.bar a = OmegaBar.negInf <-> a = NMax.negInf := by
  cases a with
  | negInf => exact Iff.intro (fun _ => rfl) (fun _ => rfl)
  | fin n => cases n with
    | zero => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
    | succ _ => exact Iff.intro (fun h => by cases h) (fun h => by cases h)

/-- `NMax.bar a = OmegaBar.one` iff `NMax.le (.fin 1) a`. -/
theorem nmax_bar_eq_one_iff (a : NMax) : NMax.bar a = OmegaBar.one <-> NMax.le (.fin 1) a := by
  cases a with
  | negInf => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | fin n => cases n with
    | zero => exact Iff.intro (fun h => by cases h) (fun h => by simp [NMax.le] at h)
    | succ k => exact Iff.intro (fun _ => by change 1 <= k + 1; omega) (fun _ => rfl)

/-! ## Section 3: Tropical Matrices, Path-Idempotents, Stabilisation, and Flattening -/

/-- Tropical semiring interface `(bot, one, join, add, le)` unified across `NMax`, `OmegaBar`, `Omega`. -/
structure SemiringOps (alpha : Type) where
  -- Additive identity (`-infty`).
  bot : alpha
  -- Multiplicative identity (`0`).
  one : alpha
  -- Binary join (`max`).
  join : alpha -> alpha -> alpha
  -- Semiring multiplication (`+`).
  add : alpha -> alpha -> alpha
  -- Linear order.
  le : alpha -> alpha -> Prop
  -- `bot <= x`.
  bot_le : forall x, le bot x
  -- `le` is reflexive.
  le_refl : forall x, le x x
  -- `le` is transitive.
  le_trans : forall {x y z}, le x y -> le y z -> le x z
  -- `le` is antisymmetric.
  le_antisymm : forall {x y}, le x y -> le y x -> x = y
  -- `x <= join x y`.
  le_join_left : forall x y, le x (join x y)
  -- `y <= join x y`.
  le_join_right : forall x y, le y (join x y)
  -- `join x y <= z`.
  join_le : forall {x y z}, le x z -> le y z -> le (join x y) z
  -- `join x y` equals `x` or `y`.
  join_cases : forall x y, join x y = x \/ join x y = y
  -- `join bot x = x`.
  bot_join : forall x, join bot x = x
  -- `add` is associative.
  add_assoc : forall a b c, add (add a b) c = add a (add b c)
  -- `add bot a = bot`.
  bot_add : forall a, add bot a = bot
  -- `add a bot = bot`.
  add_bot : forall a, add a bot = bot
  -- `add one a = a`.
  one_add : forall a, add one a = a
  -- `add a one = a`.
  add_one : forall a, add a one = a
  -- `add` is monotone.
  add_le_add : forall {a b c d}, le a b -> le c d -> le (add a c) (add b d)

/-- `SemiringOps` for `NMax`. -/
def srNMax : SemiringOps NMax where
  bot := .negInf; one := .fin 0; join := NMax.max; add := NMax.add; le := NMax.le
  bot_le := fun _ => trivial; le_refl := NMax.le_refl; le_trans := NMax.le_trans
  le_antisymm := NMax.le_antisymm; le_join_left := NMax.le_max_left; le_join_right := NMax.le_max_right
  join_le := NMax.max_le; join_cases := NMax.max_eq_cases; bot_join := fun _ => rfl
  add_assoc := NMax.add_assoc; bot_add := fun _ => rfl; add_bot := fun a => by cases a <;> rfl
  one_add := NMax.zero_add; add_one := NMax.add_zero; add_le_add := NMax.add_le_add

/-- `SemiringOps` for `OmegaBar`. -/
def srOmegaBar : SemiringOps OmegaBar where
  bot := .negInf; one := .zero; join := OmegaBar.max; add := OmegaBar.add; le := OmegaBar.le
  bot_le := fun _ => trivial; le_refl := OmegaBar.le_refl; le_trans := OmegaBar.le_trans
  le_antisymm := OmegaBar.le_antisymm; le_join_left := OmegaBar.le_max_left; le_join_right := OmegaBar.le_max_right
  join_le := OmegaBar.max_le; join_cases := OmegaBar.max_eq_cases; bot_join := fun _ => rfl
  add_assoc := OmegaBar.add_assoc; bot_add := fun _ => rfl
  add_bot := fun a => by cases a <;> rfl
  one_add := fun a => by cases a <;> rfl
  add_one := fun a => by cases a <;> rfl
  add_le_add := OmegaBar.add_le_add

/-- `SemiringOps` for `Omega`. -/
def srOmega : SemiringOps Omega where
  bot := .negInf; one := .zero; join := Omega.max; add := Omega.add; le := Omega.le
  bot_le := fun _ => trivial; le_refl := Omega.le_refl; le_trans := Omega.le_trans
  le_antisymm := Omega.le_antisymm; le_join_left := Omega.le_max_left; le_join_right := Omega.le_max_right
  join_le := Omega.max_le; join_cases := Omega.max_eq_cases; bot_join := fun _ => rfl
  add_assoc := Omega.add_assoc; bot_add := fun _ => rfl
  add_bot := fun a => by cases a <;> rfl
  one_add := fun a => by cases a <;> rfl
  add_one := fun a => by cases a <;> rfl
  add_le_add := Omega.add_le_add

private theorem le_finFoldMaxAux {alpha : Type} (sr : SemiringOps alpha) {n : Nat} (f : Fin n -> alpha) :
    forall (k : Nat) (hk : k <= n) (i : Fin n), i.val < k ->
      sr.le (f i) (finFoldAux sr.bot (fun j acc => sr.join acc (f j)) k hk) := by
  intro k; induction k with | zero => intro _ i hi; omega | succ k ih =>
    intro hk i hi; simp only [finFoldAux]; by_cases he : i.val = k
    . have hieq : i = Fin.mk k hk := Fin.ext he; rw [hieq]; exact sr.le_join_right _ _
    . exact sr.le_trans (ih (Nat.le_of_succ_le hk) i (by omega)) (sr.le_join_left _ _)

/-- Every `f i` is bounded above by `finMax n sr.bot sr.join f`. -/
theorem le_finMax {alpha : Type} (sr : SemiringOps alpha) {n : Nat} (f : Fin n -> alpha) (i : Fin n) :
    sr.le (f i) (finMax n sr.bot sr.join f) := le_finFoldMaxAux sr f n (Nat.le_refl n) i i.isLt

private theorem finFoldMaxAux_le {alpha : Type} (sr : SemiringOps alpha) {n : Nat} (f : Fin n -> alpha)
    (b : alpha) : forall (k : Nat) (hk : k <= n), (forall i : Fin n, i.val < k -> sr.le (f i) b) ->
      sr.le (finFoldAux sr.bot (fun j acc => sr.join acc (f j)) k hk) b := by
  intro k; induction k with | zero => intro _ _; exact sr.bot_le b | succ k ih =>
    intro hk hle; simp only [finFoldAux]
    exact sr.join_le (ih _ (fun i hi => hle i (Nat.lt_succ_of_lt hi))) (hle (Fin.mk k hk) (Nat.lt_succ_self k))

/-- If every `f i <= b`, then `finMax n sr.bot sr.join f <= b`. -/
theorem finMax_le {alpha : Type} (sr : SemiringOps alpha) {n : Nat} (f : Fin n -> alpha) (b : alpha)
    (hle : forall i : Fin n, sr.le (f i) b) : sr.le (finMax n sr.bot sr.join f) b :=
  finFoldMaxAux_le sr f b n (Nat.le_refl n) (fun i _ => hle i)

private theorem exists_eq_finFoldMaxAux {alpha : Type} (sr : SemiringOps alpha) {n : Nat} (f : Fin n -> alpha) :
    forall (k : Nat) (hk : k <= n), 0 < k ->
      exists i : Fin n, i.val < k /\ finFoldAux sr.bot (fun j acc => sr.join acc (f j)) k hk = f i := by
  intro k; induction k with | zero => intro _ h0; omega | succ k ih =>
    intro hk _; simp only [finFoldAux]; cases k with
    | zero => simp only [finFoldAux]; exact Exists.intro (Fin.mk 0 hk) (And.intro (Nat.lt_succ_self 0) (sr.bot_join _))
    | succ k' =>
      cases ih (Nat.le_of_succ_le hk) (Nat.succ_pos k') with | intro j hj =>
        rw [hj.2]; cases sr.join_cases (f j) (f (Fin.mk (k' + 1) hk)) with
        | inl h => exact Exists.intro j (And.intro (Nat.lt_succ_of_lt hj.1) h)
        | inr h => exact Exists.intro (Fin.mk (k' + 1) hk) (And.intro (Nat.lt_succ_self (k' + 1)) h)

/-- For `0 < n`, `finMax n sr.bot sr.join f` is attained at some index `i : Fin n`. -/
theorem exists_eq_finMax {alpha : Type} (sr : SemiringOps alpha) {n : Nat} (hn : 0 < n)
    (f : Fin n -> alpha) : exists i : Fin n, finMax n sr.bot sr.join f = f i :=
  match exists_eq_finFoldMaxAux sr f n (Nat.le_refl n) hn with | Exists.intro i hi => Exists.intro i hi.2

private theorem finFoldMaxAux_map {alpha beta : Type} (bot1 : alpha) (join1 : alpha -> alpha -> alpha)
    (bot2 : beta) (join2 : beta -> beta -> beta) (phi : alpha -> beta)
    (hbot : phi bot1 = bot2) (hjoin : forall x y, phi (join1 x y) = join2 (phi x) (phi y))
    {n : Nat} (f : Fin n -> alpha) : forall (k : Nat) (hk : k <= n),
      phi (finFoldAux bot1 (fun j acc => join1 acc (f j)) k hk) =
        finFoldAux bot2 (fun j acc => join2 acc (phi (f j))) k hk := by
  intro k; induction k with | zero => intro _; exact hbot | succ k ih =>
    intro hk; simp only [finFoldAux]; rw [hjoin, ih (Nat.le_of_succ_le hk)]

/-- Map preservation for `finMax`. -/
theorem finMax_map {alpha beta : Type} (bot1 : alpha) (join1 : alpha -> alpha -> alpha)
    (bot2 : beta) (join2 : beta -> beta -> beta) (phi : alpha -> beta)
    (hbot : phi bot1 = bot2) (hjoin : forall x y, phi (join1 x y) = join2 (phi x) (phi y))
    {n : Nat} (f : Fin n -> alpha) :
    phi (finMax n bot1 join1 f) = finMax n bot2 join2 (fun i => phi (f i)) :=
  finFoldMaxAux_map bot1 join1 bot2 join2 phi hbot hjoin f n (Nat.le_refl n)

/-- Pointwise monotonicity for `finMax`. -/
theorem finMax_mono {alpha : Type} (sr : SemiringOps alpha) {n : Nat} (f g : Fin n -> alpha)
    (hle : forall i, sr.le (f i) (g i)) :
    sr.le (finMax n sr.bot sr.join f) (finMax n sr.bot sr.join g) :=
  finMax_le sr f _ (fun i => sr.le_trans (hle i) (le_finMax sr g i))

/-- Matrices of dimension `m x n` over `alpha`. -/
abbrev Mat (alpha : Type) (m n : Nat) : Type := Fin m -> Fin n -> alpha

namespace Mat

/-- Tropical matrix product `(A otimes B)_{i, j} = max_k (A_{i, k} + B_{k, j})`. -/
def mul {alpha : Type} (sr : SemiringOps alpha) {m n p : Nat}
    (A : Mat alpha m n) (B : Mat alpha n p) : Mat alpha m p :=
  fun i j => finMax n sr.bot sr.join (fun k => sr.add (A i k) (B k j))

/-- Identity matrix over `sr`. -/
def idMat {alpha : Type} (sr : SemiringOps alpha) (n : Nat) : Mat alpha n n :=
  fun i j => if i = j then sr.one else sr.bot

/-- Pointwise order `A <= B` on matrices. -/
def le {alpha : Type} (sr : SemiringOps alpha) {m n : Nat} (A B : Mat alpha m n) : Prop :=
  forall i j, sr.le (A i j) (B i j)

/-- Entrywise lower bound `A_{i,k} + B_{k,j} <= (A * B)_{i,j}`. -/
theorem add_le_mul {alpha : Type} (sr : SemiringOps alpha) {m n p : Nat}
    (A : Mat alpha m n) (B : Mat alpha n p) (i : Fin m) (k : Fin n) (j : Fin p) :
    sr.le (sr.add (A i k) (B k j)) (mul sr A B i j) :=
  le_finMax sr (fun k' => sr.add (A i k') (B k' j)) k

/-- Upper bound on `(A * B)_{i,j}` when every term is at most `b`. -/
theorem mul_le_entry {alpha : Type} (sr : SemiringOps alpha) {m n p : Nat}
    (A : Mat alpha m n) (B : Mat alpha n p) (i : Fin m) (j : Fin p) (b : alpha)
    (hle : forall k : Fin n, sr.le (sr.add (A i k) (B k j)) b) : sr.le (mul sr A B i j) b :=
  finMax_le sr (fun k => sr.add (A i k) (B k j)) b hle

/-- Witness attainment for matrix multiplication when `0 < n`. -/
theorem exists_eq_mul {alpha : Type} (sr : SemiringOps alpha) {m n p : Nat} (hn : 0 < n)
    (A : Mat alpha m n) (B : Mat alpha n p) (i : Fin m) (j : Fin p) :
    exists k : Fin n, mul sr A B i j = sr.add (A i k) (B k j) :=
  exists_eq_finMax sr hn (fun k => sr.add (A i k) (B k j))

/-- Pointwise monotonicity of matrix multiplication. -/
theorem mul_le_mul {alpha : Type} (sr : SemiringOps alpha) {m n p : Nat}
    {A A' : Mat alpha m n} {B B' : Mat alpha n p} (hA : le sr A A') (hB : le sr B B') :
    le sr (mul sr A B) (mul sr A' B') :=
  fun i j => finMax_mono sr _ _ (fun k => sr.add_le_add (hA i k) (hB k j))

/-- Associativity of tropical matrix multiplication. -/
theorem mul_assoc {alpha : Type} (sr : SemiringOps alpha) {m n p q : Nat}
    (A : Mat alpha m n) (B : Mat alpha n p) (C : Mat alpha p q) :
    mul sr (mul sr A B) C = mul sr A (mul sr B C) := by
  funext i l; refine sr.le_antisymm ?_ ?_
  . refine mul_le_entry sr _ C i l _ (fun k => ?_)
    cases n with
    | zero => simp only [mul, finMax, finFold, finFoldAux]; rw [sr.bot_add]; exact sr.bot_le _
    | succ n' => cases exists_eq_mul sr (Nat.succ_pos n') A B i k with | intro j hj =>
        rw [hj, sr.add_assoc]
        exact sr.le_trans (sr.add_le_add (sr.le_refl _) (add_le_mul sr B C j k l))
          (add_le_mul sr A (mul sr B C) i j l)
  . refine mul_le_entry sr A _ i l _ (fun j => ?_)
    cases p with
    | zero => simp only [mul, finMax, finFold, finFoldAux]; rw [sr.add_bot]; exact sr.bot_le _
    | succ p' => cases exists_eq_mul sr (Nat.succ_pos p') B C j l with | intro k hk =>
        rw [hk, <- sr.add_assoc]
        exact sr.le_trans (sr.add_le_add (add_le_mul sr A B i j k) (sr.le_refl _))
          (add_le_mul sr (mul sr A B) C i k l)

/-- Left identity law `idMat * A = A`. -/
theorem idMat_mul {alpha : Type} (sr : SemiringOps alpha) {m n : Nat} (A : Mat alpha m n) :
    mul sr (idMat sr m) A = A := by
  funext i j; refine sr.le_antisymm ?_ ?_
  . refine mul_le_entry sr (idMat sr m) A i j (A i j) (fun k => ?_)
    dsimp only [idMat]; by_cases h : i = k
    . rw [ite_eq_left h, sr.one_add, h]; exact sr.le_refl _
    . rw [ite_eq_right h, sr.bot_add]; exact sr.bot_le _
  . have h1 := add_le_mul sr (idMat sr m) A i i j
    dsimp only [idMat] at h1; rw [ite_eq_left (rfl : i = i), sr.one_add] at h1; exact h1

/-- Right identity law `A * idMat = A`. -/
theorem mul_idMat {alpha : Type} (sr : SemiringOps alpha) {m n : Nat} (A : Mat alpha m n) :
    mul sr A (idMat sr n) = A := by
  funext i j; refine sr.le_antisymm ?_ ?_
  . refine mul_le_entry sr A (idMat sr n) i j (A i j) (fun k => ?_)
    dsimp only [idMat]; by_cases h : k = j
    . rw [ite_eq_left h, sr.add_one, h]; exact sr.le_refl _
    . rw [ite_eq_right h, sr.add_bot]; exact sr.bot_le _
  . have h1 := add_le_mul sr A (idMat sr n) i j j
    dsimp only [idMat] at h1; rw [ite_eq_left (rfl : j = j), sr.add_one] at h1; exact h1

/-- Pointwise projection `Mat NMax m n -> Mat OmegaBar m n`. -/
def barNMax {m n : Nat} (M : Mat NMax m n) : Mat OmegaBar m n := fun i j => NMax.bar (M i j)
/-- Pointwise projection `Mat Omega m n -> Mat OmegaBar m n`. -/
def bar {m n : Nat} (M : Mat Omega m n) : Mat OmegaBar m n := fun i j => Omega.bar (M i j)
/-- Pointwise embedding `Mat OmegaBar m n -> Mat Omega m n`. -/
def ofBar {m n : Nat} (M : Mat OmegaBar m n) : Mat Omega m n := fun i j => Omega.ofBar (M i j)

/-- Lemma 4.2(3): `bar (M otimes N) = bar M otimes bar N` from `NMax` to `OmegaBar`. -/
theorem barNMax_mul {m n p : Nat} (M : Mat NMax m n) (N : Mat NMax n p) :
    barNMax (mul srNMax M N) = mul srOmegaBar (barNMax M) (barNMax N) := by
  funext i j; simp only [barNMax, mul, srNMax, srOmegaBar]
  rw [finMax_map NMax.negInf NMax.max OmegaBar.negInf OmegaBar.max NMax.bar rfl nmax_bar_max]
  exact congrArg (finMax n OmegaBar.negInf OmegaBar.max) (funext fun k => lem4_2_add (M i k) (N k j))

/-- `bar (M otimes N) = bar M otimes bar N` from `Omega` to `OmegaBar`. -/
theorem bar_mul {m n p : Nat} (M : Mat Omega m n) (N : Mat Omega n p) :
    bar (mul srOmega M N) = mul srOmegaBar (bar M) (bar N) := by
  funext i j; simp only [bar, mul, srOmega, srOmegaBar]
  rw [finMax_map Omega.negInf Omega.max OmegaBar.negInf OmegaBar.max Omega.bar rfl Omega.bar_max]
  exact congrArg (finMax n OmegaBar.negInf OmegaBar.max) (funext fun k => Omega.bar_add (M i k) (N k j))

/-- `ofBar` preserves matrix multiplication. -/
theorem ofBar_mul {m n p : Nat} (M : Mat OmegaBar m n) (N : Mat OmegaBar n p) :
    ofBar (mul srOmegaBar M N) = mul srOmega (ofBar M) (ofBar N) := by
  funext i j; simp only [ofBar, mul, srOmega, srOmegaBar]
  rw [finMax_map OmegaBar.negInf OmegaBar.max Omega.negInf Omega.max Omega.ofBar rfl Omega.ofBar_max]
  exact congrArg (finMax n Omega.negInf Omega.max) (funext fun k => Omega.ofBar_add (M i k) (N k j))

/-- `bar (ofBar M) = M`. -/
theorem bar_ofBar {m n : Nat} (M : Mat OmegaBar m n) : bar (ofBar M) = M :=
  funext (fun i => funext (fun j => Omega.bar_ofBar (M i j)))
/-- `ofBar (bar M) <= M`. -/
theorem ofBar_bar_le {m n : Nat} (M : Mat Omega m n) : le srOmega (ofBar (bar M)) M :=
  fun i j => Omega.ofBar_bar_le (M i j)
/-- `bar` is monotone on `Omega` matrices. -/
theorem bar_mono {m n : Nat} {A B : Mat Omega m n} (h : le srOmega A B) : le srOmegaBar (bar A) (bar B) :=
  fun i j => Omega.bar_mono (h i j)
/-- Idempotency in `Mat OmegaBar d d`. -/
def IsIdempotent {d : Nat} (M : Mat OmegaBar d d) : Prop := mul srOmegaBar M M = M
/-- Path-idempotency in `Mat Omega d d`. -/
def IsPathIdempotent {d : Nat} (M : Mat Omega d d) : Prop := IsIdempotent (bar M)

/-- Matrix stabilisation `M^# = M * diagStab(M) * M` on `Mat Omega d d`. -/
def stab {d : Nat} (M : Mat Omega d d) : Mat Omega d d :=
  let M' : Mat Omega d d := fun i j => if i = j then Omega.stab (M i i) else M i j
  mul srOmega (mul srOmega M M') M

/-- Brackets `<N>` preserving diagonal entries of `N` and barring off-diagonal entries. -/
def bracketDiag {d : Nat} (N : Mat Omega d d) : Mat Omega d d :=
  fun i j => if i = j then N i j else Omega.ofBar (Omega.bar (N i j))

/-- Matrix flattening `M^b = ofBar (bar M) * <M^3> * ofBar (bar M)`. -/
def flat {d : Nat} (M : Mat Omega d d) : Mat Omega d d :=
  let M3 := mul srOmega (mul srOmega M M) M
  let bM := ofBar (bar M)
  mul srOmega (mul srOmega bM (bracketDiag M3)) bM

/-- `bar (stab M) = bar M` when `M` is path-idempotent. -/
theorem bar_stab_of_pathIdem {d : Nat} {M : Mat Omega d d} (hid : IsPathIdempotent M) :
    bar (stab M) = bar M := by
  simp only [stab]; rw [bar_mul, bar_mul]
  have hbar' : bar (fun i j => if i = j then Omega.stab (M i i) else M i j) = bar M := by
    funext i j; simp only [bar]; by_cases h : i = j
    . rw [ite_eq_left h, h, Omega.bar_stab]
    . rw [ite_eq_right h]
  rw [hbar', hid, hid]

/-- `bar (flat M) = bar M` when `M` is path-idempotent. -/
theorem bar_flat_of_pathIdem {d : Nat} {M : Mat Omega d d} (hid : IsPathIdempotent M) :
    bar (flat M) = bar M := by
  simp only [flat]; rw [bar_mul, bar_mul, bar_ofBar]
  have hbr : bar (bracketDiag (mul srOmega (mul srOmega M M) M)) = bar M := by
    have hmul3 : bar (mul srOmega (mul srOmega M M) M) = bar M := by rw [bar_mul, bar_mul, hid, hid]
    funext i j; simp only [bar, bracketDiag]; by_cases h : i = j
    . rw [ite_eq_left h]; exact congrFun (congrFun hmul3 i) j
    . rw [ite_eq_right h, Omega.bar_ofBar]; exact congrFun (congrFun hmul3 i) j
  rw [hbr, hid, hid]

/-- `stab` preserves path-idempotency. -/
theorem stab_pathIdem {d : Nat} {M : Mat Omega d d} (hid : IsPathIdempotent M) :
    IsPathIdempotent (stab M) := by simp only [IsPathIdempotent]; rw [bar_stab_of_pathIdem hid]; exact hid

/-- `flat` preserves path-idempotency. -/
theorem flat_pathIdem {d : Nat} {M : Mat Omega d d} (hid : IsPathIdempotent M) :
    IsPathIdempotent (flat M) := by simp only [IsPathIdempotent]; rw [bar_flat_of_pathIdem hid]; exact hid

/-- Monotonicity of `flat`: `A <= B` implies `flat A <= flat B`. -/
theorem flat_le_flat {d : Nat} {A B : Mat Omega d d} (h : le srOmega A B) :
    le srOmega (flat A) (flat B) := by
  simp only [flat]
  refine mul_le_mul srOmega (mul_le_mul srOmega ?_ ?_) ?_
  . intro i j; exact Omega.ofBar_mono (Omega.bar_mono (h i j))
  . intro i j; simp only [bracketDiag]
    have h3 := mul_le_mul srOmega (mul_le_mul srOmega h h) h
    by_cases he : i = j
    . rw [ite_eq_left he, ite_eq_left he]; exact h3 i j
    . rw [ite_eq_right he, ite_eq_right he]; exact Omega.ofBar_mono (Omega.bar_mono (h3 i j))
  . intro i j; exact Omega.ofBar_mono (Omega.bar_mono (h i j))

/-- `[DaviaudPT25-E5]` Unconditional path-idempotent inequality `M^b <= M^#`. -/
theorem flat_le_stab {d : Nat} {M : Mat Omega d d} (hid : IsPathIdempotent M) :
    le srOmega (flat M) (stab M) := by
  intro i j; cases d with | zero => exact Fin.elim0 i | succ d' =>
    have hd : 0 < d' + 1 := Nat.succ_pos d'
    simp only [flat]; refine mul_le_entry srOmega _ _ i j _ (fun k => ?_)
    cases exists_eq_mul srOmega hd (ofBar (bar M))
        (bracketDiag (mul srOmega (mul srOmega M M) M)) i k with | intro l hl =>
      rw [hl]
      have hbar3 : bar (mul srOmega (mul srOmega M M) M) = bar M := by rw [bar_mul, bar_mul, hid, hid]
      have hbar_stab : bar (stab M) = bar M := bar_stab_of_pathIdem hid
      have hle_via_bar : forall x : OmegaBar,
          OmegaBar.le (OmegaBar.add (OmegaBar.add (bar M i l) x) (bar M k j))
            (OmegaBar.add (OmegaBar.add (bar M i l) (bar M l k)) (bar M k j)) ->
          Omega.le (Omega.add (Omega.add (ofBar (bar M) i l) (Omega.ofBar x)) (ofBar (bar M) k j))
            (stab M i j) := by
        intro x hle_x
        have ha := add_le_mul srOmegaBar (bar M) (bar M) i l k
        have hb := add_le_mul srOmegaBar (mul srOmegaBar (bar M) (bar M)) (bar M) i k j
        have hc : mul srOmegaBar (mul srOmegaBar (bar M) (bar M)) (bar M) = bar M := by rw [hid, hid]
        rw [hc] at hb
        have h2 := OmegaBar.le_trans hle_x (OmegaBar.le_trans (OmegaBar.add_le_add ha (OmegaBar.le_refl _)) hb)
        have h4 : bar M i j = bar (stab M) i j := congrFun (congrFun hbar_stab.symm i) j
        rw [h4] at h2; have h3 := Omega.ofBar_mono h2
        simp only [ofBar]; rw [<- Omega.ofBar_add, <- Omega.ofBar_add]
        exact Omega.le_trans h3 (Omega.ofBar_bar_le (stab M i j))
      by_cases hlk : l = k
      . subst hlk; dsimp only [bracketDiag]; rw [ite_eq_left (rfl : l = l)]
        cases exists_eq_mul srOmega hd (mul srOmega M M) M l l with | intro t ht =>
          cases exists_eq_mul srOmega hd M M l t with | intro s hs =>
            rw [ht, hs]
            have hbar_entry : OmegaBar.le (Omega.bar (Omega.add (Omega.add (M l s) (M s t)) (M t l)))
                (bar M l l) := by
              change OmegaBar.le (Omega.bar (srOmega.add (srOmega.add (M l s) (M s t)) (M t l))) (bar M l l)
              rw [<- hbar3]; simp only [bar, <- ht, <- hs]; exact OmegaBar.le_refl _
            cases hsum : Omega.add (Omega.add (M l s) (M s t)) (M t l) with
            | negInf =>
              change Omega.le (Omega.add (Omega.add (ofBar (bar M) i l)
                (Omega.add (Omega.add (M l s) (M s t)) (M t l))) (ofBar (bar M) l j)) (stab M i j)
              rw [hsum]; cases (ofBar (bar M) i l) <;> cases (ofBar (bar M) l j) <;> trivial
            | zero =>
              change Omega.le (Omega.add (Omega.add (ofBar (bar M) i l)
                (Omega.add (Omega.add (M l s) (M s t)) (M t l))) (ofBar (bar M) l j)) (stab M i j)
              rw [hsum]; refine hle_via_bar .zero (OmegaBar.add_le_add (OmegaBar.add_le_add
                (OmegaBar.le_refl _) ?_) (OmegaBar.le_refl _))
              rw [hsum] at hbar_entry; exact hbar_entry
            | one =>
              change Omega.le (Omega.add (Omega.add (ofBar (bar M) i l)
                (Omega.add (Omega.add (M l s) (M s t)) (M t l))) (ofBar (bar M) l j)) (stab M i j)
              rw [hsum]; refine hle_via_bar .one (OmegaBar.add_le_add (OmegaBar.add_le_add
                (OmegaBar.le_refl _) ?_) (OmegaBar.le_refl _))
              rw [hsum] at hbar_entry; exact hbar_entry
            | infty =>
              have h1l : OmegaBar.le .one (bar M l l) := by rw [hsum] at hbar_entry; exact hbar_entry
              have hmll_stab : Omega.stab (M l l) = .infty := by
                cases h : M l l <;> simp only [bar, h, Omega.bar] at h1l <;> first | rfl | cases h1l
              cases hmil : M i l with
              | negInf =>
                change Omega.le (Omega.add (Omega.add (Omega.ofBar (Omega.bar (M i l)))
                  (Omega.add (Omega.add (M l s) (M s t)) (M t l))) (ofBar (bar M) l j)) (stab M i j)
                rw [hmil]; simp only [Omega.bar, Omega.ofBar, Omega.add]; trivial
              | zero | one | infty =>
                cases hmlj : M l j with
                | negInf =>
                  change Omega.le (Omega.add (Omega.add (ofBar (bar M) i l)
                    (Omega.add (Omega.add (M l s) (M s t)) (M t l)))
                    (Omega.ofBar (Omega.bar (M l j)))) (stab M i j)
                  rw [hmlj]; cases (ofBar (bar M) i l) <;>
                    cases (Omega.add (Omega.add (M l s) (M s t)) (M t l)) <;> trivial
                | zero | one | infty =>
                  have hst_inf : stab M i j = .infty := by
                    let M' : Mat Omega (d' + 1) (d' + 1) :=
                      fun a b => if a = b then Omega.stab (M a a) else M a b
                    have hb1 : Omega.le (Omega.add (Omega.add (M i l) (M' l l)) (M l j)) (stab M i j) := by
                      change srOmega.le (srOmega.add (srOmega.add (M i l) (M' l l)) (M l j)) (stab M i j)
                      exact Omega.le_trans
                        (Omega.add_le_add (add_le_mul srOmega M M' i l l) (Omega.le_refl _))
                        (add_le_mul srOmega (mul srOmega M M') M i l j)
                    have hmll' : M' l l = .infty := by
                      dsimp only [M']; rw [ite_eq_left (rfl : l = l)]; exact hmll_stab
                    rw [hmll', hmil, hmlj] at hb1
                    cases hsij : stab M i j <;> simp [hsij, Omega.le, Omega.add] at hb1 |-
                  rw [hst_inf]
                  have hle_inf : forall x : Omega, Omega.le x .infty := by intro x; cases x <;> trivial
                  exact hle_inf _
      . simp only [bracketDiag]; rw [ite_eq_right hlk]
        refine hle_via_bar (bar (mul srOmega (mul srOmega M M) M) l k) ?_
        rw [hbar3]; exact OmegaBar.le_refl _

end Mat

/-- Element of the path/asymptotic semigroup `M_{Q, d}(alpha)`: either `bot` or `(p, x, q, M)`. -/
inductive SemigroupElem (qSize d : Nat) (alpha : Type) : Type where
  | bot : SemigroupElem qSize d alpha
  | elem (src : Fin qSize) (wt : alpha) (dst : Fin qSize) (mat : Mat alpha d d) :
      SemigroupElem qSize d alpha
  deriving DecidableEq

namespace SemigroupElem

/-- Semigroup multiplication `e1 otimes e2` in `M_{Q, d}(alpha)`. -/
def mul {qSize d : Nat} {alpha : Type} (sr : SemiringOps alpha) :
    SemigroupElem qSize d alpha -> SemigroupElem qSize d alpha -> SemigroupElem qSize d alpha
  | .bot, _ => .bot | _, .bot => .bot
  | .elem p x q M, .elem p' y r N => if q = p' then .elem p (sr.add x y) r (Mat.mul sr M N) else .bot

/-- Associativity of `SemigroupElem.mul`. -/
theorem mul_assoc {qSize d : Nat} {alpha : Type} (sr : SemiringOps alpha)
    (a b c : SemigroupElem qSize d alpha) : mul sr (mul sr a b) c = mul sr a (mul sr b c) := by
  cases a with | bot => rfl | elem p1 x1 q1 M1 => cases b with | bot => rfl | elem p2 x2 q2 M2 =>
    cases c with
    | bot =>
      dsimp only [mul]
      by_cases h : q1 = p2
      . rw [ite_eq_left h]
      . rw [ite_eq_right h]
    | elem p3 x3 q3 M3 =>
      dsimp only [mul]; by_cases h12 : q1 = p2 <;> by_cases h23 : q2 = p3
      . rw [ite_eq_left h12, ite_eq_left h23]; dsimp only [mul]
        rw [ite_eq_left h23, ite_eq_left h12, sr.add_assoc, Mat.mul_assoc]
      . rw [ite_eq_left h12, ite_eq_right h23]; dsimp only [mul]; rw [ite_eq_right h23]
      . rw [ite_eq_right h12, ite_eq_left h23]; dsimp only [mul]; rw [ite_eq_right h12]
      . rw [ite_eq_right h12, ite_eq_right h23]

/-- Projection `bar : SemigroupElem qSize d Omega -> SemigroupElem qSize d OmegaBar`. -/
def bar {qSize d : Nat} : SemigroupElem qSize d Omega -> SemigroupElem qSize d OmegaBar
  | .bot => .bot | .elem p x q M => .elem p (Omega.bar x) q (Mat.bar M)

/-- `bar` is a semigroup morphism on `SemigroupElem qSize d Omega`. -/
theorem bar_mul {qSize d : Nat} (a b : SemigroupElem qSize d Omega) :
    bar (mul srOmega a b) = mul srOmegaBar (bar a) (bar b) := by
  cases a with | bot => rfl | elem p1 x1 q1 M1 => cases b with | bot => rfl | elem p2 x2 q2 M2 =>
    dsimp only [mul, bar]; by_cases h : q1 = p2
    . rw [ite_eq_left h, ite_eq_left h]
      have h1 : Omega.bar (srOmega.add x1 x2) = srOmegaBar.add (Omega.bar x1) (Omega.bar x2) := Omega.bar_add x1 x2
      have h2 : Mat.bar (Mat.mul srOmega M1 M2) = Mat.mul srOmegaBar (Mat.bar M1) (Mat.bar M2) := Mat.bar_mul M1 M2
      dsimp only [bar]; rw [h1, h2]
    . rw [ite_eq_right h, ite_eq_right h]

/-- Path-idempotency in `SemigroupElem qSize d Omega`. -/
def IsPathIdempotent {qSize d : Nat} : SemigroupElem qSize d Omega -> Prop
  | .bot => False | .elem p _ q M => p = q /\ Mat.IsPathIdempotent M

/-- Idempotency in `SemigroupElem qSize d OmegaBar`. -/
def IsIdempotent {qSize d : Nat} (e : SemigroupElem qSize d OmegaBar) : Prop := mul srOmegaBar e e = e

/-- Stabilisation `e^#` on `SemigroupElem qSize d Omega`. -/
def stab {qSize d : Nat} : SemigroupElem qSize d Omega -> SemigroupElem qSize d Omega
  | .bot => .bot | .elem p x q M => if p = q then .elem p (Omega.stab x) q (Mat.stab M) else .bot

/-- Flattening `e^b` on `SemigroupElem qSize d Omega`. -/
def flat {qSize d : Nat} : SemigroupElem qSize d Omega -> SemigroupElem qSize d Omega
  | .bot => .bot | .elem p x q M => if p = q then .elem p x q (Mat.flat M) else .bot

/-- `bar (stab e) = bar e` for path-idempotent `e`. -/
theorem bar_stab_of_pathIdem {qSize d : Nat} {e : SemigroupElem qSize d Omega}
    (h : IsPathIdempotent e) : bar (stab e) = bar e := by
  cases e with | bot => cases h | elem p x q M =>
    cases h with | intro hpq hid =>
      dsimp only [stab, bar]; rw [ite_eq_left hpq]; simp only [Omega.bar_stab, Mat.bar_stab_of_pathIdem hid]

/-- `bar (flat e) = bar e` for path-idempotent `e`. -/
theorem bar_flat_of_pathIdem {qSize d : Nat} {e : SemigroupElem qSize d Omega}
    (h : IsPathIdempotent e) : bar (flat e) = bar e := by
  cases e with | bot => cases h | elem p x q M =>
    cases h with | intro hpq hid =>
      dsimp only [flat, bar]; rw [ite_eq_left hpq]; simp only [Mat.bar_flat_of_pathIdem hid]

/-- All `OmegaBar` elements. -/
def allOmegaBar : List OmegaBar := [.negInf, .zero, .one]
/-- Every `x : OmegaBar` lies in `allOmegaBar`. -/
theorem mem_allOmegaBar (x : OmegaBar) : MemL x allOmegaBar := by cases x <;> simp [allOmegaBar, MemL]

/-- Complete list of all `SemigroupElem qSize d OmegaBar`. -/
def allSemigroupElemBar (qSize d : Nat) : List (SemigroupElem qSize d OmegaBar) :=
  let allMats := allFinFuns (allFinFuns allOmegaBar d) d
  .bot :: (allFin qSize).flatMap fun p => allOmegaBar.flatMap fun x =>
    (allFin qSize).flatMap fun q => allMats.map fun M => .elem p x q M

/-- Every `e : SemigroupElem qSize d OmegaBar` appears in `allSemigroupElemBar qSize d`. -/
theorem mem_allSemigroupElemBar (qSize d : Nat) (e : SemigroupElem qSize d OmegaBar) :
    MemL e (allSemigroupElemBar qSize d) := by
  cases e with | bot => exact List.mem_cons_self | elem p x q M =>
    refine List.mem_cons_of_mem _ ?_; simp only [List.mem_flatMap, List.mem_map]
    exact Exists.intro p (And.intro (mem_allFin p) (Exists.intro x (And.intro (mem_allOmegaBar x)
      (Exists.intro q (And.intro (mem_allFin q) (Exists.intro M (And.intro
        (mem_allFinFuns (allFinFuns allOmegaBar d)
          (fun row => mem_allFinFuns allOmegaBar mem_allOmegaBar d row) d M) rfl)))))))

end SemigroupElem


/-! ## Section 4: Max-Plus Automata, Totalization, Determinization & Big-O -/

/-- Max-plus automaton over `Fin sigmaSize` with states `Fin qSize`. -/
structure MaxPlusAutomaton (sigmaSize qSize : Nat) where
  -- Initial state weights.
  init : Fin qSize -> NMax
  -- Per-letter transition matrices.
  trans : Fin sigmaSize -> Mat NMax qSize qSize
  -- Final state weights.
  final : Fin qSize -> NMax

namespace MaxPlusAutomaton
private abbrev maxN {n : Nat} (f : Fin n -> NMax) : NMax := finMax n NMax.negInf NMax.max f
private theorem le_maxN {n : Nat} (f : Fin n -> NMax) (i : Fin n) : NMax.le (f i) (maxN f) := le_finMax srNMax f i
private theorem maxN_le {n : Nat} (f : Fin n -> NMax) (b : NMax) (hle : forall i, NMax.le (f i) b) :
    NMax.le (maxN f) b := finMax_le srNMax f b hle
private theorem exists_eq_maxN {n : Nat} (hn : 0 < n) (f : Fin n -> NMax) :
    exists i : Fin n, maxN f = f i := exists_eq_finMax srNMax hn f
private theorem maxN_const_negInf (n : Nat) : maxN (fun _ : Fin n => NMax.negInf) = NMax.negInf :=
  NMax.le_antisymm (maxN_le _ _ (fun _ => trivial)) trivial
private theorem maxN_eq_negInf {n : Nat} (f : Fin n -> NMax) (hf : forall i, f i = NMax.negInf) :
    finMax n NMax.negInf NMax.max f = NMax.negInf :=
  NMax.le_antisymm (maxN_le _ _ (fun i => by rw [hf i]; trivial)) trivial
private theorem nmax_bot_le (x : NMax) : NMax.le NMax.negInf x := trivial
private theorem nmax_bot_add (x : NMax) : NMax.add NMax.negInf x = NMax.negInf := rfl
private theorem nmax_add_bot (x : NMax) : NMax.add x NMax.negInf = NMax.negInf := by cases x <;> rfl
private theorem nmax_max_bot_left (x : NMax) : NMax.max NMax.negInf x = x := rfl
private theorem nmax_max_bot_right (x : NMax) : NMax.max x NMax.negInf = x := by cases x <;> rfl
private theorem maxN_succ {n : Nat} (f : Fin (n + 1) -> NMax) :
    finMax (n + 1) NMax.negInf NMax.max f =
      NMax.max (f 0) (finMax n NMax.negInf NMax.max (fun i => f (Fin.succ i))) := by
  apply NMax.le_antisymm
  . refine maxN_le _ _ (fun k => ?_); cases k using Fin.cases with
    | zero => exact NMax.le_max_left _ _
    | succ i => exact NMax.le_trans (le_maxN (fun j => f (Fin.succ j)) i) (NMax.le_max_right _ _)
  . exact NMax.max_le (le_maxN f 0) (maxN_le _ _ (fun i => le_maxN f (Fin.succ i)))
private theorem nmax_add_max (x a b : NMax) :
    NMax.add x (NMax.max a b) = NMax.max (NMax.add x a) (NMax.add x b) := by
  cases x <;> cases a <;> cases b <;> simp only [NMax.add, NMax.max]
  case fin.fin.fin m n k => congr 1; by_cases h : n <= k <;> simp [Nat.max_def, h] <;> omega
private theorem nmax_max_add (a b y : NMax) :
    NMax.add (NMax.max a b) y = NMax.max (NMax.add a y) (NMax.add b y) := by
  cases a <;> cases b <;> cases y <;> simp only [NMax.add, NMax.max]
  case fin.fin.fin m n k => congr 1; by_cases h : m <= n <;> simp [Nat.max_def, h] <;> omega
private theorem add_maxN_left {n : Nat} (x : NMax) (f : Fin n -> NMax) :
    NMax.add x (maxN f) = maxN (fun i => NMax.add x (f i)) :=
  finMax_map NMax.negInf NMax.max NMax.negInf NMax.max (NMax.add x) (srNMax.add_bot x) (nmax_add_max x) f
private theorem add_maxN_right {n : Nat} (f : Fin n -> NMax) (y : NMax) :
    NMax.add (maxN f) y = maxN (fun i => NMax.add (f i) y) :=
  finMax_map NMax.negInf NMax.max NMax.negInf NMax.max (fun a => NMax.add a y) rfl (fun a b => nmax_max_add a b y) f
private theorem maxN_swap {m n : Nat} (g : Fin m -> Fin n -> NMax) :
    maxN (fun i => maxN (fun j => g i j)) = maxN (fun j => maxN (fun i => g i j)) := by
  apply NMax.le_antisymm
  . refine maxN_le _ _ (fun i => maxN_le _ _ (fun j => ?_))
    exact NMax.le_trans (le_maxN (fun i' => g i' j) i) (le_maxN (fun j' => maxN (fun i' => g i' j')) j)
  . refine maxN_le _ _ (fun j => maxN_le _ _ (fun i => ?_))
    exact NMax.le_trans (le_maxN (fun j' => g i j') j) (le_maxN (fun i' => maxN (fun j' => g i' j')) i)
private theorem nmax_max_zero_fin (n : Nat) : NMax.max (NMax.fin 0) (NMax.fin n) = NMax.fin n :=
  congrArg NMax.fin (Nat.zero_max n)

/-- Transition matrix of a word `w` in `A`. -/
def evalMat {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize) :
    List (Fin sigmaSize) -> Mat NMax qSize qSize
  | [] => Mat.idMat srNMax qSize
  | a :: w => Mat.mul srNMax (A.trans a) (A.evalMat w)

/-- Word concatenation corresponds to matrix multiplication. -/
theorem evalMat_append {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize)
    (u v : List (Fin sigmaSize)) :
    A.evalMat (u ++ v) = Mat.mul srNMax (A.evalMat u) (A.evalMat v) := by
  induction u with
  | nil => exact (Mat.idMat_mul srNMax (A.evalMat v)).symm
  | cons a u ih =>
    change Mat.mul srNMax (A.trans a) (A.evalMat (u ++ v)) =
      Mat.mul srNMax (Mat.mul srNMax (A.trans a) (A.evalMat u)) (A.evalMat v)
    rw [ih, Mat.mul_assoc]

/-- Evaluating a single letter returns its transition matrix. -/
theorem evalMat_singleton {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize)
    (a : Fin sigmaSize) : A.evalMat [a] = A.trans a := Mat.mul_idMat srNMax (A.trans a)

/-- Maximum run weight assigned by `A` to `w`. -/
def eval {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize)
    (w : List (Fin sigmaSize)) : NMax :=
  maxN fun p => maxN fun q => NMax.add (A.init p) (NMax.add (A.evalMat w p q) (A.final q))

/-- Value on `[]` equals `max_p (I_A(p) + F_A(p))`. -/
theorem eval_empty {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize) :
    A.eval [] = maxN (fun p => NMax.add (A.init p) (A.final p)) := by
  simp only [eval, evalMat]; congr 1; funext p; apply NMax.le_antisymm
  . refine maxN_le _ _ (fun q => ?_); by_cases hpq : p = q
    . subst hpq; dsimp only [Mat.idMat, srNMax]; rw [ite_eq_left rfl, NMax.zero_add]; exact NMax.le_refl _
    . dsimp only [Mat.idMat, srNMax]; rw [ite_eq_right hpq]; change NMax.le (NMax.add _ (NMax.add .negInf _)) _
      rw [nmax_bot_add, nmax_add_bot]; exact nmax_bot_le _
  . refine NMax.le_trans ?_ (le_maxN _ p); dsimp only [Mat.idMat, srNMax]
    rw [ite_eq_left rfl, NMax.zero_add]; exact NMax.le_refl _

/-- An automaton is total if every word has a finite (non-`-infty`) value. -/
def IsTotal {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize) : Prop :=
  forall w : List (Fin sigmaSize), Not (A.eval w = NMax.negInf)

/-- An automaton is deterministic if at most one initial state and at most one
    outgoing transition per `(state, letter)` are finite. -/
def IsDeterministic {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize) : Prop :=
  (forall p1 p2, Not (A.init p1 = NMax.negInf) -> Not (A.init p2 = NMax.negInf) -> p1 = p2) /\
  (forall a p q1 q2, Not (A.trans a p q1 = NMax.negInf) -> Not (A.trans a p q2 = NMax.negInf) -> q1 = q2)

/-- Asymptotic domination `A = O(B)` with explicit positive linear constant `c >= 1`. -/
def BigO {sigmaSize qASize qBSize : Nat} (A : MaxPlusAutomaton sigmaSize qASize)
    (B : MaxPlusAutomaton sigmaSize qBSize) : Prop :=
  exists c : Nat, 0 < c /\ forall w : List (Fin sigmaSize),
    (A.eval w = NMax.negInf) \/
    exists na nb : Nat, A.eval w = NMax.fin na /\ B.eval w = NMax.fin nb /\ na <= c * nb + c

/-- Language support inclusion `dom(A) subseteq dom(B)`. -/
def DomSub {sigmaSize qASize qBSize : Nat} (A : MaxPlusAutomaton sigmaSize qASize)
    (B : MaxPlusAutomaton sigmaSize qBSize) : Prop :=
  forall w : List (Fin sigmaSize), Not (A.eval w = NMax.negInf) -> Not (B.eval w = NMax.negInf)

/-- Totalize `A` over the same alphabet by adjoining a `0`-weight `Sigma*` state at index `0`. -/
def totalizeZero {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize) :
    MaxPlusAutomaton sigmaSize (qSize + 1) where
  init := Fin.cases (NMax.fin 0) A.init
  trans a := Fin.cases (Fin.cases (NMax.fin 0) (fun _ => NMax.negInf))
    (fun i => Fin.cases NMax.negInf (fun j => A.trans a i j))
  final := Fin.cases (NMax.fin 0) A.final

private theorem totalizeZero_evalMat {sigmaSize qSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qSize) (w : List (Fin sigmaSize)) :
    (totalizeZero A).evalMat w 0 0 = NMax.fin 0 /\
    (forall j : Fin qSize, (totalizeZero A).evalMat w 0 (Fin.succ j) = NMax.negInf) /\
    (forall i : Fin qSize, (totalizeZero A).evalMat w (Fin.succ i) 0 = NMax.negInf) /\
    (forall i j : Fin qSize, (totalizeZero A).evalMat w (Fin.succ i) (Fin.succ j) = A.evalMat w i j) := by
  induction w with
  | nil =>
    refine And.intro ?_ (And.intro (fun j => ?_) (And.intro (fun i => ?_) (fun i j => ?_)))
    . dsimp only [evalMat, Mat.idMat, srNMax]; exact ite_eq_left rfl
    . dsimp only [evalMat, Mat.idMat, srNMax]; exact ite_eq_right (Fin.succ_ne_zero j).symm
    . dsimp only [evalMat, Mat.idMat, srNMax]; exact ite_eq_right (Fin.succ_ne_zero i)
    . dsimp only [evalMat, Mat.idMat, srNMax]; by_cases hij : i = j
      . subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
      . rw [ite_eq_right (fun h => hij (Fin.succ_inj.mp h)), ite_eq_right hij]
  | cons a w ih =>
    have h00 := ih.1; have h0s := ih.2.1; have hs0 := ih.2.2.1; have hss := ih.2.2.2
    have t00 : (totalizeZero A).trans a 0 0 = NMax.fin 0 := rfl
    have t0s : forall k : Fin qSize, (totalizeZero A).trans a 0 (Fin.succ k) = NMax.negInf := fun _ => rfl
    have ts0 : forall i : Fin qSize, (totalizeZero A).trans a (Fin.succ i) 0 = NMax.negInf := fun _ => rfl
    have tss : forall i k : Fin qSize, (totalizeZero A).trans a (Fin.succ i) (Fin.succ k) = A.trans a i k :=
      fun _ _ => rfl
    refine And.intro ?_ (And.intro (fun j => ?_) (And.intro (fun i => ?_) (fun i j => ?_)))
    . dsimp only [evalMat, Mat.mul, srNMax]; rw [maxN_succ, t00, h00, NMax.zero_add]
      rw [maxN_eq_negInf _ (fun k => by rw [t0s, nmax_bot_add]), nmax_max_bot_right]
    . dsimp only [evalMat, Mat.mul, srNMax]; rw [maxN_succ, t00, h0s, NMax.zero_add]
      rw [maxN_eq_negInf _ (fun k => by rw [t0s, nmax_bot_add]), nmax_max_bot_right]
    . dsimp only [evalMat, Mat.mul, srNMax]; rw [maxN_succ, ts0, nmax_bot_add, nmax_max_bot_left]
      exact maxN_eq_negInf _ (fun k => by rw [tss, hs0 k, nmax_add_bot])
    . dsimp only [evalMat, Mat.mul, srNMax]; rw [maxN_succ, ts0, nmax_bot_add, nmax_max_bot_left]
      have hf : (fun k : Fin qSize => NMax.add ((totalizeZero A).trans a (Fin.succ i) (Fin.succ k))
          ((totalizeZero A).evalMat w (Fin.succ k) (Fin.succ j))) =
          (fun k => NMax.add (A.trans a i k) (A.evalMat w k j)) := funext (fun k => by rw [tss, hss])
      rw [hf]

/-- Exact semantics of `totalizeZero A`: `max(0, A.eval w)`. -/
theorem totalizeZero_eval {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize)
    (w : List (Fin sigmaSize)) : (totalizeZero A).eval w = NMax.max (NMax.fin 0) (A.eval w) := by
  have ht := totalizeZero_evalMat A w
  have h00 := ht.1; have h0s := ht.2.1; have hs0 := ht.2.2.1; have hss := ht.2.2.2
  have hi0 : (totalizeZero A).init 0 = NMax.fin 0 := rfl
  have his : forall p : Fin qSize, (totalizeZero A).init (Fin.succ p) = A.init p := fun _ => rfl
  have hf0 : (totalizeZero A).final 0 = NMax.fin 0 := rfl
  have hfs : forall q : Fin qSize, (totalizeZero A).final (Fin.succ q) = A.final q := fun _ => rfl
  dsimp only [eval, maxN]; rw [maxN_succ]
  have htop : finMax (qSize + 1) NMax.negInf NMax.max (fun q => NMax.add ((totalizeZero A).init 0)
      (NMax.add ((totalizeZero A).evalMat w 0 q) ((totalizeZero A).final q))) = NMax.fin 0 := by
    rw [maxN_succ, hi0, h00, hf0, NMax.zero_add, NMax.zero_add]
    rw [maxN_eq_negInf _ (fun q => by rw [h0s q, nmax_bot_add, nmax_add_bot]), nmax_max_bot_right]
  rw [htop]; congr 1; congr 1; funext p
  rw [maxN_succ, his, hs0, nmax_bot_add, nmax_add_bot, nmax_max_bot_left]
  have hrow : (fun q : Fin qSize => NMax.add (A.init p) (NMax.add ((totalizeZero A).evalMat w (Fin.succ p) (Fin.succ q))
      ((totalizeZero A).final (Fin.succ q)))) =
      (fun q : Fin qSize => NMax.add (A.init p) (NMax.add (A.evalMat w p q) (A.final q))) :=
    funext (fun q => by rw [hss, hfs])
  rw [hrow]

/-- `totalizeZero A` is total on every word. -/
theorem totalizeZero_isTotal {sigmaSize qSize : Nat} (A : MaxPlusAutomaton sigmaSize qSize) :
    IsTotal (totalizeZero A) := by
  intro w; rw [totalizeZero_eval]; cases A.eval w <;> intro h <;> cases h

/-- Proposition 3.3(1): for nonempty `Sigma`, same-alphabet totalization preserves `BigO`
    once support inclusion `DomSub A B` holds. -/
theorem prop3_3_totalize {sigmaSize qASize qBSize : Nat} (_hSig : 0 < sigmaSize)
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    BigO A B <-> (DomSub A B /\ BigO (totalizeZero A) (totalizeZero B)) := by
  constructor
  . intro h1; cases h1 with | intro c hc =>
    refine And.intro (fun w ha => ?_) (Exists.intro c (And.intro hc.1 (fun w => ?_)))
    . cases hc.2 w with
      | inl hw => exact absurd hw ha
      | inr h => cases h with | intro na hna => cases hna with | intro nb hnb =>
        rw [hnb.2.1]; intro he; cases he
    . right; cases hc.2 w with
      | inl haw =>
        rw [totalizeZero_eval, haw]; cases hbw' : B.eval w with
        | negInf => refine Exists.intro 0 (Exists.intro 0 (And.intro rfl (And.intro ?_ (by omega))))
                    rw [totalizeZero_eval, hbw']; rfl
        | fin nb => refine Exists.intro 0 (Exists.intro nb (And.intro rfl (And.intro ?_ (by omega))))
                    rw [totalizeZero_eval, hbw', nmax_max_zero_fin]
      | inr h => cases h with | intro na hna => cases hna with | intro nb hnb =>
        refine Exists.intro na (Exists.intro nb (And.intro ?_ (And.intro ?_ hnb.2.2)))
        . rw [totalizeZero_eval, hnb.1, nmax_max_zero_fin]
        . rw [totalizeZero_eval, hnb.2.1, nmax_max_zero_fin]
  . intro h2; cases h2 with | intro hdom hbg => cases hbg with | intro c hc =>
    refine Exists.intro c (And.intro hc.1 (fun w => ?_))
    cases haw : A.eval w with
    | negInf => left; rfl
    | fin na =>
      right; have hbw : Not (B.eval w = NMax.negInf) := hdom w (by rw [haw]; intro h; cases h)
      cases hbw' : B.eval w with
      | negInf => exact absurd hbw' hbw
      | fin nb =>
        cases hc.2 w with
        | inl h0 => rw [totalizeZero_eval, haw, nmax_max_zero_fin] at h0; cases h0
        | inr h => cases h with | intro na' hna => cases hna with | intro nb' hnb =>
          have ha' := hnb.1; have hb' := hnb.2.1
          rw [totalizeZero_eval, haw, nmax_max_zero_fin] at ha'
          rw [totalizeZero_eval, hbw', nmax_max_zero_fin] at hb'
          cases ha'; cases hb'; exact Exists.intro na (Exists.intro nb (And.intro rfl (And.intro rfl hnb.2.2)))
private def packSig {sigmaSize qASize : Nat} (a : Fin sigmaSize) (q : Fin qASize) : Fin (sigmaSize * qASize) :=
  Fin.mk (a.val * qASize + q.val) (Nat.lt_of_lt_of_le
    (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left q.isLt _) (Nat.mul_le_mul_right qASize a.isLt))
private def unpackA {sigmaSize qASize : Nat} (x : Fin (sigmaSize * qASize)) : Fin sigmaSize :=
  if hq : qASize = 0 then Fin.elim0 (by rw [hq, Nat.mul_zero] at x; exact x)
  else Fin.mk (x.val / qASize) (Classical.byContradiction fun hle => by
    have hm := Nat.le_trans (Nat.mul_le_mul_right qASize (Nat.le_of_not_lt hle)) (Nat.div_mul_le_self x.val qASize)
    omega)
private def unpackQ {sigmaSize qASize : Nat} (x : Fin (sigmaSize * qASize)) : Fin qASize :=
  if hq : qASize = 0 then Fin.elim0 (by rw [hq, Nat.mul_zero] at x; exact x)
  else Fin.mk (x.val % qASize) (Nat.mod_lt _ (Nat.pos_of_ne_zero hq))
private theorem unpackA_packSig {sigmaSize qASize : Nat} (a : Fin sigmaSize) (q : Fin qASize) :
    unpackA (packSig a q) = a := by
  have hq : Not (qASize = 0) := Nat.ne_of_gt q.pos
  simp only [unpackA, dite_eq_right_of_eq_false (eq_false hq), packSig]
  apply Fin.ext; dsimp only; rw [Nat.mul_comm, Nat.mul_add_div q.pos, Nat.div_eq_of_lt q.isLt, Nat.add_zero]
private theorem unpackQ_packSig {sigmaSize qASize : Nat} (a : Fin sigmaSize) (q : Fin qASize) :
    unpackQ (packSig a q) = q := by
  have hq : Not (qASize = 0) := Nat.ne_of_gt q.pos
  simp only [unpackQ, dite_eq_right_of_eq_false (eq_false hq), packSig]
  apply Fin.ext; dsimp only; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]

/-- Determinize `A` over extended alphabet `Fin (sigmaSize * qASize)` encoding `(a, q)`. -/
def detReduceA {sigmaSize qASize : Nat} (A : MaxPlusAutomaton sigmaSize qASize) :
    MaxPlusAutomaton (sigmaSize * qASize) (qASize + 1) where
  init := Fin.cases (NMax.fin 0) (fun _ => NMax.negInf)
  trans x := Fin.cases
    (Fin.cases NMax.negInf (fun s =>
      if s = unpackQ x then maxN (fun p => NMax.add (A.init p) (A.trans (unpackA x) p s)) else NMax.negInf))
    (fun r => Fin.cases NMax.negInf (fun s => if s = unpackQ x then A.trans (unpackA x) r s else NMax.negInf))
  final := Fin.cases (maxN (fun p => NMax.add (A.init p) (A.final p))) A.final

/-- Lift `B` to extended alphabet `Fin (sigmaSize * qASize)` by projecting `unpackA`. -/
def detReduceB {sigmaSize qBSize : Nat} (qASize : Nat) (B : MaxPlusAutomaton sigmaSize qBSize) :
    MaxPlusAutomaton (sigmaSize * qASize) qBSize where
  init := B.init; trans x := B.trans (unpackA x); final := B.final

/-- `detReduceA A` is always deterministic. -/
theorem detReduceA_isDeterministic {sigmaSize qASize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) : IsDeterministic (detReduceA A) := by
  constructor
  . intro p1 p2 hp1 hp2
    cases p1 using Fin.cases with
    | zero => cases p2 using Fin.cases with | zero => rfl | succ => exact absurd rfl hp2
    | succ => exact absurd rfl hp1
  . intro x p q1 q2 hq1 hq2
    cases q1 using Fin.cases with
    | zero => cases p using Fin.cases <;> exact absurd rfl hq1
    | succ s1 => cases q2 using Fin.cases with
      | zero => cases p using Fin.cases <;> exact absurd rfl hq2
      | succ s2 =>
        have hget : forall {s : Fin qASize},
            Not ((detReduceA A).trans x p (Fin.succ s) = NMax.negInf) -> s = unpackQ x := by
          intro s hs; by_cases h : s = unpackQ x
          . exact h
          . cases p using Fin.cases <;> (
              dsimp only [detReduceA, Fin.cases_zero, Fin.cases_succ] at hs
              rw [ite_eq_right h] at hs; exact absurd rfl hs)
        rw [hget hq1, hget hq2]

/-- `detReduceB` preserves evaluation along the alphabet projection `unpackA`. -/
theorem detReduceB_eval {sigmaSize qBSize : Nat} (qASize : Nat)
    (B : MaxPlusAutomaton sigmaSize qBSize) (w' : List (Fin (sigmaSize * qASize))) :
    (detReduceB qASize B).eval w' = B.eval (w'.map unpackA) := by
  have hmat : forall u : List (Fin (sigmaSize * qASize)),
      (detReduceB qASize B).evalMat u = B.evalMat (u.map unpackA) := by
    intro u; induction u with
    | nil => rfl
    | cons x u ih =>
      change Mat.mul srNMax (B.trans (unpackA x)) ((detReduceB qASize B).evalMat u) =
        Mat.mul srNMax (B.trans (unpackA x)) (B.evalMat (u.map unpackA))
      rw [ih]
  dsimp only [eval]; rw [hmat]; rfl

/-- `detReduceB` preserves totality. -/
theorem detReduceB_isTotal {sigmaSize qBSize : Nat} (qASize : Nat)
    (B : MaxPlusAutomaton sigmaSize qBSize) (hB : IsTotal B) : IsTotal (detReduceB qASize B) := by
  intro w'; rw [detReduceB_eval]; exact hB _

private def chainWeight {sigmaSize qASize : Nat} (A : MaxPlusAutomaton sigmaSize qASize)
    (q : Fin qASize) : List (Fin (sigmaSize * qASize)) -> Fin qASize -> NMax
  | [], s => if q = s then NMax.fin 0 else NMax.negInf
  | y :: rest, s => NMax.add (A.trans (unpackA y) q (unpackQ y)) (chainWeight A (unpackQ y) rest s)

private theorem detReduceA_evalMat_succ {sigmaSize qASize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (w' : List (Fin (sigmaSize * qASize))) (q : Fin qASize) :
    (detReduceA A).evalMat w' (Fin.succ q) 0 = NMax.negInf /\
    forall s : Fin qASize, (detReduceA A).evalMat w' (Fin.succ q) (Fin.succ s) = chainWeight A q w' s := by
  induction w' generalizing q with
  | nil =>
    constructor
    . dsimp only [evalMat, Mat.idMat, srNMax]; exact ite_eq_right (Fin.succ_ne_zero q)
    . intro s; dsimp only [evalMat, Mat.idMat, srNMax, chainWeight]; by_cases hqs : q = s
      . subst hqs; have hss : Fin.succ q = Fin.succ q := rfl
        rw [ite_eq_left hss, ite_eq_left (rfl : q = q)]
      . rw [ite_eq_right (fun h => hqs (Fin.succ_inj.mp h)), ite_eq_right hqs]
  | cons y rest ih =>
    have ht0 : (detReduceA A).trans y (Fin.succ q) 0 = NMax.negInf := rfl
    have hts : forall r : Fin qASize, (detReduceA A).trans y (Fin.succ q) (Fin.succ r) =
        if r = unpackQ y then A.trans (unpackA y) q r else NMax.negInf := fun _ => rfl
    constructor
    . dsimp only [evalMat, Mat.mul, srNMax]; rw [maxN_succ, ht0, nmax_bot_add]
      exact maxN_eq_negInf _ (fun r => by rw [hts r, (ih r).1, nmax_add_bot])
    . intro s; dsimp only [evalMat, Mat.mul, srNMax]; rw [maxN_succ, ht0, nmax_bot_add, nmax_max_bot_left]
      apply NMax.le_antisymm
      . refine maxN_le _ _ (fun r => ?_); rw [hts r]; by_cases hr : r = unpackQ y
        . subst hr; rw [ite_eq_left rfl, (ih (unpackQ y)).2 s]; exact NMax.le_refl _
        . rw [ite_eq_right hr, nmax_bot_add]; exact nmax_bot_le _
      . refine NMax.le_trans ?_ (le_maxN _ (unpackQ y))
        rw [hts (unpackQ y), ite_eq_left rfl, (ih (unpackQ y)).2 s]; exact NMax.le_refl _

private theorem chainWeight_le_evalMat {sigmaSize qASize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (q : Fin qASize)
    (rest : List (Fin (sigmaSize * qASize))) (s : Fin qASize) :
    NMax.le (chainWeight A q rest s) (A.evalMat (rest.map unpackA) q s) := by
  induction rest generalizing q with
  | nil => exact NMax.le_refl _
  | cons y rest ih =>
    dsimp only [chainWeight, List.map_cons, evalMat]
    exact NMax.le_trans (NMax.add_le_add (NMax.le_refl _) (ih (unpackQ y)))
      (Mat.add_le_mul srNMax _ _ _ (unpackQ y) _)

private theorem detReduceA_eval_empty {sigmaSize qASize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) : (detReduceA A).eval [] = A.eval [] := by
  rw [eval_empty, eval_empty]; dsimp only [maxN]; rw [maxN_succ]
  have h0 : NMax.add ((detReduceA A).init 0) ((detReduceA A).final 0) =
      maxN (fun p => NMax.add (A.init p) (A.final p)) := by
    change NMax.add (NMax.fin 0) (maxN fun p => NMax.add (A.init p) (A.final p)) = _
    exact NMax.zero_add _
  have hs : finMax qASize NMax.negInf NMax.max
      (fun i : Fin qASize => NMax.add ((detReduceA A).init (Fin.succ i)) ((detReduceA A).final (Fin.succ i))) =
      NMax.negInf := maxN_eq_negInf _ (fun i => by change NMax.add NMax.negInf _ = NMax.negInf; rfl)
  rw [h0, hs, nmax_max_bot_right]

private theorem detReduceA_eval_cons {sigmaSize qASize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize)
    (x : Fin (sigmaSize * qASize)) (rest : List (Fin (sigmaSize * qASize))) :
    (detReduceA A).eval (x :: rest) =
      NMax.add (maxN (fun p => NMax.add (A.init p) (A.trans (unpackA x) p (unpackQ x))))
        (maxN (fun s => NMax.add (chainWeight A (unpackQ x) rest s) (A.final s))) := by
  have hi0 : (detReduceA A).init 0 = NMax.fin 0 := rfl
  have his : forall p : Fin qASize, (detReduceA A).init (Fin.succ p) = NMax.negInf := fun _ => rfl
  have ht00 : (detReduceA A).trans x 0 0 = NMax.negInf := rfl
  have ht0s : forall r : Fin qASize, (detReduceA A).trans x 0 (Fin.succ r) =
      if r = unpackQ x then maxN (fun p => NMax.add (A.init p) (A.trans (unpackA x) p r)) else NMax.negInf :=
    fun _ => rfl
  have hfs : forall s : Fin qASize, (detReduceA A).final (Fin.succ s) = A.final s := fun _ => rfl
  dsimp only [eval, maxN]; rw [maxN_succ]
  have hdrop : finMax qASize NMax.negInf NMax.max (fun p : Fin qASize =>
      maxN (fun q => NMax.add ((detReduceA A).init (Fin.succ p))
        (NMax.add ((detReduceA A).evalMat (x :: rest) (Fin.succ p) q) ((detReduceA A).final q)))) =
      NMax.negInf :=
    maxN_eq_negInf _ (fun p => maxN_eq_negInf _ (fun q => by rw [his p, nmax_bot_add]))
  rw [hdrop, nmax_max_bot_right, maxN_succ]
  have hz0 : (detReduceA A).evalMat (x :: rest) 0 0 = NMax.negInf := by
    dsimp only [evalMat, Mat.mul, srNMax]; rw [maxN_succ, ht00, nmax_bot_add, nmax_max_bot_left]
    exact maxN_eq_negInf _ (fun r => by rw [ht0s r, (detReduceA_evalMat_succ A rest r).1, nmax_add_bot])
  rw [hz0, hi0, NMax.zero_add, nmax_bot_add, nmax_max_bot_left]
  have h0s : forall s : Fin qASize, (detReduceA A).evalMat (x :: rest) 0 (Fin.succ s) =
      NMax.add (maxN (fun p => NMax.add (A.init p) (A.trans (unpackA x) p (unpackQ x))))
        (chainWeight A (unpackQ x) rest s) := fun s => by
    dsimp only [evalMat, Mat.mul, srNMax]; rw [maxN_succ, ht00, nmax_bot_add, nmax_max_bot_left]
    apply NMax.le_antisymm
    . refine maxN_le _ _ (fun r => ?_); rw [ht0s r]; by_cases hr : r = unpackQ x
      . subst hr; rw [ite_eq_left rfl, (detReduceA_evalMat_succ A rest (unpackQ x)).2 s]; exact NMax.le_refl _
      . rw [ite_eq_right hr, nmax_bot_add]; exact nmax_bot_le _
    . refine NMax.le_trans ?_ (le_maxN _ (unpackQ x))
      rw [ht0s (unpackQ x), ite_eq_left rfl, (detReduceA_evalMat_succ A rest (unpackQ x)).2 s]; exact NMax.le_refl _
  rw [add_maxN_left]; congr 1; funext s
  change NMax.add (NMax.fin 0) (NMax.add ((detReduceA A).evalMat (x :: rest) 0 (Fin.succ s))
    ((detReduceA A).final (Fin.succ s))) = _
  rw [NMax.zero_add, h0s s, hfs s, NMax.add_assoc]

private theorem detReduceA_eval_le {sigmaSize qASize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (w' : List (Fin (sigmaSize * qASize))) :
    NMax.le ((detReduceA A).eval w') (A.eval (w'.map unpackA)) := by
  cases w' with
  | nil => rw [detReduceA_eval_empty]; exact NMax.le_refl _
  | cons x rest =>
    rw [detReduceA_eval_cons, add_maxN_right]
    refine maxN_le _ _ (fun p => ?_); rw [add_maxN_left]
    refine maxN_le _ _ (fun s => ?_)
    refine NMax.le_trans ?_ (le_maxN _ p)
    refine NMax.le_trans ?_ (le_maxN _ s)
    refine NMax.le_trans ?_ (NMax.add_le_add (NMax.le_refl _) (NMax.add_le_add
      (Mat.add_le_mul srNMax (A.trans (unpackA x)) (A.evalMat (rest.map unpackA)) p (unpackQ x) s)
      (NMax.le_refl _)))
    rw [NMax.add_assoc, <- NMax.add_assoc (A.trans (unpackA x) p (unpackQ x))]
    exact NMax.add_le_add (NMax.le_refl _) (NMax.add_le_add
      (NMax.add_le_add (NMax.le_refl _) (chainWeight_le_evalMat A (unpackQ x) rest s)) (NMax.le_refl _))

private theorem exists_chainWeight_lift {sigmaSize qASize : Nat} (hq : 0 < qASize)
    (A : MaxPlusAutomaton sigmaSize qASize) (w : List (Fin sigmaSize)) (q s : Fin qASize) :
    exists rest : List (Fin (sigmaSize * qASize)),
      rest.map unpackA = w /\ chainWeight A q rest s = A.evalMat w q s := by
  induction w generalizing q with
  | nil => exact Exists.intro [] (And.intro rfl rfl)
  | cons a w ih =>
    cases exists_eq_maxN hq (fun r => NMax.add (A.trans a q r) (A.evalMat w r s)) with | intro r hr =>
    cases ih r with | intro rest hrest =>
    refine Exists.intro (packSig a r :: rest) (And.intro ?_ ?_)
    . simp only [List.map_cons, unpackA_packSig, hrest.1]
    . simp only [chainWeight, unpackA_packSig, unpackQ_packSig, hrest.2]; exact hr.symm

private theorem detReduceA_eval_exists {sigmaSize qASize : Nat} (hq : 0 < qASize)
    (A : MaxPlusAutomaton sigmaSize qASize) (w : List (Fin sigmaSize)) :
    exists w' : List (Fin (sigmaSize * qASize)), w'.map unpackA = w /\ (detReduceA A).eval w' = A.eval w := by
  cases w with
  | nil => exact Exists.intro [] (And.intro rfl (detReduceA_eval_empty A))
  | cons a0 w0 =>
    have hrewrite : A.eval (a0 :: w0) = maxN (fun q0 =>
        NMax.add (maxN (fun p => NMax.add (A.init p) (A.trans a0 p q0)))
          (maxN (fun s => NMax.add (A.evalMat w0 q0 s) (A.final s)))) := by
      dsimp only [eval]
      have hsub : forall p s : Fin qASize,
          NMax.add (A.init p) (NMax.add (A.evalMat (a0 :: w0) p s) (A.final s)) =
          maxN (fun q0 => NMax.add (NMax.add (A.init p) (A.trans a0 p q0))
            (NMax.add (A.evalMat w0 q0 s) (A.final s))) := fun p s => by
        change NMax.add (A.init p) (NMax.add (maxN (fun q0 =>
          NMax.add (A.trans a0 p q0) (A.evalMat w0 q0 s))) (A.final s)) = _
        rw [add_maxN_right, add_maxN_left]; congr 1; funext q0; simp only [NMax.add_assoc]
      have h2 : (fun p : Fin qASize => maxN (fun s => NMax.add (A.init p)
          (NMax.add (A.evalMat (a0 :: w0) p s) (A.final s)))) =
          (fun p : Fin qASize => maxN (fun q0 => maxN (fun s =>
            NMax.add (NMax.add (A.init p) (A.trans a0 p q0))
              (NMax.add (A.evalMat w0 q0 s) (A.final s))))) := funext (fun p => by
        rw [maxN_swap]; congr 1; funext s; exact hsub p s)
      rw [h2, maxN_swap]; congr 1; funext q0
      have h3 : (fun p : Fin qASize => maxN (fun s => NMax.add (NMax.add (A.init p) (A.trans a0 p q0))
          (NMax.add (A.evalMat w0 q0 s) (A.final s)))) =
          (fun p : Fin qASize => NMax.add (NMax.add (A.init p) (A.trans a0 p q0))
            (maxN (fun s => NMax.add (A.evalMat w0 q0 s) (A.final s)))) :=
        funext (fun p => (add_maxN_left _ _).symm)
      rw [h3, <- add_maxN_right]
    cases exists_eq_maxN hq (fun q0 => NMax.add (maxN (fun p => NMax.add (A.init p) (A.trans a0 p q0)))
        (maxN (fun s => NMax.add (A.evalMat w0 q0 s) (A.final s)))) with | intro q0 hq0 =>
    cases exists_eq_maxN hq (fun s => NMax.add (A.evalMat w0 q0 s) (A.final s)) with | intro s0 hs0 =>
    cases exists_chainWeight_lift hq A w0 q0 s0 with | intro rest hrw =>
    refine Exists.intro (packSig a0 q0 :: rest) (And.intro ?_ ?_)
    . simp only [List.map_cons, unpackA_packSig, hrw.1]
    . rw [detReduceA_eval_cons, unpackA_packSig, unpackQ_packSig, hrewrite, hq0]
      congr 1; apply NMax.le_antisymm
      . refine maxN_le _ _ (fun s => ?_)
        refine NMax.le_trans ?_ (le_maxN (fun t => NMax.add (A.evalMat w0 q0 t) (A.final t)) s)
        rw [<- hrw.1]; exact NMax.add_le_add (chainWeight_le_evalMat A q0 rest s) (NMax.le_refl _)
      . rw [hs0, <- hrw.2]; exact le_maxN (fun t => NMax.add (chainWeight A q0 rest t) (A.final t)) s0

/-- Proposition 3.3(2): Determinizing `A` preserves `BigO` against lifted `B`. -/
theorem prop3_3_det {sigmaSize qASize qBSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qASize) (B : MaxPlusAutomaton sigmaSize qBSize) :
    BigO A B <-> BigO (detReduceA A) (detReduceB qASize B) := by
  constructor
  . intro hbg; cases hbg with | intro c hc =>
    refine Exists.intro c (And.intro hc.1 (fun w' => ?_))
    cases hc.2 (w'.map unpackA) with
    | inl haw =>
      have hle0 := detReduceA_eval_le A w'; rw [haw] at hle0
      cases hde : (detReduceA A).eval w' with | negInf => left; rfl | fin m => rw [hde] at hle0; cases hle0
    | inr h => cases h with | intro na hna => cases hna with | intro nb hnb =>
      cases hde : (detReduceA A).eval w' with
      | negInf => left; rfl
      | fin m =>
        right; have hle0 := detReduceA_eval_le A w'; rw [hde, hnb.1] at hle0
        refine Exists.intro m (Exists.intro nb (And.intro rfl (And.intro ?_ (Nat.le_trans hle0 hnb.2.2))))
        rw [detReduceB_eval, hnb.2.1]
  . intro hbg; cases hbg with | intro c hc =>
    refine Exists.intro c (And.intro hc.1 (fun w => ?_))
    cases Nat.eq_zero_or_pos qASize with
    | inl hq0 => left; subst hq0; rfl
    | inr hq =>
      cases detReduceA_eval_exists hq A w with | intro w' hw =>
      cases hc.2 w' with
      | inl h0 => left; rw [<- hw.2, h0]
      | inr h => cases h with | intro na hna => cases hna with | intro nb hnb =>
        right; refine Exists.intro na (Exists.intro nb (And.intro ?_ (And.intro ?_ hnb.2.2)))
        . rw [<- hw.2, hnb.1]
        . rw [detReduceB_eval, hw.1] at hnb; exact hnb.2.1

end MaxPlusAutomaton

/-! ## Section 4b: NFA Cofiniteness (`Lemma 3.5`, `Proposition 3.4`) & `M_{A,B}` Generators -/

/-- Nondeterministic finite automaton over `Fin sigmaSize` and states `Fin qSize`. -/
structure NFA (sigmaSize qSize : Nat) where
  -- Initial state predicate.
  init : Fin qSize -> Bool
  -- Transition relation per letter.
  trans : Fin sigmaSize -> Fin qSize -> Fin qSize -> Bool
  -- Accepting state predicate.
  final : Fin qSize -> Bool

namespace NFA
/-- Subset-construction single-letter transition step. -/
def step {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize) (S : Fin qSize -> Bool)
    (a : Fin sigmaSize) : Fin qSize -> Bool :=
  fun q => (allFin qSize).any (fun p => S p && N.trans a p q)
/-- Reachable state subset after reading word `w`. -/
def run {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize) (w : List (Fin sigmaSize)) : Fin qSize -> Bool :=
  w.foldl N.step N.init
/-- Boolean acceptance of word `w`. -/
def accepts {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize) (w : List (Fin sigmaSize)) : Bool :=
  (allFin qSize).any (fun q => N.run w q && N.final q)
/-- `N` accepts a cofinite language (`Sigma* \ L(N)` has finite bounded word length). -/
def IsCofinite {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize) : Prop :=
  exists L : Nat, forall w, N.accepts w = false -> w.length <= L
private theorem any_allFin_iff {n : Nat} (P : Fin n -> Bool) :
    (allFin n).any P = true <-> exists i : Fin n, P i = true := by
  simp only [List.any_eq_true]
  exact Iff.intro
    (fun h => match h with | Exists.intro i (And.intro _ hi) => Exists.intro i hi)
    (fun h => match h with | Exists.intro i hi => Exists.intro i (And.intro (mem_allFin i) hi))
private theorem length_allFinFuns {alpha : Type} (vals : List alpha) (k : Nat) :
    (allFinFuns vals k).length = vals.length ^ k := by
  have hfm : forall {A B : Type} (xs : List A) (g : A -> List B) (c : Nat),
      (forall x, (g x).length = c) -> (xs.flatMap g).length = xs.length * c := by
    intro A B xs g c hc; induction xs with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, List.length_append, hc x, ih, Nat.succ_mul, Nat.add_comm]
  induction k with
  | zero => simp [allFinFuns]
  | succ k ih =>
    simp only [allFinFuns]
    rw [hfm _ _ vals.length (fun _ => List.length_map _), ih, Nat.pow_succ]
private theorem noDup_map_of_inj {A B : Type} (g : A -> B) (xs : List A) (hnd : NoDup xs)
    (hinj : forall x y, MemL x xs -> MemL y xs -> g x = g y -> x = y) : NoDup (xs.map g) := by
  induction hnd with
  | nil => exact NoDup.nil
  | @cons x xs hx hrest ih =>
    refine NoDup.cons ?_ (ih (fun a b ha hb => hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb)))
    intro hmem; cases List.mem_map.mp hmem with | intro y hy =>
    have heq := hinj y x (List.mem_cons_of_mem x hy.1) List.mem_cons_self hy.2; subst heq; exact hx hy.1
private theorem take_append_drop_take {A : Type} (w : List A) (i j : Nat) (hij : i <= j) :
    w.take i ++ (w.drop i).take (j - i) = w.take j := by
  induction w generalizing i j with
  | nil => simp
  | cons x xs ih => cases i with
    | zero => simp
    | succ i' => cases j with | zero => omega | succ j' =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, Nat.succ_sub_succ_eq_sub]
      exact congrArg (List.cons x) (ih i' j' (Nat.le_of_succ_le_succ hij))
private def repWord {A : Type} : Nat -> List A -> List A
  | 0, _ => [] | k + 1, v => v ++ repWord k v
private theorem length_repWord {A : Type} (k : Nat) (v : List A) : (repWord k v).length = k * v.length := by
  induction k with
  | zero => simp [repWord]
  | succ k ih => simp [repWord, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
private theorem foldl_repWord {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize)
    (v : List (Fin sigmaSize)) (S : Fin qSize -> Bool) (hfix : v.foldl N.step S = S) (k : Nat) :
    (repWord k v).foldl N.step S = S := by
  induction k with | zero => rfl | succ k ih => simp only [repWord, List.foldl_append, hfix, ih]

/-- Lemma 3.5: an NFA with `qSize` states is cofinite iff every word of length `>= 2 ^ qSize`
    is accepted. -/
theorem lem3_5_cofinite {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize) :
    N.IsCofinite <-> forall w, 2 ^ qSize <= w.length -> N.accepts w = true := by
  constructor
  . intro hcof w hwlen; cases hcof with | intro L hbound =>
    cases hacc : N.accepts w with
    | true => rfl
    | false =>
      exfalso
      let g : Fin (w.length + 1) -> (Fin qSize -> Bool) := fun i => N.run (w.take i.val)
      have hdup : exists i j : Fin (w.length + 1), i.val < j.val /\ g i = g j :=
        Classical.byContradiction fun hnodup => by
          have hinj : forall i j : Fin (w.length + 1), g i = g j -> i = j := by
            intro i j hij; rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
            . exact False.elim (hnodup (Exists.intro i (Exists.intro j (And.intro hlt hij))))
            . exact Fin.ext heq
            . exact False.elim (hnodup (Exists.intro j (Exists.intro i (And.intro hgt hij.symm))))
          have hnd : NoDup ((allFin (w.length + 1)).map g) :=
            noDup_map_of_inj g _ (noDup_allFin _) (fun i j _ _ => hinj i j)
          have hmem : forall x, MemL x ((allFin (w.length + 1)).map g) ->
              MemL x (allFinFuns [false, true] qSize) := by
            intro x hx; cases List.mem_map.mp hx with | intro i hi =>
            rw [<- hi.2]; exact mem_allFinFuns [false, true] (fun b => by cases b <;> simp [MemL]) qSize _
          have hle := noDup_length_le ((allFin (w.length + 1)).map g) (allFinFuns [false, true] qSize) hnd hmem
          rw [List.length_map, length_allFin, length_allFinFuns] at hle
          have hlen2 : ([false, true] : List Bool).length = 2 := rfl
          rw [hlen2] at hle; omega
      cases hdup with | intro i hi => cases hi with | intro j hij =>
      let u := w.take i.val; let v := (w.drop i.val).take (j.val - i.val); let t := w.drop j.val
      have huv : u ++ v = w.take j.val := take_append_drop_take w i.val j.val (Nat.le_of_lt hij.1)
      have huvt : (u ++ v) ++ t = w := by rw [huv, List.take_append_drop]
      have hfix : v.foldl N.step (N.run u) = N.run u := by
        change (v.foldl N.step (u.foldl N.step N.init)) = N.run u; rw [<- List.foldl_append, huv]; exact hij.2.symm
      let w' := (u ++ repWord (L + 1) v) ++ t
      have hrun' : N.run w' = N.run w := by
        have hw : w = (u ++ v) ++ t := huvt.symm
        have hl : N.run w' = t.foldl N.step (N.run u) := by
          change ((u ++ repWord (L + 1) v) ++ t).foldl N.step N.init = t.foldl N.step (N.run u)
          rw [List.foldl_append, List.foldl_append]
          change t.foldl N.step ((repWord (L + 1) v).foldl N.step (N.run u)) = _
          rw [foldl_repWord N v _ hfix (L + 1)]
        have hr : N.run w = t.foldl N.step (N.run u) := by
          have hrw : N.run w = N.run ((u ++ v) ++ t) := congrArg N.run hw
          rw [hrw, run, List.foldl_append, List.foldl_append]
          change t.foldl N.step (v.foldl N.step (N.run u)) = _; rw [hfix]
        exact hl.trans hr.symm
      have hacc' : N.accepts w' = false := by simp only [accepts, hrun']; exact hacc
      have hvpos : 0 < v.length := by dsimp only [v]; rw [List.length_take, List.length_drop]; omega
      have hw'len : L + 1 <= w'.length := by
        dsimp only [w']; simp only [List.length_append, length_repWord]
        have : (L + 1) * 1 <= (L + 1) * v.length := Nat.mul_le_mul_left _ hvpos; omega
      have := hbound w' hacc'; omega
  . intro hall; refine Exists.intro (2 ^ qSize) (fun w hw => ?_)
    exact Classical.byContradiction fun hgt => by
      have := hall w (Nat.le_of_lt (Nat.lt_of_not_le hgt)); rw [this] at hw; cases hw

private theorem evalMat_cons_nmax {sigmaSize qSize : Nat}
    (A : MaxPlusAutomaton sigmaSize qSize) (a : Fin sigmaSize) (w : List (Fin sigmaSize))
    (p q : Fin qSize) :
    A.evalMat (a :: w) p q =
      finMax qSize NMax.negInf NMax.max (fun r => NMax.add (A.trans a p r) (A.evalMat w r q)) := rfl
/-- Single-state automaton computing `w.length`. -/
def lenAut (sigmaSize : Nat) : MaxPlusAutomaton sigmaSize 1 where
  init _ := NMax.fin 0; trans _ _ _ := NMax.fin 1; final _ := NMax.fin 0
private theorem maxN_fin1 (f : Fin 1 -> NMax) : finMax 1 NMax.negInf NMax.max f = f 0 := by
  dsimp only [finMax, finFold, finFoldAux, NMax.max]; rfl
private theorem lenAut_evalMat (sigmaSize : Nat) (w : List (Fin sigmaSize)) :
    (lenAut sigmaSize).evalMat w 0 0 = NMax.fin w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [evalMat_cons_nmax, maxN_fin1, ih]
    change NMax.add (NMax.fin 1) (NMax.fin w.length) = NMax.fin (w.length + 1); simp only [NMax.add, Nat.add_comm]
/-- `lenAut sigmaSize` evaluates every word `w` to `w.length`. -/
theorem lenAut_eval (sigmaSize : Nat) (w : List (Fin sigmaSize)) :
    (lenAut sigmaSize).eval w = NMax.fin w.length := by
  dsimp only [MaxPlusAutomaton.eval, MaxPlusAutomaton.maxN]; rw [maxN_fin1, maxN_fin1, lenAut_evalMat]
  change NMax.add (NMax.fin 0) (NMax.add (NMax.fin w.length) (NMax.fin 0)) = NMax.fin w.length
  simp only [NMax.add, Nat.zero_add, Nat.add_zero]
/-- Max-plus automaton counting `w.length` iff `N` accepts `w`. -/
def toMaxPlusCount {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize) : MaxPlusAutomaton sigmaSize qSize where
  init p := if N.init p then NMax.fin 0 else NMax.negInf
  trans a p q := if N.trans a p q then NMax.fin 1 else NMax.negInf
  final q := if N.final q then NMax.fin 0 else NMax.negInf
private theorem exists_eq_finMaxN {n : Nat} (hn : 0 < n) (f : Fin n -> NMax) :
    exists i : Fin n, finMax n NMax.negInf NMax.max f = f i := exists_eq_finMax srNMax hn f
private theorem toMaxPlusCount_evalMat_dich {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize)
    (w : List (Fin sigmaSize)) (p q : Fin qSize) :
    (toMaxPlusCount N).evalMat w p q = NMax.fin w.length \/ (toMaxPlusCount N).evalMat w p q = NMax.negInf := by
  induction w generalizing p with
  | nil =>
    dsimp only [MaxPlusAutomaton.evalMat, Mat.idMat, srNMax, List.length_nil]
    by_cases hpq : p = q
    . exact Or.inl (ite_eq_left hpq)
    . exact Or.inr (ite_eq_right hpq)
  | cons a w ih =>
    rw [evalMat_cons_nmax]
    cases exists_eq_finMaxN p.pos (fun r =>
      NMax.add ((toMaxPlusCount N).trans a p r) ((toMaxPlusCount N).evalMat w r q)) with | intro r hr =>
    have ht : (toMaxPlusCount N).trans a p r = if N.trans a p r then NMax.fin 1 else NMax.negInf := rfl
    rw [hr, ht]; by_cases hb : N.trans a p r = true
    . rw [ite_eq_left hb]; cases ih r with
      | inl hw => left; rw [hw]; simp only [NMax.add, List.length_cons, Nat.add_comm]
      | inr hw => right; rw [hw]; rfl
    . right; rw [ite_eq_right hb]; rfl
private theorem foldl_step_iff {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize)
    (w : List (Fin sigmaSize)) (S : Fin qSize -> Bool) (q : Fin qSize) :
    (w.foldl N.step S) q = true <->
      exists p : Fin qSize, S p = true /\ (toMaxPlusCount N).evalMat w p q = NMax.fin w.length := by
  induction w generalizing S with
  | nil =>
    dsimp only [List.foldl, MaxPlusAutomaton.evalMat, Mat.idMat, srNMax, List.length_nil]; constructor
    . intro hsq; exact Exists.intro q (And.intro hsq (ite_eq_left rfl))
    . intro hp; cases hp with
      | intro p hsp =>
        by_cases hpq : p = q
        . subst hpq; exact hsp.1
        . rw [ite_eq_right hpq] at hsp; cases hsp.2
  | cons a w ih =>
    dsimp only [List.foldl]; rw [ih (N.step S a)]; constructor
    . intro h; cases h with | intro r hr =>
      cases (any_allFin_iff _).mp hr.1 with | intro p hp =>
      have hand := (Bool.and_eq_true _ _).mp hp
      refine Exists.intro p (And.intro hand.1 ?_)
      rw [evalMat_cons_nmax]; apply NMax.le_antisymm
      . refine MaxPlusAutomaton.maxN_le _ _ (fun r' => ?_)
        have ht' : (toMaxPlusCount N).trans a p r' = if N.trans a p r' then NMax.fin 1 else NMax.negInf := rfl
        rw [ht']; by_cases hb : N.trans a p r' = true
        . rw [ite_eq_left hb]; cases toMaxPlusCount_evalMat_dich N w r' q with
          | inl hw => rw [hw]; simp only [NMax.add, NMax.le, List.length_cons, Nat.add_comm]; exact Nat.le_refl _
          | inr hw => rw [hw]; exact MaxPlusAutomaton.nmax_bot_le _
        . rw [ite_eq_right hb]; exact MaxPlusAutomaton.nmax_bot_le _
      . refine NMax.le_trans ?_ (MaxPlusAutomaton.le_maxN _ r)
        have ht : (toMaxPlusCount N).trans a p r = if N.trans a p r then NMax.fin 1 else NMax.negInf := rfl
        rw [ht, ite_eq_left hand.2, hr.2]
        simp only [NMax.add, NMax.le, List.length_cons, Nat.add_comm]; exact Nat.le_refl _
    . intro h; cases h with | intro p hp =>
      have haw := hp.2; rw [evalMat_cons_nmax] at haw
      cases exists_eq_finMaxN q.pos (fun r =>
        NMax.add ((toMaxPlusCount N).trans a p r) ((toMaxPlusCount N).evalMat w r q)) with | intro r hr =>
      have ht : (toMaxPlusCount N).trans a p r = if N.trans a p r then NMax.fin 1 else NMax.negInf := rfl
      rw [hr, ht] at haw; by_cases hb : N.trans a p r = true
      . rw [ite_eq_left hb] at haw; cases toMaxPlusCount_evalMat_dich N w r q with
        | inl hw =>
          exact Exists.intro r (And.intro ((any_allFin_iff _).mpr
            (Exists.intro p ((Bool.and_eq_true _ _).mpr (And.intro hp.1 hb)))) hw)
        | inr hw => rw [hw] at haw; cases haw
      . rw [ite_eq_right hb] at haw; cases haw
/-- Exact evaluation of `toMaxPlusCount N`. -/
theorem toMaxPlusCount_eval {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize)
    (w : List (Fin sigmaSize)) :
    (toMaxPlusCount N).eval w = if N.accepts w then NMax.fin w.length else NMax.negInf := by
  dsimp only [MaxPlusAutomaton.eval]
  by_cases hacc : N.accepts w = true
  . rw [ite_eq_left hacc]
    cases (any_allFin_iff _).mp hacc with | intro q hq =>
    have hqand := (Bool.and_eq_true _ _).mp hq
    cases (foldl_step_iff N w N.init q).mp hqand.1 with | intro p hp =>
    apply NMax.le_antisymm
    . refine MaxPlusAutomaton.maxN_le _ _ (fun p' => MaxPlusAutomaton.maxN_le _ _ (fun q' => ?_))
      have hI : (toMaxPlusCount N).init p' = if N.init p' then NMax.fin 0 else NMax.negInf := rfl
      have hF : (toMaxPlusCount N).final q' = if N.final q' then NMax.fin 0 else NMax.negInf := rfl
      rw [hI, hF]; by_cases hi : N.init p' = true <;> by_cases hf : N.final q' = true
      . rw [ite_eq_left hi, ite_eq_left hf]; cases toMaxPlusCount_evalMat_dich N w p' q' with
        | inl hw => rw [hw, NMax.zero_add, NMax.add_zero]; exact NMax.le_refl _
        | inr hw => rw [hw, MaxPlusAutomaton.nmax_bot_add, MaxPlusAutomaton.nmax_add_bot]
                    exact MaxPlusAutomaton.nmax_bot_le _
      . rw [ite_eq_right hf, MaxPlusAutomaton.nmax_add_bot, MaxPlusAutomaton.nmax_add_bot]
        exact MaxPlusAutomaton.nmax_bot_le _
      . rw [ite_eq_right hi]; exact MaxPlusAutomaton.nmax_bot_le _
      . rw [ite_eq_right hi]; exact MaxPlusAutomaton.nmax_bot_le _
    . refine NMax.le_trans ?_ (MaxPlusAutomaton.le_maxN _ p)
      refine NMax.le_trans ?_ (MaxPlusAutomaton.le_maxN _ q)
      have hIp : (toMaxPlusCount N).init p = if N.init p then NMax.fin 0 else NMax.negInf := rfl
      have hFq : (toMaxPlusCount N).final q = if N.final q then NMax.fin 0 else NMax.negInf := rfl
      rw [hIp, hFq, ite_eq_left hp.1, ite_eq_left hqand.2, hp.2, NMax.zero_add, NMax.add_zero]; exact NMax.le_refl _
  . have hfalse : N.accepts w = false := by cases h : N.accepts w <;> simp_all
    rw [ite_eq_right (by rw [hfalse]; intro h; cases h)]
    apply NMax.le_antisymm _ (MaxPlusAutomaton.nmax_bot_le _)
    refine MaxPlusAutomaton.maxN_le _ _ (fun p' => MaxPlusAutomaton.maxN_le _ _ (fun q' => ?_))
    have hI : (toMaxPlusCount N).init p' = if N.init p' then NMax.fin 0 else NMax.negInf := rfl
    have hF : (toMaxPlusCount N).final q' = if N.final q' then NMax.fin 0 else NMax.negInf := rfl
    rw [hI, hF]; by_cases hi : N.init p' = true <;> by_cases hf : N.final q' = true
    . rw [ite_eq_left hi, ite_eq_left hf]; cases toMaxPlusCount_evalMat_dich N w p' q' with
      | inl hw =>
        exfalso; have hrun := (foldl_step_iff N w N.init q').mpr (Exists.intro p' (And.intro hi hw))
        have htrue : N.accepts w = true := (any_allFin_iff _).mpr
          (Exists.intro q' ((Bool.and_eq_true _ _).mpr (And.intro hrun hf)))
        rw [htrue] at hfalse; cases hfalse
      | inr hw => rw [hw, MaxPlusAutomaton.nmax_bot_add, MaxPlusAutomaton.nmax_add_bot]
                  exact MaxPlusAutomaton.nmax_bot_le _
    . rw [ite_eq_right hf, MaxPlusAutomaton.nmax_add_bot, MaxPlusAutomaton.nmax_add_bot]
      exact MaxPlusAutomaton.nmax_bot_le _
    . rw [ite_eq_right hi]; exact MaxPlusAutomaton.nmax_bot_le _
    . rw [ite_eq_right hi]; exact MaxPlusAutomaton.nmax_bot_le _
/-- Totalized counting automaton assigning `|w|` when `N` accepts `w` and `0` otherwise. -/
def countOrZeroAut {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize) :
    MaxPlusAutomaton sigmaSize (qSize + 1) :=
  MaxPlusAutomaton.totalizeZero (toMaxPlusCount N)
/-- Exact semantics of `countOrZeroAut N`. -/
theorem countOrZeroAut_eval {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize)
    (w : List (Fin sigmaSize)) :
    (countOrZeroAut N).eval w = if N.accepts w then NMax.fin w.length else NMax.fin 0 := by
  rw [countOrZeroAut, MaxPlusAutomaton.totalizeZero_eval, toMaxPlusCount_eval]
  by_cases h : N.accepts w = true
  . rw [ite_eq_left h, ite_eq_left h]; exact congrArg NMax.fin (Nat.zero_max w.length)
  . rw [ite_eq_right h, ite_eq_right h]; rfl
/-- Proposition 3.4: NFA cofiniteness reduces to Big-O comparison using `c = max 1 L`. -/
theorem prop3_4_bigO {sigmaSize qSize : Nat} (N : NFA sigmaSize qSize) :
    N.IsCofinite <-> MaxPlusAutomaton.BigO (lenAut sigmaSize) (countOrZeroAut N) := by
  constructor
  . intro hcof; cases hcof with | intro L hbound =>
    refine Exists.intro (max 1 L) (And.intro (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 L)) (fun w => ?_))
    right; rw [lenAut_eval, countOrZeroAut_eval]; by_cases h : N.accepts w = true
    . rw [ite_eq_left h]; refine Exists.intro w.length (Exists.intro w.length (And.intro rfl (And.intro rfl ?_)))
      have h1 : 1 <= max 1 L := Nat.le_max_left 1 L
      exact Nat.le_trans (by simpa using Nat.mul_le_mul_right w.length h1) (Nat.le_add_right _ _)
    . have hfalse : N.accepts w = false := by cases h' : N.accepts w <;> simp_all
      rw [ite_eq_right h]; refine Exists.intro w.length (Exists.intro 0 (And.intro rfl (And.intro rfl ?_)))
      have hwl := hbound w hfalse; have hL : L <= max 1 L := Nat.le_max_right 1 L; omega
  . intro hbg; cases hbg with
    | intro c hc =>
      refine Exists.intro c (fun w hw => ?_)
      cases hc.2 w with
    | inl hlen => rw [lenAut_eval] at hlen; cases hlen
    | inr h => cases h with | intro na hna => cases hna with | intro nb hnb =>
      have ha := hnb.1; have hb := hnb.2.1; rw [lenAut_eval] at ha; cases ha
      rw [countOrZeroAut_eval, ite_eq_right (by rw [hw]; intro h0; cases h0)] at hb; cases hb; omega
end NFA

/-! ## Section 4c: Joint Transition Semigroup `M_{A,B}` and `bar(M_{A,B})` Generators -/

/-- Single-letter transition element `(p, wt, q, M_B(a))` in `SemigroupElem qASize qBSize NMax`. -/
def genStepNMax {sigmaSize qASize qBSize : Nat} (A : MaxPlusAutomaton sigmaSize qASize)
    (B : MaxPlusAutomaton sigmaSize qBSize) (a : Fin sigmaSize) (p q : Fin qASize) :
    SemigroupElem qASize qBSize NMax :=
  match A.trans a p q with | .negInf => .bot | .fin n => .elem p (.fin n) q (B.trans a)
/-- Projection `barNMax : SemigroupElem qSize d NMax -> SemigroupElem qSize d OmegaBar`. -/
def SemigroupElem.barNMax {qSize d : Nat} : SemigroupElem qSize d NMax -> SemigroupElem qSize d OmegaBar
  | .bot => .bot | .elem p x q M => .elem p (NMax.bar x) q (Mat.barNMax M)
/-- `barNMax` is a semigroup morphism on `SemigroupElem qSize d NMax`. -/
theorem SemigroupElem.barNMax_mul {qSize d : Nat} (a b : SemigroupElem qSize d NMax) :
    (a.mul srNMax b).barNMax = a.barNMax.mul srOmegaBar b.barNMax := by
  cases a with | bot => rfl | elem p1 x1 q1 M1 => cases b with | bot => rfl | elem p2 x2 q2 M2 =>
    dsimp only [SemigroupElem.mul, SemigroupElem.barNMax]; by_cases h : q1 = p2
    . rw [ite_eq_left h, ite_eq_left h]; dsimp only [SemigroupElem.barNMax]
      have h1 : (srNMax.add x1 x2).bar = srOmegaBar.add x1.bar x2.bar := lem4_2_add x1 x2
      rw [h1, Mat.barNMax_mul]
    . rw [ite_eq_right h, ite_eq_right h]
/-- Abstracted single-letter generator `(p, bar wt, q, bar M_B(a))` in `OmegaBar`. -/
def genStepBar {sigmaSize qASize qBSize : Nat} (A : MaxPlusAutomaton sigmaSize qASize)
    (B : MaxPlusAutomaton sigmaSize qBSize) (a : Fin sigmaSize) (p q : Fin qASize) :
    SemigroupElem qASize qBSize OmegaBar := (genStepNMax A B a p q).barNMax
/-- Joint semigroup `M_{A,B}` generated by single-letter transitions. -/
inductive InMAB {sigmaSize qASize qBSize : Nat} (A : MaxPlusAutomaton sigmaSize qASize)
    (B : MaxPlusAutomaton sigmaSize qBSize) : SemigroupElem qASize qBSize NMax -> Prop where
  | gen (a : Fin sigmaSize) (p q : Fin qASize) : InMAB A B (genStepNMax A B a p q)
  | mul {x y : SemigroupElem qASize qBSize NMax} : InMAB A B x -> InMAB A B y -> InMAB A B (x.mul srNMax y)
/-- Abstracted joint semigroup `bar(M_{A,B})` over `OmegaBar`. -/
inductive InMBarAB {sigmaSize qASize qBSize : Nat} (A : MaxPlusAutomaton sigmaSize qASize)
    (B : MaxPlusAutomaton sigmaSize qBSize) : SemigroupElem qASize qBSize OmegaBar -> Prop where
  | gen (a : Fin sigmaSize) (p q : Fin qASize) : InMBarAB A B (genStepBar A B a p q)
  | mul {x y : SemigroupElem qASize qBSize OmegaBar} :
      InMBarAB A B x -> InMBarAB A B y -> InMBarAB A B (x.mul srOmegaBar y)
/-- Projection `barNMax` maps `M_{A,B}` into `bar(M_{A,B})`. -/
theorem inMAB_bar_inMBarAB {sigmaSize qASize qBSize : Nat} (A : MaxPlusAutomaton sigmaSize qASize)
    (B : MaxPlusAutomaton sigmaSize qBSize) {x : SemigroupElem qASize qBSize NMax} (hx : InMAB A B x) :
    InMBarAB A B x.barNMax := by
  induction hx with
  | gen a p q => exact InMBarAB.gen a p q
  | mul _ _ ihx ihy => rw [SemigroupElem.barNMax_mul]; exact InMBarAB.mul ihx ihy

