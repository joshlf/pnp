/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Nested Canalizing Boolean Functions and Unique Layer Structure Core

This module provides a self-contained, standalone Lean 4 stdlib foundation for:
- Yuan Li, Frank Ingram, and Huaming Zhang,
  *"Certificate complexity and symmetry of nested canalizing functions"*,
  *Discrete Mathematics & Theoretical Computer Science (DMTCS)*, Vol. 23:3, Article 12 (2021),
  `doi:10.46298/dmtcs.6191` (`arXiv:2001.09094v6`).

## Contents

1. **Words, Boolean Functions, and Permutations (Section 1):**
   - `Word`, `BoolFun`, `flipBit`, `updateBit`, `xorWord`, `notFun`, `xorInputFun`,
     and bijective permutations `Perm n` with `Perm.swap`, `permuteWord`, `permuteFun`.
2. **Finite Enumeration and Subset Cardinality (Section 2):**
   - `subsetCard`, monotonicity, disjoint additivity, permutation invariance, Pigeonhole on `Bool`,
     `allWords n`, and `permOfNodupList`.
3. **Definition 2.1: Nested Canalizing Functions (Section 3):**
   - `evalNCFFrom`, `IsNCFOrder`, `IsNCF`, and last-variable negation normalization.
4. **Equation (1), Equation (3), and Definition 2.2: Layer Forms (Section 4):**
   - `Layer`, `evalMonomial`, `evalLayerCore`, `evalLayerForm`, `evalPrefixXorSum` (Eq. (3)),
     `ValidLayerFormOn`, `LayerForm`, `layerStructure`, and permutation transport.
5. **Theorem 2.1: Inline Zero-Black-Box Characterization and Uniqueness (Section 5):**
   - Canalizing-variable peeling characterization (`isCanalizingVar_evalLayerForm_iff`),
     uniqueness (`layerForm_unique`), constructive `Def 2.1 => Eq. (1)` (`ncf_to_layerForm`),
     constructive `Eq. (1) => Def 2.1` (`layerForm_to_ncf`), and `thm2_1_layer_char`.
-/

set_option autoImplicit false

namespace PNP.LiIZ21NestedCanalizingCore

/-! ## Section 1: Words, Boolean Functions, and Permutations -/

/-- A binary word of length `n`, represented as a function `Fin n -> Bool`. -/
abbrev Word (n : Nat) := Fin n -> Bool

/-- A Boolean function on `n` variables. -/
abbrev BoolFun (n : Nat) := Word n -> Bool

/-- Negate bit `i` of a binary word `x`. -/
def flipBit {n : Nat} (x : Word n) (i : Fin n) : Word n :=
  fun j => if j = i then !x j else x j

/-- Update bit `i` of a binary word `x` to `v`. -/
def updateBit {n : Nat} (x : Word n) (i : Fin n) (v : Bool) : Word n :=
  fun j => if j = i then v else x j

/-- Bitwise XOR of two binary words of length `n`. -/
def xorWord {n : Nat} (x y : Word n) : Word n :=
  fun i => xor (x i) (y i)

/-- Output negation `f ^ 1` of a Boolean function `f`. -/
def notFun {n : Nat} (f : BoolFun n) : BoolFun n :=
  fun x => !f x

/-- Input XOR shift `x |-> f(x ^ beta)` of a Boolean function `f`. -/
def xorInputFun {n : Nat} (f : BoolFun n) (beta : Word n) : BoolFun n :=
  fun x => f (xorWord x beta)

/-- Reading `flipBit x i` at index `i` yields `!x i`. -/
theorem flipBit_self {n : Nat} (x : Word n) (i : Fin n) : flipBit x i i = !x i := by simp [flipBit]

/-- Reading `flipBit x i` at an index `j != i` leaves `x j` unchanged. -/
theorem flipBit_ne {n : Nat} (x : Word n) {i j : Fin n} (h : Ne j i) : flipBit x i j = x j := by simp [flipBit, h]

/-- Flipping the same bit twice restores the original word. -/
theorem flipBit_flipBit {n : Nat} (x : Word n) (i : Fin n) : flipBit (flipBit x i) i = x :=
  funext fun j => by
    by_cases h : j = i
    . subst h; simp [flipBit]
    . simp [flipBit, h]

/-- Reading `updateBit x i v` at index `i` yields `v`. -/
theorem updateBit_self {n : Nat} (x : Word n) (i : Fin n) (v : Bool) : updateBit x i v i = v := by simp [updateBit]

/-- Reading `updateBit x i v` at an index `j != i` leaves `x j` unchanged. -/
theorem updateBit_ne {n : Nat} (x : Word n) {i j : Fin n} (v : Bool) (h : Ne j i) :
    updateBit x i v j = x j := by simp [updateBit, h]

/-- Bitwise XOR with the same mask twice is the identity. -/
theorem xorWord_self_right {n : Nat} (x beta : Word n) : xorWord (xorWord x beta) beta = x :=
  funext fun i => by cases h1 : x i <;> cases h2 : beta i <;> simp [xorWord, h1, h2]

/-- Bitwise XOR commutes with `flipBit`. -/
theorem xorWord_flipBit {n : Nat} (x beta : Word n) (i : Fin n) :
    xorWord (flipBit x i) beta = flipBit (xorWord x beta) i :=
  funext fun j => by
    by_cases h : j = i
    . subst h; cases hx : x j <;> cases hb : beta j <;> simp [xorWord, flipBit, hx, hb]
    . simp [xorWord, flipBit, h]

/-- A permutation (bijection) of `Fin n`. -/
structure Perm (n : Nat) where
  -- Forward map of the permutation.
  toFun : Fin n -> Fin n
  -- Inverse map of the permutation.
  invFun : Fin n -> Fin n
  -- Left-inverse law `invFun (toFun i) = i`.
  left_inv : forall i, invFun (toFun i) = i
  -- Right-inverse law `toFun (invFun i) = i`.
  right_inv : forall i, toFun (invFun i) = i

/-- Two permutations with the same forward map are equal. -/
theorem Perm.ext {n : Nat} {p q : Perm n} (h : forall i, p.toFun i = q.toFun i) : p = q := by
  cases p with
  | mk f fi fl fr =>
    cases q with
    | mk g gi gl gr =>
      have hfg : f = g := funext h
      subst hfg
      have hinv : fi = gi := funext fun i => by
        calc fi i = fi (f (gi i)) := by rw [gr i]
          _ = gi i := fl (gi i)
      subst hinv
      rfl

/-- The identity permutation on `Fin n`. -/
def Perm.id (n : Nat) : Perm n where
  toFun i := i
  invFun i := i
  left_inv _ := rfl
  right_inv _ := rfl

/-- The inverse of a permutation. -/
def Perm.symm {n : Nat} (p : Perm n) : Perm n where
  toFun := p.invFun
  invFun := p.toFun
  left_inv := p.right_inv
  right_inv := p.left_inv

/-- Composition `(p.comp q).toFun i = p.toFun (q.toFun i)`. -/
def Perm.comp {n : Nat} (p q : Perm n) : Perm n where
  toFun i := p.toFun (q.toFun i)
  invFun i := q.invFun (p.invFun i)
  left_inv i := by simp [p.left_inv, q.left_inv]
  right_inv i := by simp [p.right_inv, q.right_inv]

/-- Forward maps of permutations are injective. -/
theorem Perm.injective {n : Nat} (p : Perm n) {i j : Fin n} (h : p.toFun i = p.toFun j) :
    i = j := by
  have h' := congrArg p.invFun h
  simpa [p.left_inv] using h'

/-- Inverse maps of permutations are injective. -/
theorem Perm.inv_injective {n : Nat} (p : Perm n) {i j : Fin n} (h : p.invFun i = p.invFun j) :
    i = j :=
  p.symm.injective h

/-- Helper: involution property of raw swap on `Fin n`. -/
private theorem swap_invol {n : Nat} (i j k : Fin n) :
    (if (if k = i then j else if k = j then i else k) = i then j
     else if (if k = i then j else if k = j then i else k) = j then i
     else if k = i then j else if k = j then i else k) = k := by
  by_cases hki : k = i
  . subst hki
    by_cases hij : k = j
    . subst hij; simp
    . simp [Ne.symm hij]
  . by_cases hkj : k = j
    . subst hkj; simp [hki]
    . simp [hki, hkj]

/-- The transposition `(i j)` swapping coordinates `i` and `j`. -/
def Perm.swap {n : Nat} (i j : Fin n) : Perm n where
  toFun k := if k = i then j else if k = j then i else k
  invFun k := if k = i then j else if k = j then i else k
  left_inv k := swap_invol i j k
  right_inv k := swap_invol i j k

/-- Helper: two `if-then-else` expressions with equivalent conditions and equal branches are equal. -/
private theorem ite_eq_of_iff {alpha : Type} {p q : Prop} [Decidable p] [Decidable q]
    (h : p <-> q) {a1 a2 b1 b2 : alpha} (ha : a1 = a2) (hb : b1 = b2) :
    (if p then a1 else b1) = (if q then a2 else b2) := by
  by_cases hp : p
  . simp [hp, h.mp hp, ha]
  . have hq : Not q := fun x => hp (h.mpr x)
    simp [hp, hq, hb]

/-- Swapping an index with itself is the identity permutation. -/
theorem Perm.swap_self {n : Nat} (i : Fin n) : Perm.swap i i = Perm.id n :=
  Perm.ext fun k => by by_cases h : k = i; (subst h; simp [Perm.swap, Perm.id]); simp [Perm.swap, Perm.id, h]

/-- Transpositions are symmetric: `swap i j = swap j i`. -/
theorem Perm.swap_comm {n : Nat} (i j : Fin n) : Perm.swap i j = Perm.swap j i :=
  Perm.ext fun k => by
    by_cases hki : k = i
    . subst hki; by_cases hij : k = j; (subst hij; simp [Perm.swap]); simp [Perm.swap, hij]
    . by_cases hkj : k = j; (subst hkj; simp [Perm.swap, hki]); simp [Perm.swap, hki, hkj]

/-- Applying `swap i j` to `i` returns `j`. -/
theorem Perm.swap_apply_left {n : Nat} (i j : Fin n) : (Perm.swap i j).toFun i = j := by simp [Perm.swap]

/-- Applying `swap i j` to `j` returns `i`. -/
theorem Perm.swap_apply_right {n : Nat} (i j : Fin n) : (Perm.swap i j).toFun j = i := by
  by_cases hij : j = i; (subst hij; simp [Perm.swap]); simp [Perm.swap, hij]

/-- Applying `swap i j` to any index other than `i` and `j` fixes it. -/
theorem Perm.swap_apply_other {n : Nat} {i j k : Fin n} (hki : Ne k i) (hkj : Ne k j) :
    (Perm.swap i j).toFun k = k := by simp [Perm.swap, hki, hkj]

/-- Conjugation identity `(i j) o (j k) o (i j) = (i k)` for distinct `i, j, k`. -/
theorem Perm.swap_conjugate {n : Nat} {i j k : Fin n}
    (hij : Ne i j) (hjk : Ne j k) (hik : Ne i k) :
    (Perm.swap i j).comp ((Perm.swap j k).comp (Perm.swap i j)) = Perm.swap i k :=
  Perm.ext fun x => by
    by_cases hxi : x = i
    . subst hxi; simp [Perm.comp, Perm.swap, Ne.symm hjk, Ne.symm hik]
    . by_cases hxj : x = j
      . subst hxj; simp [Perm.comp, Perm.swap, hij, hjk, hik, Ne.symm hij]
      . by_cases hxk : x = k
        . subst hxk; simp [Perm.comp, Perm.swap, Ne.symm hij, Ne.symm hjk, Ne.symm hik]
        . simp [Perm.comp, Perm.swap, hxi, hxj, hxk]

/-- Permute a word `x` by pulling back coordinates along `sigma`: `(permuteWord x sigma) i = x (sigma i)`. -/
def permuteWord {n : Nat} (x : Word n) (sigma : Perm n) : Word n := fun i => x (sigma.toFun i)

/-- Permute the variables of a Boolean function: `(permuteFun f sigma) x = f(x_{sigma(1)}, ..., x_{sigma(n)})`. -/
def permuteFun {n : Nat} (f : BoolFun n) (sigma : Perm n) : BoolFun n := fun x => f (permuteWord x sigma)

/-- Pulling back along `Perm.id` leaves a word unchanged. -/
theorem permuteWord_id {n : Nat} (x : Word n) : permuteWord x (Perm.id n) = x := rfl

/-- Composition law for `permuteWord`. -/
theorem permuteWord_comp {n : Nat} (x : Word n) (p q : Perm n) :
    permuteWord (permuteWord x p) q = permuteWord x (p.comp q) := rfl

/-- Pulling back along `sigma.symm` and then `sigma` restores `x`. -/
theorem permuteWord_symm_right {n : Nat} (x : Word n) (sigma : Perm n) :
    permuteWord (permuteWord x sigma.symm) sigma = x :=
  funext fun i => by simp [permuteWord, Perm.symm, sigma.left_inv]

/-- Pulling back along `sigma` and then `sigma.symm` restores `x`. -/
theorem permuteWord_symm_left {n : Nat} (x : Word n) (sigma : Perm n) :
    permuteWord (permuteWord x sigma) sigma.symm = x :=
  funext fun i => by simp [permuteWord, Perm.symm, sigma.right_inv]

/-- Permuting variables by `Perm.id` fixes `f`. -/
theorem permuteFun_id {n : Nat} (f : BoolFun n) : permuteFun f (Perm.id n) = f := rfl

/-- Composition law for `permuteFun`. -/
theorem permuteFun_comp {n : Nat} (f : BoolFun n) (p q : Perm n) :
    permuteFun (permuteFun f p) q = permuteFun f (q.comp p) := rfl

/-- Flipping coordinate `sigma i` before permuting by `sigma` flips coordinate `i` after permuting. -/
theorem permuteWord_flipBit {n : Nat} (x : Word n) (sigma : Perm n) (i : Fin n) :
    permuteWord (flipBit x (sigma.toFun i)) sigma = flipBit (permuteWord x sigma) i :=
  funext fun j => by
    by_cases h : j = i
    . subst h; simp [permuteWord, flipBit]
    . have hne : Ne (sigma.toFun j) (sigma.toFun i) := fun heq => h (sigma.injective heq)
      simp [permuteWord, flipBit, h, hne]

/-! ## Section 2: Finite Enumeration and Subset Cardinality -/

/-- Filtering a `Nodup` list preserves `Nodup`. -/
theorem nodup_filter {alpha : Type} (p : alpha -> Bool) :
    forall {l : List alpha}, l.Nodup -> (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: tl, hnd => by
    have hp := List.nodup_cons.mp hnd
    have ihtl := nodup_filter p hp.2
    cases hpa : p a
    . simpa [List.filter, hpa] using ihtl
    . simp only [List.filter, hpa]
      apply List.nodup_cons.mpr
      exact And.intro (fun hmem => hp.1 (List.mem_filter.mp hmem).1) ihtl

/-- Filtering with `fun _ => true` returns the original list. -/
theorem filter_true_eq_self {alpha : Type} :
    forall (l : List alpha), l.filter (fun _ => true) = l
  | [] => rfl
  | a :: tl => by simp [List.filter, filter_true_eq_self tl]

/-- Cardinality of a Boolean-valued subset `S : Fin n -> Bool`. -/
def subsetCard {n : Nat} (S : Fin n -> Bool) : Nat :=
  ((List.finRange n).filter S).length

/-- Helper: filtering by a pointwise stronger predicate produces no more elements. -/
private theorem filter_length_le_of_imp {alpha : Type} (l : List alpha) (p q : alpha -> Bool)
    (h : forall x, Membership.mem l x -> p x = true -> q x = true) :
    (l.filter p).length <= (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    . cases hq : q a <;> simp [List.filter, hp, hq] <;> omega
    . have hq := h a (List.mem_cons_self ..) hp
      simp [List.filter, hp, hq]
      omega

/-- Monotonicity of `subsetCard`. -/
theorem subsetCard_mono {n : Nat} {S T : Fin n -> Bool} (h : forall i, S i = true -> T i = true) :
    subsetCard S <= subsetCard T := filter_length_le_of_imp (List.finRange n) S T (fun i _ hi => h i hi)

/-- `subsetCard S` never exceeds `n`. -/
theorem subsetCard_le_n {n : Nat} (S : Fin n -> Bool) : subsetCard S <= n := by
  unfold subsetCard
  calc ((List.finRange n).filter S).length <= (List.finRange n).length := List.length_filter_le S _
    _ = n := List.length_finRange

/-- `subsetCard S = 0` iff `S` is everywhere `false`. -/
theorem subsetCard_eq_zero_iff {n : Nat} (S : Fin n -> Bool) :
    subsetCard S = 0 <-> forall i, S i = false := by
  unfold subsetCard
  constructor
  . intro h i
    have hnil := List.eq_nil_of_length_eq_zero h
    cases hSi : S i
    . rfl
    . have hm : Membership.mem ((List.finRange n).filter S) i :=
        List.mem_filter.mpr (And.intro (List.mem_finRange i) hSi)
      rw [hnil] at hm; cases hm
  . intro h
    have hnil : (List.finRange n).filter S = [] := List.filter_eq_nil_iff.mpr (fun i _ => by simp [h i])
    simp [hnil]

/-- `0 < subsetCard S` iff `S` contains at least one element. -/
theorem subsetCard_pos_iff {n : Nat} (S : Fin n -> Bool) : 0 < subsetCard S <-> exists i, S i = true := by
  constructor
  . intro hpos; unfold subsetCard at hpos
    cases hf : (List.finRange n).filter S with
    | nil => simp [hf] at hpos
    | cons a tl =>
      have hm : Membership.mem ((List.finRange n).filter S) a := by rw [hf]; exact List.mem_cons_self ..
      exact Exists.intro a (List.mem_filter.mp hm).2
  . intro hex
    match hex with
    | Exists.intro i hi =>
      unfold subsetCard
      have hm := List.mem_filter.mpr (And.intro (List.mem_finRange i) hi)
      cases hf : (List.finRange n).filter S with
      | nil => rw [hf] at hm; cases hm
      | cons _ _ => simp

/-- Helper: a `Nodup` list has length `>= 2` iff it contains two distinct elements. -/
private theorem nodup_length_ge_two_iff {alpha : Type} {l : List alpha} (hnd : l.Nodup) :
    2 <= l.length <-> exists a b, Ne a b /\ Membership.mem l a /\ Membership.mem l b := by
  cases l with
  | nil => simp
  | cons x tl =>
    cases tl with
    | nil =>
      refine Iff.intro (fun h => by simp at h) fun hex => match hex with
        | Exists.intro a (Exists.intro b (And.intro hne (And.intro ha hb))) => by
          simp at ha hb; exact False.elim (hne (ha.trans hb.symm))
    | cons y rest =>
      refine Iff.intro (fun _ => ?_) (fun _ => by simp)
      have hxy : Ne x y := fun heq => by subst heq; exact (List.nodup_cons.mp hnd).1 (List.mem_cons_self ..)
      exact Exists.intro x (Exists.intro y (And.intro hxy (And.intro
        (List.mem_cons_self ..) (List.mem_cons_of_mem x (List.mem_cons_self ..)))))

/-- `2 <= subsetCard S` iff `S` contains two distinct indices. -/
theorem subsetCard_ge_two_iff {n : Nat} (S : Fin n -> Bool) :
    2 <= subsetCard S <-> exists i j, Ne i j /\ S i = true /\ S j = true := by
  unfold subsetCard
  rw [nodup_length_ge_two_iff (nodup_filter S (List.nodup_finRange n))]
  refine Iff.intro
    (fun hex => match hex with
      | Exists.intro i (Exists.intro j (And.intro hne (And.intro hi hj))) =>
        Exists.intro i (Exists.intro j (And.intro hne (And.intro (List.mem_filter.mp hi).2 (List.mem_filter.mp hj).2))))
    (fun hex => match hex with
      | Exists.intro i (Exists.intro j (And.intro hne (And.intro hi hj))) =>
        Exists.intro i (Exists.intro j (And.intro hne (And.intro
          (List.mem_filter.mpr (And.intro (List.mem_finRange i) hi))
          (List.mem_filter.mpr (And.intro (List.mem_finRange j) hj))))))

/-- Disjoint union additivity on lists. -/
private theorem filter_or_length_disjoint {alpha : Type} (l : List alpha) (p q : alpha -> Bool)
    (hdisj : forall x, Membership.mem l x -> !(p x && q x) = true) :
    (l.filter (fun x => p x || q x)).length = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ih' := ih (fun x hx => hdisj x (List.mem_cons_of_mem a hx))
    have ha := hdisj a (List.mem_cons_self ..)
    cases hp : p a <;> cases hq : q a <;> simp [List.filter, hp, hq] at ha |- <;> omega

/-- Disjoint union additivity of `subsetCard`. -/
theorem subsetCard_disjoint_or {n : Nat} (S T : Fin n -> Bool) (hdisj : forall i, !(S i && T i) = true) :
    subsetCard (fun i => S i || T i) = subsetCard S + subsetCard T :=
  filter_or_length_disjoint (List.finRange n) S T (fun i _ => hdisj i)

/-- Complement decomposition for a subset `S` of `T`. -/
theorem subsetCard_sub_add {n : Nat} (S T : Fin n -> Bool) (hsub : forall i, S i = true -> T i = true) :
    subsetCard (fun i => T i && !S i) + subsetCard S = subsetCard T := by
  have heq : (fun i => (T i && !S i) || S i) = T := funext fun i => by
    cases hSi : S i; simp; simp [hsub i hSi]
  have h := subsetCard_disjoint_or (fun i => T i && !S i) S (fun i => by cases S i <;> cases T i <;> rfl)
  rw [heq] at h; exact h.symm

/-- Pigeonhole on `Bool`: a subset of size `>= 3` has two distinct indices with equal `Bool` color. -/
theorem subsetCard_ge_three_pigeonhole {n : Nat} (S c : Fin n -> Bool) (h3 : 3 <= subsetCard S) :
    exists i j, Ne i j /\ S i = true /\ S j = true /\ c i = c j := by
  have hor : (fun i => (S i && !c i) || (S i && c i)) = S := funext fun i => by cases S i <;> cases c i <;> rfl
  have hsum : subsetCard S = subsetCard (fun i => S i && !c i) + subsetCard (fun i => S i && c i) := by
    have h := subsetCard_disjoint_or (fun i => S i && !c i) (fun i => S i && c i)
      (fun i => by cases S i <;> cases c i <;> rfl)
    rw [hor] at h; exact h
  by_cases h0 : 2 <= subsetCard (fun i => S i && !c i)
  . match (subsetCard_ge_two_iff (fun i => S i && !c i)).mp h0 with
    | Exists.intro i (Exists.intro j (And.intro hne (And.intro hi hj))) =>
      have hSi : S i = true := by cases h1 : S i <;> simp [h1] at hi; rfl
      have hci : c i = false := by cases h1 : c i <;> simp [hSi, h1] at hi; rfl
      have hSj : S j = true := by cases h1 : S j <;> simp [h1] at hj; rfl
      have hcj : c j = false := by cases h1 : c j <;> simp [hSj, h1] at hj; rfl
      exact Exists.intro i (Exists.intro j (And.intro hne (And.intro hSi (And.intro hSj (hci.trans hcj.symm)))))
  . match (subsetCard_ge_two_iff (fun i => S i && c i)).mp (by omega) with
    | Exists.intro i (Exists.intro j (And.intro hne (And.intro hi hj))) =>
      have hSi : S i = true := by cases h2 : S i <;> simp [h2] at hi; rfl
      have hci : c i = true := by cases h2 : c i <;> simp [hSi, h2] at hi; rfl
      have hSj : S j = true := by cases h2 : S j <;> simp [h2] at hj; rfl
      have hcj : c j = true := by cases h2 : c j <;> simp [hSj, h2] at hj; rfl
      exact Exists.intro i (Exists.intro j (And.intro hne (And.intro hSi (And.intro hSj (hci.trans hcj.symm)))))

/-- If `l1` is `Nodup` and every element of `l1` lies in `l2`, then `l1.length <= l2.length`. -/
theorem nodup_length_le_of_subset {alpha : Type} [DecidableEq alpha] :
    forall {l1 l2 : List alpha}, l1.Nodup ->
      (forall x, Membership.mem l1 x -> Membership.mem l2 x) -> l1.length <= l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, l2, hnd, hsub => by
    have hnd_pair := List.nodup_cons.mp hnd
    have ha_mem : Membership.mem l2 a := hsub a (List.mem_cons_self ..)
    have hrec := nodup_length_le_of_subset hnd_pair.2 (fun x hx =>
      (List.mem_erase_of_ne (fun heq => by subst heq; exact hnd_pair.1 hx)).mpr
        (hsub x (List.mem_cons_of_mem a hx)))
    have hlen := List.length_erase_of_mem ha_mem
    have hpos : 0 < l2.length := List.length_pos_of_mem ha_mem
    simp only [List.length_cons]; omega

/-- Two `Nodup` lists with the same membership have equal length. -/
theorem nodup_length_eq_of_mem_iff {alpha : Type} [DecidableEq alpha]
    {l1 l2 : List alpha} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hiff : forall x, Membership.mem l1 x <-> Membership.mem l2 x) : l1.length = l2.length :=
  Nat.le_antisymm (nodup_length_le_of_subset h1 (fun x hx => (hiff x).mp hx))
    (nodup_length_le_of_subset h2 (fun x hx => (hiff x).mpr hx))

/-- Mapping an injective function preserves `Nodup`. -/
theorem nodup_map_of_injective {alpha beta : Type} {f : alpha -> beta}
    (hinj : forall a b, f a = f b -> a = b) {l : List alpha} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have hp := List.nodup_cons.mp hnd
    exact List.nodup_cons.mpr (And.intro (fun hm => match List.mem_map.mp hm with
      | Exists.intro b (And.intro hb hfb) => by have := hinj b a hfb; subst this; exact hp.1 hb) (ih hp.2))

/-- `subsetCard` is invariant under coordinate permutations. -/
theorem subsetCard_permute {n : Nat} (S : Fin n -> Bool) (sigma : Perm n) :
    subsetCard (fun i => S (sigma.toFun i)) = subsetCard S := by
  unfold subsetCard
  let l1 := ((List.finRange n).filter (fun i => S (sigma.toFun i))).map sigma.toFun
  let l2 := (List.finRange n).filter S
  have h1 : l1.Nodup :=
    nodup_map_of_injective (fun _ _ h => sigma.injective h) (nodup_filter _ (List.nodup_finRange n))
  have hiff : forall x : Fin n, Membership.mem l1 x <-> Membership.mem l2 x := fun x =>
    Iff.intro
      (fun hx => match List.mem_map.mp hx with
        | Exists.intro i (And.intro hi hsi) => by
          rw [<- hsi]; exact List.mem_filter.mpr (And.intro (List.mem_finRange _) (List.mem_filter.mp hi).2))
      (fun hx => List.mem_map.mpr (Exists.intro (sigma.invFun x) (And.intro
        (List.mem_filter.mpr (And.intro (List.mem_finRange _)
          (by simpa [sigma.right_inv] using (List.mem_filter.mp hx).2)))
        (sigma.right_inv x))))
  simpa [l1, l2, List.length_map] using
    nodup_length_eq_of_mem_iff h1 (nodup_filter S (List.nodup_finRange n)) hiff

/-- Cardinality of a singleton subset `{i}` is `1`. -/
theorem subsetCard_singleton {n : Nat} (i : Fin n) : subsetCard (fun j => decide (j = i)) = 1 := by
  unfold subsetCard
  have h1 := nodup_filter (fun j => decide (j = i)) (List.nodup_finRange n)
  have hiff : forall x : Fin n,
      Membership.mem ((List.finRange n).filter (fun j => decide (j = i))) x <-> Membership.mem [i] x :=
    fun x => by simp [List.mem_filter, List.mem_finRange]
  simpa using nodup_length_eq_of_mem_iff h1 (by simp : ([i] : List (Fin n)).Nodup) hiff

/-- Cardinality of the full subset `fun _ => true` is `n`. -/
theorem subsetCard_all (n : Nat) : subsetCard (fun _ : Fin n => true) = n := by
  unfold subsetCard; rw [filter_true_eq_self, List.length_finRange]

/-- Cardinality of the empty subset `fun _ => false` is `0`. -/
theorem subsetCard_empty (n : Nat) : subsetCard (fun _ : Fin n => false) = 0 := by simp [subsetCard]

/-- Canonical enumeration of all `2^n` binary words of length `n`. -/
def allWords : (n : Nat) -> List (Word n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (allWords n).map (fun w => Fin.cases false w) ++ (allWords n).map (fun w => Fin.cases true w)

/-- Every binary word `x : Word n` occurs in `allWords n`. -/
theorem mem_allWords : forall {n : Nat} (x : Word n), Membership.mem (allWords n) x
  | 0, x => by have hx : x = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i; subst hx; simp [allWords]
  | n + 1, x => by
    let tail : Word n := fun j => x j.succ
    have htail : Membership.mem (allWords n) tail := mem_allWords tail
    have hx : x = Fin.cases (x 0) tail := funext fun i => by cases i using Fin.cases <;> rfl
    rw [hx]
    cases hx0 : x 0
    . exact List.mem_append_left _ (List.mem_map.mpr (Exists.intro tail (And.intro htail rfl)))
    . exact List.mem_append_right _ (List.mem_map.mpr (Exists.intro tail (And.intro htail rfl)))

/-- `allWords n` is always nonempty. -/
theorem allWords_nonempty (n : Nat) : Ne (allWords n) [] := fun h => by
  have hmem : Membership.mem (allWords n) (fun _ => false) := mem_allWords _
  rw [h] at hmem; cases hmem

/-- Build a permutation `Perm n` from any `Nodup` list of length `n` over `Fin n`. -/
def permOfNodupList {n : Nat} (l : List (Fin n)) (hnd : l.Nodup) (hlen : l.length = n) : Perm n := by
  have hsurj : forall y : Fin n, Membership.mem l y := fun y => by
    by_cases hmem : Membership.mem l y
    . exact hmem
    . exfalso
      have hle := nodup_length_le_of_subset (List.nodup_cons.mpr (And.intro hmem hnd))
        (fun x _ => List.mem_finRange x)
      simp only [List.length_cons, hlen, List.length_finRange] at hle; omega
  exact
    { toFun := fun i => l[i.val]'(by omega)
      invFun := fun y => Fin.mk (l.idxOf y) (by have := List.idxOf_lt_length_of_mem (hsurj y); omega)
      left_inv := fun i => Fin.ext (List.Nodup.idxOf_getElem hnd i.val (by omega))
      right_inv := fun y => List.getElem_idxOf (by have := List.idxOf_lt_length_of_mem (hsurj y); omega) }

/-! ## Section 3: Definition 2.1 (Nested Canalizing Functions) -/

/-- Evaluate a nested canalizing cascade from variable step `k` onward (Definition 2.1). -/
def evalNCFFrom {n : Nat} (hn : n >= 1) (sigma : Perm n)
    (a b : Fin n -> Bool) (k : Nat) (x : Word n) : Bool :=
  if hk : k < n then
    if x (sigma.toFun (Fin.mk k hk)) = a (Fin.mk k hk) then
      b (Fin.mk k hk)
    else
      evalNCFFrom hn sigma a b (k + 1) x
  else
    !(b (Fin.mk (n - 1) (Nat.sub_lt hn Nat.one_pos)))
termination_by n - k

/-- `f` is nested canalizing in variable order `sigma` with inputs `a` and outputs `b` (Def. 2.1). -/
def IsNCFOrder {n : Nat} (hn : n >= 1) (f : BoolFun n) (sigma : Perm n)
    (a b : Fin n -> Bool) : Prop :=
  forall x, f x = evalNCFFrom hn sigma a b 0 x

/-- `f` is a nested canalizing Boolean function (Definition 2.1). -/
def IsNCF {n : Nat} (f : BoolFun n) : Prop :=
  exists (hn : n >= 1) (sigma : Perm n) (a b : Fin n -> Bool), IsNCFOrder hn f sigma a b

/-- Flipping both `a (n - 1)` and `b (n - 1)` leaves `evalNCFFrom ... 0 x` invariant. -/
theorem evalNCFFrom_flip_last_zero {n : Nat} (hn : n >= 1) (sigma : Perm n)
    (a b : Fin n -> Bool) (x : Word n) :
    let lastIdx : Fin n := Fin.mk (n - 1) (Nat.sub_lt hn Nat.one_pos)
    let a' : Fin n -> Bool := fun i => if i = lastIdx then !a i else a i
    let b' : Fin n -> Bool := fun i => if i = lastIdx then !b i else b i
    evalNCFFrom hn sigma a' b' 0 x = evalNCFFrom hn sigma a b 0 x := by
  suffices h : forall d k, n - k = d -> k < n ->
      let lastIdx : Fin n := Fin.mk (n - 1) (Nat.sub_lt hn Nat.one_pos)
      let a' : Fin n -> Bool := fun i => if i = lastIdx then !a i else a i
      let b' : Fin n -> Bool := fun i => if i = lastIdx then !b i else b i
      evalNCFFrom hn sigma a' b' k x = evalNCFFrom hn sigma a b k x from h n 0 (by omega) (by omega)
  intro d
  induction d with
  | zero => intro k hd hk; omega
  | succ d ih =>
    intro k hd hk
    by_cases hlast : k = n - 1
    . subst hlast
      have hnext : Not (n - 1 + 1 < n) := by omega
      unfold evalNCFFrom
      simp only [hk, dite_true, ite_true]
      have h1 : evalNCFFrom hn sigma
          (fun i => if i = Fin.mk (n - 1) (Nat.sub_lt hn Nat.one_pos) then !a i else a i)
          (fun i => if i = Fin.mk (n - 1) (Nat.sub_lt hn Nat.one_pos) then !b i else b i)
          (n - 1 + 1) x = b (Fin.mk (n - 1) (Nat.sub_lt hn Nat.one_pos)) := by
        unfold evalNCFFrom; simp [hnext]
      have h2 : evalNCFFrom hn sigma a b (n - 1 + 1) x =
          !(b (Fin.mk (n - 1) (Nat.sub_lt hn Nat.one_pos))) := by
        unfold evalNCFFrom; simp [hnext]
      rw [h1, h2]
      cases x (sigma.toFun (Fin.mk (n - 1) (Nat.sub_lt hn Nat.one_pos))) <;>
        cases a (Fin.mk (n - 1) (Nat.sub_lt hn Nat.one_pos)) <;>
        cases b (Fin.mk (n - 1) (Nat.sub_lt hn Nat.one_pos)) <;> rfl
    . have hne : Ne (Fin.mk k hk) (Fin.mk (n - 1) (Nat.sub_lt hn Nat.one_pos)) :=
        fun heq => hlast (congrArg Fin.val heq)
      have hrec := ih (k + 1) (by omega) (by omega)
      unfold evalNCFFrom
      simp only [hk, dite_true, hne, ite_false]
      by_cases hcond : x (sigma.toFun (Fin.mk k hk)) = a (Fin.mk k hk)
      . simp [hcond]
      . simp [hcond, hrec]

/-- Every NCF on `n >= 2` variables has an order representation with `b_{n-1} = b_{n-2}`. -/
theorem isNCF_normalized_order {n : Nat} (hn2 : n >= 2) {f : BoolFun n} (hf : IsNCF f) :
    exists (sigma : Perm n) (a b : Fin n -> Bool),
      IsNCFOrder (by omega) f sigma a b /\
      b (Fin.mk (n - 1) (by omega)) = b (Fin.mk (n - 2) (by omega)) := by
  match hf with
  | Exists.intro hn1 (Exists.intro sigma (Exists.intro a (Exists.intro b hord))) =>
    by_cases heq : b (Fin.mk (n - 1) (by omega)) = b (Fin.mk (n - 2) (by omega))
    . exact Exists.intro sigma (Exists.intro a (Exists.intro b (And.intro hord heq)))
    . let lastIdx : Fin n := Fin.mk (n - 1) (by omega)
      let a' : Fin n -> Bool := fun i => if i = lastIdx then !a i else a i
      let b' : Fin n -> Bool := fun i => if i = lastIdx then !b i else b i
      refine Exists.intro sigma (Exists.intro a' (Exists.intro b' (And.intro ?_ ?_)))
      . intro x
        rw [hord x]
        exact (evalNCFFrom_flip_last_zero (by omega) sigma a b x).symm
      . have hne : Ne (Fin.mk (n - 2) (by omega)) lastIdx := fun h => by
          have hv := congrArg Fin.val h; simp [lastIdx] at hv; omega
        have hsame : (Fin.mk (n - 1) (by omega) : Fin n) = lastIdx := Fin.ext rfl
        change (if Fin.mk (n - 1) (by omega) = lastIdx then !b (Fin.mk (n - 1) (by omega))
                else b (Fin.mk (n - 1) (by omega))) =
               (if Fin.mk (n - 2) (by omega) = lastIdx then !b (Fin.mk (n - 2) (by omega))
                else b (Fin.mk (n - 2) (by omega)))
        simp only [hsame, hne, ite_true, ite_false]
        cases h1 : b (Fin.mk (n - 1) (by omega)) <;>
          cases h2 : b (Fin.mk (n - 2) (by omega)) <;> simp_all

/-! ## Section 4: Extended Monomials, Equation (1), Equation (3), and Definition 2.2 -/

/-- A single layer (extended monomial) maps each variable to `some a_v` if present or `none` if absent. -/
abbrev Layer (n : Nat) := Fin n -> Option Bool

/-- Characteristic predicate of the variables appearing in layer `L`. -/
def layerSupport {n : Nat} (L : Layer n) : Fin n -> Bool :=
  fun v => (L v).isSome

/-- Size `k_i` of layer `L` (number of variables in `M_i`, Definition 2.2). -/
def layerSize {n : Nat} (L : Layer n) : Nat :=
  subsetCard (layerSupport L)

/-- Evaluate the extended monomial `M_i(x) = prod_{v in V_i} (x_v ^ a_v)` over `F_2`. -/
def evalMonomial {n : Nat} (L : Layer n) (x : Word n) : Bool :=
  (List.finRange n).all (fun v =>
    match L v with
    | none => true
    | some a => xor (x v) a)

/-- `evalMonomial L x = true` iff every variable `v` in `L` takes its non-canalizing value `!a`. -/
theorem evalMonomial_eq_true_iff {n : Nat} (L : Layer n) (x : Word n) :
    evalMonomial L x = true <-> forall v a, L v = some a -> x v = !a := by
  unfold evalMonomial
  rw [List.all_eq_true]
  constructor
  . intro h v a hLv
    have hv := h v (List.mem_finRange v)
    rw [hLv] at hv
    cases hx : x v <;> cases a <;> simp [hx] at hv |-
  . intro h v _
    cases hLv : L v with
    | none => rfl
    | some a =>
      have hx := h v a hLv
      cases a <;> simp [hx]

/-- `evalMonomial L x = false` iff some variable `v` in `L` takes its canalizing input `a`. -/
theorem evalMonomial_eq_false_iff {n : Nat} (L : Layer n) (x : Word n) :
    evalMonomial L x = false <-> exists v a, L v = some a /\ x v = a := by
  constructor
  . intro h
    by_cases hex : exists v a, L v = some a /\ x v = a
    . exact hex
    . have ht : evalMonomial L x = true :=
        (evalMonomial_eq_true_iff L x).mpr fun v a hLv => by
          cases hx : x v <;> cases ha : a
          . exact False.elim (hex (Exists.intro v (Exists.intro false (And.intro (by rw [<- ha]; exact hLv) hx))))
          . rfl
          . rfl
          . exact False.elim (hex (Exists.intro v (Exists.intro true (And.intro (by rw [<- ha]; exact hLv) hx))))
      rw [ht] at h; cases h
  . intro hex
    match hex with
    | Exists.intro v (Exists.intro a (And.intro hLv hxv)) =>
      cases hm : evalMonomial L x
      . rfl
      . have hne := (evalMonomial_eq_true_iff L x).mp hm v a hLv
        rw [hxv] at hne
        cases a <;> cases hne

/-- `evalMonomial L x` depends only on variables in `L`. -/
theorem evalMonomial_congr {n : Nat} (L : Layer n) {x y : Word n}
    (h : forall v, (L v).isSome = true -> x v = y v) :
    evalMonomial L x = evalMonomial L y := by
  cases hx : evalMonomial L x
  . symm
    apply (evalMonomial_eq_false_iff L y).mpr
    match (evalMonomial_eq_false_iff L x).mp hx with
    | Exists.intro v (Exists.intro a (And.intro hLv hxv)) =>
      exact Exists.intro v (Exists.intro a (And.intro hLv ((h v (by simp [hLv])).symm.trans hxv)))
  . symm
    apply (evalMonomial_eq_true_iff L y).mpr
    intro v a hLv
    rw [<- h v (by simp [hLv])]
    exact (evalMonomial_eq_true_iff L x).mp hx v a hLv

/-- Core nested product `M_1(M_2(...(M_{r-1}(M_r ^ 1) ^ 1)...) ^ 1)` (Equation (2)). -/
def evalLayerCore {n : Nat} : List (Layer n) -> Word n -> Bool
  | [], _ => false
  | [L], x => evalMonomial L x
  | L :: L' :: rest, x => evalMonomial L x && !(evalLayerCore (L' :: rest) x)

/-- Evaluate Equation (1): `M_1(M_2(...(M_{r-1}(M_r ^ 1) ^ 1)...) ^ 1) ^ b`. -/
def evalLayerForm {n : Nat} (layers : List (Layer n)) (b : Bool) (x : Word n) : Bool :=
  xor (evalLayerCore layers x) b

/-- Single-layer evaluation: `evalLayerForm [L] b x = if M_1(x) then !b else b`. -/
theorem evalLayerForm_singleton {n : Nat} (L : Layer n) (b : Bool) (x : Word n) :
    evalLayerForm [L] b x = if evalMonomial L x then !b else b := by
  unfold evalLayerForm evalLayerCore
  cases evalMonomial L x <;> cases b <;> rfl

/-- Multi-layer peeling identity: `evalLayerForm (L :: rest) b x = if M_1(x) then evalLayerForm rest (!b) x else b`. -/
theorem evalLayerForm_cons_nonempty {n : Nat} (L : Layer n) {rest : List (Layer n)}
    (hrest : Ne rest []) (b : Bool) (x : Word n) :
    evalLayerForm (L :: rest) b x =
      if evalMonomial L x then evalLayerForm rest (!b) x else b := by
  cases rest with
  | nil => exact False.elim (hrest rfl)
  | cons L' tl =>
    change xor (evalMonomial L x && !(evalLayerCore (L' :: tl) x)) b =
      if evalMonomial L x then xor (evalLayerCore (L' :: tl) x) (!b) else b
    cases evalMonomial L x <;> cases evalLayerCore (L' :: tl) x <;> cases b <;> rfl

/-- Explicit Equation (3) XOR sum `M_1 ^ M_1 M_2 ^ ... ^ M_1 ... M_r` accumulated with prefix `acc`. -/
def evalPrefixXorSumAux {n : Nat} (acc : Bool) : List (Layer n) -> Word n -> Bool
  | [], _ => false
  | L :: rest, x =>
    let p := acc && evalMonomial L x
    xor p (evalPrefixXorSumAux p rest x)

/-- Explicit Equation (3) XOR-of-prefix-products expansion `M_1 ^ M_1 M_2 ^ ... ^ M_1 ... M_r`. -/
def evalPrefixXorSum {n : Nat} (layers : List (Layer n)) (x : Word n) : Bool :=
  evalPrefixXorSumAux true layers x

/-- Scaling the prefix accumulator factors out of `evalPrefixXorSumAux`. -/
private theorem evalPrefixXorSumAux_factor {n : Nat} (acc : Bool) (layers : List (Layer n))
    (x : Word n) :
    evalPrefixXorSumAux acc layers x = (acc && evalPrefixXorSum layers x) := by
  induction layers generalizing acc with
  | nil => simp [evalPrefixXorSum, evalPrefixXorSumAux]
  | cons L rest ih =>
    unfold evalPrefixXorSum evalPrefixXorSumAux
    simp only [Bool.true_and]
    rw [ih (acc && evalMonomial L x), ih (evalMonomial L x)]
    cases acc <;> cases evalMonomial L x <;> cases evalPrefixXorSum rest x <;> rfl

/-- Equation (3) identity: `evalLayerCore layers x = M_1 ^ M_1 M_2 ^ ... ^ M_1 ... M_r`. -/
theorem evalLayerCore_eq_prefixXorSum {n : Nat} (layers : List (Layer n)) (x : Word n) :
    evalLayerCore layers x = evalPrefixXorSum layers x := by
  induction layers with
  | nil => rfl
  | cons L rest ih =>
    cases rest with
    | nil => simp [evalLayerCore, evalPrefixXorSum, evalPrefixXorSumAux]
    | cons L' tl =>
      change (evalMonomial L x && !(evalLayerCore (L' :: tl) x)) =
        xor (true && evalMonomial L x) (evalPrefixXorSumAux (true && evalMonomial L x) (L' :: tl) x)
      rw [ih, Bool.true_and, evalPrefixXorSumAux_factor (evalMonomial L x) (L' :: tl) x]
      cases evalMonomial L x <;> cases evalPrefixXorSum (L' :: tl) x <;> rfl

/-- `evalLayerForm` depends only on variables appearing in some layer of `layers`. -/
theorem evalLayerForm_congr {n : Nat} {layers : List (Layer n)} (b : Bool) {x y : Word n}
    (h : forall L, Membership.mem layers L -> forall v, (L v).isSome = true -> x v = y v) :
    evalLayerForm layers b x = evalLayerForm layers b y := by
  induction layers generalizing b with
  | nil => rfl
  | cons L rest ih =>
    have hL := evalMonomial_congr L (h L (List.mem_cons_self ..))
    cases rest with
    | nil => simp [evalLayerForm_singleton, hL]
    | cons L' tl =>
      rw [evalLayerForm_cons_nonempty L (List.cons_ne_nil _ _),
          evalLayerForm_cons_nonempty L (List.cons_ne_nil _ _), hL]
      rw [ih (!b) (fun M hM => h M (List.mem_cons_of_mem L hM))]

/-- Validity of a layer list partitioning an active variable subset `active : Fin n -> Bool`. -/
structure ValidLayerFormOn {n : Nat} (active : Fin n -> Bool) (layers : List (Layer n)) : Prop where
  -- There is at least one layer (`r >= 1`).
  nonempty : Ne layers []
  -- Every layer contains at least one variable (`k_i >= 1`).
  layer_pos : forall L, Membership.mem layers L -> 1 <= layerSize L
  -- The last layer contains at least two variables (`k_r >= 2`).
  last_ge_two : 2 <= layerSize (layers.getLast nonempty)
  -- Every active variable belongs to some layer.
  cover : forall v, active v = true -> exists i : Fin layers.length, (layers[i.val] v).isSome = true
  -- Inactive variables belong to no layer.
  inactive_none : forall v, active v = false -> forall i : Fin layers.length, layers[i.val] v = none
  -- Distinct layers have disjoint variable supports.
  disjoint : forall (i j : Fin layers.length), Ne i j -> forall v,
    (layers[i.val] v).isSome = true -> layers[j.val] v = none

/-- Peeling off the first layer `L` of a multi-layer `ValidLayerFormOn` leaves a valid tail. -/
theorem ValidLayerFormOn.tail {n : Nat} {active : Fin n -> Bool}
    {L : Layer n} {rest : List (Layer n)} (hrest : Ne rest [])
    (hv : ValidLayerFormOn active (L :: rest)) :
    ValidLayerFormOn (fun v => active v && (L v).isNone) rest := by
  refine
    { nonempty := hrest
      layer_pos := fun M hM => hv.layer_pos M (List.mem_cons_of_mem L hM)
      last_ge_two := by rw [<- List.getLast_cons hrest]; exact hv.last_ge_two
      cover := ?_
      inactive_none := ?_
      disjoint := ?_ }
  . intro v hv_act
    have hact : active v = true := by cases h1 : active v <;> simp [h1] at hv_act; rfl
    have hnone : L v = none := by cases h1 : L v <;> simp [hact, h1] at hv_act; rfl
    match hv.cover v hact with
    | Exists.intro i hi =>
      cases i with
    | mk iv hiv =>
      cases iv with
      | zero =>
        change (L v).isSome = true at hi
        simp [hnone] at hi
      | succ k =>
        have hk : k < rest.length := by simp at hiv; omega
        exact Exists.intro (Fin.mk k hk) hi
  . intro v hv_inact i
    by_cases hact : active v = false
    . exact hv.inactive_none v hact (Fin.mk (i.val + 1) (by simp [i.isLt]))
    . have hact' : active v = true := by cases h : active v <;> simp_all
      have hsome : (L v).isSome = true := by cases hL : L v <;> simp [hact', hL] at hv_inact |-
      have hne : Ne (Fin.mk 0 (by simp) : Fin (L :: rest).length)
          (Fin.mk (i.val + 1) (by simp [i.isLt])) := fun h => by
        have := congrArg Fin.val h; simp at this
      exact hv.disjoint (Fin.mk 0 (by simp)) (Fin.mk (i.val + 1) (by simp [i.isLt])) hne v hsome
  . intro i j hne v hvi
    have hne' : Ne (Fin.mk (i.val + 1) (by simp [i.isLt]) : Fin (L :: rest).length)
        (Fin.mk (j.val + 1) (by simp [j.isLt])) := fun heq =>
      hne (Fin.ext (by have := congrArg Fin.val heq; simp at this; exact this))
    exact hv.disjoint (Fin.mk (i.val + 1) (by simp [i.isLt]))
      (Fin.mk (j.val + 1) (by simp [j.isLt])) hne' v hvi

/-- A canonical Equation (1) layer form for an `n`-variable nested canalizing function. -/
structure LayerForm (n : Nat) where
  -- Ordered list of layers `[M_1, ..., M_r]`.
  layers : List (Layer n)
  -- Outer constant bit `b`.
  b : Bool
  -- Partition and layer-size validity invariants (`k_i >= 1`, `k_r >= 2`).
  valid : ValidLayerFormOn (fun _ => true) layers

/-- Extensionality for `LayerForm n`. -/
theorem LayerForm.ext {n : Nat} {lf1 lf2 : LayerForm n}
    (hl : lf1.layers = lf2.layers) (hb : lf1.b = lf2.b) : lf1 = lf2 := by
  cases lf1; cases lf2; cases hl; cases hb; rfl

/-- Number of layers `r` of a `LayerForm n` (Definition 2.2). -/
def LayerForm.numLayers {n : Nat} (lf : LayerForm n) : Nat := lf.layers.length

/-- Layer structure `<k_1, ..., k_r>` of a `LayerForm n` (Definition 2.2). -/
def LayerForm.layerStructure {n : Nat} (lf : LayerForm n) : List Nat := lf.layers.map layerSize

/-- Boolean function represented by a `LayerForm n` via Equation (1). -/
def LayerForm.eval {n : Nat} (lf : LayerForm n) : BoolFun n := evalLayerForm lf.layers lf.b

/-- Sum of layer sizes equals `subsetCard active` for any `ValidLayerFormOn active layers`. -/
theorem validLayerFormOn_size_sum {n : Nat} :
    forall (layers : List (Layer n)) (active : Fin n -> Bool),
      ValidLayerFormOn active layers -> (layers.map layerSize).sum = subsetCard active
  | [], _, hv => False.elim (hv.nonempty rfl)
  | [L], active, hv => by
    have heq : layerSupport L = active := funext fun v => by
      cases ha : active v
      . have hnone : L v = none := hv.inactive_none v ha (Fin.mk 0 (by simp))
        simp [layerSupport, hnone]
      . match hv.cover v ha with
        | Exists.intro i hi =>
          cases i with
        | mk iv hiv =>
          cases iv with
          | zero => exact hi
          | succ k => simp at hiv
    simp [layerSize, heq]
  | L :: L' :: tl, active, hv => by
    have ih := validLayerFormOn_size_sum (L' :: tl) (fun v => active v && (L v).isNone)
      (hv.tail (List.cons_ne_nil _ _))
    have hsub : forall v, layerSupport L v = true -> active v = true := fun v hvL => by
      cases ha : active v
      . have hnone : L v = none := hv.inactive_none v ha (Fin.mk 0 (by simp))
        simp [layerSupport, hnone] at hvL
      . rfl
    have hcomp : (fun v => active v && !layerSupport L v) =
        (fun v => active v && (L v).isNone) := funext fun v => by
      cases hLv : L v <;> simp [layerSupport, hLv]
    have hadd := subsetCard_sub_add (layerSupport L) active hsub
    rw [hcomp] at hadd
    change layerSize L + ((L' :: tl).map layerSize).sum = subsetCard active
    rw [ih]
    unfold layerSize
    omega

/-- The layer sizes of any `LayerForm n` sum to `n`. -/
theorem LayerForm.layerStructure_sum {n : Nat} (lf : LayerForm n) :
    lf.layerStructure.sum = n := by
  unfold LayerForm.layerStructure
  rw [validLayerFormOn_size_sum lf.layers (fun _ => true) lf.valid]
  exact subsetCard_all n

/-- The number of layers of any `LayerForm n` satisfies `1 <= r` and `r + 1 <= n`. -/
theorem LayerForm.numLayers_bounds {n : Nat} (lf : LayerForm n) :
    1 <= lf.numLayers /\ lf.numLayers + 1 <= n := by
  have hlen_pos : 1 <= lf.layers.length := by
    cases h : lf.layers with
    | nil => exact False.elim (lf.valid.nonempty h)
    | cons _ _ => simp
  have hsum_ge : forall (ls : List (Layer n)) (hne : Ne ls []),
      (forall M, Membership.mem ls M -> 1 <= layerSize M) ->
      2 <= layerSize (ls.getLast hne) -> ls.length + 1 <= (ls.map layerSize).sum := by
    intro ls
    induction ls with
    | nil => intro hne; exact False.elim (hne rfl)
    | cons M tl ih =>
      intro hne hpos hlast
      cases tl with
      | nil =>
        simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero]
        simpa using hlast
      | cons M' rest =>
        have htl_ne : Ne (M' :: rest) [] := List.cons_ne_nil _ _
        have ih' := ih htl_ne (fun X hX => hpos X (List.mem_cons_of_mem M hX))
          (by simpa [List.getLast_cons htl_ne] using hlast)
        have hM := hpos M (List.mem_cons_self ..)
        simp only [List.length_cons, List.map_cons, List.sum_cons] at ih' |-
        omega
  have h1 := hsum_ge lf.layers lf.valid.nonempty lf.valid.layer_pos lf.valid.last_ge_two
  have hsum : (lf.layers.map layerSize).sum = n := lf.layerStructure_sum
  rw [hsum] at h1
  exact And.intro hlen_pos h1

/-- Transport a single layer `L` under coordinate permutation `sigma`. -/
def permuteLayer {n : Nat} (L : Layer n) (sigma : Perm n) : Layer n :=
  fun v => L (sigma.invFun v)

/-- `evalMonomial (permuteLayer L sigma) x = evalMonomial L (permuteWord x sigma)`. -/
theorem evalMonomial_permuteLayer {n : Nat} (L : Layer n) (sigma : Perm n) (x : Word n) :
    evalMonomial (permuteLayer L sigma) x = evalMonomial L (permuteWord x sigma) := by
  cases h : evalMonomial L (permuteWord x sigma)
  . apply (evalMonomial_eq_false_iff _ _).mpr
    match (evalMonomial_eq_false_iff L (permuteWord x sigma)).mp h with
    | Exists.intro u (Exists.intro a (And.intro hLu hxu)) =>
      exact Exists.intro (sigma.toFun u) (Exists.intro a
        (And.intro (by simp [permuteLayer, sigma.left_inv, hLu]) hxu))
  . apply (evalMonomial_eq_true_iff _ _).mpr
    intro v a hLv
    have h' := (evalMonomial_eq_true_iff L (permuteWord x sigma)).mp h (sigma.invFun v) a hLv
    simpa [permuteWord, sigma.right_inv] using h'

/-- Transporting a layer preserves its size. -/
theorem layerSize_permuteLayer {n : Nat} (L : Layer n) (sigma : Perm n) :
    layerSize (permuteLayer L sigma) = layerSize L := by
  unfold layerSize layerSupport permuteLayer
  exact subsetCard_permute (fun v => (L v).isSome) sigma.symm

/-- Transport a `LayerForm n` under coordinate permutation `sigma`. -/
def permuteLayerForm {n : Nat} (lf : LayerForm n) (sigma : Perm n) : LayerForm n where
  layers := lf.layers.map (fun L => permuteLayer L sigma)
  b := lf.b
  valid := by
    have hne : Ne (lf.layers.map (fun L => permuteLayer L sigma)) [] := fun h =>
      lf.valid.nonempty (List.map_eq_nil_iff.mp h)
    refine
      { nonempty := hne
        layer_pos := fun M hM => by
          match List.mem_map.mp hM with
          | Exists.intro L (And.intro hL hML) =>
            subst hML
            rw [layerSize_permuteLayer]; exact lf.valid.layer_pos L hL
        last_ge_two := by
          rw [List.getLast_map hne, layerSize_permuteLayer]; exact lf.valid.last_ge_two
        cover := fun v _ => by
          match lf.valid.cover (sigma.invFun v) rfl with
          | Exists.intro i hi =>
            exact Exists.intro (Fin.mk i.val (by simp [i.isLt])) (by simpa [permuteLayer] using hi)
        inactive_none := fun _ h => by cases h
        disjoint := fun i j hne_ij v hvi => by
          have hiLt : i.val < lf.layers.length := by have := i.isLt; simp at this; exact this
          have hjLt : j.val < lf.layers.length := by have := j.isLt; simp at this; exact this
          have hne' : Ne (Fin.mk i.val hiLt) (Fin.mk j.val hjLt) := fun heq =>
            hne_ij (Fin.ext (congrArg (fun x : Fin lf.layers.length => x.val) heq))
          simpa [permuteLayer] using lf.valid.disjoint (Fin.mk i.val hiLt) (Fin.mk j.val hjLt)
            hne' (sigma.invFun v) (by simpa [permuteLayer] using hvi) }

/-- Evaluating `permuteLayerForm lf sigma` matches `permuteFun lf.eval sigma`. -/
theorem eval_permuteLayerForm {n : Nat} (lf : LayerForm n) (sigma : Perm n) :
    (permuteLayerForm lf sigma).eval = permuteFun lf.eval sigma := by
  funext x
  unfold LayerForm.eval permuteLayerForm permuteFun
  change evalLayerForm (lf.layers.map (fun L => permuteLayer L sigma)) lf.b x =
    evalLayerForm lf.layers lf.b (permuteWord x sigma)
  generalize lf.b = b
  induction lf.layers generalizing b with
  | nil => rfl
  | cons L rest ih =>
    cases rest with
    | nil => simp [evalLayerForm_singleton, evalMonomial_permuteLayer]
    | cons L' tl =>
      have h1 : Ne ((L' :: tl).map (fun M => permuteLayer M sigma)) [] := by simp
      rw [List.map_cons, evalLayerForm_cons_nonempty _ h1,
          evalLayerForm_cons_nonempty L (List.cons_ne_nil _ _), evalMonomial_permuteLayer, ih (!b)]

/-! ## Section 5: Theorem 2.1 (Inline Zero-Black-Box Characterization & Uniqueness) -/

/-- A variable `v` is canalizing for `f` with input `a` and output `c` if `x v = a -> f x = c`. -/
def IsCanalizingVar {n : Nat} (f : BoolFun n) (v : Fin n) (a c : Bool) : Prop :=
  forall x : Word n, x v = a -> f x = c

/-- Canonical all-non-canalizing word for a list of layers `layers`. -/
def allNonCanWord {n : Nat} (layers : List (Layer n)) : Word n :=
  fun v => match layers.findSome? (fun L => L v) with | some a => !a | none => false

/-- If `v` appears in layer `i` of a valid layer form with input `a`, `findSome?` returns `some a`. -/
private theorem findSome_of_valid {n : Nat} {active : Fin n -> Bool} {layers : List (Layer n)}
    (hv : ValidLayerFormOn active layers) (i : Fin layers.length) (v : Fin n) (a : Bool)
    (hLv : layers[i.val] v = some a) :
    layers.findSome? (fun L => L v) = some a := by
  have hgen : forall (ls : List (Layer n)) (k : Nat) (hk : k < ls.length),
      (ls[k]'hk) v = some a -> (forall j : Fin ls.length, Ne j.val k -> ls[j.val] v = none) ->
      ls.findSome? (fun L => L v) = some a := by
    intro ls
    induction ls with
    | nil => intro k hk; cases hk
    | cons M tl ih =>
      intro k hk hkv hoth
      cases k with
      | zero =>
        change M v = some a at hkv
        simp [List.findSome?, hkv]
      | succ k' =>
        have hM : M v = none := hoth (Fin.mk 0 (by simp)) (by simp)
        simp only [List.findSome?, hM]
        apply ih k' (by simp at hk; omega) hkv
        intro j hj
        exact hoth (Fin.mk (j.val + 1) (by simp [j.isLt])) (by simp; omega)
  apply hgen layers i.val i.isLt hLv
  intro j hne
  exact hv.disjoint i j (fun heq => hne (congrArg Fin.val heq).symm) v (by simp [hLv])

/-- On `allNonCanWord layers`, every layer monomial evaluates to `true`. -/
theorem evalMonomial_allNonCanWord {n : Nat} {active : Fin n -> Bool} {layers : List (Layer n)}
    (hv : ValidLayerFormOn active layers) (i : Fin layers.length) :
    evalMonomial layers[i.val] (allNonCanWord layers) = true := by
  apply (evalMonomial_eq_true_iff _ _).mpr
  intro v a hLv
  unfold allNonCanWord
  rw [findSome_of_valid hv i v a hLv]

/-- Value of `evalLayerCore` when every monomial evaluates to `true`. -/
theorem evalLayerCore_allTrue {n : Nat} (layers : List (Layer n)) (x : Word n)
    (hall : forall L, Membership.mem layers L -> evalMonomial L x = true) :
    evalLayerCore layers x = (layers.length % 2 == 1) := by
  induction layers with
  | nil => rfl
  | cons L rest ih =>
    cases rest with
    | nil => simp [evalLayerCore, hall L (List.mem_cons_self ..)]
    | cons L' tl =>
      have hL := hall L (List.mem_cons_self ..)
      have hrest := ih (fun M hM => hall M (List.mem_cons_of_mem L hM))
      unfold evalLayerCore
      rw [hL, hrest]
      simp only [Bool.true_and, List.length_cons]
      have hpar : tl.length % 2 = 0 \/ tl.length % 2 = 1 := by omega
      cases hpar with
      | inl h0 => simp [Nat.add_mod, h0]
      | inr h1 => simp [Nat.add_mod, h1]

/-- Flipping a variable `w` in the last layer flips `evalLayerForm` relative to `allNonCanWord`. -/
theorem evalLayerForm_flip_lastLayer {n : Nat} {active : Fin n -> Bool} {layers : List (Layer n)}
    (hv : ValidLayerFormOn active layers) (b : Bool) (w : Fin n) (aw : Bool)
    (hw : (layers.getLast hv.nonempty) w = some aw) :
    evalLayerForm layers b (flipBit (allNonCanWord layers) w) =
      !(evalLayerForm layers b (allNonCanWord layers)) := by
  have hlast_lt : layers.length - 1 < layers.length :=
    Nat.sub_lt (List.length_pos_iff.mpr hv.nonempty) Nat.one_pos
  have hlast_w : (layers[layers.length - 1]'hlast_lt) w = some aw := by
    rw [<- List.getLast_eq_getElem hv.nonempty]; exact hw
  have hcore : forall (ls : List (Layer n)) (hne : Ne ls []) (x y : Word n),
      (forall i : Fin ls.length, evalMonomial ls[i.val] x = true) ->
      (forall i : Fin ls.length, i.val + 1 < ls.length -> evalMonomial ls[i.val] y = true) ->
      evalMonomial (ls.getLast hne) y = false ->
      evalLayerCore ls y = !(evalLayerCore ls x) := by
    intro ls
    induction ls with
    | nil => intro hne; exact False.elim (hne rfl)
    | cons L rest ih =>
      intro hne x y hx hy hlf
      cases rest with
      | nil =>
        have hx0 : evalMonomial L x = true := hx (Fin.mk 0 (by simp))
        simp only [List.getLast_singleton] at hlf
        simp [evalLayerCore, hx0, hlf]
      | cons L' tl =>
        have htl_ne : Ne (L' :: tl) [] := List.cons_ne_nil _ _
        have hrec := ih htl_ne x y
          (fun i => hx (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)))
          (fun i hi => hy (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)) (Nat.succ_lt_succ hi))
          (by simpa [List.getLast_cons htl_ne] using hlf)
        have hx0 : evalMonomial L x = true := hx (Fin.mk 0 (by simp))
        have hy0 : evalMonomial L y = true := hy (Fin.mk 0 (by simp)) (by simp)
        unfold evalLayerCore
        rw [hx0, hy0, hrec]
        cases evalLayerCore (L' :: tl) x <;> rfl
  let x := allNonCanWord layers
  let y := flipBit x w
  have hy : forall i : Fin layers.length, i.val + 1 < layers.length ->
      evalMonomial layers[i.val] y = true := fun i hi => by
    have hne : Ne (Fin.mk (layers.length - 1) hlast_lt) i := fun heq => by
      have := congrArg Fin.val heq; simp at this; omega
    have hw_none := hv.disjoint (Fin.mk (layers.length - 1) hlast_lt) i hne w (by simp [hlast_w])
    have hcongr : evalMonomial layers[i.val] y = evalMonomial layers[i.val] x :=
      evalMonomial_congr _ fun v hv_some =>
        flipBit_ne x (fun heq => by subst heq; simp [hw_none] at hv_some)
    rw [hcongr]
    exact evalMonomial_allNonCanWord hv i
  have hlf : evalMonomial (layers.getLast hv.nonempty) y = false := by
    apply (evalMonomial_eq_false_iff _ _).mpr
    have hxw : x w = !aw := by
      unfold x allNonCanWord
      rw [findSome_of_valid hv (Fin.mk (layers.length - 1) hlast_lt) w aw hlast_w]
    exact Exists.intro w (Exists.intro aw (And.intro hw (by simp [y, flipBit_self, hxw])))
  unfold evalLayerForm
  rw [hcore layers hv.nonempty x y (evalMonomial_allNonCanWord hv) hy hlf]
  cases evalLayerCore layers x <;> cases b <;> rfl

/-- In any valid layer form, there exists a last-layer variable distinct from any given `v`. -/
private theorem exists_lastLayer_var_ne {n : Nat} {active : Fin n -> Bool} {layers : List (Layer n)}
    (hv : ValidLayerFormOn active layers) (v : Fin n) :
    exists w aw, Ne w v /\ (layers.getLast hv.nonempty) w = some aw := by
  match (subsetCard_ge_two_iff _).mp hv.last_ge_two with
  | Exists.intro u1 (Exists.intro u2 (And.intro hne (And.intro hu1 hu2))) =>
    by_cases h1 : u1 = v
    . subst h1
      cases hL : (layers.getLast hv.nonempty) u2 with
      | none => simp [layerSupport, hL] at hu2
      | some a => exact Exists.intro u2 (Exists.intro a (And.intro (Ne.symm hne) hL))
    . cases hL : (layers.getLast hv.nonempty) u1 with
      | none => simp [layerSupport, hL] at hu1
      | some a => exact Exists.intro u1 (Exists.intro a (And.intro h1 hL))

/-- Helper: evaluating `evalLayerForm (L :: rest) b x` when `evalMonomial L x = false` returns `b`. -/
private theorem evalLayerForm_head_false {n : Nat} (L : Layer n) (rest : List (Layer n))
    (b : Bool) (x : Word n) (hM : evalMonomial L x = false) :
    evalLayerForm (L :: rest) b x = b := by
  cases rest with
  | nil => simp [evalLayerForm_singleton, hM]
  | cons _ _ => simp [evalLayerForm_cons_nonempty L (List.cons_ne_nil _ _), hM]

/-- Helper: evaluating `evalLayerForm (L :: L2 :: tl) b y` when `M_1 = true` and `M_2 = false` returns `!b`. -/
private theorem evalLayerForm_second_false {n : Nat} (L L2 : Layer n) (tl : List (Layer n))
    (b : Bool) (y : Word n) (hM1 : evalMonomial L y = true) (hM2 : evalMonomial L2 y = false) :
    evalLayerForm (L :: L2 :: tl) b y = !b := by
  rw [evalLayerForm_cons_nonempty L (List.cons_ne_nil _ _), hM1]
  simp only [ite_true]
  exact evalLayerForm_head_false L2 tl (!b) y hM2

/-- Core peeling characterization: `v` is canalizing with `(a, c)` iff `L_1 v = some a` and `c = b`. -/
theorem isCanalizingVar_evalLayerForm_iff {n : Nat} {active : Fin n -> Bool}
    {L : Layer n} {rest : List (Layer n)} (hv : ValidLayerFormOn active (L :: rest))
    (b : Bool) (v : Fin n) (a c : Bool) :
    IsCanalizingVar (evalLayerForm (L :: rest) b) v a c <-> L v = some a /\ c = b := by
  constructor
  . intro hcan
    cases hLv : L v with
    | some a' =>
      have haa' : a = a' := by
        by_cases heq : a = a'
        . exact heq
        . exfalso
          have ha_not : a = !a' := by cases a <;> cases a' <;> simp_all
          match exists_lastLayer_var_ne hv v with
          | Exists.intro w (Exists.intro aw (And.intro hwv hlw)) =>
            let x := allNonCanWord (L :: rest)
            have hxv : x v = !a' := by
              unfold x allNonCanWord; rw [findSome_of_valid hv (Fin.mk 0 (by simp)) v a' hLv]
            have hfx := hcan x (hxv.trans ha_not.symm)
            have hfy := hcan (flipBit x w) ((flipBit_ne x (Ne.symm hwv)).trans (hxv.trans ha_not.symm))
            have hflip := evalLayerForm_flip_lastLayer hv b w aw hlw
            rw [hfx, hfy] at hflip; cases c <;> cases hflip
      subst haa'
      have hM := (evalMonomial_eq_false_iff L (fun _ => a)).mpr (Exists.intro v (Exists.intro a (And.intro hLv rfl)))
      exact And.intro rfl ((hcan (fun _ => a) rfl).symm.trans (evalLayerForm_head_false L rest b _ hM))
    | none =>
      exfalso
      match (subsetCard_pos_iff _).mp (hv.layer_pos L (List.mem_cons_self ..)) with
      | Exists.intro u hu =>
        cases hLu : L u with
        | none => simp [layerSupport, hLu] at hu
        | some au =>
          have huv : Ne u v := fun heq => by subst heq; simp [hLv] at hLu
          let x1 : Word n := updateBit (fun _ => a) u au
          have hM1 := (evalMonomial_eq_false_iff L x1).mpr
            (Exists.intro u (Exists.intro au (And.intro hLu (updateBit_self _ u au))))
          have hcb : c = b := (hcan x1 (updateBit_ne _ au (Ne.symm huv))).symm.trans
            (evalLayerForm_head_false L rest b x1 hM1)
          cases rest with
          | nil =>
            match exists_lastLayer_var_ne hv v with
            | Exists.intro w (Exists.intro aw (And.intro hwv hlw)) =>
              let x := updateBit (allNonCanWord [L]) v a
              have hcx : evalLayerForm [L] b x = evalLayerForm [L] b (allNonCanWord [L]) :=
                evalLayerForm_congr b fun M hM z hz => by
                  have hML : M = L := by simpa using hM
                  subst hML; exact updateBit_ne _ a (fun heq => by subst heq; simp [hLv] at hz)
              have hcy : evalLayerForm [L] b (flipBit x w) = evalLayerForm [L] b (flipBit (allNonCanWord [L]) w) :=
                evalLayerForm_congr b fun M hM z hz => by
                  have hML : M = L := by simpa using hM
                  subst hML
                  have hzv : Ne z v := fun heq => by subst heq; simp [hLv] at hz
                  by_cases hzw : z = w
                  . subst hzw; simp [x, flipBit_self, updateBit_ne _ a hzv]
                  . simp [x, flipBit_ne _ hzw, updateBit_ne _ a hzv]
              have hflip := evalLayerForm_flip_lastLayer hv b w aw hlw
              rw [<- hcx, <- hcy, hcan x (updateBit_self _ v a),
                  hcan (flipBit x w) ((flipBit_ne x (Ne.symm hwv)).trans (updateBit_self _ v a))] at hflip
              cases c <;> cases hflip
          | cons L2 tl =>
            cases hL2v : L2 v with
            | none =>
              match (subsetCard_pos_iff _).mp (hv.layer_pos L2 (List.mem_cons_of_mem L (List.mem_cons_self ..))) with
              | Exists.intro w2 hw2 =>
                cases hL2w : L2 w2 with
                | none => simp [layerSupport, hL2w] at hw2
                | some aw2 =>
                  have hw2v : Ne w2 v := fun heq => by subst heq; simp [hL2v] at hL2w
                  have hLw2 : L w2 = none := hv.disjoint (Fin.mk 1 (by simp)) (Fin.mk 0 (by simp))
                    (fun h => by have := congrArg Fin.val h; simp at this) w2 (by simp [hL2w])
                  let y : Word n := updateBit (updateBit (allNonCanWord (L :: L2 :: tl)) w2 aw2) v a
                  have hMLy : evalMonomial L y = true := by
                    have hc : evalMonomial L y = evalMonomial L (allNonCanWord (L :: L2 :: tl)) :=
                      evalMonomial_congr L fun z hz => by
                        have hzv : Ne z v := fun heq => by subst heq; simp [hLv] at hz
                        have hzw : Ne z w2 := fun heq => by subst heq; simp [hLw2] at hz
                        simp [y, updateBit_ne _ a hzv, updateBit_ne _ aw2 hzw]
                    rw [hc]; exact evalMonomial_allNonCanWord hv (Fin.mk 0 (by simp))
                  have hyw2 : y w2 = aw2 := by unfold y; rw [updateBit_ne _ a hw2v, updateBit_self]
                  have hML2y := (evalMonomial_eq_false_iff L2 y).mpr
                    (Exists.intro w2 (Exists.intro aw2 (And.intro hL2w hyw2)))
                  have hc' := hcan y (updateBit_self _ v a)
                  rw [evalLayerForm_second_false L L2 tl b y hMLy hML2y, hcb] at hc'; cases b <;> cases hc'
            | some a2 =>
              by_cases haa2 : a = a2
              . let y : Word n := updateBit (allNonCanWord (L :: L2 :: tl)) v a
                have hMLy : evalMonomial L y = true := by
                  have hc : evalMonomial L y = evalMonomial L (allNonCanWord (L :: L2 :: tl)) :=
                    evalMonomial_congr L fun z hz => updateBit_ne _ a (fun heq => by subst heq; simp [hLv] at hz)
                  rw [hc]; exact evalMonomial_allNonCanWord hv (Fin.mk 0 (by simp))
                have hML2y := (evalMonomial_eq_false_iff L2 y).mpr
                  (Exists.intro v (Exists.intro a2 (And.intro hL2v ((updateBit_self _ v a).trans haa2))))
                have hc' := hcan y (updateBit_self _ v a)
                rw [evalLayerForm_second_false L L2 tl b y hMLy hML2y, hcb] at hc'; cases b <;> cases hc'
              . have ha_not : a = !a2 := by cases a <;> cases a2 <;> simp_all
                match exists_lastLayer_var_ne hv v with
                | Exists.intro w (Exists.intro aw (And.intro hwv hlw)) =>
                  let x := allNonCanWord (L :: L2 :: tl)
                  have hxv : x v = !a2 := by
                    unfold x allNonCanWord; rw [findSome_of_valid hv (Fin.mk 1 (by simp)) v a2 hL2v]
                  have hfx := hcan x (hxv.trans ha_not.symm)
                  have hfy := hcan (flipBit x w) ((flipBit_ne x (Ne.symm hwv)).trans (hxv.trans ha_not.symm))
                  have hflip := evalLayerForm_flip_lastLayer hv b w aw hlw
                  rw [hfx, hfy] at hflip; cases c <;> cases hflip
  . intro hpair
    match hpair with
    | And.intro hLv hcb =>
      subst hcb; intro x hxv
      exact evalLayerForm_head_false L rest c x
        ((evalMonomial_eq_false_iff L x).mpr (Exists.intro v (Exists.intro a (And.intro hLv hxv))))

/-- Helper: if `[L]` and `L :: M :: tl` are both valid on `active`, contradiction. -/
private theorem valid_nil_cons_absurd {n : Nat} {active : Fin n -> Bool}
    {L M : Layer n} {tl : List (Layer n)}
    (h1 : ValidLayerFormOn active [L]) (h2 : ValidLayerFormOn active (L :: M :: tl)) : False := by
  match (subsetCard_pos_iff _).mp
    (h2.layer_pos M (List.mem_cons_of_mem L (List.mem_cons_self ..))) with
  | Exists.intro w hw =>
    have hLw : L w = none :=
      h2.disjoint (Fin.mk 1 (by simp)) (Fin.mk 0 (by simp))
        (fun h => by have := congrArg Fin.val h; simp at this) w hw
    cases ha : active w
    . have hnone : M w = none := h2.inactive_none w ha (Fin.mk 1 (by simp))
      simp [layerSupport, hnone] at hw
    . match h1.cover w ha with
      | Exists.intro i hi =>
        cases i with
        | mk iv hiv =>
          cases iv with
          | zero =>
            change (L w).isSome = true at hi
            simp [hLw] at hi
          | succ k => simp at hiv

/-- Uniqueness of Equation (1) layer decomposition on any active variable subset (peeling induction). -/
theorem validLayerFormOn_unique {n : Nat} :
    forall (layers1 layers2 : List (Layer n)) (active : Fin n -> Bool) (b1 b2 : Bool),
      ValidLayerFormOn active layers1 -> ValidLayerFormOn active layers2 ->
      evalLayerForm layers1 b1 = evalLayerForm layers2 b2 -> layers1 = layers2 /\ b1 = b2
  | [], _, _, _, _, hv1, _, _ => False.elim (hv1.nonempty rfl)
  | _, [], _, _, _, _, hv2, _ => False.elim (hv2.nonempty rfl)
  | L1 :: rest1, L2 :: rest2, active, b1, b2, hv1, hv2, heq => by
    match (subsetCard_pos_iff _).mp (hv1.layer_pos L1 (List.mem_cons_self ..)) with
    | Exists.intro u hu =>
      cases hL1u : L1 u with
    | none => simp [layerSupport, hL1u] at hu
    | some au =>
      have hcan1 : IsCanalizingVar (evalLayerForm (L1 :: rest1) b1) u au b1 :=
        (isCanalizingVar_evalLayerForm_iff hv1 b1 u au b1).mpr (And.intro hL1u rfl)
      rw [heq] at hcan1
      have hb : b1 = b2 := ((isCanalizingVar_evalLayerForm_iff hv2 b2 u au b1).mp hcan1).2
      subst hb
      have hL : L1 = L2 := funext fun v => by
        cases h1 : L1 v with
        | none =>
          cases h2 : L2 v with
          | none => rfl
          | some a =>
            have hc2 := (isCanalizingVar_evalLayerForm_iff hv2 b1 v a b1).mpr (And.intro h2 rfl)
            rw [<- heq] at hc2
            have hc1 := (isCanalizingVar_evalLayerForm_iff hv1 b1 v a b1).mp hc2
            rw [h1] at hc1; cases hc1.1
        | some a =>
          have hc1 := (isCanalizingVar_evalLayerForm_iff hv1 b1 v a b1).mpr (And.intro h1 rfl)
          rw [heq] at hc1
          exact ((isCanalizingVar_evalLayerForm_iff hv2 b1 v a b1).mp hc1).1.symm
      subst hL
      cases rest1 with
      | nil =>
        cases rest2 with
        | nil => exact And.intro rfl rfl
        | cons M2 tl2 => exact False.elim (valid_nil_cons_absurd hv1 hv2)
      | cons M1 tl1 =>
        cases rest2 with
        | nil => exact False.elim (valid_nil_cons_absurd hv2 hv1)
        | cons M2 tl2 =>
          have heq_tail : evalLayerForm (M1 :: tl1) (!b1) = evalLayerForm (M2 :: tl2) (!b1) := by
            funext x
            let x' : Word n := fun v => match L1 v with | some a => !a | none => x v
            have hML1 : evalMonomial L1 x' = true :=
              (evalMonomial_eq_true_iff _ _).mpr fun v a hLv => by simp [x', hLv]
            have hfx := congrFun heq x'
            rw [evalLayerForm_cons_nonempty L1 (List.cons_ne_nil _ _),
                evalLayerForm_cons_nonempty L1 (List.cons_ne_nil _ _), hML1] at hfx
            simp only [ite_true] at hfx
            have hlift : forall (M : Layer n) (tl : List (Layer n)),
                ValidLayerFormOn active (L1 :: M :: tl) ->
                evalLayerForm (M :: tl) (!b1) x' = evalLayerForm (M :: tl) (!b1) x := fun M tl hv =>
              evalLayerForm_congr (!b1) fun K hK v hvK => by
                match List.getElem_of_mem hK with
                | Exists.intro k (Exists.intro hk hKk) =>
                  subst hKk
                  have hL1v : L1 v = none := hv.disjoint (Fin.mk (k + 1) (by simp; omega)) (Fin.mk 0 (by simp))
                    (fun h => by have := congrArg Fin.val h; simp at this) v hvK
                  simp [x', hL1v]
            rw [<- hlift M1 tl1 hv1, <- hlift M2 tl2 hv2]; exact hfx
          have hrec := validLayerFormOn_unique (M1 :: tl1) (M2 :: tl2)
            (fun v => active v && (L1 v).isNone) (!b1) (!b1)
            (hv1.tail (List.cons_ne_nil _ _)) (hv2.tail (List.cons_ne_nil _ _)) heq_tail
          exact And.intro (congrArg (fun t => L1 :: t) hrec.1) rfl

/-- Uniqueness half of Theorem 2.1: two `LayerForm n` with the same Boolean function are identical. -/
theorem layerForm_unique {n : Nat} {lf1 lf2 : LayerForm n} (h : lf1.eval = lf2.eval) :
    lf1 = lf2 :=
  let hp := validLayerFormOn_unique lf1.layers lf2.layers (fun _ => true) lf1.b lf2.b
    lf1.valid lf2.valid h
  LayerForm.ext hp.1 hp.2

/-! ### Constructive Equivalence `Def 2.1 <=> Eq. (1)` -/

/-- Build a single layer from an index range `[lo, hi)` of `(sigma, a)`. -/
def layerOfRange {n : Nat} (sigma : Perm n) (a : Fin n -> Bool) (lo hi : Nat) : Layer n :=
  fun v =>
    let idx := sigma.invFun v
    if lo <= idx.val /\ idx.val < hi then some (a idx) else none

/-- Find the maximal contiguous run starting at `k` sharing output value `target`. -/
def runEnd {n : Nat} (b : Fin n -> Bool) (target : Bool) (k : Nat) : Nat :=
  if hk : k < n then
    if b (Fin.mk k hk) = target then runEnd b target (k + 1) else k
  else
    k
termination_by n - k

/-- Basic bounds and constancy properties of `runEnd`. -/
private theorem runEnd_bounds {n : Nat} (b : Fin n -> Bool) (target : Bool) (k : Nat) (hk : k <= n) :
    k <= runEnd b target k /\ runEnd b target k <= n /\
    (forall j : Fin n, k <= j.val -> j.val < runEnd b target k -> b j = target) /\
    (forall hlt : runEnd b target k < n, Ne (b (Fin.mk (runEnd b target k) hlt)) target) := by
  suffices h : forall d k, n - k = d -> k <= n ->
      k <= runEnd b target k /\ runEnd b target k <= n /\
      (forall j : Fin n, k <= j.val -> j.val < runEnd b target k -> b j = target) /\
      (forall hlt : runEnd b target k < n, Ne (b (Fin.mk (runEnd b target k) hlt)) target) from
    h (n - k) k rfl hk
  intro d
  induction d with
  | zero =>
    intro k hd hkn
    have hkeq : k = n := by omega
    subst hkeq
    unfold runEnd
    simp only [Nat.lt_irrefl, dite_false]
    exact And.intro (Nat.le_refl _) (And.intro (Nat.le_refl _)
      (And.intro (fun _ h1 h2 => by omega) (fun hlt => False.elim hlt)))
  | succ d ih =>
    intro k hd hkn
    have hklt : k < n := by omega
    unfold runEnd
    simp only [hklt, dite_true]
    by_cases hbk : b (Fin.mk k hklt) = target
    . simp only [hbk, ite_true]
      match ih (k + 1) (by omega) (by omega) with
      | And.intro h1 (And.intro h2 (And.intro h3 h4)) =>
        refine And.intro (by omega) (And.intro h2 (And.intro ?_ h4))
        intro j hj1 hj2
        by_cases hjk : j.val = k
        . have hjeq : j = Fin.mk k hklt := Fin.ext hjk
          rw [hjeq]; exact hbk
        . exact h3 j (by omega) hj2
    . simp only [hbk, ite_false]
      exact And.intro (Nat.le_refl _) (And.intro (by omega)
        (And.intro (fun _ h1 h2 => by omega) (fun _ => hbk)))

/-- Step lemma: starting a run at `k < n` with `target = b k` advances strictly past `k`. -/
private theorem runEnd_self_gt {n : Nat} (b : Fin n -> Bool) {k : Nat} (hk : k < n) :
    k < runEnd b (b (Fin.mk k hk)) k := by
  rw [runEnd]
  simp only [hk, dite_true, ite_true]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (runEnd_bounds b (b (Fin.mk k hk)) (k + 1) (by omega)).1

/-- Partition `[k, n)` into maximal contiguous layers of equal `b` values. -/
def buildLayersFrom {n : Nat} (sigma : Perm n) (a b : Fin n -> Bool) (k : Nat) : List (Layer n) :=
  if hk : k < n then
    let next := runEnd b (b (Fin.mk k hk)) k
    have _ : k < next := runEnd_self_gt b hk
    layerOfRange sigma a k next :: buildLayersFrom sigma a b next
  else
    []
termination_by n - k

/-- `layerOfRange` covers exactly indices `[lo, hi)`. -/
private theorem layerOfRange_isSome_iff {n : Nat} (sigma : Perm n) (a : Fin n -> Bool)
    (lo hi : Nat) (v : Fin n) :
    (layerOfRange sigma a lo hi v).isSome = true <->
      lo <= (sigma.invFun v).val /\ (sigma.invFun v).val < hi := by
  unfold layerOfRange
  by_cases h : lo <= (sigma.invFun v).val /\ (sigma.invFun v).val < hi <;> simp [h]

/-- `buildLayersFrom` produces a `ValidLayerFormOn` for `[k, n)` when `k < n`, `k != n - 1`, and `b_{n-1} = b_{n-2}`. -/
private theorem buildLayersFrom_valid {n : Nat} (hn2 : n >= 2) (sigma : Perm n)
    (a b : Fin n -> Bool) (hlast_eq : b (Fin.mk (n - 1) (by omega)) = b (Fin.mk (n - 2) (by omega))) :
    forall (d k : Nat), n - k = d -> k < n -> Ne k (n - 1) ->
      ValidLayerFormOn (fun v => decide (k <= (sigma.invFun v).val)) (buildLayersFrom sigma a b k) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro k hd hkn hk_not_last
    unfold buildLayersFrom
    simp only [hkn, dite_true]
    let target := b (Fin.mk k hkn)
    let next := runEnd b target k
    have hgt : k < next := runEnd_self_gt b hkn
    have hrb0 := runEnd_bounds b target k (by omega)
    have hnext_le : next <= n := hrb0.2.1
    have hL_pos : 1 <= layerSize (layerOfRange sigma a k next) :=
      (subsetCard_pos_iff _).mpr (Exists.intro (sigma.toFun (Fin.mk k hkn))
        (by simp [layerSupport, layerOfRange, sigma.left_inv, hgt]))
    by_cases hdone : next = n
    . have hnil : buildLayersFrom sigma a b next = [] := by unfold buildLayersFrom; simp [hdone]
      rw [hnil]
      have hge2 : 2 <= layerSize (layerOfRange sigma a k next) :=
        (subsetCard_ge_two_iff _).mpr (Exists.intro (sigma.toFun (Fin.mk k hkn))
          (Exists.intro (sigma.toFun (Fin.mk (k + 1) (by omega)))
            (And.intro (fun heq => by have := congrArg Fin.val (sigma.injective heq); simp at this)
              (And.intro (by simp [layerSupport, layerOfRange, sigma.left_inv, hdone, hkn])
                (by simp [layerSupport, layerOfRange, sigma.left_inv, hdone]; omega)))))
      refine
        { nonempty := List.cons_ne_nil _ _
          layer_pos := fun M hM => by
            have hML : M = layerOfRange sigma a k next := by simpa using hM
            rw [hML]; exact hL_pos
          last_ge_two := by simpa using hge2
          cover := fun v hv => Exists.intro (Fin.mk 0 (by simp)) (by
            change (layerOfRange sigma a k next v).isSome = true
            simp [layerOfRange, of_decide_eq_true hv, hdone, (sigma.invFun v).isLt])
          inactive_none := fun v hv i => by
            cases i with
            | mk iv hiv =>
              cases iv with
              | zero => simp [layerOfRange, of_decide_eq_false hv]
              | succ _ => simp at hiv
          disjoint := fun i j hne => False.elim (hne (Fin.ext (by
            have hi := i.isLt; have hj := j.isLt
            simp only [List.length_cons, List.length_nil] at hi hj; omega))) }
    . have hnext_lt : next < n := by omega
      have hnext_not_last : Ne next (n - 1) := fun hEq => by
        have hk_le_n2 : k <= n - 2 := by omega
        have hn2_lt_next : n - 2 < next := by omega
        have hb_prev := hrb0.2.2.1 (Fin.mk (n - 2) (by omega)) hk_le_n2 hn2_lt_next
        have hb_next := hrb0.2.2.2 hnext_lt
        have hidx : (Fin.mk next hnext_lt : Fin n) = Fin.mk (n - 1) (by omega) := Fin.ext hEq
        rw [hidx, hlast_eq] at hb_next
        exact hb_next hb_prev
      have htail := ih (n - next) (by omega) next rfl hnext_lt hnext_not_last
      refine
        { nonempty := List.cons_ne_nil _ _
          layer_pos := fun M hM => (List.mem_cons.mp hM).elim (fun h => by rw [h]; exact hL_pos) (htail.layer_pos M)
          last_ge_two := by rw [List.getLast_cons htail.nonempty]; exact htail.last_ge_two
          cover := fun v hv => by
            have hkv := of_decide_eq_true hv
            by_cases hlt : (sigma.invFun v).val < next
            . exact Exists.intro (Fin.mk 0 (by simp)) (by
                change (layerOfRange sigma a k next v).isSome = true
                simp [layerOfRange, hkv, hlt])
            . match htail.cover v (decide_eq_true (by omega)) with
              | Exists.intro i hi =>
                exact Exists.intro (Fin.mk (i.val + 1) (Nat.succ_lt_succ i.isLt)) hi
          inactive_none := fun v hv i => by
            have hkv := of_decide_eq_false hv
            cases i with
            | mk iv hiv =>
              cases iv with
              | zero => simp [layerOfRange, hkv]
              | succ j =>
                have hj : j < (buildLayersFrom sigma a b next).length := by simp at hiv; omega
                exact htail.inactive_none v (decide_eq_false (by omega)) (Fin.mk j hj)
          disjoint := fun i j hne v hvi => by
            cases i with
            | mk iv hiv =>
              cases iv with
              | zero =>
                cases j with
                | mk jv hjv =>
                  cases jv with
                  | zero => exact False.elim (hne (Fin.ext rfl))
                  | succ j' =>
                    have hj' : j' < (buildLayersFrom sigma a b next).length := by simp at hjv; omega
                    have hlt := ((layerOfRange_isSome_iff sigma a k next v).mp hvi).2
                    exact htail.inactive_none v (decide_eq_false (by omega)) (Fin.mk j' hj')
              | succ i' =>
                have hi' : i' < (buildLayersFrom sigma a b next).length := by simp at hiv; omega
                have hge : next <= (sigma.invFun v).val := by
                  by_cases hge' : next <= (sigma.invFun v).val
                  . exact hge'
                  . exfalso
                    have h := htail.inactive_none v (decide_eq_false hge') (Fin.mk i' hi')
                    change (((buildLayersFrom sigma a b next)[i']'hi') v).isSome = true at hvi
                    simp [h] at hvi
                cases j with
                | mk jv hjv =>
                  cases jv with
                  | zero =>
                    have hlt : Not ((sigma.invFun v).val < next) := by omega
                    change layerOfRange sigma a k next v = none
                    simp [layerOfRange, hlt]
                  | succ j' =>
                    have hj' : j' < (buildLayersFrom sigma a b next).length := by simp at hjv; omega
                    have hne' : Ne (Fin.mk i' hi') (Fin.mk j' hj') := fun heq => by
                      have hval : i' = j' := congrArg (fun x : Fin _ => x.val) heq
                      exact hne (Fin.ext (by simp [hval]))
                    exact htail.disjoint (Fin.mk i' hi') (Fin.mk j' hj') hne' v hvi }

/-- Evaluating `buildLayersFrom` at step `k` equals `evalNCFFrom` at step `k`. -/
private theorem eval_buildLayersFrom {n : Nat} (hn : n >= 1) (sigma : Perm n)
    (a b : Fin n -> Bool) (x : Word n) :
    forall (d k : Nat), n - k = d -> (hk : k < n) ->
      evalLayerForm (buildLayersFrom sigma a b k) (b (Fin.mk k hk)) x =
        evalNCFFrom hn sigma a b k x := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro k hd hk
    unfold buildLayersFrom
    simp only [hk, dite_true]
    let target := b (Fin.mk k hk)
    let next := runEnd b target k
    have hgt : k < next := runEnd_self_gt b hk
    have hrb0 := runEnd_bounds b target k (by omega)
    have hnext_le : next <= n := hrb0.2.1
    have hrun_step : forall (r m : Nat), next - m = r -> k <= m -> m <= next ->
        evalNCFFrom hn sigma a b m x =
          if exists j : Fin n, m <= j.val /\ j.val < next /\ x (sigma.toFun j) = a j then
            target
          else evalNCFFrom hn sigma a b next x := by
      intro r
      induction r with
      | zero =>
        intro m hr _ _
        have hmeq : m = next := by omega
        subst hmeq
        have hno : Not (exists j : Fin n, next <= j.val /\ j.val < next /\ x (sigma.toFun j) = a j) :=
          fun hex => by
            match hex with
            | Exists.intro _ (And.intro h1 (And.intro h2 _)) =>
              omega
        simp [hno]
      | succ r ihr =>
        intro m hr hkm hmn
        have hm_lt_next : m < next := by omega
        have hm_lt_n : m < n := by omega
        have hbm : b (Fin.mk m hm_lt_n) = target := hrb0.2.2.1 (Fin.mk m hm_lt_n) hkm hm_lt_next
        unfold evalNCFFrom
        simp only [hm_lt_n, dite_true]
        by_cases hxm : x (sigma.toFun (Fin.mk m hm_lt_n)) = a (Fin.mk m hm_lt_n)
        . have hex : exists j : Fin n, m <= j.val /\ j.val < next /\ x (sigma.toFun j) = a j :=
            Exists.intro (Fin.mk m hm_lt_n) (And.intro (Nat.le_refl _) (And.intro hm_lt_next hxm))
          simp [hxm, hex, hbm]
        . simp only [hxm, ite_false]
          rw [ihr (m + 1) (by omega) (by omega) (by omega)]
          have hiff : (exists j : Fin n, m + 1 <= j.val /\ j.val < next /\ x (sigma.toFun j) = a j) <->
              (exists j : Fin n, m <= j.val /\ j.val < next /\ x (sigma.toFun j) = a j) := by
            constructor
            . intro hex
              match hex with
              | Exists.intro j (And.intro h1 (And.intro h2 h3)) =>
                exact Exists.intro j (And.intro (by omega) (And.intro h2 h3))
            . intro hex
              match hex with
              | Exists.intro j (And.intro h1 (And.intro h2 h3)) =>
                by_cases hjm : j.val = m
                . exfalso
                  have hjeq : j = Fin.mk m hm_lt_n := Fin.ext hjm
                  rw [hjeq] at h3; exact hxm h3
                . exact Exists.intro j (And.intro (by omega) (And.intro h2 h3))
          exact ite_eq_of_iff hiff rfl (by rw [evalNCFFrom])
    have hmon_iff : evalMonomial (layerOfRange sigma a k next) x = false <->
        exists j : Fin n, k <= j.val /\ j.val < next /\ x (sigma.toFun j) = a j := by
      rw [evalMonomial_eq_false_iff]
      constructor
      . intro hex
        match hex with
        | Exists.intro v (Exists.intro av (And.intro hLv hxv)) =>
          unfold layerOfRange at hLv
          by_cases h : k <= (sigma.invFun v).val /\ (sigma.invFun v).val < next
          . simp [h] at hLv
            exact Exists.intro (sigma.invFun v) (And.intro h.1 (And.intro h.2
              (by rw [sigma.right_inv, hLv]; exact hxv)))
          . simp [h] at hLv
      . intro hex
        match hex with
        | Exists.intro j (And.intro h1 (And.intro h2 hxj)) =>
          exact Exists.intro (sigma.toFun j) (Exists.intro (a j)
            (And.intro (by simp [layerOfRange, sigma.left_inv, h1, h2]) hxj))
    rw [hrun_step (next - k) k rfl (Nat.le_refl k) (by omega)]
    by_cases hdone : next = n
    . have hnil : buildLayersFrom sigma a b next = [] := by unfold buildLayersFrom; simp [hdone]
      rw [hnil, evalLayerForm_singleton]
      have hk_le_n1 : k <= n - 1 := by omega
      have hn1_lt_next : n - 1 < next := by omega
      have hlast_b := hrb0.2.2.1 (Fin.mk (n - 1) (Nat.sub_lt hn Nat.one_pos)) hk_le_n1 hn1_lt_next
      have hncf_end : evalNCFFrom hn sigma a b next x = !target := by
        unfold evalNCFFrom; simp [hdone, hlast_b]
      rw [hncf_end]
      cases hm : evalMonomial (layerOfRange sigma a k next) x
      . have hex := hmon_iff.mp hm; simp [hex, target]
      . have hno : Not (exists j : Fin n, k <= j.val /\ j.val < next /\ x (sigma.toFun j) = a j) :=
          fun hex => by have := hmon_iff.mpr hex; rw [hm] at this; cases this
        simp [hno, target]
    . have hnext_lt : next < n := by omega
      have htail_ne : Ne (buildLayersFrom sigma a b next) [] := by
        unfold buildLayersFrom; simp [hnext_lt]
      rw [evalLayerForm_cons_nonempty _ htail_ne]
      have hb_next_eq : (!target) = b (Fin.mk next hnext_lt) := by
        have hne := hrb0.2.2.2 hnext_lt
        cases h1 : b (Fin.mk k hk) <;> cases h2 : b (Fin.mk next hnext_lt)
        . exfalso; simp only [next, target, h1] at h2 hne; exact hne h2
        . simp [target, h1]
        . simp [target, h1]
        . exfalso; simp only [next, target, h1] at h2 hne; exact hne h2
      have hrec := ih (n - next) (by omega) next rfl hnext_lt
      cases hm : evalMonomial (layerOfRange sigma a k next) x
      . have hex := hmon_iff.mp hm; simp [hex, target]
      . have hno : Not (exists j : Fin n, k <= j.val /\ j.val < next /\ x (sigma.toFun j) = a j) :=
          fun hex => by have := hmon_iff.mpr hex; rw [hm] at this; cases this
        simp only [ite_true, hno, ite_false]
        change evalLayerForm (buildLayersFrom sigma a b next) (!target) x =
          evalNCFFrom hn sigma a b next x
        rw [hb_next_eq]; exact hrec

/-- Constructive `Def 2.1 => Eq. (1)`: every NCF on `n >= 2` variables has a `LayerForm n`. -/
theorem ncf_to_layerForm {n : Nat} (hn2 : n >= 2) {f : BoolFun n} (hf : IsNCF f) :
    exists lf : LayerForm n, lf.eval = f := by
  match isNCF_normalized_order hn2 hf with
  | Exists.intro sigma (Exists.intro a (Exists.intro b (And.intro hord hlast_eq))) =>
    have hv := buildLayersFrom_valid hn2 sigma a b hlast_eq n 0 (by omega) (by omega) (by omega)
    have hact : (fun v : Fin n => decide (0 <= (sigma.invFun v).val)) = (fun _ => true) :=
      funext fun _ => by simp
    rw [hact] at hv
    refine Exists.intro (LayerForm.mk (buildLayersFrom sigma a b 0) (b (Fin.mk 0 (by omega))) hv) ?_
    funext x
    unfold LayerForm.eval
    rw [eval_buildLayersFrom (by omega) sigma a b x n 0 (by omega) (by omega)]
    exact (hord x).symm

/-- Flatten layers into `(var, input, output)` entries layer-by-layer with alternating output bit. -/
private def flattenLayerEntries {n : Nat} : List (Layer n) -> Bool -> List (Prod (Fin n) (Prod Bool Bool))
  | [], _ => []
  | L :: rest, curB =>
    let here := (List.finRange n).filterMap (fun v =>
      match L v with | some a => some (v, (a, curB)) | none => none)
    here ++ flattenLayerEntries rest (!curB)

/-- Helper: first projection of a single layer's entries is `(finRange n).filter (layerSupport L)`. -/
private theorem layerHere_map_fst {n : Nat} (L : Layer n) (curB : Bool) :
    ((List.finRange n).filterMap (fun v =>
      match L v with | some a => some (v, (a, curB)) | none => none)).map Prod.fst =
    (List.finRange n).filter (layerSupport L) := by
  have haux : forall (xs : List (Fin n)),
      (xs.filterMap (fun v => match L v with | some a => some (v, (a, curB)) | none => none)).map
        Prod.fst = xs.filter (layerSupport L) := fun xs => by
    induction xs with
    | nil => rfl
    | cons u tl ih => cases hLu : L u <;> simp [List.filterMap, List.filter, layerSupport, hLu, ih]
  exact haux (List.finRange n)

/-- Constructive `Eq. (1) => Def 2.1`: every `LayerForm n` evaluates to a nested canalizing function. -/
theorem layerForm_to_ncf {n : Nat} (lf : LayerForm n) : IsNCF lf.eval := by
  have hn2 : n >= 2 := by have := lf.numLayers_bounds; omega
  have hvars_props : forall (ls : List (Layer n)) (active : Fin n -> Bool) (curB : Bool),
      ValidLayerFormOn active ls ->
      ((flattenLayerEntries ls curB).map Prod.fst).Nodup /\
      (forall v : Fin n, Membership.mem ((flattenLayerEntries ls curB).map Prod.fst) v <->
        active v = true) := by
    intro ls
    induction ls with
    | nil => intro _ _ hv; exact False.elim (hv.nonempty rfl)
    | cons L rest ih =>
      intro active curB hv
      let here := (List.finRange n).filterMap (fun v =>
        match L v with | some a => some (v, (a, curB)) | none => none)
      have hhf : here.map Prod.fst = (List.finRange n).filter (layerSupport L) :=
        layerHere_map_fst L curB
      have hhnd : (here.map Prod.fst).Nodup := by
        rw [hhf]; exact nodup_filter _ (List.nodup_finRange n)
      have hhmem : forall v, Membership.mem (here.map Prod.fst) v <-> (L v).isSome = true := fun v => by
        rw [hhf]; simp [List.mem_filter, List.mem_finRange, layerSupport]
      cases rest with
      | nil =>
        have hgo : flattenLayerEntries [L] curB = here := by simp [flattenLayerEntries, here]
        rw [hgo]
        refine And.intro hhnd fun v => ?_
        rw [hhmem]
        constructor
        . intro hL
          cases ha : active v
          . have hnone : L v = none := hv.inactive_none v ha (Fin.mk 0 (by simp))
            simp [hnone] at hL
          . rfl
        . intro ha
          match hv.cover v ha with
          | Exists.intro i hi =>
            cases i with
          | mk iv hiv =>
            cases iv with
            | zero => exact hi
            | succ _ => simp at hiv
      | cons L' tl =>
        have hgo : flattenLayerEntries (L :: L' :: tl) curB =
            here ++ flattenLayerEntries (L' :: tl) (!curB) := rfl
        rw [hgo, List.map_append]
        have htail := ih (fun v => active v && (L v).isNone) (!curB) (hv.tail (List.cons_ne_nil _ _))
        refine And.intro (List.nodup_append.mpr (And.intro hhnd (And.intro htail.1 ?_))) fun v => ?_
        . intro x hx y hy heq
          subst heq
          have h1 := (hhmem x).mp hx
          have h2 := (htail.2 x).mp hy
          cases hLx : L x <;> simp [hLx] at h1 h2
        . rw [List.mem_append, hhmem, htail.2]
          constructor
          . intro hor
            cases hor with
            | inl h1 =>
              cases ha : active v
              . have hnone : L v = none := hv.inactive_none v ha (Fin.mk 0 (by simp))
                simp [hnone] at h1
              . rfl
            | inr h2 => cases ha : active v <;> simp [ha] at h2; rfl
          . intro ha
            cases hLv : L v
            . exact Or.inr (by simp [ha])
            . exact Or.inl rfl
  let entries := flattenLayerEntries lf.layers lf.b
  have hvp := hvars_props lf.layers (fun _ => true) lf.b lf.valid
  have hlen_vars : (entries.map Prod.fst).length = n := by
    have hiff : forall v : Fin n,
        Membership.mem (entries.map Prod.fst) v <-> Membership.mem (List.finRange n) v :=
      fun v => Iff.intro (fun _ => List.mem_finRange v) (fun _ => (hvp.2 v).mpr rfl)
    simpa [List.length_finRange] using nodup_length_eq_of_mem_iff hvp.1 (List.nodup_finRange n) hiff
  have hlen_entries : entries.length = n := by simpa [List.length_map] using hlen_vars
  let sigma : Perm n := permOfNodupList (entries.map Prod.fst) hvp.1 hlen_vars
  let a : Fin n -> Bool := fun i => (entries[i.val]'(by omega)).2.1
  let b : Fin n -> Bool := fun i => (entries[i.val]'(by omega)).2.2
  have hsigma_eq : forall i : Fin n, sigma.toFun i = (entries[i.val]'(by omega)).1 := fun i => by
    change (entries.map Prod.fst)[i.val]'(by omega) = (entries[i.val]'(by omega)).1
    simp
  have hmatch : forall (ls : List (Layer n)) (curB : Bool) (k : Nat) (x : Word n),
      Ne ls [] ->
      (forall M, Membership.mem ls M -> 1 <= layerSize M) ->
      (htot : k + (flattenLayerEntries ls curB).length = n) ->
      (forall (j : Nat) (hj : j < (flattenLayerEntries ls curB).length),
        entries[k + j]'(by rw [hlen_entries]; omega) = (flattenLayerEntries ls curB)[j]'hj) ->
      evalNCFFrom (by omega) sigma a b k x = evalLayerForm ls curB x := by
    intro ls
    induction ls with
    | nil => intro _ _ _ hne; exact False.elim (hne rfl)
    | cons L rest ih =>
      intro curB k x _ hpos htot hslice
      let here := (List.finRange n).filterMap (fun v =>
        match L v with | some av => some (v, (av, curB)) | none => none)
      have hhere_mem : forall e, Membership.mem here e <->
          exists v av, L v = some av /\ e = (v, (av, curB)) := fun e => by
        simp only [here, List.mem_filterMap, List.mem_finRange, true_and]
        constructor
        . intro hex
          match hex with
          | Exists.intro v hv =>
            cases hLv : L v with
          | none => simp [hLv] at hv
          | some av =>
            simp only [hLv, Option.some.injEq] at hv
            exact Exists.intro v (Exists.intro av (And.intro hLv hv.symm))
        . intro hex
          match hex with
          | Exists.intro v (Exists.intro av (And.intro hLv heq)) =>
            subst heq
            exact Exists.intro v (by simp [hLv])
      have hstep : forall (r j : Nat), here.length - j = r -> j <= here.length ->
          evalNCFFrom (by omega) sigma a b (k + j) x =
            if exists idx : Fin here.length, j <= idx.val /\
                x (here[idx.val]).1 = (here[idx.val]).2.1 then
              curB
            else evalNCFFrom (by omega) sigma a b (k + here.length) x := by
        intro r
        induction r with
        | zero =>
          intro j hr _
          have hjeq : j = here.length := by omega
          subst hjeq
          have hno : Not (exists idx : Fin here.length, here.length <= idx.val /\
              x (here[idx.val]).1 = (here[idx.val]).2.1) := fun hex => by
            match hex with
            | Exists.intro idx (And.intro h1 _) =>
              omega
          simp [hno]
        | succ r ihr =>
          intro j hr hjle
          have hjlt : j < here.length := by omega
          have hjlt_all : j < (flattenLayerEntries (L :: rest) curB).length := by
            have hcat : flattenLayerEntries (L :: rest) curB =
                here ++ flattenLayerEntries rest (!curB) := rfl
            rw [hcat, List.length_append]; omega
          have hkj_lt : k + j < n := by omega
          have hent : entries[k + j]'(by rw [hlen_entries]; exact hkj_lt) = here[j]'hjlt := by
            have h1 := hslice j hjlt_all
            have hcat : flattenLayerEntries (L :: rest) curB =
                here ++ flattenLayerEntries rest (!curB) := rfl
            rw [h1]; simp only [hcat, List.getElem_append_left hjlt]
          match (hhere_mem _).mp (List.getElem_mem hjlt) with
          | Exists.intro vj (Exists.intro avj (And.intro _ heqj)) =>
            have hsig_j : sigma.toFun (Fin.mk (k + j) hkj_lt) = (here[j]'hjlt).1 := by
              rw [hsigma_eq, hent]
            have ha_j : a (Fin.mk (k + j) hkj_lt) = (here[j]'hjlt).2.1 := by simp [a, hent]
            have hb_j : b (Fin.mk (k + j) hkj_lt) = curB := by simp [b, hent, heqj]
            unfold evalNCFFrom
            simp only [hkj_lt, dite_true, hsig_j, ha_j, hb_j]
            by_cases hcond : x (here[j]'hjlt).1 = (here[j]'hjlt).2.1
            . have hex : exists idx : Fin here.length, j <= idx.val /\
                  x (here[idx.val]).1 = (here[idx.val]).2.1 :=
                Exists.intro (Fin.mk j hjlt) (And.intro (Nat.le_refl _) hcond)
              simp [hcond, hex]
            . simp only [hcond, ite_false]
              have hnext_eq : k + j + 1 = k + (j + 1) := by omega
              rw [hnext_eq, ihr (j + 1) (by omega) (by omega)]
              have hiff : (exists idx : Fin here.length, j + 1 <= idx.val /\
                    x (here[idx.val]).1 = (here[idx.val]).2.1) <->
                  (exists idx : Fin here.length, j <= idx.val /\
                    x (here[idx.val]).1 = (here[idx.val]).2.1) := by
                constructor
                . intro hex
                  match hex with
                  | Exists.intro idx (And.intro h1 h2) =>
                    exact Exists.intro idx (And.intro (by omega) h2)
                . intro hex
                  match hex with
                  | Exists.intro idx (And.intro h1 h2) =>
                    by_cases hje : idx.val = j
                    . exfalso
                      have hidxeq : idx = Fin.mk j hjlt := Fin.ext hje
                      rw [hidxeq] at h2; exact hcond h2
                    . exact Exists.intro idx (And.intro (by omega) h2)
              exact ite_eq_of_iff hiff rfl (by rw [evalNCFFrom])
      have hmon_iff : evalMonomial L x = false <->
          exists idx : Fin here.length, x (here[idx.val]).1 = (here[idx.val]).2.1 := by
        rw [evalMonomial_eq_false_iff]
        constructor
        . intro hex
          match hex with
          | Exists.intro v (Exists.intro av (And.intro hLv hxv)) =>
            have hmem := (hhere_mem _).mpr (Exists.intro v (Exists.intro av (And.intro hLv rfl)))
            match List.getElem_of_mem hmem with
            | Exists.intro idx (Exists.intro hidx heq) =>
              exact Exists.intro (Fin.mk idx hidx) (by simpa [heq] using hxv)
        . intro hex
          match hex with
          | Exists.intro idx hxidx =>
            match (hhere_mem _).mp (List.getElem_mem idx.isLt) with
            | Exists.intro v (Exists.intro av (And.intro hLv heq)) =>
              exact Exists.intro v (Exists.intro av (And.intro hLv (by simpa [heq] using hxidx)))
      have hs0 := hstep here.length 0 (by omega) (Nat.zero_le _)
      simp only [Nat.add_zero, Nat.zero_le, true_and] at hs0
      rw [hs0]
      cases rest with
      | nil =>
        have hcat : flattenLayerEntries [L] curB = here := by simp [flattenLayerEntries, here]
        have hlen_eq : k + here.length = n := by simpa [hcat] using htot
        have hhere_pos : 0 < here.length := by
          have hlen_f : here.length = layerSize L := by
            have := congrArg List.length (layerHere_map_fst L curB)
            simpa [here, layerSize, subsetCard] using this
          have := hpos L (List.mem_cons_self ..)
          omega
        rw [evalLayerForm_singleton]
        have hlast_b : b (Fin.mk (n - 1) (by omega)) = curB := by
          have hj : here.length - 1 < (flattenLayerEntries [L] curB).length := by
            rw [hcat]; omega
          have h1 := hslice (here.length - 1) hj
          have hidx_eq : k + (here.length - 1) = n - 1 := by omega
          have hmem : Membership.mem here ((flattenLayerEntries [L] curB)[here.length - 1]'hj) := by
            have hm := List.getElem_mem hj
            have hconv : forall e, Membership.mem (flattenLayerEntries [L] curB) e -> Membership.mem here e := by
              intro e he; rw [<- hcat]; exact he
            exact hconv _ hm
          match (hhere_mem _).mp hmem with
          | Exists.intro v (Exists.intro av (And.intro _ heq)) =>
            have hent : entries[n - 1]'(by omega) = (flattenLayerEntries [L] curB)[here.length - 1]'hj := by
              simpa [hidx_eq] using h1
            simp [b, hent, heq]
        have hend : evalNCFFrom (by omega) sigma a b (k + here.length) x = !curB := by
          unfold evalNCFFrom; simp [hlen_eq, hlast_b]
        rw [hend]
        cases hm : evalMonomial L x
        . have hex := hmon_iff.mp hm; simp [hex]
        . have hno : Not (exists idx : Fin here.length, x (here[idx.val]).1 = (here[idx.val]).2.1) :=
            fun hex => by have := hmon_iff.mpr hex; rw [hm] at this; cases this
          simp [hno]
      | cons L' tl =>
        rw [evalLayerForm_cons_nonempty L (List.cons_ne_nil _ _)]
        have hcat : flattenLayerEntries (L :: L' :: tl) curB =
            here ++ flattenLayerEntries (L' :: tl) (!curB) := rfl
        have hrec := ih (!curB) (k + here.length) x (List.cons_ne_nil _ _)
          (fun M hM => hpos M (List.mem_cons_of_mem L hM))
          (by rw [hcat, List.length_append] at htot; omega)
          (fun j hj => by
            have hj' : here.length + j < (flattenLayerEntries (L :: L' :: tl) curB).length := by
              rw [hcat, List.length_append]; omega
            have hs := hslice (here.length + j) hj'
            have hidx : k + here.length + j = k + (here.length + j) := by omega
            have happ : (here ++ flattenLayerEntries (L' :: tl) (!curB))[here.length + j]'(by
                rw [List.length_append]; omega) = (flattenLayerEntries (L' :: tl) (!curB))[j]'hj := by
              simp
            simpa [hidx, hcat, happ] using hs)
        rw [hrec]
        cases hm : evalMonomial L x
        . have hex := hmon_iff.mp hm; simp [hex]
        . have hno : Not (exists idx : Fin here.length, x (here[idx.val]).1 = (here[idx.val]).2.1) :=
            fun hex => by have := hmon_iff.mpr hex; rw [hm] at this; cases this
          simp [hno]
  refine Exists.intro (by omega) (Exists.intro sigma (Exists.intro a (Exists.intro b ?_)))
  intro x
  symm
  apply hmatch lf.layers lf.b 0 x lf.valid.nonempty lf.valid.layer_pos
  . intro j hj; simp [entries]
  . change 0 + entries.length = n; omega

/-- Theorem 2.1 (Li-Ingram-Zhang 2021, proved inline zero-BB): for `n >= 2`, `f` is nested
canalizing iff it admits a unique Equation (1) layer form. -/
theorem thm2_1_layer_char {n : Nat} (hn2 : n >= 2) (f : BoolFun n) :
    (IsNCF f <-> exists lf : LayerForm n, lf.eval = f) /\
    (forall lf1 lf2 : LayerForm n, lf1.eval = lf2.eval -> lf1 = lf2) :=
  And.intro
    (Iff.intro (ncf_to_layerForm hn2) (fun h => by
      match h with
      | Exists.intro lf hlf =>
        rw [<- hlf]; exact layerForm_to_ncf lf))
    (fun _ _ h => layerForm_unique h)

end PNP.LiIZ21NestedCanalizingCore
