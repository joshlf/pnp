/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LiIZ21CertComplexityTheorem

/-!
# Variable Symmetry Structure and Combinatorics Core for Nested Canalizing Functions

This module formalizes the symmetry definitions, layer symmetry structure (Propositions 4.5 and
4.7-4.10, Remark 4.6), and standalone cardinality/multinomial combinatorics for:
- Yuan Li, Frank Ingram, and Huaming Zhang,
  *"Certificate complexity and symmetry of nested canalizing functions"*,
  *Discrete Mathematics & Theoretical Computer Science (DMTCS)*, Vol. 23:3, Article 12 (2021),
  `doi:10.46298/dmtcs.6191` (`arXiv:2001.09094v6`).

## Contents

1. **Variable Symmetry, Partial/Total Symmetry, and Strong Asymmetry (Section 1, Defs. 4.1, 4.3, 4.4):**
   - `VarEquiv`, equivalence relation laws, computable `varEquivBool`, canonical class count
     `symClassCount`, `IsSSymmetric`, `IsPartiallySymmetric`, `IsTotallySymmetric`,
     `IsStronglyAsymmetric`,
   - Machine-checked Example 4.2 (`3`-symmetric 7-variable function) and the 6-variable non-NCF
     witness.
2. **Symmetry Structure of Nested Canalizing Functions (Section 2, Props. 4.5, 4.7-4.10; Remark 4.6):**
   - Master layer-form permutation transport (`permuteFun_layerForm_eq_iff`),
   - Propositions 4.5, 4.7, 4.8, 4.9, 4.10 and Remark 4.6 (`layerSymClasses`).
3. **Standalone Exact Cardinality and Multinomial/Coloring Combinatorics (Section 3):**
   - Standalone Lean 4 stdlib bijections `Bij`, `HasCard`, Pigeonhole cardinality uniqueness
     `hasCard_unique`, subset counting (`choose`), ordered partition counting (`multinomial`), and
     layer coloring counting (`layerColorCount`, `prodLayerColorCount`, `ValidSymDecomp`).
-/

set_option autoImplicit false

namespace PNP.LiIZ21SymmetryAndCombinatoricsCore

open PNP.LiIZ21NestedCanalizingCore
open PNP.LiIZ21CertComplexityTheorem

/-! ## Section 1: Variable Symmetry, Partial/Total Symmetry, and Strong Asymmetry -/

/-- Variable equivalence `i ~_f j`: swapping coordinates `i` and `j` leaves `f` invariant (Def. 4.1). -/
def VarEquiv {n : Nat} (f : BoolFun n) (i j : Fin n) : Prop := permuteFun f (Perm.swap i j) = f

/-- Variable equivalence is reflexive. -/
theorem varEquiv_refl {n : Nat} (f : BoolFun n) (i : Fin n) : VarEquiv f i i := by
  unfold VarEquiv; rw [Perm.swap_self, permuteFun_id]

/-- Variable equivalence is symmetric. -/
theorem varEquiv_symm {n : Nat} {f : BoolFun n} {i j : Fin n} (h : VarEquiv f i j) : VarEquiv f j i := by
  unfold VarEquiv at h |-; rw [Perm.swap_comm]; exact h

/-- Variable equivalence is transitive (via `(i j) o (j k) o (i j) = (i k)`). -/
theorem varEquiv_trans {n : Nat} {f : BoolFun n} {i j k : Fin n}
    (hij : VarEquiv f i j) (hjk : VarEquiv f j k) : VarEquiv f i k := by
  by_cases h1 : i = j
  . subst h1; exact hjk
  . by_cases h2 : j = k
    . subst h2; exact hij
    . by_cases h3 : i = k
      . subst h3; exact varEquiv_refl f i
      . unfold VarEquiv at hij hjk |-
        rw [<- Perm.swap_conjugate h1 h2 h3]
        change permuteFun (permuteFun (permuteFun f (Perm.swap i j)) (Perm.swap j k)) (Perm.swap i j) = f
        rw [hij, hjk, hij]

/-- Computable Boolean decision procedure for `VarEquiv f i j`. -/
def varEquivBool {n : Nat} (f : BoolFun n) (i j : Fin n) : Bool :=
  (allWords n).all (fun x => f (permuteWord x (Perm.swap i j)) == f x)

/-- Soundness and completeness of `varEquivBool` with respect to `VarEquiv`. -/
theorem varEquivBool_eq_true_iff {n : Nat} (f : BoolFun n) (i j : Fin n) :
    varEquivBool f i j = true <-> VarEquiv f i j := by
  unfold varEquivBool VarEquiv permuteFun; rw [List.all_eq_true]
  exact Iff.intro (fun h => funext fun x => by simpa using h x (mem_allWords x))
    (fun h x _ => by simp [congrFun h x])

/-- Predicate selecting the minimum-index representative of each `VarEquiv f` equivalence class. -/
def isSymClassMin {n : Nat} (f : BoolFun n) (i : Fin n) : Bool :=
  (List.finRange n).all (fun j => !(decide (j.val < i.val)) || !(varEquivBool f i j))

/-- Characterization of minimum-index symmetry-class representatives. -/
theorem isSymClassMin_eq_true_iff {n : Nat} (f : BoolFun n) (i : Fin n) :
    isSymClassMin f i = true <-> forall j : Fin n, j.val < i.val -> Not (VarEquiv f i j) := by
  unfold isSymClassMin; rw [List.all_eq_true]
  refine Iff.intro (fun h j hlt heq => by
      have hj := h j (List.mem_finRange j)
      have hbv := (varEquivBool_eq_true_iff f i j).mpr heq; simp [hlt, hbv] at hj)
    (fun h j _ => by
      by_cases hlt : j.val < i.val
      . have hne : varEquivBool f i j = false := by
          cases hb : varEquivBool f i j
          . rfl
          . exact False.elim (h j hlt ((varEquivBool_eq_true_iff f i j).mp hb))
        simp [hlt, hne]
      . simp [hlt])

/-- Number `s = |[n] / ~_f|` of symmetry classes of `f`, counted via canonical minimum representatives. -/
def symClassCount {n : Nat} (f : BoolFun n) : Nat := subsetCard (isSymClassMin f)

/-- Every variable belongs to the symmetry class of some minimum-index representative. -/
theorem exists_symClassMin {n : Nat} (f : BoolFun n) (i : Fin n) :
    exists m : Fin n, VarEquiv f i m /\ isSymClassMin f m = true := by
  suffices h : forall (k : Nat) (hk : k < n),
      exists m : Fin n, VarEquiv f (Fin.mk k hk) m /\ isSymClassMin f m = true from h i.val i.isLt
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    let cur : Fin n := Fin.mk k hk
    by_cases hmin : isSymClassMin f cur = true
    . exact Exists.intro cur (And.intro (varEquiv_refl f cur) hmin)
    . have hex : exists j : Fin n, j.val < cur.val /\ VarEquiv f cur j := by
        by_cases h1 : exists j : Fin n, j.val < cur.val /\ VarEquiv f cur j
        . exact h1
        . exact False.elim (hmin ((isSymClassMin_eq_true_iff f cur).mpr
            fun j hlt heq => h1 (Exists.intro j (And.intro hlt heq))))
      match hex with
      | Exists.intro j (And.intro hlt heq) =>
        match ih j.val hlt j.isLt with
        | Exists.intro m (And.intro hjm hm) => exact Exists.intro m (And.intro (varEquiv_trans heq hjm) hm)

/-- `symClassCount f` never exceeds `n`. -/
theorem symClassCount_le_n {n : Nat} (f : BoolFun n) : symClassCount f <= n := subsetCard_le_n _

/-- For `n >= 1`, `symClassCount f >= 1` (coordinate `0` is always a class minimum). -/
theorem symClassCount_pos {n : Nat} (hn : n >= 1) (f : BoolFun n) : 1 <= symClassCount f :=
  (subsetCard_pos_iff _).mpr (Exists.intro (Fin.mk 0 (by omega))
    ((isSymClassMin_eq_true_iff f (Fin.mk 0 (by omega))).mpr fun _ hlt => by simp at hlt))

/-- `symClassCount f = n` iff no two distinct variables are equivalent under `VarEquiv f`. -/
theorem symClassCount_eq_n_iff {n : Nat} (f : BoolFun n) :
    symClassCount f = n <-> forall i j : Fin n, VarEquiv f i j -> i = j := by
  refine Iff.intro (fun hcard i j heq => ?_) (fun htriv => ?_)
  . have hsub := subsetCard_sub_add (isSymClassMin f) (fun _ => true) (fun _ _ => rfl)
    rw [subsetCard_all n] at hsub
    have hz : subsetCard (fun u => true && !(isSymClassMin f u)) = 0 := by unfold symClassCount at hcard; omega
    have hall : forall u : Fin n, isSymClassMin f u = true := fun u => by
      have hu := (subsetCard_eq_zero_iff _).mp hz u; cases h1 : isSymClassMin f u <;> simp [h1] at hu |-
    by_cases hij : i = j
    . exact hij
    . exfalso; have hne : Ne i.val j.val := fun hv => hij (Fin.ext hv)
      cases (by omega : i.val < j.val \/ j.val < i.val) with
      | inl h1 => exact (isSymClassMin_eq_true_iff f j).mp (hall j) i h1 (varEquiv_symm heq)
      | inr h2 => exact (isSymClassMin_eq_true_iff f i).mp (hall i) j h2 heq
  . have hall : isSymClassMin f = (fun _ => true) := funext fun i =>
      (isSymClassMin_eq_true_iff f i).mpr fun j hlt heq => by
        have hij := htriv i j heq; subst hij; exact Nat.lt_irrefl _ hlt
    unfold symClassCount; rw [hall]; exact subsetCard_all n

/-- For `n >= 1`, `symClassCount f = 1` iff all pairs of variables are equivalent under `VarEquiv f`. -/
theorem symClassCount_eq_one_iff {n : Nat} (hn : n >= 1) (f : BoolFun n) :
    symClassCount f = 1 <-> forall i j : Fin n, VarEquiv f i j := by
  let z0 : Fin n := Fin.mk 0 (by omega)
  have hz0 : isSymClassMin f z0 = true := (isSymClassMin_eq_true_iff f z0).mpr fun _ hlt => by simp [z0] at hlt
  refine Iff.intro (fun h1 => ?_) (fun hall => ?_)
  . have hall0 : forall i : Fin n, VarEquiv f i z0 := fun i =>
      match exists_symClassMin f i with
      | Exists.intro m (And.intro him hm) => by
        by_cases hmz : m = z0
        . subst hmz; exact him
        . exfalso; have hge2 : 2 <= symClassCount f := (subsetCard_ge_two_iff _).mpr
            (Exists.intro m (Exists.intro z0 (And.intro hmz (And.intro hm hz0)))); omega
    exact fun i j => varEquiv_trans (hall0 i) (varEquiv_symm (hall0 j))
  . have hsing : isSymClassMin f = (fun i => decide (i = z0)) := funext fun i => by
      by_cases hiz : i = z0
      . subst hiz; simp [hz0]
      . have hgt : z0.val < i.val := by have : Ne i.val 0 := fun hv => hiz (Fin.ext hv); simp [z0]; omega
        cases hm : isSymClassMin f i
        . simp [hiz]
        . exact False.elim ((isSymClassMin_eq_true_iff f i).mp hm z0 hgt (hall i z0))
    unfold symClassCount; rw [hsing]; exact subsetCard_singleton z0

/-- `f` is `s`-symmetric if it has exactly `s` symmetry classes (Definition 4.1). -/
def IsSSymmetric {n : Nat} (f : BoolFun n) (s : Nat) : Prop := symClassCount f = s

/-- `f` is partially symmetric if some symmetry class has size `>= 2` (Definition 4.3). -/
def IsPartiallySymmetric {n : Nat} (f : BoolFun n) : Prop := exists i j : Fin n, Ne i j /\ VarEquiv f i j

/-- `f` is totally symmetric (symmetric) if `s = 1` (Definition 4.3). -/
def IsTotallySymmetric {n : Nat} (f : BoolFun n) : Prop := symClassCount f = 1

/-- `f` is strongly asymmetric if the only permutation fixing `f` is the identity (Definition 4.4). -/
def IsStronglyAsymmetric {n : Nat} (f : BoolFun n) : Prop :=
  forall sigma : Perm n, permuteFun f sigma = f -> sigma = Perm.id n

/-- A function is not partially symmetric iff it is `n`-symmetric (remark after Definition 4.3). -/
theorem not_isPartiallySymmetric_iff {n : Nat} (f : BoolFun n) :
    Not (IsPartiallySymmetric f) <-> IsSSymmetric f n := by
  unfold IsPartiallySymmetric IsSSymmetric; rw [symClassCount_eq_n_iff]
  exact Iff.intro
    (fun h i j heq => by
      by_cases hij : i = j
      . exact hij
      . exact False.elim (h (Exists.intro i (Exists.intro j (And.intro hij heq)))))
    (fun h hex => match hex with | Exists.intro i (Exists.intro j (And.intro hne heq)) => hne (h i j heq))

/-- For `n >= 1`, `f` is partially symmetric iff `symClassCount f <= n - 1` (Definition 4.3). -/
theorem isPartiallySymmetric_iff_le {n : Nat} (hn : n >= 1) (f : BoolFun n) :
    IsPartiallySymmetric f <-> symClassCount f <= n - 1 := by
  have hle := symClassCount_le_n f
  refine Iff.intro (fun h => ?_) (fun h => ?_)
  . have hne : Ne (symClassCount f) n := fun heq => (not_isPartiallySymmetric_iff f).mpr heq h; omega
  . by_cases hp : IsPartiallySymmetric f
    . exact hp
    . have heq := (not_isPartiallySymmetric_iff f).mp hp; unfold IsSSymmetric at heq; omega

/-- Every strongly asymmetric Boolean function is `n`-symmetric (remark after Definition 4.4). -/
theorem stronglyAsymmetric_implies_nSymmetric {n : Nat} {f : BoolFun n}
    (h : IsStronglyAsymmetric f) : IsSSymmetric f n :=
  (symClassCount_eq_n_iff f).mpr fun i j heq => by
    have happ := congrArg (fun p : Perm n => p.toFun i) (h (Perm.swap i j) heq)
    simpa [Perm.swap_apply_left, Perm.id] using happ.symm

/-- Example 4.2 function `f(x_1, ..., x_7) = x_1 x_2 x_3 x_4 ^ x_5 x_6 ^ x_7`. -/
def ex4_2_f : BoolFun 7 := fun x =>
  xor (xor (x (Fin.mk 0 (by omega)) && x (Fin.mk 1 (by omega)) &&
            x (Fin.mk 2 (by omega)) && x (Fin.mk 3 (by omega)))
           (x (Fin.mk 4 (by omega)) && x (Fin.mk 5 (by omega))))
      (x (Fin.mk 6 (by omega)))

/-- Helper: indicator word with `true` on `p` and `false` elsewhere. -/
private def indWord {n : Nat} (p : Nat -> Bool) : Word n := fun i => p i.val

/-- Helper: refuting `VarEquiv f i j` using a single distinguishing word `x`. -/
private theorem not_varEquiv_of_witness {n : Nat} {f : BoolFun n} {i j : Fin n} (x : Word n)
    (h : Ne (f (permuteWord x (Perm.swap i j))) (f x)) : Not (VarEquiv f i j) :=
  fun heq => h (congrFun heq x)

/-- Machine-checked verification of Example 4.2: `ex4_2_f` has classes `{0,1,2,3}`, `{4,5}`, `{6}` (`3`-symmetric). -/
theorem ex4_2_three_symmetric :
    IsSSymmetric ex4_2_f 3 /\
    VarEquiv ex4_2_f (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) /\
    VarEquiv ex4_2_f (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega)) /\
    VarEquiv ex4_2_f (Fin.mk 0 (by omega)) (Fin.mk 3 (by omega)) /\
    VarEquiv ex4_2_f (Fin.mk 4 (by omega)) (Fin.mk 5 (by omega)) := by
  have h01 : VarEquiv ex4_2_f (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega)) := funext fun x => by
    simp [permuteFun, ex4_2_f, permuteWord, Perm.swap]; cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl
  have h02 : VarEquiv ex4_2_f (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega)) := funext fun x => by
    simp [permuteFun, ex4_2_f, permuteWord, Perm.swap]; cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl
  have h03 : VarEquiv ex4_2_f (Fin.mk 0 (by omega)) (Fin.mk 3 (by omega)) := funext fun x => by
    simp [permuteFun, ex4_2_f, permuteWord, Perm.swap]; cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl
  have h45 : VarEquiv ex4_2_f (Fin.mk 4 (by omega)) (Fin.mk 5 (by omega)) := funext fun x => by
    simp [permuteFun, ex4_2_f, permuteWord, Perm.swap]; cases x 4 <;> cases x 5 <;> rfl
  have hne40 : Not (VarEquiv ex4_2_f (Fin.mk 4 (by omega)) (Fin.mk 0 (by omega))) :=
    not_varEquiv_of_witness (indWord (fun k => k == 4 || k == 5)) (by decide)
  have hne60 : Not (VarEquiv ex4_2_f (Fin.mk 6 (by omega)) (Fin.mk 0 (by omega))) :=
    not_varEquiv_of_witness (indWord (fun k => k == 6)) (by decide)
  have hne64 : Not (VarEquiv ex4_2_f (Fin.mk 6 (by omega)) (Fin.mk 4 (by omega))) :=
    not_varEquiv_of_witness (indWord (fun k => k == 6)) (by decide)
  have hfalse : forall (i j : Fin 7), j.val < i.val -> VarEquiv ex4_2_f i j -> isSymClassMin ex4_2_f i = false :=
    fun i j hlt heq => by
      cases hb : isSymClassMin ex4_2_f i
      . rfl
      . exact False.elim ((isSymClassMin_eq_true_iff _ _).mp hb j hlt heq)
  have hmin : isSymClassMin ex4_2_f =
      (fun i : Fin 7 => decide (i.val = 0 \/ i.val = 4 \/ i.val = 6)) := funext fun i => by
    match i with
    | Fin.mk 0 _ =>
      simpa using (isSymClassMin_eq_true_iff ex4_2_f (Fin.mk 0 (by omega))).mpr
        fun _ hlt => by simp at hlt
    | Fin.mk 1 _ =>
      simpa using hfalse (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega))
        (Nat.zero_lt_succ 0) (varEquiv_symm h01)
    | Fin.mk 2 _ =>
      simpa using hfalse (Fin.mk 2 (by omega)) (Fin.mk 0 (by omega))
        (Nat.zero_lt_succ 1) (varEquiv_symm h02)
    | Fin.mk 3 _ =>
      simpa using hfalse (Fin.mk 3 (by omega)) (Fin.mk 0 (by omega))
        (Nat.zero_lt_succ 2) (varEquiv_symm h03)
    | Fin.mk 4 _ =>
      have h : isSymClassMin ex4_2_f (Fin.mk 4 (by omega)) = true :=
        (isSymClassMin_eq_true_iff _ _).mpr fun j hlt heq => match j with
          | Fin.mk 0 _ => hne40 heq
          | Fin.mk 1 _ => hne40 (varEquiv_trans heq (varEquiv_symm h01))
          | Fin.mk 2 _ => hne40 (varEquiv_trans heq (varEquiv_symm h02))
          | Fin.mk 3 _ => hne40 (varEquiv_trans heq (varEquiv_symm h03))
          | Fin.mk (_ + 4) _ => by simp at hlt; omega
      simpa using h
    | Fin.mk 5 _ =>
      simpa using hfalse (Fin.mk 5 (by omega)) (Fin.mk 4 (by omega))
        (Nat.lt_succ_self 4) (varEquiv_symm h45)
    | Fin.mk 6 _ =>
      have h : isSymClassMin ex4_2_f (Fin.mk 6 (by omega)) = true :=
        (isSymClassMin_eq_true_iff _ _).mpr fun j hlt heq => match j with
          | Fin.mk 0 _ => hne60 heq
          | Fin.mk 1 _ => hne60 (varEquiv_trans heq (varEquiv_symm h01))
          | Fin.mk 2 _ => hne60 (varEquiv_trans heq (varEquiv_symm h02))
          | Fin.mk 3 _ => hne60 (varEquiv_trans heq (varEquiv_symm h03))
          | Fin.mk 4 _ => hne64 heq
          | Fin.mk 5 _ => hne64 (varEquiv_trans heq (varEquiv_symm h45))
          | Fin.mk (_ + 6) _ => by simp at hlt; omega
      simpa using h
    | Fin.mk (_ + 7) hiv => omega
  exact And.intro (by unfold IsSSymmetric symClassCount; rw [hmin]; decide)
    (And.intro h01 (And.intro h02 (And.intro h03 h45)))

/-- Six-variable non-NCF witness after Definition 4.4: `x_1 x_2 ^ x_2 x_3 ^ x_3 x_4 ^ x_4 x_5 ^ x_5 x_1 ^ x_6`. -/
def sixVarCycleFun : BoolFun 6 := fun x =>
  xor (xor (xor (xor (xor (x (Fin.mk 0 (by omega)) && x (Fin.mk 1 (by omega)))
                          (x (Fin.mk 1 (by omega)) && x (Fin.mk 2 (by omega))))
                     (x (Fin.mk 2 (by omega)) && x (Fin.mk 3 (by omega))))
                (x (Fin.mk 3 (by omega)) && x (Fin.mk 4 (by omega))))
           (x (Fin.mk 4 (by omega)) && x (Fin.mk 0 (by omega))))
      (x (Fin.mk 5 (by omega)))

/-- The 5-cycle permutation `(1 2 3 4 5)` on `Fin 6` fixing coordinate `5`. -/
def fiveCycle6 : Perm 6 where
  toFun i := match i.val with
    | 0 => Fin.mk 1 (by omega) | 1 => Fin.mk 2 (by omega) | 2 => Fin.mk 3 (by omega)
    | 3 => Fin.mk 4 (by omega) | 4 => Fin.mk 0 (by omega) | _ => Fin.mk 5 (by omega)
  invFun i := match i.val with
    | 0 => Fin.mk 4 (by omega) | 1 => Fin.mk 0 (by omega) | 2 => Fin.mk 1 (by omega)
    | 3 => Fin.mk 2 (by omega) | 4 => Fin.mk 3 (by omega) | _ => Fin.mk 5 (by omega)
  left_inv i := match i with
    | Fin.mk 0 _ | Fin.mk 1 _ | Fin.mk 2 _ | Fin.mk 3 _ | Fin.mk 4 _ | Fin.mk 5 _ => rfl
    | Fin.mk (_ + 6) h => by omega
  right_inv i := match i with
    | Fin.mk 0 _ | Fin.mk 1 _ | Fin.mk 2 _ | Fin.mk 3 _ | Fin.mk 4 _ | Fin.mk 5 _ => rfl
    | Fin.mk (_ + 6) h => by omega

/-- Distinguishing word selector for all pairs `u < v` in `sixVarCycleFun`. -/
private def sixVarWitness (u v : Fin 6) : Word 6 :=
  if v.val == 5 then indWord (fun k => k == 5)
  else if u.val == 0 && (v.val == 1 || v.val == 2) then indWord (fun k => k == 0 || k == 4)
  else if u.val == 0 then indWord (fun k => k == 0 || k == 1)
  else if u.val == 1 && v.val == 4 then indWord (fun k => k == 1 || k == 2)
  else indWord (fun k => k == u.val || k == u.val - 1)

/-- Machine-checked verification of the 6-variable witness: `6`-symmetric, fixed by `fiveCycle6 != id`,
hence not strongly asymmetric. -/
theorem sixVarCycleFun_witness :
    IsSSymmetric sixVarCycleFun 6 /\ Not (IsPartiallySymmetric sixVarCycleFun) /\
    permuteFun sixVarCycleFun fiveCycle6 = sixVarCycleFun /\
    Ne fiveCycle6 (Perm.id 6) /\ Not (IsStronglyAsymmetric sixVarCycleFun) := by
  have hfix : permuteFun sixVarCycleFun fiveCycle6 = sixVarCycleFun := funext fun x => by
    simp [permuteFun, sixVarCycleFun, permuteWord, fiveCycle6]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> cases x 5 <;> rfl
  have hne_id : Ne fiveCycle6 (Perm.id 6) := fun heq => by
    have h0 := congrArg (fun p : Perm 6 => (p.toFun (Fin.mk 0 (by omega))).val) heq; simp [fiveCycle6, Perm.id] at h0
  have hdiff : (List.finRange 6).all (fun u => (List.finRange 6).all (fun v =>
      !(decide (u.val < v.val)) || (sixVarCycleFun (permuteWord (sixVarWitness u v) (Perm.swap u v)) !=
       sixVarCycleFun (sixVarWitness u v)))) = true := by decide
  have hchk : forall u v : Fin 6, u.val < v.val -> Not (VarEquiv sixVarCycleFun u v) := fun u v hlt => by
    have hv := List.all_eq_true.mp (List.all_eq_true.mp hdiff u (List.mem_finRange u)) v (List.mem_finRange v)
    simp [hlt] at hv; exact not_varEquiv_of_witness (sixVarWitness u v) hv
  have h6 : IsSSymmetric sixVarCycleFun 6 := (symClassCount_eq_n_iff sixVarCycleFun).mpr fun i j heq => by
    by_cases hij : i = j
    . exact hij
    . exfalso; have hne : Ne i.val j.val := fun hv => hij (Fin.ext hv)
      cases (by omega : i.val < j.val \/ j.val < i.val) with
      | inl h1 => exact hchk i j h1 heq
      | inr h2 => exact hchk j i h2 (varEquiv_symm heq)
  exact And.intro h6 (And.intro ((not_isPartiallySymmetric_iff _).mpr h6)
    (And.intro hfix (And.intro hne_id (fun hsa => hne_id (hsa fiveCycle6 hfix)))))

/-! ## Section 2: Symmetry Structure of NCFs (Props. 4.5, 4.7-4.10; Remark 4.6) -/

/-- Helper: `l.map g = l` iff `g` fixes every member of `l`. -/
private theorem list_map_eq_self_iff {alpha : Type} (g : alpha -> alpha) :
    forall (l : List alpha), l.map g = l <-> forall x, Membership.mem l x -> g x = x
  | [] => Iff.intro (fun _ _ h => by cases h) (fun _ => rfl)
  | a :: tl => by
    have ih := list_map_eq_self_iff g tl
    exact Iff.intro
      (fun h x hx => (List.mem_cons.mp hx).elim
        (fun e => by subst e; exact (List.cons.inj h).1)
        (ih.mp (List.cons.inj h).2 x))
      (fun h => by simp [h a (List.mem_cons_self ..), ih.mpr (fun x hx => h x (List.mem_cons_of_mem a hx))])

/-- Master permutation-invariance characterization for Equation (1) layer forms:
`permuteFun lf.eval sigma = lf.eval` iff `sigma` fixes every layer's canalizing-input map pointwise. -/
theorem permuteFun_layerForm_eq_iff {n : Nat} (lf : LayerForm n) (sigma : Perm n) :
    permuteFun lf.eval sigma = lf.eval <->
      forall L, Membership.mem lf.layers L -> forall u : Fin n, L (sigma.toFun u) = L u := by
  rw [<- eval_permuteLayerForm lf sigma]
  refine Iff.intro (fun heq L hL u => ?_) (fun h => ?_)
  . have hfix : permuteLayer L sigma = L :=
      (list_map_eq_self_iff _ lf.layers).mp (congrArg LayerForm.layers (layerForm_unique heq)) L hL
    simpa [permuteLayer, sigma.left_inv] using (congrFun hfix (sigma.toFun u)).symm
  . have hlayers : lf.layers.map (fun M => permuteLayer M sigma) = lf.layers :=
      (list_map_eq_self_iff _ lf.layers).mpr fun L hL => funext fun v => by
        simpa [permuteLayer, sigma.right_inv] using (h L hL (sigma.invFun v)).symm
    rw [LayerForm.ext (lf1 := permuteLayerForm lf sigma) (lf2 := lf) hlayers rfl]

/-- Proposition 4.5 (layer-wise equivalence): `VarEquiv lf.eval i j` iff every layer assigns `i` and `j`
identical `Option Bool` entries (same layer and same canalizing input). -/
theorem prop4_5_same_layer_and_input {n : Nat} (lf : LayerForm n) (i j : Fin n) :
    VarEquiv lf.eval i j <-> forall L, Membership.mem lf.layers L -> L i = L j := by
  unfold VarEquiv; rw [permuteFun_layerForm_eq_iff lf (Perm.swap i j)]
  refine Iff.intro (fun h L hL => by simpa [Perm.swap_apply_left] using (h L hL i).symm) (fun h L hL u => ?_)
  by_cases hui : u = i
  . subst hui; simp [Perm.swap_apply_left, (h L hL).symm]
  . by_cases huj : u = j
    . subst huj; simp [Perm.swap_apply_right, h L hL]
    . simp [Perm.swap_apply_other hui huj]

/-- Proposition 4.5 (explicit layer-index form): `VarEquiv lf.eval i j` iff there exist a layer
index `k` and canalizing input `a` with `lf.layers[k] i = some a` and `lf.layers[k] j = some a`. -/
theorem prop4_5_layer_index_and_input {n : Nat} (lf : LayerForm n) (i j : Fin n) :
    VarEquiv lf.eval i j <->
      exists (k : Fin lf.layers.length) (a : Bool), lf.layers[k.val] i = some a /\ lf.layers[k.val] j = some a := by
  rw [prop4_5_same_layer_and_input]
  refine Iff.intro (fun h => match lf.valid.cover i rfl with
    | Exists.intro k hk => by
      cases hki : lf.layers[k.val] i with
      | none => simp [hki] at hk
      | some a =>
        exact Exists.intro k
          (Exists.intro a (And.intro hki ((h _ (List.getElem_mem k.isLt)).symm.trans hki))))
    (fun hex L hL => match hex, List.getElem_of_mem hL with
      | Exists.intro k (Exists.intro a (And.intro hki hkj)), Exists.intro m (Exists.intro hm hLm) => by
        subst hLm; by_cases hmk : m = k.val
        . subst hmk; rw [hki, hkj]
        . have hne : Ne k (Fin.mk m hm) := fun heq => hmk (congrArg Fin.val heq).symm
          have hmi : (lf.layers[m]'hm) i = none := lf.valid.disjoint k (Fin.mk m hm) hne i (by simp [hki])
          have hmj : (lf.layers[m]'hm) j = none := lf.valid.disjoint k (Fin.mk m hm) hne j (by simp [hkj])
          rw [hmi, hmj])

/-- Whether layer `L` contains at least one variable with canalizing input `a`. -/
def layerHasInput {n : Nat} (L : Layer n) (a : Bool) : Bool := (List.finRange n).any (fun v => L v == some a)

/-- Characterization of `layerHasInput L a = true`. -/
theorem layerHasInput_eq_true_iff {n : Nat} (L : Layer n) (a : Bool) :
    layerHasInput L a = true <-> exists v : Fin n, L v = some a := by
  unfold layerHasInput; rw [List.any_eq_true]
  exact Iff.intro (fun hex => match hex with | Exists.intro v (And.intro _ hv) => Exists.intro v (by simpa using hv))
    (fun hex => match hex with | Exists.intro v hv => Exists.intro v (And.intro (List.mem_finRange v) (by simp [hv])))

/-- Whether layer `L` contains variables with BOTH canalizing inputs `false` and `true` (Remark 4.6). -/
def layerHasTwoInputs {n : Nat} (L : Layer n) : Bool := layerHasInput L false && layerHasInput L true

/-- Number of symmetry classes contributed by a nonempty layer `L`: `2` if both inputs appear, else `1`. -/
def layerSymClasses {n : Nat} (L : Layer n) : Nat := if layerHasTwoInputs L then 2 else 1

/-- Count of layers in `lf` having only one canalizing input (`r_1` in Proposition 4.9). -/
def oneInputLayerCount {n : Nat} (lf : LayerForm n) : Nat := (lf.layers.filter (fun L => !layerHasTwoInputs L)).length

/-- Count of layers in `lf` having two distinct canalizing inputs (`r_2` in Proposition 4.9). -/
def twoInputLayerCount {n : Nat} (lf : LayerForm n) : Nat := (lf.layers.filter layerHasTwoInputs).length

/-- `oneInputLayerCount lf + twoInputLayerCount lf = lf.numLayers`. -/
theorem one_add_two_input_layers {n : Nat} (lf : LayerForm n) :
    oneInputLayerCount lf + twoInputLayerCount lf = lf.numLayers := by
  unfold oneInputLayerCount twoInputLayerCount LayerForm.numLayers
  induction lf.layers with
  | nil => simp
  | cons L tl ih => cases h : layerHasTwoInputs L <;> simp [List.filter, h] <;> omega

/-- Sum of `layerSymClasses` across any layer list equals `r_1 + 2 * r_2`. -/
theorem sum_layerSymClasses_eq_r1_two_r2 {n : Nat} (ls : List (Layer n)) :
    (ls.map layerSymClasses).sum =
      (ls.filter (fun L => !layerHasTwoInputs L)).length + 2 * (ls.filter layerHasTwoInputs).length := by
  induction ls with
  | nil => simp
  | cons L tl ih => cases h : layerHasTwoInputs L <;> simp [layerSymClasses, List.filter, h] <;> omega

/-- Minimum-index representative predicate for the `(L, a)` canalizing-input bucket inside layer `L`. -/
private def isBucketMin {n : Nat} (L : Layer n) (a : Bool) (i : Fin n) : Bool :=
  (L i == some a) && (List.finRange n).all (fun j => !(decide (j.val < i.val)) || !(L j == some a))

/-- Characterization of `isBucketMin L a i = true`. -/
private theorem isBucketMin_eq_true_iff {n : Nat} (L : Layer n) (a : Bool) (i : Fin n) :
    isBucketMin L a i = true <-> L i = some a /\ forall j : Fin n, j.val < i.val -> Ne (L j) (some a) := by
  unfold isBucketMin
  refine Iff.intro (fun h => ?_) (fun hp => ?_)
  . have h1 : (L i == some a) = true := by cases hx : (L i == some a) <;> simp [hx] at h; rfl
    have h2 : (List.finRange n).all
        (fun j => !(decide (j.val < i.val)) || !(L j == some a)) = true := by
      simpa [h1] using h
    exact And.intro (by simpa using h1) fun j hlt hLj => by
      have hj := List.all_eq_true.mp h2 j (List.mem_finRange j); simp [hlt, hLj] at hj
  . have h1 : (L i == some a) = true := by simp [hp.1]
    have h2 : (List.finRange n).all (fun j => !(decide (j.val < i.val)) || !(L j == some a)) = true :=
      List.all_eq_true.mpr fun j _ => by
        by_cases hlt : j.val < i.val
        . have hne : (L j == some a) = false := by
            cases hLj : (L j == some a)
            . rfl
            . exact False.elim (hp.2 j hlt (by simpa using hLj))
          simp [hlt, hne]
        . simp [hlt]
    simp [h1, h2]

/-- Each `(L, a)` bucket contributes `1` minimum representative if nonempty, else `0`. -/
private theorem subsetCard_isBucketMin {n : Nat} (L : Layer n) (a : Bool) :
    subsetCard (isBucketMin L a) = if layerHasInput L a then 1 else 0 := by
  cases hh : layerHasInput L a
  . exact (subsetCard_eq_zero_iff _).mpr fun i => by
      cases hb : isBucketMin L a i; rfl
      have ht := (layerHasInput_eq_true_iff L a).mpr (Exists.intro i ((isBucketMin_eq_true_iff L a i).mp hb).1)
      rw [ht] at hh; cases hh
  . have hex_min : exists m : Fin n, isBucketMin L a m = true :=
      match (layerHasInput_eq_true_iff L a).mp hh with
      | Exists.intro v hv => by
        suffices h : forall (k : Nat) (hk : k < n), L (Fin.mk k hk) = some a ->
            exists m : Fin n, isBucketMin L a m = true from h v.val v.isLt hv
        intro k; induction k using Nat.strongRecOn with
        | ind k ih =>
          intro hk hLk; by_cases hprev : exists j : Fin n, j.val < k /\ L j = some a
          . match hprev with | Exists.intro j (And.intro hlt hLj) => exact ih j.val hlt j.isLt hLj
          . exact Exists.intro (Fin.mk k hk) ((isBucketMin_eq_true_iff L a _).mpr
              (And.intro hLk fun j hlt hLj => hprev (Exists.intro j (And.intro hlt hLj))))
    match hex_min with
    | Exists.intro m hm =>
      have hsing : isBucketMin L a = (fun i => decide (i = m)) := funext fun i => by
        by_cases him : i = m
        . subst him; simp [hm]
        . cases hi : isBucketMin L a i
          . simp [him]
          . exfalso; have hne : Ne i.val m.val := fun hv => him (Fin.ext hv)
            have hi' := (isBucketMin_eq_true_iff L a i).mp hi; have hm' := (isBucketMin_eq_true_iff L a m).mp hm
            cases (by omega : i.val < m.val \/ m.val < i.val) with
            | inl h1 => exact hm'.2 i h1 hi'.1
            | inr h2 => exact hi'.2 m h2 hm'.1
      rw [hsing, subsetCard_singleton]; rfl

/-- Combined bucket-minimum predicate for layer `L`. -/
private def isLayerMin {n : Nat} (L : Layer n) (i : Fin n) : Bool := isBucketMin L false i || isBucketMin L true i

/-- Helper: `isLayerMin L i = true` implies `L i` is `some`. -/
private theorem isLayerMin_implies_some {n : Nat} {L : Layer n} {i : Fin n} (h : isLayerMin L i = true) :
    (L i).isSome = true := by
  unfold isLayerMin at h
  cases hb : isBucketMin L false i
  . have ht : isBucketMin L true i = true := by simpa [hb] using h
    simp [((isBucketMin_eq_true_iff L true i).mp ht).1]
  . simp [((isBucketMin_eq_true_iff L false i).mp hb).1]

/-- For any nonempty layer `L`, `subsetCard (isLayerMin L) = layerSymClasses L` (Remark 4.6). -/
private theorem subsetCard_isLayerMin {n : Nat} (L : Layer n) (hpos : 1 <= layerSize L) :
    subsetCard (isLayerMin L) = layerSymClasses L := by
  have hdisj : forall i : Fin n, !(isBucketMin L false i && isBucketMin L true i) = true := fun i => by
    cases h0 : isBucketMin L false i
    . rfl
    . cases h1 : isBucketMin L true i
      . rfl
      . exfalso; have hf := ((isBucketMin_eq_true_iff L false i).mp h0).1
        have ht := ((isBucketMin_eq_true_iff L true i).mp h1).1; rw [hf] at ht; cases ht
  unfold isLayerMin; rw [subsetCard_disjoint_or _ _ hdisj, subsetCard_isBucketMin, subsetCard_isBucketMin]
  unfold layerSymClasses layerHasTwoInputs
  cases hf : layerHasInput L false <;> cases ht : layerHasInput L true
  . exfalso; match (subsetCard_pos_iff _).mp hpos with
    | Exists.intro v hv =>
      cases hLv : L v with
      | none => simp [layerSupport, hLv] at hv
      | some a =>
        cases a with
        | false => have := (layerHasInput_eq_true_iff L false).mpr (Exists.intro v hLv); rw [this] at hf; cases hf
        | true => have := (layerHasInput_eq_true_iff L true).mpr (Exists.intro v hLv); rw [this] at ht; cases ht
  . rfl
  . rfl
  . rfl

/-- Helper: every nonempty layer `L` satisfies `1 <= layerSymClasses L <= min 2 (layerSize L)`. -/
theorem layerSymClasses_bounds {n : Nat} (L : Layer n) (hpos : 1 <= layerSize L) :
    1 <= layerSymClasses L /\ layerSymClasses L <= min 2 (layerSize L) := by
  unfold layerSymClasses; cases h2 : layerHasTwoInputs L
  . simp; omega
  . simp only [ite_true]
    have hf : layerHasInput L false = true := by
      unfold layerHasTwoInputs at h2
      cases h : layerHasInput L false <;> simp [h] at h2
      rfl
    have ht : layerHasInput L true = true := by unfold layerHasTwoInputs at h2; simpa [hf] using h2
    match (layerHasInput_eq_true_iff L false).mp hf, (layerHasInput_eq_true_iff L true).mp ht with
    | Exists.intro u hu, Exists.intro v hv =>
      have huv : Ne u v := fun heq => by subst heq; rw [hu] at hv; cases hv
      have hge2 : 2 <= layerSize L := (subsetCard_ge_two_iff _).mpr (Exists.intro u (Exists.intro v
        (And.intro huv (And.intro (by simp [layerSupport, hu]) (by simp [layerSupport, hv])))))
      omega

/-- Proposition 4.9 (Theorem 3.2 in Rosenkrantz et al. 2019):
if an NCF `lf` has `r_1` single-input layers and `r_2` two-input layers, then it is `(r_1 + 2 * r_2)`-symmetric. -/
theorem prop4_9_symClassCount {n : Nat} (lf : LayerForm n) :
    symClassCount lf.eval = oneInputLayerCount lf + 2 * twoInputLayerCount lf /\
    symClassCount lf.eval = (lf.layers.map layerSymClasses).sum := by
  have hsum_card : forall (ls : List (Layer n)) (active : Fin n -> Bool),
      ValidLayerFormOn active ls ->
      subsetCard (fun i => ls.any (fun L => isLayerMin L i)) = (ls.map layerSymClasses).sum := by
    intro ls; induction ls with
    | nil => intro _ hv; exact False.elim (hv.nonempty rfl)
    | cons L rest ih =>
      intro active hv; cases rest with
      | nil =>
        have heq : (fun i => [L].any (fun M => isLayerMin M i)) = isLayerMin L := funext fun i => by simp
        rw [heq, subsetCard_isLayerMin L (hv.layer_pos L (List.mem_cons_self ..))]; simp
      | cons L' tl =>
        have ih' := ih (fun v => active v && (L v).isNone) (hv.tail (List.cons_ne_nil _ _))
        have hdisj : forall i : Fin n,
            !(isLayerMin L i && (L' :: tl).any (fun M => isLayerMin M i)) = true := fun i => by
          cases h1 : isLayerMin L i; rfl
          cases h2 : (L' :: tl).any (fun M => isLayerMin M i); rfl
          exfalso; match List.any_eq_true.mp h2 with
          | Exists.intro M (And.intro hM hMi) => match List.getElem_of_mem hM with
            | Exists.intro k (Exists.intro hk hMk) =>
              subst hMk
              have hnone : ((L' :: tl)[k]'hk) i = none := hv.disjoint (Fin.mk 0 (by simp))
                (Fin.mk (k + 1) (Nat.succ_lt_succ hk)) (fun heq => by have := congrArg Fin.val heq; simp at this)
                i (isLayerMin_implies_some h1)
              have hs := isLayerMin_implies_some hMi; simp [hnone] at hs
        have hor : (fun i => (L :: L' :: tl).any (fun M => isLayerMin M i)) =
            (fun i => isLayerMin L i || (L' :: tl).any (fun M => isLayerMin M i)) := funext fun i => by simp
        rw [hor, subsetCard_disjoint_or _ _ hdisj,
          subsetCard_isLayerMin L (hv.layer_pos L (List.mem_cons_self ..)), ih']
        simp
  have hpred : isSymClassMin lf.eval = (fun i => lf.layers.any (fun L => isLayerMin L i)) := funext fun i => by
    match lf.valid.cover i rfl with
    | Exists.intro k hk =>
      cases hki : lf.layers[k.val] i with
      | none => simp [hki] at hk
      | some a =>
        have hveq : forall j : Fin n, VarEquiv lf.eval i j <-> lf.layers[k.val] j = some a := fun j => by
          rw [prop4_5_layer_index_and_input]
          exact Iff.intro (fun hex => match hex with
            | Exists.intro m (Exists.intro b (And.intro hmi hmj)) => by
              have hmk : m = k := by
                by_cases heq : m = k; exact heq
                exfalso; have := lf.valid.disjoint k m (Ne.symm heq) i (by simp [hki]); rw [this] at hmi; cases hmi
              subst hmk; rw [hki] at hmi; rw [Option.some.inj hmi]; exact hmj)
            (fun hkj => Exists.intro k (Exists.intro a (And.intro hki hkj)))
        have hmin_iff : isSymClassMin lf.eval i = true <-> isBucketMin lf.layers[k.val] a i = true := by
          rw [isSymClassMin_eq_true_iff, isBucketMin_eq_true_iff]
          exact Iff.intro (fun h => And.intro hki (fun j hlt hkj => h j hlt ((hveq j).mpr hkj)))
            (fun hp j hlt heq => hp.2 j hlt ((hveq j).mp heq))
        have hany_iff : lf.layers.any (fun L => isLayerMin L i) = true <-> isBucketMin lf.layers[k.val] a i = true := by
          rw [List.any_eq_true]
          refine Iff.intro (fun hex => match hex with
            | Exists.intro L (And.intro hL hLi) => match List.getElem_of_mem hL with
              | Exists.intro m (Exists.intro hm hLm) => by
                subst hLm
                have hmk : m = k.val := by
                  by_cases heq : m = k.val; exact heq
                  exfalso; have hnone : (lf.layers[m]'hm) i = none := lf.valid.disjoint k (Fin.mk m hm)
                    (fun h => heq (congrArg Fin.val h).symm) i (by simp [hki])
                  have hs := isLayerMin_implies_some hLi; simp [hnone] at hs
                subst hmk; unfold isLayerMin at hLi
                cases a
                . cases hb : isBucketMin lf.layers[k.val] false i
                  . have ht : isBucketMin lf.layers[k.val] true i = true := by simpa [hb] using hLi
                    have := ((isBucketMin_eq_true_iff _ true i).mp ht).1; rw [hki] at this; cases this
                  . rfl
                . cases hb : isBucketMin lf.layers[k.val] true i
                  . have hf : isBucketMin lf.layers[k.val] false i = true := by simpa [hb] using hLi
                    have := ((isBucketMin_eq_true_iff _ false i).mp hf).1; rw [hki] at this; cases this
                  . rfl)
            (fun hbm => Exists.intro lf.layers[k.val] (And.intro (List.getElem_mem k.isLt)
              (by unfold isLayerMin; cases a <;> simp [hbm])))
        cases hs : isSymClassMin lf.eval i <;> cases ha : lf.layers.any (fun L => isLayerMin L i)
        . rfl
        . exfalso; have := hmin_iff.mpr (hany_iff.mp ha); rw [this] at hs; cases hs
        . exfalso; have := hany_iff.mpr (hmin_iff.mp hs); rw [this] at ha; cases ha
        . rfl
  have hsum : symClassCount lf.eval = (lf.layers.map layerSymClasses).sum := by
    unfold symClassCount; rw [hpred]; exact hsum_card lf.layers (fun _ => true) lf.valid
  exact And.intro (hsum.trans (sum_layerSymClasses_eq_r1_two_r2 lf.layers)) hsum

/-- Proposition 4.7: if any layer of `lf` has size `>= 3`, then `lf.eval` is partially symmetric;
moreover, if `lf.eval` is `s`-symmetric, then `(s + 1) / 2 <= lf.numLayers <= min (n - 1) s`. -/
theorem prop4_7_bounds {n : Nat} (lf : LayerForm n) :
    ((exists L, Membership.mem lf.layers L /\ 3 <= layerSize L) -> IsPartiallySymmetric lf.eval) /\
    (forall s : Nat, IsSSymmetric lf.eval s -> (s + 1) / 2 <= lf.numLayers /\ lf.numLayers <= min (n - 1) s) := by
  refine And.intro (fun hex => match hex with
    | Exists.intro L (And.intro hL h3) => by
      let col : Fin n -> Bool := fun v => match L v with | some a => a | none => false
      match subsetCard_ge_three_pigeonhole (layerSupport L) col h3 with
      | Exists.intro i (Exists.intro j (And.intro hne (And.intro hi (And.intro hj hcol)))) =>
        cases hLi : L i with
        | none => simp [layerSupport, hLi] at hi
        | some ai => cases hLj : L j with
          | none => simp [layerSupport, hLj] at hj
          | some aj =>
            have haij : ai = aj := by simpa [col, hLi, hLj] using hcol
            subst haij; match List.getElem_of_mem hL with
            | Exists.intro k (Exists.intro hk hLk) =>
              subst hLk
              exact Exists.intro i (Exists.intro j (And.intro hne
                ((prop4_5_layer_index_and_input lf i j).mpr
                  (Exists.intro (Fin.mk k hk) (Exists.intro ai (And.intro hLi hLj)))))))
    (fun s hs => by
      unfold IsSSymmetric at hs
      have hcount := (prop4_9_symClassCount lf).1
      have hsum := one_add_two_input_layers lf
      have hnb := lf.numLayers_bounds
      omega)

/-- Proposition 4.8: for an `s`-symmetric NCF `lf` with `r = lf.numLayers` layers, `r <= s <= min (2 * r) n`. -/
theorem prop4_8_layer_sym_bounds {n : Nat} (lf : LayerForm n) {s : Nat} (hs : IsSSymmetric lf.eval s) :
    lf.numLayers <= s /\ s <= min (2 * lf.numLayers) n := by
  unfold IsSSymmetric at hs
  have hcount := (prop4_9_symClassCount lf).1
  have hsum := one_add_two_input_layers lf
  have hle := symClassCount_le_n lf.eval
  omega

/-- Proposition 4.10 (Theorem 3.7 in Rosenkrantz et al. 2019):
an `n`-variable NCF is strongly asymmetric iff it is `n`-symmetric. -/
theorem prop4_10_stronglyAsymmetric_iff {n : Nat} (lf : LayerForm n) :
    IsStronglyAsymmetric lf.eval <-> IsSSymmetric lf.eval n :=
  Iff.intro stronglyAsymmetric_implies_nSymmetric fun hnsym sigma hfix => Perm.ext fun u =>
    (symClassCount_eq_n_iff lf.eval).mp hnsym (sigma.toFun u) u
      ((prop4_5_same_layer_and_input lf (sigma.toFun u) u).mpr fun L hL =>
        (permuteFun_layerForm_eq_iff lf sigma).mp hfix L hL u)

/-! ## Section 3: Standalone Exact Cardinality and Combinatorics -/

/-- Explicit bijection between two types. -/
structure Bij (alpha beta : Type) where
  -- Forward map.
  toFun : alpha -> beta
  -- Inverse map.
  invFun : beta -> alpha
  -- Left-inverse law.
  left_inv : forall a, invFun (toFun a) = a
  -- Right-inverse law.
  right_inv : forall b, toFun (invFun b) = b

/-- Identity bijection. -/
def Bij.refl (alpha : Type) : Bij alpha alpha := Bij.mk (fun a => a) (fun a => a) (fun _ => rfl) (fun _ => rfl)

/-- Inverse bijection. -/
def Bij.symm {alpha beta : Type} (e : Bij alpha beta) : Bij beta alpha :=
  Bij.mk e.invFun e.toFun e.right_inv e.left_inv

/-- Composition of bijections. -/
def Bij.trans {alpha beta gamma : Type} (e1 : Bij alpha beta) (e2 : Bij beta gamma) : Bij alpha gamma :=
  Bij.mk (fun a => e2.toFun (e1.toFun a)) (fun c => e1.invFun (e2.invFun c))
    (fun a => by simp [e2.left_inv, e1.left_inv]) (fun c => by simp [e1.right_inv, e2.right_inv])

/-- Injectivity of the forward map of a bijection. -/
theorem Bij.injective {alpha beta : Type} (e : Bij alpha beta) {a1 a2 : alpha}
    (h : e.toFun a1 = e.toFun a2) : a1 = a2 := by
  have h' := congrArg e.invFun h; simpa [e.left_inv] using h'

/-- View a `Perm n` as a `Bij (Fin n) (Fin n)`. -/
def bijOfPerm {n : Nat} (p : Perm n) : Bij (Fin n) (Fin n) := Bij.mk p.toFun p.invFun p.left_inv p.right_inv

/-- Exact finite cardinality predicate: `alpha` is in bijection with `Fin m`. -/
def HasCard (alpha : Type) (m : Nat) : Prop := Nonempty (Bij alpha (Fin m))

/-- Cardinality is preserved under bijections. -/
theorem hasCard_congr {alpha beta : Type} (e : Bij alpha beta) {m : Nat} : HasCard alpha m <-> HasCard beta m :=
  Iff.intro (fun h => match h with | Nonempty.intro f => Nonempty.intro (e.symm.trans f))
    (fun h => match h with | Nonempty.intro f => Nonempty.intro (e.trans f))

/-- `Fin m` has cardinality `m`. -/
theorem hasCard_fin (m : Nat) : HasCard (Fin m) m := Nonempty.intro (Bij.refl (Fin m))

/-- `Unit` has cardinality `1`. -/
theorem hasCard_unit : HasCard Unit 1 :=
  Nonempty.intro (Bij.mk (fun _ => Fin.mk 0 Nat.one_pos) (fun _ => ()) (fun _ => rfl)
    (fun i => Fin.ext (by have := i.isLt; omega)))

/-- Any empty type has cardinality `0`. -/
theorem hasCard_empty {alpha : Type} (h : alpha -> False) : HasCard alpha 0 :=
  Nonempty.intro (Bij.mk (fun a => False.elim (h a)) (fun i => Fin.elim0 i)
    (fun a => False.elim (h a)) (fun i => Fin.elim0 i))

/-- `Bool` has cardinality `2`. -/
theorem hasCard_bool : HasCard Bool 2 :=
  Nonempty.intro (Bij.mk (fun b => if b then Fin.mk 1 (by omega) else Fin.mk 0 (by omega))
    (fun i => i.val == 1) (fun b => by cases b <;> rfl)
    (fun i => match i with | Fin.mk 0 _ => rfl | Fin.mk 1 _ => rfl | Fin.mk (_ + 2) hi => by omega))

/-- Bijection `Sum Unit (Fin m) <-> Fin (m + 1)` placing `Unit` at `m`. -/
private def bij_fin_succ (m : Nat) : Bij (Sum Unit (Fin m)) (Fin (m + 1)) :=
  Bij.mk
    (fun | Sum.inl () => Fin.mk m (Nat.lt_succ_self m) | Sum.inr i => Fin.mk i.val (Nat.lt_succ_of_lt i.isLt))
    (fun j => if hj : j.val < m then Sum.inr (Fin.mk j.val hj) else Sum.inl ())
    (fun s => by cases s with | inl u => cases u; simp | inr i => simp [i.isLt])
    (fun j => by
      by_cases hj : j.val < m
      . simp [hj]
      . have : j.val = m := by have := j.isLt; omega
        simp [hj]; exact Fin.ext this.symm)

/-- Punch-out lemma: removing one tagged element from `Bij (Sum Unit beta) (Fin (N + 1))` gives `Bij beta (Fin N)`. -/
private def bij_punch_one {beta : Type} {N : Nat} (e : Bij (Sum Unit beta) (Fin (N + 1))) : Bij beta (Fin N) := by
  let last : Fin (N + 1) := Fin.mk N (Nat.lt_succ_self N)
  let e1 : Bij (Sum Unit beta) (Fin (N + 1)) := e.trans (bijOfPerm (Perm.swap (e.toFun (Sum.inl ())) last))
  have hlast : e1.toFun (Sum.inl ()) = last := by simp [e1, Bij.trans, bijOfPerm, Perm.swap_apply_left]
  have hlt : forall b : beta, (e1.toFun (Sum.inr b)).val < N := fun b => by
    have hne : Ne (e1.toFun (Sum.inr b)) last := fun heq => by cases e1.injective (heq.trans hlast.symm)
    have h1 := (e1.toFun (Sum.inr b)).isLt
    have h2 : Ne (e1.toFun (Sum.inr b)).val N := fun hv => hne (Fin.ext hv)
    omega
  have hnot_inl : forall (j : Fin N) (u : Unit),
      Ne (e1.invFun (Fin.mk j.val (Nat.lt_succ_of_lt j.isLt))) (Sum.inl u) := fun j u hx => by
    cases u; have h := congrArg e1.toFun hx; rw [e1.right_inv, hlast] at h
    have hv := congrArg Fin.val h; simp [last] at hv; have := j.isLt; omega
  let getInr (j : Fin N) : beta :=
    match hx : e1.invFun (Fin.mk j.val (Nat.lt_succ_of_lt j.isLt)) with
    | Sum.inr b => b | Sum.inl u => False.elim (hnot_inl j u hx)
  have hget : forall j : Fin N, e1.invFun (Fin.mk j.val (Nat.lt_succ_of_lt j.isLt)) = Sum.inr (getInr j) := fun j => by
    unfold getInr; split
    . rename_i b hb; exact hb
    . rename_i u hu; exact False.elim (hnot_inl j u hu)
  refine Bij.mk (fun b => Fin.mk (e1.toFun (Sum.inr b)).val (hlt b)) getInr
    (fun b => Sum.inr.inj ((hget (Fin.mk (e1.toFun (Sum.inr b)).val (hlt b))).symm.trans (e1.left_inv (Sum.inr b))))
    (fun j => by
      have h := congrArg e1.toFun (hget j); rw [e1.right_inv] at h
      exact Fin.ext (congrArg (fun x : Fin (N + 1) => x.val) h.symm))

/-- Pigeonhole on `Fin`: any bijection `Fin m <-> Fin k` forces `m = k`. -/
theorem fin_bij_eq : forall {m k : Nat}, Bij (Fin m) (Fin k) -> m = k
  | 0, 0, _ => rfl
  | 0, k + 1, e => Fin.elim0 (e.invFun (Fin.mk 0 (Nat.zero_lt_succ k)))
  | m + 1, 0, e => Fin.elim0 (e.toFun (Fin.mk 0 (Nat.zero_lt_succ m)))
  | m + 1, k + 1, e => congrArg Nat.succ (fin_bij_eq (k := k) (bij_punch_one ((bij_fin_succ m).trans e)))

/-- Uniqueness of finite cardinality. -/
theorem hasCard_unique {alpha : Type} {m k : Nat} (hm : HasCard alpha m) (hk : HasCard alpha k) : m = k :=
  match hm, hk with | Nonempty.intro em, Nonempty.intro ek => fin_bij_eq (em.symm.trans ek)

/-- Disjoint sum bijection `Sum (Fin m) (Fin k) <-> Fin (m + k)`. -/
def bij_fin_sum (m k : Nat) : Bij (Sum (Fin m) (Fin k)) (Fin (m + k)) :=
  Bij.mk (fun | Sum.inl i => Fin.mk i.val (by omega) | Sum.inr j => Fin.mk (m + j.val) (by omega))
    (fun x => if hx : x.val < m then Sum.inl (Fin.mk x.val hx)
      else Sum.inr (Fin.mk (x.val - m) (by have := x.isLt; omega)))
    (fun s => by cases s with
      | inl i => simp [i.isLt]
      | inr j =>
        have h : Not (m + j.val < m) := by omega
        dsimp; simp [h])
    (fun x => by
      by_cases hx : x.val < m
      . simp [hx]
      . simp only [hx, dite_false]; exact Fin.ext (by dsimp; omega))

/-- Cardinality of a disjoint sum `Sum alpha beta`. -/
theorem hasCard_sum {alpha beta : Type} {m k : Nat} (ha : HasCard alpha m) (hb : HasCard beta k) :
    HasCard (Sum alpha beta) (m + k) :=
  match ha, hb with
  | Nonempty.intro ea, Nonempty.intro eb =>
    Nonempty.intro (Bij.mk
      (fun s => (bij_fin_sum m k).toFun
        (match s with | Sum.inl a => Sum.inl (ea.toFun a) | Sum.inr b => Sum.inr (eb.toFun b)))
      (fun x => match (bij_fin_sum m k).invFun x with
        | Sum.inl i => Sum.inl (ea.invFun i) | Sum.inr j => Sum.inr (eb.invFun j))
      (fun s => by cases s with
        | inl a => simp [(bij_fin_sum m k).left_inv, ea.left_inv]
        | inr b => simp [(bij_fin_sum m k).left_inv, eb.left_inv])
      (fun x => by cases hx : (bij_fin_sum m k).invFun x with
        | inl i => simp [ea.right_inv, <- hx, (bij_fin_sum m k).right_inv x]
        | inr j => simp [eb.right_inv, <- hx, (bij_fin_sum m k).right_inv x]))

/-- Left cancellation on disjoint sums:
`HasCard (Sum alpha beta) (a + b)` and `HasCard alpha a` imply `HasCard beta b`. -/
theorem hasCard_sum_cancel_left :
    forall {a b : Nat} {alpha beta : Type}, HasCard (Sum alpha beta) (a + b) -> HasCard alpha a -> HasCard beta b := by
  intro a; induction a with
  | zero =>
    intro b alpha beta hab ha; match hab, ha with
    | Nonempty.intro eab, Nonempty.intro ea =>
      have h0 : alpha -> False := fun x => Fin.elim0 (ea.toFun x)
      exact Nonempty.intro (by simpa using (Bij.mk Sum.inr (fun | Sum.inl x => False.elim (h0 x) | Sum.inr y => y)
        (fun _ => rfl) (fun | Sum.inl x => False.elim (h0 x) | Sum.inr _ => rfl)).trans eab)
  | succ a ih =>
    intro b alpha beta hab ha; match hab, ha with
    | Nonempty.intro eab, Nonempty.intro ea =>
      let rot : Bij (Sum Unit (Sum (Fin a) beta)) (Sum alpha beta) := Bij.mk
        (fun | Sum.inl () => Sum.inl (ea.invFun ((bij_fin_succ a).toFun (Sum.inl ())))
             | Sum.inr (Sum.inl i) => Sum.inl (ea.invFun ((bij_fin_succ a).toFun (Sum.inr i)))
             | Sum.inr (Sum.inr y) => Sum.inr y)
        (fun | Sum.inl x => match (bij_fin_succ a).invFun (ea.toFun x) with
                 | Sum.inl () => Sum.inl () | Sum.inr i => Sum.inr (Sum.inl i)
             | Sum.inr y => Sum.inr (Sum.inr y))
        (fun s => by cases s with
          | inl u => cases u; simp [ea.right_inv, (bij_fin_succ a).left_inv]
          | inr r => cases r with | inl i => simp [ea.right_inv, (bij_fin_succ a).left_inv] | inr _ => rfl)
        (fun s => by cases s with
          | inl x =>
            have hr := (bij_fin_succ a).right_inv (ea.toFun x)
            cases hx : (bij_fin_succ a).invFun (ea.toFun x) with
            | inl u => cases u; rw [hx] at hr; simp [hx, hr, ea.left_inv]
            | inr i => rw [hx] at hr; simp [hx, hr, ea.left_inv]
          | inr _ => rfl)
      let castF : Bij (Fin ((a + 1) + b)) (Fin ((a + b) + 1)) :=
        Bij.mk (fun i => Fin.mk i.val (by omega)) (fun i => Fin.mk i.val (by omega)) (fun _ => rfl) (fun _ => rfl)
      exact ih (Nonempty.intro (bij_punch_one ((rot.trans eab).trans castF))) (hasCard_fin a)

/-- Product bijection `Prod (Fin m) (Fin k) <-> Fin (m * k)`. -/
def bij_fin_prod (m k : Nat) : Bij (Prod (Fin m) (Fin k)) (Fin (m * k)) :=
  if hk : k = 0 then
    Bij.mk (fun p => False.elim (by subst hk; exact Fin.elim0 p.2))
      (fun i => False.elim (by subst hk; have := i.isLt; simp at this))
      (fun p => False.elim (by subst hk; exact Fin.elim0 p.2))
      (fun i => False.elim (by subst hk; have := i.isLt; simp at this))
  else
    Bij.mk
      (fun p => Fin.mk (p.1.val * k + p.2.val) (by
        have h1 : (p.1.val + 1) * k <= m * k := Nat.mul_le_mul_right k p.1.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; have := p.2.isLt; omega))
      (fun x => (Fin.mk (x.val / k) (Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm m k))),
                 Fin.mk (x.val % k) (Nat.mod_lt x.val (by omega))))
      (fun p => Prod.ext
        (Fin.ext (by dsimp; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]))
        (Fin.ext (by dsimp; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt])))
      (fun x => Fin.ext (by dsimp; rw [Nat.mul_comm]; exact Nat.div_add_mod x.val k))

/-- Cardinality of a Cartesian product `Prod alpha beta`. -/
theorem hasCard_prod {alpha beta : Type} {m k : Nat} (ha : HasCard alpha m) (hb : HasCard beta k) :
    HasCard (Prod alpha beta) (m * k) :=
  match ha, hb with
  | Nonempty.intro ea, Nonempty.intro eb =>
    Nonempty.intro ((Bij.mk (fun p => (ea.toFun p.1, eb.toFun p.2)) (fun q => (ea.invFun q.1, eb.invFun q.2))
      (fun p => Prod.ext (ea.left_inv p.1) (eb.left_inv p.2))
      (fun q => Prod.ext (ea.right_inv q.1) (eb.right_inv q.2))).trans (bij_fin_prod m k))

/-- Equivalent subtype predicates yield bijective subtypes. -/
def bij_subtype_iff {alpha : Type} {P Q : alpha -> Prop} (h : forall x, P x <-> Q x) : Bij {x // P x} {x // Q x} :=
  Bij.mk (fun a => Subtype.mk a.val ((h a.val).mp a.property)) (fun b => Subtype.mk b.val ((h b.val).mpr b.property))
    (fun _ => rfl) (fun _ => rfl)

/-- Membership in a `Nodup` list has cardinality equal to the list's length. -/
theorem hasCard_list_mem {alpha : Type} [DecidableEq alpha] {l : List alpha} (hnd : l.Nodup) :
    HasCard {x : alpha // Membership.mem l x} l.length :=
  Nonempty.intro (Bij.mk (fun a => Fin.mk (l.idxOf a.val) (List.idxOf_lt_length_of_mem a.property))
    (fun i => Subtype.mk (l[i.val]'i.isLt) (List.getElem_mem i.isLt))
    (fun a => Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem a.property)))
    (fun i => Fin.ext (List.Nodup.idxOf_getElem hnd i.val i.isLt)))

/-- Constant-fiber Sigma cardinality: `HasCard (Sigma beta) (m * k)`. -/
theorem hasCard_sigma_const {alpha : Type} {beta : alpha -> Type} {m k : Nat}
    (ha : HasCard alpha m) (hb : forall a : alpha, HasCard (beta a) k) : HasCard (Sigma beta) (m * k) :=
  match ha with
  | Nonempty.intro ea =>
    let eb : forall a : alpha, Bij (beta a) (Fin k) := fun a => Classical.choice (hb a)
    have htr : forall {a1 a2 : alpha} (h : a1 = a2) (b : beta a2),
        Sigma.mk a1 ((eb a1).invFun ((eb a2).toFun b)) = Sigma.mk a2 b := fun h b => by subst h; simp [(eb _).left_inv]
    let es : Bij (Sigma beta) (Prod (Fin m) (Fin k)) :=
      Bij.mk (fun p => (ea.toFun p.1, (eb p.1).toFun p.2))
        (fun q => Sigma.mk (ea.invFun q.1) ((eb (ea.invFun q.1)).invFun q.2))
        (fun p => match p with | Sigma.mk a b => htr (ea.left_inv a) b)
        (fun q => Prod.ext (ea.right_inv q.1) ((eb (ea.invFun q.1)).right_inv q.2))
    Nonempty.intro (es.trans (bij_fin_prod m k))

/-- Sigma cardinality over a `Nodup` list: `HasCard (Sigma over l) ((l.map f).sum)`. -/
theorem hasCard_sigma_list {alpha : Type} [DecidableEq alpha] {beta : alpha -> Type} :
    forall (l : List alpha), l.Nodup -> forall (f : alpha -> Nat),
      (forall a, Membership.mem l a -> HasCard (beta a) (f a)) ->
      HasCard (Sigma (fun a : {x : alpha // Membership.mem l x} => beta a.val)) ((l.map f).sum)
  | [], _, _, _ => hasCard_empty (fun p => by cases p.1.property)
  | a :: tl, hnd, f, hf => by
    have hp := List.nodup_cons.mp hnd
    have htl := hasCard_sigma_list tl hp.2 f (fun x hx => hf x (List.mem_cons_of_mem a hx))
    have e : Bij (Sigma (fun u : {x : alpha // Membership.mem (a :: tl) x} => beta u.val))
        (Sum (beta a) (Sigma (fun u : {x : alpha // Membership.mem tl x} => beta u.val))) :=
      Bij.mk
        (fun p => if hxa : p.1.val = a then Sum.inl (Eq.mp (congrArg beta hxa) p.2)
          else Sum.inr (Sigma.mk (Subtype.mk p.1.val ((List.mem_cons.mp p.1.property).resolve_left hxa)) p.2))
        (fun | Sum.inl b => Sigma.mk (Subtype.mk a (List.mem_cons_self ..)) b
             | Sum.inr q => Sigma.mk (Subtype.mk q.1.val (List.mem_cons_of_mem a q.1.property)) q.2)
        (fun p => by
          cases p with
          | mk u b => cases u with
            | mk x hx => by_cases hxa : x = a; (subst hxa; simp); (simp [hxa]))
        (fun s => by cases s with | inl _ => simp | inr q =>
          have hne : Ne q.1.val a := fun heq => hp.1 (by rw [<- heq]; exact q.1.property); simp [hne])
    exact (hasCard_congr e).mpr (hasCard_sum (hf a (List.mem_cons_self ..)) htl)

/-- Witnessing an element of a type with cardinality `m` implies `1 <= m`. -/
theorem hasCard_pos_of_mem {alpha : Type} {m : Nat} (hc : HasCard alpha m) (a : alpha) : 1 <= m :=
  match hc with | Nonempty.intro e => Nat.lt_of_le_of_lt (Nat.zero_le _) (e.toFun a).isLt

/-- Binomial coefficient `choose n k` via Pascal's recurrence. -/
def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Factorial `n!`. -/
def fact : Nat -> Nat | 0 => 1 | n + 1 => (n + 1) * fact n

/-- `choose n k = 0` whenever `n < k`. -/
theorem choose_eq_zero_of_lt : forall {n k : Nat}, n < k -> choose n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
      unfold choose
      rw [choose_eq_zero_of_lt (by omega : n < k), choose_eq_zero_of_lt (by omega : n < k + 1)]
  | _, 0, h => by cases h

/-- `choose n n = 1`. -/
theorem choose_self : forall n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by unfold choose; rw [choose_self n, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

/-- `fact n` is strictly positive. -/
theorem fact_pos : forall n : Nat, 0 < fact n
  | 0 => Nat.one_pos | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

/-- Fundamental factorial identity: `choose n k * k! * (n - k)! = n!` for `k <= n`. -/
theorem choose_mul_fact : forall {n k : Nat}, k <= n -> choose n k * fact k * fact (n - k) = fact n
  | 0, 0, _ => rfl | 0, _ + 1, h => by omega
  | _ + 1, 0, _ => by simp [choose, fact]
  | n + 1, k + 1, h => by
    by_cases hkn : k = n
    . subst hkn; simp [choose_self, fact]
    . have ih1 := choose_mul_fact (n := n) (k := k) (by omega)
      have ih2 := choose_mul_fact (n := n) (k := k + 1) (by omega)
      have hsub : fact (n - k) = (n - k) * fact (n - (k + 1)) := by rw [show n - k = (n - (k + 1)) + 1 by omega]; rfl
      have ht1 : choose n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
        calc choose n k * fact (k + 1) * fact (n - k)
            = choose n k * ((k + 1) * fact k) * fact (n - k) := rfl
          _ = (k + 1) * (choose n k * fact k * fact (n - k)) := by
              rw [Nat.mul_left_comm (choose n k) (k + 1), Nat.mul_assoc (k + 1)]
          _ = (k + 1) * fact n := by rw [ih1]
      have ht2 : choose n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
        calc choose n (k + 1) * fact (k + 1) * fact (n - k)
              = (n - k) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by
              rw [hsub, Nat.mul_left_comm (choose n (k + 1) * fact (k + 1)) (n - k)]
          _ = (n - k) * fact n := by rw [ih2]
      calc choose (n + 1) (k + 1) * fact (k + 1) * fact ((n + 1) - (k + 1))
          = choose n k * fact (k + 1) * fact (n - k) +
              choose n (k + 1) * fact (k + 1) * fact (n - k) := by simp [choose, Nat.add_mul]
        _ = (k + 1 + (n - k)) * fact n := by rw [ht1, ht2, <- Nat.add_mul]
        _ = fact (n + 1) := by rw [show k + 1 + (n - k) = n + 1 by omega]; rfl

/-- Splitting `subsetCard` at coordinate `0` on `Fin (n + 1)`. -/
theorem subsetCard_succ {n : Nat} (S : Fin (n + 1) -> Bool) :
    subsetCard S = (if S 0 then 1 else 0) + subsetCard (fun i : Fin n => S i.succ) := by
  unfold subsetCard; rw [List.finRange_succ, List.filter_cons, List.filter_map]
  cases h0 : S 0 <;> simp [List.length_map, Function.comp_def] <;> omega

/-- Exact subset cardinality counting:
`k`-element subsets of `active` have cardinality `choose (subsetCard active) k`. -/
theorem hasCard_subsets_of_size : forall {n : Nat} (active : Fin n -> Bool) (k : Nat),
    HasCard {S : Fin n -> Bool //
      (forall v, S v = true -> active v = true) /\ subsetCard S = k}
      (choose (subsetCard active) k)
  | 0, active, k => by
    rw [show subsetCard active = 0 by unfold subsetCard; simp]
    cases k with
    | zero => exact Nonempty.intro (Bij.mk (fun _ => Fin.mk 0 Nat.one_pos)
        (fun _ => Subtype.mk (fun i => Fin.elim0 i) (And.intro (fun i => Fin.elim0 i) (by unfold subsetCard; simp)))
        (fun _ => Subtype.ext (funext fun i => Fin.elim0 i))
        (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm))
    | succ _ => exact hasCard_empty (fun s => by
        have h0 : subsetCard s.val = 0 := by unfold subsetCard; simp
        have h2 := s.property.2
        omega)
  | n + 1, active, k => by
    let actT : Fin n -> Bool := fun i => active i.succ
    have hact := subsetCard_succ active
    cases ha0 : active 0
    . rw [hact, ha0]; simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      have e : Bij {S : Fin (n + 1) -> Bool // (forall v, S v = true -> active v = true) /\ subsetCard S = k}
          {T : Fin n -> Bool // (forall v, T v = true -> actT v = true) /\ subsetCard T = k} :=
        Bij.mk (fun s => Subtype.mk (fun i => s.val i.succ) (And.intro (fun i hi => s.property.1 i.succ hi) (by
            have h0 : s.val 0 = false := by
              cases h : s.val 0; rfl; have := s.property.1 0 h; rw [ha0] at this; cases this
            have hs := subsetCard_succ s.val; rw [h0] at hs; simp at hs; rw [<- hs]; exact s.property.2)))
          (fun t => Subtype.mk (Fin.cases false t.val) (And.intro
            (fun v hv => by cases v using Fin.cases with | zero => cases hv | succ i => exact t.property.1 i hv)
            (by have hs := subsetCard_succ (Fin.cases false t.val); simp at hs; rw [hs]; exact t.property.2)))
          (fun s => Subtype.ext (funext fun v => by cases v using Fin.cases with
            | zero => dsimp; cases h : s.val 0; rfl; have := s.property.1 0 h; rw [ha0] at this; cases this
            | succ _ => rfl)) (fun _ => rfl)
      exact (hasCard_congr e).mpr (hasCard_subsets_of_size actT k)
    . rw [hact, ha0]; simp only [ite_true]
      cases k with
      | zero =>
        have e : Bij {S : Fin (n + 1) -> Bool // (forall v, S v = true -> active v = true) /\ subsetCard S = 0}
            {T : Fin n -> Bool // (forall v, T v = true -> actT v = true) /\ subsetCard T = 0} :=
          Bij.mk (fun s => Subtype.mk (fun i => s.val i.succ) (And.intro (fun i hi => s.property.1 i.succ hi)
              (by
                have hs := subsetCard_succ s.val; have h2 := s.property.2
                cases h : s.val 0 <;> simp [h] at hs <;> omega)))
            (fun t => Subtype.mk (Fin.cases false t.val) (And.intro
              (fun v hv => by cases v using Fin.cases with | zero => cases hv | succ i => exact t.property.1 i hv)
              (by have hs := subsetCard_succ (Fin.cases false t.val); simp at hs; rw [hs]; exact t.property.2)))
            (fun s => Subtype.ext (funext fun v => by cases v using Fin.cases with
              | zero =>
                dsimp; have hs := subsetCard_succ s.val; have h2 := s.property.2
                cases h : s.val 0
                . rfl
                . simp [h] at hs; omega
              | succ _ => rfl)) (fun _ => rfl)
        simpa [choose] using (hasCard_congr e).mpr (hasCard_subsets_of_size actT 0)
      | succ k' =>
        have e : Bij {S : Fin (n + 1) -> Bool // (forall v, S v = true -> active v = true) /\ subsetCard S = k' + 1}
            (Sum {T : Fin n -> Bool // (forall v, T v = true -> actT v = true) /\ subsetCard T = k'}
                 {T : Fin n -> Bool // (forall v, T v = true -> actT v = true) /\ subsetCard T = k' + 1}) :=
          Bij.mk
            (fun s => if h0 : s.val 0 = true then
                Sum.inl (Subtype.mk (fun i => s.val i.succ) (And.intro (fun i hi => s.property.1 i.succ hi)
                  (by have hs := subsetCard_succ s.val; simp [h0] at hs; have := s.property.2; omega)))
              else
                Sum.inr (Subtype.mk (fun i => s.val i.succ) (And.intro (fun i hi => s.property.1 i.succ hi)
                  (by have h0f : s.val 0 = false := by cases h : s.val 0 <;> simp_all
                      have hs := subsetCard_succ s.val; simp [h0f] at hs; have := s.property.2; omega))))
            (fun | Sum.inl t => Subtype.mk (Fin.cases true t.val) (And.intro
                     (fun v hv => by
                       cases v using Fin.cases with
                       | zero => exact ha0
                       | succ i => exact t.property.1 i hv)
                     (by
                       have hs := subsetCard_succ (Fin.cases true t.val)
                       simp at hs; rw [hs, t.property.2]; omega))
                 | Sum.inr t => Subtype.mk (Fin.cases false t.val) (And.intro
                     (fun v hv => by
                       cases v using Fin.cases with
                       | zero => cases hv
                       | succ i => exact t.property.1 i hv)
                     (by
                       have hs := subsetCard_succ (Fin.cases false t.val)
                       simp at hs; rw [hs, t.property.2])))
            (fun s => Subtype.ext (funext fun v => by
              by_cases h0 : s.val 0 = true
              . simp only [h0, dite_true]; cases v using Fin.cases with | zero => exact h0.symm | succ _ => rfl
              . have h0f : s.val 0 = false := by cases h : s.val 0 <;> simp_all
                simp only [h0]; cases v using Fin.cases with | zero => exact h0f.symm | succ _ => rfl))
            (fun r => by cases r with | inl t => simp | inr t => simp)
        rw [show choose (1 + subsetCard actT) (k' + 1) =
              choose (subsetCard actT) k' + choose (subsetCard actT) (k' + 1) by
            rw [Nat.add_comm]; rfl]
        exact (hasCard_congr e).mpr
          (hasCard_sum (hasCard_subsets_of_size actT k') (hasCard_subsets_of_size actT (k' + 1)))

/-- Multinomial coefficient `m! / (k_1! * ... * k_r!)`. -/
def multinomial : Nat -> List Nat -> Nat | _, [] => 1 | m, k :: ks => choose m k * multinomial (m - k) ks

/-- Product of factorials `k_1! * ... * k_r!`. -/
def prodFact : List Nat -> Nat | [] => 1 | k :: ks => fact k * prodFact ks

/-- `prodFact ks` is strictly positive. -/
theorem prodFact_pos : forall ks : List Nat, 0 < prodFact ks
  | [] => Nat.one_pos | k :: ks => Nat.mul_pos (fact_pos k) (prodFact_pos ks)

/-- Multinomial-factorial identity: `multinomial m ks * prodFact ks = fact m` when `ks.sum = m`. -/
theorem multinomial_mul_prodFact :
    forall (ks : List Nat) (m : Nat), ks.sum = m -> multinomial m ks * prodFact ks = fact m
  | [], m, h => by simp at h; subst h; rfl
  | k :: ks, m, h => by
    simp only [List.sum_cons] at h
    calc multinomial m (k :: ks) * prodFact (k :: ks)
        = (choose m k * multinomial (m - k) ks) * (fact k * prodFact ks) := rfl
      _ = choose m k * fact k * (multinomial (m - k) ks * prodFact ks) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (multinomial (m - k) ks) (fact k), <- Nat.mul_assoc]
      _ = choose m k * fact k * fact (m - k) := by rw [multinomial_mul_prodFact ks (m - k) (by omega)]
      _ = fact m := choose_mul_fact (by omega)

/-- Ordered disjoint partition of `active` into subsets of sizes `ks`. -/
inductive ValidSupportPartitionOn {n : Nat} : (Fin n -> Bool) -> List Nat -> List (Fin n -> Bool) -> Prop where
  -- Empty partition on an empty active subset.
  | nil (active : Fin n -> Bool) : (forall v, active v = false) -> ValidSupportPartitionOn active [] []
  -- Peel one subset `S` of size `k` from `active`, partitioning the complement by `ks`.
  | cons (active : Fin n -> Bool) (k : Nat) (ks : List Nat) (S : Fin n -> Bool) (Ss : List (Fin n -> Bool)) :
      (forall v, S v = true -> active v = true) -> subsetCard S = k ->
      ValidSupportPartitionOn (fun v => active v && !S v) ks Ss ->
      ValidSupportPartitionOn active (k :: ks) (S :: Ss)

/-- Exact multinomial counting: ordered partitions of `active` with block sizes `ks`
have cardinality `multinomial (subsetCard active) ks`. -/
theorem hasCard_validSupportPartitionOn {n : Nat} :
    forall (ks : List Nat) (active : Fin n -> Bool), ks.sum = subsetCard active ->
      HasCard {Ss : List (Fin n -> Bool) // ValidSupportPartitionOn active ks Ss} (multinomial (subsetCard active) ks)
  | [], active, h => Nonempty.intro (Bij.mk (fun _ => Fin.mk 0 Nat.one_pos)
      (fun _ => Subtype.mk [] (ValidSupportPartitionOn.nil active
        ((subsetCard_eq_zero_iff active).mp (by simpa using h.symm))))
      (fun s => by cases s with | mk _ prop => cases prop; rfl)
      (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm))
  | k :: ks, active, h => by
    simp only [List.sum_cons] at h
    let Base := {S : Fin n -> Bool // (forall v, S v = true -> active v = true) /\ subsetCard S = k}
    let Fib (s : Base) := {Ss : List (Fin n -> Bool) // ValidSupportPartitionOn (fun v => active v && !s.val v) ks Ss}
    have e : Bij {Ss : List (Fin n -> Bool) // ValidSupportPartitionOn active (k :: ks) Ss} (Sigma Fib) :=
      Bij.mk (fun p => match hp : p.val with
          | [] => False.elim (by have := p.property; rw [hp] at this; cases this)
          | S :: Ss =>
            Sigma.mk (Subtype.mk S (And.intro
              (by have h1 := p.property; rw [hp] at h1; cases h1 with | cons _ _ _ _ _ hsub _ _ => exact hsub)
              (by have h1 := p.property; rw [hp] at h1; cases h1 with | cons _ _ _ _ _ _ hcard _ => exact hcard)))
              (Subtype.mk Ss (by
                have h1 := p.property; rw [hp] at h1
                cases h1 with | cons _ _ _ _ _ _ _ hrest => exact hrest)))
        (fun q => Subtype.mk (q.1.val :: q.2.val)
          (ValidSupportPartitionOn.cons active k ks q.1.val q.2.val q.1.property.1 q.1.property.2 q.2.property))
        (fun p => by cases p with | mk val prop => cases val with | nil => cases prop | cons _ _ => rfl)
        (fun q => by cases q with | mk s r => cases s; cases r; rfl)
    have hfib : forall s : Base, HasCard (Fib s) (multinomial (subsetCard active - k) ks) := fun s => by
      have hcomp : subsetCard (fun v => active v && !s.val v) = subsetCard active - k := by
        have hadd := subsetCard_sub_add s.val active s.property.1; rw [s.property.2] at hadd; omega
      have hc := hasCard_validSupportPartitionOn ks (fun v => active v && !s.val v) (by omega); rwa [hcomp] at hc
    exact (hasCard_congr e).mpr (hasCard_sigma_const (hasCard_subsets_of_size active k) hfib)

/-- Number of canalizing-input assignments to a size-`k` layer yielding `t` symmetry classes. -/
def layerColorCount (k t : Nat) : Nat := if t == 1 then 2 else if t == 2 then 2 ^ k - 2 else 0

/-- Equivalence between `layerColorCount k t` and the Theorem 4.14 closed form `(t - 1) * (2^k - 2) + 1 - (-1)^t`. -/
theorem layerColorCount_eq_paper_formula {k t : Nat} (hk : 1 <= k) (ht : t = 1 \/ t = 2) :
    ((t : Int) - 1) * ((2 ^ k : Int) - 2) + 1 - (-1 : Int) ^ t = (layerColorCount k t : Int) := by
  cases ht with
  | inl h1 => subst h1; simp [layerColorCount]
  | inr h2 =>
    subst h2
    have hge2 : 2 <= 2 ^ k := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hk
    dsimp [layerColorCount]
    have hsub : ((2 ^ k - 2 : Nat) : Int) = ((2 ^ k : Nat) : Int) - 2 := Int.ofNat_sub hge2
    have hpow : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := Int.natCast_pow 2 k
    rw [hsub, hpow]; omega

/-- Product of `layerColorCount k_i t_i` along paired lists `ks` and `ts`. -/
def prodLayerColorCount : List Nat -> List Nat -> Nat
  | [], [] => 1 | k :: ks, t :: ts => layerColorCount k t * prodLayerColorCount ks ts | _, _ => 0

/-- Constant-input layer assigning canalizing input `a` to every variable in `S`. -/
def constLayer {n : Nat} (S : Fin n -> Bool) (a : Bool) : Layer n := fun v => if S v then some a else none

/-- Total number of canalizing-input assignments on a fixed support `S` is `2 ^ (subsetCard S)`. -/
theorem hasCard_layer_all_colorings : forall {n : Nat} (S : Fin n -> Bool),
    HasCard {L : Layer n // layerSupport L = S} (2 ^ subsetCard S)
  | 0, S => by
    rw [show subsetCard S = 0 by unfold subsetCard; simp]
    exact Nonempty.intro (Bij.mk (fun _ => Fin.mk 0 Nat.one_pos)
      (fun _ => Subtype.mk (fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i))
      (fun _ => Subtype.ext (funext fun i => Fin.elim0 i))
      (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm))
  | n + 1, S => by
    let ST : Fin n -> Bool := fun i => S i.succ
    have hS := subsetCard_succ S
    cases h0 : S 0
    . rw [hS, h0]; simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      have e : Bij {L : Layer (n + 1) // layerSupport L = S} {M : Layer n // layerSupport M = ST} :=
        Bij.mk (fun l => Subtype.mk (fun i => l.val i.succ) (funext fun i => congrFun l.property i.succ))
          (fun m => Subtype.mk (Fin.cases none m.val) (funext fun v => by
            cases v using Fin.cases with | zero => simp [layerSupport, h0] | succ i => exact congrFun m.property i))
          (fun l => Subtype.ext (funext fun v => by cases v using Fin.cases with
            | zero =>
                have hL0 := congrFun l.property 0; simp [layerSupport, h0] at hL0
                cases h : l.val 0 <;> simp [h] at hL0 |-
            | succ _ => rfl)) (fun _ => rfl)
      exact (hasCard_congr e).mpr (hasCard_layer_all_colorings ST)
    . rw [hS, h0]; simp only [ite_true]
      have e : Bij {L : Layer (n + 1) // layerSupport L = S} (Prod Bool {M : Layer n // layerSupport M = ST}) :=
        Bij.mk (fun l => (match l.val 0 with | some a => a | none => false,
            Subtype.mk (fun i => l.val i.succ) (funext fun i => congrFun l.property i.succ)))
          (fun p => Subtype.mk (Fin.cases (some p.1) p.2.val) (funext fun v => by
            cases v using Fin.cases with | zero => simp [layerSupport, h0] | succ i => exact congrFun p.2.property i))
          (fun l => Subtype.ext (funext fun v => by cases v using Fin.cases with
            | zero =>
                have hL0 := congrFun l.property 0; simp [layerSupport, h0] at hL0
                cases h : l.val 0 <;> simp [h] at hL0 |-
            | succ _ => rfl)) (fun _ => Prod.ext rfl rfl)
      rw [show 2 ^ (1 + subsetCard ST) = 2 * 2 ^ subsetCard ST by rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]]
      exact (hasCard_congr e).mpr (hasCard_prod hasCard_bool (hasCard_layer_all_colorings ST))

/-- Exact coloring count on a nonempty support `S` for `t = 1` (`2`) or `t = 2` (`2^k - 2`). -/
theorem hasCard_layer_colorings {n : Nat} (S : Fin n -> Bool) (hpos : 1 <= subsetCard S)
    {t : Nat} (ht : t = 1 \/ t = 2) :
    HasCard {L : Layer n // layerSupport L = S /\ layerSymClasses L = t} (layerColorCount (subsetCard S) t) := by
  have h1 : HasCard {L : Layer n // layerSupport L = S /\ layerHasTwoInputs L = false} 2 :=
    match (subsetCard_pos_iff S).mp hpos with
    | Exists.intro v0 hv0 => by
      have hconst_no : forall a : Bool, layerHasInput (constLayer S a) (!a) = false := fun a => by
        cases h : layerHasInput (constLayer S a) (!a)
        . rfl
        . match (layerHasInput_eq_true_iff _ _).mp h with
          | Exists.intro v hv => cases hS : S v <;> cases a <;> simp [constLayer, hS] at hv
      have e : Bij {L : Layer n // layerSupport L = S /\ layerHasTwoInputs L = false} Bool :=
        Bij.mk (fun l => match l.val v0 with | some a => a | none => false)
          (fun a => Subtype.mk (constLayer S a) (And.intro
            (funext fun v => by cases h : S v <;> simp [layerSupport, constLayer, h])
            (by unfold layerHasTwoInputs; cases a with
              | false => have h : layerHasInput (constLayer S false) true = false := hconst_no false; simp [h]
              | true => have h : layerHasInput (constLayer S true) false = false := hconst_no true; simp [h])))
          (fun l => Subtype.ext (funext fun v => by
            have hv0s : (l.val v0).isSome = true := by simpa [layerSupport, hv0] using congrFun l.property.1 v0
            cases hL0 : l.val v0 with
            | none => simp [hL0] at hv0s
            | some a0 =>
              have hSv := congrFun l.property.1 v
              cases hS : S v
              . simp [constLayer, hS]; cases hLv : l.val v <;> simp [layerSupport, hLv, hS] at hSv |-
              . simp only [constLayer, hS, ite_true]
                cases hLv : l.val v with
                | none => simp [layerSupport, hLv, hS] at hSv
                | some av =>
                  by_cases heq : av = a0
                  . rw [heq]
                  . exfalso
                    have hf : layerHasInput l.val false = true := (layerHasInput_eq_true_iff l.val false).mpr (by
                      cases a0 <;> cases av
                      . exact False.elim (heq rfl)
                      . exact Exists.intro v0 hL0
                      . exact Exists.intro v hLv
                      . exact False.elim (heq rfl))
                    have ht' : layerHasInput l.val true = true := (layerHasInput_eq_true_iff l.val true).mpr (by
                      cases a0 <;> cases av
                      . exact False.elim (heq rfl)
                      . exact Exists.intro v hLv
                      . exact Exists.intro v0 hL0
                      . exact False.elim (heq rfl))
                    have h2 := l.property.2; simp [layerHasTwoInputs, hf, ht'] at h2))
          (fun a => by simp [constLayer, hv0])
      exact (hasCard_congr e).mpr hasCard_bool
  cases ht with
  | inl ht1 =>
    subst ht1; simp only [layerColorCount, beq_self_eq_true, ite_true]
    exact (hasCard_congr (bij_subtype_iff fun L => Iff.intro
      (fun p => And.intro p.1 (by unfold layerSymClasses at p; cases h : layerHasTwoInputs L <;> simp [h] at p |-))
      (fun p => And.intro p.1 (by simp [layerSymClasses, p.2])))).mpr h1
  | inr ht2 =>
    subst ht2; dsimp [layerColorCount]
    have hsplit : Bij {L : Layer n // layerSupport L = S}
        (Sum {L : Layer n // layerSupport L = S /\ layerHasTwoInputs L = false}
             {L : Layer n // layerSupport L = S /\ layerHasTwoInputs L = true}) :=
      Bij.mk (fun l => if h2 : layerHasTwoInputs l.val = true then Sum.inr (Subtype.mk l.val (And.intro l.property h2))
          else Sum.inl (Subtype.mk l.val (And.intro l.property (by cases h : layerHasTwoInputs l.val <;> simp_all))))
        (fun | Sum.inl l => Subtype.mk l.val l.property.1 | Sum.inr l => Subtype.mk l.val l.property.1)
        (fun l => by by_cases h2 : layerHasTwoInputs l.val = true <;> simp [h2])
        (fun r => by cases r with | inl l => simp [l.property.2] | inr l => simp [l.property.2])
    have hall := (hasCard_congr hsplit).mp (hasCard_layer_all_colorings S)
    have hge2 : 2 <= 2 ^ subsetCard S := by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hpos
    rw [<- Nat.add_sub_of_le hge2] at hall
    exact (hasCard_congr (bij_subtype_iff fun L => Iff.intro
      (fun p => And.intro p.1 (by unfold layerSymClasses at p; cases h : layerHasTwoInputs L <;> simp [h] at p |-))
      (fun p => And.intro p.1 (by simp [layerSymClasses, p.2])))).mpr (hasCard_sum_cancel_left hall h1)

/-- Predicate stating `ts` is a valid symmetry-class decomposition for layer sizes `ks`: `1 <= t_i <= min 2 k_i`. -/
inductive ValidSymDecomp : List Nat -> List Nat -> Prop where
  -- Empty decomposition.
  | nil : ValidSymDecomp [] []
  -- Cons one layer of size `k` contributing `t` classes (`1 <= t <= min 2 k`).
  | cons {k t : Nat} {ks ts : List Nat} :
      1 <= t -> t <= min 2 k -> ValidSymDecomp ks ts -> ValidSymDecomp (k :: ks) (t :: ts)

/-- Exact layer-list coloring cardinality for fixed support partition `Ss` and class counts `ts`. -/
theorem hasCard_layers_for_partition {n : Nat} :
    forall {active : Fin n -> Bool} {ks ts : List Nat} {Ss : List (Fin n -> Bool)},
      ValidSupportPartitionOn active ks Ss -> ValidSymDecomp ks ts ->
      HasCard {layers : List (Layer n) // layers.map layerSupport = Ss /\ layers.map layerSymClasses = ts}
        (prodLayerColorCount ks ts)
  | _, [], [], [], _, ValidSymDecomp.nil => Nonempty.intro (Bij.mk (fun _ => Fin.mk 0 Nat.one_pos)
      (fun _ => Subtype.mk [] (And.intro rfl rfl))
      (fun s => Subtype.ext (by cases h : s.val; rfl; have := s.property.1; simp [h] at this))
      (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm))
  | _, k :: ks, t :: ts, S :: Ss,
    ValidSupportPartitionOn.cons _ _ _ _ _ _ hcard hrest, ValidSymDecomp.cons ht1 ht2 hts => by
    have hhead := hasCard_layer_colorings S (by omega) (by omega : t = 1 \/ t = 2); rw [hcard] at hhead
    have e : Bij {layers : List (Layer n) // layers.map layerSupport = S :: Ss /\ layers.map layerSymClasses = t :: ts}
        (Prod {L : Layer n // layerSupport L = S /\ layerSymClasses L = t}
              {ls : List (Layer n) // ls.map layerSupport = Ss /\ ls.map layerSymClasses = ts}) :=
      Bij.mk (fun p => match hp : p.val with
          | [] => False.elim (by have h := p.property.1; rw [hp] at h; cases h)
          | L :: ls =>
            (Subtype.mk L (And.intro (by have h := p.property.1; rw [hp] at h; exact (List.cons.inj h).1)
              (by have h := p.property.2; rw [hp] at h; exact (List.cons.inj h).1)),
             Subtype.mk ls (And.intro (by have h := p.property.1; rw [hp] at h; exact (List.cons.inj h).2)
              (by have h := p.property.2; rw [hp] at h; exact (List.cons.inj h).2))))
        (fun q => Subtype.mk (q.1.val :: q.2.val)
          (And.intro (by simp [q.1.property.1, q.2.property.1]) (by simp [q.1.property.2, q.2.property.2])))
        (fun p => by cases p with | mk val prop => cases val with | nil => cases prop.1 | cons _ _ => rfl)
        (fun q => by cases q with | mk a b => cases a; cases b; rfl)
    exact (hasCard_congr e).mpr (hasCard_prod hhead (hasCard_layers_for_partition hrest hts))

/-- Total layer-list coloring cardinality for a fixed support partition `Ss` (unconstrained symmetry): `2 ^ ks.sum`. -/
theorem hasCard_layers_all_for_partition {n : Nat} :
    forall {active : Fin n -> Bool} {ks : List Nat} {Ss : List (Fin n -> Bool)},
      ValidSupportPartitionOn active ks Ss ->
      HasCard {layers : List (Layer n) // layers.map layerSupport = Ss} (2 ^ ks.sum)
  | _, [], [], _ => Nonempty.intro (Bij.mk (fun _ => Fin.mk 0 Nat.one_pos) (fun _ => Subtype.mk [] rfl)
      (fun s => Subtype.ext (by cases h : s.val; rfl; have := s.property; simp [h] at this))
      (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm))
  | _, k :: ks, S :: Ss, ValidSupportPartitionOn.cons _ _ _ _ _ _ hcard hrest => by
    have hhead := hasCard_layer_all_colorings S; rw [hcard] at hhead
    have e : Bij {layers : List (Layer n) // layers.map layerSupport = S :: Ss}
        (Prod {L : Layer n // layerSupport L = S} {ls : List (Layer n) // ls.map layerSupport = Ss}) :=
      Bij.mk (fun p => match hp : p.val with
          | [] => False.elim (by have h := p.property; rw [hp] at h; cases h)
          | L :: ls =>
            (Subtype.mk L (by have h := p.property; rw [hp] at h; exact (List.cons.inj h).1),
             Subtype.mk ls (by have h := p.property; rw [hp] at h; exact (List.cons.inj h).2)))
        (fun q => Subtype.mk (q.1.val :: q.2.val) (by simp [q.1.property, q.2.property]))
        (fun p => by cases p with | mk val prop => cases val with | nil => cases prop | cons _ _ => rfl)
        (fun q => by cases q with | mk a b => cases a; cases b; rfl)
    have hp := hasCard_prod hhead (hasCard_layers_all_for_partition hrest); rw [<- Nat.pow_add] at hp
    exact (hasCard_congr e).mpr hp


end PNP.LiIZ21SymmetryAndCombinatoricsCore
