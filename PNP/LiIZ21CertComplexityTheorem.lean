/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LiIZ21NestedCanalizingCore

/-!
# Certificate Complexity and Sensitivity of Nested Canalizing Functions

This module formalizes Section 3 of:
- Yuan Li, Frank Ingram, and Huaming Zhang,
  *"Certificate complexity and symmetry of nested canalizing functions"*,
  *Discrete Mathematics & Theoretical Computer Science (DMTCS)*, Vol. 23:3, Article 12 (2021),
  `doi:10.46298/dmtcs.6191` (`arXiv:2001.09094v6`).

## Contents

1. **Sensitivity and Certificate Complexity Foundations (Section 1, Defs. 3.1-3.3):**
   - `listMax`, `listMin`, `sensAt`, `sens`, `sensVal`, `AgreesOn`, `IsCert`, `isCertBool`,
     `certAt`, `cert`, `certVal`, `cert_eq_max_certVal`, and the universal sensitivity lower bound
     `sensAt_le_certAt` / `sens_le_cert`.
2. **Lemma 3.5 (Repaired), Example 3.4, Negative Control NC6, and Lemma 3.6 (Section 2):**
   - Repaired permutation invariance `certAt (permuteFun f sigma) (permuteWord alpha sigma.symm) = certAt f alpha`,
     input XOR shift invariance, output negation duality (`lem3_5_invariance`),
   - Complete Table 1 verification for `Example 3.4` (`ex3_4_table1`, `ex3_4_g_cert`),
   - Negative control `NC6` (`nc6_lem3_5_slip_refuted`) refuting the paper's proof-step slip
     `C(f, alpha) = C(g, alpha)` at `alpha = (0, 0, 1)`, `sigma = (1 3)`,
   - Single-layer monomial complexity `lem3_6_monomial`.
3. **Theorem 3.7 (Both `C_0` and `C_1`) and Corollary 3.8 (`s(f) = C(f)`) (Section 3):**
   - Explicit formulas `oddPosSum`, `evenPosSum`, `c0Formula`, `c1Formula`, `cMaxFormula`,
   - Constructive inductive upper bounds on `certVal` for both `b` and `!b`,
   - Matching constructive sensitivity witnesses at `allNonCanWord` and `flipBit allNonCanWord w`,
   - `thm3_7_c0`, `thm3_7_c1`, `thm3_7_standard`, and inline zero-black-box `cor3_8_cert_and_sens`.
-/

set_option autoImplicit false

namespace PNP.LiIZ21CertComplexityTheorem

open PNP.LiIZ21NestedCanalizingCore

/-! ## Section 1: Sensitivity and Certificate Complexity (Defs. 3.1-3.3) -/

/-- Maximum element of a list of natural numbers (returning `0` on the empty list). -/
def listMax : List Nat -> Nat
  | [] => 0
  | a :: tl => max a (listMax tl)

/-- Every member of a list is bounded above by `listMax`. -/
theorem le_listMax_of_mem : forall {l : List Nat} {x : Nat}, Membership.mem l x -> x <= listMax l
  | [], _, h => by cases h
  | a :: tl, x, h => by
    cases List.mem_cons.mp h with
    | inl heq => rw [heq]; exact Nat.le_max_left a (listMax tl)
    | inr htl => exact Nat.le_trans (le_listMax_of_mem htl) (Nat.le_max_right a (listMax tl))

/-- `listMax l <= m` iff every element of `l` is `<= m`. -/
theorem listMax_le_iff : forall (l : List Nat) (m : Nat),
    listMax l <= m <-> forall x, Membership.mem l x -> x <= m
  | [], m => Iff.intro (fun _ _ h => by cases h) (fun _ => Nat.zero_le m)
  | a :: tl, m => by
    have ih := listMax_le_iff tl m
    constructor
    . intro h x hx
      have ha : a <= m := Nat.le_trans (Nat.le_max_left a (listMax tl)) h
      have htl : listMax tl <= m := Nat.le_trans (Nat.le_max_right a (listMax tl)) h
      cases List.mem_cons.mp hx with
      | inl heq => subst heq; exact ha
      | inr hmem => exact ih.mp htl x hmem
    . intro h
      have ha : a <= m := h a (List.mem_cons_self ..)
      have htl : listMax tl <= m := ih.mpr (fun x hx => h x (List.mem_cons_of_mem a hx))
      unfold listMax
      omega

/-- Any nonempty list attains its `listMax`. -/
theorem mem_listMax_of_nonempty : forall {l : List Nat}, Ne l [] -> Membership.mem l (listMax l)
  | [], h => False.elim (h rfl)
  | [a], _ => by simp [listMax]
  | a :: b :: tl, _ => by
    have ih := mem_listMax_of_nonempty (l := b :: tl) (List.cons_ne_nil _ _)
    unfold listMax
    by_cases h : a <= listMax (b :: tl)
    . have hm : max a (listMax (b :: tl)) = listMax (b :: tl) := by omega
      rw [hm]; exact List.mem_cons_of_mem a ih
    . have hm : max a (listMax (b :: tl)) = a := by omega
      rw [hm]; exact List.mem_cons_self ..

/-- Minimum element of a list of natural numbers (returning `dflt` on the empty list). -/
def listMin (dflt : Nat) : List Nat -> Nat
  | [] => dflt
  | [a] => a
  | a :: b :: tl => min a (listMin dflt (b :: tl))

/-- `listMin dflt l` is bounded above by every member of `l`. -/
theorem listMin_le_of_mem (dflt : Nat) :
    forall {l : List Nat} {x : Nat}, Membership.mem l x -> listMin dflt l <= x
  | [], _, h => by cases h
  | [a], x, h => by simp at h; subst h; exact Nat.le_refl _
  | a :: b :: tl, x, h => by
    cases List.mem_cons.mp h with
    | inl heq => subst heq; unfold listMin; omega
    | inr htl =>
      have ih := listMin_le_of_mem dflt htl
      unfold listMin; omega

/-- Any nonempty list attains its `listMin`. -/
theorem mem_listMin_of_nonempty (dflt : Nat) :
    forall {l : List Nat}, Ne l [] -> Membership.mem l (listMin dflt l)
  | [], h => False.elim (h rfl)
  | [a], _ => by simp [listMin]
  | a :: b :: tl, _ => by
    have ih := mem_listMin_of_nonempty dflt (l := b :: tl) (List.cons_ne_nil _ _)
    unfold listMin
    by_cases h : a <= listMin dflt (b :: tl)
    . have hm : min a (listMin dflt (b :: tl)) = a := by omega
      rw [hm]; exact List.mem_cons_self ..
    . have hm : min a (listMin dflt (b :: tl)) = listMin dflt (b :: tl) := by omega
      rw [hm]; exact List.mem_cons_of_mem a ih

/-- For a nonempty list `l`, `m <= listMin dflt l` iff `m <= x` for every `x` in `l`. -/
theorem le_listMin_iff (dflt : Nat) {l : List Nat} (hne : Ne l []) (m : Nat) :
    m <= listMin dflt l <-> forall x, Membership.mem l x -> m <= x :=
  Iff.intro
    (fun h _ hx => Nat.le_trans h (listMin_le_of_mem dflt hx))
    (fun h => h (listMin dflt l) (mem_listMin_of_nonempty dflt hne))

/-- Sensitivity `s(f, x)` of `f` at `x`: number of indices `i` with `f(x^i) != f(x)` (Def. 3.1). -/
def sensAt {n : Nat} (f : BoolFun n) (x : Word n) : Nat :=
  subsetCard (fun i => f (flipBit x i) != f x)

/-- Sensitivity `s(f) = max_x s(f, x)` of a Boolean function `f` (Definition 3.1). -/
def sens {n : Nat} (f : BoolFun n) : Nat :=
  listMax ((allWords n).map (sensAt f))

/-- `b`-sensitivity `s_b(f) = max { s(f, x) | f(x) = b }` of a Boolean function `f`. -/
def sensVal {n : Nat} (f : BoolFun n) (b : Bool) : Nat :=
  listMax (((allWords n).filter (fun x => f x == b)).map (sensAt f))

/-- `sensAt f x <= sens f` for every input word `x`. -/
theorem sensAt_le_sens {n : Nat} (f : BoolFun n) (x : Word n) : sensAt f x <= sens f :=
  le_listMax_of_mem (List.mem_map.mpr (Exists.intro x (And.intro (mem_allWords x) rfl)))

/-- `sens f <= m` iff `sensAt f x <= m` for all `x`. -/
theorem sens_le_iff {n : Nat} (f : BoolFun n) (m : Nat) :
    sens f <= m <-> forall x, sensAt f x <= m := by
  unfold sens
  rw [listMax_le_iff]
  constructor
  . intro h x; exact h (sensAt f x) (List.mem_map.mpr (Exists.intro x (And.intro (mem_allWords x) rfl)))
  . intro h v hv
    match List.mem_map.mp hv with
    | Exists.intro x (And.intro _ hxv) => rw [<- hxv]; exact h x

/-- If `f x = b`, then `sensAt f x <= sensVal f b`. -/
theorem sensAt_le_sensVal {n : Nat} (f : BoolFun n) (b : Bool) {x : Word n} (hfx : f x = b) :
    sensAt f x <= sensVal f b :=
  le_listMax_of_mem (List.mem_map.mpr (Exists.intro x (And.intro
    (List.mem_filter.mpr (And.intro (mem_allWords x) (by simp [hfx]))) rfl)))

/-- `sensVal f b <= sens f` for either output value `b`. -/
theorem sensVal_le_sens {n : Nat} (f : BoolFun n) (b : Bool) : sensVal f b <= sens f := by
  unfold sensVal
  apply (listMax_le_iff _ _).mpr
  intro v hv
  match List.mem_map.mp hv with
  | Exists.intro x (And.intro _ hxv) => rw [<- hxv]; exact sensAt_le_sens f x

/-- Two words `x` and `y` agree on every coordinate in subset `S`. -/
def AgreesOn {n : Nat} (S : Fin n -> Bool) (x y : Word n) : Prop :=
  forall i, S i = true -> y i = x i

/-- `S` is a certificate of `f` on `alpha` if fixing coordinates in `S` forces `f = f alpha` (Def. 3.2). -/
def IsCert {n : Nat} (f : BoolFun n) (alpha : Word n) (S : Fin n -> Bool) : Prop :=
  forall y : Word n, AgreesOn S alpha y -> f y = f alpha

/-- Computable Boolean verifier for `IsCert f alpha S`. -/
def isCertBool {n : Nat} (f : BoolFun n) (alpha : Word n) (S : Fin n -> Bool) : Bool :=
  (allWords n).all (fun y =>
    !((List.finRange n).all (fun i => !S i || (y i == alpha i))) || (f y == f alpha))

/-- Soundness and completeness of `isCertBool` with respect to `IsCert`. -/
theorem isCertBool_eq_true_iff {n : Nat} (f : BoolFun n) (alpha : Word n) (S : Fin n -> Bool) :
    isCertBool f alpha S = true <-> IsCert f alpha S := by
  unfold isCertBool IsCert AgreesOn
  rw [List.all_eq_true]
  constructor
  . intro h y hagr
    have hy := h y (mem_allWords y)
    have hall : (List.finRange n).all (fun i => !S i || (y i == alpha i)) = true := by
      rw [List.all_eq_true]
      intro i _
      cases hSi : S i
      . rfl
      . simp [hagr i hSi]
    rw [hall] at hy
    simpa using hy
  . intro h y _
    by_cases hall : (List.finRange n).all (fun i => !S i || (y i == alpha i)) = true
    . have hagr : forall i, S i = true -> y i = alpha i := fun i hSi => by
        have hi := (List.all_eq_true.mp hall) i (List.mem_finRange i)
        simp [hSi] at hi; exact hi
      have hfy := h y hagr
      simp [hall, hfy]
    . have hf : (List.finRange n).all (fun i => !S i || (y i == alpha i)) = false := by
        cases h1 : (List.finRange n).all (fun i => !S i || (y i == alpha i))
        . rfl
        . exact False.elim (hall h1)
      simp [hf]

/-- The full variable set `fun _ => true` is always a certificate of `f` on `alpha`. -/
theorem isCert_all {n : Nat} (f : BoolFun n) (alpha : Word n) :
    IsCert f alpha (fun _ => true) := fun y hagr => by
  have hy : y = alpha := funext fun i => hagr i rfl
  rw [hy]

/-- The list of certificates of `f` on `alpha` is always nonempty. -/
private theorem certList_nonempty {n : Nat} (f : BoolFun n) (alpha : Word n) :
    Ne (((allWords n).filter (isCertBool f alpha)).map subsetCard) [] := fun h => by
  have hmem : Membership.mem (((allWords n).filter (isCertBool f alpha)).map subsetCard)
      (subsetCard (fun _ : Fin n => true)) :=
    List.mem_map.mpr (Exists.intro (fun _ => true) (And.intro
      (List.mem_filter.mpr (And.intro (mem_allWords _)
        ((isCertBool_eq_true_iff f alpha _).mpr (isCert_all f alpha)))) rfl))
  rw [h] at hmem; cases hmem

/-- Certificate complexity `C(f, alpha)` of `f` on word `alpha` (Definition 3.3). -/
def certAt {n : Nat} (f : BoolFun n) (alpha : Word n) : Nat :=
  listMin n (((allWords n).filter (isCertBool f alpha)).map subsetCard)

/-- Certificate complexity `C(f) = max_y C(f, y)` of `f` (Definition 3.3). -/
def cert {n : Nat} (f : BoolFun n) : Nat :=
  listMax ((allWords n).map (certAt f))

/-- `b`-certificate complexity `C_b(f) = max { C(f, y) | f(y) = b }` of `f` (Definition 3.3). -/
def certVal {n : Nat} (f : BoolFun n) (b : Bool) : Nat :=
  listMax (((allWords n).filter (fun y => f y == b)).map (certAt f))

/-- Any certificate `S` of `f` on `alpha` upper-bounds `certAt f alpha`. -/
theorem certAt_le_of_isCert {n : Nat} {f : BoolFun n} {alpha : Word n} {S : Fin n -> Bool}
    (hS : IsCert f alpha S) : certAt f alpha <= subsetCard S :=
  listMin_le_of_mem n (List.mem_map.mpr (Exists.intro S (And.intro
    (List.mem_filter.mpr (And.intro (mem_allWords S) ((isCertBool_eq_true_iff f alpha S).mpr hS))) rfl)))

/-- There exists a minimal certificate attaining `certAt f alpha`. -/
theorem exists_isCert_eq_certAt {n : Nat} (f : BoolFun n) (alpha : Word n) :
    exists S : Fin n -> Bool, IsCert f alpha S /\ subsetCard S = certAt f alpha := by
  have hm := mem_listMin_of_nonempty n (certList_nonempty f alpha)
  match List.mem_map.mp hm with
  | Exists.intro S (And.intro hSf hcard) =>
    exact Exists.intro S (And.intro
      ((isCertBool_eq_true_iff f alpha S).mp (List.mem_filter.mp hSf).2) hcard)

/-- `m <= certAt f alpha` iff every certificate of `f` on `alpha` has size `>= m`. -/
theorem le_certAt_iff {n : Nat} (f : BoolFun n) (alpha : Word n) (m : Nat) :
    m <= certAt f alpha <-> forall S, IsCert f alpha S -> m <= subsetCard S := by
  constructor
  . intro h S hS; exact Nat.le_trans h (certAt_le_of_isCert hS)
  . intro h
    match exists_isCert_eq_certAt f alpha with
    | Exists.intro S (And.intro hS hcard) => rw [<- hcard]; exact h S hS

/-- `certAt f y <= cert f` for every word `y`. -/
theorem certAt_le_cert {n : Nat} (f : BoolFun n) (y : Word n) : certAt f y <= cert f :=
  le_listMax_of_mem (List.mem_map.mpr (Exists.intro y (And.intro (mem_allWords y) rfl)))

/-- `cert f <= m` iff `certAt f y <= m` for every word `y`. -/
theorem cert_le_iff {n : Nat} (f : BoolFun n) (m : Nat) :
    cert f <= m <-> forall y, certAt f y <= m := by
  unfold cert
  rw [listMax_le_iff]
  constructor
  . intro h y; exact h (certAt f y) (List.mem_map.mpr (Exists.intro y (And.intro (mem_allWords y) rfl)))
  . intro h v hv
    match List.mem_map.mp hv with
    | Exists.intro y (And.intro _ hyv) => rw [<- hyv]; exact h y

/-- If `f y = b`, then `certAt f y <= certVal f b`. -/
theorem certAt_le_certVal {n : Nat} (f : BoolFun n) (b : Bool) {y : Word n} (hfy : f y = b) :
    certAt f y <= certVal f b :=
  le_listMax_of_mem (List.mem_map.mpr (Exists.intro y (And.intro
    (List.mem_filter.mpr (And.intro (mem_allWords y) (by simp [hfy]))) rfl)))

/-- `certVal f b <= m` iff `certAt f y <= m` for all `y` with `f y = b`. -/
theorem certVal_le_iff {n : Nat} (f : BoolFun n) (b : Bool) (m : Nat) :
    certVal f b <= m <-> forall y, f y = b -> certAt f y <= m := by
  unfold certVal
  rw [listMax_le_iff]
  constructor
  . intro h y hfy
    exact h (certAt f y) (List.mem_map.mpr (Exists.intro y (And.intro
      (List.mem_filter.mpr (And.intro (mem_allWords y) (by simp [hfy]))) rfl)))
  . intro h v hv
    match List.mem_map.mp hv with
    | Exists.intro y (And.intro hyf hyv) =>
      rw [<- hyv]
      have hfy : f y = b := by simpa using (List.mem_filter.mp hyf).2
      exact h y hfy

/-- Identity `C(f) = max(C_0(f), C_1(f))` (Section 3, following Definition 3.3). -/
theorem cert_eq_max_certVal {n : Nat} (f : BoolFun n) :
    cert f = max (certVal f false) (certVal f true) := by
  apply Nat.le_antisymm
  . apply (cert_le_iff f _).mpr
    intro y
    cases hfy : f y
    . exact Nat.le_trans (certAt_le_certVal f false hfy) (Nat.le_max_left _ _)
    . exact Nat.le_trans (certAt_le_certVal f true hfy) (Nat.le_max_right _ _)
  . have h0 : certVal f false <= cert f :=
      (certVal_le_iff f false _).mpr (fun y _ => certAt_le_cert f y)
    have h1 : certVal f true <= cert f :=
      (certVal_le_iff f true _).mpr (fun y _ => certAt_le_cert f y)
    omega

/-- Fundamental pointwise lower bound: `s(f, alpha) <= C(f, alpha)` for every `f` and `alpha`. -/
theorem sensAt_le_certAt {n : Nat} (f : BoolFun n) (alpha : Word n) :
    sensAt f alpha <= certAt f alpha := by
  apply (le_certAt_iff f alpha _).mpr
  intro S hS
  apply subsetCard_mono
  intro i hsens
  by_cases hSi : S i = true
  . exact hSi
  . exfalso
    have hagr : AgreesOn S alpha (flipBit alpha i) := fun j hSj => by
      have hji : Ne j i := fun heq => by subst heq; exact hSi hSj
      exact flipBit_ne alpha hji
    have heq := hS (flipBit alpha i) hagr
    simp [heq] at hsens

/-- Value-stratified sensitivity lower bound: `s_b(f) <= C_b(f)`. -/
theorem sensVal_le_certVal {n : Nat} (f : BoolFun n) (b : Bool) :
    sensVal f b <= certVal f b := by
  unfold sensVal
  apply (listMax_le_iff _ _).mpr
  intro v hv
  match List.mem_map.mp hv with
  | Exists.intro x (And.intro hxf hxv) =>
    rw [<- hxv]
    have hfx : f x = b := by simpa using (List.mem_filter.mp hxf).2
    exact Nat.le_trans (sensAt_le_certAt f x) (certAt_le_certVal f b hfx)

/-- Global sensitivity lower bound: `s(f) <= C(f)`. -/
theorem sens_le_cert {n : Nat} (f : BoolFun n) : sens f <= cert f :=
  (sens_le_iff f _).mpr (fun x => Nat.le_trans (sensAt_le_certAt f x) (certAt_le_cert f x))

/-! ## Section 2: Lemma 3.5 (Repaired), Example 3.4, Negative Control NC6, and Lemma 3.6 -/

/-- Certificate transport under coordinate permutation: `S` certifies `g` at `alpha o sigma^{-1}`
iff `S o sigma` certifies `f` at `alpha`. -/
theorem isCert_permuteFun_iff {n : Nat} (f : BoolFun n) (sigma : Perm n)
    (alpha : Word n) (S : Fin n -> Bool) :
    IsCert (permuteFun f sigma) (permuteWord alpha sigma.symm) S <->
      IsCert f alpha (fun i => S (sigma.toFun i)) := by
  constructor
  . intro hg y hagr
    let z := permuteWord y sigma.symm
    have hz_agr : AgreesOn S (permuteWord alpha sigma.symm) z := fun j hSj => by
      have hS_inv : S (sigma.toFun (sigma.invFun j)) = true := by simpa [sigma.right_inv] using hSj
      exact hagr (sigma.invFun j) hS_inv
    have hgz := hg z hz_agr
    simpa [permuteFun, z, permuteWord_symm_right] using hgz
  . intro hf z hagr
    have hy_agr : AgreesOn (fun i => S (sigma.toFun i)) alpha (permuteWord z sigma) := fun i hSi => by
      have hz := hagr (sigma.toFun i) hSi
      simpa [permuteWord, Perm.symm, sigma.left_inv] using hz
    have hfy := hf (permuteWord z sigma) hy_agr
    simpa [permuteFun, permuteWord_symm_right] using hfy

/-- Repaired Lemma 3.5 pointwise identity: `C(g, alpha o sigma^{-1}) = C(f, alpha)`
for `g(x) = f(x_{sigma(1)}, ..., x_{sigma(n)})`. -/
theorem certAt_permuteFun {n : Nat} (f : BoolFun n) (sigma : Perm n) (alpha : Word n) :
    certAt (permuteFun f sigma) (permuteWord alpha sigma.symm) = certAt f alpha := by
  apply Nat.le_antisymm
  . match exists_isCert_eq_certAt f alpha with
    | Exists.intro S (And.intro hS hcard) =>
      let S' : Fin n -> Bool := fun j => S (sigma.invFun j)
      have hS' : IsCert (permuteFun f sigma) (permuteWord alpha sigma.symm) S' := by
        apply (isCert_permuteFun_iff f sigma alpha S').mpr
        have heq : (fun i => S' (sigma.toFun i)) = S := funext fun i => by simp [S', sigma.left_inv]
        rw [heq]; exact hS
      calc certAt (permuteFun f sigma) (permuteWord alpha sigma.symm) <= subsetCard S' := certAt_le_of_isCert hS'
        _ = subsetCard S := subsetCard_permute S sigma.symm
        _ = certAt f alpha := hcard
  . match exists_isCert_eq_certAt (permuteFun f sigma) (permuteWord alpha sigma.symm) with
    | Exists.intro S' (And.intro hS' hcard') =>
      have hS := (isCert_permuteFun_iff f sigma alpha S').mp hS'
      calc certAt f alpha <= subsetCard (fun i => S' (sigma.toFun i)) := certAt_le_of_isCert hS
        _ = subsetCard S' := subsetCard_permute S' sigma
        _ = certAt (permuteFun f sigma) (permuteWord alpha sigma.symm) := hcard'

/-- `b`-certificate complexity is invariant under coordinate permutations. -/
theorem certVal_permuteFun {n : Nat} (f : BoolFun n) (sigma : Perm n) (b : Bool) :
    certVal (permuteFun f sigma) b = certVal f b := by
  apply Nat.le_antisymm
  . apply (certVal_le_iff _ _ _).mpr
    intro y hgy
    have hfy : f (permuteWord y sigma) = b := hgy
    have hy_eq : permuteWord (permuteWord y sigma) sigma.symm = y := permuteWord_symm_left y sigma
    rw [<- hy_eq, certAt_permuteFun]
    exact certAt_le_certVal f b hfy
  . apply (certVal_le_iff _ _ _).mpr
    intro alpha hfa
    have hgb : permuteFun f sigma (permuteWord alpha sigma.symm) = b := by
      simpa [permuteFun, permuteWord_symm_right] using hfa
    rw [<- certAt_permuteFun f sigma alpha]
    exact certAt_le_certVal (permuteFun f sigma) b hgb

/-- Certificate complexity is invariant under coordinate permutations. -/
theorem cert_permuteFun {n : Nat} (f : BoolFun n) (sigma : Perm n) :
    cert (permuteFun f sigma) = cert f := by
  rw [cert_eq_max_certVal, cert_eq_max_certVal, certVal_permuteFun, certVal_permuteFun]

/-- Pointwise sensitivity transport under coordinate permutations: `s(g, alpha o sigma^{-1}) = s(f, alpha)`. -/
theorem sensAt_permuteFun {n : Nat} (f : BoolFun n) (sigma : Perm n) (alpha : Word n) :
    sensAt (permuteFun f sigma) (permuteWord alpha sigma.symm) = sensAt f alpha := by
  unfold sensAt
  have h1 := subsetCard_permute (fun j => permuteFun f sigma (flipBit (permuteWord alpha sigma.symm) j) !=
    permuteFun f sigma (permuteWord alpha sigma.symm)) sigma
  rw [<- h1]
  congr 1
  funext i
  simp only [permuteFun, permuteWord_flipBit, permuteWord_symm_right]

/-- Sensitivity is invariant under coordinate permutations. -/
theorem sens_permuteFun {n : Nat} (f : BoolFun n) (sigma : Perm n) :
    sens (permuteFun f sigma) = sens f := by
  apply Nat.le_antisymm
  . apply (sens_le_iff _ _).mpr
    intro y
    have hy : permuteWord (permuteWord y sigma) sigma.symm = y := permuteWord_symm_left y sigma
    rw [<- hy, sensAt_permuteFun]
    exact sensAt_le_sens f (permuteWord y sigma)
  . apply (sens_le_iff _ _).mpr
    intro alpha
    rw [<- sensAt_permuteFun f sigma alpha]
    exact sensAt_le_sens (permuteFun f sigma) (permuteWord alpha sigma.symm)

/-- Certificate invariance under input XOR shift `h(x) = f(x ^ beta)`. -/
theorem isCert_xorInputFun_iff {n : Nat} (f : BoolFun n) (beta alpha : Word n) (S : Fin n -> Bool) :
    IsCert (xorInputFun f beta) (xorWord alpha beta) S <-> IsCert f alpha S := by
  constructor
  . intro hh y hagr
    have hz_agr : AgreesOn S (xorWord alpha beta) (xorWord y beta) := fun i hSi => by
      simp [xorWord, hagr i hSi]
    have hhz := hh (xorWord y beta) hz_agr
    simpa [xorInputFun, xorWord_self_right] using hhz
  . intro hf z hagr
    have hy_agr : AgreesOn S alpha (xorWord z beta) := fun i hSi => by
      have hz := hagr i hSi
      have := congrArg (fun u => xor u (beta i)) hz
      cases hzi : z i <;> cases hai : alpha i <;> cases hbi : beta i <;>
        simp [xorWord, hzi, hai, hbi] at this |-
    have hfy := hf (xorWord z beta) hy_agr
    simpa [xorInputFun, xorWord_self_right] using hfy

/-- Pointwise certificate invariance under input XOR shift: `C(h, alpha ^ beta) = C(f, alpha)`. -/
theorem certAt_xorInputFun {n : Nat} (f : BoolFun n) (beta alpha : Word n) :
    certAt (xorInputFun f beta) (xorWord alpha beta) = certAt f alpha := by
  apply Nat.le_antisymm
  . match exists_isCert_eq_certAt f alpha with
    | Exists.intro S (And.intro hS hcard) =>
      rw [<- hcard]
      exact certAt_le_of_isCert ((isCert_xorInputFun_iff f beta alpha S).mpr hS)
  . match exists_isCert_eq_certAt (xorInputFun f beta) (xorWord alpha beta) with
    | Exists.intro S (And.intro hS hcard) =>
      rw [<- hcard]
      exact certAt_le_of_isCert ((isCert_xorInputFun_iff f beta alpha S).mp hS)

/-- `b`-certificate complexity is invariant under input XOR shift. -/
theorem certVal_xorInputFun {n : Nat} (f : BoolFun n) (beta : Word n) (b : Bool) :
    certVal (xorInputFun f beta) b = certVal f b := by
  apply Nat.le_antisymm
  . apply (certVal_le_iff _ _ _).mpr
    intro y hhy
    have hfy : f (xorWord y beta) = b := hhy
    have hy : xorWord (xorWord y beta) beta = y := xorWord_self_right y beta
    rw [<- hy, certAt_xorInputFun]
    exact certAt_le_certVal f b hfy
  . apply (certVal_le_iff _ _ _).mpr
    intro alpha hfa
    have hha : xorInputFun f beta (xorWord alpha beta) = b := by
      simpa [xorInputFun, xorWord_self_right] using hfa
    rw [<- certAt_xorInputFun f beta alpha]
    exact certAt_le_certVal (xorInputFun f beta) b hha

/-- Certificate complexity is invariant under input XOR shift. -/
theorem cert_xorInputFun {n : Nat} (f : BoolFun n) (beta : Word n) :
    cert (xorInputFun f beta) = cert f := by
  rw [cert_eq_max_certVal, cert_eq_max_certVal, certVal_xorInputFun, certVal_xorInputFun]

/-- Certificate equivalence under output negation `f ^ 1`. -/
theorem isCert_notFun_iff {n : Nat} (f : BoolFun n) (alpha : Word n) (S : Fin n -> Bool) :
    IsCert (notFun f) alpha S <-> IsCert f alpha S := by
  constructor
  . intro h y hagr
    have h1 := h y hagr
    unfold notFun at h1
    cases hfy : f y <;> cases hfa : f alpha <;> simp [hfy, hfa] at h1 |-
  . intro h y hagr; simp [notFun, h y hagr]

/-- Pointwise certificate invariance under output negation: `C(f ^ 1, alpha) = C(f, alpha)`. -/
theorem certAt_notFun {n : Nat} (f : BoolFun n) (alpha : Word n) :
    certAt (notFun f) alpha = certAt f alpha := by
  apply Nat.le_antisymm
  . match exists_isCert_eq_certAt f alpha with
    | Exists.intro S (And.intro hS hcard) =>
      rw [<- hcard]; exact certAt_le_of_isCert ((isCert_notFun_iff f alpha S).mpr hS)
  . match exists_isCert_eq_certAt (notFun f) alpha with
    | Exists.intro S (And.intro hS hcard) =>
      rw [<- hcard]; exact certAt_le_of_isCert ((isCert_notFun_iff f alpha S).mp hS)

/-- `b`-certificate duality under output negation: `C_b(f ^ 1) = C_{!b}(f)`. -/
theorem certVal_notFun {n : Nat} (f : BoolFun n) (b : Bool) :
    certVal (notFun f) b = certVal f (!b) := by
  apply Nat.le_antisymm
  . apply (certVal_le_iff _ _ _).mpr
    intro y hny
    have hfy : f y = !b := by unfold notFun at hny; cases h : f y <;> cases b <;> simp [h] at hny |-
    rw [certAt_notFun]; exact certAt_le_certVal f (!b) hfy
  . apply (certVal_le_iff _ _ _).mpr
    intro y hfy
    have hny : notFun f y = b := by unfold notFun; rw [hfy]; cases b <;> rfl
    rw [<- certAt_notFun]; exact certAt_le_certVal (notFun f) b hny

/-- Certificate complexity is invariant under output negation. -/
theorem cert_notFun {n : Nat} (f : BoolFun n) : cert (notFun f) = cert f := by
  rw [cert_eq_max_certVal, cert_eq_max_certVal, certVal_notFun, certVal_notFun]
  exact Nat.max_comm _ _

/-- Lemma 3.5 (Li-Ingram-Zhang 2021, with repaired permutation coordinate transport):
`C(f) = C(f ^ 1) = C(g) = C(h)` together with exact pointwise and `b`-stratified identities. -/
theorem lem3_5_invariance {n : Nat} (f : BoolFun n) (sigma : Perm n) (beta : Word n) :
    cert (notFun f) = cert f /\
    cert (permuteFun f sigma) = cert f /\
    cert (xorInputFun f beta) = cert f /\
    certVal (notFun f) false = certVal f true /\
    certVal (notFun f) true = certVal f false /\
    (forall alpha, certAt (permuteFun f sigma) (permuteWord alpha sigma.symm) = certAt f alpha) /\
    (forall alpha, certAt (xorInputFun f beta) (xorWord alpha beta) = certAt f alpha) :=
  And.intro (cert_notFun f)
    (And.intro (cert_permuteFun f sigma)
      (And.intro (cert_xorInputFun f beta)
        (And.intro (certVal_notFun f false)
          (And.intro (certVal_notFun f true)
            (And.intro (certAt_permuteFun f sigma) (certAt_xorInputFun f beta))))))

/-- Helper: construct a 3-bit word `(b0, b1, b2)`. -/
def word3 (b0 b1 b2 : Bool) : Word 3 := fun i =>
  match i.val with
  | 0 => b0
  | 1 => b1
  | _ => b2

/-- Example 3.4 function `f(x_1, x_2, x_3) = x_1 x_2 x_3 ^ x_1 x_2 ^ x_3`. -/
def ex3_4_f : BoolFun 3 := fun x =>
  xor (xor (x (Fin.mk 0 (by omega)) && x (Fin.mk 1 (by omega)) && x (Fin.mk 2 (by omega)))
           (x (Fin.mk 0 (by omega)) && x (Fin.mk 1 (by omega))))
      (x (Fin.mk 2 (by omega)))

/-- Example 3.4 monomial `g(x_1, x_2, x_3) = x_1 x_2 x_3`. -/
def ex3_4_g : BoolFun 3 := fun x =>
  x (Fin.mk 0 (by omega)) && x (Fin.mk 1 (by omega)) && x (Fin.mk 2 (by omega))

/-- Machine-checked verification of all 8 rows of Table 1 and `C(f) = 2` for Example 3.4. -/
theorem ex3_4_table1 :
    ex3_4_f (word3 false false false) = false /\ certAt ex3_4_f (word3 false false false) = 2 /\
    ex3_4_f (word3 false false true)  = true  /\ certAt ex3_4_f (word3 false false true)  = 1 /\
    ex3_4_f (word3 false true  false) = false /\ certAt ex3_4_f (word3 false true  false) = 2 /\
    ex3_4_f (word3 false true  true)  = true  /\ certAt ex3_4_f (word3 false true  true)  = 1 /\
    ex3_4_f (word3 true  false false) = false /\ certAt ex3_4_f (word3 true  false false) = 2 /\
    ex3_4_f (word3 true  false true)  = true  /\ certAt ex3_4_f (word3 true  false true)  = 1 /\
    ex3_4_f (word3 true  true  false) = true  /\ certAt ex3_4_f (word3 true  true  false) = 2 /\
    ex3_4_f (word3 true  true  true)  = true  /\ certAt ex3_4_f (word3 true  true  true)  = 1 /\
    cert ex3_4_f = 2 /\ certVal ex3_4_f false = 2 /\ certVal ex3_4_f true = 2 := by
  decide

/-- Machine-checked verification of `g(x_1, x_2, x_3) = x_1 x_2 x_3` in Example 3.4 (`C(g) = 3`). -/
theorem ex3_4_g_cert :
    certAt ex3_4_g (word3 true true true) = 3 /\
    certAt ex3_4_g (word3 false true true) = 1 /\
    certVal ex3_4_g false = 1 /\ certVal ex3_4_g true = 3 /\ cert ex3_4_g = 3 := by
  decide

/-- Negative control NC6: refutes the Lemma 3.5 proof-step slip `C(f, alpha) = C(g, alpha)`
on Example 3.4 at `alpha = (0, 0, 1)` and `sigma = (1 3)`, and confirms the repaired formula
`C(g, alpha o sigma^{-1}) = C(f, alpha)`. -/
theorem nc6_lem3_5_slip_refuted :
    let alpha := word3 false false true
    let sigma : Perm 3 := Perm.swap (Fin.mk 0 (by omega)) (Fin.mk 2 (by omega))
    certAt ex3_4_f alpha = 1 /\
    certAt (permuteFun ex3_4_f sigma) alpha = 2 /\
    Ne (certAt ex3_4_f alpha) (certAt (permuteFun ex3_4_f sigma) alpha) /\
    certAt (permuteFun ex3_4_f sigma) (permuteWord alpha sigma.symm) = 1 := by
  decide

/-- Full conjunction monomial `x_1 * ... * x_n` on `n` variables. -/
def conjFun (n : Nat) : BoolFun n := fun x => (List.finRange n).all x

/-- `conjFun n x = true` iff `x` is the all-ones word. -/
theorem conjFun_eq_true_iff {n : Nat} (x : Word n) :
    conjFun n x = true <-> forall i : Fin n, x i = true := by
  unfold conjFun
  rw [List.all_eq_true]
  exact Iff.intro (fun h i => h i (List.mem_finRange i)) (fun h i _ => h i)

/-- Lemma 3.6: for `n >= 1`, `f(x_1, ..., x_n) = x_1 * ... * x_n` satisfies
`C_0(f) = 1`, `C_1(f) = n`, and `C(f) = n`. -/
theorem lem3_6_monomial {n : Nat} (hn : n >= 1) :
    certVal (conjFun n) false = 1 /\ certVal (conjFun n) true = n /\ cert (conjFun n) = n := by
  let ones : Word n := fun _ => true
  have hones : conjFun n ones = true := (conjFun_eq_true_iff ones).mpr (fun _ => rfl)
  have hsens_ones : sensAt (conjFun n) ones = n := by
    have hall : (fun i : Fin n => conjFun n (flipBit ones i) != conjFun n ones) = (fun _ => true) :=
      funext fun i => by
        have hfl : conjFun n (flipBit ones i) = false := by
          cases h : conjFun n (flipBit ones i)
          . rfl
          . have hi := (conjFun_eq_true_iff _).mp h i
            simp [ones, flipBit_self] at hi
        simp [hfl, hones]
    unfold sensAt
    rw [hall]
    exact subsetCard_all n
  have hc1_ge : n <= certVal (conjFun n) true := by
    calc n = sensAt (conjFun n) ones := hsens_ones.symm
      _ <= certAt (conjFun n) ones := sensAt_le_certAt _ _
      _ <= certVal (conjFun n) true := certAt_le_certVal _ true hones
  have hc1_le : certVal (conjFun n) true <= n :=
    (certVal_le_iff _ _ _).mpr fun y _ => by
      have := certAt_le_of_isCert (isCert_all (conjFun n) y)
      rwa [subsetCard_all] at this
  have hc1 : certVal (conjFun n) true = n := Nat.le_antisymm hc1_le hc1_ge
  have hc0_le : certVal (conjFun n) false <= 1 := by
    apply (certVal_le_iff _ _ _).mpr
    intro y hfy
    have hex : exists i : Fin n, y i = false := by
      by_cases h : exists i : Fin n, y i = false
      . exact h
      . exfalso
        have hall : forall i : Fin n, y i = true := fun i => by
          cases hyi : y i
          . exact False.elim (h (Exists.intro i hyi))
          . rfl
        have ht := (conjFun_eq_true_iff y).mpr hall
        rw [ht] at hfy; cases hfy
    match hex with
    | Exists.intro i hyi =>
      have hS : IsCert (conjFun n) y (fun j => decide (j = i)) := fun z hagr => by
        have hzi : z i = false := (hagr i (by simp)).trans hyi
        have hfz : conjFun n z = false := by
          cases h : conjFun n z
          . rfl
          . have := (conjFun_eq_true_iff z).mp h i; rw [hzi] at this; cases this
        exact hfz.trans hfy.symm
      calc certAt (conjFun n) y <= subsetCard (fun j => decide (j = i)) := certAt_le_of_isCert hS
        _ = 1 := subsetCard_singleton i
  have hc0_ge : 1 <= certVal (conjFun n) false := by
    let i0 : Fin n := Fin.mk 0 (by omega)
    let y0 := flipBit ones i0
    have hfy0 : conjFun n y0 = false := by
      cases h : conjFun n y0
      . rfl
      . have := (conjFun_eq_true_iff y0).mp h i0; simp [y0, ones, flipBit_self] at this
    have hsens0 : 1 <= sensAt (conjFun n) y0 := by
      apply (subsetCard_pos_iff _).mpr
      refine Exists.intro i0 ?_
      have hflip : flipBit y0 i0 = ones := flipBit_flipBit ones i0
      simp [hflip, hones, hfy0]
    exact Nat.le_trans hsens0 (Nat.le_trans (sensAt_le_certAt _ _) (certAt_le_certVal _ false hfy0))
  have hc0 : certVal (conjFun n) false = 1 := Nat.le_antisymm hc0_le hc0_ge
  refine And.intro hc0 (And.intro hc1 ?_)
  rw [cert_eq_max_certVal, hc0, hc1]
  omega

/-! ## Section 3: Theorem 3.7 (`C_0` and `C_1`) and Corollary 3.8 (`s(f) = C(f)`) -/

/-- Sum of 1-based odd-indexed entries `k_1 + k_3 + ...` of a layer-structure list. -/
def oddPosSum : List Nat -> Nat
  | [] => 0
  | [k] => k
  | k :: _ :: rest => k + oddPosSum rest

/-- Sum of 1-based even-indexed entries `k_2 + k_4 + ...` of a layer-structure list. -/
def evenPosSum : List Nat -> Nat
  | [] => 0
  | [_] => 0
  | _ :: k :: rest => k + evenPosSum rest

/-- Shifting a list by one element maps `evenPosSum` to `oddPosSum`. -/
theorem evenPosSum_cons (k : Nat) (rest : List Nat) : evenPosSum (k :: rest) = oddPosSum rest := by
  cases rest with
  | nil => rfl
  | cons k2 tl =>
    unfold evenPosSum oddPosSum
    cases tl with
    | nil => simp [evenPosSum]
    | cons k3 tl' => simp [evenPosSum_cons k3 tl']

/-- Shifting a list by one element maps `oddPosSum (k :: rest)` to `k + evenPosSum rest`. -/
theorem oddPosSum_cons (k : Nat) (rest : List Nat) : oddPosSum (k :: rest) = k + evenPosSum rest := by
  cases rest with
  | nil => simp [oddPosSum, evenPosSum]
  | cons k2 tl =>
    change k + oddPosSum tl = k + evenPosSum (k2 :: tl)
    rw [evenPosSum_cons]

/-- Explicit `C_0(f_r)` formula from Theorem 3.7: `k_2 + k_4 + ... + k_{r-1} + 1` (odd `r`)
or `k_2 + k_4 + ... + k_r` (even `r`). -/
def c0Formula (ks : List Nat) : Nat :=
  if ks.length % 2 == 1 then evenPosSum ks + 1 else evenPosSum ks

/-- Explicit `C_1(f_r)` formula from Theorem 3.7: `k_1 + k_3 + ... + k_r` (odd `r`)
or `k_1 + k_3 + ... + k_{r-1} + 1` (even `r`). -/
def c1Formula (ks : List Nat) : Nat :=
  if ks.length % 2 == 1 then oddPosSum ks else oddPosSum ks + 1

/-- Explicit `C(f_r) = max(C_1(f_r), C_0(f_r))` formula from Corollary 3.8. -/
def cMaxFormula (ks : List Nat) : Nat :=
  max (c1Formula ks) (c0Formula ks)

/-- One-layer peeling recurrence for `c0Formula`: `c0Formula (k :: rest) = c1Formula rest`. -/
theorem c0Formula_cons (k : Nat) (rest : List Nat) :
    c0Formula (k :: rest) = c1Formula rest := by
  unfold c0Formula c1Formula
  rw [evenPosSum_cons, List.length_cons]
  have hpar : rest.length % 2 = 0 \/ rest.length % 2 = 1 := by omega
  cases hpar with
  | inl h0 => simp [Nat.add_mod, h0]
  | inr h1 => simp [Nat.add_mod, h1]

/-- One-layer peeling recurrence for `c1Formula`: `c1Formula (k :: rest) = k + c0Formula rest`. -/
theorem c1Formula_cons (k : Nat) (rest : List Nat) :
    c1Formula (k :: rest) = k + c0Formula rest := by
  unfold c0Formula c1Formula
  rw [oddPosSum_cons, List.length_cons]
  have hpar : rest.length % 2 = 0 \/ rest.length % 2 = 1 := by omega
  cases hpar with
  | inl h0 => simp [Nat.add_mod, h0]
  | inr h1 => simp [Nat.add_mod, h1]; omega

/-- `c1Formula` is at least `1` whenever all layer sizes are `>= 1` and the list is nonempty. -/
theorem c1Formula_pos : forall {ks : List Nat}, Ne ks [] ->
    (forall k, Membership.mem ks k -> 1 <= k) -> 1 <= c1Formula ks
  | [], hne, _ => False.elim (hne rfl)
  | k :: rest, _, hpos => by
    rw [c1Formula_cons]
    have hk := hpos k (List.mem_cons_self ..)
    omega

/-- Upper-bound certificate construction for arbitrary `ValidLayerFormOn active layers`:
every `alpha` admits a certificate supported on `active` of size `<= c0Formula` (if `f alpha = b`)
or `<= c1Formula` (if `f alpha = !b`). -/
theorem layerForm_cert_upper {n : Nat} :
    forall (layers : List (Layer n)) (active : Fin n -> Bool) (b : Bool),
      ValidLayerFormOn active layers ->
      forall alpha : Word n,
        (evalLayerForm layers b alpha = b ->
          exists S : Fin n -> Bool,
            IsCert (evalLayerForm layers b) alpha S /\
            (forall v, S v = true -> active v = true) /\
            subsetCard S <= c0Formula (layers.map layerSize)) /\
        (evalLayerForm layers b alpha = !b ->
          exists S : Fin n -> Bool,
            IsCert (evalLayerForm layers b) alpha S /\
            (forall v, S v = true -> active v = true) /\
            subsetCard S <= c1Formula (layers.map layerSize))
  | [], _, _, hv, _ => False.elim (hv.nonempty rfl)
  | [L], active, b, hv, alpha => by
    have hsubL : forall v, layerSupport L v = true -> active v = true := fun v hvL => by
      cases ha : active v
      . have hnone : L v = none := hv.inactive_none v ha (Fin.mk 0 (by simp))
        simp [layerSupport, hnone] at hvL
      . rfl
    constructor
    . intro hfa
      rw [evalLayerForm_singleton] at hfa
      have hM : evalMonomial L alpha = false := by
        cases h : evalMonomial L alpha
        . rfl
        . simp [h] at hfa
      match (evalMonomial_eq_false_iff L alpha).mp hM with
      | Exists.intro v (Exists.intro a (And.intro hLv hav)) =>
        refine Exists.intro (fun u => decide (u = v)) (And.intro ?_ (And.intro ?_ ?_))
        . intro y hagr
          have hyv : y v = a := (hagr v (by simp)).trans hav
          have hMy : evalMonomial L y = false :=
            (evalMonomial_eq_false_iff L y).mpr (Exists.intro v (Exists.intro a (And.intro hLv hyv)))
          simp [evalLayerForm_singleton, hM, hMy]
        . intro u hu
          have huv : u = v := of_decide_eq_true hu
          subst huv; exact hsubL u (by simp [layerSupport, hLv])
        . rw [subsetCard_singleton]
          simp [c0Formula, evenPosSum]
    . intro hfa
      refine Exists.intro (layerSupport L) (And.intro ?_ (And.intro hsubL ?_))
      . intro y hagr
        have hcongr : evalMonomial L y = evalMonomial L alpha :=
          evalMonomial_congr L (fun v hvL => hagr v hvL)
        simp [evalLayerForm_singleton, hcongr]
      . simp [c1Formula, oddPosSum, layerSize]
  | L :: L' :: tl, active, b, hv, alpha => by
    have hrest_ne : Ne (L' :: tl) [] := List.cons_ne_nil _ _
    have htail := hv.tail hrest_ne
    have ih := layerForm_cert_upper (L' :: tl) (fun v => active v && (L v).isNone) (!b) htail alpha
    have hsubL : forall v, layerSupport L v = true -> active v = true := fun v hvL => by
      cases ha : active v
      . have hnone : L v = none := hv.inactive_none v ha (Fin.mk 0 (by simp))
        simp [layerSupport, hnone] at hvL
      . rfl
    constructor
    . intro hfa
      rw [evalLayerForm_cons_nonempty L hrest_ne] at hfa
      cases hM : evalMonomial L alpha
      . -- `M_1(alpha) = 0`: singleton `{v}` in `L` certifies `f = b` with size `1 <= c1Formula rest`.
        match (evalMonomial_eq_false_iff L alpha).mp hM with
        | Exists.intro v (Exists.intro a (And.intro hLv hav)) =>
          refine Exists.intro (fun u => decide (u = v)) (And.intro ?_ (And.intro ?_ ?_))
          . intro y hagr
            have hMy : evalMonomial L y = false :=
              (evalMonomial_eq_false_iff L y).mpr
                (Exists.intro v (Exists.intro a (And.intro hLv ((hagr v (by simp)).trans hav))))
            simp [evalLayerForm_cons_nonempty L hrest_ne, hM, hMy]
          . intro u hu
            have huv : u = v := of_decide_eq_true hu
            subst huv; exact hsubL u (by simp [layerSupport, hLv])
          . rw [subsetCard_singleton, List.map_cons, c0Formula_cons]
            apply c1Formula_pos (by simp)
            intro k hk
            match List.mem_map.mp hk with
            | Exists.intro M (And.intro hMmem hMk) =>
              rw [<- hMk]; exact htail.layer_pos M hMmem
      . -- `M_1(alpha) = 1`: `g(alpha) = b = !(!b)`, so a certificate `S'` of `g` alone certifies `f`!
        simp only [hM, ite_true] at hfa
        have hfa' : evalLayerForm (L' :: tl) (!b) alpha = !(!b) := by
          rw [hfa]; cases b <;> rfl
        match ih.2 hfa' with
        | Exists.intro S' (And.intro hS' (And.intro hS'sub hS'card)) =>
          refine Exists.intro S' (And.intro ?_ (And.intro ?_ ?_))
          . intro y hagr
            rw [evalLayerForm_cons_nonempty L hrest_ne, evalLayerForm_cons_nonempty L hrest_ne, hM]
            simp only [ite_true]
            cases hMy : evalMonomial L y
            . simp [hfa]
            . simp only [ite_true]; exact hS' y hagr
          . intro v hvS
            have ha := hS'sub v hvS
            cases h1 : active v <;> simp [h1] at ha; rfl
          . simpa [List.map_cons, c0Formula_cons] using hS'card
    . intro hfa
      rw [evalLayerForm_cons_nonempty L hrest_ne] at hfa
      have hM : evalMonomial L alpha = true := by
        cases h : evalMonomial L alpha
        . simp [h] at hfa
        . rfl
      simp only [hM, ite_true] at hfa
      match ih.1 hfa with
      | Exists.intro S' (And.intro hS' (And.intro hS'sub hS'card)) =>
        let S : Fin n -> Bool := fun v => layerSupport L v || S' v
        have hdisj : forall v, !(layerSupport L v && S' v) = true := fun v => by
          cases hLv : layerSupport L v
          . rfl
          . cases hSv : S' v
            . rfl
            . exfalso
              have ha := hS'sub v hSv
              cases hL : L v <;> simp [layerSupport, hL] at hLv ha
        refine Exists.intro S (And.intro ?_ (And.intro ?_ ?_))
        . intro y hagr
          have hMy : evalMonomial L y = true := by
            rw [<- hM]
            exact evalMonomial_congr L (fun v hvL => hagr v (by simp [S, layerSupport, hvL]))
          have hgy : evalLayerForm (L' :: tl) (!b) y = evalLayerForm (L' :: tl) (!b) alpha :=
            hS' y (fun v hvS => hagr v (by simp [S, hvS]))
          rw [evalLayerForm_cons_nonempty L hrest_ne, evalLayerForm_cons_nonempty L hrest_ne, hM, hMy]
          simp only [ite_true]; exact hgy
        . intro v hvS
          cases hLv : layerSupport L v
          . have hSv : S' v = true := by simpa [S, hLv] using hvS
            have ha := hS'sub v hSv
            cases h1 : active v <;> simp [h1] at ha; rfl
          . exact hsubL v hLv
        . have hcard : subsetCard S = layerSize L + subsetCard S' :=
            subsetCard_disjoint_or (layerSupport L) S' hdisj
          rw [hcard, List.map_cons, c1Formula_cons]
          omega

/-- Helper: if layers `0 .. idx - 1` evaluate to `true` and layer `idx` evaluates to `false`,
then `evalLayerForm layers b y = xor (idx % 2 == 1) b`. -/
theorem evalLayerForm_first_false {n : Nat} :
    forall (layers : List (Layer n)) (b : Bool) (y : Word n) (idx : Nat) (hidx : idx < layers.length),
      (forall j : Fin layers.length, j.val < idx -> evalMonomial layers[j.val] y = true) ->
      evalMonomial (layers[idx]'hidx) y = false ->
      evalLayerForm layers b y = xor (idx % 2 == 1) b
  | [], _, _, _, hidx, _, _ => by cases hidx
  | L :: rest, b, y, 0, _, _, hfalse => by
    change evalMonomial L y = false at hfalse
    cases rest with
    | nil => simp [evalLayerForm_singleton, hfalse]
    | cons _ _ => simp [evalLayerForm_cons_nonempty L (List.cons_ne_nil _ _), hfalse]
  | L :: rest, b, y, idx + 1, hidx, hprev, hfalse => by
    cases rest with
    | nil => simp at hidx
    | cons L' tl =>
      have hL : evalMonomial L y = true := hprev (Fin.mk 0 (by simp)) (Nat.zero_lt_succ idx)
      rw [evalLayerForm_cons_nonempty L (List.cons_ne_nil _ _), hL]
      simp only [ite_true]
      have hidx' : idx < (L' :: tl).length := by simp at hidx; omega
      have hrec := evalLayerForm_first_false (L' :: tl) (!b) y idx hidx'
        (fun j hj => hprev (Fin.mk (j.val + 1) (Nat.succ_lt_succ j.isLt)) (Nat.succ_lt_succ hj))
        hfalse
      rw [hrec]
      have hpar : idx % 2 = 0 \/ idx % 2 = 1 := by omega
      cases hpar with
      | inl h0 => cases b <;> simp [Nat.add_mod, h0]
      | inr h1 => cases b <;> simp [Nat.add_mod, h1]

/-- Helper: sum of sizes of layers whose 0-based index has parity `wantOdd` matches `oddPosSum` / `evenPosSum`. -/
private def paritySupport {n : Nat} (layers : List (Layer n)) (wantOdd : Bool) : Fin n -> Bool :=
  fun v => (List.finRange layers.length).any (fun i => (i.val % 2 == 1) == wantOdd && (layers[i.val] v).isSome)

/-- Cardinality of `paritySupport layers wantOdd` equals `oddPosSum` (`false`) or `evenPosSum` (`true`). -/
private theorem subsetCard_paritySupport {n : Nat} :
    forall (layers : List (Layer n)) (active : Fin n -> Bool) (wantOdd : Bool),
      ValidLayerFormOn active layers ->
      subsetCard (paritySupport layers wantOdd) =
        if wantOdd then evenPosSum (layers.map layerSize) else oddPosSum (layers.map layerSize)
  | [], _, _, hv => False.elim (hv.nonempty rfl)
  | [L], _, wantOdd, _ => by
    cases wantOdd
    . have heq : paritySupport [L] false = layerSupport L := funext fun v => by
        unfold paritySupport layerSupport
        simp [List.finRange]
      rw [heq]; simp [layerSize, oddPosSum]
    . have heq : paritySupport [L] true = (fun _ => false) := funext fun v => by
        unfold paritySupport
        simp [List.finRange]
      rw [heq]; simp [subsetCard_empty, evenPosSum]
  | L :: L' :: tl, active, wantOdd, hv => by
    have htail := hv.tail (List.cons_ne_nil _ _)
    have ih := subsetCard_paritySupport (L' :: tl) (fun v => active v && (L v).isNone) (!wantOdd) htail
    -- Split `paritySupport (L :: L' :: tl) wantOdd` into head (`i = 0`) and tail (`i = j + 1`).
    have hsplit_true : paritySupport (L :: L' :: tl) true = paritySupport (L' :: tl) false := by
      funext v
      unfold paritySupport
      cases h : (List.finRange (L' :: tl).length).any (fun i =>
          (i.val % 2 == 1) == false && ((L' :: tl)[i.val] v).isSome)
      . apply Bool.eq_false_iff.mpr
        intro ht
        match List.any_eq_true.mp ht with
        | Exists.intro i (And.intro _ hi) =>
          cases i with
          | mk iv hiv =>
            cases iv with
            | zero => simp at hi
            | succ j =>
              have hj : j < (L' :: tl).length := by simp at hiv; omega
              have hpar : j % 2 = 0 \/ j % 2 = 1 := by omega
              have hmod : ((j + 1) % 2 == 1) = ((j % 2 == 1) == false) := by
                cases hpar with | inl h0 => simp [Nat.add_mod, h0] | inr h1 => simp [Nat.add_mod, h1]
              have hmem : (List.finRange (L' :: tl).length).any (fun idx =>
                  (idx.val % 2 == 1) == false && ((L' :: tl)[idx.val] v).isSome) = true :=
                List.any_eq_true.mpr (Exists.intro (Fin.mk j hj) (And.intro (List.mem_finRange _)
                  (by simpa [hmod] using hi)))
              rw [hmem] at h; cases h
      . match List.any_eq_true.mp h with
        | Exists.intro j (And.intro _ hj) =>
          have hpar : j.val % 2 = 0 \/ j.val % 2 = 1 := by omega
          have hmod : ((j.val + 1) % 2 == 1) = ((j.val % 2 == 1) == false) := by
            cases hpar with | inl h0 => simp [Nat.add_mod, h0] | inr h1 => simp [Nat.add_mod, h1]
          exact List.any_eq_true.mpr (Exists.intro (Fin.mk (j.val + 1) (Nat.succ_lt_succ j.isLt))
            (And.intro (List.mem_finRange _) (by simpa [hmod] using hj)))
    have hsplit_false : paritySupport (L :: L' :: tl) false =
        fun v => layerSupport L v || paritySupport (L' :: tl) true v := by
      funext v
      unfold paritySupport layerSupport
      cases h : (L v).isSome || (List.finRange (L' :: tl).length).any (fun i =>
          (i.val % 2 == 1) == true && ((L' :: tl)[i.val] v).isSome)
      . have hL0 : (L v).isSome = false := by cases h1 : (L v).isSome <;> simp [h1] at h; rfl
        have ht0 : (List.finRange (L' :: tl).length).any (fun i =>
            (i.val % 2 == 1) == true && ((L' :: tl)[i.val] v).isSome) = false := by
          simpa [hL0] using h
        apply Bool.eq_false_iff.mpr
        intro ht
        match List.any_eq_true.mp ht with
        | Exists.intro i (And.intro _ hi) =>
          cases i with
          | mk iv hiv =>
            cases iv with
            | zero => change ((0 % 2 == 1) == false && (L v).isSome) = true at hi; simp [hL0] at hi
            | succ j =>
              have hj : j < (L' :: tl).length := by simp at hiv; omega
              have hpar : j % 2 = 0 \/ j % 2 = 1 := by omega
              have hmod : (((j + 1) % 2 == 1) == false) = ((j % 2 == 1) == true) := by
                cases hpar with | inl h0 => simp [Nat.add_mod, h0] | inr h1 => simp [Nat.add_mod, h1]
              have hmem : (List.finRange (L' :: tl).length).any (fun idx =>
                  (idx.val % 2 == 1) == true && ((L' :: tl)[idx.val] v).isSome) = true :=
                List.any_eq_true.mpr (Exists.intro (Fin.mk j hj) (And.intro (List.mem_finRange _)
                  (by simpa [hmod] using hi)))
              rw [hmem] at ht0; cases ht0
      . cases hL1 : (L v).isSome
        . have ht1 : (List.finRange (L' :: tl).length).any (fun i =>
              (i.val % 2 == 1) == true && ((L' :: tl)[i.val] v).isSome) = true := by
            simpa [hL1] using h
          match List.any_eq_true.mp ht1 with
          | Exists.intro j (And.intro _ hj) =>
            have hpar : j.val % 2 = 0 \/ j.val % 2 = 1 := by omega
            have hmod : (((j.val + 1) % 2 == 1) == false) = ((j.val % 2 == 1) == true) := by
              cases hpar with | inl h0 => simp [Nat.add_mod, h0] | inr h1 => simp [Nat.add_mod, h1]
            exact List.any_eq_true.mpr (Exists.intro (Fin.mk (j.val + 1) (Nat.succ_lt_succ j.isLt))
              (And.intro (List.mem_finRange _) (by simpa [hmod] using hj)))
        . exact List.any_eq_true.mpr (Exists.intro (Fin.mk 0 (by simp))
            (And.intro (List.mem_finRange _) (by simpa using hL1)))
    cases wantOdd
    . rw [hsplit_false]
      have hdisj : forall v, !(layerSupport L v && paritySupport (L' :: tl) true v) = true := fun v => by
        cases hLv : layerSupport L v
        . rfl
        . cases hp : paritySupport (L' :: tl) true v
          . rfl
          . exfalso
            match List.any_eq_true.mp hp with
            | Exists.intro j (And.intro _ hj) =>
              have hvs : ((L' :: tl)[j.val] v).isSome = true := by
                cases h1 : ((L' :: tl)[j.val] v).isSome <;> simp [h1] at hj; rfl
              have hnone := hv.disjoint (Fin.mk 0 (by simp)) (Fin.mk (j.val + 1) (Nat.succ_lt_succ j.isLt))
                (fun heq => by have := congrArg Fin.val heq; simp at this) v hLv
              change (L' :: tl)[j.val] v = none at hnone
              simp [hnone] at hvs
      rw [subsetCard_disjoint_or _ _ hdisj]
      simp only [Bool.not_false] at ih
      rw [ih]
      simp [layerSize, oddPosSum_cons]
    . rw [hsplit_true]
      simp only [Bool.not_true] at ih
      rw [ih]
      simp [evenPosSum_cons]

/-- Sensitivity lower-bound witness at `allNonCanWord` and `flipBit allNonCanWord w`:
proves `c0Formula <= sensVal (evalLayerForm layers b) b` and `c1Formula <= sensVal (evalLayerForm layers b) (!b)`. -/
theorem layerForm_sens_lower {n : Nat} {active : Fin n -> Bool} {layers : List (Layer n)}
    (hv : ValidLayerFormOn active layers) (b : Bool) :
    c0Formula (layers.map layerSize) <= sensVal (evalLayerForm layers b) b /\
    c1Formula (layers.map layerSize) <= sensVal (evalLayerForm layers b) (!b) := by
  let x := allNonCanWord layers
  have hfx : evalLayerForm layers b x = xor (layers.length % 2 == 1) b := by
    unfold evalLayerForm
    rw [evalLayerCore_allTrue layers x (fun L hL => by
      match List.getElem_of_mem hL with
      | Exists.intro k (Exists.intro hk hLk) =>
        subst hLk; exact evalMonomial_allNonCanWord hv (Fin.mk k hk))]
  -- Pick a variable `w` in the last layer (`layers.length - 1`).
  have hlast_lt : layers.length - 1 < layers.length :=
    Nat.sub_lt (List.length_pos_iff.mpr hv.nonempty) Nat.one_pos
  have hlast_pos : 0 < layerSize (layers.getLast hv.nonempty) := by have := hv.last_ge_two; omega
  match (subsetCard_pos_iff _).mp hlast_pos with
  | Exists.intro w hw_supp =>
    cases hw_eq : (layers.getLast hv.nonempty) w with
    | none => simp [layerSupport, hw_eq] at hw_supp
    | some aw =>
      let y := flipBit x w
      have hfy : evalLayerForm layers b y = !(evalLayerForm layers b x) :=
        evalLayerForm_flip_lastLayer hv b w aw hw_eq
      -- Helper: flipping `v` in layer `i` makes layer `i` the first false layer of `flipBit x v`.
      have hflip_x : forall (i : Fin layers.length) (v : Fin n), (layers[i.val] v).isSome = true ->
          evalLayerForm layers b (flipBit x v) = xor (i.val % 2 == 1) b := fun i v hvi => by
        apply evalLayerForm_first_false layers b (flipBit x v) i.val i.isLt
        . intro j hji
          have hne : Ne i j := fun heq => by subst heq; exact Nat.lt_irrefl _ hji
          have hv_none := hv.disjoint i j hne v hvi
          have hcongr : evalMonomial layers[j.val] (flipBit x v) = evalMonomial layers[j.val] x :=
            evalMonomial_congr _ fun u hu =>
              flipBit_ne x (fun heq => by subst heq; simp [hv_none] at hu)
          rw [hcongr]; exact evalMonomial_allNonCanWord hv j
        . cases hLv : layers[i.val] v with
          | none => simp [hLv] at hvi
          | some av =>
            apply (evalMonomial_eq_false_iff _ _).mpr
            have hxv : x v = !av := by
              have hm := evalMonomial_allNonCanWord hv i
              exact (evalMonomial_eq_true_iff _ _).mp hm v av hLv
            exact Exists.intro v (Exists.intro av (And.intro hLv (by simp [flipBit_self, hxv])))
      -- Helper: flipping `v` in layer `i` with `i < r - 1` makes layer `i` the first false layer of `flipBit y v`.
      have hlast_w : (layers[layers.length - 1]'hlast_lt) w = some aw := by
        rw [<- List.getLast_eq_getElem hv.nonempty]; exact hw_eq
      have hflip_y : forall (i : Fin layers.length) (v : Fin n),
          i.val < layers.length - 1 -> (layers[i.val] v).isSome = true ->
          evalLayerForm layers b (flipBit y v) = xor (i.val % 2 == 1) b := fun i v hilt hvi => by
        have hvw : Ne v w := fun heq => by
          subst heq
          have hne : Ne i (Fin.mk (layers.length - 1) hlast_lt) := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          have hw0 := hv.disjoint i (Fin.mk (layers.length - 1) hlast_lt) hne v hvi
          simp [hlast_w] at hw0
        apply evalLayerForm_first_false layers b (flipBit y v) i.val i.isLt
        . intro j hji
          have hne_ij : Ne i j := fun heq => by subst heq; exact Nat.lt_irrefl _ hji
          have hne_lj : Ne (Fin.mk (layers.length - 1) hlast_lt) j := fun heq => by
            have := congrArg Fin.val heq; simp at this; omega
          have hv_none := hv.disjoint i j hne_ij v hvi
          have hw_none := hv.disjoint (Fin.mk (layers.length - 1) hlast_lt) j hne_lj w (by simp [hlast_w])
          have hcongr : evalMonomial layers[j.val] (flipBit y v) = evalMonomial layers[j.val] x :=
            evalMonomial_congr _ fun u hu => by
              have huv : Ne u v := fun heq => by subst heq; simp [hv_none] at hu
              have huw : Ne u w := fun heq => by subst heq; simp [hw_none] at hu
              rw [flipBit_ne y huv]; unfold y; rw [flipBit_ne x huw]
          rw [hcongr]; exact evalMonomial_allNonCanWord hv j
        . cases hLv : layers[i.val] v with
          | none => simp [hLv] at hvi
          | some av =>
            apply (evalMonomial_eq_false_iff _ _).mpr
            have hxv : x v = !av := (evalMonomial_eq_true_iff _ _).mp (evalMonomial_allNonCanWord hv i) v av hLv
            exact Exists.intro v (Exists.intro av
              (And.intro hLv (by rw [flipBit_self]; unfold y; rw [flipBit_ne x hvw, hxv]; cases av <;> rfl)))
      -- Analyze both parities of `layers.length`.
      have hpar : layers.length % 2 = 0 \/ layers.length % 2 = 1 := by omega
      cases hpar with
      | inl heven =>
        -- Even `r`: `f(x) = b`, `f(y) = !b`.
        have hfx_b : evalLayerForm layers b x = b := by simp [hfx, heven]
        have hfy_nb : evalLayerForm layers b y = !b := by rw [hfy, hfx_b]
        -- At `x`, all odd-indexed (0-based) layers are sensitive -> `evenPosSum <= sensAt f x`.
        have hsx : evenPosSum (layers.map layerSize) <= sensAt (evalLayerForm layers b) x := by
          have hpc : subsetCard (paritySupport layers true) = evenPosSum (layers.map layerSize) := by
            simpa using subsetCard_paritySupport layers active true hv
          rw [<- hpc]
          apply subsetCard_mono
          intro v hv_par
          match List.any_eq_true.mp hv_par with
          | Exists.intro i (And.intro _ hi) =>
            have hio : (i.val % 2 == 1) = true := by cases h1 : (i.val % 2 == 1) <;> simp [h1] at hi; rfl
            have hvi : (layers[i.val] v).isSome = true := by simpa [hio] using hi
            rw [hflip_x i v hvi, hfx_b, hio]
            cases b <;> rfl
        -- At `y`, all even-indexed layers (0-based, each `i < r - 1`) plus `{w}` are sensitive.
        have hsy : oddPosSum (layers.map layerSize) + 1 <= sensAt (evalLayerForm layers b) y := by
          have hdisj : forall v, !(paritySupport layers false v && decide (v = w)) = true := fun v => by
            by_cases hvw : v = w
            . subst hvw
              have hpf : paritySupport layers false v = false := by
                apply Bool.eq_false_iff.mpr
                intro ht
                match List.any_eq_true.mp ht with
                | Exists.intro i (And.intro _ hi) =>
                  have hie : (i.val % 2 == 1) = false := by
                    cases h1 : (i.val % 2 == 1) <;> simp [h1] at hi; rfl
                  have hvi : (layers[i.val] v).isSome = true := by simpa [hie] using hi
                  have hmod : i.val % 2 = 0 := by cases h1 : i.val % 2 <;> simp_all; omega
                  have hne : Ne i (Fin.mk (layers.length - 1) hlast_lt) := fun heq => by
                    have := congrArg Fin.val heq; simp at this; omega
                  have hw0 := hv.disjoint i (Fin.mk (layers.length - 1) hlast_lt) hne v hvi
                  simp [hlast_w] at hw0
              simp [hpf]
            . simp [hvw]
          have hcard : subsetCard (fun v => paritySupport layers false v || decide (v = w)) =
              oddPosSum (layers.map layerSize) + 1 := by
            rw [subsetCard_disjoint_or _ _ hdisj, subsetCard_singleton]
            simpa using subsetCard_paritySupport layers active false hv
          rw [<- hcard]
          apply subsetCard_mono
          intro v hv_or
          by_cases hvw : v = w
          . subst hvw
            have hfl : flipBit y v = x := flipBit_flipBit x v
            rw [hfl, hfx_b, hfy_nb]; cases b <;> rfl
          . have hv_par : paritySupport layers false v = true := by simpa [hvw] using hv_or
            match List.any_eq_true.mp hv_par with
            | Exists.intro i (And.intro _ hi) =>
              have hie : (i.val % 2 == 1) = false := by
                cases h1 : (i.val % 2 == 1) <;> simp [h1] at hi; rfl
              have hvi : (layers[i.val] v).isSome = true := by simpa [hie] using hi
              have hilt : i.val < layers.length - 1 := by
                have hlt := i.isLt
                have hmod : i.val % 2 = 0 := by cases h1 : i.val % 2 <;> simp_all; omega
                omega
              rw [hflip_y i v hilt hvi, hfy_nb, hie]
              cases b <;> rfl
        refine And.intro ?_ ?_
        . unfold c0Formula; simp only [List.length_map, heven]; simp
          exact Nat.le_trans hsx (sensAt_le_sensVal _ b hfx_b)
        . unfold c1Formula; simp only [List.length_map, heven]; simp
          exact Nat.le_trans hsy (sensAt_le_sensVal _ (!b) hfy_nb)
      | inr hodd =>
        -- Odd `r`: `f(x) = !b`, `f(y) = b`.
        have hfx_nb : evalLayerForm layers b x = !b := by simp [hfx, hodd]
        have hfy_b : evalLayerForm layers b y = b := by rw [hfy, hfx_nb]; cases b <;> rfl
        -- At `x`, all even-indexed (0-based) layers are sensitive -> `oddPosSum <= sensAt f x`.
        have hsx : oddPosSum (layers.map layerSize) <= sensAt (evalLayerForm layers b) x := by
          have hpc : subsetCard (paritySupport layers false) = oddPosSum (layers.map layerSize) := by
            simpa using subsetCard_paritySupport layers active false hv
          rw [<- hpc]
          apply subsetCard_mono
          intro v hv_par
          match List.any_eq_true.mp hv_par with
          | Exists.intro i (And.intro _ hi) =>
            have hie : (i.val % 2 == 1) = false := by cases h1 : (i.val % 2 == 1) <;> simp [h1] at hi; rfl
            have hvi : (layers[i.val] v).isSome = true := by simpa [hie] using hi
            rw [hflip_x i v hvi, hfx_nb, hie]
            cases b <;> rfl
        -- At `y`, all odd-indexed layers (0-based, each `i < r - 1`) plus `{w}` are sensitive.
        have hsy : evenPosSum (layers.map layerSize) + 1 <= sensAt (evalLayerForm layers b) y := by
          have hdisj : forall v, !(paritySupport layers true v && decide (v = w)) = true := fun v => by
            by_cases hvw : v = w
            . subst hvw
              have hpf : paritySupport layers true v = false := by
                apply Bool.eq_false_iff.mpr
                intro ht
                match List.any_eq_true.mp ht with
                | Exists.intro i (And.intro _ hi) =>
                  have hio : (i.val % 2 == 1) = true := by
                    cases h1 : (i.val % 2 == 1) <;> simp [h1] at hi; rfl
                  have hvi : (layers[i.val] v).isSome = true := by simpa [hio] using hi
                  have hmod : i.val % 2 = 1 := by simpa using hio
                  have hne : Ne i (Fin.mk (layers.length - 1) hlast_lt) := fun heq => by
                    have := congrArg Fin.val heq; simp at this; omega
                  have hw0 := hv.disjoint i (Fin.mk (layers.length - 1) hlast_lt) hne v hvi
                  simp [hlast_w] at hw0
              simp [hpf]
            . simp [hvw]
          have hcard : subsetCard (fun v => paritySupport layers true v || decide (v = w)) =
              evenPosSum (layers.map layerSize) + 1 := by
            rw [subsetCard_disjoint_or _ _ hdisj, subsetCard_singleton]
            simpa using subsetCard_paritySupport layers active true hv
          rw [<- hcard]
          apply subsetCard_mono
          intro v hv_or
          by_cases hvw : v = w
          . subst hvw
            have hfl : flipBit y v = x := flipBit_flipBit x v
            rw [hfl, hfx_nb, hfy_b]; cases b <;> rfl
          . have hv_par : paritySupport layers true v = true := by simpa [hvw] using hv_or
            match List.any_eq_true.mp hv_par with
            | Exists.intro i (And.intro _ hi) =>
              have hio : (i.val % 2 == 1) = true := by
                cases h1 : (i.val % 2 == 1) <;> simp [h1] at hi; rfl
              have hvi : (layers[i.val] v).isSome = true := by simpa [hio] using hi
              have hilt : i.val < layers.length - 1 := by
                have hlt := i.isLt
                have hmod : i.val % 2 = 1 := by simpa using hio
                omega
              rw [hflip_y i v hilt hvi, hfy_b, hio]
              cases b <;> rfl
        refine And.intro ?_ ?_
        . unfold c0Formula; simp only [List.length_map, hodd]; simp only [beq_self_eq_true, ite_true]
          exact Nat.le_trans hsy (sensAt_le_sensVal _ b hfy_b)
        . unfold c1Formula; simp only [List.length_map, hodd]; simp only [beq_self_eq_true, ite_true]
          exact Nat.le_trans hsx (sensAt_le_sensVal _ (!b) hfx_nb)

/-- Theorem 3.7 (`C_b` formula for any `LayerForm n` matching outer bit `lf.b`). -/
theorem thm3_7_same_bit {n : Nat} (lf : LayerForm n) :
    certVal lf.eval lf.b = c0Formula lf.layerStructure := by
  apply Nat.le_antisymm
  . apply (certVal_le_iff _ _ _).mpr
    intro alpha hfa
    match (layerForm_cert_upper lf.layers (fun _ => true) lf.b lf.valid alpha).1 hfa with
    | Exists.intro S (And.intro hS (And.intro _ hcard)) =>
      exact Nat.le_trans (certAt_le_of_isCert hS) hcard
  . exact Nat.le_trans (layerForm_sens_lower lf.valid lf.b).1 (sensVal_le_certVal lf.eval lf.b)

/-- Theorem 3.7 (`C_{!b}` formula for any `LayerForm n` opposite to outer bit `lf.b`). -/
theorem thm3_7_diff_bit {n : Nat} (lf : LayerForm n) :
    certVal lf.eval (!lf.b) = c1Formula lf.layerStructure := by
  apply Nat.le_antisymm
  . apply (certVal_le_iff _ _ _).mpr
    intro alpha hfa
    match (layerForm_cert_upper lf.layers (fun _ => true) lf.b lf.valid alpha).2 hfa with
    | Exists.intro S (And.intro hS (And.intro _ hcard)) =>
      exact Nat.le_trans (certAt_le_of_isCert hS) hcard
  . exact Nat.le_trans (layerForm_sens_lower lf.valid lf.b).2 (sensVal_le_certVal lf.eval (!lf.b))

/-- Theorem 3.7 (Li-Ingram-Zhang 2021): explicit formulas for BOTH `C_0(f_r)` AND `C_1(f_r)`
when `f_r` is a standard (`b = false`) nested canalizing function (valid for all `r >= 1`, hence `r >= 2`). -/
theorem thm3_7_standard {n : Nat} (lf : LayerForm n) (hb : lf.b = false) :
    certVal lf.eval false = c0Formula lf.layerStructure /\
    certVal lf.eval true = c1Formula lf.layerStructure := by
  have h0 := thm3_7_same_bit lf
  have h1 := thm3_7_diff_bit lf
  rw [hb] at h0 h1
  exact And.intro h0 h1

/-- Corollary 3.8 (Li-Ingram-Zhang 2021, with inline zero-BB `s(f) = C(f)`):
for any nested canalizing function `f` represented by `lf : LayerForm n`,
`C(f) = cMaxFormula lf.layerStructure` (uniquely determined by `<k_1, ..., k_r>`)
and `s(f) = C(f)`. -/
theorem cor3_8_cert_and_sens {n : Nat} (lf : LayerForm n) :
    cert lf.eval = cMaxFormula lf.layerStructure /\
    sens lf.eval = cert lf.eval /\
    sens lf.eval = cMaxFormula lf.layerStructure := by
  have h0 := thm3_7_same_bit lf
  have h1 := thm3_7_diff_bit lf
  have hcert : cert lf.eval = cMaxFormula lf.layerStructure := by
    rw [cert_eq_max_certVal]
    cases hb : lf.b
    . rw [hb] at h0 h1; simp only [Bool.not_false] at h1; rw [h0, h1]; exact Nat.max_comm _ _
    . rw [hb] at h0 h1; simp only [Bool.not_true] at h1; rw [h0, h1]; rfl
  have hsens_ge : cMaxFormula lf.layerStructure <= sens lf.eval := by
    have hlow := layerForm_sens_lower lf.valid lf.b
    have hs0 : c0Formula lf.layerStructure <= sens lf.eval :=
      Nat.le_trans hlow.1 (sensVal_le_sens lf.eval lf.b)
    have hs1 : c1Formula lf.layerStructure <= sens lf.eval :=
      Nat.le_trans hlow.2 (sensVal_le_sens lf.eval (!lf.b))
    unfold cMaxFormula; omega
  have hsens_eq : sens lf.eval = cert lf.eval :=
    Nat.le_antisymm (sens_le_cert lf.eval) (by rw [hcert]; exact hsens_ge)
  exact And.intro hcert (And.intro hsens_eq (hsens_eq.trans hcert))

/-- Layer-structure invariance corollary: any two NCFs with identical layer structure have
identical certificate complexity and sensitivity. -/
theorem cor3_8_layerStructure_determines_cert {n1 n2 : Nat}
    (lf1 : LayerForm n1) (lf2 : LayerForm n2)
    (hstruct : lf1.layerStructure = lf2.layerStructure) :
    cert lf1.eval = cert lf2.eval /\ sens lf1.eval = sens lf2.eval := by
  have c1 := cor3_8_cert_and_sens lf1
  have c2 := cor3_8_cert_and_sens lf2
  rw [c1.1, c2.1, c1.2.2, c2.2.2, hstruct]
  exact And.intro rfl rfl

end PNP.LiIZ21CertComplexityTheorem
