/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Garg21UniformMorphicWordsCore

/-!
# Valyuzhenich (2014) Module 1: Class `Q_l`, Circularity, Power-Freeness, and Lexicographic Order

This module formalizes the pure zero-Mathlib (`Init`-only) foundations of:
- Alexandr Valyuzhenich, *"On permutation complexity of fixed points of some uniform binary
  morphisms"*, *Discrete Mathematics & Theoretical Computer Science* (DMTCS), Vol. 16:3 (2014),
  pp. 95-128, `doi:10.46298/dmtcs.2096` (precursor *WORDS 2011 / EPTCS* 63:257-264).

## Main Components

1. **Binary Uniform Marked Morphisms and Class `Q_l` (Sections 2 and 4):**
   - Binary alphabet `Fin 2` (`b0`, `b1`, `flipBit`), block extraction `block`, `IsMarked`,
     `IsClassQl`, unified indexed characterization `ql_prop_idx`, and Section 4 examples
     (`thueMorseMorphism`, `exampleFamilyMorphism`, and non-member `exampleNonQlMorphism`).
   - Block-start structure (`ql_starts_with`, `ql_second_letter`), `(l + 1)`-run avoidance
     (`no_run_l_plus_one`), and Lemma 21(2) (`lemma21_part2`).
2. **Strengthened Proposition 3 (`L_w <= l^2`) and Block Interpretations:**
   - Unconditional sharpening of Proposition 3 from `L_w <= l^2 + 1` to `L_w <= l^2` for all
     `phi` in `Q_l` (`l >= 2`), handling `l = 2`, `l = 3`, and `l >= 4` cleanly without relying on
     Frid (1998/2000).
   - Zero-indexed block interpretations (`sliceBlock`, `IsInterpOn`, `ancOffset`, `ancStart`,
     `ancLen`, `ancRight`) and unique interpretation for `|u| >= l^2` (`unique_interp_of_ge_sq`).
3. **Proposition 6 (`(l^2 + 1)`-Power-Freeness) and Suffix Separation:**
   - Strong-induction proof of `(l^2 + 1)`-power-freeness (`prop6_power_free`) explicitly
     splitting aligned (`i = 0`) and unaligned (`0 < i < l`) block boundaries.
   - Consequences: `ql_aperiodic` and `ql_suffix_diff_bound` (`k < (j - i) * l^2`).
4. **Zero-Mathlib Lexicographic Order `lexLt` and Dyadic Order-Isomorphism:**
   - Finite comparison `wordLtBool`/`wordLt`, suffix order `lexLt`, computable `lexLtDec`,
     Proposition 2 (`prop2_prefix_lexLt`), exact `N`-bit dyadic partial sums `dyadicSum`,
     strict separation `dyadicSum_gap_of_lexLt`, order-isomorphism `lexLt_iff_dyadicSum_lt`,
     and the `01^omega` vs `10^omega` negative control (`dyadic_gap_fails_without_run_avoidance`).
5. **Proposition 1, Lemmas 1-5 (0-Indexed), and Section 10 Optimality of `Q_l`:**
   - Proposition 1 (`prop1_block_extremal`), Lemma 1 (`lemma1_block_start_extremal`),
     0-indexed Lemma 2 (`lemma2_blockRel_iff`, `lemma2_rel_determined`), generalized Lemma 3
     covering the same-block case `t' <= s'` (`same_partition_rel_or_aligned`,
     `lemma3_same_rel_or_aligned`), Lemma 4 (`lemma4_lift_lexLt`), Lemma 5
     (`lemma5_special_last_rel`), and Section 10 optimality (`sec10_ql_necessary_for_lemma1`).
-/

set_option autoImplicit false

namespace PNP.Valyuzhenich14ClassQlAndLexCore

open PNP.Garg21UniformMorphicWordsCore

/-! ## Section 1: Binary Alphabet, Indexed List Helpers, and Class `Q_l` -/

/-- Binary symbol `0` in `Fin 2`. -/
def b0 : Fin 2 := Fin.mk 0 (by decide)

/-- Binary symbol `1` in `Fin 2`. -/
def b1 : Fin 2 := Fin.mk 1 (by decide)

/-- Bit flip involution on `Fin 2`. -/
def flipBit (a : Fin 2) : Fin 2 := if a = b0 then b1 else b0

/-- Every element of `Fin 2` is either `b0` or `b1`. -/
theorem fin2_cases (a : Fin 2) : a = b0 \/ a = b1 := by
  cases a with
  | mk v hv => match v with | 0 => exact Or.inl rfl | 1 => exact Or.inr rfl | _ + 2 => omega

/-- `b0 != b1`. -/
theorem b0_ne_b1 : Ne b0 b1 := by decide

/-- `flipBit b0 = b1`. -/
theorem flipBit_b0 : flipBit b0 = b1 := rfl

/-- `flipBit b1 = b0`. -/
theorem flipBit_b1 : flipBit b1 = b0 := rfl

/-- `flipBit` is an involution. -/
theorem flipBit_flipBit (a : Fin 2) : flipBit (flipBit a) = a := by
  cases fin2_cases a with | inl h => subst h; rfl | inr h => subst h; rfl

/-- `flipBit a` differs from `a`. -/
theorem flipBit_ne (a : Fin 2) : Ne (flipBit a) a := by
  cases fin2_cases a with | inl h => subst h; decide | inr h => subst h; decide

/-- Two distinct binary symbols are bit flips of each other. -/
theorem eq_flipBit_of_ne {a b : Fin 2} (h : Ne a b) : b = flipBit a := by
  cases fin2_cases a with
  | inl ha =>
    subst ha
    cases fin2_cases b with | inl hb => exact absurd hb.symm h | inr hb => subst hb; rfl
  | inr ha =>
    subst ha
    cases fin2_cases b with | inl hb => subst hb; rfl | inr hb => exact absurd hb.symm h

/-- `(n / l) * l + n % l = n` helper. -/
theorem div_mul_add_mod (n l : Nat) : (n / l) * l + n % l = n := by
  have h := Nat.div_add_mod n l; rw [Nat.mul_comm] at h; exact h

/-- Element extraction from list equality. -/
theorem list_getElem_of_eq {alpha : Type} {xs ys : List alpha} (h : xs = ys) (t : Nat)
    (h1 : t < xs.length) (h2 : t < ys.length) : xs[t]'h1 = ys[t]'h2 := by
  subst h; rfl

/-- Element congruence for equal list indices. -/
theorem list_getElem_congr {alpha : Type} {xs : List alpha} {i j : Nat} (h : i = j)
    (hi : i < xs.length) (hj : j < xs.length) : xs[i]'hi = xs[j]'hj := by
  subst h; rfl

/-- The length-`l` image block `phi(a)` of a letter `a : Fin 2`. -/
def block {l : Nat} (phi : UniformMorphism 2 l) (a : Fin 2) : List (Fin 2) :=
  List.ofFn (phi.img a)

/-- Length of `block phi a` is `l`. -/
theorem block_length {l : Nat} (phi : UniformMorphism 2 l) (a : Fin 2) :
    (block phi a).length = l := by simp [block]

/-- Indexing into `block phi a` returns `phi.img a`. -/
theorem block_getElem {l : Nat} (phi : UniformMorphism 2 l) (a : Fin 2) (r : Nat)
    (hr : r < (block phi a).length) :
    (block phi a)[r]'hr = phi.img a (Fin.mk r (by rw [block_length] at hr; exact hr)) := by
  simp [block]

/-- `applyWord phi [a]` equals `block phi a`. -/
theorem applyWord_singleton {l : Nat} (phi : UniformMorphism 2 l) (a : Fin 2) :
    applyWord phi [a] = block phi a := by simp [applyWord, block]

/-- The fixed-point infinite binary word `omega = phi^omega(0)` (0-indexed). -/
def omegaOf {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) : Nat -> Fin 2 :=
  morphicWord phi hl b0

/-- Fixed-point equation `omegaOf phi hl (q * l + rem) = phi.img (omegaOf phi hl q) rem`. -/
theorem omegaOf_step {l : Nat} {phi : UniformMorphism 2 l} (hl : 2 <= l)
    (hprol : IsProlongableOn phi (by omega) b0) (q rem : Nat) (hrem : rem < l) :
    omegaOf phi hl (q * l + rem) = phi.img (omegaOf phi hl q) (Fin.mk rem hrem) :=
  morphicWord_step phi hl b0 hprol q rem hrem

/-- Direct evaluation `omegaOf phi hl m = phi.img (omegaOf phi hl (m / l)) (m % l)`. -/
theorem omegaOf_div_mod {l : Nat} {phi : UniformMorphism 2 l} (hl : 2 <= l)
    (hprol : IsProlongableOn phi (by omega) b0) (m : Nat) :
    omegaOf phi hl m = phi.img (omegaOf phi hl (m / l)) (Fin.mk (m % l) (Nat.mod_lt m (by omega))) := by
  have h := omegaOf_step hl hprol (m / l) (m % l) (Nat.mod_lt m (by omega))
  rwa [div_mul_add_mod] at h

/-- Prefix relation on finite lists. -/
def IsPrefixOf {alpha : Type} (u v : List alpha) : Prop := Exists fun suf => u ++ suf = v

/-- Suffix relation on finite lists. -/
def IsSuffixOf {alpha : Type} (u v : List alpha) : Prop := Exists fun pre => pre ++ u = v

/-- Indexed characterization of `IsSubwordOf`. -/
theorem isSubwordOf_iff_idx {alpha : Type} (u v : List alpha) :
    IsSubwordOf u v <->
      Exists fun p => p + u.length <= v.length /\
        forall t (ht : t < u.length) (hpt : p + t < v.length), v[p + t]'hpt = u[t]'ht := by
  constructor
  . intro h
    cases h with
    | intro p hp =>
      refine Exists.intro p (And.intro hp.1 ?_)
      intro t ht hpt
      have h1 : t < ((v.drop p).take u.length).length := by simp; omega
      have heq := list_getElem_of_eq hp.2 t h1 ht
      rwa [List.getElem_take, List.getElem_drop] at heq
  . intro h
    cases h with
    | intro p hp =>
      refine Exists.intro p (And.intro hp.1 ?_)
      apply List.ext_getElem (by simp; omega)
      intro t h1 h2
      rw [List.getElem_take, List.getElem_drop]
      exact hp.2 t h2 (by omega)

/-- Indexed characterization of `IsSuffixOf`. -/
theorem isSuffixOf_iff_idx {alpha : Type} (u v : List alpha) :
    IsSuffixOf u v <->
      u.length <= v.length /\
      forall t (ht : t < u.length) (hpt : v.length - u.length + t < v.length),
        v[v.length - u.length + t]'hpt = u[t]'ht := by
  constructor
  . intro h
    cases h with
    | intro pre hpre =>
      have hlen : pre.length + u.length = v.length := by
        have := congrArg List.length hpre; rwa [List.length_append] at this
      refine And.intro (by omega) ?_
      intro t ht hpt
      have h1 := list_getElem_of_eq hpre (pre.length + t) (by simp; omega) (by omega)
      rw [List.getElem_append_right (by omega)] at h1
      have hsub : pre.length + t - pre.length = t := by omega
      have hpre_eq : v.length - u.length = pre.length := by omega
      simpa [hpre_eq, hsub] using h1.symm
  . intro h
    refine Exists.intro (v.take (v.length - u.length)) ?_
    apply List.ext_getElem (by simp; omega)
    intro t h1 h2
    have htl : (v.take (v.length - u.length)).length = v.length - u.length := by
      rw [List.length_take]; omega
    by_cases hlt : t < v.length - u.length
    . rw [List.getElem_append_left (by omega), List.getElem_take]
    . rw [List.getElem_append_right (by omega)]
      have hidx : v.length - u.length + (t - (v.take (v.length - u.length)).length) = t := by omega
      have hres := h.2 (t - (v.take (v.length - u.length)).length) (by omega) (by omega)
      exact hres.symm.trans (list_getElem_congr hidx (by omega) h2)

/-- Membership as a subword of either block `phi(0)` or `phi(1)`. -/
def InEitherBlock {l : Nat} (phi : UniformMorphism 2 l) (u : List (Fin 2)) : Prop :=
  IsSubwordOf u (block phi b0) \/ IsSubwordOf u (block phi b1)

/-- Membership as a suffix of either block `phi(0)` or `phi(1)`. -/
def IsSuffixOfEitherBlock {l : Nat} (phi : UniformMorphism 2 l) (u : List (Fin 2)) : Prop :=
  IsSuffixOf u (block phi b0) \/ IsSuffixOf u (block phi b1)

/-- A binary `l`-uniform morphism (`l >= 2`) is marked when its two blocks have distinct first
letters and distinct last letters. -/
def IsMarked {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) : Prop :=
  Ne (phi.img b0 (Fin.mk 0 (by omega))) (phi.img b1 (Fin.mk 0 (by omega))) /\
  Ne (phi.img b0 (Fin.mk (l - 1) (by omega))) (phi.img b1 (Fin.mk (l - 1) (by omega)))

/-- Section 4 class `Q_l`: marked `l`-uniform binary morphism (`l >= 2`) with `phi(0)` starting
with `0` and satisfying Properties 1 and 2 of Valyuzhenich (2014). -/
structure IsClassQl {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) : Prop where
  -- `phi` is a marked morphism.
  marked : IsMarked phi hl
  -- `phi(0)` starts with `0` (prolongable on `0`).
  prol : IsProlongableOn phi (by omega) b0
  -- Property 1: if `phi(0) = 0 u 0 x`, then `0 u 1` is not a subword of `phi(0)` or `phi(1)`
  -- and `0 u` is not a suffix of `phi(0)` or `phi(1)`.
  prop1 : forall u x : List (Fin 2),
    b0 :: u ++ [b0] ++ x = block phi b0 ->
      Not (InEitherBlock phi (b0 :: u ++ [b1])) /\ Not (IsSuffixOfEitherBlock phi (b0 :: u))
  -- Property 2: if `phi(1) = 1 u 1 x`, then `1 u 0` is not a subword of `phi(0)` or `phi(1)`
  -- and `1 u` is not a suffix of `phi(0)` or `phi(1)`.
  prop2 : forall u x : List (Fin 2),
    b1 :: u ++ [b1] ++ x = block phi b1 ->
      Not (InEitherBlock phi (b1 :: u ++ [b0])) /\ Not (IsSuffixOfEitherBlock phi (b1 :: u))

/-- Unified symmetric form of Properties 1 and 2 for any letter `a : Fin 2`. -/
theorem ql_prop {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l} (hql : IsClassQl phi hl)
    (a : Fin 2) (u x : List (Fin 2)) (h : a :: u ++ [a] ++ x = block phi a) :
    Not (InEitherBlock phi (a :: u ++ [flipBit a])) /\ Not (IsSuffixOfEitherBlock phi (a :: u)) := by
  cases fin2_cases a with
  | inl ha => subst ha; exact hql.prop1 u x h
  | inr ha => subst ha; exact hql.prop2 u x h

/-- For any marked prolongable binary morphism, `phi(a)` starts with `a`. -/
theorem marked_starts_with {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hmark : IsMarked phi hl) (hprol : IsProlongableOn phi (by omega) b0) (a : Fin 2) :
    phi.img a (Fin.mk 0 (by omega)) = a := by
  cases fin2_cases a with
  | inl ha => subst ha; exact hprol
  | inr ha =>
    subst ha
    have h0 : phi.img b0 (Fin.mk 0 (by omega)) = b0 := hprol
    have hne := hmark.1; rw [h0] at hne
    exact eq_flipBit_of_ne hne

/-- For `phi in Q_l`, `phi(a)` starts with `a`. -/
theorem ql_starts_with {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (a : Fin 2) : phi.img a (Fin.mk 0 (by omega)) = a :=
  marked_starts_with hql.marked hql.prol a

/-- Markedness implies the first letter of `phi(a)` uniquely identifies `a`. -/
theorem marked_eq_of_first_eq {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hmark : IsMarked phi hl) {a b : Fin 2}
    (h : phi.img a (Fin.mk 0 (by omega)) = phi.img b (Fin.mk 0 (by omega))) : a = b := by
  cases fin2_cases a with
  | inl ha =>
    subst ha
    cases fin2_cases b with
    | inl hb => exact hb.symm
    | inr hb => subst hb; exact absurd h hmark.1
  | inr ha =>
    subst ha
    cases fin2_cases b with
    | inl hb => subst hb; exact absurd h.symm hmark.1
    | inr hb => exact hb.symm

/-- Markedness implies the last letter of `phi(a)` uniquely identifies `a`. -/
theorem marked_eq_of_last_eq {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hmark : IsMarked phi hl) {a b : Fin 2}
    (h : phi.img a (Fin.mk (l - 1) (by omega)) = phi.img b (Fin.mk (l - 1) (by omega))) : a = b := by
  cases fin2_cases a with
  | inl ha =>
    subst ha
    cases fin2_cases b with
    | inl hb => exact hb.symm
    | inr hb => subst hb; exact absurd h hmark.2
  | inr ha =>
    subst ha
    cases fin2_cases b with
    | inl hb => subst hb; exact absurd h.symm hmark.2
    | inr hb => exact hb.symm

/-- Indexed form of `IsClassQl`: whenever `1 <= k < l` and `phi.img a k = a`, the length-`k`
prefix of `phi(a)` followed by `flipBit a` cannot appear in any block `phi(c)`, and the length-`k`
prefix of `phi(a)` cannot be a suffix of any block `phi(c)`. -/
theorem ql_prop_idx {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l} (hql : IsClassQl phi hl)
    (a : Fin 2) {k : Nat} (hk1 : 1 <= k) (hkl : k < l) (hak : phi.img a (Fin.mk k hkl) = a) :
    (forall (c : Fin 2) (p : Nat) (hpl : p + k + 1 <= l),
      (forall t (ht : t < k), phi.img c (Fin.mk (p + t) (by omega)) = phi.img a (Fin.mk t (by omega))) ->
      Ne (phi.img c (Fin.mk (p + k) (by omega))) (flipBit a)) /\
    (forall (c : Fin 2), Not (forall t (ht : t < k),
      phi.img c (Fin.mk (l - k + t) (by omega)) = phi.img a (Fin.mk t (by omega)))) := by
  let u := ((block phi a).drop 1).take (k - 1)
  let x := (block phi a).drop (k + 1)
  have hulen : u.length = k - 1 := by simp [u, block_length]; omega
  have hdecomp : a :: u ++ [a] ++ x = block phi a := by
    apply List.ext_getElem (by simp [hulen, x, block_length]; omega)
    intro t h1 h2
    have htl : t < l := by rw [block_length] at h2; exact h2
    rw [block_getElem]
    have hpreLen : (a :: u ++ [a]).length = k + 1 := by simp [hulen]; omega
    by_cases htk1 : t < k + 1
    . rw [List.getElem_append_left (by omega)]
      by_cases htk : t < k
      . match t with
        | 0 => simp [ql_starts_with hql]
        | t' + 1 =>
          simp only [List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_left (by omega)]
          simp [u, List.getElem_take, block_getElem]
      . have hteq : t = k := by omega
        subst hteq
        cases t with
        | zero => omega
        | succ k' =>
          simp only [List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_right (by omega)]
          have : k' - u.length = 0 := by omega
          simpa [this] using hak.symm
    . rw [List.getElem_append_right (by omega)]
      simp only [x, List.getElem_drop, block_getElem]
      congr 1; apply Fin.ext; dsimp only; rw [hpreLen]; omega
  have hqp := ql_prop hql a u x hdecomp
  have hau_get : forall t (ht : t < k),
      (a :: u)[t]'(by simp [hulen]; omega) = phi.img a (Fin.mk t (by omega)) := by
    intro t ht
    match t with
    | 0 => simp [ql_starts_with hql]
    | t' + 1 => simp [u, List.getElem_take, block_getElem]
  refine And.intro ?_ ?_
  . intro c p hpl hmatch hlast
    apply hqp.1
    have hsub : IsSubwordOf (a :: u ++ [flipBit a]) (block phi c) := by
      rw [isSubwordOf_iff_idx]
      refine Exists.intro p (And.intro (by rw [block_length]; simp [hulen]; omega) ?_)
      intro t ht hpt
      rw [block_getElem]
      by_cases htk : t < k
      . have h1 := hmatch t htk
        match t with
        | 0 => simpa [ql_starts_with hql] using h1
        | t' + 1 =>
          simp only [List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_left (by omega)]
          have := hau_get (t' + 1) htk
          simpa [List.getElem_cons_succ] using h1.trans this.symm
      . have hteq : t = k := by simp [hulen] at ht; omega
        subst hteq
        cases t with
        | zero => omega
        | succ k' =>
          simp only [List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_right (by omega)]
          have : k' - u.length = 0 := by omega
          simpa [this] using hlast
    cases fin2_cases c with
    | inl hc => rw [hc] at hsub; exact Or.inl hsub
    | inr hc => rw [hc] at hsub; exact Or.inr hsub
  . intro c hmatch
    apply hqp.2
    have hsuf : IsSuffixOf (a :: u) (block phi c) := by
      rw [isSuffixOf_iff_idx]
      refine And.intro (by rw [block_length]; simp [hulen]; omega) ?_
      intro t ht hpt
      have htk : t < k := by simp [hulen] at ht; omega
      rw [block_getElem]
      have hlen_sub : (block phi c).length - (a :: u).length = l - k := by
        rw [block_length]; simp [hulen]; omega
      have hres := (hmatch t htk).trans (hau_get t htk).symm
      rw [<- hres]; congr 1; apply Fin.ext; dsimp only; omega
    cases fin2_cases c with
    | inl hc => rw [hc] at hsuf; exact Or.inl hsuf
    | inr hc => rw [hc] at hsuf; exact Or.inr hsuf

/-- For every `phi in Q_l`, the second letter of `phi(a)` is `flipBit a` (`phi(0) = 01...`,
`phi(1) = 10...`). -/
theorem ql_second_letter {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (a : Fin 2) : phi.img a (Fin.mk 1 (by omega)) = flipBit a := by
  apply Classical.byContradiction
  intro hne
  have h1 : phi.img a (Fin.mk 1 (by omega)) = a := by
    have := eq_flipBit_of_ne (Ne.symm hne); rwa [flipBit_flipBit] at this
  have hqp := ql_prop_idx hql a (k := 1) (by omega) (by omega) h1
  by_cases hall : forall r (hr : r < l), phi.img a (Fin.mk r hr) = a
  . exact hqp.2 a (fun t ht => by
      have ht0 : t = 0 := by omega
      subst ht0; rw [hall _ _, ql_starts_with hql])
  . have hex : Exists fun r => Exists fun hr : r < l => Ne (phi.img a (Fin.mk r hr)) a := by
      apply Classical.byContradiction
      intro hno; apply hall; intro r hr
      exact Classical.byContradiction (fun h => hno (Exists.intro r (Exists.intro hr h)))
    cases exists_min_nat (fun r => Exists fun hr : r < l => Ne (phi.img a (Fin.mk r hr)) a) hex with
    | intro r hr =>
      cases hr.1 with
      | intro hrl hrne =>
        have hrpos : 1 <= r := by
          cases r with | zero => exact absurd (ql_starts_with hql a) hrne | succ _ => omega
        have hprev : phi.img a (Fin.mk (r - 1) (by omega)) = a :=
          Classical.byContradiction (fun h => hr.2 (r - 1) (by omega) (Exists.intro (by omega) h))
        have hcurr : phi.img a (Fin.mk r hrl) = flipBit a := eq_flipBit_of_ne (Ne.symm hrne)
        have hbad := hqp.1 a (r - 1) (by omega) (fun t ht => by
          have ht0 : t = 0 := by omega
          subst ht0; simpa [ql_starts_with hql] using hprev)
        have hidx : r - 1 + 1 = r := by omega
        exact hbad (by simpa [hidx] using hcurr)

/-- Every fixed point `omega` of `phi in Q_l` avoids `(l + 1)` consecutive equal letters. -/
theorem no_run_l_plus_one {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (m : Nat) (a : Fin 2) :
    Exists fun t => t < l + 1 /\ Ne (omegaOf phi hl (m + t)) a := by
  have pick : forall t, t + 1 < l + 1 -> Ne (omegaOf phi hl (m + t)) (omegaOf phi hl (m + (t + 1))) ->
      Exists fun s => s < l + 1 /\ Ne (omegaOf phi hl (m + s)) a := by
    intro t ht hne
    by_cases h1 : omegaOf phi hl (m + t) = a
    . exact Exists.intro (t + 1) (And.intro ht (fun h2 => hne (h1.trans h2.symm)))
    . exact Exists.intro t (And.intro (by omega) h1)
  have hcut : forall q, Ne (omegaOf phi hl (q * l)) (omegaOf phi hl (q * l + 1)) := by
    intro q
    have h0 := omegaOf_step hl hql.prol q 0 (by omega)
    have h1 := omegaOf_step hl hql.prol q 1 (by omega)
    rw [Nat.add_zero, ql_starts_with hql] at h0
    rw [ql_second_letter hql] at h1
    rw [h0, h1]; exact Ne.symm (flipBit_ne _)
  by_cases hmod : m % l = 0
  . apply pick 0 (by omega)
    have hm : m = (m / l) * l := by have := div_mul_add_mod m l; omega
    rw [Nat.add_zero, hm]; exact hcut (m / l)
  . let off := l - m % l
    have hmod_lt : m % l < l := Nat.mod_lt m (by omega)
    apply pick off (by omega)
    have hq : m + off = (m / l + 1) * l := by have := div_mul_add_mod m l; rw [Nat.succ_mul]; omega
    have hq1 : m + (off + 1) = (m / l + 1) * l + 1 := by omega
    rw [hq, hq1]; exact hcut (m / l + 1)

/-- `applyWord phi` preserves `IsSubwordOf`. -/
theorem applyWord_isSubwordOf {l : Nat} (phi : UniformMorphism 2 l) {u v : List (Fin 2)}
    (h : IsSubwordOf u v) : IsSubwordOf (applyWord phi u) (applyWord phi v) := by
  cases h with
  | intro p hp =>
    have hv : v = v.take p ++ u ++ v.drop (p + u.length) := by
      have h1 := List.take_append_drop p v
      have h2 := List.take_append_drop u.length (v.drop p)
      rw [hp.2, List.drop_drop] at h2; rw [<- h2] at h1
      rw [List.append_assoc]; exact h1.symm
    rw [hv, applyWord_append, applyWord_append]
    exact isSubwordOf_of_append _ _ _

/-- `iterApply phi n [b0]` equals the length-`l^n` prefix of `omegaOf phi hl`. -/
theorem iterApply_b0_eq_factor {l : Nat} {phi : UniformMorphism 2 l} (hl : 2 <= l)
    (hprol : IsProlongableOn phi (by omega) b0) (n : Nat) :
    iterApply phi n [b0] = factor (omegaOf phi hl) 0 (l ^ n) := by
  have hb := morphicWord_iter_block phi hl b0 hprol n 0
  simp only [Nat.zero_mul, morphicWord_zero] at hb; exact hb.symm

/-- Monotonicity of `iterApply phi k [b0]` as a subword of `iterApply phi m [b0]` for `k <= m`. -/
theorem iterApply_b0_isSubwordOf_mono {l : Nat} {phi : UniformMorphism 2 l} (hl : 2 <= l)
    (hprol : IsProlongableOn phi (by omega) b0) {k m : Nat} (hkm : k <= m) :
    IsSubwordOf (iterApply phi k [b0]) (iterApply phi m [b0]) := by
  rw [iterApply_b0_eq_factor hl hprol k, iterApply_b0_eq_factor hl hprol m]
  refine Exists.intro 0 (And.intro ?_ ?_)
  . rw [factor_length, factor_length, Nat.zero_add]; exact Nat.pow_le_pow_right (by omega) hkm
  . rw [List.drop_zero, factor_length]
    exact factor_take _ 0 (l ^ m) (l ^ k) (Nat.pow_le_pow_right (by omega) hkm)

/-- **Lemma 21(2) (Valyuzhenich 2014, p. 122):** For every `phi in Q_l`, `phi^3(0)` contains
every length-2 factor of `omega = phi^omega(0)`. -/
theorem lemma21_part2 {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (a b : Fin 2)
    (hfac : IsFactorOf [a, b] (omegaOf phi hl)) :
    IsSubwordOf [a, b] (iterApply phi 3 [b0]) := by
  have hsub01_p1 : IsSubwordOf [b0, b1] (iterApply phi 1 [b0]) := by
    rw [iterApply_b0_eq_factor hl hql.prol 1, isSubwordOf_iff_idx]
    refine Exists.intro 0 (And.intro (by rw [factor_length]; simp; omega) ?_)
    intro t ht hpt
    rw [factor_getElem]
    match t with
    | 0 => rfl
    | 1 =>
      have := omegaOf_step hl hql.prol 0 1 (by omega)
      simpa [omegaOf, morphicWord_zero, ql_second_letter hql, flipBit_b0] using this
  have hsub_blk_p2 : forall c : Fin 2, IsSubwordOf (block phi c) (iterApply phi 2 [b0]) := by
    intro c
    have hc : IsSubwordOf [c] (iterApply phi 1 [b0]) := by
      cases fin2_cases c with
      | inl hc => subst hc; exact isSubwordOf_trans (Exists.intro 0 (And.intro (by decide) rfl)) hsub01_p1
      | inr hc => subst hc; exact isSubwordOf_trans (Exists.intro 1 (And.intro (by decide) rfl)) hsub01_p1
    have := applyWord_isSubwordOf phi hc; rwa [applyWord_singleton] at this
  have hsub10_p2 : IsSubwordOf [b1, b0] (iterApply phi 2 [b0]) := by
    have h10 : IsSubwordOf [b1, b0] (block phi b1) := by
      rw [isSubwordOf_iff_idx]
      refine Exists.intro 0 (And.intro (by rw [block_length]; simp; omega) ?_)
      intro t ht hpt; rw [block_getElem]
      match t with
      | 0 => exact ql_starts_with hql b1
      | 1 => exact ql_second_letter hql b1
    exact isSubwordOf_trans h10 (hsub_blk_p2 b1)
  by_cases hab : a = b
  . subst hab
    have hlast_ne := hql.marked.2
    by_cases hlast0 : phi.img b0 (Fin.mk (l - 1) (by omega)) = b1
    . have hlast1 : phi.img b1 (Fin.mk (l - 1) (by omega)) = b0 := by
        rw [hlast0] at hlast_ne; exact eq_flipBit_of_ne hlast_ne
      have hpair : forall x y z : Fin 2, phi.img x (Fin.mk (l - 1) (by omega)) = z -> y = z ->
          IsSubwordOf [z, z] (applyWord phi [x, y]) := by
        intro x y z hx hy
        rw [isSubwordOf_iff_idx]
        refine Exists.intro (l - 1) (And.intro (by simp [applyWord_length]; omega) ?_)
        intro t ht hpt
        rw [applyWord_getElem phi (by omega)]
        match t with
        | 0 =>
          have hd : (l - 1) / l = 0 := Nat.div_eq_of_lt (by omega)
          have hm : (l - 1) % l = l - 1 := Nat.mod_eq_of_lt (by omega)
          simpa [Nat.add_zero, hd, hm] using hx
        | 1 =>
          have hk : l - 1 + 1 = l := by omega
          have hd : l / l = 1 := Nat.div_self (by omega)
          have hm : l % l = 0 := Nat.mod_self l
          simpa [hk, hd, hm, hy] using ql_starts_with hql y
      cases fin2_cases a with
      | inl ha =>
        subst ha
        exact isSubwordOf_trans (hpair b1 b0 b0 hlast1 rfl) (applyWord_isSubwordOf phi hsub10_p2)
      | inr ha =>
        subst ha
        have h2 : IsSubwordOf (applyWord phi [b0, b1]) (iterApply phi 2 [b0]) :=
          applyWord_isSubwordOf phi hsub01_p1
        exact isSubwordOf_trans (isSubwordOf_trans (hpair b0 b1 b1 hlast0 rfl) h2)
          (iterApply_b0_isSubwordOf_mono hl hql.prol (k := 2) (m := 3) (by omega))
    . have hlast0' : phi.img b0 (Fin.mk (l - 1) (by omega)) = b0 := by
        have := eq_flipBit_of_ne (Ne.symm hlast0); rwa [flipBit_b1] at this
      have hlast1' : phi.img b1 (Fin.mk (l - 1) (by omega)) = b1 := by
        rw [hlast0'] at hlast_ne; exact eq_flipBit_of_ne hlast_ne
      have hlast_id : forall c : Fin 2, phi.img c (Fin.mk (l - 1) (by omega)) = c := fun c => by
        cases fin2_cases c with
        | inl hc => rw [hc]; exact hlast0'
        | inr hc => rw [hc]; exact hlast1'
      have hex : Exists fun i => omegaOf phi hl i = a /\ omegaOf phi hl (i + 1) = a := by
        cases hfac with
        | intro i hi =>
          refine Exists.intro i (And.intro ?_ ?_)
          . have := list_getElem_of_eq hi 0 (by rw [factor_length]; simp) (by simp)
            simpa [factor_getElem] using this
          . have := list_getElem_of_eq hi 1 (by rw [factor_length]; simp) (by simp)
            simpa [factor_getElem] using this
      cases exists_min_nat (fun i => omegaOf phi hl i = a /\ omegaOf phi hl (i + 1) = a) hex with
      | intro i hi =>
        by_cases hbound : i % l < l - 1
        . have hsub_blk : IsSubwordOf [a, a] (block phi (omegaOf phi hl (i / l))) := by
            rw [isSubwordOf_iff_idx]
            refine Exists.intro (i % l) (And.intro (by rw [block_length]; simp; omega) ?_)
            intro t ht hpt; rw [block_getElem]
            have hdiv := div_mul_add_mod i l
            match t with
            | 0 =>
              have hst := omegaOf_step hl hql.prol (i / l) (i % l) (by omega)
              rw [hdiv] at hst; simpa using hst.symm.trans hi.1.1
            | 1 =>
              have hst := omegaOf_step hl hql.prol (i / l) (i % l + 1) (by omega)
              have hdiv1 : (i / l) * l + (i % l + 1) = i + 1 := by omega
              rw [hdiv1] at hst; simpa using hst.symm.trans hi.1.2
          exact isSubwordOf_trans (isSubwordOf_trans hsub_blk (hsub_blk_p2 _))
            (iterApply_b0_isSubwordOf_mono hl hql.prol (by omega))
        . have hmod : i % l = l - 1 := by have := Nat.mod_lt i (by omega : 0 < l); omega
          have hiq : i = (i / l) * l + (l - 1) := by have := div_mul_add_mod i l; omega
          have hwq : omegaOf phi hl (i / l) = a := by
            have hst := omegaOf_step hl hql.prol (i / l) (l - 1) (by omega)
            rw [<- hiq, hlast_id] at hst; exact hst.symm.trans hi.1.1
          have hwq1 : omegaOf phi hl (i / l + 1) = a := by
            have hst := omegaOf_step hl hql.prol (i / l + 1) 0 (by omega)
            have hiq1 : (i / l + 1) * l + 0 = i + 1 := by rw [Nat.succ_mul]; omega
            rw [hiq1, ql_starts_with hql] at hst; exact hst.symm.trans hi.1.2
          have hql_lt : i / l < i := by have := Nat.mul_le_mul_left (i / l) hl; omega
          exact absurd (And.intro hwq hwq1) (hi.2 (i / l) hql_lt)
  . cases fin2_cases a with
    | inl ha =>
      subst ha; have hb := eq_flipBit_of_ne hab; subst hb
      exact isSubwordOf_trans hsub01_p1 (iterApply_b0_isSubwordOf_mono hl hql.prol (by omega))
    | inr ha =>
      subst ha; have hb := eq_flipBit_of_ne hab; subst hb
      exact isSubwordOf_trans hsub10_p2 (iterApply_b0_isSubwordOf_mono hl hql.prol (by omega))

/-! ## Section 2: Concrete Section 4 Examples -/

/-- The Thue-Morse morphism `0 -> 01`, `1 -> 10` (`l = 2`). -/
def thueMorseMorphism : UniformMorphism 2 2 where
  img a r := if r.val = 0 then a else flipBit a

/-- The Thue-Morse morphism belongs to class `Q_2`. -/
theorem thueMorse_isClassQl : IsClassQl thueMorseMorphism (by decide) where
  marked := And.intro (by decide) (by decide)
  prol := rfl
  prop1 := by
    intro u x h
    have hbl : block thueMorseMorphism b0 = [b0, b1] := by decide
    rw [hbl] at h
    have hlen := congrArg List.length h; simp at hlen
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hx0 : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu0; subst hx0; simp at h; exact absurd h (by decide)
  prop2 := by
    intro u x h
    have hbl : block thueMorseMorphism b1 = [b1, b0] := by decide
    rw [hbl] at h
    have hlen := congrArg List.length h; simp at hlen
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hx0 : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu0; subst hx0; simp at h; exact absurd h (by decide)

/-- Section 4 non-example morphism `phi(0) = 01011`, `phi(1) = 10000` (`l = 5`). -/
def exampleNonQlMorphism : UniformMorphism 2 5 where
  img a r := if a = b0 then (if r.val = 0 \/ r.val = 2 then b0 else b1) else (if r.val = 0 then b1 else b0)

/-- Section 4 non-example `0 -> 01011, 1 -> 10000` does NOT belong to `Q_5`. -/
theorem exampleNonQl_not_isClassQl : Not (IsClassQl exampleNonQlMorphism (by decide)) := by
  intro hql
  have hdec : b0 :: [b1] ++ [b0] ++ [b1, b1] = block exampleNonQlMorphism b0 := by decide
  exact (hql.prop1 [b1] [b1, b1] hdec).1 (Or.inl (Exists.intro 2 (And.intro (by decide) (by decide))))

/-- Section 4 infinite family `phi(0) = 0 1^{2n} 0 1^n`, `phi(1) = 1 0^{2n} 1 0^n` (`n >= 2`). -/
def exampleFamilyMorphism (n : Nat) : UniformMorphism 2 (3 * n + 2) where
  img a r := if r.val = 0 \/ r.val = 2 * n + 1 then a else flipBit a

/-- Every morphism in Valyuzhenich's Section 4 family (`n >= 2`) belongs to `Q_{3n+2}`. -/
theorem exampleFamily_isClassQl (n : Nat) (hn : 2 <= n) :
    IsClassQl (exampleFamilyMorphism n) (by omega) := by
  have hsym : forall (a : Fin 2) (u x : List (Fin 2)),
      a :: u ++ [a] ++ x = block (exampleFamilyMorphism n) a ->
      Not (InEitherBlock (exampleFamilyMorphism n) (a :: u ++ [flipBit a])) /\
      Not (IsSuffixOfEitherBlock (exampleFamilyMorphism n) (a :: u)) := by
    intro a u x h
    have hidx : u.length + 1 < 3 * n + 2 := by
      have := congrArg List.length h; rw [block_length] at this; simp at this; omega
    have hat : (exampleFamilyMorphism n).img a (Fin.mk (u.length + 1) hidx) = a := by
      have h1 := list_getElem_of_eq h (u.length + 1) (by simp) (by rw [block_length]; exact hidx)
      rw [block_getElem, List.getElem_append_left (by simp)] at h1
      simp only [List.cons_append, List.getElem_cons_succ, List.getElem_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem_singleton] at h1
      exact h1.symm
    simp only [exampleFamilyMorphism] at hat
    have hulen : u.length = 2 * n := by
      by_cases hc : u.length = 2 * n
      . exact hc
      . have hnot : Not (u.length + 1 = 0 \/ u.length + 1 = 2 * n + 1) := by omega
        simp only [hnot, ite_false] at hat; exact absurd hat (flipBit_ne a)
    have hufill : forall t (ht : t < 2 * n), u[t]'(by omega) = flipBit a := by
      intro t ht
      have h1 := list_getElem_of_eq h (t + 1) (by simp; omega) (by rw [block_length]; omega)
      rw [block_getElem, List.getElem_append_left (by simp; omega)] at h1
      simp only [List.cons_append, List.getElem_cons_succ,
        List.getElem_append_left (by omega : t < u.length), exampleFamilyMorphism] at h1
      have hnot : Not (t + 1 = 0 \/ t + 1 = 2 * n + 1) := by omega
      simp only [hnot, ite_false] at h1; exact h1
    refine And.intro ?_ ?_
    . intro hin
      have hno : forall c : Fin 2, Not (IsSubwordOf (a :: u ++ [flipBit a]) (block (exampleFamilyMorphism n) c)) := by
        intro c hsub
        rw [isSubwordOf_iff_idx] at hsub
        cases hsub with
        | intro p hp =>
          have hpl : p + (2 * n + 2) <= 3 * n + 2 := by
            have := hp.1; rw [block_length] at this; simp [hulen] at this; omega
          have hget : forall t (ht : t < 2 * n + 2),
              (exampleFamilyMorphism n).img c (Fin.mk (p + t) (by omega)) =
                (a :: u ++ [flipBit a])[t]'(by simp [hulen]; omega) := fun t ht => by
            have := hp.2 t (by simp [hulen]; omega) (by rw [block_length]; omega)
            rwa [block_getElem] at this
          have h0 := hget 0 (by omega); simp only [exampleFamilyMorphism] at h0
          have h2 := hget (2 * n + 1) (by omega)
          have h2rhs : (a :: u ++ [flipBit a])[2 * n + 1]'(by simp [hulen]) = flipBit a := by
            simp only [List.cons_append, List.getElem_cons_succ]
            rw [List.getElem_append_right (by omega)]
            have hz0 : 2 * n - u.length = 0 := by omega
            simp [hz0]
          rw [h2rhs] at h2; simp only [exampleFamilyMorphism] at h2
          by_cases hc : c = a
          . subst c
            by_cases hp0 : p = 0
            . subst hp0
              have hy2 : 0 + (2 * n + 1) = 0 \/ 0 + (2 * n + 1) = 2 * n + 1 := Or.inr (by omega)
              simp only [hy2, ite_true] at h2; exact absurd h2 (Ne.symm (flipBit_ne a))
            . have hnot : Not (p + 0 = 0 \/ p + 0 = 2 * n + 1) := by omega
              simp only [hnot, ite_false] at h0; exact absurd h0 (flipBit_ne a)
          . have hcf : c = flipBit a := eq_flipBit_of_ne (Ne.symm hc); subst c
            have hp_pos : 1 <= p := by
              by_cases hz : p = 0
              . subst hz
                exact absurd h0 (flipBit_ne a)
              . omega
            have h1 := hget 1 (by omega)
            have h1rhs : (a :: u ++ [flipBit a])[1]'(by simp [hulen]) = flipBit a := by
              simp only [List.cons_append, List.getElem_cons_succ]
              rw [List.getElem_append_left (by omega)]
              exact hufill 0 (by omega)
            rw [h1rhs] at h1; simp only [exampleFamilyMorphism] at h1
            have hnot1 : Not (p + 1 = 0 \/ p + 1 = 2 * n + 1) := by omega
            simp only [hnot1, ite_false, flipBit_flipBit] at h1
            exact absurd h1 (Ne.symm (flipBit_ne a))
      cases hin with | inl h0 => exact hno b0 h0 | inr h1 => exact hno b1 h1
    . intro hsuf
      have hno : forall c : Fin 2, Not (IsSuffixOf (a :: u) (block (exampleFamilyMorphism n) c)) := by
        intro c hsc
        rw [isSuffixOf_iff_idx] at hsc
        have hlen_sub : (block (exampleFamilyMorphism n) c).length - (a :: u).length = n + 1 := by
          rw [block_length]; simp [hulen]; omega
        have h0 := hsc.2 0 (by simp) (by rw [block_length]; simp [hulen]; omega)
        have h1 := hsc.2 1 (by simp [hulen]; omega) (by rw [block_length]; simp [hulen]; omega)
        rw [block_getElem] at h0 h1
        simp only [List.getElem_cons_zero] at h0
        have h0' : (exampleFamilyMorphism n).img c (Fin.mk (n + 1) (by omega)) = a := by
          rw [<- h0]; congr 1; apply Fin.ext; dsimp only; omega
        have h1' : (exampleFamilyMorphism n).img c (Fin.mk (n + 2) (by omega)) =
            (a :: u)[1]'(by simp [hulen]; omega) := by
          rw [<- h1]; congr 1; apply Fin.ext; dsimp only; omega
        simp only [exampleFamilyMorphism] at h0' h1'
        have hnot0 : Not (n + 1 = 0 \/ n + 1 = 2 * n + 1) := by omega
        have hnot1 : Not (n + 2 = 0 \/ n + 2 = 2 * n + 1) := by omega
        simp only [hnot0, ite_false] at h0'
        simp only [hnot1, ite_false] at h1'
        have hv1 : (a :: u)[1]'(by simp [hulen]; omega) = flipBit a := hufill 0 (by omega)
        rw [hv1] at h1'
        exact absurd (h1'.symm.trans h0') (flipBit_ne a)
      cases hsuf with | inl h0 => exact hno b0 h0 | inr h1 => exact hno b1 h1
  exact {
    marked := And.intro (by simp [exampleFamilyMorphism, b0_ne_b1])
      (by simp only [exampleFamilyMorphism]
          have hnot : Not (3 * n + 2 - 1 = 0 \/ 3 * n + 2 - 1 = 2 * n + 1) := by omega
          simp only [hnot, ite_false, flipBit_b0, flipBit_b1]
          exact Ne.symm b0_ne_b1)
    prol := by simp [IsProlongableOn, exampleFamilyMorphism]
    prop1 := hsym b0, prop2 := hsym b1
  }

/-! ## Section 3: Strengthened Proposition 3 (`L_w <= l^2`) and Block Interpretations -/

/-- Helper: for `l >= 3` and `phi in Q_l`, cyclic conjugate blocks `phi(e) = W ++ V`,
`phi(flipBit e) = V ++ W` with `1 <= d < l` (`d = |W|`) force `2 <= d <= l - 2`. -/
private theorem split_blocks_d_bounds {l : Nat} {phi : UniformMorphism 2 l} {hl : 3 <= l}
    (hql : IsClassQl phi (by omega)) (e : Fin 2) {d : Nat} (hd1 : 1 <= d) (hdl : d < l)
    (hrot1 : forall t (ht : t < d),
      phi.img (flipBit e) (Fin.mk (l - d + t) (by omega)) = phi.img e (Fin.mk t (by omega)))
    (hrot2 : forall t (ht : t < l - d),
      phi.img (flipBit e) (Fin.mk t (by omega)) = phi.img e (Fin.mk (d + t) (by omega))) :
    2 <= d /\ d <= l - 2 := by
  have half : forall (a : Fin 2) (k : Nat) (hk1 : 1 <= k) (hkl : k < l),
      (forall t (ht : t < k), phi.img (flipBit a) (Fin.mk (l - k + t) (by omega)) = phi.img a (Fin.mk t (by omega))) ->
      (forall t (ht : t < l - k), phi.img (flipBit a) (Fin.mk t (by omega)) = phi.img a (Fin.mk (k + t) (by omega))) ->
      2 <= k := by
    intro a k hk1 hkl hr1 hr2
    apply Classical.byContradiction
    intro hlt
    have hk_eq : k = 1 := by omega
    subst hk_eq
    have ha1 : phi.img a (Fin.mk 1 (by omega)) = flipBit a := ql_second_letter hql a
    have ha2 : phi.img a (Fin.mk 2 (by omega)) = a := by
      have h1 := (hr2 1 (by omega)).symm
      rw [ql_second_letter hql, flipBit_flipBit] at h1; exact h1
    have hlast_a' : phi.img (flipBit a) (Fin.mk (l - 1) (by omega)) = a := by
      simpa [ql_starts_with hql] using hr1 0 (by omega)
    have hlast_a : phi.img a (Fin.mk (l - 1) (by omega)) = flipBit a := by
      have hne : Ne (phi.img a (Fin.mk (l - 1) (by omega))) (phi.img (flipBit a) (Fin.mk (l - 1) (by omega))) := by
        cases fin2_cases a with
        | inl ha => subst ha; exact hql.marked.2
        | inr ha => subst ha; exact Ne.symm hql.marked.2
      rw [hlast_a'] at hne; exact eq_flipBit_of_ne (Ne.symm hne)
    have hqp := ql_prop_idx hql a (k := 2) (by omega) (by omega) ha2
    have hex_last : forall m (hm : m <= l),
        (Exists fun r => Exists fun hr : r < m => phi.img a (Fin.mk r (by omega)) = a) ->
        Exists fun r => Exists fun hr : r < m => phi.img a (Fin.mk r (by omega)) = a /\
          forall j (hj : j < m), r < j -> phi.img a (Fin.mk j (by omega)) = flipBit a := by
      intro m
      induction m with
      | zero => intro _ h; cases h with | intro r hr => cases hr with | intro hr' _ => omega
      | succ m ih =>
        intro hm hex
        by_cases htop : phi.img a (Fin.mk m (by omega)) = a
        . exact Exists.intro m (Exists.intro (by omega) (And.intro htop (fun _ h1 h2 => by omega)))
        . have htop' : phi.img a (Fin.mk m (by omega)) = flipBit a := eq_flipBit_of_ne (Ne.symm htop)
          have hex' : Exists fun r => Exists fun hr : r < m => phi.img a (Fin.mk r (by omega)) = a := by
            cases hex with
            | intro r hr =>
              cases hr with
              | intro hrm1 hval =>
                have hrm : r < m := by
                  by_cases hre : r = m
                  . subst hre; exact absurd hval htop
                  . omega
                exact Exists.intro r (Exists.intro hrm hval)
          cases ih (by omega) hex' with
          | intro r hr =>
            cases hr with
            | intro hrm hrest =>
              refine Exists.intro r (Exists.intro (by omega) (And.intro hrest.1 ?_))
              intro j hjm hrj
              by_cases hje : j = m
              . subst hje; exact htop'
              . exact hrest.2 j (by omega) hrj
    cases hex_last l (Nat.le_refl l) (Exists.intro 2 (Exists.intro (by omega) ha2)) with
    | intro r hr =>
      cases hr with
      | intro hrl hrest =>
        have hr_lt : r < l - 1 := by
          by_cases hre : r = l - 1
          . subst hre; exact absurd (hrest.1.symm.trans hlast_a) (Ne.symm (flipBit_ne a))
          . omega
        by_cases hr2' : r = l - 2
        . exact hqp.2 a (fun t ht => by
            match t with
            | 0 => simpa [hr2', ql_starts_with hql] using hrest.1
            | 1 =>
              have hidx : l - 2 + 1 = l - 1 := by omega
              simpa [hidx, ha1] using hlast_a)
        . have hbad := hqp.1 a r (by omega) (fun t ht => by
            match t with
            | 0 => simpa [ql_starts_with hql] using hrest.1
            | 1 => simpa [ha1] using hrest.2 (r + 1) (by omega) (by omega))
          exact hbad (hrest.2 (r + 2) (by omega) (by omega))
  have h1 := half e d hd1 hdl hrot1 hrot2
  have h2 := half (flipBit e) (l - d) (by omega) (by omega)
    (fun t ht => by
      have hi : l - (l - d) + t = d + t := by omega
      rw [flipBit_flipBit]; simpa [hi] using (hrot2 t ht).symm)
    (fun t ht => by
      have hi : l - (l - d) = d := by omega
      rw [flipBit_flipBit]; exact (hrot1 t (by omega)).symm)
  omega

/-- Helper: cyclic-split blocks (`2 <= d <= l - 2`, `l >= 4`) forbid `(l - 1)` equal consecutive letters. -/
private theorem no_run_l_minus_one_of_split {l : Nat} {phi : UniformMorphism 2 l} {hl : 4 <= l}
    (hql : IsClassQl phi (by omega)) (e : Fin 2) {d : Nat} (hd2 : 2 <= d) (hdl2 : d <= l - 2)
    (hrot1 : forall t (ht : t < d),
      phi.img (flipBit e) (Fin.mk (l - d + t) (by omega)) = phi.img e (Fin.mk t (by omega)))
    (hrot2 : forall t (ht : t < l - d),
      phi.img (flipBit e) (Fin.mk t (by omega)) = phi.img e (Fin.mk (d + t) (by omega)))
    (m : Nat) (a : Fin 2) :
    Exists fun t => t < l - 1 /\ Ne (omegaOf phi (by omega) (m + t)) a := by
  let w := omegaOf phi (by omega)
  have hcut : forall q, Ne (w (q * l)) (w (q * l + 1)) /\
      Exists fun c => 2 <= c /\ c <= l - 2 /\ Ne (w (q * l + c)) (w (q * l + c + 1)) := by
    intro q
    refine And.intro ?_ ?_
    . have h0 := omegaOf_step (by omega) hql.prol q 0 (by omega)
      have h1 := omegaOf_step (by omega) hql.prol q 1 (by omega)
      rw [Nat.add_zero, ql_starts_with hql] at h0; rw [ql_second_letter hql] at h1
      change Ne (omegaOf phi (by omega) (q * l)) (omegaOf phi (by omega) (q * l + 1))
      rw [h0, h1]; exact Ne.symm (flipBit_ne _)
    . by_cases hwq : w q = e
      . refine Exists.intro d (And.intro hd2 (And.intro hdl2 ?_))
        have h1 := omegaOf_step (by omega) hql.prol q d (by omega)
        have h2 := omegaOf_step (by omega) hql.prol q (d + 1) (by omega)
        have hidx : q * l + d + 1 = q * l + (d + 1) := by omega
        change Ne (omegaOf phi (by omega) (q * l + d)) (omegaOf phi (by omega) (q * l + d + 1))
        rw [hidx, h1, h2]; change Ne (phi.img (w q) _) (phi.img (w q) _); rw [hwq]
        have he1 : phi.img e (Fin.mk d (by omega)) = flipBit e := by
          have := (hrot2 0 (by omega)).symm; simpa [ql_starts_with hql] using this
        have he2 : phi.img e (Fin.mk (d + 1) (by omega)) = e := by
          have := (hrot2 1 (by omega)).symm; simpa [ql_second_letter hql, flipBit_flipBit] using this
        rw [he1, he2]; exact flipBit_ne e
      . have hwq' : w q = flipBit e := eq_flipBit_of_ne (Ne.symm hwq)
        refine Exists.intro (l - d) (And.intro (by omega) (And.intro (by omega) ?_))
        have h1 := omegaOf_step (by omega) hql.prol q (l - d) (by omega)
        have h2 := omegaOf_step (by omega) hql.prol q (l - d + 1) (by omega)
        have hidx : q * l + (l - d) + 1 = q * l + (l - d + 1) := by omega
        change Ne (omegaOf phi (by omega) (q * l + (l - d))) (omegaOf phi (by omega) (q * l + (l - d) + 1))
        rw [hidx, h1, h2]; change Ne (phi.img (w q) _) (phi.img (w q) _); rw [hwq']
        have he1 : phi.img (flipBit e) (Fin.mk (l - d) (by omega)) = e := by
          have := hrot1 0 (by omega); simpa [ql_starts_with hql] using this
        have he2 : phi.img (flipBit e) (Fin.mk (l - d + 1) (by omega)) = flipBit e := by
          have := hrot1 1 (by omega); simpa [ql_second_letter hql] using this
        rw [he1, he2]; exact Ne.symm (flipBit_ne e)
  have pick : forall t, t + 1 < l - 1 -> Ne (w (m + t)) (w (m + (t + 1))) ->
      Exists fun s => s < l - 1 /\ Ne (w (m + s)) a := fun t ht hne =>
    if h1 : w (m + t) = a then Exists.intro (t + 1) (And.intro ht (fun h2 => hne (h1.trans h2.symm)))
    else Exists.intro t (And.intro (by omega) h1)
  have hm := div_mul_add_mod m l
  have hrm : m % l < l := Nat.mod_lt m (by omega)
  cases (hcut (m / l)).2 with
  | intro c hc =>
    by_cases hr0 : m % l = 0
    . apply pick 0 (by omega)
      have h0 : m + 0 = (m / l) * l := by omega
      have h1 : m + 1 = (m / l) * l + 1 := by omega
      rw [h0, h1]; exact (hcut (m / l)).1
    . by_cases hrc : m % l <= c
      . apply pick (c - m % l) (by omega)
        have h1 : m + (c - m % l) = (m / l) * l + c := by omega
        have h2 : m + (c - m % l + 1) = (m / l) * l + c + 1 := by omega
        rw [h1, h2]; exact hc.2.2
      . apply pick (l - m % l) (by omega)
        have h1 : m + (l - m % l) = (m / l + 1) * l := by rw [Nat.succ_mul]; omega
        have h2 : m + (l - m % l + 1) = (m / l + 1) * l + 1 := by rw [Nat.succ_mul]; omega
        rw [h1, h2]; exact (hcut (m / l + 1)).1

/-- **Strengthened Proposition 3 (`L_w <= l^2`):** For every `phi in Q_l` (`l >= 2`), any two
occurrences `m1, m2` of the same factor of length `n >= l * l` satisfy `m1 % l = m2 % l`. -/
theorem prop3_strengthened_mod_eq {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat} (hn : l * l <= n)
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n) :
    m1 % l = m2 % l := by
  have hlt_contra : forall a1 a2 : Nat,
      factor (omegaOf phi hl) a1 n = factor (omegaOf phi hl) a2 n -> a1 % l < a2 % l -> False := by
    intro a1 a2 haeq hmodlt
    have hpt := (factor_eq_iff (omegaOf phi hl) a1 a2 n).mp haeq
    have ha1_div := div_mul_add_mod a1 l
    have ha2_div := div_mul_add_mod a2 l
    have hi1 : a1 % l < l := Nat.mod_lt a1 (by omega)
    have hi2 : a2 % l < l := Nat.mod_lt a2 (by omega)
    by_cases hl2 : l = 2
    . subst hl2
      have h10 : a1 = (a1 / 2) * 2 := by omega
      have h21 : a2 = (a2 / 2) * 2 + 1 := by omega
      let e' := omegaOf phi hl (a1 / 2)
      let e := flipBit e'
      have hs0 := omegaOf_step hl hql.prol (a1 / 2) 0 (by decide)
      have hs1 := omegaOf_step hl hql.prol (a1 / 2) 1 (by decide)
      have hs2 := omegaOf_step hl hql.prol (a1 / 2 + 1) 0 (by decide)
      have hs3 := omegaOf_step hl hql.prol (a1 / 2 + 1) 1 (by decide)
      have ht0 := omegaOf_step hl hql.prol (a2 / 2) 1 (by decide)
      have ht1 := omegaOf_step hl hql.prol (a2 / 2 + 1) 0 (by decide)
      have ht2 := omegaOf_step hl hql.prol (a2 / 2 + 1) 1 (by decide)
      have ht3 := omegaOf_step hl hql.prol (a2 / 2 + 2) 0 (by decide)
      rw [ql_starts_with hql] at hs0 hs2 ht1 ht3
      rw [ql_second_letter hql] at hs1 hs3 ht0 ht2
      have hwp2 : omegaOf phi hl (a2 / 2) = e := by
        have h := hpt 0 (by omega)
        have e1 : a1 + 0 = (a1 / 2) * 2 + 0 := by omega
        have e2 : a2 + 0 = (a2 / 2) * 2 + 1 := by omega
        rw [e1, e2, hs0, ht0] at h
        have hf := congrArg flipBit h
        rw [flipBit_flipBit] at hf
        exact hf.symm
      have hwp21 : omegaOf phi hl (a2 / 2 + 1) = e := by
        have h := hpt 1 (by omega)
        have e1 : a1 + 1 = (a1 / 2) * 2 + 1 := by omega
        have e2 : a2 + 1 = (a2 / 2 + 1) * 2 + 0 := by omega
        rw [e1, e2, hs1, ht1] at h; exact h.symm
      have hwp11 : omegaOf phi hl (a1 / 2 + 1) = e' := by
        have h := hpt 2 (by omega)
        have e1 : a1 + 2 = (a1 / 2 + 1) * 2 + 0 := by omega
        have e2 : a2 + 2 = (a2 / 2 + 1) * 2 + 1 := by omega
        rw [e1, e2, hs2, ht2, hwp21, flipBit_flipBit] at h; exact h
      have hwp22 : omegaOf phi hl (a2 / 2 + 2) = e := by
        have h := hpt 3 (by omega)
        have e1 : a1 + 3 = (a1 / 2 + 1) * 2 + 1 := by omega
        have e2 : a2 + 3 = (a2 / 2 + 2) * 2 + 0 := by omega
        rw [e1, e2, hs3, ht3, hwp11] at h; exact h.symm
      cases no_run_l_plus_one hql (a2 / 2) e with
      | intro t ht => match t, ht.1 with | 0, _ => exact ht.2 hwp2 | 1, _ => exact ht.2 hwp21 | 2, _ => exact ht.2 hwp22
    . have hl3 : 3 <= l := by omega
      have h2l : 2 * l <= l * l := Nat.mul_le_mul_right l hl
      let d := a2 % l - a1 % l
      let r2 := l - a2 % l
      let r1 := l - a1 % l
      let p1 := a1 / l + 1
      let p2 := a2 / l + 1
      let e := omegaOf phi hl p2
      let e' := flipBit e
      have hmatch_suf : forall t (ht : t < d),
          phi.img (omegaOf phi hl (a1 / l)) (Fin.mk (l - d + t) (by omega)) = phi.img e (Fin.mk t (by omega)) := by
        intro t ht
        have h1 := omegaOf_step hl hql.prol (a1 / l) (l - d + t) (by omega)
        have h2 := omegaOf_step hl hql.prol p2 t (by omega)
        have i1 : (a1 / l) * l + (l - d + t) = a1 + (r2 + t) := by omega
        have i2 : p2 * l + t = a2 + (r2 + t) := by rw [Nat.succ_mul]; omega
        rw [i1] at h1; rw [i2] at h2
        exact h1.symm.trans ((hpt (r2 + t) (by omega)).trans h2)
      have hphi_ed : phi.img e (Fin.mk d (by omega)) = e' := by
        apply Classical.byContradiction
        intro hne
        have heq_d : phi.img e (Fin.mk d (by omega)) = e := by
          have := eq_flipBit_of_ne (Ne.symm hne); rwa [flipBit_flipBit] at this
        exact (ql_prop_idx hql e (by omega) (by omega) heq_d).2 (omegaOf phi hl (a1 / l)) hmatch_suf
      have hwp1 : omegaOf phi hl p1 = e' := by
        have h1 := omegaOf_step hl hql.prol p1 0 (by omega)
        have h2 := omegaOf_step hl hql.prol p2 d (by omega)
        have i1 : p1 * l + 0 = a1 + r1 := by rw [Nat.succ_mul]; omega
        have i2 : p2 * l + d = a2 + r1 := by rw [Nat.succ_mul]; omega
        rw [i1, ql_starts_with hql] at h1; rw [i2, hphi_ed] at h2
        exact h1.symm.trans ((hpt r1 (by omega)).trans h2)
      have hrot2 : forall t (ht : t < l - d),
          phi.img e' (Fin.mk t (by omega)) = phi.img e (Fin.mk (d + t) (by omega)) := by
        intro t ht
        have h1 := omegaOf_step hl hql.prol p1 t (by omega)
        have h2 := omegaOf_step hl hql.prol p2 (d + t) (by omega)
        rw [hwp1] at h1
        have i1 : p1 * l + t = a1 + (r1 + t) := by rw [Nat.succ_mul]; omega
        have i2 : p2 * l + (d + t) = a2 + (r1 + t) := by rw [Nat.succ_mul]; omega
        rw [i1] at h1; rw [i2] at h2
        exact h1.symm.trans ((hpt (r1 + t) (by omega)).trans h2)
      have hphi_e'ld : phi.img e' (Fin.mk (l - d) (by omega)) = e := by
        apply Classical.byContradiction
        intro hne
        have heq_ld : phi.img e' (Fin.mk (l - d) (by omega)) = e' := eq_flipBit_of_ne (Ne.symm hne)
        exact (ql_prop_idx hql e' (by omega) (by omega) heq_ld).2 e (fun t ht => by
          have hi : l - (l - d) + t = d + t := by omega
          simpa [hi] using (hrot2 t ht).symm)
      have hwp2_next : omegaOf phi hl (p2 + 1) = e := by
        have h1 := omegaOf_step hl hql.prol (p2 + 1) 0 (by omega)
        have h2 := omegaOf_step hl hql.prol p1 (l - d) (by omega)
        rw [hwp1, hphi_e'ld] at h2; rw [ql_starts_with hql] at h1
        have i1 : (p2 + 1) * l + 0 = a2 + (r2 + l) := by rw [Nat.succ_mul, Nat.succ_mul]; omega
        have i2 : p1 * l + (l - d) = a1 + (r2 + l) := by rw [Nat.succ_mul]; omega
        rw [i1] at h1; rw [i2] at h2
        exact h1.symm.trans ((hpt (r2 + l) (by omega)).symm.trans h2)
      have hrot1 : forall t (ht : t < d),
          phi.img e' (Fin.mk (l - d + t) (by omega)) = phi.img e (Fin.mk t (by omega)) := by
        intro t ht
        have h1 := omegaOf_step hl hql.prol p1 (l - d + t) (by omega)
        have h2 := omegaOf_step hl hql.prol (p2 + 1) t (by omega)
        rw [hwp1] at h1; rw [hwp2_next] at h2
        have i1 : p1 * l + (l - d + t) = a1 + (r2 + l + t) := by rw [Nat.succ_mul]; omega
        have i2 : (p2 + 1) * l + t = a2 + (r2 + l + t) := by rw [Nat.succ_mul, Nat.succ_mul]; omega
        rw [i1] at h1; rw [i2] at h2
        exact h1.symm.trans ((hpt (r2 + l + t) (by omega)).trans h2)
      have hdb := split_blocks_d_bounds (hl := hl3) hql e (by omega) (by omega) hrot1 hrot2
      by_cases hl3e : l = 3
      . omega
      . have hl4 : 4 <= l := by omega
        have hwa1_prev : omegaOf phi hl (a1 / l) = e' := by
          have hlast := (hmatch_suf (d - 1) (by omega)).trans (hrot1 (d - 1) (by omega)).symm
          have hi : l - d + (d - 1) = l - 1 := by omega
          exact marked_eq_of_last_eq hql.marked (by simpa [hi] using hlast)
        have hchain : forall k, r1 + k * l < n -> omegaOf phi hl (a1 / l + k) = e' /\ omegaOf phi hl (p2 + k) = e := by
          intro k
          induction k with
          | zero => intro _; exact And.intro (by simpa using hwa1_prev) rfl
          | succ k ih =>
            intro hlt
            have hprev := ih (by rw [Nat.succ_mul] at hlt; omega)
            have hwp1k : omegaOf phi hl (a1 / l + (k + 1)) = e' := by
              have h1 := omegaOf_step hl hql.prol (a1 / l + (k + 1)) 0 (by omega)
              have h2 := omegaOf_step hl hql.prol (p2 + k) d (by omega)
              rw [ql_starts_with hql] at h1; rw [hprev.2, hphi_ed] at h2
              have i1 : (a1 / l + (k + 1)) * l + 0 = a1 + (r1 + k * l) := by rw [Nat.add_mul, Nat.succ_mul]; omega
              have i2 : (p2 + k) * l + d = a2 + (r1 + k * l) := by rw [Nat.add_mul, Nat.succ_mul]; omega
              rw [i1] at h1; rw [i2] at h2
              exact h1.symm.trans ((hpt (r1 + k * l) (by rw [Nat.succ_mul] at hlt; omega)).trans h2)
            have hwp2k : omegaOf phi hl (p2 + (k + 1)) = e := by
              have h1 := omegaOf_step hl hql.prol (p2 + (k + 1)) 0 (by omega)
              have h2 := omegaOf_step hl hql.prol (a1 / l + (k + 1)) (l - d) (by omega)
              rw [ql_starts_with hql] at h1; rw [hwp1k, hphi_e'ld] at h2
              have i1 : (p2 + (k + 1)) * l + 0 = a2 + (r2 + (k + 1) * l) := by rw [Nat.add_mul, Nat.succ_mul]; omega
              have i2 : (a1 / l + (k + 1)) * l + (l - d) = a1 + (r2 + (k + 1) * l) := by
                rw [Nat.add_mul, Nat.succ_mul]; omega
              rw [i1] at h1; rw [i2] at h2
              exact h1.symm.trans ((hpt (r2 + (k + 1) * l) (by omega)).symm.trans h2)
            exact And.intro hwp1k hwp2k
        cases no_run_l_minus_one_of_split (hl := hl4) hql e hdb.1 hdb.2 hrot1 hrot2 (a1 / l) e' with
        | intro t ht =>
          have hbound : r1 + t * l < n := by
            have hmul : t * l <= (l - 2) * l := Nat.mul_le_mul_right l (by omega)
            have hsub : (l - 2) * l + 2 * l = l * l := by rw [<- Nat.add_mul]; congr 1; omega
            omega
          exact ht.2 (hchain t hbound).1
  by_cases hlt : m1 % l < m2 % l
  . exact False.elim (hlt_contra m1 m2 heq hlt)
  . by_cases hgt : m2 % l < m1 % l
    . exact False.elim (hlt_contra m2 m1 heq.symm hgt)
    . omega

/-- Block slice `phi_{i;j}(v)`: `applyWord phi v` with `i` prefix and `j` suffix letters erased. -/
def sliceBlock {l : Nat} (phi : UniformMorphism 2 l) (v : List (Fin 2)) (i j : Nat) : List (Fin 2) :=
  ((applyWord phi v).drop i).take (v.length * l - i - j)

/-- Length of `sliceBlock phi v i j` when `i + j <= v.length * l`. -/
theorem sliceBlock_length {l : Nat} (phi : UniformMorphism 2 l) (v : List (Fin 2)) (i j : Nat)
    (h : i + j <= v.length * l) : (sliceBlock phi v i j).length = v.length * l - i - j := by
  simp only [sliceBlock, List.length_take, List.length_drop, applyWord_length]; omega

/-- An interpretation `<v, i, j>` of a factor `u` on `omega = phi^omega(0)`. -/
def IsInterpOn {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l)
    (u v : List (Fin 2)) (i j : Nat) : Prop :=
  IsFactorOf v (omegaOf phi hl) /\ i < l /\ j < l /\
  u.length + i + j = v.length * l /\ u = sliceBlock phi v i j

/-- Left offset `i = m % l` of an occurrence at index `m`. -/
def ancOffset (l m : Nat) : Nat := m % l

/-- Ancestor start block index `m' = m / l` of an occurrence at index `m`. -/
def ancStart (l m : Nat) : Nat := m / l

/-- Ancestor length `k` of a nonempty occurrence `(u, m)` of length `n >= 1`. -/
def ancLen (l m n : Nat) : Nat := (m + n - 1) / l - m / l + 1

/-- Right erasure count `j` (`0 <= j < l`) of a nonempty occurrence `(u, m)` of length `n >= 1`. -/
def ancRight (l m n : Nat) : Nat := l - 1 - (m + n - 1) % l

/-- Arithmetic identity `ancLen l m n * l = n + ancOffset l m + ancRight l m n` for `n >= 1`. -/
theorem ancLen_mul_eq {l : Nat} (hl : 2 <= l) (m n : Nat) (hn : 1 <= n) :
    ancLen l m n * l = n + ancOffset l m + ancRight l m n := by
  unfold ancLen ancOffset ancRight
  have h1 := div_mul_add_mod m l
  have h2 := div_mul_add_mod (m + n - 1) l
  have hmod1 : m % l < l := Nat.mod_lt m (by omega)
  have hmod2 : (m + n - 1) % l < l := Nat.mod_lt (m + n - 1) (by omega)
  have hle : m / l <= (m + n - 1) / l := Nat.div_le_div_right (by omega)
  have hsub : ((m + n - 1) / l - m / l + 1) * l = ((m + n - 1) / l) * l + l - (m / l) * l := by
    rw [Nat.add_mul, Nat.one_mul, Nat.sub_mul]
    have := Nat.mul_le_mul_right l hle; omega
  rw [hsub]; omega

/-- Every occurrence `(u, m)` with `n >= 1` yields a valid interpretation `<v, i, j>` on `omega`. -/
theorem occ_isInterpOn {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hprol : IsProlongableOn phi (by omega) b0) (m n : Nat) (hn : 1 <= n) :
    IsInterpOn phi hl (factor (omegaOf phi hl) m n)
      (factor (omegaOf phi hl) (ancStart l m) (ancLen l m n))
      (ancOffset l m) (ancRight l m n) := by
  have hmul := ancLen_mul_eq hl m n hn
  refine And.intro (Exists.intro (ancStart l m) (by rw [factor_length]))
    (And.intro (Nat.mod_lt m (by omega)) (And.intro (by unfold ancRight; omega)
      (And.intro (by rw [factor_length, factor_length]; omega) ?_)))
  unfold sliceBlock
  have hiter := morphicWord_iter_factor phi hl b0 hprol 1 (ancStart l m) (ancLen l m n)
  simp only [Nat.pow_one, iterApply] at hiter
  change factor (omegaOf phi hl) (ancStart l m * l) (ancLen l m n * l) =
    applyWord phi (factor (omegaOf phi hl) (ancStart l m) (ancLen l m n)) at hiter
  rw [<- hiter, factor_length]
  have hlen : ancLen l m n * l - ancOffset l m - ancRight l m n = n := by omega
  rw [hlen, factor_drop_take (omegaOf phi hl) (ancStart l m * l) (ancLen l m n * l) (ancOffset l m) n (by omega)]
  unfold ancStart ancOffset; rw [div_mul_add_mod]

/-- Lifting any interpretation `<v, i, j>` of `u` at an occurrence `p` of `v` gives occurrence `p * l + i`. -/
theorem factor_of_interp {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hprol : IsProlongableOn phi (by omega) b0) {u v : List (Fin 2)} {i j p : Nat}
    (hulen : u.length + i + j = v.length * l) (hu : u = sliceBlock phi v i j)
    (hp : factor (omegaOf phi hl) p v.length = v) :
    factor (omegaOf phi hl) (p * l + i) u.length = u := by
  have hiter := morphicWord_iter_factor phi hl b0 hprol 1 p v.length
  simp only [Nat.pow_one, iterApply] at hiter
  change factor (omegaOf phi hl) (p * l) (v.length * l) =
    applyWord phi (factor (omegaOf phi hl) p v.length) at hiter
  rw [hp] at hiter
  have hlen : v.length * l - i - j = u.length := by omega
  have hdrop := factor_drop_take (omegaOf phi hl) (p * l) (v.length * l) i u.length (by omega)
  rw [hiter] at hdrop
  have hu' : u = ((applyWord phi v).drop i).take u.length := by rw [<- hlen]; exact hu
  exact hdrop.symm.trans hu'.symm

/-- Markedness implies equal-modulo-`l` occurrences of any factor of length `>= l` share ancestors. -/
theorem same_ancestor_of_mod_eq {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hmark : IsMarked phi hl) (hprol : IsProlongableOn phi (by omega) b0)
    {m1 m2 n : Nat} (hn : l <= n) (hmod : m1 % l = m2 % l)
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n) :
    ancLen l m1 n = ancLen l m2 n /\ ancRight l m1 n = ancRight l m2 n /\
    factor (omegaOf phi hl) (ancStart l m1) (ancLen l m1 n) =
      factor (omegaOf phi hl) (ancStart l m2) (ancLen l m2 n) := by
  have hpt := (factor_eq_iff (omegaOf phi hl) m1 m2 n).mp heq
  have hm1 := div_mul_add_mod m1 l; have hm2 := div_mul_add_mod m2 l
  have hrm1 : m1 % l < l := Nat.mod_lt m1 (by omega)
  have hrm2 : m2 % l < l := Nat.mod_lt m2 (by omega)
  have hmod_end : (m1 + n - 1) % l = (m2 + n - 1) % l := by
    have h1 : m1 + n - 1 = (m1 / l) * l + (m1 % l + n - 1) := by omega
    have h2 : m2 + n - 1 = (m2 / l) * l + (m2 % l + n - 1) := by omega
    rw [h1, h2, Nat.mul_comm (m1 / l) l, Nat.mul_comm (m2 / l) l, Nat.mul_add_mod, Nat.mul_add_mod, hmod]
  have hj : ancRight l m1 n = ancRight l m2 n := by unfold ancRight; rw [hmod_end]
  have hk : ancLen l m1 n = ancLen l m2 n := by
    have e1 := ancLen_mul_eq hl m1 n (by omega); have e2 := ancLen_mul_eq hl m2 n (by omega)
    unfold ancOffset at e1 e2; rw [hmod, hj] at e1
    exact Nat.eq_of_mul_eq_mul_right (by omega) (e1.trans e2.symm)
  refine And.intro hk (And.intro hj ?_)
  rw [<- hk, factor_eq_iff]
  intro t ht
  by_cases ht0 : t = 0
  . subst ht0; simp only [Nat.add_zero]
    let off := l - 1 - m1 % l
    have h1 : m1 + off = ancStart l m1 * l + (l - 1) := by unfold ancStart; omega
    have h2 : m2 + off = ancStart l m2 * l + (l - 1) := by unfold ancStart; omega
    have hlast := hpt off (by omega)
    rw [h1, h2, omegaOf_step hl hprol _ (l - 1) (by omega), omegaOf_step hl hprol _ (l - 1) (by omega)] at hlast
    exact marked_eq_of_last_eq hmark hlast
  . let off := t * l - m1 % l
    have hoff : off < n := by
      have hmul := ancLen_mul_eq hl m1 n (by omega)
      have hjlt : ancRight l m1 n < l := by unfold ancRight; omega
      have htle : (t + 1) * l <= ancLen l m1 n * l := Nat.mul_le_mul_right l ht
      rw [Nat.succ_mul] at htle; unfold ancOffset at hmul; omega
    have htl_ge : l <= t * l := Nat.le_mul_of_pos_left l (by omega)
    have h1 : m1 + off = (ancStart l m1 + t) * l + 0 := by unfold ancStart; rw [Nat.add_mul]; omega
    have h2 : m2 + off = (ancStart l m2 + t) * l + 0 := by unfold ancStart; rw [Nat.add_mul]; omega
    have hfst := hpt off hoff
    rw [h1, h2, omegaOf_step hl hprol _ 0 (by omega), omegaOf_step hl hprol _ 0 (by omega)] at hfst
    exact marked_eq_of_first_eq hmark hfst

/-- **Unique Interpretation Theorem (`|u| >= l^2`):** Every factor `u` of `omega` (`phi in Q_l`)
of length at least `l * l` admits a unique interpretation `<v, i, j>` on `omega`. -/
theorem unique_interp_of_ge_sq {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {u v1 v2 : List (Fin 2)} {i1 j1 i2 j2 : Nat}
    (hu : l * l <= u.length)
    (h1 : IsInterpOn phi hl u v1 i1 j1) (h2 : IsInterpOn phi hl u v2 i2 j2) :
    i1 = i2 /\ j1 = j2 /\ v1 = v2 := by
  cases h1.1 with
  | intro p1 hp1 =>
    cases h2.1 with
    | intro p2 hp2 =>
      have hm1 := factor_of_interp hql.prol h1.2.2.2.1 h1.2.2.2.2 hp1
      have hm2 := factor_of_interp hql.prol h2.2.2.2.1 h2.2.2.2.2 hp2
      have hmod := prop3_strengthened_mod_eq hql hu (hm1.trans hm2.symm)
      have hi1 : (p1 * l + i1) % l = i1 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1.2.1]
      have hi2 : (p2 * l + i2) % l = i2 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2.2.1]
      have hi : i1 = i2 := by omega
      have hln : l <= u.length := by have := Nat.mul_le_mul_left l hl; omega
      have hsame := same_ancestor_of_mod_eq hql.marked hql.prol hln hmod (hm1.trans hm2.symm)
      have hanc1 : ancStart l (p1 * l + i1) = p1 := by
        unfold ancStart; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1.2.1, Nat.add_zero]
      have hanc2 : ancStart l (p2 * l + i2) = p2 := by
        unfold ancStart; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2.2.1, Nat.add_zero]
      have hrt : forall (p i j : Nat) (v : List (Fin 2)), i < l -> j < l ->
          u.length + i + j = v.length * l ->
          ancRight l (p * l + i) u.length = j /\ ancLen l (p * l + i) u.length = v.length := by
        intro p i j v hiv hjv heqv
        have hupos : 1 <= u.length := by have := Nat.mul_le_mul_left l hl; omega
        have hvpos : 1 <= v.length := by
          cases v with
          | nil =>
            have h0 : u.length + i + j = 0 := by simpa using heqv
            omega
          | cons _ _ => simp
        have hright : ancRight l (p * l + i) u.length = j := by
          unfold ancRight
          have he : p * l + i + u.length - 1 = (p + v.length - 1) * l + (l - 1 - j) := by
            rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul]
            have : l <= v.length * l := Nat.le_mul_of_pos_left l hvpos; omega
          rw [he, Nat.mul_comm _ l, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        have hlen : ancLen l (p * l + i) u.length = v.length := by
          have ea := ancLen_mul_eq hl (p * l + i) u.length (by omega)
          have hoff : ancOffset l (p * l + i) = i := by
            unfold ancOffset; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hiv]
          rw [hoff, hright] at ea
          exact Nat.eq_of_mul_eq_mul_right (by omega) (ea.trans heqv)
        exact And.intro hright hlen
      have hr1 := hrt p1 i1 j1 v1 h1.2.1 h1.2.2.1 h1.2.2.2.1
      have hr2 := hrt p2 i2 j2 v2 h2.2.1 h2.2.2.1 h2.2.2.2.1
      have hj : j1 = j2 := hr1.1.symm.trans (hsame.2.1.trans hr2.1)
      have hv : v1 = v2 := by
        have hv' := hsame.2.2
        rw [hanc1, hanc2, hr1.2, hr2.2, hp1, hp2] at hv'
        exact hv'
      exact And.intro hi (And.intro hj hv)

/-! ## Section 4: Proposition 6 (`(l^2 + 1)`-Power-Freeness) and Suffix Separation -/

/-- `k`-fold repetition `v^k` of a finite word `v`. -/
def repeatWord {alpha : Type} : Nat -> List alpha -> List alpha
  | 0, _ => []
  | k + 1, v => v ++ repeatWord k v

/-- Length of `repeatWord k v` is `k * v.length`. -/
theorem repeatWord_length {alpha : Type} (k : Nat) (v : List alpha) :
    (repeatWord k v).length = k * v.length := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih => rw [repeatWord, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

/-- Indexing into `repeatWord k v` reads `v[t % v.length]`. -/
theorem repeatWord_getElem {alpha : Type} (k : Nat) (v : List alpha) (t : Nat)
    (ht : t < (repeatWord k v).length) :
    (repeatWord k v)[t]'ht =
      v[t % v.length]'(Nat.mod_lt t (by
        rw [repeatWord_length] at ht
        cases v with | nil => simp at ht | cons _ _ => simp)) := by
  induction k generalizing t with
  | zero => simp [repeatWord] at ht
  | succ k ih =>
    simp only [repeatWord] at ht |-
    by_cases htv : t < v.length
    . rw [List.getElem_append_left htv]; simp [Nat.mod_eq_of_lt htv]
    . rw [List.getElem_append_right (by omega), ih (t - v.length) (by simp at ht; omega)]
      congr 1; have := Nat.mod_eq_sub_mod (by omega : v.length <= t); omega

/-- **Proposition 6 (Valyuzhenich 2014, p. 121):** For every `phi in Q_l`, `omega = phi^omega(0)`
is `(l^2 + 1)`-power-free, explicitly splitting aligned (`i = 0`) and unaligned (`0 < i < l`)
block boundaries. -/
theorem prop6_power_free {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (v : List (Fin 2)) (hv : 1 <= v.length) :
    Not (IsFactorOf (repeatWord (l * l + 1) v) (omegaOf phi hl)) := by
  have hmain : forall len : Nat, 1 <= len -> forall v : List (Fin 2), v.length = len ->
      Not (IsFactorOf (repeatWord (l * l + 1) v) (omegaOf phi hl)) := by
    intro len
    induction len using Nat.strongRecOn with
    | ind len ih =>
      intro hlen v hvlen hfac
      cases hfac with
      | intro m hm =>
        have hlen_rep : (repeatWord (l * l + 1) v).length = (l * l + 1) * len := by rw [repeatWord_length, hvlen]
        have hpt : forall t, t < (l * l + 1) * len ->
            omegaOf phi hl (m + t) = v[t % len]'(by rw [hvlen]; exact Nat.mod_lt t (by omega)) := by
          intro t ht
          have heq := list_getElem_of_eq hm t (by rw [factor_length, hlen_rep]; exact ht) (by rw [hlen_rep]; exact ht)
          rw [factor_getElem, repeatWord_getElem] at heq; simpa [hvlen] using heq
        by_cases hlen1 : len = 1
        . subst hlen1
          cases no_run_l_plus_one hql m (v[0]'(by omega)) with
          | intro t ht =>
            have hlt : t < (l * l + 1) * 1 := by have := Nat.mul_le_mul_left l hl; omega
            have heq := hpt t hlt; simp only [Nat.mod_one] at heq; exact ht.2 heq
        . have hge_sq : l * l <= l * l * len := by have := Nat.mul_le_mul_left (l * l) (by omega : 1 <= len); omega
          have hshift : factor (omegaOf phi hl) m (l * l * len) = factor (omegaOf phi hl) (m + len) (l * l * len) := by
            rw [factor_eq_iff]; intro t ht
            have h1 := hpt t (by rw [Nat.succ_mul]; omega)
            have h2 := hpt (len + t) (by rw [Nat.succ_mul]; omega)
            have hidx : m + len + t = m + (len + t) := by omega
            rw [hidx, h1, h2]; congr 1; rw [Nat.add_mod_left]
          have hmod_eq := prop3_strengthened_mod_eq hql hge_sq hshift
          have hdiv_len : len % l = 0 := by
            have h1 : (m + len) % l = (m % l + len % l) % l := Nat.add_mod m len l
            rw [<- hmod_eq] at h1
            have hm1 := Nat.mod_lt m (by omega : 0 < l); have hm2 := Nat.mod_lt len (by omega : 0 < l)
            by_cases hs : m % l + len % l < l
            . rw [Nat.mod_eq_of_lt hs] at h1; omega
            . have h2 := Nat.mod_eq_sub_mod (by omega : l <= m % l + len % l)
              have hlt' : m % l + len % l - l < l := by omega
              rw [h2, Nat.mod_eq_of_lt hlt'] at h1; omega
          let q := len / l
          have hlen_ql : len = q * l := by have := div_mul_add_mod len l; dsimp only [q]; omega
          have hq_pos : 1 <= q := by
            cases hq : q with
            | zero => rw [hq] at hlen_ql; simp at hlen_ql; omega
            | succ _ => omega
          have hq_lt : q < len := by have := Nat.mul_le_mul_left q hl; omega
          let p := m / l; let i := m % l
          have hm_div : p * l + i = m := div_mul_add_mod m l
          have hi_lt : i < l := Nat.mod_lt m (by omega)
          apply ih q hq_lt hq_pos (factor (omegaOf phi hl) p q) (factor_length _ p q)
          refine Exists.intro p ?_
          rw [repeatWord_length, factor_length]
          apply List.ext_getElem (by simp [factor_length, repeatWord_length])
          intro idx hidx1 hidx2
          have hidx : idx < (l * l + 1) * q := by rw [factor_length] at hidx1; exact hidx1
          rw [factor_getElem, repeatWord_getElem]; simp only [factor_length, factor_getElem]
          let blk := idx / q; let s := idx % q
          have hs_lt : s < q := Nat.mod_lt idx (by omega)
          have hblk_lt : blk < l * l + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
          have hidx_eq : blk * q + s = idx := div_mul_add_mod idx q
          have hsq_lt : s < (l * l + 1) * q := by have := Nat.mul_le_mul_right q (by omega : 1 <= l * l + 1); omega
          have hoff_mul : forall x, x < (l * l + 1) * q -> x * l < (l * l + 1) * len := fun x hx => by
            rw [hlen_ql, <- Nat.mul_assoc]
            have := Nat.mul_le_mul_right l hx; rw [Nat.succ_mul] at this; omega
          by_cases hi0 : i = 0
          . -- Aligned branch (`i = 0`)
            have hmod_sl : (idx * l) % len = (s * l) % len := by
              rw [<- hidx_eq, Nat.add_mul, Nat.mul_assoc, <- hlen_ql, Nat.mul_comm blk len, Nat.mul_add_mod]
            have heq_w : omegaOf phi hl (m + idx * l) = omegaOf phi hl (m + s * l) :=
              (hpt (idx * l) (hoff_mul idx hidx)).trans
                ((list_getElem_congr hmod_sl (by rw [hvlen]; exact Nat.mod_lt _ (by omega))
                  (by rw [hvlen]; exact Nat.mod_lt _ (by omega))).trans (hpt (s * l) (hoff_mul s hsq_lt)).symm)
            have h1 : m + idx * l = (p + idx) * l + 0 := by rw [Nat.add_mul]; omega
            have h2 : m + s * l = (p + s) * l + 0 := by rw [Nat.add_mul]; omega
            rw [h1, h2, omegaOf_step hl hql.prol _ 0 (by omega), omegaOf_step hl hql.prol _ 0 (by omega)] at heq_w
            exact marked_eq_of_first_eq hql.marked heq_w
          . -- Unaligned branch (`0 < i < l`)
            by_cases hs0 : s = 0
            . let off := blk * len + (l - 1 - i); let off0 := l - 1 - i
              have hl_len : l <= len := by rw [hlen_ql]; exact Nat.le_mul_of_pos_left l hq_pos
              have hoff : off < (l * l + 1) * len := by
                have := Nat.mul_le_mul_right len hblk_lt; rw [Nat.succ_mul] at this; omega
              have hoff0 : off0 < (l * l + 1) * len := by
                have := Nat.mul_le_mul_right len (by omega : 1 <= l * l + 1); omega
              have hmod_eq' : off % len = off0 % len := by
                simp only [off, off0]; rw [Nat.mul_comm blk len, Nat.mul_add_mod]
              have heq_w : omegaOf phi hl (m + off) = omegaOf phi hl (m + off0) :=
                (hpt off hoff).trans
                  ((list_getElem_congr hmod_eq' (by rw [hvlen]; exact Nat.mod_lt _ (by omega))
                    (by rw [hvlen]; exact Nat.mod_lt _ (by omega))).trans (hpt off0 hoff0).symm)
              have h1 : m + off = (p + idx) * l + (l - 1) := by
                simp only [off]; rw [<- hidx_eq, hs0, Nat.add_zero, Nat.add_mul, Nat.mul_assoc, <- hlen_ql]; omega
              have h2 : m + off0 = (p + s) * l + (l - 1) := by simp only [off0]; rw [hs0, Nat.add_zero]; omega
              rw [h1, h2, omegaOf_step hl hql.prol _ (l - 1) (by omega),
                omegaOf_step hl hql.prol _ (l - 1) (by omega)] at heq_w
              exact marked_eq_of_last_eq hql.marked heq_w
            . let off := idx * l - i; let off0 := s * l - i
              have hge_s : i <= s * l := by have := Nat.mul_le_mul_right l (by omega : 1 <= s); omega
              have hge_idx : i <= idx * l := by have := Nat.mul_le_mul_right l (by omega : 1 <= idx); omega
              have hoff : off < (l * l + 1) * len := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hoff_mul idx hidx)
              have hoff0 : off0 < (l * l + 1) * len := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hoff_mul s hsq_lt)
              have hmod_eq' : off % len = off0 % len := by
                have he : off = blk * len + off0 := by
                  simp only [off, off0]; rw [<- hidx_eq, Nat.add_mul, Nat.mul_assoc, <- hlen_ql]; omega
                rw [he, Nat.mul_comm blk len, Nat.mul_add_mod]
              have heq_w : omegaOf phi hl (m + off) = omegaOf phi hl (m + off0) :=
                (hpt off hoff).trans
                  ((list_getElem_congr hmod_eq' (by rw [hvlen]; exact Nat.mod_lt _ (by omega))
                    (by rw [hvlen]; exact Nat.mod_lt _ (by omega))).trans (hpt off0 hoff0).symm)
              have h1 : m + off = (p + idx) * l + 0 := by simp only [off]; rw [Nat.add_mul]; omega
              have h2 : m + off0 = (p + s) * l + 0 := by simp only [off0]; rw [Nat.add_mul]; omega
              rw [h1, h2, omegaOf_step hl hql.prol _ 0 (by omega), omegaOf_step hl hql.prol _ 0 (by omega)] at heq_w
              exact marked_eq_of_first_eq hql.marked heq_w
  exact hmain v.length hv v rfl

/-- Corollary of Proposition 6: every fixed point `omega` of `phi in Q_l` is aperiodic. -/
theorem ql_aperiodic {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) : IsAperiodic (omegaOf phi hl) := by
  intro hper
  cases hper with
  | intro p hp =>
    cases hp with
    | intro start hpf =>
      apply prop6_power_free hql (factor (omegaOf phi hl) start p) (by rw [factor_length]; exact hpf.1)
      refine Exists.intro start ?_
      rw [repeatWord_length, factor_length]
      apply List.ext_getElem (by simp [factor_length, repeatWord_length])
      intro t h1 h2
      rw [factor_getElem, repeatWord_getElem]; simp only [factor_length, factor_getElem]
      have hppos : 0 < p := hpf.1
      have hper_mod : forall k, omegaOf phi hl (start + k) = omegaOf phi hl (start + k % p) := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
          by_cases hkp : k < p
          . rw [Nat.mod_eq_of_lt hkp]
          . have hst := hpf.2 (start + (k - p)) (by omega)
            have hidx : start + (k - p) + p = start + k := by omega
            rw [hidx] at hst; rw [hst, ih (k - p) (by omega)]
            congr 1; have := Nat.mod_eq_sub_mod (by omega : p <= k); omega
      exact hper_mod t

/-- Explicit suffix-separation bound from Proposition 6: for any `i < j`, `omega[i..]` and
`omega[j..]` differ within the first `(j - i) * l^2` letters. -/
theorem ql_suffix_diff_bound {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {i j : Nat} (hij : i < j) :
    Exists fun k => k < (j - i) * (l * l) /\ Ne (omegaOf phi hl (i + k)) (omegaOf phi hl (j + k)) := by
  apply Classical.byContradiction
  intro hno
  have hall : forall k, k < (j - i) * (l * l) -> omegaOf phi hl (i + k) = omegaOf phi hl (j + k) :=
    fun k hk => Classical.byContradiction (fun hne => hno (Exists.intro k (And.intro hk hne)))
  let d := j - i
  apply prop6_power_free hql (factor (omegaOf phi hl) i d) (by rw [factor_length]; omega)
  refine Exists.intro i ?_
  rw [repeatWord_length, factor_length]
  apply List.ext_getElem (by simp [factor_length, repeatWord_length])
  intro t h1 h2
  have ht : t < (l * l + 1) * d := by rw [factor_length] at h1; exact h1
  rw [factor_getElem, repeatWord_getElem]; simp only [factor_length, factor_getElem]
  have hrec : forall m, m < (l * l + 1) * d -> omegaOf phi hl (i + m) = omegaOf phi hl (i + m % d) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hmd : m < d
      . rw [Nat.mod_eq_of_lt hmd]
      . have hlt' : m - d < d * (l * l) := by rw [Nat.succ_mul, Nat.mul_comm (l * l) d] at hm; omega
        have hst := hall (m - d) hlt'
        have hidx : j + (m - d) = i + m := by omega
        rw [hidx] at hst; rw [<- hst, ih (m - d) (by omega) (by omega)]
        congr 1; have := Nat.mod_eq_sub_mod (by omega : d <= m); omega
  exact hrec t ht

/-! ## Section 5: Pure-`Bool` Lexicographic Order `lexLt` and Dyadic Order-Isomorphism -/

/-- Decidable strict lexicographic comparison on equal-length binary words (`u < v`). -/
def wordLtBool : List (Fin 2) -> List (Fin 2) -> Bool
  | [], [] => false
  | a :: as, b :: bs => if a = b then wordLtBool as bs else decide (a.val < b.val)
  | _, _ => false

/-- Propositional strict lexicographic comparison on equal-length binary words. -/
def wordLt (u v : List (Fin 2)) : Prop :=
  u.length = v.length /\
  Exists fun k => Exists fun hku : k < u.length => Exists fun hkv : k < v.length =>
    (forall t (ht : t < k), u[t]'(Nat.lt_trans ht hku) = v[t]'(Nat.lt_trans ht hkv)) /\
    u[k]'hku = b0 /\ v[k]'hkv = b1

/-- `wordLtBool u v = true` iff `wordLt u v` for equal-length binary words. -/
theorem wordLtBool_eq_true_iff (u v : List (Fin 2)) (hlen : u.length = v.length) :
    wordLtBool u v = true <-> wordLt u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil =>
      exact Iff.intro (fun h => by cases h)
        (fun h => by cases h.2 with | intro k hk => cases hk with | intro h' _ => simp at h')
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simp at hlen; exact hlen
      simp only [wordLtBool]
      by_cases hab : a = b
      . subst hab; simp only [ite_true]; rw [ih bs hlen']
        constructor
        . intro h
          cases h.2 with
          | intro k hk =>
            cases hk with
            | intro hku hk2 =>
              cases hk2 with
              | intro hkv hr =>
                refine And.intro hlen (Exists.intro (k + 1) (Exists.intro (by simp; omega)
                  (Exists.intro (by simp; omega) (And.intro ?_ hr.2))))
                intro t ht; match t with | 0 => rfl | t' + 1 => exact hr.1 t' (by omega)
        . intro h
          cases h.2 with
          | intro k hk =>
            cases hk with
            | intro hku hk2 =>
              cases hk2 with
              | intro hkv hr =>
                cases k with
                | zero => simp only [List.getElem_cons_zero] at hr; exact absurd (hr.2.1.symm.trans hr.2.2) b0_ne_b1
                | succ k' =>
                  refine And.intro hlen' (Exists.intro k' (Exists.intro (by simp at hku; omega)
                    (Exists.intro (by simp at hkv; omega) (And.intro ?_ hr.2))))
                  intro t ht; exact hr.1 (t + 1) (by omega)
      . simp only [hab, ite_false]
        cases fin2_cases a with
        | inl ha =>
          subst ha; have hb := eq_flipBit_of_ne hab; subst hb
          exact Iff.intro (fun _ => And.intro hlen (Exists.intro 0 (Exists.intro (by simp)
            (Exists.intro (by simp) (And.intro (fun _ h => by omega) (And.intro rfl rfl)))))) (fun _ => by decide)
        | inr ha =>
          subst ha; have hb := eq_flipBit_of_ne hab; subst hb
          refine Iff.intro (fun h => absurd h (by decide)) (fun h => ?_)
          cases h.2 with
          | intro k hk =>
            cases hk with
            | intro _ hk2 =>
              cases hk2 with
              | intro _ hr =>
                cases k with
                | zero => simp only [List.getElem_cons_zero] at hr; exact absurd hr.2.1 b0_ne_b1.symm
                | succ k' =>
                  have h0 := hr.1 0 (by omega)
                  simp only [List.getElem_cons_zero] at h0
                  exact absurd h0 b0_ne_b1.symm

/-- Strict lexicographic order on suffixes of an infinite binary word `w`. -/
def lexLt (w : Nat -> Fin 2) (i j : Nat) : Prop :=
  Exists fun k => (forall t, t < k -> w (i + t) = w (j + t)) /\ w (i + k) = b0 /\ w (j + k) = b1

/-- Irreflexivity of `lexLt`. -/
theorem lexLt_irrefl (w : Nat -> Fin 2) (i : Nat) : Not (lexLt w i i) := fun h =>
  match h with | Exists.intro _ hk => b0_ne_b1 (hk.2.1.symm.trans hk.2.2)

/-- Asymmetry of `lexLt`. -/
theorem lexLt_asymm (w : Nat -> Fin 2) {i j : Nat} (h : lexLt w i j) : Not (lexLt w j i) := by
  intro h2
  cases h with
  | intro k1 hk1 =>
    cases h2 with
    | intro k2 hk2 =>
      by_cases hlt : k1 < k2
      . exact b0_ne_b1 (hk1.2.1.symm.trans ((hk2.1 k1 hlt).symm.trans hk1.2.2))
      . by_cases hgt : k2 < k1
        . exact b0_ne_b1 (hk2.2.1.symm.trans ((hk1.1 k2 hgt).symm.trans hk2.2.2))
        . have heq : k1 = k2 := by omega
          subst heq; exact b0_ne_b1 (hk1.2.1.symm.trans hk2.2.2)

/-- Transitivity of `lexLt`. -/
theorem lexLt_trans (w : Nat -> Fin 2) {i j m : Nat}
    (h1 : lexLt w i j) (h2 : lexLt w j m) : lexLt w i m := by
  cases h1 with
  | intro k1 hk1 =>
    cases h2 with
    | intro k2 hk2 =>
      by_cases hlt : k1 < k2
      . exact Exists.intro k1 (And.intro (fun t ht => (hk1.1 t ht).trans (hk2.1 t (by omega)))
          (And.intro hk1.2.1 ((hk2.1 k1 hlt).symm.trans hk1.2.2)))
      . by_cases hgt : k2 < k1
        . exact Exists.intro k2 (And.intro (fun t ht => (hk1.1 t (by omega)).trans (hk2.1 t ht))
            (And.intro ((hk1.1 k2 hgt).trans hk2.2.1) hk2.2.2))
        . have heq : k1 = k2 := by omega
          subst heq; exact absurd (hk1.2.2.symm.trans hk2.2.1) b0_ne_b1.symm

/-- Shifting `lexLt` across a common prefix of length `d`. -/
theorem lexLt_shift_k (w : Nat -> Fin 2) {i j d : Nat}
    (heq : factor w i d = factor w j d) : lexLt w i j <-> lexLt w (i + d) (j + d) := by
  have hpt := (factor_eq_iff w i j d).mp heq
  constructor
  . intro h
    cases h with
    | intro k hk =>
      have hkd : d <= k := Classical.byContradiction (fun hlt =>
        b0_ne_b1 (hk.2.1.symm.trans ((hpt k (by omega)).trans hk.2.2)))
      refine Exists.intro (k - d) (And.intro (fun t ht => by simpa [Nat.add_assoc] using hk.1 (d + t) (by omega))
        (And.intro ?_ ?_))
      . have hidx : i + d + (k - d) = i + k := by omega
        rw [hidx]; exact hk.2.1
      . have hidx : j + d + (k - d) = j + k := by omega
        rw [hidx]; exact hk.2.2
  . intro h
    cases h with
    | intro k hk =>
      refine Exists.intro (d + k) (And.intro ?_ (And.intro (by simpa [Nat.add_assoc] using hk.2.1)
        (by simpa [Nat.add_assoc] using hk.2.2)))
      intro t ht
      by_cases htd : t < d
      . exact hpt t htd
      . have := hk.1 (t - d) (by omega)
        have h1 : i + d + (t - d) = i + t := by omega
        have h2 : j + d + (t - d) = j + t := by omega
        rwa [h1, h2] at this

/-- **Proposition 2 (Valyuzhenich 2014, p. 99):** Strict finite-prefix comparison implies `lexLt`. -/
theorem prop2_prefix_lexLt (w : Nat -> Fin 2) {i j m : Nat}
    (h : wordLt (factor w i m) (factor w j m)) : lexLt w i j := by
  cases h.2 with
  | intro k hk =>
    cases hk with
    | intro hkm hk2 =>
      cases hk2 with
      | intro _ hr =>
        refine Exists.intro k (And.intro (fun t ht => by
          have := hr.1 t ht; rwa [factor_getElem, factor_getElem] at this)
          (And.intro (by have := hr.2.1; rwa [factor_getElem] at this)
            (by have := hr.2.2; rwa [factor_getElem] at this)))

/-- Whenever two length-`m` factors differ, `lexLt` coincides with `wordLtBool`. -/
theorem lexLt_iff_wordLtBool_of_ne (w : Nat -> Fin 2) {i j m : Nat}
    (hne : Ne (factor w i m) (factor w j m)) :
    lexLt w i j <-> wordLtBool (factor w i m) (factor w j m) = true := by
  have hex : Exists fun k => k < m /\ Ne (w (i + k)) (w (j + k)) := by
    apply Classical.byContradiction
    intro hno; apply hne; rw [factor_eq_iff]; intro t ht
    exact Classical.byContradiction (fun h => hno (Exists.intro t (And.intro ht h)))
  cases exists_min_nat (fun k => k < m /\ Ne (w (i + k)) (w (j + k))) hex with
  | intro k hk =>
    have hpre : forall t, t < k -> w (i + t) = w (j + t) :=
      fun t ht => Classical.byContradiction (fun h => hk.2 t ht (And.intro (by omega) h))
    rw [wordLtBool_eq_true_iff _ _ (by simp [factor_length])]
    cases fin2_cases (w (i + k)) with
    | inl h0 =>
      have h1 : w (j + k) = b1 := by have := hk.1.2; rw [h0] at this; exact eq_flipBit_of_ne this
      have hwl : wordLt (factor w i m) (factor w j m) :=
        And.intro (by simp [factor_length]) (Exists.intro k (Exists.intro (by rw [factor_length]; exact hk.1.1)
          (Exists.intro (by rw [factor_length]; exact hk.1.1)
            (And.intro (fun t ht => by rw [factor_getElem, factor_getElem]; exact hpre t ht)
              (And.intro (by rw [factor_getElem]; exact h0) (by rw [factor_getElem]; exact h1))))))
      exact Iff.intro (fun _ => hwl) (fun _ => prop2_prefix_lexLt w hwl)
    | inr h1 =>
      have h0 : w (j + k) = b0 := by have := hk.1.2; rw [h1] at this; exact eq_flipBit_of_ne this
      have hji : lexLt w j i := Exists.intro k (And.intro (fun t ht => (hpre t ht).symm) (And.intro h0 h1))
      exact Iff.intro (fun hij => absurd hji (lexLt_asymm w hij))
        (fun hwl => absurd (prop2_prefix_lexLt w hwl) (lexLt_asymm w hji))

/-- Strict trichotomy of `lexLt` on `omega = phi^omega(0)` for every `phi in Q_l`. -/
theorem lexLt_trichotomy {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {i j : Nat} (hne : Ne i j) :
    lexLt (omegaOf phi hl) i j \/ lexLt (omegaOf phi hl) j i := by
  have hex : Exists fun k => Ne (omegaOf phi hl (i + k)) (omegaOf phi hl (j + k)) := by
    by_cases hlt : i < j
    . cases ql_suffix_diff_bound hql hlt with | intro k hk => exact Exists.intro k hk.2
    . have hgt : j < i := by omega
      cases ql_suffix_diff_bound hql hgt with | intro k hk => exact Exists.intro k (Ne.symm hk.2)
  cases exists_min_nat (fun k => Ne (omegaOf phi hl (i + k)) (omegaOf phi hl (j + k))) hex with
  | intro k hk =>
    have hpre : forall t, t < k -> omegaOf phi hl (i + t) = omegaOf phi hl (j + t) :=
      fun t ht => Classical.byContradiction (fun h => hk.2 t ht h)
    cases fin2_cases (omegaOf phi hl (i + k)) with
    | inl h0 =>
      have h1 : omegaOf phi hl (j + k) = b1 := by have := hk.1; rw [h0] at this; exact eq_flipBit_of_ne this
      exact Or.inl (Exists.intro k (And.intro hpre (And.intro h0 h1)))
    | inr h1 =>
      have h0 : omegaOf phi hl (j + k) = b0 := by have := hk.1; rw [h1] at this; exact eq_flipBit_of_ne this
      exact Or.inr (Exists.intro k (And.intro (fun t ht => (hpre t ht).symm) (And.intro h0 h1)))

/-- Computable decision procedure for `lexLt (omegaOf phi hl) i j` via Proposition 6. -/
def lexLtDec {l : Nat} (phi : UniformMorphism 2 l) (hl : 2 <= l) (i j : Nat) : Bool :=
  if i = j then false
  else
    let win := (if i < j then j - i else i - j) * (l * l)
    wordLtBool (factor (omegaOf phi hl) i win) (factor (omegaOf phi hl) j win)

/-- Soundness and completeness of `lexLtDec`. -/
theorem lexLtDec_eq_true_iff {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (i j : Nat) :
    lexLtDec phi hl i j = true <-> lexLt (omegaOf phi hl) i j := by
  unfold lexLtDec
  by_cases heq : i = j
  . subst heq; simp only [ite_true]
    exact Iff.intro (fun h => by cases h) (fun h => absurd h (lexLt_irrefl _ i))
  . simp only [heq, ite_false]
    have hne_f : Ne (factor (omegaOf phi hl) i ((if i < j then j - i else i - j) * (l * l)))
        (factor (omegaOf phi hl) j ((if i < j then j - i else i - j) * (l * l))) := by
      intro hfeq
      have hpt := (factor_eq_iff (omegaOf phi hl) i j _).mp hfeq
      by_cases hlt : i < j
      . cases ql_suffix_diff_bound hql hlt with
        | intro k hk => exact hk.2 (hpt k (by simp [hlt]; exact hk.1))
      . have hgt : j < i := by omega
        cases ql_suffix_diff_bound hql hgt with
        | intro k hk => exact hk.2 (hpt k (by simp [hlt]; exact hk.1)).symm
    exact (lexLt_iff_wordLtBool_of_ne (omegaOf phi hl) hne_f).symm

/-- Exact scaled `N`-bit dyadic partial sum `sum_{t=0}^{N-1} w(i + t) * 2^(N - 1 - t)`. -/
def dyadicSum (w : Nat -> Fin 2) (i : Nat) : Nat -> Nat
  | 0 => 0
  | N + 1 => 2 * dyadicSum w i N + (w (i + N)).val

/-- Upper bound `dyadicSum w i N < 2 ^ N`. -/
theorem dyadicSum_lt_pow (w : Nat -> Fin 2) (i N : Nat) : dyadicSum w i N < 2 ^ N := by
  induction N with
  | zero => simp [dyadicSum]
  | succ N ih => rw [dyadicSum, Nat.pow_succ]; have := (w (i + N)).isLt; omega

/-- Splitting `dyadicSum w i (a + b)` into high `a` bits and low `b` bits. -/
theorem dyadicSum_add (w : Nat -> Fin 2) (i a b : Nat) :
    dyadicSum w i (a + b) = dyadicSum w i a * 2 ^ b + dyadicSum w (i + a) b := by
  induction b with
  | zero => simp [dyadicSum]
  | succ b ih =>
    rw [<- Nat.add_assoc, dyadicSum, ih, dyadicSum, Nat.pow_succ]
    have hidx : i + a + b = i + (a + b) := by omega
    rw [hidx, Nat.mul_add, Nat.mul_comm 2 (dyadicSum w i a * 2 ^ b), Nat.mul_assoc]; omega

/-- Equality of `dyadicSum` on an identical length-`k` prefix. -/
theorem dyadicSum_eq_of_prefix (w : Nat -> Fin 2) {i j k : Nat}
    (h : forall t, t < k -> w (i + t) = w (j + t)) : dyadicSum w i k = dyadicSum w j k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dyadicSum, dyadicSum, ih (fun t ht => h t (by omega)), h k (by omega)]

/-- Strict tail separation: if `i, j` first differ at `k` with `w(i+k)=0, w(j+k)=1`, then for
every `N >= k + l + 2`, `dyadicSum w i N + 2^(N - (k + l + 2)) < dyadicSum w j N`. -/
theorem dyadicSum_gap_of_lexLt {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {i j k N : Nat}
    (hpre : forall t, t < k -> omegaOf phi hl (i + t) = omegaOf phi hl (j + t))
    (hi0 : omegaOf phi hl (i + k) = b0) (hj1 : omegaOf phi hl (j + k) = b1) (hN : k + l + 2 <= N) :
    dyadicSum (omegaOf phi hl) i N + 2 ^ (N - (k + l + 2)) < dyadicSum (omegaOf phi hl) j N := by
  have hbase : dyadicSum (omegaOf phi hl) i (k + 1) + 1 = dyadicSum (omegaOf phi hl) j (k + 1) := by
    rw [dyadicSum, dyadicSum, dyadicSum_eq_of_prefix _ hpre, hi0, hj1]; rfl
  have htail_i : dyadicSum (omegaOf phi hl) (i + (k + 1)) (l + 1) + 2 <= 2 ^ (l + 1) := by
    cases no_run_l_plus_one hql (i + (k + 1)) b1 with
    | intro t ht =>
      have ht0 : omegaOf phi hl (i + (k + 1) + t) = b0 := by
        have := eq_flipBit_of_ne (Ne.symm ht.2); rwa [flipBit_b1] at this
      have hsplit : l + 1 = (t + 1) + (l - t) := by omega
      rw [hsplit, dyadicSum_add, Nat.pow_add]
      have h1 : dyadicSum (omegaOf phi hl) (i + (k + 1)) (t + 1) + 2 <= 2 ^ (t + 1) := by
        rw [dyadicSum, ht0, Nat.pow_succ]
        have := dyadicSum_lt_pow (omegaOf phi hl) (i + (k + 1)) t
        change 2 * _ + 0 + 2 <= _; omega
      have h2 := dyadicSum_lt_pow (omegaOf phi hl) (i + (k + 1) + (t + 1)) (l - t)
      have hmul := Nat.mul_le_mul_right (2 ^ (l - t)) h1; rw [Nat.add_mul] at hmul
      have hpos : 1 <= 2 ^ (l - t) := Nat.one_le_pow _ 2 (by decide); omega
  have hmid : dyadicSum (omegaOf phi hl) i (k + l + 2) + 2 <= dyadicSum (omegaOf phi hl) j (k + l + 2) := by
    have heq : k + l + 2 = (k + 1) + (l + 1) := by omega
    rw [heq, dyadicSum_add _ i (k + 1) (l + 1), dyadicSum_add _ j (k + 1) (l + 1),
      <- hbase, Nat.add_mul, Nat.one_mul]
    omega
  let r := N - (k + l + 2)
  have hN_eq : N = (k + l + 2) + r := by omega
  rw [hN_eq, dyadicSum_add _ i (k + l + 2) r, dyadicSum_add _ j (k + l + 2) r]
  have hlt := dyadicSum_lt_pow (omegaOf phi hl) (i + (k + l + 2)) r
  have hmul := Nat.mul_le_mul_right (2 ^ r) hmid; rw [Nat.add_mul] at hmul
  have hr_eq : (k + l + 2) + r - (k + l + 2) = r := by omega
  rw [hr_eq]; omega

/-- **Zero-Mathlib Dyadic Order-Isomorphism:** For every `phi in Q_l`, distinct `i != j`, and
`N >= |j - i| * l^2 + l + 2`, `lexLt` coincides with strict inequality of `N`-bit dyadic sums. -/
theorem lexLt_iff_dyadicSum_lt {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {i j N : Nat} (hne : Ne i j)
    (hN : (if i < j then j - i else i - j) * (l * l) + l + 2 <= N) :
    lexLt (omegaOf phi hl) i j <->
      dyadicSum (omegaOf phi hl) i N < dyadicSum (omegaOf phi hl) j N := by
  have hdir : forall a b : Nat, Ne a b ->
      (if a < b then b - a else a - b) * (l * l) + l + 2 <= N ->
      lexLt (omegaOf phi hl) a b -> dyadicSum (omegaOf phi hl) a N < dyadicSum (omegaOf phi hl) b N := by
    intro a b hab hNb hlt
    cases hlt with
    | intro k hk =>
      have hk_lt : k < (if a < b then b - a else a - b) * (l * l) := by
        by_cases h1 : a < b
        . cases ql_suffix_diff_bound hql h1 with
          | intro k0 hk0 =>
            have : k <= k0 := Classical.byContradiction (fun hg => hk0.2 (hk.1 k0 (by omega)))
            simp [h1]; omega
        . have h2 : b < a := by omega
          cases ql_suffix_diff_bound hql h2 with
          | intro k0 hk0 =>
            have : k <= k0 := Classical.byContradiction (fun hg => hk0.2 (hk.1 k0 (by omega)).symm)
            simp [h1]; omega
      have hN' : k + l + 2 <= N := by
        by_cases h1 : a < b
        . simp only [h1, ite_true] at hk_lt hNb; omega
        . simp only [h1, ite_false] at hk_lt hNb; omega
      have hgap := dyadicSum_gap_of_lexLt hql hk.1 hk.2.1 hk.2.2 hN'
      have hpos : 1 <= 2 ^ (N - (k + l + 2)) := Nat.one_le_pow _ 2 (by decide); omega
  constructor
  . exact hdir i j hne hN
  . intro hsum
    cases lexLt_trichotomy hql hne with
    | inl hlt => exact hlt
    | inr hgt =>
      have hN' : (if j < i then i - j else j - i) * (l * l) + l + 2 <= N := by
        by_cases h1 : i < j
        . have h2 : Not (j < i) := by omega
          simpa [h1, h2] using hN
        . have h2 : j < i := by omega
          simpa [h1, h2] using hN
      have := hdir j i (Ne.symm hne) hN' hgt; omega

/-- Negative control (`01^omega` vs `10^omega`): without run-length avoidance, `dyadicSum` differs
by only `1` at every precision `N >= 1` despite `lexLt` holding at index `0`. -/
theorem dyadic_gap_fails_without_run_avoidance :
    let w0 : Nat -> Fin 2 := fun n => if n = 0 then b0 else b1
    let w1 : Nat -> Fin 2 := fun n => if n = 0 then b1 else b0
    (w0 0 = b0 /\ w1 0 = b1) /\ forall N, 1 <= N -> dyadicSum w0 0 N + 1 = dyadicSum w1 0 N := by
  intro w0 w1; refine And.intro (And.intro rfl rfl) ?_
  intro N hN
  induction N with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero => rfl
    | succ N' =>
      have hrec := ih (by omega)
      change 2 * dyadicSum w0 0 (N' + 1) + (w0 (0 + (N' + 1))).val + 1 =
        2 * dyadicSum w1 0 (N' + 1) + (w1 (0 + (N' + 1))).val
      have h0 : (w0 (0 + (N' + 1))).val = 1 := rfl
      have h1 : (w1 (0 + (N' + 1))).val = 0 := rfl
      rw [h0, h1]; omega

/-! ## Section 6: Proposition 1, Lemmas 1-5 (0-Indexed), and Section 10 Optimality -/

/-- Directional finite-word comparison: `dirLt b0 u v` is `wordLt u v`, `dirLt b1 u v` is `wordLt v u`. -/
def dirLt (a : Fin 2) (u v : List (Fin 2)) : Prop := if a = b0 then wordLt u v else wordLt v u

/-- Directional infinite-suffix comparison: `dirLex w b0 i j` is `lexLt w j i` (`R(i) > R(j)`),
while `dirLex w b1 i j` is `lexLt w i j` (`R(i) < R(j)`). -/
def dirLex (w : Nat -> Fin 2) (a : Fin 2) (i j : Nat) : Prop := if a = b0 then lexLt w j i else lexLt w i j

/-- **Proposition 1 (Valyuzhenich 2014, p. 99):** Unified form for both letters `a : Fin 2`.
If `a :: u` is a prefix of `phi(a)` and `a :: v` is a subword of `phi(0)` or `phi(1)` with
`|u| = |v|`, then `v = u \/ dirLt a v u`. -/
theorem prop1_block_extremal {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) (a : Fin 2) (u v : List (Fin 2)) (hlen : u.length = v.length)
    (hpre : IsPrefixOf (a :: u) (block phi a)) (hsub : InEitherBlock phi (a :: v)) :
    v = u \/ dirLt a v u := by
  by_cases heq : v = u
  . exact Or.inl heq
  . right
    have hex : Exists fun k => Exists fun hk : k < u.length => Ne (u[k]'hk) (v[k]'(by omega)) := by
      apply Classical.byContradiction; intro hno; apply heq
      apply List.ext_getElem hlen.symm; intro k h1 h2
      exact Classical.byContradiction (fun h => hno (Exists.intro k (Exists.intro h2 (Ne.symm h))))
    cases exists_min_nat (fun k => Exists fun hk : k < u.length => Ne (u[k]'hk) (v[k]'(by omega))) hex with
    | intro k hk =>
      cases hk.1 with
      | intro hku hkne =>
        have hsame : forall t (ht : t < k), u[t]'(by omega) = v[t]'(by omega) :=
          fun t ht => Classical.byContradiction (fun h => hk.2 t ht (Exists.intro (by omega) h))
        cases hpre with
        | intro suf hsuf =>
          have hlen_l : u.length + 1 <= l := by
            have := congrArg List.length hsuf; rw [block_length] at this; simp at this; omega
          have hpre_at : forall t (ht : t < u.length + 1),
              phi.img a (Fin.mk t (by omega)) = (a :: u)[t]'(by simp; omega) := by
            intro t ht
            have h1 := list_getElem_of_eq hsuf t (by simp; omega) (by rw [block_length]; omega)
            rw [block_getElem, List.getElem_append_left (by simp; omega)] at h1; exact h1.symm
          by_cases hbad : u[k]'hku = a
          . exfalso
            have hvk : v[k]'(by omega) = flipBit a := by have := hkne; rw [hbad] at this; exact eq_flipBit_of_ne this
            have hak1 : phi.img a (Fin.mk (k + 1) (by omega)) = a := by
              have := hpre_at (k + 1) (by omega); simp only [List.getElem_cons_succ] at this; exact this.trans hbad
            have hqp := ql_prop_idx hql a (k := k + 1) (by omega) (by omega) hak1
            have hno_c : forall c : Fin 2, Not (IsSubwordOf (a :: v) (block phi c)) := by
              intro c hsc
              rw [isSubwordOf_iff_idx] at hsc
              cases hsc with
              | intro p hp =>
                have hpl : p + (k + 1) + 1 <= l := by
                  have := hp.1; rw [block_length] at this; simp at this; omega
                have hbad' := hqp.1 c p hpl (fun t ht => by
                  have h1 := hp.2 t (by simp; omega) (by rw [block_length]; omega); rw [block_getElem] at h1
                  rw [h1, hpre_at t (by omega)]
                  match t with | 0 => rfl | t' + 1 => exact (hsame t' (by omega)).symm)
                have hlast := hp.2 (k + 1) (by simp; omega) (by rw [block_length]; omega); rw [block_getElem] at hlast
                exact hbad' (hlast.trans hvk)
            cases hsub with | inl h0 => exact hno_c b0 h0 | inr h1 => exact hno_c b1 h1
          . have huk : u[k]'hku = flipBit a := eq_flipBit_of_ne (Ne.symm hbad)
            have hvk : v[k]'(by omega) = a := by
              have := hkne; rw [huk] at this; have hf := eq_flipBit_of_ne this; rwa [flipBit_flipBit] at hf
            cases fin2_cases a with
            | inl ha =>
              subst ha; simp only [dirLt, ite_true]
              exact And.intro hlen.symm (Exists.intro k (Exists.intro (by omega) (Exists.intro hku
                (And.intro (fun t ht => (hsame t ht).symm) (And.intro hvk huk)))))
            | inr ha =>
              subst ha; simp only [dirLt, b0_ne_b1.symm, ite_false]
              exact And.intro hlen (Exists.intro k (Exists.intro hku (Exists.intro (by omega)
                (And.intro hsame (And.intro huk hvk)))))

/-- **Lemma 1 (Valyuzhenich 2014, p. 98, 0-indexed):** If `w i = w j = a`, `i % l = 0`, and
`j % l != 0`, then `dirLex w a i j` (`lexLt w j i` for `a = 0`, `lexLt w i j` for `a = 1`). -/
theorem lemma1_block_start_extremal {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {a : Fin 2} {i j : Nat}
    (hwi : omegaOf phi hl i = a) (hwj : omegaOf phi hl j = a)
    (hi : i % l = 0) (hj : Ne (j % l) 0) : dirLex (omegaOf phi hl) a i j := by
  have hind : forall K, forall (a : Fin 2) (i j : Nat),
      omegaOf phi hl i = a -> omegaOf phi hl j = a -> i % l = 0 -> Ne (j % l) 0 ->
      (forall t, t < K -> omegaOf phi hl (i + t) = omegaOf phi hl (j + t)) ->
      Ne (omegaOf phi hl (i + K)) (omegaOf phi hl (j + K)) -> dirLex (omegaOf phi hl) a i j := by
    intro K
    induction K using Nat.strongRecOn with
    | ind K ih =>
      intro a i j hwi hwj hi hj hpre hdiff
      let r := j % l; let d := l - r
      have hr : 0 < r /\ r < l := And.intro (by omega) (Nat.mod_lt j (by omega))
      have hd : 1 <= d /\ d < l := by omega
      have hmi := div_mul_add_mod i l; have hmj := div_mul_add_mod j l
      have hwqi : omegaOf phi hl (i / l) = a := by
        have hst := omegaOf_step hl hql.prol (i / l) 0 (by omega)
        rw [Nat.add_zero, ql_starts_with hql] at hst
        have : (i / l) * l = i := by omega
        rw [this] at hst; exact hst.symm.trans hwi
      have hfi_at : forall t (ht : t < d), omegaOf phi hl (i + t) = phi.img a (Fin.mk t (by omega)) := by
        intro t ht
        have h1 : i + t = (i / l) * l + t := by omega
        rw [h1, omegaOf_step hl hql.prol (i / l) t (by omega), hwqi]
      have hfj_at : forall t (ht : t < d),
          omegaOf phi hl (j + t) = phi.img (omegaOf phi hl (j / l)) (Fin.mk (r + t) (by omega)) := by
        intro t ht
        have h1 : j + t = (j / l) * l + (r + t) := by omega
        rw [h1, omegaOf_step hl hql.prol (j / l) (r + t) (by omega)]
      by_cases hKd : K < d
      . have hbad : Ne (phi.img a (Fin.mk K (by omega))) a -> dirLex (omegaOf phi hl) a i j := by
          intro hnea
          have h1 : omegaOf phi hl (i + K) = flipBit a := (hfi_at K hKd).trans (eq_flipBit_of_ne (Ne.symm hnea))
          have h2 : omegaOf phi hl (j + K) = a := by
            rw [h1] at hdiff; have hf := eq_flipBit_of_ne hdiff; rwa [flipBit_flipBit] at hf
          cases fin2_cases a with
          | inl ha =>
            subst ha; simp only [dirLex, ite_true]
            exact Exists.intro K (And.intro (fun t ht => (hpre t ht).symm) (And.intro h2 h1))
          | inr ha =>
            subst ha; simp only [dirLex, b0_ne_b1.symm, ite_false]
            exact Exists.intro K (And.intro hpre (And.intro h1 h2))
        apply hbad
        intro haK
        have hKpos : 1 <= K := by
          cases K with | zero => exact absurd (hwi.trans hwj.symm) hdiff | succ _ => omega
        have hqp := ql_prop_idx hql a hKpos (by omega) haK
        have hlast : phi.img (omegaOf phi hl (j / l)) (Fin.mk (r + K) (by omega)) = flipBit a := by
          rw [<- hfj_at K hKd]; have := hdiff; rw [hfi_at K hKd, haK] at this; exact eq_flipBit_of_ne this
        exact hqp.1 (omegaOf phi hl (j / l)) r (by omega)
          (fun t ht => (hfj_at t (by omega)).symm.trans ((hpre t ht).symm.trans (hfi_at t (by omega)))) hlast
      . have hwid : omegaOf phi hl (i + d) = flipBit a := by
          apply Classical.byContradiction
          intro hne
          have hEq : omegaOf phi hl (i + d) = a := by
            have := eq_flipBit_of_ne (Ne.symm hne); rwa [flipBit_flipBit] at this
          have hphi_d : phi.img a (Fin.mk d hd.2) = a := by
            have h1 : i + d = (i / l) * l + d := by omega
            have hst := omegaOf_step hl hql.prol (i / l) d hd.2; rw [<- h1, hwqi] at hst; exact hst.symm.trans hEq
          exact (ql_prop_idx hql a hd.1 hd.2 hphi_d).2 (omegaOf phi hl (j / l))
            (fun t ht => by
              have hidx : l - d + t = r + t := by omega
              simpa [hidx] using (hfj_at t ht).symm.trans ((hpre t (by omega)).symm.trans (hfi_at t ht)))
        by_cases hKeq : K = d
        . subst hKeq
          have hwjd : omegaOf phi hl (j + d) = a := by
            rw [hwid] at hdiff; have hf := eq_flipBit_of_ne hdiff; rw [flipBit_flipBit] at hf; exact hf
          cases fin2_cases a with
          | inl ha =>
            subst ha; simp only [dirLex, ite_true]
            exact Exists.intro d (And.intro (fun t ht => (hpre t ht).symm) (And.intro hwjd hwid))
          | inr ha =>
            subst ha; simp only [dirLex, b0_ne_b1.symm, ite_false]
            exact Exists.intro d (And.intro hpre (And.intro hwid hwjd))
        . have hwjd : omegaOf phi hl (j + d) = flipBit a := (hpre d (by omega)).symm.trans hwid
          have hj'_mod : (j + d) % l = 0 := by
            have : j + d = (j / l + 1) * l := by rw [Nat.succ_mul]; omega
            rw [this]; exact Nat.mul_mod_left _ _
          have hi'_mod : Ne ((i + d) % l) 0 := by
            have h1 : i + d = (i / l) * l + d := by omega
            rw [h1, Nat.mul_comm (i / l) l, Nat.mul_add_mod, Nat.mod_eq_of_lt hd.2]; omega
          have hfac_eq : factor (omegaOf phi hl) i d = factor (omegaOf phi hl) j d :=
            (factor_eq_iff _ i j d).mpr (fun t ht => hpre t (by omega))
          have hrec := ih (K - d) (by omega) (flipBit a) (j + d) (i + d) hwjd hwid hj'_mod hi'_mod
            (fun t ht => by simpa [Nat.add_assoc] using (hpre (d + t) (by omega)).symm)
            (by
              have h1 : j + d + (K - d) = j + K := by omega
              have h2 : i + d + (K - d) = i + K := by omega
              rw [h1, h2]; exact Ne.symm hdiff)
          cases fin2_cases a with
          | inl ha =>
            subst ha; simp only [dirLex, flipBit_b0, b0_ne_b1.symm, ite_false, ite_true] at hrec |-
            exact (lexLt_shift_k _ hfac_eq.symm).mpr hrec
          | inr ha =>
            subst ha; simp only [dirLex, flipBit_b1, b0_ne_b1.symm, ite_false, ite_true] at hrec |-
            exact (lexLt_shift_k _ hfac_eq).mpr hrec
  have hne_ij : Ne i j := fun heq => hj (by rw [<- heq]; exact hi)
  have hex : Exists fun k => Ne (omegaOf phi hl (i + k)) (omegaOf phi hl (j + k)) := by
    by_cases hlt : i < j
    . cases ql_suffix_diff_bound hql hlt with | intro k hk => exact Exists.intro k hk.2
    . have hgt : j < i := by omega
      cases ql_suffix_diff_bound hql hgt with | intro k hk => exact Exists.intro k (Ne.symm hk.2)
  cases exists_min_nat (fun k => Ne (omegaOf phi hl (i + k)) (omegaOf phi hl (j + k))) hex with
  | intro K hK => exact hind K a i j hwi hwj hi hj (fun t ht => Classical.byContradiction (fun h => hK.2 t ht h)) hK.1

/-- Explicit block-and-offset decision predicate for Lemma 2 (`0`-indexed `r1, r2 < l`). -/
def blockRel {l : Nat} (phi : UniformMorphism 2 l) (a b : Fin 2) (r1 r2 : Nat) : Bool :=
  if r1 = r2 then wordLtBool ((block phi a).drop r1) ((block phi b).drop r2)
  else if r1 < r2 then
    let m := l - r2; let y1 := ((block phi a).drop r1).take m; let y2 := (block phi b).drop r2
    if y1 = y2 then
      if h : r1 + m < l then decide (phi.img a (Fin.mk (r1 + m) h) = b0) else false
    else wordLtBool y1 y2
  else
    let m := l - r1; let y1 := (block phi a).drop r1; let y2 := ((block phi b).drop r2).take m
    if y1 = y2 then
      if h : r2 + m < l then decide (phi.img b (Fin.mk (r2 + m) h) = b1) else false
    else wordLtBool y1 y2

/-- Helper: extracting a slice of a single block as a factor of `omegaOf phi hl`. -/
private theorem factor_block_slice {l : Nat} {phi : UniformMorphism 2 l} (hl : 2 <= l)
    (hprol : IsProlongableOn phi (by omega) b0) (q off len : Nat) (h : off + len <= l) :
    factor (omegaOf phi hl) (q * l + off) len = ((block phi (omegaOf phi hl q)).drop off).take len := by
  apply List.ext_getElem (by simp [factor_length, block_length]; omega)
  intro t h1 h2
  have ht : t < len := by rw [factor_length] at h1; exact h1
  rw [factor_getElem, List.getElem_take, List.getElem_drop, block_getElem]
  have hidx : q * l + off + t = q * l + (off + t) := by omega
  rw [hidx]; exact omegaOf_step hl hprol q (off + t) (by omega)

/-- **Lemma 2 (Valyuzhenich 2014, p. 100, 0-indexed):** When `w i = w j` and either
`i % l != j % l` or `w (i / l) != w (j / l)`, `lexLt w i j` is uniquely determined by
`(w (i / l), w (j / l), i % l, j % l)` via `blockRel`. -/
theorem lemma2_blockRel_iff {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {i j : Nat} (_hw : omegaOf phi hl i = omegaOf phi hl j)
    (hcond : Ne (i % l) (j % l) \/ Ne (omegaOf phi hl (i / l)) (omegaOf phi hl (j / l))) :
    lexLt (omegaOf phi hl) i j <->
      blockRel phi (omegaOf phi hl (i / l)) (omegaOf phi hl (j / l)) (i % l) (j % l) = true := by
  have half_lt : forall (p q : Nat) (hlt : p % l < q % l),
      lexLt (omegaOf phi hl) p q <->
        (if ((block phi (omegaOf phi hl (p / l))).drop (p % l)).take (l - q % l) =
            (block phi (omegaOf phi hl (q / l))).drop (q % l)
         then decide (phi.img (omegaOf phi hl (p / l))
           (Fin.mk (p % l + (l - q % l)) (by have := Nat.mod_lt q (by omega : 0 < l); omega)) = b0)
         else wordLtBool (((block phi (omegaOf phi hl (p / l))).drop (p % l)).take (l - q % l))
           ((block phi (omegaOf phi hl (q / l))).drop (q % l))) = true := by
    intro p q hlt
    let m := l - q % l
    let y1 := ((block phi (omegaOf phi hl (p / l))).drop (p % l)).take m
    let y2 := (block phi (omegaOf phi hl (q / l))).drop (q % l)
    have hrp := Nat.mod_lt p (by omega : 0 < l); have hrq := Nat.mod_lt q (by omega : 0 < l)
    have hp_div := div_mul_add_mod p l; have hq_div := div_mul_add_mod q l
    have hfp : factor (omegaOf phi hl) p m = y1 := by
      have := factor_block_slice hl hql.prol (p / l) (p % l) m (by omega); rwa [hp_div] at this
    have hfq : factor (omegaOf phi hl) q m = y2 := by
      have h1 := factor_block_slice hl hql.prol (q / l) (q % l) m (by omega); rw [hq_div] at h1
      rw [List.take_of_length_le (by rw [List.length_drop, block_length]; exact Nat.le_refl _)] at h1
      exact h1
    change lexLt (omegaOf phi hl) p q <->
      (if y1 = y2 then decide (phi.img (omegaOf phi hl (p / l))
        (Fin.mk (p % l + m) (by omega)) = b0) else wordLtBool y1 y2) = true
    by_cases hy : y1 = y2
    . simp only [hy, ite_true]
      rw [lexLt_shift_k _ (hfp.trans (hy.trans hfq.symm))]
      have hpm : p + m = (p / l) * l + (p % l + m) := by omega
      have hqm : q + m = (q / l + 1) * l := by rw [Nat.succ_mul]; omega
      have hpm_mod : Ne ((p + m) % l) 0 := by
        rw [hpm, Nat.mul_comm (p / l) l, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
      have hqm_mod : (q + m) % l = 0 := by rw [hqm]; exact Nat.mul_mod_left _ _
      let finIdx : Fin l := Fin.mk (p % l + m) (by omega)
      have hwpm : omegaOf phi hl (p + m) = phi.img (omegaOf phi hl (p / l)) finIdx := by
        rw [hpm]; exact omegaOf_step hl hql.prol (p / l) (p % l + m) (by omega)
      change lexLt (omegaOf phi hl) (p + m) (q + m) <-> decide (phi.img (omegaOf phi hl (p / l)) finIdx = b0) = true
      by_cases hz : phi.img (omegaOf phi hl (p / l)) finIdx = b0
      . simp only [hz, decide_true]; refine Iff.intro (fun _ => trivial) (fun _ => ?_)
        rw [hz] at hwpm
        cases fin2_cases (omegaOf phi hl (q + m)) with
        | inl hq0 => simpa [dirLex] using lemma1_block_start_extremal hql hq0 hwpm hqm_mod hpm_mod
        | inr hq1 => exact Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro hwpm hq1))
      . simp only [hz, decide_false]
        have hz1 : omegaOf phi hl (p + m) = b1 := hwpm.trans (eq_flipBit_of_ne (Ne.symm hz))
        refine Iff.intro (fun hlt' => ?_) (fun h => by cases h)
        cases fin2_cases (omegaOf phi hl (q + m)) with
        | inl hq0 =>
          have hgt : lexLt (omegaOf phi hl) (q + m) (p + m) :=
            Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro hq0 hz1))
          exact absurd hgt (lexLt_asymm _ hlt')
        | inr hq1 =>
          have hl1 := lemma1_block_start_extremal hql hq1 hz1 hqm_mod hpm_mod
          simp only [dirLex, b0_ne_b1.symm, ite_false] at hl1; exact absurd hl1 (lexLt_asymm _ hlt')
    . simp only [hy, ite_false]
      rw [lexLt_iff_wordLtBool_of_ne _ (by rwa [hfp, hfq]), hfp, hfq]
  have hr1 := Nat.mod_lt i (by omega : 0 < l); have hr2 := Nat.mod_lt j (by omega : 0 < l)
  have hi_div := div_mul_add_mod i l; have hj_div := div_mul_add_mod j l
  unfold blockRel
  by_cases hreq : i % l = j % l
  . simp only [hreq, ite_true]
    have hab : Ne (omegaOf phi hl (i / l)) (omegaOf phi hl (j / l)) :=
      match hcond with | Or.inl h => absurd hreq h | Or.inr h => h
    let m := l - j % l
    have hfi : factor (omegaOf phi hl) i m = (block phi (omegaOf phi hl (i / l))).drop (j % l) := by
      have h1 := factor_block_slice hl hql.prol (i / l) (j % l) m (by omega)
      have h2 : (i / l) * l + j % l = i := by omega
      rw [h2] at h1
      have : ((block phi (omegaOf phi hl (i / l))).drop (j % l)).length = m := by
        simp [block_length]; omega
      rwa [List.take_of_length_le (by omega)] at h1
    have hfj : factor (omegaOf phi hl) j m = (block phi (omegaOf phi hl (j / l))).drop (j % l) := by
      have h1 := factor_block_slice hl hql.prol (j / l) (j % l) m (by omega); rw [hj_div] at h1
      have : ((block phi (omegaOf phi hl (j / l))).drop (j % l)).length = m := by simp [block_length]; omega
      rwa [List.take_of_length_le (by omega)] at h1
    have hne_f : Ne (factor (omegaOf phi hl) i m) (factor (omegaOf phi hl) j m) := by
      intro hfeq
      have hlast := (factor_eq_iff (omegaOf phi hl) i j m).mp hfeq (m - 1) (by omega)
      have e1 : i + (m - 1) = (i / l) * l + (l - 1) := by omega
      have e2 : j + (m - 1) = (j / l) * l + (l - 1) := by omega
      rw [e1, e2, omegaOf_step hl hql.prol _ (l - 1) (by omega), omegaOf_step hl hql.prol _ (l - 1) (by omega)] at hlast
      exact hab (marked_eq_of_last_eq hql.marked hlast)
    rw [lexLt_iff_wordLtBool_of_ne _ hne_f, hfi, hfj]
  . simp only [hreq, ite_false]
    by_cases hlt : i % l < j % l
    . simp only [hlt, ite_true, show i % l + (l - j % l) < l by omega, dite_true]
      exact half_lt i j hlt
    . simp only [hlt, ite_false, show j % l + (l - i % l) < l by omega, dite_true]
      have hgt : j % l < i % l := by omega
      have hrev := half_lt j i hgt
      have hne_ij : Ne i j := fun h => hreq (by rw [h])
      have hnot_iff : lexLt (omegaOf phi hl) i j <-> Not (lexLt (omegaOf phi hl) j i) :=
        Iff.intro (lexLt_asymm _) (fun hn =>
          match lexLt_trichotomy hql hne_ij with | Or.inl h => h | Or.inr h => absurd h hn)
      rw [hnot_iff, hrev]
      let m := l - i % l
      let y1 := (block phi (omegaOf phi hl (i / l))).drop (i % l)
      let y2 := ((block phi (omegaOf phi hl (j / l))).drop (j % l)).take m
      by_cases hy : y1 = y2
      . have hy_exp : (block phi (omegaOf phi hl (i / l))).drop (i % l) =
            ((block phi (omegaOf phi hl (j / l))).drop (j % l)).take (l - i % l) := hy
        simp only [eq_true hy_exp.symm, eq_true hy_exp, ite_true]
        cases fin2_cases (phi.img (omegaOf phi hl (j / l)) (Fin.mk (j % l + (l - i % l)) (by omega))) with
        | inl h0 => simp [h0, b0_ne_b1]
        | inr h1 => simp [h1, b0_ne_b1.symm]
      . have hy_exp : Ne ((block phi (omegaOf phi hl (i / l))).drop (i % l))
            (((block phi (omegaOf phi hl (j / l))).drop (j % l)).take (l - i % l)) := hy
        simp only [eq_false (Ne.symm hy_exp), eq_false hy_exp, ite_false]
        have h1 : factor (omegaOf phi hl) i m = y1 := by
          have hs := factor_block_slice hl hql.prol (i / l) (i % l) m (by omega); rw [hi_div] at hs
          rw [List.take_of_length_le (by rw [List.length_drop, block_length]; exact Nat.le_refl _)] at hs
          exact hs
        have h2 : factor (omegaOf phi hl) j m = y2 := by
          have hs := factor_block_slice hl hql.prol (j / l) (j % l) m (by omega); rwa [hj_div] at hs
        have hne_f : Ne (factor (omegaOf phi hl) i m) (factor (omegaOf phi hl) j m) := by rwa [h1, h2]
        change Not (wordLtBool y2 y1 = true) <-> wordLtBool y1 y2 = true
        rw [<- h1, <- h2, <- lexLt_iff_wordLtBool_of_ne _ (Ne.symm hne_f), <- lexLt_iff_wordLtBool_of_ne _ hne_f]
        exact hnot_iff.symm

/-- Corollary (relational form of Lemma 2): identical `(w (i/l), w (j/l), i%l, j%l)` forces equal `lexLt`. -/
theorem lemma2_rel_determined {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {i1 j1 i2 j2 : Nat}
    (hw1 : omegaOf phi hl i1 = omegaOf phi hl j1) (hw2 : omegaOf phi hl i2 = omegaOf phi hl j2)
    (hm1 : i1 % l = i2 % l) (hm2 : j1 % l = j2 % l)
    (hb1 : omegaOf phi hl (i1 / l) = omegaOf phi hl (i2 / l))
    (hb2 : omegaOf phi hl (j1 / l) = omegaOf phi hl (j2 / l))
    (hcond : Ne (i1 % l) (j1 % l) \/ Ne (omegaOf phi hl (i1 / l)) (omegaOf phi hl (j1 / l))) :
    lexLt (omegaOf phi hl) i1 j1 <-> lexLt (omegaOf phi hl) i2 j2 := by
  have hcond2 : Ne (i2 % l) (j2 % l) \/ Ne (omegaOf phi hl (i2 / l)) (omegaOf phi hl (j2 / l)) := by
    rwa [<- hm1, <- hm2, <- hb1, <- hb2]
  rw [lemma2_blockRel_iff hql hw1 hcond, lemma2_blockRel_iff hql hw2 hcond2, hm1, hm2, hb1, hb2]

/-- **Generalized Lemma 3 (covering both Lemma 3 and Proposition 7, including same-block `t' <= s'`):**
Given occurrences `m1, m2` of the same length-`n` factor with `m1 % l = m2 % l` and identical
ancestor blocks, every `0 <= t < s < n` either agrees in `lexLt` or aligns at equal offsets `r < l`
in strictly distinct ancestor blocks `t' < s'` with equal ancestor letters. -/
theorem same_partition_rel_or_aligned {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat}
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n)
    (hmod : m1 % l = m2 % l)
    (hanc : forall t, t < n -> omegaOf phi hl ((m1 + t) / l) = omegaOf phi hl ((m2 + t) / l))
    {t s : Nat} (hts : t < s) (hsn : s < n) :
    (lexLt (omegaOf phi hl) (m1 + t) (m1 + s) <-> lexLt (omegaOf phi hl) (m2 + t) (m2 + s)) \/
    Exists fun t' => Exists fun s' => Exists fun r =>
      t' < s' /\ s' < ancLen l m1 n /\ r < l /\
      m1 + t = (ancStart l m1 + t') * l + r /\ m1 + s = (ancStart l m1 + s') * l + r /\
      m2 + t = (ancStart l m2 + t') * l + r /\ m2 + s = (ancStart l m2 + s') * l + r /\
      omegaOf phi hl (ancStart l m1 + t') = omegaOf phi hl (ancStart l m1 + s') /\
      omegaOf phi hl (ancStart l m2 + t') = omegaOf phi hl (ancStart l m2 + s') /\
      omegaOf phi hl (ancStart l m1 + t') = omegaOf phi hl (ancStart l m2 + t') := by
  have hpt := (factor_eq_iff (omegaOf phi hl) m1 m2 n).mp heq
  have hwt := hpt t (by omega); have hws := hpt s hsn
  by_cases hlet : omegaOf phi hl (m1 + t) = omegaOf phi hl (m1 + s)
  . have hlet2 : omegaOf phi hl (m2 + t) = omegaOf phi hl (m2 + s) := hwt.symm.trans (hlet.trans hws)
    have hmt : (m1 + t) % l = (m2 + t) % l := by rw [Nat.add_mod, Nat.add_mod m2 t l, hmod]
    have hms : (m1 + s) % l = (m2 + s) % l := by rw [Nat.add_mod, Nat.add_mod m2 s l, hmod]
    by_cases hcond : Ne ((m1 + t) % l) ((m1 + s) % l) \/
        Ne (omegaOf phi hl ((m1 + t) / l)) (omegaOf phi hl ((m1 + s) / l))
    . exact Or.inl (lemma2_rel_determined hql hlet hlet2 hmt hms (hanc t (by omega)) (hanc s hsn) hcond)
    . right
      have hrm : (m1 + t) % l = (m1 + s) % l := Classical.byContradiction (fun h => hcond (Or.inl h))
      have hbl : omegaOf phi hl ((m1 + t) / l) = omegaOf phi hl ((m1 + s) / l) :=
        Classical.byContradiction (fun h => hcond (Or.inr h))
      let r := (m1 + t) % l
      let t' := (m1 + t) / l - ancStart l m1; let s' := (m1 + s) / l - ancStart l m1
      have hdiv_diff : forall x, (m1 + x) / l - m1 / l = (m2 + x) / l - m2 / l := fun x => by
        have hm1 := div_mul_add_mod m1 l; have hm2 := div_mul_add_mod m2 l
        have e1 : m1 + x = (m1 / l) * l + (m1 % l + x) := by omega
        have e2 : m2 + x = (m2 / l) * l + (m2 % l + x) := by omega
        rw [e1, e2, Nat.mul_comm (m1 / l) l, Nat.mul_comm (m2 / l) l,
          Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), hmod]; omega
      have hle_t : ancStart l m1 <= (m1 + t) / l := Nat.div_le_div_right (by omega)
      have hle_s : ancStart l m1 <= (m1 + s) / l := Nat.div_le_div_right (by omega)
      have hle_t2 : ancStart l m2 <= (m2 + t) / l := Nat.div_le_div_right (by omega)
      have hle_s2 : ancStart l m2 <= (m2 + s) / l := Nat.div_le_div_right (by omega)
      have ht1 : ancStart l m1 + t' = (m1 + t) / l := by omega
      have hs1 : ancStart l m1 + s' = (m1 + s) / l := by omega
      have ht2 : ancStart l m2 + t' = (m2 + t) / l := by have := hdiv_diff t; unfold ancStart at *; omega
      have hs2 : ancStart l m2 + s' = (m2 + s) / l := by have := hdiv_diff s; unfold ancStart at *; omega
      have hm1t : m1 + t = (ancStart l m1 + t') * l + r := by
        dsimp only [r]; rw [ht1]; exact (div_mul_add_mod (m1 + t) l).symm
      have hm1s : m1 + s = (ancStart l m1 + s') * l + r := by
        dsimp only [r]; rw [hs1, hrm]; exact (div_mul_add_mod (m1 + s) l).symm
      have hm2t : m2 + t = (ancStart l m2 + t') * l + r := by
        dsimp only [r]; rw [ht2, hmt]; exact (div_mul_add_mod (m2 + t) l).symm
      have hm2s : m2 + s = (ancStart l m2 + s') * l + r := by
        dsimp only [r]; rw [hs2, hrm, hms]; exact (div_mul_add_mod (m2 + s) l).symm
      have ht's' : t' < s' := Classical.byContradiction (fun hge => by
        have hle' : ancStart l m1 + s' <= ancStart l m1 + t' := by omega
        have := Nat.add_le_add_right (Nat.mul_le_mul_right l hle') r; omega)
      have hs'len : s' < ancLen l m1 n := by
        unfold ancLen; dsimp only [s', ancStart]
        have := Nat.div_le_div_right (c := l) (by omega : m1 + s <= m1 + n - 1); omega
      exact Exists.intro t' (Exists.intro s' (Exists.intro r
        (And.intro ht's' (And.intro hs'len (And.intro (Nat.mod_lt (m1 + t) (by omega))
          (And.intro hm1t (And.intro hm1s (And.intro hm2t (And.intro hm2s
            (And.intro (by rw [ht1, hs1]; exact hbl)
              (And.intro (by rw [ht2, hs2, <- hanc t (by omega), <- hanc s hsn]; exact hbl)
                (by rw [ht1, ht2]; exact hanc t (by omega)))))))))))))
  . left
    cases fin2_cases (omegaOf phi hl (m1 + t)) with
    | inl h0 =>
      have h1 : omegaOf phi hl (m1 + s) = b1 := by rw [h0] at hlet; exact eq_flipBit_of_ne hlet
      exact Iff.intro
        (fun _ => Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro (hwt.symm.trans h0) (hws.symm.trans h1))))
        (fun _ => Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro h0 h1)))
    | inr h1 =>
      have h0 : omegaOf phi hl (m1 + s) = b0 := by rw [h1] at hlet; exact eq_flipBit_of_ne hlet
      have hno1 := lexLt_asymm _ (Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro h0 h1)))
      have hno2 := lexLt_asymm _
        (Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro (hws.symm.trans h0) (hwt.symm.trans h1))))
      exact Iff.intro (fun h => absurd h hno1) (fun h => absurd h hno2)

/-- **Lemma 3 (Valyuzhenich 2014, p. 100-101, 0-indexed, strengthened to `n >= l^2`):**
Specializes `same_partition_rel_or_aligned` automatically for any `n >= l * l`. -/
theorem lemma3_same_rel_or_aligned {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat} (hn : l * l <= n)
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n)
    {t s : Nat} (hts : t < s) (hsn : s < n) :
    (lexLt (omegaOf phi hl) (m1 + t) (m1 + s) <-> lexLt (omegaOf phi hl) (m2 + t) (m2 + s)) \/
    Exists fun t' => Exists fun s' => Exists fun r =>
      t' < s' /\ s' < ancLen l m1 n /\ r < l /\
      m1 + t = (ancStart l m1 + t') * l + r /\ m1 + s = (ancStart l m1 + s') * l + r /\
      m2 + t = (ancStart l m2 + t') * l + r /\ m2 + s = (ancStart l m2 + s') * l + r /\
      omegaOf phi hl (ancStart l m1 + t') = omegaOf phi hl (ancStart l m1 + s') /\
      omegaOf phi hl (ancStart l m2 + t') = omegaOf phi hl (ancStart l m2 + s') /\
      omegaOf phi hl (ancStart l m1 + t') = omegaOf phi hl (ancStart l m2 + t') := by
  have hmod := prop3_strengthened_mod_eq hql hn heq
  have hln : l <= n := by have := Nat.mul_le_mul_left l hl; omega
  have hsame := same_ancestor_of_mod_eq hql.marked hql.prol hln hmod heq
  have hanc : forall x, x < n -> omegaOf phi hl ((m1 + x) / l) = omegaOf phi hl ((m2 + x) / l) := by
    intro x hx
    have hpt := (factor_eq_iff (omegaOf phi hl) (ancStart l m1) (ancStart l m2) (ancLen l m1 n)).mp
      (by have h2 := hsame.2.2; rw [<- hsame.1] at h2; exact h2)
    have hx' : (m1 + x) / l - ancStart l m1 < ancLen l m1 n := by
      unfold ancLen ancStart; have := Nat.div_le_div_right (c := l) (by omega : m1 + x <= m1 + n - 1); omega
    have hres := hpt ((m1 + x) / l - ancStart l m1) hx'
    have h1 : ancStart l m1 + ((m1 + x) / l - ancStart l m1) = (m1 + x) / l := by
      unfold ancStart; have := Nat.div_le_div_right (c := l) (by omega : m1 <= m1 + x); omega
    have h2 : ancStart l m2 + ((m1 + x) / l - ancStart l m1) = (m2 + x) / l := by
      unfold ancStart; have hm1 := div_mul_add_mod m1 l; have hm2 := div_mul_add_mod m2 l
      have e1 : m1 + x = (m1 / l) * l + (m1 % l + x) := by omega
      have e2 : m2 + x = (m2 / l) * l + (m2 % l + x) := by omega
      have d1 : (m1 + x) / l = m1 / l + (m1 % l + x) / l := by
        rw [e1, Nat.mul_comm (m1 / l) l, Nat.mul_add_div (by omega)]
      have d2 : (m2 + x) / l = m2 / l + (m2 % l + x) / l := by
        rw [e2, Nat.mul_comm (m2 / l) l, Nat.mul_add_div (by omega)]
      rw [d1, d2, hmod, Nat.add_sub_cancel_left]
    rwa [h1, h2] at hres
  exact same_partition_rel_or_aligned hql heq hmod hanc hts hsn

/-- **Lemma 4 (Valyuzhenich 2014, p. 101-102, 0-indexed):** If `w i = w j`, then for every
offset `r < l`, `lexLt w (i * l + r) (j * l + r) <-> lexLt w i j`. -/
theorem lemma4_lift_lexLt {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {i j r : Nat} (hw : omegaOf phi hl i = omegaOf phi hl j) (hr : r < l) :
    lexLt (omegaOf phi hl) (i * l + r) (j * l + r) <-> lexLt (omegaOf phi hl) i j := by
  have hfwd : forall a b : Nat, omegaOf phi hl a = omegaOf phi hl b -> lexLt (omegaOf phi hl) a b ->
      lexLt (omegaOf phi hl) (a * l + r) (b * l + r) := by
    intro a b hab hlt
    cases hlt with
    | intro k hk =>
      have hkpos : 1 <= k := by
        cases k with
        | zero => exact absurd (hk.2.1.symm.trans (hab.trans hk.2.2)) b0_ne_b1
        | succ _ => omega
      have hkm : r < k * l := by have := Nat.mul_le_mul_right l hkpos; omega
      refine Exists.intro (k * l - r) (And.intro ?_ (And.intro ?_ ?_))
      . intro t ht
        have hq : (r + t) / l < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        have hd := div_mul_add_mod (r + t) l
        have h1 : a * l + r + t = (a + (r + t) / l) * l + (r + t) % l := by rw [Nat.add_mul]; omega
        have h2 : b * l + r + t = (b + (r + t) / l) * l + (r + t) % l := by rw [Nat.add_mul]; omega
        rw [h1, h2, omegaOf_step hl hql.prol _ _ (Nat.mod_lt _ (by omega)),
          omegaOf_step hl hql.prol _ _ (Nat.mod_lt _ (by omega)), hk.1 _ hq]
      . have h1 : a * l + r + (k * l - r) = (a + k) * l + 0 := by rw [Nat.add_mul]; omega
        rw [h1, omegaOf_step hl hql.prol _ 0 (by omega), ql_starts_with hql, hk.2.1]
      . have h2 : b * l + r + (k * l - r) = (b + k) * l + 0 := by rw [Nat.add_mul]; omega
        rw [h2, omegaOf_step hl hql.prol _ 0 (by omega), ql_starts_with hql, hk.2.2]
  constructor
  . intro hlt
    by_cases heq : i = j
    . subst heq; exact absurd hlt (lexLt_irrefl _ _)
    . cases lexLt_trichotomy hql heq with
      | inl h1 => exact h1
      | inr h2 => exact absurd (hfwd j i hw.symm h2) (lexLt_asymm _ hlt)
  . exact hfwd i j hw

/-- Special-word right alignment: if `factor w m1 n = factor w m2 n` (`n >= l^2`) with
`w (m1 + n) != w (m2 + n)`, then `(m1 + n) % l = 0`, `(m2 + n) % l = 0`, and `ancRight = 0`. -/
theorem special_right_aligned {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat} (hn : l * l <= n)
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n)
    (hdiff : Ne (omegaOf phi hl (m1 + n)) (omegaOf phi hl (m2 + n))) :
    (m1 + n) % l = 0 /\ (m2 + n) % l = 0 /\ ancRight l m1 n = 0 /\ ancRight l m2 n = 0 := by
  have hmod := prop3_strengthened_mod_eq hql hn heq
  have hln : l <= n := by have := Nat.mul_le_mul_left l hl; omega
  have hsame := same_ancestor_of_mod_eq hql.marked hql.prol hln hmod heq
  have hmod_n : (m1 + n) % l = (m2 + n) % l := by rw [Nat.add_mod, Nat.add_mod m2 n l, hmod]
  have hz : (m1 + n) % l = 0 := by
    apply Classical.byContradiction; intro hnz
    let r := (m1 + n) % l
    have hr : 0 < r /\ r < l := And.intro (by omega) (Nat.mod_lt (m1 + n) (by omega))
    have hq_eq : forall x, x % l = r -> x / l = (x - 1) / l := fun x hx => by
      have hd := div_mul_add_mod x l
      have h2 : x - 1 = (x / l) * l + (r - 1) := by omega
      have hrl : r - 1 < l := by omega
      have hrhs : (x - 1) / l = x / l + (r - 1) / l := by
        rw [h2, Nat.mul_comm (x / l) l, Nat.mul_add_div (by omega : 0 < l)]
      rw [hrhs, Nat.div_eq_of_lt hrl, Nat.add_zero]
    have hlast_anc : omegaOf phi hl ((m1 + n - 1) / l) = omegaOf phi hl ((m2 + n - 1) / l) := by
      have hpt := (factor_eq_iff (omegaOf phi hl) (ancStart l m1) (ancStart l m2) (ancLen l m1 n)).mp
        (by have h2 := hsame.2.2; rw [<- hsame.1] at h2; exact h2)
      have hres := hpt (ancLen l m1 n - 1) (by unfold ancLen; omega)
      have h1 : ancStart l m1 + (ancLen l m1 n - 1) = (m1 + n - 1) / l := by
        unfold ancStart ancLen; have := Nat.div_le_div_right (c := l) (by omega : m1 <= m1 + n - 1); omega
      have h2 : ancStart l m2 + (ancLen l m1 n - 1) = (m2 + n - 1) / l := by
        rw [hsame.1]; unfold ancStart ancLen; have := Nat.div_le_div_right (c := l) (by omega : m2 <= m2 + n - 1); omega
      rwa [h1, h2] at hres
    apply hdiff
    rw [omegaOf_div_mod hl hql.prol (m1 + n), omegaOf_div_mod hl hql.prol (m2 + n)]
    rw [hq_eq (m1 + n) rfl, hq_eq (m2 + n) hmod_n.symm, hlast_anc]
    congr 1; exact Fin.ext hmod_n
  have hz2 : (m2 + n) % l = 0 := hmod_n.symm.trans hz
  have hr1 : ancRight l m1 n = 0 := by
    unfold ancRight
    have hd := div_mul_add_mod (m1 + n) l; rw [hz, Nat.add_zero] at hd
    have hpos : 1 <= (m1 + n) / l := by cases hq : (m1 + n) / l with | zero => rw [hq] at hd; omega | succ _ => omega
    have h2 : m1 + n - 1 = ((m1 + n) / l - 1) * l + (l - 1) := by
      rw [Nat.sub_mul, Nat.one_mul]; have : l <= ((m1 + n) / l) * l := Nat.le_mul_of_pos_left l hpos; omega
    rw [h2, Nat.mul_comm _ l, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
  exact And.intro hz (And.intro hz2 (And.intro hr1 (by rw [<- hsame.2.1]; exact hr1)))

/-- **Lemma 5 (Valyuzhenich 2014, p. 102, 0-indexed, strengthened to `n >= l^2`):**
Relates `lexLt` against the final letter of `(v0, m1)` and `(v1, m2)` to their ancestors. -/
theorem lemma5_special_last_rel {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hql : IsClassQl phi hl) {m1 m2 n : Nat} (hn : l * l <= n)
    (heq : factor (omegaOf phi hl) m1 n = factor (omegaOf phi hl) m2 n)
    (h0 : omegaOf phi hl (m1 + n) = b0) (h1 : omegaOf phi hl (m2 + n) = b1) :
    let w := omegaOf phi hl; let m1' := ancStart l m1; let m2' := ancStart l m2; let k := ancLen l m1 n
    m1 + n = (m1' + k) * l /\ m2 + n = (m2' + k) * l /\ w (m1' + k) = b0 /\ w (m2' + k) = b1 /\
    (forall t, t < n -> Ne ((m1 + t) % l) 0 -> (lexLt w (m1 + t) (m1 + n) <-> lexLt w (m2 + t) (m2 + n))) /\
    (forall t, t < n -> (m1 + t) % l = 0 ->
      let t' := (m1 + t) / l - m1'
      t' < k /\ m1 + t = (m1' + t') * l /\ m2 + t = (m2' + t') * l /\
      (lexLt w (m1 + t) (m1 + n) <-> lexLt w (m1' + t') (m1' + k)) /\
      (lexLt w (m2 + t) (m2 + n) <-> lexLt w (m2' + t') (m2' + k))) := by
  let w := omegaOf phi hl; let m1' := ancStart l m1; let m2' := ancStart l m2; let k := ancLen l m1 n
  have hmod := prop3_strengthened_mod_eq hql hn heq
  have hln : l <= n := by have := Nat.mul_le_mul_left l hl; omega
  have hsame := same_ancestor_of_mod_eq hql.marked hql.prol hln hmod heq
  have hral := special_right_aligned hql hn heq (by rw [h0, h1]; exact b0_ne_b1)
  have hm1n : m1 + n = (m1' + k) * l := by
    have ea := ancLen_mul_eq hl m1 n (by omega); rw [hral.2.2.1, Nat.add_zero] at ea
    have hd := div_mul_add_mod m1 l; rw [Nat.add_mul]; unfold m1' k ancStart ancOffset at *; omega
  have hm2n : m2 + n = (m2' + k) * l := by
    have ea := ancLen_mul_eq hl m2 n (by omega); rw [hral.2.2.2, Nat.add_zero, <- hsame.1] at ea
    have hd := div_mul_add_mod m2 l; rw [Nat.add_mul]; unfold m2' k ancStart ancOffset at *; omega
  have hwk1 : w (m1' + k) = b0 := by
    have hs := omegaOf_step hl hql.prol (m1' + k) 0 (by omega)
    rw [Nat.add_zero, <- hm1n, ql_starts_with hql] at hs; exact hs.symm.trans h0
  have hwk2 : w (m2' + k) = b1 := by
    have hs := omegaOf_step hl hql.prol (m2' + k) 0 (by omega)
    rw [Nat.add_zero, <- hm2n, ql_starts_with hql] at hs; exact hs.symm.trans h1
  have hpt := (factor_eq_iff w m1 m2 n).mp heq
  refine And.intro hm1n (And.intro hm2n (And.intro hwk1 (And.intro hwk2 (And.intro ?_ ?_))))
  . intro t ht hnz
    have hnz2 : Ne ((m2 + t) % l) 0 := by rw [Nat.add_mod, <- hmod, <- Nat.add_mod]; exact hnz
    cases fin2_cases (w (m1 + t)) with
    | inl hw0 =>
      have hl1 := lemma1_block_start_extremal hql h0 hw0 hral.1 hnz
      simp only [dirLex, ite_true] at hl1
      exact Iff.intro
        (fun _ => Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro ((hpt t ht).symm.trans hw0) h1)))
        (fun _ => hl1)
    | inr hw1 =>
      have hno1 := lexLt_asymm w (Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro h0 hw1)))
      have hl2 := lemma1_block_start_extremal hql h1 ((hpt t ht).symm.trans hw1) hral.2.1 hnz2
      simp only [dirLex, b0_ne_b1.symm, ite_false] at hl2
      exact Iff.intro (fun h => absurd h hno1) (fun h => absurd h (lexLt_asymm w hl2))
  . intro t ht hz
    let t' := (m1 + t) / l - m1'
    have hz2 : (m2 + t) % l = 0 := by rw [Nat.add_mod, <- hmod, <- Nat.add_mod]; exact hz
    have hle1 : m1' <= (m1 + t) / l := Nat.div_le_div_right (by omega)
    have hq1 : m1' + t' = (m1 + t) / l := by dsimp only [t']; omega
    have ht1 : m1 + t = (m1' + t') * l := by
      rw [hq1]; have := div_mul_add_mod (m1 + t) l; omega
    have ht2 : m2 + t = (m2' + t') * l := by
      have hm1 := div_mul_add_mod m1 l; have hm2 := div_mul_add_mod m2 l
      have e1 : m1 + t = m1' * l + (m1 % l + t) := by unfold m1' ancStart; omega
      have e2 : m2 + t = m2' * l + (m2 % l + t) := by unfold m2' ancStart; omega
      have d1 : (m1 + t) / l = m1' + (m1 % l + t) / l := by rw [e1, Nat.mul_comm m1' l, Nat.mul_add_div (by omega)]
      have d2 : (m2 + t) / l = m2' + (m2 % l + t) / l := by rw [e2, Nat.mul_comm m2' l, Nat.mul_add_div (by omega)]
      have hq2 : m2' + t' = (m2 + t) / l := by dsimp only [t']; rw [d1, d2, hmod, Nat.add_sub_cancel_left]
      rw [hq2]; have := div_mul_add_mod (m2 + t) l; omega
    have ht'k : t' < k := Classical.byContradiction (fun hge => by
      have := Nat.mul_le_mul_right l (by omega : m1' + k <= m1' + t'); omega)
    have hwt1 : w (m1' + t') = w (m1 + t) := by
      have hs := omegaOf_step hl hql.prol (m1' + t') 0 (by omega)
      rw [Nat.add_zero, <- ht1, ql_starts_with hql] at hs; exact hs.symm
    have hwt2 : w (m2' + t') = w (m2 + t) := by
      have hs := omegaOf_step hl hql.prol (m2' + t') 0 (by omega)
      rw [Nat.add_zero, <- ht2, ql_starts_with hql] at hs; exact hs.symm
    refine And.intro ht'k (And.intro ht1 (And.intro ht2 (And.intro ?_ ?_)))
    . cases fin2_cases (w (m1' + t')) with
      | inl ha0 =>
        have h4 := lemma4_lift_lexLt hql (i := m1' + t') (j := m1' + k) (r := 0) (ha0.trans hwk1.symm) (by omega)
        rw [Nat.add_zero, Nat.add_zero, <- ht1, <- hm1n] at h4; exact h4
      | inr ha1 =>
        have hno1 := lexLt_asymm w
          (Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro h0 (hwt1.symm.trans ha1))))
        have hno2 := lexLt_asymm w (Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro hwk1 ha1)))
        exact Iff.intro (fun h => absurd h hno1) (fun h => absurd h hno2)
    . cases fin2_cases (w (m2' + t')) with
      | inl ha0 =>
        exact Iff.intro
          (fun _ => Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro ha0 hwk2)))
          (fun _ => Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro (hwt2.symm.trans ha0) h1)))
      | inr ha1 =>
        have h4 := lemma4_lift_lexLt hql (i := m2' + t') (j := m2' + k) (r := 0) (ha1.trans hwk2.symm) (by omega)
        rw [Nat.add_zero, Nat.add_zero, <- ht2, <- hm2n] at h4; exact h4

/-- **Section 10 Optimality Theorem (Valyuzhenich 2014, p. 127):** For any marked, prolongable
`l`-uniform binary morphism `phi` whose fixed point `omega` is aperiodic, if Lemma 1 holds for
`omega`, then `phi in Q_l`. -/
theorem sec10_ql_necessary_for_lemma1 {l : Nat} {phi : UniformMorphism 2 l} {hl : 2 <= l}
    (hmark : IsMarked phi hl) (hprol : IsProlongableOn phi (by omega) b0)
    (haper : IsAperiodic (omegaOf phi hl))
    (hlem1 : forall (a : Fin 2) (i j : Nat),
      omegaOf phi hl i = a -> omegaOf phi hl j = a ->
      i % l = 0 -> Ne (j % l) 0 -> dirLex (omegaOf phi hl) a i j) :
    IsClassQl phi hl := by
  have hstarts := marked_starts_with hmark hprol
  have hex_letter : forall c : Fin 2, Exists fun p => omegaOf phi hl p = c := fun c => by
    cases fin2_cases c with
    | inl hc => rw [hc]; exact Exists.intro 0 rfl
    | inr hc =>
      rw [hc]
      exact Classical.byContradiction (fun hno =>
        haper (Exists.intro 1 (Exists.intro 0 (And.intro (by decide) (fun i _ => by
          have h0 : omegaOf phi hl i = b0 := Classical.byContradiction (fun h =>
            hno (Exists.intro i (eq_flipBit_of_ne (Ne.symm h))))
          have h1 : omegaOf phi hl (i + 1) = b0 := Classical.byContradiction (fun h =>
            hno (Exists.intro (i + 1) (eq_flipBit_of_ne (Ne.symm h))))
          exact h1.trans h0.symm)))))
  have hprop : forall (a : Fin 2) (u x : List (Fin 2)), a :: u ++ [a] ++ x = block phi a ->
      Not (InEitherBlock phi (a :: u ++ [flipBit a])) /\ Not (IsSuffixOfEitherBlock phi (a :: u)) := by
    intro a u x hdec
    have hulen : u.length + 2 <= l := by
      have := congrArg List.length hdec; rw [block_length] at this; simp at this; omega
    have hpre_eq : forall t (ht : t < u.length + 2),
        phi.img a (Fin.mk t (by omega)) = (a :: u ++ [a])[t]'(by simp; omega) := fun t ht => by
      have h1 := list_getElem_of_eq hdec t (by simp; omega) (by rw [block_length]; omega)
      rw [block_getElem, List.getElem_append_left (by simp; omega)] at h1; exact h1.symm
    cases hex_letter a with
    | intro qa hqa =>
      refine And.intro ?_ ?_
      . intro hin
        have hno : forall c : Fin 2, Not (IsSubwordOf (a :: u ++ [flipBit a]) (block phi c)) := by
          intro c hsub; rw [isSubwordOf_iff_idx] at hsub
          cases hsub with
          | intro z hz =>
            have hzlen : z + (u.length + 2) <= l := by have := hz.1; rw [block_length] at this; simp at this; omega
            have hz_get : forall t (ht : t < u.length + 2),
                phi.img c (Fin.mk (z + t) (by omega)) = (a :: u ++ [flipBit a])[t]'(by simp; omega) := fun t ht => by
              have := hz.2 t (by simp; omega) (by rw [block_length]; omega); rwa [block_getElem] at this
            have hz_pos : 1 <= z := by
              by_cases hz0 : z = 0
              . subst hz0
                have h0 := hz_get 0 (by omega); simp only [Nat.zero_add] at h0
                rw [hstarts c] at h0; subst h0
                have h1 := hpre_eq (u.length + 1) (by omega); have h2 := hz_get (u.length + 1) (by omega)
                simp only [Nat.zero_add, List.cons_append, List.getElem_cons_succ,
                  List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton] at h1 h2
                exact absurd (h1.symm.trans h2) (Ne.symm (flipBit_ne c))
              . omega
            cases hex_letter c with
            | intro pc hpc =>
              let i := qa * l; let j := pc * l + z
              have hwi : omegaOf phi hl i = a := by
                have := omegaOf_step hl hprol qa 0 (by omega); rwa [Nat.add_zero, hqa, hstarts] at this
              have hwj : omegaOf phi hl j = a := by
                have := omegaOf_step hl hprol pc z (by omega); rw [hpc] at this
                have h0 := hz_get 0 (by omega); simp at h0; exact this.trans h0
              have hj_mod : Ne (j % l) 0 := by
                dsimp only [j]; rw [Nat.mul_comm pc l, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
              have hagree : forall t, t < u.length + 1 ->
                  omegaOf phi hl (i + t) = omegaOf phi hl (j + t) := fun t ht => by
                have h1 := omegaOf_step hl hprol qa t (by omega); have h2 := omegaOf_step hl hprol pc (z + t) (by omega)
                have hidx2 : j + t = pc * l + (z + t) := by omega
                have hidx1 : i + t = qa * l + t := rfl
                rw [hidx1, hidx2, h1, h2, hqa, hpc, hpre_eq t (by omega), hz_get t (by omega)]
                cases t with
                | zero => rfl
                | succ t' =>
                  simp only [List.cons_append, List.getElem_cons_succ]
                  rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
              have hd1 : omegaOf phi hl (i + (u.length + 1)) = a := by
                dsimp only [i]
                rw [omegaOf_step hl hprol qa (u.length + 1) (by omega), hqa, hpre_eq (u.length + 1) (by omega)]
                simp [List.getElem_append_right]
              have hd2 : omegaOf phi hl (j + (u.length + 1)) = flipBit a := by
                have hidx2 : j + (u.length + 1) = pc * l + (z + (u.length + 1)) := by omega
                rw [hidx2, omegaOf_step hl hprol pc (z + (u.length + 1)) (by omega), hpc,
                  hz_get (u.length + 1) (by omega)]
                simp [List.getElem_append_right]
              have hl1 := hlem1 a i j hwi hwj (Nat.mul_mod_left qa l) hj_mod
              cases fin2_cases a with
              | inl ha =>
                subst ha; simp only [dirLex, ite_true] at hl1
                exact absurd (Exists.intro (u.length + 1) (And.intro hagree (And.intro hd1 hd2)))
                  (lexLt_asymm _ hl1)
              | inr ha =>
                subst ha; simp only [dirLex, b0_ne_b1.symm, ite_false] at hl1
                exact absurd (Exists.intro (u.length + 1)
                  (And.intro (fun t ht => (hagree t ht).symm) (And.intro hd2 hd1)))
                  (lexLt_asymm _ hl1)
        cases hin with | inl h0 => exact hno b0 h0 | inr h1 => exact hno b1 h1
      . intro hsuf
        have hno : forall c : Fin 2, Not (IsSuffixOf (a :: u) (block phi c)) := by
          intro c hsc; rw [isSuffixOf_iff_idx] at hsc
          let z := l - (u.length + 1)
          have hlen_sub : (block phi c).length - (a :: u).length = z := by rw [block_length]; simp [z]
          have hz_get : forall t (ht : t < u.length + 1),
              phi.img c (Fin.mk (z + t) (by omega)) = (a :: u)[t]'(by simp; omega) := fun t ht => by
            have hsc2 := hsc.2 t (by simp; omega) (by rw [block_length]; simp; omega)
            rw [block_getElem] at hsc2
            rw [<- hsc2]; congr 1; apply Fin.ext; dsimp only; omega
          cases hex_letter c with
          | intro pc hpc =>
            let i := qa * l; let j := pc * l + z
            have hwi : omegaOf phi hl i = a := by
              have := omegaOf_step hl hprol qa 0 (by omega); rwa [Nat.add_zero, hqa, hstarts] at this
            have hwj : omegaOf phi hl j = a := by
              have := omegaOf_step hl hprol pc z (by omega); rw [hpc] at this
              have h0 := hz_get 0 (by omega); simp at h0; exact this.trans h0
            have hj_mod : Ne (j % l) 0 := by
              dsimp only [j]; rw [Nat.mul_comm pc l, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
            have hfeq : factor (omegaOf phi hl) i (u.length + 1) = factor (omegaOf phi hl) j (u.length + 1) := by
              rw [factor_eq_iff]; intro t ht
              have h1 := omegaOf_step hl hprol qa t (by omega); have h2 := omegaOf_step hl hprol pc (z + t) (by omega)
              have hidx2 : j + t = pc * l + (z + t) := by omega
              have hidx1 : i + t = qa * l + t := rfl
              rw [hidx1, hidx2, h1, h2, hqa, hpc, hpre_eq t (by omega), hz_get t ht]
              cases t with
              | zero => rfl
              | succ t' =>
                simp only [List.cons_append, List.getElem_cons_succ]
                rw [List.getElem_append_left (by omega)]
            have hdi : omegaOf phi hl (i + (u.length + 1)) = a := by
              dsimp only [i]
              rw [omegaOf_step hl hprol qa (u.length + 1) (by omega), hqa, hpre_eq (u.length + 1) (by omega)]
              simp [List.getElem_append_right]
            have hj_next : j + (u.length + 1) = (pc + 1) * l := by rw [Nat.succ_mul]; omega
            have hl1 := hlem1 a i j hwi hwj (Nat.mul_mod_left qa l) hj_mod
            by_cases hd : omegaOf phi hl (j + (u.length + 1)) = a
            . have hj'_mod : (j + (u.length + 1)) % l = 0 := by rw [hj_next]; exact Nat.mul_mod_left _ _
              have hi'_mod : Ne ((i + (u.length + 1)) % l) 0 := by
                change Ne ((qa * l + (u.length + 1)) % l) 0
                rw [Nat.mul_comm qa l, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
              have hl2 := hlem1 a (j + (u.length + 1)) (i + (u.length + 1)) hd hdi hj'_mod hi'_mod
              cases fin2_cases a with
              | inl ha =>
                subst ha; simp only [dirLex, ite_true] at hl1 hl2
                exact absurd ((lexLt_shift_k _ hfeq.symm).mp hl1) (lexLt_asymm _ hl2)
              | inr ha =>
                subst ha; simp only [dirLex, b0_ne_b1.symm, ite_false] at hl1 hl2
                exact absurd ((lexLt_shift_k _ hfeq).mp hl1) (lexLt_asymm _ hl2)
            . have hdf : omegaOf phi hl (j + (u.length + 1)) = flipBit a := eq_flipBit_of_ne (Ne.symm hd)
              cases fin2_cases a with
              | inl ha =>
                subst ha; simp only [dirLex, ite_true] at hl1
                exact absurd ((lexLt_shift_k _ hfeq).mpr
                  (Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro hdi hdf))))
                  (lexLt_asymm _ hl1)
              | inr ha =>
                subst ha; simp only [dirLex, b0_ne_b1.symm, ite_false] at hl1
                exact absurd ((lexLt_shift_k _ hfeq.symm).mpr
                  (Exists.intro 0 (And.intro (fun _ h => by omega) (And.intro hdf hdi))))
                  (lexLt_asymm _ hl1)
        cases hsuf with | inl h0 => exact hno b0 h0 | inr h1 => exact hno b1 h1
  exact { marked := hmark, prol := hprol, prop1 := hprop b0, prop2 := hprop b1 }

end PNP.Valyuzhenich14ClassQlAndLexCore
