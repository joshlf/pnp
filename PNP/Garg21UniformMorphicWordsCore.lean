/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Antipowers in Uniform Morphic Words and Injective Classification (Garg 2021, Sections 1--2)

This module provides the self-contained, zero-Mathlib foundational core for Sections 1 and 2 of:
- Swapnil Garg, *"Antipowers in Uniform Morphic Words and the Fibonacci Word"*,
  *Discrete Mathematics & Theoretical Computer Science* (DMTCS), Vol. 23:3 (2021), Paper 14,
  `doi:10.46298/dmtcs.7134`.

## Main Components

1. **Infinite Words, Factors, `k`-Antipowers, Periodicity, and Uniform Recurrence (Section 1):**
   - `factor`, `IsFactorOf`, `IsSubwordOf`, `IsKAntipowerAt`, `IsKAntipowerWord`, and the
     concrete Section 1 example `011000` (`example_011000_three_antipower`).
   - `HasPeriodFrom`, `IsPeriodicWith`, `IsPeriodic`, `IsEventuallyPeriodic`, `IsAperiodic`,
     `IsRecurrent`, and `IsUniformlyRecurrent`.
2. **Inline Zero-Black-Box Morse-Hedlund Complexity Lower Bound (Lemma 7):**
   - Finite deduplication (`dedup`), pigeonhole (`pigeonhole_nodup`), and the full proof of
     **Lemma 7** (`lemma7_morse_hedlund_cover`, `lemma7_morse_hedlund_exists`): every infinite
     aperiodic word has at least `k + 1` distinct factors of length `k`, hence alphabet size
     `m >= 2` (`alphabet_size_ge_two_of_aperiodic`).
3. **`r`-Uniform Morphisms and Prolongable Pure Morphic Words (Section 1):**
   - `UniformMorphism`, `IsProlongableOn`, `IsInjectiveMorphism`, `applyWord`, `iterApply`,
     `iterLetter`, and `morphicWord` with exact block-alignment identities
     `morphicWord_iter_block` and `morphicWord_iter_factor`.
4. **Repaired Lemma 8 and Theorem 5 (Linear Antipower Bound):**
   - Pure-integer Bezout congruence (`bezout`, `exists_mul_mod_eq_gcd`), direct alignment
     factor pulling (`lemma8_aligned_pull`, valid for non-injective morphisms), complete
     inductive shift step including the `x + i = r^n` boundary (`lemma8_shift_in_image`),
     and the forward-window counting proof of **Lemma 8** (`lemma8_gcd_bound`:
     `r^n < Nat.gcd (gamma % r^n) (r^n) * m^2`, valid for all non-negative factor indices).
   - **Theorem 5** (`theorem5_uniform_morphic_linear_antipowers`): minimal exponent `n` with
     `k * m^2 <= r^n` yielding explicit linear constant `c = (y + 2) * r * m^2`.
5. **Inline Zero-Black-Box Lemma 9, Lemmas 10--12, Theorem 13, Converse, and Counterexamples:**
   - **Lemma 9** (`lemma9_uniformly_recurrent_iff`, Queffelec 2010 Prop. 5.2) proved inline
     via shortest-walk loop erasure and finite factor enumeration.
   - **Lemmas 10--12** (`lemma10_period_not_div_r`, `lemma11_eventually_periodic_recurrent_is_periodic`,
     `lemma12_minimal_repeating_unit_primitive`), unified **Theorem 13**
     (`theorem13_coprime`, `theorem13_periodic_distinct_letters`), its **converse**
     (`theorem13_converse`) with the `01230123...` witness, the **repaired injective
     classification** (`injective_uniform_morphic_classification`), and four formal
     counterexamples (`muCeA`, `muCeB`, `muNonInj`, `muClaimStar`).
-/

set_option autoImplicit false

namespace PNP.Garg21UniformMorphicWordsCore

/-! ## Section 1: Infinite Words, Factors, k-Antipowers, Periodicity, and Recurrence -/

/-- The contiguous factor (substring) of an infinite word `w` starting at `start` of length `len`. -/
def factor {alpha : Type} (w : Nat -> alpha) (start : Nat) : Nat -> List alpha
  | 0 => []
  | len + 1 => w start :: factor w (start + 1) len

/-- Length of `factor w start len` is `len`. -/
theorem factor_length {alpha : Type} (w : Nat -> alpha) (start len : Nat) :
    (factor w start len).length = len := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih => simp [factor, ih]

/-- Indexing into `factor w start len` reads `w (start + k)`. -/
theorem factor_getElem {alpha : Type} (w : Nat -> alpha) (start len k : Nat)
    (hk : k < (factor w start len).length) :
    (factor w start len)[k]'hk = w (start + k) := by
  induction len generalizing start k with
  | zero => simp [factor] at hk
  | succ len ih =>
    cases k with
    | zero => simp [factor]
    | succ k' =>
      have hk' : k' < (factor w (start + 1) len).length := by
        simp [factor] at hk
        omega
      simpa [factor, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (start + 1) k' hk'

/-- Two equal-length factors of `w` coincide iff all corresponding letters agree. -/
theorem factor_eq_iff {alpha : Type} (w : Nat -> alpha) (s1 s2 len : Nat) :
    factor w s1 len = factor w s2 len <-> forall t, t < len -> w (s1 + t) = w (s2 + t) := by
  constructor
  . intro h t ht
    have h1 : t < (factor w s1 len).length := by rw [factor_length]; exact ht
    have h2 : t < (factor w s2 len).length := by rw [factor_length]; exact ht
    have heq : (factor w s1 len)[t]'h1 = (factor w s2 len)[t]'h2 := by simp [h]
    rw [factor_getElem, factor_getElem] at heq
    exact heq
  . intro h
    apply List.ext_getElem
    . simp [factor_length]
    . intro t h1 h2
      rw [factor_getElem, factor_getElem]
      apply h
      rw [factor_length] at h1
      exact h1

/-- Concatenation law for adjacent factors of `w`. -/
theorem factor_append {alpha : Type} (w : Nat -> alpha) (start a b : Nat) :
    factor w start (a + b) = factor w start a ++ factor w (start + a) b := by
  induction a generalizing start with
  | zero => simp [factor]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1, factor, factor, List.cons_append]
    congr 1
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (start + 1)

/-- Dropping `off` and taking `subLen` from a factor yields the inner factor. -/
theorem factor_drop_take {alpha : Type} (w : Nat -> alpha) (start len off subLen : Nat)
    (h : off + subLen <= len) :
    ((factor w start len).drop off).take subLen = factor w (start + off) subLen := by
  apply List.ext_getElem
  . simp [factor_length]; omega
  . intro t h1 h2
    have ht : t < subLen := by rw [factor_length] at h2; exact h2
    rw [List.getElem_take, List.getElem_drop, factor_getElem, factor_getElem]
    congr 1
    omega

/-- Taking a prefix of length `d <= len` from `factor w start len` yields `factor w start d`. -/
theorem factor_take {alpha : Type} (w : Nat -> alpha) (start len d : Nat) (h : d <= len) :
    (factor w start len).take d = factor w start d := by
  have h1 := factor_drop_take w start len 0 d (by omega)
  simpa using h1

/-- A finite word `u` occurs as a factor (substring) of an infinite word `w`. -/
def IsFactorOf {alpha : Type} (u : List alpha) (w : Nat -> alpha) : Prop :=
  Exists fun i => factor w i u.length = u

/-- A finite word `u` occurs as a contiguous subword of a finite word `v`. -/
def IsSubwordOf {alpha : Type} (u v : List alpha) : Prop :=
  Exists fun p => p + u.length <= v.length /\ ((v.drop p).take u.length) = u

/-- Reflexivity of `IsSubwordOf`. -/
theorem isSubwordOf_refl {alpha : Type} (u : List alpha) : IsSubwordOf u u := by
  refine Exists.intro 0 (And.intro (by omega) ?_)
  simp

/-- Transitivity of `IsSubwordOf`. -/
theorem isSubwordOf_trans {alpha : Type} {u v z : List alpha}
    (huv : IsSubwordOf u v) (hvz : IsSubwordOf v z) : IsSubwordOf u z := by
  cases huv with
  | intro p1 hp1 =>
    cases hvz with
    | intro p2 hp2 =>
      refine Exists.intro (p2 + p1) (And.intro (by omega) ?_)
      apply List.ext_getElem
      . simp; omega
      . intro t h1 h2
        have hlt : t < u.length := h2
        have hp1t : p1 + t < v.length := by omega
        have htake1 : ((v.drop p1).take u.length)[t]'(by simp; omega) = u[t]'hlt := by
          simp [hp1.2]
        rw [List.getElem_take, List.getElem_drop] at htake1
        have htake2 : ((z.drop p2).take v.length)[p1 + t]'(by simp; omega) = v[p1 + t]'hp1t := by
          simp [hp2.2]
        rw [List.getElem_take, List.getElem_drop] at htake2
        rw [List.getElem_take, List.getElem_drop]
        rw [<- htake1, <- htake2]
        congr 1
        omega

/-- Subword occurrence inside a factor of `w` corresponds to a shifted factor of `w`. -/
theorem isSubwordOf_factor_iff {alpha : Type} (u : List alpha) (w : Nat -> alpha) (i b : Nat) :
    IsSubwordOf u (factor w i b) <->
      Exists fun p => p + u.length <= b /\ factor w (i + p) u.length = u := by
  constructor
  . intro h
    cases h with
    | intro p hp =>
      have hlen : p + u.length <= b := by simpa [factor_length] using hp.1
      refine Exists.intro p (And.intro hlen ?_)
      rw [<- factor_drop_take w i b p u.length hlen]
      exact hp.2
  . intro h
    cases h with
    | intro p hp =>
      refine Exists.intro p (And.intro (by rw [factor_length]; exact hp.1) ?_)
      rw [factor_drop_take w i b p u.length hp.1]
      exact hp.2

/-- A subword of a factor of `w` is itself a factor of `w`. -/
theorem isFactorOf_of_isSubwordOf {alpha : Type} {u v : List alpha} {w : Nat -> alpha}
    (huv : IsSubwordOf u v) (hv : IsFactorOf v w) : IsFactorOf u w := by
  cases hv with
  | intro i hi =>
    rw [<- hi] at huv
    cases (isSubwordOf_factor_iff u w i v.length).mp huv with
    | intro p hp => exact Exists.intro (i + p) hp.2

/-- Slice identity: dropping `p` and taking `len` from `pre ++ u ++ suf` recovers `u`. -/
theorem drop_take_append_middle {alpha : Type} (pre u suf : List alpha) :
    (((pre ++ u ++ suf).drop pre.length).take u.length) = u := by
  rw [List.append_assoc, List.drop_left, List.take_left]

/-- Every subword of the form `pre ++ u ++ suf` witnesses `IsSubwordOf u (pre ++ u ++ suf)`. -/
theorem isSubwordOf_of_append {alpha : Type} (pre u suf : List alpha) :
    IsSubwordOf u (pre ++ u ++ suf) := by
  refine Exists.intro pre.length (And.intro ?_ (drop_take_append_middle pre u suf))
  simp

/-- A `k`-antipower of block length `d >= 1` starts at index `start` in an infinite word `w`
when the `k` consecutive length-`d` blocks are pairwise distinct. -/
def IsKAntipowerAt {alpha : Type} (w : Nat -> alpha) (start k d : Nat) : Prop :=
  0 < d /\ forall a b, a < k -> b < k -> Ne a b ->
    Ne (factor w (start + a * d) d) (factor w (start + b * d) d)

/-- A finite word `v` is a `k`-antipower of block length `d >= 1`. -/
def IsKAntipowerWord {alpha : Type} (v : List alpha) (k d : Nat) : Prop :=
  0 < d /\ v.length = k * d /\ forall a b, a < k -> b < k -> Ne a b ->
    Ne ((v.drop (a * d)).take d) ((v.drop (b * d)).take d)

/-- Any prefix of `k` blocks of a `K`-antipower (`k <= K`) is a `k`-antipower of the same block length. -/
theorem isKAntipowerAt_mono {alpha : Type} {w : Nat -> alpha} {start k K d : Nat}
    (hk : k <= K) (h : IsKAntipowerAt w start K d) : IsKAntipowerAt w start k d :=
  And.intro h.1 (fun a b ha hb hab => h.2 a b (Nat.lt_of_lt_of_le ha hk) (Nat.lt_of_lt_of_le hb hk) hab)

/-- Every index of any word starts a `1`-antipower of any positive block length `d`. -/
theorem isKAntipowerAt_one {alpha : Type} (w : Nat -> alpha) (start d : Nat) (hd : 0 < d) :
    IsKAntipowerAt w start 1 d :=
  And.intro hd (fun a b ha hb hab => by omega)

/-- Section 1 concrete example: `011000` is a `3`-antipower of block length `2` (`01, 10, 00`). -/
theorem example_011000_three_antipower :
    IsKAntipowerWord [0, 1, 1, 0, 0, 0] 3 2 := by
  refine And.intro (by omega) (And.intro rfl ?_)
  intro a b ha hb hab
  match a, b with
  | 0, 0 => omega
  | 0, 1 => decide
  | 0, 2 => decide
  | 1, 0 => decide
  | 1, 1 => omega
  | 1, 2 => decide
  | 2, 0 => decide
  | 2, 1 => decide
  | 2, 2 => omega

/-- An infinite word `w` has period `p > 0` from index `start` onward. -/
def HasPeriodFrom {alpha : Type} (w : Nat -> alpha) (p start : Nat) : Prop :=
  0 < p /\ forall i, start <= i -> w (i + p) = w i

/-- An infinite word `w` is strictly periodic with period `p > 0`. -/
def IsPeriodicWith {alpha : Type} (w : Nat -> alpha) (p : Nat) : Prop :=
  HasPeriodFrom w p 0

/-- An infinite word `w` is periodic (strictly periodic from index `0`). -/
def IsPeriodic {alpha : Type} (w : Nat -> alpha) : Prop :=
  Exists fun p => IsPeriodicWith w p

/-- An infinite word `w` is eventually periodic (has a periodic suffix). -/
def IsEventuallyPeriodic {alpha : Type} (w : Nat -> alpha) : Prop :=
  Exists fun p => Exists fun start => HasPeriodFrom w p start

/-- An infinite word `w` is aperiodic if it has no periodic suffix. -/
def IsAperiodic {alpha : Type} (w : Nat -> alpha) : Prop :=
  Not (IsEventuallyPeriodic w)

/-- An infinite word `w` is recurrent if every factor appears at arbitrarily large indices. -/
def IsRecurrent {alpha : Type} (w : Nat -> alpha) : Prop :=
  forall u, IsFactorOf u w -> forall N, Exists fun i => N <= i /\ factor w i u.length = u

/-- An infinite word `w` is uniformly recurrent if for every length `a` there is a window size `b`
such that every length-`a` factor of `w` occurs in every length-`b` factor of `w`. -/
def IsUniformlyRecurrent {alpha : Type} (w : Nat -> alpha) : Prop :=
  forall a, Exists fun b =>
    forall u, u.length = a -> IsFactorOf u w -> forall i, IsSubwordOf u (factor w i b)

/-- Every uniformly recurrent word is recurrent. -/
theorem isRecurrent_of_isUniformlyRecurrent {alpha : Type} {w : Nat -> alpha}
    (hur : IsUniformlyRecurrent w) : IsRecurrent w := by
  intro u hu N
  cases hur u.length with
  | intro b hb =>
    have hsub := hb u rfl hu N
    cases (isSubwordOf_factor_iff u w N b).mp hsub with
    | intro p hp => exact Exists.intro (N + p) (And.intro (by omega) hp.2)

/-- Strict periodicity with period `p` implies `w (i + q * p) = w i` for every `q`. -/
theorem isPeriodicWith_add_mul {alpha : Type} {w : Nat -> alpha} {p : Nat}
    (hp : IsPeriodicWith w p) (i q : Nat) : w (i + q * p) = w i := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : i + (q + 1) * p = (i + q * p) + p := by rw [Nat.succ_mul, Nat.add_assoc]
    rw [h1, hp.2 _ (Nat.zero_le _), ih]

/-- Strict periodicity with period `p` implies `w n = w (n % p)`. -/
theorem isPeriodicWith_mod {alpha : Type} {w : Nat -> alpha} {p : Nat}
    (hp : IsPeriodicWith w p) (n : Nat) : w n = w (n % p) := by
  have hdiv : n % p + (n / p) * p = n := by
    have h := Nat.div_add_mod n p
    rw [Nat.mul_comm] at h
    omega
  have h := isPeriodicWith_add_mul hp (n % p) (n / p)
  rw [hdiv] at h
  exact h

/-- Well-ordering principle on `Nat`: every inhabited predicate admits a least witness. -/
theorem exists_min_nat (P : Nat -> Prop) (h : Exists P) :
    Exists fun n => P n /\ forall k, k < n -> Not (P k) := by
  cases h with
  | intro n hn =>
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hex : Exists fun k => k < n /\ P k
      . cases hex with
        | intro k hk => exact ih k hk.1 hk.2
      . exact Exists.intro n (And.intro hn (fun k hkn hpk => hex (Exists.intro k (And.intro hkn hpk))))

/-! ## Section 2: Finite Deduplication, Pigeonhole, and Inline Morse-Hedlund (Lemma 7) -/

/-- Duplicate-eliminating list filter preserving membership. -/
def dedup {beta : Type} [DecidableEq beta] : List beta -> List beta
  | [] => []
  | x :: xs => if Membership.mem xs x then dedup xs else x :: dedup xs

/-- Membership in `dedup xs` coincides with membership in `xs`. -/
theorem mem_dedup {beta : Type} [DecidableEq beta] (xs : List beta) (x : beta) :
    Membership.mem (dedup xs) x <-> Membership.mem xs x := by
  induction xs with
  | nil => simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    by_cases h : Membership.mem ys y
    . simp only [h, ite_true, ih, List.mem_cons]
      constructor
      . intro hx; exact Or.inr hx
      . intro hx
        cases hx with
        | inl hxy => subst hxy; exact h
        | inr hxs => exact hxs
    . simp only [h, ite_false, List.mem_cons, ih]

/-- `dedup xs` has no duplicate elements. -/
theorem dedup_nodup {beta : Type} [DecidableEq beta] (xs : List beta) : (dedup xs).Nodup := by
  induction xs with
  | nil => simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    by_cases h : Membership.mem ys y
    . simp only [h, ite_true]; exact ih
    . simp only [h, ite_false, List.nodup_cons]
      refine And.intro ?_ ih
      intro hmem
      exact h ((mem_dedup ys y).mp hmem)

/-- `dedup xs` is no longer than `xs`. -/
theorem dedup_length_le {beta : Type} [DecidableEq beta] (xs : List beta) :
    (dedup xs).length <= xs.length := by
  induction xs with
  | nil => simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    by_cases h : Membership.mem ys y
    . simp only [h, ite_true, List.length_cons]; omega
    . simp only [h, ite_false, List.length_cons]; omega

/-- Deleting one occurrence of an element `x` from a list reduces length by `1` when `x in L`. -/
private def eraseOne {beta : Type} [DecidableEq beta] (x : beta) : List beta -> List beta
  | [] => []
  | y :: ys => if x = y then ys else y :: eraseOne x ys

private theorem eraseOne_length {beta : Type} [DecidableEq beta] {x : beta} {L : List beta}
    (hx : Membership.mem L x) : (eraseOne x L).length + 1 = L.length := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    simp only [eraseOne]
    by_cases hxy : x = y
    . simp only [hxy, ite_true, List.length_cons]
    . simp only [hxy, ite_false, List.length_cons]
      cases List.mem_cons.mp hx with
      | inl heq => exact absurd heq hxy
      | inr hmem => have := ih hmem; omega

private theorem mem_eraseOne_of_ne {beta : Type} [DecidableEq beta] {x z : beta} {L : List beta}
    (hxz : Ne z x) (hz : Membership.mem L z) : Membership.mem (eraseOne x L) z := by
  induction L with
  | nil => cases hz
  | cons y ys ih =>
    simp only [eraseOne]
    by_cases hxy : x = y
    . simp only [hxy, ite_true]
      cases List.mem_cons.mp hz with
      | inl hzy => subst hxy; exact absurd hzy hxz
      | inr hmem => exact hmem
    . simp only [hxy, ite_false, List.mem_cons]
      cases List.mem_cons.mp hz with
      | inl hzy => exact Or.inl hzy
      | inr hmem => exact Or.inr (ih hmem)

/-- A duplicate-free list `A` contained in `B` has length at most `B.length`. -/
theorem nodup_length_le_of_subset {beta : Type} [DecidableEq beta] {A B : List beta}
    (hnd : A.Nodup) (hsub : forall x, Membership.mem A x -> Membership.mem B x) :
    A.length <= B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a as ih =>
    have hnd' := List.nodup_cons.mp hnd
    have haB : Membership.mem B a := hsub a (List.mem_cons.mpr (Or.inl rfl))
    have hsub' : forall x, Membership.mem as x -> Membership.mem (eraseOne a B) x := by
      intro x hx
      have hne : Ne x a := by
        intro heq; subst heq; exact hnd'.1 hx
      exact mem_eraseOne_of_ne hne (hsub x (List.mem_cons.mpr (Or.inr hx)))
    have hrec := ih hnd'.2 hsub'
    have her := eraseOne_length haB
    simp only [List.length_cons]
    omega

/-- Helper: `List.ofFn f` is duplicate-free whenever `f` is injective. -/
private theorem nodup_ofFn_of_inj {beta : Type} :
    forall {n : Nat} (f : Fin n -> beta),
      (forall i j : Fin n, f i = f j -> i = j) -> (List.ofFn f).Nodup
  | 0, _, _ => List.nodup_nil
  | n + 1, f, hinj => by
    rw [List.ofFn_succ, List.nodup_cons]
    refine And.intro ?_ (nodup_ofFn_of_inj (fun i : Fin n => f i.succ)
      (fun i j hij => Fin.succ_inj.mp (hinj i.succ j.succ hij)))
    intro hmem
    rw [List.mem_ofFn] at hmem
    cases hmem with
    | intro i hi =>
      have heq := hinj i.succ (Fin.mk 0 (Nat.zero_lt_succ n)) hi
      have hval := congrArg Fin.val heq
      simp at hval

/-- Pigeonhole principle: any map from `Fin (L.length + 1)` into a list `L` collides. -/
theorem pigeonhole_list {beta : Type} [DecidableEq beta] (L : List beta)
    (f : Fin (L.length + 1) -> beta) (hf : forall i, Membership.mem L (f i)) :
    Exists fun i : Fin (L.length + 1) => Exists fun j : Fin (L.length + 1) =>
      i.val < j.val /\ f i = f j := by
  apply Classical.byContradiction
  intro hno
  have hinj : forall i j : Fin (L.length + 1), f i = f j -> i = j := by
    intro i j hij
    by_cases hlt : i.val < j.val
    . exact absurd (Exists.intro i (Exists.intro j (And.intro hlt hij))) hno
    . by_cases hgt : j.val < i.val
      . exact absurd (Exists.intro j (Exists.intro i (And.intro hgt hij.symm))) hno
      . exact Fin.ext (by omega)
  let imgs : List beta := List.ofFn f
  have hnd : imgs.Nodup := nodup_ofFn_of_inj f hinj
  have hsub : forall x, Membership.mem imgs x -> Membership.mem L x := by
    intro x hx
    rw [List.mem_ofFn] at hx
    cases hx with
    | intro i hi => rw [<- hi]; exact hf i
  have hle := nodup_length_le_of_subset hnd hsub
  simp [imgs] at hle
  omega

/-- A surjective function from a list `A` onto a duplicate-free list `B` of the
same length is injective on `A`. -/
theorem inj_of_surj_nodup_eq_length {alpha beta : Type} [DecidableEq alpha] [DecidableEq beta]
    {A : List alpha} {B : List beta} {f : alpha -> beta}
    (hndB : B.Nodup) (hlen : A.length = B.length)
    (hsurj : forall b, Membership.mem B b -> Exists fun a => Membership.mem A a /\ f a = b) :
    forall a1 a2, Membership.mem A a1 -> Membership.mem A a2 -> f a1 = f a2 -> a1 = a2 := by
  intro a1 a2 ha1 ha2 hfeq
  apply Classical.byContradiction
  intro hne
  let A' := eraseOne a1 A
  have hlenA' : A'.length + 1 = A.length := eraseOne_length ha1
  have hsub : forall b, Membership.mem B b -> Membership.mem (A'.map f) b := by
    intro b hb
    cases hsurj b hb with
    | intro a ha =>
      by_cases haa1 : a = a1
      . subst haa1
        rw [<- ha.2, hfeq]
        exact List.mem_map.mpr (Exists.intro a2 (And.intro (mem_eraseOne_of_ne (Ne.symm hne) ha2) rfl))
      . exact List.mem_map.mpr (Exists.intro a (And.intro (mem_eraseOne_of_ne haa1 ha.1) ha.2))
  have hle := nodup_length_le_of_subset hndB hsub
  rw [List.length_map] at hle
  omega

/-- Discrete mean-value step: if `g 0 = 1`, `g k <= k`, and `g d <= g (d + 1)` for `d < k`,
then some `d < k` satisfies `g d = g (d + 1)`. -/
private theorem exists_plateau_of_bound (g : Nat -> Nat) (k : Nat)
    (h0 : g 0 = 1) (hk : g k <= k) (hmono : forall d, d < k -> g d <= g (d + 1)) :
    Exists fun d => d < k /\ g d = g (d + 1) := by
  apply Classical.byContradiction
  intro hno
  have hstep : forall d, d <= k -> d + 1 <= g d := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      have hlt : d < k := by omega
      have hprev := ih (by omega)
      have hle := hmono d hlt
      have hne : Ne (g d) (g (d + 1)) := fun heq => hno (Exists.intro d (And.intro hlt heq))
      omega
  have hk1 := hstep k (Nat.le_refl k)
  omega

/-- **Lemma 7 (Morse-Hedlund complexity lower bound, covering form):**
Every infinite aperiodic word `w` has at least `k + 1` distinct factors of length `k`,
so any finite list covering all length-`k` factors of `w` has length at least `k + 1`. -/
theorem lemma7_morse_hedlund_cover {alpha : Type} [DecidableEq alpha]
    (w : Nat -> alpha) (haper : IsAperiodic w) (k : Nat) (L : List (List alpha))
    (hcov : forall i, Membership.mem L (factor w i k)) :
    k + 1 <= L.length := by
  apply Classical.byContradiction
  intro hlt
  have hLle : L.length <= k := by omega
  let decFac : DecidablePred (fun u : List alpha => IsFactorOf u w) :=
    fun u => Classical.propDecidable (IsFactorOf u w)
  let L' : List (List alpha) :=
    L.filter (fun u => decide (u.length = k) && @decide (IsFactorOf u w) (decFac u))
  have hL'len : L'.length <= L.length := List.length_filter_le _ _
  have hL'mem : forall u, Membership.mem L' u -> u.length = k /\ IsFactorOf u w := by
    intro u hu
    have hf := List.mem_filter.mp hu
    have hboth := Bool.and_eq_true_iff.mp hf.2
    exact And.intro (of_decide_eq_true hboth.1) (@of_decide_eq_true _ (decFac u) hboth.2)
  have hL'cov : forall i, Membership.mem L' (factor w i k) := by
    intro i
    rw [List.mem_filter]
    refine And.intro (hcov i) ?_
    rw [Bool.and_eq_true_iff]
    refine And.intro (decide_eq_true (factor_length w i k)) ?_
    exact @decide_eq_true _ (decFac (factor w i k)) (Exists.intro i (by rw [factor_length]))
  let F : Nat -> List (List alpha) := fun d => dedup (L'.map (List.take d))
  have hF_nd : forall d, (F d).Nodup := fun d => dedup_nodup _
  have hF_mem : forall d, d <= k -> forall u,
      Membership.mem (F d) u <-> u.length = d /\ IsFactorOf u w := by
    intro d hd u
    rw [mem_dedup, List.mem_map]
    constructor
    . intro h
      cases h with
      | intro v hv =>
        have hvSpec := hL'mem v hv.1
        rw [<- hv.2]
        refine And.intro (by simp [hvSpec.1]; omega) ?_
        cases hvSpec.2 with
        | intro i hi =>
          refine Exists.intro i ?_
          have htake : (v.take d).length = d := by simp [hvSpec.1]; omega
          rw [htake, <- hi, hvSpec.1, factor_take w i k d hd]
    . intro hu
      cases hu.2 with
      | intro i hi =>
        refine Exists.intro (factor w i k) (And.intro (hL'cov i) ?_)
        rw [factor_take w i k d hd, <- hu.1, hi]
  have hF0 : (F 0).length = 1 := by
    have hsub : forall u, Membership.mem (F 0) u -> Membership.mem ([[]] : List (List alpha)) u := by
      intro u hu
      have hu0 := ((hF_mem 0 (Nat.zero_le k) u).mp hu).1
      have hnil : u = [] := List.eq_nil_of_length_eq_zero hu0
      subst hnil
      simp
    have hle1 := nodup_length_le_of_subset (hF_nd 0) hsub
    have hmem0 : Membership.mem (F 0) [] :=
      (hF_mem 0 (Nat.zero_le k) []).mpr (And.intro rfl (Exists.intro 0 rfl))
    have hpos : 0 < (F 0).length := List.length_pos_of_mem hmem0
    simp only [List.length_singleton] at hle1
    omega
  have hFk : (F k).length <= k := by
    have h1 := dedup_length_le (L'.map (List.take k))
    rw [List.length_map] at h1
    dsimp only [F]
    omega
  have hmono : forall d, d < k -> (F d).length <= (F (d + 1)).length := by
    intro d hd
    have hsurj : forall u, Membership.mem (F d) u ->
        Membership.mem ((F (d + 1)).map (List.take d)) u := by
      intro u hu
      have huSpec := (hF_mem d (by omega) u).mp hu
      cases huSpec.2 with
      | intro i hi =>
        rw [List.mem_map]
        refine Exists.intro (factor w i (d + 1)) (And.intro ?_ ?_)
        . exact (hF_mem (d + 1) (by omega) _).mpr
            (And.intro (factor_length w i (d + 1)) (Exists.intro i (by rw [factor_length])))
        . rw [factor_take w i (d + 1) d (by omega), <- huSpec.1, hi]
    have hle := nodup_length_le_of_subset (hF_nd d) hsurj
    rw [List.length_map] at hle
    exact hle
  cases exists_plateau_of_bound (fun d => (F d).length) k hF0 hFk hmono with
  | intro d hd =>
    have hsurj : forall u, Membership.mem (F d) u ->
        Exists fun v => Membership.mem (F (d + 1)) v /\ v.take d = u := by
      intro u hu
      have huSpec := (hF_mem d (by omega) u).mp hu
      cases huSpec.2 with
      | intro i hi =>
        refine Exists.intro (factor w i (d + 1)) (And.intro ?_ ?_)
        . exact (hF_mem (d + 1) (by omega) _).mpr
            (And.intro (factor_length w i (d + 1)) (Exists.intro i (by rw [factor_length])))
        . rw [factor_take w i (d + 1) d (by omega), <- huSpec.1, hi]
    have hinj := inj_of_surj_nodup_eq_length (hF_nd d) hd.2.symm hsurj
    have hdet : forall i j, factor w i d = factor w j d -> w (i + d) = w (j + d) := by
      intro i j hij
      have h1 : Membership.mem (F (d + 1)) (factor w i (d + 1)) :=
        (hF_mem (d + 1) (by omega) _).mpr
          (And.intro (factor_length w i (d + 1)) (Exists.intro i (by rw [factor_length])))
      have h2 : Membership.mem (F (d + 1)) (factor w j (d + 1)) :=
        (hF_mem (d + 1) (by omega) _).mpr
          (And.intro (factor_length w j (d + 1)) (Exists.intro j (by rw [factor_length])))
      have htk : (factor w i (d + 1)).take d = (factor w j (d + 1)).take d := by
        rw [factor_take w i (d + 1) d (by omega), factor_take w j (d + 1) d (by omega), hij]
      have heq := hinj _ _ h1 h2 htk
      exact (factor_eq_iff w i j (d + 1)).mp heq d (by omega)
    let f : Fin ((F d).length + 1) -> List alpha := fun i => factor w i.val d
    have hf : forall i, Membership.mem (F d) (f i) := by
      intro i
      exact (hF_mem d (by omega) _).mpr
        (And.intro (factor_length w i.val d) (Exists.intro i.val (by rw [factor_length])))
    cases pigeonhole_list (F d) f hf with
    | intro i hi =>
      cases hi with
      | intro j hij =>
        have hshift : forall t, w (i.val + t) = w (j.val + t) := by
          intro t
          induction t using Nat.strongRecOn with
          | ind t ih =>
            by_cases htd : t < d
            . exact (factor_eq_iff w i.val j.val d).mp hij.2 t htd
            . have hfac : factor w (i.val + (t - d)) d = factor w (j.val + (t - d)) d := by
                rw [factor_eq_iff]
                intro s hs
                have hlt' : (t - d) + s < t := by omega
                have hres := ih ((t - d) + s) hlt'
                simpa [Nat.add_assoc] using hres
              have hnext := hdet (i.val + (t - d)) (j.val + (t - d)) hfac
              have heq1 : i.val + (t - d) + d = i.val + t := by omega
              have heq2 : j.val + (t - d) + d = j.val + t := by omega
              rw [heq1, heq2] at hnext
              exact hnext
        apply haper
        refine Exists.intro (j.val - i.val) (Exists.intro i.val (And.intro (by omega) ?_))
        intro m hm
        have hstep := hshift (m - i.val)
        have h1 : i.val + (m - i.val) = m := by omega
        have h2 : j.val + (m - i.val) = m + (j.val - i.val) := by omega
        rw [h1, h2] at hstep
        exact hstep.symm

/-- **Lemma 7 (Morse-Hedlund, existential distinct-factor witness form):**
Every infinite aperiodic word contains `k + 1` pairwise distinct factors of length `k`. -/
theorem lemma7_morse_hedlund_exists {alpha : Type} [DecidableEq alpha]
    (w : Nat -> alpha) (haper : IsAperiodic w) (k : Nat) :
    Exists fun S : List (List alpha) =>
      S.Nodup /\ S.length = k + 1 /\ forall u, Membership.mem S u -> u.length = k /\ IsFactorOf u w := by
  have hbuild : forall n, n <= k + 1 ->
      Exists fun S : List (List alpha) =>
        S.Nodup /\ S.length = n /\ forall u, Membership.mem S u -> u.length = k /\ IsFactorOf u w := by
    intro n hn
    induction n with
    | zero => exact Exists.intro [] (And.intro List.nodup_nil (And.intro rfl (fun _ h => by cases h)))
    | succ n ih =>
      cases ih (by omega) with
      | intro S hS =>
        have hnotcov : Not (forall i, Membership.mem S (factor w i k)) := by
          intro hcov
          have hge := lemma7_morse_hedlund_cover w haper k S hcov
          omega
        have hex : Exists fun i => Not (Membership.mem S (factor w i k)) := by
          apply Classical.byContradiction
          intro hall
          apply hnotcov
          intro i
          apply Classical.byContradiction
          intro hni
          exact hall (Exists.intro i hni)
        cases hex with
        | intro i hi =>
          refine Exists.intro (factor w i k :: S) (And.intro ?_ (And.intro ?_ ?_))
          . exact List.nodup_cons.mpr (And.intro hi hS.1)
          . simp [hS.2.1]
          . intro u hu
            cases List.mem_cons.mp hu with
            | inl heq =>
              subst heq
              exact And.intro (factor_length w i k) (Exists.intro i (by rw [factor_length]))
            | inr hmem => exact hS.2.2 u hmem
  exact hbuild (k + 1) (Nat.le_refl _)

/-- Every aperiodic infinite word over `Fin m` requires alphabet size `m >= 2`. -/
theorem alphabet_size_ge_two_of_aperiodic {m : Nat} (w : Nat -> Fin m) (haper : IsAperiodic w) :
    2 <= m := by
  let L : List (List (Fin m)) := (List.finRange m).map (fun a => [a])
  have hcov : forall i, Membership.mem L (factor w i 1) := by
    intro i
    rw [List.mem_map]
    exact Exists.intro (w i) (And.intro (List.mem_finRange (w i)) rfl)
  have hge := lemma7_morse_hedlund_cover w haper 1 L hcov
  simpa [L] using hge

/-! ## Section 3: r-Uniform Morphisms and Prolongable Pure Morphic Words -/

/-- An `r`-uniform morphism on the `m`-letter alphabet `Fin m`. -/
structure UniformMorphism (m r : Nat) where
  -- Image `img a t` is the `t`-th letter of `mu(a)` (`0 <= t < r`).
  img : Fin m -> Fin r -> Fin m

/-- A uniform morphism `mu` is prolongable on `a0` when `mu(a0)` begins with `a0`. -/
def IsProlongableOn {m r : Nat} (mu : UniformMorphism m r) (hr : 0 < r) (a0 : Fin m) : Prop :=
  mu.img a0 (Fin.mk 0 hr) = a0

/-- A uniform morphism `mu` is injective on letters (`mu(a) = mu(b) -> a = b`). -/
def IsInjectiveMorphism {m r : Nat} (mu : UniformMorphism m r) : Prop :=
  forall a b : Fin m, (forall t : Fin r, mu.img a t = mu.img b t) -> a = b

/-- Apply a uniform morphism `mu` once to a finite word `u`. -/
def applyWord {m r : Nat} (mu : UniformMorphism m r) (u : List (Fin m)) : List (Fin m) :=
  u.flatMap (fun a => List.ofFn (mu.img a))

/-- Iterated application `mu^n(u)` on a finite word `u`. -/
def iterApply {m r : Nat} (mu : UniformMorphism m r) : Nat -> List (Fin m) -> List (Fin m)
  | 0, u => u
  | n + 1, u => applyWord mu (iterApply mu n u)

/-- Length of `applyWord mu u` is `u.length * r`. -/
theorem applyWord_length {m r : Nat} (mu : UniformMorphism m r) (u : List (Fin m)) :
    (applyWord mu u).length = u.length * r := by
  induction u with
  | nil => simp [applyWord]
  | cons a as ih =>
    simp only [applyWord, List.flatMap_cons, List.length_append, List.length_ofFn, List.length_cons]
    have : (applyWord mu as).length = as.length * r := ih
    simp only [applyWord] at this
    rw [this, Nat.succ_mul]
    omega

/-- `applyWord mu` preserves concatenation. -/
theorem applyWord_append {m r : Nat} (mu : UniformMorphism m r) (u v : List (Fin m)) :
    applyWord mu (u ++ v) = applyWord mu u ++ applyWord mu v := by
  simp [applyWord, List.flatMap_append]

/-- Length of `iterApply mu n u` is `u.length * r ^ n`. -/
theorem iterApply_length {m r : Nat} (mu : UniformMorphism m r) (n : Nat) (u : List (Fin m)) :
    (iterApply mu n u).length = u.length * r ^ n := by
  induction n with
  | zero => simp [iterApply]
  | succ n ih =>
    rw [iterApply, applyWord_length, ih, Nat.pow_succ, Nat.mul_assoc]

/-- `iterApply mu n` preserves concatenation. -/
theorem iterApply_append {m r : Nat} (mu : UniformMorphism m r) (n : Nat) (u v : List (Fin m)) :
    iterApply mu n (u ++ v) = iterApply mu n u ++ iterApply mu n v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterApply, iterApply, iterApply, ih, applyWord_append]

/-- Composition law `iterApply mu (a + b) u = iterApply mu a (iterApply mu b u)`. -/
theorem iterApply_add {m r : Nat} (mu : UniformMorphism m r) (a b : Nat) (u : List (Fin m)) :
    iterApply mu (a + b) u = iterApply mu a (iterApply mu b u) := by
  induction a with
  | zero => simp [iterApply]
  | succ a ih =>
    rw [Nat.succ_add, iterApply, iterApply, ih]

/-- Direct coordinate evaluation of the `k`-th letter of `mu^n(a)` (for `k < r^n`). -/
def iterLetter {m r : Nat} (mu : UniformMorphism m r) (hr : 0 < r) :
    Nat -> Fin m -> Nat -> Fin m
  | 0, a, _ => a
  | n + 1, a, k => mu.img (iterLetter mu hr n a (k / r)) (Fin.mk (k % r) (Nat.mod_lt k hr))

/-- Indexing into `applyWord mu u` reads `mu.img (u[k / r]) (k % r)`. -/
theorem applyWord_getElem {m r : Nat} (mu : UniformMorphism m r) (hr : 0 < r)
    (u : List (Fin m)) (k : Nat) (hk : k < (applyWord mu u).length) :
    (applyWord mu u)[k]'hk =
      mu.img (u[k / r]'(by rw [applyWord_length] at hk; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)))
        (Fin.mk (k % r) (Nat.mod_lt k hr)) := by
  induction u generalizing k with
  | nil => simp [applyWord] at hk
  | cons a as ih =>
    simp only [applyWord, List.flatMap_cons] at hk |-
    by_cases hlt : k < r
    . have h1 : k < (List.ofFn (mu.img a)).length := by simpa using hlt
      rw [List.getElem_append_left h1, List.getElem_ofFn]
      have hdiv : k / r = 0 := Nat.div_eq_of_lt hlt
      have hmod : k % r = k := Nat.mod_eq_of_lt hlt
      simp [hdiv, hmod]
    . have hge : r <= k := by omega
      have h1 : (List.ofFn (mu.img a)).length <= k := by simpa using hge
      rw [List.getElem_append_right h1]
      simp only [List.length_ofFn]
      have hk' : k - r < (applyWord mu as).length := by
        simp only [applyWord]
        simp only [List.length_append, List.length_ofFn] at hk
        omega
      have hrec := ih (k - r) hk'
      simp only [applyWord] at hrec
      rw [hrec]
      have hdiv : k / r = (k - r) / r + 1 := by
        have := Nat.div_eq_sub_div hr hge
        omega
      have hmod : (k - r) % r = k % r := by
        have := Nat.mod_eq_sub_mod hge
        omega
      congr 1
      . simp [hdiv]
      . exact Fin.ext hmod

/-- `iterLetter mu hr n a k` matches `(iterApply mu n [a])[k]` for every `k < r^n`. -/
theorem iterApply_singleton_getElem {m r : Nat} (mu : UniformMorphism m r) (hr : 0 < r)
    (n : Nat) (a : Fin m) (k : Nat) (hk : k < (iterApply mu n [a]).length) :
    (iterApply mu n [a])[k]'hk = iterLetter mu hr n a k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by simp [iterApply] at hk; omega
    subst hk0
    rfl
  | succ n ih =>
    simp only [iterApply] at hk |-
    rw [applyWord_getElem mu hr _ k hk, ih (k / r)]
    rfl

/-- Prolongability stabilizes `iterLetter mu hr n a0 k` once `k < r^n`. -/
theorem iterLetter_succ_of_prolongable {m r : Nat} (mu : UniformMorphism m r) (hr : 0 < r)
    (a0 : Fin m) (hprol : IsProlongableOn mu hr a0) (n k : Nat) (hk : k < r ^ n) :
    iterLetter mu hr (n + 1) a0 k = iterLetter mu hr n a0 k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp only [iterLetter, Nat.zero_mod]
    exact hprol
  | succ n ih =>
    have hdiv : k / r < r ^ n := by
      rw [Nat.pow_succ] at hk
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
    change mu.img (iterLetter mu hr (n + 1) a0 (k / r)) (Fin.mk (k % r) (Nat.mod_lt k hr)) =
      mu.img (iterLetter mu hr n a0 (k / r)) (Fin.mk (k % r) (Nat.mod_lt k hr))
    rw [ih (k / r) hdiv]

/-- Prolongability stabilizes `iterLetter` across all larger exponents `n <= n'`. -/
theorem iterLetter_le_of_prolongable {m r : Nat} (mu : UniformMorphism m r) (hr : 0 < r)
    (a0 : Fin m) (hprol : IsProlongableOn mu hr a0) {n n' k : Nat} (hle : n <= n') (hk : k < r ^ n) :
    iterLetter mu hr n' a0 k = iterLetter mu hr n a0 k := by
  induction n' with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; rfl
  | succ n' ih =>
    by_cases heq : n = n' + 1
    . subst heq; rfl
    . have hle' : n <= n' := by omega
      have hpow : r ^ n <= r ^ n' := Nat.pow_le_pow_right hr hle'
      rw [iterLetter_succ_of_prolongable mu hr a0 hprol n' k (Nat.lt_of_lt_of_le hk hpow)]
      exact ih hle'

/-- Every natural number `k` satisfies `k < r ^ k` whenever `2 <= r`. -/
theorem lt_pow_self_of_ge_two {r : Nat} (hr : 2 <= r) (k : Nat) : k < r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 1 <= r ^ k := Nat.one_le_pow k r (by omega)
    have h2 : r ^ k * 2 <= r ^ k * r := Nat.mul_le_mul_left (r ^ k) hr
    omega

/-- The infinite pure morphic word `w = mu^omega(a0)` generated by an `r`-uniform morphism (`r >= 2`). -/
def morphicWord {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r) (a0 : Fin m) : Nat -> Fin m :=
  fun k => iterLetter mu (by omega) k a0 k

/-- Evaluating `morphicWord` agrees with `iterLetter mu _ n a0 k` whenever `k < r ^ n`. -/
theorem morphicWord_eq_iterLetter {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r)
    (a0 : Fin m) (hprol : IsProlongableOn mu (by omega) a0) (n k : Nat) (hk : k < r ^ n) :
    morphicWord mu hr a0 k = iterLetter mu (by omega) n a0 k := by
  unfold morphicWord
  by_cases hkn : k <= n
  . exact (iterLetter_le_of_prolongable mu (by omega) a0 hprol hkn (lt_pow_self_of_ge_two hr k)).symm
  . exact iterLetter_le_of_prolongable mu (by omega) a0 hprol (by omega) hk

/-- The initial letter of `morphicWord mu hr a0` is `a0`. -/
theorem morphicWord_zero {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r) (a0 : Fin m) :
    morphicWord mu hr a0 0 = a0 := rfl

/-- Fixed-point equation `w (q * r + rem) = mu.img (w q) rem` for `morphicWord`. -/
theorem morphicWord_step {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r)
    (a0 : Fin m) (hprol : IsProlongableOn mu (by omega) a0) (q rem : Nat) (hrem : rem < r) :
    morphicWord mu hr a0 (q * r + rem) = mu.img (morphicWord mu hr a0 q) (Fin.mk rem hrem) := by
  have hq : q < r ^ q := lt_pow_self_of_ge_two hr q
  have hqr : q * r + rem < r ^ (q + 1) := by
    rw [Nat.pow_succ]
    have hmul : (q + 1) * r <= r ^ q * r := Nat.mul_le_mul_right r hq
    rw [Nat.succ_mul] at hmul
    omega
  rw [morphicWord_eq_iterLetter mu hr a0 hprol (q + 1) (q * r + rem) hqr]
  simp only [iterLetter]
  have hdiv : (q * r + rem) / r = q := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrem, Nat.add_zero]
  have hmod : (q * r + rem) % r = rem := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
  rw [hdiv]
  congr 1
  exact Fin.ext hmod

/-- Iterated fixed-point law `w (q * r^n + rem) = iterLetter mu _ n (w q) rem` for `rem < r^n`. -/
theorem morphicWord_iter_letter {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r)
    (a0 : Fin m) (hprol : IsProlongableOn mu (by omega) a0)
    (n q rem : Nat) (hrem : rem < r ^ n) :
    morphicWord mu hr a0 (q * r ^ n + rem) = iterLetter mu (by omega) n (morphicWord mu hr a0 q) rem := by
  induction n generalizing rem with
  | zero =>
    have hrem0 : rem = 0 := by simp at hrem; omega
    subst hrem0
    simp [iterLetter]
  | succ n ih =>
    have hdiv : rem / r < r ^ n := by
      rw [Nat.pow_succ] at hrem
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hrem)
    have hidx : q * r ^ (n + 1) + rem = (q * r ^ n + rem / r) * r + rem % r := by
      rw [Nat.pow_succ, <- Nat.mul_assoc, Nat.add_mul]
      have hdm := Nat.div_add_mod rem r
      rw [Nat.mul_comm r (rem / r)] at hdm
      omega
    rw [hidx, morphicWord_step mu hr a0 hprol _ _ (Nat.mod_lt rem (by omega)), ih (rem / r) hdiv]
    rfl

/-- Every aligned length-`r^n` block of `w` is `mu^n(w q)`. -/
theorem morphicWord_iter_block {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r)
    (a0 : Fin m) (hprol : IsProlongableOn mu (by omega) a0) (n q : Nat) :
    factor (morphicWord mu hr a0) (q * r ^ n) (r ^ n) = iterApply mu n [morphicWord mu hr a0 q] := by
  apply List.ext_getElem
  . simp [factor_length, iterApply_length]
  . intro t h1 h2
    have ht : t < r ^ n := by rw [factor_length] at h1; exact h1
    rw [factor_getElem, iterApply_singleton_getElem mu (by omega)]
    exact morphicWord_iter_letter mu hr a0 hprol n q t ht

/-- Every aligned length-`len * r^n` block of `w` is `mu^n(factor w q len)`. -/
theorem morphicWord_iter_factor {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r)
    (a0 : Fin m) (hprol : IsProlongableOn mu (by omega) a0) (n q len : Nat) :
    factor (morphicWord mu hr a0) (q * r ^ n) (len * r ^ n) =
      iterApply mu n (factor (morphicWord mu hr a0) q len) := by
  induction len generalizing q with
  | zero => simp [factor]; exact List.eq_nil_of_length_eq_zero (by simp [iterApply_length])
  | succ len ih =>
    have h1 : (len + 1) * r ^ n = r ^ n + len * r ^ n := by rw [Nat.succ_mul, Nat.add_comm]
    rw [h1, factor_append, factor]
    have hcons : morphicWord mu hr a0 q :: factor (morphicWord mu hr a0) (q + 1) len =
        [morphicWord mu hr a0 q] ++ factor (morphicWord mu hr a0) (q + 1) len := rfl
    rw [hcons, iterApply_append, morphicWord_iter_block mu hr a0 hprol n q]
    have hidx : q * r ^ n + r ^ n = (q + 1) * r ^ n := by rw [Nat.succ_mul]
    rw [hidx, ih (q + 1)]

/-! ## Section 4: Repaired Lemma 8 and Theorem 5 (Linear Antipower Bound) -/

/-- Extended Euclidean algorithm returning `(x, y)` with `x * a + y * b = Nat.gcd a b`. -/
def bezout : Nat -> Nat -> Prod Int Int
  | _, 0 => (1, 0)
  | a, b + 1 =>
    let res := bezout (b + 1) (a % (b + 1))
    (res.2, res.1 - res.2 * Int.ofNat (a / (b + 1)))
termination_by _ b => b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b)

/-- Bezout identity for `bezout a b`. -/
theorem bezout_spec : forall a b : Nat,
    (bezout a b).1 * Int.ofNat a + (bezout a b).2 * Int.ofNat b = Int.ofNat (Nat.gcd a b)
  | a, 0 => by simp [bezout]
  | a, b' + 1 => by
    have ih := bezout_spec (b' + 1) (a % (b' + 1))
    simp only [bezout]
    have hgcd : Nat.gcd a (b' + 1) = Nat.gcd (b' + 1) (a % (b' + 1)) := by
      rw [Nat.gcd_comm a (b' + 1), Nat.gcd_rec (b' + 1) a, Nat.gcd_comm]
    rw [hgcd]
    have hdiv : Int.ofNat (a % (b' + 1)) =
        Int.ofNat a - Int.ofNat (a / (b' + 1)) * Int.ofNat (b' + 1) := by
      have h := Nat.div_add_mod a (b' + 1)
      rw [Nat.mul_comm] at h
      have h1 : Int.ofNat (a / (b' + 1) * (b' + 1) + a % (b' + 1)) = Int.ofNat a :=
        congrArg Int.ofNat h
      change Int.ofNat (a / (b' + 1)) * Int.ofNat (b' + 1) + Int.ofNat (a % (b' + 1)) =
        Int.ofNat a at h1
      omega
    rw [hdiv] at ih
    have hring :
        (bezout (b' + 1) (a % (b' + 1))).2 * Int.ofNat a +
          ((bezout (b' + 1) (a % (b' + 1))).1 -
            (bezout (b' + 1) (a % (b' + 1))).2 * Int.ofNat (a / (b' + 1))) * Int.ofNat (b' + 1) =
        (bezout (b' + 1) (a % (b' + 1))).1 * Int.ofNat (b' + 1) +
          (bezout (b' + 1) (a % (b' + 1))).2 *
            (Int.ofNat a - Int.ofNat (a / (b' + 1)) * Int.ofNat (b' + 1)) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
      omega
    rw [hring]
    exact ih
termination_by _ b => b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b')

/-- For any `R > 0` and `i`, there exists `p >= 1` such that `(p * i) % R = Nat.gcd i R % R`. -/
theorem exists_mul_mod_eq_gcd (i R : Nat) (hR : 0 < R) :
    Exists fun p => 1 <= p /\ (p * i) % R = Nat.gcd i R % R := by
  let x := (bezout i R).1
  let y := (bezout i R).2
  have hbez : x * Int.ofNat i + y * Int.ofNat R = Int.ofNat (Nat.gcd i R) := bezout_spec i R
  have hRint : (0 : Int) < Int.ofNat R := Int.ofNat_lt.mpr hR
  have hmod_nn : (0 : Int) <= x % Int.ofNat R := Int.emod_nonneg x (by intro hz; omega)
  let pInt : Int := x % Int.ofNat R + Int.ofNat R
  have hpInt_pos : (1 : Int) <= pInt := by omega
  let p : Nat := pInt.toNat
  have hp_ofNat : Int.ofNat p = pInt := Int.toNat_of_nonneg (by omega)
  refine Exists.intro p (And.intro (by
      have : Int.ofNat 1 <= Int.ofNat p := by rw [hp_ofNat]; exact hpInt_pos
      exact Int.ofNat_le.mp this) ?_)
  have hcong : (Int.ofNat p * Int.ofNat i) % Int.ofNat R =
      Int.ofNat (Nat.gcd i R) % Int.ofNat R := by
    rw [hp_ofNat, <- hbez]
    have hx : Int.ofNat R * (x / Int.ofNat R) + x % Int.ofNat R = x :=
      Int.mul_ediv_add_emod x (Int.ofNat R)
    have hdiff : pInt * Int.ofNat i =
        (x * Int.ofNat i + y * Int.ofNat R) +
          (Int.ofNat i * (1 - x / Int.ofNat R) - y) * Int.ofNat R := by
      have h1 : pInt - x = (1 - x / Int.ofNat R) * Int.ofNat R := by
        simp only [pInt]
        rw [Int.sub_mul, Int.one_mul, Int.mul_comm (x / Int.ofNat R)]
        omega
      have h2 : (pInt - x) * Int.ofNat i =
          (Int.ofNat i * (1 - x / Int.ofNat R)) * Int.ofNat R := by
        rw [h1, Int.mul_assoc, Int.mul_comm (Int.ofNat R) (Int.ofNat i), <- Int.mul_assoc,
          Int.mul_comm (1 - x / Int.ofNat R) (Int.ofNat i)]
      rw [Int.sub_mul] at h2
      rw [Int.sub_mul]
      omega
    rw [hdiff, Int.add_mul_emod_self_right]
  have hmulEq : Int.ofNat (p * i) = Int.ofNat p * Int.ofNat i := rfl
  have hnat : Int.ofNat ((p * i) % R) = Int.ofNat (Nat.gcd i R % R) := by
    change (Int.ofNat (p * i)) % Int.ofNat R = Int.ofNat (Nat.gcd i R) % Int.ofNat R
    rw [hmulEq]
    exact hcong
  exact Int.ofNat.inj hnat

/-- Predicate that a length-`r^n` word lies in the image `S = { mu^n(a) | a in Fin m }`. -/
def InIterImage {m r : Nat} (mu : UniformMorphism m r) (n : Nat) (u : List (Fin m)) : Prop :=
  Exists fun a : Fin m => u = iterApply mu n [a]

/-- Direct alignment factor pulling for Lemma 8: when `mu^n(s)` aligns with `w` at index `gamma`,
dropping `R - (gamma % R)` from `mu^n(u)` for any subword `u` of `s` pulls back directly to
`mu^n(factor w (gamma / R + c + 1) (u.length - 1))`, guaranteeing a genuine factor of `w` even
when `mu` is non-injective. -/
theorem lemma8_aligned_pull {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r)
    (a0 : Fin m) (hprol : IsProlongableOn mu (by omega) a0)
    (s u : List (Fin m)) (n gamma c : Nat)
    (halign : factor (morphicWord mu hr a0) gamma (s.length * r ^ n) = iterApply mu n s)
    (hsub : c + u.length <= s.length /\ ((s.drop c).take u.length) = u)
    (hu : 1 <= u.length) (_hi : 0 < gamma % r ^ n) :
    ((iterApply mu n u).drop (r ^ n - gamma % r ^ n)).take ((u.length - 1) * r ^ n) =
      iterApply mu n (factor (morphicWord mu hr a0) (gamma / r ^ n + c + 1) (u.length - 1)) := by
  let R := r ^ n
  let i := gamma % R
  let q0 := gamma / R
  have hRpos : 0 < R := Nat.pow_pos (by omega)
  have hiLt : i < R := Nat.mod_lt gamma hRpos
  have hsEq : s = s.take c ++ u ++ s.drop (c + u.length) := by
    have h1 := (List.take_append_drop c s).symm
    have h2 := (List.take_append_drop u.length (s.drop c)).symm
    rw [hsub.2, List.drop_drop] at h2
    calc
      s = s.take c ++ s.drop c := h1
      _ = s.take c ++ (u ++ s.drop (c + u.length)) := by rw [h2]
      _ = s.take c ++ u ++ s.drop (c + u.length) := (List.append_assoc _ _ _).symm
  have hslice_s :
      ((iterApply mu n s).drop (c * R)).take (u.length * R) = iterApply mu n u := by
    have hlen_pre : (iterApply mu n (s.take c)).length = c * R := by
      rw [iterApply_length, List.length_take]
      have : min c s.length = c := Nat.min_eq_left (by omega)
      rw [this]
    have hlen_u : (iterApply mu n u).length = u.length * R := iterApply_length mu n u
    have htmp := drop_take_append_middle
      (iterApply mu n (s.take c)) (iterApply mu n u) (iterApply mu n (s.drop (c + u.length)))
    rw [<- iterApply_append, <- iterApply_append, <- hsEq, hlen_pre, hlen_u] at htmp
    exact htmp
  have huEq : iterApply mu n u = factor (morphicWord mu hr a0) (gamma + c * R) (u.length * R) := by
    rw [<- hslice_s, <- halign]
    exact factor_drop_take (morphicWord mu hr a0) gamma (s.length * R) (c * R) (u.length * R)
      (by have : (c + u.length) * R <= s.length * R := Nat.mul_le_mul_right R hsub.1
          rw [Nat.add_mul] at this; exact this)
  have hbound : (R - i) + (u.length - 1) * R <= u.length * R := by
    have h1 : (u.length - 1) * R + R = u.length * R := by
      have : (u.length - 1 + 1) * R = u.length * R := by congr 1; omega
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    omega
  rw [huEq, factor_drop_take _ _ _ _ _ hbound]
  have hstart : gamma + c * R + (R - i) = (q0 + c + 1) * R := by
    have hdm : q0 * R + i = gamma := by
      have := Nat.div_add_mod gamma R
      rw [Nat.mul_comm] at this; exact this
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  rw [hstart]
  exact morphicWord_iter_factor mu hr a0 hprol n (q0 + c + 1) (u.length - 1)

/-- Inductive shift invariance for Lemma 8: for all `p >= 1` and every 2-letter factor `[a, b]`
of `w`, the slice of `mu^n(ab)` shifted by `R - ((p * i) % R)` belongs to `InIterImage mu n`. -/
theorem lemma8_shift_in_image {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r)
    (a0 : Fin m) (hprol : IsProlongableOn mu (by omega) a0)
    (t : List (Fin m)) (f g : Fin m) (n gamma : Nat)
    (ht : forall a b, IsFactorOf [a, b] (morphicWord mu hr a0) -> IsSubwordOf [a, b] t)
    (halign : factor (morphicWord mu hr a0) gamma ((f :: t ++ [g]).length * r ^ n) =
      iterApply mu n (f :: t ++ [g]))
    (hi : 0 < gamma % r ^ n) :
    forall p, 1 <= p -> forall a b, IsFactorOf [a, b] (morphicWord mu hr a0) ->
      InIterImage mu n
        (((iterApply mu n [a, b]).drop (r ^ n - (p * (gamma % r ^ n)) % r ^ n)).take (r ^ n)) := by
  let w := morphicWord mu hr a0
  let s := f :: t ++ [g]
  let R := r ^ n
  let i := gamma % R
  have hRpos : 0 < R := Nat.pow_pos (by omega)
  have hiLt : i < R := Nat.mod_lt gamma hRpos
  have hloc : forall a b, IsFactorOf [a, b] w ->
      Exists fun c => 1 <= c /\ c + 2 < s.length /\ ((s.drop c).take 2) = [a, b] := by
    intro a b hab
    cases ht a b hab with
    | intro p hp =>
      have hp1 : p + 2 <= t.length := by simpa using hp.1
      have hp2 : (t.drop p).take 2 = [a, b] := by simpa using hp.2
      refine Exists.intro (p + 1) (And.intro (by omega) (And.intro (by simp [s]; omega) ?_))
      apply List.ext_getElem
      . simp [s]; omega
      . intro idx h1 h2
        have hidx : idx < 2 := by simpa using h2
        have hget : ((t.drop p).take 2)[idx]'(by simp; omega) = ([a, b] : List (Fin m))[idx]'hidx := by
          simp [hp2]
        rw [List.getElem_take, List.getElem_drop] at hget
        rw [List.getElem_take, List.getElem_drop, <- hget]
        have hpt : p + idx < t.length := by omega
        have hidx2 : p + 1 + idx = (p + idx) + 1 := by omega
        have hstep : (f :: (t ++ [g]))[p + 1 + idx]'(by simp; omega) =
            (f :: (t ++ [g]))[(p + idx) + 1]'(by simp; omega) := by congr 1
        simpa [s, List.cons_append, List.getElem_cons_succ, List.getElem_append_left hpt] using hstep
  have hdropR : forall a b, ((iterApply mu n [a, b]).drop R).take R = iterApply mu n [b] := by
    intro a b
    have hcat : [a, b] = [a] ++ [b] := rfl
    have hlen : (iterApply mu n [a]).length = R := by simp [iterApply_length, R]
    have hlenb : (iterApply mu n [b]).length = R := by simp [iterApply_length, R]
    have htmp := drop_take_append_middle (iterApply mu n [a]) (iterApply mu n [b]) []
    rw [List.append_nil, <- iterApply_append, <- hcat, hlen, hlenb] at htmp
    exact htmp
  intro p hp
  induction p with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero =>
      intro a b hab
      have h1i : (1 * i) % R = i := by rw [Nat.one_mul, Nat.mod_eq_of_lt hiLt]
      change InIterImage mu n (((iterApply mu n [a, b]).drop (R - (1 * i) % R)).take R)
      rw [h1i]
      cases hloc a b hab with
      | intro c hc =>
        have hpull := lemma8_aligned_pull mu hr a0 hprol s [a, b] n gamma c halign
          (And.intro (by simp; omega) hc.2.2) (by simp) hi
        simp only [List.length_cons, List.length_nil] at hpull
        have h1 : (2 - 1) * R = R := by omega
        have hfac1 : factor w (gamma / R + c + 1) 1 = [w (gamma / R + c + 1)] := rfl
        rw [h1, hfac1] at hpull
        exact Exists.intro (w (gamma / R + c + 1)) hpull
    | succ p' =>
      intro a b hab
      let x := ((p' + 1) * i) % R
      have hxLt : x < R := Nat.mod_lt _ hRpos
      have hmod : ((p' + 1 + 1) * i) % R = (x + i) % R := by
        have h1 : (p' + 1 + 1) * i = (p' + 1) * i + i := by rw [Nat.succ_mul]
        rw [h1, Nat.add_mod, Nat.mod_eq_of_lt hiLt]
      rw [hmod]
      by_cases hEqR : x + i = R
      . rw [hEqR, Nat.mod_self, Nat.sub_zero, hdropR]
        exact Exists.intro b rfl
      . by_cases hLtR : x + i < R
        . rw [Nat.mod_eq_of_lt hLtR]
          cases hloc a b hab with
          | intro c hc =>
            let c0 : Fin m := s[c - 1]'(by omega)
            have hsub3 : (c - 1) + 3 <= s.length /\ ((s.drop (c - 1)).take 3) = [c0, a, b] := by
              refine And.intro (by omega) ?_
              apply List.ext_getElem
              . simp; omega
              . intro idx h1 h2
                have hidx : idx < 3 := by simpa using h2
                rw [List.getElem_take, List.getElem_drop]
                match idx with
                | 0 => simp [c0]
                | 1 =>
                  have hget : ((s.drop c).take 2)[0]'(by simp; omega) = a := by simp [hc.2.2]
                  rw [List.getElem_take, List.getElem_drop] at hget
                  simpa [Nat.sub_add_cancel hc.1] using hget
                | 2 =>
                  have hget : ((s.drop c).take 2)[1]'(by simp; omega) = b := by simp [hc.2.2]
                  rw [List.getElem_take, List.getElem_drop] at hget
                  have hidx2 : c - 1 + 2 = c + 1 := by omega
                  simpa [hidx2] using hget
            have hpull := lemma8_aligned_pull mu hr a0 hprol s [c0, a, b] n gamma (c - 1) halign
              (by simpa using hsub3) (by simp) hi
            let q := gamma / R + (c - 1) + 1
            let d := w q
            let e := w (q + 1)
            have hdeFac : IsFactorOf [d, e] w := Exists.intro q rfl
            have hpull' : ((iterApply mu n [c0, a, b]).drop (R - i)).take (2 * R) =
                iterApply mu n [d, e] := by
              simpa [q, d, e, factor] using hpull
            have hslice : ((iterApply mu n [a, b]).drop (R - (x + i))).take R =
                ((iterApply mu n [d, e]).drop (R - x)).take R := by
              rw [<- hpull']
              have hcat : iterApply mu n [c0, a, b] =
                  iterApply mu n [c0] ++ iterApply mu n [a, b] := by
                have : [c0, a, b] = [c0] ++ [a, b] := rfl
                rw [this, iterApply_append]
              apply List.ext_getElem
              . simp [iterApply_length, R]; omega
              . intro idx h1 h2
                have hidx : idx < R := by simp [iterApply_length, R] at h1; omega
                rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
                  List.getElem_take, List.getElem_drop]
                have hpos : R - i + (R - x + idx) = R + (R - (x + i) + idx) := by omega
                have hlen0 : (iterApply mu n [c0]).length = R := by simp [iterApply_length, R]
                have hge0 : (iterApply mu n [c0]).length <= R - i + (R - x + idx) := by omega
                have hge_rhs : (iterApply mu n [c0] ++ iterApply mu n [a, b])[R - i + (R - x + idx)]'(by
                    simp [iterApply_length, R]; omega) =
                    (iterApply mu n [a, b])[R - (x + i) + idx]'(by simp [iterApply_length, R]; omega) := by
                  rw [List.getElem_append_right hge0]
                  congr 1; omega
                simpa [hcat] using hge_rhs.symm
            rw [hslice]
            exact ih (Nat.succ_pos p') d e hdeFac
        . have hGtR : R < x + i := by omega
          have hrem : (x + i) % R = x + i - R := by
            have hmod1 : (x + i) % R = ((x + i - R) + R) % R := by congr 1; omega
            rw [hmod1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hrem]
          cases hloc a b hab with
          | intro c hc =>
            let c0 : Fin m := s[c + 2]'(by omega)
            have hsub3 : c + 3 <= s.length /\ ((s.drop c).take 3) = [a, b, c0] := by
              refine And.intro (by omega) ?_
              apply List.ext_getElem
              . simp; omega
              . intro idx h1 h2
                have hidx : idx < 3 := by simpa using h2
                rw [List.getElem_take, List.getElem_drop]
                match idx with
                | 0 =>
                  have hget : ((s.drop c).take 2)[0]'(by simp; omega) = a := by simp [hc.2.2]
                  rw [List.getElem_take, List.getElem_drop] at hget
                  simpa using hget
                | 1 =>
                  have hget : ((s.drop c).take 2)[1]'(by simp; omega) = b := by simp [hc.2.2]
                  rw [List.getElem_take, List.getElem_drop] at hget
                  simpa using hget
                | 2 => simp [c0]
            have hpull := lemma8_aligned_pull mu hr a0 hprol s [a, b, c0] n gamma c halign
              (by simpa using hsub3) (by simp) hi
            let q := gamma / R + c + 1
            let d := w q
            let e := w (q + 1)
            have hdeFac : IsFactorOf [d, e] w := Exists.intro q rfl
            have hpull' : ((iterApply mu n [a, b, c0]).drop (R - i)).take (2 * R) =
                iterApply mu n [d, e] := by
              simpa [q, d, e, factor] using hpull
            have hslice : ((iterApply mu n [a, b]).drop (R - (x + i - R))).take R =
                ((iterApply mu n [d, e]).drop (R - x)).take R := by
              rw [<- hpull']
              have hcat : iterApply mu n [a, b, c0] =
                  iterApply mu n [a, b] ++ iterApply mu n [c0] := by
                have : [a, b, c0] = [a, b] ++ [c0] := rfl
                rw [this, iterApply_append]
              apply List.ext_getElem
              . simp [iterApply_length, R]; omega
              . intro idx h1 h2
                have hidx : idx < R := by simp [iterApply_length, R] at h1; omega
                rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
                  List.getElem_take, List.getElem_drop]
                have hpos : R - i + (R - x + idx) = R - (x + i - R) + idx := by omega
                have hltab : R - (x + i - R) + idx < (iterApply mu n [a, b]).length := by
                  simp [iterApply_length, R]; omega
                have hleft : (iterApply mu n [a, b] ++ iterApply mu n [c0])[R - i + (R - x + idx)]'(by
                    simp [iterApply_length, R]; omega) =
                    (iterApply mu n [a, b])[R - (x + i - R) + idx]'hltab := by
                  rw [List.getElem_append_left (by omega)]
                  congr 1
                simpa [hcat] using hleft.symm
            rw [hslice]
            exact ih (Nat.succ_pos p') d e hdeFac

/-- **Repaired Lemma 8 (Garg 2021, Lemma 8):**
If `w = mu^omega(a0)` is aperiodic, `t` contains all 2-letter factors of `w`, `s = f t g`,
and `mu^n(s)` appears in `w` at index `gamma`, then `r ^ n < Nat.gcd (gamma % r ^ n) (r ^ n) * m ^ 2`. -/
theorem lemma8_gcd_bound {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r)
    (a0 : Fin m) (hprol : IsProlongableOn mu (by omega) a0)
    (haper : IsAperiodic (morphicWord mu hr a0))
    (t : List (Fin m)) (f g : Fin m) (n gamma : Nat)
    (ht : forall a b, IsFactorOf [a, b] (morphicWord mu hr a0) -> IsSubwordOf [a, b] t)
    (halign : factor (morphicWord mu hr a0) gamma ((f :: t ++ [g]).length * r ^ n) =
      iterApply mu n (f :: t ++ [g])) :
    r ^ n < Nat.gcd (gamma % r ^ n) (r ^ n) * m ^ 2 := by
  let w := morphicWord mu hr a0
  let R := r ^ n
  let i := gamma % R
  have hRpos : 0 < R := Nat.pow_pos (by omega)
  have hm2 : 2 <= m := alphabet_size_ge_two_of_aperiodic w haper
  by_cases hi0 : i = 0
  . change R < Nat.gcd i R * m ^ 2
    rw [hi0, Nat.gcd_zero_left]
    have hmsq : 2 <= m ^ 2 := by
      have : 4 <= m * m := Nat.mul_le_mul hm2 hm2
      rw [Nat.pow_two]
      omega
    have : R * 2 <= R * m ^ 2 := Nat.mul_le_mul_left R hmsq
    omega
  . have hiPos : 0 < i := by omega
    let j := Nat.gcd i R
    have hjPos : 0 < j := Nat.gcd_pos_of_pos_right i hRpos
    have hjDivR : Dvd.dvd j R := Nat.gcd_dvd_right i R
    have hShift := lemma8_shift_in_image mu hr a0 hprol t f g n gamma ht halign hiPos
    cases exists_mul_mod_eq_gcd i R hRpos with
    | intro p0 hp0 =>
      have hjMult : forall q : Nat, InIterImage mu n (factor w (q * j) R) := by
        intro q
        let Q := (q * j) / R
        let rem := (q * j) % R
        have hdm : Q * R + rem = q * j := by
          have := Nat.div_add_mod (q * j) R
          rw [Nat.mul_comm] at this; exact this
        by_cases hrem0 : rem = 0
        . have hqR : q * j = Q * R := by omega
          rw [hqR]
          exact Exists.intro (w Q) (morphicWord_iter_block mu hr a0 hprol n Q)
        . have hremLt : rem < R := Nat.mod_lt _ hRpos
          have hjDivRem : Dvd.dvd j rem := by
            have h1 : Dvd.dvd j (Q * R) := Nat.dvd_trans hjDivR (Nat.dvd_mul_left R Q)
            have h2 : Dvd.dvd j (q * j) := Nat.dvd_mul_left j q
            have h3 : rem = q * j - Q * R := by omega
            rw [h3]
            exact Nat.dvd_sub h2 h1
          have hjDivSub : Dvd.dvd j (R - rem) := Nat.dvd_sub hjDivR hjDivRem
          cases hjDivSub with
          | intro t0 ht0 =>
            have ht0Pos : 1 <= t0 := by
              cases t0 with
              | zero => simp at ht0; omega
              | succ _ => omega
            have hmodStep : ((t0 * p0) * i) % R = R - rem := by
              rw [Nat.mul_assoc, Nat.mul_mod, hp0.2]
              change (t0 % R * (j % R)) % R = R - rem
              rw [<- Nat.mul_mod, Nat.mul_comm t0 j, <- ht0]
              exact Nat.mod_eq_of_lt (by omega)
            have h2fac : IsFactorOf [w Q, w (Q + 1)] w := Exists.intro Q rfl
            have hinS := hShift (t0 * p0) (Nat.mul_pos ht0Pos hp0.1) (w Q) (w (Q + 1)) h2fac
            rw [hmodStep] at hinS
            have hsubEq : R - (R - rem) = rem := by omega
            rw [hsubEq] at hinS
            have hblock2 : factor w (Q * R) (2 * R) = iterApply mu n [w Q, w (Q + 1)] := by
              simpa [factor] using morphicWord_iter_factor mu hr a0 hprol n Q 2
            have hfacEq : factor w (q * j) R = ((iterApply mu n [w Q, w (Q + 1)]).drop rem).take R := by
              rw [<- hblock2, factor_drop_take w (Q * R) (2 * R) rem R (by omega), hdm]
            rw [hfacEq]
            exact hinS
      apply Classical.byContradiction
      intro hle
      have hjm2 : j * m ^ 2 <= R := by
        dsimp only [j, i, R] at hle |-
        omega
      let singles : List (List (Fin m)) := (List.finRange m).map (fun a => iterApply mu n [a])
      let pairs : List (Prod (Fin m) (Fin m)) :=
        (List.finRange m).flatMap (fun a => (List.finRange m).map (fun b => (a, b)))
      let shifted : List (List (Fin m)) :=
        (List.range (j - 1)).flatMap (fun r0 =>
          pairs.map (fun ab => ((iterApply mu n [ab.1, ab.2]).drop (r0 + 1)).take R))
      let cover : List (List (Fin m)) := singles ++ shifted
      have hpairs_len : pairs.length = m * m := by
        have hflat : forall xs : List (Fin m),
            (xs.flatMap (fun a => (List.finRange m).map (fun b => (a, b)))).length = xs.length * m := by
          intro xs
          induction xs with
          | nil => simp
          | cons x xs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
              List.length_cons, ih, Nat.succ_mul]
            omega
        simpa [pairs] using hflat (List.finRange m)
      have hshifted_len : shifted.length = (j - 1) * (m * m) := by
        have hflat : forall xs : List Nat,
            (xs.flatMap (fun r0 =>
              pairs.map (fun ab => ((iterApply mu n [ab.1, ab.2]).drop (r0 + 1)).take R))).length =
            xs.length * pairs.length := by
          intro xs
          induction xs with
          | nil => simp
          | cons x xs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
              ih, Nat.succ_mul]
            omega
        simpa [shifted, hpairs_len] using hflat (List.range (j - 1))
      have hcov_len : cover.length = m + (j - 1) * m ^ 2 := by
        simp [cover, singles, hshifted_len, Nat.pow_two]
      have hcov : forall u : Nat, Membership.mem cover (factor w u R) := by
        intro u
        let q := u / j
        let r0 := u % j
        have hdm : q * j + r0 = u := by
          have := Nat.div_add_mod u j
          rw [Nat.mul_comm] at this; exact this
        by_cases hr0 : r0 = 0
        . have huq : u = q * j := by omega
          rw [huq]
          cases hjMult q with
          | intro a ha =>
            rw [ha]
            exact List.mem_append.mpr (Or.inl (List.mem_map.mpr
              (Exists.intro a (And.intro (List.mem_finRange a) rfl))))
        . have hr0Lt : r0 < j := Nat.mod_lt u hjPos
          cases hjDivR with
          | intro step hstep =>
            have hqNext : q * j + R = (q + step) * j := by
              rw [hstep, Nat.add_mul, Nat.mul_comm j step]
            cases hjMult q with
            | intro a ha =>
              cases hjMult (q + step) with
              | intro b hb =>
                have h2 : factor w (q * j) (2 * R) = iterApply mu n [a, b] := by
                  have h2R : 2 * R = R + R := by omega
                  have hab : [a, b] = [a] ++ [b] := rfl
                  rw [h2R, factor_append, hqNext, ha, hb, hab, iterApply_append]
                have hstepPos : 1 <= step := by
                  cases step with
                  | zero => simp at hstep; omega
                  | succ _ => omega
                have hjLeR : j <= R := by
                  rw [hstep]
                  exact Nat.le_mul_of_pos_right j hstepPos
                have hr0LeR : r0 <= R := Nat.le_trans (Nat.le_of_lt hr0Lt) hjLeR
                have huSlice : factor w u R = ((iterApply mu n [a, b]).drop r0).take R := by
                  rw [<- h2, factor_drop_take w (q * j) (2 * R) r0 R (by omega), hdm]
                rw [huSlice]
                apply List.mem_append.mpr
                apply Or.inr
                rw [List.mem_flatMap]
                refine Exists.intro (r0 - 1) (And.intro (List.mem_range.mpr (by omega)) ?_)
                rw [List.mem_map]
                refine Exists.intro (a, b) (And.intro ?_ ?_)
                . rw [List.mem_flatMap]
                  exact Exists.intro a (And.intro (List.mem_finRange a)
                    (List.mem_map.mpr (Exists.intro b (And.intro (List.mem_finRange b) rfl))))
                . have hr0Eq : r0 - 1 + 1 = r0 := by omega
                  simp [hr0Eq]
      have hmh := lemma7_morse_hedlund_cover w haper R cover hcov
      have hmLe : m <= m ^ 2 := by
        have : m * 1 <= m * m := Nat.mul_le_mul_left m (by omega)
        simpa [Nat.pow_two] using this
      have hsum : m + (j - 1) * m ^ 2 <= j * m ^ 2 := by
        have h1 : m ^ 2 + (j - 1) * m ^ 2 = j * m ^ 2 := by
          have : (1 + (j - 1)) * m ^ 2 = j * m ^ 2 := by congr 1; omega
          rw [Nat.add_mul, Nat.one_mul] at this; exact this
        omega
      omega

/-- Helper computing the minimal exponent `n` such that `B <= r ^ n` (for `2 <= r`). -/
private def minExpAux (r B : Nat) (hr : 2 <= r) : Nat -> Nat
  | 0 => 0
  | fuel + 1 =>
    let n := minExpAux r B hr fuel
    if B <= r ^ n then n else fuel + 1

private theorem minExp_exists (r B : Nat) (hr : 2 <= r) :
    Exists fun n => B <= r ^ n /\ forall n', n' < n -> r ^ n' < B := by
  have hex : Exists fun n => B <= r ^ n :=
    Exists.intro B (Nat.le_of_lt (lt_pow_self_of_ge_two hr B))
  cases exists_min_nat (fun n => B <= r ^ n) hex with
  | intro n hn =>
    refine Exists.intro n (And.intro hn.1 ?_)
    intro n' hn'
    have hnot := hn.2 n' hn'
    omega

/-- **Repaired Theorem 5 (Garg 2021, Theorem 5):**
Every aperiodic, uniformly recurrent infinite word `w` generated by an `r`-uniform morphism
(`r >= 2`) over `Fin m` admits an explicit constant `c` (`c = (y + 2) * r * m^2`) such that
for every `k >= 1` and every starting index `a`, a `k`-antipower with block length at most
`c * k` starts at index `a`. -/
theorem theorem5_uniform_morphic_linear_antipowers {m r : Nat}
    (mu : UniformMorphism m r) (hr : 2 <= r) (a0 : Fin m)
    (hprol : IsProlongableOn mu (by omega) a0)
    (haper : IsAperiodic (morphicWord mu hr a0))
    (hur : IsUniformlyRecurrent (morphicWord mu hr a0)) :
    Exists fun c : Nat => 0 < c /\
      forall k a : Nat, 1 <= k ->
        Exists fun d : Nat => d <= c * k /\ IsKAntipowerAt (morphicWord mu hr a0) a k d := by
  let w := morphicWord mu hr a0
  have hm2 : 2 <= m := alphabet_size_ge_two_of_aperiodic w haper
  cases hur 2 with
  | intro b2 hb2 =>
    let t := factor w 1 b2
    let f := w 0
    let g := w (1 + b2)
    let s := f :: t ++ [g]
    have hsEq : s = factor w 0 (b2 + 2) := by
      have h1 : b2 + 2 = 1 + (b2 + 1) := by omega
      rw [h1, factor_append, factor_append]
      simp [s, f, t, g, factor]
    have ht : forall x y, IsFactorOf [x, y] w -> IsSubwordOf [x, y] t :=
      fun x y hxy => hb2 [x, y] rfl hxy 1
    have hsFac : IsFactorOf s w := by
      refine Exists.intro 0 ?_
      rw [hsEq, factor_length]
    cases hur s.length with
    | intro y hy =>
      let c := (y + 2) * r * m ^ 2
      have hcPos : 0 < c := by
        have h1 : 0 < (y + 2) * r := Nat.mul_pos (by omega) (by omega)
        have h2 : 0 < m ^ 2 := Nat.pow_pos (by omega)
        exact Nat.mul_pos h1 h2
      refine Exists.intro c (And.intro hcPos ?_)
      intro k a hk
      cases minExp_exists r (k * m ^ 2) hr with
      | intro n hn =>
        have hnPos : 1 <= n := by
          cases n with
          | zero =>
            have h1 : k * m ^ 2 <= 1 := by simpa using hn.1
            have hmsq : 4 <= m ^ 2 := by
              have : 4 <= m * m := Nat.mul_le_mul hm2 hm2
              simpa [Nat.pow_two] using this
            have : 4 <= k * m ^ 2 := by
              have := Nat.mul_le_mul hk hmsq
              omega
            omega
          | succ _ => omega
        let R := r ^ n
        have hRpos : 0 < R := Nat.pow_pos (by omega)
        have hRlt : R < r * (k * m ^ 2) := by
          have hprev := hn.2 (n - 1) (by omega)
          have hpow : R = r ^ (n - 1) * r := by
            have heq : n = (n - 1) + 1 := by omega
            calc
              R = r ^ ((n - 1) + 1) := by simp only [R]; rw [<- heq]
              _ = r ^ (n - 1) * r := Nat.pow_succ r (n - 1)
          rw [hpow, Nat.mul_comm]
          exact Nat.mul_lt_mul_of_pos_left hprev (by omega)
        let d := (y + 2) * R - 1
        have hdPos : 0 < d := by
          have : 2 <= (y + 2) * R := by
            have := Nat.mul_le_mul (by omega : 2 <= y + 2) hRpos
            omega
          omega
        have hdLe : d <= c * k := by
          have h1 : (y + 2) * R <= (y + 2) * (r * (k * m ^ 2)) :=
            Nat.mul_le_mul_left (y + 2) (Nat.le_of_lt hRlt)
          have h2 : (y + 2) * (r * (k * m ^ 2)) = c * k := by
            simp only [c]
            rw [Nat.mul_assoc (y + 2), Nat.mul_comm k (m ^ 2), <- Nat.mul_assoc r,
              <- Nat.mul_assoc (y + 2)]
          omega
        refine Exists.intro d (And.intro hdLe (And.intro hdPos ?_))
        have hnotEq : forall i0 j0, i0 < j0 -> j0 < k ->
            Ne (factor w (a + i0 * d) d) (factor w (a + j0 * d) d) := by
          intro i0 j0 hij hjk heq
          let startI := a + i0 * d
          let qNext := (startI + R - 1) / R
          let off := qNext * R - startI
          have hqGe : startI <= qNext * R := by
            have hdm := Nat.div_add_mod (startI + R - 1) R
            have hlt := Nat.mod_lt (startI + R - 1) hRpos
            rw [Nat.mul_comm] at hdm
            dsimp only [qNext]
            omega
          have hoffLt : off < R := by
            have hdm := Nat.div_add_mod (startI + R - 1) R
            rw [Nat.mul_comm] at hdm
            dsimp only [off, qNext]
            omega
          have hsubY := hy s rfl hsFac qNext
          cases (isSubwordOf_factor_iff s w qNext y).mp hsubY with
          | intro p hp =>
            let off' := off + p * R
            have hoffBound : off' + s.length * R <= d := by
              have h1 : (p + s.length) * R <= y * R := Nat.mul_le_mul_right R hp.1
              rw [Nat.add_mul] at h1
              have h2 : (y + 1) * R <= (y + 2) * R - 1 := by
                rw [Nat.add_mul, Nat.add_mul]
                omega
              rw [Nat.add_mul, Nat.one_mul] at h2
              omega
            have hBlockI :
                ((factor w startI d).drop off').take (s.length * R) = iterApply mu n s := by
              rw [factor_drop_take w startI d off' (s.length * R) hoffBound]
              have hstart : startI + off' = (qNext + p) * R := by
                rw [Nat.add_mul]
                omega
              rw [hstart, morphicWord_iter_factor mu hr a0 hprol n (qNext + p) s.length, hp.2]
            have hBlockJ :
                ((factor w (a + j0 * d) d).drop off').take (s.length * R) = iterApply mu n s := by
              rw [<- heq]
              exact hBlockI
            rw [factor_drop_take w (a + j0 * d) d off' (s.length * R) hoffBound] at hBlockJ
            let gamma := a + j0 * d + off'
            let delta := j0 - i0
            have hdeltaPos : 0 < delta := by omega
            have hdeltaLtK : delta < k := by omega
            have hdeltaLtR : delta < R := by
              have h1 : k <= k * m ^ 2 := Nat.le_mul_of_pos_right k (Nat.pow_pos (by omega))
              omega
            have hgammaEq : gamma =
                ((qNext + p) + delta * (y + 2) - 1) * R + (R - delta) := by
              have h1 : startI + off' = (qNext + p) * R := by rw [Nat.add_mul]; omega
              have h2 : a + j0 * d = startI + delta * d := by
                have hj : j0 = i0 + delta := by omega
                rw [hj, Nat.add_mul, Nat.add_assoc]
              have h3 : delta * (d + 1) = delta * (y + 2) * R := by
                have hd1 : d + 1 = (y + 2) * R := by omega
                rw [hd1, Nat.mul_assoc]
              have h4 : delta * d + delta = delta * (y + 2) * R := by
                rw [<- Nat.mul_add_one, h3]
              have h5 : 1 <= qNext + p + delta * (y + 2) :=
                Nat.le_trans (Nat.mul_pos hdeltaPos (by omega)) (Nat.le_add_left _ _)
              have h6 : (qNext + p + delta * (y + 2) - 1) * R + R =
                  (qNext + p) * R + delta * (y + 2) * R := by
                have hadd1 : qNext + p + delta * (y + 2) - 1 + 1 = qNext + p + delta * (y + 2) :=
                  Nat.sub_add_cancel h5
                have hmul1 : (qNext + p + delta * (y + 2) - 1 + 1) * R =
                    ((qNext + p) + delta * (y + 2)) * R := congrArg (fun z => z * R) hadd1
                rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at hmul1
                exact hmul1
              have hgammaVal : gamma = startI + delta * d + off' := by
                dsimp only [gamma]
                rw [h2]
              omega
            have hgammaMod : gamma % R = R - delta := by
              rw [hgammaEq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have hgcdEq : Nat.gcd (R - delta) R = Nat.gcd delta R := by
              have h1 : Nat.gcd (R - delta) R = Nat.gcd (R - delta) delta := by
                have hadd : R = delta + (R - delta) := by omega
                have htmp : Nat.gcd (R - delta) (delta + (R - delta)) = Nat.gcd (R - delta) delta :=
                  Nat.gcd_add_self_right (R - delta) delta
                rw [<- hadd] at htmp
                exact htmp
              have h2 : Nat.gcd delta R = Nat.gcd delta (R - delta) := by
                have hadd : R = (R - delta) + delta := by omega
                have htmp : Nat.gcd delta ((R - delta) + delta) = Nat.gcd delta (R - delta) :=
                  Nat.gcd_add_self_right delta (R - delta)
                rw [<- hadd] at htmp
                exact htmp
              rw [h1, h2, Nat.gcd_comm]
            have hgcdLe : Nat.gcd (gamma % R) R <= delta := by
              rw [hgammaMod, hgcdEq]
              exact Nat.le_of_dvd hdeltaPos (Nat.gcd_dvd_left delta R)
            have hlem8 := lemma8_gcd_bound mu hr a0 hprol haper t f g n gamma ht hBlockJ
            have hmul : Nat.gcd (gamma % R) R * m ^ 2 < k * m ^ 2 :=
              Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt hgcdLe hdeltaLtK) (Nat.pow_pos (by omega))
            dsimp only [R] at hmul |-
            omega
        intro i0 j0 hi0 hj0 hne
        by_cases hlt : i0 < j0
        . exact hnotEq i0 j0 hlt hj0
        . exact Ne.symm (hnotEq j0 i0 (by omega) hi0)

/-! ## Section 5: Inline Lemma 9, Lemmas 10--12, Theorem 13, Classification, and Counterexamples -/

/-- Monotonicity of letter membership under `iterApply` via one-step expansion. -/
theorem mem_iterApply_succ_iff {m r : Nat} (mu : UniformMorphism m r) (n : Nat)
    (a b : Fin m) :
    Membership.mem (iterApply mu (n + 1) [a]) b <->
      Exists fun x : Fin m =>
        Membership.mem (iterApply mu n [a]) x /\ Membership.mem (applyWord mu [x]) b := by
  simp only [iterApply, applyWord, List.mem_flatMap]
  constructor
  . intro h
    cases h with
    | intro x hx =>
      exact Exists.intro x (And.intro hx.1 (by simpa [applyWord] using hx.2))
  . intro h
    cases h with
    | intro x hx =>
      exact Exists.intro x (And.intro hx.1 (by simpa [applyWord] using hx.2))

/-- Prolongability ensures `a0` persists in `mu^n(a)` for all larger exponents `n >= k`. -/
theorem mem_iterApply_mono_of_prolongable {m r : Nat} (mu : UniformMorphism m r) (hr : 0 < r)
    (a0 : Fin m) (hprol : IsProlongableOn mu hr a0) {a : Fin m} {k n : Nat} (hkn : k <= n)
    (hmem : Membership.mem (iterApply mu k [a]) a0) :
    Membership.mem (iterApply mu n [a]) a0 := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact hmem
  | succ n ih =>
    by_cases heq : k = n + 1
    . subst heq; exact hmem
    . rw [mem_iterApply_succ_iff]
      refine Exists.intro a0 (And.intro (ih (by omega)) ?_)
      simp only [applyWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_ofFn]
      exact Exists.intro (Fin.mk 0 hr) hprol

/-- Directed-walk reachability characterization of `iterApply mu n [a]`. -/
private def IsWalk {m r : Nat} (mu : UniformMorphism m r) (n : Nat) (v : Fin (n + 1) -> Fin m) : Prop :=
  forall t : Nat, (ht : t < n) ->
    Membership.mem (applyWord mu [v (Fin.mk t (by omega))]) (v (Fin.mk (t + 1) (by omega)))

private theorem mem_iterApply_iff_walk {m r : Nat} (mu : UniformMorphism m r) (n : Nat)
    (a b : Fin m) :
    Membership.mem (iterApply mu n [a]) b <->
      Exists fun v : Fin (n + 1) -> Fin m =>
        v (Fin.mk 0 (Nat.zero_lt_succ n)) = a /\ v (Fin.mk n (Nat.lt_succ_self n)) = b /\
        IsWalk mu n v := by
  induction n generalizing b with
  | zero =>
    constructor
    . intro h
      have hab : b = a := by simpa [iterApply] using h
      subst hab
      exact Exists.intro (fun _ => b) (And.intro rfl (And.intro rfl (fun t ht => by omega)))
    . intro h
      cases h with
      | intro v hv =>
        have hab : a = b := hv.1.symm.trans hv.2.1
        subst hab
        simp [iterApply]
  | succ n ih =>
    rw [mem_iterApply_succ_iff]
    constructor
    . intro h
      cases h with
      | intro x hx =>
        cases (ih x).mp hx.1 with
        | intro v hv =>
          let v' : Fin (n + 2) -> Fin m := fun i =>
            if hlt : i.val <= n then v (Fin.mk i.val (by omega)) else b
          refine Exists.intro v' (And.intro ?_ (And.intro ?_ ?_))
          . simp only [v', Nat.zero_le, dite_true]; exact hv.1
          . have hnot : Not (n + 1 <= n) := by omega
            simp only [v', hnot, dite_false]
          . intro t ht
            by_cases htn : t < n
            . have h1 : t <= n := by omega
              have h2 : t + 1 <= n := by omega
              simpa [v', h1, h2] using hv.2.2 t htn
            . have hteq : t = n := by omega
              subst t
              have h1 : n <= n := Nat.le_refl n
              have h2 : Not (n + 1 <= n) := by omega
              simpa [v', h1, h2, hv.2.1] using hx.2
    . intro h
      cases h with
      | intro v hv =>
        let v' : Fin (n + 1) -> Fin m := fun i => v (Fin.mk i.val (by omega))
        refine Exists.intro (v (Fin.mk n (by omega))) (And.intro ?_ ?_)
        . exact (ih _).mpr (Exists.intro v' (And.intro hv.1 (And.intro rfl
            (fun t ht => hv.2.2 t (by omega)))))
        . have hlast := hv.2.2 n (Nat.lt_succ_self n)
          simpa [hv.2.1] using hlast

/-- Loop-erasure bound: if `b` is reachable from `a` in `n` steps over `Fin m`, then `b` is
reachable in at most `m - 1` steps. -/
theorem mem_iterApply_short_walk {m r : Nat} (mu : UniformMorphism m r) (a b : Fin m) (n : Nat)
    (hmem : Membership.mem (iterApply mu n [a]) b) :
    Exists fun k => k <= m - 1 /\ Membership.mem (iterApply mu k [a]) b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hle : n <= m - 1
    . exact Exists.intro n (And.intro hle hmem)
    . have hmPos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
      have hgt : m < n + 1 := by omega
      cases (mem_iterApply_iff_walk mu n a b).mp hmem with
      | intro v hv =>
        have hlenFin : (List.finRange m).length = m := List.length_finRange
        let f : Fin ((List.finRange m).length + 1) -> Fin m :=
          fun i => v (Fin.mk i.val (by have := i.isLt; omega))
        cases pigeonhole_list (List.finRange m) f (fun i => List.mem_finRange (f i)) with
        | intro p hp =>
          cases hp with
          | intro q hpq =>
            have hqLeN : q.val <= n := by have := q.isLt; omega
            let d := q.val - p.val
            let n' := n - d
            have hn'Lt : n' < n := by omega
            let v' : Fin (n' + 1) -> Fin m := fun idx =>
              if hlt : idx.val <= p.val then v (Fin.mk idx.val (by omega))
              else v (Fin.mk (idx.val + d) (by omega))
            have hwalk' : IsWalk mu n' v' := by
              intro t ht
              by_cases htp : t < p.val
              . have h1 : t <= p.val := by omega
                have h2 : t + 1 <= p.val := by omega
                simpa [v', h1, h2] using hv.2.2 t (by omega)
              . by_cases hteq : t = p.val
                . subst hteq
                  have h1 : p.val <= p.val := Nat.le_refl _
                  have h2 : Not (p.val + 1 <= p.val) := by omega
                  have hpeq : v (Fin.mk p.val (by omega)) = v (Fin.mk q.val (by omega)) := hpq.2
                  have hqidx : p.val + 1 + d = q.val + 1 := by omega
                  have hstep := hv.2.2 q.val (by omega)
                  simpa [v', h1, h2, hpeq, hqidx] using hstep
                . have h1 : Not (t <= p.val) := by omega
                  have h2 : Not (t + 1 <= p.val) := by omega
                  have hidx : t + 1 + d = (t + d) + 1 := by omega
                  simpa [v', h1, h2, hidx] using hv.2.2 (t + d) (by omega)
            have hv'0 : v' (Fin.mk 0 (Nat.zero_lt_succ n')) = a := by
              simp only [v', Nat.zero_le, dite_true]; exact hv.1
            have hv'End : v' (Fin.mk n' (Nat.lt_succ_self n')) = b := by
              by_cases hnp : n' <= p.val
              . have hqN : q.val = n := by omega
                have hn'Eq : n' = p.val := by omega
                have hpeq : v (Fin.mk p.val (by omega)) = v (Fin.mk q.val (by omega)) := hpq.2
                simpa [v', hnp, hn'Eq, hpeq, hqN] using hv.2.1
              . have hadd : n' + d = n := by omega
                simpa [v', hnp, hadd] using hv.2.1
            have hmem' : Membership.mem (iterApply mu n' [a]) b :=
              (mem_iterApply_iff_walk mu n' a b).mpr (Exists.intro v' (And.intro hv'0 (And.intro hv'End hwalk')))
            exact ih n' hn'Lt hmem'

/-- Finite list of all words of length `len` over `Fin m`. -/
private def allWords (m : Nat) : Nat -> List (List (Fin m))
  | 0 => [[]]
  | len + 1 => (List.finRange m).flatMap (fun a => (allWords m len).map (fun u => a :: u))

private theorem mem_allWords {m : Nat} (u : List (Fin m)) :
    Membership.mem (allWords m u.length) u := by
  induction u with
  | nil => simp [allWords]
  | cons a as ih =>
    simp only [List.length_cons, allWords, List.mem_flatMap, List.mem_map]
    exact Exists.intro a (And.intro (List.mem_finRange a) (Exists.intro as (And.intro ih rfl)))

/-- **Inline Zero-Black-Box Lemma 9 (Garg 2021, Lemma 9 / Queffelec Prop. 5.2):**
When every letter of `Fin m` occurs in `w = mu^omega(a0)`, `w` is uniformly recurrent if and only
if `a0` occurs in `mu^(m - 1)(a)` for every letter `a : Fin m`. -/
theorem lemma9_uniformly_recurrent_iff {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r)
    (a0 : Fin m) (hprol : IsProlongableOn mu (by omega) a0)
    (hall : forall a : Fin m, Exists fun i => morphicWord mu hr a0 i = a) :
    IsUniformlyRecurrent (morphicWord mu hr a0) <->
      forall a : Fin m, Membership.mem (iterApply mu (m - 1) [a]) a0 := by
  let w := morphicWord mu hr a0
  constructor
  . intro hur a
    apply Classical.byContradiction
    intro hnot
    have hnever : forall n : Nat, Not (Membership.mem (iterApply mu n [a]) a0) := by
      intro n hmem
      cases mem_iterApply_short_walk mu a a0 n hmem with
      | intro k hk =>
        exact hnot (mem_iterApply_mono_of_prolongable mu (by omega) a0 hprol hk.1 hk.2)
    cases hall a with
    | intro idx hidx =>
      cases hur 1 with
      | intro b hb =>
        have ha0Fac : IsFactorOf [a0] w := Exists.intro 0 (by simp [factor, w, morphicWord_zero])
        have hsub := hb [a0] rfl ha0Fac (idx * r ^ b)
        cases (isSubwordOf_factor_iff [a0] w (idx * r ^ b) b).mp hsub with
        | intro p hp =>
          have hblt : b < r ^ b := lt_pow_self_of_ge_two hr b
          have hplt : p < r ^ b := by simp at hp; omega
          have hblk := morphicWord_iter_block mu hr a0 hprol b idx
          rw [hidx] at hblk
          have hwa0 : w (idx * r ^ b + p) = a0 := by
            have := congrArg List.head? hp.2
            simpa [factor] using this
          have hmem : Membership.mem (iterApply mu b [a]) a0 := by
            have hlt' : p < (factor w (idx * r ^ b) (r ^ b)).length := by
              rw [factor_length]; exact hplt
            have hget := factor_getElem w (idx * r ^ b) (r ^ b) p hlt'
            have hmemF : Membership.mem (factor w (idx * r ^ b) (r ^ b)) (w (idx * r ^ b + p)) := by
              rw [<- hget]
              exact List.getElem_mem hlt'
            rw [hwa0, hblk] at hmemF
            exact hmemF
          exact hnever b hmem
  . intro hreach len
    have hsingle : forall u : List (Fin m), IsFactorOf u w ->
        Exists fun K : Nat => forall i : Nat, IsSubwordOf u (factor w i (2 * r ^ (m - 1 + K))) := by
      intro u hu
      cases hu with
      | intro idx hidx =>
        let K := idx + u.length
        have hK : idx + u.length <= r ^ K := Nat.le_of_lt (lt_pow_self_of_ge_two hr K)
        have huInK : IsSubwordOf u (iterApply mu K [a0]) := by
          have hblk0 := morphicWord_iter_block mu hr a0 hprol K 0
          simp only [Nat.zero_mul, morphicWord_zero] at hblk0
          rw [<- hblk0]
          exact (isSubwordOf_factor_iff u w 0 (r ^ K)).mpr
            (Exists.intro idx (And.intro hK (by simpa using hidx)))
        refine Exists.intro K ?_
        intro i
        let M := r ^ (m - 1 + K)
        have hMpos : 0 < M := Nat.pow_pos (by omega)
        let q := (i + M - 1) / M
        have hqGe : i <= q * M := by
          have hdm := Nat.div_add_mod (i + M - 1) M
          have hlt := Nat.mod_lt (i + M - 1) hMpos
          rw [Nat.mul_comm] at hdm
          dsimp only [q]
          omega
        have hqEnd : q * M + M <= i + 2 * M := by
          have hdm := Nat.div_add_mod (i + M - 1) M
          rw [Nat.mul_comm] at hdm
          dsimp only [q]
          omega
        have hblkInWin : IsSubwordOf (factor w (q * M) M) (factor w i (2 * M)) := by
          rw [isSubwordOf_factor_iff]
          refine Exists.intro (q * M - i) (And.intro (by rw [factor_length]; omega) ?_)
          have heq : i + (q * M - i) = q * M := by omega
          rw [factor_length, heq]
        have hKInBlk : IsSubwordOf (iterApply mu K [a0]) (factor w (q * M) M) := by
          have hiter : factor w (q * M) M = iterApply mu K (iterApply mu (m - 1) [w q]) := by
            dsimp only [M]
            rw [morphicWord_iter_block mu hr a0 hprol (m - 1 + K) q, Nat.add_comm (m - 1) K]
            exact iterApply_add mu K (m - 1) [w q]
          rw [hiter]
          cases List.mem_iff_append.mp (hreach (w q)) with
          | intro pre hpre =>
            cases hpre with
            | intro suf hsuf =>
              rw [hsuf]
              have hsplit : pre ++ a0 :: suf = pre ++ [a0] ++ suf := by simp
              rw [hsplit, iterApply_append, iterApply_append]
              exact isSubwordOf_of_append _ _ _
        exact isSubwordOf_trans (isSubwordOf_trans huInK hKInBlk) hblkInWin
    have hlist : forall us : List (List (Fin m)),
        Exists fun b : Nat =>
          forall u, Membership.mem us u -> IsFactorOf u w ->
            forall i, IsSubwordOf u (factor w i b) := by
      intro us
      induction us with
      | nil => exact Exists.intro 0 (fun _ h => by cases h)
      | cons u us ih =>
        cases ih with
        | intro bRest hbRest =>
          by_cases huf : IsFactorOf u w
          . cases hsingle u huf with
            | intro K hK =>
              let bU := 2 * r ^ (m - 1 + K)
              let b := Nat.max bU bRest
              refine Exists.intro b ?_
              intro v hv hvf i
              have hsubPrefix : forall b0, b0 <= b -> IsSubwordOf (factor w i b0) (factor w i b) := by
                intro b0 hb0
                rw [isSubwordOf_factor_iff]
                refine Exists.intro 0 (And.intro (by rw [factor_length]; omega) ?_)
                simp [factor_length]
              cases List.mem_cons.mp hv with
              | inl heq =>
                subst heq
                exact isSubwordOf_trans (hK i) (hsubPrefix bU (Nat.le_max_left bU bRest))
              | inr hmem =>
                exact isSubwordOf_trans (hbRest v hmem hvf i) (hsubPrefix bRest (Nat.le_max_right bU bRest))
          . refine Exists.intro bRest ?_
            intro v hv hvf i
            cases List.mem_cons.mp hv with
            | inl heq => subst heq; exact absurd hvf huf
            | inr hmem => exact hbRest v hmem hvf i
    cases hlist (allWords m len) with
    | intro b hb =>
      refine Exists.intro b ?_
      intro u hulen huf i
      have hmem : Membership.mem (allWords m len) u := by rw [<- hulen]; exact mem_allWords u
      exact hb u hmem huf i

/-- A minimal eventual period of an infinite word `w`. -/
def IsMinimalEventualPeriod {alpha : Type} (w : Nat -> alpha) (l : Nat) : Prop :=
  (Exists fun start => HasPeriodFrom w l start) /\
  forall p, (Exists fun start => HasPeriodFrom w p start) -> l <= p

/-- A minimal strict period of an infinite word `w`. -/
def IsMinimalStrictPeriod {alpha : Type} (w : Nat -> alpha) (l : Nat) : Prop :=
  IsPeriodicWith w l /\ forall p, IsPeriodicWith w p -> l <= p

/-- **Lemma 10 (Garg 2021, Lemma 10):**
If `w = mu^omega(a0)` is generated by an injective `r`-uniform morphism (`r >= 2`) and `l` is
its minimal eventual period, then `r` does not divide `l`. -/
theorem lemma10_period_not_div_r {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r)
    (hinj : IsInjectiveMorphism mu) (a0 : Fin m)
    (hprol : IsProlongableOn mu (by omega) a0) (l : Nat)
    (hmin : IsMinimalEventualPeriod (morphicWord mu hr a0) l) :
    Not (Dvd.dvd r l) := by
  let w := morphicWord mu hr a0
  intro hdiv
  cases hdiv with
  | intro k hk =>
    cases hmin.1 with
    | intro start hper =>
      have hkPos : 0 < k := by
        cases k with
        | zero => simp at hk; have := hper.1; omega
        | succ _ => omega
      let N := (start + r - 1) / r
      have hNge : start <= N * r := by
        have hdm := Nat.div_add_mod (start + r - 1) r
        have hlt := Nat.mod_lt (start + r - 1) (Nat.lt_of_lt_of_le (by omega : 0 < 2) hr)
        rw [Nat.mul_comm] at hdm
        dsimp only [N]
        omega
      have hperK : HasPeriodFrom w k N := by
        refine And.intro hkPos ?_
        intro i hi
        apply hinj
        intro t
        have h1 := morphicWord_step mu hr a0 hprol (i + k) t.val t.isLt
        have h2 := morphicWord_step mu hr a0 hprol i t.val t.isLt
        rw [<- h1, <- h2]
        have hidx : (i + k) * r + t.val = (i * r + t.val) + l := by
          rw [Nat.add_mul, hk, Nat.mul_comm r k]
          omega
        rw [hidx]
        apply hper.2
        have : N * r <= i * r := Nat.mul_le_mul_right r hi
        omega
      have hle := hmin.2 k (Exists.intro N hperK)
      have hkl : k < r * k := by
        have : 2 * k <= r * k := Nat.mul_le_mul_right k hr
        omega
      omega

/-- **Lemma 11 (Garg 2021, Lemma 11):**
Every eventually periodic, recurrent infinite word is strictly periodic (with the same period). -/
theorem lemma11_eventually_periodic_recurrent_is_periodic {alpha : Type} {w : Nat -> alpha}
    (hrec : IsRecurrent w) {l start : Nat} (hper : HasPeriodFrom w l start) :
    IsPeriodicWith w l := by
  induction start with
  | zero => exact hper
  | succ s ih =>
    apply ih
    refine And.intro hper.1 ?_
    intro i hi
    by_cases heq : i = s
    . subst i
      have hfac : IsFactorOf (factor w s (l + 1)) w :=
        Exists.intro s (by rw [factor_length])
      cases hrec (factor w s (l + 1)) hfac (s + 1) with
      | intro j hj =>
        have hlen : (factor w s (l + 1)).length = l + 1 := factor_length w s (l + 1)
        rw [hlen] at hj
        have h0 := (factor_eq_iff w j s (l + 1)).mp hj.2 0 (by omega)
        have hl := (factor_eq_iff w j s (l + 1)).mp hj.2 l (by omega)
        have hperJ := hper.2 j hj.1
        simp only [Nat.add_zero] at h0
        rw [<- hl, hperJ, h0]
    . exact hper.2 i (by omega)

/-- A nonempty finite word `t` is primitive if it equals none of its non-trivial cyclic rotations. -/
def IsPrimitive {alpha : Type} (t : List alpha) : Prop :=
  0 < t.length /\ forall i, 0 < i -> i < t.length -> Ne (t.drop i ++ t.take i) t

/-- **Lemma 12 (Garg 2021, Lemma 12):**
The minimal repeating unit `factor w 0 l` of a periodic word `w` is primitive. -/
theorem lemma12_minimal_repeating_unit_primitive {alpha : Type} {w : Nat -> alpha} {l : Nat}
    (hmin : IsMinimalStrictPeriod w l) :
    IsPrimitive (factor w 0 l) := by
  refine And.intro (by rw [factor_length]; exact hmin.1.1) ?_
  intro i hi0 hilt hrot
  rw [factor_length] at hilt
  have hperI : IsPeriodicWith w i := by
    refine And.intro hi0 ?_
    intro n _
    let k := n % l
    have hk : k < l := Nat.mod_lt n hmin.1.1
    have hget : (factor w 0 l)[k]'(by rw [factor_length]; exact hk) =
        ((factor w 0 l).drop i ++ (factor w 0 l).take i)[k]'(by simp [factor_length]; omega) := by
      simp [hrot]
    rw [factor_getElem, Nat.zero_add] at hget
    have hrotVal : ((factor w 0 l).drop i ++ (factor w 0 l).take i)[k]'(by simp [factor_length]; omega) =
        w ((k + i) % l) := by
      by_cases hki : k < l - i
      . have h1 : k < ((factor w 0 l).drop i).length := by simp [factor_length]; omega
        rw [List.getElem_append_left h1, List.getElem_drop, factor_getElem]
        have hmod : (k + i) % l = i + k := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [hmod, Nat.zero_add]
      . have h1 : ((factor w 0 l).drop i).length <= k := by simp [factor_length]; omega
        rw [List.getElem_append_right h1, List.getElem_take, factor_getElem]
        simp only [List.length_drop, factor_length, Nat.zero_add]
        have hmod : (k + i) % l = k - (l - i) := by
          have hadd : k + i = (k - (l - i)) + l := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
    rw [hrotVal] at hget
    rw [isPeriodicWith_mod hmin.1 (n + i), isPeriodicWith_mod hmin.1 n]
    have hmodEq : (n + i) % l = (k + i) % l := by
      dsimp only [k]
      rw [Nat.add_mod n i l, Nat.add_mod (n % l) i l, Nat.mod_mod]
    rw [hmodEq]
    exact hget.symm
  have hle := hmin.2 i hperI
  omega

/-- Equal length-`l` factors of a word with minimal strict period `l` must start at congruent indices
modulo `l`. -/
theorem minimal_period_shift_eq_mod {alpha : Type} {w : Nat -> alpha} {l a b : Nat}
    (hmin : IsMinimalStrictPeriod w l) (hfac : factor w a l = factor w b l) :
    a % l = b % l := by
  apply Classical.byContradiction
  intro hne
  have haux : forall x y, factor w x l = factor w y l -> x % l < y % l -> False := by
    intro x y hxy hlt
    let i := y % l - x % l
    have hi0 : 0 < i := by omega
    have hilt : i < l := by have := Nat.mod_lt y hmin.1.1; omega
    have hperI : IsPeriodicWith w i := by
      refine And.intro hi0 ?_
      intro n _
      let s := (n + l - x % l) % l
      have hsLt : s < l := Nat.mod_lt _ hmin.1.1
      have hxs : (x + s) % l = n % l := by
        have h1 : x % l + s = (x % l + (n + l - x % l) % l) := rfl
        have hmod : (x % l + (n + l - x % l)) % l = n % l := by
          have hxLt : x % l < l := Nat.mod_lt x hmin.1.1
          have hadd : x % l + (n + l - x % l) = n + l := by omega
          rw [hadd, Nat.add_mod_right]
        rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
        simpa [s] using hmod
      have hys : (y + s) % l = (n + i) % l := by
        have hxLt : x % l < l := Nat.mod_lt x hmin.1.1
        have hyLt : y % l < l := Nat.mod_lt y hmin.1.1
        have hmod : (y % l + (n + l - x % l)) % l = (n + i) % l := by
          have hadd : y % l + (n + l - x % l) = (n + i) + l := by omega
          rw [hadd, Nat.add_mod_right]
        rw [Nat.add_mod, Nat.mod_mod, <- Nat.add_mod]
        simpa [s] using hmod
      have heq := (factor_eq_iff w x y l).mp hxy s hsLt
      rw [isPeriodicWith_mod hmin.1 (x + s), isPeriodicWith_mod hmin.1 (y + s), hxs, hys] at heq
      rw [isPeriodicWith_mod hmin.1 (n + i), isPeriodicWith_mod hmin.1 n]
      exact heq.symm
    have hle := hmin.2 i hperI
    omega
  by_cases hlt : a % l < b % l
  . exact haux a b hfac hlt
  . exact haux b a hfac.symm (by omega)

/-- **Theorem 13 (Part 1, Coprimality):**
For a strictly periodic word generated by an injective `r`-uniform morphism (`r >= 2`),
the minimal strict period `l` is coprime to `r`. -/
theorem theorem13_coprime {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r)
    (hinj : IsInjectiveMorphism mu) (a0 : Fin m)
    (hprol : IsProlongableOn mu (by omega) a0) (l : Nat)
    (hmin : IsMinimalStrictPeriod (morphicWord mu hr a0) l) :
    Nat.Coprime l r := by
  let w := morphicWord mu hr a0
  let g := Nat.gcd l r
  have hgPos : 0 < g := Nat.gcd_pos_of_pos_left r hmin.1.1
  have hgDivL : Dvd.dvd g l := Nat.gcd_dvd_left l r
  have hgDivR : Dvd.dvd g r := Nat.gcd_dvd_right l r
  cases hgDivL with
  | intro l' hl' =>
    cases hgDivR with
    | intro r' hr' =>
      have hl'Pos : 0 < l' := by
        cases l' with
        | zero => simp at hl'; have := hmin.1.1; omega
        | succ _ => omega
      have hperL' : IsPeriodicWith w l' := by
        refine And.intro hl'Pos ?_
        intro i _
        apply hinj
        intro t
        have h1 := morphicWord_step mu hr a0 hprol (i + l') t.val t.isLt
        have h2 := morphicWord_step mu hr a0 hprol i t.val t.isLt
        rw [<- h1, <- h2]
        have hidx : (i + l') * r + t.val = (i * r + t.val) + r' * l := by
          have hmul : l' * r = r' * l := by
            rw [hl', hr']
            calc
              l' * (g * r') = l' * (r' * g) := by rw [Nat.mul_comm g r']
              _ = (l' * r') * g := by rw [<- Nat.mul_assoc]
              _ = (r' * l') * g := by rw [Nat.mul_comm l' r']
              _ = r' * (l' * g) := by rw [Nat.mul_assoc]
              _ = r' * (g * l') := by rw [Nat.mul_comm l' g]
          rw [Nat.add_mul, hmul]
          omega
        rw [hidx, isPeriodicWith_add_mul hmin.1]
      have hle := hmin.2 l' hperL'
      have hg1 : g = 1 := by
        have : l <= l' := hle
        rw [hl'] at this
        have h1 : 1 * l' <= l' := by omega
        by_cases hg2 : 2 <= g
        . have : 2 * l' <= g * l' := Nat.mul_le_mul_right l' hg2
          omega
        . omega
      exact hg1

/-- **Theorem 13 (Garg 2021, Theorem 13, unified `r^k >= l` proof):**
For any strictly periodic word `w` generated by an injective `r`-uniform morphism (`r >= 2`),
its minimal repeating unit `factor w 0 l` has pairwise distinct letters. -/
theorem theorem13_periodic_distinct_letters {m r : Nat} (mu : UniformMorphism m r) (hr : 2 <= r)
    (hinj : IsInjectiveMorphism mu) (a0 : Fin m)
    (hprol : IsProlongableOn mu (by omega) a0) (l : Nat)
    (hmin : IsMinimalStrictPeriod (morphicWord mu hr a0) l) :
    forall i j, i < l -> j < l -> morphicWord mu hr a0 i = morphicWord mu hr a0 j -> i = j := by
  let w := morphicWord mu hr a0
  have hcop : Nat.Coprime l r := theorem13_coprime mu hr hinj a0 hprol l hmin
  have hcopPow : Nat.Coprime l (r ^ l) := Nat.Coprime.pow_right l hcop
  have hlLe : l <= r ^ l := Nat.le_of_lt (lt_pow_self_of_ge_two hr l)
  intro i j hi hj hij
  have haux : forall a b, a < b -> b < l -> w a = w b -> False := by
    intro a b hab hbl hwa
    have hblk : factor w (a * r ^ l) (r ^ l) = factor w (b * r ^ l) (r ^ l) := by
      dsimp only [w] at hwa |-
      rw [morphicWord_iter_block mu hr a0 hprol l a, morphicWord_iter_block mu hr a0 hprol l b, hwa]
    have hfac : factor w (a * r ^ l) l = factor w (b * r ^ l) l := by
      rw [<- factor_take w (a * r ^ l) (r ^ l) l hlLe,
        <- factor_take w (b * r ^ l) (r ^ l) l hlLe, hblk]
    have hmod := minimal_period_shift_eq_mod hmin hfac
    have hdvd : Dvd.dvd l ((b - a) * r ^ l) := by
      have h1 : (a * r ^ l) + (b - a) * r ^ l = b * r ^ l := by
        rw [<- Nat.add_mul]; congr 1; omega
      have h2 : ((a * r ^ l) + (b - a) * r ^ l) % l = (a * r ^ l) % l := by
        rw [h1, hmod]
      have h3 : ((a * r ^ l) % l + ((b - a) * r ^ l) % l) % l = (a * r ^ l) % l := by
        rw [<- Nat.add_mod, h2]
      have hlt1 : (a * r ^ l) % l < l := Nat.mod_lt _ hmin.1.1
      have hlt2 : ((b - a) * r ^ l) % l < l := Nat.mod_lt _ hmin.1.1
      have hzero : ((b - a) * r ^ l) % l = 0 := by
        by_cases hsum : (a * r ^ l) % l + ((b - a) * r ^ l) % l < l
        . rw [Nat.mod_eq_of_lt hsum] at h3; omega
        . have hsub : (a * r ^ l) % l + ((b - a) * r ^ l) % l =
              ((a * r ^ l) % l + ((b - a) * r ^ l) % l - l) + l := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3
          omega
      exact Nat.dvd_of_mod_eq_zero hzero
    have hdvdDiff : Dvd.dvd l (b - a) := Nat.Coprime.dvd_of_dvd_mul_right hcopPow hdvd
    have hle := Nat.le_of_dvd (by omega) hdvdDiff
    omega
  by_cases hlt : i < j
  . exact absurd hij (fun h => haux i j hlt hj h)
  . by_cases hgt : j < i
    . exact absurd hij.symm (fun h => haux j i hgt hi h)
    . omega

/-- Cyclic `r`-uniform morphism on `Fin l` generating `(0, 1, ..., l - 1)^omega` when `Coprime l r`. -/
def cyclicUniformMorphism (l r : Nat) (hl : 0 < l) : UniformMorphism l r where
  img a t := Fin.mk ((a.val * r + t.val) % l) (Nat.mod_lt _ hl)

/-- **Theorem 13 Converse (Garg 2021, Section 2):**
Whenever `l >= 1`, `r >= 2`, and `Nat.Coprime l r`, the periodic word `(0, 1, ..., l - 1)^omega`
is generated by an injective, prolongable `r`-uniform morphism on `Fin l` with minimal strict
period `l` and pairwise distinct letters in its repeating unit. -/
theorem theorem13_converse (l r : Nat) (hl : 0 < l) (hr : 2 <= r) (hcop : Nat.Coprime l r) :
    let mu := cyclicUniformMorphism l r hl
    let a0 : Fin l := Fin.mk 0 hl
    IsProlongableOn mu (by omega) a0 /\
    IsInjectiveMorphism mu /\
    (forall n, morphicWord mu hr a0 n = Fin.mk (n % l) (Nat.mod_lt n hl)) /\
    IsMinimalStrictPeriod (morphicWord mu hr a0) l := by
  let mu := cyclicUniformMorphism l r hl
  let a0 : Fin l := Fin.mk 0 hl
  have hprol : IsProlongableOn mu (by omega) a0 := by
    apply Fin.ext
    simp [mu, cyclicUniformMorphism, a0]
  have hinj : IsInjectiveMorphism mu := by
    intro a b hab
    have h0 := congrArg Fin.val (hab (Fin.mk 0 (by omega)))
    simp only [mu, cyclicUniformMorphism, Nat.add_zero] at h0
    have haux : forall x y : Fin l, x.val < y.val -> (x.val * r) % l = (y.val * r) % l -> False := by
      intro x y hxy hmod
      have h1 : x.val * r + (y.val - x.val) * r = y.val * r := by
        rw [<- Nat.add_mul]; congr 1; omega
      have h2 : (x.val * r + (y.val - x.val) * r) % l = (x.val * r) % l := by rw [h1, hmod]
      have h3 : ((x.val * r) % l + ((y.val - x.val) * r) % l) % l = (x.val * r) % l := by
        rw [<- Nat.add_mod, h2]
      have hlt1 : (x.val * r) % l < l := Nat.mod_lt _ hl
      have hlt2 : ((y.val - x.val) * r) % l < l := Nat.mod_lt _ hl
      have hzero : ((y.val - x.val) * r) % l = 0 := by
        by_cases hsum : (x.val * r) % l + ((y.val - x.val) * r) % l < l
        . rw [Nat.mod_eq_of_lt hsum] at h3; omega
        . have hsub : (x.val * r) % l + ((y.val - x.val) * r) % l =
              ((x.val * r) % l + ((y.val - x.val) * r) % l - l) + l := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h3; omega
      have hdvd : Dvd.dvd l (y.val - x.val) :=
        Nat.Coprime.dvd_of_dvd_mul_right hcop (Nat.dvd_of_mod_eq_zero hzero)
      have hle := Nat.le_of_dvd (by omega) hdvd
      have := y.isLt
      omega
    by_cases hlt : a.val < b.val
    . exact absurd h0 (haux a b hlt)
    . by_cases hgt : b.val < a.val
      . exact absurd h0.symm (haux b a hgt)
      . exact Fin.ext (by omega)
  have hval : forall n, morphicWord mu hr a0 n = Fin.mk (n % l) (Nat.mod_lt n hl) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn0 : n = 0
      . subst hn0; apply Fin.ext; simp [morphicWord_zero, a0]
      . have hqLt : n / r < n := Nat.div_lt_self (by omega) (by omega)
        have hdm : (n / r) * r + n % r = n := by
          have := Nat.div_add_mod n r
          rw [Nat.mul_comm] at this; exact this
        rw [<- hdm, morphicWord_step mu hr a0 hprol (n / r) (n % r) (Nat.mod_lt n (by omega)),
          ih (n / r) hqLt]
        apply Fin.ext
        simp only [mu, cyclicUniformMorphism]
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, <- Nat.mul_mod, <- Nat.add_mod, hdm]
  have hmin : IsMinimalStrictPeriod (morphicWord mu hr a0) l := by
    refine And.intro (And.intro hl ?_) ?_
    . intro i _
      rw [hval (i + l), hval i]
      apply Fin.ext
      exact Nat.add_mod_right i l
    . intro p hp
      apply Classical.byContradiction
      intro hlt
      have h0 := hp.2 0 (Nat.zero_le 0)
      rw [Nat.zero_add, hval p, hval 0] at h0
      have hv := congrArg Fin.val h0
      simp only [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : p < l)] at hv
      have := hp.1
      omega
  exact And.intro hprol (And.intro hinj (And.intro hval hmin))

/-- Concrete Section 2 converse example: `(0, 1, 2, 3)^omega` via the `5`-uniform injective
morphism `0 -> 01230, 1 -> 12301, 2 -> 23012, 3 -> 30123`. -/
theorem example_0123_converse :
    let mu := cyclicUniformMorphism 4 5 (by omega)
    IsInjectiveMorphism mu /\
    IsMinimalStrictPeriod (morphicWord mu (by omega) (Fin.mk 0 (by omega))) 4 /\
    applyWord mu [Fin.mk 0 (by omega)] =
      [Fin.mk 0 (by omega), Fin.mk 1 (by omega), Fin.mk 2 (by omega),
       Fin.mk 3 (by omega), Fin.mk 0 (by omega)] := by
  have hconv := theorem13_converse 4 5 (by omega) (by omega) (by decide)
  refine And.intro hconv.2.1 (And.intro hconv.2.2.2 ?_)
  decide

/-- **Repaired Injective Uniform Morphism Classification (Section 2):**
Every *uniformly recurrent* word `w = mu^omega(a0)` generated by an injective `r`-uniform morphism
(`r >= 2`) is EITHER aperiodic (and satisfies Theorem 5's linear antipower bound) OR strictly
periodic with minimal period `l` coprime to `r` whose repeating unit has pairwise distinct letters. -/
theorem injective_uniform_morphic_classification {m r : Nat}
    (mu : UniformMorphism m r) (hr : 2 <= r) (hinj : IsInjectiveMorphism mu)
    (a0 : Fin m) (hprol : IsProlongableOn mu (by omega) a0)
    (hur : IsUniformlyRecurrent (morphicWord mu hr a0)) :
    (IsAperiodic (morphicWord mu hr a0) /\
      Exists fun c : Nat => 0 < c /\
        forall k a : Nat, 1 <= k ->
          Exists fun d : Nat => d <= c * k /\ IsKAntipowerAt (morphicWord mu hr a0) a k d) \/
    (Exists fun l : Nat =>
      IsMinimalStrictPeriod (morphicWord mu hr a0) l /\
      Nat.Coprime l r /\
      forall i j, i < l -> j < l -> morphicWord mu hr a0 i = morphicWord mu hr a0 j -> i = j) := by
  let w := morphicWord mu hr a0
  by_cases haper : IsAperiodic w
  . exact Or.inl (And.intro haper
      (theorem5_uniform_morphic_linear_antipowers mu hr a0 hprol haper hur))
  . apply Or.inr
    have hev : IsEventuallyPeriodic w := by
      apply Classical.byContradiction
      intro hnot; exact haper hnot
    have hrec : IsRecurrent w := isRecurrent_of_isUniformlyRecurrent hur
    have hperEx : Exists fun p => IsPeriodicWith w p := by
      cases hev with
      | intro p hp =>
        cases hp with
        | intro start hps =>
          exact Exists.intro p (lemma11_eventually_periodic_recurrent_is_periodic hrec hps)
    cases exists_min_nat (fun p => IsPeriodicWith w p) hperEx with
    | intro l hl =>
      have hmin : IsMinimalStrictPeriod w l :=
        And.intro hl.1 (fun p hp => by
          apply Classical.byContradiction
          intro hlt
          exact hl.2 p (by omega) hp)
      exact Exists.intro l (And.intro hmin
        (And.intro (theorem13_coprime mu hr hinj a0 hprol l hmin)
          (theorem13_periodic_distinct_letters mu hr hinj a0 hprol l hmin)))

/-- Counterexample A (`0 -> 01, 1 -> 12, 2 -> 21`): strictly injective, prolongable `2`-uniform
morphism whose fixed point is aperiodic yet not recurrent (refuting the unguarded Section 2
remark claiming non-periodic injective uniform morphic words are automatically uniformly recurrent). -/
def muCeA : UniformMorphism 3 2 where
  img a t :=
    match a.val, t.val with
    | 0, 0 => Fin.mk 0 (by omega)
    | 0, _ => Fin.mk 1 (by omega)
    | 1, 0 => Fin.mk 1 (by omega)
    | 1, _ => Fin.mk 2 (by omega)
    | _, 0 => Fin.mk 2 (by omega)
    | _, _ => Fin.mk 1 (by omega)

/-- `muCeA` is prolongable, injective, generates an aperiodic word, and is not recurrent
(hence not uniformly recurrent). -/
theorem counterexample_muCeA :
    let a0 : Fin 3 := Fin.mk 0 (by omega)
    let w := morphicWord muCeA (by omega) a0
    IsProlongableOn muCeA (by omega) a0 /\
    IsInjectiveMorphism muCeA /\
    IsAperiodic w /\
    Not (IsRecurrent w) /\
    Not (IsUniformlyRecurrent w) := by
  let a0 : Fin 3 := Fin.mk 0 (by omega)
  let w := morphicWord muCeA (by omega) a0
  have hprol : IsProlongableOn muCeA (by omega) a0 := rfl
  have hinj : IsInjectiveMorphism muCeA := by
    intro a b hab
    match a, b with
    | Fin.mk 0 _, Fin.mk 0 _ => rfl
    | Fin.mk 0 _, Fin.mk 1 _ =>
      have h0 := congrArg Fin.val (hab (Fin.mk 0 (by omega)))
      simp [muCeA] at h0
    | Fin.mk 0 _, Fin.mk 2 _ =>
      have h0 := congrArg Fin.val (hab (Fin.mk 0 (by omega)))
      simp [muCeA] at h0
    | Fin.mk 1 _, Fin.mk 0 _ =>
      have h0 := congrArg Fin.val (hab (Fin.mk 0 (by omega)))
      simp [muCeA] at h0
    | Fin.mk 1 _, Fin.mk 1 _ => rfl
    | Fin.mk 1 _, Fin.mk 2 _ =>
      have h0 := congrArg Fin.val (hab (Fin.mk 0 (by omega)))
      simp [muCeA] at h0
    | Fin.mk 2 _, Fin.mk 0 _ =>
      have h0 := congrArg Fin.val (hab (Fin.mk 0 (by omega)))
      simp [muCeA] at h0
    | Fin.mk 2 _, Fin.mk 1 _ =>
      have h0 := congrArg Fin.val (hab (Fin.mk 0 (by omega)))
      simp [muCeA] at h0
    | Fin.mk 2 _, Fin.mk 2 _ => rfl
  have hposNe0 : forall n, 1 <= n -> Ne (w n) a0 := by
    intro n hn
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hdm : (n / 2) * 2 + n % 2 = n := by
        have := Nat.div_add_mod n 2; rw [Nat.mul_comm] at this; exact this
      have hstep := morphicWord_step muCeA (by omega) a0 hprol (n / 2) (n % 2) (Nat.mod_lt n (by omega))
      rw [hdm] at hstep
      by_cases h1 : n = 1
      . subst h1
        have hstep1 : w 1 = Fin.mk 1 (by omega) := by
          simpa [w, morphicWord_zero, a0, muCeA] using hstep
        rw [hstep1]; decide
      . have hqPos : 1 <= n / 2 := by omega
        have hqLt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
        have hqNe := ih (n / 2) hqLt hqPos
        change Ne (w n) a0
        rw [show w n = muCeA.img (w (n / 2)) (Fin.mk (n % 2) (Nat.mod_lt n (by omega))) from hstep]
        cases Nat.mod_two_eq_zero_or_one n with
        | inl hrem =>
          have hfin : (Fin.mk (n % 2) (Nat.mod_lt n (by omega)) : Fin 2) = Fin.mk 0 (by omega) := Fin.ext hrem
          rw [hfin]
          match hval : w (n / 2) with
          | Fin.mk 0 _ => exact absurd hval hqNe
          | Fin.mk 1 _ => intro h; have := congrArg Fin.val h; simp [muCeA, a0] at this
          | Fin.mk 2 _ => intro h; have := congrArg Fin.val h; simp [muCeA, a0] at this
        | inr hrem =>
          have hfin : (Fin.mk (n % 2) (Nat.mod_lt n (by omega)) : Fin 2) = Fin.mk 1 (by omega) := Fin.ext hrem
          rw [hfin]
          match hval : w (n / 2) with
          | Fin.mk 0 _ => exact absurd hval hqNe
          | Fin.mk 1 _ => intro h; have := congrArg Fin.val h; simp [muCeA, a0] at this
          | Fin.mk 2 _ => intro h; have := congrArg Fin.val h; simp [muCeA, a0] at this
  have hnotRec : Not (IsRecurrent w) := by
    intro hrec
    have hfac0 : IsFactorOf [a0] w := Exists.intro 0 (by simp [factor, w, morphicWord_zero])
    cases hrec [a0] hfac0 1 with
    | intro i hi =>
      have hwi : w i = a0 := by
        have := congrArg List.head? hi.2
        simpa [factor] using this
      exact hposNe0 i hi.1 hwi
  let flip : Fin 3 -> Fin 3 := fun x =>
    if x.val = 1 then Fin.mk 2 (by omega) else Fin.mk 1 (by omega)
  have hflipInv : forall x : Fin 3, Ne x a0 -> flip (flip x) = x /\ Ne (flip x) x := by
    intro x hx
    match x with
    | Fin.mk 0 _ => exact absurd rfl hx
    | Fin.mk 1 _ => exact And.intro rfl (fun h => by have := congrArg Fin.val h; simp [flip] at this)
    | Fin.mk 2 _ => exact And.intro rfl (fun h => by have := congrArg Fin.val h; simp [flip] at this)
  have hstepEven : forall k, 1 <= k -> w (2 * k) = w k := by
    intro k hk
    have hstep := morphicWord_step muCeA (by omega) a0 hprol k 0 (by omega)
    have hidx : k * 2 + 0 = 2 * k := by omega
    rw [hidx] at hstep
    have hne := hposNe0 k hk
    change w (2 * k) = w k
    rw [show w (2 * k) = muCeA.img (w k) (Fin.mk 0 (by omega)) from hstep]
    match hval : w k with
    | Fin.mk 0 _ => exact absurd hval hne
    | Fin.mk 1 _ => rfl
    | Fin.mk 2 _ => rfl
  have hstepOdd : forall k, 1 <= k -> w (2 * k + 1) = flip (w k) := by
    intro k hk
    have hstep := morphicWord_step muCeA (by omega) a0 hprol k 1 (by omega)
    have hidx : k * 2 + 1 = 2 * k + 1 := by omega
    rw [hidx] at hstep
    have hne := hposNe0 k hk
    change w (2 * k + 1) = flip (w k)
    rw [show w (2 * k + 1) = muCeA.img (w k) (Fin.mk 1 (by omega)) from hstep]
    match hval : w k with
    | Fin.mk 0 _ => exact absurd hval hne
    | Fin.mk 1 _ => rfl
    | Fin.mk 2 _ => rfl
  have haper : IsAperiodic w := by
    intro hev
    cases exists_min_nat (fun l => Exists fun start => HasPeriodFrom w l start) hev with
    | intro l hl =>
      have hmin : IsMinimalEventualPeriod w l :=
        And.intro hl.1 (fun p hp => by
          apply Classical.byContradiction
          intro hlt
          exact hl.2 p (by omega) hp)
      have hnotDiv2 := lemma10_period_not_div_r muCeA (by omega) hinj a0 hprol l hmin
      have hlOdd : l % 2 = 1 := by
        have : Ne (l % 2) 0 := fun hz => hnotDiv2 (Nat.dvd_of_mod_eq_zero hz)
        omega
      cases hmin.1 with
      | intro start hper =>
        let q := l / 2
        have hlEq : l = 2 * q + 1 := by omega
        have hconst : forall m0, start + 1 <= m0 -> w (m0 + q) = w (m0 + q + 1) := by
          intro m0 hm0
          have hmPos : 1 <= m0 := by omega
          have h1 : w (2 * m0 + l) = w (2 * m0) := hper.2 (2 * m0) (by omega)
          have h2 : w (2 * m0 + 1 + l) = w (2 * m0 + 1) := hper.2 (2 * m0 + 1) (by omega)
          have hi1 : 2 * m0 + l = 2 * (m0 + q) + 1 := by omega
          have hi2 : 2 * m0 + 1 + l = 2 * (m0 + q + 1) := by omega
          rw [hi1, hstepOdd (m0 + q) (by omega), hstepEven m0 hmPos] at h1
          rw [hi2, hstepEven (m0 + q + 1) (by omega), hstepOdd m0 hmPos] at h2
          have hflip1 : flip (w (m0 + q)) = w m0 := h1
          have hinv1 := (hflipInv (w (m0 + q)) (hposNe0 (m0 + q) (by omega))).1
          have hwm : w (m0 + q) = flip (w m0) := by rw [<- hflip1, hinv1]
          rw [hwm, <- h2]
        let K := start + 1 + q
        have hKpos : 1 <= K := by omega
        have hm0ge : start + 1 <= 2 * K - q := by omega
        have hceq := hconst (2 * K - q) hm0ge
        have hi1 : 2 * K - q + q = 2 * K := by omega
        rw [hi1, hstepEven K hKpos, hstepOdd K hKpos] at hceq
        exact (hflipInv (w K) (hposNe0 K hKpos)).2 hceq.symm
  exact And.intro hprol (And.intro hinj (And.intro haper
    (And.intro hnotRec (fun hur => hnotRec (isRecurrent_of_isUniformlyRecurrent hur)))))

/-- Counterexample B (`0 -> 01, 1 -> 11`): strictly injective, prolongable `2`-uniform morphism
generating `0 1^omega`, which is eventually periodic, not strictly periodic, not recurrent,
and has no `2`-antipower starting at index `1`. -/
def muCeB : UniformMorphism 2 2 where
  img a t :=
    match a.val, t.val with
    | 0, 0 => Fin.mk 0 (by omega)
    | _, _ => Fin.mk 1 (by omega)

/-- `muCeB` generates `0 1^omega`, failing strict periodicity, recurrence, and `2`-antipowers at `1`. -/
theorem counterexample_muCeB :
    let a0 : Fin 2 := Fin.mk 0 (by omega)
    let w := morphicWord muCeB (by omega) a0
    IsProlongableOn muCeB (by omega) a0 /\
    IsInjectiveMorphism muCeB /\
    IsEventuallyPeriodic w /\
    Not (IsPeriodic w) /\
    Not (IsRecurrent w) /\
    Not (Exists fun d => IsKAntipowerAt w 1 2 d) := by
  let a0 : Fin 2 := Fin.mk 0 (by omega)
  let a1 : Fin 2 := Fin.mk 1 (by omega)
  let w := morphicWord muCeB (by omega) a0
  have hprol : IsProlongableOn muCeB (by omega) a0 := rfl
  have hinj : IsInjectiveMorphism muCeB := by
    intro a b hab
    match a, b with
    | Fin.mk 0 _, Fin.mk 0 _ => rfl
    | Fin.mk 0 _, Fin.mk 1 _ =>
      have h0 := congrArg Fin.val (hab (Fin.mk 0 (by omega)))
      simp [muCeB] at h0
    | Fin.mk 1 _, Fin.mk 0 _ =>
      have h0 := congrArg Fin.val (hab (Fin.mk 0 (by omega)))
      simp [muCeB] at h0
    | Fin.mk 1 _, Fin.mk 1 _ => rfl
  have htail : forall n, 1 <= n -> w n = a1 := by
    intro n hn
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hdm : (n / 2) * 2 + n % 2 = n := by
        have := Nat.div_add_mod n 2; rw [Nat.mul_comm] at this; exact this
      have hstep := morphicWord_step muCeB (by omega) a0 hprol (n / 2) (n % 2) (Nat.mod_lt n (by omega))
      rw [hdm] at hstep
      by_cases h1 : n = 1
      . subst h1; simpa [w, morphicWord_zero, a0, a1, muCeB] using hstep
      . have hqPos : 1 <= n / 2 := by omega
        have hqLt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
        have hqVal := ih (n / 2) hqLt hqPos
        change w n = a1
        rw [show w n = muCeB.img (w (n / 2)) (Fin.mk (n % 2) (Nat.mod_lt n (by omega))) from hstep]
        rw [hqVal]
        cases Nat.mod_two_eq_zero_or_one n with
        | inl hrem =>
          have hfin : (Fin.mk (n % 2) (Nat.mod_lt n (by omega)) : Fin 2) = Fin.mk 0 (by omega) := Fin.ext hrem
          rw [hfin]; rfl
        | inr hrem =>
          have hfin : (Fin.mk (n % 2) (Nat.mod_lt n (by omega)) : Fin 2) = Fin.mk 1 (by omega) := Fin.ext hrem
          rw [hfin]; rfl
  have hev : IsEventuallyPeriodic w :=
    Exists.intro 1 (Exists.intro 1 (And.intro (by omega) (fun i hi => by
      rw [htail (i + 1) (by omega), htail i hi])))
  have hnotPer : Not (IsPeriodic w) := by
    intro hper
    cases hper with
    | intro p hp =>
      have h0 := hp.2 0 (Nat.zero_le 0)
      rw [Nat.zero_add, htail p hp.1] at h0
      have hw0 : w 0 = a0 := morphicWord_zero muCeB (by omega) a0
      rw [hw0] at h0
      exact absurd h0 (by decide)
  have hnotRec : Not (IsRecurrent w) := by
    intro hrec
    have hfac0 : IsFactorOf [a0] w := Exists.intro 0 (by simp [factor, w, morphicWord_zero])
    cases hrec [a0] hfac0 1 with
    | intro i hi =>
      have hwi : w i = a0 := by
        have := congrArg List.head? hi.2
        simpa [factor] using this
      rw [htail i hi.1] at hwi
      exact absurd hwi (by decide)
  have hnoAnti : Not (Exists fun d => IsKAntipowerAt w 1 2 d) := by
    intro h
    cases h with
    | intro d hd =>
      apply hd.2 0 1 (by omega) (by omega) (by omega)
      rw [factor_eq_iff]
      intro t _
      rw [htail (1 + 0 * d + t) (by omega), htail (1 + 1 * d + t) (by omega)]
  exact And.intro hprol (And.intro hinj (And.intro hev
    (And.intro hnotPer (And.intro hnotRec hnoAnti))))

/-- Non-injective `2`-uniform morphism (`0 -> 01, 1 -> 02, 2 -> 02`) generating `(0, 1, 0, 2)^omega`,
showing that both Lemma 10 (`r` does not divide `l`) and Theorem 13 (distinct letters in repeating
unit) fail without injectivity. -/
def muNonInj : UniformMorphism 3 2 where
  img a t :=
    match a.val, t.val with
    | _, 0 => Fin.mk 0 (by omega)
    | 0, _ => Fin.mk 1 (by omega)
    | _, _ => Fin.mk 2 (by omega)

/-- `muNonInj` generates `(0, 1, 0, 2)^omega` with minimal strict period `4` (`2 | 4` and duplicate `0`). -/
theorem counterexample_muNonInj :
    let a0 : Fin 3 := Fin.mk 0 (by omega)
    let w := morphicWord muNonInj (by omega) a0
    IsProlongableOn muNonInj (by omega) a0 /\
    Not (IsInjectiveMorphism muNonInj) /\
    IsMinimalStrictPeriod w 4 /\
    Dvd.dvd 2 4 /\
    w 0 = w 2 := by
  let a0 : Fin 3 := Fin.mk 0 (by omega)
  let w := morphicWord muNonInj (by omega) a0
  have hprol : IsProlongableOn muNonInj (by omega) a0 := rfl
  have hnotInj : Not (IsInjectiveMorphism muNonInj) := by
    intro hinj
    have heq := hinj (Fin.mk 1 (by omega)) (Fin.mk 2 (by omega)) (fun t => by
      match t with
      | Fin.mk 0 _ => rfl
      | Fin.mk 1 _ => rfl)
    exact absurd heq (by decide)
  let pat : Nat -> Fin 3 := fun n =>
    match n % 4 with
    | 0 => Fin.mk 0 (by omega)
    | 1 => Fin.mk 1 (by omega)
    | 2 => Fin.mk 0 (by omega)
    | _ => Fin.mk 2 (by omega)
  have hval : forall n, w n = pat n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hn0 : n = 0
      . subst hn0; rfl
      . have hqLt : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
        have hdm : (n / 2) * 2 + n % 2 = n := by
          have := Nat.div_add_mod n 2; rw [Nat.mul_comm] at this; exact this
        have hstep := morphicWord_step muNonInj (by omega) a0 hprol (n / 2) (n % 2) (Nat.mod_lt n (by omega))
        rw [hdm] at hstep
        change w n = pat n
        rw [show w n = muNonInj.img (w (n / 2)) (Fin.mk (n % 2) (Nat.mod_lt n (by omega))) from hstep]
        rw [ih (n / 2) hqLt]
        have hmod4 : n % 4 = ((n / 2) % 4 * 2 + n % 2) % 4 := by omega
        have hq4 : (n / 2) % 4 < 4 := Nat.mod_lt _ (by omega)
        cases Nat.mod_two_eq_zero_or_one n with
        | inl hrem =>
          have hfin : (Fin.mk (n % 2) (Nat.mod_lt n (by omega)) : Fin 2) = Fin.mk 0 (by omega) := Fin.ext hrem
          rw [hfin]
          simp only [pat]
          rw [hmod4, hrem]
          generalize (n / 2) % 4 = q4 at hq4 |-
          match q4 with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | 3 => rfl
          | _ + 4 => omega
        | inr hrem =>
          have hfin : (Fin.mk (n % 2) (Nat.mod_lt n (by omega)) : Fin 2) = Fin.mk 1 (by omega) := Fin.ext hrem
          rw [hfin]
          simp only [pat]
          rw [hmod4, hrem]
          generalize (n / 2) % 4 = q4 at hq4 |-
          match q4 with
          | 0 => rfl
          | 1 => rfl
          | 2 => rfl
          | 3 => rfl
          | _ + 4 => omega
  have hmin : IsMinimalStrictPeriod w 4 := by
    refine And.intro (And.intro (by omega) ?_) ?_
    . intro i _
      rw [hval (i + 4), hval i]
      simp [pat, Nat.add_mod_right]
    . intro p hp
      apply Classical.byContradiction
      intro hlt
      have h1 : w 1 = Fin.mk 1 (by omega) := hval 1
      have h0 : w 0 = Fin.mk 0 (by omega) := hval 0
      have h3 : w 3 = Fin.mk 2 (by omega) := hval 3
      have hpPos : 0 < p := hp.1
      by_cases hp1 : p = 1
      . subst hp1
        have hstep := hp.2 0 (Nat.zero_le 0)
        rw [Nat.zero_add, h1, h0] at hstep; exact absurd hstep (by decide)
      . by_cases hp2 : p = 2
        . subst hp2
          have hstep := hp.2 1 (Nat.zero_le 1)
          rw [h3, h1] at hstep; exact absurd hstep (by decide)
        . have hp3 : p = 3 := by omega
          subst hp3
          have hstep := hp.2 0 (Nat.zero_le 0)
          rw [Nat.zero_add, h3, h0] at hstep; exact absurd hstep (by decide)
  exact And.intro hprol (And.intro hnotInj (And.intro hmin
    (And.intro (Exists.intro 2 rfl) ((hval 0).trans (hval 2).symm))))

/-- Non-injective `2`-uniform morphism (`0 -> 01, 1 -> 02, 2 -> 01`) demonstrating why Lemma 8's
inductive step cannot pull `de` solely via `mu^n(de) = (mu^n(cab))_[r^n - i, 3r^n - i]`:
`mu([1, 2]) = mu([1, 0]) = (mu([0, 1, 0]))_[2, 6]`, yet `[1, 2]` is NOT a factor of `w`. -/
def muClaimStar : UniformMorphism 3 2 where
  img a t :=
    match a.val, t.val with
    | _, 0 => Fin.mk 0 (by omega)
    | 1, _ => Fin.mk 2 (by omega)
    | _, _ => Fin.mk 1 (by omega)

/-- Formal witness that `[1, 2]` matches `(muClaimStar([0, 1, 0]))_[2, 6]` yet is not a factor of
`morphicWord muClaimStar _ 0`. -/
theorem counterexample_muClaimStar :
    let a0 : Fin 3 := Fin.mk 0 (by omega)
    let a1 : Fin 3 := Fin.mk 1 (by omega)
    let a2 : Fin 3 := Fin.mk 2 (by omega)
    let w := morphicWord muClaimStar (by omega) a0
    IsProlongableOn muClaimStar (by omega) a0 /\
    ((applyWord muClaimStar [a0, a1, a0]).drop 2).take 4 = applyWord muClaimStar [a1, a2] /\
    Not (IsFactorOf [a1, a2] w) := by
  let a0 : Fin 3 := Fin.mk 0 (by omega)
  let a1 : Fin 3 := Fin.mk 1 (by omega)
  let a2 : Fin 3 := Fin.mk 2 (by omega)
  let w := morphicWord muClaimStar (by omega) a0
  have hprol : IsProlongableOn muClaimStar (by omega) a0 := rfl
  have heven : forall q, w (2 * q) = a0 := by
    intro q
    have hstep := morphicWord_step muClaimStar (by omega) a0 hprol q 0 (by omega)
    have hidx : q * 2 + 0 = 2 * q := by omega
    rw [hidx] at hstep
    change w (2 * q) = a0
    rw [show w (2 * q) = muClaimStar.img (w q) (Fin.mk 0 (by omega)) from hstep]
    match w q with
    | Fin.mk 0 _ => rfl
    | Fin.mk 1 _ => rfl
    | Fin.mk 2 _ => rfl
  have hno12 : Not (IsFactorOf [a1, a2] w) := by
    intro h
    cases h with
    | intro i hi =>
      have hi0 : w i = a1 := by
        have := (factor_eq_iff w i i 2).mp rfl 0 (by omega)
        have h0 := congrArg (fun xs => xs[0]?) hi
        simpa [factor] using h0
      have hi1 : w (i + 1) = a2 := by
        have h1 := congrArg (fun xs => xs[1]?) hi
        simpa [factor] using h1
      by_cases hev : i % 2 = 0
      . have hidx : i = 2 * (i / 2) := by omega
        rw [hidx, heven] at hi0
        exact absurd hi0 (by decide)
      . have hidx : i + 1 = 2 * (i / 2 + 1) := by omega
        rw [hidx, heven] at hi1
        exact absurd hi1 (by decide)
  exact And.intro hprol (And.intro (by decide) hno12)

end PNP.Garg21UniformMorphicWordsCore
