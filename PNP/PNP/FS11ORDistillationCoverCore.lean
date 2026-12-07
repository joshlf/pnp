/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import PNP.FS11InstanceCompressionCore

/-!
# The Fortnow–Santhanam Covering Lemma for `OR`-Distillations (Part 2)

This module proves the combinatorial heart of Fortnow and Santhanam (JCSS 2011, Lemma 3.2 /
Theorem 3.1): an `OR`-distillation of `L` with output length `m` on `t ≥ m + 1` instances of
length `n` yields at most `n + 1` "advice" strings `y₁, …, y_{n+1}`, all outside the target set
`B`, such that a length-`n` word `x` is a no-instance of `L` **if and only if** some tuple that
contains `x` is mapped by the distillation to one of the `yᵣ`.

## The argument

Fix a nonempty set `S` of no-instances. Every tuple in `Sᵗ` is mapped into the set `Y` of words of
length `≤ m` (at most `2^(m+1) - 1` of them), and none of these images lies in `B`.

1. *Heavy fiber* (`exists_heavy_fiber`): some `y ∈ Y` has `|Sᵗ| ≤ |Y| · |f⁻¹(y) ∩ Sᵗ|`.
2. *Covering inequality* (`card_pow_le_mul_covered_pow`): let `C ⊆ S` be the set of elements that
   occur in some coordinate of some tuple of `f⁻¹(y) ∩ Sᵗ` ("covered by `y`"). Every tuple of the
   fiber lies in `Cᵗ`, so `|S|ᵗ ≤ |Y| · |C|ᵗ`.
3. *Halving* (`card_le_two_mul_covered`): if `|Y| ≤ 2ᵗ` then `|S|ᵗ ≤ (2|C|)ᵗ`, so `|S| ≤ 2|C|`.
4. *Greedy iteration* (`greedy_cover`): removing `C` and repeating halves the uncovered set each
   round; starting from at most `2ⁿ` no-instances, `n + 1` rounds cover everything.

Soundness does not use any property of the other coordinates: if `x ∈ L`, every tuple that
contains `x` has a yes-coordinate, so its image lies in `B` and differs from every advice string.

## Main results

* `greedy_cover`: the abstract finite covering theorem.
* `orDistillation_advice` and `orDistillation_coNPPoly_certificate`: the advice for length `n`
  and the exact `coNP/poly`-style characterization of the no-instances of length `n`.
* `andDistillation_npPoly_certificate`: the dual statement for `AND`-distillations.
-/

namespace PNP.FS11ORDistillationCoverCore

open PNP.FS11InstanceCompressionCore

/-! ## Section 1: The abstract covering lemma -/

section Abstract

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β]

/-- Pigeonhole over fibers: if `g` maps `s` into the nonempty set `Y`, some value `y ∈ Y` has a
fiber of size at least `|s| / |Y|`. -/
theorem exists_heavy_fiber {s : Finset γ} {Y : Finset β} (g : γ → β) (hg : ∀ a ∈ s, g a ∈ Y)
    (hY : Y.Nonempty) : ∃ y ∈ Y, s.card ≤ Y.card * (s.filter fun a => g a = y).card := by
  obtain ⟨y, hy, hmax⟩ := Y.exists_max_image (fun y => (s.filter fun a => g a = y).card) hY
  refine ⟨y, hy, ?_⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Y) fun a ha => hg a ha]
  calc ∑ b ∈ Y, (s.filter fun a => g a = b).card ≤ ∑ _b ∈ Y, (s.filter fun a => g a = y).card :=
        Finset.sum_le_sum hmax
    _ = Y.card * (s.filter fun a => g a = y).card := by rw [Finset.sum_const]; rfl

/-- The elements of `S` covered by the value `y`: those occurring in some coordinate of some
tuple `z ∈ Sᵗ` with `g z = y`. -/
def coveredBy (S : Finset α) {t : ℕ} (g : (Fin t → α) → β) (y : β) : Finset α :=
  S.filter fun x => ∃ z ∈ Fintype.piFinset (fun _ : Fin t => S), (∃ i, z i = x) ∧ g z = y

/-- Covered elements form a subset of `S`. -/
theorem coveredBy_subset (S : Finset α) {t : ℕ} (g : (Fin t → α) → β) (y : β) :
    coveredBy S g y ⊆ S :=
  Finset.filter_subset _ _

/-- The fiber of `y` inside `Sᵗ` consists of tuples of covered elements. -/
theorem fiber_subset_pi_coveredBy (S : Finset α) {t : ℕ} (g : (Fin t → α) → β) (y : β) :
    (Fintype.piFinset (fun _ : Fin t => S)).filter (fun z => g z = y) ⊆
      Fintype.piFinset (fun _ : Fin t => coveredBy S g y) := by
  intro z hz
  rw [Finset.mem_filter] at hz
  rw [Fintype.mem_piFinset]
  intro i
  simp only [coveredBy, Finset.mem_filter]
  exact ⟨(Fintype.mem_piFinset.mp hz.1) i, z, hz.1, ⟨i, rfl⟩, hz.2⟩

omit [DecidableEq α] in
/-- The number of `t`-tuples over `S` is `|S|ᵗ`. -/
theorem card_piFinset_const (S : Finset α) (t : ℕ) :
    (Fintype.piFinset (fun _ : Fin t => S)).card = S.card ^ t := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Covering inequality (Fortnow–Santhanam).** If `g` maps `Sᵗ` into `Y` and `S` is nonempty,
some `y ∈ Y` covers a set `C` with `|S|ᵗ ≤ |Y| · |C|ᵗ`. -/
theorem card_pow_le_mul_covered_pow (S : Finset α) {t : ℕ} (g : (Fin t → α) → β) (Y : Finset β)
    (hY : ∀ z ∈ Fintype.piFinset (fun _ : Fin t => S), g z ∈ Y) (hS : S.Nonempty) :
    ∃ y ∈ Y, S.card ^ t ≤ Y.card * (coveredBy S g y).card ^ t := by
  obtain ⟨x0, hx0⟩ := hS
  have hz0 : (fun _ : Fin t => x0) ∈ Fintype.piFinset (fun _ : Fin t => S) :=
    Fintype.mem_piFinset.mpr fun _ => hx0
  obtain ⟨y, hy, h⟩ := exists_heavy_fiber g hY ⟨_, hY _ hz0⟩
  refine ⟨y, hy, ?_⟩
  have hsub := Finset.card_le_card (fiber_subset_pi_coveredBy S g y)
  rw [card_piFinset_const] at hsub h
  exact h.trans (Nat.mul_le_mul_left _ hsub)

/-- **Halving.** If moreover `|Y| ≤ 2ᵗ` with `t ≠ 0`, the covered set has at least half the
elements of `S`. -/
theorem card_le_two_mul_covered {S : Finset α} {t : ℕ} (ht : t ≠ 0) {g : (Fin t → α) → β}
    {Y : Finset β} {y : β} (hYc : Y.card ≤ 2 ^ t)
    (h : S.card ^ t ≤ Y.card * (coveredBy S g y).card ^ t) :
    S.card ≤ 2 * (coveredBy S g y).card := by
  have h2 : S.card ^ t ≤ (2 * (coveredBy S g y).card) ^ t := by
    rw [Nat.mul_pow]
    exact h.trans (Nat.mul_le_mul_right _ hYc)
  exact (Nat.pow_le_pow_iff_left ht).mp h2

/-- **Greedy covering theorem.** Let `g` map `Uᵗ` into a set `Y` of size at most `2ᵗ` (`t ≠ 0`).
Then every `S ⊆ U` with `|S| < 2^R` is covered by at most `R` values `y`, each of which is an image
`g z` of a tuple `z ∈ Uᵗ`: for every `x ∈ S` there are such a `y` and a tuple `z ∈ Uᵗ` containing
`x` with `g z = y`. -/
theorem greedy_cover {t : ℕ} (ht : t ≠ 0) (g : (Fin t → α) → β) (U : Finset α) (Y : Finset β)
    (hY : ∀ z ∈ Fintype.piFinset (fun _ : Fin t => U), g z ∈ Y) (hYc : Y.card ≤ 2 ^ t) :
    ∀ (R : ℕ) (S : Finset α), S ⊆ U → S.card < 2 ^ R →
      ∃ ys : List β, ys.length ≤ R ∧
        (∀ y ∈ ys, ∃ z ∈ Fintype.piFinset (fun _ : Fin t => U), g z = y) ∧
        ∀ x ∈ S, ∃ y ∈ ys, ∃ z ∈ Fintype.piFinset (fun _ : Fin t => U),
          (∃ i, z i = x) ∧ g z = y := by
  intro R
  induction R with
  | zero =>
      intro S _ hS
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
      subst hS0
      exact ⟨[], le_rfl, by simp, by simp⟩
  | succ R ih =>
      intro S hSU hS
      rcases S.eq_empty_or_nonempty with hS0 | hne
      · subst hS0
        exact ⟨[], by simp, by simp, by simp⟩
      have hpi : Fintype.piFinset (fun _ : Fin t => S) ⊆ Fintype.piFinset (fun _ : Fin t => U) :=
        Fintype.piFinset_subset _ _ fun _ => hSU
      obtain ⟨y, _, hcov⟩ := card_pow_le_mul_covered_pow S g Y (fun z hz => hY z (hpi hz)) hne
      have hhalf := card_le_two_mul_covered ht hYc hcov
      have hCS := coveredBy_subset S g y
      have hcard : (S \ coveredBy S g y).card = S.card - (coveredBy S g y).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCS]
      have hlt : (S \ coveredBy S g y).card < 2 ^ R := by
        rw [hcard]
        rw [pow_succ] at hS
        omega
      obtain ⟨ys, hlen, hys, hcov'⟩ := ih (S \ coveredBy S g y) (Finset.sdiff_subset.trans hSU) hlt
      have hCne : (coveredBy S g y).Nonempty := by
        rw [← Finset.card_pos]
        have := hne.card_pos
        omega
      obtain ⟨x0, hx0⟩ := hCne
      refine ⟨y :: ys, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro y' hy'
        rcases List.mem_cons.mp hy' with rfl | hy'
        · obtain ⟨_, z, hz, _, hgz⟩ := Finset.mem_filter.mp hx0
          exact ⟨z, hpi hz, hgz⟩
        · exact hys y' hy'
      · intro x hx
        by_cases hxC : x ∈ coveredBy S g y
        · obtain ⟨_, z, hz, hi, hgz⟩ := Finset.mem_filter.mp hxC
          exact ⟨y, List.mem_cons_self .., z, hpi hz, hi, hgz⟩
        · obtain ⟨y', hy', rest⟩ := hcov' x (Finset.mem_sdiff.mpr ⟨hx, hxC⟩)
          exact ⟨y', List.mem_cons_of_mem _ hy', rest⟩

/-- Specialization of `greedy_cover` to all of `U`: if `|U| < 2^R`, then `R` values suffice to
cover `U`. -/
theorem greedy_cover_all {t : ℕ} (ht : t ≠ 0) (g : (Fin t → α) → β) (U : Finset α) (Y : Finset β)
    (hY : ∀ z ∈ Fintype.piFinset (fun _ : Fin t => U), g z ∈ Y) (hYc : Y.card ≤ 2 ^ t) {R : ℕ}
    (hU : U.card < 2 ^ R) :
    ∃ ys : List β, ys.length ≤ R ∧
      (∀ y ∈ ys, ∃ z ∈ Fintype.piFinset (fun _ : Fin t => U), g z = y) ∧
      ∀ x ∈ U, ∃ y ∈ ys, ∃ z ∈ Fintype.piFinset (fun _ : Fin t => U),
        (∃ i, z i = x) ∧ g z = y :=
  greedy_cover ht g U Y hY hYc R U subset_rfl hU

end Abstract

/-! ## Section 2: Finite sets of words -/

/-- The no-instances of `L` of length `n`, as a finite set. -/
def noInstances (L : Word → Bool) (n : ℕ) : Finset Word :=
  (ConstructiveKarpLipton.wordsOfLen n).toFinset.filter fun x => L x = false

/-- Membership in `noInstances L n`: length exactly `n` and `L x = false`. -/
theorem mem_noInstances {L : Word → Bool} {n : ℕ} {x : Word} :
    x ∈ noInstances L n ↔ x.length = n ∧ L x = false := by
  simp [noInstances, ConstructiveKarpLipton.mem_wordsOfLen_iff]

/-- There are fewer than `2^(n+1)` no-instances of length `n`. -/
theorem card_noInstances_lt (L : Word → Bool) (n : ℕ) : (noInstances L n).card < 2 ^ (n + 1) := by
  have h1 := Finset.card_filter_le (ConstructiveKarpLipton.wordsOfLen n).toFinset
    (fun x => L x = false)
  have h2 := List.toFinset_card_le (ConstructiveKarpLipton.wordsOfLen n)
  rw [ConstructiveKarpLipton.wordsOfLen_length] at h2
  have h3 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
  exact lt_of_le_of_lt (h1.trans h2) h3

/-- The words of length at most `m`, as a finite set. -/
def shortWords (m : ℕ) : Finset Word := (ConstructiveKarpLipton.wordsUpTo m).toFinset

/-- Membership in `shortWords m`: length at most `m`. -/
theorem mem_shortWords {m : ℕ} {y : Word} : y ∈ shortWords m ↔ y.length ≤ m := by
  simp [shortWords, ConstructiveKarpLipton.mem_wordsUpTo_iff]

/-- There are fewer than `2^(m+1)` words of length at most `m`. -/
theorem card_shortWords_lt (m : ℕ) : (shortWords m).card < 2 ^ (m + 1) :=
  lt_of_le_of_lt (List.toFinset_card_le _) (ConstructiveKarpLipton.wordsUpTo_length_lt m)

/-! ## Section 3: The covering lemma for `OR`-distillations -/

/-- A `t`-tuple (`t ≠ 0`) of length-`n` words, viewed as a list, is a block tuple. -/
theorem blockTuple_ofFn {n t : ℕ} (ht : t ≠ 0) {z : Fin t → Word} (hz : ∀ i, (z i).length = n) :
    BlockTuple n (List.ofFn z) := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg List.length h
    simp only [List.length_ofFn, List.length_nil] at this
    exact ht this
  · intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact hz i

/-- The tuple map induced by `f` at block length `n` on `t`-tuples. -/
def tupleMap (f : Word → Word) (n t : ℕ) (z : Fin t → Word) : Word := f (tupleWord n (List.ofFn z))

/-- A tuple of no-instances is mapped by an `OR`-distillation to a short word outside `B`. -/
theorem tupleMap_noInstances {L : Word → Bool} {B : Word → Prop} {f : Word → Word} {p : ℕ → ℕ}
    (hf : IsORDistillation L B f p) {n t : ℕ} (ht : t ≠ 0) {z : Fin t → Word}
    (hz : z ∈ Fintype.piFinset (fun _ : Fin t => noInstances L n)) :
    (tupleMap f n t z).length ≤ p n ∧ ¬B (tupleMap f n t z) := by
  have hzi : ∀ i, z i ∈ noInstances L n := Fintype.mem_piFinset.mp hz
  have hbt : BlockTuple n (List.ofFn z) := blockTuple_ofFn ht fun i => (mem_noInstances.mp (hzi i)).1
  refine ⟨hf.length_le hbt, ?_⟩
  intro hB
  obtain ⟨w, hw, hLw⟩ := (hf.mem_iff hbt).mp hB
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
  have := (mem_noInstances.mp (hzi i)).2
  rw [this] at hLw
  cases hLw

/-- **Covering inequality for words.** For every nonempty set `S` of no-instances of length `n` and
every number `t` of instances, some short word `y ∉ B` covers a set `C ⊆ S` with
`|S|ᵗ ≤ 2^(p n + 1) · |C|ᵗ`, i.e. `|C| ≥ |S| / 2^((p n + 1) / t)`. -/
theorem covering_inequality_words {L : Word → Bool} {B : Word → Prop} {f : Word → Word}
    {p : ℕ → ℕ} (hf : IsORDistillation L B f p) {n t : ℕ} (ht : t ≠ 0) {S : Finset Word}
    (hSU : S ⊆ noInstances L n) (hS : S.Nonempty) :
    ∃ y, y.length ≤ p n ∧ ¬B y ∧
      S.card ^ t ≤ 2 ^ (p n + 1) * (coveredBy S (tupleMap f n t) y).card ^ t := by
  have hpi : Fintype.piFinset (fun _ : Fin t => S) ⊆
      Fintype.piFinset (fun _ : Fin t => noInstances L n) :=
    Fintype.piFinset_subset _ _ fun _ => hSU
  obtain ⟨y, hyY, h⟩ := card_pow_le_mul_covered_pow S (tupleMap f n t) (shortWords (p n))
    (fun z hz => mem_shortWords.mpr (tupleMap_noInstances hf ht (hpi hz)).1) hS
  obtain ⟨x0, hx0⟩ := hS
  have hz0 : (fun _ : Fin t => x0) ∈ Fintype.piFinset (fun _ : Fin t => S) :=
    Fintype.mem_piFinset.mpr fun _ => hx0
  have hC : (coveredBy S (tupleMap f n t) y).Nonempty ∨ (coveredBy S (tupleMap f n t) y) = ∅ :=
    (Finset.eq_empty_or_nonempty _).symm
  refine ⟨y, mem_shortWords.mp hyY, ?_, h.trans (Nat.mul_le_mul_right _ (card_shortWords_lt _).le)⟩
  rcases hC with ⟨x, hx⟩ | hC
  · obtain ⟨_, z, hz, _, hgz⟩ := Finset.mem_filter.mp hx
    rw [← hgz]
    exact (tupleMap_noInstances hf ht (hpi hz)).2
  · exfalso
    rw [hC, Finset.card_empty, Nat.zero_pow (Nat.pos_of_ne_zero ht), Nat.mul_zero] at h
    have hpos : 0 < S.card ^ t := Nat.pow_pos (Finset.card_pos.mpr ⟨x0, hx0⟩)
    omega

/-- **Fortnow–Santhanam advice.** For an `OR`-distillation with output length `p n`, at every
length `n` there are at most `n + 1` advice strings, all short and outside `B`, such that every
no-instance `x` of length `n` occurs in some `(p n + 1)`-tuple whose image is an advice string. -/
theorem orDistillation_advice {L : Word → Bool} {B : Word → Prop} {f : Word → Word} {p : ℕ → ℕ}
    (hf : IsORDistillation L B f p) (n : ℕ) :
    ∃ ys : List Word, ys.length ≤ n + 1 ∧ (∀ y ∈ ys, y.length ≤ p n ∧ ¬B y) ∧
      ∀ x : Word, x.length = n → L x = false →
        ∃ zs : List Word, BlockTuple n zs ∧ zs.length = p n + 1 ∧ x ∈ zs ∧
          f (tupleWord n zs) ∈ ys := by
  have ht : p n + 1 ≠ 0 := Nat.succ_ne_zero _
  have hYc : (shortWords (p n)).card ≤ 2 ^ (p n + 1) := (card_shortWords_lt _).le
  obtain ⟨ys, hlen, hys, hcov⟩ := greedy_cover_all ht (tupleMap f n (p n + 1)) (noInstances L n)
    (shortWords (p n)) (fun z hz => mem_shortWords.mpr (tupleMap_noInstances hf ht hz).1) hYc
    (card_noInstances_lt L n)
  refine ⟨ys, hlen, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hys y hy
    exact tupleMap_noInstances hf ht hz
  · intro x hxn hLx
    obtain ⟨y, hy, z, hz, ⟨i, hi⟩, hgz⟩ := hcov x (mem_noInstances.mpr ⟨hxn, hLx⟩)
    have hzi : ∀ j, z j ∈ noInstances L n := Fintype.mem_piFinset.mp hz
    refine ⟨List.ofFn z, blockTuple_ofFn ht fun j => (mem_noInstances.mp (hzi j)).1,
      List.length_ofFn, List.mem_ofFn.mpr ⟨i, hi⟩, ?_⟩
    rw [← hgz] at hy
    exact hy

/-- **Soundness of the advice.** If every advice string lies outside `B`, then any block tuple
containing `x` whose image is an advice string certifies `x ∉ L`. No property of the other
coordinates of the tuple is needed. -/
theorem eq_false_of_image_mem_advice {L : Word → Bool} {B : Word → Prop} {f : Word → Word}
    {p : ℕ → ℕ} (hf : IsORDistillation L B f p) {ys : List Word} (hys : ∀ y ∈ ys, ¬B y)
    {n : ℕ} {x : Word} {zs : List Word} (hzs : BlockTuple n zs) (hx : x ∈ zs)
    (hy : f (tupleWord n zs) ∈ ys) : L x = false := by
  by_contra hL
  have hLx : L x = true := by simpa using hL
  exact hys _ hy ((hf.mem_iff hzs).mpr ⟨x, hx, hLx⟩)

/-- **Theorem 1, combinatorial form (`OR`-distillation ⇒ `coNP/poly`).** For an `OR`-distillation
of `L` (into any target set) with output length `p n`, at every length `n` there is an advice list
of at most `n + 1` words of length `≤ p n` such that, for every `x` of length `n`,
`x ∉ L` iff some block tuple of `p n + 1` words of length `n` containing `x` is mapped to an
advice word. -/
theorem orDistillation_coNPPoly_certificate {L : Word → Bool} {B : Word → Prop} {f : Word → Word}
    {p : ℕ → ℕ} (hf : IsORDistillation L B f p) (n : ℕ) :
    ∃ ys : List Word, ys.length ≤ n + 1 ∧ (∀ y ∈ ys, y.length ≤ p n) ∧
      ∀ x : Word, x.length = n →
        (L x = false ↔ ∃ zs : List Word, BlockTuple n zs ∧ zs.length = p n + 1 ∧ x ∈ zs ∧
          f (tupleWord n zs) ∈ ys) := by
  obtain ⟨ys, hlen, hys, hcov⟩ := orDistillation_advice hf n
  refine ⟨ys, hlen, fun y hy => (hys y hy).1, fun x hxn => ⟨hcov x hxn, ?_⟩⟩
  rintro ⟨zs, hzs, _, hx, hy⟩
  exact eq_false_of_image_mem_advice hf (fun y hy => (hys y hy).2) hzs hx hy

/-- **Dual form (`AND`-distillation ⇒ `NP/poly`).** For an `AND`-distillation of `L` with output
length `p n`, the yes-instances of length `n` are exactly those that occur in some block tuple of
`p n + 1` words whose image is one of at most `n + 1` advice words. -/
theorem andDistillation_npPoly_certificate {L : Word → Bool} {B : Word → Prop} {f : Word → Word}
    {p : ℕ → ℕ} (hf : IsANDDistillation L B f p) (n : ℕ) :
    ∃ ys : List Word, ys.length ≤ n + 1 ∧ (∀ y ∈ ys, y.length ≤ p n) ∧
      ∀ x : Word, x.length = n →
        (L x = true ↔ ∃ zs : List Word, BlockTuple n zs ∧ zs.length = p n + 1 ∧ x ∈ zs ∧
          f (tupleWord n zs) ∈ ys) := by
  obtain ⟨ys, hlen, hys, hcert⟩ :=
    orDistillation_coNPPoly_certificate ((isANDDistillation_iff_neg L B f p).mp hf) n
  refine ⟨ys, hlen, hys, fun x hxn => ?_⟩
  rw [← hcert x hxn]
  simp

/-- The advice-free consequence at a single length: an `OR`-distillation can never map a tuple that
contains a yes-instance to a word that is also the image of a tuple of no-instances. -/
theorem image_yes_ne_image_no {L : Word → Bool} {B : Word → Prop} {f : Word → Word} {p : ℕ → ℕ}
    (hf : IsORDistillation L B f p) {n : ℕ} {zs ws : List Word} (hzs : BlockTuple n zs)
    (hws : BlockTuple n ws) (hyes : ∃ z ∈ zs, L z = true) (hno : ∀ w ∈ ws, L w = false) :
    f (tupleWord n zs) ≠ f (tupleWord n ws) := by
  intro heq
  have hB : B (f (tupleWord n zs)) := (hf.mem_iff hzs).mpr hyes
  rw [heq, hf.mem_iff hws] at hB
  obtain ⟨w, hw, hLw⟩ := hB
  rw [hno w hw] at hLw
  cases hLw

end PNP.FS11ORDistillationCoverCore
