/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AJ09AutomataPolyBridgeCore
import PNP.AJ09HadamardNC2AndSearchCore
import PNP.AJ09MonotoneProp2Core
import PNP.Nisan91ExpDetPermLowerBoundTheorem

/-!
# Monomial Ideals, Inline AC75 Substring DFA, and Permanent Lower Bounds (AJ09 Section 4)

This module formalizes Definition 6, Theorem 13 (with the inline Aho–Corasick substring-matching
DFA), Theorem 15, and the repaired Corollary 2 of V. Arvind and Pushkar S. Joglekar,
*Arithmetic Circuit Size, Identity Testing, and Finite Automata* (*FCT* 2009 / *ECCC* `TR09-026`,
2009):

1. **Monomial Ideals (`Definition 6`):**
   - Defines `HasMonomialInfix`, `InMonomialIdeal`, and `ModMonomialIdealEq` for finite sets of
     monomial generators `gens : List (List (Fin n))`, and proves exact equivalence with Mathlib's
     `TwoSidedIdeal.span` (`inMonomialIdeal_iff_mem_twoSidedIdeal`).
2. **Inline `[AC75]` Substring DFA & Ideal Identity Testing (`Theorem 13`):**
   - Constructs `idealSubstringDFA gens` over `Fin (acPrefixes gens).length` with at most
     `1 + (gens.map List.length).sum` states, proving `accepts_iff : A.accepts w ↔
     HasMonomialInfix gens w` (`idealSubstringDFA_accepts_iff`).
   - Derives deterministic polynomial-time PIT modulo `⟨gens⟩` for `HomogNCABP`
     (`thm13_ncabp_ideal_zero_test_iff`, `thm13_ncabp_ideal_opCount_le`) and `NCFormula`
     (`thm13_formula_ideal_zero_test_iff`) over arbitrary fields, as well as the monotone
     all-ones `ℚ` circuit test (`thm13_monotone_rat_ideal_zero_test_iff`) and a `ZMod 2` negative
     control (`thm13_zmod2_negative_control`).
3. **Commutative `Perm_n` Congruence (`Theorem 15`):**
   - Constructs the `O(n²)` row-product formula `permRowProdFormula` and `O(n³)` degree-2
     same-column ideal generators `commPermIdealGens`, proving that `permRowProdFormula` equals
     `ncPerm F n` modulo `commPermIdeal F n` after abelianization (`thm15_comm_perm_mod_ideal`).
4. **Repaired Monomial-Ideal `Perm_n` Lower Bound (`Corollary 2`):**
   - Proves that any `NCABP F (n * n) n` agreeing with `ncPerm F n` modulo `⟨gens⟩` while
     keeping every permutation word outside `⟨gens⟩` satisfies `2^n ≤ P.totalSize * (1 + r * n)`
     (`cor2_monomial_ideal_perm_congr_lb`, `cor2_monomial_ideal_perm_abp_lb`) and exhibits an
     explicit `P = 0` counterexample when the permutation-survival guard is dropped
     (`cor2_unguarded_congr_counterexample`).
-/

set_option autoImplicit false

namespace PNP.AJ09MonomialIdealCore

open scoped BigOperators
open Matrix
open PNP.RS59FiniteAutomataCore
open PNP.Nisan91NonCommABPCore
open PNP.NonCommutativeFormulaAndABP
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.RazShpilkaDeterministicNCPIT
open PNP.Nisan91ExactRankCharCore
open PNP.Nisan91ExpDetPermLowerBoundTheorem
open PNP.AJ09AutomataPolyBridgeCore
open PNP.AJ09HadamardNC2AndSearchCore
open PNP.AJ09MonotoneProp2Core

/-! ## Section 1: Monomial Ideals and Two-Sided Ideal Equivalence (`Definition 6`) -/

/-- A word `w` contains an infix belonging to `gens` (i.e., `u ++ m ++ v = w` for some `m ∈ gens`). -/
def HasMonomialInfix {n : Nat} (gens : List (List (Fin n))) (w : List (Fin n)) : Prop :=
  ∃ m ∈ gens, ∃ u v : List (Fin n), u ++ m ++ v = w

/-- Membership in the noncommutative two-sided monomial ideal `⟨gens⟩`: every nonzero
coefficient of `f` occurs at a word containing some `m ∈ gens` as an infix. -/
def InMonomialIdeal {F : Type*} [Semiring F] {n : Nat}
    (gens : List (List (Fin n))) (f : Nisan91NonCommABPCore.NCPoly F n) : Prop :=
  ∀ w : List (Fin n), ncCoeff w f ≠ 0 → HasMonomialInfix gens w

/-- Equivalence modulo the two-sided monomial ideal `⟨gens⟩` over any semiring: `f` and `g`
agree on all words not containing any generator `m ∈ gens` as an infix. -/
def ModMonomialIdealEq {F : Type*} [Semiring F] {n : Nat}
    (gens : List (List (Fin n))) (f g : Nisan91NonCommABPCore.NCPoly F n) : Prop :=
  ∀ w : List (Fin n), ¬ HasMonomialInfix gens w → ncCoeff w f = ncCoeff w g

/-- `ModMonomialIdealEq` over a ring is equivalent to `f - g ∈ ⟨gens⟩`. -/
theorem modMonomialIdealEq_iff_sub_inMonomialIdeal {F : Type*} [Ring F] {n : Nat}
    (gens : List (List (Fin n))) (f g : Nisan91NonCommABPCore.NCPoly F n) :
    ModMonomialIdealEq gens f g ↔ InMonomialIdeal gens (f - g) := by
  constructor
  · intro hmod w hne
    by_contra hnot
    apply hne
    rw [ncCoeff_sub, hmod w hnot, sub_self]
  · intro hin w hnot
    have h0 : ncCoeff w (f - g) = 0 := by
      by_contra hne
      exact hnot (hin w hne)
    rw [ncCoeff_sub, sub_eq_zero] at h0
    exact h0

/-- The set of polynomials satisfying `InMonomialIdeal gens` forms a `TwoSidedIdeal`. -/
noncomputable def inMonomialIdealTwoSided {F : Type*} [Ring F] {n : Nat}
    (gens : List (List (Fin n))) : TwoSidedIdeal (Nisan91NonCommABPCore.NCPoly F n) :=
  TwoSidedIdeal.mk' { f | InMonomialIdeal gens f }
    (by
      intro w hw
      rw [ncCoeff_zero] at hw
      exact absurd rfl hw)
    (by
      intro a b ha hb w hne
      rw [ncCoeff_add] at hne
      by_cases ha0 : ncCoeff w a = 0
      · have hb0 : ncCoeff w b ≠ 0 := by
          intro hb0
          apply hne
          rw [ha0, hb0, zero_add]
        exact hb w hb0
      · exact ha w ha0)
    (by
      intro a ha w hne
      rw [ncCoeff_neg] at hne
      have ha0 : ncCoeff w a ≠ 0 := by
        intro ha0
        apply hne
        rw [ha0, neg_zero]
      exact ha w ha0)
    (by
      intro a b hb w hne
      rw [ncCoeff_mul] at hne
      have hex : ∃ k : Fin (w.length + 1),
          ncCoeff (w.take k.val) a * ncCoeff (w.drop k.val) b ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hne (Finset.sum_eq_zero fun k _ => hno k)
      rcases hex with ⟨k, hk⟩
      have hb0 : ncCoeff (w.drop k.val) b ≠ 0 := fun h => hk (by rw [h, mul_zero])
      rcases hb (w.drop k.val) hb0 with ⟨m, hm, u, v, huv⟩
      refine ⟨m, hm, w.take k.val ++ u, v, ?_⟩
      calc
        w.take k.val ++ u ++ m ++ v
          = w.take k.val ++ (u ++ m ++ v) := by simp [List.append_assoc]
        _ = w.take k.val ++ w.drop k.val := by rw [huv]
        _ = w := List.take_append_drop k.val w)
    (by
      intro a b ha w hne
      rw [ncCoeff_mul] at hne
      have hex : ∃ k : Fin (w.length + 1),
          ncCoeff (w.take k.val) a * ncCoeff (w.drop k.val) b ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hne (Finset.sum_eq_zero fun k _ => hno k)
      rcases hex with ⟨k, hk⟩
      have ha0 : ncCoeff (w.take k.val) a ≠ 0 := fun h => hk (by rw [h, zero_mul])
      rcases ha (w.take k.val) ha0 with ⟨m, hm, u, v, huv⟩
      refine ⟨m, hm, u, v ++ w.drop k.val, ?_⟩
      calc
        u ++ m ++ (v ++ w.drop k.val)
          = (u ++ m ++ v) ++ w.drop k.val := by simp [List.append_assoc]
        _ = w.take k.val ++ w.drop k.val := by rw [huv]
        _ = w := List.take_append_drop k.val w)

-- Helper: `TwoSidedIdeal` is closed under finite sums.
private theorem twoSided_finset_sum_mem {R : Type*} [NonUnitalNonAssocRing R]
    (I : TwoSidedIdeal R) {ι : Type*} (s : Finset ι) (g : ι → R)
    (hg : ∀ i ∈ s, g i ∈ I) : (∑ i ∈ s, g i) ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [I.zero_mem]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact I.add_mem (hg a (Finset.mem_insert_self a s))
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- Generator-set formulation of the two-sided monomial ideal `⟨gens⟩`. -/
def monomialGeneratorSet (F : Type*) [Ring F] {n : Nat}
    (gens : List (List (Fin n))) : Set (Nisan91NonCommABPCore.NCPoly F n) :=
  { p | ∃ m ∈ gens, p = ncMonomial m (1 : F) }

/-- **Definition 6 (`inMonomialIdeal_iff_mem_twoSidedIdeal`):**
`InMonomialIdeal gens f` holds if and only if `f` belongs to the two-sided ideal generated by
`{x^m | m ∈ gens}` in `F⟨x_0, …, x_{n-1}⟩`. -/
theorem inMonomialIdeal_iff_mem_twoSidedIdeal {F : Type*} [Ring F] {n : Nat}
    (gens : List (List (Fin n))) (f : Nisan91NonCommABPCore.NCPoly F n) :
    InMonomialIdeal gens f ↔ f ∈ TwoSidedIdeal.span (monomialGeneratorSet F gens) := by
  constructor
  · intro hf
    let I := TwoSidedIdeal.span (monomialGeneratorSet F gens)
    have hsum : f = ∑ u ∈ f.coeff.support, MonoidAlgebra.single u (f.coeff u) := by
      simpa [Finsupp.sum] using (MonoidAlgebra.sum_coeff_single f).symm
    rw [hsum]
    apply twoSided_finset_sum_mem I
    intro u hu
    have hu_nz : ncCoeff u.toList f ≠ 0 := by
      simp [ncCoeff]
      intro h0
      rw [Finsupp.mem_support_iff] at hu
      exact hu h0
    rcases hf u.toList hu_nz with ⟨m, hm, pre, suf, huv⟩
    have hm_mem : ncMonomial m (1 : F) ∈ I :=
      TwoSidedIdeal.subset_span ⟨m, hm, rfl⟩
    have hterm : MonoidAlgebra.single u (f.coeff u) =
        ncMonomial pre (f.coeff u) * ncMonomial m (1 : F) * ncMonomial suf (1 : F) := by
      have hmul :
          ncMonomial pre (f.coeff u) * ncMonomial m (1 : F) * ncMonomial suf (1 : F) =
            ncMonomial (pre ++ m ++ suf) (f.coeff u * 1 * 1) := by
        simp only [ncMonomial, MonoidAlgebra.single_mul_single]
        congr 1
      rw [hmul, mul_one, mul_one, huv]
      rfl
    rw [hterm]
    exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hm_mem)
  · intro hf
    have hle : TwoSidedIdeal.span (monomialGeneratorSet F gens) ≤ inMonomialIdealTwoSided gens := by
      rw [TwoSidedIdeal.span_le]
      rintro p ⟨m, hm, rfl⟩ w hne
      have hne' : ncCoeff w (ncMonomial m (1 : F)) ≠ 0 := by
        simpa [inMonomialIdealTwoSided] using hne
      rw [ncCoeff_ncMonomial] at hne'
      split_ifs at hne' with hEq
      · exact ⟨m, hm, [], [], by simpa using hEq⟩
      · exact absurd rfl hne'
    have hmem : f ∈ inMonomialIdealTwoSided gens := hle hf
    intro w hw
    exact hmem w (by simpa [inMonomialIdealTwoSided] using hw)

/-! ## Section 2: Inline `[AC75]` Substring-Matching DFA and `Theorem 13` -/

/-- Decidable prefix predicate on words over `Fin n`. -/
def hasPrefixBool {n : Nat} : List (Fin n) → List (Fin n) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => decide (a = b) && hasPrefixBool xs ys

/-- `hasPrefixBool p w = true` iff `p` is a prefix of `w`. -/
theorem hasPrefixBool_iff {n : Nat} (p w : List (Fin n)) :
    hasPrefixBool p w = true ↔ ∃ v : List (Fin n), p ++ v = w := by
  induction p generalizing w with
  | nil =>
      simp [hasPrefixBool]
  | cons a xs ih =>
      cases w with
      | nil =>
          simp [hasPrefixBool]
      | cons b ys =>
          simp only [hasPrefixBool, Bool.and_eq_true, decide_eq_true_eq, ih]
          constructor
          · rintro ⟨rfl, v, rfl⟩
            exact ⟨v, rfl⟩
          · rintro ⟨v, h⟩
            injection h with h1 h2
            exact ⟨h1, v, h2⟩

/-- Decidable infix predicate on words over `Fin n`. -/
def hasInfixBool {n : Nat} (m : List (Fin n)) : List (Fin n) → Bool
  | [] => hasPrefixBool m []
  | a :: xs => hasPrefixBool m (a :: xs) || hasInfixBool m xs

/-- `hasInfixBool m w = true` iff `m` appears as a contiguous infix in `w`. -/
theorem hasInfixBool_iff {n : Nat} (m w : List (Fin n)) :
    hasInfixBool m w = true ↔ ∃ u v : List (Fin n), u ++ m ++ v = w := by
  induction w with
  | nil =>
      simp only [hasInfixBool, hasPrefixBool_iff]
      constructor
      · rintro ⟨v, hv⟩
        exact ⟨[], v, hv⟩
      · rintro ⟨u, v, huv⟩
        cases u with
        | nil => exact ⟨v, huv⟩
        | cons _ _ => simp at huv
  | cons a xs ih =>
      simp only [hasInfixBool, Bool.or_eq_true, hasPrefixBool_iff, ih]
      constructor
      · rintro (⟨v, hv⟩ | ⟨u, v, huv⟩)
        · exact ⟨[], v, hv⟩
        · exact ⟨a :: u, v, by simpa [List.append_assoc] using congrArg (a :: ·) huv⟩
      · rintro ⟨u, v, huv⟩
        cases u with
        | nil => exact Or.inl ⟨v, huv⟩
        | cons b u' =>
            injection huv with _ h2
            exact Or.inr ⟨u', v, by simpa [List.append_assoc] using h2⟩

/-- Boolean check whether `w` contains some generator `m ∈ gens` as an infix. -/
def hasInfixAny {n : Nat} (gens : List (List (Fin n))) (w : List (Fin n)) : Bool :=
  gens.any (fun m => hasInfixBool m w)

/-- `hasInfixAny gens w = true ↔ HasMonomialInfix gens w`. -/
theorem hasInfixAny_iff {n : Nat} (gens : List (List (Fin n))) (w : List (Fin n)) :
    hasInfixAny gens w = true ↔ HasMonomialInfix gens w := by
  simp only [hasInfixAny, List.any_eq_true, hasInfixBool_iff, HasMonomialInfix]

/-- Raw nonempty proper/full prefixes of all generators in `gens`. -/
def acPrefixTailRaw {n : Nat} (gens : List (List (Fin n))) : List (List (Fin n)) :=
  gens.flatMap fun m => (List.range m.length).map fun k => m.take (k + 1)

section
open Classical

/-- Deduplicated nonempty prefixes of generators in `gens`. -/
noncomputable def acPrefixTail {n : Nat} (gens : List (List (Fin n))) : List (List (Fin n)) :=
  (acPrefixTailRaw gens).dedup.filter (fun x => decide (x ≠ []))

/-- Full `[AC75]` prefix-state list for `gens`, with `[]` anchored at index `0`. -/
noncomputable def acPrefixes {n : Nat} (gens : List (List (Fin n))) : List (List (Fin n)) :=
  [] :: acPrefixTail gens

/-- Every element of `acPrefixes gens` satisfies `Nodup`. -/
theorem acPrefixes_nodup {n : Nat} (gens : List (List (Fin n))) :
    (acPrefixes gens).Nodup := by
  apply List.Nodup.cons
  · simp [acPrefixTail]
  · exact (List.nodup_dedup (acPrefixTailRaw gens)).filter _

/-- `acPrefixes gens` has at least `1` state (`[]` at index `0`). -/
theorem acPrefixes_length_pos {n : Nat} (gens : List (List (Fin n))) :
    0 < (acPrefixes gens).length :=
  Nat.zero_lt_succ _

/-- Total length of `acPrefixes gens` is at most `1 + ∑_{m ∈ gens} |m|`. -/
theorem acPrefixes_length_le {n : Nat} (gens : List (List (Fin n))) :
    (acPrefixes gens).length ≤ 1 + (gens.map List.length).sum := by
  rw [acPrefixes, List.length_cons, Nat.add_comm 1]
  apply Nat.add_le_add_right
  calc
    (acPrefixTail gens).length
      ≤ (acPrefixTailRaw gens).dedup.length := List.length_filter_le _ _
    _ ≤ (acPrefixTailRaw gens).length := (List.dedup_sublist _).length_le
    _ = (gens.map List.length).sum := by
        simp [acPrefixTailRaw, List.length_flatMap]

/-- Empty word `[]` belongs to `acPrefixes gens`. -/
theorem nil_mem_acPrefixes {n : Nat} (gens : List (List (Fin n))) :
    [] ∈ acPrefixes gens :=
  List.mem_cons_self

/-- Every nonempty prefix `m.take (k + 1)` (`m ∈ gens`, `k < m.length`) is in `acPrefixes gens`. -/
theorem take_succ_mem_acPrefixes {n : Nat} {gens : List (List (Fin n))}
    {m : List (Fin n)} (hm : m ∈ gens) {k : Nat} (hk : k < m.length) :
    m.take (k + 1) ∈ acPrefixes gens := by
  have hne : m.take (k + 1) ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_take, List.length_nil] at hlen
    omega
  have hraw : m.take (k + 1) ∈ acPrefixTailRaw gens := by
    rw [acPrefixTailRaw, List.mem_flatMap]
    exact ⟨m, hm, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩
  have hded : m.take (k + 1) ∈ (acPrefixTailRaw gens).dedup :=
    List.mem_dedup.mpr hraw
  have herase : m.take (k + 1) ∈ acPrefixTail gens :=
    List.mem_filter.mpr ⟨hded, decide_eq_true hne⟩
  exact List.mem_cons_of_mem _ herase

/-- Every element of `acPrefixes gens` is either `[]` or `m.take (k + 1)` for `m ∈ gens`. -/
theorem mem_acPrefixes_spec {n : Nat} {gens : List (List (Fin n))} {p : List (Fin n)}
    (hp : p ∈ acPrefixes gens) :
    p = [] ∨ ∃ m ∈ gens, ∃ k : Nat, k < m.length ∧ p = m.take (k + 1) := by
  rw [acPrefixes, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact Or.inl rfl
  · have hded : p ∈ (acPrefixTailRaw gens).dedup := (List.mem_filter.mp hp).1
    have hraw : p ∈ acPrefixTailRaw gens := List.mem_dedup.mp hded
    rw [acPrefixTailRaw, List.mem_flatMap] at hraw
    rcases hraw with ⟨m, hm, hmap⟩
    rw [List.mem_map] at hmap
    rcases hmap with ⟨k, hk, rfl⟩
    exact Or.inr ⟨m, hm, k, List.mem_range.mp hk, rfl⟩

/-- `acPrefixes gens` is closed under dropping the last character. -/
theorem dropLast_mem_acPrefixes {n : Nat} {gens : List (List (Fin n))} {p : List (Fin n)}
    (hp : p ∈ acPrefixes gens) : p.dropLast ∈ acPrefixes gens := by
  rcases mem_acPrefixes_spec hp with rfl | ⟨m, hm, k, hk, rfl⟩
  · exact nil_mem_acPrefixes gens
  · have hlen : (m.take (k + 1)).length = k + 1 := by
      rw [List.length_take]
      exact Nat.min_eq_left (Nat.succ_le_of_lt hk)
    rw [List.dropLast_eq_take, hlen, Nat.add_sub_cancel, List.take_take]
    have hmin : min k (k + 1) = k := Nat.min_eq_left (Nat.le_succ k)
    rw [hmin]
    cases k with
    | zero =>
        simpa using nil_mem_acPrefixes gens
    | succ k' =>
        exact take_succ_mem_acPrefixes hm (Nat.lt_of_succ_lt hk)

/-- Longest suffix of `x` that lies in `acPrefixes gens` (the `[AC75]` failure-chain target). -/
noncomputable def longestACPrefix {n : Nat} (gens : List (List (Fin n))) :
    List (Fin n) → List (Fin n)
  | [] => []
  | a :: xs =>
      if (a :: xs) ∈ acPrefixes gens then a :: xs else longestACPrefix gens xs

/-- `longestACPrefix gens x` always belongs to `acPrefixes gens`. -/
theorem longestACPrefix_mem {n : Nat} (gens : List (List (Fin n))) (x : List (Fin n)) :
    longestACPrefix gens x ∈ acPrefixes gens := by
  induction x with
  | nil => exact nil_mem_acPrefixes gens
  | cons a xs ih =>
      dsimp only [longestACPrefix]
      split_ifs with h
      · exact h
      · exact ih

/-- `longestACPrefix gens x` is a suffix of `x`. -/
theorem longestACPrefix_suffix {n : Nat} (gens : List (List (Fin n))) (x : List (Fin n)) :
    ∃ pre : List (Fin n), pre ++ longestACPrefix gens x = x := by
  induction x with
  | nil => exact ⟨[], rfl⟩
  | cons a xs ih =>
      dsimp only [longestACPrefix]
      split_ifs with h
      · exact ⟨[], rfl⟩
      · rcases ih with ⟨pre, hpre⟩
        exact ⟨a :: pre, congrArg (a :: ·) hpre⟩

/-- Every suffix `s` of `x` belonging to `acPrefixes gens` is a suffix of `longestACPrefix gens x`. -/
theorem longestACPrefix_max {n : Nat} (gens : List (List (Fin n))) {x s : List (Fin n)}
    (hsuf : ∃ pre : List (Fin n), pre ++ s = x) (hs : s ∈ acPrefixes gens) :
    ∃ pre : List (Fin n), pre ++ s = longestACPrefix gens x := by
  induction x generalizing s with
  | nil =>
      rcases hsuf with ⟨pre, hpre⟩
      rw [List.append_eq_nil_iff] at hpre
      exact ⟨[], by simp [longestACPrefix, hpre.2]⟩
  | cons a xs ih =>
      dsimp only [longestACPrefix]
      split_ifs with h
      · exact hsuf
      · rcases hsuf with ⟨pre, hpre⟩
        cases pre with
        | nil =>
            rw [List.nil_append] at hpre
            rw [← hpre] at h
            exact absurd hs h
        | cons b pre' =>
            rw [List.cons_append] at hpre
            injection hpre with _ htail
            exact ih ⟨pre', htail⟩ hs

/-- Find the `Fin l.length` index of a guaranteed member `x ∈ l`. -/
noncomputable def listFinIdx {α : Type*} (x : α) : (l : List α) → x ∈ l → Fin l.length
  | [], hx => absurd hx List.not_mem_nil
  | y :: ys, hx =>
      if h : x = y then ⟨0, Nat.zero_lt_succ _⟩
      else
        let idx := listFinIdx x ys ((List.mem_cons.mp hx).resolve_left h)
        ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩

/-- Indexing `l` at `listFinIdx x l hx` recovers `x`. -/
theorem listFinIdx_spec {α : Type*} (x : α) (l : List α) (hx : x ∈ l) :
    l[(listFinIdx x l hx).val]'(listFinIdx x l hx).isLt = x := by
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons y ys ih =>
      dsimp only [listFinIdx]
      split_ifs with h
      · exact h.symm
      · exact ih ((List.mem_cons.mp hx).resolve_left h)

/-- Word-level transition rule for `idealSubstringDFA`: absorbing once any generator has matched,
otherwise jumping to `longestACPrefix gens (u ++ [a])`. -/
noncomputable def acStepWord {n : Nat} (gens : List (List (Fin n)))
    (u : List (Fin n)) (a : Fin n) : List (Fin n) :=
  if hasInfixAny gens u = true then u else longestACPrefix gens (u ++ [a])

/-- `acStepWord` preserves membership in `acPrefixes gens`. -/
theorem acStepWord_mem {n : Nat} (gens : List (List (Fin n)))
    {u : List (Fin n)} (hu : u ∈ acPrefixes gens) (a : Fin n) :
    acStepWord gens u a ∈ acPrefixes gens := by
  dsimp only [acStepWord]
  split_ifs
  · exact hu
  · exact longestACPrefix_mem gens (u ++ [a])

/-- **Inline `[AC75]` Substring-Matching DFA (`idealSubstringDFA`):**
Recognizes `{w | ∃ m ∈ gens, m <:+: w}` using at most `1 + ∑_{m ∈ gens} |m|` states. -/
noncomputable def idealSubstringDFA {n : Nat} (gens : List (List (Fin n))) :
    RS59DFA (Fin (acPrefixes gens).length) (Fin n) where
  start := ⟨0, acPrefixes_length_pos gens⟩
  step q a :=
    listFinIdx (acStepWord gens (acPrefixes gens)[q.val] a) (acPrefixes gens)
      (acStepWord_mem gens (List.getElem_mem _) a)
  accept q := hasInfixAny gens (acPrefixes gens)[q.val]

-- Key helper: appending `[a]` makes `b` a suffix of `w ++ [a]` iff `b.dropLast` is a suffix of `w`.
private theorem suffix_snoc_of_dropLast {α : Type*} {b w : List α} {a : α}
    (hne : b ≠ []) (hsuf : ∃ pre, pre ++ b = w ++ [a]) :
    ∃ pre, pre ++ b.dropLast = w ∧ b = b.dropLast ++ [a] := by
  have hb_eq : b = b.dropLast ++ [b.getLast hne] := (List.dropLast_append_getLast hne).symm
  rcases hsuf with ⟨pre, hpre⟩
  have hpre' : (pre ++ b.dropLast) ++ [b.getLast hne] = w ++ [a] := by
    simpa [List.append_assoc] using hb_eq ▸ hpre
  have hlen : (pre ++ b.dropLast).length = w.length := by
    have hl := congrArg List.length hpre'
    simp only [List.length_append, List.length_singleton] at hl
    rw [List.length_append]
    omega
  have h1 := List.append_inj_left hpre' hlen
  have h2 := List.append_inj_right hpre' hlen
  injection h2 with ha _
  exact ⟨pre, h1, by rw [← ha]; exact hb_eq⟩

-- If `m` is an infix of `w ++ [a]` but not of `w`, then `m` is a nonempty suffix of `w ++ [a]`.
private theorem infix_snoc_of_not_infix {n : Nat} {gens : List (List (Fin n))}
    {w : List (Fin n)} {a : Fin n} (hnot : ¬ HasMonomialInfix gens w)
    (hinf : HasMonomialInfix gens (w ++ [a])) :
    ∃ m ∈ gens, m ≠ [] ∧ ∃ pre : List (Fin n), pre ++ m = w ++ [a] := by
  rcases hinf with ⟨m, hm, pre, suf, hEq⟩
  have hsuf_nil : suf = [] := by
    by_contra hsuf_ne
    have hsuf_decomp : suf = suf.dropLast ++ [suf.getLast hsuf_ne] :=
      (List.dropLast_append_getLast hsuf_ne).symm
    have hpre_eq : (pre ++ m ++ suf.dropLast) ++ [suf.getLast hsuf_ne] = w ++ [a] := by
      have hEq' : pre ++ m ++ (suf.dropLast ++ [suf.getLast hsuf_ne]) = w ++ [a] := by
        simpa [← hsuf_decomp] using hEq
      simpa [List.append_assoc] using hEq'
    have hlen : (pre ++ m ++ suf.dropLast).length = w.length := by
      have hl := congrArg List.length hpre_eq
      simp only [List.length_append, List.length_singleton] at hl
      rw [List.length_append, List.length_append]
      omega
    have hw_eq := List.append_inj_left hpre_eq hlen
    exact hnot ⟨m, hm, pre, suf.dropLast, hw_eq⟩
  have hm_ne : m ≠ [] := by
    intro hm_nil
    exact hnot ⟨m, hm, [], w, by simp [hm_nil]⟩
  subst hsuf_nil
  exact ⟨m, hm, hm_ne, pre, by simpa using hEq⟩

-- State invariant of `idealSubstringDFA`: accepts iff `HasMonomialInfix`, else tracks `longestACPrefix`.
private theorem idealSubstringDFA_invariant {n : Nat} (gens : List (List (Fin n)))
    (w : List (Fin n)) :
    let q := (idealSubstringDFA gens).eval w
    let u := (acPrefixes gens)[q.val]
    (HasMonomialInfix gens w ∧ hasInfixAny gens u = true) ∨
      (¬ HasMonomialInfix gens w ∧ hasInfixAny gens u = false ∧ u = longestACPrefix gens w) := by
  induction w using List.reverseRecOn with
  | nil =>
      change
        (HasMonomialInfix gens [] ∧ hasInfixAny gens [] = true) ∨
          (¬ HasMonomialInfix gens [] ∧ hasInfixAny gens [] = false ∧ [] = longestACPrefix gens [])
      by_cases hm : HasMonomialInfix gens []
      · exact Or.inl ⟨hm, (hasInfixAny_iff gens []).mpr hm⟩
      · have hno : hasInfixAny gens [] = false := by
          by_contra ht
          exact hm ((hasInfixAny_iff gens []).mp (Bool.eq_true_of_not_eq_false ht))
        exact Or.inr ⟨hm, hno, rfl⟩
  | append_singleton w a ih =>
      dsimp only
      dsimp only at ih
      have hnext :
          (acPrefixes gens)[((idealSubstringDFA gens).eval (w ++ [a])).val] =
            acStepWord gens (acPrefixes gens)[((idealSubstringDFA gens).eval w).val] a := by
        have hq :
            ((idealSubstringDFA gens).eval (w ++ [a])).val =
              ((idealSubstringDFA gens).step ((idealSubstringDFA gens).eval w) a).val := by
          congr 1
          rw [RS59DFA.eval_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
        have hlt_step :
            ((idealSubstringDFA gens).step ((idealSubstringDFA gens).eval w) a).val <
              (acPrefixes gens).length := Fin.isLt _
        have hlt_eval :
            ((idealSubstringDFA gens).eval (w ++ [a])).val < (acPrefixes gens).length :=
          Fin.isLt _
        have h1 :
            (acPrefixes gens)[((idealSubstringDFA gens).eval (w ++ [a])).val]? =
              some (acStepWord gens (acPrefixes gens)[((idealSubstringDFA gens).eval w).val] a) := by
          rw [hq, List.getElem?_eq_getElem hlt_step]
          exact congrArg some (listFinIdx_spec _ (acPrefixes gens)
            (acStepWord_mem gens (List.getElem_mem _) a))
        rw [List.getElem?_eq_getElem hlt_eval] at h1
        exact Option.some.inj h1
      rw [hnext]
      let u := (acPrefixes gens)[((idealSubstringDFA gens).eval w).val]
      change (HasMonomialInfix gens w ∧ hasInfixAny gens u = true) ∨
        (¬ HasMonomialInfix gens w ∧ hasInfixAny gens u = false ∧ u = longestACPrefix gens w) at ih
      change (HasMonomialInfix gens (w ++ [a]) ∧ hasInfixAny gens (acStepWord gens u a) = true) ∨
        (¬ HasMonomialInfix gens (w ++ [a]) ∧ hasInfixAny gens (acStepWord gens u a) = false ∧
          acStepWord gens u a = longestACPrefix gens (w ++ [a]))
      rcases ih with ⟨hw_inf, hu_true⟩ | ⟨hw_not, hu_false, hu_eq⟩
      · left
        have hw'_inf : HasMonomialInfix gens (w ++ [a]) := by
          rcases hw_inf with ⟨m, hm, pre, suf, rfl⟩
          exact ⟨m, hm, pre, suf ++ [a], by simp [List.append_assoc]⟩
        refine ⟨hw'_inf, ?_⟩
        simp only [acStepWord, hu_true, ite_true]
      · have hstep : acStepWord gens u a = longestACPrefix gens (u ++ [a]) := by
          simp only [acStepWord, hu_false, Bool.false_eq_true, ite_false]
        rw [hstep]
        by_cases hw' : HasMonomialInfix gens (w ++ [a])
        · left
          refine ⟨hw', ?_⟩
          rcases infix_snoc_of_not_infix hw_not hw' with ⟨m, hm, hm_ne, pre, hEq⟩
          rcases suffix_snoc_of_dropLast hm_ne ⟨pre, hEq⟩ with ⟨pre', hpre', hm_dl⟩
          have hm_mem : m ∈ acPrefixes gens := by
            have hlen_pos : 0 < m.length := List.length_pos_of_ne_nil hm_ne
            have htake : m = m.take ((m.length - 1) + 1) := by
              rw [Nat.sub_add_cancel hlen_pos, List.take_length]
            rw [htake]
            exact take_succ_mem_acPrefixes hm (Nat.sub_lt hlen_pos Nat.zero_lt_one)
          have hm_dl_mem : m.dropLast ∈ acPrefixes gens :=
            dropLast_mem_acPrefixes hm_mem
          have hm_dl_suf_u : ∃ p₁, p₁ ++ m.dropLast = u := by
            rw [hu_eq]
            exact longestACPrefix_max gens ⟨pre', hpre'⟩ hm_dl_mem
          rcases hm_dl_suf_u with ⟨p₁, hp₁⟩
          have hm_suf_ua : ∃ p₂, p₂ ++ m = u ++ [a] := by
            refine ⟨p₁, ?_⟩
            rw [hm_dl, ← List.append_assoc, hp₁]
          rcases longestACPrefix_max gens hm_suf_ua hm_mem with ⟨p₃, hp₃⟩
          exact (hasInfixAny_iff gens (longestACPrefix gens (u ++ [a]))).mpr
            ⟨m, hm, p₃, [], by simpa using hp₃⟩
        · right
          refine ⟨hw', ?_, ?_⟩
          · by_contra ht
            have hinf_ua := (hasInfixAny_iff gens (longestACPrefix gens (u ++ [a]))).mp
              (Bool.eq_true_of_not_eq_false ht)
            rcases hinf_ua with ⟨m, hm, p₁, p₂, hp⟩
            rcases longestACPrefix_suffix gens (u ++ [a]) with ⟨s₁, hs₁⟩
            rw [← hp] at hs₁
            rcases longestACPrefix_suffix gens w with ⟨s₂, hs₂⟩
            rw [← hu_eq] at hs₂
            apply hw'
            refine ⟨m, hm, s₂ ++ s₁ ++ p₁, p₂, ?_⟩
            calc
              (s₂ ++ s₁ ++ p₁) ++ m ++ p₂
                = s₂ ++ (s₁ ++ (p₁ ++ m ++ p₂)) := by simp [List.append_assoc]
              _ = s₂ ++ (u ++ [a]) := by rw [hs₁]
              _ = (s₂ ++ u) ++ [a] := by simp [List.append_assoc]
              _ = w ++ [a] := by rw [hs₂]
          · have hsuf_u : ∃ pre, pre ++ u = w := by
              rw [hu_eq]; exact longestACPrefix_suffix gens w
            rcases hsuf_u with ⟨pre_u, hpre_u⟩
            rcases longestACPrefix_suffix gens (u ++ [a]) with ⟨pre_u', hpre_u'⟩
            have hu'_suf_wa : ∃ pre, pre ++ longestACPrefix gens (u ++ [a]) = w ++ [a] := by
              refine ⟨pre_u ++ pre_u', ?_⟩
              calc
                (pre_u ++ pre_u') ++ longestACPrefix gens (u ++ [a])
                  = pre_u ++ (pre_u' ++ longestACPrefix gens (u ++ [a])) := by simp [List.append_assoc]
                _ = pre_u ++ (u ++ [a]) := by rw [hpre_u']
                _ = (pre_u ++ u) ++ [a] := by simp [List.append_assoc]
                _ = w ++ [a] := by rw [hpre_u]
            rcases longestACPrefix_max gens hu'_suf_wa (longestACPrefix_mem gens (u ++ [a])) with
              ⟨s₁, hs₁⟩
            have hp_suf_u' : ∃ s₂, s₂ ++ longestACPrefix gens (w ++ [a]) =
                longestACPrefix gens (u ++ [a]) := by
              set p := longestACPrefix gens (w ++ [a])
              by_cases hp_nil : p = []
              · exact ⟨longestACPrefix gens (u ++ [a]), by simp [hp_nil]⟩
              · rcases suffix_snoc_of_dropLast hp_nil (longestACPrefix_suffix gens (w ++ [a])) with
                  ⟨pre_p, hpre_p, hp_dl⟩
                have hp_dl_mem : p.dropLast ∈ acPrefixes gens :=
                  dropLast_mem_acPrefixes (longestACPrefix_mem gens (w ++ [a]))
                have hp_dl_suf_u : ∃ q₁, q₁ ++ p.dropLast = u := by
                  rw [hu_eq]
                  exact longestACPrefix_max gens ⟨pre_p, hpre_p⟩ hp_dl_mem
                rcases hp_dl_suf_u with ⟨q₁, hq₁⟩
                have hp_suf_ua : ∃ q₂, q₂ ++ p = u ++ [a] := by
                  refine ⟨q₁, ?_⟩
                  rw [hp_dl, ← List.append_assoc, hq₁]
                exact longestACPrefix_max gens hp_suf_ua (longestACPrefix_mem gens (w ++ [a]))
            rcases hp_suf_u' with ⟨s₂, hs₂⟩
            have hcat : s₂ ++ (s₁ ++ longestACPrefix gens (u ++ [a])) =
                longestACPrefix gens (u ++ [a]) := by
              rw [hs₁, hs₂]
            have hlen := congrArg List.length hcat
            rw [List.length_append, List.length_append] at hlen
            have hs₁_nil : s₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
            simpa [hs₁_nil] using hs₁

/-- **Inline `[AC75]` Correctness (`idealSubstringDFA_accepts_iff`):**
`idealSubstringDFA gens` accepts `w` if and only if some generator `m ∈ gens` is an infix of `w`. -/
theorem idealSubstringDFA_accepts_iff {n : Nat} (gens : List (List (Fin n))) (w : List (Fin n)) :
    (idealSubstringDFA gens).accepts w ↔ HasMonomialInfix gens w := by
  change hasInfixAny gens (acPrefixes gens)[((idealSubstringDFA gens).eval w).val] = true ↔
    HasMonomialInfix gens w
  rcases idealSubstringDFA_invariant gens w with ⟨hw, hu⟩ | ⟨hw, hu, _⟩
  · simp [hw, hu]
  · simp [hw, hu]

/-- Quotienting `f` by `idealSubstringDFA gens` kills all non-ideal monomials, so
`InMonomialIdeal gens f ↔ polyModDFA (idealSubstringDFA gens) f = 0`. -/
theorem inMonomialIdeal_iff_polyModDFA_eq_zero {F : Type*} [Semiring F] {n : Nat}
    (gens : List (List (Fin n))) (f : Nisan91NonCommABPCore.NCPoly F n) :
    InMonomialIdeal gens f ↔ polyModDFA (idealSubstringDFA gens) f = 0 := by
  constructor
  · intro hf
    apply ncCoeff_ext
    intro w
    rw [ncCoeff_polyModDFA, ncCoeff_zero]
    split_ifs with hacc
    · rfl
    · have hnot : ¬ HasMonomialInfix gens w := by
        intro hinf
        exact hacc ((idealSubstringDFA_accepts_iff gens w).mpr hinf)
      by_contra hne
      exact hnot (hf w hne)
  · intro hzero w hne
    have h0 := congrArg (ncCoeff w) hzero
    rw [ncCoeff_polyModDFA, ncCoeff_zero] at h0
    split_ifs at h0 with hacc
    · exact (idealSubstringDFA_accepts_iff gens w).mp hacc
    · exact absurd h0 hne

/-- `ModMonomialIdealEq gens f g ↔ polyModDFA (idealSubstringDFA gens) f = polyModDFA ... g`. -/
theorem modMonomialIdealEq_iff_polyModDFA_eq {F : Type*} [Semiring F] {n : Nat}
    (gens : List (List (Fin n))) (f g : Nisan91NonCommABPCore.NCPoly F n) :
    ModMonomialIdealEq gens f g ↔
      polyModDFA (idealSubstringDFA gens) f = polyModDFA (idealSubstringDFA gens) g := by
  constructor
  · intro hmod
    apply ncCoeff_ext
    intro w
    rw [ncCoeff_polyModDFA, ncCoeff_polyModDFA]
    split_ifs with hacc
    · rfl
    · exact hmod w fun hinf => hacc ((idealSubstringDFA_accepts_iff gens w).mpr hinf)
  · intro heq w hnot
    have h0 := congrArg (ncCoeff w) heq
    rw [ncCoeff_polyModDFA, ncCoeff_polyModDFA] at h0
    have hnot_acc : ¬ (idealSubstringDFA gens).accepts w :=
      fun hacc => hnot ((idealSubstringDFA_accepts_iff gens w).mp hacc)
    simpa [hnot_acc] using h0

/-- **Theorem 13(1) (`thm13_ncabp_ideal_zero_test_iff`):**
Over every field `F`, deterministic Raz–Shpilka PIT on the DFA-filtered ABP decides membership
of `P.evalFormal` in the monomial ideal `⟨gens⟩` with no auxiliary pre-built automaton. -/
theorem thm13_ncabp_ideal_zero_test_iff {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (gens : List (List (Fin n))) (P : HomogNCABP F n d W) :
    abpDFAFilterZeroTest (idealSubstringDFA gens) P false = true ↔
      InMonomialIdeal gens P.evalFormal := by
  rw [thm1_cor1_abp_pit_modDFA]
  exact (inMonomialIdeal_iff_polyModDFA_eq_zero gens P.evalFormal).symm

/-- Explicit arithmetic-operation-counted wrapper for `Theorem 13(1)` (`abpDFAFilterZeroTest`). -/
noncomputable def abpIdealZeroTestCounted {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (gens : List (List (Fin n))) (P : HomogNCABP F n d W) : OpCounted Bool :=
  razShpilkaZeroTestCounted (abpFilterDFA (idealSubstringDFA gens) P false)

/-- **Theorem 13(1) Op-Count Bound (`thm13_ncabp_ideal_opCount_le`):**
`abpIdealZeroTestCounted gens P` uses at most `O(d · n · (W · (1 + ∑ |m_i|))^3)` field ops. -/
theorem thm13_ncabp_ideal_opCount_le {F : Type*} [Field F] [DecidableEq F] {n d W : Nat}
    (gens : List (List (Fin n))) (P : HomogNCABP F n d W) :
    let S := 1 + (gens.map List.length).sum
    (abpIdealZeroTestCounted gens P).ops ≤
      6 * d * n * (W * S) ^ 3 + 2 * (W * S) ^ 2 + W * S + 1 := by
  have hs : (acPrefixes gens).length ≤ 1 + (gens.map List.length).sum :=
    acPrefixes_length_le gens
  have hbound := raz_shpilka_opCount_bound (abpFilterDFA (idealSubstringDFA gens) P false)
  dsimp only [abpIdealZeroTestCounted]
  calc
    (razShpilkaZeroTestCounted (abpFilterDFA (idealSubstringDFA gens) P false)).ops
      ≤ 6 * d * n * (W * (acPrefixes gens).length) ^ 3 +
          2 * (W * (acPrefixes gens).length) ^ 2 + W * (acPrefixes gens).length + 1 := hbound
    _ ≤ 6 * d * n * (W * (1 + (gens.map List.length).sum)) ^ 3 +
          2 * (W * (1 + (gens.map List.length).sum)) ^ 2 +
          W * (1 + (gens.map List.length).sum) + 1 := by
        gcongr

/-- **Theorem 13(2) (`thm13_formula_ideal_zero_test_iff`):**
Over every field `F`, `ncFormulaDFAFilterZeroTest` decides `Fform.evalFormal ∈ ⟨gens⟩`. -/
theorem thm13_formula_ideal_zero_test_iff {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (gens : List (List (Fin n))) (Fform : NonCommutativeFormulaAndABP.NCFormula F n) :
    ncFormulaDFAFilterZeroTest (idealSubstringDFA gens) Fform false = true ↔
      InMonomialIdeal gens Fform.evalFormal := by
  rw [ncFormulaDFAFilterZeroTest_mod_iff]
  exact (inMonomialIdeal_iff_polyModDFA_eq_zero gens Fform.evalFormal).symm

/-- **Theorem 13(3) (`thm13_monotone_rat_ideal_zero_test_iff`):**
For any monotone `NCCircuit ℚ n`, splitting against `idealSubstringDFA gens` preserves
monotonicity with `poly(C.size, ∑ |m_i|)` gates and makes `C.evalOut ∈ ⟨gens⟩` equivalent to
vanishing at the all-ones input `(1, …, 1)`. -/
theorem thm13_monotone_rat_ideal_zero_test_iff {n : Nat}
    (gens : List (List (Fin n))) (C : NCCircuit ℚ n) (hmono : IsMonotoneCircuit C) :
    let C' := circuitSplitDFA (idealSubstringDFA gens) C false
    IsMonotoneCircuit C' ∧
      C'.size ≤
        1 + 2 * C.size * (1 + (gens.map List.length).sum) ^ 3 +
          (1 + (gens.map List.length).sum) ∧
      (InMonomialIdeal gens C.evalOut ↔ circEvalPoint C' (fun _ : Fin n => (1 : ℚ)) = 0) := by
  let A := idealSubstringDFA gens
  let C' := circuitSplitDFA A C false
  have hmono' : IsMonotoneCircuit C' := circuitSplitDFA_monotone A C false hmono
  have hs : (acPrefixes gens).length ≤ 1 + (gens.map List.length).sum :=
    acPrefixes_length_le gens
  have hsize : C'.size ≤
      1 + 2 * C.size * (1 + (gens.map List.length).sum) ^ 3 +
        (1 + (gens.map List.length).sum) := by
    calc
      C'.size ≤ 1 + 2 * C.size * (acPrefixes gens).length ^ 3 + (acPrefixes gens).length :=
        circuitSplitDFA_size_le A C false
      _ ≤ 1 + 2 * C.size * (1 + (gens.map List.length).sum) ^ 3 +
          (1 + (gens.map List.length).sum) := by gcongr
  have heval : C'.evalOut = polyModDFA A C.evalOut := by
    simpa [C', A] using circuitSplitDFA_evalOut A C false
  refine ⟨hmono', hsize, ?_⟩
  rw [inMonomialIdeal_iff_polyModDFA_eq_zero, ← heval]
  exact (monotone_evalPoint_ones_eq_zero_iff C' hmono').symm

/-- **Theorem 13 Negative Control (`thm13_zmod2_negative_control`):**
Over `ZMod 2`, a purely additive (no negation) formula can evaluate to `0` at `(1, …, 1)` while
still lying outside the monomial ideal `⟨gens⟩`, showing characteristic `0` (`ℚ≥0`) is essential
for the all-ones membership criterion. -/
theorem thm13_zmod2_negative_control :
    let Fform : NonCommutativeFormulaAndABP.NCFormula (ZMod 2) 2 :=
      .add (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩)
    let gens : List (List (Fin 2)) := [[⟨0, by decide⟩, ⟨1, by decide⟩]]
    Fform.evalPoint (fun _ => 1) = 0 ∧ ¬ InMonomialIdeal gens Fform.evalFormal := by
  dsimp only
  constructor
  · decide
  · intro hin
    have hc : ncCoeff [⟨0, by decide⟩]
        ((NonCommutativeFormulaAndABP.NCFormula.add
          (.var ⟨0, by decide⟩) (.var ⟨1, by decide⟩) :
          NonCommutativeFormulaAndABP.NCFormula (ZMod 2) 2).evalFormal :
          Nisan91NonCommABPCore.NCPoly (ZMod 2) 2) = 1 := by
      change ncCoeff [⟨0, by decide⟩] (ncVar (ZMod 2) ⟨0, by decide⟩ + ncVar (ZMod 2) ⟨1, by decide⟩) = 1
      rw [ncCoeff_add, ncCoeff_ncVar, ncCoeff_ncVar]
      decide
    have hinf := hin [⟨0, by decide⟩] (by rw [hc]; decide)
    rcases hinf with ⟨m, hm, pre, suf, hEq⟩
    rw [List.mem_singleton] at hm
    subst hm
    have hlen := congrArg List.length hEq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega

end

/-! ## Section 3: Commutative `Perm_n` Congruence Modulo `O(n³)` Generators (`Theorem 15`) -/

/-- The `O(n²)` row-product formula `∏_{r < n} ∑_{c < n} x_{r,c}` over `n * n` matrix variables. -/
def permRowProdFormula (F : Type*) [Semiring F] (n : Nat) :
    NonCommutativeFormulaAndABP.NCFormula F (n * n) :=
  NonCommutativeFormulaAndABP.NCFormula.listProd ((List.finRange n).map fun r =>
    NonCommutativeFormulaAndABP.NCFormula.listSum ((List.finRange n).map fun c =>
      .var (matVarIdx n r c)))

-- Size bound for `NCFormula.listSum`.
private theorem size_listSum_le {F : Type*} [Zero F] {n : Nat}
    (xs : List (NonCommutativeFormulaAndABP.NCFormula F n)) (B : Nat)
    (hxs : ∀ x ∈ xs, NonCommutativeFormulaAndABP.NCFormula.size x ≤ B) :
    NonCommutativeFormulaAndABP.NCFormula.size (NonCommutativeFormulaAndABP.NCFormula.listSum xs) ≤
      xs.length * (B + 2) + 1 := by
  induction xs with
  | nil => simp [NonCommutativeFormulaAndABP.NCFormula.listSum, NonCommutativeFormulaAndABP.NCFormula.size]
  | cons x xs ih =>
      have hx : NonCommutativeFormulaAndABP.NCFormula.size x ≤ B := hxs x List.mem_cons_self
      have htail :
          NonCommutativeFormulaAndABP.NCFormula.size (NonCommutativeFormulaAndABP.NCFormula.listSum xs) ≤
            xs.length * (B + 2) + 1 :=
        ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      cases xs with
      | nil =>
          simp only [NonCommutativeFormulaAndABP.NCFormula.listSum, List.length_singleton]
          omega
      | cons y ys =>
          simp only [NonCommutativeFormulaAndABP.NCFormula.listSum, NonCommutativeFormulaAndABP.NCFormula.size,
            List.length_cons] at htail ⊢
          nlinarith

-- Size bound for `NCFormula.listProd`.
private theorem size_listProd_le {F : Type*} [One F] {n : Nat}
    (xs : List (NonCommutativeFormulaAndABP.NCFormula F n)) (B : Nat)
    (hxs : ∀ x ∈ xs, NonCommutativeFormulaAndABP.NCFormula.size x ≤ B) :
    NonCommutativeFormulaAndABP.NCFormula.size (NonCommutativeFormulaAndABP.NCFormula.listProd xs) ≤
      xs.length * (B + 2) + 1 := by
  induction xs with
  | nil => simp [NonCommutativeFormulaAndABP.NCFormula.listProd, NonCommutativeFormulaAndABP.NCFormula.size]
  | cons x xs ih =>
      have hx : NonCommutativeFormulaAndABP.NCFormula.size x ≤ B := hxs x List.mem_cons_self
      have htail :
          NonCommutativeFormulaAndABP.NCFormula.size (NonCommutativeFormulaAndABP.NCFormula.listProd xs) ≤
            xs.length * (B + 2) + 1 :=
        ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      cases xs with
      | nil =>
          simp only [NonCommutativeFormulaAndABP.NCFormula.listProd, List.length_singleton]
          omega
      | cons y ys =>
          simp only [NonCommutativeFormulaAndABP.NCFormula.listProd, NonCommutativeFormulaAndABP.NCFormula.size,
            List.length_cons] at htail ⊢
          nlinarith

/-- Syntactic size of `permRowProdFormula F n` is `≤ 3 * n * n + 3 * n + 1` (`O(n²)`). -/
theorem permRowProdFormula_size_le (F : Type*) [Semiring F] (n : Nat) :
    NonCommutativeFormulaAndABP.NCFormula.size (permRowProdFormula F n) ≤ 3 * n * n + 3 * n + 1 := by
  have hrow : ∀ r : Fin n,
      NonCommutativeFormulaAndABP.NCFormula.size
        (NonCommutativeFormulaAndABP.NCFormula.listSum ((List.finRange n).map fun c : Fin n =>
          (NonCommutativeFormulaAndABP.NCFormula.var (matVarIdx n r c) :
            NonCommutativeFormulaAndABP.NCFormula F (n * n)))) ≤
        3 * n + 1 := by
    intro r
    have hb := size_listSum_le
      ((List.finRange n).map fun c : Fin n =>
        (NonCommutativeFormulaAndABP.NCFormula.var (matVarIdx n r c) :
          NonCommutativeFormulaAndABP.NCFormula F (n * n)))
      1 (by
        intro x hx
        rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
        simp [NonCommutativeFormulaAndABP.NCFormula.size])
    simpa [List.length_map, List.length_finRange, Nat.mul_comm] using hb
  have hprod := size_listProd_le
    ((List.finRange n).map fun r : Fin n =>
      NonCommutativeFormulaAndABP.NCFormula.listSum ((List.finRange n).map fun c : Fin n =>
        (NonCommutativeFormulaAndABP.NCFormula.var (matVarIdx n r c) :
          NonCommutativeFormulaAndABP.NCFormula F (n * n))))
    (3 * n + 1) (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
      exact hrow r)
  simp only [List.length_map, List.length_finRange] at hprod
  calc
    NonCommutativeFormulaAndABP.NCFormula.size (permRowProdFormula F n)
      ≤ n * ((3 * n + 1) + 2) + 1 := hprod
    _ = 3 * n * n + 3 * n + 1 := by ring

-- Formal evaluation of `NCFormula.listSum`.
private theorem evalFormal_listSum {F : Type*} [CommRing F] {n : Nat}
    (xs : List (NonCommutativeFormulaAndABP.NCFormula F n)) :
    (NonCommutativeFormulaAndABP.NCFormula.listSum xs).evalFormal =
      (xs.map NonCommutativeFormulaAndABP.NCFormula.evalFormal).sum := by
  induction xs with
  | nil =>
      simp [NonCommutativeFormulaAndABP.NCFormula.listSum,
        NonCommutativeFormulaAndABP.NCFormula.evalFormal, ncC_eq_single, MonoidAlgebra.single_zero]
  | cons x xs ih =>
      cases xs with
      | nil => simp [NonCommutativeFormulaAndABP.NCFormula.listSum]
      | cons y ys =>
          simp only [NonCommutativeFormulaAndABP.NCFormula.listSum,
            NonCommutativeFormulaAndABP.NCFormula.evalFormal, List.map_cons, List.sum_cons] at ih ⊢
          rw [ih]

-- Formal evaluation of `NCFormula.listProd`.
private theorem evalFormal_listProd {F : Type*} [CommRing F] {n : Nat}
    (xs : List (NonCommutativeFormulaAndABP.NCFormula F n)) :
    (NonCommutativeFormulaAndABP.NCFormula.listProd xs).evalFormal =
      (xs.map NonCommutativeFormulaAndABP.NCFormula.evalFormal).prod := by
  induction xs with
  | nil =>
      simp only [NonCommutativeFormulaAndABP.NCFormula.listProd,
        NonCommutativeFormulaAndABP.NCFormula.evalFormal, List.map_nil, List.prod_nil,
        ncC_eq_single]
      exact MonoidAlgebra.one_def.symm
  | cons x xs ih =>
      cases xs with
      | nil => simp [NonCommutativeFormulaAndABP.NCFormula.listProd]
      | cons y ys =>
          simp only [NonCommutativeFormulaAndABP.NCFormula.listProd,
            NonCommutativeFormulaAndABP.NCFormula.evalFormal, List.map_cons, List.prod_cons] at ih ⊢
          rw [ih]

/-- Degree-2 same-column monomial generators `x_{r₁, c} x_{r₂, c}` (`r₁ < r₂`, `c < n`). -/
def commPermIdealGens (n : Nat) : List (List (Fin (n * n))) :=
  (List.finRange n).flatMap fun r₁ =>
    (List.finRange n).flatMap fun r₂ =>
      if r₁.val < r₂.val then
        (List.finRange n).map fun c => [matVarIdx n r₁ c, matVarIdx n r₂ c]
      else []

/-- Number of same-column degree-2 generators in `commPermIdealGens n` is at most `n³`. -/
theorem commPermIdealGens_length_le (n : Nat) :
    (commPermIdealGens n).length ≤ n * n * n := by
  have hrow : ∀ r₁ : Fin n,
      ((List.finRange n).flatMap fun r₂ : Fin n =>
        if r₁.val < r₂.val then
          (List.finRange n).map fun c => [matVarIdx n r₁ c, matVarIdx n r₂ c]
        else []).length ≤ n * n := by
    intro r₁
    rw [List.length_flatMap]
    calc
      ((List.finRange n).map fun r₂ : Fin n =>
        (if r₁.val < r₂.val then
          (List.finRange n).map fun c => [matVarIdx n r₁ c, matVarIdx n r₂ c]
        else []).length).sum
        ≤ ((List.finRange n).map fun _ : Fin n => n).sum := by
            apply List.sum_le_sum
            intro r₂ _
            split_ifs <;> simp [List.length_finRange]
      _ = n * n := by simp [List.length_finRange]
  rw [commPermIdealGens, List.length_flatMap]
  calc
    ((List.finRange n).map _).sum ≤ ((List.finRange n).map fun _ : Fin n => n * n).sum := by
        apply List.sum_le_sum
        intro r₁ _
        exact hrow r₁
    _ = n * n * n := by simp [List.length_finRange, Nat.mul_assoc]

/-- Commutative ideal in `MvPolynomial (Fin (n * n)) F` generated by `commPermIdealGens n`. -/
noncomputable def commPermIdeal (F : Type*) [CommRing F] (n : Nat) :
    Ideal (MvPolynomial (Fin (n * n)) F) :=
  Ideal.span { p | ∃ m ∈ commPermIdealGens n, p = (m.map MvPolynomial.X).prod }

-- Helper: a non-injective function `Fin n → Fin n` yields a product in `commPermIdeal F n`.
private theorem prod_mvVar_mem_commPermIdeal_of_not_inj {F : Type*} [CommRing F] {n : Nat}
    {f : Fin n → Fin n} (hninj : ¬ Function.Injective f) :
    (∏ r : Fin n, MvPolynomial.X (matVarIdx n r (f r)) : MvPolynomial (Fin (n * n)) F) ∈
      commPermIdeal F n := by
  have hex : ∃ r₁ r₂ : Fin n, r₁ ≠ r₂ ∧ f r₁ = f r₂ := by
    by_contra hno
    apply hninj
    intro a b hab
    by_contra hne
    exact hno ⟨a, b, hne, hab⟩
  rcases hex with ⟨r₁, r₂, hne, hfeq⟩
  obtain ⟨a, b, hab, ha_eq⟩ :
      ∃ a b : Fin n, a.val < b.val ∧ f a = f b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨r₁, r₂, hlt, hfeq⟩
    · exact ⟨r₂, r₁, hgt, hfeq.symm⟩
  have hab_ne : a ≠ b := Fin.ne_of_val_ne (Nat.ne_of_lt hab)
  have hgen_mem : ([matVarIdx n a (f a), matVarIdx n b (f a)] : List (Fin (n * n))) ∈
      commPermIdealGens n := by
    simp only [commPermIdealGens, List.mem_flatMap, List.mem_finRange, true_and]
    refine ⟨a, b, ?_⟩
    simp only [hab, ↓reduceIte, List.mem_map, List.mem_finRange, true_and]
    exact ⟨f a, rfl⟩
  have hprod_mem : (MvPolynomial.X (matVarIdx n a (f a)) * MvPolynomial.X (matVarIdx n b (f a)) :
      MvPolynomial (Fin (n * n)) F) ∈ commPermIdeal F n := by
    apply Ideal.subset_span
    refine ⟨[matVarIdx n a (f a), matVarIdx n b (f a)], hgen_mem, ?_⟩
    simp
  have hsplit : (∏ r : Fin n, MvPolynomial.X (matVarIdx n r (f r)) :
      MvPolynomial (Fin (n * n)) F) =
      (MvPolynomial.X (matVarIdx n a (f a)) * MvPolynomial.X (matVarIdx n b (f a))) *
        (∏ r ∈ (Finset.univ.erase a).erase b, MvPolynomial.X (matVarIdx n r (f r))) := by
    have hb_mem : b ∈ (Finset.univ.erase a : Finset (Fin n)) :=
      Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_univ b⟩
    have ha_mem : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ a
    rw [← Finset.mul_prod_erase Finset.univ _ ha_mem]
    rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_mem]
    rw [ha_eq, mul_assoc]
  rw [hsplit]
  exact (commPermIdeal F n).mul_mem_right _ hprod_mem

/-- **Theorem 15 (`thm15_comm_perm_mod_ideal`):**
After abelianization to `MvPolynomial (Fin (n * n)) F`, the `O(n²)` row-product formula
`permRowProdFormula F n` equals `ncPerm F n` modulo the `O(n³)` degree-2 same-column ideal
`commPermIdeal F n`. -/
theorem thm15_comm_perm_mod_ideal (F : Type*) [CommRing F] (n : Nat) :
    ncToMvPoly ((permRowProdFormula F n).evalFormal : Nisan91NonCommABPCore.NCPoly F (n * n)) -
      ncToMvPoly (ncPerm F n) ∈ commPermIdeal F n := by
  have hmv_form :
      ncToMvPoly ((permRowProdFormula F n).evalFormal : Nisan91NonCommABPCore.NCPoly F (n * n)) =
        ∑ f : Fin n → Fin n, ∏ r : Fin n, MvPolynomial.X (matVarIdx n r (f r)) := by
    have hprod_fin :
        ((permRowProdFormula F n).evalFormal : Nisan91NonCommABPCore.NCPoly F (n * n)) =
          ((List.finRange n).map fun r : Fin n =>
            ((List.finRange n).map fun c : Fin n => ncVar F (matVarIdx n r c)).sum).prod := by
      dsimp only [permRowProdFormula]
      rw [evalFormal_listProd, List.map_map]
      simp only [Function.comp_def, evalFormal_listSum, List.map_map]
      rfl
    rw [hprod_fin, map_list_prod, List.map_map]
    simp only [Function.comp_def, map_list_sum, List.map_map, ncToMvPoly_ncVar]
    have hprod_eq :
        ((List.finRange n).map fun r : Fin n =>
          ((List.finRange n).map fun c : Fin n =>
            (MvPolynomial.X (matVarIdx n r c) : MvPolynomial (Fin (n * n)) F)).sum).prod =
          ∏ r : Fin n, ∑ c : Fin n, MvPolynomial.X (matVarIdx n r c) := by
      have hsum_eq : ∀ r : Fin n,
          ((List.finRange n).map fun c : Fin n =>
            (MvPolynomial.X (matVarIdx n r c) : MvPolynomial (Fin (n * n)) F)).sum =
            ∑ c : Fin n, MvPolynomial.X (matVarIdx n r c) := fun r => by
        rw [← Fin.sum_univ_def]
      simp_rw [hsum_eq]
      rw [← Fin.prod_univ_def]
    rw [hprod_eq]
    exact Fintype.prod_sum (fun r c => (MvPolynomial.X (matVarIdx n r c) : MvPolynomial (Fin (n * n)) F))
  have hmv_perm :
      ncToMvPoly (ncPerm F n) =
        ∑ σ : Equiv.Perm (Fin n), ∏ r : Fin n, MvPolynomial.X (matVarIdx n r (σ r)) := by
    rw [ncPerm, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hmon : ncMonomial (List.ofFn (permWord n σ)) (1 : F) =
        ((List.ofFn (permWord n σ)).map (ncVar F)).prod := by
      clear hmv_form
      generalize List.ofFn (permWord n σ) = w
      induction w with
      | nil =>
          change ncMonomial [] (1 : F) = 1
          rw [ncMonomial]
          exact MonoidAlgebra.one_def.symm
      | cons a xs ih =>
          rw [List.map_cons, List.prod_cons, ← ih]
          have h1 : ncVar F a * ncMonomial xs (1 : F) = ncMonomial (a :: xs) (1 : F) := by
            simp only [ncVar, ncMonomial, MonoidAlgebra.single_mul_single, mul_one]
            congr 1
          exact h1.symm
    rw [hmon, map_list_prod, List.map_map]
    simp only [Function.comp_def, ncToMvPoly_ncVar]
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  rw [hmv_form, hmv_perm]
  classical
  have hinj_sum :
      (∑ σ : Equiv.Perm (Fin n), ∏ r : Fin n, MvPolynomial.X (matVarIdx n r (σ r)) :
        MvPolynomial (Fin (n * n)) F) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n => Function.Injective f),
          ∏ r : Fin n, MvPolynomial.X (matVarIdx n r (f r)) := by
    symm
    refine Finset.sum_bij (fun f hf => Equiv.ofBijective f (Finite.injective_iff_bijective.mp
        (Finset.mem_filter.mp hf).2)) ?_ ?_ ?_ ?_
    · intro f _
      exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ hEq
      funext r
      exact congrArg (fun (σ : Equiv.Perm (Fin n)) => σ r) hEq
    · intro σ _
      exact ⟨(σ : Fin n → Fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩,
        Equiv.ext fun _ => rfl⟩
    · intro f _
      rfl
  rw [hinj_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun f : Fin n → Fin n => Function.Injective f)]
  rw [add_sub_cancel_left]
  apply (commPermIdeal F n).sum_mem
  intro f hf
  exact prod_mvVar_mem_commPermIdeal_of_not_inj (Finset.mem_filter.mp hf).2

/-! ## Section 4: Repaired Monomial-Ideal `Perm_n` Lower Bound (`Corollary 2`) -/

/-- Filter generators to lengths `≤ n` (longer generators cannot occur as infixes in length-`n` words). -/
def gensDegLe (n : Nat) (gens : List (List (Fin (n * n)))) : List (List (Fin (n * n))) :=
  gens.filter (·.length ≤ n)

/-- On length-`n` words, `HasMonomialInfix (gensDegLe n gens)` coincides with `HasMonomialInfix gens`. -/
theorem hasMonomialInfix_gensDegLe_iff {n : Nat} (gens : List (List (Fin (n * n))))
    {w : List (Fin (n * n))} (hw : w.length = n) :
    HasMonomialInfix (gensDegLe n gens) w ↔ HasMonomialInfix gens w := by
  constructor
  · rintro ⟨m, hm, u, v, huv⟩
    exact ⟨m, (List.mem_filter.mp hm).1, u, v, huv⟩
  · rintro ⟨m, hm, u, v, huv⟩
    have hm_le : m.length ≤ n := by
      have hlen := congrArg List.length huv
      simp only [List.length_append] at hlen
      omega
    exact ⟨m, List.mem_filter.mpr ⟨hm, by simpa using hm_le⟩, u, v, huv⟩

/-- `idealSubstringDFA (gensDegLe n gens)` has at most `1 + gens.length * n` states. -/
theorem acPrefixes_gensDegLe_length_le (n : Nat) (gens : List (List (Fin (n * n)))) :
    (acPrefixes (gensDegLe n gens)).length ≤ 1 + gens.length * n := by
  calc
    (acPrefixes (gensDegLe n gens)).length
      ≤ 1 + ((gensDegLe n gens).map List.length).sum := acPrefixes_length_le _
    _ ≤ 1 + ((gensDegLe n gens).map fun _ => n).sum := by
        apply Nat.add_le_add_left
        apply List.sum_le_sum
        intro m hm
        exact decide_eq_true_eq.mp (List.mem_filter.mp hm).2
    _ = 1 + (gensDegLe n gens).length * n := by simp
    _ ≤ 1 + gens.length * n := by
        gcongr
        exact List.length_filter_le _ _

/-- **Repaired Corollary 2 (Congruence Form, `cor2_monomial_ideal_perm_congr_lb`):**
Over every field `F`, any layered `NCABP F (n * n) n` agreeing with `ncPerm F n` modulo `⟨gens⟩`
while keeping every permutation word outside `⟨gens⟩` satisfies `2^n ≤ P.totalSize * (1 + r * n)`
(where `r = gens.length`). -/
theorem cor2_monomial_ideal_perm_congr_lb {F : Type*} [Field F] {n : Nat}
    (gens : List (List (Fin (n * n)))) (P : NCABP F (n * n) n)
    (hmod : ModMonomialIdealEq gens P.evalPoly (ncPerm F n))
    (hsurv : ∀ σ : Equiv.Perm (Fin n), ¬ HasMonomialInfix gens (List.ofFn (permWord n σ))) :
    2 ^ n ≤ P.totalSize * (1 + gens.length * n) := by
  let gens' := gensDegLe n gens
  let A := idealSubstringDFA gens'
  let B := ncabpFilterDFA A P false
  have hnisan : ∀ k : Fin (n + 1),
      nisanMat B.evalPoly n k.val = nisanMat (ncPerm F n) n k.val := by
    intro k
    ext u v
    change ncCoeff (List.ofFn u ++ List.ofFn v) B.evalPoly =
      ncCoeff (List.ofFn u ++ List.ofFn v) (ncPerm F n)
    have hev : B.evalPoly = polyModDFA A P.evalPoly := by
      simpa [B] using ncabpFilterDFA_evalPoly A P false
    rw [hev, ncCoeff_polyModDFA]
    set w := List.ofFn u ++ List.ofFn v
    have hw_len : w.length = n := by
      simp only [w, List.length_append, List.length_ofFn]
      have hk := Nat.le_of_lt_succ k.isLt
      omega
    split_ifs with hacc
    · have hinf : HasMonomialInfix gens w :=
        (hasMonomialInfix_gensDegLe_iff gens hw_len).mp
          ((idealSubstringDFA_accepts_iff gens' w).mp hacc)
      symm
      rw [← ncWeightPerm_one F n]
      apply ncCoeff_ncWeightPerm_eq_zero
      intro σ hperm
      apply hsurv σ
      rw [hperm]
      exact hinf
    · have hnot : ¬ HasMonomialInfix gens w := by
        intro hinf
        exact hacc ((idealSubstringDFA_accepts_iff gens' w).mpr
          ((hasMonomialInfix_gensDegLe_iff gens hw_len).mpr hinf))
      exact hmod w hnot
  have hsum_rank :
      (∑ k : Fin (n + 1), (nisanMat B.evalPoly n k.val).rank) = 2 ^ n := by
    calc
      ∑ k : Fin (n + 1), (nisanMat B.evalPoly n k.val).rank
        = ∑ k : Fin (n + 1), (nisanMat (ncPerm F n) n k.val).rank := by
            refine Finset.sum_congr rfl fun k _ => by rw [hnisan k]
      _ = ∑ k : Fin (n + 1), n.choose k.val := by
            refine Finset.sum_congr rfl fun k _ =>
              nisanMat_ncPerm_exact_rank F (Nat.le_of_lt_succ k.isLt)
      _ = ∑ k ∈ Finset.range (n + 1), n.choose k := by
            rw [← Fin.sum_univ_eq_sum_range]
      _ = 2 ^ n := Nat.sum_range_choose n
  have hlb := nisan91_abp_size_ge_sum_ranks B rfl
  rw [hsum_rank, ncabpFilterDFA_totalSize] at hlb
  have hs : (acPrefixes gens').length ≤ 1 + gens.length * n :=
    acPrefixes_gensDegLe_length_le n gens
  calc
    2 ^ n ≤ P.totalSize * (acPrefixes gens').length := hlb
    _ ≤ P.totalSize * (1 + gens.length * n) := Nat.mul_le_mul_left _ hs

/-- **Repaired Corollary 2 (Ring Ideal-Membership Form, `cor2_monomial_ideal_perm_abp_lb`):**
If `P.evalPoly - ncPerm F n ∈ ⟨gens⟩` and no permutation word lies in `⟨gens⟩`, then
`2^n ≤ P.totalSize * (1 + gens.length * n)` and `2^n ≤ (max P.totalSize (1 + gens.length * n)) ^ 2`. -/
theorem cor2_monomial_ideal_perm_abp_lb {F : Type*} [Field F] {n : Nat}
    (gens : List (List (Fin (n * n)))) (P : NCABP F (n * n) n)
    (hmem : InMonomialIdeal gens (P.evalPoly - ncPerm F n))
    (hsurv : ∀ σ : Equiv.Perm (Fin n), ¬ HasMonomialInfix gens (List.ofFn (permWord n σ))) :
    2 ^ n ≤ P.totalSize * (1 + gens.length * n) ∧
      2 ^ n ≤ (max P.totalSize (1 + gens.length * n)) ^ 2 := by
  have h1 := cor2_monomial_ideal_perm_congr_lb gens P
    ((modMonomialIdealEq_iff_sub_inMonomialIdeal gens P.evalPoly (ncPerm F n)).mpr hmem) hsurv
  refine ⟨h1, ?_⟩
  have hsq : P.totalSize * (1 + gens.length * n) ≤
      (max P.totalSize (1 + gens.length * n)) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  exact le_trans h1 hsq

/-- **Unguarded `Cor 2` Counterexample (`cor2_unguarded_congr_counterexample`):**
Without the permutation-survival hypothesis `∀ σ, permWord n σ ∉ ⟨gens⟩`, `P = 0` (`totalSize = 0`)
is congruent to `ncPerm ℚ n` modulo `⟨x_{0,0}, …, x_{0,n-1}⟩` for every `n ≥ 1`, refuting any
unconditional exponential lower bound on `P.totalSize`. -/
theorem cor2_unguarded_congr_counterexample (n : Nat) (hn : 1 ≤ n) :
    let P : NCABP ℚ (n * n) n :=
      { width := fun _ => 0
        init := fun x => Fin.elim0 x
        final := fun x => Fin.elim0 x
        edge := fun _ _ _ => 0 }
    let gens : List (List (Fin (n * n))) :=
      (List.finRange n).map fun c => [matVarIdx n ⟨0, hn⟩ c]
    P.totalSize = 0 ∧
      ModMonomialIdealEq gens P.evalPoly (ncPerm ℚ n) ∧
      P.totalSize * (1 + gens.length * n) < 2 ^ n := by
  dsimp only
  let P : NCABP ℚ (n * n) n :=
    { width := fun _ => 0
      init := fun x => Fin.elim0 x
      final := fun x => Fin.elim0 x
      edge := fun _ _ _ => 0 }
  let gens : List (List (Fin (n * n))) :=
    (List.finRange n).map fun c => [matVarIdx n ⟨0, hn⟩ c]
  have hsz : P.totalSize = 0 := by
    simp [NCABP.totalSize, P]
  have hpoly : P.evalPoly = 0 := by
    have hev : ∀ u : Fin n → Fin (n * n), P.evalWordCoeff u = 0 := by
      intro u
      simp [NCABP.evalWordCoeff, P]
    rw [NCABP.evalPoly]
    simp_rw [hev, ncMonomial, MonoidAlgebra.single_zero, Finset.sum_const_zero]
  refine ⟨hsz, ?_, ?_⟩
  · intro w hnot
    rw [hpoly, ncCoeff_zero]
    symm
    rw [← ncWeightPerm_one ℚ n]
    apply ncCoeff_ncWeightPerm_eq_zero
    intro σ hperm
    apply hnot
    cases n with
    | zero => omega
    | succ m =>
        refine ⟨[matVarIdx (m + 1) ⟨0, hn⟩ (σ ⟨0, hn⟩)],
          List.mem_map.mpr ⟨σ ⟨0, hn⟩, List.mem_finRange _, rfl⟩,
          [], List.ofFn (fun j : Fin m => permWord (m + 1) σ j.succ), ?_⟩
        rw [← hperm]
        simp [List.ofFn_succ, permWord]
  · rw [hsz, zero_mul]
    exact Nat.pow_pos (by decide)

end PNP.AJ09MonomialIdealCore
