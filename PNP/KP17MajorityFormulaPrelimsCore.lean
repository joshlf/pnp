/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IK10MomentMethodChernoffCore
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Log

/-!
# KP17 Preliminaries: Depth-2/3 Majority Formulas & Lemma 1

This module lays the combinatorial, probabilistic, and asymptotic foundations for
Alexander S. Kulikov and Vladimir V. Podolskii, *"Computing Majority by Constant Depth
Majority Circuits with Low Fan-in Gates"* (*34th STACS*, 2017, LIPIcs Vol. 66, pp. 49:1–49:14,
`doi:10.4230/LIPIcs.STACS.2017.49`; full proofs in ECCC `TR16-158`; *Theory of Computing Systems*,
2019, `doi:10.1007/s00224-018-9900-3`):

1. **Concrete Depth-2 and Depth-3 Positive Threshold / Majority Formulas (`Section 1`):**
   - `Assign n := Fin n → Bool`, `hammingWeight`, `majN`, `IsMinterm`, `IsMaxterm`, and exact
     weight characterizations `isMinterm_iff_hammingWeight` / `isMaxterm_iff_hammingWeight`.
   - `PosThrGate n`, `MajDepth2 n k`, and `MajDepth3 n k` as concrete `Type 0` threshold-gate
     arrays with positive integer weights summing to at most `k`, monotonicity, coordinate
     permutations, and `diff`.
2. **Chernoff–Hoeffding & Hypergeometric Negative-Association Bounds (`Section 2`, `Lemma 1`):**
   - Discharges `Lemma 1` via `PNP.IK10MomentMethodChernoffCore` (`ik10_hoeffding_upper`,
     `ik10_hoeffding_lower`, `ik10_hoeffding_two_sided`, `ik10_chernoff_mult_upper`) across
     uniform hypercube assignments, independent subset-draw spaces, and hypergeometric sampling
     without replacement over `Equiv.Perm (Fin m)`.
   *(Split: Stirling MVT, LYM, and Lemmas 2–5 continue in `PNP.KP17HypergeometricBoundsCore`.)*
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KP17MajorityFormulaPrelimsCore

open scoped BigOperators
open Finset
open PNP.IK10MomentMethodChernoffCore

/-! ## Section 1: Boolean Majority, Minterms/Maxterms, and `MajDepth2` / `MajDepth3` -/

section MajorityFormulas

/-- Boolean assignment to `n` input variables `Fin n`. -/
abbrev Assign (n : Nat) := Fin n → Bool

/-- Hamming weight `w(A)` of a Boolean assignment `A : Assign n`. -/
def hammingWeight {n : Nat} (A : Assign n) : Nat :=
  (Finset.univ.filter fun i : Fin n => A i = true).card

/-- Subset weight `w_S(A)` of `A` on `S ⊆ Fin n`. -/
def weightOn {n : Nat} (S : Finset (Fin n)) (A : Assign n) : Nat :=
  (S.filter fun i : Fin n => A i = true).card

/-- Standard majority function `MAJ_n(A) = [w(A) ≥ n / 2]` (`2 * w(A) ≥ n`). -/
def majN (n : Nat) (A : Assign n) : Bool :=
  decide (n ≤ 2 * hammingWeight A)

/-- Subset majority function `MAJ_S(A) = [w_S(A) ≥ |S| / 2]`. -/
def majOn {n : Nat} (S : Finset (Fin n)) (A : Assign n) : Bool :=
  decide (S.card ≤ 2 * weightOn S A)

/-- Componentwise order on `Assign n`: `A ≤ B`. -/
def leAssign {n : Nat} (A B : Assign n) : Prop :=
  ∀ i : Fin n, A i = true → B i = true

/-- Flipping coordinate `i` of `A : Assign n`. -/
def flipCoord {n : Nat} (A : Assign n) (i : Fin n) : Assign n :=
  fun j => if j = i then !A i else A j

/-- Complement assignment `¬A` obtained by flipping every bit of `A`. -/
def compAssign {n : Nat} (A : Assign n) : Assign n :=
  fun i => !A i

/-- Minterm of `MAJ_n`: `MAJ_n(A) = 1` and flipping any `1` to `0` drops `MAJ_n` to `0`. -/
def IsMinterm (n : Nat) (A : Assign n) : Prop :=
  majN n A = true ∧ ∀ i : Fin n, A i = true → majN n (flipCoord A i) = false

/-- Maxterm of `MAJ_n`: `MAJ_n(A) = 0` and flipping any `0` to `1` raises `MAJ_n` to `1`. -/
def IsMaxterm (n : Nat) (A : Assign n) : Prop :=
  majN n A = false ∧ ∀ i : Fin n, A i = false → majN n (flipCoord A i) = true

/-- `hammingWeight A ≤ n`. -/
theorem hammingWeight_le {n : Nat} (A : Assign n) : hammingWeight A ≤ n := by
  unfold hammingWeight
  calc (Finset.univ.filter fun i : Fin n => A i = true).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

/-- `weightOn S A ≤ S.card`. -/
theorem weightOn_le {n : Nat} (S : Finset (Fin n)) (A : Assign n) : weightOn S A ≤ S.card :=
  Finset.card_filter_le _ _

/-- `hammingWeight (compAssign A) = n - hammingWeight A`. -/
theorem hammingWeight_compAssign {n : Nat} (A : Assign n) :
    hammingWeight (compAssign A) + hammingWeight A = n := by
  unfold hammingWeight compAssign
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n => (!A i) = true)
      (Finset.univ.filter fun i : Fin n => A i = true) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h2] at h1
  have hunion :
      (Finset.univ.filter fun i : Fin n => (!A i) = true) ∪
        (Finset.univ.filter fun i : Fin n => A i = true) = Finset.univ := by
    ext i
    cases A i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]

/-- `hammingWeight` is monotone with respect to `leAssign`. -/
theorem hammingWeight_mono {n : Nat} {A B : Assign n} (h : leAssign A B) :
    hammingWeight A ≤ hammingWeight B := by
  unfold hammingWeight
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, h i hi.2⟩

/-- `majN` is monotone with respect to `leAssign`. -/
theorem majN_monotone {n : Nat} {A B : Assign n} (h : leAssign A B) :
    majN n A = true → majN n B = true := by
  unfold majN
  simp only [decide_eq_true_eq]
  have hw := hammingWeight_mono h
  omega

/-- Flipping coordinate `i` twice yields the original assignment. -/
@[simp] theorem flipCoord_flipCoord {n : Nat} (A : Assign n) (i : Fin n) :
    flipCoord (flipCoord A i) i = A := by
  funext j
  unfold flipCoord
  by_cases h1 : j = i
  · subst h1; simp
  · simp [h1]

/-- Evaluating `flipCoord A i` at `i`. -/
@[simp] theorem flipCoord_self {n : Nat} (A : Assign n) (i : Fin n) :
    flipCoord A i i = !A i := by
  simp [flipCoord]

/-- Evaluating `flipCoord A i` away from `i`. -/
theorem flipCoord_ne {n : Nat} (A : Assign n) {i j : Fin n} (h : j ≠ i) :
    flipCoord A i j = A j := by
  simp [flipCoord, h]

/-- Effect of `flipCoord A i` on `hammingWeight`. -/
theorem hammingWeight_flipCoord {n : Nat} (A : Assign n) (i : Fin n) :
    hammingWeight (flipCoord A i) =
      if A i = true then hammingWeight A - 1 else hammingWeight A + 1 := by
  unfold hammingWeight flipCoord
  let S := Finset.univ.filter fun j : Fin n => A j = true
  let T := Finset.univ.filter fun j : Fin n => (if j = i then !A i else A j) = true
  by_cases hi : A i = true
  · simp only [hi, ↓reduceIte]
    have hT : (Finset.univ.filter fun j : Fin n => (if j = i then !true else A j) = true) =
        S.erase i := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
    rw [hT, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)]
  · have hif : A i = false := Bool.eq_false_iff.mpr hi
    simp only [hif, Bool.false_eq_true, ↓reduceIte]
    have hT : (Finset.univ.filter fun j : Fin n => (if j = i then !false else A j) = true) =
        insert i S := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hj : j = i
      · subst hj; simp [hif]
      · simp [hj]
    have hnot : i ∉ S := by
      simp [S, hif]
    rw [hT, Finset.card_insert_of_notMem hnot]

/-- Exact Hamming weight of `majN`: `majN n A = true ↔ (n + 1) / 2 ≤ hammingWeight A`. -/
theorem majN_eq_true_iff {n : Nat} (A : Assign n) :
    majN n A = true ↔ (n + 1) / 2 ≤ hammingWeight A := by
  unfold majN
  simp only [decide_eq_true_eq]
  omega

/-- Exact characterization of minterms of `MAJ_n` for `1 ≤ n`: weight equals `(n + 1) / 2`. -/
theorem isMinterm_iff_hammingWeight {n : Nat} (hn : 1 ≤ n) (A : Assign n) :
    IsMinterm n A ↔ hammingWeight A = (n + 1) / 2 := by
  constructor
  · rintro ⟨hm, hflip⟩
    rw [majN_eq_true_iff] at hm
    by_contra hne
    have hgt : (n + 1) / 2 < hammingWeight A := by omega
    have hpos : 0 < (Finset.univ.filter fun i : Fin n => A i = true).card := by
      unfold hammingWeight at hgt; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hAi : A i = true := (Finset.mem_filter.mp hi).2
    have hf := hflip i hAi
    rw [majN, decide_eq_false_iff_not, not_le, hammingWeight_flipCoord] at hf
    simp only [hAi, ↓reduceIte] at hf
    omega
  · intro hw
    refine ⟨(majN_eq_true_iff A).mpr (by omega), fun i hi => ?_⟩
    rw [majN, decide_eq_false_iff_not, not_le, hammingWeight_flipCoord]
    simp only [hi, ↓reduceIte, hw]
    omega

/-- Exact characterization of maxterms of `MAJ_n` for `1 ≤ n`: weight equals `(n - 1) / 2`. -/
theorem isMaxterm_iff_hammingWeight {n : Nat} (hn : 1 ≤ n) (A : Assign n) :
    IsMaxterm n A ↔ hammingWeight A = (n - 1) / 2 := by
  constructor
  · rintro ⟨hm, hflip⟩
    rw [majN, decide_eq_false_iff_not, not_le] at hm
    by_contra hne
    have hlt : hammingWeight A < (n - 1) / 2 := by omega
    have hlt_n : hammingWeight A < n := by omega
    have hpos : 0 < (Finset.univ \ Finset.univ.filter (fun i : Fin n => A i = true)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
      unfold hammingWeight at hlt_n; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hAi : A i = false := by
      have hm1 := (Finset.mem_sdiff.mp hi).2
      rw [Finset.mem_filter] at hm1
      exact Bool.eq_false_iff.mpr fun ht => hm1 ⟨Finset.mem_univ i, ht⟩
    have hf := hflip i hAi
    rw [majN_eq_true_iff, hammingWeight_flipCoord] at hf
    simp only [hAi, Bool.false_eq_true, ↓reduceIte] at hf
    omega
  · intro hw
    refine ⟨?_, fun i hi => ?_⟩
    · rw [majN, decide_eq_false_iff_not, not_le, hw]; omega
    · rw [majN_eq_true_iff, hammingWeight_flipCoord]
      simp only [hi, Bool.false_eq_true, ↓reduceIte, hw]
      omega

/-- Number of assignments of weight `w` equals `Nat.choose n w`. -/
theorem card_filter_hammingWeight {n w : Nat} :
    (Finset.univ.filter fun A : Assign n => hammingWeight A = w).card = Nat.choose n w := by
  have hcp : ((Finset.univ : Finset (Fin n)).powersetCard w).card = Nat.choose n w := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  rw [← hcp]
  symm
  refine Finset.card_bij (fun S _ => fun i => decide (i ∈ S)) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold hammingWeight
    have hfilt : (Finset.univ.filter fun i : Fin n => decide (i ∈ S) = true) = S := by
      ext i; simp
    rw [hfilt, hS.2]
  · intro S₁ _ S₂ _ hEq
    ext i
    have hi := congrFun hEq i
    simpa using hi
  · intro A hA
    rw [Finset.mem_filter] at hA
    refine ⟨Finset.univ.filter fun i : Fin n => A i = true,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA.2⟩, ?_⟩
    funext i
    simp

/-- Every `A` with `MAJ_n(A) = 1` dominates a minterm `A₀ ≤ A`. -/
theorem exists_minterm_le {n : Nat} (hn : 1 ≤ n) {A : Assign n} (hA : majN n A = true) :
    ∃ A₀ : Assign n, IsMinterm n A₀ ∧ leAssign A₀ A := by
  rw [majN_eq_true_iff] at hA
  let S := Finset.univ.filter fun i : Fin n => A i = true
  have hS : (n + 1) / 2 ≤ S.card := hA
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  let A₀ : Assign n := fun i => decide (i ∈ T)
  have hw : hammingWeight A₀ = (n + 1) / 2 := by
    unfold hammingWeight A₀
    have hf : (Finset.univ.filter fun i : Fin n => decide (i ∈ T) = true) = T := by
      ext i; simp
    rw [hf, hTcard]
  refine ⟨A₀, (isMinterm_iff_hammingWeight hn A₀).mpr hw, fun i hi => ?_⟩
  have hiT : i ∈ T := by simpa [A₀] using hi
  exact (Finset.mem_filter.mp (hTS hiT)).2

/-- Every `A` with `MAJ_n(A) = 0` is dominated by a maxterm `A ≤ A₀`. -/
theorem exists_maxterm_ge {n : Nat} (hn : 1 ≤ n) {A : Assign n} (hA : majN n A = false) :
    ∃ A₀ : Assign n, IsMaxterm n A₀ ∧ leAssign A A₀ := by
  rw [majN, decide_eq_false_iff_not, not_le] at hA
  let S := Finset.univ.filter fun i : Fin n => A i = true
  have hS_lt : 2 * S.card < n := hA
  have hS_le : S.card ≤ (n - 1) / 2 := by omega
  have hcomp : (n - 1) / 2 - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hcomp
  let T := S ∪ U
  have hdisj : Disjoint S U := Finset.disjoint_left.mpr fun i hiS hiU =>
    (Finset.mem_sdiff.mp (hUsub hiU)).2 hiS
  have hTcard : T.card = (n - 1) / 2 := by
    rw [Finset.card_union_of_disjoint hdisj, hUcard]
    omega
  let A₀ : Assign n := fun i => decide (i ∈ T)
  have hw : hammingWeight A₀ = (n - 1) / 2 := by
    unfold hammingWeight A₀
    have hf : (Finset.univ.filter fun i : Fin n => decide (i ∈ T) = true) = T := by
      ext i; simp
    rw [hf, hTcard]
  refine ⟨A₀, (isMaxterm_iff_hammingWeight hn A₀).mpr hw, fun i hi => ?_⟩
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  simpa [A₀, T] using Finset.mem_union_left U hiS

/-- Complementing a minterm produces a maxterm when `n` is odd. -/
theorem isMaxterm_compAssign_of_odd {n : Nat} (hodd : n % 2 = 1) {A : Assign n} :
    IsMinterm n A → IsMaxterm n (compAssign A) := by
  have hn : 1 ≤ n := by omega
  rw [isMinterm_iff_hammingWeight hn, isMaxterm_iff_hammingWeight hn]
  intro hw
  have hsum := hammingWeight_compAssign A
  omega

/-- Complementing a maxterm produces a minterm when `n` is odd. -/
theorem isMinterm_compAssign_of_odd {n : Nat} (hodd : n % 2 = 1) {A : Assign n} :
    IsMaxterm n A → IsMinterm n (compAssign A) := by
  have hn : 1 ≤ n := by omega
  rw [isMaxterm_iff_hammingWeight hn, isMinterm_iff_hammingWeight hn]
  intro hw
  have hsum := hammingWeight_compAssign A
  omega

/-- Monotone positive-integer linear threshold gate `[∑ c_i x_i ≥ t]` on `n` Boolean inputs,
represented by an explicit list of `(var, weight)` terms for kernel-computable evaluation. -/
structure PosThrGate (n : Nat) where
  -- Weighted input wires `(variable, nonnegative weight)`.
  terms : List (Fin n × Nat)
  -- Integer acceptance threshold.
  threshold : Nat
  deriving DecidableEq

namespace PosThrGate

/-- Total weight assigned to input coordinate `i` in gate `g`. -/
def varWeight {n : Nat} (g : PosThrGate n) (i : Fin n) : Nat :=
  (g.terms.filter fun p => p.1 == i).foldl (fun acc p => acc + p.2) 0

/-- Sum of all wire weights entering gate `g`. -/
def totalWeight {n : Nat} (g : PosThrGate n) : Nat :=
  g.terms.foldl (fun acc p => acc + p.2) 0

/-- Weighted sum of active inputs to `g` under assignment `A`. -/
def evalWeight {n : Nat} (g : PosThrGate n) (A : Assign n) : Nat :=
  g.terms.foldl (fun acc p => if A p.1 then acc + p.2 else acc) 0

/-- Boolean evaluation `[∑ c_i A(x_i) ≥ threshold]`. -/
def eval {n : Nat} (g : PosThrGate n) (A : Assign n) : Bool :=
  decide (g.threshold ≤ g.evalWeight A)

/-- Integer threshold surplus/deficit `diff(g, A) = evalWeight g A - threshold`. -/
def diff {n : Nat} (g : PosThrGate n) (A : Assign n) : Int :=
  (g.evalWeight A : Int) - (g.threshold : Int)

/-- Maximum single-variable weight `max_i varWeight g i` (computable). -/
def maxVarWeight {n : Nat} (g : PosThrGate n) : Nat :=
  (List.finRange n).foldl (fun acc i => max acc (g.varWeight i)) 0

/-- Support set `{i : Fin n | 0 < varWeight g i}` of variables read by `g`. -/
def supportFinset {n : Nat} (g : PosThrGate n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => 0 < g.varWeight i

/-- Permute the input variables of gate `g` by `σ`. -/
def permute {n : Nat} (σ : Equiv.Perm (Fin n)) (g : PosThrGate n) : PosThrGate n where
  terms := g.terms.map fun p => (σ p.1, p.2)
  threshold := g.threshold

/-- Build an unweighted threshold gate from a wire list (allowing repetitions). -/
def ofVars {n : Nat} (ws : List (Fin n)) (thr : Nat) : PosThrGate n where
  terms := ws.map (·, 1)
  threshold := thr

/-- Build the standard unweighted majority gate `MAJ(ws)` over wire list `ws`. -/
def majOfList {n : Nat} (ws : List (Fin n)) : PosThrGate n :=
  ofVars ws ((ws.length + 1) / 2)

/-- Build an unweighted threshold gate on a computable subset `S : Finset (Fin n)`. -/
def ofSubVars {n : Nat} (S : Finset (Fin n)) [DecidablePred (· ∈ S)] (thr : Nat) :
    PosThrGate n :=
  ofVars ((List.finRange n).filter fun i => decide (i ∈ S)) thr

/-- Build the standard unweighted subset-majority gate `MAJ_S`. -/
def majOfSub {n : Nat} (S : Finset (Fin n)) [DecidablePred (· ∈ S)] : PosThrGate n :=
  ofSubVars S ((S.card + 1) / 2)

private theorem foldl_add_init {α : Type*} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc p => acc + f p) init = init + l.foldl (fun acc p => acc + f p) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f a), ih (f a)]
      omega

private theorem foldl_ite_init {n : Nat} (l : List (Fin n × Nat)) (A : Assign n) (init : Nat) :
    l.foldl (fun acc p => if A p.1 then acc + p.2 else acc) init =
      init + l.foldl (fun acc p => if A p.1 then acc + p.2 else acc) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
      simp only [List.foldl_cons]
      by_cases h : A a.1
      · simp only [h, ↓reduceIte, Nat.zero_add]
        rw [ih (init + a.2), ih a.2]
        omega
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        exact ih init

private theorem varWeight_cons {n : Nat} (a : Fin n × Nat) (rest : List (Fin n × Nat))
    (thr : Nat) (i : Fin n) :
    varWeight ⟨a :: rest, thr⟩ i =
      (if a.1 = i then a.2 else 0) + varWeight ⟨rest, thr⟩ i := by
  unfold varWeight
  by_cases h : a.1 = i
  · simp only [List.filter_cons, h, beq_self_eq_true, decide_true, ↓reduceIte, List.foldl_cons,
      Nat.zero_add]
    exact foldl_add_init _ _ a.2
  · have hbq : (a.1 == i) = false := beq_false_of_ne h
    simp only [List.filter_cons, hbq, Bool.false_eq_true, ↓reduceIte, h, Nat.zero_add]

private theorem totalWeight_cons {n : Nat} (a : Fin n × Nat) (rest : List (Fin n × Nat))
    (thr : Nat) :
    totalWeight ⟨a :: rest, thr⟩ = a.2 + totalWeight ⟨rest, thr⟩ := by
  unfold totalWeight
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_init _ _ a.2

private theorem evalWeight_cons {n : Nat} (a : Fin n × Nat) (rest : List (Fin n × Nat))
    (thr : Nat) (A : Assign n) :
    evalWeight ⟨a :: rest, thr⟩ A =
      (if A a.1 then a.2 else 0) + evalWeight ⟨rest, thr⟩ A := by
  unfold evalWeight
  simp only [List.foldl_cons]
  by_cases h : A a.1
  · simp only [h, ↓reduceIte, Nat.zero_add]
    exact foldl_ite_init _ A a.2
  · simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

/-- `evalWeight g A` equals `∑ i : Fin n, if A i then g.varWeight i else 0`. -/
theorem evalWeight_eq_sum {n : Nat} (g : PosThrGate n) (A : Assign n) :
    g.evalWeight A = ∑ i : Fin n, if A i then g.varWeight i else 0 := by
  rcases g with ⟨terms, thr⟩
  induction terms with
  | nil => simp [evalWeight, varWeight]
  | cons a rest ih =>
      rw [evalWeight_cons, ih]
      simp_rw [varWeight_cons]
      have hsplit :
          (∑ i : Fin n, if A i then (if a.1 = i then a.2 else 0) +
              varWeight ⟨rest, thr⟩ i else 0) =
            (∑ i : Fin n, if A i then (if a.1 = i then a.2 else 0) else 0) +
              ∑ i : Fin n, if A i then varWeight ⟨rest, thr⟩ i else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> omega
      rw [hsplit]
      congr 1
      have hpt : ∀ i : Fin n,
          (if A i then (if a.1 = i then a.2 else 0) else 0) =
            if i = a.1 then (if A a.1 then a.2 else 0) else 0 := by
        intro i
        by_cases h : i = a.1
        · subst h; simp
        · have h' : a.1 ≠ i := Ne.symm h
          simp [h, h']
      simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ]
      simp

/-- `totalWeight g` equals `∑ i : Fin n, g.varWeight i`. -/
theorem totalWeight_eq_sum {n : Nat} (g : PosThrGate n) :
    g.totalWeight = ∑ i : Fin n, g.varWeight i := by
  rcases g with ⟨terms, thr⟩
  induction terms with
  | nil => simp [totalWeight, varWeight]
  | cons a rest ih =>
      rw [totalWeight_cons, ih]
      simp_rw [varWeight_cons]
      rw [Finset.sum_add_distrib]
      congr 1
      have hpt : ∀ i : Fin n, (if a.1 = i then a.2 else 0) = if i = a.1 then a.2 else 0 := by
        intro i
        by_cases h : i = a.1
        · subst h; simp
        · have h' : a.1 ≠ i := Ne.symm h
          simp [h, h']
      simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ]
      simp

/-- Evaluating on all-`true` yields `g.totalWeight`. -/
theorem evalWeight_all_true {n : Nat} (g : PosThrGate n) :
    g.evalWeight (fun _ => true) = g.totalWeight := by
  rw [evalWeight_eq_sum, totalWeight_eq_sum]
  simp

/-- `g.evalWeight A ≤ g.totalWeight`. -/
theorem evalWeight_le_totalWeight {n : Nat} (g : PosThrGate n) (A : Assign n) :
    g.evalWeight A ≤ g.totalWeight := by
  rw [evalWeight_eq_sum, totalWeight_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs <;> omega

/-- Support cardinality is bounded by `totalWeight`. -/
theorem supportFinset_card_le_totalWeight {n : Nat} (g : PosThrGate n) :
    g.supportFinset.card ≤ g.totalWeight := by
  rw [totalWeight_eq_sum]
  calc g.supportFinset.card
      = ∑ _i ∈ g.supportFinset, 1 := by simp
    _ ≤ ∑ i ∈ g.supportFinset, g.varWeight i := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin n, g.varWeight i :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem foldl_max_bounds {α : Type*} (l : List α) (f : α → Nat) (init : Nat) :
    init ≤ l.foldl (fun acc a => max acc (f a)) init ∧
      ∀ a ∈ l, f a ≤ l.foldl (fun acc a => max acc (f a)) init := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons x xs ih =>
      have h := ih (max init (f x))
      refine ⟨le_trans (le_max_left _ _) h.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact le_trans (le_max_right _ _) h.1
      · exact h.2 a hmem

private theorem foldl_max_le {α : Type*} (l : List α) (f : α → Nat) (init bound : Nat)
    (hi : init ≤ bound) (hf : ∀ a ∈ l, f a ≤ bound) :
    l.foldl (fun acc a => max acc (f a)) init ≤ bound := by
  induction l generalizing init with
  | nil => exact hi
  | cons x xs ih =>
      rw [List.foldl_cons]
      exact ih (max init (f x)) (max_le hi (hf x List.mem_cons_self))
        (fun a ha => hf a (List.mem_cons_of_mem _ ha))

/-- Every variable weight is at most `maxVarWeight`. -/
theorem varWeight_le_maxVarWeight {n : Nat} (g : PosThrGate n) (i : Fin n) :
    g.varWeight i ≤ g.maxVarWeight :=
  (foldl_max_bounds (List.finRange n) g.varWeight 0).2 i (List.mem_finRange i)

/-- `g.maxVarWeight ≤ W ↔ ∀ i, g.varWeight i ≤ W`. -/
theorem maxVarWeight_le_iff {n : Nat} (g : PosThrGate n) (W : Nat) :
    g.maxVarWeight ≤ W ↔ ∀ i : Fin n, g.varWeight i ≤ W := by
  constructor
  · intro h i; exact le_trans (g.varWeight_le_maxVarWeight i) h
  · intro h; exact foldl_max_le (List.finRange n) g.varWeight 0 W (Nat.zero_le W)
      fun i _ => h i

/-- `evalWeight` is monotone under `leAssign`. -/
theorem evalWeight_mono {n : Nat} (g : PosThrGate n) {A B : Assign n} (h : leAssign A B) :
    g.evalWeight A ≤ g.evalWeight B := by
  rw [evalWeight_eq_sum, evalWeight_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hA : A i = true
  · simp [hA, h i hA]
  · simp [hA]

/-- `PosThrGate.eval` is monotone under `leAssign`. -/
theorem eval_monotone {n : Nat} (g : PosThrGate n) {A B : Assign n} (h : leAssign A B) :
    g.eval A = true → g.eval B = true := by
  unfold eval
  simp only [decide_eq_true_eq]
  have hw := g.evalWeight_mono h
  omega

/-- `evalWeight` depends only on `supportFinset`. -/
theorem evalWeight_congr_support {n : Nat} (g : PosThrGate n) {A B : Assign n}
    (h : ∀ i ∈ g.supportFinset, A i = B i) : g.evalWeight A = g.evalWeight B := by
  rw [evalWeight_eq_sum, evalWeight_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ g.supportFinset
  · rw [h i hi]
  · have hw : g.varWeight i = 0 := by
      simp only [supportFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
        Nat.le_zero] at hi
      exact hi
    simp [hw]

/-- `eval` depends only on `supportFinset`. -/
theorem eval_congr_support {n : Nat} (g : PosThrGate n) {A B : Assign n}
    (h : ∀ i ∈ g.supportFinset, A i = B i) : g.eval A = g.eval B := by
  unfold eval
  rw [g.evalWeight_congr_support h]

/-- `0 ≤ g.diff A ↔ g.eval A = true`. -/
theorem zero_le_diff_iff {n : Nat} (g : PosThrGate n) (A : Assign n) :
    0 ≤ g.diff A ↔ g.eval A = true := by
  unfold diff eval
  simp only [decide_eq_true_eq]
  omega

/-- Effect of flipping `i` on `evalWeight`. -/
theorem evalWeight_flipCoord {n : Nat} (g : PosThrGate n) (A : Assign n) (i : Fin n) :
    g.evalWeight (flipCoord A i) =
      if A i = true then g.evalWeight A - g.varWeight i else g.evalWeight A + g.varWeight i := by
  rw [evalWeight_eq_sum, evalWeight_eq_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest :
      (∑ j ∈ Finset.univ.erase i, if flipCoord A i j = true then g.varWeight j else 0) =
        ∑ j ∈ Finset.univ.erase i, if A j = true then g.varWeight j else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [flipCoord_ne A (Finset.ne_of_mem_erase hj)]
  rw [hrest, flipCoord_self]
  by_cases hi : A i = true
  · simp [hi]
  · have hif : A i = false := Bool.eq_false_iff.mpr hi
    simp only [hif, Bool.false_eq_true, ↓reduceIte, Bool.not_false, zero_add]
    rw [add_comm]

/-- Effect of flipping `i` on `diff`. -/
theorem diff_flipCoord {n : Nat} (g : PosThrGate n) (A : Assign n) (i : Fin n) :
    g.diff (flipCoord A i) =
      if A i = true then g.diff A - (g.varWeight i : Int) else g.diff A + (g.varWeight i : Int) := by
  unfold diff
  rw [evalWeight_flipCoord]
  by_cases hi : A i = true
  · have hle : g.varWeight i ≤ g.evalWeight A := by
      rw [evalWeight_eq_sum]
      calc g.varWeight i
          = (if A i = true then g.varWeight i else 0) := by simp [hi]
        _ ≤ ∑ j : Fin n, if A j = true then g.varWeight j else 0 :=
            Finset.single_le_sum (f := fun j : Fin n => if A j = true then g.varWeight j else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [hi, ↓reduceIte]
    omega
  · have hif : A i = false := Bool.eq_false_iff.mpr hi
    simp only [hif, Bool.false_eq_true, ↓reduceIte]
    omega

/-- `totalWeight` is preserved under `permute`. -/
@[simp] theorem totalWeight_permute {n : Nat} (σ : Equiv.Perm (Fin n)) (g : PosThrGate n) :
    (g.permute σ).totalWeight = g.totalWeight := by
  rcases g with ⟨terms, thr⟩
  induction terms with
  | nil => simp [permute, totalWeight]
  | cons a rest ih =>
      dsimp only [permute] at ih ⊢
      simp only [List.map_cons]
      rw [totalWeight_cons, totalWeight_cons]
      exact congrArg (a.2 + ·) ih

/-- `evalWeight` under `permute σ` equals `evalWeight` on `A ∘ σ`. -/
theorem evalWeight_permute {n : Nat} (σ : Equiv.Perm (Fin n)) (g : PosThrGate n) (A : Assign n) :
    (g.permute σ).evalWeight A = g.evalWeight (A ∘ σ) := by
  rcases g with ⟨terms, thr⟩
  induction terms with
  | nil => simp [permute, evalWeight]
  | cons a rest ih =>
      dsimp only [permute] at ih ⊢
      simp only [List.map_cons]
      rw [evalWeight_cons, evalWeight_cons]
      exact congrArg ((if A (σ a.1) = true then a.2 else 0) + ·) ih

/-- `eval` under `permute σ` equals `eval` on `A ∘ σ`. -/
@[simp] theorem eval_permute {n : Nat} (σ : Equiv.Perm (Fin n)) (g : PosThrGate n) (A : Assign n) :
    (g.permute σ).eval A = g.eval (A ∘ σ) := by
  unfold eval
  rw [evalWeight_permute]
  rfl

/-- `varWeight` under `permute σ`. -/
theorem varWeight_permute {n : Nat} (σ : Equiv.Perm (Fin n)) (g : PosThrGate n) (i : Fin n) :
    (g.permute σ).varWeight i = g.varWeight (σ.symm i) := by
  rcases g with ⟨terms, thr⟩
  induction terms with
  | nil => simp [permute, varWeight]
  | cons a rest ih =>
      dsimp only [permute] at ih ⊢
      simp only [List.map_cons]
      rw [varWeight_cons, varWeight_cons, ih]
      have hiff : σ a.1 = i ↔ a.1 = σ.symm i := (Equiv.eq_symm_apply σ).symm
      by_cases h : a.1 = σ.symm i
      · simp [hiff.mpr h, h]
      · have hne : σ a.1 ≠ i := fun h1 => h (hiff.mp h1)
        simp [hne, h]

/-- `maxVarWeight` is invariant under `permute σ`. -/
@[simp] theorem maxVarWeight_permute {n : Nat} (σ : Equiv.Perm (Fin n)) (g : PosThrGate n) :
    (g.permute σ).maxVarWeight = g.maxVarWeight := by
  apply Nat.le_antisymm
  · rw [maxVarWeight_le_iff]
    intro i; rw [varWeight_permute]; exact g.varWeight_le_maxVarWeight _
  · rw [maxVarWeight_le_iff]
    intro i
    have h := (g.permute σ).varWeight_le_maxVarWeight (σ i)
    rwa [varWeight_permute, Equiv.symm_apply_apply] at h

/-- `ofVars` has `totalWeight = ws.length`. -/
@[simp] theorem totalWeight_ofVars {n : Nat} (ws : List (Fin n)) (thr : Nat) :
    (ofVars ws thr).totalWeight = ws.length := by
  induction ws with
  | nil => simp [ofVars, totalWeight]
  | cons a rest ih =>
      change totalWeight ⟨(a, 1) :: rest.map (·, 1), thr⟩ = rest.length + 1
      rw [totalWeight_cons]
      change 1 + (ofVars rest thr).totalWeight = rest.length + 1
      rw [ih]; omega

/-- `ofVars` evaluates to `[ws.countP (fun i => A i) ≥ thr]`. -/
theorem evalWeight_ofVars {n : Nat} (ws : List (Fin n)) (thr : Nat) (A : Assign n) :
    (ofVars ws thr).evalWeight A = ws.countP (fun i => A i) := by
  induction ws with
  | nil => simp [ofVars, evalWeight]
  | cons a rest ih =>
      change evalWeight ⟨(a, 1) :: rest.map (·, 1), thr⟩ A = (a :: rest).countP (fun i => A i)
      rw [evalWeight_cons, List.countP_cons]
      change (if A a = true then 1 else 0) + (ofVars rest thr).evalWeight A = _
      rw [ih]
      cases A a
      · simp
      · simp; omega

/-- `ofVars` boolean evaluation formula. -/
theorem eval_ofVars {n : Nat} (ws : List (Fin n)) (thr : Nat) (A : Assign n) :
    (ofVars ws thr).eval A = decide (thr ≤ ws.countP (fun i => A i)) := by
  unfold eval
  rw [evalWeight_ofVars]
  rfl

/-- `majOfList` computes unweighted majority `[ws.length ≤ 2 * ws.countP A]`. -/
theorem eval_majOfList {n : Nat} (ws : List (Fin n)) (A : Assign n) :
    (majOfList ws).eval A = decide (ws.length ≤ 2 * ws.countP (fun i => A i)) := by
  simp only [majOfList, eval_ofVars]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- `ofSubVars S thr` has `totalWeight = S.card`. -/
theorem totalWeight_ofSubVars {n : Nat} (S : Finset (Fin n)) [DecidablePred (· ∈ S)] (thr : Nat) :
    (ofSubVars S thr).totalWeight = S.card := by
  unfold ofSubVars
  rw [totalWeight_ofVars]
  have hnodup : ((List.finRange n).filter fun i => decide (i ∈ S)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp

/-- `ofSubVars S thr` has `evalWeight A = weightOn S A`. -/
theorem evalWeight_ofSubVars {n : Nat} (S : Finset (Fin n)) [DecidablePred (· ∈ S)] (thr : Nat)
    (A : Assign n) : (ofSubVars S thr).evalWeight A = weightOn S A := by
  unfold ofSubVars weightOn
  rw [evalWeight_ofVars]
  have hnodup :
      (((List.finRange n).filter fun i => decide (i ∈ S)).filter fun i => A i).Nodup :=
    ((List.nodup_finRange n).filter _).filter _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp [and_comm]

/-- `ofSubVars S thr` evaluates to `[thr ≤ weightOn S A]`. -/
theorem eval_ofSubVars {n : Nat} (S : Finset (Fin n)) [DecidablePred (· ∈ S)] (thr : Nat)
    (A : Assign n) : (ofSubVars S thr).eval A = decide (thr ≤ weightOn S A) := by
  unfold eval
  rw [evalWeight_ofSubVars]
  rfl

/-- `majOfSub S` computes `majOn S`. -/
theorem eval_majOfSub {n : Nat} (S : Finset (Fin n)) [DecidablePred (· ∈ S)] (A : Assign n) :
    (majOfSub S).eval A = majOn S A := by
  unfold majOfSub majOn
  rw [eval_ofSubVars]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem varWeight_ofVars_eq_zero_of_notMem {n : Nat} (a : Fin n) (thr : Nat) :
    ∀ (ws : List (Fin n)), a ∉ ws → (ofVars ws thr).varWeight a = 0
  | [], _ => by simp [ofVars, varWeight]
  | b :: bs, ha => by
      have hne : b ≠ a := fun hba => ha (hba ▸ List.mem_cons_self)
      have ha' : a ∉ bs := fun hb => ha (List.mem_cons_of_mem _ hb)
      change varWeight ⟨(b, 1) :: bs.map (·, 1), thr⟩ a = 0
      rw [varWeight_cons]
      have ih := varWeight_ofVars_eq_zero_of_notMem a thr bs ha'
      simp [hne]
      exact ih

/-- `ofVars` has `varWeight ≤ 1` when the wire list `ws` is `Nodup`. -/
theorem varWeight_ofVars_le_one {n : Nat} {ws : List (Fin n)} (hnodup : ws.Nodup)
    (thr : Nat) (i : Fin n) : (ofVars ws thr).varWeight i ≤ 1 := by
  induction ws with
  | nil => simp [ofVars, varWeight]
  | cons a rest ih =>
      rw [List.nodup_cons] at hnodup
      change varWeight ⟨(a, 1) :: rest.map (·, 1), thr⟩ i ≤ 1
      rw [varWeight_cons]
      change (if a = i then 1 else 0) + (ofVars rest thr).varWeight i ≤ 1
      by_cases h : a = i
      · subst h
        rw [varWeight_ofVars_eq_zero_of_notMem a thr rest hnodup.1]
        simp
      · simp [h, ih hnodup.2]

end PosThrGate

/-- Depth-2 majority / positive-threshold circuit `MAJ_k ∘ MAJ_k` on `n` input bits:
every bottom gate and the top gate have positive-integer weight sum at most `k`, and the top
gate reads at most `k` bottom gates (`bottom.length ≤ k`). -/
structure MajDepth2 (n k : Nat) where
  -- Bottom-level threshold gates.
  bottom : List (PosThrGate n)
  -- Top-level threshold gate over the bottom-gate outputs.
  top : PosThrGate bottom.length
  -- At most `k` bottom gates.
  bottom_len : bottom.length ≤ k
  -- Each bottom gate has total weight at most `k`.
  bottom_fanIn : ∀ g ∈ bottom, g.totalWeight ≤ k
  -- The top gate has total weight at most `k`.
  top_fanIn : top.totalWeight ≤ k
  deriving DecidableEq

namespace MajDepth2

/-- Evaluate `C : MajDepth2 n k` on assignment `A : Assign n`. -/
def eval {n k : Nat} (C : MajDepth2 n k) (A : Assign n) : Bool :=
  C.top.eval (fun j : Fin C.bottom.length => C.bottom[j].eval A)

/-- Maximum single-variable weight appearing in any bottom gate of `C`. -/
def maxBottomWeight {n k : Nat} (C : MajDepth2 n k) : Nat :=
  C.bottom.foldl (fun acc g => max acc g.maxVarWeight) 0

/-- All input coordinates read with positive weight by at least one bottom gate of `C`. -/
def readVars {n k : Nat} (C : MajDepth2 n k) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => ∃ g ∈ C.bottom, 0 < g.varWeight i

/-- Permute the `n` input variables of `C` by `σ : Equiv.Perm (Fin n)`. -/
def permute {n k : Nat} (σ : Equiv.Perm (Fin n)) (C : MajDepth2 n k) : MajDepth2 n k where
  bottom := C.bottom.map (PosThrGate.permute σ)
  top :=
    { terms := C.top.terms.map fun p => (⟨p.1.val, by simp [p.1.isLt]⟩, p.2)
      threshold := C.top.threshold }
  bottom_len := by simp [C.bottom_len]
  bottom_fanIn := by
    intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    simpa using C.bottom_fanIn g₀ hg₀
  top_fanIn := by
    have htw :
        ({ terms := C.top.terms.map fun p => (⟨p.1.val, by simp [p.1.isLt]⟩, p.2)
           threshold := C.top.threshold } : PosThrGate (C.bottom.map (PosThrGate.permute σ)).length).totalWeight =
          C.top.totalWeight := by
      rcases C.top with ⟨terms, thr⟩
      induction terms with
      | nil => simp [PosThrGate.totalWeight]
      | cons a rest ih =>
          change PosThrGate.totalWeight ⟨(⟨a.1.val, _⟩, a.2) :: _, thr⟩ =
            PosThrGate.totalWeight ⟨a :: rest, thr⟩
          rw [PosThrGate.totalWeight_cons, PosThrGate.totalWeight_cons, ih]
    rw [htw]
    exact C.top_fanIn

/-- Monotonicity of `MajDepth2.eval`. -/
theorem eval_monotone {n k : Nat} (C : MajDepth2 n k) {A B : Assign n} (h : leAssign A B) :
    C.eval A = true → C.eval B = true := by
  unfold eval
  refine C.top.eval_monotone (fun j hj => ?_)
  exact C.bottom[j].eval_monotone h hj

/-- Every `g ∈ C.bottom` has `g.maxVarWeight ≤ C.maxBottomWeight`. -/
theorem maxVarWeight_le_maxBottomWeight {n k : Nat} (C : MajDepth2 n k) {g : PosThrGate n}
    (hg : g ∈ C.bottom) : g.maxVarWeight ≤ C.maxBottomWeight :=
  (PosThrGate.foldl_max_bounds C.bottom PosThrGate.maxVarWeight 0).2 g hg

/-- `C.maxBottomWeight ≤ W ↔ ∀ g ∈ C.bottom, ∀ i, g.varWeight i ≤ W`. -/
theorem maxBottomWeight_le_iff {n k : Nat} (C : MajDepth2 n k) (W : Nat) :
    C.maxBottomWeight ≤ W ↔ ∀ g ∈ C.bottom, ∀ i : Fin n, g.varWeight i ≤ W := by
  constructor
  · intro h g hg i
    exact le_trans (g.varWeight_le_maxVarWeight i) (le_trans (C.maxVarWeight_le_maxBottomWeight hg) h)
  · intro h
    exact PosThrGate.foldl_max_le C.bottom PosThrGate.maxVarWeight 0 W (Nat.zero_le W)
      fun g hg => (g.maxVarWeight_le_iff W).mpr (h g hg)

private theorem mem_foldr_union_support {n : Nat} {i : Fin n}
    (gs : List (PosThrGate n)) {g : PosThrGate n} (hg : g ∈ gs) (hpos : 0 < g.varWeight i) :
    i ∈ gs.foldr (fun g acc => PosThrGate.supportFinset g ∪ acc) ∅ := by
  induction gs with
  | nil => cases hg
  | cons b bs ih =>
      rcases List.mem_cons.mp hg with rfl | hmem
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
      · exact Finset.mem_union_right _ (ih hmem)

/-- `C.readVars.card ≤ k * k`. -/
theorem readVars_card_le {n k : Nat} (C : MajDepth2 n k) : C.readVars.card ≤ k * k := by
  have hsub : C.readVars ⊆ C.bottom.foldr (fun g acc => PosThrGate.supportFinset g ∪ acc) ∅ := by
    intro i hi
    rw [readVars, Finset.mem_filter] at hi
    rcases hi.2 with ⟨g, hg, hpos⟩
    exact mem_foldr_union_support C.bottom hg hpos
  have hcard : ∀ (gs : List (PosThrGate n)), (∀ g ∈ gs, g.totalWeight ≤ k) →
      (gs.foldr (fun g acc => PosThrGate.supportFinset g ∪ acc) ∅).card ≤ gs.length * k := by
    intro gs hgs
    induction gs with
    | nil => simp
    | cons b bs ih =>
        simp only [List.foldr_cons, List.length_cons]
        have h1 : (PosThrGate.supportFinset b ∪
              bs.foldr (fun g acc => PosThrGate.supportFinset g ∪ acc) ∅).card ≤
            (PosThrGate.supportFinset b).card +
              (bs.foldr (fun g acc => PosThrGate.supportFinset g ∪ acc) ∅).card :=
          Finset.card_union_le _ _
        have h2 := le_trans b.supportFinset_card_le_totalWeight (hgs b List.mem_cons_self)
        have h3 := ih fun g hg => hgs g (List.mem_cons_of_mem _ hg)
        nlinarith
  calc C.readVars.card
      ≤ (C.bottom.foldr (fun g acc => PosThrGate.supportFinset g ∪ acc) ∅).card :=
          Finset.card_le_card hsub
    _ ≤ C.bottom.length * k := hcard C.bottom C.bottom_fanIn
    _ ≤ k * k := Nat.mul_le_mul_right k C.bottom_len

/-- `C.eval A` depends only on coordinates in `C.readVars`. -/
theorem eval_congr_readVars {n k : Nat} (C : MajDepth2 n k) {A B : Assign n}
    (h : ∀ i ∈ C.readVars, A i = B i) : C.eval A = C.eval B := by
  unfold eval
  congr 1
  funext j
  refine C.bottom[j].eval_congr_support fun i hi => h i ?_
  rw [readVars, Finset.mem_filter]
  exact ⟨Finset.mem_univ i, C.bottom[j], List.getElem_mem j.isLt, (Finset.mem_filter.mp hi).2⟩

/-- Evaluation of `C.permute σ` equals `C.eval (A ∘ σ)`. -/
@[simp] theorem eval_permute {n k : Nat} (σ : Equiv.Perm (Fin n)) (C : MajDepth2 n k)
    (A : Assign n) : (C.permute σ).eval A = C.eval (A ∘ σ) := by
  unfold eval permute
  dsimp only
  let v₁ : Fin (C.bottom.map (PosThrGate.permute σ)).length → Bool :=
    fun j => (C.bottom.map (PosThrGate.permute σ))[j].eval A
  let v₀ : Fin C.bottom.length → Bool := fun j => C.bottom[j].eval (A ∘ σ)
  have hlen : ∀ (terms : List (Fin C.bottom.length × Nat)) (thr : Nat),
      PosThrGate.evalWeight
          ({ terms := terms.map fun p => (⟨p.1.val, by simp [p.1.isLt]⟩, p.2)
             threshold := thr } : PosThrGate (C.bottom.map (PosThrGate.permute σ)).length) v₁ =
        PosThrGate.evalWeight ({ terms := terms, threshold := thr } : PosThrGate C.bottom.length)
          v₀ := by
    intro terms thr
    induction terms with
    | nil => simp [PosThrGate.evalWeight]
    | cons a rest ih =>
        change PosThrGate.evalWeight ⟨(⟨a.1.val, _⟩, a.2) :: _, thr⟩ v₁ =
          PosThrGate.evalWeight ⟨a :: rest, thr⟩ v₀
        rw [PosThrGate.evalWeight_cons, PosThrGate.evalWeight_cons, ih]
        have hbit : v₁ ⟨a.1.val, by simp [a.1.isLt]⟩ = v₀ a.1 := by
          simp [v₁, v₀, List.getElem_map, PosThrGate.eval_permute]
        rw [hbit]
  unfold PosThrGate.eval
  exact congrArg (fun x => decide (C.top.threshold ≤ x)) (hlen C.top.terms C.top.threshold)

end MajDepth2

/-- Depth-3 majority / positive-threshold circuit `MAJ_k ∘ MAJ_k ∘ MAJ_k` on `n` inputs:
each gate across all three layers has total weight at most `k`. -/
structure MajDepth3 (n k : Nat) where
  -- Layer-1 threshold gates reading the `n` inputs.
  layer1 : List (PosThrGate n)
  -- Layer-2 threshold gates reading Layer-1 outputs.
  layer2 : List (PosThrGate layer1.length)
  -- Top-level threshold gate reading Layer-2 outputs.
  top : PosThrGate layer2.length
  -- Every Layer-1 gate has fan-in (weight sum) at most `k`.
  layer1_fanIn : ∀ g ∈ layer1, g.totalWeight ≤ k
  -- Every Layer-2 gate has fan-in (weight sum) at most `k`.
  layer2_fanIn : ∀ g ∈ layer2, g.totalWeight ≤ k
  -- Top gate has fan-in (weight sum) at most `k`.
  top_fanIn : top.totalWeight ≤ k
  deriving DecidableEq

namespace MajDepth3

/-- Evaluate `C : MajDepth3 n k` on assignment `A : Assign n`. -/
def eval {n k : Nat} (C : MajDepth3 n k) (A : Assign n) : Bool :=
  let v1 : Fin C.layer1.length → Bool := fun i => C.layer1[i].eval A
  let v2 : Fin C.layer2.length → Bool := fun j => C.layer2[j].eval v1
  C.top.eval v2

/-- Monotonicity of `MajDepth3.eval`. -/
theorem eval_monotone {n k : Nat} (C : MajDepth3 n k) {A B : Assign n} (h : leAssign A B) :
    C.eval A = true → C.eval B = true := by
  unfold eval
  dsimp only
  refine C.top.eval_monotone (fun j hj => ?_)
  refine C.layer2[j].eval_monotone (fun i hi => ?_) hj
  exact C.layer1[i].eval_monotone h hi

end MajDepth3

end MajorityFormulas

/-! ## Section 2: Chernoff–Hoeffding & Hypergeometric Negative-Association (`Lemma 1`) -/

section Concentration

/-- Uniform probability distribution on `{0, 1}^n` (`Assign n`). -/
noncomputable def unifAssignDist (n : Nat) : ProbDist (Assign n) :=
  unifProbDist (Assign n)

/-- Cardinality of `{A : Assign n | ∀ i ∈ S, A i = true}` equals `2 ^ (n - S.card)`. -/
theorem card_filter_forall_true {n : Nat} (S : Finset (Fin n)) :
    (Finset.univ.filter fun A : Assign n => ∀ i ∈ S, A i = true).card = 2 ^ (n - S.card) := by
  have hS : S.card ≤ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := Finset.card_fin n
  have hcomp : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  have heq : (Finset.univ.filter fun A : Assign n => ∀ i ∈ S, A i = true).card =
      Fintype.card ({ i : Fin n // i ∉ S } → Bool) := by
    rw [← Fintype.card_coe (Finset.univ.filter fun A : Assign n => ∀ i ∈ S, A i = true)]
    refine Fintype.card_of_bijective
      (f := fun (A : { A : Assign n // A ∈ Finset.univ.filter fun A : Assign n => ∀ i ∈ S, A i = true })
          (x : { i : Fin n // i ∉ S }) => A.1 x.1) ⟨?_, ?_⟩
    · intro A₁ A₂ h
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ S
      · have h1 := (Finset.mem_filter.mp A₁.2).2 i hi
        have h2 := (Finset.mem_filter.mp A₂.2).2 i hi
        rw [h1, h2]
      · exact congrFun h ⟨i, hi⟩
    · intro g
      let A : Assign n := fun i => if hi : i ∈ S then true else g ⟨i, hi⟩
      refine ⟨⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [A, hi]⟩⟩, ?_⟩
      funext x
      simp [A, x.2]
  rw [heq, Fintype.card_fun, Fintype.card_bool]
  have hnot : (Finset.univ.filter fun i : Fin n => i ∉ S) = Finset.univ \ S := by
    ext i; simp
  have hcard_sub : Fintype.card { i : Fin n // i ∉ S } = n - S.card := by
    rw [Fintype.card_subtype, hnot, hcomp]
  rw [hcard_sub]

/-- Subset-product bound `1 / 2` for uniform hypercube coordinates `A i`. -/
theorem unifAssign_subsetProdBound (n : Nat) :
    HasAllSubsetProdBound (unifAssignDist n) (fun i A => A i) ((1 : ℝ) / 2) := by
  intro S
  rw [expect_subsetProd_eq_prob]
  unfold unifAssignDist unifProbDist probEvent
  simp only [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, card_filter_forall_true S]
  have hcard : Fintype.card (Assign n) = 2 ^ n := by simp
  rw [hcard]
  have hS : S.card ≤ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := Finset.card_fin n
  have hpow : (2 : ℝ) ^ (n - S.card) * ((2 : ℝ) ^ n)⁻¹ = ((1 : ℝ) / 2) ^ S.card := by
    have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - S.card) * (2 : ℝ) ^ S.card := by
      rw [← pow_add, Nat.sub_add_cancel hS]
    rw [hsplit]
    have h1 : (2 : ℝ) ^ (n - S.card) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ S.card ≠ 0 := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    field_simp [h1, h2]
  simpa [Nat.cast_pow] using hpow.le

/-- Subset-product bound `1 / 2` for negated uniform hypercube coordinates `!A i`. -/
theorem unifAssign_not_subsetProdBound (n : Nat) :
    HasAllSubsetProdBound (unifAssignDist n) (fun i A => !A i) ((1 : ℝ) / 2) := by
  intro S
  rw [expect_subsetProd_eq_prob]
  have hcard_eq :
      (Finset.univ.filter fun A : Assign n => ∀ i ∈ S, (!A i) = true).card =
        (Finset.univ.filter fun A : Assign n => ∀ i ∈ S, A i = true).card := by
    refine Finset.card_bij (fun A _ => compAssign A) ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter] at hA ⊢
      exact ⟨Finset.mem_univ _, fun i hi => by simpa [compAssign] using hA.2 i hi⟩
    · intro A₁ _ A₂ _ h
      funext i
      have hi := congrFun h i
      simpa [compAssign] using Bool.not_inj hi
    · intro B hB
      rw [Finset.mem_filter] at hB
      refine ⟨compAssign B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
        simp [compAssign, hB.2 i hi]⟩, ?_⟩
      funext i; simp [compAssign]
  unfold unifAssignDist unifProbDist probEvent
  simp only [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, hcard_eq, card_filter_forall_true S]
  have hcard : Fintype.card (Assign n) = 2 ^ n := by simp
  rw [hcard]
  have hS : S.card ≤ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := Finset.card_fin n
  have hpow : (2 : ℝ) ^ (n - S.card) * ((2 : ℝ) ^ n)⁻¹ = ((1 : ℝ) / 2) ^ S.card := by
    have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - S.card) * (2 : ℝ) ^ S.card := by
      rw [← pow_add, Nat.sub_add_cancel hS]
    rw [hsplit]
    have h1 : (2 : ℝ) ^ (n - S.card) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ S.card ≠ 0 := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    field_simp [h1, h2]
  simpa [Nat.cast_pow] using hpow.le

/-- **Lemma 1 (Two-Sided Additive Hoeffding on Uniform `{0, 1}^n`):**
`Pr_A[|w(A) - n / 2| ≥ η * n] ≤ 2 * exp(-2 * η^2 * n)`. -/
theorem lemma1_unifAssign_two_sided (n : Nat) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) :
    probEvent (unifAssignDist n)
        (fun A => η * (n : ℝ) ≤ |(hammingWeight A : ℝ) - ((1 : ℝ) / 2) * (n : ℝ)|) ≤
      2 * Real.exp (-2 * η ^ 2 * (n : ℝ)) := by
  have heq : (fun A : Assign n => hitCount (fun i A => A i) A) = hammingWeight := by
    funext A; rfl
  have h := ik10_hoeffding_two_sided (unifAssignDist n) (fun i A => A i)
    (δ := 1 / 2) (η := η) hη0 hη1 (by linarith)
    (unifAssign_subsetProdBound n)
    (by
      have hnb := unifAssign_not_subsetProdBound n
      rwa [show (1 : ℝ) / 2 = 1 - 1 / 2 by ring] at hnb)
  simpa [heq] using h

/-- **Product-Space Subset-Product Bound:**
Independent identical draws `ω : Fin k → α` under `unifProbDist (Fin k → α)` satisfy
`HasAllSubsetProdBound` with threshold `p = Pr_{a ∼ unif α}[f a = true]`. -/
theorem unifTuple_subsetProdBound {k : Nat} {α : Type*} [Fintype α] [Nonempty α]
    (f : α → Bool) :
    HasAllSubsetProdBound (unifProbDist (Fin k → α)) (fun i ω => f (ω i))
      (probEvent (unifProbDist α) (fun a => f a = true)) := by
  intro S
  rw [expect_subsetProd_eq_prob]
  let A_f : Finset α := Finset.univ.filter fun a : α => f a = true
  have hp_eq : probEvent (unifProbDist α) (fun a => f a = true) =
      (A_f.card : ℝ) / (Fintype.card α : ℝ) := by
    unfold probEvent unifProbDist
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [div_eq_mul_inv]
  have hcnt :
      (Finset.univ.filter fun ω : Fin k → α => ∀ i ∈ S, f (ω i) = true).card =
        A_f.card ^ S.card * (Fintype.card α) ^ (k - S.card) := by
    have hS : S.card ≤ k := by
      calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ S
        _ = k := Finset.card_fin k
    have heq :
        (Finset.univ.filter fun ω : Fin k → α => ∀ i ∈ S, f (ω i) = true).card =
          Fintype.card (({ i : Fin k // i ∈ S } → A_f) × ({ i : Fin k // i ∉ S } → α)) := by
      rw [← Fintype.card_coe (Finset.univ.filter fun ω : Fin k → α => ∀ i ∈ S, f (ω i) = true)]
      symm
      refine Fintype.card_of_bijective
        (f := fun (p : ({ i : Fin k // i ∈ S } → A_f) × ({ i : Fin k // i ∉ S } → α)) =>
          (⟨fun i => if hi : i ∈ S then (p.1 ⟨i, hi⟩).1 else p.2 ⟨i, hi⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
              simp only [hi, ↓reduceDIte]
              exact (Finset.mem_filter.mp (p.1 ⟨i, hi⟩).2).2⟩⟩ :
            { ω : Fin k → α // ω ∈ Finset.univ.filter fun ω : Fin k → α =>
              ∀ i ∈ S, f (ω i) = true })) ⟨?_, ?_⟩
      · intro p q h
        have hfun : (fun i => if hi : i ∈ S then (p.1 ⟨i, hi⟩).1 else p.2 ⟨i, hi⟩) =
            fun i => if hi : i ∈ S then (q.1 ⟨i, hi⟩).1 else q.2 ⟨i, hi⟩ :=
          congrArg Subtype.val h
        ext x
        · have hx := congrFun hfun x.1
          simp [x.2] at hx
          exact congrArg Subtype.val hx
        · have hx := congrFun hfun x.1
          simp [x.2] at hx
          exact hx
      · intro ω
        have hω := (Finset.mem_filter.mp ω.2).2
        refine ⟨(fun x => ⟨ω.1 x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω x.1 x.2⟩⟩,
          fun x => ω.1 x.1), ?_⟩
        apply Subtype.ext
        funext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi]
    rw [heq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
    have hSc : Fintype.card { i : Fin k // i ∈ S } = S.card := Fintype.card_coe S
    have hSc_not : Fintype.card { i : Fin k // i ∉ S } = k - S.card := by
      have hnot : (Finset.univ.filter fun i : Fin k => i ∉ S) = Finset.univ \ S := by
        ext i; simp
      rw [Fintype.card_subtype, hnot, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_fin]
    rw [hSc, hSc_not, Fintype.card_coe]
  unfold unifProbDist probEvent
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt, hp_eq]
  rw [Fintype.card_fun, Fintype.card_fin]
  have hS : S.card ≤ k := by
    calc S.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ S
      _ = k := Finset.card_fin k
  have hsplit : (Fintype.card α : ℝ) ^ k =
      (Fintype.card α : ℝ) ^ (k - S.card) * (Fintype.card α : ℝ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hS]
  have hα_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  push_cast
  rw [hsplit]
  have h1 : (Fintype.card α : ℝ) ^ (k - S.card) ≠ 0 := by positivity
  have h2 : (Fintype.card α : ℝ) ^ S.card ≠ 0 := by positivity
  rw [mul_pow, inv_pow, ← div_eq_mul_inv]
  change (A_f.card : ℝ) ^ S.card * (Fintype.card α : ℝ) ^ (k - S.card) /
      ((Fintype.card α : ℝ) ^ (k - S.card) * (Fintype.card α : ℝ) ^ S.card) ≤
    (A_f.card : ℝ) ^ S.card / (Fintype.card α : ℝ) ^ S.card
  field_simp [h1, h2]
  exact le_rfl

private theorem mul_pred_descFactorial (n k : Nat) :
    n * (n - 1).descFactorial k = n.descFactorial (k + 1) := by
  cases n with
  | zero => simp
  | succ m => exact (Nat.succ_descFactorial_succ m k).symm

/-- Auxiliary generalized permutation-counting identity over an arbitrary finite type `α`. -/
private theorem card_perm_maps_subset_gen :
    ∀ (k : Nat) {α : Type*} [Fintype α] [DecidableEq α] (U S₀ : Finset α), U.card = k →
      (Finset.univ.filter fun σ : Equiv.Perm α => ∀ x ∈ U, σ x ∈ S₀).card =
        Nat.factorial (Fintype.card α - U.card) * S₀.card.descFactorial U.card
  | 0, α, _, _, U, S₀, hU => by
      have hUe : U = ∅ := Finset.card_eq_zero.mp hU
      subst hUe
      simp [Nat.descFactorial_zero, Fintype.card_perm]
  | k + 1, α, instF, instD, U, S₀, hU => by
      classical
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haU⟩ := hne
      let V := U.erase a
      have hV_card : V.card = k := by rw [Finset.card_erase_of_mem haU, hU]; omega
      have haV : a ∉ V := Finset.notMem_erase a U
      have hU_eq : U = insert a V := (Finset.insert_erase haU).symm
      let Aset := Finset.univ.filter fun σ : Equiv.Perm α => ∀ x ∈ U, σ x ∈ S₀
      have hpart : Aset.card = ∑ y ∈ S₀,
          (Aset.filter fun σ => σ a = y).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm α => σ a)
          (s := Aset) (t := S₀)]
        intro σ hσ
        exact (Finset.mem_filter.mp hσ).2 a haU
      have hfib : ∀ y ∈ S₀, (Aset.filter fun σ => σ a = y).card =
          Nat.factorial (Fintype.card α - 1 - k) * (S₀.card - 1).descFactorial k := by
        intro y hy
        let α' := { z : α // z ≠ a }
        let V' : Finset α' := V.subtype (· ≠ a)
        let S' : Finset α' :=
          ((S₀.erase y).map (Equiv.swap y a).toEmbedding).subtype (· ≠ a)
        have hV'_card : V'.card = k := by
          rw [Finset.card_subtype]
          have hflt : (V.filter fun z => z ≠ a) = V :=
            Finset.filter_true_of_mem fun z hz hza => haV (hza ▸ hz)
          rw [hflt, hV_card]
        have hS'_card : S'.card = S₀.card - 1 := by
          rw [Finset.card_subtype]
          have hflt : (((S₀.erase y).map (Equiv.swap y a).toEmbedding).filter fun z => z ≠ a) =
              (S₀.erase y).map (Equiv.swap y a).toEmbedding := by
            refine Finset.filter_true_of_mem fun z hz hza => ?_
            rw [Finset.mem_map] at hz
            rcases hz with ⟨w, hw, hwe⟩
            have hwa : Equiv.swap y a w = a := hwe.trans hza
            have hwy : w = y := (Equiv.swap y a).injective (by simpa using hwa)
            exact (Finset.mem_erase.mp hw).1 hwy
          rw [hflt, Finset.card_map, Finset.card_erase_of_mem hy]
        have hcard_α' : Fintype.card α' = Fintype.card α - 1 := by
          rw [Fintype.card_subtype]
          have hflt : (Finset.univ.filter fun z : α => z ≠ a) = Finset.univ.erase a := by
            ext z; simp [and_comm]
          rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
        let fwd : { σ : Equiv.Perm α // σ ∈ Aset.filter (fun σ => σ a = y) } →
            { τ : Equiv.Perm α' // ∀ z ∈ V', τ z ∈ S' } := fun ⟨σ, hσ⟩ => by
          have hσA := Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1
          have hσa : σ a = y := (Finset.mem_filter.mp hσ).2
          let τ₀ : Equiv.Perm α := Equiv.swap y a * σ
          have hτ₀a : τ₀ a = a := by simp [τ₀, hσa]
          let τ : Equiv.Perm α' :=
            { toFun := fun z => ⟨τ₀ z.1, fun h => z.2 (τ₀.injective (h.trans hτ₀a.symm))⟩
              invFun := fun z => ⟨τ₀.symm z.1, fun h => z.2 (by
                have h1 := congrArg τ₀ h
                rw [Equiv.apply_symm_apply] at h1
                exact h1.trans hτ₀a)⟩
              left_inv := fun z => Subtype.ext (τ₀.symm_apply_apply z.1)
              right_inv := fun z => Subtype.ext (τ₀.apply_symm_apply z.1) }
          refine ⟨τ, fun z hz => ?_⟩
          have hzV : z.1 ∈ V := (Finset.mem_subtype.mp hz)
          have hσz : σ z.1 ∈ S₀.erase y := Finset.mem_erase.mpr
            ⟨fun he => z.2 (σ.injective (he.trans hσa.symm)),
              hσA.2 z.1 (Finset.mem_of_mem_erase hzV)⟩
          refine Finset.mem_subtype.mpr (Finset.mem_map.mpr ⟨σ z.1, hσz, rfl⟩)
        let bwd : { τ : Equiv.Perm α' // ∀ z ∈ V', τ z ∈ S' } →
            { σ : Equiv.Perm α // σ ∈ Aset.filter (fun σ => σ a = y) } := fun ⟨τ, hτ⟩ => by
          let τ₀ : Equiv.Perm α :=
            { toFun := fun z => if hz : z = a then a else (τ ⟨z, hz⟩).1
              invFun := fun z => if hz : z = a then a else (τ.symm ⟨z, hz⟩).1
              left_inv := fun z => by
                by_cases hz : z = a
                · simp [hz]
                · have hnz : (τ ⟨z, hz⟩).1 ≠ a := (τ ⟨z, hz⟩).2
                  simp [hz, hnz]
              right_inv := fun z => by
                by_cases hz : z = a
                · simp [hz]
                · have hnz : (τ.symm ⟨z, hz⟩).1 ≠ a := (τ.symm ⟨z, hz⟩).2
                  simp [hz, hnz] }
          let σ : Equiv.Perm α := Equiv.swap y a * τ₀
          have hσa : σ a = y := by simp [σ, τ₀]
          refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩, hσa⟩⟩
          rw [hU_eq, Finset.mem_insert] at hx
          rcases hx with rfl | hxV
          · simpa [hσa] using hy
          · have hxa : x ≠ a := fun h => haV (h ▸ hxV)
            have hmem := hτ ⟨x, hxa⟩ (Finset.mem_subtype.mpr hxV)
            rw [Finset.mem_subtype, Finset.mem_map] at hmem
            rcases hmem with ⟨w, hw, hwe⟩
            have hσx : σ x = Equiv.swap y a (τ ⟨x, hxa⟩).1 := by
              simp [σ, τ₀, hxa]
            rw [hσx, ← hwe]
            simpa using (Finset.mem_erase.mp hw).2
        have hbij :
            (Aset.filter fun σ => σ a = y).card =
              (Finset.univ.filter fun τ : Equiv.Perm α' => ∀ z ∈ V', τ z ∈ S').card := by
          rw [← Fintype.card_coe (Aset.filter fun σ => σ a = y),
              ← Fintype.card_coe (Finset.univ.filter fun τ : Equiv.Perm α' => ∀ z ∈ V', τ z ∈ S')]
          refine Fintype.card_of_bijective
            (f := fun (x : { σ : Equiv.Perm α // σ ∈ Aset.filter fun σ => σ a = y }) =>
              (⟨(fwd x).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (fwd x).2⟩⟩ :
                { τ : Equiv.Perm α' // τ ∈ Finset.univ.filter fun τ : Equiv.Perm α' => ∀ z ∈ V', τ z ∈ S' }))
            ⟨?_, ?_⟩
          · intro x₁ x₂ h
            apply Subtype.ext
            ext z
            by_cases hz : z = a
            · subst hz
              have h1 := (Finset.mem_filter.mp x₁.2).2
              have h2 := (Finset.mem_filter.mp x₂.2).2
              exact h1.trans h2.symm
            · have hτ := congrArg (fun p => (p.1 ⟨z, hz⟩).1) h
              exact (Equiv.swap y a).injective hτ
          · intro w
            have hw := (Finset.mem_filter.mp w.2).2
            let b := bwd ⟨w.1, hw⟩
            refine ⟨⟨b.1, b.2⟩, Subtype.ext ?_⟩
            ext z
            simp only [fwd, bwd, b, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply,
              Equiv.swap_apply_self]
            have hne : z.1 ≠ a := z.2
            simp [hne]
        rw [hbij]
        have ih := card_perm_maps_subset_gen k V' S' hV'_card
        rw [hV'_card, hS'_card, hcard_α'] at ih
        exact ih
      rw [hpart]
      rw [Finset.sum_congr rfl fun y hy => hfib y hy]
      rw [Finset.sum_const, nsmul_eq_mul, hU]
      have hfac_eq : Fintype.card α - 1 - k = Fintype.card α - (k + 1) := by omega
      rw [hfac_eq]
      change S₀.card * ((Fintype.card α - (k + 1)).factorial * (S₀.card - 1).descFactorial k) =
        (Fintype.card α - (k + 1)).factorial * S₀.card.descFactorial (k + 1)
      rw [Nat.mul_left_comm, mul_pred_descFactorial]

/-- Exact permutation-counting identity for `S₀ ⊆ Fin m` and `U ⊆ Fin t`:
`#{σ : Perm (Fin m) | ∀ i ∈ U, σ(i) ∈ S₀} = (m - U.card)! * S₀.card.descFactorial U.card`
when `U` embeds into `Fin m` (`t ≤ m`). -/
theorem card_perm_maps_subset {m t : Nat} (htm : t ≤ m) (S₀ : Finset (Fin m))
    (U : Finset (Fin t)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
        ∀ i ∈ U, σ ⟨i.val, lt_of_lt_of_le i.isLt htm⟩ ∈ S₀).card =
      Nat.factorial (m - U.card) * S₀.card.descFactorial U.card := by
  let U' : Finset (Fin m) := U.image fun i => ⟨i.val, lt_of_lt_of_le i.isLt htm⟩
  have hU'_card : U'.card = U.card :=
    Finset.card_image_of_injective U fun a b h => Fin.ext (congrArg (Fin.val (n := m)) h)
  have hfilt_eq :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
          ∀ i ∈ U, σ ⟨i.val, lt_of_lt_of_le i.isLt htm⟩ ∈ S₀) =
        Finset.univ.filter fun σ : Equiv.Perm (Fin m) => ∀ x ∈ U', σ x ∈ S₀ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U', Finset.mem_image]
    exact ⟨fun h x ⟨i, hi, hx⟩ => hx ▸ h i hi,
      fun h i hi => h _ ⟨i, hi, rfl⟩⟩
  rw [hfilt_eq, ← hU'_card]
  convert card_perm_maps_subset_gen U'.card U' S₀ rfl
  simp [Fintype.card_fin]

/-- Hypergeometric subset-product bound (`HasAllSubsetProdBound`) over `Equiv.Perm (Fin m)`
with density `S₀.card / m`. -/
theorem perm_hypergeom_subsetProdBound {m t : Nat} (hm : 1 ≤ m) (htm : t ≤ m)
    (S₀ : Finset (Fin m)) :
    HasAllSubsetProdBound (unifProbDist (Equiv.Perm (Fin m)))
      (fun (i : Fin t) (σ : Equiv.Perm (Fin m)) =>
        decide (σ ⟨i.val, lt_of_lt_of_le i.isLt htm⟩ ∈ S₀))
      ((S₀.card : ℝ) / (m : ℝ)) := by
  intro U
  rw [expect_subsetProd_eq_prob]
  unfold unifProbDist probEvent
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, decide_eq_true_eq]
  rw [card_perm_maps_subset htm S₀ U, Fintype.card_perm, Fintype.card_fin]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hU_le : U.card ≤ m := le_trans (by simpa using Finset.card_le_univ U) htm
  have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [← div_eq_mul_inv]
  rw [div_le_iff₀ hfac_pos]
  have hdesc_split :
      (Nat.factorial (m - U.card) : ℝ) * (Nat.descFactorial m U.card : ℝ) =
        (Nat.factorial m : ℝ) := by
    exact_mod_cast (by
      rw [Nat.mul_comm, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.mul_comm (Nat.factorial U.card),
        Nat.choose_mul_factorial_mul_factorial hU_le])
  have hnum : (S₀.card.descFactorial U.card : ℝ) * (m : ℝ) ^ U.card ≤
      (S₀.card : ℝ) ^ U.card * (Nat.descFactorial m U.card : ℝ) := by
    have hnat : ∀ j : Nat, j ≤ m →
        S₀.card.descFactorial j * m ^ j ≤ S₀.card ^ j * m.descFactorial j := by
      intro j hjm
      induction j with
      | zero => simp
      | succ j ih =>
          have hj : j ≤ m := Nat.le_of_succ_le hjm
          rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.pow_succ, Nat.pow_succ]
          have hstep : (S₀.card - j) * m ≤ S₀.card * (m - j) := by
            have hS : S₀.card ≤ m := by
              calc S₀.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ S₀
                _ = m := Finset.card_fin m
            by_cases hjS : j ≤ S₀.card
            · zify [show j ≤ m by omega, hjS]
              nlinarith [show (S₀.card : Int) ≤ (m : Int) by exact_mod_cast hS]
            · have h0 : S₀.card - j = 0 := by omega
              rw [h0]; simp
          calc (S₀.card - j) * S₀.card.descFactorial j * (m ^ j * m)
              = ((S₀.card - j) * m) * (S₀.card.descFactorial j * m ^ j) := by ring
            _ ≤ (S₀.card * (m - j)) * (S₀.card ^ j * m.descFactorial j) :=
                Nat.mul_le_mul hstep (ih hj)
            _ = S₀.card ^ j * S₀.card * ((m - j) * m.descFactorial j) := by ring
    exact_mod_cast hnat U.card hU_le
  have hmU_pos : (0 : ℝ) < (m : ℝ) ^ U.card := pow_pos hm_pos U.card
  rw [div_pow]
  push_cast
  calc ((Nat.factorial (m - U.card) : ℝ) * (S₀.card.descFactorial U.card : ℝ))
      = ((Nat.factorial (m - U.card) : ℝ) * (S₀.card.descFactorial U.card : ℝ) * (m : ℝ) ^ U.card) /
          (m : ℝ) ^ U.card := by
        field_simp [hmU_pos.ne']
    _ ≤ ((Nat.factorial (m - U.card) : ℝ) * ((S₀.card : ℝ) ^ U.card *
          (Nat.descFactorial m U.card : ℝ))) / (m : ℝ) ^ U.card := by
        refine div_le_div_of_nonneg_right ?_ hmU_pos.le
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg _)
    _ = ((S₀.card : ℝ) ^ U.card / (m : ℝ) ^ U.card) *
          ((Nat.factorial (m - U.card) : ℝ) * (Nat.descFactorial m U.card : ℝ)) := by ring
    _ = (S₀.card : ℝ) ^ U.card / (m : ℝ) ^ U.card * (Nat.factorial m : ℝ) := by
        rw [hdesc_split]

/-- Complemented hypergeometric subset-product bound (`1 - S₀.card / m`) over `Equiv.Perm (Fin m)`. -/
theorem perm_hypergeom_not_subsetProdBound {m t : Nat} (hm : 1 ≤ m) (htm : t ≤ m)
    (S₀ : Finset (Fin m)) :
    HasAllSubsetProdBound (unifProbDist (Equiv.Perm (Fin m)))
      (fun (i : Fin t) (σ : Equiv.Perm (Fin m)) =>
        !(decide (σ ⟨i.val, lt_of_lt_of_le i.isLt htm⟩ ∈ S₀)))
      (1 - (S₀.card : ℝ) / (m : ℝ)) := by
  have hcomp : (Finset.univ \ S₀).card = m - S₀.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  have hS : S₀.card ≤ m := by
    calc S₀.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ S₀
      _ = m := Finset.card_fin m
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hratio : 1 - (S₀.card : ℝ) / (m : ℝ) = ((Finset.univ \ S₀).card : ℝ) / (m : ℝ) := by
    rw [hcomp, Nat.cast_sub hS]
    field_simp [hm_ne]
  rw [hratio]
  have hbd := perm_hypergeom_subsetProdBound hm htm (Finset.univ \ S₀)
  intro U
  have heq : (fun (i : Fin t) (σ : Equiv.Perm (Fin m)) =>
      !(decide (σ ⟨i.val, lt_of_lt_of_le i.isLt htm⟩ ∈ S₀))) =
      fun (i : Fin t) (σ : Equiv.Perm (Fin m)) =>
        decide (σ ⟨i.val, lt_of_lt_of_le i.isLt htm⟩ ∈ Finset.univ \ S₀) := by
    funext i σ
    simp [Finset.mem_sdiff]
  rw [heq]
  exact hbd U

/-- **Hypergeometric Two-Sided Hoeffding Bound (`Lemma 1` Without Replacement):**
For `S₀ ⊆ Fin m` and `t ≤ m`, a random permutation's prefix `T` of size `t` satisfies
`Pr[| |T ∩ S₀| - t * |S₀|/m | ≥ η * t] ≤ 2 * exp(-2 * η^2 * t)`. -/
theorem lemma1_hypergeom_two_sided {m t : Nat} (hm : 1 ≤ m) (htm : t ≤ m)
    (S₀ : Finset (Fin m)) {η : ℝ} (hη0 : 0 ≤ η)
    (hlo : η ≤ (S₀.card : ℝ) / (m : ℝ)) (hhi : (S₀.card : ℝ) / (m : ℝ) + η ≤ 1) :
    probEvent (unifProbDist (Equiv.Perm (Fin m)))
        (fun σ => η * (t : ℝ) ≤
          |(hitCount (fun (i : Fin t) (σ : Equiv.Perm (Fin m)) =>
              decide (σ ⟨i.val, lt_of_lt_of_le i.isLt htm⟩ ∈ S₀)) σ : ℝ) -
            ((S₀.card : ℝ) / (m : ℝ)) * (t : ℝ)|) ≤
      2 * Real.exp (-2 * η ^ 2 * (t : ℝ)) :=
  ik10_hoeffding_two_sided (unifProbDist (Equiv.Perm (Fin m)))
    (fun (i : Fin t) (σ : Equiv.Perm (Fin m)) =>
      decide (σ ⟨i.val, lt_of_lt_of_le i.isLt htm⟩ ∈ S₀))
    hη0 hlo hhi (perm_hypergeom_subsetProdBound hm htm S₀)
    (perm_hypergeom_not_subsetProdBound hm htm S₀)

/-- Hypergeometric point-mass probability `C(k, l) * C(m - k, t - l) / C(m, t)` when `l ≤ t`,
and `0` when `l > t`. -/
noncomputable def hypergeomProb (m k t l : Nat) : ℝ :=
  if l ≤ t then
    ((Nat.choose k l * Nat.choose (m - k) (t - l) : Nat) : ℝ) / (Nat.choose m t : ℝ)
  else 0

/-- Type of `t`-element subsets of `Fin m`. -/
abbrev SubsetCard (m t : Nat) := { T : Finset (Fin m) // T.card = t }

/-- `SubsetCard m t` is nonempty whenever `t ≤ m`. -/
theorem subsetCard_nonempty {m t : Nat} (htm : t ≤ m) : Nonempty (SubsetCard m t) := by
  have hle : t ≤ (Finset.univ : Finset (Fin m)).card := by simpa using htm
  obtain ⟨T, _, hTc⟩ := Finset.exists_subset_card_eq hle
  exact ⟨⟨T, hTc⟩⟩

/-- Uniform probability distribution on `SubsetCard m t` (`t ≤ m`). -/
noncomputable def subsetCardDist {m t : Nat} (htm : t ≤ m) : ProbDist (SubsetCard m t) :=
  @unifProbDist (SubsetCard m t) _ (subsetCard_nonempty htm)

/-- Cardinality of `SubsetCard m t` is `Nat.choose m t`. -/
theorem card_subsetCard (m t : Nat) : Fintype.card (SubsetCard m t) = Nat.choose m t := by
  have hcp : (Finset.powersetCard t (Finset.univ : Finset (Fin m))).card = Nat.choose m t := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  rw [← hcp, ← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun (T : SubsetCard m t) =>
    (⟨T.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2⟩⟩ :
      { T : Finset (Fin m) // T ∈ (Finset.univ : Finset (Fin m)).powersetCard t })) ⟨?_, ?_⟩
  · intro a b h
    cases a; cases b
    simp only [Subtype.mk.injEq] at h ⊢
    exact h
  · intro x; exact ⟨⟨x.1, (Finset.mem_powersetCard.mp x.2).2⟩, rfl⟩

/-- Exact cardinality of `{T : SubsetCard m t | T ∩ S₀ = R}` for `R ⊆ S₀`:
equals `Nat.choose (m - S₀.card) (t - R.card)` when `R.card ≤ t` and `0` otherwise. -/
theorem card_subsetCard_inter_eq {m t : Nat} (S₀ R : Finset (Fin m)) (hRS : R ⊆ S₀) :
    (Finset.univ.filter fun T : SubsetCard m t => T.1 ∩ S₀ = R).card =
      if R.card ≤ t then Nat.choose (m - S₀.card) (t - R.card) else 0 := by
  by_cases hRt : R.card ≤ t
  · simp only [hRt, ↓reduceIte]
    have hcomp : ((Finset.univ \ S₀).powersetCard (t - R.card)).card =
        Nat.choose (m - S₀.card) (t - R.card) := by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_fin]
    rw [← hcomp, ← Fintype.card_coe (Finset.univ.filter fun T : SubsetCard m t => T.1 ∩ S₀ = R),
        ← Fintype.card_coe ((Finset.univ \ S₀).powersetCard (t - R.card))]
    refine Fintype.card_of_bijective
      (f := fun T =>
        (⟨T.1.1 \ S₀, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _)
          le_rfl, by
            have hT := (Finset.mem_filter.mp T.2).2
            have hdisj : Disjoint (T.1.1 ∩ S₀) (T.1.1 \ S₀) :=
              Finset.disjoint_left.mpr fun x hx1 hx2 =>
                (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
            have hun : (T.1.1 ∩ S₀) ∪ (T.1.1 \ S₀) = T.1.1 := by
              ext x; by_cases hx : x ∈ S₀ <;> simp [hx]
            have hcard : (T.1.1 ∩ S₀).card + (T.1.1 \ S₀).card = T.1.1.card := by
              rw [← Finset.card_union_of_disjoint hdisj, hun]
            rw [hT, T.1.2] at hcard
            omega⟩⟩ :
          { U : Finset (Fin m) // U ∈ (Finset.univ \ S₀).powersetCard (t - R.card) }))
      ⟨?_, ?_⟩
    · intro T₁ T₂ h
      have h1 := (Finset.mem_filter.mp T₁.2).2
      have h2 := (Finset.mem_filter.mp T₂.2).2
      have hsdiff : T₁.1.1 \ S₀ = T₂.1.1 \ S₀ := congrArg Subtype.val h
      have hun1 : (T₁.1.1 ∩ S₀) ∪ (T₁.1.1 \ S₀) = T₁.1.1 := by
        ext x; by_cases hx : x ∈ S₀ <;> simp [hx]
      have hun2 : (T₂.1.1 ∩ S₀) ∪ (T₂.1.1 \ S₀) = T₂.1.1 := by
        ext x; by_cases hx : x ∈ S₀ <;> simp [hx]
      apply Subtype.ext; apply Subtype.ext
      rw [← hun1, ← hun2, h1, h2, hsdiff]
    · intro U
      have hU := Finset.mem_powersetCard.mp U.2
      have hdisj : Disjoint R U.1 := Finset.disjoint_left.mpr fun x hxR hxU =>
        (Finset.mem_sdiff.mp (hU.1 hxU)).2 (hRS hxR)
      let T : SubsetCard m t := ⟨R ∪ U.1, by
        rw [Finset.card_union_of_disjoint hdisj, hU.2]; omega⟩
      have hTinter : T.1 ∩ S₀ = R := by
        ext x
        simp only [T, Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxR | hxU, hxS⟩
          · exact hxR
          · exact absurd hxS (Finset.mem_sdiff.mp (hU.1 hxU)).2
        · intro hxR
          exact ⟨Or.inl hxR, hRS hxR⟩
      refine ⟨⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTinter⟩⟩, Subtype.ext ?_⟩
      ext x
      simp only [T, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxR | hxU, hnx⟩
        · exact absurd (hRS hxR) hnx
        · exact hxU
      · intro hxU
        exact ⟨Or.inr hxU, (Finset.mem_sdiff.mp (hU.1 hxU)).2⟩
  · simp only [hRt, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T _ hT
    have hle : (T.1 ∩ S₀).card ≤ T.1.card := Finset.card_le_card Finset.inter_subset_left
    rw [hT, T.2] at hle
    exact hRt hle

/-- Exact hypergeometric point-mass formula on `subsetCardDist htm`. -/
theorem probEvent_sub_hypergeom_eq {m t l : Nat} (htm : t ≤ m)
    (S₀ : Finset (Fin m)) :
    probEvent (subsetCardDist htm) (fun T => (T.1 ∩ S₀).card = l) =
      hypergeomProb m S₀.card t l := by
  unfold probEvent subsetCardDist unifProbDist hypergeomProb
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_subsetCard]
  by_cases hlt : l ≤ t
  · simp only [hlt, ↓reduceIte]
    have hpart :
        (Finset.univ.filter fun T : SubsetCard m t => (T.1 ∩ S₀).card = l).card =
          ∑ R ∈ S₀.powersetCard l,
            (Finset.univ.filter fun T : SubsetCard m t => T.1 ∩ S₀ = R).card := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun T : SubsetCard m t => T.1 ∩ S₀)
        (s := Finset.univ.filter fun T : SubsetCard m t => (T.1 ∩ S₀).card = l)
        (t := S₀.powersetCard l)]
      · refine Finset.sum_congr rfl fun R hR => ?_
        have hRl : R.card = l := (Finset.mem_powersetCard.mp hR).2
        congr 1
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hRl, h⟩⟩
      · intro T hT
        have hc := (Finset.mem_filter.mp hT).2
        exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hc⟩
    have hcongr :
        ∑ R ∈ S₀.powersetCard l,
            (Finset.univ.filter fun T : SubsetCard m t => T.1 ∩ S₀ = R).card =
          ∑ _R ∈ S₀.powersetCard l, Nat.choose (m - S₀.card) (t - l) := by
      refine Finset.sum_congr rfl fun R hR => ?_
      have hRm := Finset.mem_powersetCard.mp hR
      rw [card_subsetCard_inter_eq S₀ R hRm.1, hRm.2]
      simp [hlt]
    rw [hpart, hcongr, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      ← div_eq_mul_inv]
  · simp only [hlt, ↓reduceIte]
    have hempty :
        (Finset.univ.filter fun T : SubsetCard m t => (T.1 ∩ S₀).card = l) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T _ hT
      have hle : (T.1 ∩ S₀).card ≤ T.1.card := Finset.card_le_card Finset.inter_subset_left
      rw [hT, T.2] at hle
      exact hlt hle
    rw [hempty, Finset.card_empty]
    simp

/-- First-`t` prefix subset of `Fin m` selected by a permutation `σ : Equiv.Perm (Fin m)`. -/
def permPrefixSubset {m t : Nat} (htm : t ≤ m) (σ : Equiv.Perm (Fin m)) : SubsetCard m t :=
  ⟨(Finset.univ : Finset (Fin t)).image fun i => σ ⟨i.val, lt_of_lt_of_le i.isLt htm⟩, by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b h
      exact Fin.ext (congrArg (Fin.val (n := m)) (σ.injective h))⟩

/-- Exact pushforward from uniform permutations to uniform `t`-subsets of `Fin m`. -/
theorem probEvent_perm_eq_sub {m t : Nat} (htm : t ≤ m)
    (P : SubsetCard m t → Prop) [DecidablePred P] :
    probEvent (unifProbDist (Equiv.Perm (Fin m))) (fun σ => P (permPrefixSubset htm σ)) =
      probEvent (subsetCardDist htm) P := by
  have _ := subsetCard_nonempty htm
  unfold probEvent subsetCardDist unifProbDist
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [Fintype.card_perm, Fintype.card_fin, card_subsetCard]
  have hfib : ∀ T : SubsetCard m t,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => permPrefixSubset htm σ = T).card =
        Nat.factorial (m - t) * Nat.factorial t := by
    intro T
    have hfilt :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => permPrefixSubset htm σ = T) =
          Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
            ∀ i : Fin t, σ ⟨i.val, lt_of_lt_of_le i.isLt htm⟩ ∈ T.1 := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i
        rw [← h]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      · intro h
        apply Subtype.ext
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro y hy
          rw [permPrefixSubset, Finset.mem_image] at hy
          rcases hy with ⟨i, _, rfl⟩
          exact h i
        · have hc : (permPrefixSubset htm σ).1.card = t := (permPrefixSubset htm σ).2
          rw [hc, T.2]
    rw [hfilt]
    have hcnt := card_perm_maps_subset htm T.1 Finset.univ
    simpa [T.2, Nat.descFactorial_self] using hcnt
  have hpart :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => P (permPrefixSubset htm σ)).card =
        ∑ T ∈ Finset.univ.filter P,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => permPrefixSubset htm σ = T).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := permPrefixSubset htm)
      (s := Finset.univ.filter fun σ : Equiv.Perm (Fin m) => P (permPrefixSubset htm σ))
      (t := Finset.univ.filter P)]
    · refine Finset.sum_congr rfl fun T hT => ?_
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hT, h⟩⟩
    · intro σ hσ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩
  rw [hpart]
  have hsum :
      ∑ T ∈ Finset.univ.filter P,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin m) => permPrefixSubset htm σ = T).card =
        (Finset.univ.filter P).card * (Nat.factorial (m - t) * Nat.factorial t) := by
    rw [Finset.sum_congr rfl fun T _ => hfib T, Finset.sum_const, smul_eq_mul]
  rw [hsum]
  have hsplit : (Nat.factorial m : ℝ) =
      (Nat.choose m t : ℝ) * ((Nat.factorial (m - t) : ℝ) * (Nat.factorial t : ℝ)) := by
    exact_mod_cast (by
      rw [Nat.mul_comm (Nat.factorial (m - t)), ← Nat.mul_assoc,
        Nat.choose_mul_factorial_mul_factorial htm])
  have hch_pos : (0 : ℝ) < (Nat.choose m t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htm)
  have hfac_pos : (0 : ℝ) < (Nat.factorial (m - t) : ℝ) * (Nat.factorial t : ℝ) := by positivity
  push_cast
  rw [hsplit]
  field_simp [hch_pos.ne', hfac_pos.ne']

/-- Every `hypergeomProb m k t l` lies in `[0, 1]` whenever `k ≤ m` and `t ≤ m`. -/
theorem hypergeomProb_le_one {m k t l : Nat} (hkm : k ≤ m) (htm : t ≤ m) :
    hypergeomProb m k t l ≤ 1 := by
  let S₀ : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.val < k
  have hS₀ : S₀.card = k := by
    have hbij : S₀ = (Finset.univ : Finset (Fin k)).image fun i : Fin k =>
        ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩ := by
      ext x
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
    have hinj : Function.Injective (fun i : Fin k => (⟨i.val, lt_of_lt_of_le i.isLt hkm⟩ : Fin m)) :=
      fun a b h => Fin.ext (congrArg (Fin.val (n := m)) h)
    rw [hbij, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
  rw [← hS₀, ← probEvent_sub_hypergeom_eq htm S₀]
  exact probEvent_le_one _ _

end Concentration

end PNP.KP17MajorityFormulaPrelimsCore
