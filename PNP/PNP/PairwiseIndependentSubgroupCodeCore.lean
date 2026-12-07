/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import PNP.ResXorLinearAlgebraCore

/-!
# Pairwise-Independent Subgroups, Hadamard Codes, & the `P_sep` Separation Witness

This module formalizes the combinatorial layer underlying approximation resistance from pairwise
independence (Håstad '01, *J. ACM* 48(4), `doi:10.1145/502090.502098`; Samorodnitsky–Trevisan,
*STOC 2006*, `doi:10.1145/1132516.1132519`, *SIAM J. Comput.* 2009, `doi:10.1137/070681612`;
Chan, *STOC 2013*, `doi:10.1145/2488608.2488665`, *J. ACM* 63(3):27, `doi:10.1145/2873054`,
`ECCC:TR12-110`).

A `k`-ary predicate `P ⊆ α^k` over a finite alphabet `α` is said to support a pairwise-independent
distribution when some distribution on `P` has uniform marginals on every pair of coordinates.
Distributions are modelled as uniform measures on a finite sample space `Ω` pushed forward by an
encoding `enc : Ω → Fin k → α`; rational distributions arise by repeating sample points.

## Main results

1. **Counting foundations.** `balanced_of_pairwiseIndependent` (pairwise independence implies
   balanced single-coordinate marginals once `k ≥ 2`), `sq_card_le_of_pairwiseIndependent`
   (`|α|^2 ≤ |Ω|`), and `pairwiseIndependent_hits_every_pair`.
2. **The mandatory `k ≥ 3` guard.** `pairwiseIndependent_k2_surjective` and
   `pairwiseIndependent_k2_predicate_trivial`: for `k = 2` every pairwise-independent distribution
   has full support `α²`, so the only supporting predicate is the trivial one; the subgroup form is
   `pairwiseIndependent_subset_k2_eq_univ`. For `k = 3` the Hadamard code has `4 < 8` points.
3. **Binary linear codes: pairwise independence = dual distance `≥ 3`.** For the code
   `y ↦ (⟨c_1, y⟩, …, ⟨c_k, y⟩)` with columns `c_i ∈ 𝔽₂^m`,
   `codeEnc_pairwiseIndependent_iff` proves pairwise independence iff every column is nonzero and
   the columns are pairwise distinct (equivalently, no dual codeword of weight `1` or `2`).
4. **Hadamard subgroups for every `k`.** `hadamard_pairwiseIndependent` and
   `hadamardSupport_card_le_two_mul`: the binary Hadamard (simplex-padded) code of dimension
   `m = ⌈log₂(k + 1)⌉` is pairwise independent with `|H| ≤ 2^m ≤ 2k`, the source of the
   `2k / 2^k` approximation-resistance ratio. Concrete `decide` cross-checks cover `k ∈ {3, …, 8}`
   (`hadamard_table_decide`), the size is exact (`hadamardSupport_card_eq`:
   `|H| = 2^⌈log₂(k + 1)⌉`), and the ternary tetracode gives `|H| = 9` inside `𝔽₃^4`
   (`tetracode_pairwiseIndependent_decide`).
5. **The `P_sep` separation witness.** For `P_sep = {x ∈ 𝔽₂^4 | wt(x) ∈ {1, 2, 4}}`
   (`psep_card_decide`: `|P_sep| = 11`):
   - `psepDist_pairwiseIndependent_decide`: a pairwise-independent distribution supported on
     `P_sep` with exact rational weights `1/12` (weights `1` and `2`) and `1/6` (all-ones);
   - `psep_no_pairwiseIndependent_set`: no nonempty *set* inside `P_sep` carries a uniform
     pairwise-independent distribution, by an exact integer double-counting identity; in
     particular none of the `67` linear subspaces of `𝔽₂^4` (`gaussianBinomialSum_four_decide`) or
     their cosets is both pairwise independent and contained in `P_sep`
     (`psep_no_pairwiseIndependent_subgroup_or_coset`);
   - `psep_min_multiplicity_two`: multiplicity `2` on the all-ones point is forced, so `t* = 2`.

## Prior-Art Credit

This formalization complements without duplicating:
- `https://github.com/cslib-community/cslib-frontier` (`PCP/Approximation/Hastad/*`, which treats
  Håstad's `3-LIN` and `Max-E3SAT` inapproximability, and `UniqueGames/*`);
- `https://github.com/facebookresearch/atlas-lean` (`Payoff.lean`);
- the live `PNP.ResXorLinearAlgebraCore` `𝔽₂` vector layer (`F2Vec`, `f2Dot`, `f2Add`), reused
  verbatim for the linear-code encodings below.

## Scope

Everything here is finite combinatorics and linear algebra over `𝔽₂`. No hardness statement is
made in this module; the hardness interfaces live in `PNP.Chan16UnconditionalApproxResistanceCore`.
-/

set_option autoImplicit false

namespace PNP.PairwiseIndependentSubgroupCodeCore

open PNP.ResXorLinearAlgebraCore
open Finset

/-! ## Section 1: Pairwise-Independent Encodings -/

section Basic

variable {Ω α : Type} [Fintype Ω] [Fintype α] [DecidableEq α] {k : ℕ}

/-- Number of sample points whose encoded coordinate `i` equals `a`. -/
def coordCount (enc : Ω → Fin k → α) (i : Fin k) (a : α) : ℕ :=
  (univ.filter fun ω => enc ω i = a).card

/-- Number of sample points whose encoded coordinates `i, j` equal `a, b`. -/
def pairCount (enc : Ω → Fin k → α) (i j : Fin k) (a b : α) : ℕ :=
  (univ.filter fun ω => enc ω i = a ∧ enc ω j = b).card

/-- The pushed-forward uniform distribution has uniform single-coordinate marginals. -/
def IsBalanced (enc : Ω → Fin k → α) : Prop :=
  ∀ (i : Fin k) (a : α), coordCount enc i a * Fintype.card α = Fintype.card Ω

/-- The pushed-forward uniform distribution has uniform marginals on every pair of distinct
coordinates: each pair of values `(a, b)` occurs on exactly a `1 / |α|^2` fraction of `Ω`. -/
def IsPairwiseIndependent (enc : Ω → Fin k → α) : Prop :=
  ∀ i j : Fin k, i ≠ j → ∀ a b : α,
    pairCount enc i j a b * Fintype.card α ^ 2 = Fintype.card Ω

/-- Every sample point is encoded inside the predicate `P`. -/
def SupportedOn (enc : Ω → Fin k → α) (P : (Fin k → α) → Bool) : Prop :=
  ∀ ω, P (enc ω) = true

/-- Decidability of balance, so that small instances are checked by `decide`. -/
instance instDecidableIsBalanced (enc : Ω → Fin k → α) : Decidable (IsBalanced enc) := by
  unfold IsBalanced; infer_instance

/-- Decidability of pairwise independence, so that small instances are checked by `decide`. -/
instance instDecidableIsPairwiseIndependent (enc : Ω → Fin k → α) :
    Decidable (IsPairwiseIndependent enc) := by
  unfold IsPairwiseIndependent; infer_instance

/-- Decidability of support containment. -/
instance instDecidableSupportedOn (enc : Ω → Fin k → α) (P : (Fin k → α) → Bool) :
    Decidable (SupportedOn enc P) := by
  unfold SupportedOn; infer_instance

/-- A coordinate count splits as the sum of pair counts over the value of a second coordinate. -/
theorem coordCount_eq_sum_pairCount (enc : Ω → Fin k → α) (i j : Fin k) (a : α) :
    coordCount enc i a = ∑ b : α, pairCount enc i j a b := by
  unfold coordCount pairCount
  rw [card_eq_sum_card_fiberwise (f := fun ω => enc ω j) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun b _ => ?_
  rw [filter_filter]

/-- **Pairwise independence implies balance** whenever a second coordinate `j ≠ i` exists. -/
theorem balanced_of_pairwiseIndependent {enc : Ω → Fin k → α} (h : IsPairwiseIndependent enc)
    (hk : 2 ≤ k) : IsBalanced enc := by
  intro i a
  obtain ⟨j, hij⟩ : ∃ j : Fin k, i ≠ j := by
    by_cases h0 : i.1 = 0
    · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => h0 (congrArg Fin.val e)⟩
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  have hsum : coordCount enc i a * Fintype.card α ^ 2 = Fintype.card α * Fintype.card Ω := by
    rw [coordCount_eq_sum_pairCount enc i j a, sum_mul]
    rw [sum_congr rfl fun b _ => h i j hij a b]
    simp
  have : (coordCount enc i a * Fintype.card α) * Fintype.card α =
      Fintype.card Ω * Fintype.card α := by
    rw [mul_assoc, ← pow_two, hsum, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hpos this

/-- Under pairwise independence on a nonempty sample space, every pair of values occurs. -/
theorem pairwiseIndependent_hits_every_pair {enc : Ω → Fin k → α}
    (h : IsPairwiseIndependent enc) [Nonempty Ω] {i j : Fin k} (hij : i ≠ j) (a b : α) :
    ∃ ω, enc ω i = a ∧ enc ω j = b := by
  have hΩ : 0 < Fintype.card Ω := Fintype.card_pos
  have hc : 0 < pairCount enc i j a b := by
    rcases Nat.eq_zero_or_pos (pairCount enc i j a b) with h0 | h0
    · have := h i j hij a b; rw [h0, zero_mul] at this; omega
    · exact h0
  obtain ⟨ω, hω⟩ := card_pos.mp hc
  exact ⟨ω, (mem_filter.mp hω).2⟩

/-- **Size lower bound:** a nonempty pairwise-independent sample space has `|Ω| ≥ |α|^2`. -/
theorem sq_card_le_of_pairwiseIndependent {enc : Ω → Fin k → α}
    (h : IsPairwiseIndependent enc) [Nonempty Ω] {i j : Fin k} (hij : i ≠ j) [Nonempty α] :
    Fintype.card α ^ 2 ≤ Fintype.card Ω := by
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  obtain ⟨ω, hω⟩ := pairwiseIndependent_hits_every_pair h hij a a
  have hc : 1 ≤ pairCount enc i j a a :=
    card_pos.mpr ⟨ω, mem_filter.mpr ⟨mem_univ _, hω⟩⟩
  calc Fintype.card α ^ 2 = 1 * Fintype.card α ^ 2 := (one_mul _).symm
    _ ≤ pairCount enc i j a a * Fintype.card α ^ 2 := Nat.mul_le_mul_right _ hc
    _ = Fintype.card Ω := h i j hij a a

/-- Relabelling the sample space along an equivalence preserves pairwise independence. -/
theorem pairwiseIndependent_comp_equiv {Ω' : Type} [Fintype Ω'] {enc : Ω → Fin k → α}
    (e : Ω' ≃ Ω) (h : IsPairwiseIndependent enc) : IsPairwiseIndependent (enc ∘ e) := by
  intro i j hij a b
  have hcard : pairCount (enc ∘ e) i j a b = pairCount enc i j a b := by
    unfold pairCount
    refine card_bij (fun ω _ => e ω) (fun ω hω => ?_) (fun _ _ _ _ hh => e.injective hh)
      (fun ω hω => ⟨e.symm ω, ?_, by simp⟩)
    · simpa using hω
    · simpa using hω
  rw [hcard, h i j hij a b, Fintype.card_congr e]

end Basic

/-! ## Section 2: The Mandatory `k ≥ 3` Guard -/

section KTwo

variable {Ω α : Type} [Fintype Ω] [Fintype α] [DecidableEq α]

/-- **`k = 2` collapse:** a pairwise-independent distribution on `α²` over a nonempty sample space
hits every point of `α²`. -/
theorem pairwiseIndependent_k2_surjective {enc : Ω → Fin 2 → α}
    (h : IsPairwiseIndependent enc) [Nonempty Ω] : Function.Surjective enc := by
  intro x
  obtain ⟨ω, h0, h1⟩ := pairwiseIndependent_hits_every_pair h (i := 0) (j := 1) (by decide)
    (x 0) (x 1)
  refine ⟨ω, funext fun t => ?_⟩
  fin_cases t
  · exact h0
  · exact h1

/-- **`k = 2` predicates are trivial:** the only binary predicate supporting a pairwise-independent
distribution is the all-accepting predicate, so binary predicates carry no approximation
resistance from pairwise independence. -/
theorem pairwiseIndependent_k2_predicate_trivial {enc : Ω → Fin 2 → α}
    (h : IsPairwiseIndependent enc) [Nonempty Ω] {P : (Fin 2 → α) → Bool}
    (hP : SupportedOn enc P) : ∀ x, P x = true := by
  intro x
  obtain ⟨ω, rfl⟩ := pairwiseIndependent_k2_surjective h x
  exact hP ω

/-- **Subgroup form of the `k = 2` guard:** if a nonempty subset `H ⊆ α²` (for instance a subgroup
of `G²`) carries a uniform pairwise-independent distribution, then `H = α²`. -/
theorem pairwiseIndependent_subset_k2_eq_univ (H : Finset (Fin 2 → α)) (hne : H.Nonempty)
    (h : IsPairwiseIndependent (fun x : H => (x : Fin 2 → α))) : H = univ := by
  have : Nonempty H := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨⟨y, hy⟩, rfl⟩ := pairwiseIndependent_k2_surjective h x
  exact hy

end KTwo

/-! ## Section 3: Binary Linear Codes and Dual Distance -/

section LinearCodes

variable {m k : ℕ}

/-- The binary linear code with columns `c_i ∈ 𝔽₂^m`: the message `y` is encoded as
`(⟨c_1, y⟩, …, ⟨c_k, y⟩)`. Its image is the subgroup `H ⊆ 𝔽₂^k`. -/
def codeEnc (c : Fin k → F2Vec m) (y : F2Vec m) : Fin k → Bool :=
  fun i => f2Dot (c i) y

/-- A nonzero `𝔽₂` vector has a coordinate equal to `true`. -/
theorem exists_true_of_ne_zero {v : F2Vec m} (hv : v ≠ f2Zero m) : ∃ l, v l = true := by
  by_contra hcon
  push Not at hcon
  exact hv (funext fun l => by simpa [f2Zero] using hcon l)

/-- Two distinct `𝔽₂` vectors differ in some coordinate. -/
theorem exists_ne_of_ne {u v : F2Vec m} (huv : u ≠ v) : ∃ l, u l ≠ v l := by
  by_contra hcon
  push Not at hcon
  exact huv (funext hcon)

/-- For nonzero distinct columns `u ≠ v`, some message `y` has `⟨u, y⟩ = 1` and `⟨v, y⟩ = 0`. -/
theorem exists_dot_true_false {u v : F2Vec m} (hu : u ≠ f2Zero m) (huv : u ≠ v) :
    ∃ y, f2Dot u y = true ∧ f2Dot v y = false := by
  obtain ⟨l, hl⟩ := exists_true_of_ne_zero hu
  cases hvl : v l with
  | false => exact ⟨f2Unit m l, by rw [f2Dot_unit_right]; exact hl,
      by rw [f2Dot_unit_right]; exact hvl⟩
  | true =>
    obtain ⟨l', hl'⟩ := exists_ne_of_ne huv
    cases hul' : u l' with
    | true =>
      have hvl' : v l' = false := by
        cases h : v l' with
        | false => rfl
        | true => exact absurd (hul'.trans h.symm) hl'
      exact ⟨f2Unit m l', by rw [f2Dot_unit_right]; exact hul',
        by rw [f2Dot_unit_right]; exact hvl'⟩
    | false =>
      have hvl' : v l' = true := by
        cases h : v l' with
        | true => rfl
        | false => exact absurd (hul'.trans h.symm) hl'
      refine ⟨f2Add (f2Unit m l) (f2Unit m l'), ?_, ?_⟩
      · rw [f2Dot_add_right, f2Dot_unit_right, f2Dot_unit_right, hl, hul']; rfl
      · rw [f2Dot_add_right, f2Dot_unit_right, f2Dot_unit_right, hvl, hvl']; rfl

/-- For nonzero distinct columns `u, v`, every target pair `(a, b)` is attained by some message. -/
theorem exists_dot_pair {u v : F2Vec m} (hu : u ≠ f2Zero m) (hv : v ≠ f2Zero m) (huv : u ≠ v)
    (a b : Bool) : ∃ y, f2Dot u y = a ∧ f2Dot v y = b := by
  obtain ⟨y₁, h₁u, h₁v⟩ := exists_dot_true_false hu huv
  obtain ⟨y₂, h₂v, h₂u⟩ := exists_dot_true_false hv (Ne.symm huv)
  cases a <;> cases b
  · exact ⟨f2Zero m, f2Dot_zero_right u, f2Dot_zero_right v⟩
  · exact ⟨y₂, h₂u, h₂v⟩
  · exact ⟨y₁, h₁u, h₁v⟩
  · refine ⟨f2Add y₁ y₂, ?_, ?_⟩
    · rw [f2Dot_add_right, h₁u, h₂u]; rfl
    · rw [f2Dot_add_right, h₁v, h₂v]; rfl

/-- Translating every message by `y₀` maps the `(false, false)` fiber of a coordinate pair onto
the fiber of `(⟨c_i, y₀⟩, ⟨c_j, y₀⟩)`, so the two fibers have equal size. -/
theorem pairCount_codeEnc_translate (c : Fin k → F2Vec m) (i j : Fin k) (y₀ : F2Vec m) :
    pairCount (codeEnc c) i j (f2Dot (c i) y₀) (f2Dot (c j) y₀) =
      pairCount (codeEnc c) i j false false := by
  unfold pairCount codeEnc
  refine card_bij (fun y _ => f2Add y y₀) (fun y hy => ?_) (fun y₁ _ y₂ _ hh => ?_)
    (fun y hy => ⟨f2Add y y₀, ?_, ?_⟩)
  · obtain ⟨h1, h2⟩ := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [f2Dot_add_right, h1]; cases f2Dot (c i) y₀ <;> rfl
    · rw [f2Dot_add_right, h2]; cases f2Dot (c j) y₀ <;> rfl
  · have := congrArg (fun z => f2Add z y₀) hh
    simpa [f2Add_assoc, f2Add_self, f2Add_zero_right] using this
  · obtain ⟨h1, h2⟩ := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [f2Dot_add_right, h1]; cases f2Dot (c i) y₀ <;> rfl
    · rw [f2Dot_add_right, h2]; cases f2Dot (c j) y₀ <;> rfl
  · simp [f2Add_assoc, f2Add_self, f2Add_zero_right]

/-- **Sufficiency of dual distance `≥ 3`:** nonzero, pairwise-distinct columns give a
pairwise-independent binary linear code. -/
theorem codeEnc_pairwiseIndependent {c : Fin k → F2Vec m} (hnz : ∀ i, c i ≠ f2Zero m)
    (hinj : Function.Injective c) : IsPairwiseIndependent (codeEnc c) := by
  intro i j hij a b
  have hall : ∀ a' b' : Bool,
      pairCount (codeEnc c) i j a' b' = pairCount (codeEnc c) i j false false := by
    intro a' b'
    obtain ⟨y₀, h1, h2⟩ := exists_dot_pair (hnz i) (hnz j) (fun e => hij (hinj e)) a' b'
    rw [← h1, ← h2, pairCount_codeEnc_translate]
  have htotal : Fintype.card (F2Vec m) =
      ∑ p : Bool × Bool, pairCount (codeEnc c) i j p.1 p.2 := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := fun y => (codeEnc c y i, codeEnc c y j))
      (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun p _ => ?_
    unfold pairCount
    congr 1
    ext y
    simp [Prod.ext_iff]
  rw [hall a b]
  rw [htotal, sum_congr rfl fun p _ => hall p.1 p.2]
  simp [Fintype.card_bool]
  ring

/-- **Necessity of dual distance `≥ 3`:** a pairwise-independent binary linear code with `k ≥ 2`
has nonzero columns (no dual word of weight `1`) and distinct columns (no dual word of weight
`2`). -/
theorem codeEnc_columns_of_pairwiseIndependent {c : Fin k → F2Vec m} (hk : 2 ≤ k)
    (h : IsPairwiseIndependent (codeEnc c)) :
    (∀ i, c i ≠ f2Zero m) ∧ Function.Injective c := by
  have hΩ : 0 < Fintype.card (F2Vec m) := Fintype.card_pos
  refine ⟨fun i hci => ?_, fun i j hcij => ?_⟩
  · have hb := balanced_of_pairwiseIndependent h hk i true
    have h0 : coordCount (codeEnc c) i true = 0 := by
      unfold coordCount codeEnc
      rw [card_eq_zero, filter_eq_empty_iff]
      intro y _
      rw [hci, f2Dot_zero_left]; simp
    rw [h0, zero_mul] at hb
    omega
  · by_contra hij
    have hp := h i j hij true false
    have h0 : pairCount (codeEnc c) i j true false = 0 := by
      unfold pairCount codeEnc
      rw [card_eq_zero, filter_eq_empty_iff]
      intro y _ ⟨h1, h2⟩
      rw [← hcij, h1] at h2
      exact Bool.noConfusion h2
    rw [h0, zero_mul] at hp
    omega

/-- **Character-orthogonality / dual-distance equivalence** for binary linear codes (`k ≥ 2`):
the code is pairwise independent iff every column is nonzero and the columns are distinct, i.e.
iff the dual code has minimum distance `≥ 3`. -/
theorem codeEnc_pairwiseIndependent_iff {c : Fin k → F2Vec m} (hk : 2 ≤ k) :
    IsPairwiseIndependent (codeEnc c) ↔ (∀ i, c i ≠ f2Zero m) ∧ Function.Injective c :=
  ⟨codeEnc_columns_of_pairwiseIndependent hk, fun h => codeEnc_pairwiseIndependent h.1 h.2⟩

end LinearCodes

/-! ## Section 4: Hadamard Subgroups `|H| ≤ 2k` for Every `k` -/

section Hadamard

/-- Hadamard code dimension `m = ⌈log₂(k + 1)⌉`. -/
def hadDim (k : ℕ) : ℕ := Nat.clog 2 (k + 1)

/-- Hadamard column `i`: the binary expansion of `i + 1` in `hadDim k` bits. -/
def hadCol (k : ℕ) (i : Fin k) : F2Vec (hadDim k) :=
  fun l => (i.1 + 1).testBit l.1

/-- The column count fits: `k < 2 ^ hadDim k`. -/
theorem lt_two_pow_hadDim (k : ℕ) : k < 2 ^ hadDim k := by
  have := Nat.le_pow_clog (b := 2) (by norm_num) (k + 1)
  unfold hadDim; omega

/-- The Hadamard dimension is economical: `2 ^ hadDim k ≤ 2k` for `k ≥ 1`. -/
theorem two_pow_hadDim_le (k : ℕ) (hk : 1 ≤ k) : 2 ^ hadDim k ≤ 2 * k := by
  have hlt := Nat.pow_pred_clog_lt_self (b := 2) (x := k + 1) (by norm_num) (by omega)
  have hpos : 0 < Nat.clog 2 (k + 1) := Nat.clog_pos (by norm_num) (by omega)
  unfold hadDim
  obtain ⟨d, hd⟩ : ∃ d, Nat.clog 2 (k + 1) = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hd] at hlt ⊢
  simp only [Nat.pred_succ] at hlt
  rw [pow_succ]; omega

/-- Hadamard columns are nonzero. -/
theorem hadCol_ne_zero (k : ℕ) (i : Fin k) : hadCol k i ≠ f2Zero (hadDim k) := by
  intro h
  obtain ⟨l, hl⟩ := Nat.exists_testBit_of_ne_zero (Nat.succ_ne_zero i.1)
  have hlt : l < hadDim k := by
    by_contra hge
    push Not at hge
    have hsmall : i.1 + 1 < 2 ^ l :=
      lt_of_lt_of_le (by have := lt_two_pow_hadDim k; omega)
        (Nat.pow_le_pow_right (by norm_num) hge)
    rw [Nat.testBit_eq_false_of_lt hsmall] at hl
    exact Bool.noConfusion hl
  have := congrFun h ⟨l, hlt⟩
  simp [hadCol, f2Zero, hl] at this

/-- Hadamard columns are pairwise distinct. -/
theorem hadCol_injective (k : ℕ) : Function.Injective (hadCol k) := by
  intro i j h
  have hbits : ∀ l, (i.1 + 1).testBit l = (j.1 + 1).testBit l := by
    intro l
    by_cases hl : l < hadDim k
    · exact congrFun h ⟨l, hl⟩
    · push Not at hl
      have hp := Nat.pow_le_pow_right (n := 2) (by norm_num) hl
      have hk := lt_two_pow_hadDim k
      rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
  have := Nat.eq_of_testBit_eq hbits
  exact Fin.ext (by omega)

/-- The Hadamard encoding `y ↦ (⟨bin(1), y⟩, …, ⟨bin(k), y⟩)`. -/
def hadEnc (k : ℕ) : F2Vec (hadDim k) → Fin k → Bool := codeEnc (hadCol k)

/-- **Hadamard subgroups are pairwise independent for every `k`.** -/
theorem hadamard_pairwiseIndependent (k : ℕ) : IsPairwiseIndependent (hadEnc k) :=
  codeEnc_pairwiseIndependent (hadCol_ne_zero k) (hadCol_injective k)

/-- The Hadamard subgroup `H_k ⊆ 𝔽₂^k` as a finite set of codewords. -/
def hadamardSupport (k : ℕ) : Finset (Fin k → Bool) := univ.image (hadEnc k)

/-- The Hadamard predicate `P_k = H_k`, accepting exactly the Hadamard codewords. -/
def hadamardPred (k : ℕ) (x : Fin k → Bool) : Bool := decide (x ∈ hadamardSupport k)

/-- The Hadamard encoding is supported on the Hadamard predicate. -/
theorem hadEnc_supportedOn (k : ℕ) : SupportedOn (hadEnc k) (hadamardPred k) := by
  intro y
  simp [hadamardPred, hadamardSupport]

/-- **Hadamard density bound:** `|H_k| ≤ 2 ^ hadDim k ≤ 2k` for `k ≥ 1`. -/
theorem hadamardSupport_card_le_two_mul (k : ℕ) (hk : 1 ≤ k) :
    (hadamardSupport k).card ≤ 2 * k := by
  calc (hadamardSupport k).card ≤ (univ : Finset (F2Vec (hadDim k))).card := card_image_le
    _ = 2 ^ hadDim k := by simp [Fintype.card_bool]
    _ ≤ 2 * k := two_pow_hadDim_le k hk

/-- For `l < hadDim k`, the power `2^l` is at most `k`. -/
theorem two_pow_le_of_lt_hadDim {k l : ℕ} (hl : l < hadDim k) : 2 ^ l ≤ k := by
  have hpos : 0 < hadDim k := lt_of_le_of_lt (Nat.zero_le _) hl
  have hk : 1 < k + 1 := by
    by_contra h
    push Not at h
    unfold hadDim at hpos
    rw [Nat.clog_of_right_le_one h] at hpos
    exact lt_irrefl _ hpos
  have hlt := Nat.pow_pred_clog_lt_self (b := 2) (x := k + 1) (by norm_num) hk
  have hle : 2 ^ l ≤ 2 ^ (hadDim k).pred :=
    Nat.pow_le_pow_right (by norm_num) (by rw [Nat.pred_eq_sub_one]; omega)
  unfold hadDim at hle
  omega

/-- The column index `2^l - 1` of the unit vector `e_l` among the Hadamard columns. -/
def hadIdx {k l : ℕ} (hl : l < hadDim k) : Fin k :=
  ⟨2 ^ l - 1, by have := two_pow_le_of_lt_hadDim hl; have := Nat.one_le_two_pow (n := l); omega⟩

/-- The Hadamard column at index `2^l - 1` is the unit vector `e_l`. -/
theorem hadCol_hadIdx {k l : ℕ} (hl : l < hadDim k) :
    hadCol k (hadIdx hl) = f2Unit (hadDim k) ⟨l, hl⟩ := by
  funext j
  have h1 : 2 ^ l - 1 + 1 = 2 ^ l := Nat.sub_add_cancel Nat.one_le_two_pow
  simp only [hadCol, hadIdx, f2Unit, h1, Nat.testBit_two_pow]
  simp [Fin.ext_iff, eq_comm]

/-- The Hadamard encoding is injective: the unit vectors occur among its columns. -/
theorem hadEnc_injective (k : ℕ) : Function.Injective (hadEnc k) := by
  intro y y' h
  funext l
  have hi := congrFun h (hadIdx l.2)
  simp only [hadEnc, codeEnc, hadCol_hadIdx, f2Dot_unit_left] at hi
  exact hi

/-- **Exact Hadamard size:** `|H_k| = 2^⌈log₂(k + 1)⌉`. -/
theorem hadamardSupport_card_eq (k : ℕ) : (hadamardSupport k).card = 2 ^ hadDim k := by
  rw [hadamardSupport, card_image_of_injective _ (hadEnc_injective k)]
  simp [Fintype.card_bool]

/-- **Existence for every `k`:** each arity `k ≥ 1` has a predicate of density at most
`2k / 2^k` supporting a pairwise-independent distribution given by a subgroup of `𝔽₂^k`. -/
theorem exists_pairwiseIndependent_subgroup_pred (k : ℕ) (hk : 1 ≤ k) :
    ∃ (H : Finset (Fin k → Bool)) (enc : F2Vec (hadDim k) → Fin k → Bool),
      IsPairwiseIndependent enc ∧ SupportedOn enc (fun x => decide (x ∈ H)) ∧
      H.card ≤ 2 * k ∧ (∀ x y : F2Vec (hadDim k), enc (f2Add x y) =
        fun i => xor (enc x i) (enc y i)) :=
  ⟨hadamardSupport k, hadEnc k, hadamard_pairwiseIndependent k, hadEnc_supportedOn k,
    hadamardSupport_card_le_two_mul k hk,
    fun x y => funext fun i => f2Dot_add_right (hadCol k i) x y⟩

/-- Bit-level Hadamard encoding on `Fin (2 ^ m)` used for kernel `decide` cross-checks. -/
def hadEncBits (m k : ℕ) (y : Fin (2 ^ m)) : Fin k → Bool :=
  fun i => ((List.range m).countP fun l => y.1.testBit l && (i.1 + 1).testBit l) % 2 == 1

/-- **Choice-free cross-check table for `k ∈ {3, …, 8}`:** the bit-level Hadamard encodings with
`|H| = 4, 8, 8, 8, 8, 16 ≤ 2k` are pairwise independent, verified by kernel `decide`. -/
theorem hadamard_table_decide :
    IsPairwiseIndependent (hadEncBits 2 3) ∧ IsPairwiseIndependent (hadEncBits 3 4) ∧
    IsPairwiseIndependent (hadEncBits 3 5) ∧ IsPairwiseIndependent (hadEncBits 3 6) ∧
    IsPairwiseIndependent (hadEncBits 3 7) ∧ IsPairwiseIndependent (hadEncBits 4 8) ∧
    hadDim 3 = 2 ∧ hadDim 4 = 3 ∧ hadDim 5 = 3 ∧ hadDim 6 = 3 ∧ hadDim 7 = 3 ∧
    hadDim 8 = 4 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hadDim, Nat.clog] <;> decide

/-- The `k = 3` Hadamard code is a proper predicate: `4` of the `8` points of `𝔽₂^3`, showing the
`k ≥ 3` regime is genuinely nontrivial (contrast `pairwiseIndependent_k2_predicate_trivial`). -/
theorem hadamard_k3_proper_decide :
    (List.finRange 4).map (fun y => List.ofFn (hadEncBits 2 3 y)) =
      [[false, false, false], [true, false, true], [false, true, true], [true, true, false]] ∧
      (List.finRange 4).length < 2 ^ 3 := by
  decide

end Hadamard

/-! ## Section 5: The Ternary Tetracode `|H| = 9 ⊆ 𝔽₃^4` -/

section Tetracode

/-- First tetracode generator `(0, 1, 1, 1)`. -/
def tetraGen1 : Fin 4 → Fin 3 := ![0, 1, 1, 1]

/-- Second tetracode generator `(1, 0, 1, 2)`. -/
def tetraGen2 : Fin 4 → Fin 3 := ![1, 0, 1, 2]

/-- The tetracode encoding `(u, v) ↦ u · g₁ + v · g₂` over `𝔽₃`. -/
def tetraEnc (uv : Fin 3 × Fin 3) : Fin 4 → Fin 3 :=
  fun i => uv.1 * tetraGen1 i + uv.2 * tetraGen2 i

/-- **Ternary pairwise-independent subgroup:** the `9`-element tetracode in `𝔽₃^4` is pairwise
independent (every pair of coordinates takes each of the `9` value pairs exactly once). -/
theorem tetracode_pairwiseIndependent_decide : IsPairwiseIndependent tetraEnc := by
  decide +kernel

/-- The tetracode is closed under addition, i.e. it is a subgroup of `𝔽₃^4`. -/
theorem tetraEnc_add_decide : ∀ p q : Fin 3 × Fin 3, ∀ i : Fin 4,
    tetraEnc (p.1 + q.1, p.2 + q.2) i = tetraEnc p i + tetraEnc q i := by
  decide

end Tetracode

/-! ## Section 6: The `P_sep` Separation Witness -/

section Psep

/-- Hamming weight of a vector in `𝔽₂^4`. -/
def wt4 (x : Fin 4 → Bool) : ℕ := (List.finRange 4).countP fun i => x i

/-- `P_sep = {x ∈ 𝔽₂^4 | wt(x) ∈ {1, 2, 4}}`. -/
def psep (x : Fin 4 → Bool) : Bool := wt4 x == 1 || wt4 x == 2 || wt4 x == 4

/-- Decoding of `v : Fin 16` into `𝔽₂^4` by binary expansion. -/
def vec16 (v : Fin 16) : Fin 4 → Bool := fun i => v.1.testBit i.1

/-- `|P_sep| = 11` (`4` vectors of weight `1`, `6` of weight `2`, and the all-ones vector). -/
theorem psep_card_decide : ((List.finRange 16).countP fun v => psep (vec16 v)) = 11 := by
  decide

/-- Sample points of the `P_sep` distribution: the `4` weight-`1` vectors, the `6` weight-`2`
vectors, and the all-ones vector listed twice (`12` points in total). -/
def psepSample : Fin 12 → Fin 16 := ![1, 2, 4, 8, 3, 5, 6, 9, 10, 12, 15, 15]

/-- The `P_sep` encoding `Fin 12 → 𝔽₂^4`. -/
def psepDist (ω : Fin 12) : Fin 4 → Bool := vec16 (psepSample ω)

/-- **(i) `P_sep` supports a pairwise-independent distribution** with exact rational weights
`1/12` on each weight-`1` and weight-`2` vector and `1/6` on the all-ones vector. -/
theorem psepDist_pairwiseIndependent_decide :
    IsPairwiseIndependent psepDist ∧ SupportedOn psepDist psep := by
  decide +kernel

/-- The `P_sep` distribution has exactly the claimed rational weights. -/
theorem psepDist_weights_decide :
    (∀ v : Fin 16, psep (vec16 v) = true → v ≠ 15 →
      (univ.filter fun ω => psepSample ω = v).card = 1) ∧
    (univ.filter fun ω => psepSample ω = 15).card = 2 := by
  decide +kernel

/-- Integer indicator of a Boolean. -/
def bInt (b : Bool) : ℤ := if b then 1 else 0

/-- First-moment test function `Φ₁(x) = Σ_i (2 x_i - 1)`. -/
def phi1 (x : Fin 4 → Bool) : ℤ :=
  (2 * bInt (x 0) - 1) + (2 * bInt (x 1) - 1) + (2 * bInt (x 2) - 1) + (2 * bInt (x 3) - 1)

/-- Second-moment test function `Φ₂(x) = Σ_{i < j} (4 x_i x_j - 1)`. -/
def phi2 (x : Fin 4 → Bool) : ℤ :=
  (4 * bInt (x 0 && x 1) - 1) + (4 * bInt (x 0 && x 2) - 1) + (4 * bInt (x 0 && x 3) - 1) +
    (4 * bInt (x 1 && x 2) - 1) + (4 * bInt (x 1 && x 3) - 1) + (4 * bInt (x 2 && x 3) - 1)

/-- Indicator of the all-ones vector. -/
def allOnes4 (x : Fin 4 → Bool) : ℤ := bInt (x 0 && x 1 && x 2 && x 3)

/-- Every `x : 𝔽₂^4` is `vec16` of its binary code. -/
theorem vec16_surjective (x : Fin 4 → Bool) :
    ∃ v : Fin 16, vec16 v = x := by
  refine ⟨⟨(bInt (x 0)).toNat + 2 * (bInt (x 1)).toNat + 4 * (bInt (x 2)).toNat +
    8 * (bInt (x 3)).toNat, ?_⟩, ?_⟩
  · cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> decide
  · funext i
    fin_cases i <;> cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
      simp [vec16, bInt, h0, h1, h2, h3] <;> decide

/-- **Pointwise identity on `P_sep`:** `2 = 12 · [x = 1111] + 2 Φ₁(x) - Φ₂(x)`. -/
theorem psep_pointwise_identity (x : Fin 4 → Bool) (hx : psep x = true) :
    (2 : ℤ) = 12 * allOnes4 x + 2 * phi1 x - phi2 x := by
  obtain ⟨v, rfl⟩ := vec16_surjective x
  revert hx
  revert v
  decide

section Moments

variable {Ω : Type} [Fintype Ω]

/-- Summing a first-moment term: `Σ_ω (2 [x_i] - 1) = 2 · #{x_i = 1} - |Ω|`. -/
theorem sum_first_moment (enc : Ω → Fin 4 → Bool) (i : Fin 4) :
    ∑ ω, (2 * bInt (enc ω i) - 1) =
      2 * (coordCount enc i true : ℤ) - Fintype.card Ω := by
  rw [sum_sub_distrib, ← mul_sum]
  simp only [bInt, coordCount, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one]

/-- Summing a second-moment term: `Σ_ω (4 [x_i x_j] - 1) = 4 · #{x_i = x_j = 1} - |Ω|`. -/
theorem sum_second_moment (enc : Ω → Fin 4 → Bool) (i j : Fin 4) :
    ∑ ω, (4 * bInt (enc ω i && enc ω j) - 1) =
      4 * (pairCount enc i j true true : ℤ) - Fintype.card Ω := by
  rw [sum_sub_distrib, ← mul_sum]
  simp only [bInt, pairCount, sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Bool.and_eq_true]

/-- Under pairwise independence on `𝔽₂^4`, the first-moment functional sums to zero. -/
theorem sum_phi1_eq_zero {enc : Ω → Fin 4 → Bool} (h : IsPairwiseIndependent enc) :
    ∑ ω, phi1 (enc ω) = 0 := by
  have hb := balanced_of_pairwiseIndependent h (by norm_num)
  have hz : ∀ i, 2 * (coordCount enc i true : ℤ) - Fintype.card Ω = 0 := by
    intro i
    have := hb i true
    simp only [Fintype.card_bool] at this
    have : (coordCount enc i true : ℤ) * 2 = Fintype.card Ω := by exact_mod_cast this
    linarith
  simp only [phi1, sum_add_distrib, sum_first_moment, hz]
  norm_num

/-- Under pairwise independence on `𝔽₂^4`, the second-moment functional sums to zero. -/
theorem sum_phi2_eq_zero {enc : Ω → Fin 4 → Bool} (h : IsPairwiseIndependent enc) :
    ∑ ω, phi2 (enc ω) = 0 := by
  have hz : ∀ i j : Fin 4, i ≠ j →
      4 * (pairCount enc i j true true : ℤ) - Fintype.card Ω = 0 := by
    intro i j hij
    have := h i j hij true true
    simp only [Fintype.card_bool] at this
    have : (pairCount enc i j true true : ℤ) * 4 = Fintype.card Ω := by
      exact_mod_cast (by simpa using this)
    linarith
  simp only [phi2, sum_add_distrib, sum_second_moment]
  rw [hz 0 1 (by decide), hz 0 2 (by decide), hz 0 3 (by decide), hz 1 2 (by decide),
    hz 1 3 (by decide), hz 2 3 (by decide)]
  norm_num

end Moments

/-- **Exact counting identity on `P_sep`:** for every pairwise-independent encoding supported on
`P_sep` (with arbitrary multiplicities), `|Ω| = 6 · #{ω | enc ω = 1111}`; obtained by summing
`psep_pointwise_identity` against the vanishing first and second moments. -/
theorem psep_card_eq_six_mul_allOnes {Ω : Type} [Fintype Ω] {enc : Ω → Fin 4 → Bool}
    (hsupp : SupportedOn enc psep) (h : IsPairwiseIndependent enc) :
    (Fintype.card Ω : ℤ) = 6 * ∑ ω, allOnes4 (enc ω) := by
  have hpt : ∑ ω, (2 : ℤ) = ∑ ω, (12 * allOnes4 (enc ω) + 2 * phi1 (enc ω) - phi2 (enc ω)) :=
    sum_congr rfl fun ω _ => psep_pointwise_identity _ (hsupp ω)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_phi1_eq_zero h,
    sum_phi2_eq_zero h] at hpt
  simp only [sum_const, card_univ, nsmul_eq_mul] at hpt
  linarith

/-- Pairwise independence over `𝔽₂^4` forces `4 ∣ |Ω|`. -/
theorem four_dvd_card_of_pairwiseIndependent {Ω : Type} [Fintype Ω] {enc : Ω → Fin 4 → Bool}
    (h : IsPairwiseIndependent enc) : 4 ∣ Fintype.card Ω := by
  have h4 := h 0 1 (by decide) true true
  simp only [Fintype.card_bool] at h4
  exact ⟨pairCount enc 0 1 true true, by rw [← h4]; ring⟩

/-- **(ii) No pairwise-independent set inside `P_sep`.** If an injective encoding (a uniform
distribution on a *set*) is supported on `P_sep` and pairwise independent, the sample space is
empty: `psep_card_eq_six_mul_allOnes` gives `|Ω| = 6 c` with `c ≤ 1` all-ones points, while
`four_dvd_card_of_pairwiseIndependent` forces `4 ∣ |Ω|`. -/
theorem psep_no_pairwiseIndependent_set {Ω : Type} [Fintype Ω] {enc : Ω → Fin 4 → Bool}
    (hinj : Function.Injective enc) (hsupp : SupportedOn enc psep)
    (h : IsPairwiseIndependent enc) : Fintype.card Ω = 0 := by
  have hsum := psep_card_eq_six_mul_allOnes hsupp h
  have hc : ∑ ω, allOnes4 (enc ω) ≤ 1 := by
    have hrw : ∑ ω, allOnes4 (enc ω) =
        ((univ.filter fun ω => (enc ω 0 && enc ω 1 && enc ω 2 && enc ω 3) = true).card : ℤ) := by
      simp only [allOnes4, bInt, sum_boole]
    rw [hrw]
    have hle : (univ.filter fun ω =>
        (enc ω 0 && enc ω 1 && enc ω 2 && enc ω 3) = true).card ≤ 1 := by
      refine card_le_one.mpr fun a ha b hb => hinj ?_
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      simp only [Bool.and_eq_true] at ha' hb'
      funext i
      fin_cases i <;> simp_all
    exact_mod_cast hle
  have hc0 : 0 ≤ ∑ ω, allOnes4 (enc ω) :=
    sum_nonneg fun ω _ => by unfold allOnes4 bInt; split <;> norm_num
  obtain ⟨t, ht⟩ := four_dvd_card_of_pairwiseIndependent h
  have ht' : (Fintype.card Ω : ℤ) = 4 * t := by exact_mod_cast ht
  omega

/-- **Dyadic obstruction on `P_sep`:** no pairwise-independent encoding supported on `P_sep` has a
sample space of size `2^m`. Since every affine code `y ↦ H y ⊕ b` over `𝔽₂^m` (with any
multiplicities) has `|Ω| = 2^m`, no linear subspace or coset, however presented, works. -/
theorem psep_no_pairwiseIndependent_pow_two {Ω : Type} [Fintype Ω] {enc : Ω → Fin 4 → Bool}
    {m : ℕ} (hcard : Fintype.card Ω = 2 ^ m) (hsupp : SupportedOn enc psep)
    (h : IsPairwiseIndependent enc) : False := by
  have hsum := psep_card_eq_six_mul_allOnes hsupp h
  rw [hcard] at hsum
  have h3 : ((3 : ℕ) : ℤ) ∣ ((2 ^ m : ℕ) : ℤ) :=
    ⟨2 * ∑ ω, allOnes4 (enc ω), by push_cast at hsum ⊢; linarith⟩
  have h3' : 3 ∣ 2 ^ m := Int.natCast_dvd_natCast.mp h3
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3'
  omega

/-- **Corollary: no subgroup or coset inside `P_sep` is pairwise independent.** For every nonempty
subset `S ⊆ P_sep` (in particular every linear subspace or coset of `𝔽₂^4`), the uniform
distribution on `S` is not pairwise independent. -/
theorem psep_no_pairwiseIndependent_subgroup_or_coset (S : Finset (Fin 4 → Bool))
    (hS : ∀ x ∈ S, psep x = true) (hne : S.Nonempty) :
    ¬ IsPairwiseIndependent (fun x : S => (x : Fin 4 → Bool)) := by
  intro h
  have := psep_no_pairwiseIndependent_set Subtype.val_injective (fun x => hS x.1 x.2) h
  rw [Fintype.card_coe] at this
  exact (card_pos.mpr hne).ne' this

/-- **Sharp multiplicity `t* = 2`:** every pairwise-independent sample space supported on `P_sep`
must repeat some point, while `psepDist` achieves this with maximum multiplicity exactly `2`. -/
theorem psep_min_multiplicity_two :
    (∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] (enc : Ω → Fin 4 → Bool),
      SupportedOn enc psep → IsPairwiseIndependent enc → ¬ Function.Injective enc) ∧
    IsPairwiseIndependent psepDist ∧ SupportedOn psepDist psep ∧
    (∀ v : Fin 16, (univ.filter fun ω => psepSample ω = v).card ≤ 2) := by
  refine ⟨fun enc hs h hinj => ?_, psepDist_pairwiseIndependent_decide.1,
    psepDist_pairwiseIndependent_decide.2, by decide +kernel⟩
  have := psep_no_pairwiseIndependent_set hinj hs h
  exact (Fintype.card_pos (α := _)).ne' this

/-- Gaussian binomial coefficient `[n choose d]_2` via the `q`-Pascal recurrence. -/
def gaussBinom2 : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, d + 1 => gaussBinom2 n d + 2 ^ (d + 1) * gaussBinom2 n (d + 1)

/-- `𝔽₂^4` has `1 + 15 + 35 + 15 + 1 = 67` linear subspaces; all of them (and all their cosets)
are covered by `psep_no_pairwiseIndependent_subgroup_or_coset`. -/
theorem gaussianBinomialSum_four_decide :
    gaussBinom2 4 0 = 1 ∧ gaussBinom2 4 1 = 15 ∧ gaussBinom2 4 2 = 35 ∧
      gaussBinom2 4 3 = 15 ∧ gaussBinom2 4 4 = 1 ∧
      (List.range 5).foldr (fun d acc => gaussBinom2 4 d + acc) 0 = 67 := by
  decide

end Psep

end PNP.PairwiseIndependentSubgroupCodeCore
