/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BS79Sigma2OracleMachineCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Baker–Selman (1979) Counting and Fooling Lemma

This module formalizes the combinatorial heart of Theodore P. Baker and Alan L. Selman,
*"A second step toward the polynomial hierarchy"*, *Theoretical Computer Science* **8**(2):177–187
(1979), `doi:10.1016/0304-3975(79)90043-4`.

## Proof Architecture

1. **Single-Witness Capacity Bound on `N × N` Grids (Section 1):**
   Let `P : (Fin N × Fin N → Bool) → Bool` be any predicate that is:
   - *partial-sound*: `P` rejects every sub-functional grid `gridOfPartial g` having at least one
     empty row (`∃ y, g y = none`), and
   - *`q`-refutable*: whenever `P X = false`, there exists a witnessing query set `Q` of size
     `|Q| ≤ q` such that every grid `X'` agreeing with `X` on `Q` also satisfies `P X' = false`.
   By induction on the number `k = |(freeRows g)|` of unfixed rows, we prove that the set
   `acceptedExt P g` of total functions `f : Fin N → Fin N` extending `g` with `P (gridOfFun f) = true`
   has cardinality at most `q ^ k` (`acceptedExt_card_le`). At `g = fun _ => none`, every single
   witness accepts at most `q ^ N` of the `N ^ N` total-function grids (`single_witness_capacity_bound`).
2. **Union Bound and Exact Quantitative Threshold (Section 1):**
   Taking a union over `U` existential witnesses shows that whenever `|U| * q ^ N < N ^ N`
   (in particular for `N = 2 ^ n`, `|U| = 2 ^ w`, `2 * q ≤ 2 ^ n`, and `w < 2 ^ n`), no
   `Σ_2`-style bounded-query acceptor can agree with `∀ y, ∃ z, X (y, z) = true` across all
   sub-functional grids (`bs79_abstract_counting_fooling`, `bs79_threshold_pow2`).
3. **Instantiation on Concrete `WitnessOracleMachine` and Computable Fooling Grid (Section 2):**
   Proves `q`-refutability of every universal branch `branchPred M A n u` from the concrete
   query trace (`branchPred_isQRefutable`), handles the immediate full-grid shortcut (Case 1),
   and constructs a computable function `findFoolingGrid M A n` returning a concrete `2^n × 2^n`
   grid that forces `M` to disagree with `bs79Lang` at `1^n` (`findFoolingGrid_fools`).
4. **Companion Odd-Slice BGS Fooling Lemma (Section 3):**
   Constructs a computable odd-slice patch `findOddFoolingSlice M A n` that fools any `co-NP^A`
   machine whose step budget satisfies `stepBudget M.timeBound n < 2 ^ n` against `bgsOddLang`
   (`findOddFoolingSlice_fools`).
-/

set_option autoImplicit false

namespace PNP.BS79CountingFoolingLemmaCore

open PNP.BS79Sigma2OracleMachineCore

/-! ## Section 1: Abstract `N × N` Grid Predicates, `q`-Refutability, and Counting Bound -/

/-- A Boolean `N × N` grid indexed by row `y : Fin N` and column `z : Fin N`. -/
abbrev Grid (N : Nat) := Fin N × Fin N → Bool

/-- A partial row-to-column assignment on `Fin N`. -/
abbrev PartialMap (N : Nat) := Fin N → Option (Fin N)

/-- A total row-to-column function on `Fin N`. -/
abbrev TotalMap (N : Nat) := Fin N → Fin N

/-- The sub-functional grid induced by a partial map `g`: entry `(y, z)` is `true` iff `g y = some z`. -/
def gridOfPartial {N : Nat} (g : PartialMap N) : Grid N :=
  fun p => decide (g p.1 = some p.2)

/-- The single-entry-per-row grid induced by a total function `f`: entry `(y, z)` is `true` iff `f y = z`. -/
def gridOfFun {N : Nat} (f : TotalMap N) : Grid N :=
  fun p => decide (f p.1 = p.2)

/-- Every total-function grid satisfies the Baker–Selman row-coverage predicate `∀ y, ∃ z, X (y, z)`. -/
theorem gridOfFun_row_covered {N : Nat} (f : TotalMap N) :
    ∀ y : Fin N, ∃ z : Fin N, gridOfFun f (y, z) = true :=
  fun y => ⟨f y, by simp [gridOfFun]⟩

/-- If a partial map `g` leaves some row `y₀` unassigned, then `gridOfPartial g` fails row coverage. -/
theorem gridOfPartial_not_row_covered {N : Nat} {g : PartialMap N} {y₀ : Fin N}
    (hy₀ : g y₀ = none) :
    ¬(∀ y : Fin N, ∃ z : Fin N, gridOfPartial g (y, z) = true) := by
  intro hall
  obtain ⟨z, hz⟩ := hall y₀
  simp [gridOfPartial, hy₀] at hz

/-- The `Finset` of rows left unassigned (`none`) by a partial map `g`. -/
def freeRows {N : Nat} (g : PartialMap N) : Finset (Fin N) :=
  Finset.univ.filter fun y => g y = none

/-- Decidable test checking whether total function `f` agrees with partial map `g` on all assigned rows. -/
def extendsPartial {N : Nat} (g : PartialMap N) (f : TotalMap N) : Prop :=
  ∀ y : Fin N, ∀ z : Fin N, g y = some z → f y = z

instance instDecidableExtendsPartial {N : Nat} (g : PartialMap N) (f : TotalMap N) :
    Decidable (extendsPartial g f) := by
  unfold extendsPartial
  infer_instance

/-- The finite set of total functions extending `g` whose induced grid is accepted by `P`. -/
def acceptedExt {N : Nat} (P : Grid N → Bool) (g : PartialMap N) : Finset (TotalMap N) :=
  Finset.univ.filter fun f => extendsPartial g f ∧ P (gridOfFun f) = true

/-- A grid predicate `P` is *partial-sound* if it rejects every sub-functional grid with an empty row. -/
def IsPartialSound {N : Nat} (P : Grid N → Bool) : Prop :=
  ∀ g : PartialMap N, (∃ y : Fin N, g y = none) → P (gridOfPartial g) = false

/-- A grid predicate `P` is *`q`-refutable* if every rejected grid has a witnessing query set of
cardinality at most `q` forcing rejection on all grids agreeing on that set. -/
def IsQRefutable {N : Nat} (q : Nat) (P : Grid N → Bool) : Prop :=
  ∀ X : Grid N, P X = false →
    ∃ Q : Finset (Fin N × Fin N), Q.card ≤ q ∧
      ∀ X' : Grid N, (∀ p ∈ Q, X' p = X p) → P X' = false

/-- Updating a free row `y₀` (where `g y₀ = none`) to `some z₀` removes `y₀` from `freeRows`. -/
theorem freeRows_update_some {N : Nat} (g : PartialMap N) (y₀ z₀ : Fin N) (hy₀ : g y₀ = none) :
    freeRows (Function.update g y₀ (some z₀)) = (freeRows g).erase y₀ := by
  ext y
  simp only [freeRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases h : y = y₀
  · subst h
    simp
  · simp [Function.update, h]

/-- Updating a free row `y₀` strictly decreases `(freeRows g).card` by `1`. -/
theorem card_freeRows_update_some {N : Nat} (g : PartialMap N) (y₀ z₀ : Fin N) (hy₀ : g y₀ = none) :
    (freeRows (Function.update g y₀ (some z₀))).card + 1 = (freeRows g).card := by
  rw [freeRows_update_some g y₀ z₀ hy₀]
  have hmem : y₀ ∈ freeRows g := by
    simp [freeRows, hy₀]
  exact Finset.card_erase_add_one hmem

/-- **Core Inductive Counting Bound (`acceptedExt_card_le`):**
For any partial-sound, `q`-refutable grid predicate `P` and any partial map `g` with `k` free rows,
at most `q ^ k` total extensions of `g` are accepted by `P`. -/
theorem acceptedExt_card_le {N q : Nat} (P : Grid N → Bool)
    (hsound : IsPartialSound P) (href : IsQRefutable q P) :
    ∀ (k : Nat) (g : PartialMap N), (freeRows g).card = k → (acceptedExt P g).card ≤ q ^ k
  | 0, g, hcard => by
      have hempty : freeRows g = ∅ := Finset.card_eq_zero.mp hcard
      have hne_none : ∀ y : Fin N, g y ≠ none := by
        intro y hy
        have hmem : y ∈ freeRows g := by simp [freeRows, hy]
        rw [hempty] at hmem
        exact Finset.notMem_empty y hmem
      have hsub : ∀ f₁ ∈ acceptedExt P g, ∀ f₂ ∈ acceptedExt P g, f₁ = f₂ := by
        intro f₁ hf₁ f₂ hf₂
        have he1 : extendsPartial g f₁ := (Finset.mem_filter.mp hf₁).2.1
        have he2 : extendsPartial g f₂ := (Finset.mem_filter.mp hf₂).2.1
        funext y
        cases hgy : g y with
        | none => exact absurd hgy (hne_none y)
        | some z => rw [he1 y z hgy, he2 y z hgy]
      have hle1 : (acceptedExt P g).card ≤ 1 := Finset.card_le_one.mpr hsub
      simpa using hle1
  | k + 1, g, hcard => by
      have hpos : 0 < (freeRows g).card := by omega
      obtain ⟨y₀, hy₀_mem⟩ := Finset.card_pos.mp hpos
      have hy₀ : g y₀ = none := (Finset.mem_filter.mp hy₀_mem).2
      have hfalse : P (gridOfPartial g) = false := hsound g ⟨y₀, hy₀⟩
      obtain ⟨Q, hQcard, hQref⟩ := href (gridOfPartial g) hfalse
      let Qfree : Finset (Fin N × Fin N) := Q.filter fun p => g p.1 = none
      have hsub : acceptedExt P g ⊆
          Qfree.biUnion fun p => acceptedExt P (Function.update g p.1 (some p.2)) := by
        intro f hf
        have hmem := Finset.mem_filter.mp hf
        have hext : extendsPartial g f := hmem.2.1
        have hacc : P (gridOfFun f) = true := hmem.2.2
        have hdiff : ∃ p ∈ Q, gridOfFun f p ≠ gridOfPartial g p := by
          by_contra hall
          push Not at hall
          have hrej := hQref (gridOfFun f) hall
          rw [hacc] at hrej
          cases hrej
        obtain ⟨p, hpQ, hpdiff⟩ := hdiff
        have hp_none : g p.1 = none := by
          cases hgp : g p.1 with
          | none => rfl
          | some z =>
              exfalso
              have hfz : f p.1 = z := hext p.1 z hgp
              apply hpdiff
              simp [gridOfFun, gridOfPartial, hgp, hfz]
        have hfp : f p.1 = p.2 := by
          have hgp0 : gridOfPartial g p = false := by simp [gridOfPartial, hp_none]
          rw [hgp0] at hpdiff
          have htrue : gridOfFun f p = true := by
            cases hgf : gridOfFun f p with
            | false => exact absurd hgf hpdiff
            | true => rfl
          simpa [gridOfFun] using htrue
        refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpQ, hp_none⟩, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, ?_, hacc⟩
        intro y z hyz
        by_cases hy : y = p.1
        · subst hy
          simp only [Function.update_self, Option.some.injEq] at hyz
          rw [hfp, hyz]
        · simp only [Function.update_of_ne hy] at hyz
          exact hext y z hyz
      have hcard_biUnion : (acceptedExt P g).card ≤
          ∑ p ∈ Qfree, (acceptedExt P (Function.update g p.1 (some p.2))).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have hterm : ∀ p ∈ Qfree,
          (acceptedExt P (Function.update g p.1 (some p.2))).card ≤ q ^ k := by
        intro p hp
        have hp_none : g p.1 = none := (Finset.mem_filter.mp hp).2
        have hcard' : (freeRows (Function.update g p.1 (some p.2))).card = k := by
          have hstep := card_freeRows_update_some g p.1 p.2 hp_none
          omega
        exact acceptedExt_card_le P hsound href k (Function.update g p.1 (some p.2)) hcard'
      have hsum_le : ∑ p ∈ Qfree, (acceptedExt P (Function.update g p.1 (some p.2))).card ≤
          ∑ _p ∈ Qfree, q ^ k := Finset.sum_le_sum hterm
      have hQfree_le : Qfree.card ≤ q :=
        le_trans (Finset.card_filter_le Q _) hQcard
      calc (acceptedExt P g).card
          ≤ ∑ _p ∈ Qfree, q ^ k := le_trans hcard_biUnion hsum_le
        _ = Qfree.card * q ^ k := by simp
        _ ≤ q * q ^ k := Nat.mul_le_mul_right (q ^ k) hQfree_le
        _ = q ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- **Single-Witness Capacity Bound:** Any partial-sound, `q`-refutable predicate `P` accepts at
most `q ^ N` of the `N ^ N` total-function grids `gridOfFun f`. -/
theorem single_witness_capacity_bound {N q : Nat} (P : Grid N → Bool)
    (hsound : IsPartialSound P) (href : IsQRefutable q P) :
    (Finset.univ.filter fun f : TotalMap N => P (gridOfFun f) = true).card ≤ q ^ N := by
  let g0 : PartialMap N := fun _ => none
  have hfree : (freeRows g0).card = N := by
    have hfilt : freeRows g0 = Finset.univ := by
      ext y; simp [freeRows, g0]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have heq : (Finset.univ.filter fun f : TotalMap N => P (gridOfFun f) = true) =
      acceptedExt P g0 := by
    ext f
    simp [acceptedExt, extendsPartial, g0]
  rw [heq]
  exact acceptedExt_card_le P hsound href N g0 hfree

/-- **Abstract Baker–Selman Counting & Fooling Theorem:**
Let `P : U → Grid N → Bool` be a finite family of `q`-refutable grid predicates. Whenever
`|U| * q ^ N < N ^ N`, there exists a partial map `g : PartialMap N` whose sub-functional grid
`X = gridOfPartial g` fools the existential disjunction `∃ u : U, P u X = true` against the
row-coverage predicate `∀ y, ∃ z, X (y, z) = true`. -/
theorem bs79_abstract_counting_fooling {N q : Nat} {U : Type} [Fintype U]
    (P : U → Grid N → Bool)
    (href : ∀ u : U, IsQRefutable q (P u))
    (hthresh : Fintype.card U * q ^ N < N ^ N) :
    ∃ g : PartialMap N,
      (∃ u : U, P u (gridOfPartial g) = true) ↔
        ¬(∀ y : Fin N, ∃ z : Fin N, gridOfPartial g (y, z) = true) := by
  by_cases hunsound : ∃ u : U, ¬IsPartialSound (P u)
  · obtain ⟨u, hu⟩ := hunsound
    unfold IsPartialSound at hu
    push Not at hu
    obtain ⟨g, ⟨y₀, hy₀⟩, hne⟩ := hu
    have htrue : P u (gridOfPartial g) = true := by
      cases hp : P u (gridOfPartial g) with
      | false => exact absurd hp hne
      | true => rfl
    refine ⟨g, ?_⟩
    constructor
    · intro _
      exact gridOfPartial_not_row_covered hy₀
    · intro _
      exact ⟨u, htrue⟩
  · push Not at hunsound
    have hcov : ∃ f : TotalMap N, ∀ u : U, P u (gridOfFun f) = false := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (TotalMap N)) ⊆
          Finset.univ.biUnion fun u : U =>
            Finset.univ.filter fun f : TotalMap N => P u (gridOfFun f) = true := by
        intro f _
        obtain ⟨u, hu⟩ := hall f
        have htrue : P u (gridOfFun f) = true := by
          cases hp : P u (gridOfFun f) with
          | false => exact absurd hp hu
          | true => rfl
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
          Finset.mem_filter.mpr ⟨Finset.mem_univ f, htrue⟩⟩
      have hcard_tot : (Finset.univ : Finset (TotalMap N)).card = N ^ N := by
        simp [TotalMap, Fintype.card_pi]
      have hcard_le : N ^ N ≤ ∑ u : U,
          (Finset.univ.filter fun f : TotalMap N => P u (gridOfFun f) = true).card := by
        rw [← hcard_tot]
        exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have hsum_le : ∑ u : U,
          (Finset.univ.filter fun f : TotalMap N => P u (gridOfFun f) = true).card ≤
          ∑ _u : U, q ^ N :=
        Finset.sum_le_sum fun u _ => single_witness_capacity_bound (P u) (hunsound u) (href u)
      have hfin : N ^ N ≤ Fintype.card U * q ^ N := by
        have hle := le_trans hcard_le hsum_le
        simpa using hle
      omega
    obtain ⟨f, hf⟩ := hcov
    refine ⟨fun y => some (f y), ?_⟩
    have hgrid : gridOfPartial (fun y => some (f y)) = gridOfFun f := by
      funext p
      simp [gridOfPartial, gridOfFun]
    rw [hgrid]
    constructor
    · rintro ⟨u, hu⟩
      rw [hf u] at hu
      cases hu
    · intro hnot
      exact absurd (gridOfFun_row_covered f) hnot

/-- **Exact Quantitative Threshold Inequality (General Form):**
If `1 ≤ N`, `2 * q ≤ N`, and `cardU < 2 ^ N`, then `cardU * q ^ N < N ^ N`. -/
theorem bs79_threshold_card {N q cardU : Nat} (hN : 1 ≤ N) (hq : 2 * q ≤ N)
    (hU : cardU < 2 ^ N) : cardU * q ^ N < N ^ N := by
  by_cases hq0 : q = 0
  · subst hq0
    have hpow0 : 0 ^ N = 0 := Nat.zero_pow (by omega)
    rw [hpow0, Nat.mul_zero]
    exact Nat.pow_pos (by omega)
  · have hqpos : 0 < q ^ N := Nat.pow_pos (by omega)
    calc cardU * q ^ N
        < 2 ^ N * q ^ N := Nat.mul_lt_mul_of_pos_right hU hqpos
      _ = (2 * q) ^ N := by rw [Nat.mul_pow]
      _ ≤ N ^ N := Nat.pow_le_pow_left hq N

/-- **Exact Quantitative Threshold Inequality (Power-of-Two Grid Form):**
For `N = 2 ^ n` and `|U| = 2 ^ w`, if `2 * q ≤ 2 ^ n` and `w < 2 ^ n`, then
`2 ^ w * q ^ (2 ^ n) < (2 ^ n) ^ (2 ^ n)`. -/
theorem bs79_threshold_pow2 {n w q : Nat} (hq : 2 * q ≤ 2 ^ n) (hw : w < 2 ^ n) :
    2 ^ w * q ^ (2 ^ n) < (2 ^ n) ^ (2 ^ n) :=
  bs79_threshold_card (Nat.one_le_pow n 2 (by decide)) hq
    (Nat.pow_lt_pow_right (by decide) hw)

/-! ## Section 2: Patching the `2n`-Slice and Instantiating on `WitnessOracleMachine` -/

/-- Canonical bijection from `Fin (2 ^ n)` to `BitVec n`. -/
def finToBitVec (n : Nat) (i : Fin (2 ^ n)) : BitVec n :=
  BitVec.ofNat n i.val

/-- Canonical bijection from `BitVec n` to `Fin (2 ^ n)`. -/
def bitVecToFin {n : Nat} (v : BitVec n) : Fin (2 ^ n) :=
  ⟨v.toNat, v.isLt⟩

/-- `bitVecToFin` inverts `finToBitVec`. -/
@[simp] theorem bitVecToFin_finToBitVec (n : Nat) (i : Fin (2 ^ n)) :
    bitVecToFin (finToBitVec n i) = i := by
  apply Fin.ext
  simp [bitVecToFin, finToBitVec]

/-- `finToBitVec` inverts `bitVecToFin`. -/
@[simp] theorem finToBitVec_bitVecToFin {n : Nat} (v : BitVec n) :
    finToBitVec n (bitVecToFin v) = v := by
  simp [finToBitVec, bitVecToFin]

/-- Equivalence `BitVec n ≃ Fin (2 ^ n)` (giving `Fintype (BitVec n)` cardinality `2 ^ n`). -/
def bitVecEquivFin (n : Nat) : BitVec n ≃ Fin (2 ^ n) where
  toFun := bitVecToFin
  invFun := finToBitVec n
  left_inv := finToBitVec_bitVecToFin
  right_inv := bitVecToFin_finToBitVec n

instance instFintypeBitVec (k : Nat) : Fintype (BitVec k) :=
  Fintype.ofEquiv (Fin (2 ^ k)) (bitVecEquivFin k).symm

/-- Cardinality of `BitVec k` is `2 ^ k`. -/
theorem card_bitVec (k : Nat) : Fintype.card (BitVec k) = 2 ^ k := by
  rw [Fintype.card_congr (bitVecEquivFin k), Fintype.card_fin]

/-- Patch oracle `A` on the `2n`-bit slice using grid `G : Grid (2 ^ n)`, leaving all other
lengths untouched. -/
def patchEvenSlice (A : Oracle) (n : Nat) (G : Grid (2 ^ n)) : Oracle :=
  fun w =>
    if h : w.length = 2 * n then
      let p := decodePair n w h
      G (bitVecToFin p.1, bitVecToFin p.2)
    else
      A w

/-- On `encodePair y z`, `patchEvenSlice A n G` returns `G (bitVecToFin y, bitVecToFin z)`. -/
@[simp] theorem patchEvenSlice_encodePair (A : Oracle) {n : Nat} (G : Grid (2 ^ n))
    (y z : BitVec n) :
    patchEvenSlice A n G (encodePair y z) = G (bitVecToFin y, bitVecToFin z) := by
  simp [patchEvenSlice, decodePair_encodePair]

/-- Outside length `2 * n`, `patchEvenSlice A n G` agrees with `A`. -/
theorem patchEvenSlice_ne_len (A : Oracle) (n : Nat) (G : Grid (2 ^ n)) {w : Word}
    (hw : w.length ≠ 2 * n) : patchEvenSlice A n G w = A w := by
  simp [patchEvenSlice, hw]

/-- `bs79SlicePred` on `patchEvenSlice A n G` is equivalent to row coverage of `G`. -/
theorem bs79SlicePred_patchEvenSlice (A : Oracle) (n : Nat) (G : Grid (2 ^ n)) :
    bs79SlicePred (patchEvenSlice A n G) n ↔
      ∀ y : Fin (2 ^ n), ∃ z : Fin (2 ^ n), G (y, z) = true := by
  unfold bs79SlicePred
  constructor
  · intro h y
    obtain ⟨z, hz⟩ := h (finToBitVec n y)
    rw [patchEvenSlice_encodePair, bitVecToFin_finToBitVec] at hz
    exact ⟨bitVecToFin z, hz⟩
  · intro h y
    obtain ⟨z, hz⟩ := h (bitVecToFin y)
    refine ⟨finToBitVec n z, ?_⟩
    rw [patchEvenSlice_encodePair, bitVecToFin_finToBitVec]
    exact hz

/-- Universal branch predicate `P_u(G) := ∀ v, M^{A[2n := G]}(1^n, u, v) = true` as a `Grid (2^n) → Bool`. -/
def branchPred (M : WitnessOracleMachine) (A : Oracle) (n : Nat)
    (u : BitVec (M.witBound.eval n)) (G : Grid (2 ^ n)) : Bool :=
  (allBitVecs (M.witBound.eval n)).all fun v =>
    evalWitnessBody M (patchEvenSlice A n G) (unaryWord n) (bitVecToWord u) (bitVecToWord v)

/-- Exact characterization of `branchPred`. -/
theorem branchPred_eq_true_iff (M : WitnessOracleMachine) (A : Oracle) (n : Nat)
    (u : BitVec (M.witBound.eval n)) (G : Grid (2 ^ n)) :
    branchPred M A n u G = true ↔
      ∀ v : BitVec (M.witBound.eval n),
        evalWitnessBody M (patchEvenSlice A n G) (unaryWord n) (bitVecToWord u) (bitVecToWord v) = true := by
  simp only [branchPred, List.all_eq_true]
  exact ⟨fun h v => h v (mem_allBitVecs v), fun h v _ => h v⟩

/-- `evalSigma2Bool` on `patchEvenSlice A n G` is equivalent to `∃ u, branchPred M A n u G = true`. -/
theorem evalSigma2_patchEvenSlice_iff (M : WitnessOracleMachine) (A : Oracle) (n : Nat)
    (G : Grid (2 ^ n)) :
    evalSigma2Bool M (patchEvenSlice A n G) (unaryWord n) = true ↔
      ∃ u : BitVec (M.witBound.eval n), branchPred M A n u G = true := by
  rw [evalSigma2Bool_eq_true_iff]
  unfold evalSigma2
  have hwlen : M.witBound.eval (unaryWord n).length = M.witBound.eval n := by simp
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u.cast hwlen, (branchPred_eq_true_iff M A n (u.cast hwlen) G).mpr ?_⟩
    intro v
    have hv := hu (v.cast hwlen.symm)
    simpa [bitVecToWord_cast] using hv
  · rintro ⟨u, hu⟩
    have hall := (branchPred_eq_true_iff M A n u G).mp hu
    refine ⟨u.cast hwlen.symm, fun v => ?_⟩
    have hv := hall (v.cast hwlen)
    simpa [bitVecToWord_cast] using hv

/-- Extract the grid coordinates `(y, z) ∈ Fin (2^n) × Fin (2^n)` of all `2n`-bit queries in a trace. -/
def traceToGridCoords (n : Nat) : List Word → List (Fin (2 ^ n) × Fin (2 ^ n))
  | [] => []
  | w :: ws =>
      if h : w.length = 2 * n then
        let p := decodePair n w h
        (bitVecToFin p.1, bitVecToFin p.2) :: traceToGridCoords n ws
      else
        traceToGridCoords n ws

/-- Length of `traceToGridCoords n L` is at most `L.length`. -/
theorem traceToGridCoords_length_le (n : Nat) :
    ∀ L : List Word, (traceToGridCoords n L).length ≤ L.length
  | [] => Nat.le_refl 0
  | w :: ws => by
      simp only [traceToGridCoords]
      split_ifs
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (traceToGridCoords_length_le n ws)
      · exact Nat.le_succ_of_le (traceToGridCoords_length_le n ws)

/-- Every `2n`-bit word `w ∈ L` has its decoded grid coordinate in `traceToGridCoords n L`. -/
theorem mem_traceToGridCoords_of_mem (n : Nat) :
    ∀ (L : List Word) (w : Word) (hw : w.length = 2 * n),
      w ∈ L → (bitVecToFin (decodePair n w hw).1, bitVecToFin (decodePair n w hw).2) ∈
        traceToGridCoords n L
  | [], _, _, hmem => by cases hmem
  | w' :: ws, w, hw, hmem => by
      simp only [traceToGridCoords]
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · simp [hw]
      · split_ifs
        · exact List.mem_cons_of_mem _ (mem_traceToGridCoords_of_mem n ws w hw htail)
        · exact mem_traceToGridCoords_of_mem n ws w hw htail

/-- **Concrete `q`-Refutability Theorem (`branchPred_isQRefutable`):**
Every universal branch predicate `branchPred M A n u` is `(stepBudget M.timeBound n)`-refutable
on `Grid (2 ^ n)`. -/
theorem branchPred_isQRefutable (M : WitnessOracleMachine) (A : Oracle) (n : Nat)
    (u : BitVec (M.witBound.eval n)) :
    IsQRefutable (stepBudget M.timeBound n) (branchPred M A n u) := by
  intro G hfalse
  have hnot : ¬(∀ v : BitVec (M.witBound.eval n),
      evalWitnessBody M (patchEvenSlice A n G) (unaryWord n) (bitVecToWord u) (bitVecToWord v) = true) := by
    intro hall
    have ht := (branchPred_eq_true_iff M A n u G).mpr hall
    rw [hfalse] at ht
    cases ht
  push Not at hnot
  obtain ⟨v, hv⟩ := hnot
  let L := traceWitnessBody M (patchEvenSlice A n G) (unaryWord n) (bitVecToWord u) (bitVecToWord v)
  let Q := (traceToGridCoords n L).toFinset
  refine ⟨Q, ?_, ?_⟩
  · have h1 : Q.card ≤ (traceToGridCoords n L).length := List.toFinset_card_le _
    have h2 : (traceToGridCoords n L).length ≤ L.length := traceToGridCoords_length_le n L
    have h3 : L.length ≤ stepBudget M.timeBound n := by
      simpa [L, unaryWord_length] using
        traceWitnessBody_length_le M (patchEvenSlice A n G) (unaryWord n) (bitVecToWord u) (bitVecToWord v)
    exact le_trans h1 (le_trans h2 h3)
  · intro G' hagree
    have htrace_agree : ∀ w ∈ L, patchEvenSlice A n G' w = patchEvenSlice A n G w := by
      intro w hw
      by_cases hlen : w.length = 2 * n
      · simp only [patchEvenSlice, hlen, ↓reduceDIte]
        have hpQ : (bitVecToFin (decodePair n w hlen).1, bitVecToFin (decodePair n w hlen).2) ∈ Q :=
          List.mem_toFinset.mpr (mem_traceToGridCoords_of_mem n L w hlen hw)
        exact hagree _ hpQ
      · rw [patchEvenSlice_ne_len A n G' hlen, patchEvenSlice_ne_len A n G hlen]
    have hbody := evalWitnessBody_congr_on_trace M (patchEvenSlice A n G) (patchEvenSlice A n G')
      (unaryWord n) (bitVecToWord u) (bitVecToWord v) htrace_agree
    cases hbp : branchPred M A n u G' with
    | false => rfl
    | true =>
        exfalso
        have hv' := (branchPred_eq_true_iff M A n u G').mp hbp v
        rw [hbody] at hv'
        exact hv hv'

/-- **Case 1 Shortcut (Full-Grid Fooling):**
If `M` rejects `1^n` under the all-`true` `2n`-slice `fun _ => true`, then the full grid immediately
fools `M` because `bs79Lang` accepts `1^n` on the full grid. -/
theorem bs79_full_grid_fooling_case (M : WitnessOracleMachine) (A : Oracle) (n : Nat)
    (hrej : evalSigma2Bool M (patchEvenSlice A n (fun _ => true)) (unaryWord n) = false) :
    evalSigma2Bool M (patchEvenSlice A n (fun _ => true)) (unaryWord n) ≠
      bs79Lang (patchEvenSlice A n (fun _ => true)) (unaryWord n) := by
  have hlang : bs79Lang (patchEvenSlice A n (fun _ => true)) (unaryWord n) = true := by
    rw [bs79Lang_unaryWord_iff, bs79SlicePred_patchEvenSlice]
    intro _
    exact ⟨⟨0, Nat.pow_pos (by decide)⟩, rfl⟩
  rw [hrej, hlang]
  decide

/-- **Existence of a Sub-Functional Fooling Grid (`exists_fooling_partial_grid`):**
Whenever `2 * stepBudget M.timeBound n ≤ 2 ^ n` and `M.witBound.eval n < 2 ^ n`, there exists a
partial map `g : PartialMap (2 ^ n)` whose induced grid `gridOfPartial g` forces `M` to disagree
with `bs79Lang` on `unaryWord n`. -/
theorem exists_fooling_partial_grid (M : WitnessOracleMachine) (A : Oracle) (n : Nat)
    (hq : 2 * stepBudget M.timeBound n ≤ 2 ^ n)
    (hw : M.witBound.eval n < 2 ^ n) :
    ∃ g : PartialMap (2 ^ n),
      evalSigma2Bool M (patchEvenSlice A n (gridOfPartial g)) (unaryWord n) ≠
        bs79Lang (patchEvenSlice A n (gridOfPartial g)) (unaryWord n) := by
  have hthresh :
      Fintype.card (BitVec (M.witBound.eval n)) * (stepBudget M.timeBound n) ^ (2 ^ n) <
        (2 ^ n) ^ (2 ^ n) := by
    rw [card_bitVec]
    exact bs79_threshold_pow2 hq hw
  obtain ⟨g, hg⟩ := bs79_abstract_counting_fooling
    (P := branchPred M A n)
    (href := fun u => branchPred_isQRefutable M A n u)
    hthresh
  refine ⟨g, ?_⟩
  intro heq
  have h1 : evalSigma2Bool M (patchEvenSlice A n (gridOfPartial g)) (unaryWord n) = true ↔
      bs79Lang (patchEvenSlice A n (gridOfPartial g)) (unaryWord n) = true := by
    rw [heq]
  rw [evalSigma2_patchEvenSlice_iff, bs79Lang_unaryWord_iff, bs79SlicePred_patchEvenSlice] at h1
  have hiff : (∃ u : BitVec (M.witBound.eval n), branchPred M A n u (gridOfPartial g) = true) ↔
      ¬(∃ u : BitVec (M.witBound.eval n), branchPred M A n u (gridOfPartial g) = true) :=
    hg.trans (not_congr h1.symm)
  exact iff_not_self hiff

/-! ### Explicit Computable Enumeration of `PartialMap N` and `findFoolingGrid` -/

/-- All values of `Option (Fin N)` as a computable finite list. -/
def allOptionFin (N : Nat) : List (Option (Fin N)) :=
  none :: (List.finRange N).map some

/-- Every `o : Option (Fin N)` appears in `allOptionFin N`. -/
theorem mem_allOptionFin {N : Nat} (o : Option (Fin N)) : o ∈ allOptionFin N := by
  cases o with
  | none => exact List.mem_cons_self ..
  | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-- Computable list of all length-`k` lists of `Option (Fin N)`. -/
def allOptionLists (N : Nat) : Nat → List (List (Option (Fin N)))
  | 0 => [[]]
  | k + 1 =>
      (allOptionFin N).flatMap fun o =>
        (allOptionLists N k).map fun tl => o :: tl

/-- Every length-`k` list of `Option (Fin N)` appears in `allOptionLists N k`. -/
theorem mem_allOptionLists (N : Nat) :
    ∀ (k : Nat) (l : List (Option (Fin N))), l.length = k → l ∈ allOptionLists N k
  | 0, [], _ => List.mem_singleton.mpr rfl
  | 0, _ :: _, hlen => by simp at hlen
  | k + 1, [], hlen => by simp at hlen
  | k + 1, o :: tl, hlen => by
      simp only [allOptionLists, List.mem_flatMap, List.mem_map]
      refine ⟨o, mem_allOptionFin o, tl, mem_allOptionLists N k tl (by simp at hlen; omega), rfl⟩

/-- Convert a list of `Option (Fin N)` to a `PartialMap N` (defaulting out-of-range indices to `none`). -/
def listToPartialMap (N : Nat) (l : List (Option (Fin N))) : PartialMap N :=
  fun y => (l[y.val]?).join

/-- Computable list containing every `PartialMap N`. -/
def allPartialMaps (N : Nat) : List (PartialMap N) :=
  (allOptionLists N N).map (listToPartialMap N)

/-- Every `g : PartialMap N` appears in `allPartialMaps N`. -/
theorem mem_allPartialMaps {N : Nat} (g : PartialMap N) : g ∈ allPartialMaps N := by
  unfold allPartialMaps
  rw [List.mem_map]
  refine ⟨List.ofFn g, mem_allOptionLists N N (List.ofFn g) (by simp), ?_⟩
  funext y
  simp [listToPartialMap]

/-- Computable Baker–Selman fooling grid finder: checks Case 1 (the all-`true` full grid) first,
then searches the computable enumeration `allPartialMaps (2 ^ n)` for a fooling sub-functional grid. -/
def findFoolingGrid (M : WitnessOracleMachine) (A : Oracle) (n : Nat) : Grid (2 ^ n) :=
  if evalSigma2Bool M (patchEvenSlice A n (fun _ => true)) (unaryWord n) == false then
    fun _ => true
  else
    match (allPartialMaps (2 ^ n)).find? fun g =>
        evalSigma2Bool M (patchEvenSlice A n (gridOfPartial g)) (unaryWord n) !=
          bs79Lang (patchEvenSlice A n (gridOfPartial g)) (unaryWord n) with
    | some g => gridOfPartial g
    | none => fun _ => true

/-- **Main Baker–Selman Constructive Counting & Fooling Theorem (`findFoolingGrid_fools`):**
For ANY `WitnessOracleMachine` `M`, ANY base oracle `A`, and ANY `n` satisfying
`2 * stepBudget M.timeBound n ≤ 2 ^ n` and `M.witBound.eval n < 2 ^ n`, the computably constructed
grid `F := findFoolingGrid M A n` forces `M` to disagree with `bs79Lang` at `unaryWord n`. -/
theorem findFoolingGrid_fools (M : WitnessOracleMachine) (A : Oracle) (n : Nat)
    (hq : 2 * stepBudget M.timeBound n ≤ 2 ^ n)
    (hw : M.witBound.eval n < 2 ^ n) :
    evalSigma2Bool M (patchEvenSlice A n (findFoolingGrid M A n)) (unaryWord n) ≠
      bs79Lang (patchEvenSlice A n (findFoolingGrid M A n)) (unaryWord n) := by
  unfold findFoolingGrid
  by_cases hcase1 :
      evalSigma2Bool M (patchEvenSlice A n (fun _ => true)) (unaryWord n) = false
  · have hf := bs79_full_grid_fooling_case M A n hcase1
    simp only [hcase1, beq_self_eq_true, ↓reduceIte]
    rw [hcase1] at hf
    exact hf
  · have hbeq :
        (evalSigma2Bool M (patchEvenSlice A n (fun _ => true)) (unaryWord n) == false) = false := by
      cases hv : evalSigma2Bool M (patchEvenSlice A n (fun _ => true)) (unaryWord n) with
      | false => exact absurd hv hcase1
      | true => rfl
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    let pred : PartialMap (2 ^ n) → Bool := fun g =>
      evalSigma2Bool M (patchEvenSlice A n (gridOfPartial g)) (unaryWord n) !=
        bs79Lang (patchEvenSlice A n (gridOfPartial g)) (unaryWord n)
    cases hfind : (allPartialMaps (2 ^ n)).find? pred with
    | some g =>
        have hpred : pred g = true := List.find?_some hfind
        simpa [pred, bne_iff_ne] using hpred
    | none =>
        exfalso
        obtain ⟨g, hg⟩ := exists_fooling_partial_grid M A n hq hw
        have hnone := List.find?_eq_none.mp hfind g (mem_allPartialMaps g)
        have htrue : pred g = true := by simpa [pred, bne_iff_ne] using hg
        exact hnone htrue

/-! ## Section 3: Companion Odd-Slice BGS Fooling Lemma (`NP^A \ co-NP^A`) -/

/-- Patch oracle `A` on the `(2n + 1)`-bit odd slice `encodeOdd y` using `S : BitVec n → Bool`,
leaving every other word (including all even-length words) untouched. -/
def patchOddSlice (A : Oracle) (n : Nat) (S : BitVec n → Bool) : Oracle :=
  fun w =>
    match (allBitVecs n).find? fun y => decide (encodeOdd y = w) with
    | some y => S y
    | none => A w

/-- On `encodeOdd y`, `patchOddSlice A n S` returns `S y`. -/
@[simp] theorem patchOddSlice_encodeOdd (A : Oracle) {n : Nat} (S : BitVec n → Bool)
    (y : BitVec n) : patchOddSlice A n S (encodeOdd y) = S y := by
  unfold patchOddSlice
  cases hfind : (allBitVecs n).find? fun y' => decide (encodeOdd y' = encodeOdd y) with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind y (mem_allBitVecs y)
      simp at hnone
  | some y' =>
      have hpred := List.find?_some hfind
      have heq : encodeOdd y' = encodeOdd y := by simpa using hpred
      rw [encodeOdd_injective heq]

/-- Outside length `2 * n + 1`, `patchOddSlice A n S` agrees with `A`. -/
theorem patchOddSlice_ne_len (A : Oracle) (n : Nat) (S : BitVec n → Bool) {w : Word}
    (hw : w.length ≠ 2 * n + 1) : patchOddSlice A n S w = A w := by
  unfold patchOddSlice
  cases hfind : (allBitVecs n).find? fun y => decide (encodeOdd y = w) with
  | none => rfl
  | some y =>
      exfalso
      have hpred := List.find?_some hfind
      have heq : encodeOdd y = w := by simpa using hpred
      have hlen : (encodeOdd y).length = w.length := congrArg List.length heq
      rw [encodeOdd_length] at hlen
      exact hw hlen.symm

/-- `bgsOddSlicePred` on `patchOddSlice A n S` is equivalent to `∃ y, S y = true`. -/
theorem bgsOddSlicePred_patchOddSlice (A : Oracle) (n : Nat) (S : BitVec n → Bool) :
    bgsOddSlicePred (patchOddSlice A n S) n ↔ ∃ y : BitVec n, S y = true := by
  unfold bgsOddSlicePred
  simp only [patchOddSlice_encodeOdd]

/-- Computable odd-slice fooling finder for diagonalizing against a `co-NP^A` machine `M`. -/
def findOddFoolingSlice (M : WitnessOracleMachine) (A : Oracle) (n : Nat) : BitVec n → Bool :=
  let emptyPatch := patchOddSlice A n (fun _ => false)
  if evalCoNPBool M emptyPatch (unaryWord n) then
    fun _ => false
  else
    match (allBitVecs (M.witBound.eval n)).find? fun u =>
        !(evalWitnessBody M emptyPatch (unaryWord n) (bitVecToWord u) []) with
    | none => fun _ => false
    | some u =>
        let trace := traceWitnessBody M emptyPatch (unaryWord n) (bitVecToWord u) []
        match (allBitVecs n).find? fun y => !(trace.contains (encodeOdd y)) with
        | some yStar => fun y => decide (y = yStar)
        | none => fun _ => false

/-- **Companion Odd-Slice BGS Fooling Theorem (`findOddFoolingSlice_fools`):**
Whenever `stepBudget M.timeBound n < 2 ^ n`, `findOddFoolingSlice M A n` forces the `co-NP`
machine `M` to disagree with `bgsOddLang` on `unaryWord n`. -/
theorem findOddFoolingSlice_fools (M : WitnessOracleMachine) (A : Oracle) (n : Nat)
    (hq : stepBudget M.timeBound n < 2 ^ n) :
    evalCoNPBool M (patchOddSlice A n (findOddFoolingSlice M A n)) (unaryWord n) ≠
      bgsOddLang (patchOddSlice A n (findOddFoolingSlice M A n)) (unaryWord n) := by
  let emptyPatch := patchOddSlice A n (fun _ => false)
  cases hacc : evalCoNPBool M emptyPatch (unaryWord n) with
  | true =>
      have hslice_eq : findOddFoolingSlice M A n = fun _ => false := by
        simp [findOddFoolingSlice, emptyPatch, hacc]
      rw [hslice_eq]
      have hlang : bgsOddLang emptyPatch (unaryWord n) = false := by
        cases hl : bgsOddLang emptyPatch (unaryWord n) with
        | false => rfl
        | true =>
            exfalso
            rw [bgsOddLang_eq_true_iff, unaryWord_length, bgsOddSlicePred_patchOddSlice] at hl
            obtain ⟨_, y, hy⟩ := hl
            cases hy
      change evalCoNPBool M emptyPatch (unaryWord n) ≠ bgsOddLang emptyPatch (unaryWord n)
      rw [hacc, hlang]
      decide
  | false =>
      have hwlen : M.witBound.eval (unaryWord n).length = M.witBound.eval n := by simp
      have hex_u : ∃ u : BitVec (M.witBound.eval n),
          evalWitnessBody M emptyPatch (unaryWord n) (bitVecToWord u) [] = false := by
        by_contra hall
        push Not at hall
        have ht : evalCoNP M emptyPatch (unaryWord n) := by
          intro u
          have hu := hall (u.cast hwlen)
          rw [bitVecToWord_cast] at hu
          cases hv : evalWitnessBody M emptyPatch (unaryWord n) (bitVecToWord u) [] with
          | false => exact absurd hv hu
          | true => rfl
        have htrue := (evalCoNPBool_eq_true_iff M emptyPatch (unaryWord n)).mpr ht
        rw [hacc] at htrue
        cases htrue
      cases hfindU : (allBitVecs (M.witBound.eval n)).find? fun u =>
          !(evalWitnessBody M emptyPatch (unaryWord n) (bitVecToWord u) []) with
      | none =>
          exfalso
          obtain ⟨u, hu⟩ := hex_u
          have hnone := List.find?_eq_none.mp hfindU u (mem_allBitVecs u)
          simp [hu] at hnone
      | some u =>
          have hu_false : evalWitnessBody M emptyPatch (unaryWord n) (bitVecToWord u) [] = false := by
            have hp := List.find?_some hfindU
            simpa using hp
          let trace := traceWitnessBody M emptyPatch (unaryWord n) (bitVecToWord u) []
          have hex_y : ∃ y : BitVec n, encodeOdd y ∉ trace := by
            by_contra hall
            push Not at hall
            have hsub : (Finset.univ : Finset (BitVec n)).image encodeOdd ⊆ trace.toFinset := by
              intro w hw
              rcases Finset.mem_image.mp hw with ⟨y, _, rfl⟩
              exact List.mem_toFinset.mpr (hall y)
            have hinj : Function.Injective (@encodeOdd n) := fun _ _ h => encodeOdd_injective h
            have hcard_img : ((Finset.univ : Finset (BitVec n)).image encodeOdd).card = 2 ^ n := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, card_bitVec]
            have hcard_le : 2 ^ n ≤ trace.length := by
              rw [← hcard_img]
              exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le trace)
            have htrace_le : trace.length ≤ stepBudget M.timeBound n := by
              simpa [trace, unaryWord_length] using
                traceWitnessBody_length_le M emptyPatch (unaryWord n) (bitVecToWord u) []
            omega
          cases hfindY : (allBitVecs n).find? fun y => !(trace.contains (encodeOdd y)) with
          | none =>
              exfalso
              obtain ⟨y, hy⟩ := hex_y
              have hnone := List.find?_eq_none.mp hfindY y (mem_allBitVecs y)
              simp at hnone
              exact hy hnone
          | some yStar =>
              have hy_not_mem : encodeOdd yStar ∉ trace := by
                have hp := List.find?_some hfindY
                simp at hp
                exact hp
              let S : BitVec n → Bool := fun y => decide (y = yStar)
              have hslice_eq : findOddFoolingSlice M A n = S := by
                unfold findOddFoolingSlice
                dsimp only
                change (if evalCoNPBool M emptyPatch (unaryWord n) = true then _ else _) = S
                rw [hacc]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hfindU]
                dsimp only
                change (match (allBitVecs n).find? (fun y => !(trace.contains (encodeOdd y))) with
                  | some yStar => fun y => decide (y = yStar)
                  | none => fun _ => false) = S
                rw [hfindY]
              rw [hslice_eq]
              have hagree : ∀ w ∈ trace, patchOddSlice A n S w = emptyPatch w := by
                intro w hw
                by_cases hodd : ∃ y : BitVec n, encodeOdd y = w
                · rcases hodd with ⟨y, rfl⟩
                  have hne : y ≠ yStar := fun h => hy_not_mem (h ▸ hw)
                  simp [emptyPatch, S, hne]
                · have hnone : ((allBitVecs n).find? fun y => decide (encodeOdd y = w)) = none := by
                    rw [List.find?_eq_none]
                    intro y _
                    simp only [decide_eq_true_eq]
                    exact fun h => hodd ⟨y, h⟩
                  simp [emptyPatch, patchOddSlice, hnone]
              have hbody := evalWitnessBody_congr_on_trace M emptyPatch (patchOddSlice A n S)
                (unaryWord n) (bitVecToWord u) [] hagree
              have hco_false : evalCoNPBool M (patchOddSlice A n S) (unaryWord n) = false := by
                cases hc : evalCoNPBool M (patchOddSlice A n S) (unaryWord n) with
                | false => rfl
                | true =>
                    exfalso
                    have hall := (evalCoNPBool_eq_true_iff M (patchOddSlice A n S) (unaryWord n)).mp hc
                    have hu' := hall (u.cast hwlen.symm)
                    rw [bitVecToWord_cast, hbody, hu_false] at hu'
                    cases hu'
              have hlang_true : bgsOddLang (patchOddSlice A n S) (unaryWord n) = true := by
                rw [bgsOddLang_eq_true_iff]
                refine ⟨isUnary_unaryWord n, ?_⟩
                rw [unaryWord_length, bgsOddSlicePred_patchOddSlice]
                exact ⟨yStar, by simp [S]⟩
              rw [hco_false, hlang_true]
              decide

end PNP.BS79CountingFoolingLemmaCore
