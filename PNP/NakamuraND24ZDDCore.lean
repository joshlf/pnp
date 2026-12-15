/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Range
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Relation
import PNP.Bryant86OBDDCore
import PNP.Bryant86CanonicityAndApplyCore

/-!
# Nakamura–Nishino–Denzumi (`2024`) ZDD Core, All `15` Family Algebra Ops & Lemmas `2, 8, 14, 15`

This module formalizes the foundational Zero-suppressed Binary Decision Diagram (`ZDD`) theory and
family algebra infrastructure for:

- Kengo Nakamura, Masaaki Nishino, and Shuhei Denzumi,
  *"Single Family Algebra Operation on BDDs and ZDDs Leads To Exponential Blow-Up"*,
  *35th International Symposium on Algorithms and Computation (ISAAC 2024)*,
  LIPIcs Vol. 322, pp. 52:1–52:17 (`doi:10.4230/lipics.isaac.2024.52`, `arXiv:2403.05074v2`).

## Main Components

1. **Set Families & Complete Table 1 Family Algebra (`Section 1`):**
   - `SetFamily n := Finset (Finset (Fin n))` bridged to Boolean functions `(Fin n → Bool) → Bool`
     via `famAssign`, `supportSet`, `boolToFamily`, and `familyToBool`.
   - All `4` basic set operations (`∪, ∩, \, ⊕`) and all `15` non-basic family algebra operations
     from Knuth TAOCP 4A (`⊔, ˙▷◁, ˆ▷◁, ⊓, ⊞, /, %, △, ⊘, ↘, ↗, ↑, ↓, ♯, ∩`), with exact
     membership and algebraic characterizations.
2. **Concrete ZDDs, Zero-Suppression Semantics & Canonicity (`Section 2`):**
   - `ZDD n` reusing `BDDNode n` and `WellOrderedNodes π`, with zero-suppressed evaluation
     `evalZDD π G x`, reachability pruning `pruneUnreachableZDD`, zero-suppression rule
     `NoZeroSuppressed`, reduced ZDD predicate `IsReducedZDD π G`, decidable checker
     `isReducedZDDBool`, hash-consed `mkZNode`, bottom-up reduction `reduceZDD`, and
     **ZDD Canonicity (`nakamura24_zdd_canonicity`)** + computable canonical forms
     `canonicalOBDD`, `canonicalZDD`, `obddSize`, and `zddSize`.
3. **Repaired `Lemma 2` (`(n + 1) * (Z + 1)` & `(n + 1) * (B + 1)`) (`Section 3`):**
   - Constructive `zddToOBDD` and `obddToZDD` conversions proving both
     `obddSize π f ≤ (n + 1) * (zddSize π f + 1)` and `zddSize π f ≤ (n + 1) * (obddSize π f + 1)`
     (repairing strict `n * Z` on the terminal `Z({∅}) = 1` vs `B({∅}) = n + 2` boundary).
4. **Unified ZDD `APPLY` (`∪, ∩, \, ⊕`), `Lemma 8` & Conditioning `Lemma 14` (`Section 4`):**
   - Unified memoized `zddApply op π G₁ G₂` (`op false false = false`) proving
     `(zddApply op π G₁ G₂).size ≤ (G₁.size + 1) * (G₂.size + 1)` and `Lemma 8`
     (`nakamura24_lemma8`).
   - Memoized ZDD conditioning `condZDD` (`Lemma 14`: `zddSize π (condFun Y Y' f) ≤ zddSize π f + 1`)
     with `condZDD_no_branch_in` (used for coordinate projection and Section 3.3 order independence;
     Linear Network `Lemma 15` lives in `PNP.NakamuraND24FamilyAlgebraBlowupTheorem`).
-/

namespace PNP.NakamuraND24ZDDCore

open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore

/-! ## Section 1: Set Families, Boolean Equivalence & All 19 Table 1 Operations -/

/-- A family of subsets of `{0, ..., n - 1}`. -/
abbrev SetFamily (n : Nat) := Finset (Finset (Fin n))

/-- Indicator Boolean assignment `Fin n → Bool` of a subset `S : Finset (Fin n)`. -/
def famAssign {n : Nat} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

/-- Support subset of a Boolean assignment `x : Fin n → Bool`. -/
def supportSet {n : Nat} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

/-- Membership in `supportSet x` iff `x i = true`. -/
@[simp] theorem mem_supportSet {n : Nat} (x : Fin n → Bool) (i : Fin n) :
    i ∈ supportSet x ↔ x i = true := by simp [supportSet]

/-- `famAssign S` evaluates to `true` at `i` iff `i ∈ S`. -/
@[simp] theorem famAssign_apply {n : Nat} (S : Finset (Fin n)) (i : Fin n) : famAssign S i = decide (i ∈ S) := rfl

/-- `supportSet (famAssign S) = S`. -/
@[simp] theorem supportSet_famAssign {n : Nat} (S : Finset (Fin n)) : supportSet (famAssign S) = S := by
  ext i; simp [supportSet, famAssign]

/-- `famAssign (supportSet x) = x`. -/
@[simp] theorem famAssign_supportSet {n : Nat} (x : Fin n → Bool) : famAssign (supportSet x) = x := by
  funext i; simp [famAssign, supportSet]

/-- Converts a Boolean function `f : (Fin n → Bool) → Bool` to its corresponding set family. -/
def boolToFamily {n : Nat} (f : (Fin n → Bool) → Bool) : SetFamily n :=
  (Finset.univ : Finset (Fin n)).powerset.filter (fun S => f (famAssign S) = true)

/-- Converts a set family `F : SetFamily n` to its characteristic Boolean function. -/
def familyToBool {n : Nat} (F : SetFamily n) : (Fin n → Bool) → Bool := fun x => decide (supportSet x ∈ F)

/-- `S ∈ boolToFamily f` iff `f (famAssign S) = true`. -/
@[simp] theorem mem_boolToFamily {n : Nat} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    S ∈ boolToFamily f ↔ f (famAssign S) = true := by simp [boolToFamily, Finset.subset_univ]

/-- `familyToBool (boolToFamily f) = f`. -/
@[simp] theorem familyToBool_boolToFamily {n : Nat} (f : (Fin n → Bool) → Bool) :
    familyToBool (boolToFamily f) = f := by funext x; simp [familyToBool]

/-- `boolToFamily (familyToBool F) = F`. -/
@[simp] theorem boolToFamily_familyToBool {n : Nat} (F : SetFamily n) :
    boolToFamily (familyToBool F) = F := by ext S; simp [boolToFamily, familyToBool, Finset.subset_univ]

/-- Family union `F ∪ G`. -/
def famUnion {n : Nat} (F G : SetFamily n) : SetFamily n := F ∪ G

/-- Family intersection `F ∩ G`. -/
def famInter {n : Nat} (F G : SetFamily n) : SetFamily n := F ∩ G

/-- Family difference `F \ G`. -/
def famDiff {n : Nat} (F G : SetFamily n) : SetFamily n := F \ G

/-- Family symmetric difference `(F \ G) ∪ (G \ F)`. -/
def famSymmDiff {n : Nat} (F G : SetFamily n) : SetFamily n := (F \ G) ∪ (G \ F)

/-- Join (cross-union) `F ⊔ G = {A ∪ B | A ∈ F, B ∈ G}`. -/
def famJoin {n : Nat} (F G : SetFamily n) : SetFamily n := (F ×ˢ G).image (fun p => p.1 ∪ p.2)

/-- Disjoint join `F ˙▷◁ G = {A ∪ B | A ∈ F, B ∈ G, A ∩ B = ∅}`. -/
def famDisjointJoin {n : Nat} (F G : SetFamily n) : SetFamily n :=
  ((F ×ˢ G).filter (fun p => Disjoint p.1 p.2)).image (fun p => p.1 ∪ p.2)

/-- Joint join `F ˆ▷◁ G = {A ∪ B | A ∈ F, B ∈ G, A ∩ B ≠ ∅}`. -/
def famJointJoin {n : Nat} (F G : SetFamily n) : SetFamily n :=
  ((F ×ˢ G).filter (fun p => ¬ Disjoint p.1 p.2)).image (fun p => p.1 ∪ p.2)

/-- Meet `F ⊓ G = {A ∩ B | A ∈ F, B ∈ G}`. -/
def famMeet {n : Nat} (F G : SetFamily n) : SetFamily n := (F ×ˢ G).image (fun p => p.1 ∩ p.2)

/-- Delta `F ⊞ G = {A ∆ B | A ∈ F, B ∈ G}`. -/
def famDelta {n : Nat} (F G : SetFamily n) : SetFamily n := (F ×ˢ G).image (fun p => symmDiff p.1 p.2)

/-- Quotient `F / G = {S | ∀ g ∈ G, S ∪ g ∈ F ∧ S ∩ g = ∅}`. -/
def famQuotient {n : Nat} (F G : SetFamily n) : SetFamily n :=
  if G = ∅ then (Finset.univ : Finset (Fin n)).powerset
  else (F.biUnion Finset.powerset).filter (fun S => ∀ g ∈ G, S ∪ g ∈ F ∧ Disjoint S g)

/-- Remainder `F % G = F \ (G ⊔ (F / G))`. -/
def famRemainder {n : Nat} (F G : SetFamily n) : SetFamily n := F \ famJoin G (famQuotient F G)

/-- Restrict `F △ G = {A ∈ F | ∃ B ∈ G, B ⊆ A}`. -/
def famRestrict {n : Nat} (F G : SetFamily n) : SetFamily n := F.filter (fun A => ∃ B ∈ G, B ⊆ A)

/-- Permit `F ⊘ G = {A ∈ F | ∃ B ∈ G, A ⊆ B}`. -/
def famPermit {n : Nat} (F G : SetFamily n) : SetFamily n := F.filter (fun A => ∃ B ∈ G, A ⊆ B)

/-- Nonsuperset `F ↘ G = {A ∈ F | ∀ B ∈ G, ¬ (B ⊆ A)}`. -/
def famNonsuperset {n : Nat} (F G : SetFamily n) : SetFamily n := F.filter (fun A => ∀ B ∈ G, ¬ (B ⊆ A))

/-- Nonsubset `F ↗ G = {A ∈ F | ∀ B ∈ G, ¬ (A ⊆ B)}`. -/
def famNonsubset {n : Nat} (F G : SetFamily n) : SetFamily n := F.filter (fun A => ∀ B ∈ G, ¬ (A ⊆ B))

/-- Maximal `F↑ = {A ∈ F | ∀ A' ∈ F, A ⊆ A' → A = A'}`. -/
def famMaximal {n : Nat} (F : SetFamily n) : SetFamily n := F.filter (fun A => ∀ A' ∈ F, A ⊆ A' → A = A')

/-- Minimal `F↓ = {A ∈ F | ∀ A' ∈ F, A' ⊆ A → A = A'}`. -/
def famMinimal {n : Nat} (F : SetFamily n) : SetFamily n := F.filter (fun A => ∀ A' ∈ F, A' ⊆ A → A = A')

/-- Minimal hitting set `F^♯ = {S | ∀ A ∈ F, S ∩ A ≠ ∅}↓`. -/
def famMinHit {n : Nat} (F : SetFamily n) : SetFamily n :=
  famMinimal ((F.biUnion id).powerset.filter (fun S => ∀ A ∈ F, ¬ Disjoint S A))

/-- Intersection of all sets in a finite subfamily `F'` (`Finset.univ` when `F' = ∅`). -/
def famInterAll {n : Nat} (F' : SetFamily n) : Finset (Fin n) := Finset.univ.filter (fun i => ∀ S ∈ F', i ∈ S)

/-- Closure under intersection `F^∩ = {⋂_{S ∈ F'} S | F' ⊆ F}`. -/
def famClosure {n : Nat} (F : SetFamily n) : SetFamily n := F.powerset.image famInterAll

/-- Exact characterization of `famJoin`. -/
theorem mem_famJoin_iff {n : Nat} {F G : SetFamily n} {S : Finset (Fin n)} :
    S ∈ famJoin F G ↔ ∃ A ∈ F, ∃ B ∈ G, A ∪ B = S := by
  simp only [famJoin, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨A, B, ⟨hA, hB⟩, h⟩ => ⟨A, hA, B, hB, h⟩, fun ⟨A, hA, B, hB, h⟩ => ⟨A, B, ⟨hA, hB⟩, h⟩⟩

/-- Membership characterization of `famDisjointJoin`. -/
theorem mem_famDisjointJoin_iff {n : Nat} {F G : SetFamily n} {S : Finset (Fin n)} :
    S ∈ famDisjointJoin F G ↔ ∃ A ∈ F, ∃ B ∈ G, Disjoint A B ∧ A ∪ B = S := by
  simp only [famDisjointJoin, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨A, B, ⟨⟨hA, hB⟩, hd⟩, h⟩ => ⟨A, hA, B, hB, hd, h⟩, fun ⟨A, hA, B, hB, hd, h⟩ => ⟨A, B, ⟨⟨hA, hB⟩, hd⟩, h⟩⟩

/-- Membership characterization of `famJointJoin`. -/
theorem mem_famJointJoin_iff {n : Nat} {F G : SetFamily n} {S : Finset (Fin n)} :
    S ∈ famJointJoin F G ↔ ∃ A ∈ F, ∃ B ∈ G, ¬ Disjoint A B ∧ A ∪ B = S := by
  simp only [famJointJoin, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨A, B, ⟨⟨hA, hB⟩, hd⟩, h⟩ => ⟨A, hA, B, hB, hd, h⟩, fun ⟨A, hA, B, hB, hd, h⟩ => ⟨A, B, ⟨⟨hA, hB⟩, hd⟩, h⟩⟩

/-- Membership characterization of `famMeet`. -/
theorem mem_famMeet_iff {n : Nat} {F G : SetFamily n} {S : Finset (Fin n)} :
    S ∈ famMeet F G ↔ ∃ A ∈ F, ∃ B ∈ G, A ∩ B = S := by
  simp only [famMeet, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨A, B, ⟨hA, hB⟩, h⟩ => ⟨A, hA, B, hB, h⟩, fun ⟨A, hA, B, hB, h⟩ => ⟨A, B, ⟨hA, hB⟩, h⟩⟩

/-- Membership characterization of `famDelta`. -/
theorem mem_famDelta_iff {n : Nat} {F G : SetFamily n} {S : Finset (Fin n)} :
    S ∈ famDelta F G ↔ ∃ A ∈ F, ∃ B ∈ G, symmDiff A B = S := by
  simp only [famDelta, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨A, B, ⟨hA, hB⟩, h⟩ => ⟨A, hA, B, hB, h⟩, fun ⟨A, hA, B, hB, h⟩ => ⟨A, B, ⟨hA, hB⟩, h⟩⟩

/-- Membership characterization of `famQuotient`. -/
theorem mem_famQuotient_iff {n : Nat} {F G : SetFamily n} {S : Finset (Fin n)} :
    S ∈ famQuotient F G ↔ ∀ g ∈ G, S ∪ g ∈ F ∧ Disjoint S g := by
  unfold famQuotient; split_ifs with hG
  · subst hG; simp [Finset.subset_univ]
  · simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powerset]; refine ⟨fun ⟨_, h⟩ => h, fun h => ?_⟩
    obtain ⟨g, hg⟩ := Finset.nonempty_iff_ne_empty.mpr hG; exact ⟨⟨S ∪ g, (h g hg).1, Finset.subset_union_left⟩, h⟩

/-- Membership characterization of `famRemainder`. -/
theorem mem_famRemainder_iff {n : Nat} {F G : SetFamily n} {S : Finset (Fin n)} :
    S ∈ famRemainder F G ↔ S ∈ F ∧ S ∉ famJoin G (famQuotient F G) := by simp [famRemainder]

/-- Membership characterization of `famRestrict`. -/
theorem mem_famRestrict_iff {n : Nat} {F G : SetFamily n} {S : Finset (Fin n)} :
    S ∈ famRestrict F G ↔ S ∈ F ∧ ∃ B ∈ G, B ⊆ S := by simp [famRestrict]

/-- Membership characterization of `famPermit`. -/
theorem mem_famPermit_iff {n : Nat} {F G : SetFamily n} {S : Finset (Fin n)} :
    S ∈ famPermit F G ↔ S ∈ F ∧ ∃ B ∈ G, S ⊆ B := by simp [famPermit]

/-- Membership characterization of `famNonsuperset`. -/
theorem mem_famNonsuperset_iff {n : Nat} {F G : SetFamily n} {S : Finset (Fin n)} :
    S ∈ famNonsuperset F G ↔ S ∈ F ∧ ∀ B ∈ G, ¬ (B ⊆ S) := by simp [famNonsuperset]

/-- Membership characterization of `famNonsubset`. -/
theorem mem_famNonsubset_iff {n : Nat} {F G : SetFamily n} {S : Finset (Fin n)} :
    S ∈ famNonsubset F G ↔ S ∈ F ∧ ∀ B ∈ G, ¬ (S ⊆ B) := by simp [famNonsubset]

/-- Identity `F ↘ G = F \ (F △ G)`. -/
theorem famNonsuperset_eq_diff_restrict {n : Nat} (F G : SetFamily n) : famNonsuperset F G = F \ famRestrict F G := by
  ext S; simp only [Finset.mem_sdiff, mem_famNonsuperset_iff, mem_famRestrict_iff, not_and, not_exists]; tauto

/-- Identity `F ↗ G = F \ (F ⊘ G)`. -/
theorem famNonsubset_eq_diff_permit {n : Nat} (F G : SetFamily n) : famNonsubset F G = F \ famPermit F G := by
  ext S; simp only [Finset.mem_sdiff, mem_famNonsubset_iff, mem_famPermit_iff, not_and, not_exists]; tauto

/-- `S ∈ famJoin (s.biUnion f) G` distributes over `s`. -/
theorem famJoin_biUnion_left {n : Nat} {ι : Type*} (s : Finset ι) (f : ι → SetFamily n) (G : SetFamily n) :
    famJoin (s.biUnion f) G = s.biUnion (fun i => famJoin (f i) G) := by
  ext S; simp only [mem_famJoin_iff, Finset.mem_biUnion]
  exact ⟨fun ⟨A, ⟨i, hi, hA⟩, B, hB, h⟩ => ⟨i, hi, A, hA, B, hB, h⟩,
    fun ⟨i, hi, A, hA, B, hB, h⟩ => ⟨A, ⟨i, hi, hA⟩, B, hB, h⟩⟩

/-- Distributivity of `famJoin` on the right over finite `biUnion`. -/
theorem famJoin_biUnion_right {n : Nat} {ι : Type*} (F : SetFamily n) (s : Finset ι) (g : ι → SetFamily n) :
    famJoin F (s.biUnion g) = s.biUnion (fun i => famJoin F (g i)) := by
  ext S; simp only [mem_famJoin_iff, Finset.mem_biUnion]
  exact ⟨fun ⟨A, hA, B, ⟨i, hi, hB⟩, h⟩ => ⟨i, hi, A, hA, B, hB, h⟩,
    fun ⟨i, hi, A, hA, B, hB, h⟩ => ⟨A, hA, B, ⟨i, hi, hB⟩, h⟩⟩

/-- `i ∈ famInterAll F'` iff `i ∈ S` for every `S ∈ F'`. -/
theorem mem_famInterAll_iff {n : Nat} {F' : SetFamily n} {i : Fin n} :
    i ∈ famInterAll F' ↔ ∀ S ∈ F', i ∈ S := by simp [famInterAll]

/-- Membership characterization of `famClosure`. -/
theorem mem_famClosure_iff {n : Nat} {F : SetFamily n} {S : Finset (Fin n)} :
    S ∈ famClosure F ↔ ∃ F' ⊆ F, famInterAll F' = S := by simp [famClosure]

/-- Membership characterization of `famMinHit`: `S` hits every `A ∈ F` and no proper subset
`S' ⊂ S` hits every `A ∈ F`. -/
theorem mem_famMinHit_iff {n : Nat} {F : SetFamily n} {S : Finset (Fin n)} :
    S ∈ famMinHit F ↔
      (∀ A ∈ F, ¬ Disjoint S A) ∧ (∀ S' : Finset (Fin n), S' ⊂ S → ∃ A ∈ F, Disjoint S' A) := by
  unfold famMinHit famMinimal; simp only [Finset.mem_filter, Finset.mem_powerset]; constructor
  · rintro ⟨⟨hSsub, hShit⟩, hmin⟩; refine ⟨hShit, fun S' hSS => ?_⟩; by_contra hall; push Not at hall
    have heq := hmin S' ⟨Finset.Subset.trans hSS.1 hSsub, hall⟩ hSS.1; rw [heq] at hSS; exact hSS.2 Finset.Subset.rfl
  · rintro ⟨hShit, hmin⟩
    have hSsub : S ⊆ F.biUnion id := fun i hi => by
      by_contra hnot; obtain ⟨A, hAF, hdisj⟩ := hmin (S.erase i) (Finset.erase_ssubset hi)
      refine hShit A hAF (Finset.disjoint_left.mpr fun j hjS hjA => ?_)
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ Finset.mem_biUnion.mpr ⟨A, hAF, hjA⟩), hjS⟩) hjA
    refine ⟨⟨hSsub, hShit⟩, fun S' ⟨_, hS'hit⟩ hS'sub => ?_⟩; by_contra hne
    obtain ⟨A, hAF, hdisj⟩ := hmin S' (Finset.ssubset_iff_subset_ne.mpr ⟨hS'sub, Ne.symm hne⟩); exact hS'hit A hAF hdisj

/-! ## Section 2: Concrete ZDDs, Zero-Suppression Semantics & Canonicity -/

/-- A concrete Zero-suppressed Binary Decision Diagram over `n` variables, sharing the node table
representation (`BDDNode n`) and strict `π`-ordering invariant with `OBDD n`. -/
structure ZDD (n : Nat) where
  -- Table of terminal and internal ZDD vertices.
  nodes : List (BDDNode n)
  -- Index of the root vertex in `nodes`.
  root : Nat
  deriving DecidableEq, Repr

/-- Node count (size) of a concrete `ZDD n`. -/
def ZDD.size {n : Nat} (G : ZDD n) : Nat := G.nodes.length

/-- Views a `ZDD n` structurally as an `OBDD n` for shared graph/ordering utilities. -/
abbrev ZDD.toOBDD {n : Nat} (G : ZDD n) : OBDD n := ⟨G.nodes, G.root⟩

/-- Canonical 1-node constant ZDD (`false` -> `∅`, `true` -> `{∅}`). -/
def ZDD.const (n : Nat) (b : Bool) : ZDD n := ⟨[.sink b], 0⟩

/-- Canonical 3-node single-variable ZDD representing `{{v}}`. -/
def ZDD.singleton (n : Nat) (v : Fin n) : ZDD n := ⟨[.sink false, .sink true, .branch v 0 1], 2⟩

/-- Well-orderedness invariant for a ZDD under linear variable ordering `π`. -/
abbrev WellOrderedZDD {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) : Prop := WellOrdered π G.toOBDD

/-- Executable Boolean check for `WellOrderedZDD π G`. -/
def wellOrderedZDDBool {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) : Bool := wellOrderedBool π G.toOBDD

/-- `wellOrderedZDDBool π G = true ↔ WellOrderedZDD π G`. -/
theorem wellOrderedZDDBool_iff {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) :
    wellOrderedZDDBool π G = true ↔ WellOrderedZDD π G := wellOrderedBool_iff π G.toOBDD

/-- Every vertex in `ZDD.const n b` is well-ordered under every `π`. -/
theorem wellOrderedZDD_const {n : Nat} (π : Equiv.Perm (Fin n)) (b : Bool) :
    WellOrderedZDD π (ZDD.const n b) := wellOrdered_const π b

/-- Every vertex in `ZDD.singleton n v` is well-ordered under every `π`. -/
theorem wellOrderedZDD_singleton {n : Nat} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    WellOrderedZDD π (ZDD.singleton n v) := wellOrdered_var π v

/-- Any well-ordered ZDD has positive node count (`1 ≤ G.size`). -/
theorem WellOrderedZDD.size_pos {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    (h : WellOrderedZDD π G) : 0 < G.size := Nat.lt_of_le_of_lt (Nat.zero_le G.root) h.root_lt

/-- Checks whether every variable `j` of `π`-rank in `[lo, hi)` is `false` under `x`. -/
def zerosInRange {n : Nat} (π : Equiv.Perm (Fin n)) (lo hi : Nat) (x : Fin n → Bool) : Bool :=
  (List.range n).all fun k =>
    if hk : k < n then
      if lo ≤ k && k < hi then !(x (π ⟨k, hk⟩)) else true
    else true

/-- Exact characterization of `zerosInRange π lo hi x = true`. -/
theorem zerosInRange_eq_true_iff {n : Nat} (π : Equiv.Perm (Fin n)) (lo hi : Nat) (x : Fin n → Bool) :
    zerosInRange π lo hi x = true ↔ ∀ j : Fin n, lo ≤ (π.symm j).val → (π.symm j).val < hi → x j = false := by
  unfold zerosInRange; simp only [List.all_eq_true, List.mem_range]; constructor
  · intro h j hlo hhi; have hk := h (π.symm j).val (π.symm j).isLt; simpa [hlo, hhi] using hk
  · intro h k hk; simp only [hk, ↓reduceDIte]; split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp [h (π ⟨k, hk⟩) (by simpa using hc.1) (by simpa using hc.2)]
    · rfl

/-- `zerosInRange π lo hi x = true` when the range is empty (`hi ≤ lo`). -/
theorem zerosInRange_of_le {n : Nat} (π : Equiv.Perm (Fin n)) {lo hi : Nat} (h : hi ≤ lo)
    (x : Fin n → Bool) : zerosInRange π lo hi x = true := (zerosInRange_eq_true_iff π lo hi x).mpr fun _ _ _ => by omega

/-- Splitting `zerosInRange π a c x` at an intermediate rank `b` (`a ≤ b ≤ c`). -/
theorem zerosInRange_split {n : Nat} (π : Equiv.Perm (Fin n)) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (x : Fin n → Bool) :
    zerosInRange π a c x = (zerosInRange π a b x && zerosInRange π b c x) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, zerosInRange_eq_true_iff, zerosInRange_eq_true_iff, zerosInRange_eq_true_iff]
  refine ⟨fun h => ⟨fun j h1 h2 => h j h1 (Nat.lt_of_lt_of_le h2 hbc), fun j h1 h2 => h j (Nat.le_trans hab h1) h2⟩,
    fun ⟨h1, h2⟩ j ha hc => ?_⟩
  by_cases hj : (π.symm j).val < b; exact h1 j ha hj; exact h2 j (Nat.le_of_not_lt hj) hc

/-- A single-step rank range `[r, r + 1)` tests only variable `π ⟨r, hr⟩`. -/
theorem zerosInRange_succ {n : Nat} (π : Equiv.Perm (Fin n)) {r : Nat} (hr : r < n) (x : Fin n → Bool) :
    zerosInRange π r (r + 1) x = !(x (π ⟨r, hr⟩)) := by
  rw [Bool.eq_iff_iff, zerosInRange_eq_true_iff, Bool.not_eq_true']
  refine ⟨fun h => h (π ⟨r, hr⟩) (by simp) (by simp), fun h j h1 h2 => ?_⟩
  have hval : (π.symm j).val = r := by omega
  rwa [π.symm.injective (Fin.ext (by simpa using hval) : π.symm j = π.symm (π ⟨r, hr⟩))]

/-- Fuel-bounded ZDD local evaluation starting at the rank of vertex `u`. -/
def evalZDDLocalFuel {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n)) :
    Nat → Nat → (Fin n → Bool) → Bool
  | 0, _, _ => false
  | fuel + 1, u, x =>
    match nodes[u]? with
    | some (.sink b) => b
    | some (.branch v lo hi) =>
      let r := (π.symm v).val
      if x v then
        zerosInRange π (r + 1) (idxRank π nodes hi) x && evalZDDLocalFuel π nodes fuel hi x
      else
        zerosInRange π (r + 1) (idxRank π nodes lo) x && evalZDDLocalFuel π nodes fuel lo x
    | none => false

/-- Local ZDD semantics of vertex `u` (restricted to variables of rank `≥ idxRank π nodes u`). -/
def evalZDDLocal {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n)) (u : Nat)
    (x : Fin n → Bool) : Bool :=
  evalZDDLocalFuel π nodes (n + 1) u x

/-- Full ZDD evaluation of vertex `u` from rank `r` (requiring skipped variables in `[r, idxRank)`
to be `false`). -/
def evalZDDNodeAt {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n)) (r u : Nat)
    (x : Fin n → Bool) : Bool :=
  zerosInRange π r (idxRank π nodes u) x && evalZDDLocal π nodes u x

/-- Exact family-level evaluation of vertex `u` (`evalZDDNodeAt π nodes 0 u`). -/
abbrev evalZDDNode {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n)) (u : Nat)
    (x : Fin n → Bool) : Bool :=
  evalZDDNodeAt π nodes 0 u x

/-- Rooted evaluation of a ZDD `G` from rank `0`, matching Definition 1 of Nakamura et al. (`2024`). -/
def evalZDD {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) (x : Fin n → Bool) : Bool :=
  evalZDDNode π G.nodes G.root x

/-- `evalZDDLocalFuel` is independent of fuel once `fuel ≥ n + 1 - idxRank π nodes u`. -/
theorem evalZDDLocalFuel_eq_of_ge {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) :
    ∀ (k u : Nat) (_hu : u < nodes.length) (x : Fin n → Bool) (f₁ f₂ : Nat),
      n - idxRank π nodes u ≤ k → n + 1 - idxRank π nodes u ≤ f₁ → n + 1 - idxRank π nodes u ≤ f₂ →
      evalZDDLocalFuel π nodes f₁ u x = evalZDDLocalFuel π nodes f₂ u x
  | 0, u, hu, x, f₁, f₂, hk, hf₁, hf₂ => by
    have hrk : idxRank π nodes u = n := by have := idxRank_le π nodes u; omega
    obtain ⟨f₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
    obtain ⟨f₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
    simp only [evalZDDLocalFuel, List.getElem?_eq_getElem hu]
    cases hnd : nodes[u] with
    | sink _ => rfl
    | branch v _ _ =>
      rw [idxRank_getElem π nodes u hu, hnd] at hrk; have := (π.symm v).isLt; simp [nodeRank] at hrk; omega
  | k + 1, u, hu, x, f₁, f₂, hk, hf₁, hf₂ => by
    have hle := idxRank_le π nodes u
    obtain ⟨f₁', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₁ ≠ 0)
    obtain ⟨f₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f₂ ≠ 0)
    simp only [evalZDDLocalFuel, List.getElem?_eq_getElem hu]
    cases hnd : nodes[u] with
    | sink _ => rfl
    | branch v lo hi =>
      dsimp only; have hc := hwo u hu v lo hi hnd
      rw [idxRank_getElem π nodes u hu, hnd] at hk hf₁ hf₂; simp only [nodeRank] at hk hf₁ hf₂
      cases x v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [evalZDDLocalFuel_eq_of_ge hwo k lo hc.1 x f₁' f₂' (by omega) (by omega) (by omega)]
      · simp only [↓reduceIte]
        rw [evalZDDLocalFuel_eq_of_ge hwo k hi hc.2.1 x f₁' f₂' (by omega) (by omega) (by omega)]

/-- Local ZDD evaluation of a sink vertex returns its Boolean label. -/
theorem evalZDDLocal_sink {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n))
    (u : Nat) (b : Bool) (h : nodes[u]? = some (.sink b)) (x : Fin n → Bool) :
    evalZDDLocal π nodes u x = b := by simp [evalZDDLocal, evalZDDLocalFuel, h]

/-- Full `evalZDDNodeAt` of a sink vertex checks `zerosInRange π r n x && b`. -/
theorem evalZDDNodeAt_sink {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n))
    {r u : Nat} {b : Bool} (h : nodes[u]? = some (.sink b)) (x : Fin n → Bool) :
    evalZDDNodeAt π nodes r u x = (zerosInRange π r n x && b) := by
  have hu : u < nodes.length := by by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  have hnd : nodes[u] = .sink b := by rw [List.getElem?_eq_getElem hu] at h; exact Option.some.inj h
  unfold evalZDDNodeAt; rw [idxRank_getElem π nodes u hu, hnd]
  simp [nodeRank, evalZDDLocal_sink π nodes u b (by rw [List.getElem?_eq_getElem hu, hnd])]

/-- Local ZDD unfolding at an internal branch vertex in a well-ordered table. -/
theorem evalZDDLocal_branch {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) {u : Nat} {v : Fin n} {lo hi : Nat}
    (h : nodes[u]? = some (.branch v lo hi)) (x : Fin n → Bool) :
    evalZDDLocal π nodes u x =
      if x v then evalZDDNodeAt π nodes ((π.symm v).val + 1) hi x
      else evalZDDNodeAt π nodes ((π.symm v).val + 1) lo x := by
  have hu : u < nodes.length := by by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  have hnd : nodes[u] = .branch v lo hi := by rw [List.getElem?_eq_getElem hu] at h; exact Option.some.inj h
  have hc := hwo u hu v lo hi hnd; unfold evalZDDLocal evalZDDNodeAt; simp only [evalZDDLocalFuel, h]
  cases x v
  · simp only [Bool.false_eq_true, ↓reduceIte]; congr 1
    exact evalZDDLocalFuel_eq_of_ge hwo (n - idxRank π nodes lo) lo hc.1 x n (n + 1)
      (Nat.le_refl _) (by omega) (by omega)
  · simp only [↓reduceIte]; congr 1
    exact evalZDDLocalFuel_eq_of_ge hwo (n - idxRank π nodes hi) hi hc.2.1 x n (n + 1)
      (Nat.le_refl _) (by omega) (by omega)

/-- `evalZDDLocal` depends only on variables of rank `≥ idxRank π nodes u`. -/
theorem evalZDDLocal_eq_of_agree_ge_rank {n : Nat} {π : Equiv.Perm (Fin n)}
    {nodes : List (BDDNode n)} (hwo : WellOrderedNodes π nodes) :
    ∀ (k u : Nat) (_hu : u < nodes.length) (x y : Fin n → Bool),
      n - idxRank π nodes u ≤ k → (∀ j : Fin n, idxRank π nodes u ≤ (π.symm j).val → x j = y j) →
      evalZDDLocal π nodes u x = evalZDDLocal π nodes u y
  | 0, u, hu, x, y, hk, _ => by
    have hrk : idxRank π nodes u = n := by have := idxRank_le π nodes u; omega
    cases hnd : nodes[u] with
    | sink b =>
      have hgu : nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
      rw [evalZDDLocal_sink π nodes u b hgu x, evalZDDLocal_sink π nodes u b hgu y]
    | branch v _ _ =>
      rw [idxRank_getElem π nodes u hu, hnd] at hrk; have := (π.symm v).isLt; simp [nodeRank] at hrk; omega
  | k + 1, u, hu, x, y, hk, hagree => by
    cases hnd : nodes[u] with
    | sink b =>
      have hgu : nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
      rw [evalZDDLocal_sink π nodes u b hgu x, evalZDDLocal_sink π nodes u b hgu y]
    | branch v lo hi =>
      have hgu : nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
      have hc := hwo u hu v lo hi hnd
      rw [idxRank_getElem π nodes u hu, hnd] at hk hagree; simp only [nodeRank] at hk hagree
      rw [evalZDDLocal_branch hwo hgu x, evalZDDLocal_branch hwo hgu y, hagree v (Nat.le_refl _)]
      have hzero : ∀ (w : Nat), (π.symm v).val < idxRank π nodes w →
          zerosInRange π ((π.symm v).val + 1) (idxRank π nodes w) x =
          zerosInRange π ((π.symm v).val + 1) (idxRank π nodes w) y := fun w _ => by
        rw [Bool.eq_iff_iff, zerosInRange_eq_true_iff, zerosInRange_eq_true_iff]
        exact ⟨fun hz j h1 h2 => by rw [← hagree j (by omega)]; exact hz j h1 h2,
               fun hz j h1 h2 => by rw [hagree j (by omega)]; exact hz j h1 h2⟩
      cases y v
      · simp only [Bool.false_eq_true, ↓reduceIte, evalZDDNodeAt]
        rw [hzero lo hc.2.2.1, evalZDDLocal_eq_of_agree_ge_rank hwo k lo hc.1 x y (by omega)
          (fun j hj => hagree j (Nat.le_trans (Nat.le_of_lt hc.2.2.1) hj))]
      · simp only [↓reduceIte, evalZDDNodeAt]
        rw [hzero hi hc.2.2.2, evalZDDLocal_eq_of_agree_ge_rank hwo k hi hc.2.1 x y (by omega)
          (fun j hj => hagree j (Nat.le_trans (Nat.le_of_lt hc.2.2.2) hj))]

/-- Appending new nodes preserves `evalZDDLocalFuel` on existing indices. -/
theorem evalZDDLocalFuel_append {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (extra : List (BDDNode n)) (hwo : WellOrderedNodes π nodes) :
    ∀ (fuel u : Nat) (_hu : u < nodes.length) (x : Fin n → Bool),
      evalZDDLocalFuel π (nodes ++ extra) fuel u x = evalZDDLocalFuel π nodes fuel u x
  | 0, _, _, _ => rfl
  | fuel + 1, u, hu, x => by
    simp only [evalZDDLocalFuel, List.getElem?_append_left hu, List.getElem?_eq_getElem hu]
    cases hnd : nodes[u] with
    | sink _ => rfl
    | branch v lo hi =>
      dsimp only; have hc := hwo u hu v lo hi hnd
      rw [idxRank_append_of_lt π nodes extra hc.1, idxRank_append_of_lt π nodes extra hc.2.1]
      cases x v
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [evalZDDLocalFuel_append extra hwo fuel lo hc.1 x]
      · simp only [↓reduceIte]; rw [evalZDDLocalFuel_append extra hwo fuel hi hc.2.1 x]

/-- Appending new nodes preserves `evalZDDNodeAt` on existing indices. -/
theorem evalZDDNodeAt_append {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (extra : List (BDDNode n)) (hwo : WellOrderedNodes π nodes) {r u : Nat}
    (hu : u < nodes.length) (x : Fin n → Bool) :
    evalZDDNodeAt π (nodes ++ extra) r u x = evalZDDNodeAt π nodes r u x := by
  unfold evalZDDNodeAt evalZDDLocal
  rw [idxRank_append_of_lt π nodes extra hu, evalZDDLocalFuel_append extra hwo (n + 1) u hu x]

/-- `evalZDD π (ZDD.const n false) x = false`. -/
@[simp] theorem evalZDD_const_false {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    evalZDD π (ZDD.const n false) x = false := by
  simp [evalZDD, evalZDDNodeAt, evalZDDLocal, evalZDDLocalFuel, ZDD.const]

/-- `evalZDD π (ZDD.const n true) x = true` iff `x` is the all-false assignment (empty set `∅`). -/
theorem evalZDD_const_true_iff {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    evalZDD π (ZDD.const n true) x = true ↔ ∀ j : Fin n, x j = false := by
  unfold evalZDD evalZDDNode ZDD.const
  rw [evalZDDNodeAt_sink π [.sink true] (r := 0) (u := 0) (b := true) rfl x]
  simp only [Bool.and_true, zerosInRange_eq_true_iff]
  exact ⟨fun h j => h j (Nat.zero_le _) (π.symm j).isLt, fun h j _ _ => h j⟩

/-- `evalZDD π (ZDD.singleton n v) x = true` iff `x = fun j => decide (j = v)` (`{{v}}`). -/
theorem evalZDD_singleton_iff {n : Nat} (π : Equiv.Perm (Fin n)) (v : Fin n) (x : Fin n → Bool) :
    evalZDD π (ZDD.singleton n v) x = true ↔ x v = true ∧ ∀ j : Fin n, j ≠ v → x j = false := by
  have hwo := (wellOrderedZDD_singleton π v).nodes_wo
  have hget : (ZDD.singleton n v).nodes[2]? = some (.branch v 0 1) := rfl
  have hrk : idxRank π (ZDD.singleton n v).nodes 2 = (π.symm v).val := by simp [ZDD.singleton, idxRank, nodeRank]
  unfold evalZDD evalZDDNode evalZDDNodeAt
  rw [show (ZDD.singleton n v).root = 2 from rfl, hrk, evalZDDLocal_branch hwo hget x]
  cases hxv : x v
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [evalZDDNodeAt_sink π _ (b := false) rfl x]; simp
  · simp only [↓reduceIte]; rw [evalZDDNodeAt_sink π _ (b := true) rfl x]
    simp only [Bool.and_true, Bool.and_eq_true, zerosInRange_eq_true_iff, true_and]; constructor
    · rintro ⟨hlo, hhi⟩ j hne
      rcases Nat.lt_or_gt_of_ne (fun heq => hne (π.symm.injective (Fin.ext heq))) with hlt | hgt
      exacts [hlo j (Nat.zero_le _) hlt, hhi j hgt (π.symm j).isLt]
    · intro h
      exact ⟨fun j _ hlt => h j (fun heq => by subst heq; omega),
        fun j hgt _ => h j (fun heq => by subst heq; omega)⟩

/-- Unfolding `evalZDDNode` (`evalZDDNodeAt π nodes 0`) at a branch vertex `u`. -/
theorem evalZDDNode_branch_cases {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) {u : Nat} (hu : u < nodes.length) {v : Fin n} {lo hi : Nat}
    (hnd : nodes[u] = .branch v lo hi) (x : Fin n → Bool) :
    (x v = false → evalZDDNode π nodes u x = evalZDDNode π nodes lo x) ∧
    (x v = true → evalZDDNode π nodes u x =
      (zerosInRange π 0 (π.symm v).val x && evalZDDNode π nodes hi (Function.update x v false))) := by
  have hc := hwo u hu v lo hi hnd
  have hgu : nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
  have hrk : idxRank π nodes u = (π.symm v).val := by rw [idxRank_getElem π nodes u hu, hnd]; rfl
  constructor
  · intro hxv; unfold evalZDDNode evalZDDNodeAt; rw [hrk, evalZDDLocal_branch hwo hgu x, hxv]
    simp only [Bool.false_eq_true, ↓reduceIte, evalZDDNodeAt]
    have hstep : zerosInRange π (π.symm v).val ((π.symm v).val + 1) x = true := by
      rw [zerosInRange_succ π (π.symm v).isLt x]; simpa using hxv
    rw [zerosInRange_split π (Nat.zero_le _) (hc.2.2.1 : (π.symm v).val + 1 ≤ idxRank π nodes lo) x,
      zerosInRange_split π (Nat.zero_le _) (Nat.le_add_right _ 1) x, hstep, Bool.and_true, Bool.and_assoc]
  · intro hxv; unfold evalZDDNode evalZDDNodeAt; rw [hrk, evalZDDLocal_branch hwo hgu x, hxv]
    simp only [↓reduceIte, evalZDDNodeAt]
    have hagree_ne : ∀ r1 r2, (π.symm v).val < r1 ∨ r2 ≤ (π.symm v).val →
        zerosInRange π r1 r2 x = zerosInRange π r1 r2 (Function.update x v false) := fun r1 r2 hdisj => by
      rw [Bool.eq_iff_iff, zerosInRange_eq_true_iff, zerosInRange_eq_true_iff]
      refine ⟨fun hz j h1 h2 => ?_, fun hz j h1 h2 => ?_⟩
      · have hne : j ≠ v := fun heq => by subst heq; omega
        rw [Function.update_of_ne hne]; exact hz j h1 h2
      · have hne : j ≠ v := fun heq => by subst heq; omega
        have := hz j h1 h2; rwa [Function.update_of_ne hne] at this
    have hzero_hi := hagree_ne ((π.symm v).val + 1) (idxRank π nodes hi) (Or.inl (Nat.lt_succ_self _))
    have hz0 := (hagree_ne 0 (π.symm v).val (Or.inr (Nat.le_refl _))).symm
    have hev_hi : evalZDDLocal π nodes hi x = evalZDDLocal π nodes hi (Function.update x v false) :=
      evalZDDLocal_eq_of_agree_ge_rank hwo (n - idxRank π nodes hi) hi hc.2.1
        x (Function.update x v false) (Nat.le_refl _) (fun j hj =>
          (Function.update_of_ne (fun heq => by subst heq; omega) false x).symm)
    have hzv : zerosInRange π (π.symm v).val ((π.symm v).val + 1) (Function.update x v false) = true := by
      rw [zerosInRange_succ π (π.symm v).isLt]; simp
    have hsplit : zerosInRange π 0 (idxRank π nodes hi) (Function.update x v false) =
        (zerosInRange π 0 (π.symm v).val x &&
         zerosInRange π ((π.symm v).val + 1) (idxRank π nodes hi) (Function.update x v false)) := by
      rw [zerosInRange_split π (Nat.zero_le (π.symm v).val) (Nat.le_of_lt hc.2.2.2) (Function.update x v false),
        ← hz0, zerosInRange_split π (Nat.le_add_right _ 1) hc.2.2.2 (Function.update x v false),
        hzv, Bool.true_and]
    rw [hzero_hi, hev_hi, hsplit]; cases zerosInRange π 0 (π.symm v).val x <;> simp

/-- Appending new nodes preserves `evalZDDNode` on existing indices. -/
theorem evalZDDNode_append {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (extra : List (BDDNode n)) (hwo : WellOrderedNodes π nodes) {u : Nat} (hu : u < nodes.length) (x : Fin n → Bool) :
    evalZDDNode π (nodes ++ extra) u x = evalZDDNode π nodes u x := evalZDDNodeAt_append extra hwo hu x

/-- If `evalZDDNode π nodes u x = true`, every variable of rank `< idxRank π nodes u` is `false`. -/
theorem eq_false_of_evalZDDNode_eq_true {n : Nat} {π : Equiv.Perm (Fin n)}
    {nodes : List (BDDNode n)} {u : Nat} {x : Fin n → Bool}
    (hx : evalZDDNode π nodes u x = true) {j : Fin n} (hj : (π.symm j).val < idxRank π nodes u) : x j = false := by
  unfold evalZDDNode evalZDDNodeAt at hx; rw [Bool.and_eq_true, zerosInRange_eq_true_iff] at hx
  exact hx.1 j (Nat.zero_le _) hj

/-- Evaluating `evalZDDNode` on `Function.update x v false` at a branch node testing `v` equals
evaluating `lo` on `Function.update x v false`. -/
theorem evalZDDNode_branch_update_false {n : Nat} {π : Equiv.Perm (Fin n)}
    {nodes : List (BDDNode n)} (hwo : WellOrderedNodes π nodes) {u : Nat} (hu : u < nodes.length)
    {v : Fin n} {lo hi : Nat} (hnd : nodes[u] = .branch v lo hi) (x : Fin n → Bool) :
    evalZDDNode π nodes u (Function.update x v false) = evalZDDNode π nodes lo (Function.update x v false) :=
  (evalZDDNode_branch_cases hwo hu hnd (Function.update x v false)).1 (by simp)

/-- Evaluating `evalZDDNode` on `Function.update x v true` at a branch node testing `v` equals
evaluating `hi` on `Function.update x v false`, assuming variables of rank `< rank v` vanish. -/
theorem evalZDDNode_branch_update_true {n : Nat} {π : Equiv.Perm (Fin n)}
    {nodes : List (BDDNode n)} (hwo : WellOrderedNodes π nodes) {u : Nat} (hu : u < nodes.length)
    {v : Fin n} {lo hi : Nat} (hnd : nodes[u] = .branch v lo hi) (x : Fin n → Bool)
    (hz : zerosInRange π 0 (π.symm v).val x = true) :
    evalZDDNode π nodes u (Function.update x v true) = evalZDDNode π nodes hi (Function.update x v false) := by
  have h1 := (evalZDDNode_branch_cases hwo hu hnd (Function.update x v true)).2 (by simp)
  have hz' : zerosInRange π 0 (π.symm v).val (Function.update x v true) = true := by
    rw [zerosInRange_eq_true_iff] at hz ⊢; intro j hlo hhi
    rw [Function.update_of_ne (fun heq => by subst heq; omega)]; exact hz j hlo hhi
  rw [hz', Bool.true_and, Function.update_idem] at h1; exact h1

/-- **ZDD Zero-Suppression Rule:** no internal node has `.sink false` as its `hi` child. -/
def NoZeroSuppressed {n : Nat} (nodes : List (BDDNode n)) : Prop :=
  ∀ (u : Nat) (hu : u < nodes.length) (v : Fin n) (lo hi : Nat),
    nodes[u] = .branch v lo hi → nodes[hi]? ≠ some (.sink false)

/-- A **Reduced ZDD (`IsReducedZDD`)** under variable ordering `π`: well-ordered, all nodes
reachable from `root`, no zero-suppressed (`hi = ⊥`) branches, and maximal sharing (`NoDuplicate`). -/
structure IsReducedZDD {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) : Prop where
  -- Strict `π`-ordering and in-bounds root.
  wellOrdered : WellOrderedZDD π G
  -- Every node in the table is reachable from `G.root`.
  allReachable : AllReachable G.toOBDD
  -- Zero-suppression rule: no internal node has `.sink false` as its `hi`-child.
  noZeroSuppressed : NoZeroSuppressed G.nodes
  -- Merging rule: all table entries are pairwise distinct.
  noDuplicate : NoDuplicate G.nodes

/-- Executable Boolean check for `NoZeroSuppressed nodes`. -/
def noZeroSuppressedBool {n : Nat} (nodes : List (BDDNode n)) : Bool :=
  nodes.all fun | .sink _ => true | .branch _ _ hi => match nodes[hi]? with | some (.sink false) => false | _ => true

/-- `noZeroSuppressedBool nodes = true ↔ NoZeroSuppressed nodes`. -/
theorem noZeroSuppressedBool_iff {n : Nat} (nodes : List (BDDNode n)) :
    noZeroSuppressedBool nodes = true ↔ NoZeroSuppressed nodes := by
  unfold noZeroSuppressedBool NoZeroSuppressed; rw [List.all_eq_true]; constructor
  · intro h u hu v lo hi hnd hsink
    have hstep := h nodes[u] (List.getElem_mem hu); rw [hnd] at hstep; dsimp only at hstep
    rw [hsink] at hstep; cases hstep
  · intro h nd hmem; obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hmem
    cases hnd : nodes[u] with
    | sink _ => rfl
    | branch v lo hi =>
      dsimp only; cases hhi : nodes[hi]? with
      | none => simp
      | some nd2 =>
        cases nd2 with
        | sink b => cases b <;> [exact absurd hhi (h u hu v lo hi hnd); simp]
        | branch _ _ _ => simp

/-- Executable Boolean check for `IsReducedZDD π G`. -/
def isReducedZDDBool {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) : Bool :=
  wellOrderedZDDBool π G && allReachableBool G.toOBDD && noZeroSuppressedBool G.nodes && noDuplicateBool G.nodes

/-- `isReducedZDDBool π G = true ↔ IsReducedZDD π G`. -/
theorem isReducedZDDBool_iff {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) :
    isReducedZDDBool π G = true ↔ IsReducedZDD π G := by
  unfold isReducedZDDBool; simp only [Bool.and_eq_true]; constructor
  · rintro ⟨⟨⟨hwo, har⟩, hnz⟩, hnd⟩; have hwo' := (wellOrderedZDDBool_iff π G).mp hwo
    exact ⟨hwo', (allReachableBool_iff hwo').mp har,
      (noZeroSuppressedBool_iff G.nodes).mp hnz, (noDuplicateBool_iff G.nodes).mp hnd⟩
  · intro h
    exact ⟨⟨⟨(wellOrderedZDDBool_iff π G).mpr h.wellOrdered, (allReachableBool_iff h.wellOrdered).mpr h.allReachable⟩,
      (noZeroSuppressedBool_iff G.nodes).mpr h.noZeroSuppressed⟩, (noDuplicateBool_iff G.nodes).mpr h.noDuplicate⟩

/-- `ZDD.const n b` is reduced under every ordering `π`. -/
theorem isReducedZDD_const {n : Nat} (π : Equiv.Perm (Fin n)) (b : Bool) : IsReducedZDD π (ZDD.const n b) where
  wellOrdered := (isReduced_const π b).wellOrdered; allReachable := (isReduced_const π b).allReachable
  noZeroSuppressed := fun u hu _ _ _ hnd => by
    have : u = 0 := by simp [ZDD.const] at hu; omega
    subst this; simp [ZDD.const] at hnd
  noDuplicate := (isReduced_const π b).noDuplicate

/-- `ZDD.singleton n v` is reduced under every ordering `π`. -/
theorem isReducedZDD_singleton {n : Nat} (π : Equiv.Perm (Fin n)) (v : Fin n) : IsReducedZDD π (ZDD.singleton n v) where
  wellOrdered := (isReduced_var π v).wellOrdered; allReachable := (isReduced_var π v).allReachable
  noZeroSuppressed := fun u hu _ _ _ hnd => by
    have : u < 3 := by simpa [ZDD.singleton] using hu
    match u with
    | 0 | 1 => simp [ZDD.singleton] at hnd
    | 2 => simp [ZDD.singleton] at hnd; rcases hnd with ⟨_, _, rfl⟩; simp [ZDD.singleton]
    | _ + 3 => omega
  noDuplicate := (isReduced_var π v).noDuplicate

private theorem function_update_false_eq {α : Type*} [DecidableEq α] {x : α → Bool} {v : α}
    (hx : x v = false) : Function.update x v false = x := funext fun j => by
  by_cases hj : j = v
  · rw [hj, Function.update_self, hx]
  · exact Function.update_of_ne hj false x

private theorem evalZDDNode_false_of_lt_rank {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    {u : Nat} {v : Fin n} (hr : (π.symm v).val < idxRank π nodes u) {x : Fin n → Bool}
    (hxv : x v = true) : evalZDDNode π nodes u x = false := by
  by_contra hne; have hff := eq_false_of_evalZDDNode_eq_true (Bool.eq_true_of_not_eq_false hne) hr
  rw [hff] at hxv; cases hxv

private theorem evalZDDNode_false_of_not_zeros {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    {u r : Nat} (hr : r < idxRank π nodes u) {x : Fin n → Bool}
    (hz : zerosInRange π 0 r x = false) : evalZDDNode π nodes u x = false := by
  by_contra hne
  have hzt : zerosInRange π 0 r x = true := (zerosInRange_eq_true_iff π 0 r x).mpr fun j _ hj =>
    eq_false_of_evalZDDNode_eq_true (Bool.eq_true_of_not_eq_false hne) (Nat.lt_trans hj hr)
  rw [hzt] at hz; cases hz

private theorem exists_sat_sink_true {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n))
    {u : Nat} (hgu : nodes[u]? = some (.sink true)) :
    ∃ x : Fin n → Bool, evalZDDNode π nodes u x = true :=
  ⟨fun _ => false, by unfold evalZDDNode; rw [evalZDDNodeAt_sink π nodes hgu]; simp [zerosInRange_eq_true_iff]⟩

/-- Every vertex in a well-ordered, zero-suppression-free table that is not `.sink false`
represents a non-empty family (`∃ x, evalZDDNode π nodes u x = true`). -/
theorem exists_sat_of_ne_sink_false {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) (hnz : NoZeroSuppressed nodes) :
    ∀ (k u : Nat) (_hu : u < nodes.length),
      n - idxRank π nodes u ≤ k → nodes[u]? ≠ some (.sink false) →
      ∃ x : Fin n → Bool, evalZDDNode π nodes u x = true
  | 0, u, hu, hk, hne => by
    have hle := idxRank_le π nodes u; have hrk : idxRank π nodes u = n := by omega
    cases hnd : nodes[u] with
    | sink b =>
      cases b
      · exact absurd (by rw [List.getElem?_eq_getElem hu, hnd]) hne
      · exact exists_sat_sink_true π nodes (by rw [List.getElem?_eq_getElem hu, hnd])
    | branch v _ _ =>
      rw [idxRank_getElem π nodes u hu, hnd] at hrk
      have hv := (π.symm v).isLt; simp [nodeRank] at hrk; omega
  | k + 1, u, hu, hk, hne => by
    cases hnd : nodes[u] with
    | sink b =>
      cases b
      · exact absurd (by rw [List.getElem?_eq_getElem hu, hnd]) hne
      · exact exists_sat_sink_true π nodes (by rw [List.getElem?_eq_getElem hu, hnd])
    | branch v lo hi =>
      have hc := hwo u hu v lo hi hnd
      rw [idxRank_getElem π nodes u hu, hnd] at hk; simp only [nodeRank] at hk
      obtain ⟨x, hx⟩ := exists_sat_of_ne_sink_false hwo hnz k hi hc.2.1 (by omega) (hnz u hu v lo hi hnd)
      have hx_zeros : zerosInRange π 0 (π.symm v).val x = true :=
        (zerosInRange_eq_true_iff π 0 _ x).mpr fun j _ hlt =>
          eq_false_of_evalZDDNode_eq_true hx (Nat.lt_trans hlt hc.2.2.2)
      refine ⟨Function.update x v true, ?_⟩
      rw [evalZDDNode_branch_update_true hwo hu hnd x hx_zeros,
        function_update_false_eq (eq_false_of_evalZDDNode_eq_true hx hc.2.2.2)]
      exact hx

/-- Helper: if two well-ordered, zero-suppression-free ZDD nodes satisfy `evalZDDNode` equality,
they must have the exact same `idxRank`. -/
theorem idxRank_eq_of_evalZDDNode_eq {n : Nat} {π : Equiv.Perm (Fin n)}
    {nodes₁ nodes₂ : List (BDDNode n)}
    (hwo₁ : WellOrderedNodes π nodes₁) (hnz₁ : NoZeroSuppressed nodes₁)
    (hwo₂ : WellOrderedNodes π nodes₂) (hnz₂ : NoZeroSuppressed nodes₂)
    {u₁ u₂ : Nat} (hu₁ : u₁ < nodes₁.length) (hu₂ : u₂ < nodes₂.length)
    (hev : evalZDDNode π nodes₁ u₁ = evalZDDNode π nodes₂ u₂) :
    idxRank π nodes₁ u₁ = idxRank π nodes₂ u₂ := by
  have hnot_lt : ∀ {na nb : List (BDDNode n)} (hwoa : WellOrderedNodes π na) (hnza : NoZeroSuppressed na)
      {a b : Nat} (_ha : a < na.length) (hlt : idxRank π na a < idxRank π nb b)
      (heq : evalZDDNode π na a = evalZDDNode π nb b), False := by
    intro na nb hwoa hnza a b ha hlt heq
    cases hna : na[a] with
    | sink _ =>
      rw [idxRank_getElem π na a ha, hna] at hlt; have := idxRank_le π nb b; simp [nodeRank] at hlt; omega
    | branch v lo hi =>
      have hca := hwoa a ha v lo hi hna
      obtain ⟨y, hy⟩ := exists_sat_of_ne_sink_false hwoa hnza n hi hca.2.1 (by omega) (hnza a ha v lo hi hna)
      have hy_zeros : zerosInRange π 0 (π.symm v).val y = true :=
        (zerosInRange_eq_true_iff π 0 _ y).mpr fun j _ hj =>
          eq_false_of_evalZDDNode_eq_true hy (Nat.lt_trans hj hca.2.2.2)
      have hyb : evalZDDNode π nb b (Function.update y v true) = true := by
        rw [← heq, evalZDDNode_branch_update_true hwoa ha hna y hy_zeros,
          function_update_false_eq (eq_false_of_evalZDDNode_eq_true hy hca.2.2.2)]
        exact hy
      have hrkv : (π.symm v).val < idxRank π nb b := by rw [idxRank_getElem π na a ha, hna] at hlt; exact hlt
      have hfalse := eq_false_of_evalZDDNode_eq_true hyb hrkv; simp at hfalse
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hnot_lt hwo₁ hnz₁ hu₁ hlt hev
  · exact hnot_lt hwo₂ hnz₂ hu₂ hgt hev.symm

/-- Two vertices in possibly different reduced ZDD tables representing the same family have the
exact same node kind, tested variable, and child semantics. -/
theorem reducedZDD_match_node {n : Nat} {π : Equiv.Perm (Fin n)}
    {nodes₁ nodes₂ : List (BDDNode n)}
    (hwo₁ : WellOrderedNodes π nodes₁) (hnz₁ : NoZeroSuppressed nodes₁)
    (hwo₂ : WellOrderedNodes π nodes₂) (hnz₂ : NoZeroSuppressed nodes₂)
    {u₁ u₂ : Nat} (hu₁ : u₁ < nodes₁.length) (hu₂ : u₂ < nodes₂.length)
    (hev : evalZDDNode π nodes₁ u₁ = evalZDDNode π nodes₂ u₂) :
    (∀ b, nodes₁[u₁] = .sink b → nodes₂[u₂] = .sink b) ∧
    (∀ v₁ lo₁ hi₁, nodes₁[u₁] = .branch v₁ lo₁ hi₁ →
      ∃ lo₂ hi₂, nodes₂[u₂] = .branch v₁ lo₂ hi₂ ∧
        evalZDDNode π nodes₁ lo₁ = evalZDDNode π nodes₂ lo₂ ∧
        evalZDDNode π nodes₁ hi₁ = evalZDDNode π nodes₂ hi₂) := by
  have hrk := idxRank_eq_of_evalZDDNode_eq hwo₁ hnz₁ hwo₂ hnz₂ hu₁ hu₂ hev
  constructor
  · intro b hnd₁
    have hgu₁ : nodes₁[u₁]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu₁, hnd₁]
    cases hnd₂ : nodes₂[u₂] with
    | sink b₂ =>
      have hgu₂ : nodes₂[u₂]? = some (.sink b₂) := by rw [List.getElem?_eq_getElem hu₂, hnd₂]
      have hx := congrFun hev (fun _ => false)
      have hz0 : zerosInRange π 0 n (fun _ => false) = true := (zerosInRange_eq_true_iff π 0 n _).mpr fun _ _ _ => rfl
      unfold evalZDDNode at hx; rw [evalZDDNodeAt_sink π nodes₁ hgu₁, evalZDDNodeAt_sink π nodes₂ hgu₂, hz0] at hx
      have hb : b = b₂ := by simpa using hx
      rw [hb]
    | branch v₂ _ _ =>
      rw [idxRank_getElem π nodes₁ u₁ hu₁, idxRank_getElem π nodes₂ u₂ hu₂, hnd₁, hnd₂] at hrk
      have hv := (π.symm v₂).isLt; simp [nodeRank] at hrk; omega
  · intro v₁ lo₁ hi₁ hnd₁
    cases hnd₂ : nodes₂[u₂] with
    | sink _ =>
      rw [idxRank_getElem π nodes₁ u₁ hu₁, idxRank_getElem π nodes₂ u₂ hu₂, hnd₁, hnd₂] at hrk
      have hv := (π.symm v₁).isLt; simp [nodeRank] at hrk; omega
    | branch v₂ lo₂ hi₂ =>
      have hc₁ := hwo₁ u₁ hu₁ v₁ lo₁ hi₁ hnd₁; have hc₂ := hwo₂ u₂ hu₂ v₂ lo₂ hi₂ hnd₂
      have hv_eq : v₁ = v₂ := by
        rw [idxRank_getElem π nodes₁ u₁ hu₁, idxRank_getElem π nodes₂ u₂ hu₂, hnd₁, hnd₂] at hrk
        exact π.symm.injective (Fin.ext (by simpa [nodeRank] using hrk))
      subst hv_eq; refine ⟨lo₂, hi₂, rfl, funext fun x => ?_, funext fun x => ?_⟩
      · by_cases hxv : x v₁ = false
        · rw [← (evalZDDNode_branch_cases hwo₁ hu₁ hnd₁ x).1 hxv,
            ← (evalZDDNode_branch_cases hwo₂ hu₂ hnd₂ x).1 hxv, hev]
        · have hxv' := Bool.eq_true_of_not_eq_false hxv
          rw [evalZDDNode_false_of_lt_rank hc₁.2.2.1 hxv', evalZDDNode_false_of_lt_rank hc₂.2.2.1 hxv']
      · by_cases hz0 : zerosInRange π 0 (π.symm v₁).val x = false
        · rw [evalZDDNode_false_of_not_zeros hc₁.2.2.2 hz0, evalZDDNode_false_of_not_zeros hc₂.2.2.2 hz0]
        · have hz := Bool.eq_true_of_not_eq_false hz0
          by_cases hxv : x v₁ = false
          · have h1 := evalZDDNode_branch_update_true hwo₁ hu₁ hnd₁ x hz
            have h2 := evalZDDNode_branch_update_true hwo₂ hu₂ hnd₂ x hz
            rw [function_update_false_eq hxv] at h1 h2; rw [← h1, ← h2, hev]
          · have hxv' := Bool.eq_true_of_not_eq_false hxv
            rw [evalZDDNode_false_of_lt_rank hc₁.2.2.2 hxv', evalZDDNode_false_of_lt_rank hc₂.2.2.2 hxv']

/-- In a reduced ZDD table (`WellOrderedNodes`, `NoZeroSuppressed`, `NoDuplicate`), distinct vertices
compute distinct `evalZDDNode` functions. -/
theorem reducedZDD_evalNode_inj_aux {n : Nat} {π : Equiv.Perm (Fin n)}
    {nodes : List (BDDNode n)} (hwo : WellOrderedNodes π nodes) (hnz : NoZeroSuppressed nodes)
    (hndup : NoDuplicate nodes) :
    ∀ (k u w : Nat) (_hu : u < nodes.length) (_hw : w < nodes.length),
      n - idxRank π nodes u ≤ k → evalZDDNode π nodes u = evalZDDNode π nodes w → u = w
  | 0, u, w, hu, hw, hk, hev => by
    have hmatch := reducedZDD_match_node hwo hnz hwo hnz hu hw hev
    have hle := idxRank_le π nodes u; have hrk : idxRank π nodes u = n := by omega
    cases hnu : nodes[u] with
    | sink b => exact hndup u w hu hw (by rw [hnu, hmatch.1 b hnu])
    | branch v _ _ =>
      rw [idxRank_getElem π nodes u hu, hnu] at hrk; have hv := (π.symm v).isLt; simp [nodeRank] at hrk; omega
  | k + 1, u, w, hu, hw, hk, hev => by
    have hmatch := reducedZDD_match_node hwo hnz hwo hnz hu hw hev
    cases hnu : nodes[u] with
    | sink b => exact hndup u w hu hw (by rw [hnu, hmatch.1 b hnu])
    | branch v lo₁ hi₁ =>
      have hc₁ := hwo u hu v lo₁ hi₁ hnu
      obtain ⟨lo₂, hi₂, hnw, hlo_ev, hhi_ev⟩ := hmatch.2 v lo₁ hi₁ hnu
      have hc₂ := hwo w hw v lo₂ hi₂ hnw
      rw [idxRank_getElem π nodes u hu, hnu] at hk; simp only [nodeRank] at hk
      have hlo_eq := reducedZDD_evalNode_inj_aux hwo hnz hndup k lo₁ lo₂ hc₁.1 hc₂.1 (by omega) hlo_ev
      have hhi_eq := reducedZDD_evalNode_inj_aux hwo hnz hndup k hi₁ hi₂ hc₁.2.1 hc₂.2.1 (by omega) hhi_ev
      subst hlo_eq hhi_eq; exact hndup u w hu hw (by rw [hnu, hnw])

/-- Shared-table ZDD equivalence: in any reduced ZDD table, two vertices represent the same
family iff they are the exact same index. -/
theorem rzdd_shared_equiv_iff_root_eq {n : Nat} {π : Equiv.Perm (Fin n)}
    {nodes : List (BDDNode n)} (hwo : WellOrderedNodes π nodes) (hnz : NoZeroSuppressed nodes)
    (hndup : NoDuplicate nodes) {u w : Nat} (hu : u < nodes.length) (hw : w < nodes.length) :
    evalZDDNode π nodes u = evalZDDNode π nodes w ↔ u = w :=
  ⟨fun h => reducedZDD_evalNode_inj_aux hwo hnz hndup n u w hu hw (by omega) h, fun h => by subst h; rfl⟩

/-- Any vertex reachable from the root of a reduced ZDD `G₁` has a semantically equivalent vertex
in any semantically equivalent reduced ZDD `G₂`. -/
theorem exists_equiv_zdd_node_of_reachable {n : Nat} {π : Equiv.Perm (Fin n)} {G₁ G₂ : ZDD n}
    (h₁ : IsReducedZDD π G₁) (h₂ : IsReducedZDD π G₂) (hev : evalZDD π G₁ = evalZDD π G₂)
    {u₁ : Nat} (hreach : Reachable G₁.nodes G₁.root u₁) :
    ∃ (u₂ : Nat) (_hu₂ : u₂ < G₂.size), evalZDDNode π G₁.nodes u₁ = evalZDDNode π G₂.nodes u₂ := by
  induction hreach with
  | refl => exact ⟨G₂.root, h₂.wellOrdered.root_lt, hev⟩
  | @tail b c hrb hbc ih =>
    obtain ⟨b₂, hb₂, hbev⟩ := ih
    have hb_lt := (reachable_lt_and_rank_le h₁.wellOrdered.nodes_wo h₁.wellOrdered.root_lt hrb).1
    have hmatch := reducedZDD_match_node h₁.wellOrdered.nodes_wo h₁.noZeroSuppressed
      h₂.wellOrdered.nodes_wo h₂.noZeroSuppressed hb_lt hb₂ hbev
    cases hbc with
    | lo hget =>
      rename_i v hi; change G₁.nodes[b]? = some (.branch v c hi) at hget
      have hnd : G₁.nodes[b] = .branch v c hi := by
        rw [List.getElem?_eq_getElem hb_lt] at hget; exact Option.some.inj hget
      obtain ⟨lo₂, _, hnd₂, hlo_ev, _⟩ := hmatch.2 v c hi hnd
      exact ⟨lo₂, (h₂.wellOrdered.nodes_wo b₂ hb₂ v lo₂ _ hnd₂).1, hlo_ev⟩
    | hi hget =>
      rename_i v lo; change G₁.nodes[b]? = some (.branch v lo c) at hget
      have hnd : G₁.nodes[b] = .branch v lo c := by
        rw [List.getElem?_eq_getElem hb_lt] at hget; exact Option.some.inj hget
      obtain ⟨_, hi₂, hnd₂, _, hhi_ev⟩ := hmatch.2 v lo c hnd
      exact ⟨hi₂, (h₂.wellOrdered.nodes_wo b₂ hb₂ v _ hi₂ hnd₂).2.1, hhi_ev⟩

/-- Any rooted labeled DAG isomorphism between well-ordered ZDDs preserves `evalZDDNode`. -/
theorem isGraphIso_evalZDDNode {n : Nat} {π : Equiv.Perm (Fin n)} {G₁ G₂ : ZDD n}
    (hwo₁ : WellOrderedZDD π G₁) (hwo₂ : WellOrderedZDD π G₂)
    {φ : Fin G₁.size ≃ Fin G₂.size} (hiso : IsGraphIso G₁.toOBDD G₂.toOBDD φ) :
    ∀ (k : Nat) (u : Fin G₁.size) (x : Fin n → Bool),
      n - idxRank π G₁.nodes u.val ≤ k → evalZDDNode π G₂.nodes (φ u).val x = evalZDDNode π G₁.nodes u.val x
  | 0, u, x, hk => by
    have hu : u.val < G₁.nodes.length := u.isLt
    have hφu : (φ u).val < G₂.nodes.length := (φ u).isLt
    have hle := idxRank_le π G₁.nodes u.val; have hrk : idxRank π G₁.nodes u.val = n := by omega
    cases hnd : G₁.nodes[u.val]'hu with
    | sink b =>
      have h₂ : G₂.nodes[(φ u).val] = .sink b := hiso.map_sink u b hnd
      unfold evalZDDNode
      rw [evalZDDNodeAt_sink π _ (by rw [List.getElem?_eq_getElem hφu, h₂]),
        evalZDDNodeAt_sink π _ (by rw [List.getElem?_eq_getElem hu, hnd])]
    | branch v _ _ =>
      rw [idxRank_getElem π G₁.nodes u.val hu, hnd] at hrk; have hv := (π.symm v).isLt; simp [nodeRank] at hrk; omega
  | k + 1, u, x, hk => by
    have hu : u.val < G₁.nodes.length := u.isLt
    have hφu : (φ u).val < G₂.nodes.length := (φ u).isLt
    cases hnd : G₁.nodes[u.val]'hu with
    | sink b =>
      have h₂ : G₂.nodes[(φ u).val] = .sink b := hiso.map_sink u b hnd
      unfold evalZDDNode
      rw [evalZDDNodeAt_sink π _ (by rw [List.getElem?_eq_getElem hφu, h₂]),
        evalZDDNodeAt_sink π _ (by rw [List.getElem?_eq_getElem hu, hnd])]
    | branch v lo hi =>
      have hc := hwo₁.nodes_wo u.val hu v lo hi hnd; dsimp only [ZDD.toOBDD] at hc
      have h₂ := hiso.map_branch u v lo hi hc.1 hc.2.1 hnd
      have hru : idxRank π G₁.nodes u.val = (π.symm v).val := by rw [idxRank_getElem π G₁.nodes u.val hu, hnd]; rfl
      rw [hru] at hk
      by_cases hxv : x v = false
      · rw [(evalZDDNode_branch_cases hwo₁.nodes_wo hu hnd x).1 hxv,
          (evalZDDNode_branch_cases hwo₂.nodes_wo hφu h₂ x).1 hxv]
        exact isGraphIso_evalZDDNode hwo₁ hwo₂ hiso k ⟨lo, hc.1⟩ x (by have := hc.2.2.1; simp only; omega)
      · have hxv' := Bool.eq_true_of_not_eq_false hxv
        rw [(evalZDDNode_branch_cases hwo₁.nodes_wo hu hnd x).2 hxv',
          (evalZDDNode_branch_cases hwo₂.nodes_wo hφu h₂ x).2 hxv']
        congr 1
        exact isGraphIso_evalZDDNode hwo₁ hwo₂ hiso k ⟨hi, hc.2.1⟩ (Function.update x v false)
          (by have := hc.2.2.2; simp only; omega)

/-- **ZDD Canonicity Theorem (`nakamura24_zdd_canonicity`, Minato 1993):**
Two Reduced ZDDs `G₁`, `G₂` under the same variable ordering `π` represent the same family of sets
iff there is a **unique** rooted labeled DAG isomorphism `φ : Fin G₁.size ≃ Fin G₂.size`. -/
theorem nakamura24_zdd_canonicity {n : Nat} {π : Equiv.Perm (Fin n)} {G₁ G₂ : ZDD n}
    (h₁ : IsReducedZDD π G₁) (h₂ : IsReducedZDD π G₂) :
    evalZDD π G₁ = evalZDD π G₂ ↔ ∃! φ : Fin G₁.size ≃ Fin G₂.size, IsGraphIso G₁.toOBDD G₂.toOBDD φ := by
  constructor
  · intro hev
    have hfwd : ∀ u₁ : Fin G₁.size, ∃ u₂ : Fin G₂.size,
        evalZDDNode π G₁.nodes u₁.val = evalZDDNode π G₂.nodes u₂.val := fun u₁ => by
      obtain ⟨u₂, hu₂, heq⟩ := exists_equiv_zdd_node_of_reachable h₁ h₂ hev (h₁.allReachable u₁.val u₁.isLt)
      exact ⟨⟨u₂, hu₂⟩, heq⟩
    have hbwd : ∀ u₂ : Fin G₂.size, ∃ u₁ : Fin G₁.size,
        evalZDDNode π G₂.nodes u₂.val = evalZDDNode π G₁.nodes u₁.val := fun u₂ => by
      obtain ⟨u₁, hu₁, heq⟩ := exists_equiv_zdd_node_of_reachable h₂ h₁ hev.symm (h₂.allReachable u₂.val u₂.isLt)
      exact ⟨⟨u₁, hu₁⟩, heq⟩
    choose f hf using hfwd; choose g hg using hbwd
    have hfg : Function.LeftInverse g f := fun u₁ => Fin.ext ((rzdd_shared_equiv_iff_root_eq
      h₁.wellOrdered.nodes_wo h₁.noZeroSuppressed h₁.noDuplicate (g (f u₁)).isLt u₁.isLt).mp
      ((hg (f u₁)).symm.trans (hf u₁).symm))
    have hgf : Function.RightInverse g f := fun u₂ => Fin.ext ((rzdd_shared_equiv_iff_root_eq
      h₂.wellOrdered.nodes_wo h₂.noZeroSuppressed h₂.noDuplicate (f (g u₂)).isLt u₂.isLt).mp
      ((hf (g u₂)).symm.trans (hg u₂).symm))
    let φ : Fin G₁.size ≃ Fin G₂.size := ⟨f, g, hfg, hgf⟩
    have hiso : IsGraphIso G₁.toOBDD G₂.toOBDD φ := by
      refine ⟨fun hroot₁ => (rzdd_shared_equiv_iff_root_eq h₂.wellOrdered.nodes_wo h₂.noZeroSuppressed h₂.noDuplicate
          (φ ⟨G₁.root, hroot₁⟩).isLt h₂.wellOrdered.root_lt).mp ((hf ⟨G₁.root, hroot₁⟩).symm.trans hev),
        fun u b hnd => (reducedZDD_match_node h₁.wellOrdered.nodes_wo h₁.noZeroSuppressed
          h₂.wellOrdered.nodes_wo h₂.noZeroSuppressed u.isLt (φ u).isLt (hf u)).1 b hnd,
        fun (u : Fin G₁.size) v lo hi hlo hhi hnd => ?_⟩
      change G₂.nodes[(φ u).val] = BDDNode.branch v (φ ⟨lo, hlo⟩).val (φ ⟨hi, hhi⟩).val
      obtain ⟨lo₂, hi₂, hnd₂, hlo_ev, hhi_ev⟩ := (reducedZDD_match_node h₁.wellOrdered.nodes_wo h₁.noZeroSuppressed
        h₂.wellOrdered.nodes_wo h₂.noZeroSuppressed u.isLt (φ u).isLt (hf u)).2 v lo hi hnd
      have hc₂ := h₂.wellOrdered.nodes_wo (φ u).val (φ u).isLt v lo₂ hi₂ hnd₂
      have hlo_eq : (φ ⟨lo, hlo⟩).val = lo₂ := (rzdd_shared_equiv_iff_root_eq h₂.wellOrdered.nodes_wo
        h₂.noZeroSuppressed h₂.noDuplicate (φ ⟨lo, hlo⟩).isLt hc₂.1).mp ((hf ⟨lo, hlo⟩).symm.trans hlo_ev)
      have hhi_eq : (φ ⟨hi, hhi⟩).val = hi₂ := (rzdd_shared_equiv_iff_root_eq h₂.wellOrdered.nodes_wo
        h₂.noZeroSuppressed h₂.noDuplicate (φ ⟨hi, hhi⟩).isLt hc₂.2.1).mp ((hf ⟨hi, hhi⟩).symm.trans hhi_ev)
      rw [hlo_eq, hhi_eq]; exact hnd₂
    refine ⟨φ, hiso, fun ψ hψ => Equiv.ext fun u => ?_⟩
    have hψ_ev : evalZDDNode π G₂.nodes (ψ u).val = evalZDDNode π G₁.nodes u.val :=
      funext fun x => isGraphIso_evalZDDNode h₁.wellOrdered h₂.wellOrdered hψ n u x (by omega)
    exact Fin.ext ((rzdd_shared_equiv_iff_root_eq h₂.wellOrdered.nodes_wo h₂.noZeroSuppressed
      h₂.noDuplicate (ψ u).isLt (φ u).isLt).mp (hψ_ev.trans (hf u)))
  · rintro ⟨φ, hiso, _⟩; funext x
    have h := isGraphIso_evalZDDNode h₁.wellOrdered h₂.wellOrdered hiso n
      ⟨G₁.root, h₁.wellOrdered.root_lt⟩ x (by omega)
    have hr : (φ ⟨G₁.root, h₁.wellOrdered.root_lt⟩).val = G₂.root := hiso.map_root h₁.wellOrdered.root_lt
    unfold evalZDD; rw [← hr]; exact h.symm

/-- Canonical ZDD size invariance: any two reduced ZDDs under `π` representing the same family
have the exact same node count. -/
theorem rzdd_size_eq_of_eval_eq {n : Nat} {π : Equiv.Perm (Fin n)} {G₁ G₂ : ZDD n}
    (h₁ : IsReducedZDD π G₁) (h₂ : IsReducedZDD π G₂) (hev : evalZDD π G₁ = evalZDD π G₂) :
    G₁.size = G₂.size := by
  obtain ⟨φ, _, _⟩ := (nakamura24_zdd_canonicity h₁ h₂).mp hev
  exact Fintype.card_fin G₁.size ▸ Fintype.card_fin G₂.size ▸ Fintype.card_congr φ

/-- Compacts a `ZDD n` to its reachable subgraph using `pruneUnreachable`. -/
def pruneUnreachableZDD {n : Nat} (G : ZDD n) : ZDD n := let B := pruneUnreachable G.toOBDD; ⟨B.nodes, B.root⟩

/-- `pruneUnreachableZDD G` never increases node count. -/
theorem pruneUnreachableZDD_size_le {n : Nat} (G : ZDD n) :
    (pruneUnreachableZDD G).size ≤ G.size := pruneUnreachable_size_le G.toOBDD

/-- `pruneUnreachableZDD` preserves `WellOrderedZDD π`. -/
theorem pruneUnreachableZDD_wellOrdered {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    (hwo : WellOrderedZDD π G) : WellOrderedZDD π (pruneUnreachableZDD G) := pruneUnreachable_wellOrdered hwo

/-- `pruneUnreachableZDD` makes every node reachable. -/
theorem pruneUnreachableZDD_allReachable {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    (hwo : WellOrderedZDD π G) : AllReachable (pruneUnreachableZDD G).toOBDD := pruneUnreachable_allReachable hwo

/-- `pruneUnreachableZDD` preserves `NoDuplicate`. -/
theorem pruneUnreachableZDD_noDuplicate {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    (hwo : WellOrderedZDD π G) (hndup : NoDuplicate G.nodes) :
    NoDuplicate (pruneUnreachableZDD G).nodes := pruneUnreachable_noDuplicate hwo hndup

/-- `pruneUnreachableZDD` preserves `NoZeroSuppressed`. -/
theorem pruneUnreachableZDD_noZeroSuppressed {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    (hwo : WellOrderedZDD π G) (hnz : NoZeroSuppressed G.nodes) :
    NoZeroSuppressed (pruneUnreachableZDD G).nodes := by
  intro i hi v lo' hi' hnd' hsink
  obtain ⟨hiR, hu, hget⟩ := pruneUnreachable_getElem G.toOBDD i hi
  change (pruneUnreachableZDD G).nodes[i] =
    remapNode (reachableList G.toOBDD).idxOf G.nodes[(reachableList G.toOBDD)[i]] at hget
  rw [hget] at hnd'
  have hu_reach := ((mem_reachableList_iff hwo _).mp (List.getElem_mem hiR)).2
  cases hnd : G.nodes[(reachableList G.toOBDD)[i]] with
  | sink _ => rw [hnd] at hnd'; simp [remapNode] at hnd'
  | branch v₀ lo₀ hi₀ =>
    rw [hnd] at hnd'; simp only [remapNode, BDDNode.branch.injEq] at hnd'; rcases hnd' with ⟨rfl, rfl, rfl⟩
    have hc := hwo.nodes_wo _ hu v₀ lo₀ hi₀ hnd
    have hhi_mem : hi₀ ∈ reachableList G.toOBDD := (mem_reachableList_iff hwo hi₀).mpr ⟨hc.2.1,
      hu_reach.tail (Step.hi (by rw [List.getElem?_eq_getElem hu, hnd]))⟩
    have hhi_idx_lt : (reachableList G.toOBDD).idxOf hi₀ < (pruneUnreachable G.toOBDD).nodes.length := by
      simpa [pruneUnreachable] using List.idxOf_lt_length_of_mem hhi_mem
    obtain ⟨hhiR, _, hget_hi⟩ := pruneUnreachable_getElem G.toOBDD _ hhi_idx_lt
    have hRhi : (reachableList G.toOBDD)[(reachableList G.toOBDD).idxOf hi₀] = hi₀ := List.getElem_idxOf hhiR
    change (pruneUnreachable G.toOBDD).nodes[(reachableList G.toOBDD).idxOf hi₀]? = some (.sink false) at hsink
    rw [List.getElem?_eq_getElem hhi_idx_lt, hget_hi] at hsink; simp only [hRhi] at hsink
    cases hhi_nd : G.nodes[hi₀] with
    | sink b =>
      rw [hhi_nd] at hsink; simp only [remapNode, Option.some.injEq, BDDNode.sink.injEq] at hsink
      subst hsink; exact hnz _ hu v₀ lo₀ hi₀ hnd (by rw [List.getElem?_eq_getElem hc.2.1, hhi_nd])
    | branch _ _ _ => rw [hhi_nd] at hsink; simp [remapNode] at hsink

private theorem pruneUnreachableZDD_evalSink {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n)
    {u : Nat} (hu : u ∈ reachableList G.toOBDD) (hlt : u < G.nodes.length)
    {b : Bool} (hnd : G.nodes[u] = .sink b) (x : Fin n → Bool) :
    evalZDDNode π (pruneUnreachableZDD G).nodes ((reachableList G.toOBDD).idxOf u) x =
      evalZDDNode π G.nodes u x := by
  have hidx_lt : (reachableList G.toOBDD).idxOf u < (pruneUnreachable G.toOBDD).nodes.length := by
    simpa [pruneUnreachable] using List.idxOf_lt_length_of_mem hu
  obtain ⟨hidxR, _, hget'⟩ := pruneUnreachable_getElem G.toOBDD _ hidx_lt
  have hRu : (reachableList G.toOBDD)[(reachableList G.toOBDD).idxOf u] = u := List.getElem_idxOf hidxR
  have hg1 : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hlt, hnd]
  have hg2 : (pruneUnreachableZDD G).nodes[(reachableList G.toOBDD).idxOf u]? = some (.sink b) := by
    change (pruneUnreachable G.toOBDD).nodes[(reachableList G.toOBDD).idxOf u]? = some (.sink b)
    rw [List.getElem?_eq_getElem hidx_lt, hget']; simp only [hRu]
    change some (remapNode _ G.nodes[u]) = _; rw [hnd]; rfl
  unfold evalZDDNode; rw [evalZDDNodeAt_sink π _ hg2, evalZDDNodeAt_sink π _ hg1]

/-- `evalZDDNode` of `pruneUnreachableZDD G` matches `evalZDDNode` of `G` on every reachable node. -/
theorem pruneUnreachableZDD_evalNode {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    (hwo : WellOrderedZDD π G) :
    ∀ (k u : Nat) (_hu : u ∈ reachableList G.toOBDD) (x : Fin n → Bool),
      n - idxRank π G.nodes u ≤ k →
      evalZDDNode π (pruneUnreachableZDD G).nodes ((reachableList G.toOBDD).idxOf u) x = evalZDDNode π G.nodes u x
  | 0, u, hu, x, hk => by
    have hlt := lt_of_mem_reachableList hu
    have hrk : idxRank π G.nodes u = n := by have := idxRank_le π G.nodes u; omega
    cases hnd : G.nodes[u] with
    | sink b => exact pruneUnreachableZDD_evalSink π G hu hlt hnd x
    | branch v _ _ =>
      rw [idxRank_getElem π G.nodes u hlt, hnd] at hrk; have := (π.symm v).isLt; simp [nodeRank] at hrk; omega
  | k + 1, u, hu, x, hk => by
    have hlt := lt_of_mem_reachableList hu; have hreach := ((mem_reachableList_iff hwo u).mp hu).2
    have hwo' := (pruneUnreachableZDD_wellOrdered hwo).nodes_wo
    have hidx_lt : (reachableList G.toOBDD).idxOf u < (pruneUnreachable G.toOBDD).nodes.length := by
      simpa [pruneUnreachable] using List.idxOf_lt_length_of_mem hu
    obtain ⟨hidxR, _, hget'⟩ := pruneUnreachable_getElem G.toOBDD _ hidx_lt
    have hRu : (reachableList G.toOBDD)[(reachableList G.toOBDD).idxOf u] = u := List.getElem_idxOf hidxR
    cases hnd : G.nodes[u] with
    | sink b => exact pruneUnreachableZDD_evalSink π G hu hlt hnd x
    | branch v lo hi =>
      have hchild := hwo.nodes_wo u hlt v lo hi hnd; dsimp only [ZDD.toOBDD] at hchild
      have hg1 : G.nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hlt, hnd]
      have hnd' : (pruneUnreachableZDD G).nodes[(reachableList G.toOBDD).idxOf u] =
          .branch v ((reachableList G.toOBDD).idxOf lo) ((reachableList G.toOBDD).idxOf hi) := by
        change (pruneUnreachable G.toOBDD).nodes[(reachableList G.toOBDD).idxOf u] = _
        rw [hget']; simp only [hRu]; change remapNode _ G.nodes[u] = _; rw [hnd]; rfl
      have hlo_mem := (mem_reachableList_iff hwo lo).mpr ⟨hchild.1, hreach.tail (Step.lo hg1)⟩
      have hhi_mem := (mem_reachableList_iff hwo hi).mpr ⟨hchild.2.1, hreach.tail (Step.hi hg1)⟩
      rw [idxRank_getElem π G.nodes u hlt, hnd] at hk; simp only [nodeRank] at hk
      by_cases hxv : x v = false
      · rw [(evalZDDNode_branch_cases hwo' hidx_lt hnd' x).1 hxv,
          (evalZDDNode_branch_cases hwo.nodes_wo hlt hnd x).1 hxv]
        exact pruneUnreachableZDD_evalNode hwo k lo hlo_mem x (by omega)
      · have hxv' := Bool.eq_true_of_not_eq_false hxv
        rw [(evalZDDNode_branch_cases hwo' hidx_lt hnd' x).2 hxv',
          (evalZDDNode_branch_cases hwo.nodes_wo hlt hnd x).2 hxv']
        congr 1; exact pruneUnreachableZDD_evalNode hwo k hi hhi_mem (Function.update x v false) (by omega)

/-- `pruneUnreachableZDD` preserves `evalZDD` on every input. -/
theorem pruneUnreachableZDD_eval {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    (hwo : WellOrderedZDD π G) (x : Fin n → Bool) :
    evalZDD π (pruneUnreachableZDD G) x = evalZDD π G x := by
  have hroot_mem : G.root ∈ reachableList G.toOBDD :=
    (mem_reachableList_iff hwo G.root).mpr ⟨hwo.root_lt, Relation.ReflTransGen.refl⟩
  exact pruneUnreachableZDD_evalNode hwo n G.root hroot_mem x (by omega)

/-- Hash-consing smart constructor for ZDDs: eliminates zero-suppressed nodes (`hi = .sink false`
becomes `lo`), merges identical nodes via `findNode`, or appends to `table`. -/
def mkZNode {n : Nat} (table : List (BDDNode n)) (nd : BDDNode n) : List (BDDNode n) × Nat :=
  match nd with
  | .branch v lo hi =>
    match table[hi]? with
    | some (.sink false) => (table, lo)
    | _ =>
      match findNode table (.branch v lo hi) with
      | some idx => (table, idx)
      | none => (table ++ [.branch v lo hi], table.length)
  | .sink b =>
    match findNode table (.sink b) with
    | some idx => (table, idx)
    | none => (table ++ [.sink b], table.length)

/-- `mkZNode` extends `table` by at most one appended element. -/
theorem mkZNode_extends {n : Nat} (table : List (BDDNode n)) (nd : BDDNode n) :
    ∃ extra : List (BDDNode n), (mkZNode table nd).1 = table ++ extra ∧ extra.length ≤ 1 := by
  unfold mkZNode
  cases nd with
  | sink b =>
    dsimp only; cases findNode table (.sink b) with
    | none => exact ⟨[.sink b], rfl, Nat.le_refl 1⟩ | some _ => exact ⟨[], by simp, Nat.zero_le 1⟩
  | branch v lo hi =>
    dsimp only; cases table[hi]? with
    | none =>
      cases findNode table (.branch v lo hi) with
      | none => exact ⟨[.branch v lo hi], rfl, Nat.le_refl 1⟩ | some _ => exact ⟨[], by simp, Nat.zero_le 1⟩
    | some nd2 =>
      cases nd2 with
      | sink b =>
        cases b with
        | false => exact ⟨[], by simp, Nat.zero_le 1⟩
        | true =>
          cases findNode table (.branch v lo hi) with
          | none => exact ⟨[.branch v lo hi], rfl, Nat.le_refl 1⟩ | some _ => exact ⟨[], by simp, Nat.zero_le 1⟩
      | branch _ _ _ =>
        cases findNode table (.branch v lo hi) with
        | none => exact ⟨[.branch v lo hi], rfl, Nat.le_refl 1⟩ | some _ => exact ⟨[], by simp, Nat.zero_le 1⟩

/-- `mkZNode` adds at most one node to `table`. -/
theorem mkZNode_length_le {n : Nat} (table : List (BDDNode n)) (nd : BDDNode n) :
    (mkZNode table nd).1.length ≤ table.length + 1 := by
  obtain ⟨extra, heq, hlen⟩ := mkZNode_extends table nd; rw [heq, List.length_append]; omega

/-- Any node predicate preserved by `table` and satisfied by `nd` holds for all nodes of
`(mkZNode table nd).1`. -/
theorem mkZNode_forall_node {n : Nat} {table : List (BDDNode n)} {nd : BDDNode n}
    (P : BDDNode n → Prop) (hprev : ∀ e ∈ table, P e) (hnd : P nd) :
    ∀ e ∈ (mkZNode table nd).1, P e := by
  unfold mkZNode
  cases nd with
  | sink b =>
    dsimp only; cases findNode table (.sink b) with
    | none => intro e he; rcases List.mem_append.mp he with h | h <;> simp_all | some _ => exact hprev
  | branch v lo hi =>
    dsimp only; cases table[hi]? with
    | none =>
      cases findNode table (.branch v lo hi) with
      | none => intro e he; rcases List.mem_append.mp he with h | h <;> simp_all | some _ => exact hprev
    | some nd2 =>
      cases nd2 with
      | sink b =>
        cases b with
        | false => exact hprev
        | true =>
          cases findNode table (.branch v lo hi) with
          | none => intro e he; rcases List.mem_append.mp he with h | h <;> simp_all | some _ => exact hprev
      | branch _ _ _ =>
        cases findNode table (.branch v lo hi) with
        | none => intro e he; rcases List.mem_append.mp he with h | h <;> simp_all | some _ => exact hprev

private theorem mkZNode_append_wo {n : Nat} {π : Equiv.Perm (Fin n)} {table : List (BDDNode n)}
    {nd : BDDNode n} (hwo : WellOrderedNodes π table)
    (hcur : ∀ v lo hi, nd = .branch v lo hi → ValidNewNode π table (.branch v lo hi)) :
    WellOrderedNodes π (table ++ [nd]) := by
  intro u hu w l r hnd
  by_cases hult : u < table.length
  · rw [List.getElem_append_left hult] at hnd
    have hc := hwo u hult w l r hnd
    rw [idxRank_append_of_lt π table [nd] hc.1, idxRank_append_of_lt π table [nd] hc.2.1]
    exact ⟨by simp; omega, by simp; omega, hc.2.2.1, hc.2.2.2⟩
  · have hu_eq : u = table.length := by simp at hu; omega
    subst hu_eq; simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero] at hnd
    have ⟨hl, hr, hrl, hrr⟩ := hcur w l r hnd
    rw [idxRank_append_of_lt π table [nd] hl, idxRank_append_of_lt π table [nd] hr]
    exact ⟨by simp; omega, by simp; omega, hrl, hrr⟩

private theorem mkZNode_append_nz {n : Nat} {π : Equiv.Perm (Fin n)} {table : List (BDDNode n)}
    {nd : BDDNode n} (hwo : WellOrderedNodes π table) (hnz : NoZeroSuppressed table)
    (hcur : ∀ v lo hi, nd = .branch v lo hi → table[hi]? ≠ some (.sink false)) :
    NoZeroSuppressed (table ++ [nd]) := by
  intro u hu w l r hnd hsink
  by_cases hult : u < table.length
  · rw [List.getElem_append_left hult] at hnd
    rw [List.getElem?_append_left (hwo u hult w l r hnd).2.1] at hsink
    exact hnz u hult w l r hnd hsink
  · have hu_eq : u = table.length := by simp at hu; omega
    subst hu_eq; simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero] at hnd
    exact hcur w l r hnd (by
      by_cases hr : r < table.length
      · rwa [← List.getElem?_append_left hr (l₂ := [nd])]
      · by_cases hre : r = table.length
        · subst hre; rw [List.getElem?_append_right (Nat.le_refl _)] at hsink
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hsink
          rw [hsink] at hnd; cases hnd
        · rw [List.getElem?_eq_none (by simp; omega)] at hsink; cases hsink)

private theorem mkZNode_append_ndup {n : Nat} {table : List (BDDNode n)} {nd : BDDNode n}
    (hndup : NoDuplicate table) (hnot : nd ∉ table) : NoDuplicate (table ++ [nd]) := by
  intro u w hu hw heq
  by_cases hult : u < table.length <;> by_cases hwlt : w < table.length
  · rw [List.getElem_append_left hult, List.getElem_append_left hwlt] at heq; exact hndup u w hult hwlt heq
  · have hw_eq : w = table.length := by simp at hw; omega
    subst hw_eq; rw [List.getElem_append_left hult] at heq; simp at heq; exact absurd (heq ▸ List.getElem_mem hult) hnot
  · have hu_eq : u = table.length := by simp at hu; omega
    subst hu_eq; rw [List.getElem_append_left hwlt] at heq; simp at heq
    exact absurd (heq.symm ▸ List.getElem_mem hwlt) hnot
  · simp at hu hw; omega

/-- Combined soundness invariants of `mkZNode`: preserves `WellOrderedNodes`, `NoZeroSuppressed`,
and `NoDuplicate`; returns an in-bounds index with rank `≥ nodeRank π nd` and exact ZDD
semantics. -/
theorem mkZNode_invariants {n : Nat} {π : Equiv.Perm (Fin n)} {table : List (BDDNode n)}
    {nd : BDDNode n} (hwo : WellOrderedNodes π table) (hnz : NoZeroSuppressed table)
    (hndup : NoDuplicate table) (hval : ValidNewNode π table nd) :
    let res := mkZNode table nd
    WellOrderedNodes π res.1 ∧ NoZeroSuppressed res.1 ∧ NoDuplicate res.1 ∧
    res.2 < res.1.length ∧ nodeRank π nd ≤ idxRank π res.1 res.2 ∧
    (∀ x, evalZDDNode π res.1 res.2 x =
      match nd with
      | .sink b => if b then zerosInRange π 0 n x else false
      | .branch v lo hi =>
        if x v then zerosInRange π 0 (π.symm v).val x && evalZDDNode π table hi (Function.update x v false)
        else evalZDDNode π table lo x) := by
  cases nd with
  | sink b =>
    unfold mkZNode
    cases hfind : findNode table (.sink b) with
    | some idx =>
      simp only [hfind]; obtain ⟨hlt, hget⟩ := findNode_some hfind
      refine ⟨hwo, hnz, hndup, hlt, by simp [idxRank, hget, nodeRank], fun x => ?_⟩
      unfold evalZDDNode; rw [evalZDDNodeAt_sink π table hget x]; cases b <;> simp
    | none =>
      simp only [hfind]; have hnot := findNode_none hfind
      have hwo' := mkZNode_append_wo hwo (nd := .sink b) (fun _ _ _ h => by cases h)
      have hnz' := mkZNode_append_nz hwo hnz (nd := .sink b) (fun _ _ _ h => by cases h)
      refine ⟨hwo', hnz', mkZNode_append_ndup hndup hnot, by simp, by simp [idxRank, nodeRank], fun x => ?_⟩
      have hget : (table ++ [.sink b])[table.length]? = some (.sink b) := by simp
      unfold evalZDDNode; rw [evalZDDNodeAt_sink π _ hget x]
      cases b <;> simp
  | branch v lo hi =>
    obtain ⟨hlo_lt, hhi_lt, hlo_rk, hhi_rk⟩ := hval
    unfold mkZNode; dsimp only
    by_cases hzs : table[hi]? = some (.sink false)
    · simp only [hzs]
      refine ⟨hwo, hnz, hndup, hlo_lt, Nat.le_of_lt hlo_rk, fun x => ?_⟩
      have hhi_eval : evalZDDNode π table hi (Function.update x v false) = false := by
        unfold evalZDDNode; rw [evalZDDNodeAt_sink π table hzs]; simp
      rw [hhi_eval, Bool.and_false]
      cases hxv : x v
      · rfl
      · simp only [↓reduceIte]; by_contra hne
        have hff := eq_false_of_evalZDDNode_eq_true (Bool.eq_true_of_not_eq_false hne) hlo_rk
        rw [hff] at hxv; cases hxv
    · have hmatch_zs :
          (match table[hi]? with
            | some (.sink false) => (table, lo)
            | _ => match findNode table (BDDNode.branch v lo hi) with
              | some idx => (table, idx)
              | none => (table ++ [BDDNode.branch v lo hi], table.length)) =
          (match findNode table (BDDNode.branch v lo hi) with
            | some idx => (table, idx)
            | none => (table ++ [BDDNode.branch v lo hi], table.length)) := by
        cases hhi : table[hi]? with
        | none => rfl
        | some nd2 => cases nd2 with | sink b => cases b <;> [exact absurd hhi hzs; rfl] | branch _ _ _ => rfl
      change _ ∧ _ ∧ _ ∧
        (match table[hi]? with
          | some (.sink false) => (table, lo)
          | _ => match findNode table (BDDNode.branch v lo hi) with
            | some idx => (table, idx)
            | none => (table ++ [BDDNode.branch v lo hi], table.length)).2 < _ ∧ _ ∧ _
      rw [hmatch_zs]
      cases hfind : findNode table (.branch v lo hi) with
      | some idx =>
        obtain ⟨hlt, hget⟩ := findNode_some hfind
        have hnd : table[idx] = .branch v lo hi := by
          rw [List.getElem?_eq_getElem hlt] at hget; exact Option.some.inj hget
        refine ⟨hwo, hnz, hndup, hlt, by simp [idxRank, hget, nodeRank], fun x => ?_⟩
        cases hxv : x v <;>
          [(exact (evalZDDNode_branch_cases hwo hlt hnd x).1 hxv);
           (exact (evalZDDNode_branch_cases hwo hlt hnd x).2 hxv)]
      | none =>
        have hnot := findNode_none hfind
        have hwo' := mkZNode_append_wo hwo (nd := .branch v lo hi)
          (fun _ _ _ h => by rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨hlo_lt, hhi_lt, hlo_rk, hhi_rk⟩)
        have hnz' := mkZNode_append_nz hwo hnz (nd := .branch v lo hi)
          (fun _ _ _ h => by rcases h with ⟨_, rfl, rfl⟩; exact hzs)
        refine ⟨hwo', hnz', mkZNode_append_ndup hndup hnot, by simp, by simp [idxRank, nodeRank], fun x => ?_⟩
        have hnd_new : (table ++ [.branch v lo hi])[table.length] = .branch v lo hi := by simp
        cases hxv : x v
        · rw [(evalZDDNode_branch_cases hwo' (by simp) hnd_new x).1 hxv]
          exact evalZDDNodeAt_append [.branch v lo hi] hwo hlo_lt x
        · rw [(evalZDDNode_branch_cases hwo' (by simp) hnd_new x).2 hxv]
          congr 1; exact evalZDDNodeAt_append [.branch v lo hi] hwo hhi_lt (Function.update x v false)

/-- Reduces one vertex `u` of `G : ZDD n` bottom-up using `mkZNode`. -/
def reduceOneZNode {n : Nat} (G : ZDD n) (u : Nat) (st : ReduceState n) : ReduceState n :=
  match G.nodes[u]? with
  | some (.sink b) => let res := mkZNode st.table (.sink b); ⟨res.1, (u, res.2) :: st.remap⟩
  | some (.branch v lo hi) =>
    let res := mkZNode st.table (.branch v ((st.remap.lookup lo).getD 0) ((st.remap.lookup hi).getD 0))
    ⟨res.1, (u, res.2) :: st.remap⟩
  | none => st

/-- Processes a list of vertex indices at rank `r` for `reduceZDD`. -/
def reduceZRankList {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) (r : Nat) :
    List Nat → ReduceState n → ReduceState n
  | [], st => st
  | u :: us, st =>
    reduceZRankList π G r us (if idxRank π G.nodes u = r then reduceOneZNode G u st else st)

/-- Reduces all vertices of `G` at rank `r`. -/
def reduceZAtRank {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) (r : Nat)
    (st : ReduceState n) : ReduceState n := reduceZRankList π G r (List.range G.nodes.length) st

/-- Sweeps ranks from `r` down to `0` for `reduceZDD`. -/
def reduceZRanks {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) :
    Nat → ReduceState n → ReduceState n
  | 0, st => reduceZAtRank π G 0 st
  | r + 1, st => reduceZRanks π G r (reduceZAtRank π G (r + 1) st)

/-- Bottom-up **ZDD Reduction Algorithm**: sweeps from rank `n` down to `0` using `mkZNode`
(zero-suppression + sharing), then compacts to reachable nodes via `pruneUnreachableZDD`. -/
def reduceZDD {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) : ZDD n :=
  let st := reduceZRanks π G n ⟨[], []⟩
  pruneUnreachableZDD ⟨st.table, (st.remap.lookup G.root).getD 0⟩

/-- Invariant maintained during bottom-up ZDD reduction at threshold rank `r`. -/
structure ReduceZInv {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) (r : Nat)
    (st : ReduceState n) : Prop where
  -- Output table is strictly `π`-ordered.
  wo : WellOrderedNodes π st.table
  -- Output table satisfies zero suppression.
  nz : NoZeroSuppressed st.table
  -- Output table has no duplicate entries.
  ndup : NoDuplicate st.table
  -- Table length is bounded by remapped vertex count.
  len_le : st.table.length ≤ st.remap.length
  -- Remap keys are duplicate-free.
  keys_nodup : (st.remap.map Prod.fst).Nodup
  -- Every remap key is a valid vertex index of `G`.
  keys_lt : ∀ p ∈ st.remap, p.1 < G.nodes.length
  -- Every remap key has rank `≥ r`.
  keys_rank_ge : ∀ p ∈ st.remap, r ≤ idxRank π G.nodes p.1
  -- Every mapped entry preserves rank monotonicity and exact ZDD evaluation.
  lookup_ok : ∀ u out, st.remap.lookup u = some out →
    out < st.table.length ∧
    idxRank π G.nodes u ≤ idxRank π st.table out ∧
    (∀ x, evalZDDNode π st.table out x = evalZDDNode π G.nodes u x)
  -- Every higher-rank vertex of `G` is already mapped.
  higher_mapped : ∀ u < G.nodes.length, r < idxRank π G.nodes u →
    ∃ out, st.remap.lookup u = some out

/-- Appending nodes preserves `ReduceZInv.lookup_ok`. -/
theorem reduceZ_lookup_ok_append {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    {table extra : List (BDDNode n)} {remap : List (Nat × Nat)}
    (hwo : WellOrderedNodes π table)
    (hlookup : ∀ u out, remap.lookup u = some out →
      out < table.length ∧
      idxRank π G.nodes u ≤ idxRank π table out ∧
      (∀ x, evalZDDNode π table out x = evalZDDNode π G.nodes u x))
    (u out : Nat) (h : remap.lookup u = some out) :
    out < (table ++ extra).length ∧
    idxRank π G.nodes u ≤ idxRank π (table ++ extra) out ∧
    (∀ x, evalZDDNode π (table ++ extra) out x = evalZDDNode π G.nodes u x) := by
  obtain ⟨hlt, hrk, heval⟩ := hlookup u out h
  refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
  · rw [idxRank_append_of_lt π table extra hlt]; exact hrk
  · intro x; rw [evalZDDNode_append extra hwo hlt x]; exact heval x

/-- Helper pushing `(u, out)` onto `ReduceZInv` when extending `table` by at most one node. -/
private theorem reduceZInv_push {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    {r u out : Nat} {st : ReduceState n} {table' : List (BDDNode n)}
    (hinv : ReduceZInv π G r st) (hu : u < G.nodes.length) (hrk_u : idxRank π G.nodes u = r)
    (hfresh : u ∉ st.remap.map Prod.fst) (hwo' : WellOrderedNodes π table')
    (hnz' : NoZeroSuppressed table') (hndup' : NoDuplicate table')
    (hext : ∃ extra, table' = st.table ++ extra) (hlen' : table'.length ≤ st.table.length + 1)
    (hout_lt : out < table'.length) (hout_rk : idxRank π G.nodes u ≤ idxRank π table' out)
    (hout_ev : ∀ x, evalZDDNode π table' out x = evalZDDNode π G.nodes u x) :
    ReduceZInv π G r ⟨table', (u, out) :: st.remap⟩ :=
  { wo := hwo', nz := hnz', ndup := hndup'
    len_le := by have := hinv.len_le; simp; omega
    keys_nodup := List.nodup_cons.mpr ⟨hfresh, hinv.keys_nodup⟩
    keys_lt := fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exacts [hu, hinv.keys_lt p hp']
    keys_rank_ge := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp'
      · dsimp only; omega
      · exact hinv.keys_rank_ge p hp'
    lookup_ok := fun w out' hlook => by
      by_cases hwu : w = u
      · subst hwu; simp only [List.lookup_cons_self] at hlook
        have hout := Option.some.inj hlook; subst hout; exact ⟨hout_lt, hout_rk, hout_ev⟩
      · simp only [List.lookup, beq_false_of_ne hwu] at hlook
        obtain ⟨extra, hextra⟩ := hext; rw [hextra]; exact reduceZ_lookup_ok_append hinv.wo hinv.lookup_ok w out' hlook
    higher_mapped := fun w hw hgt => by
      obtain ⟨out', hout'⟩ := hinv.higher_mapped w hw hgt
      have hwu : w ≠ u := fun heq => by subst heq; omega
      exact ⟨out', by simp [List.lookup, beq_false_of_ne hwu, hout']⟩ }

/-- Reducing a single fresh vertex `u` at rank `r` preserves `ReduceZInv` and maps `u`. -/
theorem reduceOneZNode_preserves {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    (hwoG : WellOrderedZDD π G) {r u : Nat} {st : ReduceState n}
    (hinv : ReduceZInv π G r st) (hu : u < G.nodes.length) (hrk : idxRank π G.nodes u = r)
    (hfresh : u ∉ st.remap.map Prod.fst) :
    ReduceZInv π G r (reduceOneZNode G u st) ∧
    (∀ w, (∃ out, st.remap.lookup w = some out) → ∃ out, (reduceOneZNode G u st).remap.lookup w = some out) ∧
    (∃ out, (reduceOneZNode G u st).remap.lookup u = some out) := by
  have hpush_mem : ∀ (out : Nat) (rm : List (Nat × Nat)),
      (∀ w, (∃ o, rm.lookup w = some o) → ∃ o, ((u, out) :: rm).lookup w = some o) ∧
      (∃ o, ((u, out) :: rm).lookup u = some o) := fun out rm =>
    ⟨fun w ⟨o, ho⟩ => by
      by_cases hwu : w = u
      · exact ⟨out, by simp [hwu]⟩
      · exact ⟨o, by simp [List.lookup, beq_false_of_ne hwu, ho]⟩,
     ⟨out, by simp⟩⟩
  unfold reduceOneZNode; rw [List.getElem?_eq_getElem hu]
  cases hnd : G.nodes[u] with
  | sink b =>
    dsimp only; have hmk := mkZNode_invariants hinv.wo hinv.nz hinv.ndup (nd := .sink b) trivial
    have hget : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
    obtain ⟨ex, hex, _⟩ := mkZNode_extends st.table (.sink b)
    refine ⟨reduceZInv_push hinv hu hrk hfresh hmk.1 hmk.2.1 hmk.2.2.1 ⟨ex, hex⟩ (mkZNode_length_le st.table (.sink b))
      hmk.2.2.2.1 (by rw [idxRank_getElem π G.nodes u hu, hnd]; exact hmk.2.2.2.2.1) (fun x => by
        have hev := hmk.2.2.2.2.2 x; dsimp only at hev; rw [hev]; unfold evalZDDNode
        rw [evalZDDNodeAt_sink π G.nodes hget x]; cases b <;> simp), (hpush_mem _ _).1, (hpush_mem _ _).2⟩
  | branch v lo hi =>
    dsimp only; have hchild := hwoG.nodes_wo u hu v lo hi hnd
    have hrk_v : (π.symm v).val = r := by rw [idxRank_getElem π G.nodes u hu, hnd] at hrk; simpa [nodeRank] using hrk
    obtain ⟨lo', hlo_look⟩ := hinv.higher_mapped lo hchild.1 (by rw [← hrk_v]; exact hchild.2.2.1)
    obtain ⟨hi', hhi_look⟩ := hinv.higher_mapped hi hchild.2.1 (by rw [← hrk_v]; exact hchild.2.2.2)
    obtain ⟨hlo'_lt, hlo'_rk, hlo'_eval⟩ := hinv.lookup_ok lo lo' hlo_look
    obtain ⟨hhi'_lt, hhi'_rk, hhi'_eval⟩ := hinv.lookup_ok hi hi' hhi_look
    have hval : ValidNewNode π st.table (.branch v lo' hi') :=
      ⟨hlo'_lt, hhi'_lt, Nat.lt_of_lt_of_le hchild.2.2.1 hlo'_rk, Nat.lt_of_lt_of_le hchild.2.2.2 hhi'_rk⟩
    have hmk := mkZNode_invariants hinv.wo hinv.nz hinv.ndup hval
    obtain ⟨ex, hex, _⟩ := mkZNode_extends st.table (.branch v lo' hi')
    simp only [hlo_look, hhi_look, Option.getD_some]
    refine ⟨reduceZInv_push hinv hu hrk hfresh hmk.1 hmk.2.1 hmk.2.2.1 ⟨ex, hex⟩
      (mkZNode_length_le st.table (.branch v lo' hi')) hmk.2.2.2.1
      (by rw [idxRank_getElem π G.nodes u hu, hnd]; exact hmk.2.2.2.2.1) (fun x => by
        have hev := hmk.2.2.2.2.2 x; dsimp only at hev; rw [hev]
        cases hxv : x v
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [(evalZDDNode_branch_cases hwoG.nodes_wo hu hnd x).1 hxv, hlo'_eval x]
        · simp only [↓reduceIte]
          rw [(evalZDDNode_branch_cases hwoG.nodes_wo hu hnd x).2 hxv, hhi'_eval _]),
      (hpush_mem _ _).1, (hpush_mem _ _).2⟩

/-- Processing a duplicate-free list of indices at rank `r` preserves `ReduceZInv`. -/
theorem reduceZRankList_preserves {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    (hwoG : WellOrderedZDD π G) (r : Nat) :
    ∀ (us : List Nat) (st : ReduceState n), us.Nodup → (∀ u ∈ us, u < G.nodes.length) →
      (∀ u ∈ us, idxRank π G.nodes u = r → u ∉ st.remap.map Prod.fst) → ReduceZInv π G r st →
      ReduceZInv π G r (reduceZRankList π G r us st) ∧
      (∀ w, (∃ out, st.remap.lookup w = some out) → ∃ out, (reduceZRankList π G r us st).remap.lookup w = some out) ∧
      (∀ u ∈ us, idxRank π G.nodes u = r → ∃ out, (reduceZRankList π G r us st).remap.lookup u = some out)
  | [], st, _, _, _, hinv => ⟨hinv, fun _ h => h, fun _ hu => by cases hu⟩
  | u :: us, st, hnodup, hlt, hfresh, hinv => by
    rw [List.nodup_cons] at hnodup; unfold reduceZRankList
    by_cases hrk : idxRank π G.nodes u = r
    · simp only [hrk, ↓reduceIte]
      have h1 := reduceOneZNode_preserves hwoG hinv (hlt u (by simp)) hrk (hfresh u (by simp) hrk)
      have hfresh' : ∀ w ∈ us, idxRank π G.nodes w = r → w ∉ (reduceOneZNode G u st).remap.map Prod.fst := by
        intro w hw hrkw; have hwu : w ≠ u := fun heq => hnodup.1 (heq ▸ hw)
        have hbase := hfresh w (by simp [hw]) hrkw; have hu_lt := hlt u (by simp)
        unfold reduceOneZNode; rw [List.getElem?_eq_getElem hu_lt]; cases G.nodes[u] <;> simp [hwu, hbase]
      have h2 := reduceZRankList_preserves hwoG r us (reduceOneZNode G u st) hnodup.2
        (fun w hw => hlt w (by simp [hw])) hfresh' h1.1
      refine ⟨h2.1, fun w hw => h2.2.1 w (h1.2.1 w hw), fun w hw hrkw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw'; exacts [h2.2.1 w h1.2.2, h2.2.2 w hw' hrkw]
    · simp only [hrk, ↓reduceIte]
      have h2 := reduceZRankList_preserves hwoG r us st hnodup.2 (fun w hw => hlt w (by simp [hw]))
        (fun w hw hrkw => hfresh w (by simp [hw]) hrkw) hinv
      refine ⟨h2.1, h2.2.1, fun w hw hrkw => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw'; exacts [absurd hrkw hrk, h2.2.2 w hw' hrkw]

/-- One level step of bottom-up ZDD reduction. -/
theorem reduceZAtRank_step {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    (hwoG : WellOrderedZDD π G) (r : Nat) (st : ReduceState n) (hinv_prev : ReduceZInv π G (r + 1) st)
    (hmapped : ∀ u < G.nodes.length, r + 1 ≤ idxRank π G.nodes u → ∃ out, st.remap.lookup u = some out) :
    ReduceZInv π G r (reduceZAtRank π G r st) ∧
    (∀ u < G.nodes.length, r ≤ idxRank π G.nodes u → ∃ out, (reduceZAtRank π G r st).remap.lookup u = some out) := by
  have hinv_r : ReduceZInv π G r st :=
    { wo := hinv_prev.wo, nz := hinv_prev.nz, ndup := hinv_prev.ndup, len_le := hinv_prev.len_le,
      keys_nodup := hinv_prev.keys_nodup, keys_lt := hinv_prev.keys_lt,
      keys_rank_ge := fun p hp => Nat.le_of_succ_le (hinv_prev.keys_rank_ge p hp),
      lookup_ok := hinv_prev.lookup_ok, higher_mapped := fun u hu hgt => hmapped u hu hgt }
  have hfresh : ∀ u ∈ List.range G.nodes.length, idxRank π G.nodes u = r → u ∉ st.remap.map Prod.fst := by
    intro u _ hrk hmem; rw [List.mem_map] at hmem; obtain ⟨p, hp, rfl⟩ := hmem
    have := hinv_prev.keys_rank_ge p hp; omega
  have hres := reduceZRankList_preserves hwoG r (List.range G.nodes.length) st
    List.nodup_range (fun u hu => List.mem_range.mp hu) hfresh hinv_r
  refine ⟨hres.1, fun u hu hge => ?_⟩
  by_cases heq : idxRank π G.nodes u = r
  · exact hres.2.2 u (List.mem_range.mpr hu) heq
  · exact hres.2.1 u (hmapped u hu (by omega))

/-- Sweeping `reduceZRanks π G r` maps every vertex of `G`. -/
theorem reduceZRanks_spec {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n} (hwoG : WellOrderedZDD π G) :
    ∀ (r : Nat) (st : ReduceState n), ReduceZInv π G (r + 1) st →
      (∀ u < G.nodes.length, r + 1 ≤ idxRank π G.nodes u → ∃ out, st.remap.lookup u = some out) →
      ReduceZInv π G 0 (reduceZRanks π G r st) ∧
      (∀ u < G.nodes.length, ∃ out, (reduceZRanks π G r st).remap.lookup u = some out)
  | 0, st, hinv, hmapped =>
    have h := reduceZAtRank_step hwoG 0 st hinv hmapped
    ⟨h.1, fun u hu => h.2 u hu (Nat.zero_le _)⟩
  | r + 1, st, hinv, hmapped =>
    have h := reduceZAtRank_step hwoG (r + 1) st hinv hmapped
    reduceZRanks_spec hwoG r (reduceZAtRank π G (r + 1) st) h.1 h.2

/-- Empty `ReduceState` satisfies `ReduceZInv π G (n + 1)`. -/
theorem reduceZInv_empty {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) :
    ReduceZInv π G (n + 1) ⟨[], []⟩ where
  wo := fun _ hu => by cases hu
  nz := fun _ hu => by cases hu
  ndup := fun _ _ hu => by cases hu
  len_le := Nat.le_refl 0; keys_nodup := List.nodup_nil
  keys_lt := fun _ hp => by cases hp
  keys_rank_ge := fun _ hp => by cases hp
  lookup_ok := fun _ _ h => by cases h
  higher_mapped := fun u _ _ => by have := idxRank_le π G.nodes u; omega

/-- Full intermediate specification of the unpruned bottom-up ZDD reduction table. -/
theorem reduceZRanks_full {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n} (hwo : WellOrderedZDD π G) :
    let st := reduceZRanks π G n ⟨[], []⟩; let raw : ZDD n := ⟨st.table, (st.remap.lookup G.root).getD 0⟩
    WellOrderedZDD π raw ∧ NoZeroSuppressed raw.nodes ∧ NoDuplicate raw.nodes ∧
    raw.size ≤ G.size ∧ ∀ x, evalZDD π raw x = evalZDD π G x := by
  have hbase : ∀ u < G.nodes.length, n + 1 ≤ idxRank π G.nodes u →
      ∃ out, ([] : List (Nat × Nat)).lookup u = some out := fun u _ _ => by have := idxRank_le π G.nodes u; omega
  obtain ⟨hinv, hall⟩ := reduceZRanks_spec hwo n ⟨[], []⟩ (reduceZInv_empty π G) hbase
  obtain ⟨rootOut, hrootLook⟩ := hall G.root hwo.root_lt
  obtain ⟨hroot_lt, _, hroot_eval⟩ := hinv.lookup_ok G.root rootOut hrootLook
  refine ⟨⟨by change ((reduceZRanks π G n ⟨[], []⟩).remap.lookup G.root).getD 0 < _; rw [hrootLook]; exact hroot_lt,
    hinv.wo⟩, hinv.nz, hinv.ndup, ?_, fun x => by
      change evalZDDNode π (reduceZRanks π G n ⟨[], []⟩).table
        ((reduceZRanks π G n ⟨[], []⟩).remap.lookup G.root |>.getD 0) x = _
      simpa [evalZDD, hrootLook] using hroot_eval x⟩
  have hkeys_lt : ∀ x ∈ (reduceZRanks π G n ⟨[], []⟩).remap.map Prod.fst, x < G.nodes.length := fun x hx => by
    rw [List.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx; exact hinv.keys_lt p hp
  have hlen_remap : (reduceZRanks π G n ⟨[], []⟩).remap.length ≤ G.size := by
    simpa [ZDD.size] using nodup_length_le_of_lt hinv.keys_nodup hkeys_lt
  exact Nat.le_trans hinv.len_le hlen_remap

/-- **ZDD Reduction Semantics Preservation (`reduceZDD_eval`):** bottom-up ZDD reduction
preserves the represented family of sets for every well-ordered `ZDD n`. -/
theorem reduceZDD_eval {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    (hwo : WellOrderedZDD π G) (x : Fin n → Bool) : evalZDD π (reduceZDD π G) x = evalZDD π G x := by
  have hfull := reduceZRanks_full hwo; unfold reduceZDD
  rw [pruneUnreachableZDD_eval hfull.1 x]; exact hfull.2.2.2.2 x

/-- **ZDD Reduction Canonical-Form Theorem (`reduceZDD_isReduced`):** `reduceZDD π G` is a fully
reduced ZDD (`WellOrderedZDD`, `AllReachable`, `NoZeroSuppressed`, `NoDuplicate`). -/
theorem reduceZDD_isReduced {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    (hwo : WellOrderedZDD π G) : IsReducedZDD π (reduceZDD π G) :=
  have hfull := reduceZRanks_full hwo
  { wellOrdered := pruneUnreachableZDD_wellOrdered hfull.1
    allReachable := pruneUnreachableZDD_allReachable hfull.1
    noZeroSuppressed := pruneUnreachableZDD_noZeroSuppressed hfull.1 hfull.2.1
    noDuplicate := pruneUnreachableZDD_noDuplicate hfull.1 hfull.2.2.1 }

/-- **ZDD Reduction Size Monotonicity (`reduceZDD_size_le`):** bottom-up ZDD reduction never
increases the node count. -/
theorem reduceZDD_size_le {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    (hwo : WellOrderedZDD π G) : (reduceZDD π G).size ≤ G.size :=
  Nat.le_trans (pruneUnreachableZDD_size_le _) (reduceZRanks_full hwo).2.2.2.1

/-- Recursive builder for a complete binary decision tree of depth `n - k` under ordering `π`
for Boolean function `f : (Fin n → Bool) → Bool`. -/
def fullTreeAux {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    (k : Nat) → k ≤ n → (Fin n → Bool) → List (BDDNode n) × Nat
  | k, hk, prefixVal =>
    if hkn : k = n then ([.sink (f prefixVal)], 0)
    else
      let hlt : k < n := Nat.lt_of_le_of_ne hk hkn; let v := π ⟨k, hlt⟩
      let loRes := fullTreeAux π f (k + 1) hlt (Function.update prefixVal v false)
      let hiRes := fullTreeAux π f (k + 1) hlt (Function.update prefixVal v true)
      let hiNodes := hiRes.1.map (remapNode (· + loRes.1.length))
      (loRes.1 ++ hiNodes ++ [.branch v loRes.2 (hiRes.2 + loRes.1.length)], loRes.1.length + hiNodes.length)
termination_by k => n - k

/-- Complete well-ordered decision tree for `f` under ordering `π` (shared initial tree for both
canonical OBDD and canonical ZDD construction). -/
def buildFullTree {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) : OBDD n :=
  let res := fullTreeAux π f 0 (Nat.zero_le n) (fun _ => false); ⟨res.1, res.2⟩

/-- Helper: `remapNode id nd = nd`. -/
private theorem remapNode_id {n : Nat} (nd : BDDNode n) : remapNode id nd = nd := by cases nd <;> rfl

/-- Helper: if `tbl₂` embeds `tbl₁` via `f`, node ranks are preserved. -/
private theorem idxRank_embed {n : Nat} {π : Equiv.Perm (Fin n)} (tbl₁ tbl₂ : List (BDDNode n)) (f : Nat → Nat)
    (hmap : ∀ u (hu : u < tbl₁.length), tbl₂[f u]? = some (remapNode f tbl₁[u])) {u : Nat} (hu : u < tbl₁.length) :
    idxRank π tbl₂ (f u) = idxRank π tbl₁ u := by
  unfold idxRank; rw [hmap u hu, List.getElem?_eq_getElem hu]; dsimp only; exact nodeRank_remapNode _ _ _

/-- Helper: any `f`-embedding between well-ordered tables preserves `evalNode`. -/
private theorem evalNode_embed {n : Nat} {π : Equiv.Perm (Fin n)} (tbl₁ tbl₂ : List (BDDNode n)) (f : Nat → Nat)
    (hwo₁ : WellOrderedNodes π tbl₁) (hwo₂ : WellOrderedNodes π tbl₂)
    (hmap : ∀ u (hu : u < tbl₁.length), tbl₂[f u]? = some (remapNode f tbl₁[u])) :
    ∀ (d u : Nat) (_hu : u < tbl₁.length) (x : Fin n → Bool),
      n - idxRank π tbl₁ u ≤ d → evalNode tbl₂ (f u) x = evalNode tbl₁ u x
  | 0, u, hu, x, hd => by
    have hle := idxRank_le π tbl₁ u; have hrk : idxRank π tbl₁ u = n := by omega
    cases hnd : tbl₁[u] with
    | sink b => rw [evalNode_sink tbl₂ (f u) b (by rw [hmap u hu, hnd]; rfl),
        evalNode_sink tbl₁ u b (by rw [List.getElem?_eq_getElem hu, hnd])]
    | branch vb _ _ =>
      rw [idxRank_getElem π tbl₁ u hu, hnd] at hrk; have := (π.symm vb).isLt; simp [nodeRank] at hrk; omega
  | d + 1, u, hu, x, hd => by
    cases hnd : tbl₁[u] with
    | sink b => rw [evalNode_sink tbl₂ (f u) b (by rw [hmap u hu, hnd]; rfl),
        evalNode_sink tbl₁ u b (by rw [List.getElem?_eq_getElem hu, hnd])]
    | branch vb l r =>
      have hc := hwo₁ u hu vb l r hnd
      rw [evalNode_branch hwo₂ (by rw [hmap u hu, hnd]; rfl),
        evalNode_branch hwo₁ (by rw [List.getElem?_eq_getElem hu, hnd])]
      rw [idxRank_getElem π tbl₁ u hu, hnd] at hd; simp only [nodeRank] at hd
      cases x vb
      · exact evalNode_embed tbl₁ tbl₂ f hwo₁ hwo₂ hmap d l hc.1 x (by omega)
      · exact evalNode_embed tbl₁ tbl₂ f hwo₁ hwo₂ hmap d r hc.2.1 x (by omega)

/-- OBDD specification of `fullTreeAux`. -/
private theorem fullTreeAux_base {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool)
    (p : Fin n → Bool) :
    let res := fullTreeAux π f n (Nat.le_refl n) p
    res.2 < res.1.length ∧ WellOrderedNodes π res.1 ∧ idxRank π res.1 res.2 = n ∧
      ∀ x, evalNode res.1 res.2 x = f (fun j => if (π.symm j).val < n then p j else x j) := by
  unfold fullTreeAux; simp only [↓reduceDIte]
  refine ⟨Nat.zero_lt_one, fun u hu _ _ _ hnd => ?_, by simp [idxRank, nodeRank], fun x => ?_⟩
  · have : u = 0 := by simp at hu; omega
    subst this; simp at hnd
  · rw [evalNode_sink _ 0 _ rfl]; congr 1; funext j; simp [(π.symm j).isLt]

/-- Correctness and well-ordering of `fullTreeAux` for building an arbitrary-order full binary tree. -/
theorem fullTreeAux_spec {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    ∀ (d k : Nat) (hk : k ≤ n) (_hd : n - k ≤ d) (p : Fin n → Bool),
      let res := fullTreeAux π f k hk p
      res.2 < res.1.length ∧ WellOrderedNodes π res.1 ∧ idxRank π res.1 res.2 = k ∧
      ∀ x, evalNode res.1 res.2 x = f (fun j => if (π.symm j).val < k then p j else x j)
  | 0, k, hk, hd, p => by
    have hkn : k = n := by omega
    subst hkn; exact fullTreeAux_base π f p
  | d + 1, k, hk, hd, p => by
    by_cases hkn : k = n
    · subst hkn; exact fullTreeAux_base π f p
    · have hlt : k < n := Nat.lt_of_le_of_ne hk hkn; set v := π ⟨k, hlt⟩
      have ihLo := fullTreeAux_spec π f d (k + 1) hlt (by omega) (Function.update p v false)
      have ihHi := fullTreeAux_spec π f d (k + 1) hlt (by omega) (Function.update p v true)
      dsimp only at ihLo ihHi
      set loRes := fullTreeAux π f (k + 1) hlt (Function.update p v false)
      set hiRes := fullTreeAux π f (k + 1) hlt (Function.update p v true)
      set off := loRes.1.length; set hiNodes := hiRes.1.map (remapNode (· + off))
      set rootNode : BDDNode n := .branch v loRes.2 (hiRes.2 + off); set tbl := loRes.1 ++ hiNodes ++ [rootNode]
      have hres_eq : fullTreeAux π f k hk p = (tbl, off + hiNodes.length) := by
        conv_lhs => unfold fullTreeAux; simp only [hkn, ↓reduceDIte]; rfl
      rw [hres_eq]; dsimp only
      have hhiLen : hiNodes.length = hiRes.1.length := List.length_map _
      have htbl_len : tbl.length = off + hiNodes.length + 1 := by simp [tbl, off, List.length_append, Nat.add_assoc]
      have hidx_lo : ∀ w (hw : w < off), tbl[w]? = some (remapNode id loRes.1[w]) := fun w hw => by
        simp only [tbl, List.append_assoc, remapNode_id]; rw [List.getElem?_append_left hw, List.getElem?_eq_getElem hw]
      have hidx_hi : ∀ w (hw : w < hiRes.1.length),
          tbl[w + off]? = some (remapNode (· + off) hiRes.1[w]) := fun w hw => by
        simp only [tbl, List.append_assoc]; rw [List.getElem?_append_right (by omega)]
        rw [List.getElem?_eq_getElem (by simp [hhiLen]; omega)]; congr 1
        rw [List.getElem_append_left (by simp [hhiLen]; omega)]; simp only [hiNodes, List.getElem_map]
        congr 1; congr 1; omega
      have hroot_get : tbl[off + hiNodes.length]? = some rootNode := by
        simp only [tbl, List.append_assoc]; rw [List.getElem?_append_right (by omega)]
        rw [show off + hiNodes.length - off = hiNodes.length by omega, List.getElem?_append_right (Nat.le_refl _)]; simp
      have hrk_lo : ∀ w (hw : w < off), idxRank π tbl w = idxRank π loRes.1 w :=
        fun w hw => idxRank_embed loRes.1 tbl id hidx_lo hw
      have hrk_hi : ∀ w (hw : w < hiRes.1.length), idxRank π tbl (w + off) = idxRank π hiRes.1 w :=
        fun w hw => idxRank_embed hiRes.1 tbl (· + off) hidx_hi hw
      have hwo_tbl : WellOrderedNodes π tbl := fun u hu w l r hnd => by
        by_cases hu_lo : u < off
        · have h1 := hidx_lo u hu_lo; rw [remapNode_id, List.getElem?_eq_getElem hu, hnd] at h1
          have hc := ihLo.2.1 u hu_lo w l r (Option.some.inj h1).symm
          rw [hrk_lo l hc.1, hrk_lo r hc.2.1]; exact ⟨by omega, by omega, hc.2.2.1, hc.2.2.2⟩
        · by_cases hu_hi : u < off + hiNodes.length
          · set w0 := u - off; have hw0 : w0 < hiRes.1.length := by omega
            have hget := hidx_hi w0 hw0; rw [show w0 + off = u by omega, List.getElem?_eq_getElem hu, hnd] at hget
            cases hhi_nd : hiRes.1[w0] with
            | sink _ => rw [hhi_nd] at hget; simp [remapNode] at hget
            | branch w' l' r' =>
              rw [hhi_nd] at hget; simp only [remapNode, Option.some.injEq, BDDNode.branch.injEq] at hget
              rcases hget with ⟨rfl, rfl, rfl⟩; have hc := ihHi.2.1 w0 hw0 w l' r' hhi_nd
              rw [hrk_hi l' hc.1, hrk_hi r' hc.2.1]; exact ⟨by omega, by omega, hc.2.2.1, hc.2.2.2⟩
          · have hu_root : u = off + hiNodes.length := by omega
            subst hu_root; have hrn := hroot_get; rw [List.getElem?_eq_getElem hu, hnd] at hrn
            simp only [rootNode, Option.some.injEq, BDDNode.branch.injEq] at hrn; rcases hrn with ⟨rfl, rfl, rfl⟩
            exact ⟨by omega, by omega, by simp [v, (hrk_lo _ ihLo.1).trans ihLo.2.2.1],
              by simp [v, (hrk_hi _ ihHi.1).trans ihHi.2.2.1]⟩
      have harg_match : ∀ (x : Fin n → Bool) (b : Bool), x v = b →
          (fun j => if (π.symm j).val < k + 1 then Function.update p v b j else x j) =
          (fun j => if (π.symm j).val < k then p j else x j) := fun x b hxb => by
        funext j; by_cases hjlt : (π.symm j).val < k
        · have hne : j ≠ v := fun heq => by subst heq; simp [v] at hjlt
          simp [hjlt, Nat.lt_succ_of_lt hjlt, Function.update_of_ne hne]
        · by_cases hjv : j = v
          · subst hjv; simp [show (π.symm v).val = k by simp [v], hxb]
          · have hjne : (π.symm j).val ≠ k := fun heq => hjv (π.symm.injective (Fin.ext (by simpa [v] using heq)))
            simp [hjlt, show ¬ (π.symm j).val < k + 1 by omega]
      refine ⟨by omega, hwo_tbl, by unfold idxRank; rw [hroot_get]; simp [rootNode, nodeRank, v], fun x => ?_⟩
      rw [evalNode_branch hwo_tbl hroot_get x]; cases hxv : x v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlo_em := evalNode_embed loRes.1 tbl id ihLo.2.1 hwo_tbl hidx_lo n loRes.2 ihLo.1 x (by omega)
        dsimp only [id] at hlo_em; rw [hlo_em, ihLo.2.2.2 x, harg_match x false hxv]
      · simp only [↓reduceIte]
        rw [evalNode_embed hiRes.1 tbl (· + off) ihHi.2.1 hwo_tbl hidx_hi n hiRes.2 ihHi.1 x (by omega),
          ihHi.2.2.2 x, harg_match x true hxv]

/-- `buildFullTree π f` is well-ordered under `π` and evaluates to `f`. -/
theorem buildFullTree_spec {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    WellOrdered π (buildFullTree π f) ∧ ∀ x, evalOBDD (buildFullTree π f) x = f x := by
  have h := fullTreeAux_spec π f n 0 (Nat.zero_le n) (Nat.le_refl _) (fun _ => false)
  dsimp only at h
  refine ⟨⟨h.1, h.2.1⟩, fun x => ?_⟩
  unfold evalOBDD buildFullTree
  simpa using h.2.2.2 x

/-- Computable canonical reduced OBDD representing `f` under variable ordering `π`. -/
def canonicalOBDD {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) : OBDD n :=
  reduceOBDD π (buildFullTree π f)

/-- Canonical reduced OBDD size `B_<(f)`. -/
def obddSize {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) : Nat :=
  (canonicalOBDD π f).size

/-- `canonicalOBDD π f` is reduced and computes `f`. -/
theorem canonicalOBDD_spec {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    IsReduced π (canonicalOBDD π f) ∧ ∀ x, evalOBDD (canonicalOBDD π f) x = f x :=
  have hT := buildFullTree_spec π f
  ⟨reduceOBDD_isReduced hT.1, fun x => (reduceOBDD_eval hT.1 x).trans (hT.2 x)⟩

/-- Minimality of `obddSize π f`: every well-ordered OBDD `G` computing `f` has `obddSize π f ≤ G.size`. -/
theorem obddSize_le_of_wellOrdered {n : Nat} {π : Equiv.Perm (Fin n)}
    {f : (Fin n → Bool) → Bool} {G : OBDD n}
    (hwo : WellOrdered π G) (heval : ∀ x, evalOBDD G x = f x) : obddSize π f ≤ G.size := by
  have hc := canonicalOBDD_spec π f
  have heq : evalOBDD (canonicalOBDD π f) = evalOBDD (reduceOBDD π G) := funext fun x => by
    rw [hc.2 x, reduceOBDD_eval hwo x, heval x]
  rw [obddSize, robdd_size_eq_of_eval_eq hc.1 (reduceOBDD_isReduced hwo) heq]; exact reduceOBDD_size_le hwo

/-- Exactness of `obddSize`: every reduced OBDD `G` computing `f` has `G.size = obddSize π f`. -/
theorem obddSize_eq_of_isReduced {n : Nat} {π : Equiv.Perm (Fin n)} {f : (Fin n → Bool) → Bool} {G : OBDD n}
    (hred : IsReduced π G) (heval : ∀ x, evalOBDD G x = f x) : G.size = obddSize π f :=
  have hc := canonicalOBDD_spec π f
  robdd_size_eq_of_eval_eq hred hc.1 (funext fun x => (heval x).trans (hc.2 x).symm)

/-- Positivity of `obddSize π f` (`1 ≤ obddSize π f`). -/
theorem obddSize_pos {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    1 ≤ obddSize π f := (canonicalOBDD_spec π f).1.wellOrdered.size_pos

/-! ## Section 3: Repaired Lemma 2 (`B_<(F) ≤ (n + 1) * (Z_<(F) + 1)` & `Z_<(F) ≤ (n + 1) * (B_<(F) + 1)`) -/

/-- Helper: `u * m + k < s * m` whenever `u < s` and `k < m`. -/
private theorem mul_add_lt_mul {u k m s : Nat} (hu : u < s) (hk : k < m) : u * m + k < s * m :=
  Nat.lt_of_lt_of_le (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right m hu)

/-- Helper: `w = (w / m) * m + w % m`. -/
private theorem eq_div_mul_add_mod (w m : Nat) : w = (w / m) * m + w % m := by
  have h := Nat.div_add_mod w m; rw [Nat.mul_comm] at h; exact h.symm

/-- Slot index in `obddToZDD π B` for OBDD vertex `u` at level `k`. -/
def obddSlot {n : Nat} (π : Equiv.Perm (Fin n)) (B : OBDD n) (u k : Nat) : Nat :=
  if k ≤ idxRank π B.nodes u then u * (n + 1) + k else 0

/-- Constructs the explicit ZDD node for slot `u * (n + 1) + k` in `obddToZDD π B`. -/
def obddToZDDSlotNode {n : Nat} (π : Equiv.Perm (Fin n)) (B : OBDD n) (u k : Nat) : BDDNode n :=
  if hk : k < idxRank π B.nodes u then
    have hk_lt : k < n := Nat.lt_of_lt_of_le hk (idxRank_le π B.nodes u)
    .branch (π ⟨k, hk_lt⟩) (obddSlot π B u (k + 1)) (obddSlot π B u (k + 1))
  else
    match B.nodes[u]? with
    | some (.sink b) => .sink b
    | some (.branch v lo hi) =>
      if k = idxRank π B.nodes u then .branch v (obddSlot π B lo (k + 1)) (obddSlot π B hi (k + 1))
      else .sink false
    | none => .sink false

/-- Converts any well-ordered `OBDD n` into an equivalent well-ordered `ZDD n` of size
`B.size * (n + 1) ≤ (n + 1) * (B.size + 1)`. -/
def obddToZDD {n : Nat} (π : Equiv.Perm (Fin n)) (B : OBDD n) : ZDD n :=
  ⟨(List.range B.size).flatMap fun u => (List.range (n + 1)).map fun k => obddToZDDSlotNode π B u k,
    obddSlot π B B.root 0⟩

/-- Helper: length of `(List.range a).flatMap (fun i => (List.range b).map (f i))`. -/
theorem flatMap_range_map_length {α : Type*} (a b : Nat) (f : Nat → Nat → α) :
    ((List.range a).flatMap fun i => (List.range b).map (f i)).length = a * b := by
  induction a with
  | zero => simp
  | succ a ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [Nat.succ_mul]

/-- Helper: `getElem?` lookup into `(List.range a).flatMap (fun i => (List.range b).map (f i))`. -/
theorem flatMap_range_map_getElem? {α : Type*} (a b : Nat) (f : Nat → Nat → α)
    {u k : Nat} (hu : u < a) (hk : k < b) :
    ((List.range a).flatMap fun i => (List.range b).map (f i))[u * b + k]? = some (f u k) := by
  induction a generalizing u with
  | zero => omega
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append]
    have hlen : ((List.range a).flatMap fun i => (List.range b).map (f i)).length = a * b :=
      flatMap_range_map_length a b f
    by_cases hua : u < a
    · rw [List.getElem?_append_left (hlen ▸ mul_add_lt_mul hua hk)]; exact ih hua
    · have hua_eq : u = a := by omega
      subst hua_eq; rw [List.getElem?_append_right (hlen ▸ Nat.le_add_right _ _)]; simp [hlen, hk]

/-- Exact size of `obddToZDD π B` is `B.size * (n + 1)`. -/
theorem obddToZDD_size {n : Nat} (π : Equiv.Perm (Fin n)) (B : OBDD n) :
    (obddToZDD π B).size = B.size * (n + 1) :=
  flatMap_range_map_length B.size (n + 1) (obddToZDDSlotNode π B)

/-- Helper induction for `obddToZDD_spec`. -/
private theorem obddToZDD_eval_sink {n : Nat} {π : Equiv.Perm (Fin n)} {B : OBDD n}
    (hgetSlot : ∀ u k, u < B.size → k ≤ n →
      (obddToZDD π B).nodes[u * (n + 1) + k]? = some (obddToZDDSlotNode π B u k))
    {u : Nat} (hu : u < B.size) {b : Bool} (hnd : B.nodes[u] = .sink b) (x : Fin n → Bool) :
    evalZDDNodeAt π (obddToZDD π B).nodes n (obddSlot π B u n) x = evalNode B.nodes u x := by
  have hgu : B.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
  have hrk : idxRank π B.nodes u = n := by rw [idxRank_getElem π B.nodes u hu, hnd]; rfl
  have hgZ : (obddToZDD π B).nodes[u * (n + 1) + n]? = some (.sink b) := by
    rw [hgetSlot u n hu (Nat.le_refl n)]; simp [obddToZDDSlotNode, hrk, hgu]
  rw [show obddSlot π B u n = u * (n + 1) + n by simp [obddSlot, hrk], evalZDDNodeAt_sink π _ hgZ x,
    zerosInRange_of_le π (Nat.le_refl n) x, Bool.true_and, evalNode_sink B.nodes u b hgu x]

private theorem obddToZDD_eval_aux {n : Nat} {π : Equiv.Perm (Fin n)} {B : OBDD n}
    (hwo : WellOrdered π B) (hwoZ : WellOrderedZDD π (obddToZDD π B))
    (hgetSlot : ∀ u k, u < B.size → k ≤ n →
      (obddToZDD π B).nodes[u * (n + 1) + k]? = some (obddToZDDSlotNode π B u k))
    (hslot_rk : ∀ u k, u < B.size → k ≤ idxRank π B.nodes u →
      idxRank π (obddToZDD π B).nodes (obddSlot π B u k) = k) :
    ∀ (d k u : Nat) (_hu : u < B.size) (_hk : k ≤ idxRank π B.nodes u)
      (_hd : n - k ≤ d) (x : Fin n → Bool),
      evalZDDNodeAt π (obddToZDD π B).nodes k (obddSlot π B u k) x = evalNode B.nodes u x
  | 0, k, u, hu, hk, hd, x => by
    have hle := idxRank_le π B.nodes u; have hkn : k = n := by omega
    have hrk : idxRank π B.nodes u = n := by omega
    subst k; cases hnd : B.nodes[u] with
    | sink b => exact obddToZDD_eval_sink hgetSlot hu hnd x
    | branch v _ _ =>
      rw [idxRank_getElem π B.nodes u hu, hnd] at hrk; have hv := (π.symm v).isLt; simp [nodeRank] at hrk; omega
  | d + 1, k, u, hu, hk, hd, x => by
    have hkn : k ≤ n := Nat.le_trans hk (idxRank_le π B.nodes u)
    have hslot : obddSlot π B u k = u * (n + 1) + k := by simp [obddSlot, hk]
    have hrkZ := hslot_rk u k hu hk
    by_cases hlt : k < idxRank π B.nodes u
    · have hk_lt : k < n := Nat.lt_of_lt_of_le hlt (idxRank_le π B.nodes u)
      have hgZ : (obddToZDD π B).nodes[u * (n + 1) + k]? =
          some (.branch (π ⟨k, hk_lt⟩) (obddSlot π B u (k + 1)) (obddSlot π B u (k + 1))) := by
        rw [hgetSlot u k hu hkn]; simp [obddToZDDSlotNode, hlt]
      unfold evalZDDNodeAt
      rw [hrkZ, zerosInRange_of_le π (Nat.le_refl k) x, Bool.true_and, hslot, evalZDDLocal_branch hwoZ.nodes_wo hgZ x]
      simp only [Equiv.symm_apply_apply]
      have heq_ih := obddToZDD_eval_aux hwo hwoZ hgetSlot hslot_rk d (k + 1) u hu (by omega) (by omega) x
      cases x (π ⟨k, hk_lt⟩) <;> simpa [hslot] using heq_ih
    · have heq : k = idxRank π B.nodes u := by omega
      cases hnd : B.nodes[u] with
      | sink b =>
        have hrk_u : idxRank π B.nodes u = n := by rw [idxRank_getElem π B.nodes u hu, hnd]; rfl
        have hkn_eq : k = n := heq.trans hrk_u; clear heq; subst k; exact obddToZDD_eval_sink hgetSlot hu hnd x
      | branch v lo hi =>
        have hgu : B.nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
        have hc := hwo.nodes_wo u hu v lo hi hnd
        have hrk_v : (π.symm v).val = k := by
          rw [idxRank_getElem π B.nodes u hu, hnd] at heq; simpa [nodeRank] using heq.symm
        have hgZ : (obddToZDD π B).nodes[u * (n + 1) + k]? =
            some (.branch v (obddSlot π B lo (k + 1)) (obddSlot π B hi (k + 1))) := by
          rw [hgetSlot u k hu hkn]; simp [obddToZDDSlotNode, hgu, heq]
        unfold evalZDDNodeAt
        rw [hrkZ, zerosInRange_of_le π (Nat.le_refl k) x, Bool.true_and, hslot,
          evalZDDLocal_branch hwoZ.nodes_wo hgZ x, hrk_v, evalNode_branch hwo.nodes_wo hgu x]
        cases x v <;>
          [(exact obddToZDD_eval_aux hwo hwoZ hgetSlot hslot_rk d (k + 1) lo hc.1 (by omega) (by omega) x);
           (exact obddToZDD_eval_aux hwo hwoZ hgetSlot hslot_rk d (k + 1) hi hc.2.1 (by omega) (by omega) x)]

/-- Soundness of `obddToZDD`: well-orderedness and exact ZDD equivalence to `evalOBDD`. -/
theorem obddToZDD_spec {n : Nat} {π : Equiv.Perm (Fin n)} {B : OBDD n} (hwo : WellOrdered π B) :
    WellOrderedZDD π (obddToZDD π B) ∧ ∀ x, evalZDD π (obddToZDD π B) x = evalOBDD B x := by
  set Z := obddToZDD π B; have hlen : Z.nodes.length = B.size * (n + 1) := obddToZDD_size π B
  have hgetSlot : ∀ u k, u < B.size → k ≤ n →
      Z.nodes[u * (n + 1) + k]? = some (obddToZDDSlotNode π B u k) := fun u k hu hk =>
    flatMap_range_map_getElem? B.size (n + 1) (obddToZDDSlotNode π B) hu (Nat.lt_succ_of_le hk)
  have hslot_lt : ∀ u k, u < B.size → k ≤ n → obddSlot π B u k < Z.nodes.length := fun u k hu hk => by
    unfold obddSlot; split_ifs
    · exact hlen ▸ mul_add_lt_mul hu (Nat.lt_succ_of_le hk)
    · exact hlen ▸ Nat.mul_pos hwo.size_pos (Nat.succ_pos n)
  have hslot_rk : ∀ u k, u < B.size → k ≤ idxRank π B.nodes u → idxRank π Z.nodes (obddSlot π B u k) = k := by
    intro u k hu hk; have hkn := Nat.le_trans hk (idxRank_le π B.nodes u)
    simp only [obddSlot, hk, ↓reduceIte]; unfold idxRank; rw [hgetSlot u k hu hkn]; unfold obddToZDDSlotNode
    by_cases hlt : k < idxRank π B.nodes u
    · simp [hlt, nodeRank]
    · simp only [hlt, ↓reduceDIte, List.getElem?_eq_getElem hu]
      cases hnd : B.nodes[u] with
      | sink b =>
        rw [idxRank_getElem π B.nodes u hu, hnd] at hk hlt; simp only [nodeRank] at hk hlt; simp [nodeRank]; omega
      | branch v _ _ =>
        rw [idxRank_getElem π B.nodes u hu, hnd] at hk hlt; simp only [nodeRank] at hk hlt
        simp [idxRank_getElem π B.nodes u hu, hnd, nodeRank, show k = (π.symm v).val by omega]
  have hwoZ : WellOrderedZDD π Z := by
    refine ⟨hslot_lt B.root 0 hwo.root_lt (Nat.zero_le n), fun w hw v' lo' hi' hnd => ?_⟩
    set u := w / (n + 1); set k := w % (n + 1)
    have hu : u < B.size := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hlen]; exact hw)
    have hk : k ≤ n := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos n))
    have hslot_eq := hgetSlot u k hu hk
    rw [← eq_div_mul_add_mod w (n + 1), List.getElem?_eq_getElem hw, hnd] at hslot_eq
    have hse := Option.some.inj hslot_eq; unfold obddToZDDSlotNode at hse
    by_cases hlt : k < idxRank π B.nodes u
    · simp only [hlt, ↓reduceDIte, BDDNode.branch.injEq] at hse; rcases hse with ⟨rfl, rfl, rfl⟩
      have hk1 : k + 1 ≤ n := by have := idxRank_le π B.nodes u; omega
      refine ⟨hslot_lt u (k + 1) hu hk1, hslot_lt u (k + 1) hu hk1,
        by rw [hslot_rk u (k + 1) hu (by omega)]; simp, by rw [hslot_rk u (k + 1) hu (by omega)]; simp⟩
    · simp only [hlt, ↓reduceDIte, List.getElem?_eq_getElem hu] at hse
      cases hnd_u : B.nodes[u] with
      | sink _ => simp [hnd_u] at hse
      | branch v lo hi =>
        rw [hnd_u] at hse; dsimp only at hse; split_ifs at hse with heq
        · simp only [BDDNode.branch.injEq] at hse; rcases hse with ⟨hv_eq, rfl, rfl⟩; subst hv_eq
          have hc := hwo.nodes_wo u hu v' lo hi hnd_u
          rw [idxRank_getElem π B.nodes u hu, hnd_u] at heq; simp only [nodeRank] at heq
          have hk1_n : k + 1 ≤ n := by have := (π.symm v').isLt; omega
          refine ⟨hslot_lt lo (k + 1) hc.1 hk1_n, hslot_lt hi (k + 1) hc.2.1 hk1_n,
            by rw [hslot_rk lo (k + 1) hc.1 (by omega)]; omega,
            by rw [hslot_rk hi (k + 1) hc.2.1 (by omega)]; omega⟩
  exact ⟨hwoZ, fun x => obddToZDD_eval_aux hwo hwoZ hgetSlot hslot_rk n 0
    B.root hwo.root_lt (Nat.zero_le _) (Nat.le_refl _) x⟩

/-- Computable canonical reduced ZDD representing `f` under variable ordering `π`. -/
def canonicalZDD {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) : ZDD n :=
  reduceZDD π (obddToZDD π (buildFullTree π f))

/-- Canonical reduced ZDD size `Z_<(f)`. -/
def zddSize {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) : Nat :=
  (canonicalZDD π f).size

/-- `canonicalZDD π f` is reduced and computes `f`. -/
theorem canonicalZDD_spec {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    IsReducedZDD π (canonicalZDD π f) ∧ ∀ x, evalZDD π (canonicalZDD π f) x = f x :=
  have hT := buildFullTree_spec π f; have hZ := obddToZDD_spec hT.1
  ⟨reduceZDD_isReduced hZ.1, fun x => (reduceZDD_eval hZ.1 x).trans ((hZ.2 x).trans (hT.2 x))⟩

/-- Minimality of `zddSize π f`: every well-ordered ZDD `G` computing `f` has `zddSize π f ≤ G.size`. -/
theorem zddSize_le_of_wellOrdered {n : Nat} {π : Equiv.Perm (Fin n)}
    {f : (Fin n → Bool) → Bool} {G : ZDD n}
    (hwo : WellOrderedZDD π G) (heval : ∀ x, evalZDD π G x = f x) : zddSize π f ≤ G.size := by
  have hc := canonicalZDD_spec π f
  have heq : evalZDD π (canonicalZDD π f) = evalZDD π (reduceZDD π G) := funext fun x => by
    rw [hc.2 x, reduceZDD_eval hwo x, heval x]
  rw [zddSize, rzdd_size_eq_of_eval_eq hc.1 (reduceZDD_isReduced hwo) heq]; exact reduceZDD_size_le hwo

/-- Exactness of `zddSize`: every reduced ZDD `G` computing `f` has `G.size = zddSize π f`. -/
theorem zddSize_eq_of_isReduced {n : Nat} {π : Equiv.Perm (Fin n)}
    {f : (Fin n → Bool) → Bool} {G : ZDD n}
    (hred : IsReducedZDD π G) (heval : ∀ x, evalZDD π G x = f x) : G.size = zddSize π f :=
  have hc := canonicalZDD_spec π f
  rzdd_size_eq_of_eval_eq hred hc.1 (funext fun x => (heval x).trans (hc.2 x).symm)

/-- Positivity of `zddSize π f` (`1 ≤ zddSize π f`). -/
theorem zddSize_pos {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    1 ≤ zddSize π f := (canonicalZDD_spec π f).1.wellOrdered.size_pos

/-- Slot index in `zddToOBDD π G` for ZDD vertex `u` at level `k` (`0` when `u` is `.sink false`). -/
def zddSlot {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) (u k : Nat) : Nat :=
  match G.nodes[u]? with
  | some (.sink false) => 0
  | _ => if k ≤ idxRank π G.nodes u then 1 + u * (n + 1) + k else 0

/-- Constructs the explicit OBDD node for slot `1 + u * (n + 1) + k` in `zddToOBDD π G`. -/
def zddToOBDDSlotNode {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) (u k : Nat) : BDDNode n :=
  if hk : k < idxRank π G.nodes u then
    have hk_lt : k < n := Nat.lt_of_lt_of_le hk (idxRank_le π G.nodes u)
    .branch (π ⟨k, hk_lt⟩) (zddSlot π G u (k + 1)) 0
  else
    match G.nodes[u]? with
    | some (.sink true) => .sink true
    | some (.branch v lo hi) =>
      if k = idxRank π G.nodes u then
        .branch v (zddSlot π G lo (k + 1)) (zddSlot π G hi (k + 1))
      else .sink false
    | _ => .sink false

/-- Converts any well-ordered `ZDD n` into an equivalent well-ordered `OBDD n` of size
`1 + G.size * (n + 1) ≤ (n + 1) * (G.size + 1)`. -/
def zddToOBDD {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) : OBDD n :=
  ⟨.sink false :: (List.range G.size).flatMap fun u => (List.range (n + 1)).map fun k => zddToOBDDSlotNode π G u k,
    zddSlot π G G.root 0⟩

/-- Size of `zddToOBDD π G` is `1 + G.size * (n + 1)`. -/
theorem zddToOBDD_size {n : Nat} (π : Equiv.Perm (Fin n)) (G : ZDD n) :
    (zddToOBDD π G).size = 1 + G.size * (n + 1) := by
  unfold zddToOBDD OBDD.size; simp only [List.length_cons, flatMap_range_map_length]; omega

/-- Helper induction for `zddToOBDD_spec`. -/
private theorem zddToOBDD_eval_aux {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    (hwo : WellOrderedZDD π G) (hwoB : WellOrdered π (zddToOBDD π G))
    (hget0 : (zddToOBDD π G).nodes[0]? = some (.sink false))
    (hgetSlot : ∀ u k, u < G.size → k ≤ n →
      (zddToOBDD π G).nodes[1 + u * (n + 1) + k]? = some (zddToOBDDSlotNode π G u k)) :
    ∀ (d k u : Nat) (_hu : u < G.size) (_hk : k ≤ idxRank π G.nodes u)
      (_hd : n - k ≤ d) (x : Fin n → Bool),
      evalNode (zddToOBDD π G).nodes (zddSlot π G u k) x = evalZDDNodeAt π G.nodes k u x
  | 0, k, u, hu, hk, hd, x => by
    have hle := idxRank_le π G.nodes u; have hkn : k = n := by omega
    have hrk : idxRank π G.nodes u = n := by omega
    subst k; unfold zddSlot; rw [List.getElem?_eq_getElem hu]
    cases hnd : G.nodes[u] with
    | sink b =>
      have hgu : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
      rw [evalZDDNodeAt_sink π G.nodes hgu x, zerosInRange_of_le π (Nat.le_refl n) x, Bool.true_and]
      cases b
      · exact evalNode_sink _ 0 false hget0 x
      · have hk' : n ≤ idxRank π G.nodes u := by rw [hrk]
        simp only [hk', ↓reduceIte]
        have hgB : (zddToOBDD π G).nodes[1 + u * (n + 1) + n]? = some (.sink true) := by
          rw [hgetSlot u n hu (Nat.le_refl n)]; simp [zddToOBDDSlotNode, hgu, hrk]
        exact evalNode_sink _ _ true hgB x
    | branch v _ _ =>
      rw [idxRank_getElem π G.nodes u hu, hnd] at hrk; have := (π.symm v).isLt; simp [nodeRank] at hrk; omega
  | d + 1, k, u, hu, hk, hd, x => by
    have hkn : k ≤ n := Nat.le_trans hk (idxRank_le π G.nodes u)
    cases hnd : G.nodes[u] with
    | sink b =>
      have hgu : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
      cases b
      · simp [show zddSlot π G u k = 0 by simp [zddSlot, hgu], evalNode_sink _ 0 false hget0 x,
          evalZDDNodeAt_sink π G.nodes hgu x]
      · by_cases hlt : k < n
        · have hslot : zddSlot π G u k = 1 + u * (n + 1) + k := by simp [zddSlot, hgu, hk]
          have hrk_u : idxRank π G.nodes u = n := by rw [idxRank_getElem π G.nodes u hu, hnd]; rfl
          have hgB : (zddToOBDD π G).nodes[1 + u * (n + 1) + k]? =
              some (.branch (π ⟨k, hlt⟩) (zddSlot π G u (k + 1)) 0) := by
            rw [hgetSlot u k hu hkn]; simp [zddToOBDDSlotNode, hrk_u, hlt]
          rw [hslot, evalNode_branch hwoB.nodes_wo hgB x,
            zddToOBDD_eval_aux hwo hwoB hget0 hgetSlot d (k + 1) u hu (by omega) (by omega) x,
            evalNode_sink _ 0 false hget0 x, evalZDDNodeAt_sink π G.nodes hgu x, evalZDDNodeAt_sink π G.nodes hgu x]
          simp only [Bool.and_true]; rw [zerosInRange_split π (Nat.le_add_right k 1) hlt x]
          have hstep := zerosInRange_succ π hlt x; cases hx : x (π ⟨k, hlt⟩) <;> simp [hstep, hx]
        · have hkn_eq : k = n := by omega
          subst k; have hrk_u : idxRank π G.nodes u = n := by rw [idxRank_getElem π G.nodes u hu, hnd]; rfl
          have hgB : (zddToOBDD π G).nodes[1 + u * (n + 1) + n]? = some (.sink true) := by
            rw [hgetSlot u n hu (Nat.le_refl n)]; simp [zddToOBDDSlotNode, hrk_u, hgu]
          rw [show zddSlot π G u n = 1 + u * (n + 1) + n by simp [zddSlot, hgu, hrk_u],
            evalNode_sink _ _ true hgB x, evalZDDNodeAt_sink π G.nodes hgu x,
            zerosInRange_of_le π (Nat.le_refl n) x, Bool.true_and]
    | branch v lo hi =>
      have hgu : G.nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
      have hslot : zddSlot π G u k = 1 + u * (n + 1) + k := by simp [zddSlot, hgu, hk]
      by_cases hlt : k < idxRank π G.nodes u
      · have hk_lt : k < n := Nat.lt_of_lt_of_le hlt (idxRank_le π G.nodes u)
        have hgB : (zddToOBDD π G).nodes[1 + u * (n + 1) + k]? =
            some (.branch (π ⟨k, hk_lt⟩) (zddSlot π G u (k + 1)) 0) := by
          rw [hgetSlot u k hu hkn]; simp [zddToOBDDSlotNode, hlt]
        rw [hslot, evalNode_branch hwoB.nodes_wo hgB x, evalNode_sink _ 0 false hget0 x,
            zddToOBDD_eval_aux hwo hwoB hget0 hgetSlot d (k + 1) u hu (by omega) (by omega) x]
        unfold evalZDDNodeAt
        rw [zerosInRange_split π (Nat.le_add_right k 1) hlt x]
        have hstep := zerosInRange_succ π hk_lt x
        cases hx : x (π ⟨k, hk_lt⟩) <;> simp [hstep, hx]
      · have heq : k = idxRank π G.nodes u := by omega
        have hc := hwo.nodes_wo u hu v lo hi hnd
        dsimp only [ZDD.toOBDD] at hc
        have hrk_v : (π.symm v).val = k := by
          rw [idxRank_getElem π G.nodes u hu, hnd] at heq; simpa [nodeRank] using heq.symm
        have hgB : (zddToOBDD π G).nodes[1 + u * (n + 1) + k]? =
            some (.branch v (zddSlot π G lo (k + 1)) (zddSlot π G hi (k + 1))) := by
          rw [hgetSlot u k hu hkn]; simp [zddToOBDDSlotNode, hgu, heq]
        rw [hslot, evalNode_branch hwoB.nodes_wo hgB x,
            zddToOBDD_eval_aux hwo hwoB hget0 hgetSlot d (k + 1) lo hc.1 (by omega) (by omega) x,
            zddToOBDD_eval_aux hwo hwoB hget0 hgetSlot d (k + 1) hi hc.2.1 (by omega) (by omega) x]
        unfold evalZDDNodeAt
        rw [← heq, zerosInRange_of_le π (Nat.le_refl k) x, Bool.true_and,
            evalZDDLocal_branch hwo.nodes_wo hgu x, hrk_v]
        cases x v <;> rfl

/-- Soundness of `zddToOBDD`: well-orderedness and exact Boolean equivalence to `evalZDD`. -/
theorem zddToOBDD_spec {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n} (hwo : WellOrderedZDD π G) :
    WellOrdered π (zddToOBDD π G) ∧ ∀ x, evalOBDD (zddToOBDD π G) x = evalZDD π G x := by
  set B := zddToOBDD π G; have hlen : B.nodes.length = 1 + G.size * (n + 1) := zddToOBDD_size π G
  have hget0 : B.nodes[0]? = some (.sink false) := rfl
  have hgetSlot : ∀ u k, u < G.size → k ≤ n →
      B.nodes[1 + u * (n + 1) + k]? = some (zddToOBDDSlotNode π G u k) := fun u k hu hk => by
    change (BDDNode.sink false :: (List.range G.size).flatMap _)[1 + u * (n + 1) + k]? = _
    rw [show 1 + u * (n + 1) + k = (u * (n + 1) + k) + 1 by omega, List.getElem?_cons_succ]
    exact flatMap_range_map_getElem? G.size (n + 1) (zddToOBDDSlotNode π G) hu (Nat.lt_succ_of_le hk)
  have hslot_lt : ∀ u k, u < G.size → k ≤ n → zddSlot π G u k < B.nodes.length := fun u k hu hk => by
    unfold zddSlot
    have hmul : 1 + u * (n + 1) + k < 1 + G.size * (n + 1) := by
      have hm := mul_add_lt_mul hu (Nat.lt_succ_of_le hk); rw [Nat.add_assoc]; exact Nat.add_lt_add_left hm 1
    have hpos : 0 < 1 + G.size * (n + 1) := by rw [Nat.add_comm]; exact Nat.succ_pos _
    cases G.nodes[u]? with
    | none => simp only; split_ifs <;> rw [hlen] <;> assumption
    | some nd => cases nd with
      | sink b => cases b <;> [exact hlen ▸ hpos; (simp only; split_ifs <;> rw [hlen] <;> assumption)]
      | branch _ _ _ => simp only; split_ifs <;> rw [hlen] <;> assumption
  have hslot_rk : ∀ u k, u < G.size → k ≤ idxRank π G.nodes u → k ≤ idxRank π B.nodes (zddSlot π G u k) := by
    intro u k hu hk; have hkn := Nat.le_trans hk (idxRank_le π G.nodes u)
    unfold zddSlot; rw [List.getElem?_eq_getElem hu]
    cases hnd : G.nodes[u] with
    | sink b => cases b with
      | false => simp [idxRank, hget0, nodeRank, hkn]
      | true =>
        simp only [hk, ↓reduceIte]; unfold idxRank; rw [hgetSlot u k hu hkn]; unfold zddToOBDDSlotNode
        by_cases hlt : k < idxRank π G.nodes u
        · simp [hlt, nodeRank]
        · have hrk_u : idxRank π G.nodes u = n := by rw [idxRank_getElem π G.nodes u hu, hnd]; rfl
          have hkn_eq : k = n := by omega
          subst k; simp [List.getElem?_eq_getElem hu, hnd, hrk_u, nodeRank]
    | branch v _ _ =>
      simp only [hk, ↓reduceIte]; unfold idxRank; rw [hgetSlot u k hu hkn]; unfold zddToOBDDSlotNode
      by_cases hlt : k < idxRank π G.nodes u
      · simp [hlt, nodeRank]
      · rw [idxRank_getElem π G.nodes u hu, hnd] at hk hlt; simp only [nodeRank] at hk hlt
        have heq : k = (π.symm v).val := by omega
        simp [List.getElem?_eq_getElem hu, hnd, idxRank_getElem π G.nodes u hu, nodeRank, heq]
  have hwoB : WellOrdered π B := by
    refine ⟨hslot_lt G.root 0 hwo.root_lt (Nat.zero_le n), fun w hw v' lo' hi' hnd => ?_⟩
    by_cases hw0 : w = 0
    · subst hw0; have h0 : B.nodes[0] = .sink false := rfl; rw [h0] at hnd; cases hnd
    · have hlt_flat : w - 1 < G.size * (n + 1) := by rw [hlen] at hw; omega
      set u := (w - 1) / (n + 1); set k := (w - 1) % (n + 1)
      have hu : u < G.size := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt_flat)
      have hk : k ≤ n := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos n))
      have hw_eq : w = 1 + u * (n + 1) + k := by
        have hdm : u * (n + 1) + k = w - 1 := (eq_div_mul_add_mod (w - 1) (n + 1)).symm
        have := Nat.pos_of_ne_zero hw0; omega
      have hget := hgetSlot u k hu hk; rw [← hw_eq, List.getElem?_eq_getElem hw, hnd] at hget
      have hse := Option.some.inj hget; unfold zddToOBDDSlotNode at hse
      by_cases hlt : k < idxRank π G.nodes u
      · simp only [hlt, ↓reduceDIte, BDDNode.branch.injEq] at hse; rcases hse with ⟨rfl, rfl, rfl⟩
        have hk1 : k + 1 ≤ n := by have := idxRank_le π G.nodes u; omega
        refine ⟨hslot_lt u (k + 1) hu hk1, by rw [hlen]; omega,
          by have h1 := hslot_rk u (k + 1) hu (by omega); simp only [Equiv.symm_apply_apply]; omega,
          by simp [idxRank, hget0, nodeRank, hlt.trans_le (idxRank_le π G.nodes u)]⟩
      · simp only [hlt, ↓reduceDIte, List.getElem?_eq_getElem hu] at hse
        cases hnd_u : G.nodes[u] with
        | sink b => cases b <;> simp [hnd_u] at hse
        | branch v lo hi =>
          rw [hnd_u] at hse; dsimp only at hse; split_ifs at hse with heq
          · simp only [BDDNode.branch.injEq] at hse; rcases hse with ⟨hv_eq, rfl, rfl⟩; subst hv_eq
            have hc := hwo.nodes_wo u hu v' lo hi hnd_u; dsimp only [ZDD.toOBDD] at hc
            rw [idxRank_getElem π G.nodes u hu, hnd_u] at heq; simp only [nodeRank] at heq
            have hk1_n : k + 1 ≤ n := by have := (π.symm v').isLt; omega
            refine ⟨hslot_lt lo (k + 1) hc.1 hk1_n, hslot_lt hi (k + 1) hc.2.1 hk1_n,
              by have := hslot_rk lo (k + 1) hc.1 (by omega); rw [← heq]; omega,
              by have := hslot_rk hi (k + 1) hc.2.1 (by omega); rw [← heq]; omega⟩
  exact ⟨hwoB, fun x => zddToOBDD_eval_aux hwo hwoB hget0 hgetSlot n 0
    G.root hwo.root_lt (Nat.zero_le _) (Nat.le_refl _) x⟩

/-- **Repaired Lemma 2 (Direction 1 — `B_<(F) ≤ (n + 1) * (Z_<(F) + 1)`):**
Every family of subsets of `n` elements satisfies `obddSize π f ≤ 1 + (n + 1) * zddSize π f` and
`obddSize π f ≤ (n + 1) * (zddSize π f + 1)`. -/
theorem nakamura24_lemma2_obdd_le_zdd {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    obddSize π f ≤ 1 + (n + 1) * zddSize π f ∧ obddSize π f ≤ (n + 1) * (zddSize π f + 1) := by
  have hc := canonicalZDD_spec π f; have hB := zddToOBDD_spec hc.1.wellOrdered
  have hle : obddSize π f ≤ 1 + zddSize π f * (n + 1) :=
    zddToOBDD_size π _ ▸ obddSize_le_of_wellOrdered hB.1 (fun x => (hB.2 x).trans (hc.2 x))
  have h1 : obddSize π f ≤ 1 + (n + 1) * zddSize π f := by simpa [Nat.mul_comm] using hle
  exact ⟨h1, Nat.le_trans h1 (by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]; omega)⟩

/-- **Repaired Lemma 2 (Direction 2 — `Z_<(F) ≤ (n + 1) * (B_<(F) + 1)`):**
Every family of subsets of `n` elements satisfies `zddSize π f ≤ (n + 1) * obddSize π f` and
`zddSize π f ≤ (n + 1) * (obddSize π f + 1)`. -/
theorem nakamura24_lemma2_zdd_le_obdd {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) :
    zddSize π f ≤ (n + 1) * obddSize π f ∧ zddSize π f ≤ (n + 1) * (obddSize π f + 1) := by
  have hc := canonicalOBDD_spec π f; have hZ := obddToZDD_spec hc.1.wellOrdered
  have hle : zddSize π f ≤ obddSize π f * (n + 1) := by
    have hraw := zddSize_le_of_wellOrdered hZ.1 (fun x => (hZ.2 x).trans (hc.2 x))
    rw [obddToZDD_size] at hraw
    exact hraw
  have h1 : zddSize π f ≤ (n + 1) * obddSize π f := by simpa [obddSize, Nat.mul_comm] using hle
  exact ⟨h1, Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩

/-! ## Section 4: Unified ZDD `APPLY` (`∪, ∩, \, ⊕`), `Lemma 8`, Conditioning `Lemma 14` & Projection -/

/-- State threaded through unified memoized ZDD `APPLY` (for any `op` with `op false false = false`). -/
structure ZApplyState (n : Nat) where
  -- Accumulated reduced ZDD table.
  table : List (BDDNode n)
  -- Memoization cache mapping `(Option Nat × Option Nat)` to output vertex indices.
  memo : List ((Option Nat × Option Nat) × Nat)
  -- Number of cache misses.
  misses : Nat

/-- Rank of `Option Nat` inside `nodes` (`none` has terminal rank `n`). -/
def optRank {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n)) : Option Nat → Nat
  | some u => idxRank π nodes u
  | none => n

/-- ZDD evaluation of `Option Nat` (`none` represents empty family `⊥`). -/
def evalOptZDD {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n)) :
    Option Nat → (Fin n → Bool) → Bool
  | some u, x => evalZDDNode π nodes u x
  | none, _ => false

/-- Minimum `π`-rank of a pair `(o₁, o₂) : Option Nat × Option Nat`. -/
def zPairRank {n : Nat} (π : Equiv.Perm (Fin n)) (G₁ G₂ : ZDD n)
    (p : Option Nat × Option Nat) : Nat :=
  min (optRank π G₁.nodes p.1) (optRank π G₂.nodes p.2)

/-- Sink label of an `Option Nat` node (`false` for `none` or non-sink). -/
def optSinkVal {n : Nat} (nodes : List (BDDNode n)) : Option Nat → Bool
  | some u => match nodes[u]? with | some (.sink b) => b | _ => false
  | none => false

/-- Fuel-bounded memoized ZDD `APPLY` recursion for any Boolean combinator `op` satisfying
`op false false = false` (`∪, ∩, \, ⊕`). -/
def zddApplyRec {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n)) (G₁ G₂ : ZDD n) :
    Nat → Option Nat → Option Nat → ZApplyState n → ZApplyState n × Nat
  | 0, _, _, st => (st, 0)
  | fuel + 1, o₁, o₂, st =>
    match st.memo.lookup (o₁, o₂) with
    | some out => (st, out)
    | none =>
      let r₁ := optRank π G₁.nodes o₁
      let r₂ := optRank π G₂.nodes o₂
      let r := min r₁ r₂
      if hr : r < n then
        let v := π ⟨r, hr⟩
        if _hlt1 : r₁ < r₂ then
          match o₁ with
          | some u₁ => match G₁.nodes[u₁]? with
            | some (.branch _ lo₁ hi₁) =>
              let (st1, loOut) := zddApplyRec op π G₁ G₂ fuel (some lo₁) o₂ st
              let (st2, hiOut) := zddApplyRec op π G₁ G₂ fuel (some hi₁) none st1
              let res := mkZNode st2.table (.branch v loOut hiOut)
              (⟨res.1, ((o₁, o₂), res.2) :: st2.memo, st2.misses + 1⟩, res.2)
            | _ => (st, 0)
          | none => (st, 0)
        else if _hlt2 : r₂ < r₁ then
          match o₂ with
          | some u₂ => match G₂.nodes[u₂]? with
            | some (.branch _ lo₂ hi₂) =>
              let (st1, loOut) := zddApplyRec op π G₁ G₂ fuel o₁ (some lo₂) st
              let (st2, hiOut) := zddApplyRec op π G₁ G₂ fuel none (some hi₂) st1
              let res := mkZNode st2.table (.branch v loOut hiOut)
              (⟨res.1, ((o₁, o₂), res.2) :: st2.memo, st2.misses + 1⟩, res.2)
            | _ => (st, 0)
          | none => (st, 0)
        else
          match o₁, o₂ with
          | some u₁, some u₂ => match G₁.nodes[u₁]?, G₂.nodes[u₂]? with
            | some (.branch _ lo₁ hi₁), some (.branch _ lo₂ hi₂) =>
              let (st1, loOut) := zddApplyRec op π G₁ G₂ fuel (some lo₁) (some lo₂) st
              let (st2, hiOut) := zddApplyRec op π G₁ G₂ fuel (some hi₁) (some hi₂) st1
              let res := mkZNode st2.table (.branch v loOut hiOut)
              (⟨res.1, ((o₁, o₂), res.2) :: st2.memo, st2.misses + 1⟩, res.2)
            | _, _ => (st, 0)
          | _, _ => (st, 0)
      else
        let res := mkZNode st.table (.sink (op (optSinkVal G₁.nodes o₁) (optSinkVal G₂.nodes o₂)))
        (⟨res.1, ((o₁, o₂), res.2) :: st.memo, st.misses + 1⟩, res.2)

/-- Unified ZDD `APPLY` (`op false false = false`) producing a reduced ZDD for
`fun x => op (evalZDD π G₁ x) (evalZDD π G₂ x)`. -/
def zddApply {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n)) (G₁ G₂ : ZDD n) :
    ZDD n :=
  let (st, root) := zddApplyRec op π G₁ G₂ (n + 1) (some G₁.root) (some G₂.root) ⟨[], [], 0⟩
  pruneUnreachableZDD ⟨st.table, root⟩

/-- ZDD Union `G₁ ∪ G₂`. -/
def zddUnion {n : Nat} (π : Equiv.Perm (Fin n)) (G₁ G₂ : ZDD n) : ZDD n := zddApply (· || ·) π G₁ G₂

/-- ZDD Intersection `G₁ ∩ G₂`. -/
def zddInter {n : Nat} (π : Equiv.Perm (Fin n)) (G₁ G₂ : ZDD n) : ZDD n := zddApply (· && ·) π G₁ G₂

/-- ZDD Set Difference `G₁ \ G₂`. -/
def zddDiff {n : Nat} (π : Equiv.Perm (Fin n)) (G₁ G₂ : ZDD n) : ZDD n := zddApply (fun a b => a && !b) π G₁ G₂

/-- ZDD Symmetric Difference `G₁ ⊕ G₂`. -/
def zddSymmDiff {n : Nat} (π : Equiv.Perm (Fin n)) (G₁ G₂ : ZDD n) : ZDD n := zddApply xor π G₁ G₂

/-- Invariant maintained across every call to `zddApplyRec`. -/
structure ZApplyInv {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n)) (G₁ G₂ : ZDD n)
    (st : ZApplyState n) : Prop where
  -- Output table is strictly `π`-ordered.
  wo : WellOrderedNodes π st.table
  -- Output table satisfies zero suppression.
  nz : NoZeroSuppressed st.table
  -- Output table has no duplicate entries.
  ndup : NoDuplicate st.table
  -- Table size is bounded by memoized key count.
  len_le : st.table.length ≤ st.memo.length
  -- Keys in `st.memo` are duplicate-free.
  keys_nodup : (st.memo.map Prod.fst).Nodup
  -- Every memoized `some u` index is in bounds of `G₁` / `G₂`.
  keys_lt : ∀ p ∈ st.memo,
    (∀ u₁, p.1.1 = some u₁ → u₁ < G₁.size) ∧ (∀ u₂, p.1.2 = some u₂ → u₂ < G₂.size)
  -- Every cached entry is in bounds, preserves minimum rank, and matches `op` semantics.
  memo_ok : ∀ o₁ o₂ out, st.memo.lookup (o₁, o₂) = some out →
    out < st.table.length ∧
    zPairRank π G₁ G₂ (o₁, o₂) ≤ idxRank π st.table out ∧
    (∀ x, evalZDDNode π st.table out x =
      op (evalOptZDD π G₁.nodes o₁ x) (evalOptZDD π G₂.nodes o₂ x))

/-- Appending nodes to `st.table` preserves `ZApplyInv.memo_ok`. -/
theorem zapply_memo_ok_append {n : Nat} {op : Bool → Bool → Bool} {π : Equiv.Perm (Fin n)}
    {G₁ G₂ : ZDD n} {table extra : List (BDDNode n)}
    {memo : List ((Option Nat × Option Nat) × Nat)}
    (hwo : WellOrderedNodes π table)
    (hmemo : ∀ o₁ o₂ out, memo.lookup (o₁, o₂) = some out →
      out < table.length ∧
      zPairRank π G₁ G₂ (o₁, o₂) ≤ idxRank π table out ∧
      (∀ x, evalZDDNode π table out x =
        op (evalOptZDD π G₁.nodes o₁ x) (evalOptZDD π G₂.nodes o₂ x)))
    (o₁ o₂ : Option Nat) (outVal : Nat) (h : memo.lookup (o₁, o₂) = some outVal) :
    outVal < (table ++ extra).length ∧
    zPairRank π G₁ G₂ (o₁, o₂) ≤ idxRank π (table ++ extra) outVal ∧
    (∀ x, evalZDDNode π (table ++ extra) outVal x =
      op (evalOptZDD π G₁.nodes o₁ x) (evalOptZDD π G₂.nodes o₂ x)) := by
  obtain ⟨hlt, hrk, hev⟩ := hmemo o₁ o₂ outVal h
  refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
  · rw [idxRank_append_of_lt π table extra hlt]; exact hrk
  · intro x; rw [evalZDDNode_append extra hwo hlt x]; exact hev x

/-- Unfolding `evalOptZDD` at rank `r = min r₁ r₂ < n`. -/
theorem evalOptZDD_at_rank {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) {o : Option Nat}
    (ho : ∀ u, o = some u → u < nodes.length) {r : Nat} (hr : r < n)
    (_hle : r ≤ optRank π nodes o) (x : Fin n → Bool) :
    let v := π ⟨r, hr⟩
    (r < optRank π nodes o → x v = true → evalOptZDD π nodes o x = false) ∧
    (∀ u (heq : o = some u), optRank π nodes o = r →
      ∃ lo hi, nodes[u]'(ho u heq) = .branch v lo hi ∧
        (x v = false → evalOptZDD π nodes o x = evalOptZDD π nodes (some lo) x) ∧
        (x v = true → evalOptZDD π nodes o x =
          (zerosInRange π 0 r x && evalOptZDD π nodes (some hi) (Function.update x v false)))) := by
  set v := π ⟨r, hr⟩
  constructor
  · intro hlt hxv
    cases o with
    | none => rfl
    | some u =>
      by_contra hne
      have ht : evalZDDNode π nodes u x = true := Bool.eq_true_of_not_eq_false hne
      have hlt' : (π.symm v).val < idxRank π nodes u := by simpa [v, optRank] using hlt
      have hff := eq_false_of_evalZDDNode_eq_true ht hlt'
      rw [hff] at hxv; cases hxv
  · intro u heq hrk
    subst heq
    have hu := ho u rfl
    cases hnd : nodes[u] with
    | sink _ =>
      simp [optRank, idxRank_getElem π nodes u hu, hnd, nodeRank] at hrk
      omega
    | branch v' lo hi =>
      simp only [optRank, idxRank_getElem π nodes u hu, hnd, nodeRank] at hrk
      have hv : v' = v := π.symm.injective (Fin.ext (by simp [v, hrk]))
      subst hv
      refine ⟨lo, hi, rfl, ?_, ?_⟩
      · intro hxv
        exact (evalZDDNode_branch_cases hwo hu hnd x).1 hxv
      · intro hxv
        simpa [evalOptZDD, hrk] using (evalZDDNode_branch_cases hwo hu hnd x).2 hxv

/-- Helper: if `evalOptZDD π nodes (some u) (Function.update x v false) = true` for `v = π ⟨r, hr⟩`
and `r < idxRank π nodes u`, then `zerosInRange π 0 r x = true`. -/
theorem zeros_before_of_evalOptZDD_upd {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    {u r : Nat} (hr : r < n) (hlt : r < idxRank π nodes u) (x : Fin n → Bool)
    (heval : evalOptZDD π nodes (some u) (Function.update x (π ⟨r, hr⟩) false) = true) :
    zerosInRange π 0 r x = true := by
  rw [zerosInRange_eq_true_iff]
  intro j _ hj
  have hne : j ≠ π ⟨r, hr⟩ := fun heq => by subst heq; simp at hj
  have hff := eq_false_of_evalZDDNode_eq_true heval (Nat.lt_trans hj hlt)
  rwa [Function.update_of_ne hne] at hff

private theorem zapplyInv_push {n : Nat} {op : Bool → Bool → Bool} {π : Equiv.Perm (Fin n)}
    {G₁ G₂ : ZDD n} {st : ZApplyState n} (hinv : ZApplyInv op π G₁ G₂ st)
    {table' extra : List (BDDNode n)} (hex : table' = st.table ++ extra) (hlen_ex : extra.length ≤ 1)
    (hwo' : WellOrderedNodes π table') (hnz' : NoZeroSuppressed table') (hndup' : NoDuplicate table')
    {o₁ o₂ : Option Nat} {out : Nat}
    (ho₁ : ∀ u, o₁ = some u → u < G₁.size) (ho₂ : ∀ u, o₂ = some u → u < G₂.size)
    (hfresh : (o₁, o₂) ∉ st.memo.map Prod.fst)
    (hout_lt : out < table'.length) (hout_rk : zPairRank π G₁ G₂ (o₁, o₂) ≤ idxRank π table' out)
    (hout_ev : ∀ x, evalZDDNode π table' out x =
      op (evalOptZDD π G₁.nodes o₁ x) (evalOptZDD π G₂.nodes o₂ x)) (m : Nat) :
    ZApplyInv op π G₁ G₂ ⟨table', ((o₁, o₂), out) :: st.memo, m⟩ where
  wo := hwo'; nz := hnz'; ndup := hndup'
  len_le := by have := hinv.len_le; rw [hex, List.length_append]; simp; omega
  keys_nodup := List.nodup_cons.mpr ⟨hfresh, hinv.keys_nodup⟩
  keys_lt := fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exacts [⟨ho₁, ho₂⟩, hinv.keys_lt p hp']
  memo_ok := fun a b out' hlk => by
    by_cases hab : (a, b) = (o₁, o₂)
    · cases hab; simp only [List.lookup_cons_self] at hlk
      have hout := Option.some.inj hlk; subst hout; exact ⟨hout_lt, hout_rk, hout_ev⟩
    · simp only [List.lookup, beq_false_of_ne hab] at hlk
      rw [hex]; exact zapply_memo_ok_append hinv.wo hinv.memo_ok a b out' hlk

private theorem apply_zero_branch_and {op : Bool → Bool → Bool} (hop : op false false = false)
    (z a b : Bool) : (z && op a b) = op (z && a) (z && b) := by cases z <;> simp [hop]

private theorem apply_zero_sink {op : Bool → Bool → Bool} (hop : op false false = false)
    (z a b : Bool) : (if op a b = true then z else false) =
      op (if a = true then z else false) (if b = true then z else false) := by
  cases z <;> cases a <;> cases b <;> simp [hop]

private theorem evalOptZDD_of_optRank_eq_n {n : Nat} {π : Equiv.Perm (Fin n)} {G : ZDD n}
    {o : Option Nat} (ho : ∀ u, o = some u → u < G.size) (hrk : optRank π G.nodes o = n)
    (x : Fin n → Bool) :
    evalOptZDD π G.nodes o x = if optSinkVal G.nodes o then zerosInRange π 0 n x else false := by
  cases o with
  | none => simp [optSinkVal, evalOptZDD]
  | some u =>
    have hu := ho u rfl
    cases hnd : G.nodes[u] with
    | sink b =>
      have hg : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
      simp only [optSinkVal, hg, evalOptZDD, evalZDDNode]
      rw [evalZDDNodeAt_sink π G.nodes hg x]; cases b <;> simp
    | branch v _ _ =>
      simp only [optRank, idxRank_getElem π G.nodes u hu, hnd, nodeRank] at hrk
      have hv := (π.symm v).isLt; omega

private theorem evalOptZDD_branch_info {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) {u r : Nat} (hu : u < nodes.length) (hr : r < n)
    (hrk : idxRank π nodes u = r) :
    ∃ lo hi, lo < nodes.length ∧ hi < nodes.length ∧ nodes[u] = .branch (π ⟨r, hr⟩) lo hi ∧
      r < idxRank π nodes lo ∧ r < idxRank π nodes hi ∧
      (∀ x, (x (π ⟨r, hr⟩) = false → evalOptZDD π nodes (some u) x = evalOptZDD π nodes (some lo) x) ∧
        (x (π ⟨r, hr⟩) = true → evalOptZDD π nodes (some u) x =
          (zerosInRange π 0 r x && evalOptZDD π nodes (some hi) (Function.update x (π ⟨r, hr⟩) false)))) := by
  have hrle : r ≤ optRank π nodes (some u) := by simp [optRank, hrk]
  obtain ⟨lo, hi, hnd, _, _⟩ :=
    (evalOptZDD_at_rank hwo (fun _ h => Option.some.inj h ▸ hu) hr hrle (fun _ => false)).2 u rfl hrk
  have hc := hwo u hu (π ⟨r, hr⟩) lo hi hnd
  refine ⟨lo, hi, hc.1, hc.2.1, hnd, by simpa using hc.2.2.1, by simpa using hc.2.2.2, fun x => ?_⟩
  obtain ⟨_, _, hnd', hf, ht⟩ :=
    (evalOptZDD_at_rank hwo (fun _ h => Option.some.inj h ▸ hu) hr hrle x).2 u rfl hrk
  rw [hnd] at hnd'; simp only [BDDNode.branch.injEq] at hnd'; rcases hnd' with ⟨_, rfl, rfl⟩; exact ⟨hf, ht⟩

/-- Shared step theorem for `zddApplyRec` across all 3 branching regimes (`r₁ < r₂`, `r₂ < r₁`,
and `r₁ = r₂`). -/
theorem zddApply_branch_combine {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n))
    (G₁ G₂ : ZDD n) {o₁ o₂ l₁ l₂ h₁ h₂ : Option Nat} {st st1 st2 : ZApplyState n} {loOut hiOut r : Nat}
    (hr : r < n) (hlook : st.memo.lookup (o₁, o₂) = none) (hr_pair : r = zPairRank π G₁ G₂ (o₁, o₂))
    (ho₁ : ∀ u, o₁ = some u → u < G₁.size) (ho₂ : ∀ u, o₂ = some u → u < G₂.size)
    (hrk_lo : r < zPairRank π G₁ G₂ (l₁, l₂)) (hrk_hi : r < zPairRank π G₁ G₂ (h₁, h₂))
    (ih1 : ZApplyInv op π G₁ G₂ st1 ∧ (∃ ex1, st1.table = st.table ++ ex1) ∧
      loOut < st1.table.length ∧ zPairRank π G₁ G₂ (l₁, l₂) ≤ idxRank π st1.table loOut ∧
      (∀ x, evalZDDNode π st1.table loOut x =
        op (evalOptZDD π G₁.nodes l₁ x) (evalOptZDD π G₂.nodes l₂ x)) ∧
      (∀ p ∈ st1.memo, p ∈ st.memo ∨ zPairRank π G₁ G₂ (l₁, l₂) ≤ zPairRank π G₁ G₂ p.1))
    (ih2 : ZApplyInv op π G₁ G₂ st2 ∧ (∃ ex2, st2.table = st1.table ++ ex2) ∧
      hiOut < st2.table.length ∧ zPairRank π G₁ G₂ (h₁, h₂) ≤ idxRank π st2.table hiOut ∧
      (∀ x, evalZDDNode π st2.table hiOut x =
        op (evalOptZDD π G₁.nodes h₁ x) (evalOptZDD π G₂.nodes h₂ x)) ∧
      (∀ p ∈ st2.memo, p ∈ st1.memo ∨ zPairRank π G₁ G₂ (h₁, h₂) ≤ zPairRank π G₁ G₂ p.1))
    (hsem : ∀ x, (let v := π ⟨r, hr⟩; if x v then zerosInRange π 0 r x &&
        op (evalOptZDD π G₁.nodes h₁ (Function.update x v false))
           (evalOptZDD π G₂.nodes h₂ (Function.update x v false))
      else op (evalOptZDD π G₁.nodes l₁ x) (evalOptZDD π G₂.nodes l₂ x)) =
      op (evalOptZDD π G₁.nodes o₁ x) (evalOptZDD π G₂.nodes o₂ x)) :
    let v := π ⟨r, hr⟩; let res := mkZNode st2.table (.branch v loOut hiOut)
    let st' : ZApplyState n := ⟨res.1, ((o₁, o₂), res.2) :: st2.memo, st2.misses + 1⟩
    ZApplyInv op π G₁ G₂ st' ∧ (∃ extra, st'.table = st.table ++ extra) ∧
    res.2 < st'.table.length ∧ zPairRank π G₁ G₂ (o₁, o₂) ≤ idxRank π st'.table res.2 ∧
    (∀ x, evalZDDNode π st'.table res.2 x =
      op (evalOptZDD π G₁.nodes o₁ x) (evalOptZDD π G₂.nodes o₂ x)) ∧
    (∀ p ∈ st'.memo, p ∈ st.memo ∨ zPairRank π G₁ G₂ (o₁, o₂) ≤ zPairRank π G₁ G₂ p.1) := by
  set v := π ⟨r, hr⟩; have hv_rk : (π.symm v).val = r := by simp [v]
  obtain ⟨hinv1, ⟨ex1, hex1⟩, hlo_lt, hlo_rk, hlo_ev, hm1⟩ := ih1
  obtain ⟨hinv2, ⟨ex2, hex2⟩, hhi_lt, hhi_rk, hhi_ev, hm2⟩ := ih2
  have hlo_rk2 : zPairRank π G₁ G₂ (l₁, l₂) ≤ idxRank π st2.table loOut := by
    rw [hex2, idxRank_append_of_lt π st1.table ex2 hlo_lt]; exact hlo_rk
  have hmk := mkZNode_invariants hinv2.wo hinv2.nz hinv2.ndup (nd := .branch v loOut hiOut)
    ⟨by rw [hex2, List.length_append]; omega, hhi_lt,
      hv_rk ▸ Nat.lt_of_lt_of_le hrk_lo hlo_rk2, hv_rk ▸ Nat.lt_of_lt_of_le hrk_hi hhi_rk⟩
  obtain ⟨ex3, hex3, hex3_len⟩ := mkZNode_extends st2.table (.branch v loOut hiOut)
  have hfresh : (o₁, o₂) ∉ st2.memo.map Prod.fst := fun hmem => by
    rw [List.mem_map] at hmem; obtain ⟨q, hq, hq_eq⟩ := hmem
    rcases hm2 q hq with hq1 | hgt2
    · rcases hm1 q hq1 with hq0 | hgt1
      · exact not_mem_map_fst_of_lookup_eq_none hlook (List.mem_map.mpr ⟨q, hq0, hq_eq⟩)
      · rw [hq_eq, ← hr_pair] at hgt1; omega
    · rw [hq_eq, ← hr_pair] at hgt2; omega
  have hout_rk : zPairRank π G₁ G₂ (o₁, o₂) ≤
      idxRank π (mkZNode st2.table (.branch v loOut hiOut)).1
        (mkZNode st2.table (.branch v loOut hiOut)).2 := by
    have hnr := hmk.2.2.2.2.1; simp only [nodeRank, hv_rk] at hnr; exact hr_pair ▸ hnr
  have hev_out : ∀ x, evalZDDNode π (mkZNode st2.table (.branch v loOut hiOut)).1
      (mkZNode st2.table (.branch v loOut hiOut)).2 x =
      op (evalOptZDD π G₁.nodes o₁ x) (evalOptZDD π G₂.nodes o₂ x) := fun x => by
    have h := hmk.2.2.2.2.2 x; dsimp only at h
    rw [h, hv_rk, hhi_ev (Function.update x v false), hex2,
      evalZDDNode_append ex2 hinv1.wo hlo_lt x, hlo_ev x]; exact hsem x
  refine ⟨zapplyInv_push hinv2 hex3 hex3_len hmk.1 hmk.2.1 hmk.2.2.1 ho₁ ho₂ hfresh
    hmk.2.2.2.1 hout_rk hev_out (st2.misses + 1),
    ⟨ex1 ++ ex2 ++ ex3, by rw [hex3, hex2, hex1]; simp [List.append_assoc]⟩,
    hmk.2.2.2.1, hout_rk, hev_out, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp'
  · exact Or.inr (Nat.le_refl _)
  · rcases hm2 p hp' with hp1 | hgt2
    · rcases hm1 p hp1 with hp0 | hgt1
      exacts [Or.inl hp0, Or.inr (Nat.le_trans (Nat.le_of_lt (hr_pair ▸ hrk_lo)) hgt1)]
    · exact Or.inr (Nat.le_trans (Nat.le_of_lt (hr_pair ▸ hrk_hi)) hgt2)

/-- Core induction proving soundness and memo-boundedness of `zddApplyRec`. -/
theorem zddApplyRec_spec {n : Nat} (op : Bool → Bool → Bool) (hop : op false false = false)
    (π : Equiv.Perm (Fin n)) (G₁ G₂ : ZDD n) (hwo₁ : WellOrderedZDD π G₁)
    (hwo₂ : WellOrderedZDD π G₂) :
    ∀ (fuel : Nat) (o₁ o₂ : Option Nat) (st : ZApplyState n),
      (∀ u₁, o₁ = some u₁ → u₁ < G₁.size) → (∀ u₂, o₂ = some u₂ → u₂ < G₂.size) →
      n + 1 - zPairRank π G₁ G₂ (o₁, o₂) ≤ fuel → ZApplyInv op π G₁ G₂ st →
      let (st', out) := zddApplyRec op π G₁ G₂ fuel o₁ o₂ st
      ZApplyInv op π G₁ G₂ st' ∧ (∃ extra, st'.table = st.table ++ extra) ∧
      out < st'.table.length ∧ zPairRank π G₁ G₂ (o₁, o₂) ≤ idxRank π st'.table out ∧
      (∀ x, evalZDDNode π st'.table out x =
        op (evalOptZDD π G₁.nodes o₁ x) (evalOptZDD π G₂.nodes o₂ x)) ∧
      (∀ p ∈ st'.memo, p ∈ st.memo ∨ zPairRank π G₁ G₂ (o₁, o₂) ≤ zPairRank π G₁ G₂ p.1)
  | 0, o₁, o₂, _, _, _, hfuel, _ => by
    have hle1 : optRank π G₁.nodes o₁ ≤ n := by
      cases o₁ with | none => exact Nat.le_refl n | some _ => exact idxRank_le _ _ _
    have hle : zPairRank π G₁ G₂ (o₁, o₂) ≤ n := Nat.le_trans (Nat.min_le_left _ _) hle1; omega
  | fuel + 1, o₁, o₂, st, ho₁, ho₂, hfuel, hinv => by
    have hwoNodes₁ := hwo₁.nodes_wo; have hwoNodes₂ := hwo₂.nodes_wo; unfold zddApplyRec
    cases hlook : st.memo.lookup (o₁, o₂) with
    | some out =>
      dsimp only; obtain ⟨hlt, hrk, hev⟩ := hinv.memo_ok o₁ o₂ out hlook
      exact ⟨hinv, ⟨[], by simp⟩, hlt, hrk, hev, fun _ hp => Or.inl hp⟩
    | none =>
      dsimp only; set r₁ := optRank π G₁.nodes o₁; set r₂ := optRank π G₂.nodes o₂; set r := min r₁ r₂
      have hr1_le : r₁ ≤ n := by cases o₁ with | none => exact Nat.le_refl n | some _ => exact idxRank_le _ _ _
      have hr2_le : r₂ ≤ n := by cases o₂ with | none => exact Nat.le_refl n | some _ => exact idxRank_le _ _ _
      have hr_pair : r = zPairRank π G₁ G₂ (o₁, o₂) := rfl
      by_cases hr : r < n
      · simp only [hr, ↓reduceDIte]; set v := π ⟨r, hr⟩
        by_cases hlt1 : r₁ < r₂
        · simp only [hlt1, ↓reduceDIte]; have hrr1 : r = r₁ := Nat.min_eq_left (Nat.le_of_lt hlt1)
          obtain ⟨u₁, hu1_eq⟩ := Option.ne_none_iff_exists'.mp
            (show o₁ ≠ none from fun h => by subst h; simp [r₁, optRank] at hlt1; omega)
          subst o₁; dsimp only; have hu1_lt := ho₁ u₁ rfl
          have hr1_eq : idxRank π G₁.nodes u₁ = r := hrr1.symm
          have hr_lt_r2 : r < optRank π G₂.nodes o₂ := hrr1 ▸ hlt1
          obtain ⟨lo₁, hi₁, hlo1_lt, hhi1_lt, hnd₁, hlo1_rk, hhi1_rk, hsem₁⟩ :=
            evalOptZDD_branch_info hwoNodes₁ hu1_lt hr hr1_eq
          have hrk_lo : r < zPairRank π G₁ G₂ (some lo₁, o₂) := lt_min hlo1_rk hr_lt_r2
          have hrk_hi : r < zPairRank π G₁ G₂ (some hi₁, none) := lt_min hhi1_rk hr
          rw [show G₁.nodes[u₁]? = some (.branch v lo₁ hi₁) by rw [List.getElem?_eq_getElem hu1_lt, hnd₁]]; dsimp only
          have ih1 := zddApplyRec_spec op hop π G₁ G₂ hwo₁ hwo₂ fuel (some lo₁) o₂ st
            (fun u h => Option.some.inj h ▸ hlo1_lt) ho₂ (by rw [← hr_pair] at hfuel; have := hrk_lo; omega) hinv
          have ih2 := zddApplyRec_spec op hop π G₁ G₂ hwo₁ hwo₂ fuel (some hi₁) none
            (zddApplyRec op π G₁ G₂ fuel (some lo₁) o₂ st).1 (fun u h => Option.some.inj h ▸ hhi1_lt)
            (fun _ h => by cases h) (by rw [← hr_pair] at hfuel; have := hrk_hi; omega) ih1.1
          refine zddApply_branch_combine op π G₁ G₂ hr hlook hr_pair ho₁ ho₂ hrk_lo hrk_hi ih1 ih2 fun x => ?_
          have h2 := (evalOptZDD_at_rank hwoNodes₂ ho₂ hr (Nat.le_of_lt hr_lt_r2) x).1 hr_lt_r2
          dsimp only; cases hxv : x (π ⟨r, hr⟩)
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [(hsem₁ x).1 hxv]
          · simp only [↓reduceIte]; rw [(hsem₁ x).2 hxv, h2 hxv, apply_zero_branch_and hop]
            simp only [evalOptZDD, Bool.and_false]
        · by_cases hlt2 : r₂ < r₁
          · simp only [hlt1, ↓reduceDIte, hlt2]; have hrr2 : r = r₂ := Nat.min_eq_right (Nat.le_of_lt hlt2)
            obtain ⟨u₂, hu2_eq⟩ := Option.ne_none_iff_exists'.mp
              (show o₂ ≠ none from fun h => by subst h; simp [r₂, optRank] at hlt2; omega)
            subst o₂; dsimp only; have hu2_lt := ho₂ u₂ rfl
            have hr2_eq : idxRank π G₂.nodes u₂ = r := hrr2.symm
            have hr_lt_r1 : r < optRank π G₁.nodes o₁ := hrr2 ▸ hlt2
            obtain ⟨lo₂, hi₂, hlo2_lt, hhi2_lt, hnd₂, hlo2_rk, hhi2_rk, hsem₂⟩ :=
              evalOptZDD_branch_info hwoNodes₂ hu2_lt hr hr2_eq
            have hrk_lo : r < zPairRank π G₁ G₂ (o₁, some lo₂) := lt_min hr_lt_r1 hlo2_rk
            have hrk_hi : r < zPairRank π G₁ G₂ (none, some hi₂) := lt_min hr hhi2_rk
            rw [show G₂.nodes[u₂]? = some (.branch v lo₂ hi₂) by rw [List.getElem?_eq_getElem hu2_lt, hnd₂]]; dsimp only
            have ih1 := zddApplyRec_spec op hop π G₁ G₂ hwo₁ hwo₂ fuel o₁ (some lo₂) st
              ho₁ (fun u h => Option.some.inj h ▸ hlo2_lt) (by rw [← hr_pair] at hfuel; have := hrk_lo; omega) hinv
            have ih2 := zddApplyRec_spec op hop π G₁ G₂ hwo₁ hwo₂ fuel none (some hi₂)
              (zddApplyRec op π G₁ G₂ fuel o₁ (some lo₂) st).1 (fun _ h => by cases h)
              (fun u h => Option.some.inj h ▸ hhi2_lt) (by rw [← hr_pair] at hfuel; have := hrk_hi; omega) ih1.1
            refine zddApply_branch_combine op π G₁ G₂ hr hlook hr_pair ho₁ ho₂ hrk_lo hrk_hi ih1 ih2 fun x => ?_
            have h1 := (evalOptZDD_at_rank hwoNodes₁ ho₁ hr (Nat.le_of_lt hr_lt_r1) x).1 hr_lt_r1
            dsimp only; cases hxv : x (π ⟨r, hr⟩)
            · simp only [Bool.false_eq_true, ↓reduceIte]; rw [(hsem₂ x).1 hxv]
            · simp only [↓reduceIte]; rw [(hsem₂ x).2 hxv, h1 hxv, apply_zero_branch_and hop]
              simp only [evalOptZDD, Bool.and_false]
          · simp only [hlt1, ↓reduceDIte, hlt2]
            have hr1_eq : optRank π G₁.nodes o₁ = r := by omega
            have hr2_eq : optRank π G₂.nodes o₂ = r := by omega
            obtain ⟨u₁, hu1_eq⟩ := Option.ne_none_iff_exists'.mp
              (show o₁ ≠ none from fun h => by subst h; simp [optRank] at hr1_eq; omega)
            obtain ⟨u₂, hu2_eq⟩ := Option.ne_none_iff_exists'.mp
              (show o₂ ≠ none from fun h => by subst h; simp [optRank] at hr2_eq; omega)
            subst o₁ o₂; dsimp only; have hu1_lt := ho₁ u₁ rfl; have hu2_lt := ho₂ u₂ rfl
            obtain ⟨lo₁, hi₁, hlo1_lt, hhi1_lt, hnd₁, hlo1_rk, hhi1_rk, hsem₁⟩ :=
              evalOptZDD_branch_info hwoNodes₁ hu1_lt hr (by simpa [optRank] using hr1_eq)
            obtain ⟨lo₂, hi₂, hlo2_lt, hhi2_lt, hnd₂, hlo2_rk, hhi2_rk, hsem₂⟩ :=
              evalOptZDD_branch_info hwoNodes₂ hu2_lt hr (by simpa [optRank] using hr2_eq)
            have hrk_lo : r < zPairRank π G₁ G₂ (some lo₁, some lo₂) := lt_min hlo1_rk hlo2_rk
            have hrk_hi : r < zPairRank π G₁ G₂ (some hi₁, some hi₂) := lt_min hhi1_rk hhi2_rk
            rw [show G₁.nodes[u₁]? = some (.branch v lo₁ hi₁) by rw [List.getElem?_eq_getElem hu1_lt, hnd₁],
                show G₂.nodes[u₂]? = some (.branch v lo₂ hi₂) by rw [List.getElem?_eq_getElem hu2_lt, hnd₂]]
            dsimp only
            have ih1 := zddApplyRec_spec op hop π G₁ G₂ hwo₁ hwo₂ fuel (some lo₁) (some lo₂) st
              (fun u h => Option.some.inj h ▸ hlo1_lt) (fun u h => Option.some.inj h ▸ hlo2_lt)
              (by rw [← hr_pair] at hfuel; have := hrk_lo; omega) hinv
            have ih2 := zddApplyRec_spec op hop π G₁ G₂ hwo₁ hwo₂ fuel (some hi₁) (some hi₂)
              (zddApplyRec op π G₁ G₂ fuel (some lo₁) (some lo₂) st).1
              (fun u h => Option.some.inj h ▸ hhi1_lt) (fun u h => Option.some.inj h ▸ hhi2_lt)
              (by rw [← hr_pair] at hfuel; have := hrk_hi; omega) ih1.1
            refine zddApply_branch_combine op π G₁ G₂ hr hlook hr_pair ho₁ ho₂ hrk_lo hrk_hi ih1 ih2 fun x => ?_
            dsimp only; cases hxv : x (π ⟨r, hr⟩)
            · simp only [Bool.false_eq_true, ↓reduceIte]; rw [(hsem₁ x).1 hxv, (hsem₂ x).1 hxv]
            · simp only [↓reduceIte]; rw [(hsem₁ x).2 hxv, (hsem₂ x).2 hxv]; exact apply_zero_branch_and hop _ _ _
      · simp only [hr, ↓reduceDIte]
        have hr1_n : optRank π G₁.nodes o₁ = n := by omega
        have hr2_n : optRank π G₂.nodes o₂ = n := by omega
        set b₁ := optSinkVal G₁.nodes o₁; set b₂ := optSinkVal G₂.nodes o₂
        have hmk := mkZNode_invariants hinv.wo hinv.nz hinv.ndup (nd := .sink (op b₁ b₂)) trivial
        obtain ⟨extra, hextra, hextra_len⟩ := mkZNode_extends st.table (.sink (op b₁ b₂))
        have hev_out : ∀ x, evalZDDNode π (mkZNode st.table (.sink (op b₁ b₂))).1
            (mkZNode st.table (.sink (op b₁ b₂))).2 x =
            op (evalOptZDD π G₁.nodes o₁ x) (evalOptZDD π G₂.nodes o₂ x) := fun x => by
          have h := hmk.2.2.2.2.2 x; dsimp only at h
          rw [h, evalOptZDD_of_optRank_eq_n ho₁ hr1_n x, evalOptZDD_of_optRank_eq_n ho₂ hr2_n x]
          exact apply_zero_sink hop (zerosInRange π 0 n x) b₁ b₂
        have hout_rk : zPairRank π G₁ G₂ (o₁, o₂) ≤
            idxRank π (mkZNode st.table (.sink (op b₁ b₂))).1 (mkZNode st.table (.sink (op b₁ b₂))).2 := by
          have := hmk.2.2.2.2.1; simp [nodeRank, zPairRank, hr1_n, hr2_n] at this ⊢; exact this
        refine ⟨zapplyInv_push hinv hextra hextra_len hmk.1 hmk.2.1 hmk.2.2.1 ho₁ ho₂
          (not_mem_map_fst_of_lookup_eq_none hlook) hmk.2.2.2.1 hout_rk hev_out (st.misses + 1),
          ⟨extra, hextra⟩, hmk.2.2.2.1, hout_rk, hev_out, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'; exacts [Or.inr (Nat.le_refl _), Or.inl hp']

/-- Empty `ZApplyState` satisfies `ZApplyInv`. -/
theorem zapplyInv_empty {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n))
    (G₁ G₂ : ZDD n) : ZApplyInv op π G₁ G₂ ⟨[], [], 0⟩ where
  wo := fun _ hu => by cases hu
  nz := fun _ hu => by cases hu
  ndup := fun _ _ hu => by cases hu
  len_le := Nat.le_refl 0; keys_nodup := List.nodup_nil
  keys_lt := fun _ hp => by cases hp
  memo_ok := fun _ _ _ h => by cases h

/-- Full soundness, canonicity, and `(G₁.size + 1) * (G₂.size + 1)` size bound for `zddApply`. -/
theorem zddApply_spec {n : Nat} (op : Bool → Bool → Bool) (hop : op false false = false)
    {π : Equiv.Perm (Fin n)} {G₁ G₂ : ZDD n}
    (hwo₁ : WellOrderedZDD π G₁) (hwo₂ : WellOrderedZDD π G₂) :
    IsReducedZDD π (zddApply op π G₁ G₂) ∧
    (∀ x, evalZDD π (zddApply op π G₁ G₂) x = op (evalZDD π G₁ x) (evalZDD π G₂ x)) ∧
    (zddApply op π G₁ G₂).size ≤ (G₁.size + 1) * (G₂.size + 1) := by
  have h := zddApplyRec_spec op hop π G₁ G₂ hwo₁ hwo₂ (n + 1) (some G₁.root) (some G₂.root)
    ⟨[], [], 0⟩ (fun _ h => Option.some.inj h ▸ hwo₁.root_lt)
    (fun _ h => Option.some.inj h ▸ hwo₂.root_lt) (by omega) (zapplyInv_empty op π G₁ G₂)
  unfold zddApply
  rcases hres : zddApplyRec op π G₁ G₂ (n + 1) (some G₁.root) (some G₂.root) ⟨[], [], 0⟩ with ⟨st, root⟩
  rw [hres] at h; dsimp only at h
  have hwoRaw : WellOrderedZDD π ⟨st.table, root⟩ := ⟨h.2.2.1, h.1.wo⟩
  let S₁ : Finset (Option Nat) := insert none ((Finset.range G₁.size).image some)
  let S₂ : Finset (Option Nat) := insert none ((Finset.range G₂.size).image some)
  have hsub : (st.memo.map Prod.fst).toFinset ⊆ S₁ ×ˢ S₂ := fun q hk => by
    rw [List.mem_toFinset, List.mem_map] at hk; obtain ⟨p, hp, rfl⟩ := hk
    have hlt := h.1.keys_lt p hp; rw [Finset.mem_product]; constructor
    · cases ho1 : p.1.1 <;> [exact Finset.mem_insert_self _ _;
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (hlt.1 _ ho1), rfl⟩)]
    · cases ho2 : p.1.2 <;> [exact Finset.mem_insert_self _ _;
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (hlt.2 _ ho2), rfl⟩)]
  have hc1 : S₁.card ≤ G₁.size + 1 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans_eq (Finset.card_range G₁.size)) 1)
  have hc2 : S₂.card ≤ G₂.size + 1 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans_eq (Finset.card_range G₂.size)) 1)
  have hcard : st.memo.length ≤ (G₁.size + 1) * (G₂.size + 1) := by
    rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup h.1.keys_nodup]
    exact (Finset.card_le_card hsub).trans ((Finset.card_product S₁ S₂).le.trans (Nat.mul_le_mul hc1 hc2))
  exact ⟨⟨pruneUnreachableZDD_wellOrdered hwoRaw, pruneUnreachableZDD_allReachable hwoRaw,
      pruneUnreachableZDD_noZeroSuppressed hwoRaw h.1.nz, pruneUnreachableZDD_noDuplicate hwoRaw h.1.ndup⟩,
    fun x => by rw [pruneUnreachableZDD_eval hwoRaw x]; exact h.2.2.2.2.1 x,
    Nat.le_trans (pruneUnreachableZDD_size_le _) (Nat.le_trans h.1.len_le hcard)⟩

/-- `zddSize` bound for any `op` with `op false false = false`:
`zddSize π (fun x => op (f x) (g x)) ≤ (zddSize π f + 1) * (zddSize π g + 1)`. -/
theorem zddSize_apply_le {n : Nat} (op : Bool → Bool → Bool) (hop : op false false = false)
    (π : Equiv.Perm (Fin n)) (f g : (Fin n → Bool) → Bool) :
    zddSize π (fun x => op (f x) (g x)) ≤ (zddSize π f + 1) * (zddSize π g + 1) := by
  have hf := canonicalZDD_spec π f; have hg := canonicalZDD_spec π g
  have hap := zddApply_spec op hop hf.1.wellOrdered hg.1.wellOrdered
  exact Nat.le_trans (zddSize_le_of_wellOrdered hap.1.wellOrdered
    fun x => by rw [hap.2.1 x, hf.2 x, hg.2 x]) hap.2.2

/-- Polynomial ZDD size bound for intersection (`F ∩ G`). -/
theorem zddSize_inter_le {n : Nat} (π : Equiv.Perm (Fin n)) (f g : (Fin n → Bool) → Bool) :
    zddSize π (fun x => f x && g x) ≤ (zddSize π f + 1) * (zddSize π g + 1) :=
  zddSize_apply_le (· && ·) rfl π f g

/-- Polynomial ZDD size bound for difference (`F \ G`). -/
theorem zddSize_diff_le {n : Nat} (π : Equiv.Perm (Fin n)) (f g : (Fin n → Bool) → Bool) :
    zddSize π (fun x => f x && !g x) ≤ (zddSize π f + 1) * (zddSize π g + 1) :=
  zddSize_apply_le (fun a b => a && !b) rfl π f g

/-- Polynomial ZDD size bound for union (`F ∪ G`). -/
theorem zddSize_union_le {n : Nat} (π : Equiv.Perm (Fin n)) (f g : (Fin n → Bool) → Bool) :
    zddSize π (fun x => f x || g x) ≤ (zddSize π f + 1) * (zddSize π g + 1) :=
  zddSize_apply_le (· || ·) rfl π f g

/-- **Lemma 8 (Nakamura et al. 2024):** If `G ⊆ F` (pointwise `g x = true → f x = true`), then
`zddSize π g ≤ (zddSize π f + 1) * (zddSize π (fun x => f x && !g x) + 1)`. -/
theorem nakamura24_lemma8 {n : Nat} (π : Equiv.Perm (Fin n)) (f g : (Fin n → Bool) → Bool)
    (hsub : ∀ x, g x = true → f x = true) :
    zddSize π g ≤ (zddSize π f + 1) * (zddSize π (fun x => f x && !g x) + 1) := by
  have heq : g = fun x => f x && !(f x && !g x) := funext fun x => by
    cases hgx : g x <;> [simp; simp [hsub x hgx]]
  conv_lhs => rw [heq]
  exact zddSize_diff_le π f (fun x => f x && !g x)

/-- Conditioning Boolean function (`Definition 13` of Nakamura et al. 2024):
`F|_{Y, Y'} = {S ⊆ X \ (Y ∪ Y') | S ∪ Y ∈ F}`. -/
def condFun {n : Nat} (Y Y' : Finset (Fin n)) (f : (Fin n → Bool) → Bool) : (Fin n → Bool) → Bool := fun x =>
  decide (∀ j : Fin n, (j ∈ Y ∨ j ∈ Y') → x j = false) && f (fun j => if j ∈ Y then true else x j)

/-- On set indicators `famAssign S`, `condFun Y Y' (familyToBool F)` matches Definition 13:
`S ∈ F|_{Y, Y'} ↔ Disjoint S (Y ∪ Y') ∧ S ∪ Y ∈ F`. -/
theorem condFun_familyToBool_iff {n : Nat} (Y Y' : Finset (Fin n)) (F : SetFamily n) (S : Finset (Fin n)) :
    condFun Y Y' (familyToBool F) (famAssign S) = true ↔ Disjoint S (Y ∪ Y') ∧ S ∪ Y ∈ F := by
  unfold condFun familyToBool; simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.disjoint_left, Finset.mem_union]
  have hsup : supportSet (fun j => if j ∈ Y then true else famAssign S j) = S ∪ Y := by
    ext j; simp only [mem_supportSet, Finset.mem_union, famAssign_apply]; by_cases hj : j ∈ Y <;> simp [hj]
  rw [hsup]; constructor
  · rintro ⟨h1, h2⟩; refine ⟨fun j hjS hjYY => by have := h1 j hjYY; simp [famAssign, hjS] at this, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hjYY => by have hjS : j ∉ S := fun hs => h1 hs hjYY; simp [famAssign, hjS], h2⟩

/-- Checks whether any variable in `S : Finset (Fin n)` has `π`-rank in `[lo, hi)`. -/
def hasInRange {n : Nat} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (lo hi : Nat) : Bool :=
  (List.range n).any fun k => if hk : k < n then (lo ≤ k && k < hi) && decide (π ⟨k, hk⟩ ∈ S) else false

/-- `hasInRange π S lo hi = true` iff some `j ∈ S` satisfies `lo ≤ (π.symm j).val < hi`. -/
theorem hasInRange_eq_true_iff {n : Nat} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (lo hi : Nat) :
    hasInRange π S lo hi = true ↔ ∃ j ∈ S, lo ≤ (π.symm j).val ∧ (π.symm j).val < hi := by
  unfold hasInRange; simp only [List.any_eq_true, List.mem_range]; constructor
  · rintro ⟨k, hk, hcond⟩; simp only [hk, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨π ⟨k, hk⟩, hcond.2, by simpa using hcond.1.1, by simpa using hcond.1.2⟩
  · rintro ⟨j, hjS, hlo, hhi⟩; exact ⟨(π.symm j).val, (π.symm j).isLt, by simp [(π.symm j).isLt, hlo, hhi, hjS]⟩

/-- State threaded through memoized ZDD conditioning `condRec`. -/
structure CondState (n : Nat) where
  -- Output table (index `0` is initialized to `.sink false`).
  table : List (BDDNode n)
  -- Memoization cache mapping `G`-vertex index `u` to output table index.
  memo : List (Nat × Nat)

/-- Memoized ZDD conditioning recursion `condRec`. -/
def condRec {n : Nat} (π : Equiv.Perm (Fin n)) (Y Y' : Finset (Fin n)) (G : ZDD n) :
    Nat → Nat → CondState n → CondState n × Nat
  | 0, _, st => (st, 0)
  | fuel + 1, u, st =>
    match st.memo.lookup u with
    | some out => (st, out)
    | none =>
      match G.nodes[u]? with
      | some (.sink false) => (⟨st.table, (u, 0) :: st.memo⟩, 0)
      | some (.sink true) => let res := mkZNode st.table (.sink true); (⟨res.1, (u, res.2) :: st.memo⟩, res.2)
      | some (.branch v lo hi) =>
        let rv := (π.symm v).val
        if v ∈ Y then
          if hasInRange π Y (rv + 1) (idxRank π G.nodes hi) then (⟨st.table, (u, 0) :: st.memo⟩, 0)
          else let (st1, hiOut) := condRec π Y Y' G fuel hi st; (⟨st1.table, (u, hiOut) :: st1.memo⟩, hiOut)
        else if v ∈ Y' then
          if hasInRange π Y (rv + 1) (idxRank π G.nodes lo) then (⟨st.table, (u, 0) :: st.memo⟩, 0)
          else let (st1, loOut) := condRec π Y Y' G fuel lo st; (⟨st1.table, (u, loOut) :: st1.memo⟩, loOut)
        else
          let (st1, loOut) :=
            if hasInRange π Y (rv + 1) (idxRank π G.nodes lo) then (st, 0) else condRec π Y Y' G fuel lo st
          let (st2, hiOut) :=
            if hasInRange π Y (rv + 1) (idxRank π G.nodes hi) then (st1, 0) else condRec π Y Y' G fuel hi st1
          let res := mkZNode st2.table (.branch v loOut hiOut); (⟨res.1, (u, res.2) :: st2.memo⟩, res.2)
      | none => (st, 0)

/-- Constructive ZDD conditioning `G|_{Y, Y'}` preserving reducedness and adding at most `1`
node (`size ≤ G.size + 1`). -/
def condZDD {n : Nat} (π : Equiv.Perm (Fin n)) (Y Y' : Finset (Fin n)) (G : ZDD n) : ZDD n :=
  if hasInRange π Y 0 (idxRank π G.nodes G.root) then ZDD.const n false
  else let (st, root) := condRec π Y Y' G (n + 1) G.root ⟨[.sink false], []⟩; pruneUnreachableZDD ⟨st.table, root⟩

/-- Exact semantics of conditioned vertex `u` at its own rank threshold `idxRank π G.nodes u`. -/
def condNodeEval {n : Nat} (π : Equiv.Perm (Fin n)) (Y Y' : Finset (Fin n))
    (nodes : List (BDDNode n)) (u : Nat) (x : Fin n → Bool) : Bool :=
  zerosInRange π 0 (idxRank π nodes u) x &&
    decide (∀ j : Fin n, idxRank π nodes u ≤ (π.symm j).val → (j ∈ Y ∨ j ∈ Y') → x j = false) &&
    evalZDDNode π nodes u (fun j => if j ∈ Y ∧ idxRank π nodes u ≤ (π.symm j).val then true else x j)

/-- Invariant maintained across `condRec`. -/
structure CondInv {n : Nat} (π : Equiv.Perm (Fin n)) (Y Y' : Finset (Fin n)) (G : ZDD n)
    (st : CondState n) : Prop where
  -- Table is non-empty with index `0` equal to `.sink false`.
  zero_sink : st.table[0]? = some (.sink false)
  -- Table is strictly `π`-ordered.
  wo : WellOrderedNodes π st.table
  -- Table satisfies zero suppression.
  nz : NoZeroSuppressed st.table
  -- Table has no duplicate entries.
  ndup : NoDuplicate st.table
  -- Table length is at most `1 + st.memo.length`.
  len_le : st.table.length ≤ 1 + st.memo.length
  -- Keys in `st.memo` are duplicate-free.
  keys_nodup : (st.memo.map Prod.fst).Nodup
  -- Every key in `st.memo` is in bounds of `G`.
  keys_lt : ∀ p ∈ st.memo, p.1 < G.size
  -- Every cached entry respects rank monotonicity and computes `condNodeEval`.
  memo_ok : ∀ u out, st.memo.lookup u = some out →
    out < st.table.length ∧ idxRank π G.nodes u ≤ idxRank π st.table out ∧
    (∀ x, evalZDDNode π st.table out x = condNodeEval π Y Y' G.nodes u x)
  -- No output vertex tests any conditioned variable in `Y ∪ Y'`.
  no_cond_var : ∀ nd ∈ st.table, ∀ v lo hi, nd = .branch v lo hi → v ∉ Y ∧ v ∉ Y'

/-- Appending nodes to `st.table` preserves `CondInv.memo_ok`. -/
theorem cond_memo_ok_append {n : Nat} {π : Equiv.Perm (Fin n)} {Y Y' : Finset (Fin n)}
    {G : ZDD n} {table extra : List (BDDNode n)} {memo : List (Nat × Nat)}
    (hwo : WellOrderedNodes π table)
    (hmemo : ∀ u out, memo.lookup u = some out →
      out < table.length ∧ idxRank π G.nodes u ≤ idxRank π table out ∧
      (∀ x, evalZDDNode π table out x = condNodeEval π Y Y' G.nodes u x))
    (u out : Nat) (h : memo.lookup u = some out) :
    out < (table ++ extra).length ∧ idxRank π G.nodes u ≤ idxRank π (table ++ extra) out ∧
    (∀ x, evalZDDNode π (table ++ extra) out x = condNodeEval π Y Y' G.nodes u x) := by
  obtain ⟨hlt, hrk, hev⟩ := hmemo u out h
  exact ⟨by rw [List.length_append]; omega, by rw [idxRank_append_of_lt π table extra hlt]; exact hrk,
    fun x => by rw [evalZDDNode_append extra hwo hlt x]; exact hev x⟩

private theorem condInv_push {n : Nat} {π : Equiv.Perm (Fin n)} {Y Y' : Finset (Fin n)}
    {G : ZDD n} {st : CondState n} (hinv : CondInv π Y Y' G st)
    {table' extra : List (BDDNode n)} (hex : table' = st.table ++ extra) (hlen_ex : extra.length ≤ 1)
    (hwo' : WellOrderedNodes π table') (hnz' : NoZeroSuppressed table') (hndup' : NoDuplicate table')
    (hno_cv' : ∀ nd ∈ table', ∀ v lo hi, nd = .branch v lo hi → v ∉ Y ∧ v ∉ Y')
    {u out : Nat} (hu : u < G.size) (hfresh : u ∉ st.memo.map Prod.fst)
    (hout_lt : out < table'.length) (hout_rk : idxRank π G.nodes u ≤ idxRank π table' out)
    (hout_ev : ∀ x, evalZDDNode π table' out x = condNodeEval π Y Y' G.nodes u x) :
    CondInv π Y Y' G ⟨table', (u, out) :: st.memo⟩ where
  zero_sink := by
    have h0lt : 0 < st.table.length := by
      cases h0 : st.table[0]? with
      | none => rw [hinv.zero_sink] at h0; cases h0
      | some _ => exact List.length_pos_of_ne_nil fun hn => by simp [hn] at h0
    rw [hex, List.getElem?_append_left h0lt]; exact hinv.zero_sink
  wo := hwo'; nz := hnz'; ndup := hndup'
  len_le := by have := hinv.len_le; rw [hex, List.length_append]; simp; omega
  keys_nodup := List.nodup_cons.mpr ⟨hfresh, hinv.keys_nodup⟩
  keys_lt := fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exacts [hu, hinv.keys_lt p hp']
  memo_ok := fun a out' hlk => by
    by_cases hau : a = u
    · subst hau; simp only [List.lookup_cons_self] at hlk
      have hout := Option.some.inj hlk; subst hout; exact ⟨hout_lt, hout_rk, hout_ev⟩
    · simp only [List.lookup, beq_false_of_ne hau] at hlk
      rw [hex]; exact cond_memo_ok_append hinv.wo hinv.memo_ok a out' hlk
  no_cond_var := hno_cv'

private theorem condNodeEval_child_false {n : Nat} {π : Equiv.Perm (Fin n)}
    {Y Y' : Finset (Fin n)} {nodes : List (BDDNode n)} {r c : Nat} (hrc : r < idxRank π nodes c) {x : Fin n → Bool}
    (hcond : ¬ (zerosInRange π 0 r x = true ∧
      ∀ j : Fin n, r ≤ (π.symm j).val → (j ∈ Y ∨ j ∈ Y') → x j = false)) :
    condNodeEval π Y Y' nodes c x = false := by
  apply Bool.eq_false_iff.mpr; intro ht; unfold condNodeEval at ht
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht; apply hcond; refine ⟨?_, fun j hj hy => ?_⟩
  · rw [zerosInRange_eq_true_iff]; intro j _ hj
    exact (zerosInRange_eq_true_iff π 0 (idxRank π nodes c) x).mp ht.1.1 j (Nat.zero_le _) (Nat.lt_trans hj hrc)
  · by_cases hjc : idxRank π nodes c ≤ (π.symm j).val
    · exact ht.1.2 j hjc hy
    · exact (zerosInRange_eq_true_iff π 0 (idxRank π nodes c) x).mp ht.1.1 j (Nat.zero_le _) (by omega)

/-- Helper: unfolding `evalZDDNode` at branch node `u = .branch v lo hi` onto child `c`. -/
theorem condNodeEval_child_bridge {n : Nat} {π : Equiv.Perm (Fin n)}
    {Y Y' : Finset (Fin n)} {nodes : List (BDDNode n)} (hwo : WellOrderedNodes π nodes)
    {u c : Nat} (_hu : u < nodes.length) (_hc_lt : c < nodes.length)
    {v : Fin n} (_hrk_u : idxRank π nodes u = (π.symm v).val)
    (hrc : (π.symm v).val < idxRank π nodes c)
    (x : Fin n → Bool) (hz0 : zerosInRange π 0 (π.symm v).val x = true)
    (hxv : x v = false)
    (hall : ∀ j : Fin n, idxRank π nodes u ≤ (π.symm j).val → (j ∈ Y ∨ j ∈ Y') → x j = false) :
    (hasInRange π Y ((π.symm v).val + 1) (idxRank π nodes c) = true →
      evalZDDNode π nodes c
        (Function.update (fun j => if j ∈ Y ∧ (π.symm v).val ≤ (π.symm j).val then true else x j)
          v false) = false) ∧
    (hasInRange π Y ((π.symm v).val + 1) (idxRank π nodes c) = false →
      evalZDDNode π nodes c
        (Function.update (fun j => if j ∈ Y ∧ (π.symm v).val ≤ (π.symm j).val then true else x j)
          v false) = condNodeEval π Y Y' nodes c x) := by
  set y : Fin n → Bool :=
    Function.update (fun j => if j ∈ Y ∧ (π.symm v).val ≤ (π.symm j).val then true else x j) v false
  have hy_agree : ∀ j : Fin n, idxRank π nodes c ≤ (π.symm j).val →
      y j = (if j ∈ Y ∧ idxRank π nodes c ≤ (π.symm j).val then true else x j) := fun j hj => by
    have hne : j ≠ v := fun heq => by subst heq; omega
    simp only [y, Function.update_of_ne hne, hj, Nat.le_trans (Nat.le_of_lt hrc) hj]
  constructor
  · intro hskip; obtain ⟨w, hwY, _, hhi⟩ := (hasInRange_eq_true_iff _ _ _ _).mp hskip
    by_contra hne; have hff := eq_false_of_evalZDDNode_eq_true (Bool.eq_true_of_not_eq_false hne) hhi
    have hwv : w ≠ v := fun heq => by subst heq; omega
    dsimp only [y] at hff; rw [Function.update_of_ne hwv] at hff
    simp only [hwY, show (π.symm v).val ≤ (π.symm w).val by omega, and_self, ↓reduceIte] at hff; cases hff
  · intro hnoskip
    have hnoskip' : ∀ j ∈ Y, ¬ ((π.symm v).val + 1 ≤ (π.symm j).val ∧ (π.symm j).val < idxRank π nodes c) :=
      fun j hj ⟨h1, h2⟩ => by
        have ht := (hasInRange_eq_true_iff π Y ((π.symm v).val + 1) (idxRank π nodes c)).mpr ⟨j, hj, h1, h2⟩
        rw [ht] at hnoskip; cases hnoskip
    have hzc : zerosInRange π 0 (idxRank π nodes c) y = zerosInRange π 0 (idxRank π nodes c) x := by
      rw [Bool.eq_iff_iff, zerosInRange_eq_true_iff, zerosInRange_eq_true_iff]
      constructor <;> intro hz j _ hj
      · by_cases hjv : j = v
        · subst hjv; exact hxv
        · by_cases hlt : (π.symm j).val < (π.symm v).val
          · exact (zerosInRange_eq_true_iff π 0 (π.symm v).val x).mp hz0 j (Nat.zero_le _) hlt
          · have hgt : (π.symm v).val + 1 ≤ (π.symm j).val := by
              have : (π.symm j).val ≠ (π.symm v).val := fun e => hjv (π.symm.injective (Fin.ext e)); omega
            have hyj := hz j (Nat.zero_le _) hj; dsimp only [y] at hyj; rw [Function.update_of_ne hjv] at hyj
            by_cases hcon : j ∈ Y ∧ (π.symm v).val ≤ (π.symm j).val
            · exact absurd ⟨hgt, hj⟩ (hnoskip' j hcon.1)
            · simp only [hcon, ↓reduceIte] at hyj; exact hyj
      · by_cases hjv : j = v
        · subst hjv; simp [y]
        · have hxj := hz j (Nat.zero_le _) hj; dsimp only [y]; rw [Function.update_of_ne hjv]
          by_cases hcon : j ∈ Y ∧ (π.symm v).val ≤ (π.symm j).val
          · have : (π.symm j).val ≠ (π.symm v).val := fun e => hjv (π.symm.injective (Fin.ext e))
            exact absurd ⟨by omega, hj⟩ (hnoskip' j hcon.1)
          · simp only [hcon, ↓reduceIte]; exact hxj
    have hloc := evalZDDLocal_eq_of_agree_ge_rank hwo (n - idxRank π nodes c) c _hc_lt y _ (Nat.le_refl _) hy_agree
    have hdec : decide (∀ j : Fin n, idxRank π nodes c ≤ (π.symm j).val → (j ∈ Y ∨ j ∈ Y') → x j = false) = true :=
      decide_eq_true (fun j hj hy => hall j (by omega) hy)
    unfold condNodeEval evalZDDNode evalZDDNodeAt; rw [hdec, Bool.and_true, hzc, hloc]
    by_cases hzc_x : zerosInRange π 0 (idxRank π nodes c) x = true
    · have hzy : zerosInRange π 0 (idxRank π nodes c)
          (fun j => if j ∈ Y ∧ idxRank π nodes c ≤ (π.symm j).val then true else x j) = true := by
        rw [zerosInRange_eq_true_iff]; intro j _ hj
        have hnot : ¬ idxRank π nodes c ≤ (π.symm j).val := by omega
        simp [hnot, (zerosInRange_eq_true_iff π 0 (idxRank π nodes c) x).mp hzc_x j (Nat.zero_le _) hj]
      rw [hzc_x, hzy]; simp
    · simp [Bool.eq_false_of_not_eq_true hzc_x]

private theorem condRec_skip_zero {n : Nat} {π : Equiv.Perm (Fin n)} {Y Y' : Finset (Fin n)}
    {G : ZDD n} {st : CondState n} (hinv : CondInv π Y Y' G st)
    {u : Nat} (hu : u < G.size) (hfresh : u ∉ st.memo.map Prod.fst)
    (h0lt : 0 < st.table.length) (hrk0 : idxRank π st.table 0 = n)
    (hev_out : ∀ x, evalZDDNode π st.table 0 x = condNodeEval π Y Y' G.nodes u x) :
    CondInv π Y Y' G ⟨st.table, (u, 0) :: st.memo⟩ ∧
    (∃ extra, st.table = st.table ++ extra) ∧
    0 < st.table.length ∧ idxRank π G.nodes u ≤ idxRank π st.table 0 ∧
    (∀ x, evalZDDNode π st.table 0 x = condNodeEval π Y Y' G.nodes u x) ∧
    (∀ p ∈ ((u, 0) :: st.memo),
      p ∈ st.memo ∨ idxRank π G.nodes u ≤ idxRank π G.nodes p.1) := by
  have hrk : idxRank π G.nodes u ≤ idxRank π st.table 0 := by rw [hrk0]; exact idxRank_le _ _ _
  have hinv' := condInv_push hinv (List.append_nil st.table).symm (by simp)
    hinv.wo hinv.nz hinv.ndup hinv.no_cond_var hu hfresh h0lt hrk hev_out
  refine ⟨hinv', ⟨[], by simp⟩, h0lt, hrk, hev_out, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp'
  exacts [Or.inr (Nat.le_refl _), Or.inl hp']

private theorem condRec_single_child {n : Nat} {π : Equiv.Perm (Fin n)}
    {Y Y' : Finset (Fin n)} {G : ZDD n} {u c : Nat} {v : Fin n} {st : CondState n}
    (hu : u < G.size) (hfresh : u ∉ st.memo.map Prod.fst)
    (hrk_u : idxRank π G.nodes u = (π.symm v).val)
    (hrc : (π.symm v).val < idxRank π G.nodes c)
    {res : CondState n × Nat}
    (ih : CondInv π Y Y' G res.1 ∧ (∃ ex, res.1.table = st.table ++ ex) ∧
      res.2 < res.1.table.length ∧ idxRank π G.nodes c ≤ idxRank π res.1.table res.2 ∧
      (∀ x, evalZDDNode π res.1.table res.2 x = condNodeEval π Y Y' G.nodes c x) ∧
      (∀ p ∈ res.1.memo, p ∈ st.memo ∨ idxRank π G.nodes c ≤ idxRank π G.nodes p.1))
    (hev_out : ∀ x, evalZDDNode π res.1.table res.2 x = condNodeEval π Y Y' G.nodes u x) :
    CondInv π Y Y' G ⟨res.1.table, (u, res.2) :: res.1.memo⟩ ∧
    (∃ extra, res.1.table = st.table ++ extra) ∧
    res.2 < res.1.table.length ∧ idxRank π G.nodes u ≤ idxRank π res.1.table res.2 ∧
    (∀ x, evalZDDNode π res.1.table res.2 x = condNodeEval π Y Y' G.nodes u x) ∧
    (∀ p ∈ ((u, res.2) :: res.1.memo),
      p ∈ st.memo ∨ idxRank π G.nodes u ≤ idxRank π G.nodes p.1) := by
  obtain ⟨hinv1, ⟨ex1, hex1⟩, hc_lt, hc_rk, _, hm1⟩ := ih
  have hlt_uc : idxRank π G.nodes u < idxRank π G.nodes c := hrk_u ▸ hrc
  have hfresh1 : u ∉ res.1.memo.map Prod.fst := by
    intro hmem; rw [List.mem_map] at hmem; obtain ⟨q, hq, hq_eq⟩ := hmem
    rcases hm1 q hq with hq0 | hgt1
    · exact hfresh (List.mem_map.mpr ⟨q, hq0, hq_eq⟩)
    · rw [hq_eq] at hgt1; omega
  have hrk_le : idxRank π G.nodes u ≤ idxRank π res.1.table res.2 :=
    Nat.le_trans (Nat.le_of_lt hlt_uc) hc_rk
  have hinv' := condInv_push hinv1 (List.append_nil res.1.table).symm (by simp)
    hinv1.wo hinv1.nz hinv1.ndup hinv1.no_cond_var hu hfresh1 hc_lt hrk_le hev_out
  refine ⟨hinv', ⟨ex1, hex1⟩, hc_lt, hrk_le, hev_out, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp'
  · exact Or.inr (Nat.le_refl _)
  · rcases hm1 p hp' with hp0 | hgt
    · exact Or.inl hp0
    · exact Or.inr (Nat.le_trans (Nat.le_of_lt hlt_uc) hgt)

private theorem cond_update_self_false {n : Nat} {π : Equiv.Perm (Fin n)} {Y : Finset (Fin n)}
    {v : Fin n} {x : Fin n → Bool} (hvY : v ∉ Y) (hxv : x v = false) :
    (fun j => if j ∈ Y ∧ (π.symm v).val ≤ (π.symm j).val then true else x j) =
      Function.update (fun j => if j ∈ Y ∧ (π.symm v).val ≤ (π.symm j).val then true else x j) v false :=
  funext fun j => by
    by_cases hj : j = v
    · rw [hj]; simp [hvY, hxv]
    · simp [Function.update_of_ne hj]

private theorem cond_zeros_y {n : Nat} (π : Equiv.Perm (Fin n)) (Y : Finset (Fin n)) (r : Nat)
    {x : Fin n → Bool} (hz : zerosInRange π 0 r x = true) :
    zerosInRange π 0 r (fun j => if j ∈ Y ∧ r ≤ (π.symm j).val then true else x j) = true := by
  rw [zerosInRange_eq_true_iff]; intro j _ hj
  simp [show ¬ r ≤ (π.symm j).val by omega, (zerosInRange_eq_true_iff π 0 r x).mp hz j (Nat.zero_le _) hj]

/-- Core induction proving exact semantics and memo-boundedness of `condRec`. -/
theorem condRec_spec {n : Nat} (π : Equiv.Perm (Fin n)) (Y Y' : Finset (Fin n)) (G : ZDD n)
    (hwo : WellOrderedZDD π G) :
    ∀ (fuel u : Nat) (st : CondState n),
      u < G.size → n + 1 - idxRank π G.nodes u ≤ fuel → CondInv π Y Y' G st →
      let (st', out) := condRec π Y Y' G fuel u st
      CondInv π Y Y' G st' ∧ (∃ extra, st'.table = st.table ++ extra) ∧
      out < st'.table.length ∧ idxRank π G.nodes u ≤ idxRank π st'.table out ∧
      (∀ x, evalZDDNode π st'.table out x = condNodeEval π Y Y' G.nodes u x) ∧
      (∀ p ∈ st'.memo, p ∈ st.memo ∨ idxRank π G.nodes u ≤ idxRank π G.nodes p.1)
  | 0, u, _, _, hfuel, _ => by have := idxRank_le π G.nodes u; omega
  | fuel + 1, u, st, hu, hfuel, hinv => by
    have hwoNodes := hwo.nodes_wo; unfold condRec; dsimp only
    cases hlook : st.memo.lookup u with
    | some out =>
      dsimp only; obtain ⟨hlt, hrk, hev⟩ := hinv.memo_ok u out hlook
      exact ⟨hinv, ⟨[], by simp⟩, hlt, hrk, hev, fun _ hp => Or.inl hp⟩
    | none =>
      dsimp only; have hfresh := not_mem_map_fst_of_lookup_eq_none hlook
      have h0lt : 0 < st.table.length := by
        cases h0 : st.table[0]? with
        | none => rw [hinv.zero_sink] at h0; cases h0
        | some _ => exact List.length_pos_of_ne_nil fun hn => by simp [hn] at h0
      have hrk0 : idxRank π st.table 0 = n := by unfold idxRank; rw [hinv.zero_sink]; rfl
      have hev0 : ∀ x, evalZDDNode π st.table 0 x = false := fun x => by
        unfold evalZDDNode; rw [evalZDDNodeAt_sink π st.table hinv.zero_sink]; simp
      have hstep_child : ∀ {c : Nat} (_ : c < G.size) (_ : idxRank π G.nodes u < idxRank π G.nodes c)
          (st0 : CondState n) (_ : CondInv π Y Y' G st0) (_ : 0 < st0.table.length)
          (_ : idxRank π st0.table 0 = n) (_ : ∀ x, evalZDDNode π st0.table 0 x = false) (r : Nat)
          (_ : idxRank π G.nodes u = r),
          ∃ st1 out1,
            (if hasInRange π Y (r + 1) (idxRank π G.nodes c) then (st0, 0)
             else condRec π Y Y' G fuel c st0) = (st1, out1) ∧ CondInv π Y Y' G st1 ∧
            (∃ ex1, st1.table = st0.table ++ ex1) ∧ out1 < st1.table.length ∧
            idxRank π G.nodes c ≤ idxRank π st1.table out1 ∧
            (∀ x, evalZDDNode π st1.table out1 x = if hasInRange π Y (r + 1) (idxRank π G.nodes c) then false
              else condNodeEval π Y Y' G.nodes c x) ∧
            (∀ p ∈ st1.memo, p ∈ st0.memo ∨ idxRank π G.nodes c ≤ idxRank π G.nodes p.1) := by
        intro c hc_lt hrc st0 hinv0 h0lt0 hrk00 hev00 r hrk_r
        by_cases hskip : hasInRange π Y (r + 1) (idxRank π G.nodes c) = true
        · exact ⟨st0, 0, by simp [hskip], hinv0, ⟨[], by simp⟩, h0lt0,
            by rw [hrk00]; exact idxRank_le _ _ _, fun x => by simp [hskip, hev00 x], fun _ hp => Or.inl hp⟩
        · have hns := Bool.eq_false_of_not_eq_true hskip
          have ih := condRec_spec π Y Y' G hwo fuel c st0 hc_lt (by omega) hinv0
          rcases hcr : condRec π Y Y' G fuel c st0 with ⟨st1, out1⟩; rw [hcr] at ih
          exact ⟨st1, out1, by simp [hns], ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1,
            fun x => by simp [hns]; exact ih.2.2.2.2.1 x, ih.2.2.2.2.2⟩
      rw [List.getElem?_eq_getElem hu]
      cases hnd : G.nodes[u] with
      | sink b =>
        have hgu : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
        have hrk_u : idxRank π G.nodes u = n := by rw [idxRank_getElem π G.nodes u hu, hnd]; rfl
        cases b
        · refine condRec_skip_zero hinv hu hfresh h0lt hrk0 fun x => ?_
          rw [hev0 x]; simp [condNodeEval, evalZDDNode, evalZDDNodeAt_sink π G.nodes hgu]
        · have hmk := mkZNode_invariants hinv.wo hinv.nz hinv.ndup (nd := .sink true) trivial
          obtain ⟨ex, hex, hex_len⟩ := mkZNode_extends st.table (.sink true)
          have hncv' := mkZNode_forall_node (table := st.table) (nd := .sink true)
            (fun nd => ∀ v lo hi, nd = .branch v lo hi → v ∉ Y ∧ v ∉ Y') hinv.no_cond_var
            (fun _ _ _ h => by simp at h)
          have hev_out : ∀ x, evalZDDNode π (mkZNode st.table (.sink true)).1
              (mkZNode st.table (.sink true)).2 x = condNodeEval π Y Y' G.nodes u x := fun x => by
            have hm := hmk.2.2.2.2.2 x; dsimp only at hm
            simp only [hm, condNodeEval, evalZDDNode, hrk_u]; rw [evalZDDNodeAt_sink π G.nodes hgu]
            have hnot : ∀ j : Fin n, ¬ n ≤ (π.symm j).val := fun j => by have := (π.symm j).isLt; omega
            have hz_eq : zerosInRange π 0 n (fun j => if j ∈ Y ∧ n ≤ (π.symm j).val then true else x j) =
                zerosInRange π 0 n x := by
              rw [Bool.eq_iff_iff, zerosInRange_eq_true_iff, zerosInRange_eq_true_iff]; simp [hnot]
            rw [decide_eq_true (fun j hj _ => absurd hj (hnot j)), Bool.and_true, hz_eq]
            cases zerosInRange π 0 n x <;> simp
          have hout_rk : idxRank π G.nodes u ≤
              idxRank π (mkZNode st.table (.sink true)).1 (mkZNode st.table (.sink true)).2 := by
            have := hmk.2.2.2.2.1; simp [nodeRank, hrk_u] at this ⊢; exact this
          refine ⟨condInv_push hinv hex hex_len hmk.1 hmk.2.1 hmk.2.2.1 hncv'
            hu hfresh hmk.2.2.2.1 hout_rk hev_out, ⟨ex, hex⟩, hmk.2.2.2.1, hout_rk, hev_out, fun p hp => ?_⟩
          rcases List.mem_cons.mp hp with rfl | hp'; exacts [Or.inr (Nat.le_refl _), Or.inl hp']
      | branch v lo hi =>
        dsimp only; have hc := hwoNodes u hu v lo hi hnd; dsimp only [ZDD.toOBDD] at hc
        have hrk_u : idxRank π G.nodes u = (π.symm v).val := by rw [idxRank_getElem π G.nodes u hu, hnd]; rfl
        have h_unfold : ∀ x, condNodeEval π Y Y' G.nodes u x = true → zerosInRange π 0 (π.symm v).val x = true ∧
            ∀ j : Fin n, (π.symm v).val ≤ (π.symm j).val → (j ∈ Y ∨ j ∈ Y') → x j = false := fun x hx => by
          unfold condNodeEval at hx; rw [hrk_u, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hx
          exact hx.1
        by_cases hvY : v ∈ Y
        · simp only [hvY, ↓reduceIte]
          by_cases hskip : hasInRange π Y ((π.symm v).val + 1) (idxRank π G.nodes hi) = true
          · simp only [hskip, ↓reduceIte]; refine condRec_skip_zero hinv hu hfresh h0lt hrk0 fun x => ?_
            rw [hev0 x]; symm; apply Bool.eq_false_iff.mpr; intro ht
            obtain ⟨hz0, hall⟩ := h_unfold x ht; unfold condNodeEval at ht
            rw [hrk_u, Bool.and_eq_true, Bool.and_eq_true] at ht
            rw [(evalZDDNode_branch_cases hwoNodes hu hnd _).2 (by simp [hvY]), Bool.and_eq_true] at ht
            rw [(condNodeEval_child_bridge hwoNodes hu hc.2.1 hrk_u hc.2.2.2 x hz0
              (hall v (Nat.le_refl _) (Or.inl hvY)) (by simpa [hrk_u] using hall)).1 hskip] at ht
            cases ht.2.2
          · have hns := Bool.eq_false_of_not_eq_true hskip; simp only [hns, Bool.false_eq_true, ↓reduceIte]
            have ih1 := condRec_spec π Y Y' G hwo fuel hi st hc.2.1
              (by rw [hrk_u] at hfuel; have := hc.2.2.2; omega) hinv
            refine condRec_single_child hu hfresh hrk_u hc.2.2.2 ih1 fun x => ?_; rw [ih1.2.2.2.2.1 x]
            by_cases hcond : zerosInRange π 0 (π.symm v).val x = true ∧
                (∀ j : Fin n, (π.symm v).val ≤ (π.symm j).val → (j ∈ Y ∨ j ∈ Y') → x j = false)
            · have hbridge := (condNodeEval_child_bridge hwoNodes hu hc.2.1 hrk_u hc.2.2.2
                x hcond.1 (hcond.2 v (Nat.le_refl _) (Or.inl hvY)) (by simpa [hrk_u] using hcond.2)).2 hns
              have hbr := (evalZDDNode_branch_cases hwoNodes hu hnd
                (fun j => if j ∈ Y ∧ (π.symm v).val ≤ (π.symm j).val then true else x j)).2 (by simp [hvY])
              rw [← hbridge]; unfold condNodeEval; rw [hrk_u, hcond.1, Bool.true_and,
                decide_eq_true hcond.2, Bool.true_and, hbr, cond_zeros_y π Y _ hcond.1, Bool.true_and]
            · rw [Bool.eq_false_iff.mpr fun ht => hcond (h_unfold x ht),
                condNodeEval_child_false (hrk_u ▸ hc.2.2.2) hcond]
        · by_cases hvY' : v ∈ Y'
          · simp only [hvY, ↓reduceIte, hvY']
            by_cases hskip : hasInRange π Y ((π.symm v).val + 1) (idxRank π G.nodes lo) = true
            · simp only [hskip, ↓reduceIte]; refine condRec_skip_zero hinv hu hfresh h0lt hrk0 fun x => ?_
              rw [hev0 x]; symm; apply Bool.eq_false_iff.mpr; intro ht
              obtain ⟨hz0, hall⟩ := h_unfold x ht; unfold condNodeEval at ht
              rw [hrk_u, Bool.and_eq_true, Bool.and_eq_true] at ht
              have hxv := hall v (Nat.le_refl _) (Or.inr hvY')
              rw [(evalZDDNode_branch_cases hwoNodes hu hnd _).1 (by simp [hvY, hxv]),
                cond_update_self_false hvY hxv] at ht
              rw [(condNodeEval_child_bridge hwoNodes hu hc.1 hrk_u hc.2.2.1 x hz0 hxv
                (by simpa [hrk_u] using hall)).1 hskip] at ht; cases ht.2
            · have hns := Bool.eq_false_of_not_eq_true hskip; simp only [hns, Bool.false_eq_true, ↓reduceIte]
              have ih1 := condRec_spec π Y Y' G hwo fuel lo st hc.1
                (by rw [hrk_u] at hfuel; have := hc.2.2.1; omega) hinv
              refine condRec_single_child hu hfresh hrk_u hc.2.2.1 ih1 fun x => ?_; rw [ih1.2.2.2.2.1 x]
              by_cases hcond : zerosInRange π 0 (π.symm v).val x = true ∧
                  (∀ j : Fin n, (π.symm v).val ≤ (π.symm j).val → (j ∈ Y ∨ j ∈ Y') → x j = false)
              · have hxv := hcond.2 v (Nat.le_refl _) (Or.inr hvY')
                have hbridge := (condNodeEval_child_bridge hwoNodes hu hc.1 hrk_u hc.2.2.1
                  x hcond.1 hxv (by simpa [hrk_u] using hcond.2)).2 hns
                rw [← cond_update_self_false hvY hxv] at hbridge; rw [← hbridge]; unfold condNodeEval
                rw [hrk_u, hcond.1, Bool.true_and, decide_eq_true hcond.2, Bool.true_and]
                exact ((evalZDDNode_branch_cases hwoNodes hu hnd _).1 (by simp [hvY, hxv])).symm
              · rw [Bool.eq_false_iff.mpr fun ht => hcond (h_unfold x ht),
                  condNodeEval_child_false (hrk_u ▸ hc.2.2.1) hcond]
          · simp only [hvY, ↓reduceIte, hvY']
            obtain ⟨st1, loOut, hres1, hinv1, ⟨ex1, hex1⟩, hlo_lt, hlo_rk, hlo_ev, hm1⟩ :=
              hstep_child hc.1 (hrk_u ▸ hc.2.2.1) st hinv h0lt hrk0 hev0 (π.symm v).val hrk_u
            have h0lt1 : 0 < st1.table.length := by rw [hex1, List.length_append]; omega
            have hrk01 : idxRank π st1.table 0 = n := by unfold idxRank; rw [hinv1.zero_sink]; rfl
            have hev01 : ∀ x, evalZDDNode π st1.table 0 x = false := fun x => by
              unfold evalZDDNode; rw [evalZDDNodeAt_sink π st1.table hinv1.zero_sink]; simp
            obtain ⟨st2, hiOut, hres2, hinv2, ⟨ex2, hex2⟩, hhi_lt, hhi_rk, hhi_ev, hm2⟩ :=
              hstep_child hc.2.1 (hrk_u ▸ hc.2.2.2) st1 hinv1 h0lt1 hrk01 hev01 (π.symm v).val hrk_u
            rw [hres1, hres2]; dsimp only
            have hlo_rk2 : idxRank π G.nodes lo ≤ idxRank π st2.table loOut := by
              rw [hex2, idxRank_append_of_lt π st1.table ex2 hlo_lt]; exact hlo_rk
            have hmk := mkZNode_invariants hinv2.wo hinv2.nz hinv2.ndup (nd := .branch v loOut hiOut)
              ⟨by rw [hex2, List.length_append]; omega, hhi_lt,
                Nat.lt_of_lt_of_le hc.2.2.1 hlo_rk2, Nat.lt_of_lt_of_le hc.2.2.2 hhi_rk⟩
            obtain ⟨ex3, hex3, hex3_len⟩ := mkZNode_extends st2.table (.branch v loOut hiOut)
            have hncv' := mkZNode_forall_node (table := st2.table) (nd := .branch v loOut hiOut)
              (fun nd => ∀ v lo hi, nd = .branch v lo hi → v ∉ Y ∧ v ∉ Y') hinv2.no_cond_var
              (fun _ _ _ h => by injection h with hv'; subst hv'; exact ⟨hvY, hvY'⟩)
            have hfresh2 : u ∉ st2.memo.map Prod.fst := fun hmem => by
              rw [List.mem_map] at hmem; obtain ⟨q, hq, hq_eq⟩ := hmem
              rcases hm2 q hq with hq1 | hgt2
              · rcases hm1 q hq1 with hq0 | hgt1
                · exact hfresh (List.mem_map.mpr ⟨q, hq0, hq_eq⟩)
                · rw [hq_eq, hrk_u] at hgt1; have := hc.2.2.1; omega
              · rw [hq_eq, hrk_u] at hgt2; have := hc.2.2.2; omega
            have hev_out : ∀ x, evalZDDNode π (mkZNode st2.table (.branch v loOut hiOut)).1
                (mkZNode st2.table (.branch v loOut hiOut)).2 x = condNodeEval π Y Y' G.nodes u x := fun x => by
              have hm := hmk.2.2.2.2.2 x; dsimp only at hm
              rw [hm, hhi_ev (Function.update x v false), hex2, evalZDDNode_append ex2 hinv1.wo hlo_lt x, hlo_ev x]
              by_cases hcond : zerosInRange π 0 (π.symm v).val x = true ∧
                  (∀ j : Fin n, (π.symm v).val ≤ (π.symm j).val → (j ∈ Y ∨ j ∈ Y') → x j = false)
              · unfold condNodeEval; rw [hrk_u, hcond.1, Bool.true_and, decide_eq_true hcond.2, Bool.true_and]
                cases hxv : x v
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [(evalZDDNode_branch_cases hwoNodes hu hnd _).1 (by simp [hvY, hxv]),
                    cond_update_self_false hvY hxv]
                  have hb := condNodeEval_child_bridge hwoNodes hu hc.1 hrk_u hc.2.2.1 x hcond.1 hxv
                    (by simpa [hrk_u] using hcond.2)
                  split_ifs with hsk; exacts [(hb.1 hsk).symm, (hb.2 (Bool.eq_false_of_not_eq_true hsk)).symm]
                · simp only [↓reduceIte, Bool.true_and]
                  rw [(evalZDDNode_branch_cases hwoNodes hu hnd _).2 (by simp [hvY, hxv]),
                    cond_zeros_y π Y _ hcond.1, Bool.true_and]
                  have hcond' : zerosInRange π 0 (π.symm v).val (Function.update x v false) = true ∧
                      (∀ j : Fin n, (π.symm v).val ≤ (π.symm j).val → (j ∈ Y ∨ j ∈ Y') →
                        Function.update x v false j = false) := by
                    refine ⟨(zerosInRange_eq_true_iff π 0 _ _).mpr fun j _ hj => ?_, fun j hj hy => ?_⟩
                    · rw [Function.update_of_ne (fun heq => by subst heq; simp at hj)]
                      exact (zerosInRange_eq_true_iff π 0 (π.symm v).val x).mp hcond.1 j (Nat.zero_le _) hj
                    · by_cases hjv : j = v
                      · subst hjv; simp
                      · rw [Function.update_of_ne hjv]; exact hcond.2 j hj hy
                  have hb := condNodeEval_child_bridge hwoNodes hu hc.2.1 hrk_u hc.2.2.2
                    (Function.update x v false) hcond'.1 (by simp) (by simpa [hrk_u] using hcond'.2)
                  have heq_f : Function.update (fun j => if j ∈ Y ∧ (π.symm v).val ≤ (π.symm j).val then true else
                      Function.update x v false j) v false = Function.update (fun j =>
                        if j ∈ Y ∧ (π.symm v).val ≤ (π.symm j).val then true else x j) v false :=
                    funext fun j => by
                      by_cases hj : j = v
                      · rw [hj]; simp
                      · simp [Function.update_of_ne hj]
                  rw [heq_f] at hb
                  split_ifs with hsk; exacts [(hb.1 hsk).symm, (hb.2 (Bool.eq_false_of_not_eq_true hsk)).symm]
              · rw [Bool.eq_false_iff.mpr fun ht => hcond (h_unfold x ht)]
                cases hxv : x v
                · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
                  · rfl
                  · exact condNodeEval_child_false hc.2.2.1 hcond
                · simp only [↓reduceIte]; by_cases hz0 : zerosInRange π 0 (π.symm v).val x = false
                  · simp [hz0]
                  · have hfa : ¬ ∀ j : Fin n, (π.symm v).val ≤ (π.symm j).val → (j ∈ Y ∨ j ∈ Y') → x j = false :=
                      fun h => hcond ⟨Bool.eq_true_of_not_eq_false hz0, h⟩
                    push Not at hfa; obtain ⟨j, hjge, hjy, hjx⟩ := hfa
                    have hjne : j ≠ v := fun heq => by subst heq; rcases hjy with h | h <;> contradiction
                    have hfa' : ¬ (zerosInRange π 0 (π.symm v).val (Function.update x v false) = true ∧
                        ∀ j : Fin n, (π.symm v).val ≤ (π.symm j).val → (j ∈ Y ∨ j ∈ Y') →
                          Function.update x v false j = false) :=
                      fun h => hjx (by have := h.2 j hjge hjy; rwa [Function.update_of_ne hjne] at this)
                    have hbot_hi := condNodeEval_child_false hc.2.2.2 hfa'; split_ifs <;> simp [hbot_hi]
            have hout_rk : idxRank π G.nodes u ≤ idxRank π (mkZNode st2.table (.branch v loOut hiOut)).1
                (mkZNode st2.table (.branch v loOut hiOut)).2 := by
              have hnr := hmk.2.2.2.2.1; simp only [nodeRank] at hnr; rw [hrk_u]; exact hnr
            refine ⟨condInv_push hinv2 hex3 hex3_len hmk.1 hmk.2.1 hmk.2.2.1 hncv'
              hu hfresh2 hmk.2.2.2.1 hout_rk hev_out,
              ⟨ex1 ++ ex2 ++ ex3, by rw [hex3, hex2, hex1]; simp [List.append_assoc]⟩,
              hmk.2.2.2.1, hout_rk, hev_out, fun p hp => ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact Or.inr (Nat.le_refl _)
            · rcases hm2 p hp' with hp1 | hgt2
              · rcases hm1 p hp1 with hp0 | hgt1
                exacts [Or.inl hp0, Or.inr (Nat.le_trans (Nat.le_of_lt (hrk_u ▸ hc.2.2.1)) hgt1)]
              · exact Or.inr (Nat.le_trans (Nat.le_of_lt (hrk_u ▸ hc.2.2.2)) hgt2)

/-- Empty `CondState` (pre-seeded with `.sink false` at index `0`) satisfies `CondInv`. -/
theorem condInv_empty {n : Nat} (π : Equiv.Perm (Fin n)) (Y Y' : Finset (Fin n)) (G : ZDD n) :
    CondInv π Y Y' G ⟨[.sink false], []⟩ where
  zero_sink := rfl
  wo := (isReducedZDD_const π false).wellOrdered.nodes_wo
  nz := (isReducedZDD_const π false).noZeroSuppressed; ndup := (isReducedZDD_const π false).noDuplicate
  len_le := (by simp); keys_nodup := List.nodup_nil
  keys_lt := fun _ hp => by cases hp
  memo_ok := fun _ _ h => by cases h
  no_cond_var := fun nd hnd _ _ _ heq => by simp only [List.mem_singleton] at hnd; subst hnd; cases heq

/-- Full soundness, reducedness, and `≤ G.size + 1` bound for `condZDD`. -/
theorem condZDD_spec {n : Nat} {π : Equiv.Perm (Fin n)} {Y Y' : Finset (Fin n)} {G : ZDD n}
    (hwo : WellOrderedZDD π G) :
    IsReducedZDD π (condZDD π Y Y' G) ∧
    (∀ x, evalZDD π (condZDD π Y Y' G) x = condFun Y Y' (evalZDD π G) x) ∧
    (condZDD π Y Y' G).size ≤ G.size + 1 := by
  unfold condZDD
  by_cases hskip : hasInRange π Y 0 (idxRank π G.nodes G.root) = true
  · simp only [hskip, ↓reduceIte]
    refine ⟨isReducedZDD_const π false, fun x => ?_,
      by have := hwo.size_pos; simp only [ZDD.const, ZDD.size, List.length_singleton]; omega⟩
    rw [evalZDD_const_false]; symm; apply Bool.eq_false_iff.mpr; intro ht
    obtain ⟨y, hyY, _, hy_hi⟩ := (hasInRange_eq_true_iff _ _ _ _).mp hskip
    unfold condFun at ht; rw [Bool.and_eq_true] at ht
    have hff := eq_false_of_evalZDDNode_eq_true ht.2 hy_hi; simp [hyY] at hff
  · have hns : hasInRange π Y 0 (idxRank π G.nodes G.root) = false := Bool.eq_false_of_not_eq_true hskip
    simp only [hns, Bool.false_eq_true, ↓reduceIte]
    have hns' : ∀ j ∈ Y, ¬ (π.symm j).val < idxRank π G.nodes G.root := fun j hj hlt => by
      have ht := (hasInRange_eq_true_iff π Y 0 (idxRank π G.nodes G.root)).mpr ⟨j, hj, Nat.zero_le _, hlt⟩
      rw [ht] at hns; cases hns
    have h := condRec_spec π Y Y' G hwo (n + 1) G.root ⟨[.sink false], []⟩ hwo.root_lt (by omega)
      (condInv_empty π Y Y' G)
    rcases hres : condRec π Y Y' G (n + 1) G.root ⟨[.sink false], []⟩ with ⟨st, root⟩
    rw [hres] at h; dsimp only at h
    have hwoRaw : WellOrderedZDD π ⟨st.table, root⟩ := ⟨h.2.2.1, h.1.wo⟩
    have hcard : st.memo.length ≤ G.size := by
      have hkeys_lt : ∀ u ∈ st.memo.map Prod.fst, u < G.size := fun u hu => by
        rw [List.mem_map] at hu; obtain ⟨p, hp, rfl⟩ := hu; exact h.1.keys_lt p hp
      simpa using nodup_length_le_of_lt h.1.keys_nodup hkeys_lt
    refine ⟨⟨pruneUnreachableZDD_wellOrdered hwoRaw, pruneUnreachableZDD_allReachable hwoRaw,
        pruneUnreachableZDD_noZeroSuppressed hwoRaw h.1.nz, pruneUnreachableZDD_noDuplicate hwoRaw h.1.ndup⟩,
      fun x => ?_, Nat.le_trans (pruneUnreachableZDD_size_le _) (Nat.le_trans h.1.len_le (by omega))⟩
    rw [pruneUnreachableZDD_eval hwoRaw x]
    change evalZDDNode π st.table root x = condFun Y Y' (evalZDD π G) x
    rw [h.2.2.2.2.1 x]; unfold condNodeEval condFun evalZDD
    by_cases hz0 : zerosInRange π 0 (idxRank π G.nodes G.root) x = true
    · have heq_dec :
          decide (∀ j : Fin n, idxRank π G.nodes G.root ≤ (π.symm j).val → (j ∈ Y ∨ j ∈ Y') → x j = false) =
          decide (∀ j : Fin n, (j ∈ Y ∨ j ∈ Y') → x j = false) := by
        apply decide_eq_decide.mpr; refine ⟨fun hall j hj => ?_, fun hall j _ hj => hall j hj⟩
        by_cases hjr : idxRank π G.nodes G.root ≤ (π.symm j).val
        · exact hall j hjr hj
        · exact (zerosInRange_eq_true_iff π 0 (idxRank π G.nodes G.root) x).mp hz0 j (Nat.zero_le _) (by omega)
      have hzr : zerosInRange π 0 (idxRank π G.nodes G.root) (fun j => if j ∈ Y then true else x j) =
          zerosInRange π 0 (idxRank π G.nodes G.root)
            (fun j => if j ∈ Y ∧ idxRank π G.nodes G.root ≤ (π.symm j).val then true else x j) := by
        rw [Bool.eq_iff_iff, zerosInRange_eq_true_iff, zerosInRange_eq_true_iff]
        constructor <;> intro hz j _ hj
        · have hnot : ¬ idxRank π G.nodes G.root ≤ (π.symm j).val := by omega
          have hjY : j ∉ Y := fun hy => hns' j hy hj; simpa [hnot, hjY] using hz j (Nat.zero_le _) hj
        · have hjY : j ∉ Y := fun hy => hns' j hy hj; simpa [hjY] using hz j (Nat.zero_le _) hj
      have hloc := evalZDDLocal_eq_of_agree_ge_rank hwo.nodes_wo (n - idxRank π G.nodes G.root) G.root hwo.root_lt
        (fun j => if j ∈ Y ∧ idxRank π G.nodes G.root ≤ (π.symm j).val then true else x j)
        (fun j => if j ∈ Y then true else x j) (Nat.le_refl _) (fun j hj => by simp [hj])
      have heq_f : evalZDDNode π G.nodes G.root
            (fun j => if j ∈ Y ∧ idxRank π G.nodes G.root ≤ (π.symm j).val then true else x j) =
          evalZDDNode π G.nodes G.root (fun j => if j ∈ Y then true else x j) := by
        unfold evalZDDNode evalZDDNodeAt; rw [← hzr, hloc]
      rw [hz0, Bool.true_and, heq_dec, heq_f]
    · have hzf : zerosInRange π 0 (idxRank π G.nodes G.root) x = false := Bool.eq_false_of_not_eq_true hz0
      rw [hzf, Bool.false_and, Bool.false_and]; symm; apply Bool.eq_false_iff.mpr; intro ht
      rw [Bool.and_eq_true] at ht
      have hz_x : zerosInRange π 0 (idxRank π G.nodes G.root) x = true := by
        rw [zerosInRange_eq_true_iff]; intro j _ hj
        have h1 := eq_false_of_evalZDDNode_eq_true ht.2 hj
        have hjY : j ∉ Y := fun hy => hns' j hy hj; simpa [hjY] using h1
      rw [hz_x] at hzf; cases hzf

/-- `condZDD π Y Y' G` contains no internal branch testing any variable in `Y ∪ Y'`. -/
theorem condZDD_no_branch_in {n : Nat} {π : Equiv.Perm (Fin n)} {Y Y' : Finset (Fin n)}
    {G : ZDD n} (hwo : WellOrderedZDD π G) :
    ∀ u (hu : u < (condZDD π Y Y' G).nodes.length), ∀ v lo hi,
      (condZDD π Y Y' G).nodes[u] = .branch v lo hi → v ∉ Y ∧ v ∉ Y' := by
  unfold condZDD
  by_cases hskip : hasInRange π Y 0 (idxRank π G.nodes G.root) = true
  · simp only [hskip, ↓reduceIte]; intro u hu v lo hi hnd
    have hu1 : u < 1 := by simpa [ZDD.const] using hu
    have : u = 0 := by omega
    subst this; simp [ZDD.const] at hnd
  · have hns : hasInRange π Y 0 (idxRank π G.nodes G.root) = false := Bool.eq_false_of_not_eq_true hskip
    simp only [hns, Bool.false_eq_true, ↓reduceIte]
    have h := condRec_spec π Y Y' G hwo (n + 1) G.root ⟨[.sink false], []⟩ hwo.root_lt (by omega)
      (condInv_empty π Y Y' G)
    rcases hres : condRec π Y Y' G (n + 1) G.root ⟨[.sink false], []⟩ with ⟨st, root⟩
    rw [hres] at h; dsimp only at h; intro u hu v lo hi hnd
    obtain ⟨hiR, hmem, hget⟩ := pruneUnreachable_getElem (⟨st.table, root⟩ : ZDD n).toOBDD u hu
    change (pruneUnreachableZDD (⟨st.table, root⟩ : ZDD n)).nodes[u] =
      remapNode (reachableList (⟨st.table, root⟩ : ZDD n).toOBDD).idxOf
        st.table[(reachableList (⟨st.table, root⟩ : ZDD n).toOBDD)[u]] at hget
    rw [hget] at hnd
    cases hsrc : st.table[(reachableList (⟨st.table, root⟩ : ZDD n).toOBDD)[u]] with
    | sink _ => rw [hsrc] at hnd; cases hnd
    | branch v₀ lo₀ hi₀ =>
      rw [hsrc] at hnd; simp only [remapNode, BDDNode.branch.injEq] at hnd; rcases hnd with ⟨rfl, _, _⟩
      exact h.1.no_cond_var _ (List.getElem_mem hmem) _ lo₀ hi₀ hsrc

/-- **Lemma 14 (Conditioning Complexity — Nakamura et al. 2024):**
For any base set of `n` elements, any disjoint subsets `Y, Y'`, and ANY variable ordering `π`,
conditioning preserves polynomial ZDD size (`zddSize π (condFun Y Y' f) ≤ zddSize π f + 1`, hence
`≤ (n + 1) * zddSize π f`). -/
theorem nakamura24_lemma14 {n : Nat} (π : Equiv.Perm (Fin n)) (Y Y' : Finset (Fin n))
    (f : (Fin n → Bool) → Bool) :
    zddSize π (condFun Y Y' f) ≤ zddSize π f + 1 ∧ zddSize π (condFun Y Y' f) ≤ (n + 1) * zddSize π f := by
  have hc := canonicalZDD_spec π f; have hcond := condZDD_spec (Y := Y) (Y' := Y') hc.1.wellOrdered
  have hle : zddSize π (condFun Y Y' f) ≤ zddSize π f + 1 := Nat.le_trans
    (zddSize_le_of_wellOrdered hcond.1.wellOrdered fun x => by rw [hcond.2.1 x]; congr 1; exact funext hc.2)
    hcond.2.2
  have hpos := zddSize_pos π f; refine ⟨hle, ?_⟩
  by_cases hn : n = 0
  · subst hn; rw [Finset.eq_empty_of_isEmpty Y, Finset.eq_empty_of_isEmpty Y']
    have hf : condFun ∅ ∅ f = f := funext fun x => by simp [condFun]
    rw [hf, Nat.zero_add, Nat.one_mul]
  · have hn1 : 2 ≤ n + 1 := by omega
    calc zddSize π (condFun Y Y' f) ≤ zddSize π f + 1 := hle
      _ ≤ zddSize π f + zddSize π f := Nat.add_le_add_left hpos _
      _ = 2 * zddSize π f := (Nat.two_mul _).symm
      _ ≤ (n + 1) * zddSize π f := Nat.mul_le_mul_right _ hn1

end PNP.NakamuraND24ZDDCore
