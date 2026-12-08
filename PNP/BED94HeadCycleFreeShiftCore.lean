/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation
import PNP.GL91DisjunctiveStableModelCore

/-!
# Ben-Eliyahu–Dechter (1994) Head-Cycle-Free Disjunctive Programs, Shifting & `NP`-Completeness

This module formalizes the positive dependency graph, strongly connected component (SCC)
head-cycle-free (HCF) characterization, exact shifting transformation, `5/5` structural corner
cases, and `NP`-completeness of HCF disjunctive stable-model existence from Ben-Eliyahu and
Dechter (*Ann. Math. Artif. Intell.* **12**(1–2):53–87, 1994, `doi:10.1007/bf01530761`) over
the Gelfond–Lifschitz (1991) disjunctive stable model semantics and Marek–Truszczyński (1991)
normal-program `NP`-completeness (*J. ACM* **38**(3):587–618, 1991, `doi:10.1145/116825.116836`)
from `PNP.GL91DisjunctiveStableModelCore`.

## Main Results

1. **Positive Dependency Graph & SCCs (`PosDepEdge`, `PosReach`, `InSamePosSCC`, `sccRank`):**
   Every disjunctive program `P` induces a finite directed positive dependency graph with edges
   `u → v` whenever `u ∈ r.head` and `v ∈ r.pos` for some `r ∈ P`. A program is **head-cycle-free**
   (`IsHeadCycleFree P`) iff no rule has two distinct head atoms belonging to the same strongly
   connected component.
2. **Exact Topological Level-Mapping Equivalence (`isHeadCycleFree_iff_levelMap`):**
   A finite ground disjunctive program `P` is head-cycle-free iff there exists a bounded ranking
   `f : A → ℕ` (`f a < |A|`) that is monotone along positive dependencies (`f b ≤ f a` for
   `a ∈ r.head`, `b ∈ r.pos`) and separates distinct atoms in every rule head (`a ≠ b → f a ≠ f b`).
3. **Shifting Transformation (`shiftRule`, `shiftProg`) & Unconditional Soundness
   (`isDisjStableModel_of_shiftProg_isStableModel`):**
   Replacing each disjunctive rule `h₁ ∨ ⋯ ∨ h_k ← B⁺, not B⁻` with the `k` normal rules
   `h_i ← B⁺, not (B⁻ ∪ {h_j | j ≠ i})` preserves stable models in the backward direction
   (`shiftProg P → P`) for every program with non-empty heads, without any HCF restriction.
4. **Flagship Shifting Theorem (`bed94_hcf_shift_equiv`, Ben-Eliyahu–Dechter 1994):**
   For every head-cycle-free disjunctive logic program `P` with non-empty heads, a finite atom set
   `M` is a disjunctive stable model of `P` if and only if `M` is a normal stable model of
   `shiftProg P` under live `PNP.VGRS91WellFoundedAndStableTheorem.IsStableModel`.
5. **Exact Sharpness & All `5/5` Corner Cases (`nonHCFWitness_separates_shift`,
   `bed94_five_corner_cases`):**
   Certifies the 2-atom non-HCF separation witness `{0 ∨ 1 ← ; 0 ← 1 ; 1 ← 0}` together with all
   five canonical Ben-Eliyahu–Dechter boundary cases: self-loop `a ← a`, one-way dependency
   `a ← b`, 3-cycle across heads losing `{a, b, c}`, disjoint outside cycle, and head-in-own-body
   `a ∨ b ← a`.
6. **`NP`-Completeness of HCF Disjunctive Stable-Model Existence (`bed94_hcf_stable_exist_np_complete`):**
   Proves `HCFStableExistLang ∈ Σ₁ᴾ = NP` (`hcfStableExist_in_sigma1`) via a concrete `BoolProg`
   verifier checking the pair of prefix-ones level matrices `(L_scc, L_der)` certifying HCFness and
   shifted-program stability, together with constructive polynomial-time many-one reductions from
   both `QBF_1` (`3-SAT`) and `NormalStableExistLang`.

## Prior Art Credit

- R. Ben-Eliyahu and R. Dechter, *"Propositional semantics for disjunctive logic programs"*,
  *Annals of Mathematics and Artificial Intelligence* **12**(1–2):53–87 (1994),
  `doi:10.1007/bf01530761`.
- W. Marek and M. Truszczyński, *"Autoepistemic logic"*, *Journal of the ACM* **38**(3):587–618
  (1991), `doi:10.1145/116825.116836`.
- Explicitly credits `google-deepmind/formal-papers @ e40841e3` `Logic/AnswerSet/{Defs,Basic}.lean`
  for prior Lean 4 definitions of disjunctive stable models and HCF programs (zero shifting or
  complexity proofs).
-/

set_option autoImplicit false

namespace PNP.BED94HeadCycleFreeShiftCore

open PNP.VGRS91NormalLogicProgCore
open PNP.VGRS91AlternatingFixpointCore
open PNP.VGRS91WellFoundedAndStableTheorem
open PNP.Wrathall76AlternatingQuantifierCore
open PNP.Wrathall76QBFkCompletenessCore
open PNP.GL91DisjunctiveStableModelCore

/-! ## Section 1: Positive Dependency Graph, SCCs, and Head-Cycle-Freeness -/

section PosDepGraph

variable {A : Type}

/-- Directed positive dependency edge `u → v` in a disjunctive program `P`: some rule `r ∈ P` has
head atom `u ∈ r.head` and positive body atom `v ∈ r.pos`. -/
def PosDepEdge (P : DisjProg A) (u v : A) : Prop :=
  ∃ r ∈ P, u ∈ r.head ∧ v ∈ r.pos

/-- Reflexive-transitive reachability in the positive dependency graph of `P`. -/
def PosReach (P : DisjProg A) : A → A → Prop :=
  Relation.ReflTransGen (PosDepEdge P)

/-- Two atoms belong to the same strongly connected component (SCC) of `P`'s positive dependency
graph iff each is positively reachable from the other. -/
def InSamePosSCC (P : DisjProg A) (a b : A) : Prop :=
  PosReach P a b ∧ PosReach P b a

/-- **Ben-Eliyahu–Dechter (1994) Head-Cycle-Free (HCF) Condition:**
No rule `r ∈ P` contains two distinct head atoms belonging to the same strongly connected
component of `P`'s positive dependency graph. -/
def IsHeadCycleFree (P : DisjProg A) : Prop :=
  ∀ r ∈ P, ∀ a ∈ r.head, ∀ b ∈ r.head, a ≠ b → ¬ InSamePosSCC P a b

/-- Reflexivity of `PosReach`. -/
theorem posReach_refl (P : DisjProg A) (a : A) : PosReach P a a :=
  Relation.ReflTransGen.refl

/-- Single-edge lift into `PosReach`. -/
theorem posReach_single {P : DisjProg A} {a b : A} (h : PosDepEdge P a b) : PosReach P a b :=
  Relation.ReflTransGen.single h

/-- Transitivity of `PosReach`. -/
theorem posReach_trans {P : DisjProg A} {a b c : A} (hab : PosReach P a b) (hbc : PosReach P b c) :
    PosReach P a c :=
  hab.trans hbc

/-- Reflexivity of `InSamePosSCC`. -/
theorem inSamePosSCC_refl (P : DisjProg A) (a : A) : InSamePosSCC P a a :=
  ⟨posReach_refl P a, posReach_refl P a⟩

/-- Symmetry of `InSamePosSCC`. -/
theorem inSamePosSCC_symm {P : DisjProg A} {a b : A} (h : InSamePosSCC P a b) :
    InSamePosSCC P b a :=
  ⟨h.2, h.1⟩

/-- Transitivity of `InSamePosSCC`. -/
theorem inSamePosSCC_trans {P : DisjProg A} {a b c : A}
    (hab : InSamePosSCC P a b) (hbc : InSamePosSCC P b c) : InSamePosSCC P a c :=
  ⟨posReach_trans hab.1 hbc.1, posReach_trans hbc.2 hab.2⟩

/-- Every embedded normal program `DisjProg.ofNormal P` has non-empty heads and is trivially
head-cycle-free. -/
theorem ofNormal_nonEmpty_and_hcf (P : NormalProg A) :
    HasNonEmptyHeads (DisjProg.ofNormal P) ∧ IsHeadCycleFree (DisjProg.ofNormal P) := by
  refine ⟨fun r hr => ?_, fun r hr a ha b hb hne => ?_⟩
  · unfold DisjProg.ofNormal at hr
    obtain ⟨nr, _, rfl⟩ := List.mem_map.mp hr
    simp [DisjRule.ofNormal]
  · unfold DisjProg.ofNormal at hr
    obtain ⟨nr, _, rfl⟩ := List.mem_map.mp hr
    simp only [DisjRule.ofNormal, List.mem_singleton] at ha hb
    exact (hne (ha.trans hb.symm)).elim

/-- Size of the reachable set from `a` in the positive dependency graph of `P`. This natural
number strictly drops along every cross-SCC positive dependency edge. -/
noncomputable def sccRank [Fintype A] (P : DisjProg A) (a : A) : ℕ := by
  classical
  exact (Finset.univ.filter (fun b => PosReach P a b)).card

/-- `sccRank P a ≥ 1` because `a` is reachable from itself. -/
theorem sccRank_pos [Fintype A] (P : DisjProg A) (a : A) : 0 < sccRank P a := by
  classical
  unfold sccRank
  exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, posReach_refl P a⟩⟩

/-- `sccRank P a ≤ Fintype.card A`. -/
theorem sccRank_le_card [Fintype A] (P : DisjProg A) (a : A) : sccRank P a ≤ Fintype.card A := by
  classical
  unfold sccRank
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Reachability monotonicity of `sccRank`: `PosReach P a b → sccRank P b ≤ sccRank P a`. -/
theorem sccRank_le_of_posReach [Fintype A] {P : DisjProg A} {a b : A} (hab : PosReach P a b) :
    sccRank P b ≤ sccRank P a := by
  classical
  unfold sccRank
  refine Finset.card_le_card fun c hc => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact posReach_trans hab hc

/-- Strict drop of `sccRank` across distinct SCCs: if `PosReach P a b` and `¬ PosReach P b a`,
then `sccRank P b < sccRank P a`. -/
theorem sccRank_lt_of_posReach_not_rev [Fintype A] {P : DisjProg A} {a b : A}
    (hab : PosReach P a b) (hnba : ¬ PosReach P b a) :
    sccRank P b < sccRank P a := by
  classical
  unfold sccRank
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun c hc => ?_, fun heq => ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact posReach_trans hab hc
  · have ha : a ∈ Finset.univ.filter (fun c => PosReach P a c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, posReach_refl P a⟩
    rw [← heq] at ha
    exact hnba (Finset.mem_filter.mp ha).2

/-- Equal `sccRank` under reachability characterizes SCC equivalence. -/
theorem inSamePosSCC_of_posReach_and_rank_le [Fintype A] {P : DisjProg A} {a b : A}
    (hab : PosReach P a b) (hle : sccRank P a ≤ sccRank P b) : InSamePosSCC P a b := by
  refine ⟨hab, ?_⟩
  by_contra hnba
  have hlt := sccRank_lt_of_posReach_not_rev hab hnba
  omega

/-- Monotonicity of a level mapping along `PosReach`. -/
theorem levelMap_le_of_posReach {P : DisjProg A} {f : A → ℕ}
    (hmono : ∀ r ∈ P, ∀ a ∈ r.head, ∀ b ∈ r.pos, f b ≤ f a) :
    ∀ {a b : A}, PosReach P a b → f b ≤ f a := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @tail x y _ hxy ih =>
    obtain ⟨r, hrP, hx, hy⟩ := hxy
    exact (hmono r hrP x hx y hy).trans ih

/-- Every downward-closed finite subset `S` of atoms admits a bounded topological SCC ranking
assigning equal values within each SCC and strictly distinct values across distinct SCCs. -/
private theorem exists_scc_topological_rank [Fintype A] [DecidableEq A] (P : DisjProg A) :
    ∀ (k : ℕ) (S : Finset A), S.card = k →
      (∀ x ∈ S, ∀ y, PosDepEdge P x y → y ∈ S) →
      ∃ f : A → ℕ,
        (∀ x ∈ S, f x < S.card) ∧
        (∀ x ∈ S, ∀ y ∈ S, PosDepEdge P x y → f y ≤ f x) ∧
        (∀ x ∈ S, ∀ y ∈ S, ¬ InSamePosSCC P x y → f x ≠ f y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hcard hclosed
    classical
    by_cases hS : S.Nonempty
    · obtain ⟨u, huS, huMax⟩ := Finset.exists_max_image S (sccRank P) hS
      let C : Finset A := S.filter (fun v => InSamePosSCC P u v)
      have huC : u ∈ C := Finset.mem_filter.mpr ⟨huS, inSamePosSCC_refl P u⟩
      have hCsub : C ⊆ S := Finset.filter_subset _ S
      let S' : Finset A := S \ C
      have hS'card : S'.card < k := by
        have hsum : S'.card + C.card = S.card := Finset.card_sdiff_add_card_eq_card hCsub
        have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨u, huC⟩
        omega
      have hS'closed : ∀ x ∈ S', ∀ y, PosDepEdge P x y → y ∈ S' := by
        intro x hxS' y hxy
        have hxS : x ∈ S := (Finset.mem_sdiff.mp hxS').1
        have hxNotC : x ∉ C := (Finset.mem_sdiff.mp hxS').2
        have hyS : y ∈ S := hclosed x hxS y hxy
        refine Finset.mem_sdiff.mpr ⟨hyS, fun hyC => hxNotC ?_⟩
        have hySCC : InSamePosSCC P u y := (Finset.mem_filter.mp hyC).2
        have hxu : PosReach P x u := posReach_trans (posReach_single hxy) hySCC.2
        have hrankLe : sccRank P x ≤ sccRank P u := huMax x hxS
        have hxSCC : InSamePosSCC P x u := inSamePosSCC_of_posReach_and_rank_le hxu hrankLe
        exact Finset.mem_filter.mpr ⟨hxS, inSamePosSCC_symm hxSCC⟩
      obtain ⟨f', hf'lt, hf'mono, hf'sep⟩ := ih S'.card hS'card S' rfl hS'closed
      let f : A → ℕ := fun x => if x ∈ C then S'.card else f' x
      refine ⟨f, ?_, ?_, ?_⟩
      · intro x hxS
        have hsum : S'.card + C.card = S.card := Finset.card_sdiff_add_card_eq_card hCsub
        have hCpos : 0 < C.card := Finset.card_pos.mpr ⟨u, huC⟩
        by_cases hxC : x ∈ C
        · simp only [f, hxC, ↓reduceIte]; omega
        · have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, hxC⟩
          have hlt := hf'lt x hxS'
          simp only [f, hxC, ↓reduceIte]; omega
      · intro x hxS y hyS hxy
        by_cases hxC : x ∈ C
        · simp only [f, hxC, ↓reduceIte]
          by_cases hyC : y ∈ C
          · simp only [hyC, ↓reduceIte]; exact le_rfl
          · simp only [hyC, ↓reduceIte]
            exact Nat.le_of_lt (hf'lt y (Finset.mem_sdiff.mpr ⟨hyS, hyC⟩))
        · have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, hxC⟩
          have hyS' : y ∈ S' := hS'closed x hxS' y hxy
          have hyNotC : y ∉ C := (Finset.mem_sdiff.mp hyS').2
          simp only [f, hxC, hyNotC, ↓reduceIte]
          exact hf'mono x hxS' y hyS' hxy
      · intro x hxS y hyS hneqSCC
        by_cases hxC : x ∈ C
        · by_cases hyC : y ∈ C
          · have hxSCC := (Finset.mem_filter.mp hxC).2
            have hySCC := (Finset.mem_filter.mp hyC).2
            exact (hneqSCC (inSamePosSCC_trans (inSamePosSCC_symm hxSCC) hySCC)).elim
          · have hyS' : y ∈ S' := Finset.mem_sdiff.mpr ⟨hyS, hyC⟩
            have hlt := hf'lt y hyS'
            simp only [f, hxC, hyC, ↓reduceIte]; omega
        · by_cases hyC : y ∈ C
          · have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, hxC⟩
            have hlt := hf'lt x hxS'
            simp only [f, hxC, hyC, ↓reduceIte]; omega
          · have hxS' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, hxC⟩
            have hyS' : y ∈ S' := Finset.mem_sdiff.mpr ⟨hyS, hyC⟩
            simp only [f, hxC, hyC, ↓reduceIte]
            exact hf'sep x hxS' y hyS' hneqSCC
    · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst hSempty
      exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩

/-- **Exact Level-Mapping Characterization of Head-Cycle-Free Programs (`isHeadCycleFree_iff_levelMap`):**
A finite ground disjunctive program `P` is head-cycle-free iff there exists a bounded ranking
`f : A → ℕ` (`f a < |A|`) that is monotone along positive dependencies (`f b ≤ f a` for
`a ∈ r.head, b ∈ r.pos`) and separates distinct atoms appearing in the same rule head
(`a ≠ b → f a ≠ f b`). -/
theorem isHeadCycleFree_iff_levelMap [Fintype A] [DecidableEq A] (P : DisjProg A) :
    IsHeadCycleFree P ↔
      ∃ f : A → ℕ,
        (∀ a : A, f a < Fintype.card A) ∧
        (∀ r ∈ P, ∀ a ∈ r.head, ∀ b ∈ r.pos, f b ≤ f a) ∧
        (∀ r ∈ P, ∀ a ∈ r.head, ∀ b ∈ r.head, a ≠ b → f a ≠ f b) := by
  constructor
  · intro hhcf
    obtain ⟨f, hlt, hmono, hsep⟩ :=
      exists_scc_topological_rank P (Fintype.card A) Finset.univ Finset.card_univ
        (fun _ _ y _ => Finset.mem_univ y)
    refine ⟨f, fun a => by simpa using hlt a (Finset.mem_univ a),
      fun r hr a ha b hb => hmono a (Finset.mem_univ a) b (Finset.mem_univ b) ⟨r, hr, ha, hb⟩,
      fun r hr a ha b hb hne =>
        hsep a (Finset.mem_univ a) b (Finset.mem_univ b) (hhcf r hr a ha b hb hne)⟩
  · rintro ⟨f, _, hmono, hsep⟩ r hr a ha b hb hne hscc
    have h1 : f b ≤ f a := levelMap_le_of_posReach hmono hscc.1
    have h2 : f a ≤ f b := levelMap_le_of_posReach hmono hscc.2
    exact hsep r hr a ha b hb hne (Nat.le_antisymm h2 h1)

end PosDepGraph

/-! ## Section 2: Ben-Eliyahu–Dechter (1994) Shifting Transformation -/

section Shifting

variable {A : Type} [DecidableEq A]

/-- Shifts a single disjunctive rule `H ← B⁺, not B⁻` into the list of `|H|` normal rules
`h ← B⁺, not (B⁻ ∪ (H \ {h}))` for each `h ∈ H`. -/
def shiftRule (r : DisjRule A) : NormalProg A :=
  r.head.map fun h => ⟨h, r.pos, r.neg ++ r.head.filter (· ≠ h)⟩

/-- **Ben-Eliyahu–Dechter (1994) Shifting Transformation `shiftProg`:**
Maps a disjunctive logic program `P` to the normal logic program obtained by shifting every rule. -/
def shiftProg (P : DisjProg A) : NormalProg A :=
  P.flatMap shiftRule

/-- Exact membership characterization for `shiftProg P`. -/
theorem mem_shiftProg_iff (P : DisjProg A) (nr : NormalRule A) :
    nr ∈ shiftProg P ↔
      ∃ r ∈ P, ∃ h ∈ r.head, nr = ⟨h, r.pos, r.neg ++ r.head.filter (· ≠ h)⟩ := by
  simp only [shiftProg, shiftRule, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨r, hrP, h, hh, rfl⟩; exact ⟨r, hrP, h, hh, rfl⟩
  · rintro ⟨r, hrP, h, hh, rfl⟩; exact ⟨r, hrP, h, hh, rfl⟩

/-- Exact rule-count bound: `(shiftProg P).length = ∑ r ∈ P, r.head.length`. -/
theorem shiftProg_length (P : DisjProg A) :
    (shiftProg P).length = (P.map fun r => r.head.length).sum := by
  unfold shiftProg shiftRule
  rw [List.length_flatMap]
  congr 1
  exact List.map_congr_left fun r _ => by simp

/-- On any embedded normal program `DisjProg.ofNormal P`, shifting is the exact identity. -/
theorem shiftProg_ofNormal (P : NormalProg A) :
    shiftProg (DisjProg.ofNormal P) = P := by
  induction P with
  | nil => rfl
  | cons nr P ih =>
    simp only [DisjProg.ofNormal, List.map_cons, shiftProg, List.flatMap_cons, DisjRule.ofNormal,
      shiftRule, List.map_cons, List.map_nil, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil, List.cons_append, List.nil_append]
    exact congrArg (List.cons nr) ih

/-- **Classical Model Equivalence under Shifting:**
When `HasNonEmptyHeads P`, a set `M` is a classical model of `shiftProg P` iff `M` is a positive
disjunctive model of its Gelfond–Lifschitz reduct `disjReduct P M`. -/
theorem isClassicalModel_shiftProg_iff {P : DisjProg A} (hne : HasNonEmptyHeads P) (M : Finset A) :
    IsClassicalModel (shiftProg P) M ↔ IsPosDisjModel (disjReduct P M) M := by
  constructor
  · intro hcl q hq hpos
    rw [mem_disjReduct_iff] at hq
    rcases hq with ⟨r, hrP, hheadEq, hposEq, hneg⟩
    by_contra hnone
    push Not at hnone
    have hneR : r.head ≠ [] := hne r hrP
    obtain ⟨h, hs, hcons⟩ := List.exists_cons_of_ne_nil hneR
    have hh : h ∈ r.head := by rw [hcons]; exact List.mem_cons_self ..
    have hnrMem : (⟨h, r.pos, r.neg ++ r.head.filter (· ≠ h)⟩ : NormalRule A) ∈ shiftProg P :=
      (mem_shiftProg_iff P _).mpr ⟨r, hrP, h, hh, rfl⟩
    have hposR : ∀ b ∈ r.pos, b ∈ M := fun b hb => hpos b (hposEq ▸ hb)
    have hnegAll : ∀ c ∈ r.neg ++ r.head.filter (· ≠ h), c ∉ M := by
      intro c hc
      rcases List.mem_append.mp hc with hcN | hcH
      · exact hneg c hcN
      · exact hnone c (hheadEq ▸ (List.mem_filter.mp hcH).1)
    exact hnone h (hheadEq ▸ hh) (hcl _ hnrMem hposR hnegAll)
  · intro hmod nr hnr hpos hneg
    obtain ⟨r, hrP, h, hh, rfl⟩ := (mem_shiftProg_iff P nr).mp hnr
    have hnegR : ∀ c ∈ r.neg, c ∉ M := fun c hc => hneg c (List.mem_append_left _ hc)
    have hqMem : (⟨r.head, r.pos⟩ : PosDisjRule A) ∈ disjReduct P M :=
      (mem_disjReduct_iff P M _).mpr ⟨r, hrP, rfl, rfl, hnegR⟩
    obtain ⟨h', hh', hh'M⟩ := hmod _ hqMem hpos
    by_cases heq : h' = h
    · exact heq ▸ hh'M
    · exfalso
      have hflt : h' ∈ r.head.filter (· ≠ h) :=
        List.mem_filter.mpr ⟨hh', decide_eq_true heq⟩
      exact hneg h' (List.mem_append_right _ hflt) hh'M

/-- **Unconditional Backward Soundness of Shifting (`isDisjStableModel_of_shiftProg_isStableModel`):**
For EVERY disjunctive logic program `P` with non-empty heads (even non-HCF programs), every normal
stable model of `shiftProg P` is a disjunctive stable model of `P`. -/
theorem isDisjStableModel_of_shiftProg_isStableModel [Fintype A] {P : DisjProg A}
    (hne : HasNonEmptyHeads P) {M : Finset A} (hst : IsStableModel (shiftProg P) M) :
    IsDisjStableModel P M := by
  have hcl : IsClassicalModel (shiftProg P) M := isStableModel_isClassicalModel hst
  have hMmod : IsPosDisjModel (disjReduct P M) M := (isClassicalModel_shiftProg_iff hne M).mp hcl
  refine ⟨hMmod, fun S hSM hSmod => ?_⟩
  have hSpos : IsPosModel (reduct (shiftProg P) M) S := by
    intro q hq hposS
    rw [mem_reduct_iff] at hq
    rcases hq with ⟨nr, hnr, hhead, hposEq, hnegM⟩
    obtain ⟨r, hrP, h, hh, rfl⟩ := (mem_shiftProg_iff P nr).mp hnr
    have hnegR : ∀ c ∈ r.neg, c ∉ M := fun c hc => hnegM c (List.mem_append_left _ hc)
    have hqDisj : (⟨r.head, r.pos⟩ : PosDisjRule A) ∈ disjReduct P M :=
      (mem_disjReduct_iff P M _).mpr ⟨r, hrP, rfl, rfl, hnegR⟩
    have hposS' : ∀ b ∈ r.pos, b ∈ S := fun b hb => hposS b (hposEq ▸ hb)
    obtain ⟨h', hh', hh'S⟩ := hSmod _ hqDisj hposS'
    by_cases heq : h' = h
    · exact hhead ▸ (heq ▸ hh'S)
    · exfalso
      have hflt : h' ∈ r.head.filter (· ≠ h) :=
        List.mem_filter.mpr ⟨hh', decide_eq_true heq⟩
      exact hnegM h' (List.mem_append_right _ hflt) (hSM hh'S)
  have hLsub : gamma (shiftProg P) M ⊆ S := posLFP_subset_of_isPosModel (reduct (shiftProg P) M) hSpos
  rw [hst] at hLsub
  exact Finset.Subset.antisymm hSM hLsub

/-- **Flagship Theorem (Ben-Eliyahu–Dechter 1994, Theorem 2.6):**
For every head-cycle-free disjunctive logic program `P` with non-empty heads, a finite atom set
`M` is a Gelfond–Lifschitz disjunctive stable model of `P` if and only if `M` is a normal stable
model of the shifted normal program `shiftProg P` under live
`PNP.VGRS91WellFoundedAndStableTheorem.IsStableModel`. -/
theorem bed94_hcf_shift_equiv [Fintype A] {P : DisjProg A}
    (hne : HasNonEmptyHeads P) (hhcf : IsHeadCycleFree P) (M : Finset A) :
    IsDisjStableModel P M ↔ IsStableModel (shiftProg P) M := by
  classical
  constructor
  · intro hM
    set L : Finset A := gamma (shiftProg P) M
    have hcl : IsClassicalModel (shiftProg P) M :=
      (isClassicalModel_shiftProg_iff hne M).mpr hM.1
    have hLM : L ⊆ M :=
      gamma_le_of_prefix (shiftProg P) M ((isClassicalModel_iff_posTP_reduct_subset _ M).mp hcl)
    by_contra hneL
    have hDnonempty : (M \ L).Nonempty := by
      by_contra hEmp
      have hSub : M ⊆ L := by
        intro x hxM
        by_contra hxL
        exact hEmp ⟨x, Finset.mem_sdiff.mpr ⟨hxM, hxL⟩⟩
      exact hneL (Finset.Subset.antisymm hLM hSub)
    obtain ⟨u, huD, huMin⟩ := Finset.exists_min_image (M \ L) (sccRank P) hDnonempty
    let K : Finset A := (M \ L).filter (fun v => InSamePosSCC P u v)
    have huK : u ∈ K := Finset.mem_filter.mpr ⟨huD, inSamePosSCC_refl P u⟩
    have hKM : K ⊆ M := fun x hxK => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxK).1).1
    let S : Finset A := M \ K
    have hSM : S ⊆ M := Finset.sdiff_subset
    have hSneM : S ≠ M := by
      intro heq
      have huM : u ∈ M := hKM huK
      rw [← heq] at huM
      exact (Finset.mem_sdiff.mp huM).2 huK
    have hSmod : IsPosDisjModel (disjReduct P M) S := by
      intro q hq hposS
      rw [mem_disjReduct_iff] at hq
      rcases hq with ⟨r, hrP, hheadEq, hposEq, hnegM⟩
      have hposSR : ∀ b ∈ r.pos, b ∈ S := fun b hb => hposS b (hposEq ▸ hb)
      have hposM : ∀ b ∈ r.pos, b ∈ M := fun b hb => hSM (hposSR b hb)
      have hqM : (⟨r.head, r.pos⟩ : PosDisjRule A) ∈ disjReduct P M :=
        (mem_disjReduct_iff P M _).mpr ⟨r, hrP, rfl, rfl, hnegM⟩
      obtain ⟨h, hh, hhM⟩ := hM.1 _ hqM hposM
      by_cases hexOut : ∃ h' ∈ r.head, h' ∈ M ∧ h' ∉ K
      · obtain ⟨h', hh', hh'M, hh'NotK⟩ := hexOut
        exact ⟨h', hheadEq ▸ hh', Finset.mem_sdiff.mpr ⟨hh'M, hh'NotK⟩⟩
      · exfalso
        push Not at hexOut
        have hhK : h ∈ K := hexOut h hh hhM
        have hhSCC : InSamePosSCC P u h := (Finset.mem_filter.mp hhK).2
        have hhNotL : h ∉ L := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hhK).1).2
        have hotherNotM : ∀ h' ∈ r.head, h' ≠ h → h' ∉ M := by
          intro h' hh' hneH h'M
          have hh'K : h' ∈ K := hexOut h' hh' h'M
          have hh'SCC : InSamePosSCC P u h' := (Finset.mem_filter.mp hh'K).2
          exact hhcf r hrP h' hh' h hh hneH
            (inSamePosSCC_trans (inSamePosSCC_symm hh'SCC) hhSCC)
        have hposL : ∀ b ∈ r.pos, b ∈ L := by
          intro b hb
          have hbS : b ∈ S := hposSR b hb
          have hbM : b ∈ M := (Finset.mem_sdiff.mp hbS).1
          have hbNotK : b ∉ K := (Finset.mem_sdiff.mp hbS).2
          by_contra hbNotL
          have hbD : b ∈ M \ L := Finset.mem_sdiff.mpr ⟨hbM, hbNotL⟩
          have hub : PosReach P u b := posReach_trans hhSCC.1 (posReach_single ⟨r, hrP, hh, hb⟩)
          have hrankLe : sccRank P u ≤ sccRank P b := huMin b hbD
          have hubSCC : InSamePosSCC P u b := inSamePosSCC_of_posReach_and_rank_le hub hrankLe
          exact hbNotK (Finset.mem_filter.mpr ⟨hbD, hubSCC⟩)
        have hnrMem : (⟨h, r.pos, r.neg ++ r.head.filter (· ≠ h)⟩ : NormalRule A) ∈ shiftProg P :=
          (mem_shiftProg_iff P _).mpr ⟨r, hrP, h, hh, rfl⟩
        have hnegAll : ∀ c ∈ r.neg ++ r.head.filter (· ≠ h), c ∉ M := by
          intro c hc
          rcases List.mem_append.mp hc with hcN | hcH
          · exact hnegM c hcN
          · obtain ⟨hcHead, hcNe⟩ := List.mem_filter.mp hcH
            exact hotherNotM c hcHead (of_decide_eq_true hcNe)
        have hLpos : IsPosModel (reduct (shiftProg P) M) L :=
          posLFP_isPosModel (reduct (shiftProg P) M)
        have hqRed : (⟨h, r.pos⟩ : PosRule A) ∈ reduct (shiftProg P) M :=
          (mem_reduct_iff (shiftProg P) M _).mpr ⟨_, hnrMem, rfl, rfl, hnegAll⟩
        exact hhNotL (hLpos _ hqRed hposL)
    exact hSneM (hM.2 S hSM hSmod)
  · exact isDisjStableModel_of_shiftProg_isStableModel hne

end Shifting

/-! ## Section 3: Exact Non-HCF Separation Witness & Positive HCF Example -/

/-- Canonical 2-atom non-HCF positive disjunctive program `{0 ∨ 1 ← ; 0 ← 1 ; 1 ← 0}`
(Ben-Eliyahu–Dechter 1994 Example 2.3): atoms `0` and `1` lie in the same positive SCC and appear
together in the disjunctive head `0 ∨ 1`. -/
def nonHCFWitnessProg : DisjProg (Fin 2) :=
  [⟨[0, 1], [], []⟩, ⟨[0], [1], []⟩, ⟨[1], [0], []⟩]

/-- `nonHCFWitnessProg` has non-empty heads. -/
theorem nonHCFWitness_hasNonEmptyHeads : HasNonEmptyHeads nonHCFWitnessProg := by
  intro r hr
  simp only [nonHCFWitnessProg, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp

/-- `nonHCFWitnessProg` violates the Ben-Eliyahu–Dechter head-cycle-free condition. -/
theorem nonHCFWitness_not_hcf : ¬ IsHeadCycleFree nonHCFWitnessProg := by
  intro hhcf
  have hr0 : (⟨[0, 1], [], []⟩ : DisjRule (Fin 2)) ∈ nonHCFWitnessProg := by
    simp [nonHCFWitnessProg]
  have hr1 : (⟨[0], [1], []⟩ : DisjRule (Fin 2)) ∈ nonHCFWitnessProg := by
    simp [nonHCFWitnessProg]
  have hr2 : (⟨[1], [0], []⟩ : DisjRule (Fin 2)) ∈ nonHCFWitnessProg := by
    simp [nonHCFWitnessProg]
  have h01 : PosReach nonHCFWitnessProg 0 1 :=
    posReach_single ⟨⟨[0], [1], []⟩, hr1, by simp, by simp⟩
  have h10 : PosReach nonHCFWitnessProg 1 0 :=
    posReach_single ⟨⟨[1], [0], []⟩, hr2, by simp, by simp⟩
  exact hhcf _ hr0 0 (by simp) 1 (by simp) (by decide) ⟨h01, h10⟩

/-- `Finset.univ = {0, 1}` is the unique disjunctive stable model of `nonHCFWitnessProg`. -/
theorem nonHCFWitness_unique_disjStableModel (M : Finset (Fin 2)) :
    IsDisjStableModel nonHCFWitnessProg M ↔ M = Finset.univ := by
  have hmod : ∀ S : Finset (Fin 2),
      IsPosDisjModel (disjReduct nonHCFWitnessProg M) S ↔ S = Finset.univ := by
    intro S
    have hred : disjReduct nonHCFWitnessProg M =
        [⟨[0, 1], []⟩, ⟨[0], [1]⟩, ⟨[1], [0]⟩] := rfl
    rw [hred]
    constructor
    · intro hS
      have h01 : (0 : Fin 2) ∈ S ∨ (1 : Fin 2) ∈ S := by
        obtain ⟨h, hh, hhS⟩ := hS ⟨[0, 1], []⟩ (by simp) (fun _ hb => (List.not_mem_nil hb).elim)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl
        · exact Or.inl hhS
        · exact Or.inr hhS
      have h0of1 : (1 : Fin 2) ∈ S → (0 : Fin 2) ∈ S := fun h1 => by
        obtain ⟨h, hh, hhS⟩ := hS ⟨[0], [1]⟩ (by simp) (fun b hb => by
          rw [List.mem_singleton.mp hb]; exact h1)
        rw [List.mem_singleton.mp hh] at hhS; exact hhS
      have h1of0 : (0 : Fin 2) ∈ S → (1 : Fin 2) ∈ S := fun h0 => by
        obtain ⟨h, hh, hhS⟩ := hS ⟨[1], [0]⟩ (by simp) (fun b hb => by
          rw [List.mem_singleton.mp hb]; exact h0)
        rw [List.mem_singleton.mp hh] at hhS; exact hhS
      have h0 : (0 : Fin 2) ∈ S := h01.elim id h0of1
      have h1 : (1 : Fin 2) ∈ S := h1of0 h0
      ext x
      simp only [Finset.mem_univ, iff_true]
      match x with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
    · rintro rfl q hq _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, by simp, Finset.mem_univ 0⟩
      · exact ⟨0, by simp, Finset.mem_univ 0⟩
      · exact ⟨1, by simp, Finset.mem_univ 1⟩
  unfold IsDisjStableModel IsMinPosDisjModel
  constructor
  · intro hM; exact (hmod M).mp hM.1
  · rintro rfl
    exact ⟨(hmod Finset.univ).mpr rfl, fun S _ hS => (hmod S).mp hS⟩

/-- The shifted normal program `shiftProg nonHCFWitnessProg` admits ZERO normal stable models. -/
theorem nonHCFWitness_shiftProg_no_stableModel (M : Finset (Fin 2)) :
    ¬ IsStableModel (shiftProg nonHCFWitnessProg) M := by
  intro hst
  have hdisj : IsDisjStableModel nonHCFWitnessProg M :=
    isDisjStableModel_of_shiftProg_isStableModel nonHCFWitness_hasNonEmptyHeads hst
  have hMuniv : M = Finset.univ := (nonHCFWitness_unique_disjStableModel M).mp hdisj
  subst hMuniv
  obtain ⟨_, lvl, _, hsupp⟩ :=
    (isStableModel_iff_model_and_levelMap (shiftProg nonHCFWitnessProg) Finset.univ).mp hst
  have hshift : shiftProg nonHCFWitnessProg =
      [⟨0, [], [1]⟩, ⟨1, [], [0]⟩, ⟨0, [1], []⟩, ⟨1, [0], []⟩] := by
    decide
  rw [hshift] at hsupp
  have hstep0 : lvl 1 < lvl 0 := by
    obtain ⟨r, hr, hhead, hneg, hpos⟩ := hsupp 0 (Finset.mem_univ 0)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (hneg 1 (by simp) (Finset.mem_univ 1)).elim
    · exact ((by decide : (1 : Fin 2) ≠ 0) hhead).elim
    · exact (hpos 1 (by simp)).2
    · exact ((by decide : (1 : Fin 2) ≠ 0) hhead).elim
  have hstep1 : lvl 0 < lvl 1 := by
    obtain ⟨r, hr, hhead, hneg, hpos⟩ := hsupp 1 (Finset.mem_univ 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ((by decide : (0 : Fin 2) ≠ 1) hhead).elim
    · exact (hneg 0 (by simp) (Finset.mem_univ 0)).elim
    · exact ((by decide : (0 : Fin 2) ≠ 1) hhead).elim
    · exact (hpos 0 (by simp)).2
  omega

/-- **Sharpness of Ben-Eliyahu–Dechter (1994) Shifting (`nonHCFWitness_separates_shift`):**
There exists a 2-atom positive disjunctive program with non-empty heads that violates HCF,
admits a unique disjunctive stable model (`Finset.univ`), and whose shifted normal program has
zero normal stable models. -/
theorem nonHCFWitness_separates_shift :
    HasNonEmptyHeads nonHCFWitnessProg ∧
    ¬ IsHeadCycleFree nonHCFWitnessProg ∧
    (∃ M : Finset (Fin 2), IsDisjStableModel nonHCFWitnessProg M) ∧
    (∀ M : Finset (Fin 2), ¬ IsStableModel (shiftProg nonHCFWitnessProg) M) :=
  ⟨nonHCFWitness_hasNonEmptyHeads,
   nonHCFWitness_not_hcf,
   ⟨Finset.univ, (nonHCFWitness_unique_disjStableModel Finset.univ).mpr rfl⟩,
   nonHCFWitness_shiftProg_no_stableModel⟩

/-- Canonical 2-atom HCF disjunctive choice program `{0 ∨ 1 ←}` illustrating exact shifting
preservation: its two disjunctive stable models `{0}` and `{1}` coincide with the stable models of
`shiftProg hcfChoiceProg = {0 ← ¬1 ; 1 ← ¬0}`. -/
def hcfChoiceProg : DisjProg (Fin 2) := [⟨[0, 1], [], []⟩]

/-- `hcfChoiceProg` is head-cycle-free with non-empty heads, and its disjunctive stable models
coincide with the normal stable models of `shiftProg hcfChoiceProg` (`{0}` and `{1}`). -/
theorem hcfChoiceProg_spec :
    HasNonEmptyHeads hcfChoiceProg ∧
    IsHeadCycleFree hcfChoiceProg ∧
    (∀ M : Finset (Fin 2),
      IsDisjStableModel hcfChoiceProg M ↔ IsStableModel (shiftProg hcfChoiceProg) M) ∧
    IsDisjStableModel hcfChoiceProg {0} ∧
    IsDisjStableModel hcfChoiceProg {1} := by
  have hne : HasNonEmptyHeads hcfChoiceProg := by
    intro r hr; simp only [hcfChoiceProg, List.mem_singleton] at hr; subst hr; simp
  have hhcf : IsHeadCycleFree hcfChoiceProg := by
    intro r hr a ha b hb hneAB hscc
    have hnoEdge : ∀ x y : Fin 2, ¬ PosDepEdge hcfChoiceProg x y := by
      rintro x y ⟨r', hr', _, hy⟩
      simp only [hcfChoiceProg, List.mem_singleton] at hr'; subst hr'; exact List.not_mem_nil hy
    cases hscc.1 with
    | refl => exact hneAB rfl
    | tail _ hstep => exact hnoEdge _ _ hstep
  have heq := bed94_hcf_shift_equiv hne hhcf
  have h0 : IsDisjStableModel hcfChoiceProg {0} := by
    rw [heq]
    have hshift : shiftProg hcfChoiceProg = [⟨0, [], [1]⟩, ⟨1, [], [0]⟩] := by decide
    rw [hshift]
    refine isStableModel_of_model_and_levelMap (fun r hr _ hneg => ?_) (fun _ => 0) (fun u hu => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp
      · exact (hneg 0 (by simp) (by simp)).elim
    · rw [Finset.mem_singleton] at hu; subst hu
      exact ⟨⟨0, [], [1]⟩, by simp, rfl, fun c hc => by
        rw [List.mem_singleton.mp hc]; decide, fun _ hb => (List.not_mem_nil hb).elim⟩
  have h1 : IsDisjStableModel hcfChoiceProg {1} := by
    rw [heq]
    have hshift : shiftProg hcfChoiceProg = [⟨0, [], [1]⟩, ⟨1, [], [0]⟩] := by decide
    rw [hshift]
    refine isStableModel_of_model_and_levelMap (fun r hr _ hneg => ?_) (fun _ => 0) (fun u hu => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (hneg 1 (by simp) (by simp)).elim
      · simp
    · rw [Finset.mem_singleton] at hu; subst hu
      exact ⟨⟨1, [], [0]⟩, by simp, rfl, fun c hc => by
        rw [List.mem_singleton.mp hc]; decide, fun _ hb => (List.not_mem_nil hb).elim⟩
  exact ⟨hne, hhcf, heq, h0, h1⟩

/-! ## Section 4: Complete `5/5` Ben-Eliyahu–Dechter (1994) Boundary & Corner Cases -/

/-- Corner Case 1 (Self-loop `0 ← 0`): `{0 ∨ 1 ← ; 0 ← 0}` is head-cycle-free because a self-loop
on a single atom never merges two distinct head atoms into the same positive SCC. -/
def selfLoopHCFProg : DisjProg (Fin 2) :=
  [⟨[0, 1], [], []⟩, ⟨[0], [0], []⟩]

/-- Verification of Corner Case 1 (`selfLoopHCFProg`): HCF holds, shifting preserves all stable
models, and both `{0}` and `{1}` are disjunctive (and shifted normal) stable models. -/
theorem selfLoopHCFProg_spec :
    HasNonEmptyHeads selfLoopHCFProg ∧
    IsHeadCycleFree selfLoopHCFProg ∧
    (∀ M : Finset (Fin 2),
      IsDisjStableModel selfLoopHCFProg M ↔ IsStableModel (shiftProg selfLoopHCFProg) M) ∧
    IsDisjStableModel selfLoopHCFProg {0} ∧
    IsDisjStableModel selfLoopHCFProg {1} := by
  have hne : HasNonEmptyHeads selfLoopHCFProg := by
    intro r hr; simp only [selfLoopHCFProg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp
  have hhcf : IsHeadCycleFree selfLoopHCFProg := by
    rw [isHeadCycleFree_iff_levelMap]
    refine ⟨fun i => i.val, fun i => by simp, fun r hr a ha b hb => ?_,
      fun _ _ a _ b _ hneAB => ?_⟩
    · simp only [selfLoopHCFProg, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (List.not_mem_nil hb).elim
      · simp only [List.mem_singleton] at ha hb; subst ha; subst hb; exact le_rfl
    · exact fun heq => hneAB (Fin.ext heq)
  have heq := bed94_hcf_shift_equiv hne hhcf
  have hredEq : ∀ M : Finset (Fin 2),
      disjReduct selfLoopHCFProg M = [⟨[0, 1], []⟩, ⟨[0], [0]⟩] := fun _ => rfl
  have h0 : IsDisjStableModel selfLoopHCFProg {0} := by
    refine ⟨fun q hq _ => ?_, fun S hS hSmod => ?_⟩
    · rw [hredEq] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> exact ⟨0, by simp, by simp⟩
    · rw [hredEq] at hSmod
      obtain ⟨h, hh, hhS⟩ := hSmod ⟨[0, 1], []⟩ (by simp) (fun _ hb => (List.not_mem_nil hb).elim)
      have hh0 : h = 0 := Finset.mem_singleton.mp (hS hhS)
      exact Finset.Subset.antisymm hS (Finset.singleton_subset_iff.mpr (hh0 ▸ hhS))
  have h1 : IsDisjStableModel selfLoopHCFProg {1} := by
    refine ⟨fun q hq hpos => ?_, fun S hS hSmod => ?_⟩
    · rw [hredEq] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨1, by simp, by simp⟩
      · have h0in : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := hpos 0 (by simp)
        exact ((by decide : (0 : Fin 2) ≠ 1) (Finset.mem_singleton.mp h0in)).elim
    · rw [hredEq] at hSmod
      obtain ⟨h, hh, hhS⟩ := hSmod ⟨[0, 1], []⟩ (by simp) (fun _ hb => (List.not_mem_nil hb).elim)
      have hh1 : h = 1 := Finset.mem_singleton.mp (hS hhS)
      exact Finset.Subset.antisymm hS (Finset.singleton_subset_iff.mpr (hh1 ▸ hhS))
  exact ⟨hne, hhcf, heq, h0, h1⟩

/-- Corner Case 2 (One-way positive edge `0 ← 1`): `{0 ∨ 1 ← ; 0 ← 1}` is head-cycle-free because
reachability between `0` and `1` is asymmetric; its unique stable model is `{0}`. -/
def oneWayHCFProg : DisjProg (Fin 2) :=
  [⟨[0, 1], [], []⟩, ⟨[0], [1], []⟩]

/-- Verification of Corner Case 2 (`oneWayHCFProg`): HCF holds, shifting is exact, and `{0}` is
the unique disjunctive (and shifted normal) stable model. -/
theorem oneWayHCFProg_spec :
    HasNonEmptyHeads oneWayHCFProg ∧
    IsHeadCycleFree oneWayHCFProg ∧
    (∀ M : Finset (Fin 2),
      IsDisjStableModel oneWayHCFProg M ↔ IsStableModel (shiftProg oneWayHCFProg) M) ∧
    (∀ M : Finset (Fin 2), IsDisjStableModel oneWayHCFProg M ↔ M = {0}) := by
  have hne : HasNonEmptyHeads oneWayHCFProg := by
    intro r hr; simp only [oneWayHCFProg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp
  have hhcf : IsHeadCycleFree oneWayHCFProg := by
    rw [isHeadCycleFree_iff_levelMap]
    refine ⟨fun i => if i = 0 then 1 else 0,
      fun i => by simp only [Fintype.card_fin]; split_ifs <;> omega,
      fun r hr a ha b hb => ?_, fun _ _ a _ b _ hneAB => ?_⟩
    · simp only [oneWayHCFProg, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (List.not_mem_nil hb).elim
      · simp only [List.mem_singleton] at ha hb; subst ha; subst hb; decide
    · match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ => exact (hneAB rfl).elim
      | ⟨0, _⟩, ⟨1, _⟩ => simp
      | ⟨1, _⟩, ⟨0, _⟩ => simp
      | ⟨1, _⟩, ⟨1, _⟩ => exact (hneAB rfl).elim
  have heq := bed94_hcf_shift_equiv hne hhcf
  have hredEq : ∀ M : Finset (Fin 2),
      disjReduct oneWayHCFProg M = [⟨[0, 1], []⟩, ⟨[0], [1]⟩] := fun _ => rfl
  have h0mod : ∀ M : Finset (Fin 2), IsPosDisjModel (disjReduct oneWayHCFProg M) {0} := by
    intro M q hq hpos
    rw [hredEq] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, by simp, by simp⟩
    · have h1in : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := hpos 1 (by simp)
      exact ((by decide : (1 : Fin 2) ≠ 0) (Finset.mem_singleton.mp h1in)).elim
  have hmem0 : ∀ M S : Finset (Fin 2), IsPosDisjModel (disjReduct oneWayHCFProg M) S → (0 : Fin 2) ∈ S := by
    intro M S hS
    rw [hredEq] at hS
    obtain ⟨h, hh, hhS⟩ := hS ⟨[0, 1], []⟩ (by simp) (fun _ hb => (List.not_mem_nil hb).elim)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact hhS
    · obtain ⟨h', hh', hh'S⟩ := hS ⟨[0], [1]⟩ (by simp) (fun b hb => by
        rw [List.mem_singleton.mp hb]; exact hhS)
      rw [List.mem_singleton.mp hh'] at hh'S; exact hh'S
  refine ⟨hne, hhcf, heq, fun M => ⟨fun hM => ?_, ?_⟩⟩
  · have h0M : (0 : Fin 2) ∈ M := hmem0 M M hM.1
    exact (hM.2 {0} (Finset.singleton_subset_iff.mpr h0M) (h0mod M)).symm
  · rintro rfl
    refine ⟨h0mod {0}, fun S hS hSmod => ?_⟩
    exact Finset.Subset.antisymm hS (Finset.singleton_subset_iff.mpr (hmem0 {0} S hSmod))

/-- Corner Case 3 (3-cycle across disjunctive heads): `{0 ∨ 1 ∨ 2 ← ; 0 ← 1 ; 1 ← 2 ; 2 ← 0}`
violates HCF across a 3-atom SCC, has unique disjunctive stable model `{0, 1, 2}`, and loses it
completely under shifting. -/
def threeCycleNonHCFProg : DisjProg (Fin 3) :=
  [⟨[0, 1, 2], [], []⟩, ⟨[0], [1], []⟩, ⟨[1], [2], []⟩, ⟨[2], [0], []⟩]

/-- Verification of Corner Case 3 (`threeCycleNonHCFProg`): non-HCF with unique disjunctive stable
model `Finset.univ = {0, 1, 2}` and zero normal stable models after shifting. -/
theorem threeCycleNonHCFProg_spec :
    HasNonEmptyHeads threeCycleNonHCFProg ∧
    ¬ IsHeadCycleFree threeCycleNonHCFProg ∧
    (∀ M : Finset (Fin 3), IsDisjStableModel threeCycleNonHCFProg M ↔ M = Finset.univ) ∧
    (∀ M : Finset (Fin 3), ¬ IsStableModel (shiftProg threeCycleNonHCFProg) M) := by
  have hne : HasNonEmptyHeads threeCycleNonHCFProg := by
    intro r hr; simp only [threeCycleNonHCFProg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  have hnotHcf : ¬ IsHeadCycleFree threeCycleNonHCFProg := by
    intro hhcf
    have h01 : PosReach threeCycleNonHCFProg 0 1 :=
      posReach_single ⟨⟨[0], [1], []⟩, by simp [threeCycleNonHCFProg], by simp, by simp⟩
    have h12 : PosReach threeCycleNonHCFProg 1 2 :=
      posReach_single ⟨⟨[1], [2], []⟩, by simp [threeCycleNonHCFProg], by simp, by simp⟩
    have h20 : PosReach threeCycleNonHCFProg 2 0 :=
      posReach_single ⟨⟨[2], [0], []⟩, by simp [threeCycleNonHCFProg], by simp, by simp⟩
    exact hhcf ⟨[0, 1, 2], [], []⟩ (by simp [threeCycleNonHCFProg]) 0 (by simp) 1 (by simp)
      (by decide) ⟨h01, posReach_trans h12 h20⟩
  have hmod : ∀ M S : Finset (Fin 3),
      IsPosDisjModel (disjReduct threeCycleNonHCFProg M) S ↔ S = Finset.univ := by
    intro M S
    have hred : disjReduct threeCycleNonHCFProg M =
        [⟨[0, 1, 2], []⟩, ⟨[0], [1]⟩, ⟨[1], [2]⟩, ⟨[2], [0]⟩] := rfl
    rw [hred]
    constructor
    · intro hS
      have h0of1 : (1 : Fin 3) ∈ S → (0 : Fin 3) ∈ S := fun h1 => by
        obtain ⟨h, hh, hhS⟩ := hS ⟨[0], [1]⟩ (by simp) (fun b hb => by
          rw [List.mem_singleton.mp hb]; exact h1)
        rw [List.mem_singleton.mp hh] at hhS; exact hhS
      have h1of2 : (2 : Fin 3) ∈ S → (1 : Fin 3) ∈ S := fun h2 => by
        obtain ⟨h, hh, hhS⟩ := hS ⟨[1], [2]⟩ (by simp) (fun b hb => by
          rw [List.mem_singleton.mp hb]; exact h2)
        rw [List.mem_singleton.mp hh] at hhS; exact hhS
      have h2of0 : (0 : Fin 3) ∈ S → (2 : Fin 3) ∈ S := fun h0 => by
        obtain ⟨h, hh, hhS⟩ := hS ⟨[2], [0]⟩ (by simp) (fun b hb => by
          rw [List.mem_singleton.mp hb]; exact h0)
        rw [List.mem_singleton.mp hh] at hhS; exact hhS
      obtain ⟨h, hh, hhS⟩ := hS ⟨[0, 1, 2], []⟩ (by simp) (fun _ hb => (List.not_mem_nil hb).elim)
      have h0 : (0 : Fin 3) ∈ S := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
        rcases hh with rfl | rfl | rfl
        · exact hhS
        · exact h0of1 hhS
        · exact h0of1 (h1of2 hhS)
      have h2 : (2 : Fin 3) ∈ S := h2of0 h0
      have h1 : (1 : Fin 3) ∈ S := h1of2 h2
      ext x; simp only [Finset.mem_univ, iff_true]
      match x with
      | ⟨0, _⟩ => exact h0
      | ⟨1, _⟩ => exact h1
      | ⟨2, _⟩ => exact h2
    · rintro rfl q hq _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨0, by simp, Finset.mem_univ 0⟩
      · exact ⟨0, by simp, Finset.mem_univ 0⟩
      · exact ⟨1, by simp, Finset.mem_univ 1⟩
      · exact ⟨2, by simp, Finset.mem_univ 2⟩
  have huniq : ∀ M : Finset (Fin 3), IsDisjStableModel threeCycleNonHCFProg M ↔ M = Finset.univ := by
    intro M; unfold IsDisjStableModel IsMinPosDisjModel
    exact ⟨fun hM => (hmod M M).mp hM.1, fun hEq => hEq ▸
      ⟨(hmod Finset.univ Finset.univ).mpr rfl, fun S _ hS => (hmod Finset.univ S).mp hS⟩⟩
  refine ⟨hne, hnotHcf, huniq, fun M hst => ?_⟩
  have hMuniv : M = Finset.univ :=
    (huniq M).mp (isDisjStableModel_of_shiftProg_isStableModel hne hst)
  subst hMuniv
  obtain ⟨_, lvl, _, hsupp⟩ :=
    (isStableModel_iff_model_and_levelMap (shiftProg threeCycleNonHCFProg) Finset.univ).mp hst
  have hshift : shiftProg threeCycleNonHCFProg =
      [⟨0, [], [1, 2]⟩, ⟨1, [], [0, 2]⟩, ⟨2, [], [0, 1]⟩,
       ⟨0, [1], []⟩, ⟨1, [2], []⟩, ⟨2, [0], []⟩] := by decide
  rw [hshift] at hsupp
  have h01 : lvl 1 < lvl 0 := by
    obtain ⟨r, hr, hhead, hneg, hpos⟩ := hsupp 0 (Finset.mem_univ 0)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hneg 1 (by simp) (Finset.mem_univ 1)).elim
    · exact ((by decide : (1 : Fin 3) ≠ 0) hhead).elim
    · exact ((by decide : (2 : Fin 3) ≠ 0) hhead).elim
    · exact (hpos 1 (by simp)).2
    · exact ((by decide : (1 : Fin 3) ≠ 0) hhead).elim
    · exact ((by decide : (2 : Fin 3) ≠ 0) hhead).elim
  have h12 : lvl 2 < lvl 1 := by
    obtain ⟨r, hr, hhead, hneg, hpos⟩ := hsupp 1 (Finset.mem_univ 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ((by decide : (0 : Fin 3) ≠ 1) hhead).elim
    · exact (hneg 0 (by simp) (Finset.mem_univ 0)).elim
    · exact ((by decide : (2 : Fin 3) ≠ 1) hhead).elim
    · exact ((by decide : (0 : Fin 3) ≠ 1) hhead).elim
    · exact (hpos 2 (by simp)).2
    · exact ((by decide : (2 : Fin 3) ≠ 1) hhead).elim
  have h20 : lvl 0 < lvl 2 := by
    obtain ⟨r, hr, hhead, hneg, hpos⟩ := hsupp 2 (Finset.mem_univ 2)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ((by decide : (0 : Fin 3) ≠ 2) hhead).elim
    · exact ((by decide : (1 : Fin 3) ≠ 2) hhead).elim
    · exact (hneg 0 (by simp) (Finset.mem_univ 0)).elim
    · exact ((by decide : (0 : Fin 3) ≠ 2) hhead).elim
    · exact ((by decide : (1 : Fin 3) ≠ 2) hhead).elim
    · exact (hpos 0 (by simp)).2
  omega

/-- Corner Case 4 (Disjoint outside positive cycle): `{0 ∨ 1 ← ; 2 ← 3 ; 3 ← 2}` has a non-trivial
positive SCC `{2, 3}` disjoint from the disjunctive head `{0, 1}`, so HCF still holds and shifting
preserves `{0}` and `{1}`. -/
def outsideCycleHCFProg : DisjProg (Fin 4) :=
  [⟨[0, 1], [], []⟩, ⟨[2], [3], []⟩, ⟨[3], [2], []⟩]

/-- Verification of Corner Case 4 (`outsideCycleHCFProg`): `InSamePosSCC 2 3` holds, yet the
program is HCF, shifting is exact, and both `{0}` and `{1}` are stable models. -/
theorem outsideCycleHCFProg_spec :
    HasNonEmptyHeads outsideCycleHCFProg ∧
    InSamePosSCC outsideCycleHCFProg 2 3 ∧
    IsHeadCycleFree outsideCycleHCFProg ∧
    (∀ M : Finset (Fin 4),
      IsDisjStableModel outsideCycleHCFProg M ↔ IsStableModel (shiftProg outsideCycleHCFProg) M) ∧
    IsDisjStableModel outsideCycleHCFProg {0} ∧
    IsDisjStableModel outsideCycleHCFProg {1} := by
  have hne : HasNonEmptyHeads outsideCycleHCFProg := by
    intro r hr; simp only [outsideCycleHCFProg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp
  have hscc23 : InSamePosSCC outsideCycleHCFProg 2 3 :=
    ⟨posReach_single ⟨⟨[2], [3], []⟩, by simp [outsideCycleHCFProg], by simp, by simp⟩,
     posReach_single ⟨⟨[3], [2], []⟩, by simp [outsideCycleHCFProg], by simp, by simp⟩⟩
  have hhcf : IsHeadCycleFree outsideCycleHCFProg := by
    rw [isHeadCycleFree_iff_levelMap]
    refine ⟨fun i => if i.val < 2 then i.val else 2,
      fun i => by simp only [Fintype.card_fin]; split_ifs <;> omega,
      fun r hr a ha b hb => ?_, fun r hr a ha b hb hneAB => ?_⟩
    · simp only [outsideCycleHCFProg, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (List.not_mem_nil hb).elim
      · simp only [List.mem_singleton] at ha hb; subst ha; subst hb; decide
      · simp only [List.mem_singleton] at ha hb; subst ha; subst hb; decide
    · simp only [outsideCycleHCFProg, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
      · simp only [List.mem_singleton] at ha hb; exact (hneAB (ha.trans hb.symm)).elim
      · simp only [List.mem_singleton] at ha hb; exact (hneAB (ha.trans hb.symm)).elim
  have heq := bed94_hcf_shift_equiv hne hhcf
  have hredEq : ∀ M : Finset (Fin 4),
      disjReduct outsideCycleHCFProg M = [⟨[0, 1], []⟩, ⟨[2], [3]⟩, ⟨[3], [2]⟩] := fun _ => rfl
  have h0 : IsDisjStableModel outsideCycleHCFProg {0} := by
    refine ⟨fun q hq hpos => ?_, fun S hS hSmod => ?_⟩
    · rw [hredEq] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨0, by simp, by simp⟩
      · exact ((by decide : (3 : Fin 4) ≠ 0) (Finset.mem_singleton.mp (hpos 3 (by simp)))).elim
      · exact ((by decide : (2 : Fin 4) ≠ 0) (Finset.mem_singleton.mp (hpos 2 (by simp)))).elim
    · rw [hredEq] at hSmod
      obtain ⟨h, hh, hhS⟩ := hSmod ⟨[0, 1], []⟩ (by simp) (fun _ hb => (List.not_mem_nil hb).elim)
      have hh0 : h = 0 := Finset.mem_singleton.mp (hS hhS)
      exact Finset.Subset.antisymm hS (Finset.singleton_subset_iff.mpr (hh0 ▸ hhS))
  have h1 : IsDisjStableModel outsideCycleHCFProg {1} := by
    refine ⟨fun q hq hpos => ?_, fun S hS hSmod => ?_⟩
    · rw [hredEq] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨1, by simp, by simp⟩
      · exact ((by decide : (3 : Fin 4) ≠ 1) (Finset.mem_singleton.mp (hpos 3 (by simp)))).elim
      · exact ((by decide : (2 : Fin 4) ≠ 1) (Finset.mem_singleton.mp (hpos 2 (by simp)))).elim
    · rw [hredEq] at hSmod
      obtain ⟨h, hh, hhS⟩ := hSmod ⟨[0, 1], []⟩ (by simp) (fun _ hb => (List.not_mem_nil hb).elim)
      have hh1 : h = 1 := Finset.mem_singleton.mp (hS hhS)
      exact Finset.Subset.antisymm hS (Finset.singleton_subset_iff.mpr (hh1 ▸ hhS))
  exact ⟨hne, hscc23, hhcf, heq, h0, h1⟩

/-- Corner Case 5 (Head atom appearing in its own positive body): `{0 ∨ 1 ← 0}` produces edges
`0 → 0` and `1 → 0` without `0 → 1`, so HCF still holds and `∅` is the unique stable model before
and after shifting. -/
def headInOwnBodyHCFProg : DisjProg (Fin 2) :=
  [⟨[0, 1], [0], []⟩]

/-- Verification of Corner Case 5 (`headInOwnBodyHCFProg`): HCF holds, shifting is exact, and `∅`
is the unique disjunctive (and shifted normal) stable model. -/
theorem headInOwnBodyHCFProg_spec :
    HasNonEmptyHeads headInOwnBodyHCFProg ∧
    IsHeadCycleFree headInOwnBodyHCFProg ∧
    (∀ M : Finset (Fin 2),
      IsDisjStableModel headInOwnBodyHCFProg M ↔
        IsStableModel (shiftProg headInOwnBodyHCFProg) M) ∧
    (∀ M : Finset (Fin 2), IsDisjStableModel headInOwnBodyHCFProg M ↔ M = ∅) := by
  have hne : HasNonEmptyHeads headInOwnBodyHCFProg := by
    intro r hr; simp only [headInOwnBodyHCFProg, List.mem_singleton] at hr; subst hr; simp
  have hhcf : IsHeadCycleFree headInOwnBodyHCFProg := by
    rw [isHeadCycleFree_iff_levelMap]
    refine ⟨fun i => i.val, fun i => by simp, fun r hr a ha b hb => ?_,
      fun _ _ a _ b _ hneAB heq => hneAB (Fin.ext heq)⟩
    simp only [headInOwnBodyHCFProg, List.mem_singleton] at hr; subst hr
    simp only [List.mem_singleton] at hb; subst hb; exact Nat.zero_le _
  have heq := bed94_hcf_shift_equiv hne hhcf
  have hempMod : ∀ M : Finset (Fin 2), IsPosDisjModel (disjReduct headInOwnBodyHCFProg M) ∅ := by
    intro M q hq hpos
    have hred : disjReduct headInOwnBodyHCFProg M = [⟨[0, 1], [0]⟩] := rfl
    rw [hred, List.mem_singleton] at hq; subst hq
    exact (Finset.notMem_empty 0 (hpos 0 (by simp))).elim
  refine ⟨hne, hhcf, heq, fun M => ⟨fun hM => ?_, ?_⟩⟩
  · exact (hM.2 ∅ (Finset.empty_subset M) (hempMod M)).symm
  · rintro rfl; exact ⟨hempMod ∅, fun S hS _ => Finset.subset_empty.mp hS⟩

/-- **Unified `5/5` Ben-Eliyahu–Dechter (1994) Corner-Case Suite (`bed94_five_corner_cases`):**
packages all five structural boundary witnesses (`selfLoopHCFProg`, `oneWayHCFProg`,
`threeCycleNonHCFProg`, `outsideCycleHCFProg`, `headInOwnBodyHCFProg`) alongside the 2-atom
non-HCF separation witness `nonHCFWitness_separates_shift`. -/
theorem bed94_five_corner_cases :
    (type_of% @selfLoopHCFProg_spec) ∧
    (type_of% @oneWayHCFProg_spec) ∧
    (type_of% @threeCycleNonHCFProg_spec) ∧
    (type_of% @outsideCycleHCFProg_spec) ∧
    (type_of% @headInOwnBodyHCFProg_spec) ∧
    (type_of% @nonHCFWitness_separates_shift) :=
  ⟨selfLoopHCFProg_spec, oneWayHCFProg_spec, threeCycleNonHCFProg_spec,
   outsideCycleHCFProg_spec, headInOwnBodyHCFProg_spec, nonHCFWitness_separates_shift⟩

/-! ## Section 5: `NP`-Completeness of HCF Disjunctive Stable-Model Existence (BED 1994) -/

/-- Decision language `HCFStableExistLang`: accepts a binary word `w` iff `w` decodes to a
well-formed ground disjunctive program with non-empty heads satisfying the Ben-Eliyahu–Dechter
head-cycle-free condition and admitting at least one disjunctive stable model. -/
noncomputable def HCFStableExistLang : Lang := fun w => by
  classical
  exact match decodeDisjProg w with
    | none => false
    | some inst =>
      if HasNonEmptyHeads inst.toDisjProg ∧ IsHeadCycleFree inst.toDisjProg then
        (wordsOfLen inst.numAtoms).any fun mw =>
          decide (IsDisjStableModel inst.toDisjProg (wordToFinset inst.numAtoms mw))
      else false

/-- Semantic characterization of `HCFStableExistLang`. -/
theorem hcfStableExistLang_iff (w : Word) :
    HCFStableExistLang w = true ↔
      ∃ inst : DisjProgInst, decodeDisjProg w = some inst ∧
        HasNonEmptyHeads inst.toDisjProg ∧ IsHeadCycleFree inst.toDisjProg ∧
        ∃ M : Finset (Fin inst.numAtoms), IsDisjStableModel inst.toDisjProg M := by
  classical
  unfold HCFStableExistLang
  cases hdec : decodeDisjProg w with
  | none => simp
  | some inst =>
    simp only [Option.some.injEq]
    by_cases hh : HasNonEmptyHeads inst.toDisjProg ∧ IsHeadCycleFree inst.toDisjProg
    · simp only [hh, and_self, ↓reduceIte, List.any_eq_true, mem_wordsOfLen_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨mw, _, hst⟩
        exact ⟨inst, rfl, hh.1, hh.2, wordToFinset inst.numAtoms mw, hst⟩
      · rintro ⟨_, rfl, _, _, M, hst⟩
        exact ⟨finsetToWord inst.numAtoms M, finsetToWord_length inst.numAtoms M, by simpa using hst⟩
    · simp only [hh, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
      rintro _ rfl hne hhcf _ _; exact hh ⟨hne, hhcf⟩

/-- Non-strict level comparison in a prefix-ones matrix `L`: `rowLevel N L b ≤ rowLevel N L a`
iff every `true` entry in row `b` is also `true` in row `a`. -/
theorem rowLevel_le_iff {N : ℕ} {L : Word} (hpre : IsPrefixOnesMatrix N L) (a b : Fin N) :
    rowLevel N L b ≤ rowLevel N L a ↔
      ∀ k < N, L.getD (b.val * N + k) false = true → L.getD (a.val * N + k) false = true := by
  constructor
  · intro hle k hk hbk
    have hlt : k < rowLevel N L b := (prefixOnes_getD_iff hpre b hk).mp hbk
    exact (prefixOnes_getD_iff hpre a hk).mpr (Nat.lt_of_lt_of_le hlt hle)
  · intro hall
    by_contra hgt
    have hlt : rowLevel N L a < rowLevel N L b := Nat.lt_of_not_ge hgt
    obtain ⟨k, hk, hbk, hak⟩ := (rowLevel_lt_iff hpre b a).mp hlt
    rw [hall k hk hbk] at hak
    cases hak

/-- Distinctness of two rows in a prefix-ones matrix `L`: `rowLevel N L a ≠ rowLevel N L b`
iff the two rows differ at some column `k < N`. -/
theorem rowLevel_ne_iff {N : ℕ} {L : Word} (hpre : IsPrefixOnesMatrix N L) (a b : Fin N) :
    rowLevel N L a ≠ rowLevel N L b ↔
      ∃ k < N,
        (L.getD (a.val * N + k) false = true ∧ L.getD (b.val * N + k) false = false) ∨
        (L.getD (b.val * N + k) false = true ∧ L.getD (a.val * N + k) false = false) := by
  constructor
  · intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k, hk, hb, ha⟩ := (rowLevel_lt_iff hpre b a).mp hlt
      exact ⟨k, hk, Or.inr ⟨hb, ha⟩⟩
    · obtain ⟨k, hk, ha, hb⟩ := (rowLevel_lt_iff hpre a b).mp hgt
      exact ⟨k, hk, Or.inl ⟨ha, hb⟩⟩
  · rintro ⟨k, hk, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩ heq
    · have h1 := (prefixOnes_getD_iff hpre a hk).mp ha
      rw [heq] at h1
      have h2 := (prefixOnes_getD_iff hpre b hk).mpr h1
      rw [hb] at h2; cases h2
    · have h1 := (prefixOnes_getD_iff hpre b hk).mp hb
      rw [← heq] at h1
      have h2 := (prefixOnes_getD_iff hpre a hk).mpr h1
      rw [ha] at h2; cases h2

/-- Every encoded level matrix `encodeLevelMatrix N lvl` satisfies `IsPrefixOnesMatrix N`. -/
theorem encodeLevelMatrix_isPrefixOnes (N : ℕ) (lvl : Fin N → ℕ) :
    IsPrefixOnesMatrix N (encodeLevelMatrix N lvl) := by
  intro a k hk h1
  rw [encodeLevelMatrix_getD N lvl a (k + 1) hk] at h1
  rw [encodeLevelMatrix_getD N lvl a k (by omega)]
  exact decide_eq_true (by have := of_decide_eq_true h1; omega)

/-- Row recovery for `encodeLevelMatrix`: whenever `lvl a < N`,
`rowLevel N (encodeLevelMatrix N lvl) a = lvl a`. -/
theorem rowLevel_encodeLevelMatrix {N : ℕ} {lvl : Fin N → ℕ}
    (hlt : ∀ a : Fin N, lvl a < N) (a : Fin N) :
    rowLevel N (encodeLevelMatrix N lvl) a = lvl a := by
  unfold rowLevel
  have haux : ∀ m : ℕ, m ≤ N →
      (List.range m).filter (fun k => (encodeLevelMatrix N lvl).getD (a.val * N + k) false) =
      List.range (min m (lvl a)) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.filter_append, ih (by omega), List.filter_cons, List.filter_nil,
        encodeLevelMatrix_getD N lvl a m (by omega)]
      by_cases hml : m < lvl a
      · simp [hml, show min (m + 1) (lvl a) = m + 1 by omega,
          show min m (lvl a) = m by omega, List.range_succ]
      · simp [hml, show min (m + 1) (lvl a) = lvl a by omega,
          show min m (lvl a) = lvl a by omega]
  have haLt : lvl a < N := hlt a
  rw [haux N le_rfl, Nat.min_eq_right (Nat.le_of_lt haLt), List.length_range]

/-- `BoolProg` checking `HasNonEmptyHeads inst.toDisjProg` on a valid encoded `DisjProgInst`. -/
def hasNonEmptyHeadsProg (w : WordProg) : BoolProg :=
  let hU := dpHUnary w; let rU := dpRUnary w; let bW := dpBodyW w
  .forAllIdx .inputLen (
    .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) rU))
    (.existsIdx .inputLen (
      .and (ltLenProg (.unaryExpr (.loopVar 0)) hU)
      (.bitAt bW (dpSlotBitOffProg w (.unaryExpr (.loopVar 1)) (.const []) (.unaryExpr (.loopVar 0)))))))

/-- Exact evaluation theorem for `hasNonEmptyHeadsProg`. -/
theorem evalB_hasNonEmptyHeadsProg (w : WordProg) (z : Word) {inst : DisjProgInst}
    (hwEnv : ∀ env : List ℕ, evalW w z env = evalW w z [])
    (hdec : decodeDisjProg (evalW w z []) = some inst)
    (hlenLe : (evalW w z []).length ≤ z.length) :
    evalB (hasNonEmptyHeadsProg w) z [] = decide (HasNonEmptyHeads inst.toDisjProg) := by
  have hwfB := decodeDisjProg_wf_and_bounds hdec
  obtain ⟨bodyW, hwForm, hbodyEq, hrulesEq, _⟩ := (decodeDisjProg_eq_some_iff _ inst).mp hdec
  set N := inst.numAtoms; set W := inst.atomWidth
  set H := inst.headWidth; set P := inst.posWidth; set Q := inst.negWidth
  set R := inst.rules.length
  have hRle : R ≤ z.length := Nat.le_trans hwfB.2.2.2.2.2.2 hlenLe
  have hHle : H ≤ z.length := Nat.le_trans hwfB.2.2.2.1 hlenLe
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [hasNonEmptyHeadsProg, dpHUnary, dpPUnary, dpQUnary, dpRUnary, dpWUnary, dpBodyW,
    dpSlotBitOffProg, ltLenProg, evalB, evalB_or, evalB_existsIdx, evalB_bitAt, evalW, evalW_cons,
    hwEnv, hwForm, fstWord_pairWord, sndWord_pairWord, PolyNatExpr.eval, List.all_eq_true,
    List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.length_cons, List.length_replicate,
    List.length_append, List.length_nil, Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
  constructor
  · intro hall r hr
    unfold DisjProgInst.toDisjProg at hr
    obtain ⟨rRaw, hrRaw, rfl⟩ := List.mem_map.mp hr
    obtain ⟨ri, hri, rfl⟩ := List.mem_iff_getElem.mp hrRaw
    rcases hall ri (by omega) with hbad | ⟨j, _, hjH, hpres⟩
    · exact (hbad (by omega)).elim
    · have hslot := (decodeRawRules_slot_getD W H P Q R bodyW ri hbodyEq hri).1 j (by omega)
      have hrEq : (decodeRawRules W H P Q R bodyW).getD ri ⟨[], [], []⟩ = inst.rules[ri]'hri := by
        rw [← hrulesEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri, Option.getD_some]
      rw [hrEq, hpres] at hslot; simp only [↓reduceIte] at hslot
      set v := bitsToNat ((bodyW.drop ((ri * (H + P + Q) + j) * (W + 1) + 1)).take W)
      have hrWf := hwfB.1 (inst.rules[ri]'hri) (List.getElem_mem hri)
      have hjL : j < (inst.rules[ri]'hri).head.length := by have := hrWf.1; omega
      have hvMem : some v ∈ (inst.rules[ri]'hri).head := by
        rw [← hslot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
        exact List.getElem_mem hjL
      have hvLt : v < N := (hrWf.2.2.2 (some v) (by simp [hvMem]) v rfl).1
      intro hnil
      dsimp only at hnil
      have hmem : (⟨v, hvLt⟩ : Fin N) ∈ toFinAtoms N (inst.rules[ri]'hri).head :=
        (mem_toFinAtoms_iff N _ ⟨v, hvLt⟩).mpr hvMem
      rw [hnil] at hmem; exact List.not_mem_nil hmem
  · intro hne ri _
    by_cases hri : ri < R
    · right
      have hrDisj : (⟨toFinAtoms N (inst.rules[ri]'hri).head, toFinAtoms N (inst.rules[ri]'hri).pos,
          toFinAtoms N (inst.rules[ri]'hri).neg⟩ : DisjRule (Fin N)) ∈ inst.toDisjProg :=
        List.mem_map.mpr ⟨inst.rules[ri]'hri, List.getElem_mem hri, rfl⟩
      have hneR : toFinAtoms N (inst.rules[ri]'hri).head ≠ [] := hne _ hrDisj
      obtain ⟨a, _, haCons⟩ := List.exists_cons_of_ne_nil hneR
      have haMem : a ∈ toFinAtoms N (inst.rules[ri]'hri).head := by
        rw [haCons]; exact List.mem_cons_self ..
      rw [mem_toFinAtoms_iff] at haMem
      obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp haMem
      have hrWf := hwfB.1 (inst.rules[ri]'hri) (List.getElem_mem hri)
      have hjH : j < H := by have := hrWf.1; omega
      have hslot := (decodeRawRules_slot_getD W H P Q R bodyW ri hbodyEq hri).1 j hjH
      have hrEq : (decodeRawRules W H P Q R bodyW).getD ri ⟨[], [], []⟩ = inst.rules[ri]'hri := by
        rw [← hrulesEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri, Option.getD_some]
      rw [hrEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjEq] at hslot
      split_ifs at hslot with hpres
      · exact ⟨j, by omega, by omega, hpres⟩
    · left; omega

/-- `BoolProg` verifying that `L_w` is an `N × N` prefix-ones matrix (`IsPrefixOnesMatrix N`). -/
def isPrefixOnesProg (nU L_w : WordProg) : BoolProg :=
  .forAllIdx .inputLen (
    .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) nU))
    (.forAllIdx .inputLen (
      .or (.not (ltLenProg (.cons true (.unaryExpr (.loopVar 0))) nU))
      (let idx0 := .append (.mulUnary (.unaryExpr (.loopVar 1)) nU) (.unaryExpr (.loopVar 0))
       .or (.not (.bitAt L_w (.cons true idx0))) (.bitAt L_w idx0)))))

/-- Exact evaluation theorem for `isPrefixOnesProg`. -/
theorem evalB_isPrefixOnesProg (nU L_w : WordProg) (z : Word) (N : ℕ)
    (hnEnv : ∀ env : List ℕ, evalW nU z env = List.replicate N true)
    (hLEnv : ∀ env : List ℕ, evalW L_w z env = evalW L_w z [])
    (hNle : N ≤ z.length) :
    evalB (isPrefixOnesProg nU L_w) z [] = true ↔ IsPrefixOnesMatrix N (evalW L_w z []) := by
  simp only [isPrefixOnesProg, ltLenProg, evalB, evalB_or, evalB_bitAt, evalW, evalW_cons,
    hnEnv, hLEnv, PolyNatExpr.eval, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, List.length_cons, List.length_replicate,
    List.length_append, List.getD_cons_zero, List.getD_cons_succ]
  constructor
  · intro hpreB a k hk h1
    have haN : a.val < N := a.isLt
    rcases hpreB a.val (by omega) with hbad | hok
    · exact (hbad (by omega)).elim
    · rcases hok k (by omega) with hbad' | (h0 | ht)
      · exact (hbad' (by omega)).elim
      · rw [show a.val * N + (k + 1) = a.val * N + k + 1 by omega] at h1
        rw [h1] at h0; cases h0
      · exact ht
  · intro hpre a _
    by_cases ha : a < N
    · right; intro k _
      by_cases hk : k + 1 < N
      · right
        by_cases h1 : (evalW L_w z []).getD (a * N + k + 1) false = true
        · right
          exact hpre ⟨a, ha⟩ k hk
            (by simpa [show a * N + (k + 1) = a * N + k + 1 by omega] using h1)
        · left; cases h : (evalW L_w z []).getD (a * N + k + 1) false <;> simp_all
      · left; omega
    · left; omega

/-- `BoolProg` verifying that a prefix-ones matrix `L_scc` represents a Ben-Eliyahu–Dechter
topological HCF level mapping (`isHeadCycleFree_iff_levelMap`) for a valid `DisjProgInst` `w`. -/
def hcfLevelVerifyProg (w L_scc : WordProg) : BoolProg :=
  let nU := dpNUnary w; let wU := dpWUnary w
  let hU := dpHUnary w; let pU := dpPUnary w
  let rU := dpRUnary w; let bW := dpBodyW w
  let hasHead (aIdx : ℕ) : BoolProg :=
    .existsIdx .inputLen (
      .and (ltLenProg (.unaryExpr (.loopVar 0)) hU)
      (let off := dpSlotBitOffProg w (.unaryExpr (.loopVar 1)) (.const []) (.unaryExpr (.loopVar 0))
       .and (.bitAt bW off) (binEqUnaryProg (.slice bW (.cons true off) wU) (.unaryExpr (.loopVar aIdx)))))
  let hasPos (bIdx : ℕ) : BoolProg :=
    .existsIdx .inputLen (
      .and (ltLenProg (.unaryExpr (.loopVar 0)) pU)
      (let off := dpSlotBitOffProg w (.unaryExpr (.loopVar 1)) hU (.unaryExpr (.loopVar 0))
       .and (.bitAt bW off) (binEqUnaryProg (.slice bW (.cons true off) wU) (.unaryExpr (.loopVar bIdx)))))
  let monoOk :=
    .forAllIdx .inputLen (
      .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) nU))
      (.forAllIdx .inputLen (
        .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) nU))
        (.or
          (.not (.existsIdx .inputLen (
            .and (ltLenProg (.unaryExpr (.loopVar 0)) rU)
            (.and (hasHead 3) (hasPos 2)))))
          (.forAllIdx .inputLen (
            .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) nU))
            (.or
              (.not (.bitAt L_scc (.append (.mulUnary (.unaryExpr (.loopVar 1)) nU) (.unaryExpr (.loopVar 0)))))
              (.bitAt L_scc (.append (.mulUnary (.unaryExpr (.loopVar 2)) nU) (.unaryExpr (.loopVar 0)))))))))))
  let sepOk :=
    .forAllIdx .inputLen (
      .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) nU))
      (.forAllIdx .inputLen (
        .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) nU))
        (.or (.not (ltLenProg (.unaryExpr (.loopVar 1)) (.unaryExpr (.loopVar 0))))
        (.or
          (.not (.existsIdx .inputLen (
            .and (ltLenProg (.unaryExpr (.loopVar 0)) rU)
            (.and (hasHead 3) (hasHead 2)))))
          (.existsIdx .inputLen (
            .and (ltLenProg (.unaryExpr (.loopVar 0)) nU)
            (let aBit := .bitAt L_scc (.append (.mulUnary (.unaryExpr (.loopVar 2)) nU) (.unaryExpr (.loopVar 0)))
             let bBit := .bitAt L_scc (.append (.mulUnary (.unaryExpr (.loopVar 1)) nU) (.unaryExpr (.loopVar 0)))
             .or (.and aBit (.not bBit)) (.and bBit (.not aBit))))))))))
  .and monoOk sepOk

/-- Helper characterizing slot-value membership in `toFinAtoms` from bit-level `decodeRawRules`. -/
private theorem head_or_pos_slot_iff {N W H P Q R : ℕ} {bodyW : Word} {inst : DisjProgInst}
    (hwf : inst.WellFormed) (hN : inst.numAtoms = N) (hW : inst.atomWidth = W)
    (hH : inst.headWidth = H) (hP : inst.posWidth = P) (hQ : inst.negWidth = Q)
    (hR : inst.rules.length = R) (hbodyEq : bodyW.length = R * ((H + P + Q) * (W + 1)))
    (hrulesEq : inst.rules = decodeRawRules W H P Q R bodyW)
    {ri : ℕ} (hri : ri < inst.rules.length) {zLen : ℕ} (hHle : H ≤ zLen) (hPle : P ≤ zLen)
    (a : Fin N) :
    ((∃ j < zLen, j + 1 ≤ H ∧
        bodyW.getD ((ri * (H + P + Q) + j) * (W + 1)) false = true ∧
        (List.replicate a.val true).getD
          (bitsToNat ((bodyW.drop ((ri * (H + P + Q) + j) * (W + 1) + 1)).take W)) false = false ∧
        (true :: List.replicate a.val true).getD
          (bitsToNat ((bodyW.drop ((ri * (H + P + Q) + j) * (W + 1) + 1)).take W)) false = true) ↔
      a ∈ toFinAtoms N (inst.rules[ri]'hri).head) ∧
    ((∃ j < zLen, j + 1 ≤ P ∧
        bodyW.getD ((ri * (H + P + Q) + H + j) * (W + 1)) false = true ∧
        (List.replicate a.val true).getD
          (bitsToNat ((bodyW.drop ((ri * (H + P + Q) + H + j) * (W + 1) + 1)).take W)) false = false ∧
        (true :: List.replicate a.val true).getD
          (bitsToNat ((bodyW.drop ((ri * (H + P + Q) + H + j) * (W + 1) + 1)).take W)) false = true) ↔
      a ∈ toFinAtoms N (inst.rules[ri]'hri).pos) := by
  subst hN; subst hW; subst hH; subst hP; subst hQ; subst hR
  have hslot := decodeRawRules_slot_getD inst.atomWidth inst.headWidth inst.posWidth
    inst.negWidth inst.rules.length bodyW ri hbodyEq hri
  have hrEq : (decodeRawRules inst.atomWidth inst.headWidth inst.posWidth
      inst.negWidth inst.rules.length bodyW).getD ri ⟨[], [], []⟩ = inst.rules[ri]'hri := by
    rw [← hrulesEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri, Option.getD_some]
  rw [hrEq] at hslot
  have hrWf := hwf (inst.rules[ri]'hri) (List.getElem_mem hri)
  have heqNat : ∀ v : ℕ,
      ((List.replicate a.val true).getD v false = false ∧
        (true :: List.replicate a.val true).getD v false = true) ↔ v = a.val := by
    intro v
    rw [getD_replicate_true, decide_eq_false_iff_not,
      show true :: List.replicate a.val true = List.replicate (a.val + 1) true from rfl,
      getD_replicate_true, decide_eq_true_eq]
    omega
  constructor
  · constructor
    · rintro ⟨j, _, hjH, hpres, hbe1, hbe2⟩
      have hvEq := (heqNat _).mp ⟨hbe1, hbe2⟩
      have hs := hslot.1 j (by omega); rw [hpres] at hs; simp only [↓reduceIte] at hs
      rw [hvEq] at hs
      have hjL : j < (inst.rules[ri]'hri).head.length := by have := hrWf.1; omega
      have haMem : some a.val ∈ (inst.rules[ri]'hri).head := by
        rw [← hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
        exact List.getElem_mem hjL
      exact (mem_toFinAtoms_iff _ _ a).mpr haMem
    · intro haMem
      rw [mem_toFinAtoms_iff] at haMem
      obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp haMem
      have hjH : j < inst.headWidth := by have := hrWf.1; omega
      have hs := hslot.1 j hjH
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjEq] at hs
      split_ifs at hs with hpres
      · simp only [Option.some.injEq] at hs
        have hbe := (heqNat _).mpr hs.symm
        exact ⟨j, by omega, by omega, hpres, hbe.1, hbe.2⟩
  · constructor
    · rintro ⟨j, _, hjP, hpres, hbe1, hbe2⟩
      have hvEq := (heqNat _).mp ⟨hbe1, hbe2⟩
      have hs := hslot.2.1 j (by omega); rw [hpres] at hs; simp only [↓reduceIte] at hs
      rw [hvEq] at hs
      have hjL : j < (inst.rules[ri]'hri).pos.length := by have := hrWf.2.1; omega
      have haMem : some a.val ∈ (inst.rules[ri]'hri).pos := by
        rw [← hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
        exact List.getElem_mem hjL
      exact (mem_toFinAtoms_iff _ _ a).mpr haMem
    · intro haMem
      rw [mem_toFinAtoms_iff] at haMem
      obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp haMem
      have hjP : j < inst.posWidth := by have := hrWf.2.1; omega
      have hs := hslot.2.1 j hjP
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjEq] at hs
      split_ifs at hs with hpres
      · simp only [Option.some.injEq] at hs
        have hbe := (heqNat _).mpr hs.symm
        exact ⟨j, by omega, by omega, hpres, hbe.1, hbe.2⟩

/-- Exact evaluation theorem for `hcfLevelVerifyProg`. -/
theorem evalB_hcfLevelVerifyProg (w L_scc : WordProg) (z : Word) {inst : DisjProgInst}
    (hwEnv : ∀ env : List ℕ, evalW w z env = evalW w z [])
    (hLEnv : ∀ env : List ℕ, evalW L_scc z env = evalW L_scc z [])
    (hdec : decodeDisjProg (evalW w z []) = some inst)
    (hlenLe : (evalW w z []).length ≤ z.length)
    (hpre : IsPrefixOnesMatrix inst.numAtoms (evalW L_scc z [])) :
    evalB (hcfLevelVerifyProg w L_scc) z [] = true ↔
      (∀ r ∈ inst.toDisjProg, ∀ a ∈ r.head, ∀ b ∈ r.pos,
        rowLevel inst.numAtoms (evalW L_scc z []) b ≤
          rowLevel inst.numAtoms (evalW L_scc z []) a) ∧
      (∀ r ∈ inst.toDisjProg, ∀ a ∈ r.head, ∀ b ∈ r.head, a ≠ b →
        rowLevel inst.numAtoms (evalW L_scc z []) a ≠
          rowLevel inst.numAtoms (evalW L_scc z []) b) := by
  have hwfB := decodeDisjProg_wf_and_bounds hdec
  obtain ⟨bodyW, hwForm, hbodyEq, hrulesEq, _⟩ := (decodeDisjProg_eq_some_iff _ inst).mp hdec
  set N := inst.numAtoms; set W := inst.atomWidth
  set H := inst.headWidth; set P := inst.posWidth; set Q := inst.negWidth
  set R := inst.rules.length
  set L := evalW L_scc z []
  have hNle : N ≤ z.length := Nat.le_trans hwfB.2.1 hlenLe
  have hHle : H ≤ z.length := Nat.le_trans hwfB.2.2.2.1 hlenLe
  have hPle : P ≤ z.length := Nat.le_trans hwfB.2.2.2.2.1 hlenLe
  have hRle : R ≤ z.length := Nat.le_trans hwfB.2.2.2.2.2.2 hlenLe
  simp only [hcfLevelVerifyProg, dpNUnary, dpWUnary, dpHUnary, dpPUnary, dpQUnary, dpRUnary, dpBodyW,
    dpSlotBitOffProg, ltLenProg, binEqUnaryProg, evalB, evalB_or, evalB_existsIdx, evalB_bitAt,
    evalW, evalW_cons, hwEnv, hLEnv, hwForm, fstWord_pairWord, sndWord_pairWord, PolyNatExpr.eval,
    List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.length_cons,
    List.length_replicate, List.length_append, List.length_nil, Nat.add_zero,
    List.getD_cons_zero, List.getD_cons_succ, List.any_eq_false]
  constructor
  · rintro ⟨hmonoB, hsepB⟩
    refine ⟨?_, ?_⟩
    · intro r hr a ha b hb
      unfold DisjProgInst.toDisjProg at hr
      obtain ⟨rRaw, hrRaw, rfl⟩ := List.mem_map.mp hr
      obtain ⟨ri, hri, rfl⟩ := List.mem_iff_getElem.mp hrRaw
      have hslotA := (head_or_pos_slot_iff hwfB.1 rfl rfl rfl rfl rfl rfl hbodyEq hrulesEq hri
        hHle hPle a).1.mpr ha
      have hslotB := (head_or_pos_slot_iff hwfB.1 rfl rfl rfl rfl rfl rfl hbodyEq hrulesEq hri
        hHle hPle b).2.mpr hb
      have haN : a.val < N := a.isLt; have hbN : b.val < N := b.isLt
      rcases hmonoB a.val (by omega) with hbad | h1
      · exact (hbad (by omega)).elim
      · rcases h1 b.val (by omega) with hbad | (hnoEdge | hleB)
        · exact (hbad (by omega)).elim
        · exfalso
          have hfalse := hnoEdge ri (by omega)
          obtain ⟨j1, hj1, hj1H, hp1, hb11, hb12⟩ := hslotA
          obtain ⟨j2, hj2, hj2P, hp2, hb21, hb22⟩ := hslotB
          apply hfalse
          refine ⟨by omega, ⟨j1, hj1, hj1H, hp1, hb11, hb12⟩, ⟨j2, hj2, hj2P, hp2, hb21, hb22⟩⟩
        · rw [rowLevel_le_iff hpre a b]
          intro k hk hbk
          rcases hleB k (by omega) with hbad | (hnb | hak)
          · exact (hbad (by omega)).elim
          · rw [hbk] at hnb; cases hnb
          · exact hak
    · intro r hr a ha b hb hneAB
      have hpair : ∀ x y : Fin N, x.val < y.val → x ∈ r.head → y ∈ r.head →
          rowLevel N L x ≠ rowLevel N L y := by
        intro x y hlt hx hy
        unfold DisjProgInst.toDisjProg at hr
        obtain ⟨rRaw, hrRaw, rfl⟩ := List.mem_map.mp hr
        obtain ⟨ri, hri, rfl⟩ := List.mem_iff_getElem.mp hrRaw
        have hslotX := (head_or_pos_slot_iff hwfB.1 rfl rfl rfl rfl rfl rfl hbodyEq hrulesEq hri
          hHle hPle x).1.mpr hx
        have hslotY := (head_or_pos_slot_iff hwfB.1 rfl rfl rfl rfl rfl rfl hbodyEq hrulesEq hri
          hHle hPle y).1.mpr hy
        have hxN : x.val < N := x.isLt; have hyN : y.val < N := y.isLt
        rcases hsepB x.val (by omega) with hbad | h1
        · exact (hbad (by omega)).elim
        · rcases h1 y.val (by omega) with hbad | (hnotLt | (hnoSame | hdiff))
          · exact (hbad (by omega)).elim
          · exact (hnotLt (by omega)).elim
          · exfalso
            have hfalse := hnoSame ri (by omega)
            obtain ⟨j1, hj1, hj1H, hp1, hb11, hb12⟩ := hslotX
            obtain ⟨j2, hj2, hj2H, hp2, hb21, hb22⟩ := hslotY
            apply hfalse
            refine ⟨by omega, ⟨j1, hj1, hj1H, hp1, hb11, hb12⟩, ⟨j2, hj2, hj2H, hp2, hb21, hb22⟩⟩
          · obtain ⟨k, _, hkN, hcases⟩ := hdiff
            exact (rowLevel_ne_iff hpre x y).mpr ⟨k, by omega, hcases⟩
      rcases Nat.lt_or_gt_of_ne (fun h => hneAB (Fin.ext h)) with hlt | hgt
      · exact hpair a b hlt ha hb
      · exact (hpair b a hgt hb ha).symm
  · rintro ⟨hmono, hsep⟩
    refine ⟨?_, ?_⟩
    · intro a _; by_cases ha : a < N
      · right; intro b _; by_cases hb : b < N
        · right
          by_cases hedge : ∃ (ri : ℕ) (hri : ri < R),
              (⟨a, ha⟩ : Fin N) ∈ toFinAtoms N (inst.rules[ri]'hri).head ∧
              (⟨b, hb⟩ : Fin N) ∈ toFinAtoms N (inst.rules[ri]'hri).pos
          · right
            obtain ⟨ri, hri, haH, hbP⟩ := hedge
            have hrMem : (⟨toFinAtoms N (inst.rules[ri]'hri).head,
                toFinAtoms N (inst.rules[ri]'hri).pos,
                toFinAtoms N (inst.rules[ri]'hri).neg⟩ : DisjRule (Fin N)) ∈ inst.toDisjProg :=
              List.mem_map.mpr ⟨inst.rules[ri]'hri, List.getElem_mem hri, rfl⟩
            have hle := (rowLevel_le_iff hpre ⟨a, ha⟩ ⟨b, hb⟩).mp (hmono _ hrMem _ haH _ hbP)
            intro k _; by_cases hk : k < N
            · right; by_cases hbk : L.getD (b * N + k) false = true
              · right; exact hle k hk hbk
              · left; cases h : L.getD (b * N + k) false <;> simp_all
            · left; omega
          · left; intro ri _ hriAll
            obtain ⟨hriLt, hslotA, hslotB⟩ := hriAll
            have hri : ri < R := by omega
            have haH := (head_or_pos_slot_iff hwfB.1 rfl rfl rfl rfl rfl rfl hbodyEq hrulesEq hri
              hHle hPle ⟨a, ha⟩).1.mp hslotA
            have hbP := (head_or_pos_slot_iff hwfB.1 rfl rfl rfl rfl rfl rfl hbodyEq hrulesEq hri
              hHle hPle ⟨b, hb⟩).2.mp hslotB
            exact hedge ⟨ri, hri, haH, hbP⟩
        · left; omega
      · left; omega
    · intro a _; by_cases ha : a < N
      · right; intro b _; by_cases hb : b < N
        · right; by_cases hlt : a < b
          · right
            by_cases hsame : ∃ (ri : ℕ) (hri : ri < R),
                (⟨a, ha⟩ : Fin N) ∈ toFinAtoms N (inst.rules[ri]'hri).head ∧
                (⟨b, hb⟩ : Fin N) ∈ toFinAtoms N (inst.rules[ri]'hri).head
            · right
              obtain ⟨ri, hri, haH, hbH⟩ := hsame
              have hrMem : (⟨toFinAtoms N (inst.rules[ri]'hri).head,
                  toFinAtoms N (inst.rules[ri]'hri).pos,
                  toFinAtoms N (inst.rules[ri]'hri).neg⟩ : DisjRule (Fin N)) ∈ inst.toDisjProg :=
                List.mem_map.mpr ⟨inst.rules[ri]'hri, List.getElem_mem hri, rfl⟩
              have hneFin : (⟨a, ha⟩ : Fin N) ≠ ⟨b, hb⟩ := fun h => by
                injection h with hval; omega
              obtain ⟨k, hk, hdiff⟩ := (rowLevel_ne_iff hpre ⟨a, ha⟩ ⟨b, hb⟩).mp
                (hsep _ hrMem _ haH _ hbH hneFin)
              exact ⟨k, by omega, by omega, hdiff⟩
            · left; intro ri _ hriAll
              obtain ⟨hriLt, hslotA, hslotB⟩ := hriAll
              have hri : ri < R := by omega
              have haH := (head_or_pos_slot_iff hwfB.1 rfl rfl rfl rfl rfl rfl hbodyEq hrulesEq hri
                hHle hPle ⟨a, ha⟩).1.mp hslotA
              have hbH := (head_or_pos_slot_iff hwfB.1 rfl rfl rfl rfl rfl rfl hbodyEq hrulesEq hri
                hHle hPle ⟨b, hb⟩).1.mp hslotB
              exact hsame ⟨ri, hri, haH, hbH⟩
          · left; omega
        · left; omega
      · left; omega

/-- `BoolProg` verifying shifted-program acyclic level-mapping support (`shiftProg inst.toDisjProg`)
for candidate model `M_w` and derivation level matrix `L_der`. -/
def hcfShiftedSuppProg (w M_w L_der : WordProg) : BoolProg :=
  let nU := dpNUnary w; let wU := dpWUnary w
  let hU := dpHUnary w; let pU := dpPUnary w; let qU := dpQUnary w
  let rU := dpRUnary w; let bW := dpBodyW w
  let hpU := .append hU pU
  .forAllIdx .inputLen (
    .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) nU))
    (.or (.not (.bitAt M_w (.unaryExpr (.loopVar 0))))
    (.existsIdx .inputLen (
      .and (ltLenProg (.unaryExpr (.loopVar 0)) rU)
      (let headHasA :=
         .existsIdx .inputLen (
           .and (ltLenProg (.unaryExpr (.loopVar 0)) hU)
           (let off := dpSlotBitOffProg w (.unaryExpr (.loopVar 1)) (.const []) (.unaryExpr (.loopVar 0))
            .and (.bitAt bW off) (binEqUnaryProg (.slice bW (.cons true off) wU) (.unaryExpr (.loopVar 2)))))
       let negOk :=
         .forAllIdx .inputLen (
           .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) qU))
           (let off := dpSlotBitOffProg w (.unaryExpr (.loopVar 1)) hpU (.unaryExpr (.loopVar 0))
            .or (.not (.bitAt bW off)) (.not (.bitAtBin M_w (.slice bW (.cons true off) wU)))))
       let otherHeadOk :=
         .forAllIdx .inputLen (
           .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) hU))
           (let off := dpSlotBitOffProg w (.unaryExpr (.loopVar 1)) (.const []) (.unaryExpr (.loopVar 0))
            let atomBits := .slice bW (.cons true off) wU
            .or (.not (.bitAt bW off))
            (.or (binEqUnaryProg atomBits (.unaryExpr (.loopVar 2))) (.not (.bitAtBin M_w atomBits)))))
       let posLvlOk :=
         .forAllIdx .inputLen (
           .or (.not (ltLenProg (.unaryExpr (.loopVar 0)) pU))
           (let off := dpSlotBitOffProg w (.unaryExpr (.loopVar 1)) hU (.unaryExpr (.loopVar 0))
            let atomBits := .slice bW (.cons true off) wU
            let offS := dpSlotBitOffProg w (.unaryExpr (.loopVar 2)) hU (.unaryExpr (.loopVar 1))
            .or (.not (.bitAt bW off))
            (.and (.bitAtBin M_w atomBits)
              (.existsIdx .inputLen (
                .and (ltLenProg (.unaryExpr (.loopVar 0)) nU)
                (.and (binEqUnaryProg (.slice bW (.cons true offS) wU) (.unaryExpr (.loopVar 0)))
                (.existsIdx .inputLen (
                  .and (ltLenProg (.unaryExpr (.loopVar 0)) nU)
                  (.and
                    (.bitAt L_der (.append (.mulUnary (.unaryExpr (.loopVar 4)) nU) (.unaryExpr (.loopVar 0))))
                    (.not (.bitAt L_der (.append (.mulUnary (.unaryExpr (.loopVar 1)) nU)
                      (.unaryExpr (.loopVar 0))))))))))))))
       .and (.and (.and headHasA negOk) otherHeadOk) posLvlOk)))))

/-- Exact evaluation theorem for `hcfShiftedSuppProg`: decides shifted-program derivation support
under `rowLevel inst.numAtoms (evalW L_der z [])`. -/
theorem evalB_hcfShiftedSuppProg (w M_w L_der : WordProg) (z : Word) {inst : DisjProgInst}
    (hwEnv : ∀ env : List ℕ, evalW w z env = evalW w z [])
    (hMEnv : ∀ env : List ℕ, evalW M_w z env = evalW M_w z [])
    (hLEnv : ∀ env : List ℕ, evalW L_der z env = evalW L_der z [])
    (hdec : decodeDisjProg (evalW w z []) = some inst)
    (hlenLe : (evalW w z []).length ≤ z.length)
    (hpre : IsPrefixOnesMatrix inst.numAtoms (evalW L_der z [])) :
    evalB (hcfShiftedSuppProg w M_w L_der) z [] = true ↔
      ∀ a ∈ wordToFinset inst.numAtoms (evalW M_w z []),
        ∃ nr ∈ shiftProg inst.toDisjProg, nr.head = a ∧
          (∀ c ∈ nr.neg, c ∉ wordToFinset inst.numAtoms (evalW M_w z [])) ∧
          ∀ b ∈ nr.pos, b ∈ wordToFinset inst.numAtoms (evalW M_w z []) ∧
            rowLevel inst.numAtoms (evalW L_der z []) b <
              rowLevel inst.numAtoms (evalW L_der z []) a := by
  have hwfB := decodeDisjProg_wf_and_bounds hdec
  obtain ⟨bodyW, hwForm, hbodyEq, hrulesEq, _⟩ := (decodeDisjProg_eq_some_iff _ inst).mp hdec
  set N := inst.numAtoms; set W := inst.atomWidth
  set H := inst.headWidth; set P := inst.posWidth; set Q := inst.negWidth
  set R := inst.rules.length
  set Mw := evalW M_w z []; set L := evalW L_der z []
  set M := wordToFinset N Mw
  have hNle : N ≤ z.length := Nat.le_trans hwfB.2.1 hlenLe
  have hHle : H ≤ z.length := Nat.le_trans hwfB.2.2.2.1 hlenLe
  have hPle : P ≤ z.length := Nat.le_trans hwfB.2.2.2.2.1 hlenLe
  have hQle : Q ≤ z.length := Nat.le_trans hwfB.2.2.2.2.2.1 hlenLe
  have hRle : R ≤ z.length := Nat.le_trans hwfB.2.2.2.2.2.2 hlenLe
  simp only [hcfShiftedSuppProg, dpNUnary, dpWUnary, dpHUnary, dpPUnary, dpQUnary, dpRUnary, dpBodyW,
    dpSlotBitOffProg, ltLenProg, binEqUnaryProg, evalB, evalB_or, evalB_existsIdx, evalB_bitAt,
    evalW, evalW_cons, hwEnv, hMEnv, hLEnv, hwForm, fstWord_pairWord, sndWord_pairWord,
    PolyNatExpr.eval, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    List.length_cons, List.length_replicate, List.length_append, List.length_nil, Nat.add_zero,
    List.getD_cons_zero, List.getD_cons_succ]
  constructor
  · intro hsuppB a haM
    have haN : a.val < N := a.isLt
    rcases hsuppB a.val (by omega) with hbad | (hna | hexR)
    · exact (hbad (by omega)).elim
    · rw [(mem_wordToFinset_iff N Mw a).mp haM] at hna; cases hna
    · obtain ⟨ri, _, hriLt, ⟨⟨hheadA, hnegOk⟩, hotherOk⟩, hposLvl⟩ := hexR
      have hri : ri < R := by omega
      set rRaw := inst.rules[ri]'hri
      have hslot := decodeRawRules_slot_getD W H P Q R bodyW ri hbodyEq hri
      have hrEq : (decodeRawRules W H P Q R bodyW).getD ri ⟨[], [], []⟩ = rRaw := by
        rw [← hrulesEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri, Option.getD_some]
      rw [hrEq] at hslot
      have hrWf := hwfB.1 rRaw (List.getElem_mem hri)
      have haHead : a ∈ toFinAtoms N rRaw.head := by
        obtain ⟨j, hj, hjH, hpres, hb1, hb2⟩ := hheadA
        exact (head_or_pos_slot_iff hwfB.1 rfl rfl rfl rfl rfl rfl hbodyEq hrulesEq hri
          hHle hPle a).1.mp ⟨j, hj, hjH, hpres, hb1, hb2⟩
      set rDisj : DisjRule (Fin N) :=
        ⟨toFinAtoms N rRaw.head, toFinAtoms N rRaw.pos, toFinAtoms N rRaw.neg⟩
      have hrDisjMem : rDisj ∈ inst.toDisjProg :=
        List.mem_map.mpr ⟨rRaw, List.getElem_mem hri, rfl⟩
      refine ⟨⟨a, rDisj.pos, rDisj.neg ++ rDisj.head.filter (· ≠ a)⟩,
        (mem_shiftProg_iff _ _).mpr ⟨rDisj, hrDisjMem, a, haHead, rfl⟩, rfl, ?_, ?_⟩
      · intro c hc hcM
        rcases List.mem_append.mp hc with hcN | hcH
        · rw [mem_toFinAtoms_iff] at hcN
          obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hcN
          have hjQ : j < Q := by have := hrWf.2.2.1; omega
          have hs := hslot.2.2 j hjQ
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjEq] at hs
          split_ifs at hs with hpres
          · simp only [Option.some.injEq] at hs
            rcases hnegOk j (by omega) with hbad | (hnp | hM0)
            · exact (hbad (by omega)).elim
            · rw [hpres] at hnp; cases hnp
            · have hcT := (mem_wordToFinset_iff N Mw c).mp hcM
              rw [hs] at hcT; rw [hcT] at hM0; cases hM0
        · obtain ⟨hcHead, hcNe⟩ := List.mem_filter.mp hcH
          have hcNeA : c ≠ a := of_decide_eq_true hcNe
          rw [mem_toFinAtoms_iff] at hcHead
          obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hcHead
          have hjH : j < H := by have := hrWf.1; omega
          have hs := hslot.1 j hjH
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjEq] at hs
          split_ifs at hs with hpres
          · simp only [Option.some.injEq] at hs
            rcases hotherOk j (by omega) with hbad | (hnp | (⟨hbe1, hbe2⟩ | hM0))
            · exact (hbad (by omega)).elim
            · rw [hpres] at hnp; cases hnp
            · rw [getD_replicate_true, decide_eq_false_iff_not] at hbe1
              rw [show true :: List.replicate a.val true = List.replicate (a.val + 1) true from rfl,
                getD_replicate_true, decide_eq_true_eq] at hbe2
              exact hcNeA (Fin.ext (by omega))
            · have hcT := (mem_wordToFinset_iff N Mw c).mp hcM
              rw [hs] at hcT; rw [hcT] at hM0; cases hM0
      · intro b hb
        rw [mem_toFinAtoms_iff] at hb
        obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hb
        have hjP : j < P := by have := hrWf.2.1; omega
        have hs := hslot.2.1 j hjP
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjEq] at hs
        split_ifs at hs with hpres
        · simp only [Option.some.injEq] at hs
          rcases hposLvl j (by omega) with hbad | (hnp | ⟨hMb, hexB⟩)
          · exact (hbad (by omega)).elim
          · rw [hpres] at hnp; cases hnp
          · refine ⟨(mem_wordToFinset_iff N Mw b).mpr (by rw [hs]; exact hMb), ?_⟩
            obtain ⟨bv, _, hbvLt, ⟨hbb1, hbb2⟩, k, _, hkLt, hLa, hLb⟩ := hexB
            rw [getD_replicate_true, decide_eq_false_iff_not] at hbb1
            rw [show true :: List.replicate bv true = List.replicate (bv + 1) true from rfl,
              getD_replicate_true, decide_eq_true_eq] at hbb2
            have hbvEq : b.val = bv := by omega
            rw [rowLevel_lt_iff hpre a b]
            exact ⟨k, by omega, hLa, hbvEq ▸ hLb⟩
  · intro hsupp a _; by_cases ha : a < N
    · right; by_cases haM : Mw.getD a false = true
      · right
        obtain ⟨nr, hnrMem, hheadEq, hnegOk, hposOk⟩ :=
          hsupp ⟨a, ha⟩ ((mem_wordToFinset_iff N Mw ⟨a, ha⟩).mpr haM)
        obtain ⟨rDisj, hrDisj, h, hh, rfl⟩ := (mem_shiftProg_iff _ _).mp hnrMem
        dsimp only at hheadEq; subst hheadEq
        unfold DisjProgInst.toDisjProg at hrDisj
        obtain ⟨rRaw, hrRaw, rfl⟩ := List.mem_map.mp hrDisj
        obtain ⟨ri, hri, rfl⟩ := List.mem_iff_getElem.mp hrRaw
        have hrWf := hwfB.1 (inst.rules[ri]'hri) (List.getElem_mem hri)
        have hslot := decodeRawRules_slot_getD W H P Q R bodyW ri hbodyEq hri
        have hrEq : (decodeRawRules W H P Q R bodyW).getD ri ⟨[], [], []⟩ = inst.rules[ri]'hri := by
          rw [← hrulesEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hri, Option.getD_some]
        rw [hrEq] at hslot
        have hheadA := (head_or_pos_slot_iff hwfB.1 rfl rfl rfl rfl rfl rfl hbodyEq hrulesEq hri
          hHle hPle ⟨a, ha⟩).1.mpr hh
        refine ⟨ri, by omega, by omega, ⟨⟨hheadA, ?_⟩, ?_⟩, ?_⟩
        · intro j _; by_cases hjQ : j < Q
          · right
            by_cases hpres : bodyW.getD ((ri * (H + P + Q) + (H + P) + j) * (W + 1)) false = true
            · right
              have hs := hslot.2.2 j hjQ; rw [hpres] at hs; simp only [↓reduceIte] at hs
              set v := bitsToNat ((bodyW.drop ((ri * (H + P + Q) + (H + P) + j) * (W + 1) + 1)).take W)
              have hjL : j < (inst.rules[ri]'hri).neg.length := by have := hrWf.2.2.1; omega
              have hvMem : some v ∈ (inst.rules[ri]'hri).neg := by
                rw [← hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
                exact List.getElem_mem hjL
              have hvLt : v < N := (hrWf.2.2.2 (some v) (by simp [hvMem]) v rfl).1
              have hnotM := hnegOk ⟨v, hvLt⟩
                (List.mem_append_left _ ((mem_toFinAtoms_iff N _ ⟨v, hvLt⟩).mpr hvMem))
              rw [mem_wordToFinset_iff] at hnotM
              cases h : Mw.getD v false <;> simp_all
            · left; cases h : bodyW.getD ((ri * (H + P + Q) + (H + P) + j) * (W + 1)) false <;> simp_all
          · left; omega
        · intro j _; by_cases hjH : j < H
          · right
            by_cases hpres : bodyW.getD ((ri * (H + P + Q) + j) * (W + 1)) false = true
            · right
              have hs := hslot.1 j hjH; rw [hpres] at hs; simp only [↓reduceIte] at hs
              set v := bitsToNat ((bodyW.drop ((ri * (H + P + Q) + j) * (W + 1) + 1)).take W)
              have hjL : j < (inst.rules[ri]'hri).head.length := by have := hrWf.1; omega
              have hvMem : some v ∈ (inst.rules[ri]'hri).head := by
                rw [← hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
                exact List.getElem_mem hjL
              have hvLt : v < N := (hrWf.2.2.2 (some v) (by simp [hvMem]) v rfl).1
              by_cases hva : v = a
              · left; subst hva
                exact ⟨by rw [getD_replicate_true]; simp,
                  by rw [show true :: List.replicate v true = List.replicate (v + 1) true from rfl,
                    getD_replicate_true]; simp⟩
              · right
                have hneFin : (⟨v, hvLt⟩ : Fin N) ≠ ⟨a, ha⟩ := fun h => hva (congrArg Fin.val h)
                have hflt : (⟨v, hvLt⟩ : Fin N) ∈ (toFinAtoms N (inst.rules[ri]'hri).head).filter (· ≠ ⟨a, ha⟩) :=
                  List.mem_filter.mpr ⟨(mem_toFinAtoms_iff N _ ⟨v, hvLt⟩).mpr hvMem, decide_eq_true hneFin⟩
                have hnotM := hnegOk ⟨v, hvLt⟩ (List.mem_append_right _ hflt)
                rw [mem_wordToFinset_iff] at hnotM
                cases h : Mw.getD v false <;> simp_all
            · left; cases h : bodyW.getD ((ri * (H + P + Q) + j) * (W + 1)) false <;> simp_all
          · left; omega
        · intro j _; by_cases hjP : j < P
          · right
            by_cases hpres : bodyW.getD ((ri * (H + P + Q) + H + j) * (W + 1)) false = true
            · right
              have hs := hslot.2.1 j hjP; rw [hpres] at hs; simp only [↓reduceIte] at hs
              set v := bitsToNat ((bodyW.drop ((ri * (H + P + Q) + H + j) * (W + 1) + 1)).take W)
              have hjL : j < (inst.rules[ri]'hri).pos.length := by have := hrWf.2.1; omega
              have hvMem : some v ∈ (inst.rules[ri]'hri).pos := by
                rw [← hs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL, Option.getD_some]
                exact List.getElem_mem hjL
              have hvLt : v < N := (hrWf.2.2.2 (some v) (by simp [hvMem]) v rfl).1
              obtain ⟨hbM, hblt⟩ := hposOk ⟨v, hvLt⟩ ((mem_toFinAtoms_iff N _ ⟨v, hvLt⟩).mpr hvMem)
              obtain ⟨k, hkN, hLa, hLb⟩ := (rowLevel_lt_iff hpre ⟨a, ha⟩ ⟨v, hvLt⟩).mp hblt
              refine ⟨(mem_wordToFinset_iff N Mw ⟨v, hvLt⟩).mp hbM, v, by omega, by omega,
                ⟨by rw [getD_replicate_true]; simp,
                 by rw [show true :: List.replicate v true = List.replicate (v + 1) true from rfl,
                   getD_replicate_true]; simp⟩,
                k, by omega, by omega, hLa, hLb⟩
            · left; cases h : bodyW.getD ((ri * (H + P + Q) + H + j) * (W + 1)) false <;> simp_all
          · left; omega
      · left; cases h : Mw.getD a false <;> simp_all
    · left; omega

/-- Concrete `BoolProg` verifying a candidate witness `y = pairWord M_w (pairWord L_scc L_der)`
for HCF disjunctive stable-model existence on `x = fstWord .id`. -/
def hcfStableVerifyProg : BoolProg :=
  let w := .fst .id; let y := .snd .id
  let M_w := .fst y; let Ls := .snd y
  let L_scc := .fst Ls; let L_der := .snd Ls
  let nU := dpNUnary w; let nSq := .mulUnary nU nU
  let hdrOk :=
    .and (.and (.and (validDisjProgProg w) (hasNonEmptyHeadsProg w)) (.and (.isPair y) (.isPair Ls)))
         (.and (eqLenProg M_w nU) (.and (eqLenProg L_scc nSq) (eqLenProg L_der nSq)))
  let modelOk := isPosDisjReductModelProg w M_w M_w
  let hcfOk := .and (isPrefixOnesProg nU L_scc) (hcfLevelVerifyProg w L_scc)
  let suppOk := .and (isPrefixOnesProg nU L_der) (hcfShiftedSuppProg w M_w L_der)
  .and (.and hdrOk modelOk) (.and hcfOk suppOk)

/-- **Ben-Eliyahu–Dechter (1994) `NP` Membership (`hcfStableExist_in_sigma1`):**
HCF disjunctive stable-model existence `HCFStableExistLang` belongs to `Σ₁ᴾ = NP`
(`InQuantSigma 1`). -/
theorem hcfStableExist_in_sigma1 : InQuantSigma 1 HCFStableExistLang := by
  let pBound : PolyBound := ⟨16, 2⟩
  refine ⟨pBound, (⟨hcfStableVerifyProg⟩ : PolyTimeMachine).run,
    ⟨⟨hcfStableVerifyProg⟩, fun _ => rfl⟩, fun x => ?_⟩
  rw [hcfStableExistLang_iff]
  change (∃ inst, decodeDisjProg x = some inst ∧
      HasNonEmptyHeads inst.toDisjProg ∧ IsHeadCycleFree inst.toDisjProg ∧
      ∃ M : Finset (Fin inst.numAtoms), IsDisjStableModel inst.toDisjProg M) ↔
    ∃ y : Word, y.length ≤ pBound.eval x.length ∧ evalB hcfStableVerifyProg (pairWord x y) [] = true
  have hxLe : ∀ y : Word, x.length ≤ (pairWord x y).length := fun y => by
    rw [pairWord_length]; omega
  constructor
  · rintro ⟨inst, hdec, hne, hhcf, M, hst⟩
    have hwfB := decodeDisjProg_wf_and_bounds hdec
    obtain ⟨bodyW, hxForm, _, _, _⟩ := (decodeDisjProg_eq_some_iff x inst).mp hdec
    obtain ⟨f, hfLt, hfMono, hfSep⟩ := (isHeadCycleFree_iff_levelMap inst.toDisjProg).mp hhcf
    have hstShift : IsStableModel (shiftProg inst.toDisjProg) M :=
      (bed94_hcf_shift_equiv hne hhcf M).mp hst
    obtain ⟨hclShift, lvl, hlvlLt, hsupp⟩ :=
      (isStableModel_iff_model_and_levelMap (shiftProg inst.toDisjProg) M).mp hstShift
    set M_w := finsetToWord inst.numAtoms M
    set L_scc := encodeLevelMatrix inst.numAtoms f
    set L_der := encodeLevelMatrix inst.numAtoms lvl
    set y := pairWord M_w (pairWord L_scc L_der)
    set z := pairWord x y
    have hNle : inst.numAtoms ≤ z.length := Nat.le_trans hwfB.2.1 (hxLe y)
    have hfLtN : ∀ a : Fin inst.numAtoms, f a < inst.numAtoms := fun a => by
      simpa [Fintype.card_fin] using hfLt a
    have hlvlLtN : ∀ a : Fin inst.numAtoms, lvl a < inst.numAtoms := fun a => by
      simpa [Fintype.card_fin] using hlvlLt a
    have hpreScc : IsPrefixOnesMatrix inst.numAtoms L_scc := encodeLevelMatrix_isPrefixOnes inst.numAtoms f
    have hpreDer : IsPrefixOnesMatrix inst.numAtoms L_der := encodeLevelMatrix_isPrefixOnes inst.numAtoms lvl
    have hfstZ : ∀ env : List ℕ, evalW (.fst .id) z env = x := fun _ => by simp [evalW, z]
    have hnUEnv : ∀ env : List ℕ, evalW (dpNUnary (.fst .id)) z env = List.replicate inst.numAtoms true := by
      intro env; simp [dpNUnary, evalW, z, hxForm]
    have hvalT : evalB (validDisjProgProg (.fst .id)) z [] = true := by
      rw [evalB_validDisjProgProg (.fst .id) z (fun env => by rw [hfstZ env, hfstZ []])
        (by rw [hfstZ []]; exact hxLe y), hfstZ [], hdec]; rfl
    have hneT : evalB (hasNonEmptyHeadsProg (.fst .id)) z [] = true := by
      rw [evalB_hasNonEmptyHeadsProg (.fst .id) z (fun env => by rw [hfstZ env, hfstZ []])
        (by rw [hfstZ []]; exact hdec) (by rw [hfstZ []]; exact hxLe y)]
      exact decide_eq_true hne
    have hmodT : evalB (isPosDisjReductModelProg (.fst .id) (.fst (.snd .id)) (.fst (.snd .id)))
        z [] = true := by
      rw [evalB_isPosDisjReductModelProg (.fst .id) (.fst (.snd .id)) (.fst (.snd .id)) z
        (fun env => by rw [hfstZ env, hfstZ []]) (fun _ => rfl) (fun _ => rfl)
        (by rw [hfstZ []]; exact hdec) (by rw [hfstZ []]; exact hxLe y)]
      simp only [evalW, z, y, sndWord_pairWord, fstWord_pairWord, M_w, wordToFinset_finsetToWord,
        decide_eq_true_eq]
      exact (isClassicalModel_shiftProg_iff hne M).mp hclShift
    have hpreSccT : evalB (isPrefixOnesProg (dpNUnary (.fst .id)) (.fst (.snd (.snd .id)))) z [] = true :=
      (evalB_isPrefixOnesProg _ _ z inst.numAtoms hnUEnv (fun _ => rfl) hNle).mpr
        (by simpa [evalW, z, y] using hpreScc)
    have hpreDerT : evalB (isPrefixOnesProg (dpNUnary (.fst .id)) (.snd (.snd (.snd .id)))) z [] = true :=
      (evalB_isPrefixOnesProg _ _ z inst.numAtoms hnUEnv (fun _ => rfl) hNle).mpr
        (by simpa [evalW, z, y] using hpreDer)
    have hhcfT : evalB (hcfLevelVerifyProg (.fst .id) (.fst (.snd (.snd .id)))) z [] = true := by
      rw [evalB_hcfLevelVerifyProg (.fst .id) (.fst (.snd (.snd .id))) z
        (fun env => by rw [hfstZ env, hfstZ []]) (fun _ => rfl)
        (by rw [hfstZ []]; exact hdec) (by rw [hfstZ []]; exact hxLe y)
        (by simpa [evalW, z, y] using hpreScc)]
      simp only [evalW, z, y, sndWord_pairWord, fstWord_pairWord]
      refine ⟨fun r hr a ha b hb => ?_, fun r hr a ha b hb hneAB => ?_⟩
      · rw [rowLevel_encodeLevelMatrix hfLtN b, rowLevel_encodeLevelMatrix hfLtN a]
        exact hfMono r hr a ha b hb
      · rw [rowLevel_encodeLevelMatrix hfLtN a, rowLevel_encodeLevelMatrix hfLtN b]
        exact hfSep r hr a ha b hb hneAB
    have hsuppT : evalB (hcfShiftedSuppProg (.fst .id) (.fst (.snd .id))
        (.snd (.snd (.snd .id)))) z [] = true := by
      rw [evalB_hcfShiftedSuppProg (.fst .id) (.fst (.snd .id)) (.snd (.snd (.snd .id))) z
        (fun env => by rw [hfstZ env, hfstZ []]) (fun _ => rfl) (fun _ => rfl)
        (by rw [hfstZ []]; exact hdec) (by rw [hfstZ []]; exact hxLe y)
        (by simpa [evalW, z, y] using hpreDer)]
      simp only [evalW, z, y, sndWord_pairWord, fstWord_pairWord, M_w, wordToFinset_finsetToWord]
      intro a ha
      obtain ⟨nr, hnr, hhead, hneg, hpos⟩ := hsupp a ha
      exact ⟨nr, hnr, hhead, hneg, fun b hb => ⟨(hpos b hb).1, by
        rw [rowLevel_encodeLevelMatrix hlvlLtN b, rowLevel_encodeLevelMatrix hlvlLtN a]
        exact (hpos b hb).2⟩⟩
    refine ⟨y, ?_, ?_⟩
    · simp only [y, pairWord_length, M_w, L_scc, L_der, finsetToWord_length,
        encodeLevelMatrix_length, pBound, PolyBound.eval]
      have hNx : inst.numAtoms ≤ x.length := hwfB.2.1
      nlinarith
    · unfold hcfStableVerifyProg
      simp only [evalB, Bool.and_eq_true]
      refine ⟨⟨⟨⟨⟨hvalT, hneT⟩, by simp [evalW, y]⟩,
        by simp [eqLenProg, dpNUnary, evalB, evalW, y, hxForm, M_w, L_scc, L_der,
          finsetToWord_length, encodeLevelMatrix_length]⟩, hmodT⟩, ⟨hpreSccT, hhcfT⟩, ⟨hpreDerT, hsuppT⟩⟩
  · rintro ⟨y, _, htrue⟩
    set z := pairWord x y
    have hfstZ : ∀ env : List ℕ, evalW (.fst .id) z env = x := fun _ => by simp [evalW, z]
    unfold hcfStableVerifyProg at htrue
    simp only [evalB, Bool.and_eq_true] at htrue
    obtain ⟨⟨⟨⟨⟨hvB, hneB⟩, hyP, hLsP⟩, _⟩, hmodB⟩, ⟨hpreSccB, hhcfB⟩, ⟨hpreDerB, hsuppB⟩⟩ := htrue
    rw [evalB_validDisjProgProg (.fst .id) z (fun env => by rw [hfstZ env, hfstZ []])
      (by rw [hfstZ []]; exact hxLe y), hfstZ []] at hvB
    obtain ⟨inst, hdec⟩ := Option.isSome_iff_exists.mp hvB
    have hwfB := decodeDisjProg_wf_and_bounds hdec
    obtain ⟨bodyW, hxForm, _, _, _⟩ := (decodeDisjProg_eq_some_iff x inst).mp hdec
    set N := inst.numAtoms
    have hNle : N ≤ z.length := Nat.le_trans hwfB.2.1 (hxLe y)
    have hnUEnv : ∀ env : List ℕ, evalW (dpNUnary (.fst .id)) z env = List.replicate N true := by
      intro env; simp [dpNUnary, evalW, z, hxForm]
    have hne : HasNonEmptyHeads inst.toDisjProg := by
      rw [evalB_hasNonEmptyHeadsProg (.fst .id) z (fun env => by rw [hfstZ env, hfstZ []])
        (by rw [hfstZ []]; exact hdec) (by rw [hfstZ []]; exact hxLe y)] at hneB
      exact of_decide_eq_true hneB
    have hpreScc : IsPrefixOnesMatrix N (evalW (.fst (.snd (.snd .id))) z []) :=
      (evalB_isPrefixOnesProg _ _ z N hnUEnv (fun _ => rfl) hNle).mp hpreSccB
    have hpreDer : IsPrefixOnesMatrix N (evalW (.snd (.snd (.snd .id))) z []) :=
      (evalB_isPrefixOnesProg _ _ z N hnUEnv (fun _ => rfl) hNle).mp hpreDerB
    obtain ⟨hfMono, hfSep⟩ :=
      (evalB_hcfLevelVerifyProg (.fst .id) (.fst (.snd (.snd .id))) z
        (fun env => by rw [hfstZ env, hfstZ []]) (fun _ => rfl)
        (by rw [hfstZ []]; exact hdec) (by rw [hfstZ []]; exact hxLe y) hpreScc).mp hhcfB
    have hhcf : IsHeadCycleFree inst.toDisjProg := by
      intro r hr a ha b hb hneAB hscc
      have h1 := levelMap_le_of_posReach hfMono hscc.1
      have h2 := levelMap_le_of_posReach hfMono hscc.2
      exact hfSep r hr a ha b hb hneAB (Nat.le_antisymm h2 h1)
    have hposMod : IsPosDisjModel (disjReduct inst.toDisjProg
        (wordToFinset N (evalW (.fst (.snd .id)) z [])))
        (wordToFinset N (evalW (.fst (.snd .id)) z [])) := by
      rw [evalB_isPosDisjReductModelProg (.fst .id) (.fst (.snd .id)) (.fst (.snd .id)) z
        (fun env => by rw [hfstZ env, hfstZ []]) (fun _ => rfl) (fun _ => rfl)
        (by rw [hfstZ []]; exact hdec) (by rw [hfstZ []]; exact hxLe y)] at hmodB
      exact of_decide_eq_true hmodB
    have hclShift : IsClassicalModel (shiftProg inst.toDisjProg)
        (wordToFinset N (evalW (.fst (.snd .id)) z [])) :=
      (isClassicalModel_shiftProg_iff hne _).mpr hposMod
    have hsupp := (evalB_hcfShiftedSuppProg (.fst .id) (.fst (.snd .id))
      (.snd (.snd (.snd .id))) z (fun env => by rw [hfstZ env, hfstZ []]) (fun _ => rfl)
      (fun _ => rfl) (by rw [hfstZ []]; exact hdec) (by rw [hfstZ []]; exact hxLe y) hpreDer).mp hsuppB
    have hstShift : IsStableModel (shiftProg inst.toDisjProg)
        (wordToFinset N (evalW (.fst (.snd .id)) z [])) :=
      isStableModel_of_model_and_levelMap hclShift
        (fun a => rowLevel N (evalW (.snd (.snd (.snd .id))) z []) a) hsupp
    exact ⟨inst, hdec, hne, hhcf, wordToFinset N (evalW (.fst (.snd .id)) z []),
      isDisjStableModel_of_shiftProg_isStableModel hne hstShift⟩

/-- Every well-formed normal `DisjProgInst` has non-empty heads, is head-cycle-free, and its
disjunctive stable models coincide with its normal stable models. -/
theorem DisjProgInst.normal_to_hcf_stable {inst : DisjProgInst}
    (hwf : inst.WellFormed) (hnorm : inst.IsNormal) :
    HasNonEmptyHeads inst.toDisjProg ∧
    IsHeadCycleFree inst.toDisjProg ∧
    (∀ M : Finset (Fin inst.numAtoms),
      IsDisjStableModel inst.toDisjProg M ↔ IsStableModel inst.toNormalProg M) := by
  have heq := DisjProgInst.ofNormal_toNormalProg hwf hnorm
  rw [← heq]
  exact ⟨(ofNormal_nonEmpty_and_hcf inst.toNormalProg).1,
    (ofNormal_nonEmpty_and_hcf inst.toNormalProg).2,
    fun M => isDisjStableModel_ofNormal_iff inst.toNormalProg M⟩

/-- Direct polynomial-time many-one reduction `NormalStableExistLang ≤_m^p HCFStableExistLang`:
filters to well-formed normal program encodings and maps malformed or non-normal inputs to
`unsatNormInst`. -/
theorem normalStableExist_reduces_to_hcfStableExist :
    PolyTimeReducible NormalStableExistLang HCFStableExistLang := by
  let prog : WordProg :=
    .ite (.and (validDisjProgProg .id) (isNormalProgHeader .id))
      .id (.const (encodeDisjProg unsatNormInst))
  refine ⟨⟨prog⟩, fun x => ?_⟩
  simp only [PolyTimeTransducer.run, prog, evalW, evalB]
  have hval := evalB_validDisjProgProg .id x (fun _ => rfl) le_rfl
  simp only [evalW] at hval
  have hunsatHcf : HCFStableExistLang (encodeDisjProg unsatNormInst) = false := by
    rw [Bool.eq_false_iff]; intro htr
    rw [hcfStableExistLang_iff] at htr
    rcases htr with ⟨inst, hdec, _, _, M, hst⟩
    rw [decodeDisjProg_encodeDisjProg unsatNormInst_spec.1, Option.some.injEq] at hdec
    subst hdec
    have hnormSt := (DisjProgInst.normal_to_hcf_stable unsatNormInst_spec.1
      unsatNormInst_spec.2.1).2.2 M |>.mp hst
    have htrue : NormalStableExistLang (encodeDisjProg unsatNormInst) = true :=
      (normalStableExistLang_iff _).mpr
        ⟨unsatNormInst, decodeDisjProg_encodeDisjProg unsatNormInst_spec.1,
          unsatNormInst_spec.2.1, M, hnormSt⟩
    rw [unsatNormInst_spec.2.2] at htrue; cases htrue
  cases hdec : decodeDisjProg x with
  | none =>
    simp only [hval, hdec, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hunsatHcf]
    simp [NormalStableExistLang, hdec]
  | some inst =>
    have hwfB := decodeDisjProg_wf_and_bounds hdec
    have hnormEval := evalB_isNormalProgHeader .id x (fun _ => rfl) hdec le_rfl
    simp only [hval, hdec, hnormEval]
    by_cases hn : inst.IsNormal
    · simp only [Option.isSome_some, decide_eq_true hn, Bool.and_self, ↓reduceIte]
      rw [Bool.eq_iff_iff, normalStableExistLang_iff, hcfStableExistLang_iff]
      have hconv := DisjProgInst.normal_to_hcf_stable hwfB.1 hn
      constructor
      · rintro ⟨inst', hdec', _, M, hst⟩
        rw [hdec, Option.some.injEq] at hdec'; subst hdec'
        exact ⟨inst, hdec, hconv.1, hconv.2.1, M, (hconv.2.2 M).mpr hst⟩
      · rintro ⟨inst', hdec', _, _, M, hst⟩
        rw [hdec, Option.some.injEq] at hdec'; subst hdec'
        exact ⟨inst, hdec, hn, M, (hconv.2.2 M).mp hst⟩
    · simp only [Option.isSome_some, decide_eq_false hn, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, hunsatHcf]
      simp [NormalStableExistLang, hdec, hn]

/-- Direct polynomial-time many-one reduction `QBF_1 (3-SAT) ≤_m^p HCFStableExistLang`. -/
theorem qbf1_reduces_to_hcfStableExist :
    PolyTimeReducible (QBFkLang 1) HCFStableExistLang :=
  polyTimeReducible_trans qbf1_reduces_to_normalStableExist normalStableExist_reduces_to_hcfStableExist

/-- **Flagship Theorem 2 (Ben-Eliyahu–Dechter 1994, *Ann. Math. Artif. Intell.* **12**(1–2):53–87):**
Head-cycle-free disjunctive stable-model existence `HCFStableExistLang` is `≤_m^p`-complete for
`NP = Σ₁ᴾ` (`InQuantSigma 1`), matching normal-program complexity while admitting strictly richer
head-disjunctive syntax. -/
theorem bed94_hcf_stable_exist_np_complete :
    InQuantSigma 1 HCFStableExistLang ∧
    ∀ L : Lang, InQuantSigma 1 L → PolyTimeReducible L HCFStableExistLang :=
  ⟨hcfStableExist_in_sigma1, fun _ hL =>
    polyTimeReducible_trans (mt91_normal_stable_exist_np_complete.2 _ hL)
      normalStableExist_reduces_to_hcfStableExist⟩

end PNP.BED94HeadCycleFreeShiftCore
