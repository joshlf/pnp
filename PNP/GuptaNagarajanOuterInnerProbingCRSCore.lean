/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ContentionResolutionSubmodularCore

/-!
# Gupta–Nagarajan '13 Outer/Inner Stochastic Probing & `O(k_out + k_in)` Adaptivity Gap via CRS

This module formalizes the outer/inner stochastic probing model, linear programming relaxation,
ordered contention resolution scheme (CRS) construction, and adaptivity-gap bounds of
**Anupam Gupta and Viswanath Nagarajan** (2013), *"A Stochastic Probing Problem with
Applications"*, *IPCO 2013*, LNCS, pp. 205–216, `doi:10.1007/978-3-642-36694-9_18`,
bridging directly to the matroid and Contention Resolution Scheme foundations in
`PNP.ContentionResolutionSubmodularCore`.

## Main Components

1. **Outer/Inner Stochastic Probing Model & LP Relaxation (`Section 1`):**
   - Defines `OuterInnerProbingInst n kOut kIn` with weights `w_e ≥ 0`, independent active
     probabilities `p_e ∈ [0, 1]`, `kOut` outer matroids `Mout` constraining the set of probed
     elements `Q`, and `kIn` inner matroids `Min` constraining the accepted active set `Q ∩ A`.
   - Defines adaptive probing decision trees `ProbingTree n`, validity `ProbingTree.Valid`
     (commitment model: probing `e` requires `Q ∪ {e} ∈ ℐ_out` and `S ∪ {e} ∈ ℐ_in`), and
     deterministic non-adaptive ordered policies `nonAdapOrderTree inst P order` (which collect
     exactly `kMatroidGreedy inst.Min order (P ∩ A)` on every active realization `A`).
   - Proves LP validity (`valid_probingTree_lp_feasible`): every valid adaptive tree `T`
     induces probe marginals `y_e = Pr[e ∈ Q]` in `⋂_m P(Mout m)` with `p ⊙ y ∈ ⋂_r P(Min r)`
     and `expectReward T = ∑ w_e p_e y_e = lpObj inst y`.

2. **Monotone Ordered `(b, 1 - k b / 2)`-CRS & Dominance Lemma (`Section 2`):**
   - Defines `kMatroidGreedy M order R` (standard sequential online `k`-matroid intersection
     greedy) and its monotone proxy `interGreedy M order R := ⋂_r matroidGreedy (M r) order R`.
   - Proves the **Dominance Lemma** (`interGreedy_subset_kMatroidGreedy`): for `R₁ ⊆ R₂` and
     `i ∈ R₁`, `i ∈ interGreedy M order R₂ → i ∈ kMatroidGreedy M order R₁`, cleanly
     circumventing the failure of plain monotonicity for `kMatroidGreedy` when `k ≥ 2`.
   - Combines `matroid_expected_rank_ge_one_sub_exp` from `PNP.ContentionResolutionSubmodularCore`,
     discrete Abel summation over weight-sorted prefixes, and Hahn–Banach separation
     (`geometric_hahn_banach_compact_closed`) to construct a finite convex mixture of
     permutations yielding a monotone ordered `(b, 1 - k b / 2)`-CRS (hence `(b, 1 - k b)`-CRS)
     for `k`-matroid intersection (`gn13_ordered_k_matroid_crs_exists`).

3. **Outer/Inner CRS Composition & Exact `O(k_out + k_in)` Adaptivity Gaps (`Section 3`):**
   - Proves the independent product-intersection identity (`expectProdOn_inter`) and composes
     an outer `(b, c_out)`-CRS with an inner ordered `(b, c_in)`-CRS to establish GN '13
     Lemma 3.5 / Theorem 3.4 (`gn13_outer_inner_crs_composition`): Algorithm 3.1 achieves
     expected reward `≥ b * (c_out + c_in - 1) * lpObj inst y`, and by averaging there exists
     a single deterministic valid non-adaptive tree `(P*, σ*)` achieving at least this reward.
   - Specializes to `kOut` outer matroids (via `cvz14_matroid_monotone_crs_exists` and
     `composeCRS_acceptCond` + `harris_fkg_antitone_prod`) and `kIn` inner matroids to prove:
     - exact `1`-ratio when `kOut = 0` and `kIn = 0` (`gn13_probing_unconstrained_gap_one`),
     - sharp `2 * (kOut + kIn)` adaptivity gap (`gn13_probing_adaptivity_gap_two_k`), and
     - GN '13 Theorem 1.2 headline `4 * (kOut + kIn)` adaptivity gap
       (`gn13_probing_adaptivity_gap_four_k`).

4. **Strict Outer/Inner Probing Adaptivity-Gap Witness (`Section 4`):**
   - Exhibits a concrete `n = 3, kOut = 1, kIn = 1` instance (`U_{2, 3}` outer matroid,
     rank-2 partition inner matroid `{{0, 1} ≤ 1, {2} ≤ 1}`, `w = (8, 8, 2)`, `p = (1/2, 1/2, 1)`)
     proving an explicit valid adaptive tree achieves `7` (matching the LP value), every
     non-adaptive `(P, order)` policy achieves `≤ 6` (attained by `P = {0, 2}`), and the exact
     adaptivity ratio is `7 / 6 > 1` (`gn13_7_6_outer_inner_witness`).

## References

- Anupam Gupta and Viswanath Nagarajan (2013), *"A Stochastic Probing Problem with
  Applications"*, *IPCO 2013*, LNCS, pp. 205–216, `doi:10.1007/978-3-642-36694-9_18`.
-/

set_option autoImplicit false

namespace PNP.GuptaNagarajanOuterInnerProbingCRSCore

open scoped BigOperators Classical
open Finset
open PNP.BrandenHuhLorentzianCore
open PNP.ContentionResolutionSubmodularCore
open PNP.DressWenzel92ValuatedMatroidCore (finMatroid_indep_augment)

noncomputable section

/-! ## Section 1: Outer/Inner Stochastic Probing Model & LP Relaxation -/

section OuterInnerModel

/-- An outer/inner stochastic probing instance on `n` elements with `kOut` outer matroid
constraints on probed elements and `kIn` inner matroid constraints on accepted active elements. -/
structure OuterInnerProbingInst (n kOut kIn : ℕ) where
  w : Fin n → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  p : Fin n → ℝ
  p_bounds : ∀ i, 0 ≤ p i ∧ p i ≤ 1
  Mout : Fin kOut → FinMatroid n
  Min : Fin kIn → FinMatroid n

/-- Outer feasibility predicate `ℐ_out`: independent in every outer matroid `Mout m`. -/
def OuterInnerProbingInst.OuterIndep {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) (Q : Finset (Fin n)) : Prop :=
  ∀ m : Fin kOut, (inst.Mout m).IsIndep Q

/-- Inner feasibility predicate `ℐ_in`: independent in every inner matroid `Min r`. -/
def OuterInnerProbingInst.InnerIndep {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) (S : Finset (Fin n)) : Prop :=
  ∀ r : Fin kIn, (inst.Min r).IsIndep S

/-- The empty set is outer-feasible. -/
lemma OuterInnerProbingInst.outerIndep_empty {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) : inst.OuterIndep ∅ :=
  fun m => matroidIndepEmpty (inst.Mout m)

/-- The empty set is inner-feasible. -/
lemma OuterInnerProbingInst.innerIndep_empty {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) : inst.InnerIndep ∅ :=
  fun r => matroidIndepEmpty (inst.Min r)

/-- `OuterIndep` is downward closed. -/
lemma OuterInnerProbingInst.outerIndep_subset {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) {Q₁ Q₂ : Finset (Fin n)}
    (hsub : Q₁ ⊆ Q₂) (h : inst.OuterIndep Q₂) : inst.OuterIndep Q₁ :=
  fun m => matroidIndepSubset (inst.Mout m) hsub (h m)

/-- `InnerIndep` is downward closed. -/
lemma OuterInnerProbingInst.innerIndep_subset {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) {S₁ S₂ : Finset (Fin n)}
    (hsub : S₁ ⊆ S₂) (h : inst.InnerIndep S₂) : inst.InnerIndep S₁ :=
  fun r => matroidIndepSubset (inst.Min r) hsub (h r)

/-- Adaptive binary decision tree for stochastic probing over `Fin n`. -/
inductive ProbingTree (n : ℕ) where
  | stop : ProbingTree n
  | probe (e : Fin n) (onActive onInactive : ProbingTree n) : ProbingTree n

/-- Validity of an adaptive probing tree in the commitment model: starting from already-probed
set `probed` and accepted active set `active`, every probed element `e` is fresh (`e ∉ probed`),
keeps `insert e probed` outer-feasible, and keeps `insert e active` inner-feasible. -/
def ProbingTree.Valid {n kOut kIn : ℕ} (inst : OuterInnerProbingInst n kOut kIn) :
    Finset (Fin n) → Finset (Fin n) → ProbingTree n → Prop
  | _, _, .stop => True
  | probed, active, .probe e onAct onInact =>
      e ∉ probed ∧
      inst.OuterIndep (insert e probed) ∧
      inst.InnerIndep (insert e active) ∧
      onAct.Valid inst (insert e probed) (insert e active) ∧
      onInact.Valid inst (insert e probed) active

/-- Set of elements probed by tree `T` on active realization `A : Finset (Fin n)`. -/
def ProbingTree.probedSet {n : ℕ} : ProbingTree n → Finset (Fin n) → Finset (Fin n)
  | .stop, _ => ∅
  | .probe e onAct onInact, A =>
      insert e (if e ∈ A then onAct.probedSet A else onInact.probedSet A)

/-- Set of active elements collected (committed) by tree `T` on realization `A`. -/
def ProbingTree.selectedSet {n : ℕ} (T : ProbingTree n) (A : Finset (Fin n)) : Finset (Fin n) :=
  T.probedSet A ∩ A

/-- Every element probed by `T` is disjoint from the already-probed prefix `probed`. -/
lemma ProbingTree.probedSet_disjoint {n kOut kIn : ℕ} {inst : OuterInnerProbingInst n kOut kIn} :
    ∀ {T : ProbingTree n} {probed active : Finset (Fin n)},
      T.Valid inst probed active → ∀ A : Finset (Fin n), Disjoint (T.probedSet A) probed
  | .stop, _, _, _, _ => Finset.disjoint_empty_left _
  | .probe e onAct onInact, probed, active, hv, A => by
      rcases hv with ⟨he, _, _, hAct, hInact⟩
      simp only [ProbingTree.probedSet, Finset.disjoint_insert_left]
      refine ⟨he, ?_⟩
      split_ifs
      · exact (ProbingTree.probedSet_disjoint hAct A).mono_right (Finset.subset_insert e probed)
      · exact (ProbingTree.probedSet_disjoint hInact A).mono_right (Finset.subset_insert e probed)

/-- Pathwise feasibility of a valid probing tree: `probed ∪ probedSet T A` is outer-feasible
and `active ∪ selectedSet T A` is inner-feasible on every realization `A`. -/
lemma ProbingTree.valid_pathwise_feasible {n kOut kIn : ℕ}
    {inst : OuterInnerProbingInst n kOut kIn} :
    ∀ {T : ProbingTree n} {probed active : Finset (Fin n)},
      T.Valid inst probed active →
      inst.OuterIndep probed →
      inst.InnerIndep active →
      ∀ A : Finset (Fin n),
        inst.OuterIndep (probed ∪ T.probedSet A) ∧
        inst.InnerIndep (active ∪ T.selectedSet A)
  | .stop, probed, active, _, ho, hi, _ => by
      simpa [ProbingTree.probedSet, ProbingTree.selectedSet] using ⟨ho, hi⟩
  | .probe e onAct onInact, probed, active, hv, _, hi, A => by
      rcases hv with ⟨_, hoE, hiE, hAct, hInact⟩
      by_cases heA : e ∈ A
      · have ih := ProbingTree.valid_pathwise_feasible hAct hoE hiE A
        have h1 : probed ∪ (ProbingTree.probe e onAct onInact).probedSet A =
            insert e probed ∪ onAct.probedSet A := by
          ext x; simp [ProbingTree.probedSet, heA]
        have h2 : active ∪ (ProbingTree.probe e onAct onInact).selectedSet A =
            insert e active ∪ onAct.selectedSet A := by
          ext x
          simp only [ProbingTree.selectedSet, ProbingTree.probedSet, heA, ↓reduceIte,
            Finset.mem_union, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro (h | ⟨rfl | hp, hA⟩)
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hp, hA⟩
          · rintro ((rfl | h) | ⟨hp, hA⟩)
            · exact Or.inr ⟨Or.inl rfl, heA⟩
            · exact Or.inl h
            · exact Or.inr ⟨Or.inr hp, hA⟩
        rw [h1, h2]
        exact ih
      · have ih := ProbingTree.valid_pathwise_feasible hInact hoE hi A
        have h1 : probed ∪ (ProbingTree.probe e onAct onInact).probedSet A =
            insert e probed ∪ onInact.probedSet A := by
          ext x; simp [ProbingTree.probedSet, heA]
        have h2 : active ∪ (ProbingTree.probe e onAct onInact).selectedSet A =
            active ∪ onInact.selectedSet A := by
          ext x
          simp only [ProbingTree.selectedSet, ProbingTree.probedSet, heA, ↓reduceIte,
            Finset.mem_union, Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro (h | ⟨rfl | hp, hA⟩)
            · exact Or.inl h
            · exact absurd hA heA
            · exact Or.inr ⟨hp, hA⟩
          · rintro (h | ⟨hp, hA⟩)
            · exact Or.inl h
            · exact Or.inr ⟨Or.inr hp, hA⟩
        rw [h1, h2]
        exact ih

/-- Non-anticipation of probing: for a valid tree `T`, whether `i` is probed does not depend
on whether `i ∈ A`. -/
lemma ProbingTree.mem_probedSet_indep {n kOut kIn : ℕ} {inst : OuterInnerProbingInst n kOut kIn} :
    ∀ {T : ProbingTree n} {probed active : Finset (Fin n)},
      T.Valid inst probed active →
      ∀ (i : Fin n) (A : Finset (Fin n)), i ∉ probed →
        (i ∈ T.probedSet (insert i A) ↔ i ∈ T.probedSet (A.erase i))
  | .stop, _, _, _, _, _, _ => by simp [ProbingTree.probedSet]
  | .probe e onAct onInact, probed, active, hv, i, A, hi => by
      rcases hv with ⟨he, _, _, hAct, hInact⟩
      by_cases hei : e = i
      · subst hei; simp [ProbingTree.probedSet]
      · have hi' : i ∉ insert e probed := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨Ne.symm hei, hi⟩
        have hmem1 : e ∈ insert i A ↔ e ∈ A := by
          simp [Finset.mem_insert, hei]
        have hmem2 : e ∈ A.erase i ↔ e ∈ A := by
          simp [Finset.mem_erase, hei]
        simp only [ProbingTree.probedSet, Finset.mem_insert, hmem1, hmem2]
        by_cases heA : e ∈ A
        · simp only [heA, ↓reduceIte]
          have ih := ProbingTree.mem_probedSet_indep hAct i A hi'
          tauto
        · simp only [heA, ↓reduceIte]
          have ih := ProbingTree.mem_probedSet_indep hInact i A hi'
          tauto

/-- Expected reward of a probing tree `T` under the independent product distribution `inst.p`. -/
def OuterInnerProbingInst.expectReward {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) (T : ProbingTree n) : ℝ :=
  expectProd inst.p fun A => ∑ e ∈ T.selectedSet A, inst.w e

/-- Probe marginal `y_e = Pr[e ∈ probedSet T A]` of tree `T`. -/
def OuterInnerProbingInst.probeProb {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) (T : ProbingTree n) (e : Fin n) : ℝ :=
  expectProd inst.p fun A => if e ∈ T.probedSet A then 1 else 0

/-- Active selection marginal `Pr[e ∈ selectedSet T A]` of tree `T`. -/
def OuterInnerProbingInst.selectProb {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) (T : ProbingTree n) (e : Fin n) : ℝ :=
  expectProd inst.p fun A => if e ∈ T.selectedSet A then 1 else 0

/-- Expectation splitting on a single coordinate `e`: for any event `P : Finset (Fin n) → Prop`
whose truth value is invariant to toggling `e`, `Pr[P(A) ∧ e ∈ A] = x_e * Pr[P(A)]`. -/
lemma expectProd_ind_and_mem {n : ℕ} (x : Fin n → ℝ) (e : Fin n)
    (P : Finset (Fin n) → Prop) [DecidablePred P]
    (hind : ∀ A : Finset (Fin n), P (insert e A) ↔ P (A.erase e)) :
    expectProd x (fun A => if P A ∧ e ∈ A then (1 : ℝ) else 0) =
      x e * expectProd x (fun A => if P A then (1 : ℝ) else 0) := by
  rw [← expectProdOn_univ, ← expectProdOn_univ]
  have hins : insert e (Finset.univ.erase e) = Finset.univ := Finset.insert_erase (Finset.mem_univ e)
  have hnot : e ∉ Finset.univ.erase e := Finset.notMem_erase e Finset.univ
  rw [← hins, expectProdOn_insert hnot, expectProdOn_insert hnot]
  have hzero : expectProdOn (Finset.univ.erase e) x
      (fun S => if P S ∧ e ∈ S then (1 : ℝ) else 0) = 0 := by
    unfold expectProdOn
    refine Finset.sum_eq_zero fun S hS => ?_
    have heS : e ∉ S := fun h => hnot (Finset.mem_powerset.mp hS h)
    simp [heS]
  have hinv : expectProdOn (Finset.univ.erase e) x (fun S => if P (insert e S) then (1 : ℝ) else 0) =
      expectProdOn (Finset.univ.erase e) x (fun S => if P S then (1 : ℝ) else 0) := by
    unfold expectProdOn
    refine Finset.sum_congr rfl fun S hS => ?_
    have heS : e ∉ S := fun h => hnot (Finset.mem_powerset.mp hS h)
    have hiff : P (insert e S) ↔ P S := by
      simpa [Finset.erase_eq_of_notMem heS] using hind S
    by_cases hPS : P S
    · simp [hPS, hiff.mpr hPS]
    · simp [hPS, show ¬ P (insert e S) from fun h => hPS (hiff.mp h)]
  have hsimp : expectProdOn (Finset.univ.erase e) x
      (fun S => if P (insert e S) ∧ e ∈ insert e S then (1 : ℝ) else 0) =
      expectProdOn (Finset.univ.erase e) x (fun S => if P S then (1 : ℝ) else 0) := by
    calc expectProdOn (Finset.univ.erase e) x
          (fun S => if P (insert e S) ∧ e ∈ insert e S then (1 : ℝ) else 0)
        = expectProdOn (Finset.univ.erase e) x
            (fun S => if P (insert e S) then (1 : ℝ) else 0) := by
          unfold expectProdOn
          refine Finset.sum_congr rfl fun S _ => by simp
      _ = expectProdOn (Finset.univ.erase e) x (fun S => if P S then (1 : ℝ) else 0) := hinv
  rw [hzero, mul_zero, add_zero, hsimp, hinv]
  ring

/-- For any valid probing tree `T`, `selectProb T e = p_e * probeProb T e`. -/
lemma OuterInnerProbingInst.selectProb_eq {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) {T : ProbingTree n}
    (hv : T.Valid inst ∅ ∅) (e : Fin n) :
    inst.selectProb T e = inst.p e * inst.probeProb T e := by
  unfold OuterInnerProbingInst.selectProb OuterInnerProbingInst.probeProb ProbingTree.selectedSet
  have hrew : (fun A => if e ∈ T.probedSet A ∩ A then (1 : ℝ) else 0) =
      (fun A => if e ∈ T.probedSet A ∧ e ∈ A then (1 : ℝ) else 0) := by
    funext A; simp [Finset.mem_inter]
  rw [hrew]
  exact expectProd_ind_and_mem inst.p e (fun A => e ∈ T.probedSet A)
    (fun A => ProbingTree.mem_probedSet_indep hv e A (Finset.notMem_empty e))

/-- Linear objective `∑ e, w_e * (p_e * y_e)` of the GN '13 stochastic probing LP. -/
def OuterInnerProbingInst.lpObj {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) (y : Fin n → ℝ) : ℝ :=
  ∑ e : Fin n, inst.w e * (inst.p e * y e)

/-- Exact reward identity for any valid probing tree `T`: `expectReward T = lpObj inst (probeProb T)`. -/
theorem OuterInnerProbingInst.expectReward_eq_lpObj {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) {T : ProbingTree n} (hv : T.Valid inst ∅ ∅) :
    inst.expectReward T = inst.lpObj (inst.probeProb T) := by
  unfold OuterInnerProbingInst.expectReward OuterInnerProbingInst.lpObj expectProd
  have hcomm :
      ∑ A : Finset (Fin n), (∑ e ∈ T.selectedSet A, inst.w e) * prodWeight inst.p A =
      ∑ e : Fin n, inst.w e * inst.selectProb T e := by
    calc ∑ A : Finset (Fin n), (∑ e ∈ T.selectedSet A, inst.w e) * prodWeight inst.p A
        = ∑ A : Finset (Fin n), ∑ e : Fin n,
            (inst.w e * (if e ∈ T.selectedSet A then (1 : ℝ) else 0)) * prodWeight inst.p A := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          rw [show (∑ e : Fin n, inst.w e * (if e ∈ T.selectedSet A then (1 : ℝ) else 0)) =
              ∑ e : Fin n, if e ∈ T.selectedSet A then inst.w e else 0 by
            refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring]
          rw [Finset.sum_ite_mem Finset.univ (T.selectedSet A), Finset.univ_inter]
      _ = ∑ e : Fin n, ∑ A : Finset (Fin n),
            (inst.w e * (if e ∈ T.selectedSet A then (1 : ℝ) else 0)) * prodWeight inst.p A :=
          Finset.sum_comm
      _ = ∑ e : Fin n, inst.w e * inst.selectProb T e := by
          refine Finset.sum_congr rfl fun e _ => ?_
          unfold OuterInnerProbingInst.selectProb expectProd
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => by ring
  rw [hcomm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [inst.selectProb_eq hv e]

/-- GN '13 probing LP feasibility: `y ∈ [0, 1]^n`, `y ∈ P(Mout m)` for every outer matroid `m`,
and `p ⊙ y ∈ P(Min r)` for every inner matroid `r`. -/
def OuterInnerProbingInst.ProbingLPFeasible {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) (y : Fin n → ℝ) : Prop :=
  (∀ e : Fin n, 0 ≤ y e ∧ y e ≤ 1) ∧
  (∀ m : Fin kOut, InMatroidPolytope (inst.Mout m) y) ∧
  (∀ r : Fin kIn, InMatroidPolytope (inst.Min r) (fun e => inst.p e * y e))

/-- Helper: expected cardinality of `F A ∩ S` equals the sum of inclusion probabilities over `S`. -/
lemma expectProd_card_inter {n : ℕ} (x : Fin n → ℝ) (F : Finset (Fin n) → Finset (Fin n))
    (S : Finset (Fin n)) :
    ∑ e ∈ S, expectProd x (fun A => if e ∈ F A then (1 : ℝ) else 0) =
      expectProd x (fun A => ((F A ∩ S).card : ℝ)) := by
  unfold expectProd
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  rw [show (∑ e ∈ S, if e ∈ F A then (1 : ℝ) else 0) =
      ∑ e ∈ S ∩ F A, (1 : ℝ) by
    rw [Finset.sum_ite_mem S (F A)]]
  simp [Finset.inter_comm]

/-- **GN '13 LP Relaxation Soundness (`valid_probingTree_lp_feasible`):**
Every valid adaptive probing tree `T` induces an LP-feasible probe-marginal vector `probeProb T`
whose LP objective equals `expectReward T`. -/
theorem OuterInnerProbingInst.valid_probingTree_lp_feasible {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) {T : ProbingTree n} (hv : T.Valid inst ∅ ∅) :
    inst.ProbingLPFeasible (inst.probeProb T) ∧
      inst.expectReward T = inst.lpObj (inst.probeProb T) := by
  have hp0 : ∀ i, 0 ≤ inst.p i := fun i => (inst.p_bounds i).1
  have hp1 : ∀ i, inst.p i ≤ 1 := fun i => (inst.p_bounds i).2
  have hy_bounds : ∀ e : Fin n, 0 ≤ inst.probeProb T e ∧ inst.probeProb T e ≤ 1 := by
    intro e
    constructor
    · unfold OuterInnerProbingInst.probeProb expectProd
      exact Finset.sum_nonneg fun A _ =>
        mul_nonneg (by dsimp only; split_ifs <;> norm_num) (prodWeight_nonneg hp0 hp1 A)
    · calc inst.probeProb T e
          ≤ expectProd inst.p (fun _ => (1 : ℝ)) :=
            expectProd_mono hp0 hp1 fun A => by split_ifs <;> norm_num
        _ = 1 := by rw [← expectProdOn_univ]; exact expectProdOn_one Finset.univ inst.p
  have hpy_bounds : ∀ e : Fin n, 0 ≤ inst.p e * inst.probeProb T e ∧
      inst.p e * inst.probeProb T e ≤ 1 := fun e =>
    ⟨mul_nonneg (hp0 e) (hy_bounds e).1,
     mul_le_of_le_one_left (hy_bounds e).1 (hp1 e) |>.trans (hy_bounds e).2⟩
  refine ⟨⟨hy_bounds, ?_, ?_⟩, inst.expectReward_eq_lpObj hv⟩
  · intro m
    refine ⟨hy_bounds, fun S => ?_⟩
    unfold OuterInnerProbingInst.probeProb
    rw [expectProd_card_inter inst.p T.probedSet S]
    calc expectProd inst.p (fun A => ((T.probedSet A ∩ S).card : ℝ))
        ≤ expectProd inst.p (fun _ => (matroidRankOf (inst.Mout m) S : ℝ)) := by
          refine expectProd_mono hp0 hp1 fun A => ?_
          have hfeas := (ProbingTree.valid_pathwise_feasible hv inst.outerIndep_empty inst.innerIndep_empty A).1
          simp only [Finset.empty_union] at hfeas
          have hind : (inst.Mout m).IsIndep (T.probedSet A ∩ S) :=
            matroidIndepSubset (inst.Mout m) Finset.inter_subset_left (hfeas m)
          exact_mod_cast card_le_matroidRankOf (inst.Mout m) Finset.inter_subset_right hind
      _ = (matroidRankOf (inst.Mout m) S : ℝ) := by
          rw [← expectProdOn_univ]
          have hcm := expectProdOn_const_mul Finset.univ inst.p
            (matroidRankOf (inst.Mout m) S : ℝ) (fun _ => (1 : ℝ))
          simpa [expectProdOn_one] using hcm
  · intro r
    refine ⟨hpy_bounds, fun S => ?_⟩
    have hsum_eq : ∑ e ∈ S, inst.p e * inst.probeProb T e = ∑ e ∈ S, inst.selectProb T e :=
      Finset.sum_congr rfl fun e _ => (inst.selectProb_eq hv e).symm
    rw [hsum_eq]
    unfold OuterInnerProbingInst.selectProb
    rw [expectProd_card_inter inst.p T.selectedSet S]
    calc expectProd inst.p (fun A => ((T.selectedSet A ∩ S).card : ℝ))
        ≤ expectProd inst.p (fun _ => (matroidRankOf (inst.Min r) S : ℝ)) := by
          refine expectProd_mono hp0 hp1 fun A => ?_
          have hfeas := (ProbingTree.valid_pathwise_feasible hv inst.outerIndep_empty inst.innerIndep_empty A).2
          simp only [Finset.empty_union] at hfeas
          have hind : (inst.Min r).IsIndep (T.selectedSet A ∩ S) :=
            matroidIndepSubset (inst.Min r) Finset.inter_subset_left (hfeas r)
          exact_mod_cast card_le_matroidRankOf (inst.Min r) Finset.inter_subset_right hind
      _ = (matroidRankOf (inst.Min r) S : ℝ) := by
          rw [← expectProdOn_univ]
          have hcm := expectProdOn_const_mul Finset.univ inst.p
            (matroidRankOf (inst.Min r) S : ℝ) (fun _ => (1 : ℝ))
          simpa [expectProdOn_one] using hcm

/-- Sequential online `k`-matroid intersection greedy accumulator over an ordered list. -/
def kMatroidGreedyAux {n k : ℕ} (M : Fin k → FinMatroid n) (R : Finset (Fin n)) :
    Finset (Fin n) → List (Fin n) → Finset (Fin n)
  | acc, [] => acc
  | acc, i :: rest =>
      let acc' :=
        if i ∈ R ∧ ∀ r : Fin k, (M r).IsIndep (insert i acc) then insert i acc else acc
      kMatroidGreedyAux M R acc' rest

/-- Sequential online `k`-matroid intersection greedy algorithm (`kMatroidGreedy`). -/
def kMatroidGreedy {n k : ℕ} (M : Fin k → FinMatroid n) (order : List (Fin n))
    (R : Finset (Fin n)) : Finset (Fin n) :=
  kMatroidGreedyAux M R ∅ order

/-- Auxiliary constructor for a deterministic non-adaptive probing tree determined by a fixed
outer-feasible subset `P` and a fixed probing order `order : List (Fin n)`: visits elements of
`order` in sequence, probing `e` iff `e ∈ P` and `insert e active` remains inner-feasible. -/
def nonAdapOrderTreeAux {n kOut kIn : ℕ} (inst : OuterInnerProbingInst n kOut kIn)
    (P : Finset (Fin n)) : Finset (Fin n) → List (Fin n) → ProbingTree n
  | _, [] => .stop
  | active, e :: rest =>
      if e ∈ P ∧ inst.InnerIndep (insert e active) then
        .probe e
          (nonAdapOrderTreeAux inst P (insert e active) rest)
          (nonAdapOrderTreeAux inst P active rest)
      else
        nonAdapOrderTreeAux inst P active rest

/-- Deterministic non-adaptive probing tree `nonAdapOrderTree inst P order` for a pre-selected
outer-feasible set `P` and fixed list `order`. -/
def nonAdapOrderTree {n kOut kIn : ℕ} (inst : OuterInnerProbingInst n kOut kIn)
    (P : Finset (Fin n)) (order : List (Fin n)) : ProbingTree n :=
  nonAdapOrderTreeAux inst P ∅ order

/-- Helper: `nonAdapOrderTreeAux` is valid whenever `P` is outer-feasible, `order.Nodup`, and
`order` is disjoint from `probed`. -/
lemma nonAdapOrderTreeAux_valid {n kOut kIn : ℕ} (inst : OuterInnerProbingInst n kOut kIn)
    {P : Finset (Fin n)} (hP : inst.OuterIndep P) :
    ∀ (order : List (Fin n)) (probed active : Finset (Fin n)),
      order.Nodup →
      probed ⊆ P →
      (∀ x ∈ order, x ∉ probed) →
      (nonAdapOrderTreeAux inst P active order).Valid inst probed active
  | [], _, _, _, _, _ => trivial
  | e :: rest, probed, active, hnd, hsubP, hdisj => by
      rw [List.nodup_cons] at hnd
      dsimp only [nonAdapOrderTreeAux]
      split_ifs with hc
      · have he_not : e ∉ probed := hdisj e (List.mem_cons_self ..)
        have hsubP' : insert e probed ⊆ P := Finset.insert_subset_iff.mpr ⟨hc.1, hsubP⟩
        have hdisj' : ∀ x ∈ rest, x ∉ insert e probed := by
          intro x hx hmem
          rcases Finset.mem_insert.mp hmem with rfl | hxp
          · exact hnd.1 hx
          · exact hdisj x (List.mem_cons_of_mem _ hx) hxp
        exact ⟨he_not, inst.outerIndep_subset hsubP' hP, hc.2,
          nonAdapOrderTreeAux_valid inst hP rest (insert e probed) (insert e active)
            hnd.2 hsubP' hdisj',
          nonAdapOrderTreeAux_valid inst hP rest (insert e probed) active
            hnd.2 hsubP' hdisj'⟩
      · exact nonAdapOrderTreeAux_valid inst hP rest probed active hnd.2 hsubP
          (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))

/-- `nonAdapOrderTree inst P order` is a valid probing tree whenever `inst.OuterIndep P` and
`order.Nodup`. -/
theorem nonAdapOrderTree_valid {n kOut kIn : ℕ} (inst : OuterInnerProbingInst n kOut kIn)
    {P : Finset (Fin n)} (hP : inst.OuterIndep P) {order : List (Fin n)} (hnd : order.Nodup) :
    (nonAdapOrderTree inst P order).Valid inst ∅ ∅ :=
  nonAdapOrderTreeAux_valid inst hP order ∅ ∅ hnd (Finset.empty_subset P)
    (fun _ _ => Finset.notMem_empty _)

/-- Helper equating the active set collected by `nonAdapOrderTreeAux` to `kMatroidGreedyAux`. -/
lemma nonAdapOrderTreeAux_selectedSet {n kOut kIn : ℕ} (inst : OuterInnerProbingInst n kOut kIn)
    (P A : Finset (Fin n)) :
    ∀ (order : List (Fin n)) (active : Finset (Fin n)),
      active ∪ (nonAdapOrderTreeAux inst P active order).selectedSet A =
        kMatroidGreedyAux inst.Min (P ∩ A) active order
  | [], active => by
      simp [nonAdapOrderTreeAux, kMatroidGreedyAux, ProbingTree.selectedSet, ProbingTree.probedSet]
  | e :: rest, active => by
      dsimp only [nonAdapOrderTreeAux, kMatroidGreedyAux]
      split_ifs with hc hc' hc''
      · have heA : e ∈ A := (Finset.mem_inter.mp hc'.1).2
        rw [← nonAdapOrderTreeAux_selectedSet inst P A rest (insert e active)]
        ext x
        simp only [ProbingTree.selectedSet, ProbingTree.probedSet, heA, ↓reduceIte,
          Finset.mem_union, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro (h | ⟨rfl | hp, hA⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hp, hA⟩
        · rintro ((rfl | h) | ⟨hp, hA⟩)
          · exact Or.inr ⟨Or.inl rfl, heA⟩
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr hp, hA⟩
      · have heA : e ∉ A := fun h => hc' ⟨Finset.mem_inter.mpr ⟨hc.1, h⟩, hc.2⟩
        rw [← nonAdapOrderTreeAux_selectedSet inst P A rest active]
        ext x
        simp only [ProbingTree.selectedSet, ProbingTree.probedSet, heA, ↓reduceIte,
          Finset.mem_union, Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro (h | ⟨rfl | hp, hA⟩)
          · exact Or.inl h
          · exact absurd hA heA
          · exact Or.inr ⟨hp, hA⟩
        · rintro (h | ⟨hp, hA⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr hp, hA⟩
      · exact absurd ⟨(Finset.mem_inter.mp hc''.1).1, hc''.2⟩ hc
      · exact nonAdapOrderTreeAux_selectedSet inst P A rest active

/-- **Exact Execution Identity (`nonAdapOrderTree_selectedSet`):**
On every active realization `A`, the deterministic non-adaptive probing tree
`nonAdapOrderTree inst P order` collects precisely `kMatroidGreedy inst.Min order (P ∩ A)`. -/
theorem nonAdapOrderTree_selectedSet {n kOut kIn : ℕ} (inst : OuterInnerProbingInst n kOut kIn)
    (P : Finset (Fin n)) (order : List (Fin n)) (A : Finset (Fin n)) :
    (nonAdapOrderTree inst P order).selectedSet A = kMatroidGreedy inst.Min order (P ∩ A) := by
  simpa [nonAdapOrderTree, kMatroidGreedy] using
    nonAdapOrderTreeAux_selectedSet inst P A order ∅

end OuterInnerModel

/-! ## Section 2: Monotone Ordered `(b, 1 - k b / 2)`-CRS & Dominance Lemma -/

section OrderedKMatroidCRS

/-- Monotone intersection proxy `interGreedy M order R`: elements of `R ∩ order.toFinset`
accepted simultaneously by `matroidGreedy (M r) order R` in every matroid `r : Fin k`. -/
def interGreedy {n k : ℕ} (M : Fin k → FinMatroid n) (order : List (Fin n))
    (R : Finset (Fin n)) : Finset (Fin n) :=
  (R ∩ order.toFinset).filter fun i => ∀ r : Fin k, i ∈ matroidGreedy (M r) order R

/-- `interGreedy M order R` is a subset of `R ∩ order.toFinset` and independent in every `M r`. -/
lemma interGreedy_props {n k : ℕ} (M : Fin k → FinMatroid n) (order : List (Fin n))
    (R : Finset (Fin n)) :
    interGreedy M order R ⊆ R ∩ order.toFinset ∧
      ∀ r : Fin k, (M r).IsIndep (interGreedy M order R) := by
  refine ⟨Finset.filter_subset _ _, fun r => ?_⟩
  have hsub : interGreedy M order R ⊆ matroidGreedy (M r) order R := fun i hi =>
    (Finset.mem_filter.mp hi).2 r
  exact matroidIndepSubset (M r) hsub (matroidGreedy_props (M r) order R).2.1

/-- `interGreedy` is monotone (antitone in the active set `R`), inheriting antitonicity from
`matroidGreedy_antitone` coordinatewise across all `k` matroids. -/
theorem interGreedy_antitone {n k : ℕ} (M : Fin k → FinMatroid n) (order : List (Fin n))
    {R₁ R₂ : Finset (Fin n)} (hR : R₁ ⊆ R₂) {i : Fin n} (hiR₁ : i ∈ R₁)
    (hi₂ : i ∈ interGreedy M order R₂) : i ∈ interGreedy M order R₁ := by
  rw [interGreedy, Finset.mem_filter, Finset.mem_inter] at hi₂ ⊢
  exact ⟨⟨hiR₁, hi₂.1.2⟩, fun r => matroidGreedy_antitone (M r) order hR hiR₁ (hi₂.2 r)⟩

/-- Helper matroid augmentation lemma: if `I ⊆ U` is independent, `S ⊆ U` is maximal independent
in `U`, `j ∉ U`, and `insert j S` is independent, then `insert j I` is also independent. -/
lemma indep_insert_of_maximal_indep {n : ℕ} (M : FinMatroid n)
    {U I S : Finset (Fin n)} {j : Fin n}
    (hIU : I ⊆ U) (hI : M.IsIndep I)
    (hSU : S ⊆ U) (hS : M.IsIndep S)
    (hSmax : ∀ x ∈ U, x ∉ S → ¬ M.IsIndep (insert x S))
    (hjU : j ∉ U) (hjS : M.IsIndep (insert j S)) :
    M.IsIndep (insert j I) := by
  let cands := U.powerset.filter fun T => I ⊆ T ∧ M.IsIndep T
  have hne : (cands.image Finset.card).Nonempty :=
    ⟨I.card, Finset.mem_image.mpr ⟨I, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hIU, Finset.Subset.rfl, hI⟩, rfl⟩⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := Finset.exists_mem_eq_sup _ hne id
  obtain ⟨T, hT_mem, hTc⟩ := Finset.mem_image.mp hc_mem
  subst hTc
  rw [Finset.mem_filter, Finset.mem_powerset] at hT_mem
  rcases hT_mem with ⟨hTU, hIT, hT_ind⟩
  have hT_le_S : T.card ≤ S.card := by
    by_contra hlt
    have hlt' : S.card < T.card := Nat.lt_of_not_ge hlt
    obtain ⟨e, heT, heS, he_ind⟩ := finMatroid_indep_augment M hS hT_ind hlt'
    exact hSmax e (hTU heT) heS he_ind
  have hS_le_T : S.card ≤ T.card := by
    by_contra hlt
    have hlt' : T.card < S.card := Nat.lt_of_not_ge hlt
    obtain ⟨e, heS, heT, he_ind⟩ := finMatroid_indep_augment M hT_ind hS hlt'
    have he_mem : insert e T ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hSU heS, hTU⟩),
        hIT.trans (Finset.subset_insert e T), he_ind⟩
    have hle : (insert e T).card ≤ (cands.image Finset.card).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨insert e T, he_mem, rfl⟩)
    change (cands.image Finset.card).sup id = T.card at hc_eq
    rw [hc_eq, Finset.card_insert_of_notMem heT] at hle
    exact Nat.not_succ_le_self T.card hle
  have hjS_not : j ∉ S := fun h => hjU (hSU h)
  have hT_lt : T.card < (insert j S).card := by
    rw [Finset.card_insert_of_notMem hjS_not]; omega
  obtain ⟨e, he_in, heT, he_ind⟩ := finMatroid_indep_augment M hT_ind hjS hT_lt
  rcases Finset.mem_insert.mp he_in with rfl | heS
  · exact matroidIndepSubset M (Finset.insert_subset_insert e hIT) he_ind
  · have he_mem : insert e T ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hSU heS, hTU⟩),
        hIT.trans (Finset.subset_insert e T), he_ind⟩
    have hle : (insert e T).card ≤ (cands.image Finset.card).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨insert e T, he_mem, rfl⟩)
    change (cands.image Finset.card).sup id = T.card at hc_eq
    rw [hc_eq, Finset.card_insert_of_notMem heT] at hle
    exact absurd hle (Nat.not_succ_le_self T.card)

/-- `matroidGreedyAux` is monotone in its accumulator: elements in `acc` remain in the output. -/
lemma subset_matroidGreedyAux {n : ℕ} (M : FinMatroid n) (R : Finset (Fin n)) :
    ∀ (L : List (Fin n)) (acc : Finset (Fin n)), acc ⊆ matroidGreedyAux M R acc L
  | [], _ => Finset.Subset.rfl
  | j :: rest, acc => by
      dsimp only [matroidGreedyAux]
      have h1 : acc ⊆ if j ∈ R ∧ M.IsIndep (insert j acc) then insert j acc else acc := by
        split_ifs
        · exact Finset.subset_insert j acc
        · exact Finset.Subset.rfl
      exact h1.trans (subset_matroidGreedyAux M R rest _)

/-- `matroidGreedyAux` only adds elements that appear in `L`. -/
lemma matroidGreedyAux_subset_union {n : ℕ} (M : FinMatroid n) (R : Finset (Fin n)) :
    ∀ (L : List (Fin n)) (acc : Finset (Fin n)),
      matroidGreedyAux M R acc L ⊆ acc ∪ (R ∩ L.toFinset)
  | [], acc => by simp [matroidGreedyAux]
  | j :: rest, acc => by
      dsimp only [matroidGreedyAux]
      refine (matroidGreedyAux_subset_union M R rest _).trans ?_
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · split_ifs at hx1 with hc
        · rcases Finset.mem_insert.mp hx1 with rfl | hxa
          · exact Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨hc.1, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩)
          · exact Finset.mem_union_left _ hxa
        · exact Finset.mem_union_left _ hx1
      · rcases Finset.mem_inter.mp hx2 with ⟨hxR, hxrest⟩
        exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hxR,
            List.mem_toFinset.mpr (List.mem_cons_of_mem j (List.mem_toFinset.mp hxrest))⟩)

/-- `kMatroidGreedyAux` is monotone in its accumulator. -/
lemma subset_kMatroidGreedyAux {n k : ℕ} (M : Fin k → FinMatroid n) (R : Finset (Fin n)) :
    ∀ (L : List (Fin n)) (acc : Finset (Fin n)), acc ⊆ kMatroidGreedyAux M R acc L
  | [], _ => Finset.Subset.rfl
  | j :: rest, acc => by
      dsimp only [kMatroidGreedyAux]
      have h1 : acc ⊆
          if j ∈ R ∧ ∀ r : Fin k, (M r).IsIndep (insert j acc) then insert j acc else acc := by
        split_ifs
        · exact Finset.subset_insert j acc
        · exact Finset.Subset.rfl
      exact h1.trans (subset_kMatroidGreedyAux M R rest _)

/-- **Dominance Lemma (`interGreedy_subset_kMatroidGreedy`):**
For any `k` matroids `M`, duplicate-free order `order`, and active sets `R₁ ⊆ R₂`, every element
`i ∈ R₁` accepted by the monotone proxy `interGreedy M order R₂` is also accepted by the online
sequential intersection greedy algorithm `kMatroidGreedy M order R₁`. -/
theorem interGreedy_subset_kMatroidGreedy {n k : ℕ} (M : Fin k → FinMatroid n)
    {order : List (Fin n)} (hnd : order.Nodup)
    {R₁ R₂ : Finset (Fin n)} (hR : R₁ ⊆ R₂) {i : Fin n} (hiR₁ : i ∈ R₁)
    (hi₂ : i ∈ interGreedy M order R₂) : i ∈ kMatroidGreedy M order R₁ := by
  have hgen :
      ∀ (L : List (Fin n)) (U accK : Finset (Fin n)) (accR : Fin k → Finset (Fin n)),
        L.Nodup →
        (∀ x ∈ L, x ∉ U) →
        accK ⊆ R₁ ∩ U →
        (∀ r : Fin k, (M r).IsIndep accK) →
        (∀ r : Fin k, accR r ⊆ R₂ ∩ U) →
        (∀ r : Fin k, (M r).IsIndep (accR r)) →
        (∀ r : Fin k, ∀ x ∈ R₂ ∩ U, x ∉ accR r → ¬ (M r).IsIndep (insert x (accR r))) →
        (i ∈ U → i ∈ accK) →
        i ∈ U ∪ L.toFinset →
        (∀ r : Fin k, i ∈ matroidGreedyAux (M r) R₂ (accR r) L) →
        i ∈ kMatroidGreedyAux M R₁ accK L := by
    intro L
    induction L with
    | nil =>
        intro U accK accR _ _ _ _ _ _ _ himp hiUL _
        simp only [List.toFinset_nil, Finset.union_empty] at hiUL
        exact himp hiUL
    | cons j rest ih =>
        intro U accK accR hndL hdisj h1 h1_ind h2_sub h2_ind h2_max himp hiUL hall
        rw [List.nodup_cons] at hndL
        have hjU : j ∉ U := hdisj j (List.mem_cons_self ..)
        dsimp only [matroidGreedyAux] at hall
        dsimp only [kMatroidGreedyAux]
        let accK' :=
          if j ∈ R₁ ∧ ∀ r : Fin k, (M r).IsIndep (insert j accK) then insert j accK else accK
        let accR' : Fin k → Finset (Fin n) := fun r =>
          if j ∈ R₂ ∧ (M r).IsIndep (insert j (accR r)) then insert j (accR r) else accR r
        have hK_sub_K' : accK ⊆ accK' := by
          dsimp only [accK']; split_ifs
          · exact Finset.subset_insert j accK
          · exact Finset.Subset.rfl
        have hdisj' : ∀ x ∈ rest, x ∉ insert j U := by
          intro x hx hmem
          rcases Finset.mem_insert.mp hmem with rfl | hxU
          · exact hndL.1 hx
          · exact hdisj x (List.mem_cons_of_mem j hx) hxU
        have h1' : accK' ⊆ R₁ ∩ insert j U := by
          dsimp only [accK']; split_ifs with hc
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxa
            · exact Finset.mem_inter.mpr ⟨hc.1, Finset.mem_insert_self x U⟩
            · have := h1 hxa
              exact Finset.mem_inter.mpr
                ⟨(Finset.mem_inter.mp this).1, Finset.mem_insert_of_mem (Finset.mem_inter.mp this).2⟩
          · exact h1.trans (Finset.inter_subset_inter_left (Finset.subset_insert j U))
        have h1_ind' : ∀ r : Fin k, (M r).IsIndep accK' := fun r => by
          dsimp only [accK']; split_ifs with hc
          · exact hc.2 r
          · exact h1_ind r
        have h2_sub' : ∀ r : Fin k, accR' r ⊆ R₂ ∩ insert j U := fun r => by
          dsimp only [accR']; split_ifs with hc
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxa
            · exact Finset.mem_inter.mpr ⟨hc.1, Finset.mem_insert_self x U⟩
            · have := h2_sub r hxa
              exact Finset.mem_inter.mpr
                ⟨(Finset.mem_inter.mp this).1, Finset.mem_insert_of_mem (Finset.mem_inter.mp this).2⟩
          · exact (h2_sub r).trans (Finset.inter_subset_inter_left (Finset.subset_insert j U))
        have h2_ind' : ∀ r : Fin k, (M r).IsIndep (accR' r) := fun r => by
          dsimp only [accR']; split_ifs with hc
          · exact hc.2
          · exact h2_ind r
        have h2_max' : ∀ r : Fin k, ∀ x ∈ R₂ ∩ insert j U,
            x ∉ accR' r → ¬ (M r).IsIndep (insert x (accR' r)) := by
          intro r x hx hx_not hins
          rcases Finset.mem_inter.mp hx with ⟨hxR₂, hxU⟩
          by_cases hxj : x = j
          · subst hxj
            dsimp only [accR'] at hx_not hins
            split_ifs at hx_not hins with hc
            · exact hx_not (Finset.mem_insert_self x (accR r))
            · exact hc ⟨hxR₂, hins⟩
          · have hxU' : x ∈ U := (Finset.mem_insert.mp hxU).resolve_left hxj
            have hR_sub : accR r ⊆ accR' r := by
              dsimp only [accR']; split_ifs
              · exact Finset.subset_insert j (accR r)
              · exact Finset.Subset.rfl
            have hx_not_old : x ∉ accR r := fun h => hx_not (hR_sub h)
            exact h2_max r x (Finset.mem_inter.mpr ⟨hxR₂, hxU'⟩) hx_not_old
              (matroidIndepSubset (M r) (Finset.insert_subset_insert x hR_sub) hins)
        have hiUL' : i ∈ insert j U ∪ rest.toFinset := by
          simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset] at hiUL ⊢
          rcases hiUL with h | h
          · exact Or.inl (Or.inr h)
          · rcases List.mem_cons.mp h with rfl | hr
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr hr
        have himp' : i ∈ insert j U → i ∈ accK' := by
          intro hi_ins
          rcases Finset.mem_insert.mp hi_ins with rfl | hiU
          · -- Key step: `i = j`! Since `i ∉ rest`, `i` must have been added to every `accR' r`.
            have hall_in : ∀ r : Fin k, i ∈ accR' r := fun r => by
              have hmem := matroidGreedyAux_subset_union (M r) R₂ rest (accR' r) (hall r)
              rcases Finset.mem_union.mp hmem with h | h
              · exact h
              · exact absurd (List.mem_toFinset.mp (Finset.mem_inter.mp h).2) hndL.1
            have hall_ind : ∀ r : Fin k, (M r).IsIndep (insert i accK) := fun r => by
              have hi_not_old : i ∉ accR r := fun h => hjU (Finset.mem_inter.mp (h2_sub r h)).2
              have hin := hall_in r
              dsimp only [accR'] at hin
              split_ifs at hin with hc
              · exact indep_insert_of_maximal_indep (M r)
                  (h1.trans (Finset.inter_subset_inter_right hR)) (h1_ind r)
                  (h2_sub r) (h2_ind r) (h2_max r)
                  (fun h => hjU (Finset.mem_inter.mp h).2) hc.2
              · exact absurd hin hi_not_old
            dsimp only [accK']
            split_ifs with hcK
            · exact Finset.mem_insert_self i accK
            · exact absurd ⟨hiR₁, hall_ind⟩ hcK
          · exact hK_sub_K' (himp hiU)
        exact ih (insert j U) accK' accR' hndL.2 hdisj' h1' h1_ind' h2_sub' h2_ind' h2_max'
          himp' hiUL' hall
  rw [interGreedy, Finset.mem_filter, Finset.mem_inter] at hi₂
  exact hgen order ∅ ∅ (fun _ => ∅) hnd (fun _ _ => Finset.notMem_empty _)
    (Finset.empty_subset _) (fun r => matroidIndepEmpty (M r))
    (fun _ => Finset.empty_subset _) (fun r => matroidIndepEmpty (M r))
    (by simp) (fun h => absurd h (Finset.notMem_empty i))
    (Finset.mem_union_right _ hi₂.1.2) hi₂.2

/-- Prefix splitting identity for `matroidGreedyAux`: running on `P ++ Q` equals running on `P`
and then continuing on `Q`. -/
lemma matroidGreedyAux_append {n : ℕ} (M : FinMatroid n) (R : Finset (Fin n)) :
    ∀ (P Q : List (Fin n)) (acc : Finset (Fin n)),
      matroidGreedyAux M R acc (P ++ Q) = matroidGreedyAux M R (matroidGreedyAux M R acc P) Q
  | [], _, _ => rfl
  | _ :: P', Q, _ => matroidGreedyAux_append M R P' Q _

/-- Prefix restriction identity: for a duplicate-free list `P ++ Q`,
`matroidGreedy M (P ++ Q) R ∩ P.toFinset = matroidGreedy M P R`. -/
lemma matroidGreedy_append_inter_prefix {n : ℕ} (M : FinMatroid n)
    {P Q : List (Fin n)} (hnd : (P ++ Q).Nodup) (R : Finset (Fin n)) :
    matroidGreedy M (P ++ Q) R ∩ P.toFinset = matroidGreedy M P R := by
  unfold matroidGreedy
  rw [matroidGreedyAux_append]
  set G := matroidGreedyAux M R ∅ P
  have hG_sub : G ⊆ R ∩ P.toFinset := (matroidGreedy_props M P R).1
  have hdisj : ∀ x ∈ Q, x ∉ P := fun x hxQ hxP =>
    (List.nodup_append.mp hnd).2.2 x hxP x hxQ rfl
  ext x
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hxOut, hxP⟩
    have hsub := matroidGreedyAux_subset_union M R Q G hxOut
    rcases Finset.mem_union.mp hsub with hxG | hxQ
    · exact hxG
    · exact absurd (List.mem_toFinset.mp hxP)
        (hdisj x (List.mem_toFinset.mp (Finset.mem_inter.mp hxQ).2))
  · intro hxG
    exact ⟨subset_matroidGreedyAux M R Q G hxG, (Finset.mem_inter.mp (hG_sub hxG)).2⟩

/-- Analytical upper bound `Real.exp (-b) ≤ 1 - b + b ^ 2 / 2` for all `b ≥ 0`. -/
lemma exp_neg_le_one_sub_add_sq_div_two {b : ℝ} (hb : 0 ≤ b) :
    Real.exp (-b) ≤ 1 - b + b ^ 2 / 2 := by
  let φ : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t : ℝ, HasDerivAt φ (-1 + t + Real.exp (-t)) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      have hp := (hasDerivAt_pow 2 t).div_const 2
      simpa [pow_one] using hp
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    exact ((h1.add h2).sub h3).congr_deriv (by ring)
  have hmono : MonotoneOn φ (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t _ => ?_)
    rw [(hderiv t).deriv]
    have hexp := Real.add_one_le_exp (-t)
    linarith
  have h0b := hmono (Set.mem_Ici.mpr le_rfl) hb hb
  dsimp only [φ] at h0b
  norm_num at h0b
  linarith

/-- Bernoulli's inequality: for `0 ≤ α ≤ 1` and any `k : ℕ`, `1 - k * α ≤ (1 - α) ^ k`. -/
lemma one_sub_mul_le_pow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * α ≤ (1 - α) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := one_sub_mul_le_pow hα0 hα1 k
      rw [pow_succ]
      have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
      have hmul := mul_le_mul_of_nonneg_right ih h1
      have hsq : 0 ≤ (k : ℝ) * α * α := mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hα0) hα0
      push_cast
      nlinarith

/-- Expected size of `R ∩ U` under `R ~ y` equals `∑ i ∈ U, y i`. -/
lemma expectProd_card_inter_self {n : ℕ} (y : Fin n → ℝ) (U : Finset (Fin n)) :
    expectProd y (fun R => ((R ∩ U).card : ℝ)) = ∑ i ∈ U, y i := by
  rw [← expectProd_card_inter y (fun R => R) U]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := expectProd_ind_and_mem y e (fun _ => True) (fun _ => Iff.rfl)
  simp only [true_and] at h
  rw [h, ← expectProdOn_univ, show (fun _ : Finset (Fin n) => if True then (1 : ℝ) else 0) =
    fun _ => (1 : ℝ) by funext _; simp, expectProdOn_one, mul_one]

/-- Pointwise union-bound cardinality lower bound for `interGreedy` on any prefix `P` of `P ++ Q`. -/
lemma interGreedy_prefix_card_ge {n k : ℕ} (M : Fin k → FinMatroid n)
    {P Q : List (Fin n)} (hnd : (P ++ Q).Nodup) (R : Finset (Fin n)) :
    ((R ∩ P.toFinset).card : ℝ) -
      ∑ r : Fin k, (((R ∩ P.toFinset).card : ℝ) - (matroidRankOf (M r) (R ∩ P.toFinset) : ℝ)) ≤
      ((interGreedy M (P ++ Q) R ∩ P.toFinset).card : ℝ) := by
  set U := R ∩ P.toFinset
  set I := interGreedy M (P ++ Q) R ∩ P.toFinset
  have hI_sub : I ⊆ U := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxG, hxP⟩
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ((interGreedy_props M (P ++ Q) R).1 hxG)).1, hxP⟩
  have hcov : U \ I ⊆ Finset.univ.biUnion (fun r : Fin k => U \ matroidGreedy (M r) P R) := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxI⟩
    rcases Finset.mem_inter.mp hxU with ⟨hxR, hxP⟩
    have hxPQ : x ∈ (P ++ Q).toFinset := by
      simp [List.mem_toFinset, List.mem_toFinset.mp hxP]
    have hx_not_all : ¬ ∀ r : Fin k, x ∈ matroidGreedy (M r) (P ++ Q) R := by
      intro hall
      apply hxI
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxR, hxPQ⟩, hall⟩, hxP⟩
    push Not at hx_not_all
    obtain ⟨r, hr⟩ := hx_not_all
    refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_sdiff.mpr ⟨hxU, fun hmem => ?_⟩⟩
    rw [← matroidGreedy_append_inter_prefix (M r) hnd R] at hmem
    exact hr (Finset.mem_inter.mp hmem).1
  have hcard_le : (U \ I).card ≤ ∑ r : Fin k, (U \ matroidGreedy (M r) P R).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hcard_real : ((U \ I).card : ℝ) ≤ ∑ r : Fin k, ((U \ matroidGreedy (M r) P R).card : ℝ) := by
    exact_mod_cast hcard_le
  have hsubI : ((U \ I).card : ℝ) = (U.card : ℝ) - (I.card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hI_sub, Nat.cast_sub (Finset.card_le_card hI_sub)]
  have hsubR : ∀ r : Fin k, ((U \ matroidGreedy (M r) P R).card : ℝ) =
      (U.card : ℝ) - (matroidRankOf (M r) U : ℝ) := fun r => by
    have hsub : matroidGreedy (M r) P R ⊆ U := (matroidGreedy_props (M r) P R).1
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
      matroidGreedy_card_eq_rankOf]
  rw [hsubI] at hcard_real
  simp_rw [hsubR] at hcard_real
  linarith

/-- Expected prefix cardinality lower bound for `interGreedy`: for any duplicate-free `P ++ Q`,
`b * (1 - k * b / 2) * ∑_{i ∈ P} x_i ≤ 𝔼_{R ~ b·x}[|interGreedy M (P ++ Q) R ∩ P|]`. -/
lemma interGreedy_prefix_expect_ge {n k : ℕ} (M : Fin k → FinMatroid n)
    {x : Fin n → ℝ} (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hx : ∀ r : Fin k, InMatroidPolytope (M r) x)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {P Q : List (Fin n)} (hnd : (P ++ Q).Nodup) :
    b * (1 - (k : ℝ) * b / 2) * ∑ i ∈ P.toFinset, x i ≤
      expectProd (fun j => b * x j) (fun R => ((interGreedy M (P ++ Q) R ∩ P.toFinset).card : ℝ)) := by
  have hbx0 : ∀ j, 0 ≤ b * x j := fun j => mul_nonneg hb0 (hx01 j).1
  have hbx1 : ∀ j, b * x j ≤ 1 := fun j =>
    mul_le_of_le_one_left (hx01 j).1 hb1 |>.trans (hx01 j).2
  have hmono := expectProd_mono hbx0 hbx1 fun R => interGreedy_prefix_card_ge M hnd R
  have hlin :
      expectProd (fun j => b * x j) (fun R =>
        ((R ∩ P.toFinset).card : ℝ) -
          ∑ r : Fin k, (((R ∩ P.toFinset).card : ℝ) - (matroidRankOf (M r) (R ∩ P.toFinset) : ℝ))) =
      b * ∑ i ∈ P.toFinset, x i -
        ∑ r : Fin k,
          (b * ∑ i ∈ P.toFinset, x i -
            expectProd (fun j => b * x j) (fun R => (matroidRankOf (M r) (R ∩ P.toFinset) : ℝ))) := by
    have hcard : expectProd (fun j => b * x j) (fun R => ((R ∩ P.toFinset).card : ℝ)) =
        b * ∑ i ∈ P.toFinset, x i := by
      rw [expectProd_card_inter_self, Finset.mul_sum]
    have hcard' : ∑ R : Finset (Fin n), ((R ∩ P.toFinset).card : ℝ) * prodWeight (fun j => b * x j) R =
        b * ∑ i ∈ P.toFinset, x i := hcard
    calc expectProd (fun j => b * x j) (fun R =>
            ((R ∩ P.toFinset).card : ℝ) -
              ∑ r : Fin k, (((R ∩ P.toFinset).card : ℝ) -
                (matroidRankOf (M r) (R ∩ P.toFinset) : ℝ)))
        = (∑ R : Finset (Fin n), ((R ∩ P.toFinset).card : ℝ) * prodWeight (fun j => b * x j) R) -
          ∑ R : Finset (Fin n), ∑ r : Fin k,
            (((R ∩ P.toFinset).card : ℝ) - (matroidRankOf (M r) (R ∩ P.toFinset) : ℝ)) *
              prodWeight (fun j => b * x j) R := by
          unfold expectProd
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun R _ => ?_
          rw [sub_mul, Finset.sum_mul]
      _ = b * ∑ i ∈ P.toFinset, x i -
          ∑ r : Fin k,
            (b * ∑ i ∈ P.toFinset, x i -
              expectProd (fun j => b * x j) (fun R => (matroidRankOf (M r) (R ∩ P.toFinset) : ℝ))) := by
          rw [hcard', Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          unfold expectProd
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          rw [hcard']
  rw [hlin] at hmono
  have hsum_nn : 0 ≤ ∑ i ∈ P.toFinset, x i := Finset.sum_nonneg fun i _ => (hx01 i).1
  have hloss :
      ∑ r : Fin k,
        (b * ∑ i ∈ P.toFinset, x i -
          expectProd (fun j => b * x j) (fun R => (matroidRankOf (M r) (R ∩ P.toFinset) : ℝ))) ≤
      (k : ℝ) * (b ^ 2 / 2) * ∑ i ∈ P.toFinset, x i := by
    calc ∑ r : Fin k,
          (b * ∑ i ∈ P.toFinset, x i -
            expectProd (fun j => b * x j) (fun R => (matroidRankOf (M r) (R ∩ P.toFinset) : ℝ)))
        ≤ ∑ _r : Fin k, ((b ^ 2 / 2) * ∑ i ∈ P.toFinset, x i) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hrank := matroid_expected_rank_ge_one_sub_exp (M r) (hx r) P.toFinset hb0 hb1
          have hexp := exp_neg_le_one_sub_add_sq_div_two hb0
          have h1 : b - (1 - Real.exp (-b)) ≤ b ^ 2 / 2 := by linarith
          have hmul := mul_le_mul_of_nonneg_right h1 hsum_nn
          linarith
      _ = (k : ℝ) * (b ^ 2 / 2) * ∑ i ∈ P.toFinset, x i := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have halg : b * (1 - (k : ℝ) * b / 2) * ∑ i ∈ P.toFinset, x i =
      b * ∑ i ∈ P.toFinset, x i - (k : ℝ) * (b ^ 2 / 2) * ∑ i ∈ P.toFinset, x i := by ring
  linarith

/-- Discrete Abel summation comparison over a sorted duplicate-free list. -/
lemma abel_sum_prefix_ge {α : Type*} [DecidableEq α] (w a b : α → ℝ) (c : ℝ) :
    ∀ (L : List α),
      L.Nodup →
      L.Pairwise (fun x y => w y ≤ w x) →
      (∀ x ∈ L, 0 ≤ w x) →
      (∀ P Q : List α, P ++ Q = L →
        c * ∑ x ∈ P.toFinset, b x ≤ ∑ x ∈ P.toFinset, a x) →
      c * ∑ x ∈ L.toFinset, w x * b x ≤ ∑ x ∈ L.toFinset, w x * a x := by
  intro L
  induction L using List.reverseRecOn generalizing w with
  | nil => intro _ _ _ _; simp
  | append_singleton init last ih =>
      intro hnd hpw hnn hpref
      have hnd_init : init.Nodup := (List.nodup_append.mp hnd).1
      have hlast_not : last ∉ init := fun hm =>
        (List.nodup_append.mp hnd).2.2 last hm last (List.mem_singleton_self _) rfl
      have hlast_not_fs : last ∉ init.toFinset := by simpa [List.mem_toFinset] using hlast_not
      have hpw_split := List.pairwise_append.mp hpw
      have hge_last : ∀ x ∈ init, w last ≤ w x :=
        fun x hx => hpw_split.2.2 x hx last (List.mem_singleton_self _)
      have hw_last_nn : 0 ≤ w last :=
        hnn last (List.mem_append_right _ (List.mem_singleton_self _))
      let w' : α → ℝ := fun x => w x - w last
      have hpw' : init.Pairwise (fun x y => w' y ≤ w' x) :=
        hpw_split.1.imp fun h => by dsimp only [w']; linarith
      have hnn' : ∀ x ∈ init, 0 ≤ w' x := fun x hx => sub_nonneg.mpr (hge_last x hx)
      have hpref_init : ∀ P Q : List α, P ++ Q = init →
          c * ∑ x ∈ P.toFinset, b x ≤ ∑ x ∈ P.toFinset, a x := fun P Q hPQ =>
        hpref P (Q ++ [last]) (by rw [← List.append_assoc, hPQ])
      have hih := ih w' hnd_init hpw' hnn' hpref_init
      have hfull := hpref (init ++ [last]) [] (List.append_nil _)
      have hfs : (init ++ [last]).toFinset = insert last init.toFinset := by ext x; simp
      rw [hfs, Finset.sum_insert hlast_not_fs, Finset.sum_insert hlast_not_fs] at hfull ⊢
      have hdecomp_a :
          ∑ x ∈ init.toFinset, w x * a x =
          (∑ x ∈ init.toFinset, w' x * a x) + w last * ∑ x ∈ init.toFinset, a x := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by dsimp only [w']; ring
      have hdecomp_b :
          ∑ x ∈ init.toFinset, w x * b x =
          (∑ x ∈ init.toFinset, w' x * b x) + w last * ∑ x ∈ init.toFinset, b x := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by dsimp only [w']; ring
      rw [hdecomp_a, hdecomp_b]
      have hmul_full := mul_le_mul_of_nonneg_left hfull hw_last_nn
      linarith

/-- Sorting `Finset.univ : Finset (Fin n)` into a permutation `σ : Equiv.Perm (Fin n)` whose list
`List.ofFn σ` is nonincreasing in `w`. -/
lemma exists_perm_antitone {n : ℕ} (w : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), (List.ofFn σ).Pairwise (fun x y => w y ≤ w x) := by
  have hlist : ∀ S : Finset (Fin n),
      ∃ L : List (Fin n), L.Nodup ∧ L.toFinset = S ∧ L.Pairwise (fun x y => w y ≤ w x) := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      by_cases hne : S.Nonempty
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S w hne
        obtain ⟨L', hnd', hfs', hpw'⟩ := ih (S.erase m) (Finset.erase_ssubset hm)
        refine ⟨m :: L', ?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun hm' => ?_, hnd'⟩
          have : m ∈ S.erase m := by rw [← hfs']; exact List.mem_toFinset.mpr hm'
          exact (Finset.mem_erase.mp this).1 rfl
        · simp [hfs', Finset.insert_erase hm]
        · rw [List.pairwise_cons]
          exact ⟨fun y hy => hmax y (Finset.mem_of_mem_erase (hfs' ▸ List.mem_toFinset.mpr hy)),
            hpw'⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil⟩
  obtain ⟨L, hnd, hfs, hpw⟩ := hlist Finset.univ
  have hlen : L.length = n := by
    have hc := List.toFinset_card_of_nodup hnd
    rw [hfs, Finset.card_univ, Fintype.card_fin] at hc
    exact hc.symm
  let f : Fin n → Fin n := fun idx => L[idx.1]'(hlen.symm ▸ idx.2)
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hofFn : List.ofFn σ = L := by
    refine List.ext_getElem (by simp [hlen]) fun idx h1 h2 => ?_
    simp [σ, f]
  exact ⟨σ, hofFn.symm ▸ hpw⟩

/-- Weighted greedy lower bound for `interGreedy`: for any nonnegative weights `w`, there exists
a permutation `σ` with `b * (1 - k * b / 2) * ∑ w_i x_i ≤ 𝔼_{R ~ b·x}[∑_{i ∈ interGreedy σ R} w_i]`. -/
lemma interGreedy_weighted_ge {n k : ℕ} (M : Fin k → FinMatroid n)
    {x : Fin n → ℝ} (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hx : ∀ r : Fin k, InMatroidPolytope (M r) x)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ σ : Equiv.Perm (Fin n),
      b * (1 - (k : ℝ) * b / 2) * ∑ i : Fin n, w i * x i ≤
        expectProd (fun j => b * x j) (fun R => ∑ i ∈ interGreedy M (List.ofFn σ) R, w i) := by
  obtain ⟨σ, hpw⟩ := exists_perm_antitone w
  refine ⟨σ, ?_⟩
  have hnd : (List.ofFn σ).Nodup := List.nodup_ofFn.mpr σ.injective
  have hfs : (List.ofFn σ).toFinset = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true, List.mem_toFinset, List.mem_ofFn]
    exact ⟨σ.symm i, σ.apply_symm_apply i⟩
  let a : Fin n → ℝ := fun i =>
    expectProd (fun j => b * x j) (fun R => if i ∈ interGreedy M (List.ofFn σ) R then 1 else 0)
  have hpref : ∀ P Q : List (Fin n), P ++ Q = List.ofFn σ →
      (b * (1 - (k : ℝ) * b / 2)) * ∑ i ∈ P.toFinset, x i ≤ ∑ i ∈ P.toFinset, a i := by
    intro P Q hPQ
    have hndPQ : (P ++ Q).Nodup := hPQ.symm ▸ hnd
    have hsum_a : ∑ i ∈ P.toFinset, a i =
        expectProd (fun j => b * x j)
          (fun R => ((interGreedy M (P ++ Q) R ∩ P.toFinset).card : ℝ)) := by
      dsimp only [a]
      rw [← hPQ]
      exact expectProd_card_inter (fun j => b * x j) (interGreedy M (P ++ Q)) P.toFinset
    rw [hsum_a]
    exact interGreedy_prefix_expect_ge M hx01 hx hb0 hb1 hndPQ
  have hab := abel_sum_prefix_ge w a x (b * (1 - (k : ℝ) * b / 2)) (List.ofFn σ)
    hnd hpw (fun i _ => hw i) hpref
  rw [hfs] at hab
  have hrhs : ∑ i : Fin n, w i * a i =
      expectProd (fun j => b * x j) (fun R => ∑ i ∈ interGreedy M (List.ofFn σ) R, w i) := by
    unfold expectProd
    dsimp only [a]
    calc ∑ i : Fin n, w i *
            ∑ R : Finset (Fin n),
              (if i ∈ interGreedy M (List.ofFn σ) R then (1 : ℝ) else 0) *
                prodWeight (fun j => b * x j) R
        = ∑ R : Finset (Fin n),
            (∑ i : Fin n, w i * if i ∈ interGreedy M (List.ofFn σ) R then (1 : ℝ) else 0) *
              prodWeight (fun j => b * x j) R := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ R : Finset (Fin n),
            (∑ i ∈ interGreedy M (List.ofFn σ) R, w i) * prodWeight (fun j => b * x j) R := by
          refine Finset.sum_congr rfl fun R _ => ?_
          congr 1
          rw [show (∑ i : Fin n, w i * if i ∈ interGreedy M (List.ofFn σ) R then (1 : ℝ) else 0) =
              ∑ i : Fin n, if i ∈ interGreedy M (List.ofFn σ) R then w i else 0 by
            refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring]
          rw [Finset.sum_ite_mem Finset.univ (interGreedy M (List.ofFn σ) R), Finset.univ_inter]
  rwa [hrhs] at hab

/-- Deterministic `CRScheme` induced by `interGreedy M (List.ofFn σ)` over `k`-matroid
intersection. -/
def interGreedyCRS {n k : ℕ} (M : Fin k → FinMatroid n) (σ : Equiv.Perm (Fin n)) :
    CRScheme (fun I => ∀ r : Fin k, (M r).IsIndep I) where
  dist R := [(1, interGreedy M (List.ofFn σ) R)]
  nonneg _ q hq := by simp at hq; rw [hq]; norm_num
  sum_one _ := by simp
  subset_active R q hq := by
    simp at hq; rw [hq]
    exact (interGreedy_props M (List.ofFn σ) R).1.trans Finset.inter_subset_left
  feasible R q hq := by
    simp at hq; rw [hq]
    exact (interGreedy_props M (List.ofFn σ) R).2

/-- `interGreedyCRS` is a monotone CRS. -/
lemma interGreedyCRS_isMonotone {n k : ℕ} (M : Fin k → FinMatroid n) (σ : Equiv.Perm (Fin n)) :
    IsMonotoneCRS (interGreedyCRS M σ) := by
  intro R₁ R₂ hR i hiR₁
  unfold CRScheme.acceptCond interGreedyCRS
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  split_ifs with h2 h1
  · exact le_rfl
  · exact absurd (interGreedy_antitone M (List.ofFn σ) hR hiR₁ h2) h1
  · norm_num
  · exact le_rfl

/-- Exact conditional acceptance indicator of `interGreedyCRS`. -/
lemma interGreedyCRS_acceptCond_eq {n k : ℕ} (M : Fin k → FinMatroid n) (σ : Equiv.Perm (Fin n))
    (R : Finset (Fin n)) (i : Fin n) :
    (interGreedyCRS M σ).acceptCond R i = if i ∈ interGreedy M (List.ofFn σ) R then 1 else 0 := by
  simp [CRScheme.acceptCond, interGreedyCRS]

/-- Helper equating a `toList.map` sum to a `Finset.sum`. -/
private lemma toList_map_sum_eq {β : Type*} (t : Finset β) (f : β → ℝ) :
    (t.toList.map f).sum = ∑ i ∈ t, f i := by
  have h1 : ∑ i ∈ t, f i = (t.val.map f).sum := rfl
  have h2 : (t.toList.map f).sum = (Multiset.ofList (t.toList.map f)).sum := by simp
  rw [h1, h2]
  congr 1
  rw [← Multiset.map_coe, Finset.coe_toList]

/-- A finite convex mixture of permutations `entries : List (ℝ × Equiv.Perm (Fin n))` representing
an ordered CRS over `k`-matroid intersection. -/
structure OrderedPermMix (n : ℕ) where
  entries : List (ℝ × Equiv.Perm (Fin n))
  nonneg : ∀ e ∈ entries, 0 ≤ e.1
  sum_one : (entries.map Prod.fst).sum = 1

/-- Realize an `OrderedPermMix` as a `CRScheme` via `mixCRS` over `interGreedyCRS`. -/
def OrderedPermMix.toInterCRS {n k : ℕ} (μ : OrderedPermMix n) (M : Fin k → FinMatroid n) :
    CRScheme (fun I => ∀ r : Fin k, (M r).IsIndep I) :=
  mixCRS (μ.entries.map fun e => (e.1, interGreedyCRS M e.2))
    (fun e he => by
      rcases List.mem_map.mp he with ⟨e', he', rfl⟩
      exact μ.nonneg e' he')
    (by rw [List.map_map]; exact μ.sum_one)

/-- `μ.toInterCRS M` is monotone. -/
lemma OrderedPermMix.toInterCRS_isMonotone {n k : ℕ} (μ : OrderedPermMix n)
    (M : Fin k → FinMatroid n) :
    IsMonotoneCRS (μ.toInterCRS M) :=
  mixCRS_isMonotone _ _ _ fun e he => by
    rcases List.mem_map.mp he with ⟨e', _, rfl⟩
    exact interGreedyCRS_isMonotone M e'.2

/-- Exact conditional acceptance of `μ.toInterCRS M` as a weighted sum over permutations. -/
lemma OrderedPermMix.toInterCRS_acceptCond {n k : ℕ} (μ : OrderedPermMix n)
    (M : Fin k → FinMatroid n) (R : Finset (Fin n)) (i : Fin n) :
    (μ.toInterCRS M).acceptCond R i =
      (μ.entries.map fun e => e.1 * if i ∈ interGreedy M (List.ofFn e.2) R then 1 else 0).sum := by
  unfold OrderedPermMix.toInterCRS
  rw [mixCRS_acceptCond, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  dsimp only [Function.comp_def]
  rw [interGreedyCRS_acceptCond_eq]

/-- **GN '13 Ordered `k`-Matroid CRS Existence (`gn13_ordered_k_matroid_crs_exists`):**
For any `k` matroids `M : Fin k → FinMatroid n`, `x ∈ [0, 1]^n ∩ ⋂_r P(M r)`, and `0 < b ≤ 1`,
there exists a finite convex mixture `μ : OrderedPermMix n` of permutations such that its
monotone proxy CRS `μ.toInterCRS M` achieves conditional acceptance probability at least
`1 - k * b / 2` (and hence at least `1 - k * b`) on every coordinate `i` with `0 < x i`. -/
theorem gn13_ordered_k_matroid_crs_exists {n k : ℕ} (M : Fin k → FinMatroid n)
    {x : Fin n → ℝ} (hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hx : ∀ r : Fin k, InMatroidPolytope (M r) x)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ∃ μ : OrderedPermMix n,
      IsMonotoneCRS (μ.toInterCRS M) ∧
      (∀ i : Fin n, 0 < x i →
        1 - (k : ℝ) * b / 2 ≤ (μ.toInterCRS M).condAcceptProb (fun j => b * x j) i) ∧
      (∀ i : Fin n, 0 < x i →
        1 - (k : ℝ) * b ≤ (μ.toInterCRS M).condAcceptProb (fun j => b * x j) i) := by
  let costVec : Equiv.Perm (Fin n) → (Fin n → ℝ) := fun σ i =>
    (interGreedyCRS M σ).marginalAccept (fun j => b * x j) i
  let K : Set (Fin n → ℝ) := convexHull ℝ (Set.range costVec)
  let target : Fin n → ℝ := fun i => b * (1 - (k : ℝ) * b / 2) * x i
  let C : Set (Fin n → ℝ) := { v : Fin n → ℝ | ∀ i : Fin n, target i ≤ v i }
  have hK_conv : Convex ℝ K := convex_convexHull ℝ (Set.range costVec)
  have hK_comp : IsCompact K := (Set.finite_range costVec).isCompact_convexHull ℝ
  have hC_conv : Convex ℝ C := fun u hu v hv a c ha hc hac i => by
    have h1 := mul_le_mul_of_nonneg_left (hu i) ha
    have h2 := mul_le_mul_of_nonneg_left (hv i) hc
    change target i ≤ a * u i + c * v i
    calc target i = (a + c) * target i := by rw [hac, one_mul]
      _ = a * target i + c * target i := add_mul _ _ _
      _ ≤ a * u i + c * v i := add_le_add h1 h2
  have hC_closed : IsClosed C := by
    have heq : C = ⋂ i : Fin n, { v : Fin n → ℝ | target i ≤ v i } := by ext v; simp [C]
    rw [heq]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hnot_disj : ¬ Disjoint K C := by
    intro hdisj
    obtain ⟨L, u, v, hKL, huv, hCL⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hC_conv hC_closed hdisj
    let w : Fin n → ℝ := fun i => L (Pi.single i 1)
    have hw_nn : ∀ i : Fin n, 0 ≤ w i := by
      intro i
      by_contra hlt
      push Not at hlt
      have hneg : L (Pi.single i 1) < 0 := hlt
      let t : ℝ := max 0 ((v - 1 - L target) / L (Pi.single i 1))
      have ht_nn : 0 ≤ t := le_max_left _ _
      let cVec : Fin n → ℝ := target + t • Pi.single i 1
      have hcMem : cVec ∈ C := fun j => by
        dsimp only [cVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; simp only [Pi.single_eq_same, mul_one]; linarith
        · simp only [Pi.single_eq_of_ne hji, mul_zero, add_zero, le_refl]
      have hLc := hCL cVec hcMem
      have hLcalc : L cVec = L target + t * L (Pi.single i 1) := by
        dsimp only [cVec]; rw [map_add, map_smul, smul_eq_mul]
      have htle : (v - 1 - L target) / L (Pi.single i 1) ≤ t := le_max_right _ _
      have hmul : t * L (Pi.single i 1) ≤ v - 1 - L target := (div_le_iff_of_neg hneg).mp htle
      linarith
    have hL_decomp : ∀ z : Fin n → ℝ, L z = ∑ i : Fin n, w i * z i := by
      intro z
      have hz : z = ∑ i : Fin n, z i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
      dsimp only [w]; ring
    obtain ⟨σ, hσ⟩ := interGreedy_weighted_ge M hx01 hx hb0.le hb1 hw_nn
    have h1 : L (costVec σ) < u := hKL (costVec σ) (subset_convexHull ℝ _ ⟨σ, rfl⟩)
    have h2 : v < L target := hCL target (fun _ => le_rfl)
    rw [hL_decomp] at h1 h2
    have hL_cost : ∑ i : Fin n, w i * costVec σ i =
        expectProd (fun j => b * x j) (fun R => ∑ i ∈ interGreedy M (List.ofFn σ) R, w i) := by
      dsimp only [costVec, CRScheme.marginalAccept, expectProd]
      simp_rw [interGreedyCRS_acceptCond_eq]
      calc ∑ i : Fin n, w i *
              ∑ R : Finset (Fin n),
                (if i ∈ interGreedy M (List.ofFn σ) R then (1 : ℝ) else 0) *
                  prodWeight (fun j => b * x j) R
          = ∑ R : Finset (Fin n),
              (∑ i : Fin n, w i * if i ∈ interGreedy M (List.ofFn σ) R then (1 : ℝ) else 0) *
                prodWeight (fun j => b * x j) R := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ R : Finset (Fin n),
              (∑ i ∈ interGreedy M (List.ofFn σ) R, w i) * prodWeight (fun j => b * x j) R := by
            refine Finset.sum_congr rfl fun R _ => ?_
            congr 1
            rw [show (∑ i : Fin n, w i * if i ∈ interGreedy M (List.ofFn σ) R then (1 : ℝ) else 0) =
                ∑ i : Fin n, if i ∈ interGreedy M (List.ofFn σ) R then w i else 0 by
              refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring]
            rw [Finset.sum_ite_mem Finset.univ (interGreedy M (List.ofFn σ) R), Finset.univ_inter]
    have hL_target : ∑ i : Fin n, w i * target i =
        b * (1 - (k : ℝ) * b / 2) * ∑ i : Fin n, w i * x i := by
      dsimp only [target]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  obtain ⟨z, hzK, hzC⟩ := Set.not_disjoint_iff.mp hnot_disj
  dsimp only [K] at hzK
  rw [_root_.convexHull_eq] at hzK
  obtain ⟨κ, t, wt, pts, hwt_nn, hwt_sum, hpts_mem, hcm⟩ := hzK
  have hpick : ∀ m : κ, ∃ σ : Equiv.Perm (Fin n), m ∈ t → costVec σ = pts m := fun m => by
    by_cases hm : m ∈ t
    · obtain ⟨σ, hσ⟩ := hpts_mem m hm
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨Equiv.refl _, fun h => absurd h hm⟩
  choose pick hpick_eq using hpick
  let μ : OrderedPermMix n :=
    { entries := t.toList.map fun m => (wt m, pick m)
      nonneg := fun e he => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
        exact hwt_nn m ((Finset.mem_toList).mp hm)
      sum_one := by
        rw [List.map_map]
        change (t.toList.map wt).sum = 1
        rw [toList_map_sum_eq, hwt_sum] }
  have hbound : ∀ i : Fin n, 0 < x i →
      1 - (k : ℝ) * b / 2 ≤ (μ.toInterCRS M).condAcceptProb (fun j => b * x j) i := by
    intro i hi
    have hmarg : (μ.toInterCRS M).marginalAccept (fun j => b * x j) i = z i := by
      unfold OrderedPermMix.toInterCRS
      rw [mixCRS_marginalAccept, List.map_map, List.map_map]
      change (t.toList.map fun m => wt m * costVec (pick m) i).sum = z i
      rw [toList_map_sum_eq, ← hcm, Finset.centerMass_eq_of_sum_1 t pts hwt_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun m hm => by rw [hpick_eq m hm]
    have hge_target : b * (1 - (k : ℝ) * b / 2) * x i ≤
        (b * x i) * (μ.toInterCRS M).condAcceptProb (fun j => b * x j) i := by
      rw [← (μ.toInterCRS M).marginalAccept_eq (fun j => b * x j) i, hmarg]
      exact hzC i
    have hbx_pos : 0 < b * x i := mul_pos hb0 hi
    have hmul_le : (1 - (k : ℝ) * b / 2) * (b * x i) ≤
        (μ.toInterCRS M).condAcceptProb (fun j => b * x j) i * (b * x i) := by
      calc (1 - (k : ℝ) * b / 2) * (b * x i)
          = b * (1 - (k : ℝ) * b / 2) * x i := by ring
        _ ≤ (b * x i) * (μ.toInterCRS M).condAcceptProb (fun j => b * x j) i := hge_target
        _ = (μ.toInterCRS M).condAcceptProb (fun j => b * x j) i * (b * x i) := mul_comm _ _
    exact le_of_mul_le_mul_right hmul_le hbx_pos
  refine ⟨μ, μ.toInterCRS_isMonotone M, hbound, fun i hi => ?_⟩
  have hk0 : 0 ≤ (k : ℝ) * b := mul_nonneg (Nat.cast_nonneg k) hb0.le
  linarith [hbound i hi]

end OrderedKMatroidCRS

/-! ## Section 3: Outer/Inner CRS Composition & Exact `O(k_out + k_in)` Adaptivity Gaps -/

section CompositionAndAdaptivityGap

private lemma finset_insert_inter_insert {α : Type*} [DecidableEq α] (e : α) (A B : Finset α) :
    insert e A ∩ insert e B = insert e (A ∩ B) := by
  ext x; simp only [Finset.mem_inter, Finset.mem_insert]; tauto

/-- Independent product-intersection identity: if `I ~ u` and `A ~ v` independently on `U`, then
`I ∩ A` has product law `u ⊙ v` on `U`. -/
lemma expectProdOn_inter {n : ℕ} (U : Finset (Fin n)) (u v : Fin n → ℝ)
    (g : Finset (Fin n) → ℝ) :
    expectProdOn U u (fun I => expectProdOn U v (fun A => g (I ∩ A))) =
      expectProdOn U (fun j => u j * v j) g := by
  induction U using Finset.induction generalizing g with
  | empty => simp [expectProdOn, prodWeightOn]
  | @insert e U' he ih =>
      rw [expectProdOn_insert he]
      have h1 : expectProdOn U' u (fun I => expectProdOn (insert e U') v
          (fun A => g (insert e I ∩ A))) =
          v e * expectProdOn U' (fun j => u j * v j) (fun S => g (insert e S)) +
          (1 - v e) * expectProdOn U' (fun j => u j * v j) g := by
        have hstep : ∀ I : Finset (Fin n), I ⊆ U' →
            expectProdOn (insert e U') v (fun A => g (insert e I ∩ A)) =
            v e * expectProdOn U' v (fun A => g (insert e (I ∩ A))) +
            (1 - v e) * expectProdOn U' v (fun A => g (I ∩ A)) := by
          intro I _
          rw [expectProdOn_insert he]
          congr 1
          · congr 1; unfold expectProdOn
            refine Finset.sum_congr rfl fun A _ => ?_
            dsimp only
            rw [finset_insert_inter_insert]
          · congr 1; unfold expectProdOn
            refine Finset.sum_congr rfl fun A hA => ?_
            have heA : e ∉ A := fun h => he (Finset.mem_powerset.mp hA h)
            dsimp only
            rw [Finset.insert_inter_of_notMem heA]
        have heq : expectProdOn U' u (fun I => expectProdOn (insert e U') v
            (fun A => g (insert e I ∩ A))) =
            expectProdOn U' u (fun I =>
              v e * expectProdOn U' v (fun A => g (insert e (I ∩ A))) +
              (1 - v e) * expectProdOn U' v (fun A => g (I ∩ A))) := by
          show ∑ I ∈ U'.powerset, expectProdOn (insert e U') v (fun A => g (insert e I ∩ A)) *
                prodWeightOn U' u I =
              ∑ I ∈ U'.powerset, (v e * expectProdOn U' v (fun A => g (insert e (I ∩ A))) +
                (1 - v e) * expectProdOn U' v (fun A => g (I ∩ A))) * prodWeightOn U' u I
          refine Finset.sum_congr rfl fun I hI => ?_
          rw [hstep I (Finset.mem_powerset.mp hI)]
        rw [heq, expectProdOn_add, expectProdOn_const_mul, expectProdOn_const_mul,
          ih (fun S => g (insert e S)), ih g]
      have h2 : expectProdOn U' u (fun I => expectProdOn (insert e U') v (fun A => g (I ∩ A))) =
          expectProdOn U' (fun j => u j * v j) g := by
        have hstep : ∀ I : Finset (Fin n), I ⊆ U' →
            expectProdOn (insert e U') v (fun A => g (I ∩ A)) =
            expectProdOn U' v (fun A => g (I ∩ A)) := by
          intro I hIU
          have heI : e ∉ I := fun h => he (hIU h)
          rw [expectProdOn_insert he]
          have hins : expectProdOn U' v (fun A => g (I ∩ insert e A)) =
              expectProdOn U' v (fun A => g (I ∩ A)) := by
            unfold expectProdOn
            refine Finset.sum_congr rfl fun A _ => by
              dsimp only; rw [Finset.inter_insert_of_notMem heI]
          rw [hins]; ring
        have heq : expectProdOn U' u (fun I => expectProdOn (insert e U') v (fun A => g (I ∩ A))) =
            expectProdOn U' u (fun I => expectProdOn U' v (fun A => g (I ∩ A))) := by
          show ∑ I ∈ U'.powerset, expectProdOn (insert e U') v (fun A => g (I ∩ A)) *
                prodWeightOn U' u I =
              ∑ I ∈ U'.powerset, expectProdOn U' v (fun A => g (I ∩ A)) * prodWeightOn U' u I
          refine Finset.sum_congr rfl fun I hI => ?_
          rw [hstep I (Finset.mem_powerset.mp hI)]
        rw [heq, ih g]
      rw [h1, h2, expectProdOn_insert he]
      ring

/-- Double-expectation coordinate extraction for `e ∈ I ∧ e ∈ A` under independent `I ~ u, A ~ v`. -/
lemma expectProd_double_cond {n : ℕ} (u v : Fin n → ℝ) (e : Fin n)
    (h : Finset (Fin n) → Finset (Fin n) → ℝ) :
    expectProd u (fun I => expectProd v (fun A =>
      (if e ∈ I ∧ e ∈ A then (1 : ℝ) else 0) * h I A)) =
    u e * v e * expectProdOn (Finset.univ.erase e) u (fun I' =>
      expectProdOn (Finset.univ.erase e) v (fun A' => h (insert e I') (insert e A'))) := by
  rw [← expectProdOn_univ]
  have hins : insert e (Finset.univ.erase e) = Finset.univ := Finset.insert_erase (Finset.mem_univ e)
  have hnot : e ∉ Finset.univ.erase e := Finset.notMem_erase e Finset.univ
  conv_lhs => rw [← hins, expectProdOn_insert hnot]
  have hzeroI : expectProdOn (Finset.univ.erase e) u (fun I' =>
      expectProd v (fun A => (if e ∈ I' ∧ e ∈ A then (1 : ℝ) else 0) * h I' A)) = 0 := by
    unfold expectProdOn
    refine Finset.sum_eq_zero fun I' hI' => ?_
    have heI' : e ∉ I' := fun hmem => hnot (Finset.mem_powerset.mp hI' hmem)
    have h0 : expectProd v (fun A => (if e ∈ I' ∧ e ∈ A then (1 : ℝ) else 0) * h I' A) = 0 := by
      unfold expectProd
      exact Finset.sum_eq_zero fun A _ => by simp [heI']
    dsimp only
    rw [h0, zero_mul]
  rw [hzeroI, mul_zero, add_zero]
  have hinner : ∀ I' : Finset (Fin n),
      expectProd v (fun A => (if e ∈ insert e I' ∧ e ∈ A then (1 : ℝ) else 0) * h (insert e I') A) =
      v e * expectProdOn (Finset.univ.erase e) v (fun A' => h (insert e I') (insert e A')) := by
    intro I'
    rw [← expectProdOn_univ, ← hins, expectProdOn_insert hnot]
    have hzeroA : expectProdOn (Finset.univ.erase e) v (fun A' =>
        (if e ∈ insert e I' ∧ e ∈ A' then (1 : ℝ) else 0) * h (insert e I') A') = 0 := by
      unfold expectProdOn
      refine Finset.sum_eq_zero fun A' hA' => ?_
      have heA' : e ∉ A' := fun hmem => hnot (Finset.mem_powerset.mp hA' hmem)
      simp [heA']
    rw [hzeroA, mul_zero, add_zero]
    congr 1
    unfold expectProdOn
    rw [Finset.erase_insert hnot]
    refine Finset.sum_congr rfl fun A' _ => by simp
  simp_rw [hinner]
  rw [expectProdOn_const_mul]
  ring

/-- Randomized expected reward of GN '13 Algorithm 3.1 combining an outer CRS `πOut` (on `I ~ b·y`)
with an inner ordered permutation mixture `μIn` via `nonAdapOrderTree`. -/
def alg31ExpectReward {n kOut kIn : ℕ} (inst : OuterInnerProbingInst n kOut kIn)
    (y : Fin n → ℝ) (b : ℝ) (πOut : CRScheme inst.OuterIndep) (μIn : OrderedPermMix n) : ℝ :=
  expectProd (fun j => b * y j) fun I =>
    ((πOut.dist I).map fun qP =>
      qP.1 * (μIn.entries.map fun mσ =>
        mσ.1 * inst.expectReward (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2))).sum).sum

/-- Helper: linearity of `List.sum` over weighted products. -/
private lemma list_map_mul_sum {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Helper: convex combination averaging over a weighted list of reals. -/
private lemma exists_mem_ge_of_convex_list {α : Type*} (l : List (ℝ × α)) (val : α → ℝ) (M : ℝ)
    (hnn : ∀ e ∈ l, 0 ≤ e.1) (hsum : (l.map Prod.fst).sum = 1)
    (hle : M ≤ (l.map fun e => e.1 * val e.2).sum) :
    ∃ e ∈ l, M ≤ val e.2 := by
  by_contra h
  push Not at h
  have hlt : (l.map fun e => e.1 * val e.2).sum < M := by
    have haux : ∀ ts : List (ℝ × α),
        (∀ e ∈ ts, 0 ≤ e.1) → (∀ e ∈ ts, val e.2 < M) →
        0 < (ts.map Prod.fst).sum →
        (ts.map fun e => e.1 * val e.2).sum < (ts.map Prod.fst).sum * M := by
      intro ts
      induction ts with
      | nil => intro _ _ hpos; simp at hpos
      | cons a as ih =>
          intro h1 h2 hpos
          simp only [List.map_cons, List.sum_cons] at hpos ⊢
          have ha0 : 0 ≤ a.1 := h1 a (List.mem_cons_self ..)
          have ha_lt : val a.2 < M := h2 a (List.mem_cons_self ..)
          have has0 : ∀ e ∈ as, 0 ≤ e.1 := fun e he => h1 e (List.mem_cons_of_mem _ he)
          have has_lt : ∀ e ∈ as, val e.2 < M := fun e he => h2 e (List.mem_cons_of_mem _ he)
          have hsum_as_nn : 0 ≤ (as.map Prod.fst).sum :=
            List.sum_nonneg fun r hr => by
              rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
              exact has0 e he
          have hrest_le : (as.map fun e => e.1 * val e.2).sum ≤ (as.map Prod.fst).sum * M := by
            have hle_gen : ∀ (ts' : List (ℝ × α)),
                (∀ e ∈ ts', 0 ≤ e.1) → (∀ e ∈ ts', val e.2 < M) →
                (ts'.map fun e => e.1 * val e.2).sum ≤ (ts'.map Prod.fst).sum * M := by
              intro ts'
              induction ts' with
              | nil => intro _ _; simp
              | cons b bs ihb =>
                  intro hb1 hb2
                  simp only [List.map_cons, List.sum_cons]
                  have hb0 := hb1 b (List.mem_cons_self ..)
                  have hblt := hb2 b (List.mem_cons_self ..)
                  have h1' := mul_le_mul_of_nonneg_left hblt.le hb0
                  have h2' := ihb (fun e he => hb1 e (List.mem_cons_of_mem _ he))
                    (fun e he => hb2 e (List.mem_cons_of_mem _ he))
                  linarith
            exact hle_gen as has0 has_lt
          by_cases ha_pos : 0 < a.1
          · have h1' := mul_lt_mul_of_pos_left ha_lt ha_pos
            linarith
          · have ha_zero : a.1 = 0 := le_antisymm (not_lt.mp ha_pos) ha0
            have hsum_as_pos : 0 < (as.map Prod.fst).sum := by linarith
            have hih := ih has0 has_lt hsum_as_pos
            rw [ha_zero]; linarith
    have hres := haux l hnn h (by linarith)
    rw [hsum, one_mul] at hres
    exact hres
  linarith

/-- **GN '13 Lemma 3.5 & Theorem 3.4 (`gn13_outer_inner_crs_composition`):**
Given any LP-feasible `y`, `0 ≤ b ≤ 1`, an outer CRS `πOut` achieving conditional acceptance
`≥ cOut` on `b · y`, and an inner ordered permutation mixture `μIn` whose `interGreedy` CRS
achieves conditional acceptance `≥ cIn` on `b · (p ⊙ y)`:
1. Randomized Algorithm 3.1 achieves expected reward `≥ b * (cOut + cIn - 1) * lpObj inst y`;
2. There exists a single deterministic outer-feasible set `P*` and permutation `σ*` whose
   valid non-adaptive probing tree `nonAdapOrderTree inst P* (List.ofFn σ*)` achieves expected
   reward `≥ b * (cOut + cIn - 1) * lpObj inst y`. -/
theorem gn13_outer_inner_crs_composition {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn)
    {y : Fin n → ℝ} (hy : inst.ProbingLPFeasible y)
    {b cOut cIn : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (πOut : CRScheme inst.OuterIndep)
    (hOut : ∀ e : Fin n, 0 < y e → cOut ≤ πOut.condAcceptProb (fun j => b * y j) e)
    (μIn : OrderedPermMix n)
    (hIn : ∀ e : Fin n, 0 < inst.p e * y e →
      cIn ≤ (μIn.toInterCRS inst.Min).condAcceptProb (fun j => b * (inst.p j * y j)) e) :
    b * (cOut + cIn - 1) * inst.lpObj y ≤ alg31ExpectReward inst y b πOut μIn ∧
    ∃ (P : Finset (Fin n)) (σ : Equiv.Perm (Fin n)),
      inst.OuterIndep P ∧
      (nonAdapOrderTree inst P (List.ofFn σ)).Valid inst ∅ ∅ ∧
      b * (cOut + cIn - 1) * inst.lpObj y ≤
        inst.expectReward (nonAdapOrderTree inst P (List.ofFn σ)) := by
  have hp0 : ∀ i, 0 ≤ inst.p i := fun i => (inst.p_bounds i).1
  have hp1 : ∀ i, inst.p i ≤ 1 := fun i => (inst.p_bounds i).2
  have hby0 : ∀ i, 0 ≤ b * y i := fun i => mul_nonneg hb0 (hy.1 i).1
  have hby1 : ∀ i, b * y i ≤ 1 := fun i =>
    mul_le_of_le_one_left (hy.1 i).1 hb1 |>.trans (hy.1 i).2
  -- Step 1: Pointwise Dominance bound on each `(I, A)` realization.
  have hdom_pt : ∀ (I A : Finset (Fin n)),
      ∑ e : Fin n,
        inst.w e * ((if e ∈ I ∧ e ∈ A then (1 : ℝ) else 0) *
          (πOut.acceptCond I e * (μIn.toInterCRS inst.Min).acceptCond (I ∩ A) e)) ≤
      ((πOut.dist I).map fun qP =>
        qP.1 * (μIn.entries.map fun mσ =>
          mσ.1 * ∑ e ∈ (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2)).selectedSet A,
            inst.w e).sum).sum := by
    intro I A
    -- Rewrite LHS as a nested sum over `(qP ∈ πOut.dist I)` and `(mσ ∈ μIn.entries)`.
    have hprod_expand : ∀ e : Fin n,
        (if e ∈ I ∧ e ∈ A then (1 : ℝ) else 0) *
          (πOut.acceptCond I e * (μIn.toInterCRS inst.Min).acceptCond (I ∩ A) e) =
        ((πOut.dist I).map fun qP =>
          qP.1 * (μIn.entries.map fun mσ =>
            mσ.1 * (if e ∈ qP.2 ∧ e ∈ A ∧ e ∈ interGreedy inst.Min (List.ofFn mσ.2) (I ∩ A)
              then (1 : ℝ) else 0)).sum).sum := by
      intro e
      rw [μIn.toInterCRS_acceptCond inst.Min (I ∩ A) e]
      unfold CRScheme.acceptCond
      have hdist_sub : ∀ qP ∈ πOut.dist I, qP.2 ⊆ I := fun qP hq => πOut.subset_active I qP hq
      -- Induct on `l = πOut.dist I`.
      have haux : ∀ (l : List (ℝ × Finset (Fin n))),
          (∀ qP ∈ l, qP.2 ⊆ I) →
          (if e ∈ I ∧ e ∈ A then (1 : ℝ) else 0) *
            ((l.map fun q => if e ∈ q.2 then q.1 else 0).sum *
              (μIn.entries.map fun mσ =>
                mσ.1 * if e ∈ interGreedy inst.Min (List.ofFn mσ.2) (I ∩ A) then 1 else 0).sum) =
          (l.map fun qP =>
            qP.1 * (μIn.entries.map fun mσ =>
              mσ.1 * if e ∈ qP.2 ∧ e ∈ A ∧ e ∈ interGreedy inst.Min (List.ofFn mσ.2) (I ∩ A)
                then 1 else 0).sum).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons qP rest ih =>
            have hqsub : qP.2 ⊆ I := hl qP (List.mem_cons_self ..)
            simp only [List.map_cons, List.sum_cons]
            rw [← ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
            have hhead :
                (if e ∈ I ∧ e ∈ A then (1 : ℝ) else 0) *
                  ((if e ∈ qP.2 then qP.1 else 0) *
                    (μIn.entries.map fun mσ =>
                      mσ.1 * if e ∈ interGreedy inst.Min (List.ofFn mσ.2) (I ∩ A)
                        then 1 else 0).sum) =
                qP.1 * (μIn.entries.map fun mσ =>
                  mσ.1 * if e ∈ qP.2 ∧ e ∈ A ∧ e ∈ interGreedy inst.Min (List.ofFn mσ.2) (I ∩ A)
                    then 1 else 0).sum := by
              by_cases heq : e ∈ qP.2
              · have heI : e ∈ I := hqsub heq
                by_cases heA : e ∈ A
                · simp only [heI, heA, heq, true_and, and_self, ↓reduceIte, one_mul]
                · simp only [heI, heA, heq, and_false, false_and, ↓reduceIte, zero_mul, mul_zero]
                  have h0 : (μIn.entries.map fun _ => (0 : ℝ)).sum = 0 := by
                    induction μIn.entries <;> simp [*]
                  rw [h0, mul_zero]
              · simp only [heq, false_and, ↓reduceIte, zero_mul, mul_zero]
                have h0 : (μIn.entries.map fun _ => (0 : ℝ)).sum = 0 := by
                  induction μIn.entries <;> simp [*]
                rw [h0, mul_zero]
            linarith
      exact haux (πOut.dist I) hdist_sub
    -- Swap the finite `Fin n` sum inside the two list sums and apply Dominance Lemma!
    have hswap :
        ∀ (l1 : List (ℝ × Finset (Fin n))) (l2 : List (ℝ × Equiv.Perm (Fin n)))
          (F : Finset (Fin n) → Equiv.Perm (Fin n) → Fin n → ℝ),
        ∑ e : Fin n, inst.w e *
          (l1.map fun qP => qP.1 * (l2.map fun mσ => mσ.1 * F qP.2 mσ.2 e).sum).sum =
        (l1.map fun qP => qP.1 * (l2.map fun mσ =>
          mσ.1 * ∑ e : Fin n, inst.w e * F qP.2 mσ.2 e).sum).sum := by
      intro l1 l2 F
      induction l1 with
      | nil => simp
      | cons qP rest ih1 =>
          simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
          rw [ih1]
          congr 1
          clear ih1 rest
          induction l2 with
          | nil => simp
          | cons mσ ms ih2 =>
              simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
              rw [ih2]
              congr 1
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => by ring
    simp_rw [hprod_expand]
    rw [hswap (πOut.dist I) μIn.entries
      (fun P σ e => if e ∈ P ∧ e ∈ A ∧ e ∈ interGreedy inst.Min (List.ofFn σ) (I ∩ A) then 1 else 0)]
    -- Compare term by term using Dominance Lemma!
    have hlist_le : ∀ (l1 : List (ℝ × Finset (Fin n))),
        (∀ qP ∈ l1, 0 ≤ qP.1 ∧ qP.2 ⊆ I) →
        (l1.map fun qP => qP.1 * (μIn.entries.map fun mσ =>
          mσ.1 * ∑ e : Fin n, inst.w e *
            if e ∈ qP.2 ∧ e ∈ A ∧ e ∈ interGreedy inst.Min (List.ofFn mσ.2) (I ∩ A)
              then (1 : ℝ) else 0).sum).sum ≤
        (l1.map fun qP => qP.1 * (μIn.entries.map fun mσ =>
          mσ.1 * ∑ e ∈ (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2)).selectedSet A,
            inst.w e).sum).sum := by
      intro l1 hl1
      induction l1 with
      | nil => simp
      | cons qP rest ih1 =>
          rcases hl1 qP (List.mem_cons_self ..) with ⟨hqnn, hqsub⟩
          simp only [List.map_cons, List.sum_cons]
          refine add_le_add ?_ (ih1 fun q hq => hl1 q (List.mem_cons_of_mem _ hq))
          refine mul_le_mul_of_nonneg_left ?_ hqnn
          have hinner_le : ∀ (l2 : List (ℝ × Equiv.Perm (Fin n))),
              (∀ mσ ∈ l2, 0 ≤ mσ.1) →
              (l2.map fun mσ => mσ.1 * ∑ e : Fin n, inst.w e *
                if e ∈ qP.2 ∧ e ∈ A ∧ e ∈ interGreedy inst.Min (List.ofFn mσ.2) (I ∩ A)
                  then (1 : ℝ) else 0).sum ≤
              (l2.map fun mσ => mσ.1 *
                ∑ e ∈ (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2)).selectedSet A,
                  inst.w e).sum := by
            intro l2 hl2
            induction l2 with
            | nil => simp
            | cons mσ ms ih2 =>
                have hmnn := hl2 mσ (List.mem_cons_self ..)
                simp only [List.map_cons, List.sum_cons]
                refine add_le_add ?_ (ih2 fun m hm => hl2 m (List.mem_cons_of_mem _ hm))
                refine mul_le_mul_of_nonneg_left ?_ hmnn
                rw [nonAdapOrderTree_selectedSet]
                rw [show (∑ e : Fin n, inst.w e *
                    if e ∈ qP.2 ∧ e ∈ A ∧ e ∈ interGreedy inst.Min (List.ofFn mσ.2) (I ∩ A)
                      then (1 : ℝ) else 0) =
                  ∑ e : Fin n,
                    if e ∈ qP.2 ∧ e ∈ A ∧ e ∈ interGreedy inst.Min (List.ofFn mσ.2) (I ∩ A)
                      then inst.w e else 0 by
                  refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring]
                rw [← Finset.sum_filter]
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => inst.w_nonneg e)
                intro e he
                rcases (Finset.mem_filter.mp he).2 with ⟨heP, heA, heIG⟩
                exact interGreedy_subset_kMatroidGreedy inst.Min
                  (List.nodup_ofFn.mpr mσ.2.injective)
                  (Finset.inter_subset_inter_right hqsub)
                  (Finset.mem_inter.mpr ⟨heP, heA⟩) heIG
          exact hinner_le μIn.entries μIn.nonneg
    exact hlist_le (πOut.dist I) fun qP hq => ⟨πOut.nonneg I qP hq, πOut.subset_active I qP hq⟩
  -- Step 2: Take expectation over independent `I ~ b·y` and `A ~ p`.
  have halg_eq : alg31ExpectReward inst y b πOut μIn =
      expectProd (fun j => b * y j) fun I =>
        expectProd inst.p fun A =>
          ((πOut.dist I).map fun qP =>
            qP.1 * (μIn.entries.map fun mσ =>
              mσ.1 * ∑ e ∈ (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2)).selectedSet A,
                inst.w e).sum).sum := by
    unfold alg31ExpectReward
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    have hcomm_list : ∀ (l1 : List (ℝ × Finset (Fin n))) (l2 : List (ℝ × Equiv.Perm (Fin n))),
        (l1.map fun qP => qP.1 * (l2.map fun mσ =>
          mσ.1 * inst.expectReward (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2))).sum).sum =
        expectProd inst.p fun A =>
          (l1.map fun qP => qP.1 * (l2.map fun mσ =>
            mσ.1 * ∑ e ∈ (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2)).selectedSet A,
              inst.w e).sum).sum := by
      intro l1 l2
      induction l1 with
      | nil => simp [expectProd]
      | cons qP rest ih1 =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih1]
          have hadd : expectProd inst.p (fun A =>
              qP.1 * (l2.map fun mσ => mσ.1 *
                ∑ e ∈ (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2)).selectedSet A, inst.w e).sum +
              (rest.map fun qP' => qP'.1 * (l2.map fun mσ => mσ.1 *
                ∑ e ∈ (nonAdapOrderTree inst qP'.2 (List.ofFn mσ.2)).selectedSet A, inst.w e).sum).sum) =
              expectProd inst.p (fun A =>
                qP.1 * (l2.map fun mσ => mσ.1 *
                  ∑ e ∈ (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2)).selectedSet A, inst.w e).sum) +
              expectProd inst.p (fun A =>
                (rest.map fun qP' => qP'.1 * (l2.map fun mσ => mσ.1 *
                  ∑ e ∈ (nonAdapOrderTree inst qP'.2 (List.ofFn mσ.2)).selectedSet A,
                    inst.w e).sum).sum) := by
            rw [← expectProdOn_univ, ← expectProdOn_univ, ← expectProdOn_univ, expectProdOn_add]
          rw [hadd]
          congr 1
          clear ih1 rest hadd
          induction l2 with
          | nil => simp [expectProd]
          | cons mσ ms ih2 =>
              simp only [List.map_cons, List.sum_cons, mul_add]
              rw [ih2]
              have hadd2 : expectProd inst.p (fun A =>
                  qP.1 * (mσ.1 * ∑ e ∈ (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2)).selectedSet A,
                    inst.w e) +
                  qP.1 * (ms.map fun mσ' => mσ'.1 *
                    ∑ e ∈ (nonAdapOrderTree inst qP.2 (List.ofFn mσ'.2)).selectedSet A,
                      inst.w e).sum) =
                  expectProd inst.p (fun A =>
                    qP.1 * (mσ.1 * ∑ e ∈ (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2)).selectedSet A,
                      inst.w e)) +
                  expectProd inst.p (fun A =>
                    qP.1 * (ms.map fun mσ' => mσ'.1 *
                      ∑ e ∈ (nonAdapOrderTree inst qP.2 (List.ofFn mσ'.2)).selectedSet A,
                        inst.w e).sum) := by
                rw [← expectProdOn_univ, ← expectProdOn_univ, ← expectProdOn_univ, expectProdOn_add]
              rw [hadd2]
              congr 1
              unfold OuterInnerProbingInst.expectReward expectProd
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun A _ => by ring
    exact hcomm_list (πOut.dist I) μIn.entries
  -- Step 3: Per-element union bound `a * d ≥ a + d - 1` conditioned on `e ∈ I ∧ e ∈ A`.
  have hper_elem : ∀ e : Fin n,
      b * (cOut + cIn - 1) * (inst.p e * y e) ≤
      expectProd (fun j => b * y j) fun I =>
        expectProd inst.p fun A =>
          (if e ∈ I ∧ e ∈ A then (1 : ℝ) else 0) *
            (πOut.acceptCond I e * (μIn.toInterCRS inst.Min).acceptCond (I ∩ A) e) := by
    intro e
    rw [expectProd_double_cond (fun j => b * y j) inst.p e
      (fun I A => πOut.acceptCond I e * (μIn.toInterCRS inst.Min).acceptCond (I ∩ A) e)]
    by_cases hpy_pos : 0 < inst.p e * y e
    · have hy_pos : 0 < y e := by
        by_contra hle; push Not at hle
        have h0 : y e = 0 := le_antisymm hle (hy.1 e).1
        rw [h0, mul_zero] at hpy_pos; exact lt_irrefl 0 hpy_pos
      have hU_by0 : ∀ j ∈ Finset.univ.erase e, 0 ≤ b * y j := fun j _ => hby0 j
      have hU_by1 : ∀ j ∈ Finset.univ.erase e, b * y j ≤ 1 := fun j _ => hby1 j
      have hU_p0 : ∀ j ∈ Finset.univ.erase e, 0 ≤ inst.p j := fun j _ => hp0 j
      have hU_p1 : ∀ j ∈ Finset.univ.erase e, inst.p j ≤ 1 := fun j _ => hp1 j
      have hpt_union : ∀ I' A' : Finset (Fin n),
          πOut.acceptCond (insert e I') e +
            (μIn.toInterCRS inst.Min).acceptCond (insert e (I' ∩ A')) e - 1 ≤
          πOut.acceptCond (insert e I') e *
            (μIn.toInterCRS inst.Min).acceptCond (insert e I' ∩ insert e A') e := by
        intro I' A'
        rw [finset_insert_inter_insert]
        have ha := πOut.acceptCond_bounds (insert e I') e
        have hd := (μIn.toInterCRS inst.Min).acceptCond_bounds (insert e (I' ∩ A')) e
        nlinarith
      have hexp_ge :
          πOut.condAcceptProb (fun j => b * y j) e +
            (μIn.toInterCRS inst.Min).condAcceptProb (fun j => b * (inst.p j * y j)) e - 1 ≤
          expectProdOn (Finset.univ.erase e) (fun j => b * y j) (fun I' =>
            expectProdOn (Finset.univ.erase e) inst.p (fun A' =>
              πOut.acceptCond (insert e I') e *
                (μIn.toInterCRS inst.Min).acceptCond (insert e I' ∩ insert e A') e)) := by
        have h1 :
            expectProdOn (Finset.univ.erase e) (fun j => b * y j) (fun I' =>
              expectProdOn (Finset.univ.erase e) inst.p (fun A' =>
                πOut.acceptCond (insert e I') e +
                  (μIn.toInterCRS inst.Min).acceptCond (insert e (I' ∩ A')) e - 1)) ≤
            expectProdOn (Finset.univ.erase e) (fun j => b * y j) (fun I' =>
              expectProdOn (Finset.univ.erase e) inst.p (fun A' =>
                πOut.acceptCond (insert e I') e *
                  (μIn.toInterCRS inst.Min).acceptCond (insert e I' ∩ insert e A') e)) :=
          expectProdOn_mono hU_by0 hU_by1 fun I' _ =>
            expectProdOn_mono hU_p0 hU_p1 fun A' _ => hpt_union I' A'
        have hdecomp :
            expectProdOn (Finset.univ.erase e) (fun j => b * y j) (fun I' =>
              expectProdOn (Finset.univ.erase e) inst.p (fun A' =>
                πOut.acceptCond (insert e I') e +
                  (μIn.toInterCRS inst.Min).acceptCond (insert e (I' ∩ A')) e - 1)) =
            πOut.condAcceptProb (fun j => b * y j) e +
              (μIn.toInterCRS inst.Min).condAcceptProb (fun j => b * (inst.p j * y j)) e - 1 := by
          have hsub_add : ∀ I' : Finset (Fin n),
              expectProdOn (Finset.univ.erase e) inst.p (fun A' =>
                πOut.acceptCond (insert e I') e +
                  (μIn.toInterCRS inst.Min).acceptCond (insert e (I' ∩ A')) e - 1) =
              (πOut.acceptCond (insert e I') e - 1) +
                expectProdOn (Finset.univ.erase e) inst.p (fun A' =>
                  (μIn.toInterCRS inst.Min).acceptCond (insert e (I' ∩ A')) e) := by
            intro I'
            have hrew : (fun A' =>
                πOut.acceptCond (insert e I') e +
                  (μIn.toInterCRS inst.Min).acceptCond (insert e (I' ∩ A')) e - 1) =
                (fun A' => (πOut.acceptCond (insert e I') e - 1) * 1 +
                  (μIn.toInterCRS inst.Min).acceptCond (insert e (I' ∩ A')) e) := by
              funext A'; ring
            rw [hrew, expectProdOn_add, expectProdOn_const_mul, expectProdOn_one, mul_one]
          simp_rw [hsub_add]
          rw [expectProdOn_add]
          have hfirst :
              expectProdOn (Finset.univ.erase e) (fun j => b * y j)
                (fun I' => πOut.acceptCond (insert e I') e - 1) =
              πOut.condAcceptProb (fun j => b * y j) e - 1 := by
            have hrew : (fun I' => πOut.acceptCond (insert e I') e - 1) =
                (fun I' => πOut.acceptCond (insert e I') e + (-1 : ℝ) * 1) := by
              funext I'; ring
            rw [hrew, expectProdOn_add, expectProdOn_const_mul, expectProdOn_one]
            unfold CRScheme.condAcceptProb
            ring
          have hsecond :
              expectProdOn (Finset.univ.erase e) (fun j => b * y j) (fun I' =>
                expectProdOn (Finset.univ.erase e) inst.p (fun A' =>
                  (μIn.toInterCRS inst.Min).acceptCond (insert e (I' ∩ A')) e)) =
              (μIn.toInterCRS inst.Min).condAcceptProb (fun j => b * (inst.p j * y j)) e := by
            rw [expectProdOn_inter (Finset.univ.erase e) (fun j => b * y j) inst.p
              (fun S' => (μIn.toInterCRS inst.Min).acceptCond (insert e S') e)]
            unfold CRScheme.condAcceptProb
            have hfun : (fun j => b * y j * inst.p j) = fun j => b * (inst.p j * y j) := by
              funext j; ring
            rw [hfun]
          rw [hfirst, hsecond]
          ring
        linarith
      have hc_ge : cOut + cIn - 1 ≤
          expectProdOn (Finset.univ.erase e) (fun j => b * y j) (fun I' =>
            expectProdOn (Finset.univ.erase e) inst.p (fun A' =>
              πOut.acceptCond (insert e I') e *
                (μIn.toInterCRS inst.Min).acceptCond (insert e I' ∩ insert e A') e)) :=
        le_trans (by linarith [hOut e hy_pos, hIn e hpy_pos]) hexp_ge
      have hcoeff_nn : 0 ≤ b * y e * inst.p e :=
        mul_nonneg (hby0 e) (hp0 e)
      have hmul := mul_le_mul_of_nonneg_left hc_ge hcoeff_nn
      linarith [show b * (cOut + cIn - 1) * (inst.p e * y e) =
          b * y e * inst.p e * (cOut + cIn - 1) by ring]
    · push Not at hpy_pos
      have h0 : inst.p e * y e = 0 := le_antisymm hpy_pos (mul_nonneg (hp0 e) (hy.1 e).1)
      have h0' : b * y e * inst.p e = 0 := by nlinarith
      rw [h0, mul_zero, h0', zero_mul]
  -- Step 4: Sum over `e : Fin n` weighted by `inst.w e ≥ 0`.
  have hrand : b * (cOut + cIn - 1) * inst.lpObj y ≤ alg31ExpectReward inst y b πOut μIn := by
    rw [halg_eq]
    calc b * (cOut + cIn - 1) * inst.lpObj y
        = ∑ e : Fin n, inst.w e * (b * (cOut + cIn - 1) * (inst.p e * y e)) := by
          unfold OuterInnerProbingInst.lpObj
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
      _ ≤ ∑ e : Fin n, inst.w e *
            expectProd (fun j => b * y j) (fun I =>
              expectProd inst.p (fun A =>
                (if e ∈ I ∧ e ∈ A then (1 : ℝ) else 0) *
                  (πOut.acceptCond I e * (μIn.toInterCRS inst.Min).acceptCond (I ∩ A) e))) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hper_elem e) (inst.w_nonneg e)
      _ = expectProd (fun j => b * y j) (fun I =>
            expectProd inst.p (fun A =>
              ∑ e : Fin n, inst.w e *
                ((if e ∈ I ∧ e ∈ A then (1 : ℝ) else 0) *
                  (πOut.acceptCond I e * (μIn.toInterCRS inst.Min).acceptCond (I ∩ A) e)))) := by
          unfold expectProd
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.sum_mul]
          refine (Finset.sum_congr rfl fun e _ => by
            rw [← mul_assoc, Finset.mul_sum]).trans ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun e _ => by ring
      _ ≤ expectProd (fun j => b * y j) (fun I =>
            expectProd inst.p (fun A =>
              ((πOut.dist I).map fun qP =>
                qP.1 * (μIn.entries.map fun mσ =>
                  mσ.1 * ∑ e ∈ (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2)).selectedSet A,
                    inst.w e).sum).sum)) :=
          expectProd_mono hby0 hby1 fun I => expectProd_mono hp0 hp1 fun A => hdom_pt I A
  -- Step 5: Derandomize by finite averaging over `I`, `πOut.dist I`, and `μIn.entries`.
  have hdet : ∃ (P : Finset (Fin n)) (σ : Equiv.Perm (Fin n)),
      inst.OuterIndep P ∧
      (nonAdapOrderTree inst P (List.ofFn σ)).Valid inst ∅ ∅ ∧
      b * (cOut + cIn - 1) * inst.lpObj y ≤
        inst.expectReward (nonAdapOrderTree inst P (List.ofFn σ)) := by
    let Mval : ℝ := b * (cOut + cIn - 1) * inst.lpObj y
    let Ilist : List (ℝ × Finset (Fin n)) :=
      (Finset.univ : Finset (Finset (Fin n))).toList.map fun I => (prodWeight (fun j => b * y j) I, I)
    have hI_nn : ∀ e ∈ Ilist, 0 ≤ e.1 := fun e he => by
      rcases List.mem_map.mp he with ⟨I, _, rfl⟩
      exact prodWeight_nonneg hby0 hby1 I
    have hI_sum : (Ilist.map Prod.fst).sum = 1 := by
      rw [List.map_map]
      change ((Finset.univ : Finset (Finset (Fin n))).toList.map
        (prodWeight (fun j => b * y j))).sum = 1
      rw [toList_map_sum_eq, prodWeight_sum_one]
    have hI_le : Mval ≤ (Ilist.map fun e => e.1 *
        ((πOut.dist e.2).map fun qP =>
          qP.1 * (μIn.entries.map fun mσ =>
            mσ.1 * inst.expectReward (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2))).sum).sum).sum := by
      rw [List.map_map]
      change Mval ≤ ((Finset.univ : Finset (Finset (Fin n))).toList.map fun I =>
        prodWeight (fun j => b * y j) I * ((πOut.dist I).map fun qP =>
          qP.1 * (μIn.entries.map fun mσ =>
            mσ.1 * inst.expectReward (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2))).sum).sum).sum
      rw [toList_map_sum_eq]
      have hcomm : ∑ I : Finset (Fin n), prodWeight (fun j => b * y j) I *
          ((πOut.dist I).map fun qP => qP.1 * (μIn.entries.map fun mσ =>
            mσ.1 * inst.expectReward (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2))).sum).sum =
          alg31ExpectReward inst y b πOut μIn := by
        unfold alg31ExpectReward expectProd
        refine Finset.sum_congr rfl fun I _ => mul_comm _ _
      rw [hcomm]
      exact hrand
    let valI : Finset (Fin n) → ℝ := fun I =>
      ((πOut.dist I).map fun qP => qP.1 * (μIn.entries.map fun mσ =>
        mσ.1 * inst.expectReward (nonAdapOrderTree inst qP.2 (List.ofFn mσ.2))).sum).sum
    obtain ⟨⟨_, Istar⟩, _, hIstar⟩ := exists_mem_ge_of_convex_list Ilist valI Mval hI_nn hI_sum hI_le
    let valP : Finset (Fin n) → ℝ := fun P =>
      (μIn.entries.map fun mσ =>
        mσ.1 * inst.expectReward (nonAdapOrderTree inst P (List.ofFn mσ.2))).sum
    obtain ⟨⟨_, Pstar⟩, hPmem, hPstar⟩ := exists_mem_ge_of_convex_list (πOut.dist Istar) valP Mval
      (πOut.nonneg Istar) (πOut.sum_one Istar) hIstar
    let valS : Equiv.Perm (Fin n) → ℝ := fun σ =>
      inst.expectReward (nonAdapOrderTree inst Pstar (List.ofFn σ))
    obtain ⟨⟨_, σstar⟩, _, hσstar⟩ := exists_mem_ge_of_convex_list μIn.entries valS Mval
      μIn.nonneg μIn.sum_one hPstar
    have hPfeas : inst.OuterIndep Pstar := πOut.feasible Istar _ hPmem
    exact ⟨Pstar, σstar, hPfeas,
      nonAdapOrderTree_valid inst hPfeas (List.nodup_ofFn.mpr σstar.injective), hσstar⟩
  exact ⟨hrand, hdet⟩

/-- Existence of an outer monotone `(b, 1 - kOut * b / 2)`-CRS for `kOut` matroids on a fixed
`y ∈ ⋂_m P(Mout m)`, constructed via `cvz14_matroid_monotone_crs_exists`, `composeCRS`, and
`harris_fkg_antitone_prod` from `PNP.ContentionResolutionSubmodularCore`. -/
theorem outer_k_matroid_crs_exists {n kOut : ℕ} (M : Fin kOut → FinMatroid n)
    {y : Fin n → ℝ} (hy01 : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (hy : ∀ m : Fin kOut, InMatroidPolytope (M m) y)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ∃ πOut : CRScheme (fun I => ∀ m : Fin kOut, (M m).IsIndep I),
      IsMonotoneCRS πOut ∧
      ∀ e : Fin n, 0 < y e →
        1 - (kOut : ℝ) * b / 2 ≤ πOut.condAcceptProb (fun j => b * y j) e := by
  have hdown : ∀ m : Fin kOut, IsDownClosedFamily (M m).IsIndep := fun m =>
    ⟨matroidIndepEmpty (M m), fun _ _ hsub h => matroidIndepSubset (M m) hsub h⟩
  have hex : ∀ m : Fin kOut, ∃ π : CRScheme (M m).IsIndep,
      IsMonotoneCRS π ∧
      ∀ e : Fin n, 0 < y e →
        (1 - Real.exp (-b)) / b ≤ π.condAcceptProb (fun j => b * y j) e :=
    fun m => cvz14_matroid_monotone_crs_exists (M m) (hy m) hb0 hb1
  choose πm hmono hcond using hex
  let πOut := composeCRS kOut hdown πm
  refine ⟨πOut, composeCRS_isMonotone hdown πm hmono, fun e he => ?_⟩
  have hby0 : ∀ j ∈ Finset.univ.erase e, 0 ≤ b * y j := fun j _ => mul_nonneg hb0.le (hy01 j).1
  have hby1 : ∀ j ∈ Finset.univ.erase e, b * y j ≤ 1 := fun j _ =>
    mul_le_of_le_one_left (hy01 j).1 hb1 |>.trans (hy01 j).2
  unfold CRScheme.condAcceptProb
  have hrew : expectProdOn (Finset.univ.erase e) (fun j => b * y j)
      (fun R' => πOut.acceptCond (insert e R') e) =
      expectProdOn (Finset.univ.erase e) (fun j => b * y j)
        (fun R' => ∏ m : Fin kOut, (πm m).acceptCond (insert e R') e) := by
    unfold expectProdOn
    refine Finset.sum_congr rfl fun R' _ => ?_
    dsimp only
    rw [composeCRS_acceptCond kOut hdown πm (insert e R') e]
    simp only [Finset.mem_insert_self, ↓reduceIte]
  rw [hrew]
  have hfkg := harris_fkg_antitone_prod (Finset.univ.erase e) (fun j => b * y j) hby0 hby1 kOut
    (fun m R' => (πm m).acceptCond (insert e R') e)
    (fun m R' => ((πm m).acceptCond_bounds (insert e R') e).1)
    (fun m => (hmono m).acceptCond_antitone e)
  have hc_ge : 1 - b / 2 ≤ (1 - Real.exp (-b)) / b := by
    have hexp := exp_neg_le_one_sub_add_sq_div_two hb0.le
    rw [le_div_iff₀ hb0]
    nlinarith
  have hc_nn : 0 ≤ 1 - b / 2 := by linarith
  have hprod_ge : (1 - b / 2) ^ kOut ≤
      ∏ m : Fin kOut, expectProdOn (Finset.univ.erase e) (fun j => b * y j)
        (fun R' => (πm m).acceptCond (insert e R') e) := by
    calc (1 - b / 2) ^ kOut
        = ∏ _m : Fin kOut, (1 - b / 2) := by simp
      _ ≤ ∏ m : Fin kOut, expectProdOn (Finset.univ.erase e) (fun j => b * y j)
            (fun R' => (πm m).acceptCond (insert e R') e) :=
          Finset.prod_le_prod₀ (fun _ _ => hc_nn) fun m _ => hc_ge.trans (hcond m e he)
  have hbern := one_sub_mul_le_pow (α := b / 2) (by linarith) (by linarith) kOut
  have halg : 1 - (kOut : ℝ) * (b / 2) = 1 - (kOut : ℝ) * b / 2 := by ring
  linarith

/-- Unconstrained case (`kOut = 0, kIn = 0`): adaptive and non-adaptive optima coincide
(probing all elements in any order collects every active element). -/
theorem gn13_probing_unconstrained_gap_one {n : ℕ}
    (inst : OuterInnerProbingInst n 0 0) {T : ProbingTree n} (hv : T.Valid inst ∅ ∅) :
    ∃ (P : Finset (Fin n)) (σ : Equiv.Perm (Fin n)),
      inst.OuterIndep P ∧
      (nonAdapOrderTree inst P (List.ofFn σ)).Valid inst ∅ ∅ ∧
      inst.expectReward T ≤ inst.expectReward (nonAdapOrderTree inst P (List.ofFn σ)) := by
  obtain ⟨hfeas, hobj⟩ := inst.valid_probingTree_lp_feasible hv
  obtain ⟨πOut, _, hOut⟩ := outer_k_matroid_crs_exists inst.Mout hfeas.1 hfeas.2.1
    (b := 1) zero_lt_one le_rfl
  have hpy01 : ∀ e, 0 ≤ inst.p e * inst.probeProb T e ∧ inst.p e * inst.probeProb T e ≤ 1 :=
    fun e => ⟨mul_nonneg (inst.p_bounds e).1 (hfeas.1 e).1,
      mul_le_of_le_one_left (hfeas.1 e).1 (inst.p_bounds e).2 |>.trans (hfeas.1 e).2⟩
  obtain ⟨μIn, _, hIn, _⟩ := gn13_ordered_k_matroid_crs_exists inst.Min hpy01 hfeas.2.2
    (b := 1) zero_lt_one le_rfl
  obtain ⟨_, P, σ, hP, hV, hge⟩ := gn13_outer_inner_crs_composition inst hfeas zero_le_one le_rfl
    πOut hOut μIn hIn
  refine ⟨P, σ, hP, hV, ?_⟩
  rw [hobj]
  simpa using hge

/-- **Sharp `2 * (kOut + kIn)` Outer/Inner Probing Adaptivity Gap (`gn13_probing_adaptivity_gap_two_k`):**
For any `OuterInnerProbingInst n kOut kIn` with `0 < kOut + kIn` and any valid adaptive probing
tree `T`, there exists a deterministic valid non-adaptive probing tree `(P*, σ*)` satisfying
`expectReward T ≤ 2 * (kOut + kIn) * expectReward (nonAdapOrderTree inst P* (List.ofFn σ*))`. -/
theorem gn13_probing_adaptivity_gap_two_k {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) (hk : 0 < kOut + kIn)
    {T : ProbingTree n} (hv : T.Valid inst ∅ ∅) :
    ∃ (P : Finset (Fin n)) (σ : Equiv.Perm (Fin n)),
      inst.OuterIndep P ∧
      (nonAdapOrderTree inst P (List.ofFn σ)).Valid inst ∅ ∅ ∧
      inst.expectReward T ≤
        2 * ((kOut : ℝ) + (kIn : ℝ)) * inst.expectReward (nonAdapOrderTree inst P (List.ofFn σ)) := by
  obtain ⟨hfeas, hobj⟩ := inst.valid_probingTree_lp_feasible hv
  let K : ℝ := (kOut : ℝ) + (kIn : ℝ)
  have hK_ge1 : (1 : ℝ) ≤ K := by
    have : 1 ≤ kOut + kIn := hk
    dsimp only [K]; exact_mod_cast this
  have hK_pos : 0 < K := by linarith
  let b : ℝ := 1 / K
  have hb0 : 0 < b := div_pos zero_lt_one hK_pos
  have hb1 : b ≤ 1 := (div_le_one hK_pos).mpr hK_ge1
  obtain ⟨πOut, _, hOut⟩ := outer_k_matroid_crs_exists inst.Mout hfeas.1 hfeas.2.1 hb0 hb1
  have hpy01 : ∀ e, 0 ≤ inst.p e * inst.probeProb T e ∧ inst.p e * inst.probeProb T e ≤ 1 :=
    fun e => ⟨mul_nonneg (inst.p_bounds e).1 (hfeas.1 e).1,
      mul_le_of_le_one_left (hfeas.1 e).1 (inst.p_bounds e).2 |>.trans (hfeas.1 e).2⟩
  obtain ⟨μIn, _, hIn, _⟩ := gn13_ordered_k_matroid_crs_exists inst.Min hpy01 hfeas.2.2 hb0 hb1
  obtain ⟨_, P, σ, hP, hV, hge⟩ := gn13_outer_inner_crs_composition inst hfeas hb0.le hb1
    πOut hOut μIn hIn
  refine ⟨P, σ, hP, hV, ?_⟩
  have hfactor : b * ((1 - (kOut : ℝ) * b / 2) + (1 - (kIn : ℝ) * b / 2) - 1) = 1 / (2 * K) := by
    have hK_ne : ((kOut : ℝ) + (kIn : ℝ)) ≠ 0 := hK_pos.ne'
    dsimp only [b, K]
    field_simp [hK_ne]
    ring
  rw [hfactor] at hge
  rw [hobj]
  have hmul := mul_le_mul_of_nonneg_left hge (show 0 ≤ 2 * K by linarith)
  have hcancel : 2 * K * (1 / (2 * K) * inst.lpObj (inst.probeProb T)) =
      inst.lpObj (inst.probeProb T) := by
    field_simp [hK_pos.ne']
  linarith

/-- **Gupta–Nagarajan '13 Main Theorem (`gn13_probing_adaptivity_gap_four_k`):**
For any outer/inner stochastic probing instance over `kOut` outer matroids and `kIn` inner
matroids with `0 < kOut + kIn`, and any valid adaptive probing tree `T`, there exists a
deterministic valid non-adaptive probing tree `(P*, σ*)` achieving expected reward within
factor `4 * (kOut + kIn)` of `expectReward T`. -/
theorem gn13_probing_adaptivity_gap_four_k {n kOut kIn : ℕ}
    (inst : OuterInnerProbingInst n kOut kIn) (hk : 0 < kOut + kIn)
    {T : ProbingTree n} (hv : T.Valid inst ∅ ∅) :
    ∃ (P : Finset (Fin n)) (σ : Equiv.Perm (Fin n)),
      inst.OuterIndep P ∧
      (nonAdapOrderTree inst P (List.ofFn σ)).Valid inst ∅ ∅ ∧
      inst.expectReward T ≤
        4 * ((kOut : ℝ) + (kIn : ℝ)) * inst.expectReward (nonAdapOrderTree inst P (List.ofFn σ)) := by
  obtain ⟨P, σ, hP, hV, h2⟩ := gn13_probing_adaptivity_gap_two_k inst hk hv
  have hK_nn : 0 ≤ (kOut : ℝ) + (kIn : ℝ) := by positivity
  have hrew_nn : 0 ≤ inst.expectReward (nonAdapOrderTree inst P (List.ofFn σ)) := by
    unfold OuterInnerProbingInst.expectReward expectProd
    exact Finset.sum_nonneg fun A _ =>
      mul_nonneg (Finset.sum_nonneg fun e _ => inst.w_nonneg e)
        (prodWeight_nonneg (fun i => (inst.p_bounds i).1) (fun i => (inst.p_bounds i).2) A)
  refine ⟨P, σ, hP, hV, ?_⟩
  nlinarith

end CompositionAndAdaptivityGap

/-! ## Section 4: Strict Outer/Inner Probing Adaptivity-Gap Witness (`7/6 > 1`) -/

section Witness7Over6

/-- Uniform matroid `U_{2, 3}` on `Fin 3`: bases are all subsets of cardinality `2`. -/
def u23Matroid : FinMatroid 3 where
  rank := 2
  bases := {{0, 1}, {0, 2}, {1, 2}}
  nonempty := ⟨{0, 1}, by simp⟩
  homog B hB := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl <;> decide
  mconvex X hX Y hY i hiX hiY := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
      fin_cases i <;> simp at hiX hiY ⊢ <;> decide

/-- Rank-2 partition matroid on `Fin 3` with parts `{0, 1}` (capacity 1) and `{2}` (capacity 1):
bases are `{0, 2}` and `{1, 2}`. -/
def partMatroid01_2 : FinMatroid 3 where
  rank := 2
  bases := {{0, 2}, {1, 2}}
  nonempty := ⟨{0, 2}, by simp⟩
  homog B hB := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl <;> decide
  mconvex X hX Y hY i hiX hiY := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
      fin_cases i <;> simp at hiX hiY ⊢

/-- Explicit independence characterization for `u23Matroid`: `I` is independent iff `I.card ≤ 2`. -/
lemma u23Matroid_isIndep_iff (I : Finset (Fin 3)) :
    u23Matroid.IsIndep I ↔ I.card ≤ 2 := by
  constructor
  · rintro ⟨B, hB, hIB⟩
    have hBc : B.card = 2 := u23Matroid.homog B hB
    exact (Finset.card_le_card hIB).trans hBc.le
  · intro hle
    have hcases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exact ⟨{0, 1}, by simp [u23Matroid], by rw [Finset.card_eq_zero.mp h0]; exact Finset.empty_subset _⟩
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      fin_cases a
      · exact ⟨{0, 1}, by simp [u23Matroid], by decide⟩
      · exact ⟨{0, 1}, by simp [u23Matroid], by decide⟩
      · exact ⟨{0, 2}, by simp [u23Matroid], by decide⟩
    · have hmem : I ∈ u23Matroid.bases := by
        have : I = {0, 1} ∨ I = {0, 2} ∨ I = {1, 2} := by
          by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
            by_cases h2' : (2 : Fin 3) ∈ I
          · have : I = {0, 1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2']
            subst this; simp at h2
          · left; ext x; fin_cases x <;> simp [h0, h1, h2']
          · right; left; ext x; fin_cases x <;> simp [h0, h1, h2']
          · have : I = {0} := by ext x; fin_cases x <;> simp [h0, h1, h2']
            subst this; simp at h2
          · right; right; ext x; fin_cases x <;> simp [h0, h1, h2']
          · have : I = {1} := by ext x; fin_cases x <;> simp [h0, h1, h2']
            subst this; simp at h2
          · have : I = {2} := by ext x; fin_cases x <;> simp [h0, h1, h2']
            subst this; simp at h2
          · have : I = ∅ := by ext x; fin_cases x <;> simp [h0, h1, h2']
            subst this; simp at h2
        rcases this with rfl | rfl | rfl <;> simp [u23Matroid]
      exact ⟨I, hmem, Finset.Subset.rfl⟩

/-- Explicit independence characterization for `partMatroid01_2`: `I` is independent iff
`¬ (0 ∈ I ∧ 1 ∈ I)`. -/
lemma partMatroid01_2_isIndep_iff (I : Finset (Fin 3)) :
    partMatroid01_2.IsIndep I ↔ ¬ (0 ∈ I ∧ 1 ∈ I) := by
  constructor
  · rintro ⟨B, hB, hIB⟩ ⟨h0, h1⟩
    simp only [partMatroid01_2, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact absurd (hIB h1) (by decide)
    · exact absurd (hIB h0) (by decide)
  · intro hnot
    by_cases h0 : (0 : Fin 3) ∈ I
    · have h1 : (1 : Fin 3) ∉ I := fun h => hnot ⟨h0, h⟩
      refine ⟨{0, 2}, by simp [partMatroid01_2], fun x hx => ?_⟩
      fin_cases x
      · decide
      · exact absurd hx h1
      · decide
    · refine ⟨{1, 2}, by simp [partMatroid01_2], fun x hx => ?_⟩
      fin_cases x
      · exact absurd hx h0
      · decide
      · decide

/-- Concrete `n = 3, kOut = 1, kIn = 1` outer/inner stochastic probing instance
(`Mout = U_{2, 3}`, `Min = partMatroid01_2`, `w = (8, 8, 2)`, `p = (1/2, 1/2, 1)`) exhibiting
exact adaptivity gap `7 / 6 > 1`. -/
def witness76Inst : OuterInnerProbingInst 3 1 1 where
  w := fun i => if i = 0 then 8 else if i = 1 then 8 else 2
  w_nonneg := fun i => by fin_cases i <;> norm_num
  p := fun i => if i = 0 then (1 : ℝ) / 2 else if i = 1 then (1 : ℝ) / 2 else 1
  p_bounds := fun i => by fin_cases i <;> norm_num
  Mout := fun _ => u23Matroid
  Min := fun _ => partMatroid01_2

/-- Adaptive probing tree on `witness76Inst`: probe `0`; if active, probe `2`; if inactive,
probe `1`. -/
def witness76AdaptTree : ProbingTree 3 :=
  .probe 0 (.probe 2 .stop .stop) (.probe 1 .stop .stop)

/-- `witness76AdaptTree` is valid on `witness76Inst`. -/
lemma witness76AdaptTree_valid : witness76AdaptTree.Valid witness76Inst ∅ ∅ := by
  refine ⟨by decide, fun _ => (u23Matroid_isIndep_iff _).mpr (by decide),
    fun _ => (partMatroid01_2_isIndep_iff _).mpr (by decide), ?_, ?_⟩
  · exact ⟨by decide, fun _ => (u23Matroid_isIndep_iff _).mpr (by decide),
      fun _ => (partMatroid01_2_isIndep_iff _).mpr (by decide), trivial, trivial⟩
  · exact ⟨by decide, fun _ => (u23Matroid_isIndep_iff _).mpr (by decide),
      fun _ => (partMatroid01_2_isIndep_iff _).mpr (by decide), trivial, trivial⟩

/-- Helper evaluating `expectProd witness76Inst.p g` explicitly across the 4 support sets where
`2 ∈ A` (since `p_2 = 1`). -/
lemma witness76Inst_expectProd_eq (g : Finset (Fin 3) → ℝ) :
    expectProd witness76Inst.p g =
      ((1 : ℝ) / 4) * (g {2} + g {0, 2} + g {1, 2} + g {0, 1, 2}) := by
  have h4 : ∀ S : Finset (Fin 3),
      prodWeight witness76Inst.p S =
        if (2 : Fin 3) ∈ S then (1 : ℝ) / 4 else 0 := by
    intro S
    have hprod_ite : prodWeight witness76Inst.p S =
        ∏ i : Fin 3, if i ∈ S then witness76Inst.p i else 1 - witness76Inst.p i := by
      unfold prodWeight prodWeightOn
      rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
      congr 2
      ext i; simp
    rw [hprod_ite, Fin.prod_univ_three]
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S <;>
      simp [witness76Inst, h0, h1, h2] <;> norm_num
  unfold expectProd
  simp_rw [h4]
  have hsub : (Finset.univ.filter fun S : Finset (Fin 3) => (2 : Fin 3) ∈ S) =
      {{2}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have hsum :
      ∑ S : Finset (Fin 3), g S * (if (2 : Fin 3) ∈ S then (1 : ℝ) / 4 else 0) =
      ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin 3) => (2 : Fin 3) ∈ S),
        g S * ((1 : ℝ) / 4) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  rw [hsum, hsub]
  have hne1 : ({2} : Finset (Fin 3)) ≠ {0, 2} := by decide
  have hne2 : ({2} : Finset (Fin 3)) ≠ {1, 2} := by decide
  have hne3 : ({2} : Finset (Fin 3)) ≠ {0, 1, 2} := by decide
  have hne4 : ({0, 2} : Finset (Fin 3)) ≠ {1, 2} := by decide
  have hne5 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1, 2} := by decide
  have hne6 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1, 2} := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton, hne1, hne2, hne3, hne4, hne5, hne6,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  ring

/-- `witness76AdaptTree` achieves expected reward `7` on `witness76Inst`. -/
lemma witness76Inst_adapt_val : witness76Inst.expectReward witness76AdaptTree = 7 := by
  unfold OuterInnerProbingInst.expectReward
  rw [witness76Inst_expectProd_eq]
  have h1 : witness76AdaptTree.selectedSet {2} = ∅ := by
    decide
  have h2 : witness76AdaptTree.selectedSet {0, 2} = {0, 2} := by
    decide
  have h3 : witness76AdaptTree.selectedSet {1, 2} = {1} := by
    decide
  have h4 : witness76AdaptTree.selectedSet {0, 1, 2} = {0, 2} := by
    decide
  rw [h1, h2, h3, h4]
  simp [witness76Inst]
  norm_num

/-- Non-adaptive tree with `P = {0, 2}` and order `[0, 2]` achieves expected reward `6`. -/
lemma witness76Inst_nonadap_02_val :
    witness76Inst.expectReward (nonAdapOrderTree witness76Inst {0, 2} [0, 2]) = 6 := by
  unfold OuterInnerProbingInst.expectReward
  rw [witness76Inst_expectProd_eq]
  simp_rw [nonAdapOrderTree_selectedSet]
  have hk : ∀ A : Finset (Fin 3),
      kMatroidGreedy witness76Inst.Min [0, 2] ({0, 2} ∩ A) = {0, 2} ∩ A := by
    intro A
    have h0 : ∀ r : Fin 1, (witness76Inst.Min r).IsIndep ({0} : Finset (Fin 3)) :=
      fun _ => (partMatroid01_2_isIndep_iff _).mpr (by decide)
    have h2 : ∀ r : Fin 1, (witness76Inst.Min r).IsIndep ({2} : Finset (Fin 3)) :=
      fun _ => (partMatroid01_2_isIndep_iff _).mpr (by decide)
    have h02 : ∀ r : Fin 1, (witness76Inst.Min r).IsIndep ({2, 0} : Finset (Fin 3)) :=
      fun _ => (partMatroid01_2_isIndep_iff _).mpr (by decide)
    simp only [kMatroidGreedy, kMatroidGreedyAux]
    split_ifs with c1 c2 c3
    · ext x; fin_cases x <;> simp_all
    · ext x; fin_cases x <;> simp_all
    · ext x; fin_cases x <;> simp_all
    · ext x; fin_cases x <;> simp_all
  simp_rw [hk]
  have s1 : ({0, 2} : Finset (Fin 3)) ∩ {2} = {2} := by decide
  have s2 : ({0, 2} : Finset (Fin 3)) ∩ {0, 2} = {0, 2} := by decide
  have s3 : ({0, 2} : Finset (Fin 3)) ∩ {1, 2} = {2} := by decide
  have s4 : ({0, 2} : Finset (Fin 3)) ∩ {0, 1, 2} = {0, 2} := by decide
  rw [s1, s2, s3, s4]
  simp [witness76Inst]
  norm_num

/-- Every outer-feasible non-adaptive policy `(P, order)` achieves expected reward `≤ 6` on
`witness76Inst`. -/
lemma witness76Inst_all_nonadap_le_6 (P : Finset (Fin 3)) (hP : witness76Inst.OuterIndep P)
    (order : List (Fin 3)) (hnd : order.Nodup) :
    witness76Inst.expectReward (nonAdapOrderTree witness76Inst P order) ≤ 6 := by
  have hPcard : P.card ≤ 2 := (u23Matroid_isIndep_iff P).mp (hP 0)
  have hvalid := nonAdapOrderTree_valid witness76Inst hP hnd
  have hbound_S : ∀ A : Finset (Fin 3),
      (nonAdapOrderTree witness76Inst P order).selectedSet A ⊆ P ∩ A ∧
      witness76Inst.InnerIndep ((nonAdapOrderTree witness76Inst P order).selectedSet A) := by
    intro A
    have hfeas := (ProbingTree.valid_pathwise_feasible hvalid witness76Inst.outerIndep_empty
      witness76Inst.innerIndep_empty A).2
    simp only [Finset.empty_union] at hfeas
    refine ⟨?_, hfeas⟩
    rw [nonAdapOrderTree_selectedSet]
    have haux_sub : ∀ (L : List (Fin 3)) (acc : Finset (Fin 3)),
        acc ⊆ P ∩ A → kMatroidGreedyAux witness76Inst.Min (P ∩ A) acc L ⊆ P ∩ A := by
      intro L
      induction L with
      | nil => intro acc h; exact h
      | cons j rest ih =>
          intro acc h
          dsimp only [kMatroidGreedyAux]
          split_ifs with hc
          · exact ih _ (Finset.insert_subset_iff.mpr ⟨hc.1, h⟩)
          · exact ih _ h
    exact haux_sub order ∅ (Finset.empty_subset _)
  -- For any `A`, the collected set is a subset of `P ∩ A` not containing both `0` and `1`.
  have hpt : ∀ A : Finset (Fin 3),
      ∑ e ∈ (nonAdapOrderTree witness76Inst P order).selectedSet A, witness76Inst.w e ≤
        if (0 : Fin 3) ∈ P ∧ (1 : Fin 3) ∈ P then
          if (0 : Fin 3) ∈ A ∨ (1 : Fin 3) ∈ A then 8 else 0
        else
          ∑ e ∈ P ∩ A, witness76Inst.w e := by
    intro A
    rcases hbound_S A with ⟨hsub, hind⟩
    set S := (nonAdapOrderTree witness76Inst P order).selectedSet A
    have hnot01 : ¬ ((0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∈ S) :=
      (partMatroid01_2_isIndep_iff S).mp (hind 0)
    split_ifs with h01 hA01
    · -- Since `0 ∈ P`, `1 ∈ P`, and `P.card ≤ 2`, we must have `P = {0, 1}`, so `2 ∉ P`.
      have hPeq : P = {0, 1} := by
        have hsub01 : ({0, 1} : Finset (Fin 3)) ⊆ P := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact h01.1
          · rw [Finset.mem_singleton.mp hx1]; exact h01.2
        exact (Finset.eq_of_subset_of_card_le hsub01 (by simpa using hPcard)).symm
      have h2_not : (2 : Fin 3) ∉ S := fun h2 => by
        have := (Finset.mem_inter.mp (hsub h2)).1
        rw [hPeq] at this; exact absurd this (by decide)
      have hsub_single : S ⊆ {0} ∨ S ⊆ {1} := by
        by_cases h0S : (0 : Fin 3) ∈ S
        · left; intro x hx; fin_cases x
          · decide
          · exact absurd ⟨h0S, hx⟩ hnot01
          · exact absurd hx h2_not
        · right; intro x hx; fin_cases x
          · exact absurd hx h0S
          · decide
          · exact absurd hx h2_not
      rcases hsub_single with hs | hs
      · calc ∑ e ∈ S, witness76Inst.w e
            ≤ ∑ e ∈ ({0} : Finset (Fin 3)), witness76Inst.w e :=
              Finset.sum_le_sum_of_subset_of_nonneg hs fun e _ _ => witness76Inst.w_nonneg e
          _ = 8 := by simp [witness76Inst]
      · calc ∑ e ∈ S, witness76Inst.w e
            ≤ ∑ e ∈ ({1} : Finset (Fin 3)), witness76Inst.w e :=
              Finset.sum_le_sum_of_subset_of_nonneg hs fun e _ _ => witness76Inst.w_nonneg e
          _ = 8 := by simp [witness76Inst]
    · -- `0 ∉ A` and `1 ∉ A`, while `P = {0, 1}`, so `S = ∅`.
      have hPeq : P = {0, 1} := by
        have hsub01 : ({0, 1} : Finset (Fin 3)) ⊆ P := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact h01.1
          · rw [Finset.mem_singleton.mp hx1]; exact h01.2
        exact (Finset.eq_of_subset_of_card_le hsub01 (by simpa using hPcard)).symm
      have hSempty : S = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        rcases Finset.mem_inter.mp (hsub hx) with ⟨hxP, hxA⟩
        rw [hPeq] at hxP
        rcases Finset.mem_insert.mp hxP with rfl | hx1
        · exact hA01 (Or.inl hxA)
        · exact hA01 (Or.inr (Finset.mem_singleton.mp hx1 ▸ hxA))
      rw [hSempty]; simp
    · exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => witness76Inst.w_nonneg e
  unfold OuterInnerProbingInst.expectReward
  calc expectProd witness76Inst.p
        (fun A => ∑ e ∈ (nonAdapOrderTree witness76Inst P order).selectedSet A, witness76Inst.w e)
      ≤ expectProd witness76Inst.p (fun A =>
          if (0 : Fin 3) ∈ P ∧ (1 : Fin 3) ∈ P then
            if (0 : Fin 3) ∈ A ∨ (1 : Fin 3) ∈ A then (8 : ℝ) else 0
          else
            ∑ e ∈ P ∩ A, witness76Inst.w e) :=
        expectProd_mono (fun i => (witness76Inst.p_bounds i).1)
          (fun i => (witness76Inst.p_bounds i).2) hpt
    _ ≤ 6 := by
        rw [witness76Inst_expectProd_eq]
        by_cases h01 : (0 : Fin 3) ∈ P ∧ (1 : Fin 3) ∈ P
        · simp only [h01, and_self, ↓reduceIte]
          have c1 : ¬ ((0 : Fin 3) ∈ ({2} : Finset (Fin 3)) ∨ (1 : Fin 3) ∈ ({2} : Finset (Fin 3))) := by decide
          have c2 : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) ∨ (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by decide
          have c3 : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) ∨ (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
          have c4 : (0 : Fin 3) ∈ ({0, 1, 2} : Finset (Fin 3)) ∨ (1 : Fin 3) ∈ ({0, 1, 2} : Finset (Fin 3)) := by decide
          simp only [c1, c2, c3, c4, ↓reduceIte]
          norm_num
        · simp only [h01, ↓reduceIte]
          -- Case split on which of `0, 1, 2` belong to `P` (at most one of `0, 1`).
          have hsub_max : P ⊆ {0, 2} ∨ P ⊆ {1, 2} := by
            by_cases h0 : (0 : Fin 3) ∈ P
            · left; intro x hx; fin_cases x
              · decide
              · exact absurd ⟨h0, hx⟩ h01
              · decide
            · right; intro x hx; fin_cases x
              · exact absurd hx h0
              · decide
              · decide
          rcases hsub_max with hs | hs
          · have hleA : ∀ A : Finset (Fin 3),
                ∑ e ∈ P ∩ A, witness76Inst.w e ≤
                ∑ e ∈ ({0, 2} : Finset (Fin 3)) ∩ A, witness76Inst.w e := fun A =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_inter_right hs)
                fun e _ _ => witness76Inst.w_nonneg e
            have hsum4 :
                ((1 : ℝ) / 4) *
                  ((∑ e ∈ ({0, 2} : Finset (Fin 3)) ∩ {2}, witness76Inst.w e) +
                   (∑ e ∈ ({0, 2} : Finset (Fin 3)) ∩ {0, 2}, witness76Inst.w e) +
                   (∑ e ∈ ({0, 2} : Finset (Fin 3)) ∩ {1, 2}, witness76Inst.w e) +
                   (∑ e ∈ ({0, 2} : Finset (Fin 3)) ∩ {0, 1, 2}, witness76Inst.w e)) = 6 := by
              have s1 : ({0, 2} : Finset (Fin 3)) ∩ {2} = {2} := by decide
              have s2 : ({0, 2} : Finset (Fin 3)) ∩ {0, 2} = {0, 2} := by decide
              have s3 : ({0, 2} : Finset (Fin 3)) ∩ {1, 2} = {2} := by decide
              have s4 : ({0, 2} : Finset (Fin 3)) ∩ {0, 1, 2} = {0, 2} := by decide
              rw [s1, s2, s3, s4]; simp [witness76Inst]; norm_num
            linarith [hleA {2}, hleA {0, 2}, hleA {1, 2}, hleA {0, 1, 2}]
          · have hleA : ∀ A : Finset (Fin 3),
                ∑ e ∈ P ∩ A, witness76Inst.w e ≤
                ∑ e ∈ ({1, 2} : Finset (Fin 3)) ∩ A, witness76Inst.w e := fun A =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_inter_right hs)
                fun e _ _ => witness76Inst.w_nonneg e
            have hsum4 :
                ((1 : ℝ) / 4) *
                  ((∑ e ∈ ({1, 2} : Finset (Fin 3)) ∩ {2}, witness76Inst.w e) +
                   (∑ e ∈ ({1, 2} : Finset (Fin 3)) ∩ {0, 2}, witness76Inst.w e) +
                   (∑ e ∈ ({1, 2} : Finset (Fin 3)) ∩ {1, 2}, witness76Inst.w e) +
                   (∑ e ∈ ({1, 2} : Finset (Fin 3)) ∩ {0, 1, 2}, witness76Inst.w e)) = 6 := by
              have s1 : ({1, 2} : Finset (Fin 3)) ∩ {2} = {2} := by decide
              have s2 : ({1, 2} : Finset (Fin 3)) ∩ {0, 2} = {2} := by decide
              have s3 : ({1, 2} : Finset (Fin 3)) ∩ {1, 2} = {1, 2} := by decide
              have s4 : ({1, 2} : Finset (Fin 3)) ∩ {0, 1, 2} = {1, 2} := by decide
              rw [s1, s2, s3, s4]; simp [witness76Inst]; norm_num
            linarith [hleA {2}, hleA {0, 2}, hleA {1, 2}, hleA {0, 1, 2}]

/-- **Certified Outer/Inner Stochastic Probing Separation Witness (`gn13_7_6_outer_inner_witness`):**
On `witness76Inst` (`kOut = 1, kIn = 1`, `Mout = U_{2, 3}`, `Min = partMatroid01_2`,
`w = (8, 8, 2)`, `p = (1/2, 1/2, 1)`):
1. `witness76AdaptTree` is valid and achieves expected reward `7`;
2. Every outer-feasible non-adaptive policy achieves expected reward `≤ 6`, attained by
   `nonAdapOrderTree witness76Inst {0, 2} [0, 2]`;
3. The exact adaptivity ratio is `7 / 6`, strictly exceeding `1` and satisfying both the sharp
   `2 * (1 + 1) = 4` and GN '13 `4 * (1 + 1) = 8` upper bounds. -/
theorem gn13_7_6_outer_inner_witness :
    witness76AdaptTree.Valid witness76Inst ∅ ∅ ∧
    witness76Inst.expectReward witness76AdaptTree = 7 ∧
    witness76Inst.expectReward (nonAdapOrderTree witness76Inst {0, 2} [0, 2]) = 6 ∧
    (∀ (P : Finset (Fin 3)) (order : List (Fin 3)),
      witness76Inst.OuterIndep P → order.Nodup →
      witness76Inst.expectReward (nonAdapOrderTree witness76Inst P order) ≤ 6) ∧
    witness76Inst.expectReward witness76AdaptTree /
      witness76Inst.expectReward (nonAdapOrderTree witness76Inst {0, 2} [0, 2]) = 7 / 6 ∧
    (1 : ℝ) < 7 / 6 ∧ (7 : ℝ) / 6 ≤ 4 * ((1 : ℝ) + 1) := by
  refine ⟨witness76AdaptTree_valid, witness76Inst_adapt_val, witness76Inst_nonadap_02_val,
    fun P order hP hnd => witness76Inst_all_nonadap_le_6 P hP order hnd, ?_, by norm_num,
    by norm_num⟩
  rw [witness76Inst_adapt_val, witness76Inst_nonadap_02_val]

end Witness7Over6

end

end PNP.GuptaNagarajanOuterInnerProbingCRSCore
