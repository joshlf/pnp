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
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import PNP.ContentionResolutionSubmodularCore
import PNP.MeasuredContinuousGreedyMatroidCore

/-!
# Asadpour–Nazerzadeh '16 Tight `e / (e - 1)` Adaptivity Gap for Stochastic Submodular Matroid Probing

This module formalizes the stochastic monotone submodular maximization model over a matroid,
the continuous-time multilinear-extension differential inequality, compactness-based matroid
polytope pipage rounding, tight `e / (e - 1)` adaptivity-gap upper and asymptotic lower bounds,
and exact finite separation witness of **Arash Asadpour and Hamid Nazerzadeh** (2016),
*"Maximizing Stochastic Monotone Submodular Functions"*, *Management Science* 62(8):2374–2391,
`doi:10.1287/mnsc.2015.2254`.

## Main Components

1. **Stochastic Monotone Submodular Matroid Probing & AN '16 Theorem 2 ODE (`Section 1`):**
   - Defines `StochSubmodMatroidInst n` with a matroid `M : FinMatroid n`, nonnegative monotone
     submodular set function `f : Finset (Fin n) → ℝ`, and independent active probabilities
     `p : Fin n → ℝ` in `[0, 1]`.
   - Defines adaptive probing trees `SubmodProbeTree n` constrained by `M` (`SubmodProbeTree.Valid`),
     expected adaptive reward `expectReward T`, and non-adaptive independent-set reward
     `nonAdapVal I = 𝔼_{A ~ p}[f(I ∩ A)] = F(p ⊙ 1_I)`.
   - Proves the multilinear-extension differential inequality along `y(t)_i = 1 - exp(-t p_i x_i)`
     using `MeasuredContinuousGreedyMatroidCore.hasDerivAt_multilinearExt` (`an16_theorem2_multilinear_lb`):
     `(1 - exp (-1)) * expectReward T ≤ multilinearExt f (fun i => p i * probeProb T i)`.

2. **Matroid Polytope Pipage Rounding & Tight `e / (e - 1)` Upper Bound (`Section 2`):**
   - Proves submodularity of `matroidRankOf M` (`matroidRankOf_submod`), swap convexity of
     `z ↦ multilinearExt f (p ⊙ z)` along `e_i - e_j` (`multilinearExt_swap_convex`), and
     compactness-based matroid pipage rounding (`matroid_pipage_rounding`): maximizing the strictly
     convex quadratic `Φ(z) = ∑ z_i^2` over the compact maximizer set of `F_p` on `P(M)` forces
     an integral vertex `1_I` (`M.IsIndep I`) with `F_p(x) ≤ nonAdapVal I`.
   - Combines Theorem 2 with pipage rounding to prove the exact **AN '16 Main Theorem**
     (`an16_submodular_matroid_adaptivity_gap`): for every `StochSubmodMatroidInst n` and valid
     adaptive tree `T`, there exists an independent set `I` of `M` such that
     `expectReward T ≤ (Real.exp 1 / (Real.exp 1 - 1)) * nonAdapVal I`.
   - Bridges directly to live `PNP.ContentionResolutionSubmodularCore` (monotone CRS rounding on
     `P(M)`) and `PNP.MeasuredContinuousGreedyMatroidCore` (continuous-greedy multilinear dynamics).

3. **Asymptotic Tightness of `e / (e - 1)` (`Section 3`):**
   - Constructs the exact uniform-matroid stochastic maximum-coverage family (`U_{m r, m^2 r}`,
     `m` disjoint groups of `m r` items, active probability `1 / r`) as concrete
     `StochSubmodMatroidInst` instances with explicit valid adaptive trees `vondrakAdaptTree m r`.
   - Proves every independent set achieves `≤ m * (1 - (1 - 1 / r)^r)` via discrete concavity,
     while `vondrakAdaptTree m r` achieves exactly `𝔼[min(Bin(m r, 1 / r), m)] ≥ m - √m`,
     establishing `an16_e_div_e_sub_one_tight`: for every `ε > 0`, there exist `n`, a
     `StochSubmodMatroidInst n`, and a valid adaptive tree `T` whose adaptivity gap strictly
     exceeds `Real.exp 1 / (Real.exp 1 - 1) - ε`.

4. **Certified Concrete Separation Witness `29 / 24 > 1` (`Section 4`):**
   - Exhibits a 3-element rank-2 partition-matroid coverage instance (`bases = {{0, 1}, {0, 2}}`,
     `p = (1/3, 5/6, 1)`, coverage weights `9, 5`) where an explicit valid adaptive tree achieves
     `29 / 3`, every independent set achieves `≤ 8` (attained by `{0, 1}` and `{0, 2}`), and the
     exact adaptivity ratio is `(29 / 3) / 8 = 29 / 24 > 1` (`an16_29_24_adaptivity_gap_witness`).

## References

- Arash Asadpour and Hamid Nazerzadeh (2016), *"Maximizing Stochastic Monotone Submodular
  Functions"*, *Management Science* 62(8):2374–2391, `doi:10.1287/mnsc.2015.2254`.
-/

set_option autoImplicit false

namespace PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem

open scoped BigOperators Classical
open Finset
open PNP.BrandenHuhLorentzianCore
open PNP.ContentionResolutionSubmodularCore
open PNP.DressWenzel92ValuatedMatroidCore (finMatroid_indep_augment)

noncomputable section

/-! ## Section 1: Stochastic Monotone Submodular Matroid Probing & AN '16 Theorem 2 ODE -/

section ModelAndTheorem2

/-- A stochastic monotone submodular maximization instance over a matroid `M : FinMatroid n`,
with nonnegative monotone submodular objective `f` and independent active probabilities `p`. -/
structure StochSubmodMatroidInst (n : ℕ) where
  M : FinMatroid n
  f : Finset (Fin n) → ℝ
  hf : IsNonnegMonotoneSubmod f
  p : Fin n → ℝ
  p_bounds : ∀ i, 0 ≤ p i ∧ p i ≤ 1

/-- Adaptive binary probing decision tree over `Fin n`. -/
inductive SubmodProbeTree (n : ℕ) where
  | stop : SubmodProbeTree n
  | probe (e : Fin n) (onActive onInactive : SubmodProbeTree n) : SubmodProbeTree n

/-- Validity of a probing tree with respect to matroid `M`: starting from already-probed set
`probed`, every probed element `e` is fresh (`e ∉ probed`) and keeps `insert e probed` independent
in `M`. -/
def SubmodProbeTree.Valid {n : ℕ} (M : FinMatroid n) :
    Finset (Fin n) → SubmodProbeTree n → Prop
  | _, .stop => True
  | probed, .probe e onAct onInact =>
      e ∉ probed ∧
      M.IsIndep (insert e probed) ∧
      onAct.Valid M (insert e probed) ∧
      onInact.Valid M (insert e probed)

/-- Set of elements probed by `T` on active realization `A : Finset (Fin n)`. -/
def SubmodProbeTree.probedSet {n : ℕ} : SubmodProbeTree n → Finset (Fin n) → Finset (Fin n)
  | .stop, _ => ∅
  | .probe e onAct onInact, A =>
      insert e (if e ∈ A then onAct.probedSet A else onInact.probedSet A)

/-- Set of active elements discovered by `T` on realization `A`. -/
def SubmodProbeTree.selectedSet {n : ℕ} (T : SubmodProbeTree n) (A : Finset (Fin n)) :
    Finset (Fin n) :=
  T.probedSet A ∩ A

/-- Pathwise matroid independence of `probed ∪ T.probedSet A` for any valid tree `T`. -/
lemma SubmodProbeTree.valid_probedSet_indep {n : ℕ} {M : FinMatroid n} :
    ∀ {T : SubmodProbeTree n} {probed : Finset (Fin n)},
      T.Valid M probed → M.IsIndep probed →
      ∀ A : Finset (Fin n), M.IsIndep (probed ∪ T.probedSet A)
  | .stop, probed, _, hM, _ => by simpa [SubmodProbeTree.probedSet] using hM
  | .probe e onAct onInact, probed, hv, _, A => by
      rcases hv with ⟨_, hMe, hAct, hInact⟩
      by_cases heA : e ∈ A
      · have ih := SubmodProbeTree.valid_probedSet_indep hAct hMe A
        have heq : probed ∪ (SubmodProbeTree.probe e onAct onInact).probedSet A =
            insert e probed ∪ onAct.probedSet A := by
          ext x; simp [SubmodProbeTree.probedSet, heA]
        rwa [heq]
      · have ih := SubmodProbeTree.valid_probedSet_indep hInact hMe A
        have heq : probed ∪ (SubmodProbeTree.probe e onAct onInact).probedSet A =
            insert e probed ∪ onInact.probedSet A := by
          ext x; simp [SubmodProbeTree.probedSet, heA]
        rwa [heq]

/-- Non-anticipation: for a valid tree `T`, whether `i` is probed does not depend on `i ∈ A`. -/
lemma SubmodProbeTree.mem_probedSet_indep {n : ℕ} {M : FinMatroid n} :
    ∀ {T : SubmodProbeTree n} {probed : Finset (Fin n)},
      T.Valid M probed → ∀ (i : Fin n) (A : Finset (Fin n)), i ∉ probed →
        (i ∈ T.probedSet (insert i A) ↔ i ∈ T.probedSet (A.erase i))
  | .stop, _, _, _, _, _ => by simp [SubmodProbeTree.probedSet]
  | .probe e onAct onInact, probed, hv, i, A, hi => by
      rcases hv with ⟨_, _, hAct, hInact⟩
      by_cases hei : e = i
      · subst hei; simp [SubmodProbeTree.probedSet]
      · have hi' : i ∉ insert e probed := by
          simp only [Finset.mem_insert, not_or]; exact ⟨Ne.symm hei, hi⟩
        have hm1 : e ∈ insert i A ↔ e ∈ A := by simp [Finset.mem_insert, hei]
        have hm2 : e ∈ A.erase i ↔ e ∈ A := by simp [Finset.mem_erase, hei]
        simp only [SubmodProbeTree.probedSet, Finset.mem_insert, hm1, hm2]
        by_cases heA : e ∈ A
        · simp only [heA, ↓reduceIte]
          have ih := SubmodProbeTree.mem_probedSet_indep hAct i A hi'
          tauto
        · simp only [heA, ↓reduceIte]
          have ih := SubmodProbeTree.mem_probedSet_indep hInact i A hi'
          tauto

/-- Expected objective value `𝔼_{A ~ p}[f(T.selectedSet A)]` of adaptive tree `T`. -/
def StochSubmodMatroidInst.expectReward {n : ℕ} (inst : StochSubmodMatroidInst n)
    (T : SubmodProbeTree n) : ℝ :=
  expectProd inst.p fun A => inst.f (T.selectedSet A)

/-- Probe marginal `x_i = Pr[i ∈ T.probedSet A]`. -/
def StochSubmodMatroidInst.probeProb {n : ℕ} (inst : StochSubmodMatroidInst n)
    (T : SubmodProbeTree n) (i : Fin n) : ℝ :=
  expectProd inst.p fun A => if i ∈ T.probedSet A then 1 else 0

/-- Active discovery marginal `Pr[i ∈ T.selectedSet A]`. -/
def StochSubmodMatroidInst.selectProb {n : ℕ} (inst : StochSubmodMatroidInst n)
    (T : SubmodProbeTree n) (i : Fin n) : ℝ :=
  expectProd inst.p fun A => if i ∈ T.selectedSet A then 1 else 0

/-- Non-adaptive expected reward `𝔼_{A ~ p}[f(I ∩ A)]` of probing a fixed set `I`. -/
def StochSubmodMatroidInst.nonAdapVal {n : ℕ} (inst : StochSubmodMatroidInst n)
    (I : Finset (Fin n)) : ℝ :=
  expectProd inst.p fun A => inst.f (I ∩ A)

/-- Exact multilinear identity for non-adaptive subsets:
`expectProdOn U p (fun A => f (I ∩ A)) = expectProdOn U (fun i => if i ∈ I then p i else 0) f`. -/
lemma expectProdOn_inter_indicator {n : ℕ} (U : Finset (Fin n)) (p : Fin n → ℝ)
    (I : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    expectProdOn U p (fun A => f (I ∩ A)) =
      expectProdOn U (fun i => if i ∈ I then p i else 0) f := by
  induction U using Finset.induction generalizing f with
  | empty => simp [expectProdOn, prodWeightOn]
  | @insert e U' he ih =>
      rw [expectProdOn_insert he, expectProdOn_insert he]
      by_cases heI : e ∈ I
      · simp only [heI, ↓reduceIte]
        have h1 : expectProdOn U' p (fun A => f (I ∩ insert e A)) =
            expectProdOn U' p (fun A => f (insert e (I ∩ A))) := by
          unfold expectProdOn
          refine Finset.sum_congr rfl fun A _ => ?_
          have hins : I ∩ insert e A = insert e (I ∩ A) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
            · rintro ⟨hxI, rfl | hxA⟩; exact Or.inl rfl; exact Or.inr ⟨hxI, hxA⟩
            · rintro (rfl | ⟨hxI, hxA⟩); exact ⟨heI, Or.inl rfl⟩; exact ⟨hxI, Or.inr hxA⟩
          dsimp only
          rw [hins]
        rw [h1, ih (fun S => f (insert e S)), ih f]
      · simp only [heI, ↓reduceIte, zero_mul, sub_zero, one_mul, zero_add]
        have h1 : expectProdOn U' p (fun A => f (I ∩ insert e A)) =
            expectProdOn U' p (fun A => f (I ∩ A)) := by
          unfold expectProdOn
          refine Finset.sum_congr rfl fun A _ => by
            dsimp only; rw [Finset.inter_insert_of_notMem heI]
        rw [h1, ih f]
        ring

/-- Non-adaptive reward equals the multilinear extension at `p ⊙ 1_I`. -/
lemma StochSubmodMatroidInst.nonAdapVal_eq_multilinearExt {n : ℕ}
    (inst : StochSubmodMatroidInst n) (I : Finset (Fin n)) :
    inst.nonAdapVal I = multilinearExt inst.f (fun i => inst.p i * if i ∈ I then 1 else 0) := by
  unfold StochSubmodMatroidInst.nonAdapVal multilinearExt
  rw [← expectProdOn_univ, ← expectProdOn_univ, expectProdOn_inter_indicator]
  have hfun : (fun i : Fin n => if i ∈ I then inst.p i else 0) =
      fun i => inst.p i * if i ∈ I then 1 else 0 := by
    funext i; split_ifs <;> ring
  rw [hfun]

/-- Single-coordinate splitting for independent indicator events under `expectProd`. -/
private lemma expectProd_ind_and_mem_an {n : ℕ} (x : Fin n → ℝ) (e : Fin n)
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
          unfold expectProdOn; refine Finset.sum_congr rfl fun S _ => by simp
      _ = expectProdOn (Finset.univ.erase e) x (fun S => if P S then (1 : ℝ) else 0) := hinv
  rw [hzero, mul_zero, add_zero, hsimp, hinv]; ring

/-- For any valid tree `T`, `selectProb T i = p_i * probeProb T i`. -/
lemma StochSubmodMatroidInst.selectProb_eq {n : ℕ} (inst : StochSubmodMatroidInst n)
    {T : SubmodProbeTree n} (hv : T.Valid inst.M ∅) (i : Fin n) :
    inst.selectProb T i = inst.p i * inst.probeProb T i := by
  unfold StochSubmodMatroidInst.selectProb StochSubmodMatroidInst.probeProb
    SubmodProbeTree.selectedSet
  have hrew : (fun A => if i ∈ T.probedSet A ∩ A then (1 : ℝ) else 0) =
      (fun A => if i ∈ T.probedSet A ∧ i ∈ A then (1 : ℝ) else 0) := by
    funext A; simp [Finset.mem_inter]
  rw [hrew]
  exact expectProd_ind_and_mem_an inst.p i (fun A => i ∈ T.probedSet A)
    (fun A => SubmodProbeTree.mem_probedSet_indep hv i A (Finset.notMem_empty i))

/-- Every valid adaptive probing tree induces a probe-marginal vector in the matroid polytope
`InMatroidPolytope inst.M (inst.probeProb T)`. -/
theorem StochSubmodMatroidInst.probeProb_in_matroidPolytope {n : ℕ}
    (inst : StochSubmodMatroidInst n) {T : SubmodProbeTree n} (hv : T.Valid inst.M ∅) :
    InMatroidPolytope inst.M (inst.probeProb T) := by
  have hp0 : ∀ i, 0 ≤ inst.p i := fun i => (inst.p_bounds i).1
  have hp1 : ∀ i, inst.p i ≤ 1 := fun i => (inst.p_bounds i).2
  refine ⟨fun i => ⟨?_, ?_⟩, fun S => ?_⟩
  · unfold StochSubmodMatroidInst.probeProb expectProd
    exact Finset.sum_nonneg fun A _ =>
      mul_nonneg (by dsimp only; split_ifs <;> norm_num) (prodWeight_nonneg hp0 hp1 A)
  · calc inst.probeProb T i
        ≤ expectProd inst.p (fun _ => (1 : ℝ)) :=
          expectProd_mono hp0 hp1 fun A => by split_ifs <;> norm_num
      _ = 1 := by rw [← expectProdOn_univ]; exact expectProdOn_one Finset.univ inst.p
  · have hsum : ∑ i ∈ S, inst.probeProb T i =
        expectProd inst.p (fun A => ((T.probedSet A ∩ S).card : ℝ)) := by
      unfold StochSubmodMatroidInst.probeProb expectProd
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_ite_mem S (T.probedSet A)]
      simp [Finset.inter_comm]
    rw [hsum]
    calc expectProd inst.p (fun A => ((T.probedSet A ∩ S).card : ℝ))
        ≤ expectProd inst.p (fun _ => (matroidRankOf inst.M S : ℝ)) := by
          refine expectProd_mono hp0 hp1 fun A => ?_
          have hfeas := SubmodProbeTree.valid_probedSet_indep hv (matroidIndepEmpty inst.M) A
          simp only [Finset.empty_union] at hfeas
          have hind : inst.M.IsIndep (T.probedSet A ∩ S) :=
            matroidIndepSubset inst.M Finset.inter_subset_left hfeas
          exact_mod_cast card_le_matroidRankOf inst.M Finset.inter_subset_right hind
      _ = (matroidRankOf inst.M S : ℝ) := by
          rw [← expectProdOn_univ]
          have hcm := expectProdOn_const_mul Finset.univ inst.p
            (matroidRankOf inst.M S : ℝ) (fun _ => (1 : ℝ))
          simpa [expectProdOn_one] using hcm

/-- Pointwise submodular marginal decomposition: for any monotone submodular `f` and subsets
`R, S : Finset (Fin n)`, `f S - f R ≤ ∑ i ∈ S, (f (insert i R) - f R)`. -/
lemma monotone_submod_diff_le_sum_marginals {n : ℕ} {f : Finset (Fin n) → ℝ}
    (hmono : IsMonotoneFn f) (hsub : IsSubmodFn f) (R S : Finset (Fin n)) :
    f S - f R ≤ ∑ i ∈ S, (f (insert i R) - f R) := by
  have h1 : f S ≤ f (R ∪ S) := hmono Finset.subset_union_right
  have h2 : f (R ∪ S) - f R ≤ ∑ i ∈ S, (f (insert i R) - f R) := by
    clear h1
    induction S using Finset.induction with
    | empty => simp
    | @insert a S' ha ih =>
        rw [Finset.sum_insert ha]
        have hun : R ∪ insert a S' = insert a (R ∪ S') := by ext x; simp
        rw [hun]
        by_cases haR : a ∈ R ∪ S'
        · rw [Finset.insert_eq_of_mem haR]
          have hnn : 0 ≤ f (insert a R) - f R :=
            sub_nonneg.mpr (hmono (Finset.subset_insert a R))
          linarith
        · have hdim := MeasuredContinuousGreedyMatroidCore.submod_diminishing_returns hsub
            Finset.subset_union_left haR
          linarith
  linarith

/-- Bridge identity connecting `expectProd y (fun R => f (insert i R) - f R)` to
`(1 - y i) * MeasuredContinuousGreedyMatroidCore.partialF f y i`. -/
lemma expectProd_marginal_eq_one_sub_mul_partialF {n : ℕ} (f : Finset (Fin n) → ℝ)
    (y : Fin n → ℝ) (i : Fin n) :
    expectProd y (fun R => f (insert i R) - f R) =
      (1 - y i) * MeasuredContinuousGreedyMatroidCore.partialF f y i := by
  rw [← expectProdOn_univ]
  have hins : insert i (Finset.univ.erase i) = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
  have hnot : i ∉ Finset.univ.erase i := Finset.notMem_erase i Finset.univ
  conv_lhs => rw [← hins, expectProdOn_insert hnot]
  have h0 : expectProdOn (Finset.univ.erase i) y
      (fun R' => f (insert i (insert i R')) - f (insert i R')) = 0 := by
    unfold expectProdOn
    refine Finset.sum_eq_zero fun R' _ => ?_
    simp
  rw [h0, mul_zero, zero_add]
  congr 1

/-- Coordinatewise monotonicity of `multilinearExt f` for monotone `f` on `[0, 1]^n`. -/
lemma multilinearExt_mono_vec {n : ℕ} {f : Finset (Fin n) → ℝ} (hmono : IsMonotoneFn f)
    {x y : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hy1 : ∀ i, y i ≤ 1) (hxy : ∀ i, x i ≤ y i) :
    multilinearExt f x ≤ multilinearExt f y := by
  have hstep : ∀ (T : Finset (Fin n)),
      multilinearExt f x ≤ multilinearExt f (fun i => if i ∈ T then y i else x i) := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | @insert a T' ha ih =>
        let z : Fin n → ℝ := fun i => if i ∈ T' then y i else x i
        have hz0 : ∀ j, 0 ≤ z j := fun j => by dsimp only [z]; split_ifs <;> linarith [hx0 j, hxy j]
        have hz1 : ∀ j, z j ≤ 1 := fun j => by dsimp only [z]; split_ifs <;> linarith [hy1 j, hxy j]
        have hupd : (fun i => if i ∈ insert a T' then y i else x i) = Function.update z a (y a) := by
          ext j; by_cases hja : j = a
          · subst hja; simp
          · simp [z, hja]
        rw [hupd]
        have h1 : multilinearExt f (Function.update z a (y a)) - multilinearExt f z =
            (y a - z a) * MeasuredContinuousGreedyMatroidCore.partialF f z a := by
          have haff := MeasuredContinuousGreedyMatroidCore.multilinearExt_affine_coord f z a (y a)
          have h0 := MeasuredContinuousGreedyMatroidCore.multilinearExt_eq_update_zero f z a
          change multilinearExt f (Function.update z a (y a)) = _ at haff
          change multilinearExt f z = _ at h0
          linarith
        have hp_nn : 0 ≤ MeasuredContinuousGreedyMatroidCore.partialF f z a := by
          unfold MeasuredContinuousGreedyMatroidCore.partialF
          refine Finset.sum_nonneg fun S hS => mul_nonneg
            (sub_nonneg.mpr (hmono (Finset.subset_insert a S)))
            (mul_nonneg (Finset.prod_nonneg fun j _ => hz0 j)
              (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hz1 j)))
        have hdiff_nn : 0 ≤ y a - z a := by
          dsimp only [z]; simp only [ha, ↓reduceIte]; linarith [hxy a]
        have hinc : 0 ≤ (y a - z a) * MeasuredContinuousGreedyMatroidCore.partialF f z a :=
          mul_nonneg hdiff_nn hp_nn
        linarith
  simpa using hstep Finset.univ

/-- **Asadpour–Nazerzadeh '16 Theorem 2 (`an16_theorem2_multilinear_lb`):**
For every stochastic monotone submodular matroid instance `inst` and valid adaptive probing tree
`T`, `(1 - exp (-1)) * expectReward T ≤ multilinearExt inst.f (fun i => p i * probeProb T i)`. -/
theorem an16_theorem2_multilinear_lb {n : ℕ} (inst : StochSubmodMatroidInst n)
    {T : SubmodProbeTree n} (hv : T.Valid inst.M ∅) :
    (1 - Real.exp (-1)) * inst.expectReward T ≤
      multilinearExt inst.f (fun i => inst.p i * inst.probeProb T i) := by
  have hxP := inst.probeProb_in_matroidPolytope hv
  have hp0 : ∀ i, 0 ≤ inst.p i := fun i => (inst.p_bounds i).1
  have hp1 : ∀ i, inst.p i ≤ 1 := fun i => (inst.p_bounds i).2
  let a : Fin n → ℝ := fun i => inst.p i * inst.probeProb T i
  have ha0 : ∀ i, 0 ≤ a i := fun i => mul_nonneg (hp0 i) (hxP.1 i).1
  have ha1 : ∀ i, a i ≤ 1 := fun i =>
    mul_le_of_le_one_left (hxP.1 i).1 (hp1 i) |>.trans (hxP.1 i).2
  let y : ℝ → Fin n → ℝ := fun t i => 1 - Real.exp (-t * a i)
  let g : ℝ → ℝ := fun t => multilinearExt inst.f (y t)
  let g' : ℝ → ℝ := fun t =>
    ∑ i : Fin n, (a i * (1 - y t i)) * MeasuredContinuousGreedyMatroidCore.partialF inst.f (y t) i
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have hcoord : ∀ i : Fin n, HasDerivAt (fun s => y s i) (a i * (1 - y t i)) t := fun i => by
      have hlin : HasDerivAt (fun s : ℝ => -s * a i) (-a i) t :=
        ((hasDerivAt_neg t).mul_const (a i)).congr_deriv (by ring)
      have hexp := (Real.hasDerivAt_exp (-t * a i)).comp t hlin
      exact ((hasDerivAt_const t (1 : ℝ)).sub hexp).congr_deriv (by dsimp only [y]; ring)
    exact MeasuredContinuousGreedyMatroidCore.hasDerivAt_multilinearExt inst.f hcoord
  have hode : ∀ t ∈ Set.Icc (0 : ℝ) 1, inst.expectReward T - g t ≤ g' t := by
    intro t ht
    have hyt0 : ∀ i, 0 ≤ y t i := fun i => by
      dsimp only [y]
      have hle : -t * a i ≤ 0 := by nlinarith [ht.1, ha0 i]
      linarith [Real.exp_le_one_iff.mpr hle]
    have hyt1 : ∀ i, y t i ≤ 1 := fun i => by
      dsimp only [y]; linarith [Real.exp_pos (-t * a i)]
    -- Take double expectation over `A ~ inst.p` and `R ~ y t` of `f(S) - f(R) ≤ ∑_{i ∈ S} (f(R ∪ {i}) - f(R))`.
    have hpt : ∀ A : Finset (Fin n),
        inst.f (T.selectedSet A) - g t ≤
        ∑ i ∈ T.selectedSet A, expectProd (y t) (fun R => inst.f (insert i R) - inst.f R) := by
      intro A
      have h1 : expectProd (y t) (fun R => inst.f (T.selectedSet A) - inst.f R) ≤
          expectProd (y t) (fun R => ∑ i ∈ T.selectedSet A, (inst.f (insert i R) - inst.f R)) :=
        expectProd_mono hyt0 hyt1 fun R =>
          monotone_submod_diff_le_sum_marginals inst.hf.2.1 inst.hf.2.2 R (T.selectedSet A)
      have hlhs : expectProd (y t) (fun R => inst.f (T.selectedSet A) - inst.f R) =
          inst.f (T.selectedSet A) - g t := by
        unfold g multilinearExt expectProd
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.mul_sum, prodWeight_sum_one, mul_one]
      have hrhs : expectProd (y t)
          (fun R => ∑ i ∈ T.selectedSet A, (inst.f (insert i R) - inst.f R)) =
          ∑ i ∈ T.selectedSet A, expectProd (y t) (fun R => inst.f (insert i R) - inst.f R) := by
        unfold expectProd
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      linarith
    have hexp_A := expectProd_mono hp0 hp1 hpt
    have hlhs_A : expectProd inst.p (fun A => inst.f (T.selectedSet A) - g t) =
        inst.expectReward T - g t := by
      unfold StochSubmodMatroidInst.expectReward expectProd
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.mul_sum, prodWeight_sum_one, mul_one]
    have hrhs_A :
        expectProd inst.p (fun A =>
          ∑ i ∈ T.selectedSet A, expectProd (y t) (fun R => inst.f (insert i R) - inst.f R)) =
        g' t := by
      let m : Fin n → ℝ := fun i => expectProd (y t) (fun R => inst.f (insert i R) - inst.f R)
      have hcomm : expectProd inst.p (fun A => ∑ i ∈ T.selectedSet A, m i) =
          ∑ i : Fin n, inst.selectProb T i * m i := by
        unfold expectProd StochSubmodMatroidInst.selectProb
        calc ∑ A : Finset (Fin n), (∑ i ∈ T.selectedSet A, m i) * prodWeight inst.p A
            = ∑ A : Finset (Fin n), ∑ i : Fin n,
                ((if i ∈ T.selectedSet A then (1 : ℝ) else 0) * m i) * prodWeight inst.p A := by
              refine Finset.sum_congr rfl fun A _ => ?_
              rw [← Finset.sum_mul]
              congr 1
              rw [show (∑ i : Fin n, (if i ∈ T.selectedSet A then (1 : ℝ) else 0) * m i) =
                  ∑ i : Fin n, if i ∈ T.selectedSet A then m i else 0 by
                refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring]
              rw [Finset.sum_ite_mem Finset.univ (T.selectedSet A), Finset.univ_inter]
          _ = ∑ i : Fin n, ∑ A : Finset (Fin n),
                ((if i ∈ T.selectedSet A then (1 : ℝ) else 0) * m i) * prodWeight inst.p A :=
              Finset.sum_comm
          _ = ∑ i : Fin n,
                (∑ A : Finset (Fin n),
                  (if i ∈ T.selectedSet A then (1 : ℝ) else 0) * prodWeight inst.p A) * m i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun A _ => by ring
      rw [hcomm]
      dsimp only [g']
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inst.selectProb_eq hv i]
      dsimp only [m, a]
      rw [expectProd_marginal_eq_one_sub_mul_partialF]
      ring
    linarith
  -- Integrate `H(t) = exp t * (g t - OPT)` on `[0, 1]`.
  let H : ℝ → ℝ := fun t => Real.exp t * (g t - inst.expectReward T)
  have hH_deriv : ∀ t : ℝ, HasDerivAt H (Real.exp t * (g t - inst.expectReward T + g' t)) t := by
    intro t
    have hmul := (Real.hasDerivAt_exp t).mul ((hg_deriv t).sub (hasDerivAt_const t (inst.expectReward T)))
    exact hmul.congr_deriv (by dsimp only [Pi.sub_apply]; ring)
  have hH_mono : MonotoneOn H (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hH_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hH_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [(hH_deriv t).deriv]
    exact mul_nonneg (Real.exp_pos t).le (by linarith [hode t (interior_subset ht)])
  have h01 := hH_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only [H] at h01
  have hg0 : 0 ≤ g 0 := by
    have hy0 : y 0 = fun _ => 0 := by funext i; simp [y]
    have hzero : multilinearExt inst.f (fun _ => (0 : ℝ)) = inst.f ∅ := by
      unfold multilinearExt expectProd prodWeight prodWeightOn
      rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
      · simp
      · intro S _ hSne
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
        rw [Finset.prod_eq_zero hi rfl, zero_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [g]
    rw [hy0, hzero]
    exact inst.hf.1 ∅
  rw [Real.exp_zero, one_mul] at h01
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h1sub : (1 - Real.exp (-1)) * inst.expectReward T ≤ g 1 := by
    have hmul : (Real.exp 1 - 1) * inst.expectReward T ≤ Real.exp 1 * g 1 := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul hexp_pos.le
    have hlhs : (Real.exp 1 - 1) * inst.expectReward T / Real.exp 1 =
        (1 - Real.exp (-1)) * inst.expectReward T := by
      rw [Real.exp_neg]
      field_simp [hexp_pos.ne']
    have hrhs : Real.exp 1 * g 1 / Real.exp 1 = g 1 := by field_simp [hexp_pos.ne']
    linarith
  have hy1_le_a : ∀ i, y 1 i ≤ a i := fun i => by
    dsimp only [y]
    rw [neg_one_mul]
    have := Real.add_one_le_exp (-a i)
    linarith
  have hy1_nn : ∀ i, 0 ≤ y 1 i := fun i => by
    dsimp only [y]
    have hle : -1 * a i ≤ 0 := by linarith [ha0 i]
    linarith [Real.exp_le_one_iff.mpr hle]
  exact h1sub.trans (multilinearExt_mono_vec inst.hf.2.1 hy1_nn ha1 hy1_le_a)

end ModelAndTheorem2

/-! ## Section 2: Matroid Polytope Pipage Rounding & Tight `e / (e - 1)` Upper Bound -/

section PipageRoundingAndMainTheorem

/-- **Matroid Rank Submodularity (`matroidRankOf_submod`):**
For every `FinMatroid n` and subsets `A, B : Finset (Fin n)`,
`matroidRankOf M (A ∪ B) + matroidRankOf M (A ∩ B) ≤ matroidRankOf M A + matroidRankOf M B`. -/
theorem matroidRankOf_submod {n : ℕ} (M : FinMatroid n) (A B : Finset (Fin n)) :
    matroidRankOf M (A ∪ B) + matroidRankOf M (A ∩ B) ≤ matroidRankOf M A + matroidRankOf M B := by
  obtain ⟨I, hIAB, hI_ind, hI_card⟩ := exists_indep_eq_matroidRankOf M (A ∩ B)
  let cands := (A ∪ B).powerset.filter fun T => I ⊆ T ∧ M.IsIndep T
  have hI_mem : I ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hIAB.trans (Finset.inter_subset_left.trans Finset.subset_union_left)),
      Finset.Subset.rfl, hI_ind⟩
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image cands Finset.card ⟨I, hI_mem⟩
  rcases Finset.mem_filter.mp hJ_mem with ⟨hJ_pow, hIJ, hJ_ind⟩
  have hJ_sub : J ⊆ A ∪ B := Finset.mem_powerset.mp hJ_pow
  have hJ_card : J.card = matroidRankOf M (A ∪ B) := by
    apply le_antisymm (card_le_matroidRankOf M hJ_sub hJ_ind)
    obtain ⟨K, hK_sub, hK_ind, hK_card⟩ := exists_indep_eq_matroidRankOf M (A ∪ B)
    by_contra hlt
    have hlt' : J.card < K.card := by omega
    obtain ⟨e, heK, heJ, he_ind⟩ := finMatroid_indep_augment M hJ_ind hK_ind hlt'
    have he_mem : insert e J ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hK_sub heK, hJ_sub⟩),
        hIJ.trans (Finset.subset_insert e J), he_ind⟩
    have hle := hJ_max (insert e J) he_mem
    rw [Finset.card_insert_of_notMem heJ] at hle
    omega
  have hJA_le : (J ∩ A).card ≤ matroidRankOf M A :=
    card_le_matroidRankOf M Finset.inter_subset_right
      (matroidIndepSubset M Finset.inter_subset_left hJ_ind)
  have hJB_le : (J ∩ B).card ≤ matroidRankOf M B :=
    card_le_matroidRankOf M Finset.inter_subset_right
      (matroidIndepSubset M Finset.inter_subset_left hJ_ind)
  have hunion : (J ∩ A) ∪ (J ∩ B) = J := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; rcases Finset.mem_union.mp (hJ_sub hx) with hA | hB
      · exact Or.inl ⟨hx, hA⟩
      · exact Or.inr ⟨hx, hB⟩
  have hinter_ge : I.card ≤ ((J ∩ A) ∩ (J ∩ B)).card := by
    refine Finset.card_le_card fun x hx => ?_
    rcases Finset.mem_inter.mp (hIAB hx) with ⟨hxA, hxB⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hIJ hx, hxA⟩,
      Finset.mem_inter.mpr ⟨hIJ hx, hxB⟩⟩
  have hcard_id := Finset.card_union_add_card_inter (J ∩ A) (J ∩ B)
  rw [hunion, hJ_card] at hcard_id
  omega

/-- Bilinear expansion of `multilinearExt f` in two distinct coordinates `i ≠ j`, proving swap
convexity along `e_i - e_j` for submodular `f`. -/
lemma multilinearExt_swap_convex {n : ℕ} {f : Finset (Fin n) → ℝ} (hsub : IsSubmodFn f)
    {p z : Fin n → ℝ} (hp0 : ∀ k, 0 ≤ p k)
    (hz0 : ∀ k, 0 ≤ p k * z k) (hz1 : ∀ k, p k * z k ≤ 1)
    {i j : Fin n} (hij : i ≠ j) (δ : ℝ) :
    let x : Fin n → ℝ := fun k => p k * z k
    let zPlus : Fin n → ℝ := Function.update (Function.update z i (z i + δ)) j (z j - δ)
    let zMinus : Fin n → ℝ := Function.update (Function.update z i (z i - δ)) j (z j + δ)
    2 * multilinearExt f x ≤
      multilinearExt f (fun k => p k * zPlus k) + multilinearExt f (fun k => p k * zMinus k) := by
  intro x zPlus zMinus
  let U : Finset (Fin n) := (Finset.univ.erase j).erase i
  have hiU : i ∉ U := Finset.notMem_erase i _
  have hjU : j ∉ U := fun h => (Finset.notMem_erase j Finset.univ) (Finset.mem_of_mem_erase h)
  have hU_eq : insert i U = Finset.univ.erase j :=
    Finset.insert_erase (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  -- Express `multilinearExt f (update (update x i a) j b)` explicitly as `A + B a + C b + D a b`.
  let D : ℝ := expectProdOn U x fun S =>
    (f (insert j (insert i S)) - f (insert i S)) - (f (insert j S) - f S)
  have hD_le : D ≤ 0 := by
    dsimp only [D]; unfold expectProdOn
    refine Finset.sum_nonpos fun S hS => ?_
    have hiS : i ∉ S := fun h => hiU (Finset.mem_powerset.mp hS h)
    have hjS : j ∉ S := fun h => hjU (Finset.mem_powerset.mp hS h)
    have hj_ins : j ∉ insert i S := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hij.symm, hjS⟩
    have hdim := MeasuredContinuousGreedyMatroidCore.submod_diminishing_returns hsub
      (Finset.subset_insert i S) hj_ins
    have hpw : 0 ≤ prodWeightOn U x S :=
      prodWeightOn_nonneg (fun k _ => hz0 k) (fun k _ => hz1 k) (Finset.mem_powerset.mp hS)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpw
  have hexpand : ∀ a b : ℝ,
      multilinearExt f (Function.update (Function.update x i a) j b) =
        multilinearExt f (Function.update (Function.update x i 0) j 0) +
        a * MeasuredContinuousGreedyMatroidCore.partialF f (Function.update x j 0) i +
        b * expectProdOn U x (fun S => f (insert j S) - f S) +
        (a * b) * D := by
    intro a b
    let xab := Function.update (Function.update x i a) j b
    have h1 := MeasuredContinuousGreedyMatroidCore.multilinearExt_eq_update_zero f xab j
    change multilinearExt f xab =
      multilinearExt f (Function.update xab j 0) +
        xab j * MeasuredContinuousGreedyMatroidCore.partialF f xab j at h1
    have hxab_j : xab j = b := by simp [xab]
    have hxab_j0 : Function.update xab j 0 = Function.update (Function.update x j 0) i a := by
      ext k; by_cases hkj : k = j
      · subst hkj; simp [xab, hij.symm]
      · by_cases hki : k = i
        · subst hki; simp [xab, hkj]
        · simp [xab, hkj, hki]
    have h2 := MeasuredContinuousGreedyMatroidCore.multilinearExt_affine_coord f
      (Function.update x j 0) i a
    change multilinearExt f (Function.update (Function.update x j 0) i a) =
      multilinearExt f (Function.update (Function.update x j 0) i 0) +
        a * MeasuredContinuousGreedyMatroidCore.partialF f (Function.update x j 0) i at h2
    have hswap0 : Function.update (Function.update x j 0) i 0 =
        Function.update (Function.update x i 0) j 0 := by
      ext k; by_cases hki : k = i
      · subst hki; simp [hij]
      · by_cases hkj : k = j
        · subst hkj; simp [hki]
        · simp [hki, hkj]
    have hpart_j : MeasuredContinuousGreedyMatroidCore.partialF f xab j =
        expectProdOn U x (fun S => f (insert j S) - f S) + a * D := by
      have hpeq : MeasuredContinuousGreedyMatroidCore.partialF f xab j =
          expectProdOn (Finset.univ.erase j) xab (fun S => f (insert j S) - f S) := by
        unfold MeasuredContinuousGreedyMatroidCore.partialF expectProdOn prodWeightOn
        refine Finset.sum_congr rfl fun S _ => by ring
      rw [hpeq, ← hU_eq, expectProdOn_insert hiU]
      have hxab_i : xab i = a := by
        dsimp only [xab]; rw [Function.update_of_ne hij, Function.update_self]
      have hpw_eq : ∀ S ⊆ U, prodWeightOn U xab S = prodWeightOn U x S := by
        intro S hSU
        unfold prodWeightOn
        congr 1
        · refine Finset.prod_congr rfl fun k hk => ?_
          have hki : k ≠ i := fun h => hiU (h ▸ hSU hk)
          have hkj : k ≠ j := fun h => hjU (h ▸ hSU hk)
          dsimp only [xab]; rw [Function.update_of_ne hkj, Function.update_of_ne hki]
        · refine Finset.prod_congr rfl fun k hk => ?_
          have hkU : k ∈ U := (Finset.mem_sdiff.mp hk).1
          have hki : k ≠ i := fun h => hiU (h ▸ hkU)
          have hkj : k ≠ j := fun h => hjU (h ▸ hkU)
          dsimp only [xab]; rw [Function.update_of_ne hkj, Function.update_of_ne hki]
      have he1 : expectProdOn U xab (fun S => f (insert j (insert i S)) - f (insert i S)) =
          expectProdOn U x (fun S => f (insert j (insert i S)) - f (insert i S)) := by
        unfold expectProdOn
        refine Finset.sum_congr rfl fun S hS => by rw [hpw_eq S (Finset.mem_powerset.mp hS)]
      have he2 : expectProdOn U xab (fun S => f (insert j S) - f S) =
          expectProdOn U x (fun S => f (insert j S) - f S) := by
        unfold expectProdOn
        refine Finset.sum_congr rfl fun S hS => by rw [hpw_eq S (Finset.mem_powerset.mp hS)]
      rw [hxab_i, he1, he2]
      have hD_exp : D = expectProdOn U x (fun S => f (insert j (insert i S)) - f (insert i S)) -
          expectProdOn U x (fun S => f (insert j S) - f S) := by
        dsimp only [D]; unfold expectProdOn
        simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [hD_exp]
      ring
    rw [h1, hxab_j, hxab_j0, h2, hswap0, hpart_j]
    ring
  have hcur : x = Function.update (Function.update x i (x i)) j (x j) := by
    ext k; by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hki : k = i
      · subst hki; simp [hkj]
      · simp [hkj]
  have hpl : (fun k => p k * zPlus k) =
      Function.update (Function.update x i (x i + p i * δ)) j (x j - p j * δ) := by
    ext k; dsimp only [x, zPlus]
    by_cases hkj : k = j
    · subst hkj; simp; ring
    · by_cases hki : k = i
      · subst hki; simp [hkj]; ring
      · simp [hkj, hki]
  have hmi : (fun k => p k * zMinus k) =
      Function.update (Function.update x i (x i - p i * δ)) j (x j + p j * δ) := by
    ext k; dsimp only [x, zMinus]
    by_cases hkj : k = j
    · subst hkj; simp; ring
    · by_cases hki : k = i
      · subst hki; simp [hkj]; ring
      · simp [hkj, hki]
  conv_lhs => rw [hcur]
  rw [hpl, hmi, hexpand (x i) (x j), hexpand (x i + p i * δ) (x j - p j * δ),
    hexpand (x i - p i * δ) (x j + p j * δ)]
  have hsq : 0 ≤ p i * p j * δ ^ 2 := mul_nonneg (mul_nonneg (hp0 i) (hp0 j)) (sq_nonneg δ)
  have hterm : 0 ≤ -(2 * (p i * p j * δ ^ 2) * D) := by nlinarith
  nlinarith

/-- **Matroid Polytope Pipage Rounding via Compactness (`matroid_pipage_rounding`):**
For any `FinMatroid n`, monotone submodular `f`, `p ∈ [0, 1]^n`, and fractional point
`x ∈ P(M)`, there exists an independent set `I` of `M` (`M.IsIndep I`) satisfying
`multilinearExt f (fun i => p i * x i) ≤ multilinearExt f (fun i => p i * if i ∈ I then 1 else 0)`. -/
theorem matroid_pipage_rounding {n : ℕ} (M : FinMatroid n) {f : Finset (Fin n) → ℝ}
    (hmono : IsMonotoneFn f) (hsub : IsSubmodFn f)
    {p : Fin n → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {x : Fin n → ℝ} (hx : InMatroidPolytope M x) :
    ∃ I : Finset (Fin n), M.IsIndep I ∧
      multilinearExt f (fun i => p i * x i) ≤
        multilinearExt f (fun i => p i * if i ∈ I then 1 else 0) := by
  let P : Set (Fin n → ℝ) := { z : Fin n → ℝ | InMatroidPolytope M z }
  let Fp : (Fin n → ℝ) → ℝ := fun z => multilinearExt f (fun i => p i * z i)
  let Φ : (Fin n → ℝ) → ℝ := fun z => ∑ i : Fin n, (z i) ^ 2
  have hP_closed : IsClosed P := by
    have heq : P = (⋂ i : Fin n, { z : Fin n → ℝ | 0 ≤ z i }) ∩
        (⋂ i : Fin n, { z : Fin n → ℝ | z i ≤ 1 }) ∩
        (⋂ S : Finset (Fin n), { z : Fin n → ℝ | ∑ i ∈ S, z i ≤ (matroidRankOf M S : ℝ) }) := by
      ext z; simp only [P, InMatroidPolytope, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨fun i => (h1 i).1, fun i => (h1 i).2⟩, h2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨fun i => ⟨h1 i, h2 i⟩, h3⟩
    rw [heq]
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const)).inter
      (isClosed_iInter fun S => isClosed_le (continuous_finsetSum S fun i _ => continuous_apply i)
        continuous_const)
  have hP_sub : P ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1 :=
    fun z hz i _ => hz.1 i
  have hP_comp : IsCompact P :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hP_closed hP_sub
  have hFp_cont : Continuous Fp := by
    dsimp only [Fp]; unfold multilinearExt expectProd prodWeight prodWeightOn
    refine continuous_finsetSum _ fun S _ => continuous_const.mul ?_
    refine (continuous_finsetProd _ fun i _ => continuous_const.mul (continuous_apply i)).mul
      (continuous_finsetProd _ fun i _ => continuous_const.sub
        (continuous_const.mul (continuous_apply i)))
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  obtain ⟨z0, hz0_mem, hz0_max⟩ := hP_comp.exists_isMaxOn ⟨x, hx⟩ hFp_cont.continuousOn
  let Mset : Set (Fin n → ℝ) := { z ∈ P | Fp z = Fp z0 }
  have hM_closed : IsClosed Mset := hP_closed.inter (isClosed_eq hFp_cont continuous_const)
  have hM_comp : IsCompact Mset := hP_comp.of_isClosed_subset hM_closed (fun _ hz => hz.1)
  obtain ⟨zStar, hzStar_mem, hzStar_max⟩ :=
    hM_comp.exists_isMaxOn ⟨z0, hz0_mem, rfl⟩ hΦ_cont.continuousOn
  have hzStar_P : InMatroidPolytope M zStar := hzStar_mem.1
  have hzStar_val : Fp zStar = Fp z0 := hzStar_mem.2
  -- Show every coordinate of `zStar` is `0` or `1`.
  have hintegral : ∀ i : Fin n, zStar i = 0 ∨ zStar i = 1 := by
    by_contra hnot
    push Not at hnot
    let Frac : Finset (Fin n) := Finset.univ.filter fun i => 0 < zStar i ∧ zStar i < 1
    have hFrac_ne : Frac.Nonempty := by
      obtain ⟨i, hi0, hi1⟩ := hnot
      have hb := hzStar_P.1 i
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        lt_of_le_of_ne hb.1 (Ne.symm hi0), lt_of_le_of_ne hb.2 hi1⟩⟩
    let Tight : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun S => ∑ k ∈ S, zStar k = (matroidRankOf M S : ℝ)
    let TightFrac : Finset (Finset (Fin n)) := Tight.filter fun S => (S ∩ Frac).Nonempty
    by_cases hTF : TightFrac.Nonempty
    · -- Case B: Choose minimum-cardinality tight set `T` containing at least one fractional coord.
      obtain ⟨T, hT_mem, hT_min⟩ := Finset.exists_min_image TightFrac Finset.card hTF
      rcases Finset.mem_filter.mp hT_mem with ⟨hT_tight, hT_frac⟩
      have hT_eq : ∑ k ∈ T, zStar k = (matroidRankOf M T : ℝ) := (Finset.mem_filter.mp hT_tight).2
      obtain ⟨i, hi_inter⟩ := hT_frac
      rcases Finset.mem_inter.mp hi_inter with ⟨hiT, hiF⟩
      rcases (Finset.mem_filter.mp hiF).2 with ⟨hi0, hi1⟩
      -- Subclaim 1: `T` contains a second fractional coordinate `j ≠ i`.
      have hex_j : ∃ j ∈ T, j ≠ i ∧ 0 < zStar j ∧ zStar j < 1 := by
        by_contra hno
        push Not at hno
        have hall_int : ∀ k ∈ T.erase i, zStar k = 0 ∨ zStar k = 1 := by
          intro k hk
          rcases Finset.mem_erase.mp hk with ⟨hki, hkT⟩
          have hb := hzStar_P.1 k
          by_cases hk0 : zStar k = 0
          · exact Or.inl hk0
          · have hpos : 0 < zStar k := lt_of_le_of_ne hb.1 (Ne.symm hk0)
            have hge1 : 1 ≤ zStar k := hno k hkT hki hpos
            exact Or.inr (le_antisymm hb.2 hge1)
        let ones := (T.erase i).filter fun k => zStar k = 1
        have hsum_er : ∑ k ∈ T.erase i, zStar k = (ones.card : ℝ) := by
          have hite : ∑ k ∈ T.erase i, zStar k =
              ∑ k ∈ T.erase i, if zStar k = 1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rcases hall_int k hk with hk0 | hk1
            · simp [hk0]
            · simp [hk1]
          rw [hite, ← Finset.sum_filter]
          simp [ones]
        have hsum_T : ∑ k ∈ T, zStar k = zStar i + (ones.card : ℝ) := by
          rw [← Finset.add_sum_erase T zStar hiT, hsum_er]
        have hnat_lt1 : (ones.card : ℝ) < (matroidRankOf M T : ℝ) := by linarith
        have hnat_lt2 : (matroidRankOf M T : ℝ) < (ones.card : ℝ) + 1 := by linarith
        have h1 : ones.card < matroidRankOf M T := Nat.cast_lt.mp hnat_lt1
        have h2 : matroidRankOf M T < ones.card + 1 := by
          have : (matroidRankOf M T : ℝ) < ((ones.card + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact Nat.cast_lt.mp this
        omega
      obtain ⟨j, hjT, hji, hj0, hj1⟩ := hex_j
      have hij : i ≠ j := hji.symm
      -- Subclaim 2: Intersection of tight sets is tight (by matroid rank submodularity).
      have htight_inter : ∀ A B : Finset (Fin n), A ∈ Tight → B ∈ Tight → A ∩ B ∈ Tight := by
        intro A B hA hB
        have hAe : ∑ k ∈ A, zStar k = (matroidRankOf M A : ℝ) := (Finset.mem_filter.mp hA).2
        have hBe : ∑ k ∈ B, zStar k = (matroidRankOf M B : ℝ) := (Finset.mem_filter.mp hB).2
        have hsum_ui : (∑ k ∈ A ∪ B, zStar k) + (∑ k ∈ A ∩ B, zStar k) =
            (∑ k ∈ A, zStar k) + (∑ k ∈ B, zStar k) := Finset.sum_union_inter
        have hle_u := hzStar_P.2 (A ∪ B)
        have hle_i := hzStar_P.2 (A ∩ B)
        have hsubm : (matroidRankOf M (A ∪ B) : ℝ) + (matroidRankOf M (A ∩ B) : ℝ) ≤
            (matroidRankOf M A : ℝ) + (matroidRankOf M B : ℝ) := by
          exact_mod_cast matroidRankOf_submod M A B
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      -- Subclaim 3: No tight set separates `i` and `j`.
      have hno_sep : ∀ S : Finset (Fin n), S ∈ Tight → (i ∈ S ↔ j ∈ S) := by
        intro S hS
        constructor
        · intro hiS
          by_contra hjS
          have hST_tight : S ∩ T ∈ Tight := htight_inter S T hS hT_tight
          have hST_frac : S ∩ T ∈ TightFrac := Finset.mem_filter.mpr
            ⟨hST_tight, ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hiS, hiT⟩, hiF⟩⟩⟩
          have hlt_card : (S ∩ T).card < T.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq =>
              hjS (Finset.mem_inter.mp (heq.symm ▸ hjT)).1⟩)
          have hge := hT_min (S ∩ T) hST_frac
          omega
        · intro hjS
          by_contra hiS
          have hST_tight : S ∩ T ∈ Tight := htight_inter S T hS hT_tight
          have hjF : j ∈ Frac := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hj1⟩
          have hST_frac : S ∩ T ∈ TightFrac := Finset.mem_filter.mpr
            ⟨hST_tight, ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hjS, hjT⟩, hjF⟩⟩⟩
          have hlt_card : (S ∩ T).card < T.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq =>
              hiS (Finset.mem_inter.mp (heq.symm ▸ hiT)).1⟩)
          have hge := hT_min (S ∩ T) hST_frac
          omega
      -- Subclaim 4: Pick `δ > 0` keeping both `zPlus = zStar + δ(e_i - e_j)` and `zMinus` in `P`.
      let NonTight : Finset (Finset (Fin n)) := Finset.univ.filter fun S => S ∉ Tight
      let slack : Finset (Fin n) → ℝ := fun S => (matroidRankOf M S : ℝ) - ∑ k ∈ S, zStar k
      have hslack_pos : ∀ S ∈ NonTight, 0 < slack S := by
        intro S hS
        have hnotT : S ∉ Tight := (Finset.mem_filter.mp hS).2
        have hne : ∑ k ∈ S, zStar k ≠ (matroidRankOf M S : ℝ) := fun h =>
          hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩)
        exact sub_pos.mpr (lt_of_le_of_ne (hzStar_P.2 S) hne)
      let δ_box : ℝ := min (min (zStar i) (1 - zStar i)) (min (zStar j) (1 - zStar j))
      have hδ_box_pos : 0 < δ_box :=
        lt_min (lt_min hi0 (sub_pos.mpr hi1)) (lt_min hj0 (sub_pos.mpr hj1))
      have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ_box ∧ ∀ S ∈ NonTight, δ ≤ slack S := by
        by_cases hNT : NonTight.Nonempty
        · obtain ⟨S0, hS0, hS0_min⟩ := Finset.exists_min_image NonTight slack hNT
          refine ⟨min δ_box (slack S0), lt_min hδ_box_pos (hslack_pos S0 hS0), min_le_left _ _,
            fun S hS => (min_le_right _ _).trans (hS0_min S hS)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hNT
          exact ⟨δ_box, hδ_box_pos, le_rfl, fun S hS => by rw [hNT] at hS; simp at hS⟩
      obtain ⟨δ, hδ_pos, hδ_box, hδ_slack⟩ := hδ_ex
      let zPlus : Fin n → ℝ := Function.update (Function.update zStar i (zStar i + δ)) j (zStar j - δ)
      let zMinus : Fin n → ℝ := Function.update (Function.update zStar i (zStar i - δ)) j (zStar j + δ)
      have hsum_step : ∀ (S : Finset (Fin n)) (ε : ℝ),
          ∑ k ∈ S, Function.update (Function.update zStar i (zStar i + ε)) j (zStar j - ε) k =
          (∑ k ∈ S, zStar k) + (if i ∈ S then ε else 0) - (if j ∈ S then ε else 0) := by
        intro S ε
        have hdiff : ∀ k : Fin n,
            Function.update (Function.update zStar i (zStar i + ε)) j (zStar j - ε) k =
            zStar k + (if k = i then ε else 0) - (if k = j then ε else 0) := by
          intro k
          by_cases hkj : k = j
          · subst hkj; simp [hij.symm]
          · by_cases hki : k = i
            · subst hki; simp [hkj]
            · simp [hkj, hki]
        simp_rw [hdiff, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have s1 : ∑ k ∈ S, (if k = i then ε else 0) = if i ∈ S then ε else 0 := by
          simp
        have s2 : ∑ k ∈ S, (if k = j then ε else 0) = if j ∈ S then ε else 0 := by
          simp
        rw [s1, s2]
      have hzPlus_P : zPlus ∈ P := by
        refine ⟨fun k => ?_, fun S => ?_⟩
        · dsimp only [zPlus]
          by_cases hkj : k = j
          · rw [hkj, Function.update_self]
            have h1 : δ ≤ zStar j := hδ_box.trans ((min_le_right _ _).trans (min_le_left _ _))
            constructor <;> linarith
          · by_cases hki : k = i
            · rw [hki, Function.update_of_ne hij, Function.update_self]
              have h1 : δ ≤ 1 - zStar i := hδ_box.trans ((min_le_left _ _).trans (min_le_right _ _))
              constructor <;> linarith
            · simp only [Function.update_of_ne hkj, Function.update_of_ne hki]; exact hzStar_P.1 k
        · dsimp only [zPlus]
          rw [hsum_step S δ]
          by_cases hST : S ∈ Tight
          · have hiff := hno_sep S hST
            have heq : (if i ∈ S then δ else 0) - (if j ∈ S then δ else 0) = 0 := by
              by_cases hiS : i ∈ S
              · simp [hiS, hiff.mp hiS]
              · simp [hiS, show j ∉ S from fun h => hiS (hiff.mpr h)]
            have hTeq : ∑ k ∈ S, zStar k = (matroidRankOf M S : ℝ) := (Finset.mem_filter.mp hST).2
            linarith
          · have hsl := hδ_slack S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hST⟩)
            dsimp only [slack] at hsl
            have hinc : (if i ∈ S then δ else 0) - (if j ∈ S then δ else 0) ≤ δ := by
              split_ifs <;> linarith
            linarith
      have hzMinus_P : zMinus ∈ P := by
        refine ⟨fun k => ?_, fun S => ?_⟩
        · dsimp only [zMinus]
          by_cases hkj : k = j
          · rw [hkj, Function.update_self]
            have h1 : δ ≤ 1 - zStar j := hδ_box.trans ((min_le_right _ _).trans (min_le_right _ _))
            constructor <;> linarith
          · by_cases hki : k = i
            · rw [hki, Function.update_of_ne hij, Function.update_self]
              have h1 : δ ≤ zStar i := hδ_box.trans ((min_le_left _ _).trans (min_le_left _ _))
              constructor <;> linarith
            · simp only [Function.update_of_ne hkj, Function.update_of_ne hki]; exact hzStar_P.1 k
        · dsimp only [zMinus]
          have hrew : Function.update (Function.update zStar i (zStar i - δ)) j (zStar j + δ) =
              Function.update (Function.update zStar i (zStar i + (-δ))) j (zStar j - (-δ)) := by
            ext k; by_cases hkj : k = j
            · subst hkj; simp
            · by_cases hki : k = i
              · subst hki; simp [hkj]; ring
              · simp [hkj, hki]
          rw [hrew, hsum_step S (-δ)]
          by_cases hST : S ∈ Tight
          · have hiff := hno_sep S hST
            have heq : (if i ∈ S then -δ else 0) - (if j ∈ S then -δ else 0) = 0 := by
              by_cases hiS : i ∈ S
              · simp [hiS, hiff.mp hiS]
              · simp [hiS, show j ∉ S from fun h => hiS (hiff.mpr h)]
            have hTeq : ∑ k ∈ S, zStar k = (matroidRankOf M S : ℝ) := (Finset.mem_filter.mp hST).2
            linarith
          · have hsl := hδ_slack S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hST⟩)
            dsimp only [slack] at hsl
            have hinc : (if i ∈ S then -δ else 0) - (if j ∈ S then -δ else 0) ≤ δ := by
              split_ifs <;> linarith
            linarith
      -- Swap convexity puts BOTH `zPlus` and `zMinus` in `Mset`, strictly increasing `Φ`!
      have hconv := multilinearExt_swap_convex hsub hp0
        (fun k => mul_nonneg (hp0 k) (hzStar_P.1 k).1)
        (fun k => mul_le_of_le_one_left (hzStar_P.1 k).1 (hp1 k) |>.trans (hzStar_P.1 k).2)
        hij δ
      have hFp_plus_le : Fp zPlus ≤ Fp z0 := hz0_max hzPlus_P
      have hFp_minus_le : Fp zMinus ≤ Fp z0 := hz0_max hzMinus_P
      have hzPlus_M : zPlus ∈ Mset := ⟨hzPlus_P, by dsimp only [Fp] at *; linarith⟩
      have hzMinus_M : zMinus ∈ Mset := ⟨hzMinus_P, by dsimp only [Fp] at *; linarith⟩
      have hΦ_plus_le : Φ zPlus ≤ Φ zStar := hzStar_max hzPlus_M
      have hΦ_minus_le : Φ zMinus ≤ Φ zStar := hzStar_max hzMinus_M
      have hΦ_sum : Φ zPlus + Φ zMinus = 2 * Φ zStar + 4 * δ ^ 2 := by
        dsimp only [Φ]
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ k : Fin n,
            zPlus k ^ 2 + zMinus k ^ 2 =
            2 * zStar k ^ 2 + (if k = i then 2 * δ ^ 2 else 0) + (if k = j then 2 * δ ^ 2 else 0) := by
          intro k
          dsimp only [zPlus, zMinus]
          by_cases hkj : k = j
          · subst hkj; simp [hij.symm]; ring
          · by_cases hki : k = i
            · subst hki; simp [hkj]; ring
            · simp [hkj, hki]; ring
        simp_rw [hterm, Finset.sum_add_distrib]
        rw [← Finset.mul_sum]
        simp
        ring
      nlinarith [sq_pos_of_pos hδ_pos]
    · -- Case A: No tight set contains any fractional coordinate; increase `zStar i` by `δ > 0`!
      rw [Finset.not_nonempty_iff_eq_empty] at hTF
      obtain ⟨i, hiF⟩ := hFrac_ne
      rcases (Finset.mem_filter.mp hiF).2 with ⟨hi0, hi1⟩
      let ContI : Finset (Finset (Fin n)) := Finset.univ.filter fun S => i ∈ S
      let slack : Finset (Fin n) → ℝ := fun S => (matroidRankOf M S : ℝ) - ∑ k ∈ S, zStar k
      have hslack_pos : ∀ S ∈ ContI, 0 < slack S := by
        intro S hS
        have hiS : i ∈ S := (Finset.mem_filter.mp hS).2
        have hnotT : S ∉ Tight := fun hST => by
          have hmem : S ∈ TightFrac := Finset.mem_filter.mpr
            ⟨hST, ⟨i, Finset.mem_inter.mpr ⟨hiS, hiF⟩⟩⟩
          rw [hTF] at hmem; simp at hmem
        have hne : ∑ k ∈ S, zStar k ≠ (matroidRankOf M S : ℝ) := fun h =>
          hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩)
        exact sub_pos.mpr (lt_of_le_of_ne (hzStar_P.2 S) hne)
      have hCI_ne : ContI.Nonempty := ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self i⟩⟩
      obtain ⟨S0, hS0, hS0_min⟩ := Finset.exists_min_image ContI slack hCI_ne
      let δ : ℝ := min (1 - zStar i) (slack S0)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hi1) (hslack_pos S0 hS0)
      let z' : Fin n → ℝ := Function.update zStar i (zStar i + δ)
      have hz'_P : z' ∈ P := by
        refine ⟨fun k => ?_, fun S => ?_⟩
        · dsimp only [z']
          by_cases hki : k = i
          · rw [hki, Function.update_self]
            constructor <;> linarith [min_le_left (1 - zStar i) (slack S0)]
          · simp only [Function.update_of_ne hki]; exact hzStar_P.1 k
        · dsimp only [z']
          by_cases hiS : i ∈ S
          · have hsum : ∑ k ∈ S, Function.update zStar i (zStar i + δ) k =
                (∑ k ∈ S, zStar k) + δ := by
              rw [← Finset.add_sum_erase S _ hiS, ← Finset.add_sum_erase S zStar hiS,
                Function.update_self]
              have her : ∑ k ∈ S.erase i, Function.update zStar i (zStar i + δ) k =
                  ∑ k ∈ S.erase i, zStar k :=
                Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
              rw [her]; ring
            rw [hsum]
            have hsl := hS0_min S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hiS⟩)
            have hle_sl : δ ≤ slack S := (min_le_right _ _).trans hsl
            dsimp only [slack] at hle_sl
            linarith
          · have hsum : ∑ k ∈ S, Function.update zStar i (zStar i + δ) k = ∑ k ∈ S, zStar k :=
              Finset.sum_congr rfl fun k hk => by
                have hne : k ≠ i := fun h => hiS (h ▸ hk)
                exact Function.update_of_ne hne _ _
            rw [hsum]; exact hzStar_P.2 S
      have hFp_ge : Fp zStar ≤ Fp z' :=
        multilinearExt_mono_vec hmono
          (fun k => mul_nonneg (hp0 k) (hzStar_P.1 k).1)
          (fun k => mul_le_of_le_one_left (hz'_P.1 k).1 (hp1 k) |>.trans (hz'_P.1 k).2)
          (fun k => by
            dsimp only [z']
            by_cases hki : k = i
            · rw [hki, Function.update_self]; nlinarith [hp0 i]
            · simp only [Function.update_of_ne hki]; exact le_rfl)
      have hz'_M : z' ∈ Mset := ⟨hz'_P, le_antisymm (hz0_max hz'_P) (hzStar_val ▸ hFp_ge)⟩
      have hΦ_le : Φ z' ≤ Φ zStar := hzStar_max hz'_M
      have hΦ_gt : Φ zStar < Φ z' := by
        dsimp only [Φ, z']
        rw [← Finset.add_sum_erase Finset.univ (fun k => (Function.update zStar i (zStar i + δ) k) ^ 2)
          (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun k => (zStar k) ^ 2) (Finset.mem_univ i),
          Function.update_self]
        have her : ∑ k ∈ Finset.univ.erase i, (Function.update zStar i (zStar i + δ) k) ^ 2 =
            ∑ k ∈ Finset.univ.erase i, (zStar k) ^ 2 :=
          Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
        rw [her]
        nlinarith [sq_pos_of_pos hδ_pos]
      linarith
  -- Construct independent set `I := { i | zStar i = 1 }`.
  let I : Finset (Fin n) := Finset.univ.filter fun i => zStar i = 1
  have hzStar_ind : ∀ i : Fin n, zStar i = if i ∈ I then 1 else 0 := fun i => by
    rcases hintegral i with h0 | h1
    · have hiI : i ∉ I := by simp [I, h0]
      simp [hiI, h0]
    · have hiI : i ∈ I := by simp [I, h1]
      simp [hiI, h1]
  have hI_card_le : I.card ≤ matroidRankOf M I := by
    have hsum := hzStar_P.2 I
    have heq : ∑ i ∈ I, zStar i = (I.card : ℝ) := by
      have h1 : ∑ i ∈ I, zStar i = ∑ i ∈ I, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi => by rw [hzStar_ind i]; simp [hi]
      rw [h1]; simp
    rw [heq] at hsum
    exact Nat.cast_le.mp hsum
  have hI_ind : M.IsIndep I := by
    obtain ⟨J, hJI, hJ_ind, hJ_card⟩ := exists_indep_eq_matroidRankOf M I
    have hJI_eq : J = I := Finset.eq_of_subset_of_card_le hJI (by omega)
    exact hJI_eq ▸ hJ_ind
  refine ⟨I, hI_ind, ?_⟩
  have hx_le : Fp x ≤ Fp zStar := hzStar_val.symm ▸ hz0_max hx
  dsimp only [Fp] at hx_le
  have hfun : (fun i : Fin n => p i * zStar i) = fun i => p i * if i ∈ I then 1 else 0 := by
    funext i; rw [hzStar_ind i]
  rwa [hfun] at hx_le

/-- **Asadpour–Nazerzadeh '16 Main Theorem (`an16_submodular_matroid_adaptivity_gap`):**
For every stochastic monotone submodular maximization instance over a matroid `M` and every
valid adaptive probing tree `T`, there exists an independent set `I` of `M` satisfying
`expectReward T ≤ (Real.exp 1 / (Real.exp 1 - 1)) * nonAdapVal I`. -/
theorem an16_submodular_matroid_adaptivity_gap {n : ℕ} (inst : StochSubmodMatroidInst n)
    {T : SubmodProbeTree n} (hv : T.Valid inst.M ∅) :
    ∃ I : Finset (Fin n), inst.M.IsIndep I ∧
      inst.expectReward T ≤ (Real.exp 1 / (Real.exp 1 - 1)) * inst.nonAdapVal I := by
  have hthm2 := an16_theorem2_multilinear_lb inst hv
  have hxP := inst.probeProb_in_matroidPolytope hv
  obtain ⟨I, hI, hpip⟩ := matroid_pipage_rounding inst.M inst.hf.2.1 inst.hf.2.2
    (fun i => (inst.p_bounds i).1) (fun i => (inst.p_bounds i).2) hxP
  rw [← inst.nonAdapVal_eq_multilinearExt I] at hpip
  refine ⟨I, hI, ?_⟩
  have hexp_gt1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hden_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr hexp_gt1
  have hfac_pos : 0 < Real.exp 1 / (Real.exp 1 - 1) := div_pos (Real.exp_pos 1) hden_pos
  have h1sub : (1 - Real.exp (-1)) * inst.expectReward T ≤ inst.nonAdapVal I := hthm2.trans hpip
  have hmul := mul_le_mul_of_nonneg_left h1sub hfac_pos.le
  have hcancel : Real.exp 1 / (Real.exp 1 - 1) * ((1 - Real.exp (-1)) * inst.expectReward T) =
      inst.expectReward T := by
    rw [Real.exp_neg]
    have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [hexp_ne, hden_pos.ne']
  linarith

/-- Direct bridge connecting AN '16 Theorem 2's fractional multilinear solution `p ⊙ x` on `P(M)`
to live `PNP.ContentionResolutionSubmodularCore` monotone CRS rounding (`cvz14_matroid_monotone_crs_exists`)
and `PNP.MeasuredContinuousGreedyMatroidCore` non-monotone continuous-greedy theory. -/
theorem an16_bridge_crs_and_measured_cg {n : ℕ} (inst : StochSubmodMatroidInst n)
    {T : SubmodProbeTree n} (hv : T.Valid inst.M ∅) :
    ∃ π : CRScheme inst.M.IsIndep,
      IsMonotoneCRS π ∧
      (∀ i : Fin n, 0 < inst.probeProb T i →
        1 - Real.exp (-1) ≤ π.condAcceptProb (inst.probeProb T) i) ∧
      (1 - Real.exp (-1)) * inst.expectReward T ≤
        multilinearExt inst.f (fun i => inst.p i * inst.probeProb T i) := by
  have hxP := inst.probeProb_in_matroidPolytope hv
  obtain ⟨π, hmono, hcond⟩ := cvz14_matroid_monotone_crs_exists inst.M hxP zero_lt_one le_rfl
  refine ⟨π, hmono, fun i hi => ?_, an16_theorem2_multilinear_lb inst hv⟩
  have h1 := hcond i hi
  simpa using h1

end PipageRoundingAndMainTheorem

/-! ## Section 3: Tightness Family (`e / (e - 1)` Asymptotic Lower Bound) -/

section TightnessFamily

/-- Uniform matroid `U_{k, N}` on `Fin N` when `k ≤ N`: bases are all `k`-element subsets. -/
def uniformMatroid (k N : ℕ) (hk : k ≤ N) : FinMatroid N where
  rank := k
  bases := Finset.univ.filter fun B : Finset (Fin N) => B.card = k
  nonempty := by
    obtain ⟨B, -, hBc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
      (by simpa using hk)
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBc⟩⟩
  homog _ hB := (Finset.mem_filter.mp hB).2
  mconvex X hX Y hY i hiX hiY := by
    have hXc : X.card = k := (Finset.mem_filter.mp hX).2
    have hYc : Y.card = k := (Finset.mem_filter.mp hY).2
    have hne : (Y \ X).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hiY ((Finset.eq_of_subset_of_card_le h (by omega)) ▸ hiX)
    obtain ⟨j, hj⟩ := hne
    rcases Finset.mem_sdiff.mp hj with ⟨hjY, hjX⟩
    refine ⟨j, hjY, hjX, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hj_not : j ∉ X.erase i := fun h => hjX (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hj_not, Finset.card_erase_of_mem hiX, hXc]
    have hpos : 0 < k := by rw [← hXc]; exact Finset.card_pos.mpr ⟨i, hiX⟩
    omega

/-- Independence characterization of `uniformMatroid k N hk`: `I` is independent iff `I.card ≤ k`. -/
lemma uniformMatroid_isIndep_iff (k N : ℕ) (hk : k ≤ N) (I : Finset (Fin N)) :
    (uniformMatroid k N hk).IsIndep I ↔ I.card ≤ k := by
  constructor
  · rintro ⟨B, hB, hIB⟩
    have hBc : B.card = k := (Finset.mem_filter.mp hB).2
    exact (Finset.card_le_card hIB).trans hBc.le
  · intro hle
    have hcomp : k - I.card ≤ (Finset.univ \ I).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨E, hEsub, hEc⟩ := Finset.exists_subset_card_eq hcomp
    have hdisj : Disjoint I E := Finset.disjoint_left.mpr fun x hxI hxE =>
      (Finset.mem_sdiff.mp (hEsub hxE)).2 hxI
    refine ⟨I ∪ E, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.subset_union_left⟩
    rw [Finset.card_union_of_disjoint hdisj, hEc]
    omega

/-- Coverage objective on `Fin (m * k)` partitioned into `m` groups of size `k`:
`groupCoverFn m k S` counts the number of groups `g : Fin m` hit by at least one element of `S`. -/
def groupCoverFn (m k : ℕ) (S : Finset (Fin (m * k))) : ℝ :=
  ((Finset.univ.filter fun g : Fin m => ∃ x ∈ S, x.1 / k = g.1).card : ℝ)

/-- `groupCoverFn m k` is nonnegative, monotone, and submodular. -/
lemma groupCoverFn_isNonnegMonotoneSubmod (m k : ℕ) :
    IsNonnegMonotoneSubmod (groupCoverFn m k) := by
  refine ⟨fun S => Nat.cast_nonneg _, fun S T hST => ?_, fun S T => ?_⟩
  · dsimp only [groupCoverFn]
    exact_mod_cast Finset.card_le_card fun g hg => by
      rcases Finset.mem_filter.mp hg with ⟨_, x, hxS, hgx⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, x, hST hxS, hgx⟩
  · dsimp only [groupCoverFn]
    let hits : Finset (Fin (m * k)) → Finset (Fin m) :=
      fun A => Finset.univ.filter fun g : Fin m => ∃ x ∈ A, x.1 / k = g.1
    have hu : hits (S ∪ T) = hits S ∪ hits T := by
      ext g; simp only [hits, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hxS | hxT, hgx⟩
        · exact Or.inl ⟨x, hxS, hgx⟩
        · exact Or.inr ⟨x, hxT, hgx⟩
      · rintro (⟨x, hxS, hgx⟩ | ⟨x, hxT, hgx⟩)
        · exact ⟨x, Or.inl hxS, hgx⟩
        · exact ⟨x, Or.inr hxT, hgx⟩
    have hi : hits (S ∩ T) ⊆ hits S ∩ hits T := by
      intro g hg
      rcases Finset.mem_filter.mp hg with ⟨_, x, hxST, hgx⟩
      rcases Finset.mem_inter.mp hxST with ⟨hxS, hxT⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ g, x, hxS, hgx⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ g, x, hxT, hgx⟩⟩
    have hnat : (hits (S ∪ T)).card + (hits (S ∩ T)).card ≤ (hits S).card + (hits T).card := by
      have h1 := Finset.card_union_add_card_inter (hits S) (hits T)
      have h2 := Finset.card_le_card hi
      rw [hu]; omega
    exact_mod_cast hnat

/-- Vondrák's uniform-matroid stochastic maximum-coverage instance `U_{m r, m^2 r}` (`m ≥ 1, r ≥ 1`):
`m` groups of `k = m * r` items, uniform matroid `U_{k, m * k}`, active probability `p = 1 / r`. -/
def vondrakMaxCoverInst (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    StochSubmodMatroidInst (m * (m * r)) where
  M := uniformMatroid (m * r) (m * (m * r)) (Nat.le_mul_of_pos_left (m * r) hm)
  f := groupCoverFn m (m * r)
  hf := groupCoverFn_isNonnegMonotoneSubmod m (m * r)
  p := fun _ => (1 : ℝ) / (r : ℝ)
  p_bounds := fun _ => by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
    exact ⟨div_nonneg zero_le_one hr0.le, (div_le_one hr0).mpr hr1⟩

/-- Discrete convexity tangent inequality: for `0 ≤ q ≤ 1` and any `a r : ℕ`,
`q ^ r + ((a : ℝ) - (r : ℝ)) * (q ^ (r + 1) - q ^ r) ≤ q ^ a`. -/
lemma pow_tangent_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (r a : ℕ) :
    q ^ r + ((a : ℝ) - (r : ℝ)) * (q ^ (r + 1) - q ^ r) ≤ q ^ a := by
  have hmono_diff : ∀ {u v : ℕ}, u ≤ v → q ^ (u + 1) - q ^ u ≤ q ^ (v + 1) - q ^ v := by
    intro u v huv
    have hpow : q ^ v ≤ q ^ u := pow_le_pow_of_le_one hq0 hq1 huv
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    have h1 : q ^ (u + 1) - q ^ u = -(1 - q) * q ^ u := by rw [pow_succ]; ring
    have h2 : q ^ (v + 1) - q ^ v = -(1 - q) * q ^ v := by rw [pow_succ]; ring
    rw [h1, h2]; nlinarith
  by_cases har : r ≤ a
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le har
    clear har
    induction d with
    | zero => simp
    | succ d ih =>
        have hstep := hmono_diff (u := r) (v := r + d) (Nat.le_add_right r d)
        rw [show r + (d + 1) = (r + d) + 1 by omega]
        push_cast at ih ⊢
        nlinarith
  · have hlt : a ≤ r := Nat.le_of_not_ge har
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt
    have hdown : ∀ (j : ℕ),
        q ^ (a + j) + (-(j : ℝ)) * (q ^ (a + j + 1) - q ^ (a + j)) ≤ q ^ a := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
          have h1 := hmono_diff (u := a + j) (v := a + j + 1) (by omega)
          have h2 : (-(j : ℝ)) * (q ^ (a + j + 1 + 1) - q ^ (a + j + 1)) ≤
              (-(j : ℝ)) * (q ^ (a + j + 1) - q ^ (a + j)) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) j]
          rw [show a + (j + 1) = a + j + 1 by omega]
          push_cast
          nlinarith
    have hres := hdown d
    push_cast at hres ⊢
    nlinarith

/-- Every independent set `I` in `vondrakMaxCoverInst m r` achieves non-adaptive reward at most
`m * (1 - (1 - 1 / r) ^ r)`. -/
theorem vondrakMaxCoverInst_nonAdapVal_le (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (I : Finset (Fin (m * (m * r))))
    (hI : (vondrakMaxCoverInst m r hm hr).M.IsIndep I) :
    (vondrakMaxCoverInst m r hm hr).nonAdapVal I ≤
      (m : ℝ) * (1 - (1 - (1 : ℝ) / (r : ℝ)) ^ r) := by
  let k := m * r
  let q : ℝ := 1 - (1 : ℝ) / (r : ℝ)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hq0 : 0 ≤ q := by dsimp only [q]; rw [sub_nonneg, div_le_one hr0]; exact hr1
  have hq1 : q ≤ 1 := by dsimp only [q]; linarith [div_nonneg zero_le_one hr0.le]
  have hI_card : I.card ≤ k :=
    (uniformMatroid_isIndep_iff k (m * k) (Nat.le_mul_of_pos_left k hm) I).mp hI
  let Ig : Fin m → Finset (Fin (m * k)) := fun g => I.filter fun x => x.1 / k = g.1
  -- Exact non-adaptive value = `∑ g, (1 - q ^ (Ig g).card)`.
  have hval_eq : (vondrakMaxCoverInst m r hm hr).nonAdapVal I =
      ∑ g : Fin m, (1 - q ^ (Ig g).card) := by
    unfold StochSubmodMatroidInst.nonAdapVal vondrakMaxCoverInst groupCoverFn
    dsimp only
    -- Rewrite cardinality of filter as sum of indicators over `g : Fin m`.
    have hcard_sum : ∀ A : Finset (Fin (m * k)),
        ((Finset.univ.filter fun g : Fin m => ∃ x ∈ I ∩ A, x.1 / k = g.1).card : ℝ) =
        ∑ g : Fin m, if (Ig g ∩ A).Nonempty then (1 : ℝ) else 0 := by
      intro A
      have hflt : (Finset.univ.filter fun g : Fin m => ∃ x ∈ I ∩ A, x.1 / k = g.1) =
          Finset.univ.filter fun g : Fin m => (Ig g ∩ A).Nonempty := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty,
          Finset.mem_inter, Ig]
        constructor
        · rintro ⟨x, ⟨hxI, hxA⟩, hgx⟩; exact ⟨x, ⟨hxI, hgx⟩, hxA⟩
        · rintro ⟨x, ⟨hxI, hgx⟩, hxA⟩; exact ⟨x, ⟨hxI, hxA⟩, hgx⟩
      rw [hflt, ← Finset.sum_boole]
    have hfun : (fun A : Finset (Fin (m * k)) =>
        ((Finset.univ.filter fun g : Fin m => ∃ x ∈ I ∩ A, x.1 / k = g.1).card : ℝ)) =
        fun A => ∑ g : Fin m, if (Ig g ∩ A).Nonempty then (1 : ℝ) else 0 := funext hcard_sum
    change expectProd (fun _ => (1 : ℝ) / (r : ℝ))
      (fun A : Finset (Fin (m * k)) =>
        ((Finset.univ.filter fun g : Fin m => ∃ x ∈ I ∩ A, x.1 / k = g.1).card : ℝ)) = _
    rw [hfun]
    unfold expectProd
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    -- For fixed `g`, `Pr[Ig g ∩ A ≠ ∅] = 1 - Pr[Ig g ∩ A = ∅] = 1 - q ^ (Ig g).card`.
    have hcompl : ∑ A : Finset (Fin (m * k)),
        (if (Ig g ∩ A).Nonempty then (1 : ℝ) else 0) * prodWeight (fun _ => (1 : ℝ) / (r : ℝ)) A =
        1 - expectProd (fun _ => (1 : ℝ) / (r : ℝ))
          (fun A => if Disjoint (Ig g) A then (1 : ℝ) else 0) := by
      have h1 : ∀ A : Finset (Fin (m * k)),
          (if (Ig g ∩ A).Nonempty then (1 : ℝ) else 0) =
          1 - (if Disjoint (Ig g) A then (1 : ℝ) else 0) := by
        intro A
        by_cases h : (Ig g ∩ A).Nonempty
        · have hd : ¬ Disjoint (Ig g) A := by
            rw [Finset.not_disjoint_iff]
            obtain ⟨x, hx⟩ := h; exact ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩
          simp [h, hd]
        · have hd : Disjoint (Ig g) A := by
            rw [Finset.disjoint_iff_inter_eq_empty]
            exact Finset.not_nonempty_iff_eq_empty.mp h
          simp [h, hd]
      simp_rw [h1, sub_mul, Finset.sum_sub_distrib, one_mul]
      rw [prodWeight_sum_one]
      rfl
    rw [hcompl]
    congr 1
    -- Prove `expectProdOn U p (fun A => if Disjoint S A then 1 else 0) = ∏ i ∈ S ∩ U, (1 - p i)`.
    have hdisj_prob : ∀ (U : Finset (Fin (m * k))),
        expectProdOn U (fun _ => (1 : ℝ) / (r : ℝ))
          (fun A => if Disjoint (Ig g) A then (1 : ℝ) else 0) =
        q ^ (Ig g ∩ U).card := by
      intro U
      induction U using Finset.induction with
      | empty => simp [expectProdOn, prodWeightOn]
      | @insert e U' he ih =>
          rw [expectProdOn_insert he]
          by_cases heG : e ∈ Ig g
          · have h0 : expectProdOn U' (fun _ => (1 : ℝ) / (r : ℝ))
                (fun A => if Disjoint (Ig g) (insert e A) then (1 : ℝ) else 0) = 0 := by
              unfold expectProdOn
              refine Finset.sum_eq_zero fun A _ => ?_
              have hnd : ¬ Disjoint (Ig g) (insert e A) :=
                Finset.not_disjoint_iff.mpr ⟨e, heG, Finset.mem_insert_self e A⟩
              simp [hnd]
            have hins : Ig g ∩ insert e U' = insert e (Ig g ∩ U') := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
              · rintro ⟨hx, rfl | hxU⟩; exact Or.inl rfl; exact Or.inr ⟨hx, hxU⟩
              · rintro (rfl | ⟨hx, hxU⟩); exact ⟨heG, Or.inl rfl⟩; exact ⟨hx, Or.inr hxU⟩
            have he_not : e ∉ Ig g ∩ U' := fun h => he (Finset.mem_inter.mp h).2
            rw [h0, mul_zero, zero_add, ih, hins, Finset.card_insert_of_notMem he_not, pow_succ']
          · have h1 : expectProdOn U' (fun _ => (1 : ℝ) / (r : ℝ))
                (fun A => if Disjoint (Ig g) (insert e A) then (1 : ℝ) else 0) =
                expectProdOn U' (fun _ => (1 : ℝ) / (r : ℝ))
                  (fun A => if Disjoint (Ig g) A then (1 : ℝ) else 0) := by
              unfold expectProdOn
              refine Finset.sum_congr rfl fun A _ => ?_
              have hiff : Disjoint (Ig g) (insert e A) ↔ Disjoint (Ig g) A := by
                simp [Finset.disjoint_insert_right, heG]
              simp [hiff]
            have hins : Ig g ∩ insert e U' = Ig g ∩ U' := Finset.inter_insert_of_notMem heG
            rw [h1, ih, hins]; ring
    rw [← expectProdOn_univ, hdisj_prob, Finset.inter_univ]
  rw [hval_eq]
  -- Sum of `(Ig g).card` equals `I.card ≤ m * r`.
  have hcard_sum_le : (∑ g : Fin m, ((Ig g).card : ℝ)) ≤ (m : ℝ) * (r : ℝ) := by
    have hpart : ∑ g : Fin m, (Ig g).card = I.card := by
      have hk_pos : 0 < k := Nat.mul_pos hm hr
      have hbi : Finset.univ.biUnion Ig = I := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Ig, Finset.mem_filter]
        constructor
        · rintro ⟨_, hxI, _⟩; exact hxI
        · intro hxI
          have hlt : x.1 / k < m := Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ x.2)
          exact ⟨⟨x.1 / k, hlt⟩, hxI, rfl⟩
      rw [← hbi, Finset.card_biUnion]
      intro g₁ _ g₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        exact hne (Fin.ext (h1.symm.trans h2))
    have hnat : ∑ g : Fin m, (Ig g).card ≤ m * r := hpart.symm ▸ hI_card
    exact_mod_cast hnat
  have hsum_pow : (m : ℝ) * q ^ r ≤ ∑ g : Fin m, q ^ (Ig g).card := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun g _ =>
      pow_tangent_le hq0 hq1 r (Ig g).card
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have hdiff_le : q ^ (r + 1) - q ^ r ≤ 0 := by
      rw [pow_succ]; nlinarith [pow_nonneg hq0 r]
    have hlin_nn : 0 ≤ ((∑ g : Fin m, ((Ig g).card : ℝ)) - (m : ℝ) * (r : ℝ)) * (q ^ (r + 1) - q ^ r) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hdiff_le
    linarith
  have hsum_one : ∑ g : Fin m, (1 - q ^ (Ig g).card) = (m : ℝ) - ∑ g : Fin m, q ^ (Ig g).card := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  linarith

/-- Adaptive group-advancing probing tree on `vondrakMaxCoverInst m r`: starting from group `g`
at probe depth `step` with `rem` probes remaining (`step + rem = m * r`), probes item `g * k + step`;
on active, advances to group `g + 1`, on inactive stays in group `g`. -/
def vondrakAdaptTreeAux (m k : ℕ) : (g step rem : ℕ) → step + rem = k → SubmodProbeTree (m * k)
  | _, _, 0, _ => .stop
  | g, step, rem + 1, hsum =>
      if hg : g < m then
        have hidx : g * k + step < m * k := by
          have h1 : g * k + step < g * k + k := by omega
          have h2 : g * k + k = (g + 1) * k := by ring
          have h3 : (g + 1) * k ≤ m * k := Nat.mul_le_mul_right k hg
          omega
        .probe ⟨g * k + step, hidx⟩
          (vondrakAdaptTreeAux m k (g + 1) (step + 1) rem (by omega))
          (vondrakAdaptTreeAux m k g (step + 1) rem (by omega))
      else .stop

/-- Full adaptive probing tree `vondrakAdaptTree m r` starting from `(g = 0, step = 0, rem = m * r)`. -/
def vondrakAdaptTree (m r : ℕ) : SubmodProbeTree (m * (m * r)) :=
  vondrakAdaptTreeAux m (m * r) 0 0 (m * r) (Nat.zero_add _)

/-- Validity of `vondrakAdaptTreeAux`: every probed item has strictly larger `step` coordinate and
total probed cardinality stays `≤ k`. -/
lemma vondrakAdaptTreeAux_valid (m k : ℕ) (hk : k ≤ m * k) :
    ∀ (rem g step : ℕ) (hsum : step + rem = k) (probed : Finset (Fin (m * k))),
      probed.card ≤ step →
      (∀ x ∈ probed, x.1 % k < step) →
      (vondrakAdaptTreeAux m k g step rem hsum).Valid (uniformMatroid k (m * k) hk) probed
  | 0, _, _, _, _, _, _ => trivial
  | rem + 1, g, step, hsum, probed, hcard, hmod => by
      dsimp only [vondrakAdaptTreeAux]
      split_ifs with hg
      · set e : Fin (m * k) := ⟨g * k + step, by
          have h1 : (g + 1) * k ≤ m * k := Nat.mul_le_mul_right k hg
          nlinarith⟩
        have he_mod : e.1 % k = step := by
          change (g * k + step) % k = step
          rw [Nat.mul_comm g k, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have he_not : e ∉ probed := fun hm => by
          have := hmod e hm; omega
        have hind : (uniformMatroid k (m * k) hk).IsIndep (insert e probed) := by
          rw [uniformMatroid_isIndep_iff, Finset.card_insert_of_notMem he_not]
          omega
        have hcard' : (insert e probed).card ≤ step + 1 := by
          rw [Finset.card_insert_of_notMem he_not]; omega
        have hmod' : ∀ x ∈ insert e probed, x.1 % k < step + 1 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxp
          · omega
          · have := hmod x hxp; omega
        exact ⟨he_not, hind,
          vondrakAdaptTreeAux_valid m k hk rem (g + 1) (step + 1) (by omega)
            (insert e probed) hcard' hmod',
          vondrakAdaptTreeAux_valid m k hk rem g (step + 1) (by omega)
            (insert e probed) hcard' hmod'⟩
      · trivial

/-- `vondrakAdaptTree m r` is valid on `vondrakMaxCoverInst m r`. -/
lemma vondrakAdaptTree_valid (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (vondrakAdaptTree m r).Valid (vondrakMaxCoverInst m r hm hr).M ∅ :=
  vondrakAdaptTreeAux_valid m (m * r) (Nat.le_mul_of_pos_left (m * r) hm)
    (m * r) 0 0 (Nat.zero_add _) ∅ (by simp) (by simp)

/-- Expected truncated binomial `𝔼_{S ~ p^{rem}}[min (S.card : ℝ) (c : ℝ)]`. -/
def binomTruncExpect (rem : ℕ) (p : ℝ) (c : ℕ) : ℝ :=
  expectProd (fun _ : Fin rem => p) fun S => min (S.card : ℝ) (c : ℝ)

/-- Exact Pascal-style recurrence for `binomTruncExpect (rem + 1) p c`. -/
lemma binomTruncExpect_succ (rem : ℕ) (p : ℝ) (c : ℕ) (hc : 1 ≤ c) :
    binomTruncExpect (rem + 1) p c =
      p * (1 + binomTruncExpect rem p (c - 1)) + (1 - p) * binomTruncExpect rem p c := by
  unfold binomTruncExpect
  -- Split `Fin (rem + 1)` into `0` and `Fin.succ '' Fin rem`.
  rw [← expectProdOn_univ]
  have hins : insert (0 : Fin (rem + 1)) (Finset.univ.erase (0 : Fin (rem + 1))) = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ (0 : Fin (rem + 1)))
  have hnot : (0 : Fin (rem + 1)) ∉ Finset.univ.erase (0 : Fin (rem + 1)) :=
    Finset.notMem_erase (0 : Fin (rem + 1)) Finset.univ
  rw [← hins, expectProdOn_insert hnot]
  let e : Fin rem ↪ Fin (rem + 1) := ⟨Fin.succ, Fin.succ_injective rem⟩
  have hbij : ∀ (h : ℕ → ℝ),
      expectProdOn (Finset.univ.erase 0) (fun _ : Fin (rem + 1) => p) (fun S => h S.card) =
      expectProd (fun _ : Fin rem => p) (fun S => h S.card) := by
    intro h
    unfold expectProdOn expectProd prodWeight prodWeightOn
    have hmap_univ : Finset.univ.map e = Finset.univ.erase (0 : Fin (rem + 1)) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, true_and, and_true, e,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, rfl⟩; exact Fin.succ_ne_zero y
      · intro hx; exact ⟨x.pred hx, Fin.succ_pred x hx⟩
    rw [← hmap_univ]
    refine Finset.sum_nbij (fun S : Finset (Fin rem) => S.map e) ?_ ?_ ?_ ?_ |>.symm
    · intro S _
      exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ S))
    · intro S₁ _ S₂ _ hEq
      ext x
      have hx := Finset.ext_iff.mp hEq (e x)
      simpa using hx
    · intro T hT
      have hTsub := Finset.mem_powerset.mp hT
      let S : Finset (Fin rem) := Finset.univ.filter fun y => e y ∈ T
      refine ⟨S, Finset.mem_univ S, ?_⟩
      ext x
      simp only [Finset.mem_map, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hyT, rfl⟩; exact hyT
      · intro hxT
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (hTsub hxT)
        exact ⟨y, hxT, rfl⟩
    · intro S _
      have hsdiff : Finset.univ.map e \ S.map e = (Finset.univ \ S).map e := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨y, rfl⟩, hnot⟩
          exact ⟨y, fun hy => hnot ⟨y, hy, rfl⟩, rfl⟩
        · rintro ⟨y, hyS, rfl⟩
          exact ⟨⟨y, rfl⟩, fun ⟨z, hzS, hze⟩ => hyS (e.injective hze ▸ hzS)⟩
      dsimp only
      rw [hsdiff, Finset.card_map, Finset.prod_map, Finset.prod_map]
  have h1 : expectProdOn (Finset.univ.erase (0 : Fin (rem + 1))) (fun _ : Fin (rem + 1) => p)
      (fun S => min ((insert (0 : Fin (rem + 1)) S).card : ℝ) (c : ℝ)) =
      1 + binomTruncExpect rem p (c - 1) := by
    have hstep : expectProdOn (Finset.univ.erase (0 : Fin (rem + 1))) (fun _ : Fin (rem + 1) => p)
        (fun S => min ((insert (0 : Fin (rem + 1)) S).card : ℝ) (c : ℝ)) =
        expectProdOn (Finset.univ.erase (0 : Fin (rem + 1))) (fun _ : Fin (rem + 1) => p)
          (fun S => 1 + min (S.card : ℝ) ((c - 1 : ℕ) : ℝ)) := by
      unfold expectProdOn
      refine Finset.sum_congr rfl fun S hS => ?_
      have h0S : (0 : Fin (rem + 1)) ∉ S := fun h => hnot (Finset.mem_powerset.mp hS h)
      dsimp only
      rw [Finset.card_insert_of_notMem h0S]
      have hmin : min (((S.card + 1 : ℕ) : ℝ)) (c : ℝ) = 1 + min (S.card : ℝ) ((c - 1 : ℕ) : ℝ) := by
        have hc_eq : (c : ℝ) = 1 + ((c - 1 : ℕ) : ℝ) := by
          have : c = 1 + (c - 1) := by omega
          exact_mod_cast this
        rw [Nat.cast_add, Nat.cast_one, add_comm (S.card : ℝ) 1, hc_eq, min_add_add_left]
      rw [hmin]
    rw [hstep, hbij (fun t => 1 + min (t : ℝ) ((c - 1 : ℕ) : ℝ))]
    rw [← expectProdOn_univ, expectProdOn_add, expectProdOn_one]
    rfl
  have h2 : expectProdOn (Finset.univ.erase (0 : Fin (rem + 1))) (fun _ : Fin (rem + 1) => p)
      (fun S => min (S.card : ℝ) (c : ℝ)) = binomTruncExpect rem p c :=
    hbij (fun t => min (t : ℝ) (c : ℝ))
  rw [h1, h2]
  rfl

/-- Exact expected reward of `vondrakAdaptTreeAux`: equals `binomTruncExpect rem (1 / r) (m - g)`. -/
lemma vondrakAdaptTreeAux_expect_eq (m k : ℕ) (p : ℝ) :
    ∀ (rem g step : ℕ) (hsum : step + rem = k) (_hk_pos : 0 < k),
      expectProd (fun _ : Fin (m * k) => p)
        (fun A => groupCoverFn m k ((vondrakAdaptTreeAux m k g step rem hsum).selectedSet A)) =
      binomTruncExpect rem p (m - g)
  | 0, g, _, _, _ => by
      have h0 : expectProd (fun _ : Fin 0 => p) (fun S => min (S.card : ℝ) ((m - g : ℕ) : ℝ)) = 0 := by
        unfold expectProd
        refine Finset.sum_eq_zero fun S _ => ?_
        have hSe : S = ∅ := Subsingleton.elim S ∅
        dsimp only
        rw [hSe, Finset.card_empty, Nat.cast_zero, min_eq_left (Nat.cast_nonneg _), zero_mul]
      simp [vondrakAdaptTreeAux, SubmodProbeTree.selectedSet, SubmodProbeTree.probedSet,
        groupCoverFn, binomTruncExpect, h0]
      unfold expectProd
      simp
  | rem + 1, g, step, hsum, hk_pos => by
      dsimp only [vondrakAdaptTreeAux]
      by_cases hg : g < m
      · simp only [hg, ↓reduceDIte]
        set e : Fin (m * k) := ⟨g * k + step, by
          have h1 : (g + 1) * k ≤ m * k := Nat.mul_le_mul_right k hg
          nlinarith⟩
        let tAct := vondrakAdaptTreeAux m k (g + 1) (step + 1) rem (by omega)
        let tInact := vondrakAdaptTreeAux m k g (step + 1) rem (by omega)
        -- Key disjointness: every element probed by `tAct` has group `≥ g + 1` and `mod k ≥ step + 1`,
        -- and every element probed by `tInact` has `mod k ≥ step + 1` (hence `≠ e`).
        have hmod_ge : ∀ (r' g' s' : ℕ) (hs' : s' + r' = k) (A : Finset (Fin (m * k)))
            (x : Fin (m * k)),
            x ∈ (vondrakAdaptTreeAux m k g' s' r' hs').probedSet A →
            s' ≤ x.1 % k ∧ g' ≤ x.1 / k := by
          intro r'
          induction r' with
          | zero => intro _ _ _ _ _ hx; simp [vondrakAdaptTreeAux, SubmodProbeTree.probedSet] at hx
          | succ r'' ihr =>
              intro g' s' hs' A x hx
              dsimp only [vondrakAdaptTreeAux] at hx
              split_ifs at hx with hg'
              · simp only [SubmodProbeTree.probedSet, Finset.mem_insert] at hx
                rcases hx with rfl | htail
                · have hdiv : (g' * k + s') / k = g' := by
                    rw [Nat.mul_comm g' k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (by omega),
                      add_zero]
                  have hmod : (g' * k + s') % k = s' := by
                    rw [Nat.mul_comm g' k, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                  exact ⟨by dsimp only; omega, by dsimp only; omega⟩
                · split_ifs at htail
                  · have := ihr (g' + 1) (s' + 1) (by omega) A x htail; omega
                  · have := ihr g' (s' + 1) (by omega) A x htail; omega
              · simp [SubmodProbeTree.probedSet] at hx
        have he_div : e.1 / k = g := by
          change (g * k + step) / k = g
          rw [Nat.mul_comm g k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt (by omega), add_zero]
        have he_mod : e.1 % k = step := by
          change (g * k + step) % k = step
          rw [Nat.mul_comm g k, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        -- Splitting `expectProd` on coordinate `e`:
        rw [← expectProdOn_univ]
        have hins : insert e (Finset.univ.erase e) = Finset.univ :=
          Finset.insert_erase (Finset.mem_univ e)
        have hnot : e ∉ Finset.univ.erase e := Finset.notMem_erase e Finset.univ
        rw [← hins, expectProdOn_insert hnot]
        have hA_indep : ∀ (r' g' s' : ℕ) (hs' : s' + r' = k) (hgt : step < s')
            (A : Finset (Fin (m * k))),
            (vondrakAdaptTreeAux m k g' s' r' hs').probedSet (insert e A) =
              (vondrakAdaptTreeAux m k g' s' r' hs').probedSet A ∧
            (vondrakAdaptTreeAux m k g' s' r' hs').selectedSet (insert e A) =
              (vondrakAdaptTreeAux m k g' s' r' hs').selectedSet A := by
          intro r'
          induction r' with
          | zero =>
              intro _ _ _ _ _
              simp [vondrakAdaptTreeAux, SubmodProbeTree.probedSet, SubmodProbeTree.selectedSet]
          | succ r'' ihr =>
              intro g' s' hs' hgt A
              dsimp only [vondrakAdaptTreeAux]
              split_ifs with hg'
              · set e' : Fin (m * k) := ⟨g' * k + s', by
                  have h1 : (g' + 1) * k ≤ m * k := Nat.mul_le_mul_right k hg'
                  nlinarith⟩
                have he'_ne : e' ≠ e := fun h => by
                  have h1 : e'.1 % k = s' := by
                    change (g' * k + s') % k = s'
                    rw [Nat.mul_comm g' k, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
                  rw [h] at h1; omega
                have hmem : e' ∈ insert e A ↔ e' ∈ A := by simp [Finset.mem_insert, he'_ne]
                let tA' := vondrakAdaptTreeAux m k (g' + 1) (s' + 1) r'' (by omega)
                let tI' := vondrakAdaptTreeAux m k g' (s' + 1) r'' (by omega)
                have hpr : (SubmodProbeTree.probe e' tA' tI').probedSet (insert e A) =
                    (SubmodProbeTree.probe e' tA' tI').probedSet A := by
                  simp only [SubmodProbeTree.probedSet, hmem]
                  split_ifs
                  · rw [(ihr (g' + 1) (s' + 1) (by omega) (by omega) A).1]
                  · rw [(ihr g' (s' + 1) (by omega) (by omega) A).1]
                refine ⟨hpr, ?_⟩
                unfold SubmodProbeTree.selectedSet
                rw [hpr]
                have he_not_pr : e ∉ (SubmodProbeTree.probe e' tA' tI').probedSet A := fun hm => by
                  have hge := (hmod_ge (r'' + 1) g' s' hs' A e (by simpa [vondrakAdaptTreeAux, hg'] using hm)).1
                  omega
                exact Finset.inter_insert_of_notMem he_not_pr
              · simp [SubmodProbeTree.probedSet, SubmodProbeTree.selectedSet]
        -- Case `e ∈ A`: `groupCoverFn` adds exact `+1` (for group `g`) to `tAct.selectedSet A`!
        have hact_eq : expectProdOn (Finset.univ.erase e) (fun _ : Fin (m * k) => p)
            (fun A => groupCoverFn m k
              ((SubmodProbeTree.probe e tAct tInact).selectedSet (insert e A))) =
            1 + binomTruncExpect rem p (m - (g + 1)) := by
          have hstep : ∀ A : Finset (Fin (m * k)),
              groupCoverFn m k ((SubmodProbeTree.probe e tAct tInact).selectedSet (insert e A)) =
              1 + groupCoverFn m k (tAct.selectedSet A) := by
            intro A
            have hsel : (SubmodProbeTree.probe e tAct tInact).selectedSet (insert e A) =
                insert e (tAct.selectedSet A) := by
              unfold SubmodProbeTree.selectedSet
              simp only [SubmodProbeTree.probedSet, Finset.mem_insert_self, ↓reduceIte]
              rw [(hA_indep rem (g + 1) (step + 1) (by omega) (by omega) A).1]
              have he_not : e ∉ tAct.probedSet A := fun hm => by
                have := (hmod_ge rem (g + 1) (step + 1) (by omega) A e hm).1; omega
              ext x; simp only [Finset.mem_inter, Finset.mem_insert]
              constructor
              · rintro ⟨hx | hp, hx' | hA⟩
                · exact Or.inl hx
                · exact Or.inl hx
                · exact Or.inl hx'
                · exact Or.inr ⟨hp, hA⟩
              · rintro (rfl | ⟨hp, hA⟩)
                · exact ⟨Or.inl rfl, Or.inl rfl⟩
                · exact ⟨Or.inr hp, Or.inr hA⟩
            rw [hsel]
            unfold groupCoverFn
            have hg_not : (⟨g, hg⟩ : Fin m) ∉
                Finset.univ.filter (fun g' : Fin m => ∃ x ∈ tAct.selectedSet A, x.1 / k = g'.1) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
              intro x hx
              rcases hx with ⟨hxS, hgx⟩
              unfold SubmodProbeTree.selectedSet at hxS
              have hge := (hmod_ge rem (g + 1) (step + 1) (by omega) A x (Finset.mem_inter.mp hxS).1).2
              omega
            have hflt : (Finset.univ.filter fun g' : Fin m =>
                ∃ x ∈ insert e (tAct.selectedSet A), x.1 / k = g'.1) =
                insert ⟨g, hg⟩ (Finset.univ.filter fun g' : Fin m =>
                  ∃ x ∈ tAct.selectedSet A, x.1 / k = g'.1) := by
              ext g'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              constructor
              · rintro ⟨x, rfl | hxt, hgx⟩
                · exact Or.inl (Fin.ext (by dsimp only; rw [← hgx, he_div]))
                · exact Or.inr ⟨x, hxt, hgx⟩
              · rintro (rfl | ⟨x, hxt, hgx⟩)
                · exact ⟨e, Or.inl rfl, he_div⟩
                · exact ⟨x, Or.inr hxt, hgx⟩
            rw [hflt, Finset.card_insert_of_notMem hg_not, Nat.cast_add, Nat.cast_one, add_comm]
          have hrew : expectProdOn (Finset.univ.erase e) (fun _ : Fin (m * k) => p)
              (fun A => groupCoverFn m k
                ((SubmodProbeTree.probe e tAct tInact).selectedSet (insert e A))) =
              expectProdOn (Finset.univ.erase e) (fun _ : Fin (m * k) => p)
                (fun A => 1 + groupCoverFn m k (tAct.selectedSet A)) := by
            unfold expectProdOn
            refine Finset.sum_congr rfl fun A _ => by dsimp only; rw [hstep A]
          rw [hrew, expectProdOn_add, expectProdOn_one]
          congr 1
          have hlift : expectProdOn (Finset.univ.erase e) (fun _ : Fin (m * k) => p)
              (fun A => groupCoverFn m k (tAct.selectedSet A)) =
              expectProd (fun _ : Fin (m * k) => p)
                (fun A => groupCoverFn m k (tAct.selectedSet A)) := by
            conv_rhs => rw [← expectProdOn_univ, ← hins, expectProdOn_insert hnot]
            have hsame : expectProdOn (Finset.univ.erase e) (fun _ : Fin (m * k) => p)
                (fun A => groupCoverFn m k (tAct.selectedSet (insert e A))) =
                expectProdOn (Finset.univ.erase e) (fun _ : Fin (m * k) => p)
                  (fun A => groupCoverFn m k (tAct.selectedSet A)) := by
              unfold expectProdOn
              refine Finset.sum_congr rfl fun A _ => by
                dsimp only; rw [(hA_indep rem (g + 1) (step + 1) (by omega) (by omega) A).2]
            rw [hsame]; ring
          rw [hlift]
          exact vondrakAdaptTreeAux_expect_eq m k p rem (g + 1) (step + 1) (by omega) hk_pos
        -- Case `e ∉ A`: `selectedSet` equals `tInact.selectedSet A`.
        have hinact_eq : expectProdOn (Finset.univ.erase e) (fun _ : Fin (m * k) => p)
            (fun A => groupCoverFn m k ((SubmodProbeTree.probe e tAct tInact).selectedSet A)) =
            binomTruncExpect rem p (m - g) := by
          have hstep : ∀ A ∈ (Finset.univ.erase e).powerset,
              (SubmodProbeTree.probe e tAct tInact).selectedSet A = tInact.selectedSet A := by
            intro A hA
            have heA : e ∉ A := fun hm => hnot (Finset.mem_powerset.mp hA hm)
            unfold SubmodProbeTree.selectedSet
            simp only [SubmodProbeTree.probedSet, heA, ↓reduceIte,
              Finset.insert_inter_of_notMem heA]
          have hrew : expectProdOn (Finset.univ.erase e) (fun _ : Fin (m * k) => p)
              (fun A => groupCoverFn m k ((SubmodProbeTree.probe e tAct tInact).selectedSet A)) =
              expectProdOn (Finset.univ.erase e) (fun _ : Fin (m * k) => p)
                (fun A => groupCoverFn m k (tInact.selectedSet A)) := by
            unfold expectProdOn
            refine Finset.sum_congr rfl fun A hA => by dsimp only; rw [hstep A hA]
          rw [hrew]
          have hlift : expectProdOn (Finset.univ.erase e) (fun _ : Fin (m * k) => p)
              (fun A => groupCoverFn m k (tInact.selectedSet A)) =
              expectProd (fun _ : Fin (m * k) => p)
                (fun A => groupCoverFn m k (tInact.selectedSet A)) := by
            conv_rhs => rw [← expectProdOn_univ, ← hins, expectProdOn_insert hnot]
            have hsame : expectProdOn (Finset.univ.erase e) (fun _ : Fin (m * k) => p)
                (fun A => groupCoverFn m k (tInact.selectedSet (insert e A))) =
                expectProdOn (Finset.univ.erase e) (fun _ : Fin (m * k) => p)
                  (fun A => groupCoverFn m k (tInact.selectedSet A)) := by
              unfold expectProdOn
              refine Finset.sum_congr rfl fun A _ => by
                dsimp only; rw [(hA_indep rem g (step + 1) (by omega) (by omega) A).2]
            rw [hsame]; ring
          rw [hlift]
          exact vondrakAdaptTreeAux_expect_eq m k p rem g (step + 1) (by omega) hk_pos
        rw [hact_eq, hinact_eq, binomTruncExpect_succ rem p (m - g) (by omega),
          show m - g - 1 = m - (g + 1) by omega]
      · simp only [hg, ↓reduceDIte]
        have hmg0 : m - g = 0 := by omega
        rw [hmg0]
        simp only [SubmodProbeTree.selectedSet, SubmodProbeTree.probedSet, groupCoverFn,
          Finset.empty_inter, Finset.notMem_empty, false_and, exists_false, Finset.filter_false,
          Finset.card_empty, Nat.cast_zero, expectProd, zero_mul, Finset.sum_const_zero]
        unfold binomTruncExpect expectProd
        symm
        refine Finset.sum_eq_zero fun S _ => ?_
        have h0 : min (S.card : ℝ) (0 : ℝ) = 0 := min_eq_right (Nat.cast_nonneg _)
        dsimp only
        rw [Nat.cast_zero, h0, zero_mul]

/-- Exact mean and second-moment variance bound for `Bin(k, p)` (`k = m * r, p = 1 / r`):
`𝔼[(|S| - m)^2] = m * (1 - 1 / r) ≤ m`. -/
lemma binom_mean_and_var_le (k : ℕ) {p : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    expectProd (fun _ : Fin k => p) (fun S => (S.card : ℝ)) = (k : ℝ) * p ∧
    expectProd (fun _ : Fin k => p) (fun S => ((S.card : ℝ) - (k : ℝ) * p) ^ 2) =
      (k : ℝ) * p * (1 - p) := by
  -- Prove on arbitrary `U : Finset (Fin k)` by Finset induction!
  have hgen : ∀ U : Finset (Fin k),
      expectProdOn U (fun _ : Fin k => p) (fun S => (S.card : ℝ)) = (U.card : ℝ) * p ∧
      expectProdOn U (fun _ : Fin k => p) (fun S => ((S.card : ℝ) - (U.card : ℝ) * p) ^ 2) =
        (U.card : ℝ) * p * (1 - p) := by
    intro U
    induction U using Finset.induction with
    | empty => simp [expectProdOn, prodWeightOn]
    | @insert e U' he ih =>
        rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]
        have hmean : expectProdOn (insert e U') (fun _ : Fin k => p) (fun S => (S.card : ℝ)) =
            ((U'.card : ℝ) + 1) * p := by
          rw [expectProdOn_insert he]
          have h1 : expectProdOn U' (fun _ : Fin k => p) (fun S => ((insert e S).card : ℝ)) =
              1 + expectProdOn U' (fun _ : Fin k => p) (fun S => (S.card : ℝ)) := by
            have hrew : expectProdOn U' (fun _ : Fin k => p) (fun S => ((insert e S).card : ℝ)) =
                expectProdOn U' (fun _ : Fin k => p) (fun S => 1 + (S.card : ℝ)) := by
              unfold expectProdOn
              refine Finset.sum_congr rfl fun S hS => ?_
              have heS : e ∉ S := fun hm => he (Finset.mem_powerset.mp hS hm)
              dsimp only
              rw [Finset.card_insert_of_notMem heS, Nat.cast_add, Nat.cast_one, add_comm]
            rw [hrew, expectProdOn_add, expectProdOn_one]
          rw [h1, ih.1]; ring
        refine ⟨hmean, ?_⟩
        rw [expectProdOn_insert he]
        let μ : ℝ := (U'.card : ℝ) * p
        have hlin0 : expectProdOn U' (fun _ : Fin k => p) (fun S => (S.card : ℝ) - μ) = 0 := by
          have hrew : (fun S : Finset (Fin k) => (S.card : ℝ) - μ) =
              fun S => (S.card : ℝ) + (-μ) * 1 := by funext S; ring
          rw [hrew, expectProdOn_add, expectProdOn_const_mul, expectProdOn_one, ih.1]
          dsimp only [μ]; ring
        have h1 : expectProdOn U' (fun _ : Fin k => p)
            (fun S => (((insert e S).card : ℝ) - ((U'.card : ℝ) + 1) * p) ^ 2) =
            (U'.card : ℝ) * p * (1 - p) + (1 - p) ^ 2 := by
          have hrew : expectProdOn U' (fun _ : Fin k => p)
              (fun S => (((insert e S).card : ℝ) - ((U'.card : ℝ) + 1) * p) ^ 2) =
              expectProdOn U' (fun _ : Fin k => p)
                (fun S => ((S.card : ℝ) - μ) ^ 2 + (2 * (1 - p)) * ((S.card : ℝ) - μ) +
                  (1 - p) ^ 2 * 1) := by
            unfold expectProdOn
            refine Finset.sum_congr rfl fun S hS => ?_
            have heS : e ∉ S := fun hm => he (Finset.mem_powerset.mp hS hm)
            dsimp only
            rw [Finset.card_insert_of_notMem heS, Nat.cast_add, Nat.cast_one]
            dsimp only [μ]; ring
          rw [hrew, expectProdOn_add, expectProdOn_add, expectProdOn_const_mul,
            expectProdOn_const_mul, expectProdOn_one, ih.2, hlin0]
          ring
        have h2 : expectProdOn U' (fun _ : Fin k => p)
            (fun S => ((S.card : ℝ) - ((U'.card : ℝ) + 1) * p) ^ 2) =
            (U'.card : ℝ) * p * (1 - p) + p ^ 2 := by
          have hrew : expectProdOn U' (fun _ : Fin k => p)
              (fun S => ((S.card : ℝ) - ((U'.card : ℝ) + 1) * p) ^ 2) =
              expectProdOn U' (fun _ : Fin k => p)
                (fun S => ((S.card : ℝ) - μ) ^ 2 + (-2 * p) * ((S.card : ℝ) - μ) + p ^ 2 * 1) := by
            unfold expectProdOn
            refine Finset.sum_congr rfl fun S _ => by dsimp only [μ]; ring
          rw [hrew, expectProdOn_add, expectProdOn_add, expectProdOn_const_mul,
            expectProdOn_const_mul, expectProdOn_one, ih.2, hlin0]
          ring
        rw [h1, h2]; ring
  have hu := hgen Finset.univ
  rw [expectProdOn_univ, expectProdOn_univ, Finset.card_univ, Fintype.card_fin] at hu
  exact hu

/-- Exact adaptive lower bound on `vondrakMaxCoverInst m r`:
`m - √m ≤ expectReward (vondrakAdaptTree m r)`. -/
theorem vondrakMaxCoverInst_adapt_ge (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    (m : ℝ) - Real.sqrt (m : ℝ) ≤
      (vondrakMaxCoverInst m r hm hr).expectReward (vondrakAdaptTree m r) := by
  have hk_pos : 0 < m * r := Nat.mul_pos hm hr
  have hexp_eq : (vondrakMaxCoverInst m r hm hr).expectReward (vondrakAdaptTree m r) =
      binomTruncExpect (m * r) ((1 : ℝ) / (r : ℝ)) m := by
    unfold StochSubmodMatroidInst.expectReward vondrakMaxCoverInst vondrakAdaptTree
    dsimp only
    simpa using vondrakAdaptTreeAux_expect_eq m (m * r) ((1 : ℝ) / (r : ℝ))
      (m * r) 0 0 (Nat.zero_add _) hk_pos
  rw [hexp_eq]
  unfold binomTruncExpect
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hp0 : (0 : ℝ) ≤ 1 / (r : ℝ) := div_nonneg zero_le_one hr0.le
  have hp1 : (1 : ℝ) / (r : ℝ) ≤ 1 := (div_le_one hr0).mpr hr1
  -- Pointwise AM–GM bound: `m - min y m ≤ (y - m)^2 / (2 √m) + √m / 2`.
  have hpt : ∀ S : Finset (Fin (m * r)),
      (m : ℝ) - ((S.card : ℝ) - (m : ℝ)) ^ 2 / (2 * Real.sqrt (m : ℝ)) - Real.sqrt (m : ℝ) / 2 ≤
      min (S.card : ℝ) (m : ℝ) := by
    intro S
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    by_cases hle : (S.card : ℝ) ≤ (m : ℝ)
    · rw [min_eq_left hle]
      have h0 : 0 ≤ ((m : ℝ) - (S.card : ℝ) - Real.sqrt (m : ℝ)) ^ 2 := sq_nonneg _
      have h1 : 2 * Real.sqrt (m : ℝ) * ((m : ℝ) - (S.card : ℝ)) ≤
          ((S.card : ℝ) - (m : ℝ)) ^ 2 + (m : ℝ) := by nlinarith
      have hdiv := div_le_div_of_nonneg_right h1 (show 0 ≤ 2 * Real.sqrt (m : ℝ) by linarith)
      have hl : 2 * Real.sqrt (m : ℝ) * ((m : ℝ) - (S.card : ℝ)) / (2 * Real.sqrt (m : ℝ)) =
          (m : ℝ) - (S.card : ℝ) := by field_simp [hsq_pos.ne']
      have hr' : (((S.card : ℝ) - (m : ℝ)) ^ 2 + (m : ℝ)) / (2 * Real.sqrt (m : ℝ)) =
          ((S.card : ℝ) - (m : ℝ)) ^ 2 / (2 * Real.sqrt (m : ℝ)) + Real.sqrt (m : ℝ) / 2 := by
        rw [add_div]
        congr 1
        rw [div_eq_div_iff (by positivity) (by norm_num)]
        nlinarith [hsq]
      linarith
    · push Not at hle
      rw [min_eq_right hle.le]
      have hnn : 0 ≤ ((S.card : ℝ) - (m : ℝ)) ^ 2 / (2 * Real.sqrt (m : ℝ)) :=
        div_nonneg (sq_nonneg _) (by linarith)
      linarith
  have hexp_ge := expectProd_mono (x := fun _ : Fin (m * r) => (1 : ℝ) / (r : ℝ))
    (fun _ => hp0) (fun _ => hp1) hpt
  have hvar := (binom_mean_and_var_le (m * r) hp0 hp1).2
  have hmr_p : ((m * r : ℕ) : ℝ) * ((1 : ℝ) / (r : ℝ)) = (m : ℝ) := by
    push_cast; field_simp [hr0.ne']
  rw [hmr_p] at hvar
  have hvar_le : expectProd (fun _ : Fin (m * r) => (1 : ℝ) / (r : ℝ))
      (fun S => ((S.card : ℝ) - (m : ℝ)) ^ 2) ≤ (m : ℝ) := by
    rw [hvar]
    nlinarith [hp0, hm_pos]
  have hlhs_eval :
      expectProd (fun _ : Fin (m * r) => (1 : ℝ) / (r : ℝ))
        (fun S => (m : ℝ) - ((S.card : ℝ) - (m : ℝ)) ^ 2 / (2 * Real.sqrt (m : ℝ)) -
          Real.sqrt (m : ℝ) / 2) =
      (m : ℝ) - (expectProd (fun _ : Fin (m * r) => (1 : ℝ) / (r : ℝ))
        (fun S => ((S.card : ℝ) - (m : ℝ)) ^ 2)) / (2 * Real.sqrt (m : ℝ)) -
        Real.sqrt (m : ℝ) / 2 := by
    unfold expectProd
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hconst : ∀ c : ℝ,
        ∑ S : Finset (Fin (m * r)), c * prodWeight (fun _ => (1 : ℝ) / (r : ℝ)) S = c := fun c => by
      rw [← Finset.mul_sum, prodWeight_sum_one, mul_one]
    rw [hconst (m : ℝ), hconst (Real.sqrt (m : ℝ) / 2)]
    congr 1; congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hlhs_eval] at hexp_ge
  have hdiv_le : expectProd (fun _ : Fin (m * r) => (1 : ℝ) / (r : ℝ))
      (fun S => ((S.card : ℝ) - (m : ℝ)) ^ 2) / (2 * Real.sqrt (m : ℝ)) ≤
      Real.sqrt (m : ℝ) / 2 := by
    have h1 := div_le_div_of_nonneg_right hvar_le (show 0 ≤ 2 * Real.sqrt (m : ℝ) by linarith)
    have h2 : (m : ℝ) / (2 * Real.sqrt (m : ℝ)) = Real.sqrt (m : ℝ) / 2 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]
      nlinarith [Real.mul_self_sqrt hm_pos.le]
    linarith
  linarith

/-- Analytical lower bound `(1 - 1 / r) ^ r ≥ exp (-1) * (1 - 1 / (r - 1))` for all `r ≥ 2`. -/
lemma one_sub_inv_pow_ge_exp_neg_one (r : ℕ) (hr : 2 ≤ r) :
    Real.exp (-1) * (1 - (1 : ℝ) / ((r : ℝ) - 1)) ≤ (1 - (1 : ℝ) / (r : ℝ)) ^ r := by
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have h1sub_pos : 0 < 1 - (1 : ℝ) / (r : ℝ) := by
    have : (1 : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by linarith)
    linarith
  have hrecip : (1 - (1 : ℝ) / (r : ℝ))⁻¹ = 1 + 1 / ((r : ℝ) - 1) := by
    field_simp [hr_pos.ne', hr1_pos.ne']
    ring
  have hexp1 : 1 + 1 / ((r : ℝ) - 1) ≤ Real.exp (1 / ((r : ℝ) - 1)) := by
    have := Real.add_one_le_exp (1 / ((r : ℝ) - 1))
    linarith
  have hbase : Real.exp (-(1 / ((r : ℝ) - 1))) ≤ 1 - (1 : ℝ) / (r : ℝ) := by
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (inv_pos.mpr h1sub_pos) (hrecip ▸ hexp1)
    simpa using hinv
  have hpow : (Real.exp (-(1 / ((r : ℝ) - 1)))) ^ r ≤ (1 - (1 : ℝ) / (r : ℝ)) ^ r :=
    pow_le_pow_left₀ (Real.exp_pos _).le hbase r
  have hexp_pow : (Real.exp (-(1 / ((r : ℝ) - 1)))) ^ r =
      Real.exp (-1) * Real.exp (-(1 / ((r : ℝ) - 1))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    field_simp [hr1_pos.ne']
    ring
  have hlin : 1 - 1 / ((r : ℝ) - 1) ≤ Real.exp (-(1 / ((r : ℝ) - 1))) := by
    have := Real.add_one_le_exp (-(1 / ((r : ℝ) - 1)))
    linarith
  calc Real.exp (-1) * (1 - 1 / ((r : ℝ) - 1))
      ≤ Real.exp (-1) * Real.exp (-(1 / ((r : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
    _ = (Real.exp (-(1 / ((r : ℝ) - 1)))) ^ r := hexp_pow.symm
    _ ≤ (1 - 1 / (r : ℝ)) ^ r := hpow

/-- **Tightness of the `e / (e - 1)` Adaptivity Gap (`an16_e_div_e_sub_one_tight`):**
For every `ε > 0`, there exist `n : ℕ`, a concrete `StochSubmodMatroidInst n`, and a valid
adaptive probing tree `T` such that for EVERY independent set `I` of `inst.M`,
`(Real.exp 1 / (Real.exp 1 - 1) - ε) * inst.nonAdapVal I < inst.expectReward T`
(with `0 < inst.expectReward T`). -/
theorem an16_e_div_e_sub_one_tight {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (inst : StochSubmodMatroidInst n) (T : SubmodProbeTree n),
      T.Valid inst.M ∅ ∧
      0 < inst.expectReward T ∧
      ∀ I : Finset (Fin n), inst.M.IsIndep I →
        (Real.exp 1 / (Real.exp 1 - 1) - ε) * inst.nonAdapVal I < inst.expectReward T := by
  -- Pick `K : ℕ` large enough that `2 / K < ε * (1 - exp (-1)) / 2`, set `r = K + 2`, `m = (K + 2)^2`.
  have he1_gt1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
  have he1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hden_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr he1_gt1
  have h1e_pos : 0 < 1 - Real.exp (-1) := by
    rw [Real.exp_neg]; have : (Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ he1_gt1; linarith
  have hratio_eq : Real.exp 1 / (Real.exp 1 - 1) = 1 / (1 - Real.exp (-1)) := by
    rw [Real.exp_neg]; field_simp [he1_pos.ne', hden_pos.ne']
  -- Choose `N : ℕ` with `N ≥ 4` and `(N : ℝ) > 4 / (ε * (1 - Real.exp (-1)))`.
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 / (ε * (1 - Real.exp (-1))))
  let N : ℕ := max N0 4
  have hN_ge4 : 4 ≤ N := le_max_right _ _
  have hN_gt : 4 / (ε * (1 - Real.exp (-1))) < (N : ℝ) :=
    lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 4)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge4
    linarith
  let r : ℕ := N + 1
  let m : ℕ := N * N
  have hm1 : 1 ≤ m := by dsimp only [m]; nlinarith
  have hr2 : 2 ≤ r := by dsimp only [r]; omega
  have hr1 : 1 ≤ r := by omega
  let inst := vondrakMaxCoverInst m r hm1 hr1
  let T := vondrakAdaptTree m r
  have hT_valid : T.Valid inst.M ∅ := vondrakAdaptTree_valid m r hm1 hr1
  have hT_ge : (m : ℝ) - Real.sqrt (m : ℝ) ≤ inst.expectReward T :=
    vondrakMaxCoverInst_adapt_ge m r hm1 hr1
  have hsqrt_m : Real.sqrt (m : ℝ) = (N : ℝ) := by
    have hm_eq : (m : ℝ) = (N : ℝ) * (N : ℝ) := by dsimp only [m]; push_cast; rfl
    rw [hm_eq, Real.sqrt_mul_self hN_pos.le]
  have hm_eq : (m : ℝ) = (N : ℝ) * (N : ℝ) := by dsimp only [m]; push_cast; rfl
  have hT_ge' : (m : ℝ) * (1 - 1 / (N : ℝ)) ≤ inst.expectReward T := by
    have heq : (m : ℝ) * (1 - 1 / (N : ℝ)) = (m : ℝ) - Real.sqrt (m : ℝ) := by
      rw [hsqrt_m, hm_eq]; field_simp [hN_pos.ne']
    linarith
  have hT_pos : 0 < inst.expectReward T := by
    have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge4
    have h1 : (0 : ℝ) < 1 - 1 / (N : ℝ) := by
      have hlt1 : (1 : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by linarith)
      linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    nlinarith
  refine ⟨m * (m * r), inst, T, hT_valid, hT_pos, fun I hI => ?_⟩
  have hNA_le := vondrakMaxCoverInst_nonAdapVal_le m r hm1 hr1 I hI
  have hNA_nn : 0 ≤ inst.nonAdapVal I := by
    unfold StochSubmodMatroidInst.nonAdapVal expectProd
    exact Finset.sum_nonneg fun A _ =>
      mul_nonneg (inst.hf.1 _)
        (prodWeight_nonneg (fun i => (inst.p_bounds i).1) (fun i => (inst.p_bounds i).2) A)
  -- Bound `1 - (1 - 1/r)^r ≤ (1 - exp(-1)) + exp(-1) / N`.
  have hpow_ge := one_sub_inv_pow_ge_exp_neg_one r hr2
  have hr_sub1 : (r : ℝ) - 1 = (N : ℝ) := by dsimp only [r]; push_cast; ring
  rw [hr_sub1] at hpow_ge
  have hNA_le2 : inst.nonAdapVal I ≤ (m : ℝ) * ((1 - Real.exp (-1)) + Real.exp (-1) / (N : ℝ)) := by
    have h1 : 1 - (1 - (1 : ℝ) / (r : ℝ)) ^ r ≤ (1 - Real.exp (-1)) + Real.exp (-1) / (N : ℝ) := by
      have : Real.exp (-1) * (1 - 1 / (N : ℝ)) = Real.exp (-1) - Real.exp (-1) / (N : ℝ) := by ring
      linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
    exact hNA_le.trans (mul_le_mul_of_nonneg_left h1 hm_nn)
  -- Compare `(1 / (1 - exp(-1)) - ε) * ((1 - exp(-1)) + exp(-1) / N) < 1 - 1 / N`.
  have hεN : 4 / (N : ℝ) < ε * (1 - Real.exp (-1)) := by
    rw [div_lt_iff₀ hN_pos]
    have hmul := (div_lt_iff₀ (mul_pos hε h1e_pos)).mp hN_gt
    linarith
  have he_neg_lt1 : Real.exp (-1) < 1 := by
    rw [Real.exp_neg]; exact inv_lt_one_of_one_lt₀ he1_gt1
  have he_neg_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hratio_lt :
      (1 / (1 - Real.exp (-1)) - ε) * ((1 - Real.exp (-1)) + Real.exp (-1) / (N : ℝ)) <
      1 - 1 / (N : ℝ) := by
    have hprod :
        (1 / (1 - Real.exp (-1)) - ε) * ((1 - Real.exp (-1)) + Real.exp (-1) / (N : ℝ)) =
        1 + (Real.exp (-1) / (1 - Real.exp (-1))) / (N : ℝ) -
          ε * (1 - Real.exp (-1)) - ε * (Real.exp (-1) / (N : ℝ)) := by
      field_simp [h1e_pos.ne']
      ring
    -- Note `exp(-1) / (1 - exp(-1)) = 1 / (exp 1 - 1) < 2` since `exp 1 > 2` (`1 + 1 < exp 1`).
    have hfrac_lt2 : Real.exp (-1) / (1 - Real.exp (-1)) < 2 := by
      rw [div_lt_iff₀ h1e_pos]
      have h2 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
      have hinv : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg]
        have := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) h2
        linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
      linarith
    have hterm1 : (Real.exp (-1) / (1 - Real.exp (-1))) / (N : ℝ) < 2 / (N : ℝ) :=
      div_lt_div_of_pos_right hfrac_lt2 hN_pos
    have hterm2 : 0 ≤ ε * (Real.exp (-1) / (N : ℝ)) :=
      mul_nonneg hε.le (div_nonneg he_neg_pos.le hN_pos.le)
    have h3N : 2 / (N : ℝ) + 1 / (N : ℝ) ≤ 4 / (N : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hN_pos.le
    linarith
  rw [hratio_eq]
  by_cases hsign : 0 ≤ 1 / (1 - Real.exp (-1)) - ε
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    calc (1 / (1 - Real.exp (-1)) - ε) * inst.nonAdapVal I
        ≤ (1 / (1 - Real.exp (-1)) - ε) *
            ((m : ℝ) * ((1 - Real.exp (-1)) + Real.exp (-1) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hNA_le2 hsign
      _ = (m : ℝ) * ((1 / (1 - Real.exp (-1)) - ε) *
            ((1 - Real.exp (-1)) + Real.exp (-1) / (N : ℝ))) := by ring
      _ < (m : ℝ) * (1 - 1 / (N : ℝ)) := mul_lt_mul_of_pos_left hratio_lt hm_pos
      _ ≤ inst.expectReward T := hT_ge'
  · push Not at hsign
    have hle0 : (1 / (1 - Real.exp (-1)) - ε) * inst.nonAdapVal I ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hsign.le hNA_nn
    linarith

end TightnessFamily

/-! ## Section 4: Concrete Separation Witness (`29 / 24 > 1`) -/

section Witness29Over24

/-- Rank-2 partition matroid on `Fin 3` with parts `{0}` (capacity 1) and `{1, 2}` (capacity 1):
bases are `{0, 1}` and `{0, 2}`. -/
def partMatroid0_12 : FinMatroid 3 where
  rank := 2
  bases := {{0, 1}, {0, 2}}
  nonempty := ⟨{0, 1}, by simp⟩
  homog B hB := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl <;> decide
  mconvex X hX Y hY i hiX hiY := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
      fin_cases i <;> simp at hiX hiY ⊢ <;> decide

/-- Explicit independence characterization for `partMatroid0_12`: `I` is independent iff
`¬ (1 ∈ I ∧ 2 ∈ I)`. -/
lemma partMatroid0_12_isIndep_iff (I : Finset (Fin 3)) :
    partMatroid0_12.IsIndep I ↔ ¬ ((1 : Fin 3) ∈ I ∧ (2 : Fin 3) ∈ I) := by
  constructor
  · rintro ⟨B, hB, hIB⟩ ⟨h1, h2⟩
    simp only [partMatroid0_12, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact absurd (hIB h2) (by decide)
    · exact absurd (hIB h1) (by decide)
  · intro hnot
    by_cases h1 : (1 : Fin 3) ∈ I
    · have h2 : (2 : Fin 3) ∉ I := fun h => hnot ⟨h1, h⟩
      refine ⟨{0, 1}, by simp [partMatroid0_12], fun x hx => ?_⟩
      fin_cases x
      · decide
      · decide
      · exact absurd hx h2
    · refine ⟨{0, 2}, by simp [partMatroid0_12], fun x hx => ?_⟩
      fin_cases x
      · decide
      · exact absurd hx h1
      · decide

/-- Weighted coverage objective on `Fin 3`: `0` and `1` cover an element of weight `9`; `2` covers
an element of weight `5`. -/
def witness2924Fn (S : Finset (Fin 3)) : ℝ :=
  (if (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S then (9 : ℝ) else 0) +
  (if (2 : Fin 3) ∈ S then (5 : ℝ) else 0)

/-- `witness2924Fn` is nonnegative, monotone, and submodular. -/
lemma witness2924Fn_props : IsNonnegMonotoneSubmod witness2924Fn := by
  refine ⟨fun S => by unfold witness2924Fn; split_ifs <;> norm_num,
    fun S T hST => by
      unfold witness2924Fn
      have h1 : ((0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S) → ((0 : Fin 3) ∈ T ∨ (1 : Fin 3) ∈ T) :=
        fun h => h.elim (fun h0 => Or.inl (hST h0)) (fun h1 => Or.inr (hST h1))
      have h2 : (2 : Fin 3) ∈ S → (2 : Fin 3) ∈ T := fun h => hST h
      by_cases a : (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S <;>
        by_cases b : (2 : Fin 3) ∈ S
      · simp [a, b, h1 a, h2 b]
      · simp only [a, b, h1 a, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [a, b, h2 b, ↓reduceIte]; split_ifs <;> norm_num
      · simp only [a, b, ↓reduceIte]; split_ifs <;> norm_num,
    fun S T => by
      unfold witness2924Fn
      by_cases h0S : (0 : Fin 3) ∈ S <;> by_cases h1S : (1 : Fin 3) ∈ S <;>
        by_cases h2S : (2 : Fin 3) ∈ S <;>
        by_cases h0T : (0 : Fin 3) ∈ T <;> by_cases h1T : (1 : Fin 3) ∈ T <;>
        by_cases h2T : (2 : Fin 3) ∈ T <;>
        simp [h0S, h1S, h2S, h0T, h1T, h2T] <;> norm_num⟩

/-- Concrete 3-element rank-2 partition-matroid stochastic monotone submodular instance
(`p = (1/3, 5/6, 1)`) exhibiting exact adaptivity gap `29 / 24 > 1`. -/
def witness2924Inst : StochSubmodMatroidInst 3 where
  M := partMatroid0_12
  f := witness2924Fn
  hf := witness2924Fn_props
  p := fun i => if i = 0 then (1 : ℝ) / 3 else if i = 1 then (5 : ℝ) / 6 else 1
  p_bounds := fun i => by fin_cases i <;> norm_num

/-- Adaptive probing tree on `witness2924Inst`: probe `0`; if active, probe `2`; if inactive,
probe `1`. -/
def witness2924AdaptTree : SubmodProbeTree 3 :=
  .probe 0 (.probe 2 .stop .stop) (.probe 1 .stop .stop)

/-- `witness2924AdaptTree` is valid on `witness2924Inst.M`. -/
lemma witness2924AdaptTree_valid : witness2924AdaptTree.Valid witness2924Inst.M ∅ := by
  refine ⟨by decide, (partMatroid0_12_isIndep_iff _).mpr (by decide), ?_, ?_⟩
  · exact ⟨by decide, (partMatroid0_12_isIndep_iff _).mpr (by decide), trivial, trivial⟩
  · exact ⟨by decide, (partMatroid0_12_isIndep_iff _).mpr (by decide), trivial, trivial⟩

/-- Helper evaluating `expectProd witness2924Inst.p g` explicitly over its 4 support sets. -/
lemma witness2924Inst_expectProd_eq (g : Finset (Fin 3) → ℝ) :
    expectProd witness2924Inst.p g =
      ((1 : ℝ) / 9) * g {2} + ((1 : ℝ) / 18) * g {0, 2} +
      ((5 : ℝ) / 9) * g {1, 2} + ((5 : ℝ) / 18) * g {0, 1, 2} := by
  have hwt : ∀ S : Finset (Fin 3),
      prodWeight witness2924Inst.p S =
        if (2 : Fin 3) ∈ S then
          if (0 : Fin 3) ∈ S then (if (1 : Fin 3) ∈ S then (5 : ℝ) / 18 else (1 : ℝ) / 18)
          else (if (1 : Fin 3) ∈ S then (5 : ℝ) / 9 else (1 : ℝ) / 9)
        else 0 := by
    intro S
    have hprod_ite : prodWeight witness2924Inst.p S =
        ∏ i : Fin 3, if i ∈ S then witness2924Inst.p i else 1 - witness2924Inst.p i := by
      unfold prodWeight prodWeightOn
      rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
      congr 2; ext i; simp
    rw [hprod_ite, Fin.prod_univ_three]
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S <;>
      simp [witness2924Inst, h0, h1, h2] <;> norm_num
  unfold expectProd
  simp_rw [hwt]
  have hsub : (Finset.univ.filter fun S : Finset (Fin 3) => (2 : Fin 3) ∈ S) =
      {{2}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide
  have hsum :
      ∑ S : Finset (Fin 3), g S *
        (if (2 : Fin 3) ∈ S then
          if (0 : Fin 3) ∈ S then (if (1 : Fin 3) ∈ S then (5 : ℝ) / 18 else (1 : ℝ) / 18)
          else (if (1 : Fin 3) ∈ S then (5 : ℝ) / 9 else (1 : ℝ) / 9)
        else 0) =
      ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin 3) => (2 : Fin 3) ∈ S),
        g S *
          (if (0 : Fin 3) ∈ S then (if (1 : Fin 3) ∈ S then (5 : ℝ) / 18 else (1 : ℝ) / 18)
           else (if (1 : Fin 3) ∈ S then (5 : ℝ) / 9 else (1 : ℝ) / 9)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  rw [hsum, hsub]
  have hne1 : ({2} : Finset (Fin 3)) ≠ {0, 2} := by decide
  have hne2 : ({2} : Finset (Fin 3)) ≠ {1, 2} := by decide
  have hne3 : ({2} : Finset (Fin 3)) ≠ {0, 1, 2} := by decide
  have hne4 : ({0, 2} : Finset (Fin 3)) ≠ {1, 2} := by decide
  have hne5 : ({0, 2} : Finset (Fin 3)) ≠ {0, 1, 2} := by decide
  have hne6 : ({1, 2} : Finset (Fin 3)) ≠ {0, 1, 2} := by decide
  have m10 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have m11 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have m20 : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by decide
  have m21 : (1 : Fin 3) ∉ ({0, 2} : Finset (Fin 3)) := by decide
  have m30 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have m31 : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := by decide
  have m40 : (0 : Fin 3) ∈ ({0, 1, 2} : Finset (Fin 3)) := by decide
  have m41 : (1 : Fin 3) ∈ ({0, 1, 2} : Finset (Fin 3)) := by decide
  simp only [Finset.mem_insert, Finset.mem_singleton, hne1, hne2, hne3, hne4, hne5, hne6,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
    m10, m11, m20, m21, m30, m31, m40, m41, ↓reduceIte]
  ring

/-- `witness2924AdaptTree` achieves exact expected reward `29 / 3`. -/
lemma witness2924Inst_adapt_val : witness2924Inst.expectReward witness2924AdaptTree = 29 / 3 := by
  unfold StochSubmodMatroidInst.expectReward
  rw [witness2924Inst_expectProd_eq]
  have s1 : witness2924AdaptTree.selectedSet {2} = ∅ := by decide
  have s2 : witness2924AdaptTree.selectedSet {0, 2} = {0, 2} := by decide
  have s3 : witness2924AdaptTree.selectedSet {1, 2} = {1} := by decide
  have s4 : witness2924AdaptTree.selectedSet {0, 1, 2} = {0, 2} := by decide
  rw [s1, s2, s3, s4]
  simp [witness2924Inst, witness2924Fn]
  norm_num

/-- Non-adaptive independent sets `{0, 1}` and `{0, 2}` both attain exact value `8`. -/
lemma witness2924Inst_nonadap_01_val : witness2924Inst.nonAdapVal {0, 1} = 8 := by
  unfold StochSubmodMatroidInst.nonAdapVal
  rw [witness2924Inst_expectProd_eq]
  have s1 : ({0, 1} : Finset (Fin 3)) ∩ {2} = ∅ := by decide
  have s2 : ({0, 1} : Finset (Fin 3)) ∩ {0, 2} = {0} := by decide
  have s3 : ({0, 1} : Finset (Fin 3)) ∩ {1, 2} = {1} := by decide
  have s4 : ({0, 1} : Finset (Fin 3)) ∩ {0, 1, 2} = {0, 1} := by decide
  rw [s1, s2, s3, s4]
  simp [witness2924Inst, witness2924Fn]
  norm_num

/-- Non-adaptive independent set `{0, 2}` also attains exact value `8`. -/
lemma witness2924Inst_nonadap_02_val : witness2924Inst.nonAdapVal {0, 2} = 8 := by
  unfold StochSubmodMatroidInst.nonAdapVal
  rw [witness2924Inst_expectProd_eq]
  have s1 : ({0, 2} : Finset (Fin 3)) ∩ {2} = {2} := by decide
  have s2 : ({0, 2} : Finset (Fin 3)) ∩ {0, 2} = {0, 2} := by decide
  have s3 : ({0, 2} : Finset (Fin 3)) ∩ {1, 2} = {2} := by decide
  have s4 : ({0, 2} : Finset (Fin 3)) ∩ {0, 1, 2} = {0, 2} := by decide
  rw [s1, s2, s3, s4]
  simp [witness2924Inst, witness2924Fn]
  norm_num

/-- Every independent set `I` of `witness2924Inst.M` achieves non-adaptive value `≤ 8`. -/
lemma witness2924Inst_all_nonadap_le_8 (I : Finset (Fin 3)) (hI : witness2924Inst.M.IsIndep I) :
    witness2924Inst.nonAdapVal I ≤ 8 := by
  rcases hI with ⟨B, hB, hIB⟩
  have hmono : witness2924Inst.nonAdapVal I ≤ witness2924Inst.nonAdapVal B :=
    expectProd_mono (fun i => (witness2924Inst.p_bounds i).1)
      (fun i => (witness2924Inst.p_bounds i).2) fun A =>
        witness2924Inst.hf.2.1 (Finset.inter_subset_inter_right hIB)
  simp only [witness2924Inst, partMatroid0_12, Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB with rfl | rfl
  · linarith [witness2924Inst_nonadap_01_val]
  · linarith [witness2924Inst_nonadap_02_val]

/-- **Certified Concrete Separation Witness (`an16_29_24_adaptivity_gap_witness`):**
On `witness2924Inst` (rank-2 partition matroid `{{0, 1}, {0, 2}}`, `p = (1/3, 5/6, 1)`, coverage
weights `9, 5`):
1. `witness2924AdaptTree` is valid and achieves expected reward `29 / 3`;
2. Every independent set achieves non-adaptive reward `≤ 8`, attained by `{0, 1}` and `{0, 2}`;
3. The exact adaptivity ratio equals `(29 / 3) / 8 = 29 / 24`, strictly exceeding `1` and
   satisfying the tight AN '16 upper bound `e / (e - 1)`. -/
theorem an16_29_24_adaptivity_gap_witness :
    witness2924AdaptTree.Valid witness2924Inst.M ∅ ∧
    witness2924Inst.expectReward witness2924AdaptTree = 29 / 3 ∧
    witness2924Inst.nonAdapVal {0, 1} = 8 ∧
    witness2924Inst.nonAdapVal {0, 2} = 8 ∧
    (∀ I : Finset (Fin 3), witness2924Inst.M.IsIndep I → witness2924Inst.nonAdapVal I ≤ 8) ∧
    witness2924Inst.expectReward witness2924AdaptTree / witness2924Inst.nonAdapVal {0, 1} = 29 / 24 ∧
    (1 : ℝ) < 29 / 24 ∧ (29 : ℝ) / 24 ≤ Real.exp 1 / (Real.exp 1 - 1) := by
  refine ⟨witness2924AdaptTree_valid, witness2924Inst_adapt_val, witness2924Inst_nonadap_01_val,
    witness2924Inst_nonadap_02_val, witness2924Inst_all_nonadap_le_8, ?_, by norm_num, ?_⟩
  · rw [witness2924Inst_adapt_val, witness2924Inst_nonadap_01_val]; norm_num
  · obtain ⟨I, hI, hgap⟩ := an16_submodular_matroid_adaptivity_gap witness2924Inst witness2924AdaptTree_valid
    have hle8 := witness2924Inst_all_nonadap_le_8 I hI
    have hexp_gt1 : 1 < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
    have hfac_nn : 0 ≤ Real.exp 1 / (Real.exp 1 - 1) :=
      div_nonneg (Real.exp_pos 1).le (sub_pos.mpr hexp_gt1).le
    rw [witness2924Inst_adapt_val] at hgap
    nlinarith

end Witness29Over24

end

end PNP.AsadpourNazerzadehSubmodularMatroidGapTheorem
