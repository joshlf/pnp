/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GMRSWDistributedEstimationCore
import PNP.GMRSWOneWayAndGeneralCommUB
import PNP.GMRSWDivergenceAndCBDDecomp
import PNP.SherstovDiscrepancyAndCommLB
import PNP.BPSNOFDiscrepancyAndGIPBounds
import PNP.AlgebrizationBarrier
import PNP.GrandBarrierSynthesis

/-!
# Pairwise Discrepancy, Distributed Estimation Lower Bounds, and `GMRSW25` Atlas (`§2.1, §5`)

This capstone module completes the formalization of Section 5 and synthesizes Sections 2.1 and 5
of Parikshit Gopalan, Raghu Meka, Prasad Raghavendra, Mihir Singhal, and Avi Wigderson, *The
communication complexity of distributed estimation* (`https://arxiv.org/abs/2511.21015`,
`doi:10.48550/arXiv.2511.21015`) with zero direct `Mathlib` imports and zero external black-box
assumptions:

1. **CBD & General Max-Divergence Variance Lower Bounds (`Section 1`, `Lem 5.15`, `Lem 5.14 / 5.16`):**
   - Composes `GMRSWDivergenceAndCBDDecomp` (`lem5_13_cbd_decomposition`, `lem5_17`, `lem5_18`,
     `[GMRSW25-E6]`) with `lem5_15_cbd_variance_lb` (`|SZ| ≤ (t_X t_Y)^2`, `10 ≤ t_X, t_Y`)
     and `lem5_14_general_div_variance_lb` (`2^(120k)`, `[GMRSW25-E3/E4]`).
2. **Discrepancy Lower Bounds (`Section 2`, `Thm 5.2`, `Cor 5.3`, `Cor 5.4`, `[GMRSW25-E1..E3]`):**
   - `thm5_2_est_lower_bound`: `1 / (4000 * ε^2) ≤ (⌈m_A⌉ + 1) * (⌈m_B⌉ + 1)` whenever
     `ε ≥ Disc_Θ(f)^(1/200)`.
   - `cor5_3_two_way_lb`, `cor5_3_two_way_boosted_lb`, and `cor5_3_one_way_lb`: two-way
     `Ω(log(1/Disc)/ε)` and one-way `Ω(log(1/Disc)/ε^2)` lower bounds matching `Thm 2.2` up to
     polylogarithmic factors.
   - `cor5_4_ip_lower_bounds`: derives `Disc_Unif(IP_n) ≤ 2^(-n/2)` from
     `BPSNOFDiscrepancyAndGIPBounds.gip_bns_discrepancy_bound`, proving `Ω(n / ε)` two-way and
     `Ω(n / ε^2)` one-way lower bounds alongside `BPSNOFDiscrepancyAndGIPBounds.ip_nof_comm_lb`
     and `GMRSWOneWayAndGeneralCommUB.cor2_7_bool_hypercube_ub`.
3. **Barriers, Concrete Thresholds, & Master Atlas (`Section 3`):**
   - Cross-links `SherstovDiscrepancyAndCommLB.randComm_generalized_discrepancy_lb` and
     `AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np`.
   - Packages the Peano-free master atlas `gmrsw25_peano_free_master_atlas` and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` solely to
     `gmrsw25_peano_consistent_grand_barrier_capstone`.
-/

set_option autoImplicit false

namespace PNP.GMRSWDiscrepancyLBandAtlas

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore
open PNP.RandomizedQueryAndCommCore
open PNP.CommunicationComplexityClassesCore
open PNP.MNSW98RoundEliminationCore
open PNP.GMRSWDistributedEstimationCore
open PNP.GMRSWOneWayAndGeneralCommUB
open PNP.GMRSWDivergenceAndCBDDecomp

/-! ## Section 1: CBD & General Variance Lower Bounds (`Lem 5.15`, `Lem 5.14 / 5.16`, `[E3]`, `[E4]`) -/

section VarianceLowerBounds

open Classical

/-- Single-coordinate marginal `D_{X_i}` on `Q`. -/
noncomputable def singleCoordMarginal {Q : Type} [Fintype Q] {t : Nat}
    (D : (Fin t → Q) → ℝ) (i : Fin t) (q : Q) : ℝ :=
  ∑ x : Fin t → Q, if x i = q then D x else 0

/-- Two-coordinate marginal `D_{X_i, X_{i'}}` on `Q × Q`. -/
noncomputable def pairCoordMarginal {Q : Type} [Fintype Q] {t : Nat}
    (D : (Fin t → Q) → ℝ) (i i' : Fin t) (p : Q × Q) : ℝ :=
  ∑ x : Fin t → Q, if x i = p.1 ∧ x i' = p.2 then D x else 0

private theorem isDist_singleCoordMarginal {Q : Type} [Fintype Q] {t : Nat}
    {D : (Fin t → Q) → ℝ} (hD : IsDist D) (i : Fin t) :
    IsDist (singleCoordMarginal D i) := by
  refine ⟨fun q => Finset.sum_nonneg fun x _ => by
      split_ifs <;> [exact hD.nonneg x; exact le_refl 0],
    ?_⟩
  unfold singleCoordMarginal
  rw [Finset.sum_comm]
  have hpt : ∀ x : Fin t → Q, (∑ q : Q, if x i = q then D x else 0) = D x := fun x => by
    have huniq : (Finset.univ : Finset Q).filter (fun q => x i = q) = {x i} := by
      ext q; simp [eq_comm]
    rw [← Finset.sum_filter, huniq, Finset.sum_singleton]
  exact (Finset.sum_congr rfl fun x _ => hpt x).trans hD.sum_eq_one

private theorem isDist_pairCoordMarginal {Q : Type} [Fintype Q] {t : Nat}
    {D : (Fin t → Q) → ℝ} (hD : IsDist D) (i i' : Fin t) :
    IsDist (pairCoordMarginal D i i') := by
  refine ⟨fun p => Finset.sum_nonneg fun x _ => by
      split_ifs <;> [exact hD.nonneg x; exact le_refl 0],
    ?_⟩
  unfold pairCoordMarginal
  rw [Finset.sum_comm]
  have hpt : ∀ x : Fin t → Q, (∑ p : Q × Q, if x i = p.1 ∧ x i' = p.2 then D x else 0) = D x :=
    fun x => by
      have huniq : (Finset.univ : Finset (Q × Q)).filter (fun p => x i = p.1 ∧ x i' = p.2) =
          {(x i, x i')} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => Prod.ext h1.symm h2.symm, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
      rw [← Finset.sum_filter, huniq, Finset.sum_singleton]
  exact (Finset.sum_congr rfl fun x _ => hpt x).trans hD.sum_eq_one

private theorem ratioBound_coordMarginal_of_ratioBound {Q : Type} [Fintype Q] {t : Nat}
    {P D : (Fin t → Q) → ℝ} {M : ℝ} (hRB : RatioBound P D M) (S : Finset (Fin t)) :
    RatioBound (coordMarginal P S) (coordMarginal D S) M := by
  refine ⟨fun α => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hRB.1 x; exact le_refl 0],
    fun α => Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hRB.2.1 x; exact le_refl 0],
    fun α => ?_⟩
  unfold coordMarginal
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact hRB.2.2 x
  · rw [mul_zero]

private theorem ite_eq_then {α : Type*} {P : Prop} [Decidable P] (a b : α) (h : P) :
    (if P then a else b) = a := by
  simp [h]

private theorem ite_eq_else {α : Type*} {P : Prop} [Decidable P] (a b : α) (h : ¬P) :
    (if P then a else b) = b := by
  simp [h]

private theorem singleCoordMarginal_eq {Q : Type} [Fintype Q] {t : Nat}
    (D : (Fin t → Q) → ℝ) (i : Fin t) (q : Q) :
    singleCoordMarginal D i q = coordMarginal D {i} (fun _ => q) := by
  unfold singleCoordMarginal coordMarginal
  refine Finset.sum_congr rfl fun x _ => ?_
  have hiff : x i = q ↔ ∀ j : ({i} : Finset (Fin t)), x j.1 = q :=
    ⟨fun h ⟨j, hj⟩ => (Finset.mem_singleton.mp hj) ▸ h, fun h => h ⟨i, Finset.mem_singleton_self i⟩⟩
  by_cases hx : x i = q
  · rw [ite_eq_then _ _ hx, ite_eq_then _ _ (hiff.mp hx)]
  · rw [ite_eq_else _ _ hx, ite_eq_else _ _ (mt hiff.mpr hx)]

private theorem prodSubDist_singleton {Q : Type} {t : Nat} (Θ : Q → ℝ) (i : Fin t) (q : Q) :
    prodSubDist Θ ({i} : Finset (Fin t)) (fun _ => q) = Θ q := by
  unfold prodSubDist
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_singleton, pow_one]

private theorem ratioBound_singleCoordMarginal {Q : Type} [Fintype Q] {t : Nat}
    {D : (Fin t → Q) → ℝ} {Θ : Q → ℝ} {M : ℝ} (i : Fin t)
    (hRB : RatioBound (coordMarginal D {i}) (prodSubDist Θ {i}) M) :
    RatioBound (singleCoordMarginal D i) Θ M := by
  refine ⟨fun q => (singleCoordMarginal_eq D i q).symm ▸ hRB.1 (fun _ => q),
    fun q => (prodSubDist_singleton Θ i q).symm ▸ hRB.2.1 (fun _ => q), fun q => ?_⟩
  simpa only [singleCoordMarginal_eq, prodSubDist_singleton] using hRB.2.2 (fun _ => q)

private theorem pairCoordMarginal_eq {Q : Type} [Fintype Q] {t : Nat}
    (D : (Fin t → Q) → ℝ) {i i' : Fin t} (hne : i ≠ i') (p : Q × Q) :
    pairCoordMarginal D i i' p =
      coordMarginal D {i, i'} (fun u => if u.1 = i then p.1 else p.2) := by
  unfold pairCoordMarginal coordMarginal
  refine Finset.sum_congr rfl fun x _ => ?_
  let α : ↥({i, i'} : Finset (Fin t)) → Q := fun u => if u.1 = i then p.1 else p.2
  have hiff : (x i = p.1 ∧ x i' = p.2) ↔ ∀ u : ↥({i, i'} : Finset (Fin t)), x u.1 = α u := by
    constructor
    · rintro ⟨h1, h2⟩ ⟨u, hu⟩
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · simp [α, h1]
      · have hiu : u = i' := Finset.mem_singleton.mp hu'
        subst hiu
        simp [α, hne.symm, h2]
    · intro h
      refine ⟨by simpa [α] using h ⟨i, Finset.mem_insert_self i _⟩, ?_⟩
      have h2 := h ⟨i', Finset.mem_insert_of_mem (Finset.mem_singleton_self i')⟩
      simpa [α, hne.symm] using h2
  by_cases hx : x i = p.1 ∧ x i' = p.2
  · rw [ite_eq_then _ _ hx, ite_eq_then _ _ (hiff.mp hx)]
  · rw [ite_eq_else _ _ hx, ite_eq_else _ _ (mt hiff.mpr hx)]

private theorem prodSubDist_pair {Q : Type} [Fintype Q] {t : Nat} (Θ : Q → ℝ)
    {i i' : Fin t} (hne : i ≠ i') (p : Q × Q) :
    prodSubDist Θ ({i, i'} : Finset (Fin t)) (fun u => if u.1 = i then p.1 else p.2) =
      pairDist Θ Θ p := by
  unfold prodSubDist pairDist
  let g : Fin t → ℝ := fun u => if u = i then Θ p.1 else Θ p.2
  have h1 : (∏ u : ↥({i, i'} : Finset (Fin t)), Θ (if u.1 = i then p.1 else p.2)) =
      ∏ u ∈ ({i, i'} : Finset (Fin t)), g u := by
    rw [← Finset.prod_attach {i, i'} g]
    refine Finset.prod_congr rfl fun ⟨u, _⟩ _ => ?_
    by_cases hui : u = i
    · simp [g, hui]
    · simp [g, hui]
  rw [h1, Finset.prod_pair hne]
  simp [g, hne.symm]

private theorem ratioBound_pairCoordMarginal {Q : Type} [Fintype Q] {t : Nat}
    {D : (Fin t → Q) → ℝ} {Θ : Q → ℝ} {M : ℝ} {i i' : Fin t} (hne : i ≠ i')
    (hRB : RatioBound (coordMarginal D {i, i'}) (prodSubDist Θ {i, i'}) M) :
    RatioBound (pairCoordMarginal D i i') (pairDist Θ Θ) M := by
  refine ⟨fun p => (pairCoordMarginal_eq D hne p).symm ▸ hRB.1 _,
    fun p => (prodSubDist_pair Θ hne p).symm ▸ hRB.2.1 _, fun p => ?_⟩
  simpa only [pairCoordMarginal_eq D hne p, prodSubDist_pair Θ hne p] using
    hRB.2.2 (fun u => if u.1 = i then p.1 else p.2)

private theorem prodExpect_eval_single {X Y : Type} [Fintype X] [Fintype Y] {tX tY : Nat}
    (PX : (Fin tX → X) → ℝ) (PY : (Fin tY → Y) → ℝ) (f : X → Y → ℝ) (i : Fin tX) (j : Fin tY) :
    (∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * f (x i) (y j)) =
      ∑ a : X, ∑ b : Y, singleCoordMarginal PX i a * singleCoordMarginal PY j b * f a b := by
  unfold singleCoordMarginal
  have hrhs : (∑ a : X, ∑ b : Y,
      (∑ x : Fin tX → X, if x i = a then PX x else 0) *
      (∑ y : Fin tY → Y, if y j = b then PY y else 0) * f a b) =
      ∑ x : Fin tX → X, ∑ y : Fin tY → Y, ∑ a : X, ∑ b : Y,
        if x i = a ∧ y j = b then PX x * PY y * f a b else 0 := by
    have h1 : ∀ (a : X) (b : Y),
        (∑ x : Fin tX → X, if x i = a then PX x else 0) *
        (∑ y : Fin tY → Y, if y j = b then PY y else 0) * f a b =
        ∑ x : Fin tX → X, ∑ y : Fin tY → Y,
          if x i = a ∧ y j = b then PX x * PY y * f a b else 0 := fun a b => by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by
        by_cases hx : x i = a <;> by_cases hy : y j = b <;> simp [hx, hy]
    simp_rw [h1]
    have hsw_ax : ∀ a : X, (∑ b : Y, ∑ x : Fin tX → X, ∑ y : Fin tY → Y,
        if x i = a ∧ y j = b then PX x * PY y * f a b else 0) =
        ∑ x : Fin tX → X, ∑ b : Y, ∑ y : Fin tY → Y,
          if x i = a ∧ y j = b then PX x * PY y * f a b else 0 :=
      fun _ => Finset.sum_comm
    simp_rw [hsw_ax]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsw_by : ∀ a : X, (∑ b : Y, ∑ y : Fin tY → Y,
        if x i = a ∧ y j = b then PX x * PY y * f a b else 0) =
        ∑ y : Fin tY → Y, ∑ b : Y,
          if x i = a ∧ y j = b then PX x * PY y * f a b else 0 :=
      fun _ => Finset.sum_comm
    simp_rw [hsw_by]
    rw [Finset.sum_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hb : ∀ a : X, (∑ b : Y, if x i = a ∧ y j = b then PX x * PY y * f a b else 0) =
      if x i = a then PX x * PY y * f a (y j) else 0 := fun a => by
    by_cases ha : x i = a
    · have huniq : (Finset.univ : Finset Y).filter (fun b => x i = a ∧ y j = b) = {y j} := by
        ext b; simp [ha, eq_comm]
      rw [← Finset.sum_filter, huniq, Finset.sum_singleton]
      simp [ha]
    · simp [ha]
  simp_rw [hb]
  have huniq : (Finset.univ : Finset X).filter (fun a => x i = a) = {x i} := by
    ext a; simp [eq_comm]
  rw [← Finset.sum_filter, huniq, Finset.sum_singleton]

private theorem prodExpect_eval_same_fst {X Y : Type} [Fintype X] [Fintype Y] {tX tY : Nat}
    (PX : (Fin tX → X) → ℝ) (PY : (Fin tY → Y) → ℝ) (f : X → Y → ℝ)
    (i : Fin tX) (j j' : Fin tY) :
    (∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i) (y j'))) =
      ∑ a : X, ∑ b12 : Y × Y,
        singleCoordMarginal PX i a * pairCoordMarginal PY j j' b12 * (f a b12.1 * f a b12.2) := by
  unfold singleCoordMarginal pairCoordMarginal
  have hrhs : (∑ a : X, ∑ b12 : Y × Y,
      (∑ x : Fin tX → X, if x i = a then PX x else 0) *
      (∑ y : Fin tY → Y, if y j = b12.1 ∧ y j' = b12.2 then PY y else 0) *
        (f a b12.1 * f a b12.2)) =
      ∑ x : Fin tX → X, ∑ y : Fin tY → Y, ∑ a : X, ∑ b12 : Y × Y,
        if x i = a ∧ y j = b12.1 ∧ y j' = b12.2 then
          PX x * PY y * (f a b12.1 * f a b12.2) else 0 := by
    have h1 : ∀ (a : X) (b12 : Y × Y),
        (∑ x : Fin tX → X, if x i = a then PX x else 0) *
        (∑ y : Fin tY → Y, if y j = b12.1 ∧ y j' = b12.2 then PY y else 0) *
          (f a b12.1 * f a b12.2) =
        ∑ x : Fin tX → X, ∑ y : Fin tY → Y,
          if x i = a ∧ y j = b12.1 ∧ y j' = b12.2 then
            PX x * PY y * (f a b12.1 * f a b12.2) else 0 := fun a b12 => by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by
        by_cases hx : x i = a <;> by_cases hy : y j = b12.1 ∧ y j' = b12.2 <;> simp [hx, hy]
    simp_rw [h1]
    have hsw_ax : ∀ a : X, (∑ b12 : Y × Y, ∑ x : Fin tX → X, ∑ y : Fin tY → Y,
        if x i = a ∧ y j = b12.1 ∧ y j' = b12.2 then
          PX x * PY y * (f a b12.1 * f a b12.2) else 0) =
        ∑ x : Fin tX → X, ∑ b12 : Y × Y, ∑ y : Fin tY → Y,
          if x i = a ∧ y j = b12.1 ∧ y j' = b12.2 then
            PX x * PY y * (f a b12.1 * f a b12.2) else 0 :=
      fun _ => Finset.sum_comm
    simp_rw [hsw_ax]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsw_by : ∀ a : X, (∑ b12 : Y × Y, ∑ y : Fin tY → Y,
        if x i = a ∧ y j = b12.1 ∧ y j' = b12.2 then
          PX x * PY y * (f a b12.1 * f a b12.2) else 0) =
        ∑ y : Fin tY → Y, ∑ b12 : Y × Y,
          if x i = a ∧ y j = b12.1 ∧ y j' = b12.2 then
            PX x * PY y * (f a b12.1 * f a b12.2) else 0 :=
      fun _ => Finset.sum_comm
    simp_rw [hsw_by]
    rw [Finset.sum_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hb : ∀ a : X, (∑ b12 : Y × Y,
      if x i = a ∧ y j = b12.1 ∧ y j' = b12.2 then PX x * PY y * (f a b12.1 * f a b12.2) else 0) =
      if x i = a then PX x * PY y * (f a (y j) * f a (y j')) else 0 := fun a => by
    by_cases ha : x i = a
    · have huniq : (Finset.univ : Finset (Y × Y)).filter
          (fun b12 => x i = a ∧ y j = b12.1 ∧ y j' = b12.2) = {(y j, y j')} := by
        ext ⟨b1, b2⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.ext_iff]
        exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨ha, h1.symm, h2.symm⟩⟩
      rw [← Finset.sum_filter, huniq, Finset.sum_singleton]
      simp [ha]
    · simp [ha]
  simp_rw [hb]
  have huniq : (Finset.univ : Finset X).filter (fun a => x i = a) = {x i} := by
    ext a; simp [eq_comm]
  rw [← Finset.sum_filter, huniq, Finset.sum_singleton]

private theorem prodExpect_eval_diff {X Y : Type} [Fintype X] [Fintype Y] {tX tY : Nat}
    (PX : (Fin tX → X) → ℝ) (PY : (Fin tY → Y) → ℝ) (f : X → Y → ℝ)
    (i i' : Fin tX) (j j' : Fin tY) :
    (∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i') (y j'))) =
      ∑ a12 : X × X, ∑ b12 : Y × Y,
        pairCoordMarginal PX i i' a12 * pairCoordMarginal PY j j' b12 *
          (f a12.1 b12.1 * f a12.2 b12.2) := by
  unfold pairCoordMarginal
  have hrhs : (∑ a12 : X × X, ∑ b12 : Y × Y,
      (∑ x : Fin tX → X, if x i = a12.1 ∧ x i' = a12.2 then PX x else 0) *
      (∑ y : Fin tY → Y, if y j = b12.1 ∧ y j' = b12.2 then PY y else 0) *
        (f a12.1 b12.1 * f a12.2 b12.2)) =
      ∑ x : Fin tX → X, ∑ y : Fin tY → Y, ∑ a12 : X × X, ∑ b12 : Y × Y,
        if (x i = a12.1 ∧ x i' = a12.2) ∧ (y j = b12.1 ∧ y j' = b12.2) then
          PX x * PY y * (f a12.1 b12.1 * f a12.2 b12.2) else 0 := by
    have h1 : ∀ (a12 : X × X) (b12 : Y × Y),
        (∑ x : Fin tX → X, if x i = a12.1 ∧ x i' = a12.2 then PX x else 0) *
        (∑ y : Fin tY → Y, if y j = b12.1 ∧ y j' = b12.2 then PY y else 0) *
          (f a12.1 b12.1 * f a12.2 b12.2) =
        ∑ x : Fin tX → X, ∑ y : Fin tY → Y,
          if (x i = a12.1 ∧ x i' = a12.2) ∧ (y j = b12.1 ∧ y j' = b12.2) then
            PX x * PY y * (f a12.1 b12.1 * f a12.2 b12.2) else 0 := fun a12 b12 => by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => by
        by_cases hx : x i = a12.1 ∧ x i' = a12.2 <;>
          by_cases hy : y j = b12.1 ∧ y j' = b12.2 <;> simp [hx, hy]
    simp_rw [h1]
    have hsw_ax : ∀ a12 : X × X, (∑ b12 : Y × Y, ∑ x : Fin tX → X, ∑ y : Fin tY → Y,
        if (x i = a12.1 ∧ x i' = a12.2) ∧ (y j = b12.1 ∧ y j' = b12.2) then
          PX x * PY y * (f a12.1 b12.1 * f a12.2 b12.2) else 0) =
        ∑ x : Fin tX → X, ∑ b12 : Y × Y, ∑ y : Fin tY → Y,
          if (x i = a12.1 ∧ x i' = a12.2) ∧ (y j = b12.1 ∧ y j' = b12.2) then
            PX x * PY y * (f a12.1 b12.1 * f a12.2 b12.2) else 0 :=
      fun _ => Finset.sum_comm
    simp_rw [hsw_ax]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hsw_by : ∀ a12 : X × X, (∑ b12 : Y × Y, ∑ y : Fin tY → Y,
        if (x i = a12.1 ∧ x i' = a12.2) ∧ (y j = b12.1 ∧ y j' = b12.2) then
          PX x * PY y * (f a12.1 b12.1 * f a12.2 b12.2) else 0) =
        ∑ y : Fin tY → Y, ∑ b12 : Y × Y,
          if (x i = a12.1 ∧ x i' = a12.2) ∧ (y j = b12.1 ∧ y j' = b12.2) then
            PX x * PY y * (f a12.1 b12.1 * f a12.2 b12.2) else 0 :=
      fun _ => Finset.sum_comm
    simp_rw [hsw_by]
    rw [Finset.sum_comm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hb : ∀ a12 : X × X, (∑ b12 : Y × Y,
      if (x i = a12.1 ∧ x i' = a12.2) ∧ (y j = b12.1 ∧ y j' = b12.2) then
        PX x * PY y * (f a12.1 b12.1 * f a12.2 b12.2) else 0) =
      if x i = a12.1 ∧ x i' = a12.2 then
        PX x * PY y * (f a12.1 (y j) * f a12.2 (y j')) else 0 := fun a12 => by
    by_cases ha : x i = a12.1 ∧ x i' = a12.2
    · have huniq : (Finset.univ : Finset (Y × Y)).filter
          (fun b12 => (x i = a12.1 ∧ x i' = a12.2) ∧ (y j = b12.1 ∧ y j' = b12.2)) =
          {(y j, y j')} := by
        ext ⟨b1, b2⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.ext_iff]
        exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨ha, h1.symm, h2.symm⟩⟩
      rw [← Finset.sum_filter, huniq, Finset.sum_singleton]
      simp [ha]
    · simp [ha]
  simp_rw [hb]
  have huniq : (Finset.univ : Finset (X × X)).filter (fun a12 => x i = a12.1 ∧ x i' = a12.2) =
      {(x i, x i')} := by
    ext ⟨a1, a2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  rw [← Finset.sum_filter, huniq, Finset.sum_singleton]

private theorem prodVar_eq_expect_sq_sub_sq_expect {X Y : Type} [Fintype X] [Fintype Y]
    {PX : X → ℝ} {PY : Y → ℝ} (hPX : IsDist PX) (hPY : IsDist PY) (g : X → Y → ℝ) :
    prodVar PX PY g = prodExpect PX PY (fun x y => g x y ^ 2) - (prodExpect PX PY g) ^ 2 := by
  have hsum1 : ∑ x : X, ∑ y : Y, PX x * PY y = 1 := by
    simp_rw [← Finset.mul_sum, hPY.sum_eq_one, mul_one]
    exact hPX.sum_eq_one
  let μ := prodExpect PX PY g
  unfold prodVar prodExpect
  have hexp : ∀ x y, PX x * PY y * (g x y - μ) ^ 2 =
      PX x * PY y * (g x y ^ 2) + (-2 * μ) * (PX x * PY y * g x y) +
      μ ^ 2 * (PX x * PY y) := fun x y => by ring
  have hlin : (∑ x : X, ∑ y : Y, PX x * PY y * (g x y - μ) ^ 2) =
      (∑ x : X, ∑ y : Y, PX x * PY y * g x y ^ 2) +
      (-2 * μ) * (∑ x : X, ∑ y : Y, PX x * PY y * g x y) +
      μ ^ 2 * (∑ x : X, ∑ y : Y, PX x * PY y) := by
    have hrow : ∀ x : X, (∑ y : Y, PX x * PY y * (g x y - μ) ^ 2) =
        (∑ y : Y, PX x * PY y * g x y ^ 2) +
        (-2 * μ) * (∑ y : Y, PX x * PY y * g x y) +
        μ ^ 2 * (∑ y : Y, PX x * PY y) := fun x => by
      simp_rw [hexp x, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
  change (∑ x : X, ∑ y : Y, PX x * PY y * (g x y - μ) ^ 2) =
    (∑ x : X, ∑ y : Y, PX x * PY y * g x y ^ 2) - μ ^ 2
  rw [hlin, hsum1]
  change (∑ x : X, ∑ y : Y, PX x * PY y * g x y ^ 2) + (-2 * μ) * μ + μ ^ 2 * 1 =
    (∑ x : X, ∑ y : Y, PX x * PY y * g x y ^ 2) - μ ^ 2
  ring

private theorem sum_sum_sq_decomp {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (S₁ : Finset ι) (S₂ : Finset κ) (h : ι → κ → ℝ) :
    (∑ i ∈ S₁, ∑ j ∈ S₂, h i j) ^ 2 =
      (∑ i ∈ S₁, ∑ j ∈ S₂, h i j ^ 2) +
      (∑ i ∈ S₁, ∑ j ∈ S₂, ∑ j' ∈ S₂.erase j, h i j * h i j') +
      (∑ j ∈ S₂, ∑ i ∈ S₁, ∑ i' ∈ S₁.erase i, h i j * h i' j) +
      (∑ i ∈ S₁, ∑ i' ∈ S₁.erase i, ∑ j ∈ S₂, ∑ j' ∈ S₂.erase j, h i j * h i' j') := by
  rw [sq, Finset.sum_mul]
  have h1 : ∀ i ∈ S₁, (∑ j ∈ S₂, h i j) * (∑ i' ∈ S₁, ∑ j' ∈ S₂, h i' j') =
      (∑ j ∈ S₂, h i j ^ 2) +
      (∑ j ∈ S₂, ∑ j' ∈ S₂.erase j, h i j * h i j') +
      (∑ i' ∈ S₁.erase i, ∑ j ∈ S₂, h i j * h i' j) +
      (∑ i' ∈ S₁.erase i, ∑ j ∈ S₂, ∑ j' ∈ S₂.erase j, h i j * h i' j') := by
    intro i hi
    rw [Finset.mul_sum, ← Finset.add_sum_erase S₁ (fun i' => (∑ j ∈ S₂, h i j) * ∑ j' ∈ S₂, h i' j') hi]
    have hdiag : (∑ j ∈ S₂, h i j) * ∑ j' ∈ S₂, h i j' =
        (∑ j ∈ S₂, h i j ^ 2) + ∑ j ∈ S₂, ∑ j' ∈ S₂.erase j, h i j * h i j' := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hsplit : ∀ j ∈ S₂, (∑ j' ∈ S₂, h i j * h i j') =
          h i j ^ 2 + ∑ j' ∈ S₂.erase j, h i j * h i j' := fun j hj => by
        rw [← Finset.add_sum_erase S₂ (fun j' => h i j * h i j') hj, sq]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hoff : (∑ i' ∈ S₁.erase i, (∑ j ∈ S₂, h i j) * ∑ j' ∈ S₂, h i' j') =
        (∑ i' ∈ S₁.erase i, ∑ j ∈ S₂, h i j * h i' j) +
        (∑ i' ∈ S₁.erase i, ∑ j ∈ S₂, ∑ j' ∈ S₂.erase j, h i j * h i' j') := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hsplit : ∀ j ∈ S₂, (∑ j' ∈ S₂, h i j * h i' j') =
          h i j * h i' j + ∑ j' ∈ S₂.erase j, h i j * h i' j' := fun j hj =>
        (Finset.add_sum_erase S₂ (fun j' => h i j * h i' j') hj).symm
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    rw [hdiag, hoff]
    ring
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.sum_add_distrib]
  have hcomm3' : (∑ i ∈ S₁, ∑ i' ∈ S₁.erase i, ∑ j ∈ S₂, h i j * h i' j) =
      ∑ j ∈ S₂, ∑ i ∈ S₁, ∑ i' ∈ S₁.erase i, h i j * h i' j := by
    have hinner : ∀ i ∈ S₁, (∑ i' ∈ S₁.erase i, ∑ j ∈ S₂, h i j * h i' j) =
        ∑ j ∈ S₂, ∑ i' ∈ S₁.erase i, h i j * h i' j := fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  rw [hcomm3']

private theorem sum_sum_fInt_mem_Icc {ι κ : Type} {S₁ : Finset ι} {S₂ : Finset κ}
    {tX tY : Nat} (h1 : S₁.card ≤ tX) (h2 : S₂.card ≤ tY)
    (g : ι → κ → ℤ) (hg : ∀ i j, g i j = 1 ∨ g i j = -1) :
    ∑ i ∈ S₁, ∑ j ∈ S₂, g i j ∈ Finset.Icc (-((tX * tY : Nat) : ℤ)) ((tX * tY : Nat) : ℤ) := by
  have hlo : ∀ i j, (-1 : ℤ) ≤ g i j := fun i j => by rcases hg i j with h | h <;> omega
  have hhi : ∀ i j, g i j ≤ (1 : ℤ) := fun i j => by rcases hg i j with h | h <;> omega
  have hmul : ((S₁.card * S₂.card : Nat) : ℤ) ≤ ((tX * tY : Nat) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul h1 h2
  simp only [Finset.mem_Icc]
  constructor
  · have hsum_lo : -((S₁.card * S₂.card : Nat) : ℤ) ≤ ∑ i ∈ S₁, ∑ j ∈ S₂, g i j := by
      calc -((S₁.card * S₂.card : Nat) : ℤ)
          = ∑ _i ∈ S₁, ∑ _j ∈ S₂, (-1 : ℤ) := by
              simp only [Finset.sum_const, Nat.cast_mul]; ring
        _ ≤ ∑ i ∈ S₁, ∑ j ∈ S₂, g i j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hlo i j
    linarith
  · have hsum_hi : ∑ i ∈ S₁, ∑ j ∈ S₂, g i j ≤ ((S₁.card * S₂.card : Nat) : ℤ) := by
      calc ∑ i ∈ S₁, ∑ j ∈ S₂, g i j
          ≤ ∑ _i ∈ S₁, ∑ _j ∈ S₂, (1 : ℤ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hhi i j
        _ = ((S₁.card * S₂.card : Nat) : ℤ) := by
            simp only [Finset.sum_const, Nat.cast_mul]; ring
    linarith

private theorem sum2_sum1_comm {X Y ι : Type} [Fintype X] [Fintype Y]
    (S : Finset ι) (g : ι → X → Y → ℝ) :
    (∑ x : X, ∑ y : Y, ∑ i ∈ S, g i x y) = ∑ i ∈ S, ∑ x : X, ∑ y : Y, g i x y := by
  have h1 : ∀ x : X, (∑ y : Y, ∑ i ∈ S, g i x y) = ∑ i ∈ S, ∑ y : Y, g i x y :=
    fun _ => Finset.sum_comm
  simp_rw [h1]
  exact Finset.sum_comm

private theorem sum_coe_eq_sum_mem {α : Type} (S : Finset α) (h : α → ℝ) :
    (∑ i : S, h i.1) = ∑ i ∈ S, h i := by
  rw [← Finset.sum_attach S h]
  exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl

private theorem lem5_15_piece_variance_lb {X Y : Type} [Fintype X] [Fintype Y]
    {ΘX : X → ℝ} {ΘY : Y → ℝ} (hΘX : IsDist ΘX) (hΘY : IsDist ΘY)
    {tX tY : Nat} (htX : 10 ≤ tX) (htY : 10 ≤ tY) {k : ℝ} (hk : 0 ≤ k)
    (JX_bar : Finset (Fin tX)) (JY_bar : Finset (Fin tY))
    (hJX_bar_ge : (9 / 10 : ℝ) * (tX : ℝ) ≤ (JX_bar.card : ℝ))
    (hJY_bar_ge : (9 / 10 : ℝ) * (tY : ℝ) ≤ (JY_bar.card : ℝ))
    {PX : (Fin tX → X) → ℝ} {PY : (Fin tY → Y) → ℝ} (hcX : IsDist PX) (hcY : IsDist PY)
    {B6 : ℝ} (hB6_nn : 0 ≤ B6)
    (hrbX1 : ∀ i ∈ JX_bar, RatioBound (singleCoordMarginal PX i) ΘX ((2 : ℝ) ^ (k + B6)))
    (hrbY1 : ∀ j ∈ JY_bar, RatioBound (singleCoordMarginal PY j) ΘY ((2 : ℝ) ^ (k + B6)))
    (hrbX2 : ∀ i ∈ JX_bar, ∀ i' ∈ JX_bar.erase i,
      RatioBound (pairCoordMarginal PX i i') (pairDist ΘX ΘX) ((2 : ℝ) ^ (2 * k + B6)))
    (hrbY2 : ∀ j ∈ JY_bar, ∀ j' ∈ JY_bar.erase j,
      RatioBound (pairCoordMarginal PY j j') (pairDist ΘY ΘY) ((2 : ℝ) ^ (2 * k + B6)))
    (f : X → Y → ℝ) (hf : ∀ a b, f a b = 1 ∨ f a b = -1)
    {C_pair : ℝ} (h2B6 : (2 : ℝ) ^ (2 * B6) = ((tX : ℝ) * (tY : ℝ)) ^ (12 : ℝ))
    (h2B6_2C : (2 : ℝ) ^ (2 * B6 + 2 * C_pair) = ((tX : ℝ) * (tY : ℝ)) ^ (20 : ℝ))
    (hC_neg : (2 : ℝ) ^ (-C_pair) = ((tX : ℝ) * (tY : ℝ)) ^ (-4 : ℝ)) :
    (4 / 5 : ℝ) * ((tX : ℝ) * (tY : ℝ)) -
        (2 : ℝ) ^ (6 * k) * (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 * rectDisc ΘX ΘY f ≤
      prodVar PX PY (fun x y => ∑ i ∈ JX_bar, ∑ j ∈ JY_bar, f (x i) (y j)) := by
  have _ := hB6_nn
  let M_XY : ℝ := (tX : ℝ) * (tY : ℝ)
  have htX_r : (10 : ℝ) ≤ (tX : ℝ) := by exact_mod_cast htX
  have htY_r : (10 : ℝ) ≤ (tY : ℝ) := by exact_mod_cast htY
  have hM_ge100 : (100 : ℝ) ≤ M_XY := by dsimp only [M_XY]; nlinarith
  have hM_pos : 0 < M_XY := by linarith
  have hf_abs : ∀ a b, |f a b| ≤ 1 := fun a b => by rcases hf a b with h | h <;> rw [h] <;> norm_num
  have hdisc_nn : 0 ≤ rectDisc ΘX ΘY f := rectDisc_nonneg ΘX ΘY f
  have hdisc_le1 : rectDisc ΘX ΘY f ≤ 1 := rectDisc_le_one hΘX hΘY f hf_abs
  have hdiag_ge : (81 / 100 : ℝ) * M_XY ≤ (JX_bar.card : ℝ) * (JY_bar.card : ℝ) := by
    dsimp only [M_XY]; nlinarith
  let Fb : (Fin tX → X) → (Fin tY → Y) → ℝ :=
    fun x y => ∑ i ∈ JX_bar, ∑ j ∈ JY_bar, f (x i) (y j)
  rw [prodVar_eq_expect_sq_sub_sq_expect hcX hcY Fb]
  have hexp_sq : prodExpect PX PY (fun x y => Fb x y ^ 2) =
      ((JX_bar.card : ℝ) * (JY_bar.card : ℝ)) +
      (∑ i ∈ JX_bar, ∑ j ∈ JY_bar, ∑ j' ∈ JY_bar.erase j,
        ∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i) (y j'))) +
      (∑ j ∈ JY_bar, ∑ i ∈ JX_bar, ∑ i' ∈ JX_bar.erase i,
        ∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i') (y j))) +
      (∑ i ∈ JX_bar, ∑ i' ∈ JX_bar.erase i, ∑ j ∈ JY_bar, ∑ j' ∈ JY_bar.erase j,
        ∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i') (y j'))) := by
    unfold prodExpect
    have hdecomp_pt : ∀ (x : Fin tX → X) (y : Fin tY → Y),
        PX x * PY y * Fb x y ^ 2 =
          (∑ i ∈ JX_bar, ∑ j ∈ JY_bar, PX x * PY y * f (x i) (y j) ^ 2) +
          (∑ i ∈ JX_bar, ∑ j ∈ JY_bar, ∑ j' ∈ JY_bar.erase j,
            PX x * PY y * (f (x i) (y j) * f (x i) (y j'))) +
          (∑ j ∈ JY_bar, ∑ i ∈ JX_bar, ∑ i' ∈ JX_bar.erase i,
            PX x * PY y * (f (x i) (y j) * f (x i') (y j))) +
          (∑ i ∈ JX_bar, ∑ i' ∈ JX_bar.erase i, ∑ j ∈ JY_bar, ∑ j' ∈ JY_bar.erase j,
            PX x * PY y * (f (x i) (y j) * f (x i') (y j'))) := fun x y => by
      dsimp only [Fb]
      rw [sum_sum_sq_decomp JX_bar JY_bar (fun i j => f (x i) (y j))]
      simp_rw [mul_add, Finset.mul_sum]
    simp_rw [hdecomp_pt, Finset.sum_add_distrib]
    have hdiag_eq : (∑ x : Fin tX → X, ∑ y : Fin tY → Y,
        ∑ i ∈ JX_bar, ∑ j ∈ JY_bar, PX x * PY y * f (x i) (y j) ^ 2) =
        (JX_bar.card : ℝ) * (JY_bar.card : ℝ) := by
      have h1 : ∀ x y, (∑ i ∈ JX_bar, ∑ j ∈ JY_bar, PX x * PY y * f (x i) (y j) ^ 2) =
          ((JX_bar.card : ℝ) * (JY_bar.card : ℝ)) * (PX x * PY y) := fun x y => by
        have hsq1 : ∀ i j, f (x i) (y j) ^ 2 = 1 := fun i j => by
          rcases hf (x i) (y j) with h | h <;> rw [h] <;> norm_num
        simp_rw [hsq1, mul_one, Finset.sum_const, nsmul_eq_mul]
        ring
      simp_rw [h1, ← Finset.mul_sum, ← Finset.sum_mul, hcY.sum_eq_one, mul_one, hcX.sum_eq_one,
        mul_one]
    have hc2 : (∑ x : Fin tX → X, ∑ y : Fin tY → Y,
        ∑ i ∈ JX_bar, ∑ j ∈ JY_bar, ∑ j' ∈ JY_bar.erase j,
          PX x * PY y * (f (x i) (y j) * f (x i) (y j'))) =
        ∑ i ∈ JX_bar, ∑ j ∈ JY_bar, ∑ j' ∈ JY_bar.erase j,
          ∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i) (y j')) := by
      rw [sum2_sum1_comm JX_bar]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum2_sum1_comm JY_bar]
      refine Finset.sum_congr rfl fun j _ => sum2_sum1_comm (JY_bar.erase j) _
    have hc3 : (∑ x : Fin tX → X, ∑ y : Fin tY → Y,
        ∑ j ∈ JY_bar, ∑ i ∈ JX_bar, ∑ i' ∈ JX_bar.erase i,
          PX x * PY y * (f (x i) (y j) * f (x i') (y j))) =
        ∑ j ∈ JY_bar, ∑ i ∈ JX_bar, ∑ i' ∈ JX_bar.erase i,
          ∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i') (y j)) := by
      rw [sum2_sum1_comm JY_bar]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sum2_sum1_comm JX_bar]
      refine Finset.sum_congr rfl fun i _ => sum2_sum1_comm (JX_bar.erase i) _
    have hc4 : (∑ x : Fin tX → X, ∑ y : Fin tY → Y,
        ∑ i ∈ JX_bar, ∑ i' ∈ JX_bar.erase i, ∑ j ∈ JY_bar, ∑ j' ∈ JY_bar.erase j,
          PX x * PY y * (f (x i) (y j) * f (x i') (y j'))) =
        ∑ i ∈ JX_bar, ∑ i' ∈ JX_bar.erase i, ∑ j ∈ JY_bar, ∑ j' ∈ JY_bar.erase j,
          ∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i') (y j')) := by
      rw [sum2_sum1_comm JX_bar]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum2_sum1_comm (JX_bar.erase i)]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [sum2_sum1_comm JY_bar]
      refine Finset.sum_congr rfl fun j _ => sum2_sum1_comm (JY_bar.erase j) _
    rw [hdiag_eq, hc2, hc3, hc4]
  have hJX_le_tX : (JX_bar.card : ℝ) ≤ (tX : ℝ) := by
    exact_mod_cast (Finset.card_le_univ JX_bar |>.trans_eq (Finset.card_fin tX))
  have hJY_le_tY : (JY_bar.card : ℝ) ≤ (tY : ℝ) := by
    exact_mod_cast (Finset.card_le_univ JY_bar |>.trans_eq (Finset.card_fin tY))
  have hM2_eq : ((tX : ℝ) * (tY : ℝ)) * ((tX : ℝ) * (tY : ℝ)) = M_XY ^ (2 : ℝ) := by
    dsimp only [M_XY]; rw [Real.rpow_ofNat]; ring
  have hcard_row : (JX_bar.card : ℝ) * (JY_bar.card : ℝ) * (JY_bar.card : ℝ) ≤ M_XY ^ (2 : ℝ) := by
    rw [← hM2_eq]
    calc (JX_bar.card : ℝ) * (JY_bar.card : ℝ) * (JY_bar.card : ℝ)
        ≤ (tX : ℝ) * (tY : ℝ) * (tY : ℝ) := by
          refine mul_le_mul (mul_le_mul hJX_le_tX hJY_le_tY (by positivity) (by positivity))
            hJY_le_tY (by positivity) (by positivity)
      _ ≤ (tX : ℝ) * (tY : ℝ) * ((tX : ℝ) * (tY : ℝ)) := by
          rw [mul_assoc (tX : ℝ) (tY : ℝ) (tY : ℝ), mul_assoc (tX : ℝ) (tY : ℝ) _]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (Nat.cast_nonneg tY) (by linarith)) (Nat.cast_nonneg tY)
  have hcard_col : (JY_bar.card : ℝ) * (JX_bar.card : ℝ) * (JX_bar.card : ℝ) ≤ M_XY ^ (2 : ℝ) := by
    rw [← hM2_eq]
    calc (JY_bar.card : ℝ) * (JX_bar.card : ℝ) * (JX_bar.card : ℝ)
        ≤ (tY : ℝ) * (tX : ℝ) * (tX : ℝ) := by
          refine mul_le_mul (mul_le_mul hJY_le_tY hJX_le_tX (by positivity) (by positivity))
            hJX_le_tX (by positivity) (by positivity)
      _ = (tX : ℝ) * (tY : ℝ) * (tX : ℝ) := by ring
      _ ≤ (tX : ℝ) * (tY : ℝ) * ((tX : ℝ) * (tY : ℝ)) := by
          rw [mul_assoc (tX : ℝ) (tY : ℝ) (tX : ℝ), mul_assoc (tX : ℝ) (tY : ℝ) _]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_right (Nat.cast_nonneg tX) (by linarith)) (Nat.cast_nonneg tY)
  have hcard_diff : (JX_bar.card : ℝ) * (JX_bar.card : ℝ) *
      ((JY_bar.card : ℝ) * (JY_bar.card : ℝ)) ≤ M_XY ^ (2 : ℝ) := by
    rw [← hM2_eq]
    calc (JX_bar.card : ℝ) * (JX_bar.card : ℝ) * ((JY_bar.card : ℝ) * (JY_bar.card : ℝ))
        ≤ (tX : ℝ) * (tX : ℝ) * ((tY : ℝ) * (tY : ℝ)) := by
          refine mul_le_mul
            (mul_le_mul hJX_le_tX hJX_le_tX (by positivity) (by positivity))
            (mul_le_mul hJY_le_tY hJY_le_tY (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = ((tX : ℝ) * (tY : ℝ)) * ((tX : ℝ) * (tY : ℝ)) := by ring
  have h22 : M_XY ^ (2 : ℝ) * M_XY ^ (20 : ℝ) = M_XY ^ (22 : ℝ) := by
    rw [← Real.rpow_add hM_pos]; norm_num
  have hm2 : M_XY ^ (2 : ℝ) * M_XY ^ (-4 : ℝ) = M_XY ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hM_pos]; norm_num
  have hbd_row : |∑ i ∈ JX_bar, ∑ j ∈ JY_bar, ∑ j' ∈ JY_bar.erase j,
      ∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i) (y j'))| ≤
      (2 : ℝ) ^ (3 * k) * M_XY ^ (22 : ℝ) * rectDisc ΘX ΘY f + 3 * M_XY ^ (-2 : ℝ) := by
    set B_row := (2 : ℝ) ^ (3 * k) * M_XY ^ (20 : ℝ) * rectDisc ΘX ΘY f + 3 * M_XY ^ (-4 : ℝ)
    have hB_nn : 0 ≤ B_row := by positivity
    have hpt_row : ∀ i ∈ JX_bar, ∀ j ∈ JY_bar, ∀ j' ∈ JY_bar.erase j,
        |∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i) (y j'))| ≤
          B_row := fun i hi j hj j' hj' => by
      rw [prodExpect_eval_same_fst]
      have h18 := lem5_18_mixed_pair_product hΘX hΘY (isDist_singleCoordMarginal hcX i)
        (isDist_pairCoordMarginal hcY j j') (hrbX1 i hi) (hrbY2 j hj j' hj') f hf C_pair
      have hexp : (k + B6) + (2 * k + B6) + 2 * C_pair = 3 * k + (2 * B6 + 2 * C_pair) := by ring
      rw [hexp, Real.rpow_add (by norm_num), h2B6_2C, hC_neg] at h18
      exact h18
    calc |∑ i ∈ JX_bar, ∑ j ∈ JY_bar, ∑ j' ∈ JY_bar.erase j,
            ∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i) (y j'))|
        ≤ ∑ i ∈ JX_bar, ∑ j ∈ JY_bar, ∑ _j' ∈ JY_bar.erase j, B_row := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => ?_)
          exact le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun j' hj' => hpt_row i hi j hj j' hj')
      _ ≤ (JX_bar.card : ℝ) * (JY_bar.card : ℝ) * (JY_bar.card : ℝ) * B_row := by
          have hsum_j : ∑ j ∈ JY_bar, ∑ _j' ∈ JY_bar.erase j, B_row ≤
              (JY_bar.card : ℝ) * (JY_bar.card : ℝ) * B_row := by
            calc ∑ j ∈ JY_bar, ∑ _j' ∈ JY_bar.erase j, B_row
                = ∑ j ∈ JY_bar, ((JY_bar.erase j).card : ℝ) * B_row := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ _j ∈ JY_bar, (JY_bar.card : ℝ) * B_row :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
                    (by exact_mod_cast Finset.card_le_card (Finset.erase_subset j JY_bar)) hB_nn
              _ = (JY_bar.card : ℝ) * (JY_bar.card : ℝ) * B_row := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
          calc ∑ _i ∈ JX_bar, ∑ j ∈ JY_bar, ∑ _j' ∈ JY_bar.erase j, B_row
              ≤ ∑ _i ∈ JX_bar, (JY_bar.card : ℝ) * (JY_bar.card : ℝ) * B_row :=
                Finset.sum_le_sum fun _ _ => hsum_j
            _ = (JX_bar.card : ℝ) * (JY_bar.card : ℝ) * (JY_bar.card : ℝ) * B_row := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ M_XY ^ (2 : ℝ) * B_row := mul_le_mul_of_nonneg_right hcard_row hB_nn
      _ = (2 : ℝ) ^ (3 * k) * M_XY ^ (22 : ℝ) * rectDisc ΘX ΘY f + 3 * M_XY ^ (-2 : ℝ) := by
          dsimp only [B_row]
          calc M_XY ^ (2 : ℝ) *
                ((2 : ℝ) ^ (3 * k) * M_XY ^ (20 : ℝ) * rectDisc ΘX ΘY f + 3 * M_XY ^ (-4 : ℝ))
              = (2 : ℝ) ^ (3 * k) * (M_XY ^ (2 : ℝ) * M_XY ^ (20 : ℝ)) * rectDisc ΘX ΘY f +
                  3 * (M_XY ^ (2 : ℝ) * M_XY ^ (-4 : ℝ)) := by ring
            _ = _ := by rw [h22, hm2]
  have hbd_col : |∑ j ∈ JY_bar, ∑ i ∈ JX_bar, ∑ i' ∈ JX_bar.erase i,
      ∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i') (y j))| ≤
      (2 : ℝ) ^ (3 * k) * M_XY ^ (22 : ℝ) * rectDisc ΘX ΘY f + 3 * M_XY ^ (-2 : ℝ) := by
    set B_col := (2 : ℝ) ^ (3 * k) * M_XY ^ (20 : ℝ) * rectDisc ΘX ΘY f + 3 * M_XY ^ (-4 : ℝ)
    have hB_nn : 0 ≤ B_col := by positivity
    have hpt_col : ∀ j ∈ JY_bar, ∀ i ∈ JX_bar, ∀ i' ∈ JX_bar.erase i,
        |∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i') (y j))| ≤
          B_col := fun j hj i hi i' hi' => by
      have hswap : (∑ x : Fin tX → X, ∑ y : Fin tY → Y,
          PX x * PY y * (f (x i) (y j) * f (x i') (y j))) =
          ∑ y : Fin tY → Y, ∑ x : Fin tX → X,
            PY y * PX x * (f (x i) (y j) * f (x i') (y j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
      rw [hswap, prodExpect_eval_same_fst PY PX (fun b a => f a b) j i i']
      have h18 := lem5_18_mixed_pair_product hΘY hΘX (isDist_singleCoordMarginal hcY j)
        (isDist_pairCoordMarginal hcX i i') (hrbY1 j hj) (hrbX2 i hi i' hi')
        (fun b a => f a b) (fun b a => hf a b) C_pair
      have hexp : (k + B6) + (2 * k + B6) + 2 * C_pair = 3 * k + (2 * B6 + 2 * C_pair) := by ring
      rw [hexp, Real.rpow_add (by norm_num), h2B6_2C, hC_neg, rectDisc_swap] at h18
      exact h18
    calc |∑ j ∈ JY_bar, ∑ i ∈ JX_bar, ∑ i' ∈ JX_bar.erase i,
            ∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i') (y j))|
        ≤ ∑ j ∈ JY_bar, ∑ i ∈ JX_bar, ∑ _i' ∈ JX_bar.erase i, B_col := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
          exact le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun i' hi' => hpt_col j hj i hi i' hi')
      _ ≤ (JY_bar.card : ℝ) * (JX_bar.card : ℝ) * (JX_bar.card : ℝ) * B_col := by
          have hsum_i : ∑ i ∈ JX_bar, ∑ _i' ∈ JX_bar.erase i, B_col ≤
              (JX_bar.card : ℝ) * (JX_bar.card : ℝ) * B_col := by
            calc ∑ i ∈ JX_bar, ∑ _i' ∈ JX_bar.erase i, B_col
                = ∑ i ∈ JX_bar, ((JX_bar.erase i).card : ℝ) * B_col := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ _i ∈ JX_bar, (JX_bar.card : ℝ) * B_col :=
                  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
                    (by exact_mod_cast Finset.card_le_card (Finset.erase_subset i JX_bar)) hB_nn
              _ = (JX_bar.card : ℝ) * (JX_bar.card : ℝ) * B_col := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
          calc ∑ _j ∈ JY_bar, ∑ i ∈ JX_bar, ∑ _i' ∈ JX_bar.erase i, B_col
              ≤ ∑ _j ∈ JY_bar, (JX_bar.card : ℝ) * (JX_bar.card : ℝ) * B_col :=
                Finset.sum_le_sum fun _ _ => hsum_i
            _ = (JY_bar.card : ℝ) * (JX_bar.card : ℝ) * (JX_bar.card : ℝ) * B_col := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ M_XY ^ (2 : ℝ) * B_col := mul_le_mul_of_nonneg_right hcard_col hB_nn
      _ = (2 : ℝ) ^ (3 * k) * M_XY ^ (22 : ℝ) * rectDisc ΘX ΘY f + 3 * M_XY ^ (-2 : ℝ) := by
          dsimp only [B_col]
          calc M_XY ^ (2 : ℝ) *
                ((2 : ℝ) ^ (3 * k) * M_XY ^ (20 : ℝ) * rectDisc ΘX ΘY f + 3 * M_XY ^ (-4 : ℝ))
              = (2 : ℝ) ^ (3 * k) * (M_XY ^ (2 : ℝ) * M_XY ^ (20 : ℝ)) * rectDisc ΘX ΘY f +
                  3 * (M_XY ^ (2 : ℝ) * M_XY ^ (-4 : ℝ)) := by ring
            _ = _ := by rw [h22, hm2]
  have hbd_diff : |∑ i ∈ JX_bar, ∑ i' ∈ JX_bar.erase i, ∑ j ∈ JY_bar, ∑ j' ∈ JY_bar.erase j,
      ∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i') (y j'))| ≤
      (2 : ℝ) ^ (4 * k) * M_XY ^ (22 : ℝ) * rectDisc ΘX ΘY f + 2 * M_XY ^ (-2 : ℝ) := by
    set B_diff := (2 : ℝ) ^ (4 * k) * M_XY ^ (20 : ℝ) * rectDisc ΘX ΘY f + 2 * M_XY ^ (-4 : ℝ)
    have hB_nn : 0 ≤ B_diff := by positivity
    have hpt_diff : ∀ i ∈ JX_bar, ∀ i' ∈ JX_bar.erase i, ∀ j ∈ JY_bar, ∀ j' ∈ JY_bar.erase j,
        |∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i') (y j'))| ≤
          B_diff := fun i hi i' hi' j hj j' hj' => by
      rw [prodExpect_eval_diff]
      have h17 := lem5_17_decoupled_pairwise_product hΘX hΘY (isDist_pairCoordMarginal hcX i i')
        (isDist_pairCoordMarginal hcY j j') (hrbX2 i hi i' hi') (hrbY2 j hj j' hj')
        f hf_abs C_pair
      have hexp : (2 * k + B6) + (2 * k + B6) + 2 * C_pair =
          4 * k + (2 * B6 + 2 * C_pair) := by ring
      rw [hexp, Real.rpow_add (by norm_num), h2B6_2C, hC_neg] at h17
      exact h17
    calc |∑ i ∈ JX_bar, ∑ i' ∈ JX_bar.erase i, ∑ j ∈ JY_bar, ∑ j' ∈ JY_bar.erase j,
            ∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * (f (x i) (y j) * f (x i') (y j'))|
        ≤ ∑ i ∈ JX_bar, ∑ i' ∈ JX_bar.erase i, ∑ j ∈ JY_bar, ∑ _j' ∈ JY_bar.erase j, B_diff := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i' hi' => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => ?_)
          exact le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun j' hj' => hpt_diff i hi i' hi' j hj j' hj')
      _ ≤ (JX_bar.card : ℝ) * (JX_bar.card : ℝ) * ((JY_bar.card : ℝ) * (JY_bar.card : ℝ)) *
            B_diff := by
          have hJY2 : ∑ j ∈ JY_bar, ∑ _j' ∈ JY_bar.erase j, B_diff ≤
              (JY_bar.card : ℝ) * (JY_bar.card : ℝ) * B_diff := by
            calc ∑ j ∈ JY_bar, ∑ _j' ∈ JY_bar.erase j, B_diff
                = ∑ j ∈ JY_bar, ((JY_bar.erase j).card : ℝ) * B_diff := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ _j ∈ JY_bar, (JY_bar.card : ℝ) * B_diff :=
                  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
                    (by exact_mod_cast Finset.card_le_card (Finset.erase_subset j JY_bar)) hB_nn
              _ = (JY_bar.card : ℝ) * (JY_bar.card : ℝ) * B_diff := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
          have hJX_b : ∀ i ∈ JX_bar, ∑ _i' ∈ JX_bar.erase i, ∑ j ∈ JY_bar,
              ∑ _j' ∈ JY_bar.erase j, B_diff ≤
              (JX_bar.card : ℝ) * ((JY_bar.card : ℝ) * (JY_bar.card : ℝ) * B_diff) := fun i _ => by
            calc ∑ _i' ∈ JX_bar.erase i, ∑ j ∈ JY_bar, ∑ _j' ∈ JY_bar.erase j, B_diff
                ≤ ∑ _i' ∈ JX_bar.erase i, (JY_bar.card : ℝ) * (JY_bar.card : ℝ) * B_diff :=
                  Finset.sum_le_sum fun _ _ => hJY2
              _ = ((JX_bar.erase i).card : ℝ) * ((JY_bar.card : ℝ) * (JY_bar.card : ℝ) * B_diff) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (JX_bar.card : ℝ) * ((JY_bar.card : ℝ) * (JY_bar.card : ℝ) * B_diff) :=
                  mul_le_mul_of_nonneg_right
                    (by exact_mod_cast Finset.card_le_card (Finset.erase_subset i JX_bar))
                    (by positivity)
          calc ∑ i ∈ JX_bar, ∑ _i' ∈ JX_bar.erase i, ∑ j ∈ JY_bar, ∑ _j' ∈ JY_bar.erase j, B_diff
              ≤ ∑ _i ∈ JX_bar, (JX_bar.card : ℝ) * ((JY_bar.card : ℝ) * (JY_bar.card : ℝ) * B_diff) :=
                Finset.sum_le_sum hJX_b
            _ = (JX_bar.card : ℝ) * (JX_bar.card : ℝ) *
                  ((JY_bar.card : ℝ) * (JY_bar.card : ℝ)) * B_diff := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ M_XY ^ (2 : ℝ) * B_diff := mul_le_mul_of_nonneg_right hcard_diff hB_nn
      _ = (2 : ℝ) ^ (4 * k) * M_XY ^ (22 : ℝ) * rectDisc ΘX ΘY f + 2 * M_XY ^ (-2 : ℝ) := by
          dsimp only [B_diff]
          calc M_XY ^ (2 : ℝ) *
                ((2 : ℝ) ^ (4 * k) * M_XY ^ (20 : ℝ) * rectDisc ΘX ΘY f + 2 * M_XY ^ (-4 : ℝ))
              = (2 : ℝ) ^ (4 * k) * (M_XY ^ (2 : ℝ) * M_XY ^ (20 : ℝ)) * rectDisc ΘX ΘY f +
                  2 * (M_XY ^ (2 : ℝ) * M_XY ^ (-4 : ℝ)) := by ring
            _ = _ := by rw [h22, hm2]
  have hbd_mean : prodExpect PX PY Fb ^ 2 ≤
      (2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ) * rectDisc ΘX ΘY f := by
    have hcomm_mean : prodExpect PX PY Fb = ∑ i ∈ JX_bar, ∑ j ∈ JY_bar,
        ∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * f (x i) (y j) := by
      unfold prodExpect
      dsimp only [Fb]
      simp_rw [Finset.mul_sum]
      rw [sum2_sum1_comm JX_bar]
      exact Finset.sum_congr rfl fun i _ => sum2_sum1_comm JY_bar _
    have hpt_mean : ∀ i ∈ JX_bar, ∀ j ∈ JY_bar,
        |∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * f (x i) (y j)| ≤
          (2 : ℝ) ^ (2 * k) * M_XY ^ (12 : ℝ) * rectDisc ΘX ΘY f := fun i hi j hj => by
      rw [prodExpect_eval_single]
      have h11 := lem5_11_ratioBound_discrepancy (hrbX1 i hi) (hrbY1 j hj)
        (by positivity) (by positivity) f
      have hexp : (k + B6) + (k + B6) = 2 * k + 2 * B6 := by ring
      have hmul : (2 : ℝ) ^ (k + B6) * (2 : ℝ) ^ (k + B6) =
          (2 : ℝ) ^ (2 * k) * M_XY ^ (12 : ℝ) := by
        rw [← Real.rpow_add (by norm_num), hexp, Real.rpow_add (by norm_num), h2B6]
      rwa [hmul] at h11
    have hcard_prod : (JX_bar.card : ℝ) * (JY_bar.card : ℝ) ≤ M_XY := by
      dsimp only [M_XY]; exact mul_le_mul hJX_le_tX hJY_le_tY (by positivity) (by positivity)
    have habs_mean : |prodExpect PX PY Fb| ≤
        (2 : ℝ) ^ (2 * k) * M_XY ^ (13 : ℝ) * rectDisc ΘX ΘY f := by
      rw [hcomm_mean]
      calc |∑ i ∈ JX_bar, ∑ j ∈ JY_bar,
              ∑ x : Fin tX → X, ∑ y : Fin tY → Y, PX x * PY y * f (x i) (y j)|
          ≤ ∑ i ∈ JX_bar, ∑ j ∈ JY_bar,
              ((2 : ℝ) ^ (2 * k) * M_XY ^ (12 : ℝ) * rectDisc ΘX ΘY f) := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
            exact le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun j hj => hpt_mean i hi j hj)
        _ = ((JX_bar.card : ℝ) * (JY_bar.card : ℝ)) *
              ((2 : ℝ) ^ (2 * k) * M_XY ^ (12 : ℝ) * rectDisc ΘX ΘY f) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ M_XY * ((2 : ℝ) ^ (2 * k) * M_XY ^ (12 : ℝ) * rectDisc ΘX ΘY f) :=
            mul_le_mul_of_nonneg_right hcard_prod (by positivity)
        _ = (2 : ℝ) ^ (2 * k) * M_XY ^ (13 : ℝ) * rectDisc ΘX ΘY f := by
            have h13 : M_XY * M_XY ^ (12 : ℝ) = M_XY ^ (13 : ℝ) := by
              have h1 : M_XY ^ (1 : ℝ) * M_XY ^ (12 : ℝ) = M_XY ^ (13 : ℝ) := by
                rw [← Real.rpow_add hM_pos]; norm_num
              simpa using h1
            calc M_XY * ((2 : ℝ) ^ (2 * k) * M_XY ^ (12 : ℝ) * rectDisc ΘX ΘY f)
                = (2 : ℝ) ^ (2 * k) * (M_XY * M_XY ^ (12 : ℝ)) * rectDisc ΘX ΘY f := by ring
              _ = _ := by rw [h13]
    have hsq : prodExpect PX PY Fb ^ 2 ≤
        ((2 : ℝ) ^ (2 * k) * M_XY ^ (13 : ℝ) * rectDisc ΘX ΘY f) ^ 2 := by
      rw [← sq_abs (prodExpect PX PY Fb)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_mean 2
    have hdisc_sq : rectDisc ΘX ΘY f ^ 2 ≤ rectDisc ΘX ΘY f := by
      rw [sq]; exact mul_le_of_le_one_right hdisc_nn hdisc_le1
    have h2_sq : ((2 : ℝ) ^ (2 * k)) ^ 2 = (2 : ℝ) ^ (4 * k) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 * k)) 2, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    have hM_sq : (M_XY ^ (13 : ℝ)) ^ 2 = M_XY ^ (26 : ℝ) := by
      rw [← Real.rpow_natCast (M_XY ^ (13 : ℝ)) 2, ← Real.rpow_mul hM_pos.le]
      congr 1; norm_num
    calc prodExpect PX PY Fb ^ 2
        ≤ ((2 : ℝ) ^ (2 * k) * M_XY ^ (13 : ℝ) * rectDisc ΘX ΘY f) ^ 2 := hsq
      _ = (2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ) * rectDisc ΘX ΘY f ^ 2 := by
          rw [mul_pow, mul_pow, h2_sq, hM_sq]
      _ ≤ (2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ) * rectDisc ΘX ΘY f :=
          mul_le_mul_of_nonneg_left hdisc_sq (by positivity)
  have herr_sum :
      ((2 : ℝ) ^ (3 * k) * M_XY ^ (22 : ℝ) * rectDisc ΘX ΘY f +
       (2 : ℝ) ^ (3 * k) * M_XY ^ (22 : ℝ) * rectDisc ΘX ΘY f +
       (2 : ℝ) ^ (4 * k) * M_XY ^ (22 : ℝ) * rectDisc ΘX ΘY f +
       (2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ) * rectDisc ΘX ΘY f) ≤
        (2 : ℝ) ^ (6 * k) * (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 * rectDisc ΘX ΘY f := by
    have h2_3_4 : (2 : ℝ) ^ (3 * k) ≤ (2 : ℝ) ^ (4 * k) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2_4_6 : (2 : ℝ) ^ (4 * k) ≤ (2 : ℝ) ^ (6 * k) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hM_22_26 : M_XY ^ (22 : ℝ) ≤ M_XY ^ (26 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h4_M8 : (4 : ℝ) ≤ M_XY ^ (8 : ℝ) := by
      have : (4 : ℝ) ≤ (100 : ℝ) ^ (8 : ℝ) := by norm_num
      exact le_trans this (Real.rpow_le_rpow (by norm_num) hM_ge100 (by norm_num))
    have hM34 : M_XY ^ (8 : ℝ) * M_XY ^ (26 : ℝ) = (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 := by
      rw [← Real.rpow_add hM_pos]
      have : (8 : ℝ) + 26 = (34 : Nat) := by norm_num
      rw [this, Real.rpow_natCast]
      dsimp only [M_XY]; rw [mul_pow]
    have ht1 : (2 : ℝ) ^ (3 * k) * M_XY ^ (22 : ℝ) ≤ (2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ) :=
      mul_le_mul h2_3_4 hM_22_26 (by positivity) (by positivity)
    have ht3 : (2 : ℝ) ^ (4 * k) * M_XY ^ (22 : ℝ) ≤ (2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ) :=
      mul_le_mul_of_nonneg_left hM_22_26 (by positivity)
    calc _ = ((2 : ℝ) ^ (3 * k) * M_XY ^ (22 : ℝ) + (2 : ℝ) ^ (3 * k) * M_XY ^ (22 : ℝ) +
            (2 : ℝ) ^ (4 * k) * M_XY ^ (22 : ℝ) + (2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ)) *
            rectDisc ΘX ΘY f := by ring
      _ ≤ (4 * ((2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ))) * rectDisc ΘX ΘY f := by
          refine mul_le_mul_of_nonneg_right ?_ hdisc_nn
          calc (2 : ℝ) ^ (3 * k) * M_XY ^ (22 : ℝ) + (2 : ℝ) ^ (3 * k) * M_XY ^ (22 : ℝ) +
                (2 : ℝ) ^ (4 * k) * M_XY ^ (22 : ℝ) + (2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ)
              ≤ (2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ) + (2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ) +
                  (2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ) + (2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ) :=
                add_le_add (add_le_add (add_le_add ht1 ht1) ht3) (le_refl _)
            _ = 4 * ((2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ)) := by ring
      _ ≤ (M_XY ^ (8 : ℝ) * ((2 : ℝ) ^ (6 * k) * M_XY ^ (26 : ℝ))) * rectDisc ΘX ΘY f := by
          refine mul_le_mul_of_nonneg_right ?_ hdisc_nn
          calc 4 * ((2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ))
              ≤ M_XY ^ (8 : ℝ) * ((2 : ℝ) ^ (4 * k) * M_XY ^ (26 : ℝ)) :=
                mul_le_mul_of_nonneg_right h4_M8 (by positivity)
            _ ≤ M_XY ^ (8 : ℝ) * ((2 : ℝ) ^ (6 * k) * M_XY ^ (26 : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right h2_4_6 (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ (6 * k) * (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 * rectDisc ΘX ΘY f := by
          rw [show M_XY ^ (8 : ℝ) * ((2 : ℝ) ^ (6 * k) * M_XY ^ (26 : ℝ)) =
              (2 : ℝ) ^ (6 * k) * (M_XY ^ (8 : ℝ) * M_XY ^ (26 : ℝ)) by ring, hM34]
          ring
  have hconst_le : 8 * M_XY ^ (-2 : ℝ) ≤ (1 / 100 : ℝ) * M_XY := by
    have hm2 : M_XY ^ (-2 : ℝ) ≤ (100 : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hM_pos.le, Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow (by norm_num) hM_ge100 (by norm_num))
    calc 8 * M_XY ^ (-2 : ℝ) ≤ 8 * (100 : ℝ) ^ (-2 : ℝ) := by linarith
      _ ≤ (1 / 100 : ℝ) * 100 := by norm_num
      _ ≤ (1 / 100 : ℝ) * M_XY := by linarith
  have h2l := (abs_le.mp hbd_row).1
  have h3l := (abs_le.mp hbd_col).1
  have h4l := (abs_le.mp hbd_diff).1
  rw [hexp_sq]
  linarith

/-- **`Lemma 5.15` (`lem5_15_cbd_variance_lb`, `[GMRSW25-E4]`):**
For `10 ≤ t_X, 10 ≤ t_Y`, `k ≥ 0`, `k`-CBD distributions `D_A` on `Fin t_X → X` (`Θ_X`) and
`D_B` on `Fin t_Y → Y` (`Θ_Y`), and `f : X → Y → {-1, 1}`:
`(t_X * t_Y : ℝ) / 3 - 2^(6k) * t_X^34 * t_Y^34 * Disc_Θ(f) ≤ Var_{D_A × D_B}(F)`. -/
theorem lem5_15_cbd_variance_lb {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {ΘX : X → ℝ} {ΘY : Y → ℝ} (hΘX : IsDist ΘX) (hΘY : IsDist ΘY)
    {tX tY : Nat} (htX : 10 ≤ tX) (htY : 10 ≤ tY) {k : ℝ} (hk : 0 ≤ k)
    {DA : (Fin tX → X) → ℝ} {DB : (Fin tY → Y) → ℝ}
    (wA : CBDWitness ΘX k DA) (wB : CBDWitness ΘY k DB)
    (f : X → Y → ℝ) (hf : ∀ a b, f a b = 1 ∨ f a b = -1) :
    ((tX : ℝ) * (tY : ℝ)) / 3 -
        (2 : ℝ) ^ (6 * k) * (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 * rectDisc ΘX ΘY f ≤
      prodVar DA DB (fun x y => ∑ i : Fin tX, ∑ j : Fin tY, f (x i) (y j)) := by
  have hdisc_nn : 0 ≤ rectDisc ΘX ΘY f := rectDisc_nonneg ΘX ΘY f
  set M_XY : ℝ := (tX : ℝ) * (tY : ℝ)
  have htX_r : (10 : ℝ) ≤ (tX : ℝ) := by exact_mod_cast htX
  have htY_r : (10 : ℝ) ≤ (tY : ℝ) := by exact_mod_cast htY
  have hM_ge100 : (100 : ℝ) ≤ M_XY := by dsimp only [M_XY]; nlinarith
  have hM_pos : 0 < M_XY := by linarith
  set JX := wA.fixed
  set JY := wB.fixed
  set JX_bar : Finset (Fin tX) := Finset.univ \ JX
  set JY_bar : Finset (Fin tY) := Finset.univ \ JY
  have hJX_bar_ge : (9 / 10 : ℝ) * (tX : ℝ) ≤ (JX_bar.card : ℝ) := by
    have hcard_un : JX_bar.card + JX.card = tX := by
      have hdisj : Disjoint JX_bar JX := disjoint_sdiff_self_left
      have hun : JX_bar ∪ JX = Finset.univ :=
        Finset.sdiff_union_self_eq_union.trans (Finset.union_eq_left.mpr (Finset.subset_univ _))
      calc JX_bar.card + JX.card = (JX_bar ∪ JX).card := (Finset.card_union_of_disjoint hdisj).symm
        _ = (Finset.univ : Finset (Fin tX)).card := by rw [hun]
        _ = tX := Finset.card_fin tX
    have hJX_r : (JX.card : ℝ) ≤ (tX : ℝ) / 10 := by
      have h1 : JX.card * 10 ≤ tX := (Nat.le_div_iff_mul_le (by decide)).mp wA.fixed_card_le
      have h1r : (JX.card : ℝ) * 10 ≤ (tX : ℝ) := by exact_mod_cast h1
      linarith
    have hsum_r : (JX_bar.card : ℝ) + (JX.card : ℝ) = (tX : ℝ) := by exact_mod_cast hcard_un
    linarith
  have hJY_bar_ge : (9 / 10 : ℝ) * (tY : ℝ) ≤ (JY_bar.card : ℝ) := by
    have hcard_un : JY_bar.card + JY.card = tY := by
      have hdisj : Disjoint JY_bar JY := disjoint_sdiff_self_left
      have hun : JY_bar ∪ JY = Finset.univ :=
        Finset.sdiff_union_self_eq_union.trans (Finset.union_eq_left.mpr (Finset.subset_univ _))
      calc JY_bar.card + JY.card = (JY_bar ∪ JY).card := (Finset.card_union_of_disjoint hdisj).symm
        _ = (Finset.univ : Finset (Fin tY)).card := by rw [hun]
        _ = tY := Finset.card_fin tY
    have hJY_r : (JY.card : ℝ) ≤ (tY : ℝ) / 10 := by
      have h1 : JY.card * 10 ≤ tY := (Nat.le_div_iff_mul_le (by decide)).mp wB.fixed_card_le
      have h1r : (JY.card : ℝ) * 10 ≤ (tY : ℝ) := by exact_mod_cast h1
      linarith
    have hsum_r : (JY_bar.card : ℝ) + (JY.card : ℝ) = (tY : ℝ) := by exact_mod_cast hcard_un
    linarith
  let fInt : X → Y → ℤ := fun a b => if f a b = 1 then 1 else -1
  have hfInt_eq : ∀ a b, (fInt a b : ℝ) = f a b := fun a b => by
    rcases hf a b with h | h
    · simp [fInt, h]
    · simp [fInt, h]; norm_num
  have hfInt_pm : ∀ a b, fInt a b = 1 ∨ fInt a b = -1 := fun a b => by
    dsimp only [fInt]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  let TX : (Fin tX → X) → ℤ := fun x =>
    ∑ i ∈ JX_bar, ∑ j : JY, fInt (x i) (wB.val j)
  let TY : (Fin tY → Y) → ℤ := fun y =>
    ∑ i : JX, ∑ j ∈ JY_bar, fInt (wA.val i) (y j)
  let c0 : ℝ := ∑ i : JX, ∑ j : JY, f (wA.val i) (wB.val j)
  let F_sum : (Fin tX → X) → (Fin tY → Y) → ℝ :=
    fun x y => ∑ i : Fin tX, ∑ j : Fin tY, f (x i) (y j)
  let Fb : (Fin tX → X) → (Fin tY → Y) → ℝ :=
    fun x y => ∑ i ∈ JX_bar, ∑ j ∈ JY_bar, f (x i) (y j)
  let SZ : Finset ℤ := Finset.Icc (-((tX * tY : Nat) : ℤ)) ((tX * tY : Nat) : ℤ)
  have hSZ_card : SZ.card ≤ (tX * tY) ^ 2 := by
    have hcard : SZ.card = 2 * (tX * tY) + 1 := by
      dsimp only [SZ]
      rw [Int.card_Icc]
      have heq : ((tX * tY : Nat) : ℤ) + 1 - -((tX * tY : Nat) : ℤ) =
          ((2 * (tX * tY) + 1 : Nat) : ℤ) := by
        push_cast; ring
      rw [heq, Int.toNat_natCast]
    have h100 : 100 ≤ tX * tY := by nlinarith
    rw [hcard, sq]
    nlinarith
  have hTX_mem : ∀ x, TX x ∈ SZ := fun x =>
    sum_sum_fInt_mem_Icc (Finset.card_le_univ JX_bar |>.trans_eq (Finset.card_fin tX))
      (by rw [Finset.card_univ, Fintype.card_coe]; exact (Finset.card_le_univ JY).trans_eq (Finset.card_fin tY))
      (fun i (j : JY) => fInt (x i) (wB.val j)) (fun i j => hfInt_pm _ _)
  have hTY_mem : ∀ y, TY y ∈ SZ := fun y =>
    sum_sum_fInt_mem_Icc
      (by rw [Finset.card_univ, Fintype.card_coe]; exact (Finset.card_le_univ JX).trans_eq (Finset.card_fin tX))
      (Finset.card_le_univ JY_bar |>.trans_eq (Finset.card_fin tY))
      (fun (i : JX) j => fInt (wA.val i) (y j)) (fun i j => hfInt_pm _ _)
  let EX : ℤ → Finset (Fin tX → X) := fun zX => Finset.univ.filter fun x => TX x = zX
  let EY : ℤ → Finset (Fin tY → Y) := fun zY => Finset.univ.filter fun y => TY y = zY
  let thresh : ℝ := M_XY ^ (-6 : ℝ)
  have hthresh_pos : 0 < thresh := by positivity
  let goodZ_X : Finset ℤ := SZ.filter fun zX => thresh ≤ distMass DA (EX zX)
  let goodZ_Y : Finset ℤ := SZ.filter fun zY => thresh ≤ distMass DB (EY zY)
  have hsum_EX : ∑ zX ∈ SZ, distMass DA (EX zX) = 1 := by
    unfold distMass EX
    have hbi := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := SZ) (g := TX)
      (fun x _ => hTX_mem x) DA
    calc ∑ zX ∈ SZ, ∑ x ∈ Finset.univ.filter (fun x => TX x = zX), DA x
        = ∑ x : Fin tX → X, DA x := hbi
      _ = 1 := wA.dist.sum_eq_one
  have hsum_EY : ∑ zY ∈ SZ, distMass DB (EY zY) = 1 := by
    unfold distMass EY
    have hbi := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := SZ) (g := TY)
      (fun y _ => hTY_mem y) DB
    calc ∑ zY ∈ SZ, ∑ y ∈ Finset.univ.filter (fun y => TY y = zY), DB y
        = ∑ y : Fin tY → Y, DB y := hbi
      _ = 1 := wB.dist.sum_eq_one
  have hmass_goodX : (9999 / 10000 : ℝ) ≤ ∑ zX ∈ goodZ_X, distMass DA (EX zX) ∧
      ∑ zX ∈ goodZ_X, distMass DA (EX zX) ≤ 1 := by
    have hbad : ∑ zX ∈ SZ \ goodZ_X, distMass DA (EX zX) ≤ 1 / 10000 := by
      have hcard_sdiff : ((SZ \ goodZ_X).card : ℝ) ≤ (SZ.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : SZ \ goodZ_X ⊆ SZ)
      calc ∑ zX ∈ SZ \ goodZ_X, distMass DA (EX zX)
          ≤ ∑ _zX ∈ SZ \ goodZ_X, thresh := by
            refine Finset.sum_le_sum fun zX hz => ?_
            have hzSZ : zX ∈ SZ := (Finset.mem_sdiff.mp hz).1
            have hzNot : ¬(thresh ≤ distMass DA (EX zX)) :=
              fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hzSZ, h⟩)
            exact (lt_of_not_ge hzNot).le
        _ ≤ (SZ.card : ℝ) * thresh := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard_sdiff hthresh_pos.le
        _ ≤ M_XY ^ (2 : ℝ) * M_XY ^ (-6 : ℝ) := by
            have hSZr : (SZ.card : ℝ) ≤ M_XY ^ (2 : ℝ) := by
              have h1 : (SZ.card : ℝ) ≤ ((tX * tY : Nat) : ℝ) ^ 2 := by exact_mod_cast hSZ_card
              simpa [M_XY, Real.rpow_natCast] using h1
            exact mul_le_mul_of_nonneg_right hSZr hthresh_pos.le
        _ = M_XY ^ (-4 : ℝ) := by
            rw [← Real.rpow_add hM_pos]; norm_num
        _ ≤ (100 : ℝ) ^ (-4 : ℝ) := by
            rw [Real.rpow_neg hM_pos.le, Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (by positivity)
              (Real.rpow_le_rpow (by norm_num) hM_ge100 (by norm_num))
        _ ≤ 1 / 10000 := by norm_num
    have hsplit : (∑ zX ∈ goodZ_X, distMass DA (EX zX)) +
        (∑ zX ∈ SZ \ goodZ_X, distMass DA (EX zX)) = 1 := by
      have h := Finset.sum_sdiff (s₁ := goodZ_X) (s₂ := SZ) (f := fun zX => distMass DA (EX zX))
        (Finset.filter_subset _ _)
      rw [add_comm] at h
      exact h.trans hsum_EX
    have hbad_nn : 0 ≤ ∑ zX ∈ SZ \ goodZ_X, distMass DA (EX zX) :=
      Finset.sum_nonneg fun zX _ => Finset.sum_nonneg fun x _ => wA.dist.nonneg x
    exact ⟨by linarith, by linarith⟩
  have hmass_goodY : (9999 / 10000 : ℝ) ≤ ∑ zY ∈ goodZ_Y, distMass DB (EY zY) ∧
      ∑ zY ∈ goodZ_Y, distMass DB (EY zY) ≤ 1 := by
    have hbad : ∑ zY ∈ SZ \ goodZ_Y, distMass DB (EY zY) ≤ 1 / 10000 := by
      have hcard_sdiff : ((SZ \ goodZ_Y).card : ℝ) ≤ (SZ.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : SZ \ goodZ_Y ⊆ SZ)
      calc ∑ zY ∈ SZ \ goodZ_Y, distMass DB (EY zY)
          ≤ ∑ _zY ∈ SZ \ goodZ_Y, thresh := by
            refine Finset.sum_le_sum fun zY hz => ?_
            have hzSZ : zY ∈ SZ := (Finset.mem_sdiff.mp hz).1
            have hzNot : ¬(thresh ≤ distMass DB (EY zY)) :=
              fun h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨hzSZ, h⟩)
            exact (lt_of_not_ge hzNot).le
        _ ≤ (SZ.card : ℝ) * thresh := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard_sdiff hthresh_pos.le
        _ ≤ M_XY ^ (2 : ℝ) * M_XY ^ (-6 : ℝ) := by
            have hSZr : (SZ.card : ℝ) ≤ M_XY ^ (2 : ℝ) := by
              have h1 : (SZ.card : ℝ) ≤ ((tX * tY : Nat) : ℝ) ^ 2 := by exact_mod_cast hSZ_card
              simpa [M_XY, Real.rpow_natCast] using h1
            exact mul_le_mul_of_nonneg_right hSZr hthresh_pos.le
        _ = M_XY ^ (-4 : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
        _ ≤ (100 : ℝ) ^ (-4 : ℝ) := by
            rw [Real.rpow_neg hM_pos.le, Real.rpow_neg (by norm_num)]
            exact inv_anti₀ (by positivity)
              (Real.rpow_le_rpow (by norm_num) hM_ge100 (by norm_num))
        _ ≤ 1 / 10000 := by norm_num
    have hsplit : (∑ zY ∈ goodZ_Y, distMass DB (EY zY)) +
        (∑ zY ∈ SZ \ goodZ_Y, distMass DB (EY zY)) = 1 := by
      have h := Finset.sum_sdiff (s₁ := goodZ_Y) (s₂ := SZ) (f := fun zY => distMass DB (EY zY))
        (Finset.filter_subset _ _)
      rw [add_comm] at h
      exact h.trans hsum_EY
    have hbad_nn : 0 ≤ ∑ zY ∈ SZ \ goodZ_Y, distMass DB (EY zY) :=
      Finset.sum_nonneg fun zY _ => Finset.sum_nonneg fun y _ => wB.dist.nonneg y
    exact ⟨by linarith, by linarith⟩
  let B6 : ℝ := 6 * Real.logb 2 M_XY
  let C_pair : ℝ := 4 * Real.logb 2 M_XY
  have hB6_nn : 0 ≤ B6 := by
    have hlog_nn : 0 ≤ Real.logb 2 M_XY := Real.logb_nonneg (by norm_num) (by linarith)
    dsimp only [B6]; linarith
  have hlogM_eq : (2 : ℝ) ^ Real.logb 2 M_XY = M_XY :=
    Real.rpow_logb (by norm_num) (by norm_num) hM_pos
  have hB6_pow : (2 : ℝ) ^ B6 = M_XY ^ (6 : ℝ) := by
    dsimp only [B6]; rw [mul_comm, Real.rpow_mul (by norm_num), hlogM_eq]
  have h2B6_2C : (2 : ℝ) ^ (2 * B6 + 2 * C_pair) = M_XY ^ (20 : ℝ) := by
    rw [show 2 * B6 + 2 * C_pair = Real.logb 2 M_XY * 20 by dsimp only [B6, C_pair]; ring,
      Real.rpow_mul (by norm_num), hlogM_eq]
  have h2B6 : (2 : ℝ) ^ (2 * B6) = M_XY ^ (12 : ℝ) := by
    rw [show 2 * B6 = Real.logb 2 M_XY * 12 by dsimp only [B6]; ring,
      Real.rpow_mul (by norm_num), hlogM_eq]
  have hC_neg : (2 : ℝ) ^ (-C_pair) = M_XY ^ (-4 : ℝ) := by
    rw [show -C_pair = Real.logb 2 M_XY * (-4) by dsimp only [C_pair]; ring,
      Real.rpow_mul (by norm_num), hlogM_eq]
  have hpiece_var : ∀ zX ∈ goodZ_X, ∀ zY ∈ goodZ_Y,
      (4 / 5 : ℝ) * M_XY - (2 : ℝ) ^ (6 * k) * (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 * rectDisc ΘX ΘY f ≤
        prodVar (condDistOn DA (EX zX)) (condDistOn DB (EY zY)) F_sum := by
    intro zX hzX zY hzY
    have hmX_ge : thresh ≤ distMass DA (EX zX) := (Finset.mem_filter.mp hzX).2
    have hmY_ge : thresh ≤ distMass DB (EY zY) := (Finset.mem_filter.mp hzY).2
    have hmX_pos : 0 < distMass DA (EX zX) := lt_of_lt_of_le hthresh_pos hmX_ge
    have hmY_pos : 0 < distMass DB (EY zY) := lt_of_lt_of_le hthresh_pos hmY_ge
    let PX := condDistOn DA (EX zX)
    let PY := condDistOn DB (EY zY)
    have ⟨hcX, hrbX_D⟩ := condDistOn_isDist_and_ratioBound wA.dist hmX_pos
    have ⟨hcY, hrbY_D⟩ := condDistOn_isDist_and_ratioBound wB.dist hmY_pos
    have hvar_shift : prodVar PX PY F_sum = prodVar PX PY Fb := by
      refine prodVar_congr_add_const hcX hcY F_sum Fb (c0 + (zX : ℝ) + (zY : ℝ)) fun x y hx hy => ?_
      have hx_EX : x ∈ EX zX := by
        unfold PX condDistOn at hx
        split_ifs at hx with h
        · exact h.1
        · exact absurd hx (lt_irrefl 0)
      have hy_EY : y ∈ EY zY := by
        unfold PY condDistOn at hy
        split_ifs at hy with h
        · exact h.1
        · exact absurd hy (lt_irrefl 0)
      have hx_DA : 0 < DA x := by
        unfold PX condDistOn at hx
        split_ifs at hx with h
        · exact (div_pos_iff_of_pos_right hmX_pos).mp hx
        · exact absurd hx (lt_irrefl 0)
      have hy_DB : 0 < DB y := by
        unfold PY condDistOn at hy
        split_ifs at hy with h
        · exact (div_pos_iff_of_pos_right hmY_pos).mp hy
        · exact absurd hy (lt_irrefl 0)
      have hfx := wA.support_fixed x hx_DA
      have hfy := wB.support_fixed y hy_DB
      have hTX_eq : (zX : ℝ) = ∑ i ∈ JX_bar, ∑ j : JY, f (x i) (wB.val j) := by
        have ht := (Finset.mem_filter.mp hx_EX).2
        rw [← ht]
        dsimp only [TX]
        push_cast
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hfInt_eq _ _
      have hTY_eq : (zY : ℝ) = ∑ i : JX, ∑ j ∈ JY_bar, f (wA.val i) (y j) := by
        have ht := (Finset.mem_filter.mp hy_EY).2
        rw [← ht]
        dsimp only [TY]
        push_cast
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hfInt_eq _ _
      have hsplitX : ∀ g : Fin tX → ℝ,
          (∑ i : Fin tX, g i) = (∑ i ∈ JX, g i) + (∑ i ∈ JX_bar, g i) := fun g => by
        rw [← Finset.sum_sdiff (s₁ := JX) (s₂ := Finset.univ) (Finset.subset_univ JX), add_comm]
      have hsplitY : ∀ g : Fin tY → ℝ,
          (∑ j : Fin tY, g j) = (∑ j ∈ JY, g j) + (∑ j ∈ JY_bar, g j) := fun g => by
        rw [← Finset.sum_sdiff (s₁ := JY) (s₂ := Finset.univ) (Finset.subset_univ JY), add_comm]
      have h11 : (∑ i ∈ JX, ∑ j ∈ JY, f (x i) (y j)) = c0 := by
        dsimp only [c0]
        rw [← sum_coe_eq_sum_mem JX fun i => ∑ j ∈ JY, f (x i) (y j)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sum_coe_eq_sum_mem JY fun j => f (x i.1) (y j)]
        refine Finset.sum_congr rfl fun j _ => by rw [hfx i, hfy j]
      have h12 : (∑ i ∈ JX, ∑ j ∈ JY_bar, f (x i) (y j)) = (zY : ℝ) := by
        rw [hTY_eq, ← sum_coe_eq_sum_mem JX fun i => ∑ j ∈ JY_bar, f (x i) (y j)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hfx i]
      have h21 : (∑ i ∈ JX_bar, ∑ j ∈ JY, f (x i) (y j)) = (zX : ℝ) := by
        rw [hTX_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sum_coe_eq_sum_mem JY fun j => f (x i) (y j)]
        refine Finset.sum_congr rfl fun j _ => by rw [hfy j]
      dsimp only [F_sum, Fb]
      rw [hsplitX]
      simp_rw [hsplitY]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h11, h12, h21]
      ring
    have hinvX_le : 1 / distMass DA (EX zX) ≤ (2 : ℝ) ^ B6 := by
      have hinv : 1 / thresh = (2 : ℝ) ^ B6 := by
        dsimp only [thresh]; rw [hB6_pow, Real.rpow_neg hM_pos.le, one_div, inv_inv]
      rw [← hinv]
      exact one_div_le_one_div_of_le hthresh_pos hmX_ge
    have hinvY_le : 1 / distMass DB (EY zY) ≤ (2 : ℝ) ^ B6 := by
      have hinv : 1 / thresh = (2 : ℝ) ^ B6 := by
        dsimp only [thresh]; rw [hB6_pow, Real.rpow_neg hM_pos.le, one_div, inv_inv]
      rw [← hinv]
      exact one_div_le_one_div_of_le hthresh_pos hmY_ge
    have hrbX_all : ∀ S : Finset (Fin tX), Disjoint S JX →
        RatioBound (coordMarginal PX S) (prodSubDist ΘX S) ((2 : ℝ) ^ (k * (S.card : ℝ) + B6)) :=
      fun S hdisj => by
        have h1 := (ratioBound_coordMarginal_of_ratioBound hrbX_D S).mono hinvX_le
        have h2 := h1.trans (wA.dense S hdisj) (by positivity)
        have hpow : (2 : ℝ) ^ B6 * (2 : ℝ) ^ (k * (S.card : ℝ)) =
            (2 : ℝ) ^ (k * (S.card : ℝ) + B6) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        rwa [hpow] at h2
    have hrbY_all : ∀ S : Finset (Fin tY), Disjoint S JY →
        RatioBound (coordMarginal PY S) (prodSubDist ΘY S) ((2 : ℝ) ^ (k * (S.card : ℝ) + B6)) :=
      fun S hdisj => by
        have h1 := (ratioBound_coordMarginal_of_ratioBound hrbY_D S).mono hinvY_le
        have h2 := h1.trans (wB.dense S hdisj) (by positivity)
        have hpow : (2 : ℝ) ^ B6 * (2 : ℝ) ^ (k * (S.card : ℝ)) =
            (2 : ℝ) ^ (k * (S.card : ℝ) + B6) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        rwa [hpow] at h2
    have hrbX1 : ∀ i ∈ JX_bar, RatioBound (singleCoordMarginal PX i) ΘX ((2 : ℝ) ^ (k + B6)) :=
      fun i hi => ratioBound_singleCoordMarginal i (by
        simpa using hrbX_all {i} (Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp hi).2))
    have hrbY1 : ∀ j ∈ JY_bar, RatioBound (singleCoordMarginal PY j) ΘY ((2 : ℝ) ^ (k + B6)) :=
      fun j hj => ratioBound_singleCoordMarginal j (by
        simpa using hrbY_all {j} (Finset.disjoint_singleton_left.mpr (Finset.mem_sdiff.mp hj).2))
    have hrbX2 : ∀ i ∈ JX_bar, ∀ i' ∈ JX_bar.erase i,
        RatioBound (pairCoordMarginal PX i i') (pairDist ΘX ΘX) ((2 : ℝ) ^ (2 * k + B6)) :=
      fun i hi i' hi' => by
        have hne : i ≠ i' := (Finset.mem_erase.mp hi').1.symm
        have hdisj : Disjoint ({i, i'} : Finset (Fin tX)) JX := by
          rw [Finset.disjoint_left]
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact (Finset.mem_sdiff.mp hi).2
          · rw [Finset.mem_singleton.mp hu']
            exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hi')).2
        have hcard : ({i, i'} : Finset (Fin tX)).card = 2 := Finset.card_pair hne
        have hr := hrbX_all {i, i'} hdisj
        rw [hcard, Nat.cast_ofNat, mul_comm k 2] at hr
        exact ratioBound_pairCoordMarginal hne hr
    have hrbY2 : ∀ j ∈ JY_bar, ∀ j' ∈ JY_bar.erase j,
        RatioBound (pairCoordMarginal PY j j') (pairDist ΘY ΘY) ((2 : ℝ) ^ (2 * k + B6)) :=
      fun j hj j' hj' => by
        have hne : j ≠ j' := (Finset.mem_erase.mp hj').1.symm
        have hdisj : Disjoint ({j, j'} : Finset (Fin tY)) JY := by
          rw [Finset.disjoint_left]
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact (Finset.mem_sdiff.mp hj).2
          · rw [Finset.mem_singleton.mp hu']
            exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hj')).2
        have hcard : ({j, j'} : Finset (Fin tY)).card = 2 := Finset.card_pair hne
        have hr := hrbY_all {j, j'} hdisj
        rw [hcard, Nat.cast_ofNat, mul_comm k 2] at hr
        exact ratioBound_pairCoordMarginal hne hr
    rw [hvar_shift]
    exact lem5_15_piece_variance_lb hΘX hΘY htX htY hk JX_bar JY_bar hJX_bar_ge hJY_bar_ge
      hcX hcY hB6_nn hrbX1 hrbY1 hrbX2 hrbY2 f hf h2B6 h2B6_2C hC_neg
  let goodA := goodZ_X.toList.map EX
  let goodB := goodZ_Y.toList.map EY
  have hinjX : Set.InjOn EX goodZ_X := by
    intro z1 hz1 z2 hz2 heq
    have hm1 : 0 < distMass DA (EX z1) := lt_of_lt_of_le hthresh_pos (Finset.mem_filter.mp hz1).2
    have hne : (EX z1).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hm1
      simp [distMass] at hm1
    obtain ⟨x, hx⟩ := hne
    have hx1 := (Finset.mem_filter.mp hx).2
    have hx2 := (Finset.mem_filter.mp (heq ▸ hx)).2
    exact hx1.symm.trans hx2
  have hinjY : Set.InjOn EY goodZ_Y := by
    intro z1 hz1 z2 hz2 heq
    have hm1 : 0 < distMass DB (EY z1) := lt_of_lt_of_le hthresh_pos (Finset.mem_filter.mp hz1).2
    have hne : (EY z1).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hm1
      simp [distMass] at hm1
    obtain ⟨y, hy⟩ := hne
    have hy1 := (Finset.mem_filter.mp hy).2
    have hy2 := (Finset.mem_filter.mp (heq ▸ hy)).2
    exact hy1.symm.trans hy2
  have hpairA : goodA.Pairwise Disjoint := by
    refine List.pairwise_map.mpr ?_
    exact (goodZ_X.nodup_toList).imp_of_mem fun {z1 z2} _ _ hne =>
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have hpairB : goodB.Pairwise Disjoint := by
    refine List.pairwise_map.mpr ?_
    exact (goodZ_Y.nodup_toList).imp_of_mem fun {z1 z2} _ _ hne =>
      Finset.disjoint_left.mpr fun y hy1 hy2 =>
        hne ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
  have hmassA : ∀ S ∈ goodA, 0 < distMass DA S := by
    intro S hS
    rcases List.mem_map.mp hS with ⟨zX, hzX, rfl⟩
    exact lt_of_lt_of_le hthresh_pos (Finset.mem_filter.mp (Finset.mem_toList.mp hzX)).2
  have hmassB : ∀ T ∈ goodB, 0 < distMass DB T := by
    intro T hT
    rcases List.mem_map.mp hT with ⟨zY, hzY, rfl⟩
    exact lt_of_lt_of_le hthresh_pos (Finset.mem_filter.mp (Finset.mem_toList.mp hzY)).2
  have hpart :
      ∑ S ∈ goodA.toFinset, ∑ T ∈ goodB.toFinset,
        distMass DA S * distMass DB T * prodVar (condDistOn DA S) (condDistOn DB T) F_sum ≤
      prodVar DA DB F_sum := by
    convert prodVar_partition_ge wA.dist wB.dist goodA hpairA hmassA goodB hpairB hmassB F_sum
  have htoA : goodA.toFinset = goodZ_X.image EX := by
    ext S
    simp [goodA, List.mem_toFinset, Finset.mem_image, Finset.mem_toList]
  have htoB : goodB.toFinset = goodZ_Y.image EY := by
    ext T
    simp [goodB, List.mem_toFinset, Finset.mem_image, Finset.mem_toList]
  set R : ℝ := (2 : ℝ) ^ (6 * k) * (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 * rectDisc ΘX ΘY f
  have hR_nn : 0 ≤ R := by positivity
  set mA : ℝ := ∑ zX ∈ goodZ_X, distMass DA (EX zX)
  set mB : ℝ := ∑ zY ∈ goodZ_Y, distMass DB (EY zY)
  have hsum_lower : (mA * mB) * ((4 / 5 : ℝ) * M_XY - R) ≤
      ∑ S ∈ goodA.toFinset, ∑ T ∈ goodB.toFinset,
        distMass DA S * distMass DB T * prodVar (condDistOn DA S) (condDistOn DB T) F_sum := by
    rw [htoA, htoB, Finset.sum_image (fun z1 hz1 z2 hz2 => hinjX hz1 hz2)]
    simp_rw [Finset.sum_image (fun z1 hz1 z2 hz2 => hinjY hz1 hz2)]
    have hlb_pt : ∀ zX ∈ goodZ_X, ∀ zY ∈ goodZ_Y,
        distMass DA (EX zX) * distMass DB (EY zY) * ((4 / 5 : ℝ) * M_XY - R) ≤
          distMass DA (EX zX) * distMass DB (EY zY) *
            prodVar (condDistOn DA (EX zX)) (condDistOn DB (EY zY)) F_sum :=
      fun zX hzX zY hzY =>
        mul_le_mul_of_nonneg_left (hpiece_var zX hzX zY hzY)
          (mul_nonneg (Finset.sum_nonneg fun x _ => wA.dist.nonneg x)
            (Finset.sum_nonneg fun y _ => wB.dist.nonneg y))
    calc (mA * mB) * ((4 / 5 : ℝ) * M_XY - R)
        = ∑ zX ∈ goodZ_X, ∑ zY ∈ goodZ_Y,
            distMass DA (EX zX) * distMass DB (EY zY) * ((4 / 5 : ℝ) * M_XY - R) := by
          dsimp only [mA, mB]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun zX _ => ?_
          rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ zX ∈ goodZ_X, ∑ zY ∈ goodZ_Y,
            distMass DA (EX zX) * distMass DB (EY zY) *
              prodVar (condDistOn DA (EX zX)) (condDistOn DB (EY zY)) F_sum :=
          Finset.sum_le_sum fun zX hzX => Finset.sum_le_sum fun zY hzY => hlb_pt zX hzX zY hzY
  have hmA0 : 0 ≤ mA := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun x _ => wA.dist.nonneg x
  have hmB0 : 0 ≤ mB := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun y _ => wB.dist.nonneg y
  have hmAB_lo : (9999 / 10000 : ℝ) ^ 2 ≤ mA * mB := by
    calc (9999 / 10000 : ℝ) ^ 2 = (9999 / 10000 : ℝ) * (9999 / 10000 : ℝ) := by ring
      _ ≤ mA * mB := mul_le_mul hmass_goodX.1 hmass_goodY.1 (by norm_num) hmA0
  have hmAB_hi : mA * mB ≤ 1 := by
    calc mA * mB ≤ 1 * 1 := mul_le_mul hmass_goodX.2 hmass_goodY.2 hmB0 (by norm_num)
      _ = 1 := mul_one 1
  have hterm1 : M_XY / 3 ≤ (mA * mB) * ((4 / 5 : ℝ) * M_XY) := by
    calc M_XY / 3 = (1 / 3 : ℝ) * M_XY := by ring
      _ ≤ ((9999 / 10000 : ℝ) ^ 2 * (4 / 5 : ℝ)) * M_XY :=
          mul_le_mul_of_nonneg_right (by norm_num) hM_pos.le
      _ ≤ ((mA * mB) * (4 / 5 : ℝ)) * M_XY :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmAB_lo (by norm_num)) hM_pos.le
      _ = (mA * mB) * ((4 / 5 : ℝ) * M_XY) := by ring
  have hterm2 : (mA * mB) * R ≤ R := mul_le_of_le_one_left hR_nn hmAB_hi
  have hfin : M_XY / 3 - R ≤ (mA * mB) * ((4 / 5 : ℝ) * M_XY - R) := by
    calc M_XY / 3 - R ≤ (mA * mB) * ((4 / 5 : ℝ) * M_XY) - (mA * mB) * R :=
          sub_le_sub hterm1 hterm2
      _ = (mA * mB) * ((4 / 5 : ℝ) * M_XY - R) := by ring
  exact le_trans hfin (le_trans hsum_lower hpart)

/-- **`Lemma 5.14 / 5.16` (`lem5_14_general_div_variance_lb`, `[GMRSW25-E3,E4]`):**
For `10 ≤ t_X, 10 ≤ t_Y`, `k ≥ 0` with `7 ≤ k * t_X` and `7 ≤ k * t_Y`, distributions
`P_A` on `Fin t_X → X` (`Θ_X^⊗t_X` with `RatioBound ≤ 2^(k * t_X)`) and
`P_B` on `Fin t_Y → Y` (`Θ_Y^⊗t_Y` with `RatioBound ≤ 2^(k * t_Y)`), and `f : X → Y → {-1, 1}`:
`(t_X * t_Y : ℝ) / 4 - 2^(120k) * t_X^34 * t_Y^34 * Disc_Θ(f) ≤ Var_{P_A × P_B}(F)`. -/
theorem lem5_14_general_div_variance_lb {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {ΘX : X → ℝ} {ΘY : Y → ℝ} (hΘX : IsDist ΘX) (hΘY : IsDist ΘY)
    {tX tY : Nat} (htX : 10 ≤ tX) (htY : 10 ≤ tY) {k : ℝ} (hk : 0 ≤ k)
    (hktX : 7 ≤ k * (tX : ℝ)) (hktY : 7 ≤ k * (tY : ℝ))
    {PA : (Fin tX → X) → ℝ} {PB : (Fin tY → Y) → ℝ}
    (hPA : IsDist PA) (hPB : IsDist PB)
    (hRB_A : RatioBound PA (prodDist ΘX tX) ((2 : ℝ) ^ (k * (tX : ℝ))))
    (hRB_B : RatioBound PB (prodDist ΘY tY) ((2 : ℝ) ^ (k * (tY : ℝ))))
    (f : X → Y → ℝ) (hf : ∀ a b, f a b = 1 ∨ f a b = -1) :
    ((tX : ℝ) * (tY : ℝ)) / 4 -
        (2 : ℝ) ^ (120 * k) * (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 * rectDisc ΘX ΘY f ≤
      prodVar PA PB (fun x y => ∑ i : Fin tX, ∑ j : Fin tY, f (x i) (y j)) := by
  have htX_pos : 0 < tX := lt_of_lt_of_le (by decide) htX
  have htY_pos : 0 < tY := lt_of_lt_of_le (by decide) htY
  obtain ⟨goodA, errA, hgA, hpairA, herr_disjA, herr_massA, hcovA⟩ :=
    lem5_13_cbd_decomposition_of_ratioBound hΘX hPA hk htX_pos hktX hRB_A
  obtain ⟨goodB, errB, hgB, hpairB, herr_disjB, herr_massB, hcovB⟩ :=
    lem5_13_cbd_decomposition_of_ratioBound hΘY hPB hk htY_pos hktY hRB_B
  let F_sum : (Fin tX → X) → (Fin tY → Y) → ℝ :=
    fun x y => ∑ i : Fin tX, ∑ j : Fin tY, f (x i) (y j)
  set R : ℝ := (2 : ℝ) ^ (120 * k) * (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 * rectDisc ΘX ΘY f
  have hdisc_nn : 0 ≤ rectDisc ΘX ΘY f := rectDisc_nonneg ΘX ΘY f
  have hR_nn : 0 ≤ R := by positivity
  have hk20 : 0 ≤ 20 * k := by linarith
  have hpiece : ∀ S ∈ goodA.toFinset, ∀ T ∈ goodB.toFinset,
      ((tX : ℝ) * (tY : ℝ)) / 3 - R ≤ prodVar (condDistOn PA S) (condDistOn PB T) F_sum := by
    intro S hS T hT
    obtain ⟨_, hmSA, ⟨wA⟩⟩ := hgA S (List.mem_toFinset.mp hS)
    obtain ⟨_, hmTB, ⟨wB⟩⟩ := hgB T (List.mem_toFinset.mp hT)
    have h15 := lem5_15_cbd_variance_lb hΘX hΘY htX htY hk20 wA wB f hf
    have heq : (2 : ℝ) ^ (6 * (20 * k)) = (2 : ℝ) ^ (120 * k) := by
      congr 1; ring
    simpa only [heq] using h15
  have hmassA : ∀ S ∈ goodA, 0 < distMass PA S := fun S hS => (hgA S hS).2.1
  have hmassB : ∀ T ∈ goodB, 0 < distMass PB T := fun T hT => (hgB T hT).2.1
  have hpart :
      ∑ S ∈ goodA.toFinset, ∑ T ∈ goodB.toFinset,
        distMass PA S * distMass PB T * prodVar (condDistOn PA S) (condDistOn PB T) F_sum ≤
      prodVar PA PB F_sum := by
    convert prodVar_partition_ge hPA hPB goodA hpairA hmassA goodB hpairB hmassB F_sum
  have hmA_eq : (∑ S ∈ goodA.toFinset, distMass PA S) = 1 - distMass PA errA := by
    convert sum_distMass_good_eq hPA goodA errA (fun S hS => (hgA S hS).1) hpairA herr_disjA hcovA
  have hmB_eq : (∑ T ∈ goodB.toFinset, distMass PB T) = 1 - distMass PB errB := by
    convert sum_distMass_good_eq hPB goodB errB (fun T hT => (hgB T hT).1) hpairB herr_disjB hcovB
  have herrA_nn : 0 ≤ distMass PA errA := Finset.sum_nonneg fun x _ => hPA.nonneg x
  have herrB_nn : 0 ≤ distMass PB errB := Finset.sum_nonneg fun y _ => hPB.nonneg y
  let mA : ℝ := ∑ S ∈ goodA.toFinset, distMass PA S
  let mB : ℝ := ∑ T ∈ goodB.toFinset, distMass PB T
  have hmA_lo : (99 / 100 : ℝ) ≤ mA := by
    dsimp only [mA]; rw [hmA_eq]; linarith
  have hmA_hi : mA ≤ 1 := by
    dsimp only [mA]; rw [hmA_eq]; linarith
  have hmB_lo : (99 / 100 : ℝ) ≤ mB := by
    dsimp only [mB]; rw [hmB_eq]; linarith
  have hmB_hi : mB ≤ 1 := by
    dsimp only [mB]; rw [hmB_eq]; linarith
  have hmA0 : 0 ≤ mA := le_trans (by norm_num) hmA_lo
  have hmB0 : 0 ≤ mB := le_trans (by norm_num) hmB_lo
  have hmAB_lo : (9801 / 10000 : ℝ) ≤ mA * mB := by
    calc (9801 / 10000 : ℝ) = (99 / 100 : ℝ) * (99 / 100 : ℝ) := by norm_num
      _ ≤ mA * mB := mul_le_mul hmA_lo hmB_lo (by norm_num) hmA0
  have hmAB_hi : mA * mB ≤ 1 := by
    calc mA * mB ≤ 1 * 1 := mul_le_mul hmA_hi hmB_hi hmB0 (by norm_num)
      _ = 1 := mul_one 1
  have hsum_lower : (mA * mB) * (((tX : ℝ) * (tY : ℝ)) / 3 - R) ≤
      ∑ S ∈ goodA.toFinset, ∑ T ∈ goodB.toFinset,
        distMass PA S * distMass PB T * prodVar (condDistOn PA S) (condDistOn PB T) F_sum := by
    calc (mA * mB) * (((tX : ℝ) * (tY : ℝ)) / 3 - R)
        = ∑ S ∈ goodA.toFinset, ∑ T ∈ goodB.toFinset,
            distMass PA S * distMass PB T * (((tX : ℝ) * (tY : ℝ)) / 3 - R) := by
          dsimp only [mA, mB]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ S ∈ goodA.toFinset, ∑ T ∈ goodB.toFinset,
            distMass PA S * distMass PB T * prodVar (condDistOn PA S) (condDistOn PB T) F_sum :=
          Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun T hT =>
            mul_le_mul_of_nonneg_left (hpiece S hS T hT)
              (mul_nonneg (hmassA S (List.mem_toFinset.mp hS)).le
                (hmassB T (List.mem_toFinset.mp hT)).le)
  have hM_nn : (0 : ℝ) ≤ (tX : ℝ) * (tY : ℝ) := by positivity
  have hterm1 : ((tX : ℝ) * (tY : ℝ)) / 4 ≤ (mA * mB) * (((tX : ℝ) * (tY : ℝ)) / 3) := by
    calc ((tX : ℝ) * (tY : ℝ)) / 4 = (1 / 4 : ℝ) * ((tX : ℝ) * (tY : ℝ)) := by ring
      _ ≤ ((9801 / 10000 : ℝ) * (1 / 3 : ℝ)) * ((tX : ℝ) * (tY : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hM_nn
      _ ≤ ((mA * mB) * (1 / 3 : ℝ)) * ((tX : ℝ) * (tY : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hmAB_lo (by norm_num)) hM_nn
      _ = (mA * mB) * (((tX : ℝ) * (tY : ℝ)) / 3) := by ring
  have hterm2 : (mA * mB) * R ≤ R := mul_le_of_le_one_left hR_nn hmAB_hi
  have hfin : ((tX : ℝ) * (tY : ℝ)) / 4 - R ≤
      (mA * mB) * (((tX : ℝ) * (tY : ℝ)) / 3 - R) := by
    calc ((tX : ℝ) * (tY : ℝ)) / 4 - R
        ≤ (mA * mB) * (((tX : ℝ) * (tY : ℝ)) / 3) - (mA * mB) * R := sub_le_sub hterm1 hterm2
      _ = (mA * mB) * (((tX : ℝ) * (tY : ℝ)) / 3 - R) := by ring
  exact le_trans hfin (le_trans hsum_lower hpart)

end VarianceLowerBounds

/-! ## Section 2: Discrepancy Lower Bounds (`Thm 5.2`, `Cor 5.3`, `Cor 5.4`) -/

section DiscrepancyLowerBounds

open Classical

/-- Empirical uniform `FinDist Q` induced by a `t`-tuple `v : Fin t → Q` (`0 < t`). -/
noncomputable def empDist {Q : Type} (t : Nat) (ht : 0 < t) (v : Fin t → Q) : FinDist Q :=
  (unifFinDist t ht).map v

/-- Evaluating `distEstTarget f` on empirical distributions `(xs, ys)` equals the normalized
`t_X × t_Y` matrix average `(1 / (t_X · t_Y)) ∑_{i, j} f (xs i) (ys j)`. -/
theorem distEstTarget_empDist {X Y : Type} {tX tY : Nat} (htX : 0 < tX) (htY : 0 < tY)
    (f : X → Y → ℝ) (xs : Fin tX → X) (ys : Fin tY → Y) :
    distEstTarget f (empDist tX htX xs) (empDist tY htY ys) =
      (∑ i : Fin tX, ∑ j : Fin tY, f (xs i) (ys j)) / ((tX : ℝ) * (tY : ℝ)) := by
  rw [distEstTarget_eq_iter]
  simp only [empDist, FinDist.expect_map, unifFinDist_expect htX, unifFinDist_expect htY,
    ← Finset.sum_div, div_div, mul_comm (tY : ℝ) (tX : ℝ)]

-- Alice-bit count is invariant under `detPrecomp`.
private theorem detAliceBits_precomp {X' Y' X Y α : Type} (ϕA : X' → X) (ϕB : Y' → Y)
    (π : DetCommProtocol X Y α) :
    detAliceBits (detPrecomp ϕA ϕB π) = detAliceBits π := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihl ihr => simp [detPrecomp, detAliceBits, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [detPrecomp, detAliceBits, ihl, ihr]

-- Bob-bit count is invariant under `detPrecomp`.
private theorem detBobBits_precomp {X' Y' X Y α : Type} (ϕA : X' → X) (ϕB : Y' → Y)
    (π : DetCommProtocol X Y α) :
    detBobBits (detPrecomp ϕA ϕB π) = detBobBits π := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihl ihr => simp [detPrecomp, detBobBits, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [detPrecomp, detBobBits, ihl, ihr]

-- Alice-bit count is invariant under `detMapOut`.
private theorem detAliceBits_mapOut {X Y α β : Type} (h : α → β) (π : DetCommProtocol X Y α) :
    detAliceBits (detMapOut h π) = detAliceBits π := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihl ihr => simp [detMapOut, detAliceBits, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [detMapOut, detAliceBits, ihl, ihr]

-- Bob-bit count is invariant under `detMapOut`.
private theorem detBobBits_mapOut {X Y α β : Type} (h : α → β) (π : DetCommProtocol X Y α) :
    detBobBits (detMapOut h π) = detBobBits π := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihl ihr => simp [detMapOut, detBobBits, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [detMapOut, detBobBits, ihl, ihr]

-- `detAliceBits` equals `aliceCost` from `GMRSWDivergenceAndCBDDecomp`.
private theorem detAliceBits_eq_aliceCost {X Y α : Type} (π : DetCommProtocol X Y α) :
    detAliceBits π = aliceCost π := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihl ihr => simp [detAliceBits, aliceCost, ihl, ihr]; omega
  | bob _ _ _ ihl ihr => simp [detAliceBits, aliceCost, ihl, ihr]

-- `detBobBits` equals `bobCost` from `GMRSWDivergenceAndCBDDecomp`.
private theorem detBobBits_eq_bobCost {X Y α : Type} (π : DetCommProtocol X Y α) :
    detBobBits π = bobCost π := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihl ihr => simp [detBobBits, bobCost, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [detBobBits, bobCost, ihl, ihr]; omega

-- Swapping Alice and Bob swaps `detAliceBits` and `detBobBits`.
private theorem detAliceBits_detSwap {X Y α : Type} (π : DetCommProtocol X Y α) :
    detAliceBits (detSwap π) = detBobBits π := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihl ihr => simp [detSwap, detAliceBits, detBobBits, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [detSwap, detAliceBits, detBobBits, ihl, ihr]

-- Swapping Alice and Bob swaps `detBobBits` and `detAliceBits`.
private theorem detBobBits_detSwap {X Y α : Type} (π : DetCommProtocol X Y α) :
    detBobBits (detSwap π) = detAliceBits π := by
  induction π with
  | leaf _ => rfl
  | alice _ _ _ ihl ihr => simp [detSwap, detAliceBits, detBobBits, ihl, ihr]
  | bob _ _ _ ihl ihr => simp [detSwap, detAliceBits, detBobBits, ihl, ihr]

-- Helper for `list_weighted_sum_lt_of_all_gt`: nonnegatively weighted sum respects pointwise `≤`.
private theorem list_weighted_sum_le_of_all_ge {α : Type} :
    ∀ (L : List (ℝ × α)) (g : α → ℝ) (B : ℝ),
      (∀ e ∈ L, 0 ≤ e.1) → (∀ e ∈ L, B ≤ g e.2) →
      (L.map fun e => e.1 * B).sum ≤ (L.map fun e => e.1 * g e.2).sum
  | [], _, _, _, _ => by simp
  | e :: rest, g, B, hnn, hge => by
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hge e List.mem_cons_self) (hnn e List.mem_cons_self))
        (list_weighted_sum_le_of_all_ge rest g B
          (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
          (fun x hx => hge x (List.mem_cons_of_mem _ hx)))

-- Helper for `exists_entry_le_expect`: if all weights are `≥ 0`, at least one is `> 0`, and all
-- values exceed `B`, then the weighted sum strictly exceeds `(L.map (fun e => e.1 * B)).sum`.
private theorem list_weighted_sum_lt_of_all_gt {α : Type} :
    ∀ (L : List (ℝ × α)) (g : α → ℝ) (B : ℝ),
      (∀ e ∈ L, 0 ≤ e.1) → (∃ e₀ ∈ L, 0 < e₀.1) → (∀ e ∈ L, B < g e.2) →
      (L.map fun e => e.1 * B).sum < (L.map fun e => e.1 * g e.2).sum
  | [], _, _, _, ⟨_, he, _⟩, _ => False.elim (List.not_mem_nil he)
  | e :: rest, g, B, hnn, hex, hgt => by
      have he_nn : 0 ≤ e.1 := hnn e List.mem_cons_self
      have he_gt : B < g e.2 := hgt e List.mem_cons_self
      have hrest_le : (rest.map fun e' => e'.1 * B).sum ≤ (rest.map fun e' => e'.1 * g e'.2).sum :=
        list_weighted_sum_le_of_all_ge rest g B
          (fun x hx => hnn x (List.mem_cons_of_mem _ hx))
          (fun x hx => (hgt x (List.mem_cons_of_mem _ hx)).le)
      simp only [List.map_cons, List.sum_cons]
      rcases hex with ⟨e₀, he₀, he₀_pos⟩
      rcases List.mem_cons.mp he₀ with rfl | he₀_rest
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left he_gt he₀_pos) hrest_le
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left he_gt.le he_nn)
          (list_weighted_sum_lt_of_all_gt rest g B
            (fun x hx => hnn x (List.mem_cons_of_mem _ hx)) ⟨e₀, he₀_rest, he₀_pos⟩
            (fun x hx => hgt x (List.mem_cons_of_mem _ hx)))

-- Averaging / Markov-type witness: every `FinDist α` with `D.expect g ≤ B` contains an entry `e`
-- with `g e.2 ≤ B`.
private theorem exists_entry_le_expect {α : Type} (D : FinDist α) (g : α → ℝ) {B : ℝ}
    (hB : D.expect g ≤ B) : ∃ e ∈ D.entries, g e.2 ≤ B := by
  by_contra hnot
  push Not at hnot
  have hex_pos : ∃ e₀ ∈ D.entries, 0 < e₀.1 := by
    by_contra hn0
    push Not at hn0
    have hsum0 : (D.entries.map Prod.fst).sum ≤ 0 := by
      have haux : ∀ L : List (ℝ × α), (∀ e ∈ L, e.1 ≤ 0) → (L.map Prod.fst).sum ≤ 0 := by
        intro L hL
        induction L with
        | nil => simp
        | cons a rest ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_nonpos (hL a List.mem_cons_self) (ih fun x hx => hL x (List.mem_cons_of_mem _ hx))
      exact haux D.entries hn0
    linarith [D.sum_one]
  have hlt := list_weighted_sum_lt_of_all_gt D.entries g B D.nonneg hex_pos hnot
  have hB_eq : (D.entries.map fun e => e.1 * B).sum = B := by
    simpa [FinDist.expect] using D.expect_const B
  have hg_eq : (D.entries.map fun e => e.1 * g e.2).sum = D.expect g := rfl
  linarith

-- Pointwise clamped squared-error bound relative to a `[-1, 1]`-bounded target `μ`.
private theorem clamped_sq_err_le {μ z ε : ℝ} (hμ : |μ| ≤ 1) (_hε : 0 ≤ ε) :
    (clampUnit z - μ) ^ 2 ≤ ε ^ 2 + if ε < |z - μ| then (4 : ℝ) else 0 := by
  have hclamp : |clampUnit z - μ| ≤ 2 := by
    have h1 := abs_clampUnit_le_one z
    rcases abs_le.mp h1 with ⟨_, _⟩
    rcases abs_le.mp hμ with ⟨_, _⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsub := abs_clampUnit_sub_le hμ z
  by_cases hgt : ε < |z - μ|
  · simp only [hgt, ↓reduceIte]
    have hsq : (clampUnit z - μ) ^ 2 ≤ 4 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg (clampUnit z - μ)) hclamp 2
      rw [sq_abs] at h2
      linarith
    linarith [sq_nonneg ε]
  · simp only [hgt, ↓reduceIte, add_zero]
    have hle : |clampUnit z - μ| ≤ ε := le_trans hsub (not_lt.mp hgt)
    have := pow_le_pow_left₀ (abs_nonneg (clampUnit z - μ)) hle 2
    simpa [sq_abs] using this

-- Quantitative exponent bound linking `(2 : ℝ)^(120 * k) * (tX : ℝ)^34 * (tY : ℝ)^34 * D ≤ (1/40)^34`.
private theorem thm5_2_disc_err_le {D ε : ℝ} {tX tY : Nat} (hD_pos : 0 < D) (hD_le1 : D ≤ 1)
    (hε_pos : 0 < ε) (hD_eps : D ^ (1 / 200 : ℝ) ≤ ε) (htX : 1 ≤ tX) (htY : 1 ≤ tY)
    (ht_lt : (tX : ℝ) * (tY : ℝ) < 1 / (40 * ε ^ 2)) :
    (2 : ℝ) ^ (120 * (Real.logb 2 (1 / D) / 240)) * (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 * D ≤
      (1 / 40 : ℝ) ^ 34 := by
  have hk_pow : (2 : ℝ) ^ (120 * (Real.logb 2 (1 / D) / 240)) = D ^ (-(1 / 2 : ℝ)) := by
    have h1 : 120 * (Real.logb 2 (1 / D) / 240) = Real.logb 2 (1 / D) * (1 / 2 : ℝ) := by ring
    rw [h1, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hD_pos)]
    rw [one_div, Real.inv_rpow hD_pos.le, Real.rpow_neg hD_pos.le]
  have hε_sq_inv : 1 / ε ^ 2 ≤ D ^ (-(1 / 100 : ℝ)) := by
    have hsq : D ^ (1 / 100 : ℝ) ≤ ε ^ 2 := by
      calc D ^ (1 / 100 : ℝ) = D ^ ((1 / 200 : ℝ) * (2 : ℝ)) := by norm_num
        _ = (D ^ (1 / 200 : ℝ)) ^ (2 : ℝ) := Real.rpow_mul hD_pos.le _ _
        _ = (D ^ (1 / 200 : ℝ)) ^ (2 : Nat) := Real.rpow_two _
        _ ≤ ε ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hD_pos.le _) hD_eps 2
    rw [one_div_le (sq_pos_of_pos hε_pos) (Real.rpow_pos_of_pos hD_pos _),
      one_div, Real.rpow_neg hD_pos.le, inv_inv]
    exact hsq
  have ht_rpow : (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 ≤ (1 / 40 : ℝ) ^ 34 * D ^ (-(34 / 100 : ℝ)) := by
    have ht_le : (tX : ℝ) * (tY : ℝ) ≤ (1 / 40 : ℝ) * D ^ (-(1 / 100 : ℝ)) := by
      calc (tX : ℝ) * (tY : ℝ) ≤ 1 / (40 * ε ^ 2) := ht_lt.le
        _ = (1 / 40 : ℝ) * (1 / ε ^ 2) := by ring
        _ ≤ (1 / 40 : ℝ) * D ^ (-(1 / 100 : ℝ)) := mul_le_mul_of_nonneg_left hε_sq_inv (by norm_num)
    have hnn : 0 ≤ (tX : ℝ) * (tY : ℝ) := by positivity
    calc (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 = ((tX : ℝ) * (tY : ℝ)) ^ 34 := by rw [mul_pow]
      _ ≤ ((1 / 40 : ℝ) * D ^ (-(1 / 100 : ℝ))) ^ 34 := pow_le_pow_left₀ hnn ht_le 34
      _ = (1 / 40 : ℝ) ^ 34 * (D ^ (-(1 / 100 : ℝ))) ^ (34 : Nat) := mul_pow _ _ _
      _ = (1 / 40 : ℝ) ^ 34 * D ^ (-(34 / 100 : ℝ)) := by
          rw [← Real.rpow_natCast (D ^ (-(1 / 100 : ℝ))) 34, ← Real.rpow_mul hD_pos.le,
            show -(1 / 100 : ℝ) * ((34 : Nat) : ℝ) = -(34 / 100 : ℝ) by norm_num]
  have h16 : D ^ (16 / 100 : ℝ) ≤ 1 :=
    Real.rpow_le_one hD_pos.le hD_le1 (by norm_num)
  have hpow_comb : D ^ (-(1 / 2 : ℝ)) * D ^ (-(34 / 100 : ℝ)) * D = D ^ (16 / 100 : ℝ) := by
    have hD1 : D = D ^ (1 : ℝ) := (Real.rpow_one D).symm
    conv_lhs => rhs; rw [hD1]
    rw [mul_assoc, ← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]
    congr 1; norm_num
  have hle_mul : (2 : ℝ) ^ (120 * (Real.logb 2 (1 / D) / 240)) * (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 * D ≤
      (1 / 40 : ℝ) ^ 34 * D ^ (16 / 100 : ℝ) := by
    rw [hk_pow]
    calc D ^ (-(1 / 2 : ℝ)) * (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 * D
        = D ^ (-(1 / 2 : ℝ)) * ((tX : ℝ) ^ 34 * (tY : ℝ) ^ 34) * D := by ring
      _ ≤ D ^ (-(1 / 2 : ℝ)) * ((1 / 40 : ℝ) ^ 34 * D ^ (-(34 / 100 : ℝ))) * D :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht_rpow (Real.rpow_nonneg hD_pos.le _)) hD_pos.le
      _ = (1 / 40 : ℝ) ^ 34 * (D ^ (-(1 / 2 : ℝ)) * D ^ (-(34 / 100 : ℝ)) * D) := by ring
      _ = (1 / 40 : ℝ) ^ 34 * D ^ (16 / 100 : ℝ) := by rw [hpow_comb]
  exact le_trans hle_mul (mul_le_of_le_one_right (by positivity) h16)

/-- **`Theorem 5.2` (`thm5_2_est_lower_bound`, `GMRSW25` §5, `[GMRSW25-E1..E4]`):**
Let `f : X → Y → {-1, 1}`, let `Θ_X × Θ_Y` be any product distribution with positive discrepancy
`0 < Disc_Θ(f) ≤ 2^(-240)`, set `k = (1 / 240) log₂(1 / Disc_Θ(f))` (`≥ 1`), and fix any
`ε ≥ Disc_Θ(f)^(1 / 200)` (`0 < ε`). If a public-coin protocol `P` over `FinDist X × FinDist Y`
estimates `distEstTarget f p q` within `ε` with failure probability `≤ ε^2` using at most `m_A · k`
Alice bits and `m_B · k` Bob bits, then:
`1 / (4000 * ε^2) ≤ (⌈m_A⌉ + 1) * (⌈m_B⌉ + 1)`. -/
theorem thm5_2_est_lower_bound {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {ΘX : X → ℝ} {ΘY : Y → ℝ} (hΘX : IsDist ΘX) (hΘY : IsDist ΘY)
    (f : X → Y → ℝ) (hf : ∀ a b, f a b = 1 ∨ f a b = -1)
    (hdisc_pos : 0 < rectDisc ΘX ΘY f)
    (hdisc_le : rectDisc ΘX ΘY f ≤ (2 : ℝ) ^ (-(240 : ℝ)))
    {ε mA mB : ℝ} (hε : 0 < ε) (_hmA : 0 ≤ mA) (_hmB : 0 ≤ mB)
    (hdisc_eps : (rectDisc ΘX ΘY f) ^ (1 / 200 : ℝ) ≤ ε)
    (P : RandCommProtocol (FinDist X) (FinDist Y) ℝ)
    (hbits : ∀ e ∈ P.entries,
      (detAliceBits e.2 : ℝ) ≤ mA * (Real.logb 2 (1 / rectDisc ΘX ΘY f) / 240) ∧
      (detBobBits e.2 : ℝ) ≤ mB * (Real.logb 2 (1 / rectDisc ΘX ΘY f) / 240))
    (herr : ∀ (p : FinDist X) (q : FinDist Y),
      P.prob (fun π => decide (ε < |π.eval p q - distEstTarget f p q|)) ≤ ε ^ 2) :
    1 / (4000 * ε ^ 2) ≤ ((Nat.ceil mA : ℝ) + 1) * ((Nat.ceil mB : ℝ) + 1) := by
  by_cases hε_big : 1 ≤ 4000 * ε ^ 2
  · have hle1 : 1 / (4000 * ε ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr hε_big
    have hge1 : (1 : ℝ) ≤ ((Nat.ceil mA : ℝ) + 1) * ((Nat.ceil mB : ℝ) + 1) := by
      have ha : (1 : ℝ) ≤ (Nat.ceil mA : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil mA)]
      have hb : (1 : ℝ) ≤ (Nat.ceil mB : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil mB)]
      nlinarith
    exact le_trans hle1 hge1
  · by_contra hlt
    push Not at hlt
    set D := rectDisc ΘX ΘY f
    set k : ℝ := Real.logb 2 (1 / D) / 240
    have hD_le1 : D ≤ 1 := le_trans hdisc_le (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
    have hk_ge1 : 1 ≤ k := by
      have hinv : (2 : ℝ) ^ (240 : ℝ) ≤ 1 / D := by
        rw [le_div_iff₀ hdisc_pos]
        calc (2 : ℝ) ^ (240 : ℝ) * D ≤ (2 : ℝ) ^ (240 : ℝ) * (2 : ℝ) ^ (-(240 : ℝ)) :=
              mul_le_mul_of_nonneg_left hdisc_le (by positivity)
          _ = (2 : ℝ) ^ ((240 : ℝ) + -(240 : ℝ)) :=
              (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
          _ = 1 := by norm_num
      have hlog : (240 : ℝ) ≤ Real.logb 2 (1 / D) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (one_div_pos.mpr hdisc_pos)]
        exact hinv
      dsimp only [k]; linarith
    let tX : Nat := 10 * (Nat.ceil mA + 1)
    let tY : Nat := 10 * (Nat.ceil mB + 1)
    have htX10 : 10 ≤ tX := Nat.le_mul_of_pos_right 10 (Nat.succ_pos _)
    have htY10 : 10 ≤ tY := Nat.le_mul_of_pos_right 10 (Nat.succ_pos _)
    have htX_pos : 0 < tX := lt_of_lt_of_le (by decide) htX10
    have htY_pos : 0 < tY := lt_of_lt_of_le (by decide) htY10
    have hktX : 7 ≤ k * (tX : ℝ) := by
      have h1 : (10 : ℝ) ≤ (tX : ℝ) := by exact_mod_cast htX10
      nlinarith
    have hktY : 7 ≤ k * (tY : ℝ) := by
      have h1 : (10 : ℝ) ≤ (tY : ℝ) := by exact_mod_cast htY10
      nlinarith
    have ht_lt : (tX : ℝ) * (tY : ℝ) < 1 / (40 * ε ^ 2) := by
      have hprod : (tX : ℝ) * (tY : ℝ) = 100 * (((Nat.ceil mA : ℝ) + 1) * ((Nat.ceil mB : ℝ) + 1)) := by
        simp only [tX, tY]; push_cast; ring
      rw [hprod]
      calc 100 * (((Nat.ceil mA : ℝ) + 1) * ((Nat.ceil mB : ℝ) + 1))
          < 100 * (1 / (4000 * ε ^ 2)) := mul_lt_mul_of_pos_left hlt (by norm_num)
        _ = 1 / (40 * ε ^ 2) := by ring
    let PA := prodDist ΘX tX
    let PB := prodDist ΘY tY
    have hPA : IsDist PA := isDist_prodDist hΘX tX
    have hPB : IsDist PB := isDist_prodDist hΘY tY
    have hf_abs : ∀ a b, |f a b| ≤ 1 := fun a b => by rcases hf a b with h | h <;> simp [h]
    have hpair_exp : ∀ xs : Fin tX → X, ∀ ys : Fin tY → Y,
        P.expect (fun π => (clampUnit (π.eval (empDist tX htX_pos xs) (empDist tY htY_pos ys)) -
          distEstTarget f (empDist tX htX_pos xs) (empDist tY htY_pos ys)) ^ 2) ≤ 5 * ε ^ 2 := by
      intro xs ys
      set μ := distEstTarget f (empDist tX htX_pos xs) (empDist tY htY_pos ys)
      have hμ : |μ| ≤ 1 := abs_distEstTarget_le_one f hf_abs _ _
      have hpt : P.expect (fun π => (clampUnit (π.eval (empDist tX htX_pos xs)
            (empDist tY htY_pos ys)) - μ) ^ 2) ≤
          P.expect (fun π => ε ^ 2 +
            (if decide (ε < |π.eval (empDist tX htX_pos xs) (empDist tY htY_pos ys) - μ|) = true
              then (4 : ℝ) else 0)) := by
        refine P.expect_le_expect fun e _ => ?_
        simpa [decide_eq_true_eq] using clamped_sq_err_le (z := e.2.eval _ _) hμ hε.le
      rw [finDist_expect_add, P.expect_const] at hpt
      have hbd := herr (empDist tX htX_pos xs) (empDist tY htY_pos ys)
      have h4 : P.expect (fun π => if decide (ε < |π.eval (empDist tX htX_pos xs)
          (empDist tY htY_pos ys) - μ|) = true then (4 : ℝ) else 0) =
          4 * P.prob (fun π => decide (ε < |π.eval (empDist tX htX_pos xs)
            (empDist tY htY_pos ys) - μ|)) := by
        have heq : (fun π : DetCommProtocol (FinDist X) (FinDist Y) ℝ =>
            if decide (ε < |π.eval (empDist tX htX_pos xs) (empDist tY htY_pos ys) - μ|) = true
              then (4 : ℝ) else 0) =
            fun π => 4 * if decide (ε < |π.eval (empDist tX htX_pos xs)
              (empDist tY htY_pos ys) - μ|) = true then (1 : ℝ) else 0 := by
          funext π; split_ifs <;> ring
        rw [heq, P.expect_const_mul]; rfl
      rw [h4] at hpt
      nlinarith
    have htotal : P.expect (fun π => ∑ xs : Fin tX → X, ∑ ys : Fin tY → Y, PA xs * PB ys *
        (clampUnit (π.eval (empDist tX htX_pos xs) (empDist tY htY_pos ys)) -
          distEstTarget f (empDist tX htX_pos xs) (empDist tY htY_pos ys)) ^ 2) ≤ 5 * ε ^ 2 := by
      rw [P.expect_finset_sum]
      simp_rw [P.expect_finset_sum, P.expect_const_mul]
      calc ∑ xs : Fin tX → X, ∑ ys : Fin tY → Y, PA xs * PB ys *
            P.expect (fun π => (clampUnit (π.eval (empDist tX htX_pos xs)
              (empDist tY htY_pos ys)) -
              distEstTarget f (empDist tX htX_pos xs) (empDist tY htY_pos ys)) ^ 2)
          ≤ ∑ xs : Fin tX → X, ∑ ys : Fin tY → Y, PA xs * PB ys * (5 * ε ^ 2) := by
            refine Finset.sum_le_sum fun xs _ => Finset.sum_le_sum fun ys _ =>
              mul_le_mul_of_nonneg_left (hpair_exp xs ys) (mul_nonneg (hPA.nonneg xs) (hPB.nonneg ys))
        _ = ∑ xs : Fin tX → X, PA xs * ((∑ ys : Fin tY → Y, PB ys) * (5 * ε ^ 2)) := by
            refine Finset.sum_congr rfl fun xs _ => ?_
            calc ∑ ys : Fin tY → Y, PA xs * PB ys * (5 * ε ^ 2)
                = ∑ ys : Fin tY → Y, PA xs * (PB ys * (5 * ε ^ 2)) := by
                  refine Finset.sum_congr rfl fun ys _ => mul_assoc _ _ _
              _ = PA xs * ∑ ys : Fin tY → Y, PB ys * (5 * ε ^ 2) := (Finset.mul_sum _ _ _).symm
              _ = PA xs * ((∑ ys : Fin tY → Y, PB ys) * (5 * ε ^ 2)) := by rw [← Finset.sum_mul]
        _ = 5 * ε ^ 2 := by
            have h1 : (∑ xs : Fin tX → X, PA xs * ((∑ ys : Fin tY → Y, PB ys) * (5 * ε ^ 2))) =
                ∑ xs : Fin tX → X, PA xs * (5 * ε ^ 2) := by
              refine Finset.sum_congr rfl fun xs _ => ?_
              rw [hPB.sum_eq_one, one_mul]
            rw [h1, ← Finset.sum_mul, hPA.sum_eq_one, one_mul]
    obtain ⟨e, he_mem, he_err⟩ := exists_entry_le_expect P _ htotal
    let F_sum : (Fin tX → X) → (Fin tY → Y) → ℝ :=
      fun xs ys => ∑ i : Fin tX, ∑ j : Fin tY, f (xs i) (ys j)
    let M_XY : ℝ := (tX : ℝ) * (tY : ℝ)
    let π_det : DetCommProtocol (Fin tX → X) (Fin tY → Y) ℝ :=
      detMapOut (fun z => M_XY * clampUnit z)
        (detPrecomp (empDist tX htX_pos) (empDist tY htY_pos) e.2)
    have herr_sum : ∑ xs : Fin tX → X, ∑ ys : Fin tY → Y,
        PA xs * PB ys * (π_det.eval xs ys - F_sum xs ys) ^ 2 ≤ 5 * ε ^ 2 * M_XY ^ 2 := by
      have hrew : (∑ xs : Fin tX → X, ∑ ys : Fin tY → Y,
          PA xs * PB ys * (π_det.eval xs ys - F_sum xs ys) ^ 2) =
          M_XY ^ 2 * ∑ xs : Fin tX → X, ∑ ys : Fin tY → Y, PA xs * PB ys *
            (clampUnit (e.2.eval (empDist tX htX_pos xs) (empDist tY htY_pos ys)) -
              distEstTarget f (empDist tX htX_pos xs) (empDist tY htY_pos ys)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xs _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ys _ => ?_
        have hM0 : M_XY ≠ 0 := by dsimp only [M_XY]; positivity
        have hdist : M_XY * distEstTarget f (empDist tX htX_pos xs) (empDist tY htY_pos ys) =
            F_sum xs ys := by
          rw [distEstTarget_empDist]
          dsimp only [M_XY, F_sum]
          field_simp [hM0]
        have heval : π_det.eval xs ys =
            M_XY * clampUnit (e.2.eval (empDist tX htX_pos xs) (empDist tY htY_pos ys)) := by
          simp only [π_det, detMapOut_eval, detPrecomp_eval]
        rw [heval, ← hdist]
        ring
      rw [hrew]
      calc M_XY ^ 2 * _ ≤ M_XY ^ 2 * (5 * ε ^ 2) := mul_le_mul_of_nonneg_left he_err (sq_nonneg _)
        _ = 5 * ε ^ 2 * M_XY ^ 2 := by ring
    obtain ⟨p, _, _, hcA, hcB, hrbA_D, hrbB_D, _, _, hvar_ub⟩ :=
      detComm_exists_good_leaf_var_le π_det hPA hPB F_sum (by positivity) herr_sum
    have halice_le : (aliceCost π_det : ℝ) + 3 ≤ k * (tX : ℝ) := by
      have hc : (aliceCost π_det : ℝ) ≤ mA * k := by
        have h1 : aliceCost π_det = detAliceBits e.2 := by
          dsimp only [π_det]
          rw [← detAliceBits_eq_aliceCost, detAliceBits_mapOut, detAliceBits_precomp]
        rw [h1]
        exact (hbits e he_mem).1
      have hceil : mA ≤ (Nat.ceil mA : ℝ) := Nat.le_ceil mA
      have hmk : (aliceCost π_det : ℝ) ≤ (Nat.ceil mA : ℝ) * k :=
        le_trans hc (mul_le_mul_of_nonneg_right hceil (by linarith))
      have htX_eq : k * (tX : ℝ) = (Nat.ceil mA : ℝ) * (10 * k) + 10 * k := by
        dsimp only [tX]; push_cast; ring
      have hce0 : (0 : ℝ) ≤ (Nat.ceil mA : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hbob_le : (bobCost π_det : ℝ) + 3 ≤ k * (tY : ℝ) := by
      have hc : (bobCost π_det : ℝ) ≤ mB * k := by
        have h1 : bobCost π_det = detBobBits e.2 := by
          dsimp only [π_det]
          rw [← detBobBits_eq_bobCost, detBobBits_mapOut, detBobBits_precomp]
        rw [h1]
        exact (hbits e he_mem).2
      have hceil : mB ≤ (Nat.ceil mB : ℝ) := Nat.le_ceil mB
      have hmk : (bobCost π_det : ℝ) ≤ (Nat.ceil mB : ℝ) * k :=
        le_trans hc (mul_le_mul_of_nonneg_right hceil (by linarith))
      have htY_eq : k * (tY : ℝ) = (Nat.ceil mB : ℝ) * (10 * k) + 10 * k := by
        dsimp only [tY]; push_cast; ring
      have hce0 : (0 : ℝ) ≤ (Nat.ceil mB : ℝ) := Nat.cast_nonneg _
      nlinarith
    obtain ⟨hA_nn, _, hA_bd⟩ := hrbA_D
    obtain ⟨hB_nn, _, hB_bd⟩ := hrbB_D
    have hrbA : RatioBound (condALeaf π_det PA p) (prodDist ΘX tX) ((2 : ℝ) ^ (k * (tX : ℝ))) :=
      ⟨hA_nn, hPA.nonneg, fun xs =>
        le_trans (hA_bd xs)
          (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) halice_le) (hPA.nonneg xs))⟩
    have hrbB : RatioBound (condBLeaf π_det PB p) (prodDist ΘY tY) ((2 : ℝ) ^ (k * (tY : ℝ))) :=
      ⟨hB_nn, hPB.nonneg, fun ys =>
        le_trans (hB_bd ys)
          (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hbob_le) (hPB.nonneg ys))⟩
    have hvar_lb := lem5_14_general_div_variance_lb hΘX hΘY htX10 htY10 (by linarith) hktX hktY
      hcA hcB hrbA hrbB f hf
    have hR_le : (2 : ℝ) ^ (120 * k) * (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 * D ≤ (1 / 40 : ℝ) ^ 34 :=
      thm5_2_disc_err_le hdisc_pos hD_le1 hε hdisc_eps (by omega) (by omega) ht_lt
    have h12 : (1 / 40 : ℝ) ^ 34 ≤ M_XY / 12 := by
      have hpow : (1 / 40 : ℝ) ^ 34 ≤ 1 / 12 := by norm_num
      have hM100 : (1 : ℝ) ≤ M_XY := by
        have h1 : (100 : Nat) ≤ tX * tY := Nat.mul_le_mul htX10 htY10
        have h2 : (100 : ℝ) ≤ M_XY := by dsimp only [M_XY]; exact_mod_cast h1
        linarith
      linarith
    have hvar_strict_ub : prodVar (condALeaf π_det PA p) (condBLeaf π_det PB p) F_sum < M_XY / 6 := by
      have hM_pos : 0 < M_XY := by dsimp only [M_XY]; positivity
      have hprod_lt : ε ^ 2 * M_XY < 1 / 40 := by
        calc ε ^ 2 * M_XY < ε ^ 2 * (1 / (40 * ε ^ 2)) := mul_lt_mul_of_pos_left ht_lt (sq_pos_of_pos hε)
          _ = 1 / 40 := by field_simp [ne_of_gt hε]
      calc prodVar (condALeaf π_det PA p) (condBLeaf π_det PB p) F_sum
          ≤ (4 / 3 : ℝ) * (5 * ε ^ 2 * M_XY ^ 2) := hvar_ub
        _ = (20 / 3 : ℝ) * (ε ^ 2 * M_XY) * M_XY := by ring
        _ < (20 / 3 : ℝ) * (1 / 40 : ℝ) * M_XY :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hprod_lt (by norm_num)) hM_pos
        _ = M_XY / 6 := by ring
    dsimp only [M_XY, D] at h12 hvar_strict_ub
    linarith

/-- Direct discrepancy lower bound for `{-1, 1}`-valued functions from a `RandCommProtocol` at
failure probability `δ < 1 / 2`: `1 - 2 * δ ≤ 2^(P.cost) * rectDisc Θ_X Θ_Y f`. -/
theorem randComm_pm_one_disc_lb {X Y : Type} [Fintype X] [Fintype Y]
    {ΘX : X → ℝ} {ΘY : Y → ℝ} (hΘX : IsDist ΘX) (hΘY : IsDist ΘY)
    (f : X → Y → ℝ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1)
    {ε δ : ℝ} (hε : ε ≤ 1 / 2)
    (P : RandCommProtocol (FinDist X) (FinDist Y) ℝ)
    (herr : ∀ (p : FinDist X) (q : FinDist Y),
      P.prob (fun π => decide (ε < |π.eval p q - distEstTarget f p q|)) ≤ δ) :
    1 - 2 * δ ≤ (2 : ℝ) ^ P.cost * rectDisc ΘX ΘY f := by
  let Ψ : X → Y → ℝ := fun x y => ΘX x * ΘY y * f x y
  have hΨ_disc : ∀ (A : Finset X) (B : Finset Y), |∑ a ∈ A, ∑ b ∈ B, Ψ a b| ≤ rectDisc ΘX ΘY f :=
    fun A B => abs_sum_rect_le_rectDisc ΘX ΘY f A B
  have hcorr_ub : P.expect (fun π => ∑ x : X, ∑ y : Y, Ψ x y *
      PNP.SherstovApproxDegreeDualCore.sgn (decide (π.eval (FinDist.pure x) (FinDist.pure y) < 0))) ≤
      (2 : ℝ) ^ P.cost * rectDisc ΘX ΘY f := by
    rw [← P.expect_const ((2 : ℝ) ^ P.cost * rectDisc ΘX ΘY f)]
    refine P.expect_le_expect fun e he => ?_
    let πB : DetCommProtocol X Y Bool :=
      detMapOut (fun z => decide (z < 0)) (detPrecomp FinDist.pure FinDist.pure e.2)
    have hc : πB.ccCost ≤ P.cost := by
      dsimp only [πB]
      rw [detMapOut_ccCost, detPrecomp_ccCost]
      exact P.ccCost_le_cost e he
    have hcorr := PNP.SherstovDiscrepancyAndCommLB.corr_le_weighted Ψ (rectDisc ΘX ΘY f)
      hΨ_disc πB Finset.univ Finset.univ
    have heq : (∑ x : X, ∑ y : Y, Ψ x y *
        PNP.SherstovApproxDegreeDualCore.sgn (decide (e.2.eval (FinDist.pure x) (FinDist.pure y) < 0))) =
        ∑ x ∈ (Finset.univ : Finset X), ∑ y ∈ (Finset.univ : Finset Y), Ψ x y *
          PNP.SherstovApproxDegreeDualCore.sgn (πB.eval x y) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp [πB, detMapOut_eval, detPrecomp_eval]
    rw [heq]
    calc _ ≤ |∑ x ∈ (Finset.univ : Finset X), ∑ y ∈ (Finset.univ : Finset Y), Ψ x y *
              PNP.SherstovApproxDegreeDualCore.sgn (πB.eval x y)| := le_abs_self _
      _ ≤ (2 : ℝ) ^ πB.ccCost * rectDisc ΘX ΘY f := hcorr
      _ ≤ (2 : ℝ) ^ P.cost * rectDisc ΘX ΘY f :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hc) (rectDisc_nonneg ΘX ΘY f)
  have hcorr_lb : 1 - 2 * δ ≤
      P.expect (fun π => ∑ x : X, ∑ y : Y, Ψ x y *
        PNP.SherstovApproxDegreeDualCore.sgn (decide (π.eval (FinDist.pure x) (FinDist.pure y) < 0))) := by
    rw [P.expect_finset_sum]
    simp_rw [P.expect_finset_sum, P.expect_const_mul]
    have hpt : ∀ x y, ΘX x * ΘY y * (1 - 2 * δ) ≤
        Ψ x y * P.expect (fun π => PNP.SherstovApproxDegreeDualCore.sgn
          (decide (π.eval (FinDist.pure x) (FinDist.pure y) < 0))) := by
      intro x y
      have hpure : distEstTarget f (FinDist.pure x) (FinDist.pure y) = f x y := by
        rw [distEstTarget_eq_iter, FinDist.expect_pure, FinDist.expect_pure]
      have hsub : 1 - 2 * P.prob (fun π => decide (ε < |π.eval (FinDist.pure x) (FinDist.pure y) - f x y|)) ≤
          P.expect (fun π => f x y * PNP.SherstovApproxDegreeDualCore.sgn
            (decide (π.eval (FinDist.pure x) (FinDist.pure y) < 0))) := by
        have h1 : (1 : ℝ) - 2 * P.prob (fun π => decide (ε < |π.eval (FinDist.pure x) (FinDist.pure y) - f x y|)) =
            P.expect (fun π => 1 - 2 * if decide (ε < |π.eval (FinDist.pure x) (FinDist.pure y) - f x y|) = true
              then (1 : ℝ) else 0) := by
          rw [finDist_expect_sub, P.expect_const, P.expect_const_mul]; rfl
        rw [h1]
        refine P.expect_le_expect fun e _ => ?_
        by_cases hgt : ε < |e.2.eval (FinDist.pure x) (FinDist.pure y) - f x y|
        · simp only [hgt, decide_true, ↓reduceIte, mul_one]
          rcases hf x y with h | h <;> rw [h] <;>
            by_cases hlt : e.2.eval (FinDist.pure x) (FinDist.pure y) < 0 <;>
            simp [PNP.SherstovApproxDegreeDualCore.sgn, hlt] <;> norm_num
        · have hle : |e.2.eval (FinDist.pure x) (FinDist.pure y) - f x y| ≤ ε := not_lt.mp hgt
          rcases abs_le.mp hle with ⟨hlo, hhi⟩
          simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero]
          rcases hf x y with h | h
          · have hpos : ¬ e.2.eval (FinDist.pure x) (FinDist.pure y) < 0 := by linarith
            simp [h, hpos, PNP.SherstovApproxDegreeDualCore.sgn]
          · have hneg : e.2.eval (FinDist.pure x) (FinDist.pure y) < 0 := by linarith
            simp [h, hneg, PNP.SherstovApproxDegreeDualCore.sgn]
      have herr_xy : P.prob (fun π => decide (ε < |π.eval (FinDist.pure x) (FinDist.pure y) - f x y|)) ≤ δ :=
        hpure ▸ herr (FinDist.pure x) (FinDist.pure y)
      have hmul_xy : 1 - 2 * δ ≤ f x y * P.expect (fun π => PNP.SherstovApproxDegreeDualCore.sgn
          (decide (π.eval (FinDist.pure x) (FinDist.pure y) < 0))) := by
        rw [← P.expect_const_mul]
        linarith
      calc ΘX x * ΘY y * (1 - 2 * δ)
          ≤ ΘX x * ΘY y * (f x y * P.expect (fun π => PNP.SherstovApproxDegreeDualCore.sgn
              (decide (π.eval (FinDist.pure x) (FinDist.pure y) < 0)))) :=
            mul_le_mul_of_nonneg_left hmul_xy (mul_nonneg (hΘX.nonneg x) (hΘY.nonneg y))
        _ = Ψ x y * P.expect (fun π => PNP.SherstovApproxDegreeDualCore.sgn
              (decide (π.eval (FinDist.pure x) (FinDist.pure y) < 0))) := by
            dsimp only [Ψ]; ring
    calc 1 - 2 * δ
        = ∑ x : X, ∑ y : Y, ΘX x * ΘY y * (1 - 2 * δ) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hΘY.sum_eq_one, mul_one]
          rw [hΘX.sum_eq_one, one_mul]
      _ ≤ ∑ x : X, ∑ y : Y, Ψ x y * P.expect (fun π => PNP.SherstovApproxDegreeDualCore.sgn
            (decide (π.eval (FinDist.pure x) (FinDist.pure y) < 0))) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
  exact le_trans hcorr_lb hcorr_ub

/-- Every `{-1, 1}`-valued matrix `f` on finite nonempty domains satisfies
`0 < 1 / (|X| * |Y|) ≤ Disc^×(f)`. -/
theorem prodDisc_pos_of_pm_one {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1) :
    0 < 1 / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ∧
    1 / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ prodDisc f := by
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by
    have hx : 0 < Fintype.card X := Fintype.card_pos
    have hy : 0 < Fintype.card Y := Fintype.card_pos
    positivity
  refine ⟨one_div_pos.mpr hcard_pos, le_csInf
    ⟨rectDisc unifDist unifDist f, unifDist, unifDist, isDist_unifDist, isDist_unifDist, rfl⟩
    ?_⟩
  rintro _ ⟨ΘX, ΘY, hX, hY, rfl⟩
  have hexX : ∃ x₀ : X, 1 / (Fintype.card X : ℝ) ≤ ΘX x₀ := by
    by_contra hlt
    push Not at hlt
    have hs : ∑ x : X, ΘX x < ∑ _x : X, 1 / (Fintype.card X : ℝ) :=
      Finset.sum_lt_sum (fun x _ => (hlt x).le) ⟨Classical.arbitrary X, Finset.mem_univ _, hlt _⟩
    have hsum1 : ∑ _x : X, (1 / (Fintype.card X : ℝ)) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    linarith [hX.sum_eq_one]
  have hexY : ∃ y₀ : Y, 1 / (Fintype.card Y : ℝ) ≤ ΘY y₀ := by
    by_contra hlt
    push Not at hlt
    have hs : ∑ y : Y, ΘY y < ∑ _y : Y, 1 / (Fintype.card Y : ℝ) :=
      Finset.sum_lt_sum (fun y _ => (hlt y).le) ⟨Classical.arbitrary Y, Finset.mem_univ _, hlt _⟩
    have hsum1 : ∑ _y : Y, (1 / (Fintype.card Y : ℝ)) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    linarith [hY.sum_eq_one]
  obtain ⟨x₀, hx₀⟩ := hexX
  obtain ⟨y₀, hy₀⟩ := hexY
  have hrect := abs_sum_rect_le_rectDisc ΘX ΘY f {x₀} {y₀}
  simp only [Finset.sum_singleton] at hrect
  have hf_abs : |f x₀ y₀| = 1 := by rcases hf x₀ y₀ with h | h <;> simp [h]
  rw [abs_mul, abs_mul, hf_abs, mul_one, abs_of_nonneg (hX.nonneg x₀),
    abs_of_nonneg (hY.nonneg y₀)] at hrect
  calc 1 / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
      = (1 / (Fintype.card X : ℝ)) * (1 / (Fintype.card Y : ℝ)) := by ring
    _ ≤ ΘX x₀ * ΘY y₀ := mul_le_mul hx₀ hy₀ (by positivity) (hX.nonneg x₀)
    _ ≤ rectDisc ΘX ΘY f := hrect

-- Shared arithmetic helper for `cor5_3`: pick a near-infimal product distribution `Θ_X × Θ_Y`
-- preserving `Disc_Θ ≤ min (2 · Disc^×) (min (ε^200) (2^(-N)))` and `logb 2 (1 / Disc_Θ) ≥
-- (N / (N + 1)) * logb 2 (1 / Disc^×)`.
private theorem exists_good_prod_dist {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1)
    {ε : ℝ} (hε : 0 < ε) (N : Nat) (hN : 1 ≤ N)
    (hd_le : prodDisc f < (2 : ℝ) ^ (-((N + 1 : Nat) : ℝ)))
    (hd_eps : prodDisc f ^ (1 / 200 : ℝ) < ε) :
    ∃ (ΘX : X → ℝ) (ΘY : Y → ℝ), IsDist ΘX ∧ IsDist ΘY ∧
      0 < rectDisc ΘX ΘY f ∧
      rectDisc ΘX ΘY f ≤ (2 : ℝ) ^ (-(N : ℝ)) ∧
      (rectDisc ΘX ΘY f) ^ (1 / 200 : ℝ) ≤ ε ∧
      rectDisc ΘX ΘY f ≤ 2 * prodDisc f ∧
      ((N : ℝ) / ((N : ℝ) + 1)) * Real.logb 2 (1 / prodDisc f) ≤ Real.logb 2 (1 / rectDisc ΘX ΘY f) := by
  have hd_pos : 0 < prodDisc f :=
    lt_of_lt_of_le (prodDisc_pos_of_pm_one f hf).1 (prodDisc_pos_of_pm_one f hf).2
  have hlt_eps : prodDisc f < ε ^ (200 : ℝ) := by
    have hr := Real.rpow_lt_rpow (Real.rpow_nonneg (prodDisc_nonneg f) _) hd_eps
      (by norm_num : (0 : ℝ) < 200)
    rwa [← Real.rpow_mul (prodDisc_nonneg f), show (1 / 200 : ℝ) * 200 = 1 by norm_num,
      Real.rpow_one] at hr
  have hlt_2n : prodDisc f < (2 : ℝ) ^ (-(N : ℝ)) := by
    refine lt_of_lt_of_le hd_le ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  set U := min (2 * prodDisc f) (min (ε ^ (200 : ℝ)) ((2 : ℝ) ^ (-(N : ℝ))))
  have hU_gt : prodDisc f < U := by
    exact lt_min (by linarith) (lt_min hlt_eps hlt_2n)
  obtain ⟨ΘX, ΘY, hΘX, hΘY, hD_lt⟩ := exists_dist_rectDisc_lt f hU_gt
  have hD_pos : 0 < rectDisc ΘX ΘY f := lt_of_lt_of_le hd_pos (prodDisc_le_rectDisc hΘX hΘY f)
  have hD_2n : rectDisc ΘX ΘY f ≤ (2 : ℝ) ^ (-(N : ℝ)) :=
    le_trans hD_lt.le (le_trans (min_le_right _ _) (min_le_right _ _))
  have hD_eps200 : rectDisc ΘX ΘY f ≤ ε ^ (200 : ℝ) :=
    le_trans hD_lt.le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hD_eps : (rectDisc ΘX ΘY f) ^ (1 / 200 : ℝ) ≤ ε := by
    have h1 := Real.rpow_le_rpow hD_pos.le hD_eps200 (by norm_num : (0 : ℝ) ≤ 1 / 200)
    rwa [← Real.rpow_mul hε.le, show (200 : ℝ) * (1 / 200 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h1
  have hD_2d : rectDisc ΘX ΘY f ≤ 2 * prodDisc f := le_trans hD_lt.le (min_le_left _ _)
  have hlog_ge : ((N : ℝ) / ((N : ℝ) + 1)) * Real.logb 2 (1 / prodDisc f) ≤
      Real.logb 2 (1 / rectDisc ΘX ΘY f) := by
    have h2N : (N : ℝ) + 1 ≤ Real.logb 2 (1 / prodDisc f) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (one_div_pos.mpr hd_pos),
        le_div_iff₀ hd_pos]
      calc (2 : ℝ) ^ ((N : ℝ) + 1) * prodDisc f
          ≤ (2 : ℝ) ^ ((N : ℝ) + 1) * (2 : ℝ) ^ (-((N + 1 : Nat) : ℝ)) :=
            mul_le_mul_of_nonneg_left hd_le.le (by positivity)
        _ = 1 := by
            rw [← Real.rpow_add (by norm_num)]
            have h0 : (N : ℝ) + 1 + -((N + 1 : Nat) : ℝ) = 0 := by push_cast; ring
            rw [h0, Real.rpow_zero]
    have hlog_diff : Real.logb 2 (1 / prodDisc f) - 1 ≤ Real.logb 2 (1 / rectDisc ΘX ΘY f) := by
      have hdiv : 1 / (2 * prodDisc f) ≤ 1 / rectDisc ΘX ΘY f :=
        one_div_le_one_div_of_le hD_pos hD_2d
      have hlog1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (one_div_pos.mpr (by linarith : 0 < 2 * prodDisc f)) hdiv
      have hlog_eq : Real.logb 2 (1 / (2 * prodDisc f)) = Real.logb 2 (1 / prodDisc f) - 1 := by
        rw [show 1 / (2 * prodDisc f) = (1 / prodDisc f) / 2 by ring,
          Real.logb_div (one_div_ne_zero hd_pos.ne') (by norm_num),
          Real.logb_self_eq_one (by norm_num)]
      linarith
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 : 1 ≤ Real.logb 2 (1 / prodDisc f) / ((N : ℝ) + 1) :=
      (one_le_div hN1_pos).mpr h2N
    have h2 : ((N : ℝ) / ((N : ℝ) + 1)) * Real.logb 2 (1 / prodDisc f) =
        Real.logb 2 (1 / prodDisc f) - Real.logb 2 (1 / prodDisc f) / ((N : ℝ) + 1) := by
      field_simp [hN1_pos.ne']; ring
    linarith
  exact ⟨ΘX, ΘY, hΘX, hΘY, hD_pos, hD_2n, hD_eps, hD_2d, hlog_ge⟩

/-- **`Corollary 5.3` — Two-Way `R̄_{ε, ε^2}` Lower Bound (`cor5_3_two_way_lb`, `GMRSW25` §5):**
For `f : X → Y → {-1, 1}` with `Disc^×(f) < 2^(-721)` and `(Disc^×(f))^(1 / 200) < ε ≤ 1 / 2`:
`HasRandEEBound f ε (ε ^ 2) c → (1 / (44000 * ε)) * Real.logb 2 (1 / prodDisc f) ≤ (c : ℝ)`. -/
theorem cor5_3_two_way_lb {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1)
    (hd_le : prodDisc f < (2 : ℝ) ^ (-(721 : ℝ)))
    {ε : ℝ} (hd_eps : prodDisc f ^ (1 / 200 : ℝ) < ε) (hε_hi : ε ≤ 1 / 2)
    {c : Nat} (hbound : HasRandEEBound f ε (ε ^ 2) c) :
    (1 / (44000 * ε)) * Real.logb 2 (1 / prodDisc f) ≤ (c : ℝ) := by
  have hε_pos : 0 < ε := lt_of_le_of_lt (Real.rpow_nonneg (prodDisc_nonneg f) _) hd_eps
  obtain ⟨P, hc_le, herr⟩ := hbound
  obtain ⟨ΘX, ΘY, hΘX, hΘY, hD_pos, hD_720, hD_eps, hD_2d, hlog_ge⟩ :=
    exists_good_prod_dist f hf hε_pos 720 (by decide) (by simpa using hd_le) hd_eps
  by_cases hsmall : ε ≤ 1 / 200
  · set k : ℝ := Real.logb 2 (1 / rectDisc ΘX ΘY f) / 240
    have hk_ge3 : 3 ≤ k := by
      have hinv : (2 : ℝ) ^ (720 : ℝ) ≤ 1 / rectDisc ΘX ΘY f := by
        rw [le_div_iff₀ hD_pos]
        calc (2 : ℝ) ^ (720 : ℝ) * rectDisc ΘX ΘY f
            ≤ (2 : ℝ) ^ (720 : ℝ) * (2 : ℝ) ^ (-(720 : ℝ)) :=
              mul_le_mul_of_nonneg_left hD_720 (by positivity)
          _ = 1 := by rw [← Real.rpow_add (by norm_num)]; norm_num
      have hlog : (720 : ℝ) ≤ Real.logb 2 (1 / rectDisc ΘX ΘY f) :=
        (Real.le_logb_iff_rpow_le (by norm_num) (one_div_pos.mpr hD_pos)).mpr hinv
      dsimp only [k]; linarith
    have hk_pos : 0 < k := by linarith
    have hD_240 : rectDisc ΘX ΘY f ≤ (2 : ℝ) ^ (-(240 : ℝ)) :=
      le_trans hD_720 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
    set m : ℝ := (c : ℝ) / k
    have hm_nn : 0 ≤ m := div_nonneg (Nat.cast_nonneg _) hk_pos.le
    have hbits : ∀ e ∈ P.entries, (detAliceBits e.2 : ℝ) ≤ m * k ∧ (detBobBits e.2 : ℝ) ≤ m * k := by
      intro e he
      have hb := detAliceBits_bobBits_le_ccCost e.2
      have hcc : (e.2.ccCost : ℝ) ≤ (c : ℝ) := by
        exact_mod_cast le_trans (P.ccCost_le_cost e he) hc_le
      have hmk : m * k = (c : ℝ) := div_mul_cancel₀ _ hk_pos.ne'
      rw [hmk]
      exact ⟨le_trans (by exact_mod_cast hb.1) hcc, le_trans (by exact_mod_cast hb.2.1) hcc⟩
    have h52 := thm5_2_est_lower_bound hΘX hΘY f hf hD_pos hD_240 hε_pos hm_nn hm_nn hD_eps
      P hbits herr
    have hsq_le : (1 / (64 * ε)) ^ 2 ≤ ((Nat.ceil m : ℝ) + 1) ^ 2 := by
      calc (1 / (64 * ε)) ^ 2 = 1 / (4096 * ε ^ 2) := by ring
        _ ≤ 1 / (4000 * ε ^ 2) := one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_pos_of_pos hε_pos])
        _ ≤ ((Nat.ceil m : ℝ) + 1) * ((Nat.ceil m : ℝ) + 1) := h52
        _ = ((Nat.ceil m : ℝ) + 1) ^ 2 := by ring
    have hlin_le : 1 / (64 * ε) ≤ (Nat.ceil m : ℝ) + 1 := by
      have h1 : 0 ≤ (Nat.ceil m : ℝ) + 1 := by positivity
      exact (abs_le_of_sq_le_sq' hsq_le h1).2
    have hm_lt : (Nat.ceil m : ℝ) < m + 1 := by
      by_cases hm0 : m = 0
      · rw [hm0]; norm_num
      · exact Nat.ceil_lt_add_one hm_nn
    have hm_ge : 1 / (180 * ε) ≤ m := by
      have h1 : 1 / (64 * ε) - 2 ≤ m := by linarith
      have h2 : 2 * ε ≤ 1 / 64 - 1 / 180 := by linarith
      have h3 : 2 ≤ (1 / 64 - 1 / 180) / ε := (le_div_iff₀ hε_pos).mpr h2
      have h4 : 1 / (180 * ε) ≤ 1 / (64 * ε) - 2 := by
        have heq : 1 / (64 * ε) - 1 / (180 * ε) = (1 / 64 - 1 / 180) / ε := by
          field_simp [hε_pos.ne']
        linarith
      exact le_trans h4 h1
    have hfrac : (720 / 721 : ℝ) = ((720 : Nat) : ℝ) / (((720 : Nat) : ℝ) + 1) := by norm_num
    have hlog_ge' : (720 / 721 : ℝ) * Real.logb 2 (1 / prodDisc f) ≤
        Real.logb 2 (1 / rectDisc ΘX ΘY f) := hfrac ▸ hlog_ge
    have hd_pos : 0 < prodDisc f :=
      lt_of_lt_of_le (prodDisc_pos_of_pm_one f hf).1 (prodDisc_pos_of_pm_one f hf).2
    calc (1 / (44000 * ε)) * Real.logb 2 (1 / prodDisc f)
        ≤ (1 / (43200 * ε)) * ((720 / 721 : ℝ) * Real.logb 2 (1 / prodDisc f)) := by
          have hpos_log : 0 ≤ Real.logb 2 (1 / prodDisc f) := by
            have h1 : prodDisc f ≤ 1 := le_trans hd_le.le
              (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
            exact Real.logb_nonneg (by norm_num) ((one_le_div hd_pos).mpr h1)
          have hcoef : 1 / (44000 * ε) ≤ (1 / (43200 * ε)) * (720 / 721 : ℝ) := by
            have heq1 : (1 / (43200 * ε)) * (720 / 721 : ℝ) = (1 / 43260) * (1 / ε) := by
              field_simp [hε_pos.ne']
              norm_num
            have heq2 : 1 / (44000 * ε) = (1 / 44000) * (1 / ε) := by
              field_simp [hε_pos.ne']
            rw [heq1, heq2]
            exact mul_le_mul_of_nonneg_right (by norm_num) (one_div_nonneg.mpr hε_pos.le)
          calc _ = (1 / (44000 * ε)) * Real.logb 2 (1 / prodDisc f) := rfl
            _ ≤ ((1 / (43200 * ε)) * (720 / 721 : ℝ)) * Real.logb 2 (1 / prodDisc f) :=
                mul_le_mul_of_nonneg_right hcoef hpos_log
            _ = (1 / (43200 * ε)) * ((720 / 721 : ℝ) * Real.logb 2 (1 / prodDisc f)) := by ring
      _ ≤ (1 / (43200 * ε)) * Real.logb 2 (1 / rectDisc ΘX ΘY f) :=
          mul_le_mul_of_nonneg_left hlog_ge' (by positivity)
      _ = (1 / (180 * ε)) * k := by dsimp only [k]; ring
      _ ≤ m * k := mul_le_mul_of_nonneg_right hm_ge hk_pos.le
      _ = (c : ℝ) := div_mul_cancel₀ _ hk_pos.ne'
  · push Not at hsmall
    have hdisc := randComm_pm_one_disc_lb hΘX hΘY f hf hε_hi P herr
    have hc_real : (1 : ℝ) - 2 * ε ^ 2 ≤ (2 : ℝ) ^ (c : ℝ) * rectDisc ΘX ΘY f := by
      have hp : (2 : ℝ) ^ P.cost ≤ (2 : ℝ) ^ (c : ℝ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hc_le)
      have h1 : (2 : ℝ) ^ P.cost * rectDisc ΘX ΘY f ≤ (2 : ℝ) ^ (c : ℝ) * rectDisc ΘX ΘY f :=
        mul_le_mul_of_nonneg_right hp hD_pos.le
      exact le_trans hdisc h1
    have hhalf : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (c : ℝ) * rectDisc ΘX ΘY f := by
      have he2 : ε ^ 2 ≤ 1 / 4 := by nlinarith
      linarith
    have h2pow : (2 : ℝ) ^ (-(1 : ℝ)) / rectDisc ΘX ΘY f ≤ (2 : ℝ) ^ (c : ℝ) := by
      have hinv : (1 / 2 : ℝ) / rectDisc ΘX ΘY f ≤ (2 : ℝ) ^ (c : ℝ) :=
        (div_le_iff₀ hD_pos).mpr hhalf
      simpa [Real.rpow_neg_one] using hinv
    have hlog_c : Real.logb 2 (1 / (2 * rectDisc ΘX ΘY f)) ≤ (c : ℝ) := by
      have heq : (2 : ℝ) ^ (-(1 : ℝ)) / rectDisc ΘX ΘY f = 1 / (2 * rectDisc ΘX ΘY f) := by
        rw [Real.rpow_neg_one]; ring
      rw [heq] at h2pow
      have hlg := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (one_div_pos.mpr (by linarith : 0 < 2 * rectDisc ΘX ΘY f)) h2pow
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlg
    have hlog_sub : Real.logb 2 (1 / rectDisc ΘX ΘY f) - 1 ≤ (c : ℝ) := by
      have heq : 1 / (2 * rectDisc ΘX ΘY f) = (1 / rectDisc ΘX ΘY f) / 2 := by ring
      rw [heq, Real.logb_div (one_div_ne_zero hD_pos.ne') (by norm_num),
        Real.logb_self_eq_one (by norm_num)] at hlog_c
      exact hlog_c
    have hlog720 : (720 : ℝ) ≤ Real.logb 2 (1 / rectDisc ΘX ΘY f) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (one_div_pos.mpr hD_pos), le_div_iff₀ hD_pos]
      calc (2 : ℝ) ^ (720 : ℝ) * rectDisc ΘX ΘY f ≤ (2 : ℝ) ^ (720 : ℝ) * (2 : ℝ) ^ (-(720 : ℝ)) :=
            mul_le_mul_of_nonneg_left hD_720 (by positivity)
        _ = 1 := by rw [← Real.rpow_add (by norm_num)]; norm_num
    have hc_ge : (719 / 721 : ℝ) * Real.logb 2 (1 / prodDisc f) ≤ (c : ℝ) := by
      have hfrac : (720 / 721 : ℝ) = ((720 : Nat) : ℝ) / (((720 : Nat) : ℝ) + 1) := by norm_num
      have hlog_ge' : (720 / 721 : ℝ) * Real.logb 2 (1 / prodDisc f) ≤
          Real.logb 2 (1 / rectDisc ΘX ΘY f) := hfrac ▸ hlog_ge
      nlinarith
    have hpos_log : 0 ≤ Real.logb 2 (1 / prodDisc f) := by
      have hd_pos : 0 < prodDisc f :=
        lt_of_lt_of_le (prodDisc_pos_of_pm_one f hf).1 (prodDisc_pos_of_pm_one f hf).2
      have h1 : prodDisc f ≤ 1 := le_trans hd_le.le
        (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
      exact Real.logb_nonneg (by norm_num) ((one_le_div hd_pos).mpr h1)
    have hcoef : 1 / (44000 * ε) ≤ 719 / 721 := by
      have h1 : (200 : ℝ) / 44000 ≤ 719 / 721 := by norm_num
      have h2 : 1 / (44000 * ε) ≤ 200 / 44000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact le_trans h2 h1
    exact le_trans (mul_le_mul_of_nonneg_right hcoef hpos_log) hc_ge

/-- **`Corollary 5.3` — Boosted `1/3`-Error Two-Way Lower Bound (`cor5_3_two_way_boosted_lb`):**
Any constant-error (`δ = 1/3`) protocol `HasRandEEBound f ε (1 / 3) c` boosts to `δ' = ε^2` via
`amplifyRandComm12s`, giving `(1 / (44000 * ε)) * log₂(1 / Disc^×(f)) ≤ O(log(1 / ε)) * c`. -/
theorem cor5_3_two_way_boosted_lb {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1)
    (hd_le : prodDisc f < (2 : ℝ) ^ (-(721 : ℝ)))
    {ε : ℝ} (hd_eps : prodDisc f ^ (1 / 200 : ℝ) < ε) (hε_hi : ε ≤ 1 / 2)
    {c : Nat} (hbound : HasRandEEBound f ε (1 / 3) c) :
    (1 / (44000 * ε)) * Real.logb 2 (1 / prodDisc f) ≤
      (72 * (Nat.clog 2 (Nat.ceil (2 / ε ^ 2)) + 1) : ℕ) * (c : ℝ) := by
  have hε_pos : 0 < ε := lt_of_le_of_lt (Real.rpow_nonneg (prodDisc_nonneg f) _) hd_eps
  obtain ⟨P, hc_le, herr⟩ := hbound
  let m : Nat := Nat.clog 2 (Nat.ceil (2 / ε ^ 2)) + 1
  let s : Nat := 6 * m
  have hs_pos : 1 ≤ s := by dsimp only [s, m]; omega
  obtain ⟨Q, hQ_cost, hQ_err⟩ := amplifyRandComm12s P herr s hs_pos
  have hQ_eps2 : ∀ p q, Q.prob (fun π => decide (ε < |π.eval p q - distEstTarget f p q|)) ≤ ε ^ 2 := by
    intro p q
    have hex_le : Real.exp (-(s : ℝ) / 6) ≤ (1 / 2 : ℝ) ^ m := by
      have hs_eq : -(s : ℝ) / 6 = -(m : ℝ) := by dsimp only [s]; push_cast; ring
      have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp_neg : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) hexp1
      rw [hs_eq, show -(m : ℝ) = (m : ℝ) * (-1) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_neg m
    have hpow_m : 2 * (1 / 2 : ℝ) ^ m ≤ ε ^ 2 := by
      have hK_le : 2 / ε ^ 2 ≤ (Nat.ceil (2 / ε ^ 2) : ℝ) := Nat.le_ceil _
      have hclog : (Nat.ceil (2 / ε ^ 2) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (Nat.ceil (2 / ε ^ 2))) := by
        exact_mod_cast Nat.le_pow_clog (by decide) _
      have hm_ge : 2 / ε ^ 2 ≤ (2 : ℝ) ^ (m - 1) := by
        dsimp only [m]; simp only [Nat.add_sub_cancel]; exact le_trans hK_le hclog
      have h2m : (2 : ℝ) * (1 / 2 : ℝ) ^ m = ((2 : ℝ) ^ (m - 1))⁻¹ := by
        have hm_eq : m = (m - 1) + 1 := by dsimp only [m]; omega
        rw [hm_eq, one_div, inv_pow, pow_succ]
        simp only [Nat.add_sub_cancel]
        field_simp
      rw [h2m]
      calc ((2 : ℝ) ^ (m - 1))⁻¹ ≤ (2 / ε ^ 2)⁻¹ := inv_anti₀ (by positivity) hm_ge
        _ = ε ^ 2 / 2 := inv_div 2 (ε ^ 2)
        _ ≤ ε ^ 2 := by linarith [sq_nonneg ε]
    exact le_trans (hQ_err p q) (le_trans (mul_le_mul_of_nonneg_left hex_le (by norm_num)) hpow_m)
  have hcost_Q : Q.cost ≤ (72 * m) * c := by
    have hs12 : 12 * s = 72 * m := by dsimp only [s]; omega
    rw [← hs12]
    exact le_trans hQ_cost (Nat.mul_le_mul_left _ hc_le)
  have h2way := cor5_3_two_way_lb f hf hd_le hd_eps hε_hi ⟨Q, hcost_Q, hQ_eps2⟩
  exact_mod_cast h2way

/-- **`Corollary 5.3` — One-Way Lower Bound (`cor5_3_one_way_lb`, `GMRSW25` §5):**
If a one-way `BobOutDetProto` randomized protocol (`0` Bob bits before output) estimates
`distEstTarget f p q` within `ε ≤ 1 / 200` (`(Disc^×(f))^(1/200) < ε`, `Disc^×(f) < 2^(-2401)`)
with failure probability `≤ ε^2 / 2`, then Alice communicates
`≥ (1 / (20000000 * ε^2)) * log₂(1 / Disc^×(f))` bits. -/
theorem cor5_3_one_way_lb {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (hf : ∀ x y, f x y = 1 ∨ f x y = -1)
    (hd_le : prodDisc f < (2 : ℝ) ^ (-(2401 : ℝ)))
    {ε : ℝ} (hd_eps : prodDisc f ^ (1 / 200 : ℝ) < ε) (hε_hi : ε ≤ 1 / 200)
    {c : Nat} (P : FinDist (BobOutDetProto (FinDist X) (FinDist Y) (Nat × Nat) ℝ))
    (hcost : ∀ e ∈ P.entries, e.2.ccCost ≤ c ∧ detBobBits e.2.tree = 0)
    (herr : ∀ (p : FinDist X) (q : FinDist Y),
      P.prob (fun π => decide (ε / 2 < |π.eval p q - distEstTarget f p q|)) ≤ ε ^ 2 / 2) :
    (1 / (20000000 * ε ^ 2)) * Real.logb 2 (1 / prodDisc f) ≤ (c : ℝ) := by
  have hε_pos : 0 < ε := lt_of_le_of_lt (Real.rpow_nonneg (prodDisc_nonneg f) _) hd_eps
  obtain ⟨ΘX, ΘY, hΘX, hΘY, hD_pos, hD_2400, hD_eps, _, hlog_ge⟩ :=
    exists_good_prod_dist f hf hε_pos 2400 (by decide) (by simpa using hd_le) hd_eps
  set k : ℝ := Real.logb 2 (1 / rectDisc ΘX ΘY f) / 240
  have hk_ge10 : 10 ≤ k := by
    have hinv : (2 : ℝ) ^ (2400 : ℝ) ≤ 1 / rectDisc ΘX ΘY f := by
      rw [le_div_iff₀ hD_pos]
      calc (2 : ℝ) ^ (2400 : ℝ) * rectDisc ΘX ΘY f
          ≤ (2 : ℝ) ^ (2400 : ℝ) * (2 : ℝ) ^ (-(2400 : ℝ)) :=
            mul_le_mul_of_nonneg_left hD_2400 (by positivity)
        _ = 1 := by rw [← Real.rpow_add (by norm_num)]; norm_num
    have hlog : (2400 : ℝ) ≤ Real.logb 2 (1 / rectDisc ΘX ΘY f) :=
      (Real.le_logb_iff_rpow_le (by norm_num) (one_div_pos.mpr hD_pos)).mpr hinv
    dsimp only [k]; linarith
  have hk_pos : 0 < k := by linarith
  have hD_240 : rectDisc ΘX ΘY f ≤ (2 : ℝ) ^ (-(240 : ℝ)) :=
    le_trans hD_2400 (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  let b_scalar : Nat := Nat.clog 2 (Nat.ceil (80 / (ε / 2)))
  let P_round : RandCommProtocol (FinDist X) (FinDist Y) ℝ :=
    P.map fun π => π.toDetCommRounded b_scalar
  have hb_le_k : (b_scalar : ℝ) ≤ 3 * k := by
    have hε_inv : 1 / ε ≤ (rectDisc ΘX ΘY f) ^ (-(1 / 200 : ℝ)) := by
      have h1 : (rectDisc ΘX ΘY f) ^ (1 / 200 : ℝ) ≤ ε := hD_eps
      rw [one_div_le hε_pos (Real.rpow_pos_of_pos hD_pos _), one_div,
        Real.rpow_neg hD_pos.le, inv_inv]
      exact h1
    have hK_le : (Nat.ceil (80 / (ε / 2)) : ℝ) < (2 : ℝ) ^ (2 * k + 1) := by
      have h1 : 80 / (ε / 2) = 160 / ε := by ring
      have h2 : (160 : ℝ) * (rectDisc ΘX ΘY f) ^ (-(1 / 200 : ℝ)) + 1 ≤
          (2 : ℝ) ^ (240 * k / 200 + 8 : ℝ) := by
        have hpow_160 : (160 : ℝ) * (rectDisc ΘX ΘY f) ^ (-(1 / 200 : ℝ)) =
            160 * (2 : ℝ) ^ (240 * k / 200) := by
          have hk_div : 240 * k / 200 =
              Real.logb 2 (1 / rectDisc ΘX ΘY f) * (1 / 200 : ℝ) := by dsimp only [k]; ring
          rw [hk_div, Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hD_pos),
            one_div (rectDisc ΘX ΘY f), Real.inv_rpow hD_pos.le, Real.rpow_neg hD_pos.le]
        rw [hpow_160, Real.rpow_add (by norm_num)]
        have h28 : (2 : ℝ) ^ (8 : ℝ) = 256 := by norm_num
        have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (240 * k / 200) :=
          Real.one_le_rpow (by norm_num) (by linarith)
        rw [h28]; linarith
      have hpow_2k : (2 : ℝ) ^ (240 * k / 200 + 8 : ℝ) < (2 : ℝ) ^ (2 * k + 1) := by
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        linarith
      have hceil : (Nat.ceil (80 / (ε / 2)) : ℝ) < 80 / (ε / 2) + 1 := by
        have hpos : 0 < 80 / (ε / 2) := by positivity
        exact Nat.ceil_lt_add_one hpos.le
      have h80 : 80 / (ε / 2) + 1 ≤ 160 * (rectDisc ΘX ΘY f) ^ (-(1 / 200 : ℝ)) + 1 := by
        rw [h1]
        have : 160 / ε = 160 * (1 / ε) := by ring
        linarith [mul_le_mul_of_nonneg_left hε_inv (by norm_num : (0 : ℝ) ≤ 160)]
      exact lt_of_le_of_lt (le_trans (lt_of_lt_of_le hceil h80).le h2) hpow_2k
    by_cases hK1 : Nat.ceil (80 / (ε / 2)) ≤ 1
    · have hb0 : b_scalar = 0 := by
        dsimp only [b_scalar]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hK1 with h0 | h0 <;> simp [h0]
      simp only [hb0, Nat.cast_zero]; linarith
    · have hK_gt1 : 1 < Nat.ceil (80 / (ε / 2)) := Nat.lt_of_not_ge hK1
      have hclog_pos : 0 < b_scalar := Nat.clog_pos (by decide) hK_gt1
      have hlt_pow : 2 ^ (b_scalar - 1) < Nat.ceil (80 / (ε / 2)) :=
        Nat.pow_pred_clog_lt_self (by decide) hK_gt1
      have hlt_real : (2 : ℝ) ^ (b_scalar - 1 : Nat) < (2 : ℝ) ^ (2 * k + 1) :=
        lt_trans (by exact_mod_cast hlt_pow) hK_le
      have hexp_lt : ((b_scalar - 1 : Nat) : ℝ) < 2 * k + 1 := by
        rw [← Real.rpow_natCast] at hlt_real
        exact (Real.rpow_lt_rpow_left_iff (by norm_num)).mp hlt_real
      have hsub1 : (b_scalar : ℝ) - 1 < 2 * k + 1 := by
        have : ((b_scalar - 1 : Nat) : ℝ) = (b_scalar : ℝ) - 1 := by
          rw [Nat.cast_sub hclog_pos, Nat.cast_one]
        linarith
      linarith
  have hbits : ∀ e ∈ P_round.entries,
      (detAliceBits e.2 : ℝ) ≤ ((c : ℝ) / k) * k ∧ (detBobBits e.2 : ℝ) ≤ 3 * k := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    obtain ⟨hc₀, hb₀⟩ := hcost e₀ he₀
    have hcc : (e₀.2.toDetCommRounded b_scalar).ccCost ≤ e₀.2.ccCost + b_scalar :=
      BobOutDetProto.toDetCommRounded_ccCost_le _ _
    have htree_alice : detAliceBits (e₀.2.toDetCommRounded b_scalar) ≤ e₀.2.ccCost := by
      have ha_sub : ∀ π1 : DetCommProtocol (FinDist X) (FinDist Y) (Nat × Nat),
          ∀ p2 : Nat × Nat → DetCommProtocol (FinDist X) (FinDist Y) ℝ,
          (∀ lf, detAliceBits (p2 lf) = 0) →
          detAliceBits (detBind π1 p2) ≤ π1.ccCost := by
        intro π1 p2 hp2
        induction π1 with
        | leaf lf => simp [detBind, hp2 lf, DetCommProtocol.ccCost]
        | alice _ l r ihl ihr =>
            dsimp only [detBind, detAliceBits, DetCommProtocol.ccCost]
            exact Nat.succ_le_succ (max_le_max ihl ihr)
        | bob _ l r ihl ihr =>
            dsimp only [detBind, detAliceBits, DetCommProtocol.ccCost]
            exact le_trans (max_le_max ihl ihr) (Nat.le_succ _)
      refine ha_sub e₀.2.tree _ fun lf => ?_
      have h0 : ∀ m, detAliceBits (DetCommProtocol.leaf (decodeUnitIdx b_scalar (m % 2 ^ b_scalar)) :
          DetCommProtocol (FinDist X) (FinDist Y) ℝ) = 0 := fun _ => rfl
      have henc : ∀ (b' : Nat) (g : FinDist Y → Nat)
          (k' : Nat → DetCommProtocol (FinDist X) (FinDist Y) ℝ),
          (∀ m, detAliceBits (k' m) = 0) →
          detAliceBits (encodeFinBitsBob g b' k') = 0 := by
        intro b' g k' hk'
        unfold encodeFinBitsBob
        rw [detAliceBits_detSwap]
        have henc_bob : ∀ (b'' : Nat) (g'' : FinDist Y → Nat)
            (k'' : Nat → DetCommProtocol (FinDist Y) (FinDist X) ℝ),
            (∀ m, detBobBits (k'' m) = 0) →
            detBobBits (encodeFinBits g'' b'' k'') = 0 := by
          intro b''
          induction b'' with
          | zero => intro g'' k'' hk''; simp [encodeFinBits, hk'']
          | succ b'' ih =>
              intro g'' k'' hk''
              dsimp only [encodeFinBits, detBobBits]
              rw [ih _ _ (fun m => hk'' m), ih _ _ (fun m => hk'' (m + 2 ^ b'')), max_self]
        exact henc_bob b' g (fun m => detSwap (k' m)) (fun m => by rw [detBobBits_detSwap]; exact hk' m)
      exact henc b_scalar _ _ h0
    have htree_bob : detBobBits (e₀.2.toDetCommRounded b_scalar) ≤ b_scalar := by
      have hb_sub : ∀ π1 : DetCommProtocol (FinDist X) (FinDist Y) (Nat × Nat),
          ∀ p2 : Nat × Nat → DetCommProtocol (FinDist X) (FinDist Y) ℝ,
          detBobBits π1 = 0 → (∀ lf, detBobBits (p2 lf) ≤ b_scalar) →
          detBobBits (detBind π1 p2) ≤ b_scalar := by
        intro π1 p2 hb1 hp2
        induction π1 with
        | leaf lf => exact hp2 lf
        | alice _ l r ihl ihr =>
            dsimp only [detBind, detBobBits] at hb1 ⊢
            exact max_le (ihl (Nat.eq_zero_of_le_zero (le_trans (le_max_left _ _) hb1.le)))
              (ihr (Nat.eq_zero_of_le_zero (le_trans (le_max_right _ _) hb1.le)))
        | bob _ l r _ _ => simp [detBobBits] at hb1
      refine hb_sub e₀.2.tree _ hb₀ fun lf => ?_
      have henc : ∀ (b' : Nat) (g : FinDist Y → Nat)
          (k' : Nat → DetCommProtocol (FinDist X) (FinDist Y) ℝ),
          (∀ m, detBobBits (k' m) = 0) →
          detBobBits (encodeFinBitsBob g b' k') ≤ b' := by
        intro b' g k' hk'
        unfold encodeFinBitsBob
        rw [detBobBits_detSwap]
        have henc_alice : ∀ (b'' : Nat) (g'' : FinDist Y → Nat)
            (k'' : Nat → DetCommProtocol (FinDist Y) (FinDist X) ℝ),
            (∀ m, detAliceBits (k'' m) = 0) →
            detAliceBits (encodeFinBits g'' b'' k'') ≤ b'' := by
          intro b''
          induction b'' with
          | zero => intro g'' k'' hk''; simp [encodeFinBits, hk'']
          | succ b'' ih =>
              intro g'' k'' hk''
              dsimp only [encodeFinBits, detAliceBits]
              exact Nat.succ_le_succ
                (max_le (ih _ _ (fun m => hk'' m)) (ih _ _ (fun m => hk'' (m + 2 ^ b''))))
        exact henc_alice b' g (fun m => detSwap (k' m))
          (fun m => by rw [detAliceBits_detSwap]; exact hk' m)
      exact henc b_scalar _ _ (fun _ => rfl)
    refine ⟨?_, le_trans (by exact_mod_cast htree_bob) hb_le_k⟩
    rw [div_mul_cancel₀ _ hk_pos.ne']
    exact_mod_cast le_trans htree_alice hc₀
  have herr_round : ∀ p q, P_round.prob (fun π => decide (ε < |π.eval p q - distEstTarget f p q|)) ≤ ε ^ 2 := by
    intro p q
    unfold FinDist.prob
    rw [FinDist.expect_map]
    have hprob_le : P.expect (fun π => if decide (ε < |(π.toDetCommRounded b_scalar).eval p q -
        distEstTarget f p q|) = true then (1 : ℝ) else 0) ≤
        P.prob (fun π => decide (ε / 2 < |π.eval p q - distEstTarget f p q|)) := by
      unfold FinDist.prob
      refine P.expect_le_expect fun e _ => ?_
      by_cases hgt : ε < |(e.2.toDetCommRounded b_scalar).eval p q - distEstTarget f p q|
      · simp only [hgt, decide_true, ↓reduceIte]
        have hrd : |(e.2.toDetCommRounded b_scalar).eval p q - clampUnit (e.2.eval p q)| ≤ (ε / 2) / 80 :=
          BobOutDetProto.toDetCommRounded_eval_err e.2 (by linarith) p q
        have hmu : |distEstTarget f p q| ≤ 1 :=
          abs_distEstTarget_le_one f (fun a b => by rcases hf a b with h | h <;> simp [h]) p q
        have hcl := abs_clampUnit_sub_le hmu (e.2.eval p q)
        have htri := abs_add_le ((e.2.toDetCommRounded b_scalar).eval p q - clampUnit (e.2.eval p q))
          (clampUnit (e.2.eval p q) - distEstTarget f p q)
        have hsum : ((e.2.toDetCommRounded b_scalar).eval p q - clampUnit (e.2.eval p q)) +
            (clampUnit (e.2.eval p q) - distEstTarget f p q) =
            (e.2.toDetCommRounded b_scalar).eval p q - distEstTarget f p q := by ring
        rw [hsum] at htri
        have hgt2 : ε / 2 < |e.2.eval p q - distEstTarget f p q| := by linarith
        simp [hgt2]
      · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
    refine le_trans hprob_le (le_trans (herr p q) ?_)
    nlinarith [sq_nonneg ε]
  have h52 := thm5_2_est_lower_bound hΘX hΘY f hf hD_pos hD_240 hε_pos
    (div_nonneg (Nat.cast_nonneg _) hk_pos.le) (by norm_num) hD_eps P_round hbits herr_round
  have hceil3 : (Nat.ceil (3 : ℝ) : ℝ) + 1 = 4 := by norm_num
  rw [hceil3] at h52
  have hmA_ge : 1 / (16000 * ε ^ 2) - 2 ≤ (c : ℝ) / k := by
    have h1 : 1 / (16000 * ε ^ 2) ≤ (Nat.ceil ((c : ℝ) / k) : ℝ) + 1 := by
      have heq : 1 / (16000 * ε ^ 2) = (1 / (4000 * ε ^ 2)) / 4 := by ring
      linarith
    have h2 : (Nat.ceil ((c : ℝ) / k) : ℝ) < (c : ℝ) / k + 1 := by
      by_cases hc0 : c = 0
      · rw [hc0]; simp
      · exact Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg _) hk_pos.le)
    linarith
  have hc_ge_k : (1 / (80000 * ε ^ 2)) * k ≤ (c : ℝ) := by
    have hε_sq : 40000 * ε ^ 2 ≤ 1 := by nlinarith
    have h2_le : 2 ≤ 1 / (20000 * ε ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h1 : 1 / (80000 * ε ^ 2) ≤ (c : ℝ) / k := by
      have heq : 1 / (16000 * ε ^ 2) - 1 / (80000 * ε ^ 2) = 1 / (20000 * ε ^ 2) := by ring
      linarith
    exact (le_div_iff₀ hk_pos).mp h1
  have hfrac : (2400 / 2401 : ℝ) = ((2400 : Nat) : ℝ) / (((2400 : Nat) : ℝ) + 1) := by norm_num
  have hlog_ge' : (2400 / 2401 : ℝ) * Real.logb 2 (1 / prodDisc f) ≤
      Real.logb 2 (1 / rectDisc ΘX ΘY f) := hfrac ▸ hlog_ge
  have hd_pos : 0 < prodDisc f :=
    lt_of_lt_of_le (prodDisc_pos_of_pm_one f hf).1 (prodDisc_pos_of_pm_one f hf).2
  have hpos_log : 0 ≤ Real.logb 2 (1 / prodDisc f) := by
    have h1 : prodDisc f ≤ 1 := le_trans hd_le.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
    exact Real.logb_nonneg (by norm_num) ((one_le_div hd_pos).mpr h1)
  have hcoef : 1 / (20000000 * ε ^ 2) ≤ (1 / (80000 * ε ^ 2)) * ((2400 / 2401 : ℝ) / 240) := by
    have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
    field_simp [hε_sq_pos.ne']
    norm_num
  calc (1 / (20000000 * ε ^ 2)) * Real.logb 2 (1 / prodDisc f)
      ≤ ((1 / (80000 * ε ^ 2)) * ((2400 / 2401 : ℝ) / 240)) * Real.logb 2 (1 / prodDisc f) :=
        mul_le_mul_of_nonneg_right hcoef hpos_log
    _ = (1 / (80000 * ε ^ 2)) * (((2400 / 2401 : ℝ) * Real.logb 2 (1 / prodDisc f)) / 240) := by ring
    _ ≤ (1 / (80000 * ε ^ 2)) * k :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_ge' (by norm_num)) (by positivity)
    _ ≤ (c : ℝ) := hc_ge_k

/-- Two-party `±1`-valued Inner Product function `IP_n(x, y) = (-1)^{⟨x, y⟩}`. -/
def ipFun (n : Nat) (x y : Fin n → Bool) : ℝ :=
  (PNP.BPSNOFDiscrepancyAndGIPBounds.sgn
    (PNP.BPSNOFDiscrepancyAndGIPBounds.gip 2 n (fun i => if i = 0 then x else y)) : ℝ)

/-- `ipFun n x y` is always `±1`. -/
theorem ipFun_pm_one (n : Nat) (x y : Fin n → Bool) : ipFun n x y = 1 ∨ ipFun n x y = -1 := by
  unfold ipFun PNP.BPSNOFDiscrepancyAndGIPBounds.sgn
  cases PNP.BPSNOFDiscrepancyAndGIPBounds.gip 2 n (fun i => if i = 0 then x else y) <;> simp

-- Cylinder intersection encoding of a 2-party combinatorial rectangle `A × B` in `NOFDomain 2`.
private def cylOfRect {n : Nat} (A B : Finset (Fin n → Bool)) :
    PNP.MultipartyNOFAndLSProtocolCore.CylPred 2 (fun _ => Fin n → Bool) :=
  fun j w =>
    if h : j = 0 then decide (w 1 (h ▸ (by decide : (1 : Fin 2) ≠ 0)) ∈ B)
    else decide (w 0 (fun h0 => h h0.symm) ∈ A)

/-- **Lindsey / BNS Discrepancy Bound for `IP_n` (`ipFun_unif_disc_le`):**
Under the uniform distribution `unifDist` over `(Fin n → Bool) × (Fin n → Bool)`,
`rectDisc unifDist unifDist (ipFun n) ≤ 2 ^ (-(n : ℝ) / 2)` (hence `prodDisc (ipFun n) ≤ 2^(-n/2)`). -/
theorem ipFun_unif_disc_le (n : Nat) :
    rectDisc (unifDist : (Fin n → Bool) → ℝ) unifDist (ipFun n) ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) ∧
    prodDisc (ipFun n) ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) := by
  have hdisc : rectDisc (unifDist : (Fin n → Bool) → ℝ) unifDist (ipFun n) ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) := by
    refine rectDisc_le_of_all _ _ _ fun A B => ?_
    have hbns_0 := PNP.BPSNOFDiscrepancyAndGIPBounds.gip_bns_discrepancy_bound 1 n (cylOfRect A B)
    have hbns : ((PNP.BPSNOFDiscrepancyAndGIPBounds.cylCorr
        (PNP.BPSNOFDiscrepancyAndGIPBounds.gip 2 n) (cylOfRect A B)).natAbs) ^ 2 * 2 ^ n ≤
        (2 ^ (2 * n)) ^ 2 := by
      simpa [show (2 : Nat) ^ 1 = 2 by rfl, one_pow, mul_one] using hbns_0
    have heq_sum : (∑ x ∈ A, ∑ y ∈ B,
        (unifDist : (Fin n → Bool) → ℝ) x * unifDist y * ipFun n x y) =
        ((PNP.BPSNOFDiscrepancyAndGIPBounds.cylCorr
          (PNP.BPSNOFDiscrepancyAndGIPBounds.gip 2 n) (cylOfRect A B) : Int) : ℝ) /
          (2 : ℝ) ^ (2 * n) := by
      let e2 : PNP.MultipartyNOFAndLSProtocolCore.NOFDomain 2 (fun _ => Fin n → Bool) ≃
          (Fin n → Bool) × (Fin n → Bool) :=
        { toFun := fun w => (w 0, w 1)
          invFun := fun xy i => if i = 0 then xy.1 else xy.2
          left_inv := fun w => funext fun i => by fin_cases i <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp
      have hsum_unif : (∑ x ∈ A, ∑ y ∈ B,
          (unifDist : (Fin n → Bool) → ℝ) x * unifDist y * ipFun n x y) =
          (∑ x ∈ A, ∑ y ∈ B, ipFun n x y) / (2 : ℝ) ^ (2 * n) := by
        simp only [unifDist, hcard]
        calc (∑ x ∈ A, ∑ y ∈ B, (1 / (2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ n) * ipFun n x y)
            = ∑ x ∈ A, ∑ y ∈ B, ipFun n x y / (2 : ℝ) ^ (2 * n) := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← pow_add, two_mul]]
              ring
          _ = (∑ x ∈ A, ∑ y ∈ B, ipFun n x y) / (2 : ℝ) ^ (2 * n) := by
              simp_rw [← Finset.sum_div]
      rw [hsum_unif]
      congr 1
      have hcyl : (PNP.BPSNOFDiscrepancyAndGIPBounds.cylCorr
          (PNP.BPSNOFDiscrepancyAndGIPBounds.gip 2 n) (cylOfRect A B) : ℝ) =
          ∑ w : PNP.MultipartyNOFAndLSProtocolCore.NOFDomain 2 (fun _ => Fin n → Bool),
            if PNP.MultipartyNOFAndLSProtocolCore.cylInterEval (cylOfRect A B) w = true then
              (PNP.BPSNOFDiscrepancyAndGIPBounds.sgn
                (PNP.BPSNOFDiscrepancyAndGIPBounds.gip 2 n w) : ℝ) else 0 := by
        unfold PNP.BPSNOFDiscrepancyAndGIPBounds.cylCorr
        push_cast
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> simp
      rw [hcyl]
      rw [Fintype.sum_equiv e2 _ (fun p => if p.1 ∈ A ∧ p.2 ∈ B then ipFun n p.1 p.2 else 0)
        fun w => by
          have hiff : PNP.MultipartyNOFAndLSProtocolCore.cylInterEval (cylOfRect A B) w = true ↔
              w 0 ∈ A ∧ w 1 ∈ B := by
            rw [PNP.MultipartyNOFAndLSProtocolCore.cylInterEval_eq_true_iff]
            constructor
            · intro h
              have h0 := h 0
              have h1 := h 1
              dsimp only [cylOfRect, PNP.MultipartyNOFAndLSProtocolCore.nofViewOf] at h0 h1
              simp only [↓reduceDIte] at h0
              simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceDIte] at h1
              exact ⟨of_decide_eq_true h1, of_decide_eq_true h0⟩
            · rintro ⟨hA, hB⟩ j
              fin_cases j <;>
                simp [cylOfRect, PNP.MultipartyNOFAndLSProtocolCore.nofViewOf, hA, hB]
          have hw : (fun i : Fin 2 => if i = 0 then w 0 else w 1) = w := by
            funext i; fin_cases i <;> rfl
          by_cases hc : PNP.MultipartyNOFAndLSProtocolCore.cylInterEval (cylOfRect A B) w = true
          · have hab := hiff.mp hc
            simp [hc, hab, e2, ipFun, hw]
          · have hnab : ¬(w 0 ∈ A ∧ w 1 ∈ B) := fun h => hc (hiff.mpr h)
            simp [hc, hnab, e2]]
      rw [Fintype.sum_prod_type]
      have hfilt : (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          if x ∈ A ∧ y ∈ B then ipFun n x y else 0) =
          ∑ x ∈ A, ∑ y ∈ B, ipFun n x y := by
        calc _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
                if x ∈ A then (if y ∈ B then ipFun n x y else 0) else 0 := by
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]
          _ = ∑ x : Fin n → Bool, (if x ∈ A then ∑ y : Fin n → Bool, if y ∈ B then ipFun n x y else 0
                else 0) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs <;> simp
          _ = ∑ x ∈ A, ∑ y ∈ B, ipFun n x y := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact hfilt.symm
    rw [heq_sum, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * n))]
    have hbns_r : (((PNP.BPSNOFDiscrepancyAndGIPBounds.cylCorr
        (PNP.BPSNOFDiscrepancyAndGIPBounds.gip 2 n) (cylOfRect A B)).natAbs : ℝ) ^ 2) *
        (2 : ℝ) ^ n ≤ ((2 : ℝ) ^ (2 * n)) ^ 2 := by
      exact_mod_cast hbns
    have hsq_le : (|(PNP.BPSNOFDiscrepancyAndGIPBounds.cylCorr
        (PNP.BPSNOFDiscrepancyAndGIPBounds.gip 2 n) (cylOfRect A B) : ℝ)| / (2 : ℝ) ^ (2 * n)) ^ 2 ≤
        ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 := by
      have habs_nat : (|(PNP.BPSNOFDiscrepancyAndGIPBounds.cylCorr
          (PNP.BPSNOFDiscrepancyAndGIPBounds.gip 2 n) (cylOfRect A B) : ℝ)|) ^ 2 =
          (((PNP.BPSNOFDiscrepancyAndGIPBounds.cylCorr
            (PNP.BPSNOFDiscrepancyAndGIPBounds.gip 2 n) (cylOfRect A B)).natAbs : ℝ) ^ 2) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have hpow_eq : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
          show (-(n : ℝ) / 2) * ((2 : Nat) : ℝ) = -(n : ℝ) by push_cast; ring]
      rw [div_pow, habs_nat, hpow_eq, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (((PNP.BPSNOFDiscrepancyAndGIPBounds.cylCorr
              (PNP.BPSNOFDiscrepancyAndGIPBounds.gip 2 n) (cylOfRect A B)).natAbs : ℝ) ^ 2) *
              (2 : ℝ) ^ n
          ≤ ((2 : ℝ) ^ (2 * n)) ^ 2 := hbns_r
        _ = 1 * ((2 : ℝ) ^ (2 * n)) ^ 2 := (one_mul _).symm
    have hpos_rpow : 0 ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) := by positivity
    exact (abs_le_of_sq_le_sq' hsq_le hpos_rpow).2
  exact ⟨hdisc, le_trans (prodDisc_le_rectDisc isDist_unifDist isDist_unifDist (ipFun n)) hdisc⟩

/-- **`Corollary 5.4` (`cor5_4_ip_lower_bounds`, `GMRSW25` §5):**
For `IP_n`, `Disc^×(IP_n) ≤ 2^(-n/2)` unconditionally implies:
1. Two-way (`1/3`-error boosted and `ε^2`-error): for `n ≥ 1444` and `2^(-n/400) < ε ≤ 1/2`,
   `Ω(n / ε)` bits;
2. One-way (`BobOutDetProto`): for `n ≥ 4804` and `2^(-n/400) < ε ≤ 1/200`, `Ω(n / ε^2)` bits. -/
theorem cor5_4_ip_lower_bounds (n : Nat) :
    prodDisc (ipFun n) ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) ∧
    (1444 ≤ n → ∀ {ε : ℝ} {c : Nat}, (2 : ℝ) ^ (-(n : ℝ) / 400) < ε → ε ≤ 1 / 2 →
      HasRandEEBound (ipFun n) ε (ε ^ 2) c → (n : ℝ) / (88000 * ε) ≤ (c : ℝ)) ∧
    (4804 ≤ n → ∀ {ε : ℝ} {c : Nat}, (2 : ℝ) ^ (-(n : ℝ) / 400) < ε → ε ≤ 1 / 200 →
      ∀ (P : FinDist (BobOutDetProto (FinDist (Fin n → Bool)) (FinDist (Fin n → Bool)) (Nat × Nat) ℝ)),
      (∀ e ∈ P.entries, e.2.ccCost ≤ c ∧ detBobBits e.2.tree = 0) →
      (∀ p q, P.prob (fun π => decide (ε / 2 < |π.eval p q - distEstTarget (ipFun n) p q|)) ≤
        ε ^ 2 / 2) →
      (n : ℝ) / (40000000 * ε ^ 2) ≤ (c : ℝ)) := by
  have hdisc := (ipFun_unif_disc_le n).2
  have hpow400 : (prodDisc (ipFun n)) ^ (1 / 200 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 400) := by
    calc (prodDisc (ipFun n)) ^ (1 / 200 : ℝ)
        ≤ ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ (1 / 200 : ℝ) :=
          Real.rpow_le_rpow (prodDisc_nonneg _) hdisc (by norm_num)
      _ = (2 : ℝ) ^ (-(n : ℝ) / 400) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hlog_ge : (n : ℝ) / 2 ≤ Real.logb 2 (1 / prodDisc (ipFun n)) := by
    have hd_pos : 0 < prodDisc (ipFun n) :=
      lt_of_lt_of_le (prodDisc_pos_of_pm_one (ipFun n) (ipFun_pm_one n)).1
        (prodDisc_pos_of_pm_one (ipFun n) (ipFun_pm_one n)).2
    rw [Real.le_logb_iff_rpow_le (by norm_num) (one_div_pos.mpr hd_pos), le_div_iff₀ hd_pos]
    calc (2 : ℝ) ^ ((n : ℝ) / 2) * prodDisc (ipFun n)
        ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hdisc (by positivity)
      _ = 1 := by
          rw [← Real.rpow_add (by norm_num)]
          have h0 : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
          rw [h0, Real.rpow_zero]
  refine ⟨hdisc, fun hn ε c hε_lo hε_hi hb => ?_, fun hn ε c hε_lo hε_hi P hcost herr => ?_⟩
  · have hε_pos : 0 < ε := lt_trans (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
    have hn_r : (1444 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd_721 : prodDisc (ipFun n) < (2 : ℝ) ^ (-(721 : ℝ)) := by
      refine lt_of_le_of_lt hdisc (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_)
      linarith
    have h2w := cor5_3_two_way_lb (ipFun n) (ipFun_pm_one n) hd_721
      (lt_of_le_of_lt hpow400 hε_lo) hε_hi hb
    calc (n : ℝ) / (88000 * ε) = (1 / (44000 * ε)) * ((n : ℝ) / 2) := by
          field_simp [hε_pos.ne']; ring
      _ ≤ (1 / (44000 * ε)) * Real.logb 2 (1 / prodDisc (ipFun n)) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      _ ≤ (c : ℝ) := h2w
  · have hε_pos : 0 < ε := lt_trans (Real.rpow_pos_of_pos (by norm_num) _) hε_lo
    have hn_r : (4804 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd_2401 : prodDisc (ipFun n) < (2 : ℝ) ^ (-(2401 : ℝ)) := by
      refine lt_of_le_of_lt hdisc (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_)
      linarith
    have h1w := cor5_3_one_way_lb (ipFun n) (ipFun_pm_one n) hd_2401
      (lt_of_le_of_lt hpow400 hε_lo) hε_hi P hcost herr
    calc (n : ℝ) / (40000000 * ε ^ 2) = (1 / (20000000 * ε ^ 2)) * ((n : ℝ) / 2) := by
          field_simp [hε_pos.ne']; ring
      _ ≤ (1 / (20000000 * ε ^ 2)) * Real.logb 2 (1 / prodDisc (ipFun n)) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      _ ≤ (c : ℝ) := h1w

end DiscrepancyLowerBounds

/-! ## Section 3: Barriers, Threshold Witnesses, & Master `GMRSW25` Atlas -/

section MasterAtlas

open Classical

/-- Concrete quantitative witness verifying `GMRSW25` §5 threshold margins and `IP_{4804}`
discrepancy (`prodDisc (ipFun 4804) ≤ 2^(-2402) < 2^(-2401)`). -/
theorem gmrsw25_threshold_witness :
    (1 / 40 : ℝ) ^ 34 ≤ 1 / 12 ∧
    (prodDisc (ipFun 1444) ≤ (2 : ℝ) ^ (-(722 : ℝ))) ∧
    (prodDisc (ipFun 4804) ≤ (2 : ℝ) ^ (-(2402 : ℝ))) ∧
    (0 < (1 / ((2 : ℝ) ^ 4804 * (2 : ℝ) ^ 4804))) := by
  refine ⟨by norm_num, ?_, ?_, by positivity⟩
  · have h := (ipFun_unif_disc_le 1444).2
    rw [show -((1444 : Nat) : ℝ) / 2 = -(722 : ℝ) by norm_num] at h
    exact h
  · have h := (ipFun_unif_disc_le 4804).2
    rw [show -((4804 : Nat) : ℝ) / 2 = -(2402 : ℝ) by norm_num] at h
    exact h

/-- Cross-barrier bridge uniting `GMRSW25` §5 product-discrepancy lower bounds with Sherstov's
generalized discrepancy method, BNS 2-party NOF `IP_n`, and Aaronson–Wigderson algebrization. -/
theorem gmrsw25_sherstov_algebrization_bridge :
    (∀ {X Y : Type} [Fintype X] [Fintype Y] (F : X → Y → Bool) (Ψ : X → Y → ℝ)
        (D L1 corr ε : ℝ),
        (∀ A B, |∑ a ∈ A, ∑ b ∈ B, Ψ a b| ≤ D) →
        (∑ x : X, ∑ y : Y, |Ψ x y|) ≤ L1 →
        corr ≤ ∑ x : X, ∑ y : Y, Ψ x y * PNP.SherstovApproxDegreeDualCore.sgn (F x y) →
        ∀ P : PNP.GoosPitassiCBSLiftingEngine.RandProtocol X Y Bool,
        0 ≤ ε → P.ErrLe (fun x y v => v = F x y) ε →
        corr - 2 * ε * L1 ≤ (2 : ℝ) ^ P.cost * D) ∧
    (∀ (n : Nat) (π : PNP.DegreeKThresholdAndCCProofCore.NOFProtocol 2 (fun _ => Fin n → Bool) Bool),
        (∀ x, π.eval x = PNP.BPSNOFDiscrepancyAndGIPBounds.gip 2 n x) → n ≤ 2 * π.cost) ∧
    (∀ n : Nat, prodDisc (ipFun n) ≤ (2 : ℝ) ^ (-(n : ℝ) / 2)) ∧
    (((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.SelfReduciblePSPACE.bstarQBF)
          (PNP.SelfReduciblePSPACE.qbfOracleSatBool PNP.SelfReduciblePSPACE.bstarQBF)) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) :=
  ⟨fun F Ψ D L1 corr ε hD hL1 hcorr P hε hP =>
      PNP.SherstovDiscrepancyAndCommLB.randComm_generalized_discrepancy_lb
        F Ψ D L1 corr ε hD hL1 hcorr P hε hP,
    fun n π h => PNP.BPSNOFDiscrepancyAndGIPBounds.ip_nof_comm_lb n π h,
    fun n => (ipFun_unif_disc_le n).2,
    ⟨PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.1,
      PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.1.1⟩⟩

/-- Bundled Peano-free atlas record for `GMRSW25` (`§§2.1, 5`). -/
structure GMRSWDistributedEstAtlasPackage : Prop where
  -- (1) `§2.1` Debiasing one-way `O~(R^{ow} / ε + log(1/ε))` upper bound (`[GMRSW25-E6/E7]`):
  debiasing_ub : ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (f : X → Y → ℝ), (∀ x y, |f x y| ≤ 1) → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {cA cB : Nat} (PA : PubOneWayAliceProto X Y ℝ) (PB : PubOneWayBobProto X Y ℝ),
      PA.cost ≤ cA → PB.cost ≤ cB →
      (∀ x y, 3 * countFin (fun r => decide (ε / 16 < |PA.eval r x y - f x y|)) ≤ PA.R) →
      (∀ x y, 3 * countFin (fun r => decide (ε / 16 < |PB.eval r x y - f x y|)) ≤ PB.R) →
      let k := Nat.ceil (80 / ε) + 1
      let k_inner := Nat.ceil (2048 * Real.log (160 * (k : ℝ)) / ε ^ 2) + 1
      let s_alg2 := Nat.clog 2 (40 * (k ^ 2 + 2 * k * k_inner)) + 1
      let b_scalar := Nat.clog 2 (Nat.ceil (80 / ε))
      HasRandEEBound f ε (1 / 8) (k * (12 * s_alg2 * (cA + cB)) + 2 * b_scalar)
  -- (2) `§5` `D_∞` to CBD decomposition (`Lem 5.13`):
  cbd_decomp : ∀ {Q : Type} [Fintype Q] [Nonempty Q] {t : Nat} {Θ : Q → ℝ},
      IsDist Θ → ∀ {D : (Fin t → Q) → ℝ}, IsDist D →
      AbsCont D (prodDist Θ t) → ∀ {k : ℝ}, 0 ≤ k → 0 < t →
      7 ≤ k * (t : ℝ) → maxDiv D (prodDist Θ t) ≤ k * (t : ℝ) →
      ∃ (good : List (Finset (Fin t → Q))) (err : Finset (Fin t → Q)),
        (∀ S ∈ good, S.Nonempty ∧ 0 < distMass D S ∧ IsCBD Θ (20 * k) (condDistOn D S)) ∧
        good.Pairwise Disjoint ∧ (∀ S ∈ good, Disjoint S err) ∧ distMass D err ≤ 1 / 100 ∧
        ∀ x : Fin t → Q, x ∈ err ∨ ∃ S ∈ good, x ∈ S
  -- (3) `§5` Decoupled (`Lem 5.17`) pairwise product discrepancy bound:
  mixed_pair_bound : ∀ {X Y : Type} [Fintype X] [Fintype Y]
      {ΘX : X → ℝ} {ΘY : Y → ℝ} {JX : X × X → ℝ} {JY : Y × Y → ℝ},
      IsDist ΘX → IsDist ΘY → IsDist JX → IsDist JY →
      ∀ {CX CY : ℝ},
      RatioBound JX (pairDist ΘX ΘX) ((2 : ℝ) ^ CX) →
      RatioBound JY (pairDist ΘY ΘY) ((2 : ℝ) ^ CY) →
      ∀ (f : X → Y → ℝ), (∀ x y, |f x y| ≤ 1) → ∀ (C : ℝ),
      |∑ x1 : X, ∑ _y12 : Y × Y, JX (x1, x1) * 0| ≤ 0 ∧
      |∑ x12 : X × X, ∑ y12 : Y × Y,
          JX x12 * JY y12 * (f x12.1 y12.1 * f x12.2 y12.2)| ≤
        (2 : ℝ) ^ (CX + CY + 2 * C) * rectDisc ΘX ΘY f + 2 * (2 : ℝ) ^ (-C) ∧
      |∑ x : X, ∑ _y1 : Y, ∑ _y2 : Y,
          (∑ x2 : X, JX (x, x2)) * 0| ≤ 0
  -- (4) `§5` General `D_∞` variance lower bound (`Lem 5.14 / 5.16`):
  variance_lb : ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      {ΘX : X → ℝ} {ΘY : Y → ℝ}, IsDist ΘX → IsDist ΘY →
      ∀ {tX tY : Nat}, 10 ≤ tX → 10 ≤ tY → ∀ {k : ℝ}, 0 ≤ k →
      7 ≤ k * (tX : ℝ) → 7 ≤ k * (tY : ℝ) →
      ∀ {PA : (Fin tX → X) → ℝ} {PB : (Fin tY → Y) → ℝ}, IsDist PA → IsDist PB →
      RatioBound PA (prodDist ΘX tX) ((2 : ℝ) ^ (k * (tX : ℝ))) →
      RatioBound PB (prodDist ΘY tY) ((2 : ℝ) ^ (k * (tY : ℝ))) →
      ∀ (f : X → Y → ℝ), (∀ a b, f a b = 1 ∨ f a b = -1) →
      ((tX : ℝ) * (tY : ℝ)) / 4 -
          (2 : ℝ) ^ (120 * k) * (tX : ℝ) ^ 34 * (tY : ℝ) ^ 34 * rectDisc ΘX ΘY f ≤
        prodVar PA PB (fun x y => ∑ i : Fin tX, ∑ j : Fin tY, f (x i) (y j))
  -- (5) `§5` Two-way (`Cor 5.3`) discrepancy lower bound:
  two_way_lb : ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (f : X → Y → ℝ), (∀ x y, f x y = 1 ∨ f x y = -1) →
      prodDisc f < (2 : ℝ) ^ (-(721 : ℝ)) →
      ∀ {ε : ℝ}, prodDisc f ^ (1 / 200 : ℝ) < ε → ε ≤ 1 / 2 →
      ∀ {c : Nat}, HasRandEEBound f ε (ε ^ 2) c →
      (1 / (44000 * ε)) * Real.logb 2 (1 / prodDisc f) ≤ (c : ℝ)
  -- (6) `IP_n` discrepancy bound:
  ip_disc_le : ∀ n : Nat, prodDisc (ipFun n) ≤ (2 : ℝ) ^ (-(n : ℝ) / 2)

/-- **Peano-Free Master `GMRSW25` Atlas (`gmrsw25_peano_free_master_atlas`):**
Synthesizes the full `GMRSW25` (`§§2.1, 5`) upper and lower bounds together with the repository's
choice-free constructive separations (`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`
and `BPSNOFDiscrepancyAndGIPBounds.ip_nof_comm_lb`), completely independent of Peano consistency. -/
theorem gmrsw25_peano_free_master_atlas :
    GMRSWDistributedEstAtlasPackage ∧
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (n : Nat) (π : PNP.DegreeKThresholdAndCCProofCore.NOFProtocol 2 (fun _ => Fin n → Bool) Bool),
        (∀ x, π.eval x = PNP.BPSNOFDiscrepancyAndGIPBounds.gip 2 n x) → n ≤ 2 * π.cost)) := by
  refine ⟨⟨fun {_ _ _ _ _ _} f hf {_} hε0 hε1 {_ _} PA PB hcA hcB hPA hPB =>
        (thm2_2_debiasing_ub f hf hε0 hε1 PA PB hcA hcB hPA hPB).2,
      fun {_ _ _ _ _} hΘ {_} hD hac {_} hk ht hkt hdiv =>
        lem5_13_cbd_decomposition hΘ hD hac hk ht hkt hdiv,
      fun {_ _ _ _ _ _ _ _} hΘX hΘY hJX hJY {_ _} hRBX hRBY f hf C =>
        ⟨by simp, lem5_17_decoupled_pairwise_product hΘX hΘY hJX hJY hRBX hRBY f hf C, by simp⟩,
      fun {_ _ _ _ _ _ _ _} hΘX hΘY {_ _} htX htY {_} hk hktX hktY {_ _} hPA hPB hRBA hRBB f hf =>
        lem5_14_general_div_variance_lb hΘX hΘY htX htY hk hktX hktY hPA hPB hRBA hRBB f hf,
      fun {_ _ _ _ _ _} f hf hd {_} hde hε {_} hb =>
        cor5_3_two_way_lb f hf hd hde hε hb,
      fun n => (ipFun_unif_disc_le n).2⟩,
    PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
    fun n π h => PNP.BPSNOFDiscrepancyAndGIPBounds.ip_nof_comm_lb n π h⟩

/-- **`Peano`-Consistent Grand Barrier Capstone (`gmrsw25_peano_consistent_grand_barrier_capstone`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` solely to the final
four-barrier grand synthesis alongside `gmrsw25_peano_free_master_atlas`. -/
theorem gmrsw25_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    GMRSWDistributedEstAtlasPackage ∧
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (n : Nat) (π : PNP.DegreeKThresholdAndCCProofCore.NOFProtocol 2 (fun _ => Fin n → Bool) Bool),
        (∀ x, π.eval x = PNP.BPSNOFDiscrepancyAndGIPBounds.gip 2 n x) → n ≤ 2 * π.cost)) ∧
    PNP.OracleComplexityClasses.InPA
      (PNP.AlgebrizationBarrier.algExtOracle PNP.SelfReduciblePSPACE.bstarQBF)
      (PNP.SelfReduciblePSPACE.qbfOracleSatBool PNP.SelfReduciblePSPACE.bstarQBF) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) :=
  ⟨gmrsw25_peano_free_master_atlas.1,
    gmrsw25_peano_free_master_atlas.2,
    PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.1.2,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩

end MasterAtlas

end PNP.GMRSWDiscrepancyLBandAtlas

