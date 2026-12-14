/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Order.IntermediateValue
import PNP.GMZ23BiasedInfluenceAndDebiasingCore
import PNP.RossmanAC0GraphPatternCore

/-!
# Linear-Sized Clique Sharp Threshold and `AC⁰` Lower Bound (GMZ23 Theorem 3.4 & Lemma 6.1)

This module formalizes the linear-clique (`k = Θ(n)`) sharp-threshold theorem and average-case
`AC⁰` lower bound of David Gamarnik, Elchanan Mossel, and Ilias Zadik, *Sharp Thresholds Imply
Circuit Lower Bounds: from random 2-SAT to Planted Clique*, `arXiv:2311.04204v3`
(`10.48550/arXiv.2311.04204`), Section 3.1, Section 6, Section 9 (Lemma 6.1), and Section 10
(Lemmas 10.1–10.2).

## Main Results and Self-Contained Improvements

1. **Graph–Bitvector Bridge and Complement Duality (`Section 1`):**
   - Bridges `PNP.RossmanAC0GraphPatternCore` (`Graph n`, `erProb`, `HasKClique`) with
     `DeMorganAC0 (n.choose 2)` and proves exact duality `erProb p (HasKClique k) =
     erProb (1 - p) (HasKIndepSet k)`.
2. **Self-Contained Vertex-Exposure Azuma–Hoeffding (`Section 2`):**
   - Proves `real_cosh_le_exp_half_sq`, discrete Hoeffding's lemma (`hoeffding_mgf_bound`), and
     the vertex-exposure bounded-differences inequality `azuma_hoeffding_vertex_exposure`:
     for every `1`-vertex-Lipschitz graph observable `X` (in particular `indepNum`),
     `Pr_p[|X - 𝔼_p[X]| ≥ λ] ≤ 2 * exp(-λ² / (2 n))` via purely finite martingale induction.
3. **Union Coupling, Isolated Vertices, and Corrected Isolated Edges (`Section 3`):**
   - Proves GMZ23 Lemma 10.2 (`gmz23_lemma10_2_isolated_vertices`) via exact first and second
     moments and Chebyshev's inequality.
   - Proves GMZ23 Lemma 10.1 (`gmz23_lemma10_1_isolated_edges`) with the corrected undirected
     binomial count `C(n, 2) = n(n - 1) / 2` and forbidden-edge exponent `2 n - 4` (fixing the
     factor-2 typo `n(n - 1)` and `2 n - 2` in Lemma 10.1), witnessed at `n = 4, p = 1/2`
     (`gmz23_lemma10_1_factor2_witness`).
4. **Frieze-Free Lemma 6.1 and Theorem 3.4 (`Section 4`):**
   - Proves `d_{n, k} ∈ [d₁, d₂] = Θ(1)` (`gmz23_lemma6_1a_crit_density_bounded`) directly from
     isolated vertices (`Lemma 10.2`) and the first-moment independent-set bound without citing
     Frieze (1990).
   - Combines Azuma–Hoeffding, union coupling, `Lemma 10.1`, and `Lemma 10.2` to prove
     `gmz23_lemma6_1_linear_clique` (`O(n^{-3/2 + γ})` sharp threshold window) and wires it into
     `gmz23_sharp_threshold_ac0_lb` to establish GMZ23 Theorem 3.4 (`gmz23_linear_clique_ac0_lb`).
-/

set_option autoImplicit false

namespace PNP.GMZ23LinearCliqueThresholdCore

open Finset
open PNP.Boppana97AC0AvgSensTheorem
open PNP.RossmanAC0
open PNP.GMZ23BiasedInfluenceAndDebiasingCore

/-! ## Section 1: Graph–Bitvector Bridge, Independent Sets, and Complement Duality -/

/-- Canonical bijection between undirected edges `Edge n` and bit positions `Fin (n.choose 2)`. -/
noncomputable def edgeEquivFin (n : ℕ) : Edge n ≃ Fin (n.choose 2) :=
  Fintype.equivFinOfCardEq (card_edge n)

/-- Interpret a bitvector `x : Fin (n.choose 2) → Bool` as an undirected graph on `Fin n`. -/
noncomputable def graphOfVec {n : ℕ} (x : Fin (n.choose 2) → Bool) : Graph n :=
  fun e => x (edgeEquivFin n e)

/-- Encode an undirected graph `G : Graph n` as a bitvector `Fin (n.choose 2) → Bool`. -/
noncomputable def vecOfGraph {n : ℕ} (G : Graph n) : Fin (n.choose 2) → Bool :=
  fun i => G ((edgeEquivFin n).symm i)

/-- Equivalence between `Fin (n.choose 2) → Bool` and `Graph n`. -/
noncomputable def vecGraphEquiv (n : ℕ) : (Fin (n.choose 2) → Bool) ≃ Graph n where
  toFun := graphOfVec
  invFun := vecOfGraph
  left_inv x := by funext i; simp [vecOfGraph, graphOfVec]
  right_inv G := by funext e; simp [vecOfGraph, graphOfVec]

/-- Product Bernoulli weight matches under `graphOfVec`. -/
theorem muPMF_eq_weight_graphOfVec {n : ℕ} (p : ℝ) (x : Fin (n.choose 2) → Bool) :
    muPMF p x = weight p (graphOfVec x) := by
  unfold muPMF weight graphOfVec
  exact (Fintype.prod_equiv (edgeEquivFin n) _ _ fun _ => rfl).symm

/-- Exact expectation bridge between `expectP` on bitvectors and `erProb` on `Graph n`. -/
theorem expectP_graphOfVec {n : ℕ} (p : ℝ) (f : Graph n → Bool) :
    expectP p (fun x => f (graphOfVec x)) = erProb p (fun G => f G = true) := by
  unfold expectP erProb
  refine Fintype.sum_equiv (vecGraphEquiv n) _ _ fun x => ?_
  by_cases h : f (graphOfVec x) = true
  · simp [vecGraphEquiv, h, muPMF_eq_weight_graphOfVec]
  · simp [vecGraphEquiv, h]

/-- Boolean indicator of `HasKClique k` on `Graph n`. -/
noncomputable def hasKCliqueBool {n : ℕ} (k : ℕ) (G : Graph n) : Bool := by
  classical
  exact decide (HasKClique k G)

/-- Complement of a simple graph (`compGraph G e = !G e`). -/
def compGraph {n : ℕ} (G : Graph n) : Graph n :=
  fun e => !G e

/-- Complement involution on `Graph n`. -/
def compGraphEquiv (n : ℕ) : Equiv.Perm (Graph n) where
  toFun := compGraph
  invFun := compGraph
  left_inv G := by funext e; simp [compGraph]
  right_inv G := by funext e; simp [compGraph]

/-- `S` is an independent set in `G`: no edge of `G` has both endpoints in `S`. -/
def IsIndepSet {n : ℕ} (G : Graph n) (S : Finset (Fin n)) : Prop :=
  ∀ e ∈ cliqueEdges S, G e = false

/-- `G` contains an independent set of size `k`. -/
def HasKIndepSet {n : ℕ} (k : ℕ) (G : Graph n) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ IsIndepSet G S

/-- Independence number `α(G)`: maximum cardinality of an independent set in `G`. -/
noncomputable def indepNum {n : ℕ} (G : Graph n) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => IsIndepSet G S)).sup Finset.card

/-- Every independent set `S` has cardinality at most `indepNum G`. -/
theorem card_le_indepNum {n : ℕ} {G : Graph n} {S : Finset (Fin n)} (hS : IsIndepSet G S) :
    S.card ≤ indepNum G := by
  classical
  unfold indepNum
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- There exists an independent set achieving cardinality `indepNum G`. -/
theorem exists_indepSet_card_eq_indepNum {n : ℕ} (G : Graph n) :
    ∃ S : Finset (Fin n), IsIndepSet G S ∧ S.card = indepNum G := by
  classical
  let A : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => IsIndepSet G S)
  have hne : A.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun e he => by simp [cliqueEdges] at he⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image A Finset.card hne
  have hS_ind : IsIndepSet G S := (Finset.mem_filter.mp hS_mem).2
  have hle1 : S.card ≤ indepNum G := card_le_indepNum hS_ind
  have hle2 : indepNum G ≤ S.card := by
    unfold indepNum
    exact Finset.sup_le fun T hT => hS_max T hT
  exact ⟨S, hS_ind, le_antisymm hle1 hle2⟩

/-- `HasKIndepSet k G` holds if and only if `k ≤ indepNum G`. -/
theorem hasKIndepSet_iff_le_indepNum {n k : ℕ} (G : Graph n) :
    HasKIndepSet k G ↔ k ≤ indepNum G := by
  constructor
  · rintro ⟨S, rfl, hS⟩
    exact card_le_indepNum hS
  · intro hk
    obtain ⟨S, hS_ind, hS_card⟩ := exists_indepSet_card_eq_indepNum G
    obtain ⟨T, hTS, hT_card⟩ := Finset.exists_subset_card_eq (hS_card.symm ▸ hk)
    refine ⟨T, hT_card, fun e he => hS_ind e ?_⟩
    rw [mem_cliqueEdges] at he ⊢
    exact ⟨hTS he.1, hTS he.2⟩

/-- Clique–independent-set duality: `HasKClique k G ↔ HasKIndepSet k (compGraph G)`. -/
theorem hasKClique_iff_hasKIndepSet_comp {n k : ℕ} (G : Graph n) :
    HasKClique k G ↔ HasKIndepSet k (compGraph G) := by
  constructor <;> rintro ⟨S, hS, h⟩ <;> refine ⟨S, hS, fun e he => ?_⟩
  · simp [compGraph, h e he]
  · have := h e he; simp [compGraph] at this; exact this

/-- Complement graph probability duality: `erProb p (HasKClique k) = erProb (1 - p) (HasKIndepSet k)`.
-/
theorem erProb_hasKClique_eq_comp {n k : ℕ} (p : ℝ) :
    erProb (n := n) p (HasKClique k) = erProb (n := n) (1 - p) (HasKIndepSet k) := by
  classical
  unfold erProb
  refine Fintype.sum_equiv (compGraphEquiv n) _ _ fun G => ?_
  have hw : weight p G = weight (1 - p) (compGraph G) := by
    unfold weight compGraph
    refine Finset.prod_congr rfl fun e _ => ?_
    cases G e <;> simp
  by_cases h : HasKClique k G
  · simp [compGraphEquiv, h, (hasKClique_iff_hasKIndepSet_comp G).mp h, hw]
  · have h' : ¬HasKIndepSet k (compGraph G) := fun hc =>
      h ((hasKClique_iff_hasKIndepSet_comp G).mpr hc)
    simp [compGraphEquiv, h, h']

/-- Expectation of a real-valued graph observable `X : Graph n → ℝ` under `G(n, p)`. -/
def erExpect {n : ℕ} (p : ℝ) (X : Graph n → ℝ) : ℝ :=
  ∑ G : Graph n, weight p G * X G

/-- Continuity of `p ↦ erProb p E` on `ℝ` (finite polynomial in `p`). -/
theorem continuous_erProb {n : ℕ} (E : Graph n → Prop) :
    Continuous (fun p : ℝ => erProb p E) := by
  classical
  unfold erProb
  refine continuous_finsetSum Finset.univ fun G _ => ?_
  by_cases h : E G
  · simp only [h, ↓reduceIte]
    unfold weight
    refine continuous_finsetProd Finset.univ fun e _ => ?_
    cases G e
    · exact continuous_const.sub continuous_id
    · exact continuous_id
  · simp only [h, ↓reduceIte]
    exact continuous_const

/-- Union of two graphs on the same vertex set (`(G₁ ∪ G₂) e = G₁ e || G₂ e`). -/
def graphUnion {n : ℕ} (G₁ G₂ : Graph n) : Graph n :=
  fun e => G₁ e || G₂ e

/-- Exact union-coupling identity for Erdős–Rényi random graphs:
for `q = p₁ + (1 - p₁) * p₂`, `G₁ ∪ G₂` with independent `G₁ ~ G(n, p₁)` and `G₂ ~ G(n, p₂)` has
exact law `G(n, q)`. -/
theorem erProb_union_coupling {n : ℕ} (p₁ p₂ : ℝ) (E : Graph n → Prop) :
    erProb (p₁ + (1 - p₁) * p₂) E =
      ∑ G₁ : Graph n, ∑ G₂ : Graph n,
        weight p₁ G₁ * weight p₂ G₂ * (by classical exact if E (graphUnion G₁ G₂) then 1 else 0) := by
  classical
  let q : ℝ := p₁ + (1 - p₁) * p₂
  have hfiber : ∀ G : Graph n,
      ∑ G₁ : Graph n, ∑ G₂ : Graph n,
          (if graphUnion G₁ G₂ = G then weight p₁ G₁ * weight p₂ G₂ else 0) = weight q G := by
    intro G
    let ev : (Graph n × Graph n) ≃ (Edge n → Bool × Bool) :=
      { toFun := fun pair e => (pair.1 e, pair.2 e)
        invFun := fun z => (fun e => (z e).1, fun e => (z e).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    have hrew :
        ∑ G₁ : Graph n, ∑ G₂ : Graph n,
            (if graphUnion G₁ G₂ = G then weight p₁ G₁ * weight p₂ G₂ else 0) =
          ∑ z : Edge n → Bool × Bool,
            ∏ e : Edge n,
              if ((z e).1 || (z e).2) = G e then
                (if (z e).1 then p₁ else 1 - p₁) * (if (z e).2 then p₂ else 1 - p₂) else 0 := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv ev _ _ fun ⟨G₁, G₂⟩ => ?_
      have hcond : graphUnion G₁ G₂ = G ↔ ∀ e : Edge n, (G₁ e || G₂ e) = G e := by
        constructor
        · intro h e; exact congrFun h e
        · intro h; funext e; exact h e
      by_cases hc : graphUnion G₁ G₂ = G
      · rw [ite_eq_left hc]
        have hall := hcond.mp hc
        have hprod :
            ∏ e : Edge n,
                (if ((ev (G₁, G₂) e).1 || (ev (G₁, G₂) e).2) = G e then
                  (if (ev (G₁, G₂) e).1 then p₁ else 1 - p₁) *
                    (if (ev (G₁, G₂) e).2 then p₂ else 1 - p₂) else 0) =
              ∏ e : Edge n,
                ((if G₁ e then p₁ else 1 - p₁) * (if G₂ e then p₂ else 1 - p₂)) := by
          refine Finset.prod_congr rfl fun e _ => ?_
          simp only [ev, Equiv.coe_fn_mk]
          rw [ite_eq_left (hall e)]
        rw [hprod, Finset.prod_mul_distrib]
        rfl
      · rw [ite_eq_right hc]
        have hnot : ¬∀ e : Edge n, (G₁ e || G₂ e) = G e := fun hall => hc (hcond.mpr hall)
        push Not at hnot
        obtain ⟨e, he⟩ := hnot
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
        simp only [ev, Equiv.coe_fn_mk]
        rw [ite_eq_right he]
    rw [hrew]
    rw [← Fintype.prod_sum (fun (e : Edge n) (bb : Bool × Bool) =>
      if (bb.1 || bb.2) = G e then
        (if bb.1 then p₁ else 1 - p₁) * (if bb.2 then p₂ else 1 - p₂) else 0)]
    unfold weight
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Fintype.sum_prod_type]
    cases G e <;> simp [q] <;> ring
  symm
  calc
    ∑ G₁ : Graph n, ∑ G₂ : Graph n,
        weight p₁ G₁ * weight p₂ G₂ * (if E (graphUnion G₁ G₂) then 1 else 0)
        = ∑ G₁ : Graph n, ∑ G₂ : Graph n, ∑ G : Graph n,
            if graphUnion G₁ G₂ = G then
              weight p₁ G₁ * weight p₂ G₂ * (if E G then 1 else 0) else 0 := by
          refine Finset.sum_congr rfl fun G₁ _ => Finset.sum_congr rfl fun G₂ _ => ?_
          rw [Finset.sum_eq_single (graphUnion G₁ G₂)]
          · simp
          · intro G _ hG; simp [Ne.symm hG]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ G : Graph n, ∑ G₁ : Graph n, ∑ G₂ : Graph n,
          if graphUnion G₁ G₂ = G then
            weight p₁ G₁ * weight p₂ G₂ * (if E G then 1 else 0) else 0 := by
          trans (∑ G₁ : Graph n, ∑ G : Graph n, ∑ G₂ : Graph n,
            if graphUnion G₁ G₂ = G then
              weight p₁ G₁ * weight p₂ G₂ * (if E G then 1 else 0) else 0)
          · refine Finset.sum_congr rfl fun G₁ _ => Finset.sum_comm
          · exact Finset.sum_comm
    _ = ∑ G : Graph n,
          (∑ G₁ : Graph n, ∑ G₂ : Graph n,
            if graphUnion G₁ G₂ = G then weight p₁ G₁ * weight p₂ G₂ else 0) *
            (if E G then 1 else 0) := by
          refine Finset.sum_congr rfl fun G _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun G₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun G₂ _ => by split_ifs <;> ring
    _ = ∑ G : Graph n, if E G then weight q G else 0 := by
          refine Finset.sum_congr rfl fun G _ => by rw [hfiber G]; split_ifs <;> ring

/-- Monotonicity of `erProb p (HasKIndepSet k)`: increasing edge probability can only decrease the
probability of having a `k`-independent set. -/
theorem erProb_hasKIndepSet_antitone {n k : ℕ} {p₁ p₂ : ℝ}
    (hp₁0 : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (hp₂1 : p₂ ≤ 1) :
    erProb (n := n) p₂ (HasKIndepSet k) ≤ erProb (n := n) p₁ (HasKIndepSet k) := by
  classical
  by_cases h1 : p₁ = 1
  · have h2 : p₂ = 1 := le_antisymm hp₂1 (h1 ▸ h12)
    rw [h1, h2]
  · have h1_lt : p₁ < 1 := lt_of_le_of_ne (h12.trans hp₂1) h1
    let r : ℝ := (p₂ - p₁) / (1 - p₁)
    have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
    have hr1 : r ≤ 1 := by dsimp only [r]; rw [div_le_one (by linarith)]; linarith
    have hq : p₁ + (1 - p₁) * r = p₂ := by
      dsimp only [r]; field_simp [show (1 : ℝ) - p₁ ≠ 0 by linarith]; ring
    rw [← hq, erProb_union_coupling p₁ r (HasKIndepSet k)]
    have hmono : ∀ G₁ G₂ : Graph n,
        (if HasKIndepSet k (graphUnion G₁ G₂) then (1 : ℝ) else 0) ≤
          (if HasKIndepSet k G₁ then (1 : ℝ) else 0) := by
      intro G₁ G₂
      by_cases h : HasKIndepSet k (graphUnion G₁ G₂)
      · obtain ⟨S, hSc, hSi⟩ := h
        have h1_ind : HasKIndepSet k G₁ := ⟨S, hSc, fun e he => by
          have := hSi e he; simp [graphUnion] at this; exact this.1⟩
        rw [ite_eq_left h1_ind]
        split_ifs <;> norm_num
      · split_ifs <;> norm_num
    calc
      ∑ G₁ : Graph n, ∑ G₂ : Graph n,
          weight p₁ G₁ * weight r G₂ * (if HasKIndepSet k (graphUnion G₁ G₂) then 1 else 0)
          ≤ ∑ G₁ : Graph n, ∑ G₂ : Graph n,
              weight p₁ G₁ * weight r G₂ * (if HasKIndepSet k G₁ then 1 else 0) :=
            Finset.sum_le_sum fun G₁ _ => Finset.sum_le_sum fun G₂ _ =>
              mul_le_mul_of_nonneg_left (hmono G₁ G₂)
                (mul_nonneg (weight_nonneg hp₁0 h1_lt.le G₁) (weight_nonneg hr0 hr1 G₂))
      _ = ∑ G₁ : Graph n, (if HasKIndepSet k G₁ then weight p₁ G₁ else 0) *
            ∑ G₂ : Graph n, weight r G₂ := by
            refine Finset.sum_congr rfl fun G₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun G₂ _ => by split_ifs <;> ring
      _ = erProb p₁ (HasKIndepSet k) := by
            simp_rw [sum_weight, mul_one]
            rfl

/-! ## Section 2: Self-Contained Vertex-Exposure Azuma–Hoeffding Concentration -/

/-- Elementary Gaussian MGF bound `(exp t + exp (-t)) / 2 ≤ exp (t² / 2)` for all `t : ℝ`. -/
theorem avg_exp_pos_neg_le_exp_half_sq (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  -- Suffices to prove for `t ≥ 0` by symmetry.
  suffices hnn : ∀ u : ℝ, 0 ≤ u → (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) by
    rcases le_total 0 t with ht | ht
    · exact hnn t ht
    · have h := hnn (-t) (by linarith)
      have hsq : (-t) ^ 2 = t ^ 2 := by ring
      rw [neg_neg, hsq, add_comm] at h
      exact h
  intro u hu
  -- Define `g x = (1 - x) exp x - (1 + x) exp (-x)` and show `g x ≤ 0` for `x ≥ 0`.
  let g : ℝ → ℝ := fun x => (1 - x) * Real.exp x - (1 + x) * Real.exp (-x)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (-x * (Real.exp x - Real.exp (-x))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)
    have h3 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using ((hasDerivAt_id x).fun_neg).exp
    have hprod1 := h1.fun_mul (Real.hasDerivAt_exp x)
    have hprod2 := h2.fun_mul h3
    convert hprod1.fun_sub hprod2 using 1
    ring
  have hg_nonpos : ∀ x : ℝ, 0 ≤ x → g x ≤ 0 := by
    intro x hx
    have hanti : AntitoneOn g (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun y _ => (hg_deriv y).continuousAt.continuousWithinAt)
        (fun y _ => (hg_deriv y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [(hg_deriv y).deriv]
          rw [interior_Ici] at hy
          have hy0 : 0 ≤ y := hy.le
          have hexp : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith)
          nlinarith)
    have h0 : g 0 = 0 := by simp [g]
    exact (hanti (le_refl (0 : ℝ)) hx hx).trans_eq h0
  -- Define `h x = exp (-x² / 2) * ((exp x + exp (-x)) / 2)` and show `h x ≤ 1` for `x ≥ 0`.
  let h : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * ((Real.exp x + Real.exp (-x)) / 2)
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (Real.exp (-(x ^ 2 / 2)) * (g x / 2)) x := by
    intro x
    have hsq : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have h2 := (h1.div_const 2).fun_neg
      convert h2 using 1; ring
    have hexp1 : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
        (Real.exp (-(x ^ 2 / 2)) * (-x)) x := hsq.exp
    have hneg : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa using ((hasDerivAt_id x).fun_neg).exp
    have hsum : HasDerivAt (fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2)
        ((Real.exp x + -Real.exp (-x)) / 2) x :=
      ((Real.hasDerivAt_exp x).fun_add hneg).div_const 2
    convert hexp1.fun_mul hsum using 1
    dsimp only [g]; ring
  have hh_le : h u ≤ 1 := by
    have hanti : AntitoneOn h (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun y _ => (hh_deriv y).continuousAt.continuousWithinAt)
        (fun y _ => (hh_deriv y).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [(hh_deriv y).deriv]
          rw [interior_Ici] at hy
          have hgy : g y ≤ 0 := hg_nonpos y hy.le
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith))
    have h0 : h 0 = 1 := by simp [h]
    exact (hanti (le_refl (0 : ℝ)) hu hu).trans_eq h0
  have hmul := mul_le_mul_of_nonneg_left hh_le (Real.exp_pos (u ^ 2 / 2)).le
  dsimp only [h] at hmul
  rw [← mul_assoc, ← Real.exp_add] at hmul
  simpa using hmul

/-- Discrete Hoeffding's Lemma: any finite zero-mean random variable bounded in `[-1, 1]` satisfies
`𝔼[exp(t Y)] ≤ exp(t² / 2)`. -/
theorem hoeffding_mgf_bound {α : Type*} [Fintype α] (w y : α → ℝ)
    (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1)
    (hy_bd : ∀ a, |y a| ≤ 1) (hy_mean : ∑ a : α, w a * y a = 0) (t : ℝ) :
    ∑ a : α, w a * Real.exp (t * y a) ≤ Real.exp (t ^ 2 / 2) := by
  have hpt : ∀ a : α,
      Real.exp (t * y a) ≤
        ((1 + y a) / 2) * Real.exp t + ((1 - y a) / 2) * Real.exp (-t) := by
    intro a
    have hlo : -1 ≤ y a := (abs_le.mp (hy_bd a)).1
    have hhi : y a ≤ 1 := (abs_le.mp (hy_bd a)).2
    have hconv := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t))
      (by linarith : 0 ≤ (1 + y a) / 2) (by linarith : 0 ≤ (1 - y a) / 2) (by ring)
    simp only [smul_eq_mul] at hconv
    have harg : (1 + y a) / 2 * t + (1 - y a) / 2 * -t = t * y a := by ring
    rwa [harg] at hconv
  calc
    ∑ a : α, w a * Real.exp (t * y a)
        ≤ ∑ a : α, w a * (((1 + y a) / 2) * Real.exp t + ((1 - y a) / 2) * Real.exp (-t)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (hw_nn a)
    _ = ((Real.exp t + Real.exp (-t)) / 2) * (∑ a : α, w a) +
          ((Real.exp t - Real.exp (-t)) / 2) * (∑ a : α, w a * y a) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = (Real.exp t + Real.exp (-t)) / 2 := by rw [hw_sum, hy_mean]; ring
    _ ≤ Real.exp (t ^ 2 / 2) := avg_exp_pos_neg_le_exp_half_sq t

/-- `1`-vertex-Lipschitz graph observable: altering only edges incident to a single vertex `v`
changes `X G` by at most `1`. -/
def VertexLipschitz {n : ℕ} (X : Graph n → ℝ) : Prop :=
  ∀ (v : Fin n) (G G' : Graph n),
    (∀ e : Edge n, e.val.1 ≠ v → e.val.2 ≠ v → G e = G' e) → |X G - X G'| ≤ 1

/-- The independence number `α(G)` is `1`-vertex-Lipschitz. -/
theorem indepNum_vertexLipschitz (n : ℕ) :
    VertexLipschitz (fun G : Graph n => (indepNum G : ℝ)) := by
  intro v G G' hagree
  have hone : ∀ (A B : Graph n),
      (∀ e : Edge n, e.val.1 ≠ v → e.val.2 ≠ v → A e = B e) → indepNum A ≤ indepNum B + 1 := by
    intro A B hab
    obtain ⟨S, hS_ind, hS_card⟩ := exists_indepSet_card_eq_indepNum A
    have hS'_ind : IsIndepSet B (S.erase v) := by
      intro e he
      rw [mem_cliqueEdges] at he
      have h1 : e.val.1 ≠ v := (Finset.mem_erase.mp he.1).1
      have h2 : e.val.2 ≠ v := (Finset.mem_erase.mp he.2).1
      rw [← hab e h1 h2]
      exact hS_ind e ((mem_cliqueEdges _ _).mpr
        ⟨Finset.mem_of_mem_erase he.1, Finset.mem_of_mem_erase he.2⟩)
    have hle := card_le_indepNum hS'_ind
    have hcard : S.card ≤ (S.erase v).card + 1 := by
      by_cases hv : v ∈ S
      · rw [Finset.card_erase_add_one hv]
      · rw [Finset.erase_eq_of_notMem hv]; omega
    omega
  have h1 := hone G G' hagree
  have h2 := hone G' G fun e h1 h2 => (hagree e h1 h2).symm
  rw [abs_le]
  constructor <;> (have h1R : (indepNum G : ℝ) ≤ (indepNum G' : ℝ) + 1 := by exact_mod_cast h1
                   have h2R : (indepNum G' : ℝ) ≤ (indepNum G : ℝ) + 1 := by exact_mod_cast h2
                   linarith)

/-- Edges whose larger endpoint has index `< m` (the vertex-exposure filtration at step `m`). -/
def exposedEdges {n : ℕ} (m : ℕ) : Finset (Edge n) :=
  Finset.univ.filter fun e : Edge n => e.val.2.val < m

/-- Product weight restricted to a subset `S ⊆ Edge n`. -/
def subWeight {n : ℕ} (p : ℝ) (S : Finset (Edge n)) (G : Graph n) : ℝ :=
  ∏ e ∈ S, if G e then p else 1 - p

/-- Splice two graphs along a subset `S ⊆ Edge n`: use `G₁` on `S` and `G₂` outside `S`. -/
def spliceGraph {n : ℕ} (S : Finset (Edge n)) (G₁ G₂ : Graph n) : Graph n :=
  fun e => if e ∈ S then G₁ e else G₂ e

/-- Conditional expectation `M_m(G) = 𝔼[X | G|_{E_m}]` along the vertex-exposure filtration. -/
def condExp {n : ℕ} (p : ℝ) (X : Graph n → ℝ) (m : ℕ) (G : Graph n) : ℝ :=
  ∑ H : (Finset.univ \ exposedEdges m : Finset (Edge n)) → Bool,
    (∏ e : (Finset.univ \ exposedEdges m : Finset (Edge n)), if H e then p else 1 - p) *
      X (fun e => if h : e ∈ exposedEdges m then G e else
        H ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩)

/-- Helper: sum of Bernoulli weights over `S → Bool` equals `1`. -/
private theorem sum_sub_bernoulli {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ H : α → Bool, (∏ e : α, if H e then p else 1 - p) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : α) (b : Bool) => if b then p else 1 - p)]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_bool]; simp

/-- Helper: Bernoulli weight on `S → Bool` is nonnegative for `p ∈ [0, 1]`. -/
private theorem prod_sub_bernoulli_nonneg {α : Type*} [Fintype α] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : α → Bool) :
    0 ≤ ∏ e : α, if H e then p else 1 - p :=
  Finset.prod_nonneg fun e _ => by cases H e <;> simp [hp0, hp1]

/-- Helper: splitting `Graph n` along any `S : Finset (Edge n)` factors `erExpect`. -/
private theorem erExpect_split_finset {n : ℕ} (p : ℝ) (S : Finset (Edge n)) (F : Graph n → ℝ) :
    erExpect p F =
      ∑ A : S → Bool, ∑ B : (Finset.univ \ S : Finset (Edge n)) → Bool,
        (∏ e : S, if A e then p else 1 - p) *
        (∏ e : (Finset.univ \ S : Finset (Edge n)), if B e then p else 1 - p) *
        F (fun e => if h : e ∈ S then A ⟨e, h⟩
          else B ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩) := by
  let eSplit : Graph n ≃ (S → Bool) × ((Finset.univ \ S : Finset (Edge n)) → Bool) :=
    { toFun := fun G => (fun e => G e.1, fun e => G e.1)
      invFun := fun pair e => if h : e ∈ S then pair.1 ⟨e, h⟩
        else pair.2 ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩
      left_inv := fun G => by funext e; by_cases h : e ∈ S <;> simp [h]
      right_inv := fun ⟨A, B⟩ => by
        ext ⟨e, he⟩
        · simp [he]
        · have hn : e ∉ S := (Finset.mem_sdiff.mp he).2
          simp [hn] }
  unfold erExpect
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv eSplit _ _ fun G => ?_
  have hG : (fun e => if h : e ∈ S then (eSplit G).1 ⟨e, h⟩
      else (eSplit G).2 ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩) = G := by
    funext e; by_cases h : e ∈ S <;> simp [eSplit, h]
  rw [hG]
  congr 1
  unfold weight
  dsimp only [eSplit, Equiv.coe_fn_mk]
  have hu : S ∪ (Finset.univ \ S) = (Finset.univ : Finset (Edge n)) := by ext e; simp
  rw [Finset.prod_coe_sort S (fun e => if G e then p else 1 - p),
    Finset.prod_coe_sort (Finset.univ \ S) (fun e => if G e then p else 1 - p),
    ← Finset.prod_union Finset.disjoint_sdiff, hu]

/-- At `m = 0`, `condExp p X 0 G = erExpect p X` (constant). -/
private theorem condExp_zero {n : ℕ} (p : ℝ) (X : Graph n → ℝ) (G : Graph n) :
    condExp p X 0 G = erExpect p X := by
  have he0 : (exposedEdges (n := n) 0) = ∅ := by
    ext e; simp [exposedEdges]
  rw [erExpect_split_finset p (exposedEdges 0) X]
  let A₀ : (exposedEdges (n := n) 0) → Bool := fun _ => false
  rw [Finset.sum_eq_single A₀]
  · unfold condExp
    refine Finset.sum_congr rfl fun H _ => ?_
    have h1 : (∏ e : exposedEdges (n := n) 0, if A₀ e then p else 1 - p) = 1 := by
      apply Finset.prod_eq_one
      intro ⟨e, he⟩ _
      rw [he0] at he; simp at he
    rw [h1, one_mul]
    congr 2
    funext e
    have hn : e ∉ exposedEdges (n := n) 0 := by rw [he0]; simp
    simp [hn]
  · intro A _ hne
    exfalso
    apply hne
    funext ⟨e, he⟩
    rw [he0] at he; simp at he
  · intro h; exact absurd (Finset.mem_univ _) h

/-- At `m = n`, `condExp p X n G = X G`. -/
private theorem condExp_n {n : ℕ} (p : ℝ) (X : Graph n → ℝ) (G : Graph n) :
    condExp p X n G = X G := by
  have hen : (exposedEdges (n := n) n) = Finset.univ := by
    ext e; simp [exposedEdges]
  have hsdiff : (Finset.univ \ exposedEdges (n := n) n) = ∅ := by rw [hen]; simp
  unfold condExp
  let H₀ : (Finset.univ \ exposedEdges (n := n) n : Finset (Edge n)) → Bool := fun _ => false
  rw [Finset.sum_eq_single H₀]
  · have h1 : (∏ e : (Finset.univ \ exposedEdges (n := n) n : Finset (Edge n)),
        if H₀ e then p else 1 - p) = 1 := by
      apply Finset.prod_eq_one
      intro ⟨e, he⟩ _
      rw [hsdiff] at he; simp at he
    rw [h1, one_mul]
    congr 1
    funext e
    have hm : e ∈ exposedEdges (n := n) n := by rw [hen]; exact Finset.mem_univ e
    simp [hm]
  · intro H _ hne
    exfalso
    apply hne
    funext ⟨e, he⟩
    rw [hsdiff] at he; simp at he
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `condExp p X m G` depends only on `G` restricted to `exposedEdges m`. -/
private theorem condExp_congr_exposed {n : ℕ} (p : ℝ) (X : Graph n → ℝ) (m : ℕ)
    {G₁ G₂ : Graph n} (h : ∀ e ∈ exposedEdges m, G₁ e = G₂ e) :
    condExp p X m G₁ = condExp p X m G₂ := by
  unfold condExp
  refine Finset.sum_congr rfl fun H _ => ?_
  congr 2
  funext e
  by_cases he : e ∈ exposedEdges m
  · simp [he, h e he]
  · simp [he]

/-- One-step MGF recursion along the vertex-exposure filtration for a `1`-vertex-Lipschitz
observable `X`. -/
private theorem azuma_step_mgf {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X : Graph n → ℝ} (hlip : VertexLipschitz X) (t : ℝ) {m : ℕ} (hm : m < n) :
    erExpect p (fun G => Real.exp (t * (condExp p X (m + 1) G - erExpect p X))) ≤
      Real.exp (t ^ 2 / 2) *
        erExpect p (fun G => Real.exp (t * (condExp p X m G - erExpect p X))) := by
  let E_m := exposedEdges (n := n) m
  let E_m1 := exposedEdges (n := n) (m + 1)
  let S_m : Finset (Edge n) := Finset.univ.filter fun e : Edge n => e.val.2.val = m
  let R_m : Finset (Edge n) := Finset.univ \ E_m1
  have hsub_E : E_m ⊆ E_m1 := by
    intro e he; simp only [E_m, E_m1, exposedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    omega
  have hdisj_ES : Disjoint E_m S_m := by
    rw [Finset.disjoint_left]
    intro e he hs
    simp only [E_m, S_m, exposedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he hs
    omega
  have hunion_ES : E_m ∪ S_m = E_m1 := by
    ext e
    simp only [Finset.mem_union, E_m, S_m, E_m1, exposedEdges, Finset.mem_filter, Finset.mem_univ,
      true_and]
    omega
  have hdisj_SR : Disjoint S_m R_m := by
    rw [Finset.disjoint_left]
    intro e hs hr
    have h1 : e ∈ E_m1 := hunion_ES ▸ Finset.mem_union_right E_m hs
    exact (Finset.mem_sdiff.mp hr).2 h1
  have hunion_SR : S_m ∪ R_m = Finset.univ \ E_m := by
    ext e
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, R_m, S_m, E_m, E_m1,
      exposedEdges, Finset.mem_filter]
    omega
  -- Equivalence splitting `(univ \ E_m) → Bool` into `(S_m → Bool) × (R_m → Bool)`.
  let eSR : ((Finset.univ \ E_m : Finset (Edge n)) → Bool) ≃ (S_m → Bool) × (R_m → Bool) :=
    { toFun := fun H =>
        (fun e => H ⟨e.1, hunion_SR ▸ Finset.mem_union_left R_m e.2⟩,
         fun e => H ⟨e.1, hunion_SR ▸ Finset.mem_union_right S_m e.2⟩)
      invFun := fun pair e =>
        if h : e.1 ∈ S_m then pair.1 ⟨e.1, h⟩
        else pair.2 ⟨e.1, by
          have he_u : e.1 ∈ S_m ∪ R_m := by rw [hunion_SR]; exact e.2
          rcases Finset.mem_union.mp he_u with hs | hr
          · exact absurd hs h
          · exact hr⟩
      left_inv := fun H => by
        funext ⟨e, he⟩
        by_cases hs : e ∈ S_m <;> simp [hs]
      right_inv := fun ⟨U, V⟩ => by
        ext ⟨e, he⟩
        · simp [he]
        · have hns : e ∉ S_m := Finset.disjoint_right.mp hdisj_SR he
          simp [hns] }
  -- Helper combining `A : E_m → Bool`, `U : S_m → Bool`, `V : R_m → Bool` into a `Graph n`.
  let mkGraph (A : E_m → Bool) (U : S_m → Bool) (V : R_m → Bool) : Graph n :=
    fun e =>
      if h1 : e ∈ E_m then A ⟨e, h1⟩
      else if h2 : e ∈ S_m then U ⟨e, h2⟩
      else V ⟨e, by
        have hnot1 : e ∉ E_m1 := by
          rw [← hunion_ES, Finset.mem_union]; push Not; exact ⟨h1, h2⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, hnot1⟩⟩
  let wA (A : E_m → Bool) : ℝ := ∏ e : E_m, if A e then p else 1 - p
  let wU (U : S_m → Bool) : ℝ := ∏ e : S_m, if U e then p else 1 - p
  let wV (V : R_m → Bool) : ℝ := ∏ e : R_m, if V e then p else 1 - p
  -- Express `condExp p X m` and `condExp p X (m + 1)` on `mkGraph A U V`.
  let M1 (A : E_m → Bool) (U : S_m → Bool) : ℝ :=
    ∑ V : R_m → Bool, wV V * X (mkGraph A U V)
  let M0 (A : E_m → Bool) : ℝ := ∑ U : S_m → Bool, wU U * M1 A U
  have hM1_eq : ∀ A U V, condExp p X (m + 1) (mkGraph A U V) = M1 A U := by
    intro A U V
    unfold condExp
    dsimp only [M1, wV]
    refine Finset.sum_congr rfl fun V' _ => ?_
    congr 2
    funext e
    by_cases he : e ∈ E_m1
    · change (if h : e ∈ E_m1 then mkGraph A U V e else _) = mkGraph A U V' e
      rw [dite_eq_left he]
      have he_u : e ∈ E_m ∪ S_m := by rw [hunion_ES]; exact he
      rcases Finset.mem_union.mp he_u with h1 | h2
      · simp [mkGraph, h1]
      · have h1 : e ∉ E_m := Finset.disjoint_right.mp hdisj_ES h2
        simp [mkGraph, h1, h2]
    · change (if h : e ∈ E_m1 then mkGraph A U V e else _) = mkGraph A U V' e
      rw [dite_eq_right he]
      have h1 : e ∉ E_m := fun h => he (hsub_E h)
      have h2 : e ∉ S_m := fun h => he (hunion_ES ▸ Finset.mem_union_right E_m h)
      simp [mkGraph, h1, h2]
  have hM0_eq : ∀ A U V, condExp p X m (mkGraph A U V) = M0 A := by
    intro A U V
    unfold condExp
    dsimp only [M0, M1, wU, wV]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eSR _ _ fun H => ?_
    have hprod :
        (∏ e : (Finset.univ \ E_m : Finset (Edge n)), if H e then p else 1 - p) =
          (∏ e : S_m, if (eSR H).1 e then p else 1 - p) *
          (∏ e : R_m, if (eSR H).2 e then p else 1 - p) := by
      let H' : Edge n → Bool := fun e =>
        if h : e ∈ Finset.univ \ E_m then H ⟨e, h⟩ else false
      have h1 : (∏ e : (Finset.univ \ E_m : Finset (Edge n)), if H e then p else 1 - p) =
          ∏ e ∈ Finset.univ \ E_m, if H' e then p else 1 - p := by
        rw [← Finset.prod_coe_sort (Finset.univ \ E_m)]
        refine Finset.prod_congr rfl fun e _ => ?_
        have heq : H' e.1 = H e := dite_eq_left e.2
        simp only [heq]
      have h2 : (∏ e : S_m, if (eSR H).1 e then p else 1 - p) =
          ∏ e ∈ S_m, if H' e then p else 1 - p := by
        rw [← Finset.prod_coe_sort S_m]
        refine Finset.prod_congr rfl fun e _ => ?_
        have hm' : e.1 ∈ Finset.univ \ E_m := hunion_SR ▸ Finset.mem_union_left R_m e.2
        have heq : H' e.1 = (eSR H).1 e := dite_eq_left hm'
        simp only [heq]
      have h3 : (∏ e : R_m, if (eSR H).2 e then p else 1 - p) =
          ∏ e ∈ R_m, if H' e then p else 1 - p := by
        rw [← Finset.prod_coe_sort R_m]
        refine Finset.prod_congr rfl fun e _ => ?_
        have hm' : e.1 ∈ Finset.univ \ E_m := hunion_SR ▸ Finset.mem_union_right S_m e.2
        have heq : H' e.1 = (eSR H).2 e := dite_eq_left hm'
        simp only [heq]
      rw [h1, h2, h3, ← hunion_SR, Finset.prod_union hdisj_SR]
    have hG_eq :
        (fun e => if h : e ∈ E_m then mkGraph A U V e
          else H ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩) =
        mkGraph A (eSR H).1 (eSR H).2 := by
      funext e
      by_cases h1 : e ∈ E_m
      · simp [mkGraph, h1]
      · by_cases h2 : e ∈ S_m
        · simp [mkGraph, h1, h2, eSR]
        · simp [mkGraph, h1, h2, eSR]
    rw [hprod, hG_eq, mul_assoc]
  -- Pairwise Lipschitz bound on `M1 A U`: `|M1 A U₁ - M1 A U₂| ≤ 1`, hence `|M1 A U - M0 A| ≤ 1`.
  have hsumV1 : ∑ V : R_m → Bool, wV V = 1 := sum_sub_bernoulli p
  have hsumU1 : ∑ U : S_m → Bool, wU U = 1 := sum_sub_bernoulli p
  have hdiff_bd : ∀ A U, |M1 A U - M0 A| ≤ 1 := by
    intro A U
    have hpair : ∀ U' : S_m → Bool, |M1 A U - M1 A U'| ≤ 1 := by
      intro U'
      dsimp only [M1]
      rw [← Finset.sum_sub_distrib]
      have hstep :
          |∑ V : R_m → Bool, (wV V * X (mkGraph A U V) - wV V * X (mkGraph A U' V))| ≤
            ∑ V : R_m → Bool, wV V := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun V _ => ?_)
        have hwnn : 0 ≤ wV V := prod_sub_bernoulli_nonneg hp0 hp1 V
        have hrew : wV V * X (mkGraph A U V) - wV V * X (mkGraph A U' V) =
            wV V * (X (mkGraph A U V) - X (mkGraph A U' V)) := by ring
        rw [hrew, abs_mul, abs_of_nonneg hwnn]
        have hagree : ∀ e : Edge n, e.val.1 ≠ ⟨m, hm⟩ → e.val.2 ≠ ⟨m, hm⟩ →
            mkGraph A U V e = mkGraph A U' V e := by
          intro e _ h2
          have hns : e ∉ S_m := by
            simp only [S_m, Finset.mem_filter, Finset.mem_univ, true_and]
            intro heq
            exact h2 (Fin.ext heq)
          by_cases h1 : e ∈ E_m <;> simp [mkGraph, h1, hns]
        have hx := hlip ⟨m, hm⟩ (mkGraph A U V) (mkGraph A U' V) hagree
        nlinarith
      exact hstep.trans_eq hsumV1
    have hrew : M1 A U - M0 A = ∑ U' : S_m → Bool, wU U' * (M1 A U - M1 A U') := by
      dsimp only [M0]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsumU1, one_mul]
    rw [hrew]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ U' : S_m → Bool, |wU U' * (M1 A U - M1 A U')|
          ≤ ∑ U' : S_m → Bool, wU U' := by
            refine Finset.sum_le_sum fun U' _ => ?_
            have hw := prod_sub_bernoulli_nonneg hp0 hp1 U'
            rw [abs_mul, abs_of_nonneg hw]
            nlinarith [hpair U']
      _ = 1 := hsumU1
  -- Express both sides of `azuma_step_mgf` via the 3-way split `(A, U, V)`.
  have hsplit3 : ∀ F : Graph n → ℝ,
      erExpect p F =
        ∑ A : E_m → Bool, ∑ U : S_m → Bool, ∑ V : R_m → Bool,
          wA A * (wU U * wV V) * F (mkGraph A U V) := by
    intro F
    rw [erExpect_split_finset p E_m F]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eSR _ _ fun H => ?_
    have hprod :
        (∏ e : (Finset.univ \ E_m : Finset (Edge n)), if H e then p else 1 - p) =
          wU (eSR H).1 * wV (eSR H).2 := by
      dsimp only [wU, wV]
      let H' : Edge n → Bool := fun e =>
        if h : e ∈ Finset.univ \ E_m then H ⟨e, h⟩ else false
      have h1 : (∏ e : (Finset.univ \ E_m : Finset (Edge n)), if H e then p else 1 - p) =
          ∏ e ∈ Finset.univ \ E_m, if H' e then p else 1 - p := by
        rw [← Finset.prod_coe_sort (Finset.univ \ E_m)]
        refine Finset.prod_congr rfl fun e _ => ?_
        have heq : H' e.1 = H e := dite_eq_left e.2
        simp only [heq]
      have h2 : (∏ e : S_m, if (eSR H).1 e then p else 1 - p) =
          ∏ e ∈ S_m, if H' e then p else 1 - p := by
        rw [← Finset.prod_coe_sort S_m]
        refine Finset.prod_congr rfl fun e _ => ?_
        have hm' : e.1 ∈ Finset.univ \ E_m := hunion_SR ▸ Finset.mem_union_left R_m e.2
        have heq : H' e.1 = (eSR H).1 e := dite_eq_left hm'
        simp only [heq]
      have h3 : (∏ e : R_m, if (eSR H).2 e then p else 1 - p) =
          ∏ e ∈ R_m, if H' e then p else 1 - p := by
        rw [← Finset.prod_coe_sort R_m]
        refine Finset.prod_congr rfl fun e _ => ?_
        have hm' : e.1 ∈ Finset.univ \ E_m := hunion_SR ▸ Finset.mem_union_right S_m e.2
        have heq : H' e.1 = (eSR H).2 e := dite_eq_left hm'
        simp only [heq]
      rw [h1, h2, h3, ← hunion_SR, Finset.prod_union hdisj_SR]
    have hG_eq :
        (fun e => if h : e ∈ E_m then A ⟨e, h⟩
          else H ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩) =
        mkGraph A (eSR H).1 (eSR H).2 := by
      funext e
      by_cases h1 : e ∈ E_m
      · simp [mkGraph, h1]
      · by_cases h2 : e ∈ S_m
        · simp [mkGraph, h1, h2, eSR]
        · simp [mkGraph, h1, h2, eSR]
    rw [hprod, hG_eq]
  rw [hsplit3 (fun G => Real.exp (t * (condExp p X (m + 1) G - erExpect p X))),
    hsplit3 (fun G => Real.exp (t * (condExp p X m G - erExpect p X)))]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun A _ => ?_
  -- Factor out `wA A * exp(t * (M0 A - μ))` and sum out `V` (whose weights sum to `1`).
  have hLHS :
      ∑ U : S_m → Bool, ∑ V : R_m → Bool,
          wA A * (wU U * wV V) *
            Real.exp (t * (condExp p X (m + 1) (mkGraph A U V) - erExpect p X)) =
        wA A * Real.exp (t * (M0 A - erExpect p X)) *
          ∑ U : S_m → Bool, wU U * Real.exp (t * (M1 A U - M0 A)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    simp_rw [hM1_eq]
    have hexp_split :
        Real.exp (t * (M1 A U - erExpect p X)) =
          Real.exp (t * (M0 A - erExpect p X)) * Real.exp (t * (M1 A U - M0 A)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [hexp_split]
    have hV :
        ∑ V : R_m → Bool,
            wA A * (wU U * wV V) *
              (Real.exp (t * (M0 A - erExpect p X)) * Real.exp (t * (M1 A U - M0 A))) =
          (∑ V : R_m → Bool, wV V) *
            (wA A * Real.exp (t * (M0 A - erExpect p X)) *
              (wU U * Real.exp (t * (M1 A U - M0 A)))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun V _ => by ring
    rw [hV, hsumV1, one_mul]
  have hRHS :
      Real.exp (t ^ 2 / 2) *
        ∑ U : S_m → Bool, ∑ V : R_m → Bool,
          wA A * (wU U * wV V) *
            Real.exp (t * (condExp p X m (mkGraph A U V) - erExpect p X)) =
        wA A * Real.exp (t * (M0 A - erExpect p X)) * Real.exp (t ^ 2 / 2) := by
    simp_rw [hM0_eq]
    have hUV :
        ∑ U : S_m → Bool, ∑ V : R_m → Bool,
            wA A * (wU U * wV V) * Real.exp (t * (M0 A - erExpect p X)) =
          (∑ U : S_m → Bool, wU U) * (∑ V : R_m → Bool, wV V) *
            (wA A * Real.exp (t * (M0 A - erExpect p X))) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun V _ => by ring
    rw [hUV, hsumU1, hsumV1]
    ring
  rw [hLHS, hRHS]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (prod_sub_bernoulli_nonneg hp0 hp1 A) (Real.exp_pos _).le)
  refine hoeffding_mgf_bound wU (fun U => M1 A U - M0 A)
    (fun U => prod_sub_bernoulli_nonneg hp0 hp1 U) hsumU1 (hdiff_bd A) ?_ t
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsumU1, one_mul]
  dsimp only [M0]
  ring

/-- Global MGF bound for any `1`-vertex-Lipschitz observable `Y : Graph n → ℝ`. -/
private theorem azuma_mgf_bound {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Y : Graph n → ℝ} (hYlip : VertexLipschitz Y) (t : ℝ) :
    erExpect p (fun G => Real.exp (t * (Y G - erExpect p Y))) ≤
      Real.exp ((n : ℝ) * (t ^ 2 / 2)) := by
  have hind : ∀ m : ℕ, m ≤ n →
      erExpect p (fun G => Real.exp (t * (condExp p Y m G - erExpect p Y))) ≤
        Real.exp ((m : ℝ) * (t ^ 2 / 2)) := by
    intro m
    induction m with
    | zero =>
        intro _
        have hrew : ∀ G, condExp p Y 0 G - erExpect p Y = 0 := fun G => by
          rw [condExp_zero, sub_self]
        simp_rw [hrew, mul_zero, Real.exp_zero]
        unfold erExpect
        simp_rw [mul_one]
        rw [sum_weight]
        simp
    | succ m ih =>
        intro hmn
        have h1 := azuma_step_mgf hp0 hp1 hYlip t (m := m) (by omega)
        have h2 := ih (by omega)
        calc
          erExpect p (fun G => Real.exp (t * (condExp p Y (m + 1) G - erExpect p Y)))
              ≤ Real.exp (t ^ 2 / 2) *
                  erExpect p (fun G => Real.exp (t * (condExp p Y m G - erExpect p Y))) := h1
          _ ≤ Real.exp (t ^ 2 / 2) * Real.exp ((m : ℝ) * (t ^ 2 / 2)) :=
                mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
          _ = Real.exp (((m + 1 : ℕ) : ℝ) * (t ^ 2 / 2)) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
  have hfin := hind n le_rfl
  simp_rw [condExp_n] at hfin
  exact hfin

/-- **Vertex-Exposure Azuma–Hoeffding Concentration Inequality (Self-Contained, Finite Induction):**
For any `1`-vertex-Lipschitz graph observable `X : Graph n → ℝ`, `p ∈ [0, 1]`, `1 ≤ n`, and `λ > 0`,
`Pr_{G ~ G(n, p)}[|X G - 𝔼_p[X]| ≥ λ] ≤ 2 * exp(-λ² / (2 n))`. -/
theorem azuma_hoeffding_vertex_exposure {n : ℕ} (hn : 1 ≤ n) {p lam : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam : 0 < lam)
    {X : Graph n → ℝ} (hlip : VertexLipschitz X) :
    erProb p (fun G => lam ≤ |X G - erExpect p X|) ≤
      2 * Real.exp (-(lam ^ 2 / (2 * (n : ℝ)))) := by
  classical
  -- One-sided Chernoff tail for both `+X` and `-X`.
  have hone_side : ∀ (Y : Graph n → ℝ), VertexLipschitz Y →
      erProb p (fun G => lam ≤ Y G - erExpect p Y) ≤ Real.exp (-(lam ^ 2 / (2 * (n : ℝ)))) := by
    intro Y hYlip
    let t : ℝ := lam / (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have ht_pos : 0 < t := div_pos hlam hn_pos
    have hmarkov : Real.exp (t * lam) * erProb p (fun G => lam ≤ Y G - erExpect p Y) ≤
        erExpect p (fun G => Real.exp (t * (Y G - erExpect p Y))) := by
      change Real.exp (t * lam) * (∑ G : Graph n, if lam ≤ Y G - erExpect p Y then weight p G else 0) ≤
        ∑ G : Graph n, weight p G * Real.exp (t * (Y G - erExpect p Y))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun G _ => ?_
      have hw := weight_nonneg hp0 hp1 G
      by_cases hG : lam ≤ Y G - erExpect p Y
      · rw [ite_eq_left hG, mul_comm (Real.exp (t * lam)) (weight p G)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hw
      · rw [ite_eq_right hG, mul_zero]
        exact mul_nonneg hw (Real.exp_pos _).le
    have hbound := hmarkov.trans (azuma_mgf_bound hp0 hp1 hYlip t)
    have hmul := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-(t * lam))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
    have hexp_eq : -(t * lam) + (n : ℝ) * (t ^ 2 / 2) = -(lam ^ 2 / (2 * (n : ℝ))) := by
      dsimp only [t]; field_simp [hn_pos.ne']; ring
    rwa [hexp_eq] at hmul
  have hneg_lip : VertexLipschitz (fun G => -X G) := by
    intro v G G' h
    have := hlip v G G' h
    have hrew : -X G - -X G' = -(X G - X G') := by ring
    rw [hrew, abs_neg]
    exact this
  have hneg_exp : erExpect p (fun G => -X G) = -erExpect p X := by
    unfold erExpect
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  have h1 := hone_side X hlip
  have h2 := hone_side (fun G => -X G) hneg_lip
  have hsub : ∀ G : Graph n, lam ≤ |X G - erExpect p X| →
      (lam ≤ X G - erExpect p X) ∨ (lam ≤ (-X G) - erExpect p (fun H => -X H)) := by
    intro G hG
    rw [hneg_exp]
    rcases le_abs.mp hG with h | h
    · left; exact h
    · right; linarith
  calc
    erProb p (fun G => lam ≤ |X G - erExpect p X|)
        ≤ erProb p (fun G => (lam ≤ X G - erExpect p X) ∨
            (lam ≤ (-X G) - erExpect p (fun H => -X H))) := erProb_mono hp0 hp1 hsub
    _ ≤ erProb p (fun G => lam ≤ X G - erExpect p X) +
          erProb p (fun G => lam ≤ (-X G) - erExpect p (fun H => -X H)) := erProb_or_le hp0 hp1 _ _
    _ ≤ 2 * Real.exp (-(lam ^ 2 / (2 * (n : ℝ)))) := by linarith

/-! ## Section 3: Chebyshev, Isolated Vertices (Lemma 10.2), and Isolated Edges (Lemma 10.1) -/

/-- General finite Chebyshev inequality under `G(n, p)`:
for `t > 0`, `Pr_p[|Z - μ| ≥ t] ≤ (𝔼_p[Z²] - μ²) / t²`, where `μ = 𝔼_p[Z]`. -/
theorem erProb_chebyshev {n : ℕ} {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t)
    (Z : Graph n → ℝ) :
    let μ := erExpect p Z
    erProb p (fun G => t ≤ |Z G - μ|) ≤ (erExpect p (fun G => (Z G) ^ 2) - μ ^ 2) / t ^ 2 := by
  classical
  intro μ
  have hvar : erExpect p (fun G => (Z G - μ) ^ 2) = erExpect p (fun G => (Z G) ^ 2) - μ ^ 2 := by
    unfold erExpect
    have h1 : ∑ G : Graph n, weight p G * (Z G - μ) ^ 2 =
        (∑ G : Graph n, weight p G * (Z G) ^ 2) -
        2 * μ * (∑ G : Graph n, weight p G * Z G) +
        μ ^ 2 * (∑ G : Graph n, weight p G) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun G _ => by ring
    rw [h1, sum_weight]
    dsimp only [μ, erExpect]
    ring
  rw [← hvar, le_div_iff₀ (by positivity)]
  unfold erProb erExpect
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun G _ => ?_
  have hw := weight_nonneg hp0 hp1 G
  by_cases hG : t ≤ |Z G - μ|
  · rw [ite_eq_left hG]
    have hsq : t ^ 2 ≤ (Z G - μ) ^ 2 := by
      rw [← sq_abs (Z G - μ)]
      exact pow_le_pow_left₀ ht.le hG 2
    exact mul_le_mul_of_nonneg_left hsq hw
  · rw [ite_eq_right hG, zero_mul]
    exact mul_nonneg hw (sq_nonneg _)

/-- Set of edges incident to vertex `v`. -/
def incidentEdges {n : ℕ} (v : Fin n) : Finset (Edge n) :=
  Finset.univ.filter fun e : Edge n => e.val.1 = v ∨ e.val.2 = v

/-- Exactly `n - 1` edges are incident to any vertex `v : Fin n` (`1 ≤ n`). -/
theorem card_incidentEdges {n : ℕ} (v : Fin n) : (incidentEdges v).card = n - 1 := by
  have hbij : (incidentEdges v).card = (Finset.univ.erase v : Finset (Fin n)).card := by
    refine Finset.card_bij
      (fun e _ => if e.val.1 = v then e.val.2 else e.val.1) ?_ ?_ ?_
    · intro e he
      have hinc := (Finset.mem_filter.mp he).2
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      rcases hinc with h1 | h2
      · simp only [h1, ↓reduceIte]
        have hlt : v < e.val.2 := by rw [← h1]; exact e.property
        exact (ne_of_lt hlt).symm
      · have hne : e.val.1 ≠ v := by
          intro heq
          have hlt := e.property
          rw [heq, h2] at hlt
          exact lt_irrefl v hlt
        simp only [hne, ↓reduceIte]
        exact hne
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := (Finset.mem_filter.mp he₁).2
      have h2 := (Finset.mem_filter.mp he₂).2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · simp only [h1a, h2a, ↓reduceIte] at heq
        exact Subtype.ext (Prod.ext (h1a.trans h2a.symm) heq)
      · have hne2 : e₂.val.1 ≠ v := by
          intro h; have hlt := e₂.property; rw [h, h2b] at hlt; exact lt_irrefl v hlt
        simp only [h1a, hne2, ↓reduceIte] at heq
        exfalso
        have hlt1 : v < e₁.val.2 := by rw [← h1a]; exact e₁.property
        have hlt2 : e₁.val.2 < v := by rw [heq, ← h2b]; exact e₂.property
        exact lt_asymm hlt1 hlt2
      · have hne1 : e₁.val.1 ≠ v := by
          intro h; have hlt := e₁.property; rw [h, h1b] at hlt; exact lt_irrefl v hlt
        simp only [hne1, h2a, ↓reduceIte] at heq
        exfalso
        have hlt1 : e₁.val.1 < v := by rw [← h1b]; exact e₁.property
        have hlt2 : v < e₁.val.1 := by rw [← h2a]; exact heq.symm ▸ e₂.property
        exact lt_asymm hlt1 hlt2
      · have hne1 : e₁.val.1 ≠ v := by
          intro h; have hlt := e₁.property; rw [h, h1b] at hlt; exact lt_irrefl v hlt
        have hne2 : e₂.val.1 ≠ v := by
          intro h; have hlt := e₂.property; rw [h, h2b] at hlt; exact lt_irrefl v hlt
        simp only [hne1, hne2, ↓reduceIte] at heq
        exact Subtype.ext (Prod.ext heq (h1b.trans h2b.symm))
    · intro u hu
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine ⟨⟨(u, v), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, ?_⟩
        simp [huv]
      · refine ⟨⟨(v, u), hgt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, ?_⟩
        simp
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- For distinct vertices `u ≠ v`, `incidentEdges u ∪ incidentEdges v` has cardinality `2 * n - 3`. -/
theorem card_incidentEdges_union {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (incidentEdges u ∪ incidentEdges v).card = 2 * n - 3 := by
  have hn2 : 2 ≤ n := by
    have : (({u, v} : Finset (Fin n))).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair huv, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hinter : (incidentEdges u ∩ incidentEdges v).card = 1 := by
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have heq : incidentEdges u ∩ incidentEdges v = {⟨(u, v), hlt⟩} := by
        ext e
        simp only [Finset.mem_inter, incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hu, hv⟩
          rcases hu with h1 | h1 <;> rcases hv with h2 | h2
          · exact absurd (h1.symm.trans h2) huv
          · exact Subtype.ext (Prod.ext h1 h2)
          · exfalso; exact lt_asymm hlt (h1 ▸ h2 ▸ e.property)
          · exact absurd (h1.symm.trans h2) huv
        · rintro rfl; exact ⟨Or.inl rfl, Or.inr rfl⟩
      rw [heq, Finset.card_singleton]
    · have heq : incidentEdges u ∩ incidentEdges v = {⟨(v, u), hgt⟩} := by
        ext e
        simp only [Finset.mem_inter, incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hu, hv⟩
          rcases hu with h1 | h1 <;> rcases hv with h2 | h2
          · exact absurd (h1.symm.trans h2) huv
          · exfalso; exact lt_asymm hgt (h1 ▸ h2 ▸ e.property)
          · exact Subtype.ext (Prod.ext h2 h1)
          · exact absurd (h1.symm.trans h2) huv
        · rintro rfl; exact ⟨Or.inr rfl, Or.inl rfl⟩
      rw [heq, Finset.card_singleton]
  have hsum := Finset.card_union_add_card_inter (incidentEdges u) (incidentEdges v)
  rw [card_incidentEdges u, card_incidentEdges v, hinter] at hsum
  omega

/-- Set of isolated vertices in `G`. -/
def isolVerts {n : ℕ} (G : Graph n) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => ∀ e ∈ incidentEdges v, G e = false

/-- Every isolated-vertex set is an independent set of `G`. -/
theorem isIndepSet_isolVerts {n : ℕ} (G : Graph n) : IsIndepSet G (isolVerts G) := by
  intro e he
  have h1 : e.val.1 ∈ isolVerts G := ((mem_cliqueEdges _ _).mp he).1
  have hinc : e ∈ incidentEdges e.val.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
  exact (Finset.mem_filter.mp h1).2 e hinc

/-- Exact first moment of isolated vertices: `𝔼_p[|isolVerts G|] = n * (1 - p)^(n - 1)`. -/
theorem erExpect_isolVerts_eq {n : ℕ} (p : ℝ) :
    erExpect p (fun G : Graph n => ((isolVerts G).card : ℝ)) =
      (n : ℝ) * (1 - p) ^ (n - 1) := by
  unfold erExpect
  have hrew : ∀ G : Graph n,
      weight p G * ((isolVerts G).card : ℝ) =
        ∑ v : Fin n, if ∀ e ∈ incidentEdges v, G e = false then weight p G else 0 := by
    intro G
    unfold isolVerts
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hterm : ∀ v : Fin n,
      (∑ G : Graph n, if ∀ e ∈ incidentEdges v, G e = false then weight p G else 0) =
        (1 - p) ^ (n - 1) := by
    intro v
    have hbridge :
        (∑ G : Graph n, if ∀ e ∈ incidentEdges v, G e = false then weight p G else 0) =
          erProb p (fun G => (∀ e ∈ (∅ : Finset (Edge n)), G e = true) ∧
            ∀ e ∈ incidentEdges v, G e = false) := by
      unfold erProb
      refine Finset.sum_congr rfl fun G _ => ?_
      by_cases hc : ∀ e ∈ incidentEdges v, G e = false
      · rw [ite_eq_left hc, ite_eq_left ⟨fun _ h => by simp at h, hc⟩]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2)]
    rw [hbridge, erProb_term p ∅ (incidentEdges v) (Finset.disjoint_empty_left _)]
    simp [card_incidentEdges]
  simp_rw [hterm]
  simp

/-- Exact second moment of isolated vertices (`2 ≤ n`):
`𝔼_p[|isolVerts G|²] = n * (1 - p)^(n - 1) + n * (n - 1) * (1 - p)^(2 n - 3)`. -/
theorem erExpect_isolVerts_sq_eq {n : ℕ} (hn : 2 ≤ n) (p : ℝ) :
    erExpect p (fun G : Graph n => ((isolVerts G).card : ℝ) ^ 2) =
      (n : ℝ) * (1 - p) ^ (n - 1) + (n : ℝ) * ((n : ℝ) - 1) * (1 - p) ^ (2 * n - 3) := by
  unfold erExpect
  have hrew : ∀ G : Graph n,
      weight p G * ((isolVerts G).card : ℝ) ^ 2 =
        ∑ u : Fin n, ∑ v : Fin n,
          if (∀ e ∈ incidentEdges u, G e = false) ∧ (∀ e ∈ incidentEdges v, G e = false) then
            weight p G else 0 := by
    intro G
    unfold isolVerts
    rw [sq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : ∀ e ∈ incidentEdges u, G e = false
    · by_cases h2 : ∀ e ∈ incidentEdges v, G e = false
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]; norm_num
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]; norm_num
    · by_cases h2 : ∀ e ∈ incidentEdges v, G e = false
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h => h1 h.1)]; norm_num
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h1 h.1)]; norm_num
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hswap :
      (∑ u : Fin n, ∑ G : Graph n, ∑ v : Fin n,
          if (∀ e ∈ incidentEdges u, G e = false) ∧ (∀ e ∈ incidentEdges v, G e = false) then
            weight p G else 0) =
        ∑ u : Fin n, ∑ v : Fin n,
          erProb p (fun G => ∀ e ∈ incidentEdges u ∪ incidentEdges v, G e = false) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold erProb
    refine Finset.sum_congr rfl fun G _ => ?_
    have hiff : ((∀ e ∈ incidentEdges u, G e = false) ∧ (∀ e ∈ incidentEdges v, G e = false)) ↔
        (∀ e ∈ incidentEdges u ∪ incidentEdges v, G e = false) := by
      simp [Finset.mem_union, or_imp, forall_and]
    by_cases h : ∀ e ∈ incidentEdges u ∪ incidentEdges v, G e = false
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hc => h (hiff.mp hc)), ite_eq_right h]
  rw [hswap]
  have hpair : ∀ u v : Fin n,
      erProb p (fun G => ∀ e ∈ incidentEdges u ∪ incidentEdges v, G e = false) =
        if u = v then (1 - p) ^ (n - 1) else (1 - p) ^ (2 * n - 3) := by
    intro u v
    have hc : erProb p (fun G => ∀ e ∈ incidentEdges u ∪ incidentEdges v, G e = false) =
        erProb p (fun G => (∀ e ∈ (∅ : Finset (Edge n)), G e = true) ∧
          ∀ e ∈ incidentEdges u ∪ incidentEdges v, G e = false) :=
      erProb_congr p fun G => by simp
    rw [hc, erProb_term p ∅ (incidentEdges u ∪ incidentEdges v) (Finset.disjoint_empty_left _)]
    simp only [Finset.card_empty, pow_zero, one_mul]
    by_cases huv : u = v
    · subst huv; simp [card_incidentEdges]
    · simp [huv, card_incidentEdges_union huv]
  simp_rw [hpair]
  have hinner : ∀ u : Fin n,
      (∑ v : Fin n, if u = v then (1 - p) ^ (n - 1) else (1 - p) ^ (2 * n - 3)) =
        (1 - p) ^ (n - 1) + ((n : ℝ) - 1) * (1 - p) ^ (2 * n - 3) := by
    intro u
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    simp only [↓reduceIte]
    have hrest :
        ∑ v ∈ Finset.univ.erase u,
            (if u = v then (1 - p) ^ (n - 1) else (1 - p) ^ (2 * n - 3)) =
          ∑ _v ∈ Finset.univ.erase u, (1 - p) ^ (2 * n - 3) :=
      Finset.sum_congr rfl fun v hv => by simp [(Finset.ne_of_mem_erase hv).symm]
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **GMZ23 Lemma 10.2 (Isolated Vertices Concentration in `G(n, d/n)`):**
For `2 ≤ n` and `0 ≤ d ≤ n / 2`, `μ := n * (1 - d / n)^(n - 1)` satisfies
`Pr_{d/n}[|isolVerts G| ≤ μ / 2] ≤ 4 / μ + 8 * d / n` and `μ ≥ n * exp(-2 d)`. -/
theorem gmz23_lemma10_2_isolated_vertices {n : ℕ} (hn : 2 ≤ n) {d : ℝ}
    (hd0 : 0 ≤ d) (hd_le : d ≤ (n : ℝ) / 2) :
    let p : ℝ := d / (n : ℝ)
    let μ : ℝ := (n : ℝ) * (1 - p) ^ (n - 1)
    (n : ℝ) * Real.exp (-2 * d) ≤ μ ∧
    erProb p (fun G : Graph n => ((isolVerts G).card : ℝ) ≤ μ / 2) ≤ 4 / μ + 8 * d / (n : ℝ) := by
  intro p μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp0 : 0 ≤ p := div_nonneg hd0 hn_pos.le
  have hp_half : p ≤ 1 / 2 := by dsimp only [p]; rw [div_le_iff₀ hn_pos]; linarith
  have h1mp_ge : 1 / 2 ≤ 1 - p := by linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  -- Elementary inequality `exp(-2x) ≤ 1 - x` for `0 ≤ x ≤ 1/2`.
  have hexp_bound : Real.exp (-2 * p) ≤ 1 - p := by
    have hinv : (1 - p)⁻¹ ≤ Real.exp (2 * p) := by
      have h1 : (1 - p)⁻¹ ≤ 1 + 2 * p := by
        rw [inv_le_iff_one_le_mul₀ h1mp_pos]; nlinarith
      exact h1.trans (by linarith [Real.add_one_le_exp (2 * p)])
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv (Real.exp_pos (-2 * p)).le) h1mp_pos.le
    rw [mul_assoc, inv_mul_cancel₀ h1mp_pos.ne', mul_one, ← Real.exp_add] at hmul
    have hzero : -2 * p + 2 * p = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul] at hmul
    exact hmul
  have hμ_ge : (n : ℝ) * Real.exp (-2 * d) ≤ μ := by
    dsimp only [μ]
    refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
    have h1 : Real.exp (-2 * d) ≤ Real.exp (-2 * p * ((n - 1 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      dsimp only [p]
      have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hrew : -2 * (d / (n : ℝ)) * ((n - 1 : ℕ) : ℝ) = -2 * d * (((n - 1 : ℕ) : ℝ) / (n : ℝ)) := by
        ring
      rw [hrew]
      have hfrac : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hsub
      nlinarith
    have h2 : Real.exp (-2 * p * ((n - 1 : ℕ) : ℝ)) = (Real.exp (-2 * p)) ^ (n - 1) := by
      rw [mul_comm, Real.exp_nat_mul]
    exact h1.trans (h2.symm ▸ pow_le_pow_left₀ (Real.exp_pos _).le hexp_bound (n - 1))
  refine ⟨hμ_ge, ?_⟩
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  -- Bound variance `𝔼[Z²] - μ² ≤ μ + (2 d / n) * μ²`.
  have hvar : erExpect p (fun G : Graph n => ((isolVerts G).card : ℝ) ^ 2) - μ ^ 2 ≤
      μ + (2 * d / (n : ℝ)) * μ ^ 2 := by
    rw [erExpect_isolVerts_sq_eq hn p]
    have hpow : (1 - p) ^ (2 * n - 3) * (1 - p) = (1 - p) ^ (2 * (n - 1)) := by
      rw [← pow_succ]; congr 1; omega
    have hpow_le : (1 - p) ^ (2 * n - 3) ≤ 2 * ((1 - p) ^ (n - 1)) ^ 2 := by
      have : (1 - p) ^ (2 * n - 3) * (1 - p) = ((1 - p) ^ (n - 1)) ^ 2 := by
        rw [hpow, mul_comm 2 (n - 1), pow_mul]
      nlinarith
    have hrew :
        (n : ℝ) * ((n : ℝ) - 1) * (1 - p) ^ (2 * n - 3) - μ ^ 2 =
          (n : ℝ) * (1 - p) ^ (2 * n - 3) * ((n : ℝ) * p - 1) := by
      dsimp only [μ]
      have : ((n : ℝ) * (1 - p) ^ (n - 1)) ^ 2 = (n : ℝ) ^ 2 * ((1 - p) ^ (2 * n - 3) * (1 - p)) := by
        rw [hpow, mul_pow, mul_comm 2 (n - 1), pow_mul]
      rw [this]; ring
    have hnp : (n : ℝ) * p = d := by dsimp only [p]; field_simp [hn_pos.ne']
    have hterm : (n : ℝ) * (1 - p) ^ (2 * n - 3) * ((n : ℝ) * p - 1) ≤
        (2 * d / (n : ℝ)) * μ ^ 2 := by
      rw [hnp]
      have h1 : (n : ℝ) * (1 - p) ^ (2 * n - 3) * (d - 1) ≤
          (n : ℝ) * (1 - p) ^ (2 * n - 3) * d := by
        have : 0 ≤ (n : ℝ) * (1 - p) ^ (2 * n - 3) := by positivity
        nlinarith
      have h2 : (n : ℝ) * (1 - p) ^ (2 * n - 3) * d ≤
          (n : ℝ) * (2 * ((1 - p) ^ (n - 1)) ^ 2) * d := by
        have hnd : 0 ≤ (n : ℝ) * d := by positivity
        nlinarith
      have h3 : (n : ℝ) * (2 * ((1 - p) ^ (n - 1)) ^ 2) * d = (2 * d / (n : ℝ)) * μ ^ 2 := by
        dsimp only [μ]; field_simp [hn_pos.ne']
      linarith
    dsimp only [μ] at hrew ⊢
    linarith
  have hmu_eq : erExpect p (fun H : Graph n => ((isolVerts H).card : ℝ)) = μ :=
    erExpect_isolVerts_eq p
  have hsub : ∀ G : Graph n, ((isolVerts G).card : ℝ) ≤ μ / 2 →
      μ / 2 ≤ |((isolVerts G).card : ℝ) - μ| := by
    intro G hG
    exact le_trans (by linarith) (neg_le_abs _)
  have hcheb := erProb_chebyshev hp0 (hp_half.trans (by norm_num)) (t := μ / 2) (by linarith)
    (fun G : Graph n => ((isolVerts G).card : ℝ))
  dsimp only at hcheb
  rw [hmu_eq] at hcheb
  calc
    erProb p (fun G => ((isolVerts G).card : ℝ) ≤ μ / 2)
        ≤ erProb p (fun G => μ / 2 ≤ |((isolVerts G).card : ℝ) - μ|) :=
          erProb_mono hp0 (hp_half.trans (by norm_num)) hsub
    _ ≤ (erExpect p (fun G => ((isolVerts G).card : ℝ) ^ 2) - μ ^ 2) / (μ / 2) ^ 2 := hcheb
    _ ≤ (μ + (2 * d / (n : ℝ)) * μ ^ 2) / (μ / 2) ^ 2 :=
          div_le_div_of_nonneg_right hvar (by positivity)
    _ = 4 / μ + 8 * d / (n : ℝ) := by field_simp [hμ_pos.ne', hn_pos.ne']; ring

/-- Edges strictly adjacent to edge `e` (sharing an endpoint with `e`, excluding `e` itself). -/
def adjEdges {n : ℕ} (e : Edge n) : Finset (Edge n) :=
  (incidentEdges e.val.1 ∪ incidentEdges e.val.2).erase e

/-- Every edge `e` in `K_n` (`2 ≤ n`) has exactly `2 * n - 4` adjacent edges. -/
theorem card_adjEdges {n : ℕ} (e : Edge n) : (adjEdges e).card = 2 * n - 4 := by
  have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property
  have hmem : e ∈ incidentEdges e.val.1 ∪ incidentEdges e.val.2 :=
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
  unfold adjEdges
  rw [Finset.card_erase_of_mem hmem, card_incidentEdges_union hne]
  omega

/-- Predicate that `e` is an isolated edge in `G`: `G e = true` and no adjacent edge is present. -/
def isIsolEdge {n : ℕ} (G : Graph n) (e : Edge n) : Prop :=
  G e = true ∧ ∀ e' ∈ adjEdges e, G e' = false

/-- Set of isolated edges (isolated matching edges) in `G`. -/
noncomputable def isolEdges {n : ℕ} (G : Graph n) : Finset (Edge n) := by
  classical
  exact Finset.univ.filter fun e : Edge n => isIsolEdge G e

/-- Distinct isolated edges in `G` are vertex-disjoint. -/
theorem isolEdges_vertex_disjoint {n : ℕ} {G : Graph n} {e₁ e₂ : Edge n}
    (h₁ : e₁ ∈ isolEdges G) (h₂ : e₂ ∈ isolEdges G) (hne : e₁ ≠ e₂) :
    e₁.val.1 ≠ e₂.val.1 ∧ e₁.val.1 ≠ e₂.val.2 ∧ e₁.val.2 ≠ e₂.val.1 ∧ e₁.val.2 ≠ e₂.val.2 := by
  classical
  have hi₁ : isIsolEdge G e₁ := (Finset.mem_filter.mp h₁).2
  have hi₂ : isIsolEdge G e₂ := (Finset.mem_filter.mp h₂).2
  have hnot_adj : e₂ ∉ adjEdges e₁ := fun hadj => by
    have hf := hi₁.2 e₂ hadj
    rw [hi₂.1] at hf
    exact Bool.noConfusion hf
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> apply hnot_adj <;>
    exact Finset.mem_erase.mpr ⟨hne.symm, by
      simp only [Finset.mem_union, incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto⟩

/-- Exact first moment of isolated edges (GMZ23 Lemma 10.1 with `[GMZ23-E1]` factor-2 & exponent
fix): `𝔼_p[|isolEdges G|] = C(n, 2) * p * (1 - p)^(2 n - 4)`. -/
theorem erExpect_isolEdges_eq {n : ℕ} (p : ℝ) :
    erExpect p (fun G : Graph n => ((isolEdges G).card : ℝ)) =
      (n.choose 2 : ℝ) * p * (1 - p) ^ (2 * n - 4) := by
  classical
  unfold erExpect
  have hrew : ∀ G : Graph n,
      weight p G * ((isolEdges G).card : ℝ) =
        ∑ e : Edge n, if isIsolEdge G e then weight p G else 0 := by
    intro G
    unfold isolEdges
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hterm : ∀ e : Edge n,
      (∑ G : Graph n, if isIsolEdge G e then weight p G else 0) = p * (1 - p) ^ (2 * n - 4) := by
    intro e
    have hdisj : Disjoint ({e} : Finset (Edge n)) (adjEdges e) := by
      simp [adjEdges]
    have hbridge : (∑ G : Graph n, if isIsolEdge G e then weight p G else 0) =
        erProb p (fun G => (∀ e' ∈ ({e} : Finset (Edge n)), G e' = true) ∧
          ∀ e' ∈ adjEdges e, G e' = false) := by
      unfold erProb
      refine Finset.sum_congr rfl fun G _ => ?_
      have hiff : isIsolEdge G e ↔
          (∀ e' ∈ ({e} : Finset (Edge n)), G e' = true) ∧ ∀ e' ∈ adjEdges e, G e' = false := by
        simp [isIsolEdge]
      by_cases hc : isIsolEdge G e
      · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))]
    rw [hbridge, erProb_term p {e} (adjEdges e) hdisj]
    simp [card_adjEdges]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_edge, nsmul_eq_mul, mul_assoc]

/-- Two edges are vertex-disjoint if they share no endpoints. -/
def EdgeDisjoint {n : ℕ} (e₁ e₂ : Edge n) : Prop :=
  e₁.val.1 ≠ e₂.val.1 ∧ e₁.val.1 ≠ e₂.val.2 ∧ e₁.val.2 ≠ e₂.val.1 ∧ e₁.val.2 ≠ e₂.val.2

instance {n : ℕ} (e₁ e₂ : Edge n) : Decidable (EdgeDisjoint e₁ e₂) := by
  unfold EdgeDisjoint; infer_instance

/-- For vertex-disjoint edges `e₁, e₂`, `adjEdges e₁ ∪ adjEdges e₂` has cardinality `4 * n - 12`. -/
private theorem card_adjEdges_union_disjoint {n : ℕ} {e₁ e₂ : Edge n}
    (hdisj : EdgeDisjoint e₁ e₂) :
    (adjEdges e₁ ∪ adjEdges e₂).card = 4 * n - 12 := by
  have h4 : 4 ≤ n := by
    let S : Finset (Fin n) := {e₁.val.1, e₁.val.2, e₂.val.1, e₂.val.2}
    have hle : S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    have hne1 : e₁.val.1 ≠ e₁.val.2 := ne_of_lt e₁.property
    have hne2 : e₂.val.1 ≠ e₂.val.2 := ne_of_lt e₂.property
    have hc : S.card = 4 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hne2]
      · simp [hdisj.2.2.1, hdisj.2.2.2]
      · simp [hne1, hdisj.1, hdisj.2.1]
    rw [hc, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  -- Biject `P := {e₁.1, e₁.2} ×ˢ {e₂.1, e₂.2}` onto `adjEdges e₁ ∩ adjEdges e₂` via unordered edge.
  let P : Finset (Fin n × Fin n) := ({e₁.val.1, e₁.val.2} : Finset (Fin n)) ×ˢ {e₂.val.1, e₂.val.2}
  have hP_card : P.card = 4 := by
    dsimp only [P]
    rw [Finset.card_product, Finset.card_pair (ne_of_lt e₁.property),
      Finset.card_pair (ne_of_lt e₂.property)]
  have hP_ne : ∀ p ∈ P, p.1 ≠ p.2 := by
    rintro ⟨a, b⟩ hab
    simp only [P, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hab
    rcases hab.1 with rfl | rfl <;> rcases hab.2 with rfl | rfl
    · exact hdisj.1
    · exact hdisj.2.1
    · exact hdisj.2.2.1
    · exact hdisj.2.2.2
  let mkCross (p : Fin n × Fin n) (hp : p ∈ P) : Edge n :=
    if h : p.1 < p.2 then ⟨(p.1, p.2), h⟩
    else ⟨(p.2, p.1), lt_of_le_of_ne (le_of_not_gt h) (hP_ne p hp).symm⟩
  have hcross_card : (adjEdges e₁ ∩ adjEdges e₂).card = 4 := by
    rw [← hP_card]
    symm
    refine Finset.card_bij mkCross ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      have hne := hP_ne (a, b) hab
      simp only [P, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hab
      dsimp only [mkCross]
      split_ifs with hlt
      · refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_, ?_⟩, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
        · intro heq; have h2 : b = e₁.val.2 := congrArg (fun z : Edge n => z.val.2) heq
          rcases hab.2 with rfl | rfl
          · exact hdisj.2.2.1 h2.symm
          · exact hdisj.2.2.2 h2.symm
        · rcases hab.1 with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
        · intro heq; have h1 : a = e₂.val.1 := congrArg (fun z : Edge n => z.val.1) heq
          rcases hab.1 with rfl | rfl
          · exact hdisj.1 h1
          · exact hdisj.2.2.1 h1
        · rcases hab.2 with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩)
      · refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_, ?_⟩, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
        · intro heq; have h1 : b = e₁.val.1 := congrArg (fun z : Edge n => z.val.1) heq
          rcases hab.2 with rfl | rfl
          · exact hdisj.1 h1.symm
          · exact hdisj.2.1 h1.symm
        · rcases hab.1 with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩)
        · intro heq; have h2 : a = e₂.val.2 := congrArg (fun z : Edge n => z.val.2) heq
          rcases hab.1 with rfl | rfl
          · exact hdisj.2.1 h2
          · exact hdisj.2.2.2 h2
        · rcases hab.2 with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      have hmem1 : (a₁ = e₁.val.1 ∨ a₁ = e₁.val.2) ∧ (b₁ = e₂.val.1 ∨ b₁ = e₂.val.2) := by
        simpa [P] using h₁
      have hmem2 : (a₂ = e₁.val.1 ∨ a₂ = e₁.val.2) ∧ (b₂ = e₂.val.1 ∨ b₂ = e₂.val.2) := by
        simpa [P] using h₂
      have hcross_ne : ∀ x y, (x = e₁.val.1 ∨ x = e₁.val.2) → (y = e₂.val.1 ∨ y = e₂.val.2) → x ≠ y := by
        rintro x y (rfl | rfl) (rfl | rfl)
        · exact hdisj.1
        · exact hdisj.2.1
        · exact hdisj.2.2.1
        · exact hdisj.2.2.2
      dsimp only [mkCross] at heq
      split_ifs at heq with hlt1 hlt2 hlt2
      · exact Prod.ext (congrArg (fun z : Edge n => z.val.1) heq)
          (congrArg (fun z : Edge n => z.val.2) heq)
      · exfalso
        exact hcross_ne a₁ b₂ hmem1.1 hmem2.2 (congrArg (fun z : Edge n => z.val.1) heq)
      · exfalso
        exact hcross_ne a₂ b₁ hmem2.1 hmem1.2 (congrArg (fun z : Edge n => z.val.1) heq).symm
      · exact Prod.ext (congrArg (fun z : Edge n => z.val.2) heq)
          (congrArg (fun z : Edge n => z.val.1) heq)
    · intro e he
      have hi1 := Finset.mem_union.mp (Finset.mem_erase.mp (Finset.mem_inter.mp he).1).2
      have hi2 := Finset.mem_union.mp (Finset.mem_erase.mp (Finset.mem_inter.mp he).2).2
      simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      have hdisj_pt : ∀ v, (v = e₁.val.1 ∨ v = e₁.val.2) → (v = e₂.val.1 ∨ v = e₂.val.2) → False := by
        rintro v (rfl | rfl) (h | h)
        · exact hdisj.1 h
        · exact hdisj.2.1 h
        · exact hdisj.2.2.1 h
        · exact hdisj.2.2.2 h
      have h1 : (e.val.1 = e₁.val.1 ∨ e.val.1 = e₁.val.2) ∨ (e.val.2 = e₁.val.1 ∨ e.val.2 = e₁.val.2) := by
        tauto
      have h2 : (e.val.1 = e₂.val.1 ∨ e.val.1 = e₂.val.2) ∨ (e.val.2 = e₂.val.1 ∨ e.val.2 = e₂.val.2) := by
        tauto
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact absurd h2a (hdisj_pt e.val.1 h1a)
      · have hmemP : (e.val.1, e.val.2) ∈ P := by simp [P, h1a, h2b]
        refine ⟨(e.val.1, e.val.2), hmemP, ?_⟩
        dsimp only [mkCross]; rw [dite_eq_left e.property]
      · have hmemP : (e.val.2, e.val.1) ∈ P := by simp [P, h1b, h2a]
        refine ⟨(e.val.2, e.val.1), hmemP, ?_⟩
        dsimp only [mkCross]; rw [dite_eq_right (not_lt_of_gt e.property)]
      · exact absurd h2b (hdisj_pt e.val.2 h1b)
  have hsum := Finset.card_union_add_card_inter (adjEdges e₁) (adjEdges e₂)
  rw [card_adjEdges e₁, card_adjEdges e₂, hcross_card] at hsum
  omega

/-- Number of edges vertex-disjoint from a fixed edge `e₁` is `(n - 2).choose 2`. -/
private theorem card_disjoint_edges {n : ℕ} (e₁ : Edge n) :
    (Finset.univ.filter fun e₂ : Edge n => EdgeDisjoint e₁ e₂).card = (n - 2).choose 2 := by
  let S : Finset (Fin n) := Finset.univ \ {e₁.val.1, e₁.val.2}
  have hS_card : S.card = n - 2 := by
    dsimp only [S]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair (ne_of_lt e₁.property)]
  have heq : (Finset.univ.filter fun e₂ : Edge n => EdgeDisjoint e₁ e₂) = cliqueEdges S := by
    ext e₂
    rw [Finset.mem_filter, mem_cliqueEdges]
    simp only [Finset.mem_univ, true_and, S, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, not_or, EdgeDisjoint]
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨Ne.symm a, Ne.symm c⟩, ⟨Ne.symm b, Ne.symm d⟩⟩,
      fun ⟨⟨a, c⟩, ⟨b, d⟩⟩ => ⟨Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d⟩⟩
  rw [heq, card_cliqueEdges, hS_card]

/-- Exact second moment of isolated edges (`4 ≤ n`, with `[GMZ23-E1]` binomial & exponent fix):
`𝔼_p[|isolEdges G|²] = C(n, 2) p (1 - p)^(2 n - 4) + C(n, 2) C(n - 2, 2) p² (1 - p)^(4 n - 12)`. -/
theorem erExpect_isolEdges_sq_eq {n : ℕ} (hn : 4 ≤ n) (p : ℝ) :
    erExpect p (fun G : Graph n => ((isolEdges G).card : ℝ) ^ 2) =
      (n.choose 2 : ℝ) * p * (1 - p) ^ (2 * n - 4) +
      (n.choose 2 : ℝ) * ((n - 2).choose 2 : ℝ) * p ^ 2 * (1 - p) ^ (4 * n - 12) := by
  classical
  unfold erExpect
  have hrew : ∀ G : Graph n,
      weight p G * ((isolEdges G).card : ℝ) ^ 2 =
        ∑ e₁ : Edge n, ∑ e₂ : Edge n,
          if isIsolEdge G e₁ ∧ isIsolEdge G e₂ then weight p G else 0 := by
    intro G
    unfold isolEdges
    rw [sq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    by_cases h1 : isIsolEdge G e₁ <;> by_cases h2 : isIsolEdge G e₂ <;> simp [h1, h2]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  have hswap :
      (∑ e₁ : Edge n, ∑ G : Graph n, ∑ e₂ : Edge n,
          if isIsolEdge G e₁ ∧ isIsolEdge G e₂ then weight p G else 0) =
        ∑ e₁ : Edge n, ∑ e₂ : Edge n,
          erProb p (fun G => isIsolEdge G e₁ ∧ isIsolEdge G e₂) := by
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    unfold erProb
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases hc : isIsolEdge G e₁ ∧ isIsolEdge G e₂ <;> simp [hc]
  rw [hswap]
  have hpair : ∀ e₁ e₂ : Edge n,
      erProb p (fun G => isIsolEdge G e₁ ∧ isIsolEdge G e₂) =
        if e₁ = e₂ then p * (1 - p) ^ (2 * n - 4)
        else if EdgeDisjoint e₁ e₂ then p ^ 2 * (1 - p) ^ (4 * n - 12)
        else 0 := by
    intro e₁ e₂
    by_cases heq : e₁ = e₂
    · subst heq
      rw [ite_eq_left rfl]
      have hdisj : Disjoint ({e₁} : Finset (Edge n)) (adjEdges e₁) := by simp [adjEdges]
      have hcongr : erProb p (fun G => isIsolEdge G e₁ ∧ isIsolEdge G e₁) =
          erProb p (fun G => (∀ e ∈ ({e₁} : Finset (Edge n)), G e = true) ∧
            ∀ e ∈ adjEdges e₁, G e = false) := by
        refine erProb_congr p fun G => ?_
        simp [isIsolEdge]
      rw [hcongr, erProb_term p {e₁} (adjEdges e₁) hdisj]
      simp [card_adjEdges]
    · rw [ite_eq_right heq]
      by_cases hd : EdgeDisjoint e₁ e₂
      · rw [ite_eq_left hd]
        have hdisj : Disjoint ({e₁, e₂} : Finset (Edge n)) (adjEdges e₁ ∪ adjEdges e₂) := by
          rw [Finset.disjoint_left]
          intro e he hadj
          rcases Finset.mem_insert.mp he with rfl | he'
          · rcases Finset.mem_union.mp hadj with h1 | h2
            · exact (Finset.mem_erase.mp h1).1 rfl
            · have hi := Finset.mem_union.mp (Finset.mem_erase.mp h2).2
              simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              rcases hi with (h | h) | (h | h)
              · exact hd.1 h
              · exact hd.2.2.1 h
              · exact hd.2.1 h
              · exact hd.2.2.2 h
          · rw [Finset.mem_singleton] at he'; subst he'
            rcases Finset.mem_union.mp hadj with h1 | h2
            · have hi := Finset.mem_union.mp (Finset.mem_erase.mp h1).2
              simp only [incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              rcases hi with (h | h) | (h | h)
              · exact hd.1 h.symm
              · exact hd.2.1 h.symm
              · exact hd.2.2.1 h.symm
              · exact hd.2.2.2 h.symm
            · exact (Finset.mem_erase.mp h2).1 rfl
        have h := erProb_term p {e₁, e₂} (adjEdges e₁ ∪ adjEdges e₂) hdisj
        rw [Finset.card_pair heq, card_adjEdges_union_disjoint hd] at h
        have hcongr : erProb p (fun G => isIsolEdge G e₁ ∧ isIsolEdge G e₂) =
            erProb p (fun G => (∀ e ∈ ({e₁, e₂} : Finset (Edge n)), G e = true) ∧
              ∀ e ∈ adjEdges e₁ ∪ adjEdges e₂, G e = false) := by
          refine erProb_congr p fun G => ?_
          simp [isIsolEdge, Finset.mem_union, or_imp, forall_and]
          tauto
        rw [hcongr]; exact h
      · rw [ite_eq_right hd]
        have hzero : ∀ G : Graph n, ¬(isIsolEdge G e₁ ∧ isIsolEdge G e₂) := by
          rintro G ⟨h1, h2⟩
          exact hd (isolEdges_vertex_disjoint
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩) heq)
        unfold erProb
        exact Finset.sum_eq_zero fun G _ => ite_eq_right (hzero G)
  simp_rw [hpair]
  have hinner : ∀ e₁ : Edge n,
      (∑ e₂ : Edge n,
          if e₁ = e₂ then p * (1 - p) ^ (2 * n - 4)
          else if EdgeDisjoint e₁ e₂ then p ^ 2 * (1 - p) ^ (4 * n - 12)
          else 0) =
        p * (1 - p) ^ (2 * n - 4) +
          ((n - 2).choose 2 : ℝ) * (p ^ 2 * (1 - p) ^ (4 * n - 12)) := by
    intro e₁
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₁)]
    simp only [↓reduceIte]
    congr 1
    have hrest :
        ∑ e₂ ∈ Finset.univ.erase e₁,
            (if e₁ = e₂ then p * (1 - p) ^ (2 * n - 4)
             else if EdgeDisjoint e₁ e₂ then p ^ 2 * (1 - p) ^ (4 * n - 12) else 0) =
          ∑ e₂ ∈ Finset.univ.filter (fun e₂ : Edge n => EdgeDisjoint e₁ e₂),
            p ^ 2 * (1 - p) ^ (4 * n - 12) := by
      have hfilt : (Finset.univ.erase e₁).filter (fun e₂ : Edge n => EdgeDisjoint e₁ e₂) =
          Finset.univ.filter (fun e₂ : Edge n => EdgeDisjoint e₁ e₂) := by
        ext e₂
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h => h.2, fun hd => ⟨fun h => hd.1 (h ▸ rfl), hd⟩⟩
      trans (∑ e₂ ∈ Finset.univ.erase e₁,
          if EdgeDisjoint e₁ e₂ then p ^ 2 * (1 - p) ^ (4 * n - 12) else 0)
      · refine Finset.sum_congr rfl fun e₂ he₂ => by simp [(Finset.ne_of_mem_erase he₂).symm]
      · rw [← Finset.sum_filter, hfilt]
    rw [hrest, Finset.sum_const, nsmul_eq_mul]
    have hcd := card_disjoint_edges e₁
    have hcd' : (Finset.univ.filter fun e₂ : Edge n => EdgeDisjoint e₁ e₂).card = (n - 2).choose 2 := by
      convert hcd using 2
    rw [hcd']
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, card_edge, nsmul_eq_mul]
  have _ := hn
  ring

/-- **GMZ23 Lemma 10.1 (`[GMZ23-E1]` Corrected Isolated-Edge Concentration):**
For `4 ≤ n` and `0 < p ≤ 1 / 2`, setting `μ := C(n, 2) * p * (1 - p)^(2 n - 4)`,
`Pr_p[|isolEdges G| ≤ μ / 2] ≤ 4 / μ + 256 * p`. -/
theorem gmz23_lemma10_1_isolated_edges {n : ℕ} (hn : 4 ≤ n) {p : ℝ}
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) :
    let μ := (n.choose 2 : ℝ) * p * (1 - p) ^ (2 * n - 4)
    erProb p (fun G : Graph n => ((isolEdges G).card : ℝ) ≤ μ / 2) ≤ 4 / μ + 256 * p := by
  intro μ
  have h1mp_ge : 1 / 2 ≤ 1 - p := by linarith
  have h1mp_pos : 0 < 1 - p := by linarith
  have hc2_pos : 0 < n.choose 2 := Nat.choose_pos (by omega)
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hvar : erExpect p (fun G : Graph n => ((isolEdges G).card : ℝ) ^ 2) - μ ^ 2 ≤
      μ + 64 * p * μ ^ 2 := by
    rw [erExpect_isolEdges_sq_eq hn p]
    have hc_le : ((n - 2).choose 2 : ℝ) ≤ (n.choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le n 2)
    have hpow : (1 - p) ^ (4 * n - 12) * (1 - p) ^ 4 = ((1 - p) ^ (2 * n - 4)) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    have hbern : 1 - 4 * p ≤ (1 - p) ^ 4 := by
      have h := one_add_mul_le_pow (a := -p) (by linarith) 4
      have heq : 1 + -p = 1 - p := by ring
      rw [heq] at h; norm_num at h; linarith
    have hpow4_ge : (1 / 16 : ℝ) ≤ (1 - p) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) h1mp_ge 4
      norm_num at this; exact this
    have hratio : (1 - p) ^ (4 * n - 12) - ((1 - p) ^ (2 * n - 4)) ^ 2 ≤
        64 * p * ((1 - p) ^ (2 * n - 4)) ^ 2 := by
      have hdiff : ((1 - p) ^ (4 * n - 12) - ((1 - p) ^ (2 * n - 4)) ^ 2) * (1 - p) ^ 4 =
          ((1 - p) ^ (2 * n - 4)) ^ 2 * (1 - (1 - p) ^ 4) := by
        rw [sub_mul, hpow]; ring
      have hle1 : ((1 - p) ^ (2 * n - 4)) ^ 2 * (1 - (1 - p) ^ 4) ≤
          ((1 - p) ^ (2 * n - 4)) ^ 2 * (4 * p) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have hle2 : ((1 - p) ^ (4 * n - 12) - ((1 - p) ^ (2 * n - 4)) ^ 2) * (1 / 16 : ℝ) ≤
          ((1 - p) ^ (4 * n - 12) - ((1 - p) ^ (2 * n - 4)) ^ 2) * (1 - p) ^ 4 := by
        have hnn : 0 ≤ (1 - p) ^ (4 * n - 12) - ((1 - p) ^ (2 * n - 4)) ^ 2 := by
          have : (1 - p) ^ ((2 * n - 4) * 2) ≤ (1 - p) ^ (4 * n - 12) :=
            pow_le_pow_of_le_one h1mp_pos.le (by linarith) (by omega)
          rw [pow_mul] at this; exact sub_nonneg.mpr this
        exact mul_le_mul_of_nonneg_left hpow4_ge hnn
      linarith
    have hstep1 :
        (n.choose 2 : ℝ) * ((n - 2).choose 2 : ℝ) * p ^ 2 * (1 - p) ^ (4 * n - 12) ≤
          (n.choose 2 : ℝ) ^ 2 * p ^ 2 * (1 - p) ^ (4 * n - 12) := by
      have hnn : 0 ≤ (n.choose 2 : ℝ) * p ^ 2 * (1 - p) ^ (4 * n - 12) := by positivity
      have hrew1 : (n.choose 2 : ℝ) * ((n - 2).choose 2 : ℝ) * p ^ 2 * (1 - p) ^ (4 * n - 12) =
          ((n - 2).choose 2 : ℝ) * ((n.choose 2 : ℝ) * p ^ 2 * (1 - p) ^ (4 * n - 12)) := by ring
      have hrew2 : (n.choose 2 : ℝ) ^ 2 * p ^ 2 * (1 - p) ^ (4 * n - 12) =
          (n.choose 2 : ℝ) * ((n.choose 2 : ℝ) * p ^ 2 * (1 - p) ^ (4 * n - 12)) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_right hc_le hnn
    have hstep2 :
        (n.choose 2 : ℝ) ^ 2 * p ^ 2 * (1 - p) ^ (4 * n - 12) - μ ^ 2 ≤ 64 * p * μ ^ 2 := by
      have hrew : (n.choose 2 : ℝ) ^ 2 * p ^ 2 * (1 - p) ^ (4 * n - 12) - μ ^ 2 =
          ((n.choose 2 : ℝ) ^ 2 * p ^ 2) *
            ((1 - p) ^ (4 * n - 12) - ((1 - p) ^ (2 * n - 4)) ^ 2) := by
        dsimp only [μ]; ring
      rw [hrew]
      calc
        _ ≤ ((n.choose 2 : ℝ) ^ 2 * p ^ 2) * (64 * p * ((1 - p) ^ (2 * n - 4)) ^ 2) :=
              mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = 64 * p * μ ^ 2 := by dsimp only [μ]; ring
    dsimp only [μ] at hstep2 ⊢
    linarith
  have hmu_eq : erExpect p (fun H : Graph n => ((isolEdges H).card : ℝ)) = μ :=
    erExpect_isolEdges_eq p
  have hsub : ∀ G : Graph n, ((isolEdges G).card : ℝ) ≤ μ / 2 →
      μ / 2 ≤ |((isolEdges G).card : ℝ) - μ| := by
    intro G hG
    exact le_trans (by linarith) (neg_le_abs _)
  have hcheb := erProb_chebyshev hp0.le (hp_half.trans (by norm_num)) (t := μ / 2) (by linarith)
    (fun G : Graph n => ((isolEdges G).card : ℝ))
  dsimp only at hcheb
  rw [hmu_eq] at hcheb
  calc
    erProb p (fun G => ((isolEdges G).card : ℝ) ≤ μ / 2)
        ≤ erProb p (fun G => μ / 2 ≤ |((isolEdges G).card : ℝ) - μ|) :=
          erProb_mono hp0.le (hp_half.trans (by norm_num)) hsub
    _ ≤ (erExpect p (fun G => ((isolEdges G).card : ℝ) ^ 2) - μ ^ 2) / (μ / 2) ^ 2 := hcheb
    _ ≤ (μ + 64 * p * μ ^ 2) / (μ / 2) ^ 2 :=
          div_le_div_of_nonneg_right hvar (by positivity)
    _ = 4 / μ + 256 * p := by field_simp [hμ_pos.ne']; ring

/-- **Explicit `[GMZ23-E1]` Lemma 10.1 Factor-2 Witness (`n = 4, p = 1 / 2`):**
Certifies exact `𝔼_{1/2}[|isolEdges G|] = C(4, 2) * (1/2) * (1/2)^4 = 3 / 16` (whereas GMZ23's
printed `n(n-1) p (1-p)^{2n-2}` gives `3 / 32`, differing by factor `2`). -/
theorem gmz23_lemma10_1_factor2_witness :
    erExpect (1 / 2 : ℝ) (fun G : Graph 4 => ((isolEdges G).card : ℝ)) = 3 / 16 := by
  rw [erExpect_isolEdges_eq]
  norm_num [Nat.choose]

/-! ## Section 4: Frieze-Free Lemma 6.1 and Linear-Clique `AC⁰` Lower Bound (Theorem 3.4) -/

/-- Induced subgraph of `G : Graph n` on a vertex subset `R` of cardinality `m`, indexed via the
unique order-preserving isomorphism `Fin m ≃o R`. -/
def inducedSubgraph {n m : ℕ} (G : Graph n) (R : Finset (Fin n)) (hR : R.card = m) : Graph m :=
  let iso := R.orderIsoOfFin hR
  fun e => G ⟨(iso e.val.1, iso e.val.2), iso.strictMono e.property⟩

/-- Deterministic combinatorial key of Lemma 6.1(b): every isolated edge of `G₂` inside the
isolated-vertex set `R = isolVerts G₁` drops the independence number of `G₁ ∪ G₂` by at least `1`,
so `indepNum (G₁ ∪ G₂) + |isolEdges (G₂[R])| ≤ indepNum G₁`. -/
theorem indepNum_union_add_isolEdges_le {n m : ℕ} (G₁ G₂ : Graph n)
    (hR : (isolVerts G₁).card = m) :
    indepNum (graphUnion G₁ G₂) +
      (isolEdges (inducedSubgraph G₂ (isolVerts G₁) hR)).card ≤ indepNum G₁ := by
  classical
  let R := isolVerts G₁
  let iso := R.orderIsoOfFin hR
  let H := inducedSubgraph G₂ R hR
  obtain ⟨I, hI_ind, hI_card⟩ := exists_indepSet_card_eq_indepNum (graphUnion G₁ G₂)
  -- `I ∪ R` is an independent set in `G₁`.
  have hIR_ind : IsIndepSet G₁ (I ∪ R) := by
    intro e he
    rw [mem_cliqueEdges] at he
    rcases Finset.mem_union.mp he.1 with h1 | h1
    · rcases Finset.mem_union.mp he.2 with h2 | h2
      · have := hI_ind e ((mem_cliqueEdges _ _).mpr ⟨h1, h2⟩)
        simp [graphUnion] at this
        exact this.1
      · have hinc : e ∈ incidentEdges e.val.2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
        exact (Finset.mem_filter.mp h2).2 e hinc
    · have hinc : e ∈ incidentEdges e.val.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
      exact (Finset.mem_filter.mp h1).2 e hinc
  have hIR_le : (I ∪ R).card ≤ indepNum G₁ := card_le_indepNum hIR_ind
  -- Every isolated edge `e` of `H` has at least one endpoint outside `I`; since isolated edges
  -- are pairwise vertex-disjoint, this yields an injection `isolEdges H ↪ R \ I`.
  have hpick : ∀ e ∈ isolEdges H, ∃ v : Fin m, (v = e.val.1 ∨ v = e.val.2) ∧ (iso v : Fin n) ∉ I := by
    intro e he
    have hGe : G₂ ⟨(iso e.val.1, iso e.val.2), iso.strictMono e.property⟩ = true :=
      (Finset.mem_filter.mp he).2.1
    by_contra hall
    push Not at hall
    have h1 : (iso e.val.1 : Fin n) ∈ I := hall e.val.1 (Or.inl rfl)
    have h2 : (iso e.val.2 : Fin n) ∈ I := hall e.val.2 (Or.inr rfl)
    have hf := hI_ind ⟨(iso e.val.1, iso e.val.2), iso.strictMono e.property⟩
      ((mem_cliqueEdges _ _).mpr ⟨h1, h2⟩)
    simp [graphUnion, hGe] at hf
  have hcard_le : (isolEdges H).card ≤ (R \ I).card := by
    refine Finset.card_le_card_of_injOn
      (fun e => if h : e ∈ isolEdges H then (iso (Classical.choose (hpick e h)) : Fin n)
        else (iso ⟨0, by
          have : 0 < m := by
            by_contra hm0
            have hm' : m = 0 := by omega
            subst hm'
            exact Fin.elim0 e.val.1
          exact this⟩ : Fin n)) ?_ ?_
    · intro e he
      rw [Finset.mem_coe] at he ⊢
      dsimp only
      rw [dite_eq_left he]
      have hspec := Classical.choose_spec (hpick e he)
      exact Finset.mem_sdiff.mpr ⟨(iso (Classical.choose (hpick e he))).2, hspec.2⟩
    · intro e₁ h₁ e₂ h₂ heq
      rw [Finset.mem_coe] at h₁ h₂
      dsimp only at heq
      rw [dite_eq_left h₁, dite_eq_left h₂] at heq
      have hvinj : Classical.choose (hpick e₁ h₁) = Classical.choose (hpick e₂ h₂) :=
        iso.injective (Subtype.ext heq)
      have hs₁ := (Classical.choose_spec (hpick e₁ h₁)).1
      have hs₂ := (Classical.choose_spec (hpick e₂ h₂)).1
      rw [hvinj] at hs₁
      by_contra hne
      have hd := isolEdges_vertex_disjoint h₁ h₂ hne
      rcases hs₁ with ha | ha <;> rcases hs₂ with hb | hb
      · exact hd.1 (ha.symm.trans hb)
      · exact hd.2.1 (ha.symm.trans hb)
      · exact hd.2.2.1 (ha.symm.trans hb)
      · exact hd.2.2.2 (ha.symm.trans hb)
  have hunion_card : (I ∪ R).card = I.card + (R \ I).card := by
    have h := Finset.card_union_of_disjoint (Finset.disjoint_sdiff (s := I) (t := R))
    simpa [Finset.union_sdiff_self_eq_union] using h
  dsimp only [H, R] at hcard_le hIR_le hunion_card
  omega

/-- Exact marginal law of `inducedSubgraph G₂ R hR`: for any fixed `R` with `|R| = m`,
`inducedSubgraph G₂ R hR` under `G₂ ~ G(n, p)` has exact law `G(m, p)`. -/
theorem erProb_inducedSubgraph {n m : ℕ} (p : ℝ) (R : Finset (Fin n)) (hR : R.card = m)
    (E : Graph m → Prop) :
    erProb p (fun G : Graph n => E (inducedSubgraph G R hR)) = erProb p E := by
  classical
  let iso := R.orderIsoOfFin hR
  let emb : Edge m → Edge n := fun e => ⟨(iso e.val.1, iso e.val.2), iso.strictMono e.property⟩
  have hemb_inj : Function.Injective emb := by
    intro e₁ e₂ h
    have h1 := congrArg (fun z : Edge n => z.val.1) h
    have h2 := congrArg (fun z : Edge n => z.val.2) h
    exact Subtype.ext (Prod.ext (iso.injective (Subtype.ext h1)) (iso.injective (Subtype.ext h2)))
  let S : Finset (Edge n) := Finset.univ.image emb
  let eEdge : Edge m ≃ S :=
    Equiv.ofBijective (fun e => ⟨emb e, Finset.mem_image_of_mem emb (Finset.mem_univ e)⟩)
      ⟨fun a b h => hemb_inj (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by
         obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
         exact ⟨e, rfl⟩⟩
  have h1 : erProb p (fun G : Graph n => E (inducedSubgraph G R hR)) =
      erExpect p (fun G : Graph n => if E (inducedSubgraph G R hR) then 1 else 0) := by
    unfold erProb erExpect
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases hE : E (inducedSubgraph G R hR) <;> simp [hE]
  rw [h1, erExpect_split_finset p S]
  have hsum_B : ∀ A : S → Bool,
      ∑ B : (Finset.univ \ S : Finset (Edge n)) → Bool,
          (∏ e : S, if A e then p else 1 - p) *
          (∏ e : (Finset.univ \ S : Finset (Edge n)), if B e then p else 1 - p) *
          (if E (inducedSubgraph (fun e => if h : e ∈ S then A ⟨e, h⟩
            else B ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩) R hR) then 1 else 0) =
        (∏ e : S, if A e then p else 1 - p) *
          (if E (fun e : Edge m => A (eEdge e)) then 1 else 0) := by
    intro A
    have hsub_eq : ∀ B : (Finset.univ \ S : Finset (Edge n)) → Bool,
        inducedSubgraph (fun e => if h : e ∈ S then A ⟨e, h⟩
          else B ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, h⟩⟩) R hR =
          fun e : Edge m => A (eEdge e) := by
      intro B
      funext e
      have hm : emb e ∈ S := Finset.mem_image_of_mem emb (Finset.mem_univ e)
      change (if h : emb e ∈ S then A ⟨emb e, h⟩ else _) = A (eEdge e)
      rw [dite_eq_left hm]
      rfl
    simp_rw [hsub_eq]
    have hfac :
        ∑ B : (Finset.univ \ S : Finset (Edge n)) → Bool,
            (∏ e : S, if A e then p else 1 - p) *
            (∏ e : (Finset.univ \ S : Finset (Edge n)), if B e then p else 1 - p) *
            (if E (fun e : Edge m => A (eEdge e)) then 1 else 0) =
          (∑ B : (Finset.univ \ S : Finset (Edge n)) → Bool,
            ∏ e : (Finset.univ \ S : Finset (Edge n)), if B e then p else 1 - p) *
          ((∏ e : S, if A e then p else 1 - p) *
            (if E (fun e : Edge m => A (eEdge e)) then 1 else 0)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun B _ => by ring
    rw [hfac, sum_sub_bernoulli p, one_mul]
  simp_rw [hsum_B]
  let eFun : (S → Bool) ≃ Graph m := Equiv.arrowCongr eEdge.symm (Equiv.refl Bool)
  unfold erProb
  refine Fintype.sum_equiv eFun _ _ fun A => ?_
  have hG : eFun A = fun e => A (eEdge e) := by
    funext e; simp [eFun, Equiv.arrowCongr]
  rw [hG]
  have hw : (∏ e : S, if A e then p else 1 - p) = weight p (fun e : Edge m => A (eEdge e)) := by
    unfold weight
    exact (Fintype.prod_equiv eEdge _ _ fun _ => rfl).symm
  rw [hw]
  split_ifs <;> ring

/-- **Frieze-Free GMZ23 Lemma 6.1(a) (`[GMZ23-0BB]`):**
For any linear clique density `0 < c_lo ≤ k / n ≤ c_hi < 1` and `ξ ∈ (0, 1 / 2)`, setting
`d₁ := (1 - c_hi) / 4 > 0` and `d₂ := 8 / c_lo²`:
for every `n` above an explicit threshold,
1. `erProb (d₁ / n) (HasKIndepSet k) > 1 - ξ` (via isolated vertices, Lemma 10.2),
2. `erProb (d₂ / n) (HasKIndepSet k) < ξ` (via first-moment bound),
3. There exists `d ∈ [d₁, d₂]` with `erProb (1 - d / n) (HasKClique k) = 1 - ξ`, and EVERY
   `d ∈ [0, n]` solving `erProb (1 - d / n) (HasKClique k) = 1 - ξ` satisfies `d₁ ≤ d ≤ d₂`. -/
theorem gmz23_lemma6_1a_crit_density_bounded {c_lo c_hi ξ : ℝ}
    (hc_lo : 0 < c_lo) (hc_le : c_lo ≤ c_hi) (hc_hi : c_hi < 1)
    (hξ0 : 0 < ξ) (hξ_half : ξ < 1 / 2) :
    let d₁ : ℝ := (1 - c_hi) / 4
    let d₂ : ℝ := 8 / c_lo ^ 2
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n k : ℕ, N₀ ≤ n →
      c_lo * (n : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ c_hi * (n : ℝ) →
      1 - ξ < erProb (n := n) (d₁ / (n : ℝ)) (HasKIndepSet k) ∧
      erProb (n := n) (d₂ / (n : ℝ)) (HasKIndepSet k) < ξ ∧
      (∃ d ∈ Set.Icc d₁ d₂, erProb (n := n) (1 - d / (n : ℝ)) (HasKClique k) = 1 - ξ) ∧
      (∀ d : ℝ, 0 ≤ d → d ≤ (n : ℝ) →
        erProb (n := n) (1 - d / (n : ℝ)) (HasKClique k) = 1 - ξ → d₁ ≤ d ∧ d ≤ d₂) := by
  intro d₁ d₂
  have hd₁_pos : 0 < d₁ := by dsimp only [d₁]; linarith
  have hd₂_pos : 0 < d₂ := by dsimp only [d₂]; positivity
  have hd₁_le_d₂ : d₁ ≤ d₂ := by
    dsimp only [d₁, d₂]
    have h1 : d₁ < 1 := by dsimp only [d₁]; linarith
    have h2 : (1 : ℝ) ≤ 8 / c_lo ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  let θ : ℝ := (1 - c_hi) / 4
  have hθ_pos : 0 < θ := hd₁_pos
  -- Choose an explicit `N₀` covering all four finite conditions.
  let B₁ : ℕ := Nat.ceil ((1 + 2 * d₁) / (9 * θ ^ 2 * ξ)) + 1
  let B₂ : ℕ := Nat.ceil (2 * d₂) + Nat.ceil (2 / c_lo) + Nat.ceil (Real.log (1 / ξ)) + 4
  let N₀ : ℕ := max 4 (max B₁ B₂)
  refine ⟨N₀, le_max_left _ _, fun n k hn hk_lo hk_hi => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB₁_le : (B₁ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((le_max_left B₁ B₂).trans (le_max_right 4 _)).trans hn
  have hB₂_le : (B₂ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((le_max_right B₁ B₂).trans (le_max_right 4 _)).trans hn
  -- Part 1: Lower density `d₁ / n` has `α(G) ≥ k` with probability `> 1 - ξ`.
  have hd₁_half : d₁ ≤ (n : ℝ) / 2 := by dsimp only [d₁]; linarith [show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn4]
  have hp₁0 : 0 ≤ d₁ / (n : ℝ) := div_nonneg hd₁_pos.le hn_pos.le
  have hp₁_half : d₁ / (n : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hn_pos]; linarith
  have hpart1 : 1 - ξ < erProb (n := n) (d₁ / (n : ℝ)) (HasKIndepSet k) := by
    let p₁ : ℝ := d₁ / (n : ℝ)
    let μ₁ : ℝ := (n : ℝ) * (1 - p₁) ^ (n - 1)
    have hbern : 1 - d₁ ≤ (1 - p₁) ^ (n - 1) := by
      have h1 := one_add_mul_le_pow (a := -p₁) (by linarith) (n - 1)
      have heq : 1 + -p₁ = 1 - p₁ := by ring
      rw [heq] at h1
      have hsub : ((n - 1 : ℕ) : ℝ) * p₁ ≤ d₁ := by
        dsimp only [p₁]
        have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
        rw [mul_div_assoc', div_le_iff₀ hn_pos]; nlinarith
      linarith
    have hμ₁_ge : (c_hi + 3 * θ) * (n : ℝ) ≤ μ₁ := by
      have hmul := mul_le_mul_of_nonneg_left hbern hn_pos.le
      dsimp only [μ₁, θ, d₁] at hmul ⊢
      linarith
    have hvar1 : erExpect p₁ (fun G : Graph n => ((isolVerts G).card : ℝ) ^ 2) - μ₁ ^ 2 ≤
        (1 + 2 * d₁) * (n : ℝ) := by
      rw [erExpect_isolVerts_sq_eq (by omega) p₁]
      have hpow : (1 - p₁) ^ (2 * n - 3) * (1 - p₁) = (1 - p₁) ^ (2 * (n - 1)) := by
        rw [← pow_succ]; congr 1; omega
      have hrew :
          (n : ℝ) * ((n : ℝ) - 1) * (1 - p₁) ^ (2 * n - 3) - μ₁ ^ 2 =
            (n : ℝ) * (1 - p₁) ^ (2 * n - 3) * ((n : ℝ) * p₁ - 1) := by
        dsimp only [μ₁]
        have : ((n : ℝ) * (1 - p₁) ^ (n - 1)) ^ 2 =
            (n : ℝ) ^ 2 * ((1 - p₁) ^ (2 * n - 3) * (1 - p₁)) := by
          rw [hpow, mul_pow, mul_comm 2 (n - 1), pow_mul]
        rw [this]; ring
      have hnp : (n : ℝ) * p₁ = d₁ := by dsimp only [p₁]; field_simp [hn_pos.ne']
      have h1mp₁_nn : 0 ≤ 1 - p₁ := by dsimp only [p₁]; linarith
      have h1mp₁_le1 : 1 - p₁ ≤ 1 := by dsimp only [p₁]; linarith
      have h1_le : (1 - p₁) ^ (n - 1) ≤ 1 := pow_le_one₀ h1mp₁_nn h1mp₁_le1
      have h2_le : (1 - p₁) ^ (2 * n - 3) ≤ 1 := pow_le_one₀ h1mp₁_nn h1mp₁_le1
      have hneg : (n : ℝ) * (1 - p₁) ^ (2 * n - 3) * (d₁ - 1) ≤ (n : ℝ) * (2 * d₁) := by
        have h1 : 0 ≤ (n : ℝ) * (1 - p₁) ^ (2 * n - 3) :=
          mul_nonneg hn_pos.le (pow_nonneg h1mp₁_nn _)
        have hlt1 : d₁ < 1 := by dsimp only [d₁]; linarith
        nlinarith
      dsimp only [μ₁] at hrew ⊢
      rw [hnp] at hrew
      nlinarith
    have hfail : erProb p₁ (fun G : Graph n => ¬HasKIndepSet k G) < ξ := by
      have hmu1_eq : erExpect p₁ (fun H : Graph n => ((isolVerts H).card : ℝ)) = μ₁ :=
        erExpect_isolVerts_eq p₁
      have hsub : ∀ G : Graph n, ¬HasKIndepSet k G →
          3 * θ * (n : ℝ) ≤ |((isolVerts G).card : ℝ) - μ₁| := by
        intro G hnot
        have hlt : ((isolVerts G).card : ℝ) < (k : ℝ) := by
          have : (isolVerts G).card < k := by
            by_contra hge
            push Not at hge
            exact hnot ((hasKIndepSet_iff_le_indepNum G).mpr
              (hge.trans (card_le_indepNum (isIndepSet_isolVerts G))))
          exact_mod_cast this
        have hdiff : 3 * θ * (n : ℝ) ≤ μ₁ - ((isolVerts G).card : ℝ) := by linarith
        exact le_trans (by linarith) (neg_le_abs _)
      have hcheb := erProb_chebyshev hp₁0 (hp₁_half.trans (by norm_num))
        (t := 3 * θ * (n : ℝ)) (by positivity) (fun G : Graph n => ((isolVerts G).card : ℝ))
      dsimp only at hcheb
      rw [hmu1_eq] at hcheb
      have hbd : ((1 + 2 * d₁) * (n : ℝ)) / (3 * θ * (n : ℝ)) ^ 2 < ξ := by
        have hrew : ((1 + 2 * d₁) * (n : ℝ)) / (3 * θ * (n : ℝ)) ^ 2 =
            (1 + 2 * d₁) / (9 * θ ^ 2 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
        rw [hrew, div_lt_iff₀ (by positivity)]
        have hceil : (1 + 2 * d₁) / (9 * θ ^ 2 * ξ) < (n : ℝ) := by
          have h1 : (1 + 2 * d₁) / (9 * θ ^ 2 * ξ) ≤ (Nat.ceil ((1 + 2 * d₁) / (9 * θ ^ 2 * ξ)) : ℝ) :=
            Nat.le_ceil _
          have h2 : (Nat.ceil ((1 + 2 * d₁) / (9 * θ ^ 2 * ξ)) : ℝ) + 1 ≤ (n : ℝ) := by
            dsimp only [B₁] at hB₁_le; push_cast at hB₁_le; linarith
          linarith
        have hmul := (div_lt_iff₀ (by positivity)).mp hceil
        linarith
      calc
        erProb p₁ (fun G => ¬HasKIndepSet k G)
            ≤ erProb p₁ (fun G => 3 * θ * (n : ℝ) ≤ |((isolVerts G).card : ℝ) - μ₁|) :=
              erProb_mono hp₁0 (hp₁_half.trans (by norm_num)) hsub
        _ ≤ (erExpect p₁ (fun G => ((isolVerts G).card : ℝ) ^ 2) - μ₁ ^ 2) / (3 * θ * (n : ℝ)) ^ 2 :=
              hcheb
        _ ≤ ((1 + 2 * d₁) * (n : ℝ)) / (3 * θ * (n : ℝ)) ^ 2 :=
              div_le_div_of_nonneg_right hvar1 (by positivity)
        _ < ξ := hbd
    rw [erProb_not] at hfail
    linarith
  -- Part 2: Upper density `d₂ / n` has `α(G) ≥ k` with probability `< ξ` (1st moment).
  have hd₂_le : d₂ ≤ (n : ℝ) / 2 := by
    have h1 : 2 * d₂ ≤ (Nat.ceil (2 * d₂) : ℝ) := Nat.le_ceil _
    dsimp only [B₂] at hB₂_le; push_cast at hB₂_le; linarith
  have hp₂0 : 0 ≤ d₂ / (n : ℝ) := div_nonneg hd₂_pos.le hn_pos.le
  have hp₂1 : d₂ / (n : ℝ) ≤ 1 := by rw [div_le_one hn_pos]; linarith
  have hpart2 : erProb (n := n) (d₂ / (n : ℝ)) (HasKIndepSet k) < ξ := by
    let p₂ : ℝ := d₂ / (n : ℝ)
    have hunion : erProb (n := n) p₂ (HasKIndepSet k) ≤ (n.choose k : ℝ) * (1 - p₂) ^ (k.choose 2) := by
      have hcongr : erProb p₂ (HasKIndepSet k) =
          erProb p₂ (fun G => ∃ S ∈ kSets n k, IsIndepSet G S) :=
        erProb_congr p₂ fun G => by simp [HasKIndepSet]
      rw [hcongr]
      calc
        erProb p₂ (fun G => ∃ S ∈ kSets n k, IsIndepSet G S)
            ≤ ∑ S ∈ kSets n k, erProb p₂ (fun G => IsIndepSet G S) :=
              erProb_exists_le hp₂0 hp₂1 (kSets n k) (fun S G => IsIndepSet G S)
        _ = ∑ S ∈ kSets n k, (1 - p₂) ^ (k.choose 2) := by
              refine Finset.sum_congr rfl fun S hS => ?_
              have hc : erProb p₂ (fun G => IsIndepSet G S) =
                  erProb p₂ (fun G => (∀ e ∈ (∅ : Finset (Edge n)), G e = true) ∧
                    ∀ e ∈ cliqueEdges S, G e = false) :=
                erProb_congr p₂ fun G => by simp [IsIndepSet]
              rw [hc, erProb_term p₂ ∅ (cliqueEdges S) (Finset.disjoint_empty_left _)]
              simp [card_cliqueEdges, mem_kSets.mp hS]
        _ = (n.choose k : ℝ) * (1 - p₂) ^ (k.choose 2) := by
              rw [Finset.sum_const, card_kSets, nsmul_eq_mul]
    have hch_le : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.choose_le_two_pow n k
    have h2n_eq : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h1mp_le : (1 - p₂) ^ (k.choose 2) ≤ Real.exp (-p₂ * (k.choose 2 : ℝ)) := by
      have h1 : 1 - p₂ ≤ Real.exp (-p₂) := by linarith [Real.add_one_le_exp (-p₂)]
      calc
        (1 - p₂) ^ (k.choose 2) ≤ (Real.exp (-p₂)) ^ (k.choose 2) :=
          pow_le_pow_left₀ (by linarith) h1 _
        _ = Real.exp (-p₂ * (k.choose 2 : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hk_ge2 : 2 ≤ k := by
      have h1 : 2 / c_lo ≤ (Nat.ceil (2 / c_lo) : ℝ) := Nat.le_ceil _
      dsimp only [B₂] at hB₂_le; push_cast at hB₂_le
      have h2 : 2 / c_lo ≤ (n : ℝ) := by linarith
      have h3 : (2 : ℝ) ≤ (n : ℝ) * c_lo := (div_le_iff₀ hc_lo).mp h2
      have h4 : (2 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast h4
    have hck2 : (k : ℝ) ^ 2 / 4 ≤ (k.choose 2 : ℝ) := by
      have h1 : k.choose 2 = k * (k - 1) / 2 := Nat.choose_two_right k
      have h2 : 2 * k.choose 2 = k * (k - 1) := by
        rw [h1, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
      have h2R : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [← hsub]; exact_mod_cast h2
      have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
      nlinarith
    have hexp_arg : (n : ℝ) * Real.log 2 + (-p₂ * (k.choose 2 : ℝ)) ≤ -(n : ℝ) := by
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      have hprod : 2 * (n : ℝ) ≤ p₂ * (k.choose 2 : ℝ) := by
        dsimp only [p₂, d₂]
        have hksq : c_lo ^ 2 * (n : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
          have : (c_lo * (n : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hk_lo 2
          linarith [show (c_lo * (n : ℝ)) ^ 2 = c_lo ^ 2 * (n : ℝ) ^ 2 by ring]
        have hcalc : (8 / c_lo ^ 2 / (n : ℝ)) * ((k : ℝ) ^ 2 / 4) =
            2 * ((k : ℝ) ^ 2 / (c_lo ^ 2 * (n : ℝ))) := by
          field_simp [hc_lo.ne', hn_pos.ne']; ring
        have hfrac : (n : ℝ) ≤ (k : ℝ) ^ 2 / (c_lo ^ 2 * (n : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have hmul := mul_le_mul_of_nonneg_left hck2 hp₂0
        dsimp only [p₂, d₂] at hmul
        linarith
      nlinarith
    have hexp_lt : Real.exp (-(n : ℝ)) < ξ := by
      have hlog : Real.log (1 / ξ) < (n : ℝ) := by
        have h1 : Real.log (1 / ξ) ≤ (Nat.ceil (Real.log (1 / ξ)) : ℝ) := Nat.le_ceil _
        dsimp only [B₂] at hB₂_le; push_cast at hB₂_le; linarith
      have hneg : -(n : ℝ) < Real.log ξ := by
        rw [one_div, Real.log_inv] at hlog; linarith
      simpa [Real.exp_log hξ0] using Real.exp_lt_exp.mpr hneg
    calc
      erProb p₂ (HasKIndepSet k)
          ≤ (n.choose k : ℝ) * (1 - p₂) ^ (k.choose 2) := hunion
      _ ≤ (2 : ℝ) ^ n * Real.exp (-p₂ * (k.choose 2 : ℝ)) :=
            mul_le_mul hch_le h1mp_le (by positivity) (by positivity)
      _ = Real.exp ((n : ℝ) * Real.log 2 + (-p₂ * (k.choose 2 : ℝ))) := by
            rw [h2n_eq, ← Real.exp_add]
      _ ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr hexp_arg
      _ < ξ := hexp_lt
  -- Part 3: IVT yields `d ∈ [d₁, d₂]`, and antitonicity confines every solution to `[d₁, d₂]`.
  have hexists : ∃ d ∈ Set.Icc d₁ d₂, erProb (n := n) (1 - d / (n : ℝ)) (HasKClique k) = 1 - ξ := by
    let g : ℝ → ℝ := fun d => erProb (n := n) (d / (n : ℝ)) (HasKIndepSet k)
    have hcont : ContinuousOn g (Set.Icc d₁ d₂) :=
      ((continuous_erProb (n := n) (HasKIndepSet k)).comp
        (continuous_id.div_const (n : ℝ))).continuousOn
    have hmem : 1 - ξ ∈ Set.Icc (g d₂) (g d₁) := ⟨by linarith, by linarith⟩
    obtain ⟨d, hd_mem, hd_eq⟩ := intermediate_value_Icc' hd₁_le_d₂ hcont hmem
    refine ⟨d, hd_mem, ?_⟩
    rw [erProb_hasKClique_eq_comp]
    have hsub : (1 : ℝ) - (1 - d / (n : ℝ)) = d / (n : ℝ) := by ring
    rw [hsub]
    exact hd_eq
  have hall : ∀ d : ℝ, 0 ≤ d → d ≤ (n : ℝ) →
      erProb (n := n) (1 - d / (n : ℝ)) (HasKClique k) = 1 - ξ → d₁ ≤ d ∧ d ≤ d₂ := by
    intro d hd0 hdn heq
    rw [erProb_hasKClique_eq_comp] at heq
    have hsub : (1 : ℝ) - (1 - d / (n : ℝ)) = d / (n : ℝ) := by ring
    rw [hsub] at heq
    constructor
    · by_contra hlt
      push Not at hlt
      have hanti := erProb_hasKIndepSet_antitone (n := n) (k := k) (div_nonneg hd0 hn_pos.le)
        (div_le_div_of_nonneg_right hlt.le hn_pos.le) (hp₁_half.trans (by norm_num))
      linarith
    · by_contra hgt
      push Not at hgt
      have hanti := erProb_hasKIndepSet_antitone (n := n) (k := k) hp₂0
        (div_le_div_of_nonneg_right hgt.le hn_pos.le) ((div_le_one hn_pos).mpr hdn)
      linarith
  exact ⟨hpart1, hpart2, hexists, hall⟩

/-- Helper for Lemma 6.1(b): for any good `G₁` with `α(G₁) ≤ k + 2 n^{1/2+γ/2}` and
`|isolVerts G₁| ≥ α_iso * n`, adding independent `G₂ ~ G(n, p₂)` leaves a `k`-independent set with
probability at most `ξ / 4`. -/
private theorem lemma6_1_good_G1_bound {n k : ℕ} (hn4 : 4 ≤ n) {ξ γ α_iso p₂ : ℝ}
    (hξ0 : 0 < ξ) (hξ_half : ξ < 1 / 2) (hγ0 : 0 < γ)
    (hα_pos : 0 < α_iso) (h8α : 8 / α_iso ≤ (n : ℝ))
    (hp₂_pos : 0 < p₂) (hp₂_half : p₂ ≤ 1 / 2)
    (hΔ_le_p₂ : (n : ℝ) ^ (-(3 / 2 : ℝ) + γ) ≤ p₂)
    (hp₂_le_2Δ : p₂ ≤ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ) + γ))
    (hC2 : 32 / (α_iso ^ 2 * ξ) ≤ (n : ℝ) ^ (γ / 2))
    (hC3 : 1024 * 4 / ξ ≤ (n : ℝ) ^ (1 / 2 - γ))
    (h8 : 8 ≤ (n : ℝ) ^ (1 / 2 - γ))
    (G₁ : Graph n)
    (hα₁ : (indepNum G₁ : ℝ) ≤ (k : ℝ) + 2 * (n : ℝ) ^ (1 / 2 + γ / 2))
    (hR₁ : α_iso * (n : ℝ) ≤ ((isolVerts G₁).card : ℝ)) :
    erProb p₂ (fun G₂ => HasKIndepSet k (graphUnion G₁ G₂)) ≤ ξ / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let Δ : ℝ := (n : ℝ) ^ (-(3 / 2 : ℝ) + γ)
  let L_az : ℝ := (n : ℝ) ^ (1 / 2 + γ / 2)
  have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos hn_pos _
  have hLaz_pos : 0 < L_az := Real.rpow_pos_of_pos hn_pos _
  have hnΔ_eq : (n : ℝ) * Δ = ((n : ℝ) ^ (1 / 2 - γ))⁻¹ := by
    dsimp only [Δ]
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
    congr 1; ring
  let m : ℕ := (isolVerts G₁).card
  have hm_ge4 : 4 ≤ m := by
    have h2 : (8 : ℝ) ≤ (n : ℝ) * α_iso := (div_le_iff₀ hα_pos).mp h8α
    have h3 : (4 : ℝ) ≤ (m : ℝ) := by dsimp only [m]; linarith
    exact_mod_cast h3
  let μ_e : ℝ := (m.choose 2 : ℝ) * p₂ * (1 - p₂) ^ (2 * m - 4)
  have hμe_ge : 4 * L_az ≤ μ_e ∧ 4 / μ_e + 256 * p₂ ≤ ξ / 4 := by
    have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by
      have : m ≤ n := by
        dsimp only [m]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
      exact_mod_cast this
    have hm_ch : (m : ℝ) ^ 2 / 4 ≤ (m.choose 2 : ℝ) := by
      have h1 : m.choose 2 = m * (m - 1) / 2 := Nat.choose_two_right m
      have h2 : 2 * m.choose 2 = m * (m - 1) := by
        rw [h1, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
      have h2R : 2 * (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        rw [← hsub]; exact_mod_cast h2
      have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
      nlinarith only [h2R, hm4R]
    have h1mp₂_pow : 1 / 2 ≤ (1 - p₂) ^ (2 * m - 4) := by
      have hbern := one_add_mul_le_pow (a := -p₂) (by linarith) (2 * m - 4)
      have heq : 1 + -p₂ = 1 - p₂ := by ring
      rw [heq] at hbern
      have hprod : ((2 * m - 4 : ℕ) : ℝ) * p₂ ≤ 1 / 2 := by
        have h1 : ((2 * m - 4 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
          have : 2 * m - 4 ≤ 2 * m := Nat.sub_le _ _
          have h2 : ((2 * m - 4 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast this
          linarith
        have h2 : (n : ℝ) * Δ ≤ (8 : ℝ)⁻¹ := by
          rw [hnΔ_eq]; exact inv_anti₀ (by norm_num) h8
        calc
          ((2 * m - 4 : ℕ) : ℝ) * p₂ ≤ (2 * (n : ℝ)) * (2 * Δ) :=
            mul_le_mul h1 hp₂_le_2Δ hp₂_pos.le (by positivity)
          _ = 4 * ((n : ℝ) * Δ) := by ring
          _ ≤ 4 * (8 : ℝ)⁻¹ := by linarith
          _ = 1 / 2 := by norm_num
      linarith
    have hμe_lo : (α_iso ^ 2 / 8) * (n : ℝ) ^ (1 / 2 + γ) ≤ μ_e := by
      have hmsq : α_iso ^ 2 * (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
        have : (α_iso * (n : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hR₁ 2
        linarith [show (α_iso * (n : ℝ)) ^ 2 = α_iso ^ 2 * (n : ℝ) ^ 2 by ring]
      have hn2Δ : (n : ℝ) ^ 2 * Δ = (n : ℝ) ^ (1 / 2 + γ) := by
        dsimp only [Δ]
        rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]
        congr 1; push_cast; ring
      dsimp only [μ_e]
      calc
        (α_iso ^ 2 / 8) * (n : ℝ) ^ (1 / 2 + γ)
            = (α_iso ^ 2 * (n : ℝ) ^ 2 / 4) * Δ * (1 / 2) := by rw [← hn2Δ]; ring
        _ ≤ (m.choose 2 : ℝ) * p₂ * (1 - p₂) ^ (2 * m - 4) := by
              have h1 : α_iso ^ 2 * (n : ℝ) ^ 2 / 4 ≤ (m.choose 2 : ℝ) := by linarith only [hmsq, hm_ch]
              have h2 : (α_iso ^ 2 * (n : ℝ) ^ 2 / 4) * Δ ≤ (m.choose 2 : ℝ) * p₂ :=
                mul_le_mul h1 hΔ_le_p₂ hΔ_pos.le (Nat.cast_nonneg _)
              exact mul_le_mul h2 h1mp₂_pow (by norm_num)
                (mul_nonneg (Nat.cast_nonneg _) hp₂_pos.le)
    have hsplit_pow : (n : ℝ) ^ (1 / 2 + γ) = L_az * (n : ℝ) ^ (γ / 2) := by
      dsimp only [L_az]
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    have h4Laz : 4 * L_az ≤ μ_e := by
      have h32 : 32 / α_iso ^ 2 ≤ 32 / (α_iso ^ 2 * ξ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hnn : 0 ≤ 32 * α_iso ^ 2 := by positivity
        nlinarith only [hnn, hξ_half]
      have h32' := (div_le_iff₀ (by positivity)).mp (h32.trans hC2)
      have h2 : 4 * L_az ≤ (α_iso ^ 2 / 8) * (L_az * (n : ℝ) ^ (γ / 2)) := by
        nlinarith only [h32', hLaz_pos]
      rw [hsplit_pow] at hμe_lo
      linarith
    have hμe_pos : 0 < μ_e := lt_of_lt_of_le (by positivity) h4Laz
    have hterm1 : 4 / μ_e ≤ ξ / 8 := by
      have h1 : 32 / ξ ≤ (α_iso ^ 2 / 8) * (n : ℝ) ^ (1 / 2 + γ) := by
        rw [hsplit_pow]
        have h32 := (div_le_iff₀ (by positivity)).mp hC2
        have hLge8 : 8 ≤ L_az := h8.trans (Real.rpow_le_rpow_of_exponent_le hn1R (by linarith))
        rw [div_le_iff₀ hξ0]
        have hnn : 0 ≤ α_iso ^ 2 * (n : ℝ) ^ (γ / 2) * ξ := by positivity
        nlinarith only [h32, hLge8, hnn]
      rw [div_le_iff₀ hμe_pos]
      have h2 := (div_le_iff₀ hξ0).mp (h1.trans hμe_lo)
      linarith
    have hterm2 : 256 * p₂ ≤ ξ / 8 := by
      have hΔ_bd : Δ ≤ (n : ℝ) * Δ := by nlinarith only [hn1R, hΔ_pos]
      have hinv : (n : ℝ) * Δ ≤ (1024 * 4 / ξ)⁻¹ := by
        rw [hnΔ_eq]; exact inv_anti₀ (by positivity) hC3
      have h2 : Δ ≤ ξ / 4096 := by
        have heq : (1024 * 4 / ξ)⁻¹ = ξ / 4096 := by field_simp [hξ0.ne']; ring
        rw [← heq]
        exact hΔ_bd.trans hinv
      linarith only [h2, hp₂_le_2Δ]
    exact ⟨h4Laz, by linarith⟩
  have hsub : ∀ G₂ : Graph n, HasKIndepSet k (graphUnion G₁ G₂) →
      ((isolEdges (inducedSubgraph G₂ (isolVerts G₁) rfl)).card : ℝ) ≤ μ_e / 2 := by
    intro G₂ hcl
    have hk_le : k ≤ indepNum (graphUnion G₁ G₂) := (hasKIndepSet_iff_le_indepNum _).mp hcl
    have hcomb := indepNum_union_add_isolEdges_le G₁ G₂ (rfl : (isolVerts G₁).card = m)
    have hcombR : (k : ℝ) + ((isolEdges (inducedSubgraph G₂ (isolVerts G₁) rfl)).card : ℝ) ≤
        (indepNum G₁ : ℝ) := by
      have : k + (isolEdges (inducedSubgraph G₂ (isolVerts G₁) rfl)).card ≤ indepNum G₁ := by omega
      exact_mod_cast this
    linarith [hμe_ge.1]
  have h1 := erProb_mono hp₂_pos.le (hp₂_half.trans (by norm_num)) hsub
  rw [erProb_inducedSubgraph p₂ (isolVerts G₁) rfl
    (fun H : Graph m => ((isolEdges H).card : ℝ) ≤ μ_e / 2)] at h1
  exact h1.trans ((gmz23_lemma10_1_isolated_edges hm_ge4 hp₂_pos hp₂_half).trans hμe_ge.2)

/-- Coupling combination step for Lemma 6.1(b): combines the two `G₁` bad-event probability bounds
and the good-`G₁` conditional `G₂` bound across `erProb_union_coupling`. -/
private theorem lemma6_1_combine_coupling {n k : ℕ} {p₁ p₂ Δ ξ L_az α_iso : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) (hp₂0 : 0 ≤ p₂) (hp₂1 : p₂ ≤ 1) (hξ0 : 0 < ξ)
    (hq : p₁ + (1 - p₁) * p₂ = p₁ + Δ)
    (hE1 : erProb p₁ (fun G : Graph n => (k : ℝ) + 2 * L_az < (indepNum G : ℝ)) ≤ ξ / 4)
    (hE2 : erProb p₁ (fun G : Graph n => ((isolVerts G).card : ℝ) < α_iso * (n : ℝ)) ≤ ξ / 4)
    (hgood : ∀ G₁ : Graph n,
      (indepNum G₁ : ℝ) ≤ (k : ℝ) + 2 * L_az →
      α_iso * (n : ℝ) ≤ ((isolVerts G₁).card : ℝ) →
      erProb p₂ (fun G₂ => HasKIndepSet k (graphUnion G₁ G₂)) ≤ ξ / 4) :
    erProb (n := n) (p₁ + Δ) (HasKIndepSet k) ≤ ξ := by
  rw [← hq, erProb_union_coupling p₁ p₂ (HasKIndepSet k)]
  have hsum_G₁ :
      ∑ G₁ : Graph n, ∑ G₂ : Graph n,
          weight p₁ G₁ * weight p₂ G₂ *
            (by classical exact if HasKIndepSet k (graphUnion G₁ G₂) then 1 else 0) =
        ∑ G₁ : Graph n, weight p₁ G₁ *
          erProb p₂ (fun G₂ => HasKIndepSet k (graphUnion G₁ G₂)) := by
    refine Finset.sum_congr rfl fun G₁ _ => ?_
    unfold erProb
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun G₂ _ => by split_ifs <;> ring
  rw [hsum_G₁]
  have hpt_G₁ : ∀ G₁ : Graph n,
      weight p₁ G₁ * erProb p₂ (fun G₂ => HasKIndepSet k (graphUnion G₁ G₂)) ≤
        (if (k : ℝ) + 2 * L_az < (indepNum G₁ : ℝ) then weight p₁ G₁ else 0) +
        (if ((isolVerts G₁).card : ℝ) < α_iso * (n : ℝ) then weight p₁ G₁ else 0) +
        weight p₁ G₁ * (ξ / 4) := by
    intro G₁
    have hw₁ := weight_nonneg hp₁0 hp₁1 G₁
    have hp_le1 := erProb_le_one hp₂0 hp₂1 (fun G₂ => HasKIndepSet k (graphUnion G₁ G₂))
    have hmul_le : weight p₁ G₁ * erProb p₂ (fun G₂ => HasKIndepSet k (graphUnion G₁ G₂)) ≤
        weight p₁ G₁ := mul_le_of_le_one_right hw₁ hp_le1
    have h3 : 0 ≤ weight p₁ G₁ * (ξ / 4) := mul_nonneg hw₁ (by linarith only [hξ0])
    by_cases h1 : (k : ℝ) + 2 * L_az < (indepNum G₁ : ℝ)
    · rw [ite_eq_left h1]
      have h2 : 0 ≤ (if ((isolVerts G₁).card : ℝ) < α_iso * (n : ℝ) then weight p₁ G₁ else 0) := by
        split_ifs <;> linarith only [hw₁]
      linarith only [hmul_le, h2, h3]
    · rw [ite_eq_right h1, zero_add]
      by_cases h2 : ((isolVerts G₁).card : ℝ) < α_iso * (n : ℝ)
      · rw [ite_eq_left h2]
        linarith only [hmul_le, h3]
      · rw [ite_eq_right h2, zero_add]
        push Not at h1 h2
        exact mul_le_mul_of_nonneg_left (hgood G₁ h1 h2) hw₁
  calc
    ∑ G₁ : Graph n, weight p₁ G₁ * erProb p₂ (fun G₂ => HasKIndepSet k (graphUnion G₁ G₂))
        ≤ ∑ G₁ : Graph n,
            ((if (k : ℝ) + 2 * L_az < (indepNum G₁ : ℝ) then weight p₁ G₁ else 0) +
             (if ((isolVerts G₁).card : ℝ) < α_iso * (n : ℝ) then weight p₁ G₁ else 0) +
             weight p₁ G₁ * (ξ / 4)) := Finset.sum_le_sum fun G₁ _ => hpt_G₁ G₁
    _ = erProb p₁ (fun G₁ => (k : ℝ) + 2 * L_az < (indepNum G₁ : ℝ)) +
        erProb p₁ (fun G₁ => ((isolVerts G₁).card : ℝ) < α_iso * (n : ℝ)) +
        (∑ G₁ : Graph n, weight p₁ G₁) * (ξ / 4) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1
    _ ≤ ξ / 4 + ξ / 4 + 1 * (ξ / 4) := by rw [sum_weight]; linarith only [hE1, hE2]
    _ ≤ ξ := by linarith only [hξ0]

/-- **GMZ23 Lemma 6.1 (Sharp Transition for Linear Cliques in `G(n, p)`):**
For any `0 < c_lo ≤ c_hi < 1`, `ξ ∈ (0, 1 / 2)`, and `0 < γ < 1 / 2`, there exist constants
`0 < d₁ ≤ d₂` and `N₀ : ℕ` such that for all `n ≥ N₀` and `c_lo * n ≤ k ≤ c_hi * n`:
1. There exists `d ∈ [d₁, d₂]` solving `erProb (1 - d / n) (HasKClique k) = 1 - ξ`;
2. Every `d ∈ [0, n]` solving `erProb (1 - d / n) (HasKClique k) = 1 - ξ` satisfies `d₁ ≤ d ≤ d₂`
   and `erProb (1 - d / n - n ^ (-3/2 + γ)) (HasKClique k) ≤ ξ`. -/
theorem gmz23_lemma6_1_linear_clique {c_lo c_hi ξ γ : ℝ}
    (hc_lo : 0 < c_lo) (hc_le : c_lo ≤ c_hi) (hc_hi : c_hi < 1)
    (hξ0 : 0 < ξ) (hξ_half : ξ < 1 / 2)
    (hγ0 : 0 < γ) (hγ_half : γ < 1 / 2) :
    ∃ (d₁ d₂ : ℝ) (N₀ : ℕ), 0 < d₁ ∧ d₁ ≤ d₂ ∧ 4 ≤ N₀ ∧
      ∀ n k : ℕ, N₀ ≤ n →
        c_lo * (n : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ c_hi * (n : ℝ) →
        (∃ d ∈ Set.Icc d₁ d₂, erProb (n := n) (1 - d / (n : ℝ)) (HasKClique k) = 1 - ξ) ∧
        (∀ d : ℝ, 0 ≤ d → d ≤ (n : ℝ) →
          erProb (n := n) (1 - d / (n : ℝ)) (HasKClique k) = 1 - ξ →
          d₁ ≤ d ∧ d ≤ d₂ ∧
          erProb (n := n) (1 - d / (n : ℝ) - (n : ℝ) ^ (-(3 / 2 : ℝ) + γ)) (HasKClique k) ≤ ξ) := by
  let d₁ : ℝ := (1 - c_hi) / 4
  let d₂ : ℝ := 8 / c_lo ^ 2
  have hd₁_pos : 0 < d₁ := by dsimp only [d₁]; linarith
  have hd₂_pos : 0 < d₂ := by dsimp only [d₂]; positivity
  have hd₁_le_d₂ : d₁ ≤ d₂ := by
    dsimp only [d₁, d₂]
    have h1 : d₁ < 1 := by dsimp only [d₁]; linarith
    have h2 : (1 : ℝ) ≤ 8 / c_lo ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨N₁, hN₁4, h61a⟩ := gmz23_lemma6_1a_crit_density_bounded hc_lo hc_le hc_hi hξ0 hξ_half
  -- Explicit asymptotic constants for Azuma + Lemma 10.2 + Lemma 10.1.
  let α_iso : ℝ := Real.exp (-2 * d₂) / 2
  have hα_pos : 0 < α_iso := by dsimp only [α_iso]; positivity
  -- Thresholds for `n` so each of the 3 failure probabilities is `≤ ξ / 4` (total `≤ 3ξ / 4 < ξ`):
  -- (i) `2 * exp(-n^γ / 2) ≤ ξ / 4`  <=>  `n^γ ≥ 2 * log(8 / ξ)`
  -- (ii) `(4 * exp(2 d₂) + 8 * d₂) / n ≤ ξ / 4`
  -- (iii) `p₂ ≤ 1/2`, `2 * m * p₂ ≤ 1/2`, `μ_e ≥ 4 * n^{1/2 + γ/2}`, `4 / μ_e + 256 * p₂ ≤ ξ / 4`.
  let C_az : ℝ := max 1 (2 * Real.log (8 / ξ))
  let B_az : ℕ := Nat.ceil (C_az ^ (γ⁻¹)) + 1
  let B_v : ℕ := Nat.ceil (4 * (4 * Real.exp (2 * d₂) + 8 * d₂) / ξ) + Nat.ceil (4 * d₂) +
    Nat.ceil (8 / α_iso) + 4
  let C_e1 : ℝ := max 1 (max (16 / α_iso ^ 2) (max (32 / (α_iso ^ 2 * ξ)) (1024 * 4 / ξ)))
  let e_min : ℝ := min (γ / 2) (1 / 2 - γ)
  have he_min_pos : 0 < e_min := lt_min (by linarith) (by linarith)
  let B_e : ℕ := Nat.ceil ((max 8 C_e1) ^ (e_min⁻¹)) + 1
  let N₀ : ℕ := max N₁ (max B_az (max B_v B_e))
  refine ⟨d₁, d₂, N₀, hd₁_pos, hd₁_le_d₂, hN₁4.trans (le_max_left _ _), fun n k hn hk_lo hk_hi => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn4 : 4 ≤ n := hN₁4.trans hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨_, _, hex, hall⟩ := h61a n k hn1 hk_lo hk_hi
  refine ⟨hex, fun d hd0 hdn hd_eq => ?_⟩
  obtain ⟨hd_lo, hd_hi⟩ := hall d hd0 hdn hd_eq
  refine ⟨hd_lo, hd_hi, ?_⟩
  -- Translate to complement independent-set model: `p₁ = d / n`, `Δ = n^{-3/2 + γ}`, `q = p₁ + Δ`.
  rw [erProb_hasKClique_eq_comp]
  let p₁ : ℝ := d / (n : ℝ)
  let Δ : ℝ := (n : ℝ) ^ (-(3 / 2 : ℝ) + γ)
  have hsub_eq : (1 : ℝ) - (1 - d / (n : ℝ) - (n : ℝ) ^ (-(3 / 2 : ℝ) + γ)) = p₁ + Δ := by
    dsimp only [p₁, Δ]; ring
  rw [hsub_eq]
  have hd_ind : erProb (n := n) p₁ (HasKIndepSet k) = 1 - ξ := by
    rw [erProb_hasKClique_eq_comp] at hd_eq
    have : (1 : ℝ) - (1 - d / (n : ℝ)) = p₁ := by dsimp only [p₁]; ring
    rwa [this] at hd_eq
  have hBv_le : (B_v : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((le_max_left B_v B_e).trans ((le_max_right B_az _).trans (le_max_right N₁ _))).trans hn
  have hBaz_le : (B_az : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((le_max_left B_az _).trans (le_max_right N₁ _)).trans hn
  have hBe_le : (B_e : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((le_max_right B_v B_e).trans ((le_max_right B_az _).trans (le_max_right N₁ _))).trans hn
  have hd_le_n4 : 4 * d₂ ≤ (n : ℝ) := by
    have h1 : 4 * d₂ ≤ (Nat.ceil (4 * d₂) : ℝ) := Nat.le_ceil _
    dsimp only [B_v] at hBv_le; push_cast at hBv_le; linarith
  have hp₁0 : 0 ≤ p₁ := div_nonneg (hd₁_pos.le.trans hd_lo) hn_pos.le
  have hp₁_half : p₁ ≤ 1 / 2 := by dsimp only [p₁]; rw [div_le_iff₀ hn_pos]; linarith
  have h1mp₁_ge : 1 / 2 ≤ 1 - p₁ := by linarith
  have h1mp₁_pos : 0 < 1 - p₁ := by linarith
  -- Bound 1: Azuma–Hoeffding tail `2 * exp(-n^γ / 2) ≤ ξ / 4`.
  have haz_tail : 2 * Real.exp (-((n : ℝ) ^ (1 / 2 + γ / 2)) ^ 2 / (2 * (n : ℝ))) ≤ ξ / 4 := by
    have hsq : ((n : ℝ) ^ (1 / 2 + γ / 2)) ^ 2 / (2 * (n : ℝ)) = (n : ℝ) ^ γ / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      have h2 : (1 / 2 + γ / 2) * ((2 : ℕ) : ℝ) = 1 + γ := by push_cast; ring
      rw [h2, Real.rpow_add hn_pos, Real.rpow_one]
      field_simp [hn_pos.ne']
    have hrew : -((n : ℝ) ^ (1 / 2 + γ / 2)) ^ 2 / (2 * (n : ℝ)) = -((n : ℝ) ^ γ / 2) := by
      rw [neg_div, hsq]
    rw [hrew]
    have hn_γ : 2 * Real.log (8 / ξ) ≤ (n : ℝ) ^ γ := by
      have h1 : C_az ^ (γ⁻¹) ≤ (n : ℝ) := by
        have := Nat.le_ceil (C_az ^ (γ⁻¹))
        dsimp only [B_az] at hBaz_le; push_cast at hBaz_le; linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 hγ0.le
      rw [← Real.rpow_mul (le_trans (by norm_num) (le_max_left _ _)), inv_mul_cancel₀ hγ0.ne',
        Real.rpow_one] at h2
      exact (le_max_right _ _).trans h2
    have h3 : -((n : ℝ) ^ γ / 2) ≤ Real.log (ξ / 8) := by
      have hlog_inv : Real.log (ξ / 8) = -Real.log (8 / ξ) := by
        rw [← Real.log_inv]; congr 1; field_simp [hξ0.ne']
      rw [hlog_inv]; linarith
    have h4 := Real.exp_le_exp.mpr h3
    rw [Real.exp_log (by positivity)] at h4
    linarith
  -- Deduce `𝔼[α] ≤ k + n^{1/2 + γ/2}`, hence `Pr[α(G₁) > k + 2 n^{1/2 + γ/2}] ≤ ξ / 4`.
  let L_az : ℝ := (n : ℝ) ^ (1 / 2 + γ / 2)
  have hLaz_pos : 0 < L_az := Real.rpow_pos_of_pos hn_pos _
  have haz_conc := azuma_hoeffding_vertex_exposure (by omega : 1 ≤ n) hp₁0
    (hp₁_half.trans (by norm_num)) hLaz_pos (indepNum_vertexLipschitz n)
  have haz_le : erProb p₁ (fun G : Graph n => L_az ≤ |(indepNum G : ℝ) -
      erExpect p₁ (fun H : Graph n => (indepNum H : ℝ))|) ≤ ξ / 4 := by
    refine haz_conc.trans ?_
    simpa only [L_az, neg_div] using haz_tail
  have hexp_α_le : erExpect p₁ (fun H : Graph n => (indepNum H : ℝ)) ≤ (k : ℝ) + L_az := by
    by_contra hgt
    push Not at hgt
    have hsub : ∀ G : Graph n, ¬HasKIndepSet k G →
        L_az ≤ |(indepNum G : ℝ) - erExpect p₁ (fun H : Graph n => (indepNum H : ℝ))| := by
      intro G hnot
      have hlt : (indepNum G : ℝ) < (k : ℝ) := by
        have : indepNum G < k := by
          by_contra hge; push Not at hge
          exact hnot ((hasKIndepSet_iff_le_indepNum G).mpr hge)
        exact_mod_cast this
      exact le_trans (by linarith) (neg_le_abs _)
    have hfail : erProb p₁ (fun G : Graph n => ¬HasKIndepSet k G) ≤ ξ / 4 :=
      (erProb_mono hp₁0 (hp₁_half.trans (by norm_num)) hsub).trans haz_le
    rw [erProb_not, hd_ind] at hfail
    linarith
  have hE1_prob : erProb p₁ (fun G : Graph n => (k : ℝ) + 2 * L_az < (indepNum G : ℝ)) ≤ ξ / 4 := by
    have hsub : ∀ G : Graph n, (k : ℝ) + 2 * L_az < (indepNum G : ℝ) →
        L_az ≤ |(indepNum G : ℝ) - erExpect p₁ (fun H : Graph n => (indepNum H : ℝ))| := by
      intro G hG
      exact le_trans (by linarith) (le_abs_self _)
    exact (erProb_mono hp₁0 (hp₁_half.trans (by norm_num)) hsub).trans haz_le
  -- Bound 2: Isolated vertices `Pr[|isolVerts G₁| < α_iso * n] ≤ ξ / 4` (Lemma 10.2).
  have hE2_prob : erProb p₁ (fun G : Graph n => ((isolVerts G).card : ℝ) < α_iso * (n : ℝ)) ≤ ξ / 4 := by
    obtain ⟨hμ_ge, hlem102⟩ := gmz23_lemma10_2_isolated_vertices (n := n) (by omega)
      (hd₁_pos.le.trans hd_lo) (by linarith)
    let μ_v : ℝ := (n : ℝ) * (1 - p₁) ^ (n - 1)
    have hμ_ge2 : 2 * α_iso * (n : ℝ) ≤ μ_v := by
      have hexp : Real.exp (-2 * d₂) ≤ Real.exp (-2 * d) := Real.exp_le_exp.mpr (by linarith)
      have h1 : (n : ℝ) * Real.exp (-2 * d₂) ≤ μ_v :=
        (mul_le_mul_of_nonneg_left hexp hn_pos.le).trans hμ_ge
      dsimp only [α_iso]; linarith
    have hsub : ∀ G : Graph n, ((isolVerts G).card : ℝ) < α_iso * (n : ℝ) →
        ((isolVerts G).card : ℝ) ≤ μ_v / 2 := fun G hG => by linarith
    have hprob := (erProb_mono hp₁0 (hp₁_half.trans (by norm_num)) hsub).trans hlem102
    have hμ_pos : 0 < μ_v := lt_of_lt_of_le (by positivity) hμ_ge2
    have hinv_le : 4 / μ_v ≤ 4 * Real.exp (2 * d₂) / (n : ℝ) := by
      rw [div_le_div_iff₀ hμ_pos hn_pos]
      have hmul : Real.exp (-2 * d₂) * Real.exp (2 * d₂) = 1 := by
        rw [← Real.exp_add]; simp
      have h1 : (n : ℝ) * Real.exp (-2 * d₂) ≤ μ_v := by dsimp only [α_iso] at hμ_ge2; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * d₂)).le
      rw [mul_assoc, hmul, mul_one] at h2
      linarith
    have hnum_le : 4 * Real.exp (2 * d₂) / (n : ℝ) + 8 * d / (n : ℝ) ≤ ξ / 4 := by
      have hd_term : 8 * d / (n : ℝ) ≤ 8 * d₂ / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have hsum : (4 * Real.exp (2 * d₂) + 8 * d₂) / (n : ℝ) ≤ ξ / 4 := by
        rw [div_le_iff₀ hn_pos]
        have h1 : 4 * (4 * Real.exp (2 * d₂) + 8 * d₂) / ξ ≤ (n : ℝ) := by
          have := Nat.le_ceil (4 * (4 * Real.exp (2 * d₂) + 8 * d₂) / ξ)
          dsimp only [B_v] at hBv_le; push_cast at hBv_le; linarith
        have h2 := (div_le_iff₀ hξ0).mp h1
        linarith
      rw [add_div] at hsum
      linarith
    exact hprob.trans (by linarith)
  -- Bound 3: Coupling `G₁ ∪ G₂` with `p₂ = Δ / (1 - p₁)` and Lemma 10.1 on `G₂[isolVerts G₁]`.
  let p₂ : ℝ := Δ / (1 - p₁)
  have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos hn_pos _
  have hp₂_pos : 0 < p₂ := div_pos hΔ_pos h1mp₁_pos
  have hp₂_le_2Δ : p₂ ≤ 2 * Δ := by
    dsimp only [p₂]; rw [div_le_iff₀ h1mp₁_pos]; nlinarith only [h1mp₁_ge, hΔ_pos]
  have hΔ_le_p₂ : Δ ≤ p₂ := by
    dsimp only [p₂]; rw [le_div_iff₀ h1mp₁_pos]; nlinarith only [hp₁0, hΔ_pos]
  have hn_emin : max 8 C_e1 ≤ (n : ℝ) ^ e_min := by
    have h1 : (max 8 C_e1) ^ (e_min⁻¹) ≤ (n : ℝ) := by
      have := Nat.le_ceil ((max 8 C_e1) ^ (e_min⁻¹))
      dsimp only [B_e] at hBe_le; push_cast at hBe_le; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 he_min_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ he_min_pos.ne', Real.rpow_one] at h2
    exact h2
  have hn_half_m_γ : max 8 C_e1 ≤ (n : ℝ) ^ (1 / 2 - γ) :=
    hn_emin.trans (Real.rpow_le_rpow_of_exponent_le hn1R (min_le_right _ _))
  have hn_γ2 : max 8 C_e1 ≤ (n : ℝ) ^ (γ / 2) :=
    hn_emin.trans (Real.rpow_le_rpow_of_exponent_le hn1R (min_le_left _ _))
  have hnΔ_le : (n : ℝ) * Δ ≤ (max 8 C_e1)⁻¹ := by
    have hrew : (n : ℝ) * Δ = ((n : ℝ) ^ (1 / 2 - γ))⁻¹ := by
      dsimp only [Δ]
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
      congr 1; ring
    rw [hrew]
    exact inv_anti₀ (by positivity) hn_half_m_γ
  have hp₂_half : p₂ ≤ 1 / 2 := by
    have hΔ_le : Δ ≤ (8 : ℝ)⁻¹ := by
      have h1 : Δ ≤ (n : ℝ) * Δ := by nlinarith only [hn1R, hΔ_pos]
      have h2 : (max 8 C_e1)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (le_max_left _ _)
      exact h1.trans (hnΔ_le.trans h2)
    linarith
  -- For every good `G₁` (`α(G₁) ≤ k + 2 L_az` and `|isolVerts G₁| ≥ α_iso * n`), bound inner `G₂` sum.
  have hgood_G₁ : ∀ G₁ : Graph n,
      (indepNum G₁ : ℝ) ≤ (k : ℝ) + 2 * L_az →
      α_iso * (n : ℝ) ≤ ((isolVerts G₁).card : ℝ) →
      erProb p₂ (fun G₂ => HasKIndepSet k (graphUnion G₁ G₂)) ≤ ξ / 4 := by
    intro G₁ hα₁ hR₁
    have h8α : 8 / α_iso ≤ (n : ℝ) := by
      have := Nat.le_ceil (8 / α_iso); dsimp only [B_v] at hBv_le; push_cast at hBv_le; linarith
    have hC2 : 32 / (α_iso ^ 2 * ξ) ≤ (n : ℝ) ^ (γ / 2) :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans
        ((le_max_right 1 _).trans (le_max_right 8 _))).trans hn_γ2
    have hC3 : 1024 * 4 / ξ ≤ (n : ℝ) ^ (1 / 2 - γ) :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans
        ((le_max_right 1 _).trans (le_max_right 8 _))).trans hn_half_m_γ
    have h8 : 8 ≤ (n : ℝ) ^ (1 / 2 - γ) := (le_max_left 8 C_e1).trans hn_half_m_γ
    exact lemma6_1_good_G1_bound hn4 hξ0 hξ_half hγ0 hα_pos h8α hp₂_pos hp₂_half
      hΔ_le_p₂ hp₂_le_2Δ hC2 hC3 h8 G₁ hα₁ hR₁
  -- Combine the 3 bounds across `G₁` in the union coupling.
  have hq : p₁ + (1 - p₁) * p₂ = p₁ + Δ := by
    dsimp only [p₂]; field_simp [h1mp₁_pos.ne']
  exact lemma6_1_combine_coupling hp₁0 (hp₁_half.trans (by norm_num)) hp₂_pos.le
    (hp₂_half.trans (by norm_num)) hξ0 hq hE1_prob hE2_prob hgood_G₁

/-- GMZ23 Definition 3.1: a circuit `C : DeMorganAC0 N` computes `f` on average at critical window
endpoints `p₁, p₂` with jump parameter `ξ ∈ (0, 1 / 2)` and error at most `η`. -/
structure ComputesOnAverage {N : ℕ} (f : (Fin N → Bool) → Bool) (ξ η p₁ p₂ : ℝ)
    (C : DeMorganAC0 N) : Prop where
  -- Lower critical point `𝔼_{p₁}[f] = ξ`.
  expect_lo : expectP p₁ f = ξ
  -- Upper critical point `𝔼_{p₂}[f] = 1 - ξ`.
  expect_hi : expectP p₂ f = 1 - ξ
  -- Average-case error at `p₁` is at most `η`.
  err_lo : disagreeProbP p₁ C.eval f ≤ η
  -- Average-case error at `p₂` is at most `η`.
  err_hi : disagreeProbP p₂ C.eval f ≤ η

/-- Strict monotonicity of `p ↦ erProb p (HasKClique k)` on `(0, 1)` for `2 ≤ k ≤ n`. -/
private theorem hasKClique_strictMonoOn {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {a b : ℝ} (ha0 : 0 < a) (hb1 : b < 1) (hab : a < b) :
    erProb (n := n) a (HasKClique k) < erProb (n := n) b (HasKClique k) := by
  have hcl_eq : ∀ p : ℝ, expectP p (fun x : Fin (n.choose 2) → Bool =>
      hasKCliqueBool k (graphOfVec x)) = erProb (n := n) p (HasKClique k) := by
    intro p
    rw [expectP_graphOfVec]
    exact erProb_congr p fun G => by simp [hasKCliqueBool]
  have hmono_fn : ∀ (x y : Fin (n.choose 2) → Bool),
      (∀ i, x i = true → y i = true) →
      hasKCliqueBool k (graphOfVec x) = true → hasKCliqueBool k (graphOfVec y) = true := by
    intro x y hxy hx
    simp only [hasKCliqueBool, decide_eq_true_eq] at hx ⊢
    obtain ⟨S, hSc, hS⟩ := hx
    exact ⟨S, hSc, fun e he => hxy (edgeEquivFin n e) (hS e he)⟩
  have hderiv_pos : ∀ p ∈ Set.Ioo a b,
      0 < deriv (fun t => expectP t (fun x : Fin (n.choose 2) → Bool =>
        hasKCliqueBool k (graphOfVec x))) p := by
    intro p hp
    have hp0 : 0 < p := ha0.trans hp.1
    have hp1 : p < 1 := hp.2.trans hb1
    rw [(hasDerivAt_expectP (fun x : Fin (n.choose 2) → Bool =>
      hasKCliqueBool k (graphOfVec x)) p).deriv]
    have hnn : ∀ (i : Fin (n.choose 2)) (x : Fin (n.choose 2) → Bool),
        0 ≤ muPMF p x *
          ((if hasKCliqueBool k (graphOfVec (Function.update x i true)) then (1 : ℝ) else 0) -
           (if hasKCliqueBool k (graphOfVec (Function.update x i false)) then (1 : ℝ) else 0)) := by
      intro i x
      have hm : 0 ≤ muPMF p x := muPMF_nonneg hp0.le hp1.le x
      have hle : (if hasKCliqueBool k (graphOfVec (Function.update x i false)) then (1 : ℝ) else 0) ≤
          (if hasKCliqueBool k (graphOfVec (Function.update x i true)) then (1 : ℝ) else 0) := by
        by_cases hf : hasKCliqueBool k (graphOfVec (Function.update x i false)) = true
        · have ht : hasKCliqueBool k (graphOfVec (Function.update x i true)) = true :=
            hmono_fn _ _ (fun j hj => by
              by_cases hji : j = i
              · subst hji; simp
              · simpa [hji] using hj) hf
          simp [hf, ht]
        · simp [hf]; split_ifs <;> norm_num
      exact mul_nonneg hm (sub_nonneg.mpr hle)
    obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq (n := k)
      (s := (Finset.univ : Finset (Fin n)))
      (by rw [Finset.card_univ, Fintype.card_fin]; exact hkn)
    have hce_ne : (cliqueEdges S).Nonempty := by
      rw [← Finset.card_pos, card_cliqueEdges, hSc]
      exact Nat.choose_pos hk2
    obtain ⟨e₀, he₀⟩ := hce_ne
    let i₀ : Fin (n.choose 2) := edgeEquivFin n e₀
    let x₀ : Fin (n.choose 2) → Bool :=
      fun i => decide ((edgeEquivFin n).symm i ∈ (cliqueEdges S).erase e₀)
    have hfalse : hasKCliqueBool k (graphOfVec (Function.update x₀ i₀ false)) = false := by
      simp only [hasKCliqueBool, decide_eq_false_iff_not]
      rintro ⟨T, hTc, hT⟩
      have hsub : cliqueEdges T ⊆ (cliqueEdges S).erase e₀ := by
        intro e he
        have hGe := hT e he
        by_cases h1 : edgeEquivFin n e = i₀
        · simp [graphOfVec, h1] at hGe
        · simpa [graphOfVec, x₀, h1] using hGe
      have hcard_lt : (cliqueEdges T).card < (cliqueEdges S).card :=
        (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem he₀)
      rw [card_cliqueEdges, card_cliqueEdges, hTc, hSc] at hcard_lt
      exact lt_irrefl _ hcard_lt
    have htrue : hasKCliqueBool k (graphOfVec (Function.update x₀ i₀ true)) = true := by
      simp only [hasKCliqueBool, decide_eq_true_eq]
      refine ⟨S, hSc, fun e he => ?_⟩
      by_cases h1 : e = e₀
      · subst h1; simp [graphOfVec, i₀]
      · have h2 : edgeEquivFin n e ≠ i₀ := fun heq => h1 ((edgeEquivFin n).injective heq)
        simp [graphOfVec, x₀, h2, Finset.mem_erase, h1]
        exact (mem_cliqueEdges S e).mp he
    have hpos_term :
        0 < muPMF p x₀ *
          ((if hasKCliqueBool k (graphOfVec (Function.update x₀ i₀ true)) then (1 : ℝ) else 0) -
           (if hasKCliqueBool k (graphOfVec (Function.update x₀ i₀ false)) then (1 : ℝ) else 0)) := by
      rw [htrue, hfalse]
      simp only [↓reduceIte, Bool.false_eq_true, sub_zero, mul_one]
      unfold muPMF
      exact Finset.prod_pos fun j _ => by cases x₀ j <;> simp [hp0, show 0 < 1 - p by linarith]
    have hinner_pos :
        0 < ∑ x : Fin (n.choose 2) → Bool,
          muPMF p x *
            ((if hasKCliqueBool k (graphOfVec (Function.update x i₀ true)) then (1 : ℝ) else 0) -
             (if hasKCliqueBool k (graphOfVec (Function.update x i₀ false)) then (1 : ℝ) else 0)) :=
      Finset.sum_pos' (fun x _ => hnn i₀ x) ⟨x₀, Finset.mem_univ x₀, hpos_term⟩
    exact Finset.sum_pos'
      (fun i _ => Finset.sum_nonneg fun x _ => hnn i x)
      ⟨i₀, Finset.mem_univ i₀, hinner_pos⟩
  have hsm := strictMonoOn_of_deriv_pos
    (f := fun t => expectP t (fun x : Fin (n.choose 2) → Bool =>
      hasKCliqueBool k (graphOfVec x)))
    (convex_Icc a b)
    (by rw [show (fun t => expectP t (fun x : Fin (n.choose 2) → Bool =>
          hasKCliqueBool k (graphOfVec x))) =
          fun t => erProb (n := n) t (HasKClique k) from funext hcl_eq]
        exact (continuous_erProb _).continuousOn)
    (fun p hp => by rw [interior_Icc] at hp; exact hderiv_pos p hp)
  have hres := hsm (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
  dsimp only at hres
  rwa [hcl_eq a, hcl_eq b] at hres

/-- Helper converting GMZ23 Theorem 2.2's dichotomy into GMZ23 Theorem 3.4's asymptotic bounds
for linear `k`-clique. -/
private theorem linear_clique_dichotomy_step {n N d s : ℕ} (hn16 : 16 ≤ n)
    (hN_ge_n : (n : ℝ) ≤ (N : ℝ)) (hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2)
    {γ Q : ℝ} (hγ0 : 0 < γ) (hγ_small : γ < 1 / 8)
    (hQ_lo : (n : ℝ) ^ (1 / 2 - 3 * γ / 2) ≤ Q)
    (hL1 : (2 : ℝ) ^ (2 / γ) ≤ Real.logb 2 (n : ℝ))
    (hL2 : (96 / γ) ^ (2 : ℝ) ≤ Real.logb 2 (n : ℝ))
    (hL3 : (3 / (Real.log 2 / 5760) + 4) ^ ((2 * γ)⁻¹) ≤ Real.logb 2 (n : ℝ))
    (hlogn_ge : 240000 ≤ Real.logb 2 (n : ℝ))
    (hdich : Real.logb 2 Q / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) - 3 ≤ (d : ℝ) ∨
      (1 / 4 : ℝ) * Real.exp ((Real.log 2 / 5760) * Q ^ (((d + 3 : ℕ) : ℝ)⁻¹)) ≤ (s : ℝ)) :
    (1 / 4 - γ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ≤ (d : ℝ) ∨
    Real.exp ((n : ℝ) ^ ((1 / 2 - 2 * γ) / ((d + 3 : ℕ) : ℝ))) ≤ (s : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hn_pos hN_ge_n
  let c₂ : ℝ := Real.log 2 / 5760
  have hc₂_pos : 0 < c₂ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hlogN_le : Real.logb 2 (N : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hN_pos hN_le
    rw [Real.logb_pow] at h1; push_cast at h1; exact h1
  have hlln_ge : 2 / γ ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by linarith)).mpr hL1
  have hlln_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have : 0 < 2 / γ := by positivity
    linarith
  have hratio_ge : 24 / γ ≤ Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    let x : ℝ := Real.logb 2 (n : ℝ)
    have hx_pos : 0 < x := by dsimp only [x]; linarith
    have hlogx_le : Real.logb 2 x ≤ 4 * Real.sqrt x := by
      have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)]
      have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
        rw [Real.log_sqrt hx_pos.le]; ring
      have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      have hsq_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      nlinarith only [h1, h2, hlog2_lo, hsq_nn]
    have hsqrt_ge : 96 / γ ≤ Real.sqrt x := by
      have h2 : (96 / γ) ^ 2 ≤ x := by simpa [Real.rpow_two] using hL2
      exact (Real.le_sqrt (by positivity) hx_pos.le).mpr h2
    have hstep : Real.sqrt x / 4 ≤ x / Real.logb 2 x := by
      rw [div_le_div_iff₀ (by norm_num) hlln_pos]
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
      have hsq_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      nlinarith only [hlogx_le, hsq, hsq_nn]
    have hdiv : 24 / γ ≤ Real.sqrt x / 4 := by
      have h24 : 24 / γ = (96 / γ) / 4 := by ring
      linarith only [hsqrt_ge, h24]
    exact hdiv.trans (by simpa only [x] using hstep)
  rcases hdich with hd_case | hs_case
  · left
    have hlogQ_ge : (1 / 2 - 3 * γ / 2) * Real.logb 2 (n : ℝ) ≤ Real.logb 2 Q := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos hn_pos _) hQ_lo
      rwa [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at h1
    have hllN_le : Real.logb 2 (Real.logb 2 (N : ℝ)) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) + 1 := by
      have h1N : (1 : ℝ) < (N : ℝ) := by
        have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
        linarith
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (Real.logb_pos (by norm_num) h1N) hlogN_le
      rw [Real.logb_mul (by norm_num) (by linarith : Real.logb 2 (n : ℝ) ≠ 0),
        Real.logb_self_eq_one (by norm_num)] at h1
      linarith
    have hllN_pos : 0 < Real.logb 2 (Real.logb 2 (N : ℝ)) :=
      Real.logb_pos (by norm_num) (by
        have h1 : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (b := 2) (by norm_num) hn_pos hN_ge_n
        linarith)
    have hllN_mul : Real.logb 2 (Real.logb 2 (N : ℝ)) ≤
        (1 + γ / 2) * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      have : (1 : ℝ) ≤ (γ / 2) * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hlln_ge (by positivity : 0 ≤ γ / 2)
        have heq : (γ / 2) * (2 / γ) = 1 := by field_simp [hγ0.ne']
        linarith
      linarith
    have hfrac_ge :
        (1 / 4 - 7 * γ / 8) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ≤
          Real.logb 2 Q / (2 * Real.logb 2 (Real.logb 2 (N : ℝ))) := by
      have hcoef : (1 / 4 - 7 * γ / 8) * (2 * (1 + γ / 2)) ≤ 1 / 2 - 3 * γ / 2 := by
        nlinarith only [hγ0, hγ_small]
      rw [le_div_iff₀ (by positivity)]
      calc
        (1 / 4 - 7 * γ / 8) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) *
            (2 * Real.logb 2 (Real.logb 2 (N : ℝ)))
            ≤ (1 / 4 - 7 * γ / 8) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) *
                (2 * ((1 + γ / 2) * Real.logb 2 (Real.logb 2 (n : ℝ)))) := by
              refine mul_le_mul_of_nonneg_left (by linarith) ?_
              have h1 : 0 ≤ 1 / 4 - 7 * γ / 8 := by linarith
              positivity
        _ = ((1 / 4 - 7 * γ / 8) * (2 * (1 + γ / 2))) * Real.logb 2 (n : ℝ) := by
              field_simp [hlln_pos.ne']
        _ ≤ (1 / 2 - 3 * γ / 2) * Real.logb 2 (n : ℝ) :=
              mul_le_mul_of_nonneg_right hcoef (by linarith)
        _ ≤ Real.logb 2 Q := hlogQ_ge
    have hgap : 3 ≤ (γ / 8) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_left hratio_ge (by positivity : 0 ≤ γ / 8)
      have heq : (γ / 8) * (24 / γ) = 3 := by field_simp [hγ0.ne']; ring
      linarith
    linarith
  · by_cases hleft :
        (1 / 4 - γ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ≤ (d : ℝ)
    · left; exact hleft
    · right
      push Not at hleft
      have hd3_le : ((d + 3 : ℕ) : ℝ) ≤
          (1 / 4 : ℝ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
        have h3 : 3 ≤ γ * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
          have hmul := mul_le_mul_of_nonneg_left hratio_ge hγ0.le
          have heq : γ * (24 / γ) = 24 := by field_simp [hγ0.ne']
          linarith
        push_cast; linarith
      have hd3_pos : (0 : ℝ) < ((d + 3 : ℕ) : ℝ) := by positivity
      have hbuf : 3 / c₂ + 4 ≤ ((n : ℝ) ^ (γ / 2)) ^ (((d + 3 : ℕ) : ℝ)⁻¹) := by
        have hlog_ge : Real.logb 2 (3 / c₂ + 4) ≤ (γ / 2) * Real.logb 2 (n : ℝ) / ((d + 3 : ℕ) : ℝ) := by
          have h2 := Real.rpow_le_rpow (by positivity) hL3 (by positivity : (0 : ℝ) ≤ 2 * γ)
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity), Real.rpow_one] at h2
          have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
          rw [Real.logb_rpow_eq_mul_logb_of_pos (by linarith)] at h3
          have h4 : 2 * γ * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤
              (γ / 2) * Real.logb 2 (n : ℝ) / ((d + 3 : ℕ) : ℝ) := by
            rw [le_div_iff₀ hd3_pos]
            calc
              2 * γ * Real.logb 2 (Real.logb 2 (n : ℝ)) * ((d + 3 : ℕ) : ℝ)
                  ≤ 2 * γ * Real.logb 2 (Real.logb 2 (n : ℝ)) *
                      ((1 / 4 : ℝ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)))) :=
                    mul_le_mul_of_nonneg_left hd3_le (by positivity)
              _ = (γ / 2) * Real.logb 2 (n : ℝ) := by field_simp [hlln_pos.ne']; ring
          exact h3.trans h4
        have hpow_eq : ((n : ℝ) ^ (γ / 2)) ^ (((d + 3 : ℕ) : ℝ)⁻¹) =
            (2 : ℝ) ^ ((γ / 2) * Real.logb 2 (n : ℝ) / ((d + 3 : ℕ) : ℝ)) := by
          rw [← Real.rpow_mul hn_pos.le]
          have hn2 : (n : ℝ) = (2 : ℝ) ^ (Real.logb 2 (n : ℝ)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
          conv_lhs => rw [hn2]
          rw [← Real.rpow_mul (by norm_num)]
          congr 1; ring
        rw [hpow_eq]
        exact (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp hlog_ge
      have hQ_rpow :
          (3 / c₂ + 4) * (n : ℝ) ^ ((1 / 2 - 2 * γ) / ((d + 3 : ℕ) : ℝ)) ≤
            Q ^ (((d + 3 : ℕ) : ℝ)⁻¹) := by
        have hsplit : (n : ℝ) ^ (1 / 2 - 3 * γ / 2) =
            (n : ℝ) ^ (γ / 2) * (n : ℝ) ^ (1 / 2 - 2 * γ) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
        have hr1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hn_pos _).le hQ_lo (inv_nonneg.mpr hd3_pos.le)
        rw [hsplit, Real.mul_rpow (Real.rpow_pos_of_pos hn_pos _).le (Real.rpow_pos_of_pos hn_pos _).le] at hr1
        have hr2 : ((n : ℝ) ^ (1 / 2 - 2 * γ)) ^ (((d + 3 : ℕ) : ℝ)⁻¹) =
            (n : ℝ) ^ ((1 / 2 - 2 * γ) / ((d + 3 : ℕ) : ℝ)) := by
          rw [← Real.rpow_mul hn_pos.le]; congr 1
        rw [hr2] at hr1
        exact (mul_le_mul_of_nonneg_right hbuf (Real.rpow_pos_of_pos hn_pos _).le).trans hr1
      have hbase_ge1 : 1 ≤ (n : ℝ) ^ ((1 / 2 - 2 * γ) / ((d + 3 : ℕ) : ℝ)) :=
        Real.one_le_rpow hn1R (div_nonneg (by linarith) hd3_pos.le)
      have hexp_in :
          (n : ℝ) ^ ((1 / 2 - 2 * γ) / ((d + 3 : ℕ) : ℝ)) + 2 ≤
            c₂ * Q ^ (((d + 3 : ℕ) : ℝ)⁻¹) := by
        have hmul := mul_le_mul_of_nonneg_left hQ_rpow hc₂_pos.le
        have hrew : c₂ * ((3 / c₂ + 4) * (n : ℝ) ^ ((1 / 2 - 2 * γ) / ((d + 3 : ℕ) : ℝ))) =
            (3 + 4 * c₂) * (n : ℝ) ^ ((1 / 2 - 2 * γ) / ((d + 3 : ℕ) : ℝ)) := by
          field_simp [hc₂_pos.ne']
        rw [hrew] at hmul
        nlinarith only [hmul, hbase_ge1, hc₂_pos]
      have hexp2_ge4 : (4 : ℝ) ≤ Real.exp 2 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
        rw [← Real.exp_nat_mul] at hsq
        norm_num at hsq
        exact hsq
      have hstep :
          Real.exp ((n : ℝ) ^ ((1 / 2 - 2 * γ) / ((d + 3 : ℕ) : ℝ))) ≤
            (1 / 4 : ℝ) * Real.exp (c₂ * Q ^ (((d + 3 : ℕ) : ℝ)⁻¹)) := by
        have h1 := Real.exp_le_exp.mpr hexp_in
        rw [Real.exp_add] at h1
        have h2 : 4 * Real.exp ((n : ℝ) ^ ((1 / 2 - 2 * γ) / ((d + 3 : ℕ) : ℝ))) ≤
            Real.exp ((n : ℝ) ^ ((1 / 2 - 2 * γ) / ((d + 3 : ℕ) : ℝ))) * Real.exp 2 := by
          have hexp_p := Real.exp_pos ((n : ℝ) ^ ((1 / 2 - 2 * γ) / ((d + 3 : ℕ) : ℝ)))
          nlinarith only [hexp2_ge4, hexp_p]
        linarith
      exact hstep.trans hs_case

/-- Lower bound `Q := δ * (1 - p_c) / (ε * log₂(1 / β)) ≥ n^{1/2 - 3γ/2} ≥ 1` for Theorem 3.4. -/
private theorem linear_clique_Q_lower_bound {n N : ℕ} {γ δ d₁ p_c ε Δ : ℝ}
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hn1R : (1 : ℝ) ≤ (n : ℝ))
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2)
    (hγ0 : 0 < γ) (hγ_small : γ < 1 / 8)
    (hδ_pos : 0 < δ) (hd₁_pos : 0 < d₁)
    (hε_pos : 0 < ε) (hΔ_pos : 0 < Δ) (hε_le_Δ : ε ≤ Δ)
    (hΔ_eq : Δ = (n : ℝ) ^ (-(3 / 2 : ℝ) + γ / 2))
    (h1mpc_ge : d₁ / (n : ℝ) ≤ 1 - p_c)
    (hβ_eq : min p_c (1 - p_c) = 1 - p_c)
    (hβ_poly : (N : ℝ) ^ (-(2 : ℝ)) ≤ min p_c (1 - p_c))
    (hpc_ge_half : 1 / 2 ≤ p_c)
    (hlogn_ge : 240000 ≤ Real.logb 2 (n : ℝ))
    (hK1 : (32 / γ) * (4 / (δ * d₁)) ≤ (n : ℝ) ^ (3 * γ / 4)) :
    (n : ℝ) ^ (1 / 2 - 3 * γ / 2) ≤
      δ * (1 - p_c) / (ε * Real.logb 2 (1 / min p_c (1 - p_c))) ∧
    1 ≤ δ * (1 - p_c) / (ε * Real.logb 2 (1 / min p_c (1 - p_c))) := by
  let β := min p_c (1 - p_c)
  let Q := δ * (1 - p_c) / (ε * Real.logb 2 (1 / β))
  have hβ_pos : 0 < β := by
    dsimp only [β]; rw [hβ_eq]
    exact lt_of_lt_of_le (div_pos hd₁_pos hn_pos) h1mpc_ge
  have hlogβ_le : Real.logb 2 (1 / β) ≤ 2 * Real.logb 2 (N : ℝ) := by
    have h1 : 1 / β ≤ (N : ℝ) ^ (2 : ℝ) := by
      rw [div_le_iff₀ hβ_pos]
      have hmul : (N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(2 : ℝ)) = 1 := by
        rw [← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
      have h2 := mul_le_mul_of_nonneg_left hβ_poly (Real.rpow_pos_of_pos hN_pos 2).le
      dsimp only [β]; linarith
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
    rwa [Real.logb_rpow_eq_mul_logb_of_pos hN_pos] at h2
  have hlogN_le : Real.logb 2 (N : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hN_pos hN_le
    rw [Real.logb_pow] at h1
    push_cast at h1; exact h1
  have hlogβ_le_4logn : Real.logb 2 (1 / β) ≤ 4 * Real.logb 2 (n : ℝ) := by linarith
  have hlogβ_pos : 0 < Real.logb 2 (1 / β) := by
    have hβ_half : β ≤ 1 / 2 := by dsimp only [β]; rw [hβ_eq]; linarith
    have h1 : (2 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ_pos]; linarith
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h1
    rw [Real.logb_self_eq_one (by norm_num)] at h2
    linarith
  have hlogn_le_pow : Real.logb 2 (n : ℝ) ≤ (8 / γ) * (n : ℝ) ^ (γ / 4) := by
    have h1 : Real.log ((n : ℝ) ^ (γ / 4)) ≤ (n : ℝ) ^ (γ / 4) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (γ / 4))]
    rw [Real.log_rpow hn_pos] at h1
    have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2 : Real.log (n : ℝ) ≤ (4 / γ) * (n : ℝ) ^ (γ / 4) := by
      rw [show (4 / γ) * (n : ℝ) ^ (γ / 4) = (n : ℝ) ^ (γ / 4) / (γ / 4) by ring]
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have hpow_nn : 0 ≤ (4 / γ) * (n : ℝ) ^ (γ / 4) := by positivity
    have h8 : (8 / γ) * (n : ℝ) ^ (γ / 4) = 2 * ((4 / γ) * (n : ℝ) ^ (γ / 4)) := by ring
    rw [h8]
    nlinarith only [h2, hlog2_lo, hpow_nn]
  have hQ_lo : (n : ℝ) ^ (1 / 2 - 3 * γ / 2) ≤ Q := by
    have hnum : δ * (d₁ / (n : ℝ)) ≤ δ * (1 - p_c) :=
      mul_le_mul_of_nonneg_left h1mpc_ge hδ_pos.le
    have hden : ε * Real.logb 2 (1 / β) ≤ Δ * (4 * Real.logb 2 (n : ℝ)) :=
      mul_le_mul hε_le_Δ hlogβ_le_4logn hlogβ_pos.le hΔ_pos.le
    have hQ1 : δ * d₁ / (4 * ((n : ℝ) * Δ) * Real.logb 2 (n : ℝ)) ≤ Q := by
      dsimp only [Q]
      have hrew : δ * d₁ / (4 * ((n : ℝ) * Δ) * Real.logb 2 (n : ℝ)) =
          (δ * (d₁ / (n : ℝ))) / (Δ * (4 * Real.logb 2 (n : ℝ))) := by
        field_simp [hn_pos.ne', hΔ_pos.ne', (show (0 : ℝ) < Real.logb 2 (n : ℝ) by linarith).ne']
      rw [hrew]
      exact div_le_div₀ (mul_nonneg hδ_pos.le ((div_pos hd₁_pos hn_pos).le.trans h1mpc_ge))
        hnum (mul_pos hε_pos hlogβ_pos) hden
    have hnΔ : (n : ℝ) * Δ = (n : ℝ) ^ (-(1 / 2 : ℝ) + γ / 2) := by
      rw [hΔ_eq]
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      congr 1; ring
    have hden_bd : 4 * ((n : ℝ) * Δ) * Real.logb 2 (n : ℝ) ≤
        δ * d₁ * (n : ℝ) ^ (-(1 / 2 : ℝ) + 3 * γ / 2) := by
      have hmul1 : 4 * Real.logb 2 (n : ℝ) ≤ (32 / γ) * (n : ℝ) ^ (γ / 4) := by
        rw [show (32 / γ) * (n : ℝ) ^ (γ / 4) = 4 * ((8 / γ) * (n : ℝ) ^ (γ / 4)) by ring]
        linarith only [hlogn_le_pow]
      have hmul2 : (32 / γ) ≤ δ * d₁ * (n : ℝ) ^ (3 * γ / 4) := by
        have h1 : (32 / γ) * 4 ≤ (δ * d₁) * (n : ℝ) ^ (3 * γ / 4) := by
          have hm := mul_le_mul_of_nonneg_left hK1 (show 0 ≤ δ * d₁ by positivity)
          have heq : δ * d₁ * ((32 / γ) * (4 / (δ * d₁))) = (32 / γ) * 4 := by
            field_simp [hδ_pos.ne', hd₁_pos.ne']
          linarith only [hm, heq]
        have h32pos : (0 : ℝ) < 32 / γ := div_pos (by norm_num) hγ0
        linarith only [h1, h32pos]
      have hprod : 4 * Real.logb 2 (n : ℝ) ≤ δ * d₁ * (n : ℝ) ^ γ := by
        calc
          4 * Real.logb 2 (n : ℝ) ≤ (32 / γ) * (n : ℝ) ^ (γ / 4) := hmul1
          _ ≤ (δ * d₁ * (n : ℝ) ^ (3 * γ / 4)) * (n : ℝ) ^ (γ / 4) :=
                mul_le_mul_of_nonneg_right hmul2 (Real.rpow_pos_of_pos hn_pos _).le
          _ = δ * d₁ * (n : ℝ) ^ γ := by
                rw [mul_assoc, ← Real.rpow_add hn_pos, show 3 * γ / 4 + γ / 4 = γ by ring]
      calc
        4 * ((n : ℝ) * Δ) * Real.logb 2 (n : ℝ)
            = ((n : ℝ) * Δ) * (4 * Real.logb 2 (n : ℝ)) := by ring
        _ ≤ ((n : ℝ) * Δ) * (δ * d₁ * (n : ℝ) ^ γ) :=
              mul_le_mul_of_nonneg_left hprod (mul_nonneg hn_pos.le hΔ_pos.le)
        _ = δ * d₁ * (n : ℝ) ^ (-(1 / 2 : ℝ) + 3 * γ / 2) := by
              rw [hnΔ, ← mul_assoc, mul_comm ((n : ℝ) ^ (-(1 / 2 : ℝ) + γ / 2)) (δ * d₁),
                mul_assoc, ← Real.rpow_add hn_pos,
                show -(1 / 2 : ℝ) + γ / 2 + γ = -(1 / 2 : ℝ) + 3 * γ / 2 by ring]
    have hstep : (n : ℝ) ^ (1 / 2 - 3 * γ / 2) ≤
        δ * d₁ / (4 * ((n : ℝ) * Δ) * Real.logb 2 (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        (n : ℝ) ^ (1 / 2 - 3 * γ / 2) * (4 * ((n : ℝ) * Δ) * Real.logb 2 (n : ℝ))
            ≤ (n : ℝ) ^ (1 / 2 - 3 * γ / 2) *
                (δ * d₁ * (n : ℝ) ^ (-(1 / 2 : ℝ) + 3 * γ / 2)) :=
              mul_le_mul_of_nonneg_left hden_bd (Real.rpow_pos_of_pos hn_pos _).le
        _ = δ * d₁ := by
              rw [← mul_assoc, mul_comm ((n : ℝ) ^ (1 / 2 - 3 * γ / 2)) (δ * d₁),
                mul_assoc, ← Real.rpow_add hn_pos]
              have hexp : 1 / 2 - 3 * γ / 2 + (-(1 / 2 : ℝ) + 3 * γ / 2) = 0 := by ring
              rw [hexp, Real.rpow_zero, mul_one]
    exact hstep.trans hQ1
  exact ⟨hQ_lo, (Real.one_le_rpow hn1R (by linarith only [hγ_small])).trans hQ_lo⟩

/-- **GMZ23 Theorem 3.4 (Average-Case `AC⁰` Lower Bound for Linear-Sized `k = Θ(n)` Cliques):**
For any `0 < c_lo ≤ c_hi < 1`, `ξ ∈ (0, 1 / 2)`, and arbitrarily small `γ ∈ (0, 1 / 8)`, there
exists `N₀ : ℕ` such that for all `n ≥ N₀`, all `k` with `c_lo * n ≤ k ≤ c_hi * n`, all
`p₁, p₂ ∈ (0, 1)`, and every well-formed `DeMorganAC0 (n.choose 2)` circuit `C` of depth `≤ d`
and size `≤ s` (`1 ≤ s`) computing `k`-clique on average at `(p₁, p₂)` with error
`η ≤ (1 - 2 * ξ) / 4`:
1. Either `(1 / 4 - γ) * Real.logb 2 n / Real.logb 2 (Real.logb 2 n) ≤ d`, OR
2. `Real.exp ((n : ℝ) ^ ((1 / 2 - 2 * γ) / (d + 3))) ≤ s`. -/
theorem gmz23_linear_clique_ac0_lb {c_lo c_hi ξ γ : ℝ}
    (hc_lo : 0 < c_lo) (hc_le : c_lo ≤ c_hi) (hc_hi : c_hi < 1)
    (hξ0 : 0 < ξ) (hξ_half : ξ < 1 / 2)
    (hγ0 : 0 < γ) (hγ_small : γ < 1 / 8) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ (n k d s : ℕ), N₀ ≤ n →
      c_lo * (n : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ c_hi * (n : ℝ) → 1 ≤ s →
      ∀ (C : DeMorganAC0 (n.choose 2)), C.WellFormed → C.depth ≤ d → C.gates.length ≤ s →
      ∀ {p₁ p₂ η : ℝ}, 0 < p₁ → p₁ < 1 → 0 < p₂ → p₂ < 1 → η ≤ (1 - 2 * ξ) / 4 →
      ComputesOnAverage (fun x => hasKCliqueBool k (graphOfVec x)) ξ η p₁ p₂ C →
      (1 / 4 - γ) * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ≤ (d : ℝ) ∨
      Real.exp ((n : ℝ) ^ ((1 / 2 - 2 * γ) / ((d + 3 : ℕ) : ℝ))) ≤ (s : ℝ) := by
  let γ' : ℝ := γ / 2
  have hγ'0 : 0 < γ' := by dsimp only [γ']; linarith
  have hγ'_half : γ' < 1 / 2 := by dsimp only [γ']; linarith
  obtain ⟨d₁, d₂, N₁, hd₁_pos, hd₁_le_d₂, hN₁4, hlem61⟩ :=
    gmz23_lemma6_1_linear_clique hc_lo hc_le hc_hi hξ0 hξ_half hγ'0 hγ'_half
  let δ : ℝ := (1 - 2 * ξ) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  -- Choose a single explicit `N₀` large enough for all asymptotic comparisons.
  let c₂ : ℝ := Real.log 2 / 5760
  have hc₂_pos : 0 < c₂ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let B_1 : ℕ := Nat.ceil (4 * d₂) + Nat.ceil (2 / c_lo) + Nat.ceil (12 / d₁) +
    Nat.ceil ((12 / d₁) ^ ((1 / 2 - γ')⁻¹)) + 16
  let L_thr : ℝ := max 240000 (max ((2 : ℝ) ^ (2 / γ))
    (max ((96 / γ) ^ (2 : ℝ)) ((3 / c₂ + 4) ^ ((2 * γ)⁻¹))))
  let B_2 : ℕ := Nat.ceil ((2 : ℝ) ^ L_thr) + 1
  let K_exp : ℝ := max 16 ((32 / γ) * (4 / (δ * d₁)))
  let B_3 : ℕ := Nat.ceil (K_exp ^ ((3 * γ / 4)⁻¹)) + 1
  let N₀ : ℕ := max N₁ (max B_1 (max B_2 B_3))
  refine ⟨N₀, le_trans (by omega : 16 ≤ B_1) ((le_max_left _ _).trans (le_max_right _ _)),
    fun n k d s hn hk_lo hk_hi hs C hwf hdep hlen p₁ p₂ η hp₁0 hp₁1 hp₂0 hp₂1 hη hcomp => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hB1 : (B_1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((le_max_left B_1 _).trans (le_max_right N₁ _)).trans hn
  have hB2 : (B_2 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((le_max_left B_2 B_3).trans ((le_max_right B_1 _).trans (le_max_right N₁ _))).trans hn
  have hB3 : (B_3 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast ((le_max_right B_2 B_3).trans ((le_max_right B_1 _).trans (le_max_right N₁ _))).trans hn
  have hn16 : 16 ≤ n := by
    have : 16 ≤ B_1 := by dsimp only [B_1]; omega
    exact this.trans ((le_max_left B_1 _).trans ((le_max_right N₁ _).trans hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  -- Translate `expectP` hypotheses on `hasKCliqueBool` to `erProb` on `HasKClique k`.
  have hcl_eq : ∀ p : ℝ, expectP p (fun x : Fin (n.choose 2) → Bool => hasKCliqueBool k (graphOfVec x)) =
      erProb (n := n) p (HasKClique k) := by
    intro p
    rw [expectP_graphOfVec]
    exact erProb_congr p fun G => by simp [hasKCliqueBool]
  have hp₁_cl : erProb (n := n) p₁ (HasKClique k) = ξ := by rw [← hcl_eq p₁]; exact hcomp.expect_lo
  have hp₂_cl : erProb (n := n) p₂ (HasKClique k) = 1 - ξ := by rw [← hcl_eq p₂]; exact hcomp.expect_hi
  -- Apply Lemma 6.1 to `d_crit := (1 - p₂) * n` so `p₂ = 1 - d_crit / n`.
  obtain ⟨_, h61_all⟩ := hlem61 n k hn1 hk_lo hk_hi
  let d_crit : ℝ := (1 - p₂) * (n : ℝ)
  have hd_crit_eq : 1 - d_crit / (n : ℝ) = p₂ := by
    dsimp only [d_crit]; field_simp [hn_pos.ne']; ring
  have hd_crit_0 : 0 ≤ d_crit := by dsimp only [d_crit]; nlinarith only [hp₂1, hn_pos]
  have hd_crit_n : d_crit ≤ (n : ℝ) := by dsimp only [d_crit]; nlinarith only [hp₂0, hn_pos]
  obtain ⟨hd_lo, hd_hi, hlow_cl⟩ := h61_all d_crit hd_crit_0 hd_crit_n (hd_crit_eq.symm ▸ hp₂_cl)
  -- Since `erProb (p₂ - n^{-3/2+γ'}) ≤ ξ = erProb p₁ < 1 - ξ = erProb p₂`, monotonicity forces
  -- `p₂ - n^{-3/2+γ'} ≤ p₁ < p₂`.
  let Δ : ℝ := (n : ℝ) ^ (-(3 / 2 : ℝ) + γ')
  have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos hn_pos _
  have hp₁_lt_p₂ : p₁ < p₂ := by
    by_contra hge
    push Not at hge
    have h1 : erProb (n := n) (1 - p₂) (HasKIndepSet k) ≤
        erProb (n := n) (1 - p₁) (HasKIndepSet k) :=
      erProb_hasKIndepSet_antitone (by linarith) (by linarith) (by linarith)
    rw [← erProb_hasKClique_eq_comp, ← erProb_hasKClique_eq_comp, hp₁_cl, hp₂_cl] at h1
    linarith
  have hp₂_sub_le_p₁ : p₂ - Δ ≤ p₁ := by
    by_contra hlt
    push Not at hlt
    have hlow' : erProb (n := n) (p₂ - Δ) (HasKClique k) ≤ ξ := by rwa [hd_crit_eq] at hlow_cl
    have hk2 : 2 ≤ k := by
      have h1 : 2 / c_lo ≤ (n : ℝ) := by
        have := Nat.le_ceil (2 / c_lo); dsimp only [B_1] at hB1; push_cast at hB1; linarith
      have h2 : (2 : ℝ) ≤ (n : ℝ) * c_lo := (div_le_iff₀ hc_lo).mp h1
      have h3 : (2 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast h3
    have hkn : k ≤ n := by
      have h1 : (k : ℝ) ≤ (n : ℝ) := hk_hi.trans (by nlinarith only [hc_hi, hn_pos])
      exact_mod_cast h1
    have hstrict := hasKClique_strictMonoOn hk2 hkn hp₁0 (by linarith : p₂ - Δ < 1) hlt
    linarith
  -- Set up sharp-threshold parameters `(p_c, ε, δ)` for `gmz23_sharp_threshold_ac0_lb`.
  let p_c : ℝ := (p₁ + p₂) / 2
  let ε : ℝ := (p₂ - p₁) / (2 * p_c)
  have hpc_pos : 0 < p_c := by dsimp only [p_c]; linarith
  have hpc_lt : p_c < 1 := by dsimp only [p_c]; linarith
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  have h1p : (1 + ε) * p_c = p₂ := by dsimp only [ε, p_c]; field_simp [hpc_pos.ne']; ring
  have h1m : (1 - ε) * p_c = p₁ := by dsimp only [ε, p_c]; field_simp [hpc_pos.ne']; ring
  have hjump : δ ≤ |expectP ((1 + ε) * p_c) C.eval - expectP ((1 - ε) * p_c) C.eval| := by
    rw [h1p, h1m]
    have h1 := abs_expectP_sub_le_disagreeProbP hp₁0.le hp₁1.le C.eval
      (fun x => hasKCliqueBool k (graphOfVec x))
    have h2 := abs_expectP_sub_le_disagreeProbP hp₂0.le hp₂1.le C.eval
      (fun x => hasKCliqueBool k (graphOfVec x))
    have he1 := hcomp.expect_lo
    have he2 := hcomp.expect_hi
    have herr1 := hcomp.err_lo
    have herr2 := hcomp.err_hi
    have h1' := (abs_le.mp (h1.trans herr1)).2
    have h2' := (abs_le.mp (h2.trans herr2)).1
    dsimp only [δ]
    exact le_trans (by linarith) (le_abs_self _)
  -- Verify `p_c ≥ 1/2`, `1 - p_c ≥ d₁ / n`, `ε ≤ Δ`, `ε * p_c ≤ (1 - p_c) / 6`, `β ≥ N^{-2}`.
  have h1mpc_ge : d₁ / (n : ℝ) ≤ 1 - p_c := by
    have : 1 - p₂ = d_crit / (n : ℝ) := by dsimp only [d_crit]; field_simp [hn_pos.ne']
    have h2 : d₁ / (n : ℝ) ≤ 1 - p₂ := by rw [this]; exact div_le_div_of_nonneg_right hd_lo hn_pos.le
    dsimp only [p_c]; linarith
  have h1mpc_le : 1 - p_c ≤ (d₂ + 1) / (n : ℝ) := by
    have h1 : 1 - p₂ ≤ d₂ / (n : ℝ) := by
      have : 1 - p₂ = d_crit / (n : ℝ) := by dsimp only [d_crit]; field_simp [hn_pos.ne']
      rw [this]; exact div_le_div_of_nonneg_right hd_hi hn_pos.le
    have hΔ_le_invn : Δ ≤ 1 / (n : ℝ) := by
      dsimp only [Δ]
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)
    dsimp only [p_c]
    have : p₂ - p₁ ≤ Δ := by linarith
    have : 1 - p_c = (1 - p₂) + (p₂ - p₁) / 2 := by dsimp only [p_c]; ring
    linarith [show (d₂ + 1) / (n : ℝ) = d₂ / (n : ℝ) + 1 / (n : ℝ) by ring]
  have hpc_ge_half : 1 / 2 ≤ p_c := by
    have h4d2 : 4 * d₂ + 16 ≤ (n : ℝ) := by
      have := Nat.le_ceil (4 * d₂); dsimp only [B_1] at hB1; push_cast at hB1; linarith
    have h2 : (d₂ + 1) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hn_pos]; linarith
    linarith
  have hεp_le_halfΔ : ε * p_c ≤ Δ / 2 := by
    have heq : ε * p_c = (p₂ - p₁) / 2 := by dsimp only [ε]; field_simp [hpc_pos.ne']
    rw [heq]; linarith
  have hε_le_Δ : ε ≤ Δ := by
    have hmul : ε * (1 / 2) ≤ ε * p_c := mul_le_mul_of_nonneg_left hpc_ge_half hε_pos.le
    linarith
  have hΔ_ratio : Δ ≤ d₁ / (12 * (n : ℝ)) := by
    have h1 : (12 / d₁) ^ ((1 / 2 - γ')⁻¹) ≤ (n : ℝ) := by
      have := Nat.le_ceil ((12 / d₁) ^ ((1 / 2 - γ')⁻¹))
      dsimp only [B_1] at hB1; push_cast at hB1; linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 2 - γ' by linarith)
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one] at h2
    have h3 : (n : ℝ) * Δ = ((n : ℝ) ^ (1 / 2 - γ'))⁻¹ := by
      dsimp only [Δ]
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
      congr 1; ring
    have h4 : (n : ℝ) * Δ ≤ d₁ / 12 := by
      rw [h3]
      have hinv := inv_anti₀ (by positivity) h2
      simpa [inv_div] using hinv
    rw [le_div_iff₀ (by positivity)]; linarith
  have hε_sym : ε * p_c ≤ (1 - p_c) / 6 := by
    have : Δ / 2 ≤ d₁ / (24 * (n : ℝ)) := by
      rw [show d₁ / (24 * (n : ℝ)) = (d₁ / (12 * (n : ℝ))) / 2 by ring]; linarith
    have h2 : d₁ / (24 * (n : ℝ)) ≤ (1 - p_c) / 6 := by
      have : d₁ / (24 * (n : ℝ)) = (d₁ / (n : ℝ)) / 24 := by ring
      rw [this]; linarith
    linarith
  have hε_le : ε ≤ 1 / 6 := by
    have hmul : ε * (1 / 2) ≤ ε * p_c := mul_le_mul_of_nonneg_left hpc_ge_half hε_pos.le
    linarith
  -- Bound `N = n.choose 2` and verify `β ≥ N^(-2)` and `gmz23_N_large_of_logb_ge` with `K = 2`.
  let N : ℕ := n.choose 2
  have hN_ge : (n : ℝ) ^ 2 / 4 ≤ (N : ℝ) := by
    have h1 : N = n * (n - 1) / 2 := Nat.choose_two_right n
    have h2 : 2 * N = n * (n - 1) := by
      rw [h1, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have h2R : 2 * (N : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [← hsub]; exact_mod_cast h2
    have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    nlinarith only [h2R, hn16R]
  have hN_le : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : N = n * (n - 1) / 2 := Nat.choose_two_right n
    have h2 : N ≤ n * n := by rw [h1]; exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have : (N : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h2
    linarith [sq (n : ℝ)]
  have hN_ge_n : (n : ℝ) ≤ (N : ℝ) := by
    have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    nlinarith only [hN_ge, hn16R]
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hn_pos hN_ge_n
  have hlogn_ge_Lthr : L_thr ≤ Real.logb 2 (n : ℝ) := by
    have h1 : (2 : ℝ) ^ L_thr ≤ (n : ℝ) := by
      have := Nat.le_ceil ((2 : ℝ) ^ L_thr)
      dsimp only [B_2] at hB2; push_cast at hB2; linarith
    exact (Real.le_logb_iff_rpow_le (by norm_num) hn_pos).mpr h1
  have hlogn_ge : 240000 ≤ Real.logb 2 (n : ℝ) := (le_max_left _ _).trans hlogn_ge_Lthr
  have hN_large := gmz23_N_large_of_logb_ge (N := N) (K := 2) (by norm_num)
    (by have h1 : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (N : ℝ) :=
          Real.logb_le_logb_of_le (b := 2) (by norm_num) hn_pos hN_ge_n
        linarith)
  -- `β = 1 - p_c ≥ d₁ / n ≥ N^{-2}`.
  have hβ_eq : min p_c (1 - p_c) = 1 - p_c := min_eq_right (by linarith)
  have hβ_poly : (N : ℝ) ^ (-(2 : ℝ)) ≤ min p_c (1 - p_c) := by
    rw [hβ_eq]
    have hinv : (N : ℝ) ^ (-(2 : ℝ)) = ((N : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hN_pos.le, Real.rpow_two]
    rw [hinv]
    have hN2 : (n : ℝ) / d₁ ≤ (N : ℝ) ^ 2 := by
      have h1 : (12 / d₁) ≤ (n : ℝ) := by
        have := Nat.le_ceil (12 / d₁); dsimp only [B_1] at hB1; push_cast at hB1; linarith
      have h2 : (n : ℝ) / d₁ ≤ (n : ℝ) ^ 2 := by
        rw [div_le_iff₀ hd₁_pos]
        have hmul := (div_le_iff₀ hd₁_pos).mp h1
        nlinarith only [hmul, hn_pos, hd₁_pos]
      exact h2.trans (pow_le_pow_left₀ hn_pos.le hN_ge_n 2)
    have hstep := inv_anti₀ (by positivity) hN2
    rw [inv_div] at hstep
    exact hstep.trans h1mpc_ge
  -- Lower bound `Q := δ * (1 - p_c) / (ε * log₂(1 / β))` by `n^{1/2 - 3γ/2}` (and hence `≥ 1`).
  let β := min p_c (1 - p_c)
  let Q := δ * (1 - p_c) / (ε * Real.logb 2 (1 / β))
  have hQ_res := linear_clique_Q_lower_bound hn_pos hn1R hN_pos hN_le hγ0 hγ_small hδ_pos hd₁_pos
    hε_pos hΔ_pos hε_le_Δ rfl h1mpc_ge hβ_eq hβ_poly hpc_ge_half hlogn_ge
    (show (32 / γ) * (4 / (δ * d₁)) ≤ (n : ℝ) ^ (3 * γ / 4) by
      have hn_3γ4_ge : K_exp ≤ (n : ℝ) ^ (3 * γ / 4) := by
        have h1 : K_exp ^ ((3 * γ / 4)⁻¹) ≤ (n : ℝ) := by
          have := Nat.le_ceil (K_exp ^ ((3 * γ / 4)⁻¹))
          dsimp only [B_3] at hB3; push_cast at hB3; linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 3 * γ / 4)
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity), Real.rpow_one] at h2
        exact h2
      exact (le_max_right _ _).trans hn_3γ4_ge)
  have hQ_lo : (n : ℝ) ^ (1 / 2 - 3 * γ / 2) ≤ Q := hQ_res.1
  have hQ_ge1 : 1 ≤ Q := hQ_res.2
  have hL1 : (2 : ℝ) ^ (2 / γ) ≤ Real.logb 2 (n : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlogn_ge_Lthr
  have hL2 : (96 / γ) ^ (2 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hlogn_ge_Lthr
  have hL3 : (3 / c₂ + 4) ^ ((2 * γ)⁻¹) ≤ Real.logb 2 (n : ℝ) :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hlogn_ge_Lthr
  have hdich := gmz23_sharp_threshold_ac0_lb hs C hwf hdep hlen hpc_pos hpc_lt hε_pos hε_le hε_sym
    hδ_pos hjump hN_large hβ_poly hQ_ge1
  exact linear_clique_dichotomy_step hn16 hN_ge_n hN_le hγ0 hγ_small hQ_lo hL1 hL2 hL3 hlogn_ge
    hdich

end PNP.GMZ23LinearCliqueThresholdCore
