/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.HR15MediumFanInCore

/-!
# Medium Fan-In Formula Lower Bounds (`Theorem 3`), Depth-2 Lower Bound (`Theorem 2`), & Exponential Separation

This module is the second of four modules formalizing Pavel Hrubeš and Anup Rao, *Circuits with
Medium Fan-In*, *30th Conference on Computational Complexity (CCC 2015)*, LIPIcs Vol. 33,
pp. 381–391 (`https://doi.org/10.4230/LIPIcs.CCC.2015.381`; ECCC Report TR14-020,
`https://eccc.weizmann.ac.il/report/2014/020/`).

Building on `PNP.HR15MediumFanInCore`, it establishes:

1. **`Claim 1` (`hr15_claim1_tree_bound`, `hr15_claim1_formula_subfuncs`):**
   - Sharp rooted-tree contraction bound `|T| ≤ 4m - 2 < 4m` for every rooted tree with `m ≥ 1`
     leaves and no adjacent unary vertices (strengthening the paper's `|T| ≤ 4m`).
   - Direct structural-induction `S`-subfunction ceiling via post-composition closure `sClosure`:
     every fan-in-`k` formula with `m ≥ 1` leaves in `S` has at most `2 ^ ((k + 2) * m - k) ≤
     2 ^ (4 * m * k)` distinct `S`-subfunctions (for all `k ≥ 1`, requiring no `k ≥ 3` restriction).
2. **`Theorem 3` (`hr15_theorem3_formula_nechiporuk_lb`):**
   - Defines explicit element distinctness `elemDistinctFn n` partitioning `n` bits into
     `r = n / (2 * ⌈log₂ n⌉)` blocks of width `w = 2 * ⌈log₂ n⌉`.
   - Proves the exact `Nat` binomial lower bound `M ^ t ≤ Nat.choose M t * t ^ t` (`1 ≤ t ≤ M`),
     deduces `n ^ (r - 1) ≤ numSubfuncs (edBlock n j) (elemDistinctFn n)` for every block `j`, and
     proves the generalized Nechiporuk lower bound `n ^ 2 ≤ 256 * k * ⌈log₂ n⌉ * F.varLeafCount`
     (and `n ^ 2 ≤ 256 * k ^ 2 * ⌈log₂ n⌉ * F.gateCount` for non-trivial formulas) for all `n ≥ 64`.
3. **`Claim 2`, Exact Rational KL Divergence, & Finite Chernoff–Hoeffding (`hr15_claim2_ptr_subfuncs`,
   `hr15_kl_div_lower_bound`, `hr15_chernoff_hoeffding_tuple`):**
   - Proves `numSubfuncs (liftXSet b S) (ptrFn b) = 2 ^ (2 ^ b)` for every `b`-element `x`-subset `S`.
   - Proves globally for all `0 < γ < 1` that `D(1 - γ / 2 || 1 - γ) > (3 / 20) * γ` via
     `Real.one_sub_inv_le_log_of_pos` and `Real.log_two_lt_d9`.
   - Proves the finite-sample exponential Chernoff–Hoeffding inequality over uniform `b`-tuples
     `Fin b → Fin N` via exact MGF factorization (`Fintype.prod_sum`) and Markov's inequality.
4. **Repaired `Claim 3` (`ℓ ≥ 4096`), `Theorem 2`, & Tight Exponential `C^2` vs `C` Separation:**
   - Falsifies the paper's `ℓ > 100` threshold at `ℓ = 128` (`b = 7`) under both standard encoding
     (`|y| = 56`, probability `< 1 / 10 < 1 / 2`) and optimal encoding (`|y| = 38`, probability
     `< 1 / 6 < 1 / 2`) (`hr15_claim3_falsify_ell_128`).
   - Proves the repaired threshold `b ≥ 12` (`ℓ = 2 ^ b ≥ 4096`) achieves good-tuple probability
     `> 1 / 2` (`hr15_claim3_good_tuple_prob_gt_half`), establishes repaired `Claim 3` with
     `c = 1 / 5` (`hr15_claim3_repaired_4096`), deduces `Theorem 2` (`C^2_{(1-γ)n}(ptrFn b) ≥
     n ^ (γ / 5) / 4`, `hr15_theorem2_depth2_ptr_lb`), and combines `Propositions 4 & 5` with
     `Theorem 2` into the tight exponential `C^2` vs `C` separation
     (`hr15_exponential_depth2_vs_general_separation`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HR15Depth2AndFormulaLBTheorem

open scoped BigOperators
open PNP.HR15MediumFanInCore

/-! ## Section 1: `Claim 1` — Tree Contraction (`|T| ≤ 4m - 2`) & Formula `S`-Subfunction Bound -/

section Claim1TreeAndFormulaSubfuncs

/-- Rooted finite tree whose internal nodes are explicitly classified as unary (in-degree 1) or
branching (in-degree `≥ 2`, modeled by two mandatory children plus any additional siblings),
modeling the contracted path-union tree `T` in HR '15 `Claim 1`. -/
inductive RootedTree where
  -- Leaf node (`0` children).
  | leaf
  -- Unary internal node (`1` child).
  | unary (child : RootedTree)
  -- Branching internal node (`≥ 2` children: `c₁`, `c₂`, and `rest`).
  | branch (c₁ c₂ : RootedTree) (rest : List RootedTree)

/-- Number of leaves in a `RootedTree`. -/
def RootedTree.leafCount : RootedTree → Nat
  | .leaf => 1
  | .unary c => c.leafCount
  | .branch c₁ c₂ rest => c₁.leafCount + c₂.leafCount + (rest.map RootedTree.leafCount).sum

/-- Total number of vertices in a `RootedTree`. -/
def RootedTree.nodeCount : RootedTree → Nat
  | .leaf => 1
  | .unary c => 1 + c.nodeCount
  | .branch c₁ c₂ rest => 1 + c₁.nodeCount + c₂.nodeCount + (rest.map RootedTree.nodeCount).sum

/-- Whether the root of a `RootedTree` is a unary node. -/
def RootedTree.isUnary : RootedTree → Bool
  | .unary _ => true
  | _ => false

/-- Predicate asserting that no edge connects two unary vertices in `T`. -/
def RootedTree.NoAdjacentUnary : RootedTree → Prop
  | .leaf => True
  | .unary c => c.isUnary = false ∧ c.NoAdjacentUnary
  | .branch c₁ c₂ rest =>
      c₁.NoAdjacentUnary ∧ c₂.NoAdjacentUnary ∧ ∀ c ∈ rest, c.NoAdjacentUnary

/-- Every `RootedTree` has at least `1` leaf. -/
theorem RootedTree.one_le_leafCount : ∀ T : RootedTree, 1 ≤ T.leafCount
  | .leaf => by simp [RootedTree.leafCount]
  | .unary c => by simp only [RootedTree.leafCount]; exact c.one_le_leafCount
  | .branch c₁ _ _ => by
      simp only [RootedTree.leafCount]
      have hc := c₁.one_le_leafCount
      omega

/-- Helper sum inequality over a list of trees whose elements satisfy `c.nodeCount + 2 ≤ 4 * c.leafCount`. -/
private theorem list_tree_sum_bound (cs : List RootedTree)
    (h : ∀ c ∈ cs, c.nodeCount + 2 ≤ 4 * c.leafCount) :
    (cs.map RootedTree.nodeCount).sum + 2 * cs.length ≤ 4 * (cs.map RootedTree.leafCount).sum := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
      have hc := h c (List.mem_cons_self ..)
      have hr := ih (fun x hx => h x (List.mem_cons_of_mem c hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

/-- Joint structural bound for `Claim 1`: any `NoAdjacentUnary` tree satisfies
`T.nodeCount + 3 ≤ 4 * T.leafCount` when non-unary, and `T.nodeCount + 2 ≤ 4 * T.leafCount` always. -/
private theorem rootedTree_bound_aux :
    ∀ T : RootedTree, T.NoAdjacentUnary →
      (T.isUnary = false → T.nodeCount + 3 ≤ 4 * T.leafCount) ∧
      T.nodeCount + 2 ≤ 4 * T.leafCount
  | .leaf, _ => by simp [RootedTree.nodeCount, RootedTree.leafCount]
  | .unary c, h => by
      simp only [RootedTree.NoAdjacentUnary] at h
      rcases h with ⟨hnotu, hc⟩
      have ih := (rootedTree_bound_aux c hc).1 hnotu
      refine ⟨fun hu => by simp [RootedTree.isUnary] at hu, ?_⟩
      simp only [RootedTree.nodeCount, RootedTree.leafCount]
      omega
  | .branch c₁ c₂ rest, h => by
      simp only [RootedTree.NoAdjacentUnary] at h
      rcases h with ⟨h1, h2, hrest⟩
      have ih1 := (rootedTree_bound_aux c₁ h1).2
      have ih2 := (rootedTree_bound_aux c₂ h2).2
      have hall : ∀ c ∈ rest, c.nodeCount + 2 ≤ 4 * c.leafCount := fun c hc =>
        (rootedTree_bound_aux c (hrest c hc)).2
      have hsum := list_tree_sum_bound rest hall
      have h3 : (1 + c₁.nodeCount + c₂.nodeCount + (rest.map RootedTree.nodeCount).sum) + 3 ≤
          4 * (c₁.leafCount + c₂.leafCount + (rest.map RootedTree.leafCount).sum) := by
        omega
      refine ⟨fun _ => by simp only [RootedTree.nodeCount, RootedTree.leafCount]; exact h3,
        by simp only [RootedTree.nodeCount, RootedTree.leafCount]; omega⟩

/-- **`Claim 1` (Sharpened Tree Size Bound, HR '15 §3.1, p. 385):**
Every rooted tree `T` with `m = T.leafCount ≥ 1` leaves and no adjacent unary vertices satisfies
`|T| ≤ 4 * m - 2 < 4 * m`. -/
theorem hr15_claim1_tree_bound (T : RootedTree) (h : T.NoAdjacentUnary) :
    1 ≤ T.leafCount ∧ T.nodeCount ≤ 4 * T.leafCount - 2 ∧ T.nodeCount < 4 * T.leafCount := by
  have hm := T.one_le_leafCount
  have hb := (rootedTree_bound_aux T h).2
  exact ⟨hm, by omega, by omega⟩

/-- Post-composition closure of the `S`-subfunctions of `f` under all `4` unary Boolean functions
`u : Bool → Bool`. Collapses arbitrary-length unary chains in a formula tree with zero blowup. -/
noncomputable def sClosure {n : Nat} (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) :
    Finset (({i : Fin n // i ∈ S} → Bool) → Bool) :=
  (Finset.univ : Finset ((Bool → Bool) × ({i : Fin n // i ∉ S} → Bool))).image
    (fun p xS => p.1 (subfunc S f p.2 xS))

/-- `subfuncs S f` is contained in `sClosure S f`, hence `numSubfuncs S f ≤ (sClosure S f).card`. -/
theorem numSubfuncs_le_sClosure_card {n : Nat} (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool) :
    numSubfuncs S f ≤ (sClosure S f).card := by
  unfold numSubfuncs
  apply Finset.card_le_card
  intro φ hφ
  rw [subfuncs, Finset.mem_image] at hφ
  obtain ⟨σ, _, rfl⟩ := hφ
  rw [sClosure, Finset.mem_image]
  exact ⟨(id, σ), Finset.mem_univ _, rfl⟩

/-- A formula with `leafCountIn S F = 0` does not depend on any variable in `S`. -/
private theorem formula_eval_indep_of_leafCountIn_zero {n : Nat} (S : Finset (Fin n)) :
    ∀ F : MedFanInFormula n, F.leafCountIn S = 0 →
      ∀ x y : Fin n → Bool, (∀ v, v ∉ S → x v = y v) → F.eval x = F.eval y
  | .const _, _, _, _, _ => rfl
  | .var v, h0, x, y, hxy => by
      simp only [MedFanInFormula.leafCountIn] at h0
      have hv : v ∉ S := by
        intro hmem
        simp [hmem] at h0
      exact hxy v hv
  | .gate d fn ch, h0, x, y, hxy => by
      simp only [MedFanInFormula.leafCountIn] at h0
      have hch0 : ∀ i : Fin d, (ch i).leafCountIn S = 0 := by
        intro i
        have hle : (ch i).leafCountIn S ≤ ∑ j : Fin d, (ch j).leafCountIn S :=
          Finset.single_le_sum (f := fun j => (ch j).leafCountIn S)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      simp only [MedFanInFormula.eval]
      congr 1
      funext i
      exact formula_eval_indep_of_leafCountIn_zero S (ch i) (hch0 i) x y hxy

/-- When `F.leafCountIn S = 0`, every `u ∘ (F.eval)_σ` is a constant function on `S`, so
`(sClosure S F.eval).card ≤ 2`. -/
private theorem sClosure_card_le_two_of_zero {n : Nat} (S : Finset (Fin n))
    (F : MedFanInFormula n) (h0 : F.leafCountIn S = 0) :
    (sClosure S F.eval).card ≤ 2 := by
  classical
  let consts : Finset (({i : Fin n // i ∈ S} → Bool) → Bool) :=
    (Finset.univ : Finset Bool).image (fun b _ => b)
  have hsub : sClosure S F.eval ⊆ consts := by
    intro φ hφ
    rw [sClosure, Finset.mem_image] at hφ
    obtain ⟨⟨u, σ⟩, _, rfl⟩ := hφ
    rw [Finset.mem_image]
    let x₀ : Fin n → Bool := fun i => if hi : i ∈ S then false else σ ⟨i, hi⟩
    refine ⟨u (F.eval x₀), Finset.mem_univ _, ?_⟩
    funext xS
    dsimp only [subfunc]
    congr 1
    apply formula_eval_indep_of_leafCountIn_zero S F h0
    intro v hv
    simp [x₀, hv]
  calc (sClosure S F.eval).card
      ≤ consts.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_image_le
    _ = 2 := by simp

/-- Exponent arithmetic for the branching step of `Claim 1`: if `2 ≤ a`, `a + b ≤ k`, and
`∀ i ∈ A, 1 ≤ m i`, then `2 + b + ∑ i ∈ A, ((k + 2) * m i - k) ≤ (k + 2) * (∑ i ∈ A, m i) - k`. -/
private theorem claim1_branch_exponent {ι : Type*} (A : Finset ι) (m : ι → Nat) (k b : Nat)
    (ha : 2 ≤ A.card) (hd : A.card + b ≤ k) (hm : ∀ i ∈ A, 1 ≤ m i) :
    2 + b + ∑ i ∈ A, ((k + 2) * m i - k) ≤ (k + 2) * (∑ i ∈ A, m i) - k := by
  have hsum_add : (∑ i ∈ A, ((k + 2) * m i - k)) + A.card * k = (k + 2) * (∑ i ∈ A, m i) := by
    calc (∑ i ∈ A, ((k + 2) * m i - k)) + A.card * k
        = (∑ i ∈ A, ((k + 2) * m i - k)) + ∑ _i ∈ A, k := by simp [Finset.sum_const, smul_eq_mul]
      _ = ∑ i ∈ A, (((k + 2) * m i - k) + k) := (Finset.sum_add_distrib).symm
      _ = ∑ i ∈ A, (k + 2) * m i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hmi := hm i hi
          have : k ≤ (k + 2) * m i := by nlinarith
          exact Nat.sub_add_cancel this
      _ = (k + 2) * ∑ i ∈ A, m i := (Finset.mul_sum ..).symm
  have hAk : (A.card - 1) * k + k = A.card * k := by
    have : (A.card - 1) + 1 = A.card := by omega
    calc (A.card - 1) * k + k = ((A.card - 1) + 1) * k := by ring
      _ = A.card * k := by rw [this]
  have h2b_le : 2 + b ≤ (A.card - 1) * k := by
    have h1 : 2 + b ≤ k := by omega
    have h2 : 1 ≤ A.card - 1 := by omega
    calc 2 + b ≤ k := h1
      _ = 1 * k := (Nat.one_mul k).symm
      _ ≤ (A.card - 1) * k := Nat.mul_le_mul_right k h2
  have hm_sum_pos : 1 ≤ ∑ i ∈ A, m i := by
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact Nat.le_trans (hm i₀ hi₀) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi₀)
  have hge_k : k ≤ (k + 2) * ∑ i ∈ A, m i := by nlinarith
  omega

/-- Structural induction bounding `(sClosure S F.eval).card` for every fan-in-`k` formula `F`. -/
private theorem formula_sClosure_card_le {n k : Nat} (hk : 1 ≤ k) (S : Finset (Fin n)) :
    ∀ F : MedFanInFormula n, F.HasFanIn k →
      1 ≤ F.leafCountIn S →
      (sClosure S F.eval).card ≤ 2 ^ ((k + 2) * F.leafCountIn S - k)
  | .const _, _, hm => by simp [MedFanInFormula.leafCountIn] at hm
  | .var v, _, hm => by
      classical
      have hv : v ∈ S := by
        simp only [MedFanInFormula.leafCountIn] at hm
        by_contra hnot; simp [hnot] at hm
      have hm1 : (MedFanInFormula.var v).leafCountIn S = 1 := by
        simp [MedFanInFormula.leafCountIn, hv]
      rw [hm1]
      have hexp : (k + 2) * 1 - k = 2 := by omega
      rw [hexp]
      let unaryImgs : Finset (({i : Fin n // i ∈ S} → Bool) → Bool) :=
        (Finset.univ : Finset (Bool → Bool)).image (fun u xS => u (xS ⟨v, hv⟩))
      have hsub : sClosure S (MedFanInFormula.var v).eval ⊆ unaryImgs := by
        intro φ hφ
        rw [sClosure, Finset.mem_image] at hφ
        obtain ⟨⟨u, σ⟩, _, rfl⟩ := hφ
        rw [Finset.mem_image]
        refine ⟨u, Finset.mem_univ _, ?_⟩
        funext xS
        simp [subfunc, MedFanInFormula.eval, hv]
      calc (sClosure S (MedFanInFormula.var v).eval).card
          ≤ unaryImgs.card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Bool → Bool)).card := Finset.card_image_le
        _ = 4 := by simp [Fintype.card_fun]
        _ = 2 ^ 2 := by norm_num
  | .gate d fn ch, ⟨hd, hch⟩, hm => by
      classical
      let A : Finset (Fin d) := Finset.univ.filter fun i : Fin d => 1 ≤ (ch i).leafCountIn S
      let B : Finset (Fin d) := Finset.univ.filter fun i : Fin d => ¬ (1 ≤ (ch i).leafCountIn S)
      have hAB : A.card + B.card = d := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      have hm_eq : (MedFanInFormula.gate d fn ch).leafCountIn S = ∑ i ∈ A, (ch i).leafCountIn S := by
        simp only [MedFanInFormula.leafCountIn]
        symm
        apply Finset.sum_subset (Finset.subset_univ A)
        intro i _ hiA
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hiA
        omega
      have hA_pos : 1 ≤ A.card := by
        by_contra h0
        have hAe : A = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hAe, Finset.sum_empty] at hm_eq
        omega
      by_cases hA1 : A.card = 1
      · -- Unary node in `T`: collapses into `sClosure S (ch i₀).eval` with zero growth!
        obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hA1
        have hi₀_mem : i₀ ∈ A := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
        have hi₀_m : 1 ≤ (ch i₀).leafCountIn S := (Finset.mem_filter.mp hi₀_mem).2
        have hm_i₀ : (MedFanInFormula.gate d fn ch).leafCountIn S = (ch i₀).leafCountIn S := by
          rw [hm_eq, hi₀_eq, Finset.sum_singleton]
        rw [hm_i₀]
        have hsub : sClosure S (MedFanInFormula.gate d fn ch).eval ⊆ sClosure S (ch i₀).eval := by
          intro φ hφ
          rw [sClosure, Finset.mem_image] at hφ
          obtain ⟨⟨u, σ⟩, _, rfl⟩ := hφ
          rw [sClosure, Finset.mem_image]
          let x₀ : Fin n → Bool := fun v => if hv : v ∈ S then false else σ ⟨v, hv⟩
          let u' : Bool → Bool := fun bit =>
            u (fn (fun j => if j = i₀ then bit else (ch j).eval x₀))
          refine ⟨(u', σ), Finset.mem_univ _, ?_⟩
          funext xS
          dsimp only [u', subfunc, MedFanInFormula.eval]
          congr 2
          funext j
          by_cases hj : j = i₀
          · subst hj; simp
          · simp only [hj, ↓reduceIte]
            have hj0 : (ch j).leafCountIn S = 0 := by
              have hnotA : j ∉ A := by rw [hi₀_eq, Finset.mem_singleton]; exact hj
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hnotA
              omega
            exact formula_eval_indep_of_leafCountIn_zero S (ch j) hj0 _ _ (fun v hv => by simp [x₀, hv])
        exact Nat.le_trans (Finset.card_le_card hsub)
          (formula_sClosure_card_le hk S (ch i₀) (hch i₀) hi₀_m)
      · -- Branching node in `T` (`|A| ≥ 2`): combine `u`, `B`-constants, and `A`-subclosures!
        have hA2 : 2 ≤ A.card := by omega
        let Dom := (Bool → Bool) × ({j : Fin d // j ∈ B} → Bool) ×
          ((i : {i : Fin d // i ∈ A}) → {g // g ∈ sClosure S (ch i.1).eval})
        let mkFn : Dom → ({v : Fin n // v ∈ S} → Bool) → Bool := fun p xS =>
          p.1 (fn (fun j =>
            if hj : j ∈ A then (p.2.2 ⟨j, hj⟩).1 xS
            else p.2.1 ⟨j, by
              simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact hj⟩))
        have hsub : sClosure S (MedFanInFormula.gate d fn ch).eval ⊆ Finset.univ.image mkFn := by
          intro φ hφ
          rw [sClosure, Finset.mem_image] at hφ
          obtain ⟨⟨u, σ⟩, _, rfl⟩ := hφ
          rw [Finset.mem_image]
          let x₀ : Fin n → Bool := fun v => if hv : v ∈ S then false else σ ⟨v, hv⟩
          let bVals : {j : Fin d // j ∈ B} → Bool := fun j => (ch j.1).eval x₀
          let aVals : (i : {i : Fin d // i ∈ A}) → {g // g ∈ sClosure S (ch i.1).eval} :=
            fun i => ⟨subfunc S (ch i.1).eval σ,
              Finset.mem_image.mpr ⟨(id, σ), Finset.mem_univ _, rfl⟩⟩
          refine ⟨(u, bVals, aVals), Finset.mem_univ _, ?_⟩
          funext xS
          dsimp only [mkFn, bVals, aVals, subfunc, MedFanInFormula.eval]
          congr 2
          funext j
          by_cases hj : j ∈ A
          · simp [hj, subfunc]
          · simp only [hj, ↓reduceDIte]
            have hj0 : (ch j).leafCountIn S = 0 := by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              omega
            exact formula_eval_indep_of_leafCountIn_zero S (ch j) hj0 _ _ (fun v hv => by simp [x₀, hv])
        have hcard_dom : (sClosure S (MedFanInFormula.gate d fn ch).eval).card ≤
            2 ^ 2 * 2 ^ B.card * ∏ i ∈ A, (sClosure S (ch i).eval).card := by
          calc (sClosure S (MedFanInFormula.gate d fn ch).eval).card
              ≤ (Finset.univ.image mkFn).card := Finset.card_le_card hsub
            _ ≤ (Finset.univ : Finset Dom).card := Finset.card_image_le
            _ = Fintype.card Dom := Finset.card_univ
            _ = 4 * 2 ^ B.card * ∏ i : {i : Fin d // i ∈ A}, (sClosure S (ch i.1).eval).card := by
                dsimp only [Dom]
                rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
                  Fintype.card_bool, Fintype.card_coe, Fintype.card_pi]
                simp only [Fintype.card_coe, mul_assoc]
                ring
            _ = 2 ^ 2 * 2 ^ B.card * ∏ i ∈ A, (sClosure S (ch i).eval).card := by
                rw [Finset.prod_coe_sort A (fun i => (sClosure S (ch i).eval).card)]
                norm_num
        have hprod_le : (∏ i ∈ A, (sClosure S (ch i).eval).card) ≤
            ∏ i ∈ A, 2 ^ ((k + 2) * (ch i).leafCountIn S - k) :=
          Finset.prod_le_prod fun i hi =>
            formula_sClosure_card_le hk S (ch i) (hch i) (Finset.mem_filter.mp hi).2
        rw [Finset.prod_pow_eq_pow_sum] at hprod_le
        have hexp := claim1_branch_exponent A (fun i => (ch i).leafCountIn S) k B.card hA2
          (by omega) (fun i hi => (Finset.mem_filter.mp hi).2)
        rw [hm_eq]
        calc (sClosure S (MedFanInFormula.gate d fn ch).eval).card
            ≤ 2 ^ 2 * 2 ^ B.card * ∏ i ∈ A, (sClosure S (ch i).eval).card := hcard_dom
          _ ≤ 2 ^ 2 * 2 ^ B.card * 2 ^ (∑ i ∈ A, ((k + 2) * (ch i).leafCountIn S - k)) :=
              Nat.mul_le_mul_left _ hprod_le
          _ = 2 ^ (2 + B.card + ∑ i ∈ A, ((k + 2) * (ch i).leafCountIn S - k)) := by
              rw [pow_add, pow_add]
          _ ≤ 2 ^ ((k + 2) * (∑ i ∈ A, (ch i).leafCountIn S) - k) :=
              Nat.pow_le_pow_right (by omega) hexp

/-- **`Claim 1` (Formula `S`-Subfunction Ceiling, HR '15 §3.1, p. 385):**
For every fan-in-`k` formula `F` (`k ≥ 1`) with `m = F.leafCountIn S` leaves in `S`:
- if `m = 0`, `numSubfuncs S F.eval ≤ 2`;
- if `m ≥ 1`, `numSubfuncs S F.eval ≤ 2 ^ ((k + 2) * m - k) ≤ 2 ^ (4 * m * k)`. -/
theorem hr15_claim1_formula_subfuncs {n k : Nat} (hk : 1 ≤ k) (S : Finset (Fin n))
    (F : MedFanInFormula n) (hfan : F.HasFanIn k) :
    (F.leafCountIn S = 0 → numSubfuncs S F.eval ≤ 2) ∧
    (1 ≤ F.leafCountIn S →
      numSubfuncs S F.eval ≤ 2 ^ ((k + 2) * F.leafCountIn S - k) ∧
      numSubfuncs S F.eval ≤ 2 ^ (4 * F.leafCountIn S * k)) := by
  refine ⟨fun h0 => Nat.le_trans (numSubfuncs_le_sClosure_card S F.eval)
      (sClosure_card_le_two_of_zero S F h0), fun hm => ?_⟩
  have h1 : numSubfuncs S F.eval ≤ 2 ^ ((k + 2) * F.leafCountIn S - k) :=
    Nat.le_trans (numSubfuncs_le_sClosure_card S F.eval) (formula_sClosure_card_le hk S F hfan hm)
  have hexp : (k + 2) * F.leafCountIn S - k ≤ 4 * F.leafCountIn S * k := by
    have hle : (k + 2) * F.leafCountIn S ≤ 4 * F.leafCountIn S * k := by nlinarith
    exact Nat.le_trans (Nat.sub_le _ _) hle
  exact ⟨h1, Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) hexp)⟩

end Claim1TreeAndFormulaSubfuncs

/-! ## Section 2: `Theorem 3` — Generalized Nechiporuk Lower Bound for Element Distinctness -/

section Theorem3ElementDistinctness

/-- Block width `w(n) = 2 * ⌈log₂ n⌉` for element distinctness on `n` bits. -/
def edBlockWidth (n : Nat) : Nat := 2 * Nat.clog 2 n

/-- Number of full width-`w(n)` blocks fitting inside `n` bits: `r(n) = ⌊n / (2 * ⌈log₂ n⌉)⌋`. -/
def edBlockCount (n : Nat) : Nat := n / edBlockWidth n

/-- Extract the `j`-th block (`edBlockWidth n` bits) from an `n`-bit input `x`. -/
def edExtractBlock (n : Nat) (x : Fin n → Bool) (j : Fin (edBlockCount n)) :
    Fin (edBlockWidth n) → Bool :=
  fun s =>
    x ⟨j.val * edBlockWidth n + s.val, by
      have hj : j.val + 1 ≤ edBlockCount n := j.isLt
      have h1 : j.val * edBlockWidth n + s.val < (j.val + 1) * edBlockWidth n := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (j.val + 1) * edBlockWidth n ≤ edBlockCount n * edBlockWidth n :=
        Nat.mul_le_mul_right _ hj
      have h3 : edBlockCount n * edBlockWidth n ≤ n := Nat.div_mul_le_self n (edBlockWidth n)
      omega⟩

/-- Coordinate subset `B_j ⊆ Fin n` occupied by the `j`-th element-distinctness block. -/
def edBlock (n : Nat) (j : Fin (edBlockCount n)) : Finset (Fin n) :=
  Finset.univ.image fun s : Fin (edBlockWidth n) =>
    ⟨j.val * edBlockWidth n + s.val, by
      have hj : j.val + 1 ≤ edBlockCount n := j.isLt
      have h1 : j.val * edBlockWidth n + s.val < (j.val + 1) * edBlockWidth n := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (j.val + 1) * edBlockWidth n ≤ edBlockCount n * edBlockWidth n :=
        Nat.mul_le_mul_right _ hj
      have h3 : edBlockCount n * edBlockWidth n ≤ n := Nat.div_mul_le_self n (edBlockWidth n)
      omega⟩

/-- **Explicit Element Distinctness Function `ED_n : {0, 1}^n → {0, 1}` (HR '15 §3.1, p. 385):**
outputs `true` iff the `r(n)` consecutive `2 ⌈log₂ n⌉`-bit blocks of `x` are pairwise distinct. -/
def elemDistinctFn (n : Nat) (x : Fin n → Bool) : Bool :=
  decide (Function.Injective (edExtractBlock n x))

/-- Distinct blocks `edBlock n j₁` and `edBlock n j₂` (`j₁ ≠ j₂`) are disjoint. -/
theorem edBlock_disjoint {n : Nat} {j₁ j₂ : Fin (edBlockCount n)} (hne : j₁ ≠ j₂) :
    Disjoint (edBlock n j₁) (edBlock n j₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [edBlock, Finset.mem_image, Finset.mem_univ, true_and] at hv1 hv2
  obtain ⟨s₁, hs₁⟩ := hv1
  obtain ⟨s₂, hs₂⟩ := hv2
  have heq : j₁.val * edBlockWidth n + s₁.val = j₂.val * edBlockWidth n + s₂.val :=
    (congrArg Fin.val hs₁).trans (congrArg Fin.val hs₂).symm
  have hw : 0 < edBlockWidth n := Nat.lt_of_le_of_lt (Nat.zero_le _) s₁.isLt
  have hdiv : j₁.val = j₂.val := by
    have h1 : (j₁.val * edBlockWidth n + s₁.val) / edBlockWidth n = j₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt s₁.isLt, Nat.add_zero]
    have h2 : (j₂.val * edBlockWidth n + s₂.val) / edBlockWidth n = j₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt s₂.isLt, Nat.add_zero]
    rw [← h1, heq, h2]
  exact hne (Fin.ext hdiv)

/-- For every `n ≥ 64`, `edBlockCount n ≥ 4`, `edBlockWidth n ≥ 12`, and `n ^ 2 ≤ 2 ^ edBlockWidth n`. -/
theorem ed_params_ge64 {n : Nat} (hn : 64 ≤ n) :
    4 ≤ edBlockCount n ∧ 12 ≤ edBlockWidth n ∧ n ^ 2 ≤ 2 ^ edBlockWidth n := by
  have hc6 : 6 ≤ Nat.clog 2 n := by
    by_contra hlt
    have hle5 : Nat.clog 2 n ≤ 5 := by omega
    have h1 := Nat.le_pow_clog (by omega : 1 < 2) n
    have h2 : 2 ^ Nat.clog 2 n ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hle5
    omega
  have hw12 : 12 ≤ edBlockWidth n := by unfold edBlockWidth; omega
  have hpow : n ^ 2 ≤ 2 ^ edBlockWidth n := by
    unfold edBlockWidth
    have h1 := Nat.le_pow_clog (by omega : 1 < 2) n
    calc n ^ 2 ≤ (2 ^ Nat.clog 2 n) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 2 ^ (Nat.clog 2 n * 2) := (Nat.pow_mul 2 _ 2).symm
      _ = 2 ^ (2 * Nat.clog 2 n) := by rw [Nat.mul_comm]
  have hr4 : 4 ≤ edBlockCount n := by
    unfold edBlockCount edBlockWidth
    have h8c : 4 * (2 * Nat.clog 2 n) ≤ n := by
      by_cases hc6eq : Nat.clog 2 n = 6
      · rw [hc6eq]; omega
      · have hc7 : 7 ≤ Nat.clog 2 n := by omega
        have hgt : 2 ^ (Nat.clog 2 n - 1) < n :=
          Nat.pow_pred_clog_lt_self (by omega : 1 < 2) (by omega : 1 < n)
        have hrec : ∀ c : Nat, 7 ≤ c → 8 * c ≤ 2 ^ (c - 1) + 1 := by
          intro c hc
          induction c with
          | zero => omega
          | succ c ih =>
              by_cases hc7' : c < 7
              · have : c = 6 := by omega
                subst this; norm_num
              · have ih' := ih (by omega)
                have hsub : c + 1 - 1 = (c - 1) + 1 := by omega
                rw [hsub, pow_succ]
                omega
        have h8 := hrec (Nat.clog 2 n) hc7
        omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr h8c
  exact ⟨hr4, hw12, hpow⟩

/-- Helper identity: `∏ i ∈ range t, (t - i) = t!`. -/
private theorem prod_sub_range_eq_factorial (t : Nat) :
    (∏ i ∈ Finset.range t, (t - i)) = t.factorial := by
  induction t with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.factorial_succ]
      rw [ih, Nat.mul_comm]

/-- Pure `Nat` binomial lower bound: `M ^ t ≤ Nat.choose M t * t ^ t` for all `1 ≤ t ≤ M`. -/
theorem pow_le_choose_mul_pow {M t : Nat} (_ht : 1 ≤ t) (htM : t ≤ M) :
    M ^ t ≤ Nat.choose M t * t ^ t := by
  have hterm : ∀ i ∈ Finset.range t, M * (t - i) ≤ (M - i) * t := by
    intro i hi
    have hit : i < t := Finset.mem_range.mp hi
    zify [show i ≤ t by omega, show i ≤ M by omega]
    nlinarith
  have hprod : (∏ i ∈ Finset.range t, (M * (t - i))) ≤ ∏ i ∈ Finset.range t, ((M - i) * t) :=
    Finset.prod_le_prod hterm
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_range] at hprod
  have hfac : (∏ i ∈ Finset.range t, (t - i)) = t.factorial := prod_sub_range_eq_factorial t
  have hdesc : (∏ i ∈ Finset.range t, (M - i)) = Nat.descFactorial M t := by
    rw [Nat.descFactorial_eq_prod_range]
  rw [hfac, hdesc, Nat.descFactorial_eq_factorial_mul_choose] at hprod
  have hfac_pos : 0 < t.factorial := Nat.factorial_pos t
  have hmul : t.factorial * M ^ t ≤ t.factorial * (Nat.choose M t * t ^ t) := by
    calc t.factorial * M ^ t = M ^ t * t.factorial := Nat.mul_comm _ _
      _ ≤ t.factorial * Nat.choose M t * t ^ t := hprod
      _ = t.factorial * (Nat.choose M t * t ^ t) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hfac_pos

/-- Exact block-subfunction lower bound for `elemDistinctFn n`: for `n ≥ 64` and every block `j`,
`Nat.choose (2 ^ edBlockWidth n) (edBlockCount n - 1) ≤ numSubfuncs (edBlock n j) (elemDistinctFn n)`. -/
theorem elemDistinct_subfuncs_choose_lb {n : Nat} (hn : 64 ≤ n) (j : Fin (edBlockCount n)) :
    Nat.choose (2 ^ edBlockWidth n) (edBlockCount n - 1) ≤
      numSubfuncs (edBlock n j) (elemDistinctFn n) := by
  classical
  obtain ⟨hr4, hw12, hpow⟩ := ed_params_ge64 hn
  let r := edBlockCount n
  let w := edBlockWidth n
  let Str := Fin w → Bool
  let S := edBlock n j
  let subsets := (Finset.univ : Finset Str).powersetCard (r - 1)
  -- For each `(r - 1)`-subset `U` of `Str`, assign the `r - 1` blocks other than `j` bijectively to `U`.
  let otherBlocks : Finset (Fin r) := Finset.univ.erase j
  have hother_card : otherBlocks.card = r - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  -- Map each `U ∈ subsets` to an assignment `σ_U` outside `S`.
  have hbuild : ∀ U ∈ subsets, ∃ σ : {v : Fin n // v ∉ S} → Bool,
      ∀ xS : {v : Fin n // v ∈ S} → Bool,
        subfunc S (elemDistinctFn n) σ xS = true ↔
          (fun s : Fin w =>
            xS ⟨⟨j.val * w + s.val, by
              have hj : j.val + 1 ≤ r := j.isLt
              have h1 : j.val * w + s.val < (j.val + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
              have h2 : (j.val + 1) * w ≤ r * w := Nat.mul_le_mul_right w hj
              have h3 : r * w ≤ n := Nat.div_mul_le_self n w
              omega⟩, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩) ∉ U := by
    intro U hU
    have hUcard : U.card = r - 1 := (Finset.mem_powersetCard.mp hU).2
    have hcard_eq : Fintype.card {i : Fin r // i ∈ otherBlocks} = Fintype.card {u : Str // u ∈ U} := by
      rw [Fintype.card_coe, Fintype.card_coe, hother_card, hUcard]
    let e : {i : Fin r // i ∈ otherBlocks} ≃ {u : Str // u ∈ U} := Fintype.equivOfCardEq hcard_eq
    let σ : {v : Fin n // v ∉ S} → Bool := fun v =>
      let bIdx := v.1.val / w
      let sIdx := v.1.val % w
      if hb : bIdx < r then
        if hne : (⟨bIdx, hb⟩ : Fin r) ≠ j then
          (e ⟨⟨bIdx, hb⟩, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩).1 ⟨sIdx, Nat.mod_lt _ (by omega)⟩
        else false
      else false
    refine ⟨σ, fun xS => ?_⟩
    have hrw_le : r * w ≤ n := by
      dsimp only [r, w, edBlockCount]
      exact Nat.div_mul_le_self n (edBlockWidth n)
    let fullX : Fin n → Bool := fun v => if hv : v ∈ S then xS ⟨v, hv⟩ else σ ⟨v, hv⟩
    have hblock_j : edExtractBlock n fullX j =
        (fun s : Fin w =>
          xS ⟨⟨j.val * w + s.val, by
            have hj : j.val + 1 ≤ r := j.isLt
            have h1 : j.val * w + s.val < (j.val + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
            have h2 : (j.val + 1) * w ≤ r * w := Nat.mul_le_mul_right w hj
            omega⟩, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩) := by
      funext s
      dsimp only [edExtractBlock, fullX]
      have hmem : (⟨j.val * w + s.val, by
        have hj : j.val + 1 ≤ r := j.isLt
        have h1 : j.val * w + s.val < (j.val + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (j.val + 1) * w ≤ r * w := Nat.mul_le_mul_right w hj
        omega⟩ : Fin n) ∈ S := Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hmem)]
    have hblock_other : ∀ (i : Fin r) (hi : i ≠ j),
        edExtractBlock n fullX i =
          (e ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩).1 := by
      intro i hi
      funext s
      dsimp only [edExtractBlock, fullX]
      have hnotS : (⟨i.val * w + s.val, by
        have hi' : i.val + 1 ≤ r := i.isLt
        have h1 : i.val * w + s.val < (i.val + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (i.val + 1) * w ≤ r * w := Nat.mul_le_mul_right w hi'
        omega⟩ : Fin n) ∉ S := by
        have hmem_i : (⟨i.val * w + s.val, _⟩ : Fin n) ∈ edBlock n i :=
          Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
        exact Finset.disjoint_left.mp (edBlock_disjoint hi) hmem_i
      rw [dite_eq_right_of_eq_false (eq_false hnotS)]
      dsimp only [σ]
      have hdiv : (i.val * w + s.val) / w = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < w), Nat.div_eq_of_lt s.isLt, Nat.add_zero]
      have hmod : (i.val * w + s.val) % w = s.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
      have hlt_r : (i.val * w + s.val) / w < r := by rw [hdiv]; exact i.isLt
      rw [dite_eq_left_of_eq_true (eq_true hlt_r)]
      have hfin_eq : (⟨(i.val * w + s.val) / w, hlt_r⟩ : Fin r) = i := Fin.ext hdiv
      have hne_j : (⟨(i.val * w + s.val) / w, hlt_r⟩ : Fin r) ≠ j := by rw [hfin_eq]; exact hi
      rw [dite_eq_left_of_eq_true (eq_true hne_j)]
      have hsub_eq : (⟨⟨(i.val * w + s.val) / w, hlt_r⟩,
          Finset.mem_erase.mpr ⟨hne_j, Finset.mem_univ _⟩⟩ : {k : Fin r // k ∈ otherBlocks}) =
          ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩ := Subtype.ext hfin_eq
      have hs_eq : (⟨(i.val * w + s.val) % w, Nat.mod_lt _ (by omega)⟩ : Fin w) = s := Fin.ext hmod
      rw [hsub_eq, hs_eq]
    dsimp only [subfunc, elemDistinctFn]
    simp only [decide_eq_true_eq]
    constructor
    · intro hinj hmemU
      obtain ⟨⟨i₀, hi₀⟩, he⟩ := e.surjective ⟨edExtractBlock n fullX j, by rw [hblock_j]; exact hmemU⟩
      have hi₀_ne : i₀ ≠ j := (Finset.mem_erase.mp hi₀).1
      have hEq : edExtractBlock n fullX i₀ = edExtractBlock n fullX j := by
        rw [hblock_other i₀ hi₀_ne]
        exact congrArg Subtype.val he
      exact hi₀_ne (hinj hEq)
    · intro hnotU i₁ i₂ heq
      by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j
      · exact h1.trans h2.symm
      · subst h1
        rw [hblock_other i₂ h2, hblock_j] at heq
        exact absurd (heq ▸ (e ⟨i₂, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩⟩).2) hnotU
      · subst h2
        rw [hblock_other i₁ h1, hblock_j] at heq
        exact absurd (heq.symm ▸ (e ⟨i₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩).2) hnotU
      · rw [hblock_other i₁ h1, hblock_other i₂ h2] at heq
        have hsub_eq : e ⟨i₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩ =
            e ⟨i₂, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩⟩ := Subtype.ext heq
        exact congrArg Subtype.val (e.injective hsub_eq)
  choose σOf hσOf using hbuild
  let mapSub : {U // U ∈ subsets} → ({v : Fin n // v ∈ S} → Bool) → Bool :=
    fun U => subfunc S (elemDistinctFn n) (σOf U.1 U.2)
  have hmap_mem : ∀ U : {U // U ∈ subsets}, mapSub U ∈ subfuncs S (elemDistinctFn n) :=
    fun U => Finset.mem_image.mpr ⟨σOf U.1 U.2, Finset.mem_univ _, rfl⟩
  have hmap_inj : Function.Injective mapSub := by
    intro U₁ U₂ heq
    apply Subtype.ext
    ext str
    -- Build the `S`-assignment whose `j`-th block equals `str`.
    let xS : {v : Fin n // v ∈ S} → Bool := fun v =>
      str ⟨v.1.val % w, Nat.mod_lt _ (by omega)⟩
    have hxS_eq : (fun s : Fin w =>
        xS ⟨⟨j.val * w + s.val, by
          have hj : j.val + 1 ≤ r := j.isLt
          have h1 : j.val * w + s.val < (j.val + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (j.val + 1) * w ≤ r * w := Nat.mul_le_mul_right w hj
          have h3 : r * w ≤ n := Nat.div_mul_le_self n w
          omega⟩, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩) = str := by
      funext s
      dsimp only [xS]
      have hmod : (j.val * w + s.val) % w = s.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
      simp [hmod]
    have h1 := hσOf U₁.1 U₁.2 xS
    have h2 := hσOf U₂.1 U₂.2 xS
    rw [hxS_eq] at h1 h2
    have heval : subfunc S (elemDistinctFn n) (σOf U₁.1 U₁.2) xS =
        subfunc S (elemDistinctFn n) (σOf U₂.1 U₂.2) xS := congrFun heq xS
    have hiff : str ∉ U₁.1 ↔ str ∉ U₂.1 := h1.symm.trans ((by rw [heval] : _ ↔ _).trans h2)
    tauto
  have hcard_sub : subsets.card ≤ numSubfuncs S (elemDistinctFn n) := by
    unfold numSubfuncs
    calc subsets.card
        = Fintype.card {U // U ∈ subsets} := (Fintype.card_coe subsets).symm
      _ = (Finset.univ.image mapSub).card := (Finset.card_image_of_injective _ hmap_inj).symm
      _ ≤ (subfuncs S (elemDistinctFn n)).card := Finset.card_le_card fun φ hφ => by
          rw [Finset.mem_image] at hφ
          obtain ⟨U, _, rfl⟩ := hφ
          exact hmap_mem U
  have hsubsets_card : subsets.card = Nat.choose (2 ^ w) (r - 1) := by
    dsimp only [subsets]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  rw [← hsubsets_card]
  exact hcard_sub

/-- Block-subfunction exponential lower bound: for `n ≥ 64` and every block `j`,
`n ^ (edBlockCount n - 1) ≤ numSubfuncs (edBlock n j) (elemDistinctFn n)`. -/
theorem elemDistinct_block_subfuncs_pow_lb {n : Nat} (hn : 64 ≤ n) (j : Fin (edBlockCount n)) :
    n ^ (edBlockCount n - 1) ≤ numSubfuncs (edBlock n j) (elemDistinctFn n) := by
  obtain ⟨hr4, hw12, hpow⟩ := ed_params_ge64 hn
  let t := edBlockCount n - 1
  have ht1 : 1 ≤ t := by dsimp only [t]; omega
  have hr_le_n : edBlockCount n ≤ n := Nat.div_le_self n (edBlockWidth n)
  have ht_le_n : t ≤ n := by dsimp only [t]; omega
  have ht_le_M : t ≤ 2 ^ edBlockWidth n := by
    have h1 : n ≤ n ^ 2 := by nlinarith
    exact le_trans ht_le_n (le_trans h1 hpow)
  have hchoose := pow_le_choose_mul_pow ht1 ht_le_M
  have hnt : n ^ t * t ^ t ≤ (2 ^ edBlockWidth n) ^ t := by
    calc n ^ t * t ^ t = (n * t) ^ t := (Nat.mul_pow n t t).symm
      _ ≤ (n ^ 2) ^ t := Nat.pow_le_pow_left (by nlinarith) t
      _ ≤ (2 ^ edBlockWidth n) ^ t := Nat.pow_le_pow_left hpow t
  have hcomb : n ^ t * t ^ t ≤ Nat.choose (2 ^ edBlockWidth n) t * t ^ t :=
    le_trans hnt hchoose
  have hpow_le : n ^ t ≤ Nat.choose (2 ^ edBlockWidth n) t :=
    Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos (by omega))
  exact le_trans hpow_le (elemDistinct_subfuncs_choose_lb hn j)

/-- **`Theorem 3` (Generalized Nechiporuk Lower Bound, HR '15 §1 & §3.1, p. 383 & 385):**
For every `n ≥ 64`, every fan-in `k ≥ 1`, and every fan-in-`k` Boolean formula `F` computing
`elemDistinctFn n`:
1. `n ^ 2 ≤ 256 * k * Nat.clog 2 n * F.varLeafCount` (`L_k(ED_n) = Ω(n^2 / (k log n))` leaves),
2. `1 ≤ F.gateCount → n ^ 2 ≤ 256 * k ^ 2 * Nat.clog 2 n * F.gateCount`
   (`Ω(n^2 / (k^2 log n))` non-input gates). -/
theorem hr15_theorem3_formula_nechiporuk_lb {n k : Nat} (hn : 64 ≤ n) (hk : 1 ≤ k)
    (F : MedFanInFormula n) (hfan : F.HasFanIn k)
    (heval : ∀ x : Fin n → Bool, F.eval x = elemDistinctFn n x) :
    n ^ 2 ≤ 256 * k * Nat.clog 2 n * F.varLeafCount ∧
    (1 ≤ F.gateCount → n ^ 2 ≤ 256 * k ^ 2 * Nat.clog 2 n * F.gateCount) := by
  obtain ⟨hr4, hw12, _⟩ := ed_params_ge64 hn
  have hblock_lb : ∀ j : Fin (edBlockCount n),
      Nat.log 2 n * (edBlockCount n - 1) ≤ 4 * F.leafCountIn (edBlock n j) * k := by
    intro j
    have hsub_lb := elemDistinct_block_subfuncs_pow_lb hn j
    rw [← numSubfuncs_congr (edBlock n j) heval] at hsub_lb
    have h2log : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hpow_lb : 2 ^ (Nat.log 2 n * (edBlockCount n - 1)) ≤ numSubfuncs (edBlock n j) F.eval := by
      calc 2 ^ (Nat.log 2 n * (edBlockCount n - 1))
          = (2 ^ Nat.log 2 n) ^ (edBlockCount n - 1) := Nat.pow_mul 2 _ _
        _ ≤ n ^ (edBlockCount n - 1) := Nat.pow_le_pow_left h2log _
        _ ≤ numSubfuncs (edBlock n j) F.eval := hsub_lb
    have hm_pos : 1 ≤ F.leafCountIn (edBlock n j) := by
      by_contra h0
      have hm0 : F.leafCountIn (edBlock n j) = 0 := by omega
      have hle2 := (hr15_claim1_formula_subfuncs hk (edBlock n j) F hfan).1 hm0
      have hlog6 : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 6 ≤ n)
      have hr3 : 3 ≤ edBlockCount n - 1 := by omega
      have h18 : 2 ^ 18 ≤ 2 ^ (Nat.log 2 n * (edBlockCount n - 1)) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
      have : 2 ^ 18 ≤ 2 := le_trans h18 (le_trans hpow_lb hle2)
      omega
    have hclm := ((hr15_claim1_formula_subfuncs hk (edBlock n j) F hfan).2 hm_pos).2
    have h2le : 2 ^ (Nat.log 2 n * (edBlockCount n - 1)) ≤
        2 ^ (4 * F.leafCountIn (edBlock n j) * k) := le_trans hpow_lb hclm
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2le
  have hsum : edBlockCount n * (Nat.log 2 n * (edBlockCount n - 1)) ≤ 4 * k * F.varLeafCount := by
    calc edBlockCount n * (Nat.log 2 n * (edBlockCount n - 1))
        = ∑ _j : Fin (edBlockCount n), Nat.log 2 n * (edBlockCount n - 1) := by
            simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j : Fin (edBlockCount n), 4 * F.leafCountIn (edBlock n j) * k :=
            Finset.sum_le_sum fun j _ => hblock_lb j
      _ = 4 * k * ∑ j : Fin (edBlockCount n), F.leafCountIn (edBlock n j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 4 * k * F.varLeafCount :=
            Nat.mul_le_mul_left _ (F.sum_leafCountIn_le_varLeafCount (edBlock n)
              (fun _ _ hne => edBlock_disjoint hne))
  -- Convert `r * (r - 1) * log₂ n ≤ 4 * k * L` into `n^2 ≤ 256 * k * clog₂ n * L`.
  have hrw_ge : n ≤ 2 * (edBlockCount n * edBlockWidth n) := by
    have hdm := Nat.div_add_mod n (edBlockWidth n)
    have hmod : n % edBlockWidth n < edBlockWidth n := Nat.mod_lt n (by omega)
    have hr1 : 1 ≤ edBlockCount n := by omega
    have h1 : edBlockWidth n ≤ edBlockCount n * edBlockWidth n := by nlinarith
    have h2 : edBlockWidth n * edBlockCount n = edBlockCount n * edBlockWidth n := Nat.mul_comm _ _
    dsimp only [edBlockCount] at h1 h2 ⊢
    omega
  have hr1_ge : edBlockCount n ≤ 2 * (edBlockCount n - 1) := by omega
  have hlog_ge : Nat.clog 2 n ≤ 2 * Nat.log 2 n := by
    have h1 : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) n))
    have h6 : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) (by omega : 2 ^ 6 ≤ n)
    omega
  have hw_le : edBlockWidth n ≤ 4 * Nat.log 2 n := by unfold edBlockWidth; omega
  have hleaf_lb : n ^ 2 ≤ 256 * k * Nat.clog 2 n * F.varLeafCount := by
    have hstep1 : n ^ 2 ≤ 4 * (edBlockCount n * edBlockWidth n) ^ 2 := by
      calc n ^ 2 ≤ (2 * (edBlockCount n * edBlockWidth n)) ^ 2 := Nat.pow_le_pow_left hrw_ge 2
        _ = 4 * (edBlockCount n * edBlockWidth n) ^ 2 := by ring
    have hstep2 : (edBlockCount n * edBlockWidth n) ^ 2 ≤
        8 * edBlockWidth n * (edBlockCount n * (Nat.log 2 n * (edBlockCount n - 1))) := by
      calc (edBlockCount n * edBlockWidth n) ^ 2
          = edBlockWidth n * (edBlockCount n * (edBlockWidth n * edBlockCount n)) := by ring
        _ ≤ edBlockWidth n * (edBlockCount n * ((4 * Nat.log 2 n) * (2 * (edBlockCount n - 1)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hw_le hr1_ge))
        _ = 8 * edBlockWidth n * (edBlockCount n * (Nat.log 2 n * (edBlockCount n - 1))) := by ring
    have hstep3 : n ^ 2 ≤ 32 * edBlockWidth n * (4 * k * F.varLeafCount) := by
      calc n ^ 2
          ≤ 4 * (edBlockCount n * edBlockWidth n) ^ 2 := hstep1
        _ ≤ 4 * (8 * edBlockWidth n * (edBlockCount n * (Nat.log 2 n * (edBlockCount n - 1)))) :=
            Nat.mul_le_mul_left 4 hstep2
        _ = 32 * edBlockWidth n * (edBlockCount n * (Nat.log 2 n * (edBlockCount n - 1))) := by ring
        _ ≤ 32 * edBlockWidth n * (4 * k * F.varLeafCount) := Nat.mul_le_mul_left _ hsum
    have hrew : 32 * edBlockWidth n * (4 * k * F.varLeafCount) =
        256 * k * Nat.clog 2 n * F.varLeafCount := by
      unfold edBlockWidth; ring
    rw [hrew] at hstep3
    exact hstep3
  refine ⟨hleaf_lb, fun hgc => ?_⟩
  have hlg := F.varLeafCount_le_mul_gateCount hk hfan hgc
  calc n ^ 2 ≤ 256 * k * Nat.clog 2 n * F.varLeafCount := hleaf_lb
    _ ≤ 256 * k * Nat.clog 2 n * (k * F.gateCount) := Nat.mul_le_mul_left _ hlg
    _ = 256 * k ^ 2 * Nat.clog 2 n * F.gateCount := by ring

end Theorem3ElementDistinctness

/-! ## Section 3: `Claim 2`, Exact Rational KL Bound, & Finite Chernoff–Hoeffding -/

section Claim2KLAndChernoff

/-- Embed an `x`-coordinate into `Fin (ptrN b)`. -/
def liftXCoord (b : Nat) (v : Fin (ptrXLen b)) : Fin (ptrN b) :=
  ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩

/-- `liftXCoord b` is injective. -/
theorem liftXCoord_injective (b : Nat) : Function.Injective (liftXCoord b) := by
  intro v₁ v₂ h
  ext
  exact congrArg (fun x : Fin (ptrN b) => x.val) h

/-- Embed a subset `S ⊆ Fin (ptrXLen b)` of `x`-variables into `Finset (Fin (ptrN b))`. -/
def liftXSet (b : Nat) (S : Finset (Fin (ptrXLen b))) : Finset (Fin (ptrN b)) :=
  S.image (liftXCoord b)

/-- **`Claim 2` (Exact Subfunction Count of `f_{ptr}`, HR '15 §3.2, p. 386):**
For every `b`-element subset `S ⊆ Fin (ptrXLen b)` of `x`-variables, `ptrFn b` has **exactly**
`2 ^ (2 ^ b)` (`= 2 ^ ℓ`) distinct `S`-subfunctions. -/
theorem hr15_claim2_ptr_subfuncs {b : Nat} (S : Finset (Fin (ptrXLen b))) (hS : S.card = b) :
    numSubfuncs (liftXSet b S) (ptrFn b) = 2 ^ (2 ^ b) := by
  classical
  have hcard_lift : (liftXSet b S).card = b := by
    rw [liftXSet, Finset.card_image_of_injective S (liftXCoord_injective b), hS]
  have hub : numSubfuncs (liftXSet b S) (ptrFn b) ≤ 2 ^ (2 ^ b) := by
    have h := numSubfuncs_le_two_pow_two_pow (liftXSet b S) (ptrFn b)
    rwa [hcard_lift] at h
  -- Construct `2 ^ (2 ^ b)` distinct `(liftXSet b S)`-subfunctions by fixing `y = encodePtrY b seq`
  -- and varying `x` freely over `Sᶜ`.
  let seq : Fin b → Fin (ptrXLen b) := fun t => (S.orderIsoOfFin hS t).1
  have hinj : Function.Injective seq := fun t₁ t₂ h =>
    (S.orderIsoOfFin hS).injective (Subtype.ext h)
  have himg : Finset.univ.image seq = S := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, seq]
    constructor
    · rintro ⟨t, rfl⟩; exact (S.orderIsoOfFin hS t).2
    · intro hv
      refine ⟨(S.orderIsoOfFin hS).symm ⟨v, hv⟩, ?_⟩
      simp
  let yS : Fin (ptrYLen b) → Bool := encodePtrY b seq
  have hdec : decodePtrY b yS = some ⟨seq, hinj⟩ := decodePtrY_encodePtrY hinj
  let Sc : Finset (Fin (ptrXLen b)) := (Finset.univ.image seq)ᶜ
  let compIso : Fin (2 ^ b) ≃o Sc := Sc.orderIsoOfFin (ptrCompl_card hinj)
  let σOf : (Fin (2 ^ b) → Bool) → {w : Fin (ptrN b) // w ∉ liftXSet b S} → Bool :=
    fun tbl w =>
      if hx : w.1.val < ptrXLen b then
        let v : Fin (ptrXLen b) := ⟨w.1.val, hx⟩
        if hv : v ∈ Sc then
          tbl (compIso.symm ⟨v, hv⟩)
        else false
      else
        yS ⟨w.1.val - ptrXLen b, by have := w.1.isLt; unfold ptrN at this; omega⟩
  have hsub_inj : Function.Injective (fun tbl : Fin (2 ^ b) → Bool =>
      subfunc (liftXSet b S) (ptrFn b) (σOf tbl)) := by
    intro tbl₁ tbl₂ heq
    funext addr
    -- Choose `xS` on `liftXSet b S` encoding `addr.val` in binary along `seq`.
    let xS : {w : Fin (ptrN b) // w ∈ liftXSet b S} → Bool := fun w =>
      if hx : w.1.val < ptrXLen b then
        let v : Fin (ptrXLen b) := ⟨w.1.val, hx⟩
        if hv : v ∈ S then
          natToBits b addr.val ((S.orderIsoOfFin hS).symm ⟨v, hv⟩)
        else false
      else false
    have heval_tbl : ∀ tbl : Fin (2 ^ b) → Bool,
        subfunc (liftXSet b S) (ptrFn b) (σOf tbl) xS = tbl addr := by
      intro tbl
      let fullZ : Fin (ptrN b) → Bool := fun w =>
        if hw : w ∈ liftXSet b S then xS ⟨w, hw⟩ else σOf tbl ⟨w, hw⟩
      have hy_eq : ptrSplitY fullZ = yS := by
        funext u
        dsimp only [ptrSplitY, fullZ]
        have hnotS : (⟨ptrXLen b + u.val, Nat.add_lt_add_left u.isLt _⟩ : Fin (ptrN b)) ∉
            liftXSet b S := by
          intro hmem
          rw [liftXSet, Finset.mem_image] at hmem
          obtain ⟨v, _, hv⟩ := hmem
          have : v.val = ptrXLen b + u.val := congrArg Fin.val hv
          omega
        simp only [hnotS, ↓reduceDIte, σOf]
        have hnotlt : ¬ (ptrXLen b + u.val < ptrXLen b) := by omega
        simp only [hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      have hx_seq : (fun t : Fin b => ptrSplitX fullZ (seq t)) = natToBits b addr.val := by
        funext t
        dsimp only [ptrSplitX, fullZ]
        have hmem : liftXCoord b (seq t) ∈ liftXSet b S :=
          Finset.mem_image.mpr ⟨seq t, (S.orderIsoOfFin hS t).2, rfl⟩
        change (if hw : liftXCoord b (seq t) ∈ liftXSet b S then xS ⟨liftXCoord b (seq t), hw⟩
          else σOf tbl ⟨liftXCoord b (seq t), hw⟩) = _
        rw [dite_eq_left_of_eq_true (eq_true hmem)]
        dsimp only [xS, liftXCoord]
        have hseq_mem : seq t ∈ S := (S.orderIsoOfFin hS t).2
        simp only [(seq t).isLt, ↓reduceDIte, Fin.eta]
        rw [dite_eq_left_of_eq_true (eq_true hseq_mem)]
        have hsymm : (S.orderIsoOfFin hS).symm ⟨seq t, hseq_mem⟩ = t :=
          (S.orderIsoOfFin hS).symm_apply_apply t
        rw [hsymm]
      have hbits : bitsToNat (fun t : Fin b => ptrSplitX fullZ (seq t)) = addr.val := by
        rw [hx_seq]
        exact bitsToNat_natToBits addr.isLt
      have htgt : ptrTargetCoord seq hinj (fun t => ptrSplitX fullZ (seq t)) = (compIso addr).1 := by
        unfold ptrTargetCoord
        dsimp only [compIso, Sc]
        congr 2
        ext
        exact hbits
      dsimp only [subfunc, ptrFn]
      change (match decodePtrY b (ptrSplitY fullZ) with
        | none => false
        | some ⟨seq', hinj'⟩ =>
            ptrSplitX fullZ (ptrTargetCoord seq' hinj' (fun t => ptrSplitX fullZ (seq' t)))) =
        tbl addr
      rw [hy_eq, hdec]
      dsimp only
      rw [htgt]
      dsimp only [ptrSplitX, fullZ]
      have hnotS : liftXCoord b (compIso addr).1 ∉ liftXSet b S := by
        intro hmem
        rw [liftXSet, Finset.mem_image] at hmem
        obtain ⟨v, hvS, hvEq⟩ := hmem
        have hve : v = (compIso addr).1 := liftXCoord_injective b hvEq
        rw [hve] at hvS
        have hnotIm : (compIso addr).1 ∉ Finset.univ.image seq :=
          Finset.mem_compl.mp (compIso addr).2
        rw [himg] at hnotIm
        exact hnotIm hvS
      change (if hw : liftXCoord b (compIso addr).1 ∈ liftXSet b S then _ else σOf tbl ⟨_, hw⟩) = _
      rw [dite_eq_right_of_eq_false (eq_false hnotS)]
      dsimp only [σOf, liftXCoord]
      simp only [(compIso addr).1.isLt, (compIso addr).2, ↓reduceDIte, Fin.eta]
      rw [compIso.symm_apply_apply]
    have h1 := heval_tbl tbl₁
    have h2 := heval_tbl tbl₂
    rw [← h1, ← h2]
    exact congrFun heq xS
  have hlb : 2 ^ (2 ^ b) ≤ numSubfuncs (liftXSet b S) (ptrFn b) := by
    unfold numSubfuncs
    calc 2 ^ (2 ^ b)
        = (Finset.univ : Finset (Fin (2 ^ b) → Bool)).card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      _ = ((Finset.univ : Finset (Fin (2 ^ b) → Bool)).image
            (fun tbl => subfunc (liftXSet b S) (ptrFn b) (σOf tbl))).card :=
            (Finset.card_image_of_injective _ hsub_inj).symm
      _ ≤ (subfuncs (liftXSet b S) (ptrFn b)).card := Finset.card_le_card fun φ hφ => by
            rw [Finset.mem_image] at hφ
            obtain ⟨tbl, _, rfl⟩ := hφ
            exact Finset.mem_image.mpr ⟨σOf tbl, Finset.mem_univ _, rfl⟩
  exact Nat.le_antisymm hub hlb

/-- Binary Kullback–Leibler divergence `D(q || p) = q ln(q/p) + (1 - q) ln((1 - q)/(1 - p))`. -/
noncomputable def klDiv (q p : ℝ) : ℝ :=
  q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))

/-- **Exact Global KL Lower Bound (`D(1 - γ/2 || 1 - γ) > (3/20) γ`, HR '15 §3.2, p. 386):**
Holds globally for every `0 < γ < 1` via `Real.one_sub_inv_le_log_of_pos` and `Real.log_two_lt_d9`. -/
theorem hr15_kl_div_lower_bound {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (3 / 20 : ℝ) * γ < klDiv (1 - γ / 2) (1 - γ) := by
  have h1m_pos : 0 < 1 - γ := by linarith
  have h1mh_pos : 0 < 1 - γ / 2 := by linarith
  have hratio_pos : 0 < (1 - γ / 2) / (1 - γ) := div_pos h1mh_pos h1m_pos
  have hlog1 : 1 - ((1 - γ / 2) / (1 - γ))⁻¹ ≤ Real.log ((1 - γ / 2) / (1 - γ)) :=
    Real.one_sub_inv_le_log_of_pos hratio_pos
  have hterm1 : γ / 2 ≤ (1 - γ / 2) * Real.log ((1 - γ / 2) / (1 - γ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog1 h1mh_pos.le
    have hsimp : (1 - γ / 2) * (1 - ((1 - γ / 2) / (1 - γ))⁻¹) = γ / 2 := by
      have h2m_ne : (2 : ℝ) - γ ≠ 0 := by linarith
      have h1m_ne : (1 : ℝ) - γ ≠ 0 := h1m_pos.ne'
      have h1mh_ne : (1 : ℝ) - γ / 2 ≠ 0 := h1mh_pos.ne'
      rw [inv_div]
      field_simp
      ring
    linarith
  have hterm2 : (1 - (1 - γ / 2)) * Real.log ((1 - (1 - γ / 2)) / (1 - (1 - γ))) =
      -(γ / 2) * Real.log 2 := by
    have h1 : 1 - (1 - γ / 2) = γ / 2 := by ring
    have h2 : (1 - (1 - γ / 2)) / (1 - (1 - γ)) = (2 : ℝ)⁻¹ := by
      have : 1 - (1 - γ) = γ := by ring
      rw [h1, this]
      field_simp
    rw [h2, h1, Real.log_inv]
    ring
  have hln2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  unfold klDiv
  rw [hterm2]
  nlinarith

/-- **Finite Chernoff–Hoeffding Bound for Uniform `b`-Tuples (`hr15_chernoff_hoeffding_tuple`):**
For any `N ≥ 1`, `b : Nat`, subset `V ⊆ Fin N` of density `|V| / N ≤ p`, and threshold `q` with
`0 < p < q < 1`, the number of `b`-tuples `a : Fin b → Fin N` hitting `V` at least `q * b` times
is at most `N ^ b * Real.exp (- klDiv q p * b)`. -/
theorem hr15_chernoff_hoeffding_tuple {N b : Nat} (hN : 1 ≤ N) (V : Finset (Fin N))
    {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1)
    (hdens : (V.card : ℝ) ≤ p * (N : ℝ)) :
    ((Finset.univ.filter fun a : Fin b → Fin N =>
        q * (b : ℝ) ≤ ((Finset.univ.filter fun j : Fin b => a j ∈ V).card : ℝ)).card : ℝ) ≤
      (N : ℝ) ^ b * Real.exp (-klDiv q p * (b : ℝ)) := by
  classical
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hq0 : 0 < q := lt_trans hp0 hpq
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set r : ℝ := (q * (1 - p)) / (p * (1 - q))
  have hr_gt1 : 1 < r := by
    dsimp only [r]
    rw [one_lt_div (mul_pos hp0 h1q)]
    nlinarith
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt1
  set t : ℝ := Real.log r
  have ht_pos : 0 < t := Real.log_pos hr_gt1
  have hexp_t : Real.exp t = r := Real.exp_log hr_pos
  -- Exact MGF factorization over `Fin b → Fin N`.
  let hitCount : (Fin b → Fin N) → Nat := fun a =>
    (Finset.univ.filter fun j : Fin b => a j ∈ V).card
  have hmgf_eq : (∑ a : Fin b → Fin N, Real.exp (t * (hitCount a : ℝ))) =
      ((V.card : ℝ) * r + ((N - V.card : Nat) : ℝ)) ^ b := by
    have hterm : ∀ a : Fin b → Fin N,
        Real.exp (t * (hitCount a : ℝ)) = ∏ j : Fin b, (if a j ∈ V then r else 1) := by
      intro a
      have hsum_ind : (hitCount a : ℝ) = ∑ j : Fin b, (if a j ∈ V then (1 : ℝ) else 0) := by
        dsimp only [hitCount]
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [hsum_ind, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs
      · rw [mul_one, hexp_t]
      · rw [mul_zero, Real.exp_zero]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin b) (v : Fin N) => if v ∈ V then r else (1 : ℝ))]
    have hinner : ∀ _j : Fin b,
        (∑ v : Fin N, if v ∈ V then r else (1 : ℝ)) =
          (V.card : ℝ) * r + ((N - V.card : Nat) : ℝ) := by
      intro _
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        mul_one]
      have h1 : (Finset.univ.filter fun v : Fin N => v ∈ V) = V := by
        ext v; simp
      have h2 : (Finset.univ.filter fun v : Fin N => v ∉ V).card = N - V.card := by
        have hcomp : (Finset.univ.filter fun v : Fin N => v ∉ V) = Vᶜ := by
          ext v; simp
        rw [hcomp, Finset.card_compl, Fintype.card_fin]
      rw [h1, h2]
    rw [Finset.prod_congr rfl fun j _ => hinner j, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hbase_le : (V.card : ℝ) * r + ((N - V.card : Nat) : ℝ) ≤ (N : ℝ) * ((1 - p) / (1 - q)) := by
    have hVle : V.card ≤ N := by
      calc V.card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ V
        _ = N := by simp
    have hsub_cast : ((N - V.card : Nat) : ℝ) = (N : ℝ) - (V.card : ℝ) := Nat.cast_sub hVle
    rw [hsub_cast]
    have hmon : (V.card : ℝ) * (r - 1) ≤ (p * (N : ℝ)) * (r - 1) :=
      mul_le_mul_of_nonneg_right hdens (by linarith)
    have hid : (N : ℝ) + p * (N : ℝ) * (r - 1) = (N : ℝ) * ((1 - p) / (1 - q)) := by
      dsimp only [r]
      field_simp
      ring
    linarith
  have hbase_nn : 0 ≤ (V.card : ℝ) * r + ((N - V.card : Nat) : ℝ) := by positivity
  have hmgf_le : (∑ a : Fin b → Fin N, Real.exp (t * (hitCount a : ℝ))) ≤
      (N : ℝ) ^ b * ((1 - p) / (1 - q)) ^ b := by
    rw [hmgf_eq, ← mul_pow]
    exact pow_le_pow_left₀ hbase_nn hbase_le b
  -- Markov's inequality on the bad set.
  let bad := Finset.univ.filter fun a : Fin b → Fin N => q * (b : ℝ) ≤ (hitCount a : ℝ)
  have hmarkov : (bad.card : ℝ) * Real.exp (t * (q * (b : ℝ))) ≤
      ∑ a : Fin b → Fin N, Real.exp (t * (hitCount a : ℝ)) := by
    calc (bad.card : ℝ) * Real.exp (t * (q * (b : ℝ)))
        = ∑ _a ∈ bad, Real.exp (t * (q * (b : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ bad, Real.exp (t * (hitCount a : ℝ)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hqa : q * (b : ℝ) ≤ (hitCount a : ℝ) := (Finset.mem_filter.mp ha).2
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqa ht_pos.le)
      _ ≤ ∑ a : Fin b → Fin N, Real.exp (t * (hitCount a : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
  have hkl_exp : ((1 - p) / (1 - q)) ^ b * Real.exp (-(t * (q * (b : ℝ)))) =
      Real.exp (-klDiv q p * (b : ℝ)) := by
    have hbase_pos : 0 < (1 - p) / (1 - q) := div_pos h1p h1q
    have hpow_exp : ((1 - p) / (1 - q)) ^ b = Real.exp ((b : ℝ) * Real.log ((1 - p) / (1 - q))) := by
      rw [Real.exp_nat_mul, Real.exp_log hbase_pos]
    rw [hpow_exp, ← Real.exp_add]
    congr 1
    -- Verify `b * ln((1-p)/(1-q)) - t * q * b = -klDiv q p * b`.
    have ht_split : t = Real.log (q / p) + Real.log ((1 - p) / (1 - q)) := by
      dsimp only [t, r]
      have hfac : q * (1 - p) / (p * (1 - q)) = (q / p) * ((1 - p) / (1 - q)) :=
        mul_div_mul_comm q (1 - p) p (1 - q)
      rw [hfac, Real.log_mul (div_pos hq0 hp0).ne' hbase_pos.ne']
    have hinv_log : Real.log ((1 - q) / (1 - p)) = -Real.log ((1 - p) / (1 - q)) := by
      have : (1 - q) / (1 - p) = ((1 - p) / (1 - q))⁻¹ := by field_simp
      rw [this, Real.log_inv]
    unfold klDiv
    rw [ht_split, hinv_log]
    ring
  have hcomb : (bad.card : ℝ) * Real.exp (t * (q * (b : ℝ))) ≤
      (N : ℝ) ^ b * ((1 - p) / (1 - q)) ^ b := le_trans hmarkov hmgf_le
  have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-(t * (q * (b : ℝ))))).le
  have hcancel : (bad.card : ℝ) * Real.exp (t * (q * (b : ℝ))) *
      Real.exp (-(t * (q * (b : ℝ)))) = (bad.card : ℝ) := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hcancel, mul_assoc, hkl_exp] at hmul
  exact hmul

end Claim2KLAndChernoff

/-! ## Section 4: Repaired `Claim 3` (`ℓ ≥ 4096`), `Theorem 2`, & Exponential `C^2` vs `C` Separation -/

section Claim3Theorem2AndSeparation

/-- **Falsification of HR '15 `Claim 3`'s `ℓ > 100` Threshold (`hr15_claim3_falsify_ell_128`):**
At `ℓ = 128 > 100` (`b = 7`, `|x| = 135`), the probability that `7` uniformly sampled indices from
`x ∪ y` are pairwise distinct and all fall in `x` is strictly `< 1 / 10 < 1 / 2` under standard
`b(b+1) = 56`-bit encoding (`N = 191`), and strictly `< 1 / 6 < 1 / 2` even under optimal
`⌈log₂ C(135, 7)⌉ = 38`-bit encoding (`N = 173`). -/
theorem hr15_claim3_falsify_ell_128 :
    10 * (∏ j ∈ Finset.range 7, (135 - j)) < (135 + 56) ^ 7 ∧
    Nat.choose 135 7 ≤ 2 ^ 38 ∧
    6 * (∏ j ∈ Finset.range 7, (135 - j)) < (135 + 38) ^ 7 := by
  have hprod : (∏ j ∈ Finset.range 7, (135 - j)) = 135 * 134 * 133 * 132 * 131 * 130 * 129 := by
    simp [Finset.prod_range_succ]
  have hchoose : Nat.choose 135 7 = 135 * 134 * 133 * 132 * 131 * 130 * 129 / Nat.factorial 7 := by
    rw [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_eq_prod_range, hprod]
  have hfac7 : Nat.factorial 7 = 5040 := by decide
  rw [hprod, hchoose, hfac7]
  norm_num

/-- Elementary induction establishing the union-bound margin for `Claim 3` at `b ≥ 12`
(`ℓ = 2 ^ b ≥ 4096`): `2 * (b * ptrYLen b + b * (b - 1) / 2) < ptrN b`. -/
theorem hr15_claim3_union_margin {b : Nat} (hb : 12 ≤ b) :
    2 * (b * ptrYLen b + b * (b - 1) / 2) < ptrN b := by
  have hmain : ∀ k : Nat, 12 ≤ k → 2 * k ^ 3 + 2 * k ^ 2 < 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases hk12 : k < 12
        · have : k = 11 := by omega
          subst this; norm_num
        · have ih' := ih (by omega)
          have hstep : 2 * (k + 1) ^ 3 + 2 * (k + 1) ^ 2 ≤ 2 * (2 * k ^ 3 + 2 * k ^ 2) := by
            have hk_ge : 12 ≤ k := by omega
            nlinarith [sq_nonneg k]
          calc 2 * (k + 1) ^ 3 + 2 * (k + 1) ^ 2
              ≤ 2 * (2 * k ^ 3 + 2 * k ^ 2) := hstep
            _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih' (by omega)
            _ = 2 ^ (k + 1) := by ring
  have h1 := hmain b hb
  have hdiv : 2 * (b * (b - 1) / 2) ≤ b * (b - 1) := Nat.mul_div_le (b * (b - 1)) 2
  have hprod : b * (b - 1) + b = b ^ 2 := by
    have : (b - 1) + 1 = b := by omega
    calc b * (b - 1) + b = b * ((b - 1) + 1) := by ring
      _ = b * b := by rw [this]
      _ = b ^ 2 := by ring
  unfold ptrN ptrXLen ptrYLen
  have hexp : 2 * (b * (b * (b + 1))) = 2 * b ^ 3 + 2 * b ^ 2 := by ring
  have hsub : b * (b - 1) ≤ b * (b + 1) := Nat.mul_le_mul_left b (by omega)
  omega

/-- **Good-Tuple Density Bound for Repaired `Claim 3` (`b ≥ 12`, `ℓ = 2 ^ b ≥ 4096`):**
More than half of all `b`-tuples `a : Fin b → Fin (ptrN b)` are injective and land entirely in the
`x`-coordinates (`a t < ptrXLen b`). -/
theorem hr15_claim3_good_tuple_prob_gt_half {b : Nat} (hb : 12 ≤ b) :
    let N := ptrN b
    let good := Finset.univ.filter fun a : Fin b → Fin N =>
      Function.Injective a ∧ ∀ t : Fin b, (a t).val < ptrXLen b
    ((N ^ b : Nat) : ℝ) / 2 < (good.card : ℝ) := by
  classical
  let N := ptrN b
  let good := Finset.univ.filter fun a : Fin b → Fin N =>
    Function.Injective a ∧ ∀ t : Fin b, (a t).val < ptrXLen b
  let badY (t : Fin b) : Finset (Fin b → Fin N) :=
    Finset.univ.filter fun a => ptrXLen b ≤ (a t).val
  let pairs : Finset (Fin b × Fin b) :=
    Finset.univ.filter fun p : Fin b × Fin b => p.1.val < p.2.val
  let badDup (p : Fin b × Fin b) : Finset (Fin b → Fin N) :=
    Finset.univ.filter fun a => a p.1 = a p.2
  have hbad_cover : goodᶜ ⊆ (Finset.univ.biUnion badY) ∪ (pairs.biUnion badDup) := by
    intro a ha
    rw [Finset.mem_compl] at ha
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_forall,
      not_lt] at ha
    rcases ha with hnotinj | ⟨t, ht⟩
    · apply Finset.mem_union_right
      unfold Function.Injective at hnotinj
      push Not at hnotinj
      obtain ⟨t₁, t₂, heq, hne⟩ := hnotinj
      by_cases hlt : t₁.val < t₂.val
      · exact Finset.mem_biUnion.mpr ⟨(t₁, t₂),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
      · have hgt : t₂.val < t₁.val := by
          have : t₁.val ≠ t₂.val := fun h => hne (Fin.ext h)
          omega
        exact Finset.mem_biUnion.mpr ⟨(t₂, t₁),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩⟩
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  have hbadY_card : ∀ t : Fin b, (badY t).card = ptrYLen b * N ^ (b - 1) := by
    intro t
    let e : (Fin b → Fin N) ≃ Fin N × ({j : Fin b // j ≠ t} → Fin N) :=
      { toFun := fun a => (a t, fun j => a j.1)
        invFun := fun p j => if hj : j = t then p.1 else p.2 ⟨j, hj⟩
        left_inv := fun a => by
          funext j
          dsimp only
          split_ifs with hj
          · subst hj; rfl
          · rfl
        right_inv := fun ⟨v, f⟩ => by
          apply Prod.ext
          · simp
          · funext ⟨j, hj⟩; simp [hj] }
    have himg : badY t = (Finset.univ.filter (fun v : Fin N => ptrXLen b ≤ v.val) ×ˢ
        (Finset.univ : Finset ({j : Fin b // j ≠ t} → Fin N))).map e.symm.toEmbedding := by
      ext a
      simp only [badY, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_product, Equiv.coe_toEmbedding]
      constructor
      · intro ha
        refine ⟨e a, ⟨ha, trivial⟩, e.symm_apply_apply a⟩
      · rintro ⟨⟨v, f⟩, ⟨hv, _⟩, rfl⟩
        simpa [e] using hv
    rw [himg, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
    have hcard_y : (Finset.univ.filter fun v : Fin N => ptrXLen b ≤ v.val).card = ptrYLen b := by
      have hbi : (Finset.univ.filter fun v : Fin N => ptrXLen b ≤ v.val) =
          (Finset.univ : Finset (Fin (ptrYLen b))).image
            (fun u => ⟨ptrXLen b + u.val, Nat.add_lt_add_left u.isLt _⟩) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hv
          refine ⟨⟨v.val - ptrXLen b, by have := v.isLt; unfold N ptrN at this; omega⟩, ?_⟩
          ext; dsimp only; omega
        · rintro ⟨u, rfl⟩; dsimp only; omega
      rw [hbi, Finset.card_image_of_injective]
      · simp
      · intro u₁ u₂ h; ext; have := congrArg Fin.val h; dsimp only at this; omega
    have hcard_sub : Fintype.card {j : Fin b // j ≠ t} = b - 1 := by
      have h := Fintype.card_congr (Equiv.subtypeEquivRight fun j : Fin b =>
        show j ≠ t ↔ j ∈ (Finset.univ.erase t : Finset (Fin b)) by simp)
      rw [h, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ t),
        Finset.card_univ, Fintype.card_fin]
    rw [hcard_y, hcard_sub]
  have hbadDup_card : ∀ p ∈ pairs, (badDup p).card = N ^ (b - 1) := by
    intro p hp
    have hne : p.1 ≠ p.2 := fun h => by
      have hlt := (Finset.mem_filter.mp hp).2
      rw [h] at hlt
      exact Nat.lt_irrefl _ hlt
    let e : {a : Fin b → Fin N // a ∈ badDup p} ≃ ({j : Fin b // j ≠ p.2} → Fin N) :=
      { toFun := fun a j => a.1 j.1
        invFun := fun f => ⟨fun j => if hj : j = p.2 then f ⟨p.1, hne⟩ else f ⟨j, hj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hne]⟩⟩
        left_inv := fun ⟨a, ha⟩ => by
          apply Subtype.ext
          funext j
          dsimp only
          have haeq : a p.1 = a p.2 := (Finset.mem_filter.mp ha).2
          split_ifs with hj
          · subst hj; exact haeq
          · rfl
        right_inv := fun f => by
          funext ⟨j, hj⟩; simp [hj] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    have hcard_sub : Fintype.card {j : Fin b // j ≠ p.2} = b - 1 := by
      have h := Fintype.card_congr (Equiv.subtypeEquivRight fun j : Fin b =>
        show j ≠ p.2 ↔ j ∈ (Finset.univ.erase p.2 : Finset (Fin b)) by simp)
      rw [h, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ p.2),
        Finset.card_univ, Fintype.card_fin]
    rw [hcard_sub]
  have hpairs_card : pairs.card = b * (b - 1) / 2 := by
    have h2 : 2 * pairs.card = b * (b - 1) := by
      let diag : Finset (Fin b × Fin b) := Finset.univ.filter fun p => p.1 = p.2
      let rev : Finset (Fin b × Fin b) := Finset.univ.filter fun p => p.2.val < p.1.val
      have hrev_eq : rev.card = pairs.card := by
        have hbi : rev = pairs.image Prod.swap := by
          ext ⟨i, j⟩
          simp only [rev, pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
          constructor
          · intro h; exact ⟨j, i, h, rfl, rfl⟩
          · rintro ⟨x, y, h, rfl, rfl⟩; exact h
        rw [hbi, Finset.card_image_of_injective _ Prod.swap_injective]
      have hdisj1 : Disjoint pairs rev := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [pairs, rev, Finset.mem_filter] at h1 h2; omega
      have hdisj2 : Disjoint (pairs ∪ rev) diag := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_union, pairs, rev, diag, Finset.mem_filter] at h1 h2
        rcases h1 with h1 | h1 <;> [exact absurd (congrArg Fin.val h2.2) (ne_of_lt h1.2);
          exact absurd (congrArg Fin.val h2.2) (ne_of_gt h1.2)]
      have huniv : pairs ∪ rev ∪ diag = Finset.univ := by
        ext ⟨i, j⟩
        simp only [Finset.mem_union, pairs, rev, diag, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        rcases lt_trichotomy i.val j.val with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Fin.ext h)
        · exact Or.inl (Or.inr h)
      have htot := congrArg Finset.card huniv
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        hrev_eq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
      have hdiag : diag.card = b := by
        have hbi : diag = (Finset.univ : Finset (Fin b)).image (fun i => (i, i)) := by
          ext ⟨i, j⟩
          simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Prod.mk.injEq]
          exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨x, hx1, hx2⟩ => hx1.symm.trans hx2⟩
        rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]
      rw [hdiag] at htot
      have hbb : b * (b - 1) + b = b * b := by
        have : (b - 1) + 1 = b := by omega
        calc b * (b - 1) + b = b * ((b - 1) + 1) := by ring
          _ = b * b := by rw [this]
      omega
    omega
  have hbad_card : goodᶜ.card ≤ (b * ptrYLen b + b * (b - 1) / 2) * N ^ (b - 1) := by
    calc goodᶜ.card
        ≤ ((Finset.univ.biUnion badY) ∪ (pairs.biUnion badDup)).card := Finset.card_le_card hbad_cover
      _ ≤ (Finset.univ.biUnion badY).card + (pairs.biUnion badDup).card := Finset.card_union_le _ _
      _ ≤ (∑ t : Fin b, (badY t).card) + (∑ p ∈ pairs, (badDup p).card) :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ = b * (ptrYLen b * N ^ (b - 1)) + pairs.card * N ^ (b - 1) := by
            rw [Finset.sum_congr rfl (fun t _ => hbadY_card t),
              Finset.sum_congr rfl (fun p hp => hbadDup_card p hp),
              Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, smul_eq_mul]
      _ = (b * ptrYLen b + b * (b - 1) / 2) * N ^ (b - 1) := by rw [hpairs_card]; ring
  have hmargin := hr15_claim3_union_margin hb
  have hN_pow_pos : 0 < N ^ (b - 1) := Nat.pow_pos (by unfold N ptrN ptrXLen; positivity)
  have hNb : N * N ^ (b - 1) = N ^ b := by
    have : (b - 1) + 1 = b := by omega
    calc N * N ^ (b - 1) = N ^ ((b - 1) + 1) := by rw [pow_succ, Nat.mul_comm]
      _ = N ^ b := by rw [this]
  have h2bad_lt : 2 * goodᶜ.card < N ^ b := by
    calc 2 * goodᶜ.card
        ≤ 2 * ((b * ptrYLen b + b * (b - 1) / 2) * N ^ (b - 1)) := Nat.mul_le_mul_left 2 hbad_card
      _ = (2 * (b * ptrYLen b + b * (b - 1) / 2)) * N ^ (b - 1) := by ring
      _ < N * N ^ (b - 1) := Nat.mul_lt_mul_of_pos_right hmargin hN_pow_pos
      _ = N ^ b := hNb
  have htot : good.card + goodᶜ.card = N ^ b := by
    rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h2good : N ^ b < 2 * good.card := by omega
  have h2good_r : ((N ^ b : Nat) : ℝ) < 2 * (good.card : ℝ) := by exact_mod_cast h2good
  linarith

/-- **Repaired `Claim 3` (`[HR15-CLM3-4096]`, HR '15 §3.2, p. 386):**
With `c = 1 / 5` (`0 < c < 1 / 2`), for every `0 < γ < 1`, every `b ≥ 12` (`ℓ = 2 ^ b ≥ 4096`),
and every family of `m` subsets `V : Fin m → Finset (Fin (ptrN b))` each of size
`|V i| ≤ (1 - γ) * ptrN b` with `m < ℓ ^ (γ / 5) / 2`, there exists a `b`-element subset
`S ⊆ Fin (ptrXLen b)` such that every `V i` intersects `liftXSet b S` in strictly fewer than
`(1 - γ / 2) * b` variables. -/
theorem hr15_claim3_repaired_4096 {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {b m : Nat}
    (hb : 12 ≤ b) (V : Fin m → Finset (Fin (ptrN b)))
    (hV : ∀ i : Fin m, ((V i).card : ℝ) ≤ (1 - γ) * (ptrN b : ℝ))
    (hm : (m : ℝ) < ((2 ^ b : Nat) : ℝ) ^ (γ / 5) / 2) :
    ∃ S : Finset (Fin (ptrXLen b)), S.card = b ∧
      ∀ i : Fin m, (((V i ∩ liftXSet b S).card : Nat) : ℝ) < (1 - γ / 2) * (b : ℝ) := by
  classical
  let N := ptrN b
  have hN_pos : 1 ≤ N := by
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    unfold N ptrN ptrXLen; omega
  let good := Finset.univ.filter fun a : Fin b → Fin N =>
    Function.Injective a ∧ ∀ t : Fin b, (a t).val < ptrXLen b
  let badHit (i : Fin m) : Finset (Fin b → Fin N) :=
    Finset.univ.filter fun a : Fin b → Fin N =>
      (1 - γ / 2) * (b : ℝ) ≤ ((Finset.univ.filter fun t : Fin b => a t ∈ V i).card : ℝ)
  have hgood_gt := hr15_claim3_good_tuple_prob_gt_half hb
  -- Bound each `badHit i` via Chernoff–Hoeffding + rational KL `D(1 - γ/2 || 1 - γ) > (3/20) γ`.
  have hkl_gt : (1 / 5 : ℝ) * γ * Real.log 2 < klDiv (1 - γ / 2) (1 - γ) := by
    have hkl := hr15_kl_div_lower_bound hγ0 hγ1
    have hln2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    nlinarith
  have hexp_le : Real.exp (-klDiv (1 - γ / 2) (1 - γ) * (b : ℝ)) ≤
      (((2 ^ b : Nat) : ℝ) ^ (γ / 5))⁻¹ := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have h2b_pos : (0 : ℝ) < ((2 ^ b : Nat) : ℝ) := by positivity
    have hrhs : (((2 ^ b : Nat) : ℝ) ^ (γ / 5))⁻¹ =
        Real.exp (-((1 / 5 : ℝ) * γ * Real.log 2) * (b : ℝ)) := by
      rw [Real.rpow_def_of_pos h2b_pos, ← Real.exp_neg]
      have hlog : Real.log ((2 ^ b : Nat) : ℝ) = (b : ℝ) * Real.log 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      rw [hlog]
      congr 1
      ring
    rw [hrhs]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hbad_i : ∀ i : Fin m, ((badHit i).card : ℝ) ≤
      ((N ^ b : Nat) : ℝ) * (((2 ^ b : Nat) : ℝ) ^ (γ / 5))⁻¹ := by
    intro i
    have hch := hr15_chernoff_hoeffding_tuple (b := b) hN_pos (V i) (p := 1 - γ) (q := 1 - γ / 2)
      (by linarith) (by linarith) (by linarith) (hV i)
    have hcast : ((N ^ b : Nat) : ℝ) = (N : ℝ) ^ b := by push_cast; rfl
    rw [hcast]
    exact le_trans hch (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  have hunion_le : (((Finset.univ.biUnion badHit).card : Nat) : ℝ) ≤ ((N ^ b : Nat) : ℝ) / 2 := by
    have h1 : (Finset.univ.biUnion badHit).card ≤ ∑ i : Fin m, (badHit i).card :=
      Finset.card_biUnion_le
    have h1r : (((Finset.univ.biUnion badHit).card : Nat) : ℝ) ≤
        ∑ i : Fin m, ((badHit i).card : ℝ) := by exact_mod_cast h1
    have h2 : (∑ i : Fin m, ((badHit i).card : ℝ)) ≤
        (m : ℝ) * (((N ^ b : Nat) : ℝ) * (((2 ^ b : Nat) : ℝ) ^ (γ / 5))⁻¹) := by
      calc ∑ i : Fin m, ((badHit i).card : ℝ)
          ≤ ∑ _i : Fin m, ((N ^ b : Nat) : ℝ) * (((2 ^ b : Nat) : ℝ) ^ (γ / 5))⁻¹ :=
            Finset.sum_le_sum fun i _ => hbad_i i
        _ = (m : ℝ) * (((N ^ b : Nat) : ℝ) * (((2 ^ b : Nat) : ℝ) ^ (γ / 5))⁻¹) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2b_rpow_pos : (0 : ℝ) < ((2 ^ b : Nat) : ℝ) ^ (γ / 5) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hfrac : (m : ℝ) * (((2 ^ b : Nat) : ℝ) ^ (γ / 5))⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h2b_rpow_pos]
      linarith
    have h3 : (m : ℝ) * (((N ^ b : Nat) : ℝ) * (((2 ^ b : Nat) : ℝ) ^ (γ / 5))⁻¹) ≤
        ((N ^ b : Nat) : ℝ) / 2 := by
      have hrew : (m : ℝ) * (((N ^ b : Nat) : ℝ) * (((2 ^ b : Nat) : ℝ) ^ (γ / 5))⁻¹) =
          ((N ^ b : Nat) : ℝ) * ((m : ℝ) * (((2 ^ b : Nat) : ℝ) ^ (γ / 5))⁻¹) := by ring
      rw [hrew]
      have := mul_le_mul_of_nonneg_left hfrac (show (0 : ℝ) ≤ ((N ^ b : Nat) : ℝ) by positivity)
      linarith
    exact le_trans h1r (le_trans h2 h3)
  -- Since `|⋃ badHit| ≤ N^b / 2 < |good|`, there exists `a ∈ good \ ⋃ badHit`.
  have hlt_card : (Finset.univ.biUnion badHit).card < good.card := by
    have : (((Finset.univ.biUnion badHit).card : Nat) : ℝ) < (good.card : ℝ) :=
      lt_of_le_of_lt hunion_le hgood_gt
    exact_mod_cast this
  have hdiff_ne : (good \ Finset.univ.biUnion badHit).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have := Finset.card_le_card hemp
    omega
  obtain ⟨a, ha_mem⟩ := hdiff_ne
  rw [Finset.mem_sdiff] at ha_mem
  have ha_good := (Finset.mem_filter.mp ha_mem.1).2
  have ha_notbad : ∀ i : Fin m, a ∉ badHit i := fun i hi =>
    ha_mem.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩)
  let seq : Fin b → Fin (ptrXLen b) := fun t => ⟨(a t).val, ha_good.2 t⟩
  have hseq_inj : Function.Injective seq := fun t₁ t₂ h =>
    ha_good.1 (Fin.ext (congrArg (fun x : Fin (ptrXLen b) => x.val) h))
  let S : Finset (Fin (ptrXLen b)) := Finset.univ.image seq
  refine ⟨S, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hseq_inj, Finset.card_univ, Fintype.card_fin]
  · intro i
    have hnot := ha_notbad i
    simp only [badHit, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    have hcard_eq : (V i ∩ liftXSet b S).card =
        (Finset.univ.filter fun t : Fin b => a t ∈ V i).card := by
      have hbi : V i ∩ liftXSet b S =
          (Finset.univ.filter fun t : Fin b => a t ∈ V i).image a := by
        ext w
        simp only [Finset.mem_inter, liftXSet, S, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_filter]
        constructor
        · rintro ⟨hwV, ⟨v, ⟨t, rfl⟩, rfl⟩⟩
          have hlift : liftXCoord b (seq t) = a t := by ext; rfl
          rw [hlift] at hwV ⊢
          exact ⟨t, hwV, rfl⟩
        · rintro ⟨t, htV, rfl⟩
          refine ⟨htV, seq t, ⟨t, rfl⟩, ?_⟩
          ext; rfl
      rw [hbi, Finset.card_image_of_injective _ ha_good.1]
    rw [hcard_eq]
    exact hnot

/-- **`Theorem 2` (Depth-2 Medium Fan-In Lower Bound, HR '15 §1 & §3.2, p. 383 & 386):**
For every `0 < γ < 1`, every `b ≥ 12` (`ℓ = 2 ^ b ≥ 4096`), and every layered depth-2 circuit `C`
of bottom fan-in `≤ ⌊(1 - γ) * ptrN b⌋` computing `ptrFn b`:
1. `((2 ^ b : Nat) : ℝ) ^ (γ / 5) / 2 ≤ (C.size : ℝ)`, and
2. `((ptrN b : ℝ)) ^ (γ / 5) / 4 ≤ (C.size : ℝ)` (`C^2_{(1-γ)n}(f_{ptr}) = Ω(n^{γ/5})`). -/
theorem hr15_theorem2_depth2_ptr_lb {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {b : Nat}
    (hb : 12 ≤ b) (C : Depth2MedFanInCircuit (ptrN b))
    (hfan : C.HasFanIn (Nat.floor ((1 - γ) * (ptrN b : ℝ))))
    (heval : ∀ z : Fin (ptrN b) → Bool, C.eval z = ptrFn b z) :
    ((2 ^ b : Nat) : ℝ) ^ (γ / 5) / 2 ≤ (C.size : ℝ) ∧
    ((ptrN b : ℝ)) ^ (γ / 5) / 4 ≤ (C.size : ℝ) := by
  have hlb_ell : ((2 ^ b : Nat) : ℝ) ^ (γ / 5) / 2 ≤ (C.size : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hV : ∀ i : Fin C.size, (((C.bottom i).vars.card : Nat) : ℝ) ≤ (1 - γ) * (ptrN b : ℝ) := by
      intro i
      have h1 : (C.bottom i).vars.card ≤ Nat.floor ((1 - γ) * (ptrN b : ℝ)) := hfan i
      have h1r : (((C.bottom i).vars.card : Nat) : ℝ) ≤
          (Nat.floor ((1 - γ) * (ptrN b : ℝ)) : ℝ) := by exact_mod_cast h1
      exact le_trans h1r (Nat.floor_le (by positivity))
    obtain ⟨S, hScard, hSsmall⟩ := hr15_claim3_repaired_4096 hγ0 hγ1 hb
      (fun i => (C.bottom i).vars) hV hlt
    -- Bound `numSubfuncs (liftXSet b S) C.eval` from above using `hSsmall`.
    let t := Nat.floor ((1 - γ / 2) * (b : ℝ))
    have hsub_ub : numSubfuncs (liftXSet b S) C.eval ≤ 2 ^ (C.size * 2 ^ t) := by
      have hprod := numSubfuncs_depth2_le_prod (liftXSet b S) C
      have heach : ∀ i : Fin C.size,
          numSubfuncs (liftXSet b S) (C.bottom i).fn ≤ 2 ^ (2 ^ t) := by
        intro i
        have hloc := numSubfuncs_local_le (liftXSet b S) (C.bottom i)
        have hcard_le : ((C.bottom i).vars ∩ liftXSet b S).card ≤ t :=
          Nat.le_floor (hSsmall i).le
        exact le_trans hloc (Nat.pow_le_pow_right (by omega)
          (Nat.pow_le_pow_right (by omega) hcard_le))
      calc numSubfuncs (liftXSet b S) C.eval
          ≤ ∏ i : Fin C.size, numSubfuncs (liftXSet b S) (C.bottom i).fn := hprod
        _ ≤ ∏ _i : Fin C.size, 2 ^ (2 ^ t) := Finset.prod_le_prod (fun i _ => heach i)
        _ = (2 ^ (2 ^ t)) ^ C.size := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = 2 ^ (C.size * 2 ^ t) := by rw [← Nat.pow_mul, Nat.mul_comm]
    -- Compare with `Claim 2` (`numSubfuncs = 2 ^ (2 ^ b)`).
    have hclm2 := hr15_claim2_ptr_subfuncs S hScard
    rw [← numSubfuncs_congr (liftXSet b S) heval] at hclm2
    rw [hclm2] at hsub_ub
    have hexp_le : 2 ^ b ≤ C.size * 2 ^ t :=
      (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hsub_ub
    have hexp_r : ((2 ^ b : Nat) : ℝ) ≤ (C.size : ℝ) * (2 : ℝ) ^ t := by exact_mod_cast hexp_le
    have h2t_le : (2 : ℝ) ^ t ≤ ((2 ^ b : Nat) : ℝ) ^ (1 - γ / 2) := by
      have ht_le : (t : ℝ) ≤ (1 - γ / 2) * (b : ℝ) :=
        Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      calc (2 : ℝ) ^ t
          = (2 : ℝ) ^ (t : ℝ) := (Real.rpow_natCast 2 t).symm
        _ ≤ (2 : ℝ) ^ ((1 - γ / 2) * (b : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) ht_le
        _ = (2 : ℝ) ^ ((b : ℝ) * (1 - γ / 2)) := by congr 1; ring
        _ = ((2 : ℝ) ^ (b : ℝ)) ^ (1 - γ / 2) :=
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _
        _ = ((2 ^ b : Nat) : ℝ) ^ (1 - γ / 2) := by rw [Real.rpow_natCast]; push_cast; rfl
    have h2b_pos : (0 : ℝ) < ((2 ^ b : Nat) : ℝ) := by positivity
    have hmul_le : ((2 ^ b : Nat) : ℝ) ≤ (C.size : ℝ) * ((2 ^ b : Nat) : ℝ) ^ (1 - γ / 2) :=
      le_trans hexp_r (mul_le_mul_of_nonneg_left h2t_le (Nat.cast_nonneg _))
    have hsplit : ((2 ^ b : Nat) : ℝ) =
        ((2 ^ b : Nat) : ℝ) ^ (γ / 2) * ((2 ^ b : Nat) : ℝ) ^ (1 - γ / 2) := by
      rw [← Real.rpow_add h2b_pos, show γ / 2 + (1 - γ / 2) = 1 by ring, Real.rpow_one]
    have hpow_pos : 0 < ((2 ^ b : Nat) : ℝ) ^ (1 - γ / 2) := Real.rpow_pos_of_pos h2b_pos _
    have hm_ge : ((2 ^ b : Nat) : ℝ) ^ (γ / 2) ≤ (C.size : ℝ) := by
      conv_lhs at hmul_le => rw [hsplit]
      exact le_of_mul_le_mul_right hmul_le hpow_pos
    have hmono : ((2 ^ b : Nat) : ℝ) ^ (γ / 5) ≤ ((2 ^ b : Nat) : ℝ) ^ (γ / 2) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · exact_mod_cast (by have : 1 ≤ 2 ^ b := Nat.one_le_two_pow; exact this)
      · linarith
    have hpos_rpow : 0 < ((2 ^ b : Nat) : ℝ) ^ (γ / 5) := Real.rpow_pos_of_pos h2b_pos _
    linarith
  refine ⟨hlb_ell, ?_⟩
  -- For `b ≥ 12`, `ptrN b ≤ 2 * 2 ^ b`, so `(ptrN b)^(γ/5) ≤ 2^(γ/5) * (2^b)^(γ/5) ≤ 2 * (2^b)^(γ/5)`.
  have hn_le_2ell : ptrN b ≤ 2 * 2 ^ b := by
    have hm := hr15_claim3_union_margin hb
    have hquad : b ^ 2 + 2 * b ≤ 2 ^ b := by
      have hrec : ∀ k : Nat, 12 ≤ k → k ^ 2 + 2 * k ≤ 2 ^ k := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
            by_cases hk12 : k < 12
            · have : k = 11 := by omega
              subst this; norm_num
            · have ih' := ih (by omega)
              have hstep : (k + 1) ^ 2 + 2 * (k + 1) ≤ 2 * (k ^ 2 + 2 * k) := by
                have : 12 ≤ k := by omega
                nlinarith
              calc (k + 1) ^ 2 + 2 * (k + 1)
                  ≤ 2 * (k ^ 2 + 2 * k) := hstep
                _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih'
                _ = 2 ^ (k + 1) := by ring
      exact hrec b hb
    unfold ptrN ptrXLen ptrYLen
    have : b + b * (b + 1) = b ^ 2 + 2 * b := by ring
    omega
  have hn_rpow : ((ptrN b : ℝ)) ^ (γ / 5) ≤ 2 * ((2 ^ b : Nat) : ℝ) ^ (γ / 5) := by
    have hle_r : (ptrN b : ℝ) ≤ 2 * ((2 ^ b : Nat) : ℝ) := by exact_mod_cast hn_le_2ell
    have h2_rpow : (2 : ℝ) ^ (γ / 5) ≤ 2 := by
      calc (2 : ℝ) ^ (γ / 5) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    calc ((ptrN b : ℝ)) ^ (γ / 5)
        ≤ (2 * ((2 ^ b : Nat) : ℝ)) ^ (γ / 5) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hle_r (by positivity)
      _ = (2 : ℝ) ^ (γ / 5) * ((2 ^ b : Nat) : ℝ) ^ (γ / 5) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * ((2 ^ b : Nat) : ℝ) ^ (γ / 5) :=
          mul_le_mul_of_nonneg_right h2_rpow (by positivity)
  linarith

/-- **Tight Exponential Separation Between Depth-2 (`C^2_k`) and General (`C_k`) Medium Fan-In
Circuits (`Propositions 4 & 5` + `Theorem 2`, HR '15 §1, §2, §3.2):**
For every fixed `0 < γ < 1 / 2`, for all sufficiently large `b`, `ptrFn b` simultaneously obeys:
1. General medium fan-in upper bound `C_{(1-γ)n}(ptrFn b) ≤ ⌊18 * γ * log₂ n⌋`,
2. Depth-2 lower bound `C^2_{(1-γ)n}(ptrFn b) ≥ n ^ (γ / 5) / 4` against EVERY depth-2 circuit
   of bottom fan-in `⌊(1 - γ) * n⌋`,
3. Matching depth-2 upper bound `C^2_{(1-γ)n}(ptrFn b) ≤ n ^ (20 * γ)` via `Proposition 4`. -/
theorem hr15_exponential_depth2_vs_general_separation {γ : ℝ} (hγ0 : 0 < γ) (hγhalf : γ < 1 / 2) :
    ∃ B : Nat, 12 ≤ B ∧ ∀ b : Nat, B ≤ b →
      HasMedFanInSize (ptrFn b) (Nat.floor ((1 - γ) * (ptrN b : ℝ)))
        (Nat.floor (18 * γ * (Nat.log 2 (ptrN b) : ℝ))) ∧
      (∀ C : Depth2MedFanInCircuit (ptrN b),
        C.HasFanIn (Nat.floor ((1 - γ) * (ptrN b : ℝ))) →
        (∀ z, C.eval z = ptrFn b z) →
        ((ptrN b : ℝ)) ^ (γ / 5) / 4 ≤ (C.size : ℝ)) ∧
      (∃ m : Nat, HasDepth2MedFanInSize (ptrFn b) (Nat.floor ((1 - γ) * (ptrN b : ℝ))) m ∧
        (m : ℝ) ≤ ((ptrN b : ℝ)) ^ (20 * γ)) := by
  obtain ⟨B₀, _, hB₀⟩ := hr15_prop5_asymptotic_ub hγ0 hγhalf
  refine ⟨max 12 B₀, le_max_left 12 B₀, fun b hb => ?_⟩
  have hb12 : 12 ≤ b := le_trans (le_max_left 12 B₀) hb
  have hb0 : B₀ ≤ b := le_trans (le_max_right 12 B₀) hb
  obtain ⟨hCk, hD2ub⟩ := hB₀ b hb0
  refine ⟨hCk, fun C hfan heval => ?_, hD2ub⟩
  exact (hr15_theorem2_depth2_ptr_lb hγ0 (by linarith) hb12 C hfan heval).2

end Claim3Theorem2AndSeparation

end PNP.HR15Depth2AndFormulaLBTheorem
