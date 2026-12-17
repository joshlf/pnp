/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DM02KnowledgeCompilationMapCore
import PNP.ArenasBBL23SHAPdDNNFCore
import PNP.ArenasBBL23SHAPNonApproxCore

/-!
# Complexity of Comparing SHAP-Scores Core (Section 7)

This module formalizes Section 7 (`Theorem 16`, `Corollary 17`, `Lemmas 18–25`, and
`Appendices C.2–C.3`) of Marcelo Arenas, Pablo Barceló, Leopoldo Bertossi, and Mikaël Monet,
*"On the Complexity of SHAP-Score-Based Explanations: Tractability via Knowledge Compilation
and Non-Approximability Results"* (*Journal of Machine Learning Research* **24**(63):1–58, 2023;
`arXiv:2104.08015v2`), over exact rational (`ℚ`) uniform distributions.

## Main Components

1. **SHAP Difference & Reduction Lemmas (`Lemmas 18–21`):**
   - `lemma19_shap_sub_general` (Appendix C.2): `SHAP(M, e, x) - SHAP(M, e, y)` summed over
     subsets `S ⊆ X \ {x, y}` with factorial coefficient `|S|! (|X| - |S| - 2)! / (|X| - 1)!`.
   - `lemma20_shap_and_notLast`: closed form for `SHAP(M ∧ ¬x, e, x)`.
   - `lemma21_dist_to_comp` and `lemma18_distComp_2negCNF_to_comp_3posDNF`: exact many-one
     reduction from `DistCompSHAP(2-NEG-CNF)` to `CompSHAP(3-POS-DNF)` (`[Arenas23-E3]`).
2. **Graph Lower Bounds, Repaired `Lemma 24` & Repaired `Algorithm B` (`Lemmas 22–25`, `Theorem 16`):**
   - `lemma22_negTheta_shap` and `lemma23_gapClique_to_pra` using `H := G^{n^2} ⊔ 2 K_1`
     so Condition (A) (`HasIsolatedPair`) holds unconditionally (`[ArenasBBL21-P2-2]`).
   - **Repaired `Lemma 24` (`[Arenas23-E2]`):** exact formula
     `t (n + 2) / (n (n + 1) 2^(n + 1)) + 1 / ((t + 1) 2^(t + 1))` proved via the Appendix C.3
     hockey-stick identity, together with explicit counterexamples `published_lemma24_false_at_n2_t2`,
     `repaired_lemma24_consistent_g_n_n1_eq_n`, and `published_algB_violates_pra_ge_28` (showing
     relative error `28/31 > 9/10` at `n = 28`).
   - Pure-`ℚ` Bernoulli bound `(1 - 1/(4n))^(n - 1) > 3/4`, `lemma25_gnt_sandwich`, repaired
     `Algorithm B` over `t = 2 .. n - 1` achieving `9/10`-PRA (`theorem16_repaired_algB_pra`),
     and `corollary17_four_classes`.
-/

set_option autoImplicit false

namespace PNP.ArenasBBL23SHAPCompCore

open scoped BigOperators
open PNP.DM02KnowledgeCompilationMapCore
open PNP.ArenasBBL23SHAPdDNNFCore
open PNP.ArenasBBL23SHAPNonApproxCore

/-! ## Section 1: `Lemma 19` (SHAP Difference Identity, Appendix C.2) -/

private theorem shapWeight_add_succ {n k : Nat} (hk : k + 2 ≤ n) :
    shapWeight n k + shapWeight n (k + 1) =
      ((Nat.factorial k * Nat.factorial (n - k - 2) : Nat) : ℚ) /
        (Nat.factorial (n - 1) : ℚ) := by
  unfold shapWeight
  have hn1 : n - k - 1 = (n - k - 2) + 1 := by omega
  have hn2 : n - (k + 1) - 1 = n - k - 2 := by omega
  have hns : n = (n - 1) + 1 := by omega
  have hfac_n : Nat.factorial n = n * Nat.factorial (n - 1) := by
    conv_lhs => rw [hns, Nat.factorial_succ, ← hns]
  have hfac_k : Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
  have hfac_r : Nat.factorial (n - k - 1) = (n - k - 1) * Nat.factorial (n - k - 2) := by
    conv_lhs => rw [hn1, Nat.factorial_succ, ← hn1]
  rw [hn2, hfac_n, hfac_k, hfac_r]
  push_cast
  have hnr_cast : ((n - k - 1 : Nat) : ℚ) = (n : ℚ) - (k : ℚ) - 1 := by
    rw [show n - k - 1 = n - (k + 1) by omega, Nat.cast_sub (by omega : k + 1 ≤ n)]
    push_cast; ring
  rw [hnr_cast]
  have hnp : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hfp : (Nat.factorial (n - 1) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos (n - 1)).ne'
  field_simp [hnp, hfp]
  ring

private theorem sum_powerset_split_var {n : Nat} (A : Finset (Fin n)) (y : Fin n) (hy : y ∈ A)
    (f : Finset (Fin n) → ℚ) :
    ∑ S ∈ A.powerset, f S =
      ∑ S ∈ (A.erase y).powerset, f S + ∑ S ∈ (A.erase y).powerset, f (insert y S) := by
  rw [← Finset.sum_filter_add_sum_filter_not A.powerset (fun S => y ∉ S)]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  · symm
    refine Finset.sum_bij (fun S _ => insert y S) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset, not_not]
      exact ⟨Finset.insert_subset_iff.2 ⟨hy, (Finset.mem_powerset.1 hS).trans (Finset.erase_subset _ _)⟩,
        Finset.mem_insert_self ..⟩
    · intro S₁ hS₁ S₂ hS₂ h
      have h1 : y ∉ S₁ := fun hm => (Finset.mem_erase.1 (Finset.mem_powerset.1 hS₁ hm)).1 rfl
      have h2 : y ∉ S₂ := fun hm => (Finset.mem_erase.1 (Finset.mem_powerset.1 hS₂ hm)).1 rfl
      have he := congrArg (fun T => T.erase y) h
      rwa [Finset.erase_insert h1, Finset.erase_insert h2] at he
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powerset, not_not] at hT
      refine ⟨T.erase y, Finset.mem_powerset.2 (Finset.erase_subset_erase y hT.1),
        Finset.insert_erase hT.2⟩

/-- **Lemma 19 (General Form, Appendix C.2)**: Difference of Shapley scores between distinct
features `x ≠ y` for any expectation functional `φ : Finset (Fin n) → ℚ`. -/
theorem lemma19_shap_sub_general {n : Nat} (φ : Finset (Fin n) → ℚ) {x y : Fin n} (hxy : x ≠ y) :
    (∑ S ∈ (Finset.univ.erase x).powerset, shapWeight n S.card * (φ (insert x S) - φ S)) -
      (∑ S ∈ (Finset.univ.erase y).powerset, shapWeight n S.card * (φ (insert y S) - φ S)) =
      ∑ S ∈ ((Finset.univ.erase x).erase y).powerset,
        (((Nat.factorial S.card * Nat.factorial (n - S.card - 2) : Nat) : ℚ) /
          (Nat.factorial (n - 1) : ℚ)) *
        (φ (insert x S) - φ (insert y S)) := by
  have hy_in_ex : y ∈ Finset.univ.erase x := Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ _⟩
  have hx_in_ey : x ∈ Finset.univ.erase y := Finset.mem_erase.2 ⟨hxy, Finset.mem_univ _⟩
  rw [sum_powerset_split_var (Finset.univ.erase x) y hy_in_ex,
    sum_powerset_split_var (Finset.univ.erase y) x hx_in_ey]
  have her_comm : (Finset.univ.erase y).erase x = (Finset.univ.erase x).erase y := by
    ext z; simp only [Finset.mem_erase]; tauto
  rw [her_comm]
  have hcard_ins : ∀ S ∈ ((Finset.univ.erase x).erase y).powerset,
      ∀ z : Fin n, z ∈ ({x, y} : Finset (Fin n)) → z ∉ S → (insert z S).card = S.card + 1 :=
    fun _ _ z _ hz => Finset.card_insert_of_notMem hz
  have h1 : ∀ S ∈ ((Finset.univ.erase x).erase y).powerset,
      shapWeight n (insert y S).card * (φ (insert x (insert y S)) - φ (insert y S)) -
      shapWeight n (insert x S).card * (φ (insert y (insert x S)) - φ (insert x S)) =
      shapWeight n (S.card + 1) * (φ (insert x S) - φ (insert y S)) := by
    intro S hS
    have hxS : x ∉ S := fun hm =>
      (Finset.mem_erase.1 (Finset.erase_subset y _ (Finset.mem_powerset.1 hS hm))).1 rfl
    have hyS : y ∉ S := fun hm => (Finset.mem_erase.1 (Finset.mem_powerset.1 hS hm)).1 rfl
    rw [Finset.card_insert_of_notMem hyS, Finset.card_insert_of_notMem hxS,
      Finset.insert_comm x y S]
    ring
  have hcomb :
      (∑ S ∈ ((Finset.univ.erase x).erase y).powerset,
        shapWeight n S.card * (φ (insert x S) - φ S) +
        ∑ S ∈ ((Finset.univ.erase x).erase y).powerset,
        shapWeight n (insert y S).card * (φ (insert x (insert y S)) - φ (insert y S))) -
      (∑ S ∈ ((Finset.univ.erase x).erase y).powerset,
        shapWeight n S.card * (φ (insert y S) - φ S) +
        ∑ S ∈ ((Finset.univ.erase x).erase y).powerset,
        shapWeight n (insert x S).card * (φ (insert y (insert x S)) - φ (insert x S))) =
      ∑ S ∈ ((Finset.univ.erase x).erase y).powerset,
        (shapWeight n S.card + shapWeight n (S.card + 1)) * (φ (insert x S) - φ (insert y S)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hxyS := h1 S hS
    linarith
  rw [hcomb]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSsub : S ⊆ (Finset.univ.erase x).erase y := Finset.mem_powerset.1 hS
  have hScard : S.card ≤ n - 2 := by
    have hle := Finset.card_le_card hSsub
    rw [Finset.card_erase_of_mem hy_in_ex, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  have h2n : 2 ≤ n := by
    have hle2 : ({x, y} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_univ _
    rw [Finset.card_pair hxy, Finset.card_univ, Fintype.card_fin] at hle2
    exact hle2
  rw [shapWeight_add_succ (by omega)]

/-- **Lemma 19 (`shapDist`)**: Difference of `shapDist` between distinct features `x ≠ y`. -/
theorem lemma19_shapDist_sub {n : Nat} (D : Entity n → ℚ) (M : Entity n → Bool) (e : Entity n)
    {x y : Fin n} (hxy : x ≠ y) :
    shapDist D M e x - shapDist D M e y =
      ∑ S ∈ ((Finset.univ.erase x).erase y).powerset,
        (((Nat.factorial S.card * Nat.factorial (n - S.card - 2) : Nat) : ℚ) /
          (Nat.factorial (n - 1) : ℚ)) *
        (condExpDist D M e (insert x S) - condExpDist D M e (insert y S)) :=
  lemma19_shap_sub_general (condExpDist D M e) hxy

/-- **Lemma 19 (`shapUnif`)**: Difference of `shapUnif` between distinct features `x ≠ y`. -/
theorem lemma19_shapUnif_sub {n : Nat} (M : Entity n → Bool) (e : Entity n)
    {x y : Fin n} (hxy : x ≠ y) :
    shapUnif M e x - shapUnif M e y =
      ∑ S ∈ ((Finset.univ.erase x).erase y).powerset,
        (((Nat.factorial S.card * Nat.factorial (n - S.card - 2) : Nat) : ℚ) /
          (Nat.factorial (n - 1) : ℚ)) *
        (condExpUnif M e (insert x S) - condExpUnif M e (insert y S)) := by
  have h := lemma19_shap_sub_general (condExpUnif M e) hxy
  have hu : ∀ z : Fin n, shapUnif M e z =
      ∑ S ∈ (Finset.univ.erase z).powerset,
        shapWeight n S.card * (condExpUnif M e (insert z S) - condExpUnif M e S) := fun z => by
    unfold shapUnif shapProd
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [condExpProd_unif_eq, condExpProd_unif_eq]
  rw [hu x, hu y, h]

/-! ## Section 2: `Lemmas 18, 20, 21` (`DistCompSHAP(2-NEG-CNF)` to `CompSHAP(3-POS-DNF)`) -/

/-- **Lemma 20**: Closed-form expression for `SHAP(M ∧ ¬x, e, x)` when `e(x) = 0` and
`e(z) = 1` for all `z ≠ x`. -/
theorem lemma20_shap_and_notLast {n : Nat} (M : Entity n → Bool) :
    let M' : Entity (n + 1) → Bool := fun e => M (restrictInit e) && !e (Fin.last n)
    let e₀ : Entity (n + 1) := extendLast (fun _ => true) false
    shapUnif M' e₀ (Fin.last n) =
      ∑ k ∈ Finset.range (n + 1),
        (shapWeight (n + 1) k / (2 : ℚ) ^ (n + 1 - k)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (satCountAt M S : ℚ) := by
  intro M' e₀
  have hcw_sat : ∀ S : Finset (Fin n),
      condExpUnif M' e₀ (insert (Fin.last n) (liftSub S)) - condExpUnif M' e₀ (liftSub S) =
        (satCountAt M S : ℚ) / (2 : ℚ) ^ (n + 1 - S.card) := by
    intro S
    have hcard_ins : (insert (Fin.last n) (liftSub S)).card = S.card + 1 := by
      rw [Finset.card_insert_of_notMem (last_notMem_liftSub S), card_liftSub]
    have hbij_ins : ((cw e₀ (insert (Fin.last n) (liftSub S))).filter fun e' => M' e' = true).card =
        satCountAt M S := by
      unfold satCountAt
      refine Finset.card_bij (fun e' _ => restrictInit e') ?_ ?_ ?_
      · intro e' he'
        simp only [Finset.mem_filter, mem_cw] at he'
        have hl : e' (Fin.last n) = false := by
          simpa [e₀] using he'.1 (Fin.last n) (Finset.mem_insert_self ..)
        have hm : M (restrictInit e') = true := by simpa [M', hl] using he'.2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hm, fun y hy => ?_⟩
        have hy' := he'.1 y.castSucc (Finset.mem_insert_of_mem (mem_liftSub.2 hy))
        simpa [restrictInit, e₀] using hy'
      · intro e₁ he₁ e₂ he₂ hreq
        simp only [Finset.mem_filter, mem_cw] at he₁ he₂
        have hl1 : e₁ (Fin.last n) = false := by
          simpa [e₀] using he₁.1 (Fin.last n) (Finset.mem_insert_self ..)
        have hl2 : e₂ (Fin.last n) = false := by
          simpa [e₀] using he₂.1 (Fin.last n) (Finset.mem_insert_self ..)
        rw [← extendLast_restrictInit e₁, ← extendLast_restrictInit e₂, hreq, hl1, hl2]
      · intro e_sub he_sub
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he_sub
        refine ⟨extendLast e_sub false, Finset.mem_filter.2 ⟨mem_cw.2 fun z hz => ?_, ?_⟩,
          restrictInit_extendLast e_sub false⟩
        · rcases Finset.mem_insert.1 hz with rfl | hz'
          · simp [e₀]
          · rcases Finset.mem_image.1 hz' with ⟨y, hy, rfl⟩
            simp [e₀, he_sub.2 y hy]
        · simp [M', he_sub.1]
    have hbij_no : ((cw e₀ (liftSub S)).filter fun e' => M' e' = true).card = satCountAt M S := by
      unfold satCountAt
      refine Finset.card_bij (fun e' _ => restrictInit e') ?_ ?_ ?_
      · intro e' he'
        simp only [Finset.mem_filter, mem_cw] at he'
        have hm : M (restrictInit e') = true ∧ e' (Fin.last n) = false := by
          simpa [M', Bool.and_eq_true, Bool.not_eq_true'] using he'.2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hm.1, fun y hy => ?_⟩
        have hy' := he'.1 y.castSucc (mem_liftSub.2 hy)
        simpa [restrictInit, e₀] using hy'
      · intro e₁ he₁ e₂ he₂ hreq
        simp only [Finset.mem_filter] at he₁ he₂
        have hm1 : M (restrictInit e₁) = true ∧ e₁ (Fin.last n) = false := by
          simpa [M', Bool.and_eq_true, Bool.not_eq_true'] using he₁.2
        have hm2 : M (restrictInit e₂) = true ∧ e₂ (Fin.last n) = false := by
          simpa [M', Bool.and_eq_true, Bool.not_eq_true'] using he₂.2
        rw [← extendLast_restrictInit e₁, ← extendLast_restrictInit e₂, hreq, hm1.2, hm2.2]
      · intro e_sub he_sub
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he_sub
        refine ⟨extendLast e_sub false, Finset.mem_filter.2 ⟨mem_cw.2 fun z hz => ?_, ?_⟩,
          restrictInit_extendLast e_sub false⟩
        · rcases Finset.mem_image.1 hz with ⟨y, hy, rfl⟩
          simp [e₀, he_sub.2 y hy]
        · simp [M', he_sub.1]
    have hce1 : condExpUnif M' e₀ (insert (Fin.last n) (liftSub S)) =
        (satCountAt M S : ℚ) / (2 : ℚ) ^ (n - S.card) := by
      unfold condExpUnif
      rw [hcard_ins, show n + 1 - (S.card + 1) = n - S.card by omega, ← hbij_ins, Finset.card_filter]
      push_cast
      refine congrArg (· / (2 : ℚ) ^ (n - S.card)) (Finset.sum_congr rfl fun e' _ => ?_)
      cases M' e' <;> simp
    have hce2 : condExpUnif M' e₀ (liftSub S) =
        (satCountAt M S : ℚ) / (2 : ℚ) ^ (n + 1 - S.card) := by
      unfold condExpUnif
      rw [card_liftSub, ← hbij_no, Finset.card_filter]
      push_cast
      refine congrArg (· / (2 : ℚ) ^ (n + 1 - S.card)) (Finset.sum_congr rfl fun e' _ => ?_)
      cases M' e' <;> simp
    have hSlen : S.card ≤ n := by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
    have hexp : n + 1 - S.card = (n - S.card) + 1 := by omega
    rw [hce1, hce2, hexp, pow_succ]
    have hp : (2 : ℚ) ^ (n - S.card) ≠ 0 := by positivity
    field_simp [hp]
    ring
  have hsum_bij : shapUnif M' e₀ (Fin.last n) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (shapWeight (n + 1) S.card / (2 : ℚ) ^ (n + 1 - S.card)) * (satCountAt M S : ℚ) := by
    unfold shapUnif shapProd
    symm
    refine Finset.sum_bij (fun S _ => liftSub S) ?_ ?_ ?_ ?_
    · intro S _; exact Finset.mem_powerset.2 (liftSub_subset_erase S)
    · intro S₁ _ S₂ _ h
      ext v
      have := congrArg (fun T => v.castSucc ∈ T) h
      simpa [mem_liftSub] using this
    · intro T hT
      have hTsub := Finset.mem_powerset.1 hT
      let S : Finset (Fin n) := Finset.univ.filter fun v => v.castSucc ∈ T
      refine ⟨S, Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩
      ext z
      constructor
      · intro hz
        simp only [liftSub, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rcases hz with ⟨v, hv, rfl⟩; exact hv
      · intro hz
        have hzne : z ≠ Fin.last n := (Finset.mem_erase.1 (hTsub hz)).1
        have hzlt : z.val < n := by
          have := z.isLt
          have : z.val ≠ n := fun h => hzne (Fin.ext h)
          omega
        refine Finset.mem_image.2 ⟨⟨z.val, hzlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
          Fin.ext rfl⟩
        exact (show (⟨z.val, hzlt⟩ : Fin n).castSucc = z from Fin.ext rfl).symm ▸ hz
    · intro S _
      rw [condExpProd_unif_eq, condExpProd_unif_eq, hcw_sat S, card_liftSub]
      ring
  rw [hsum_bij]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n)).powerset)
    (t := Finset.range (n + 1))
    (g := Finset.card)
    (fun S _ => Finset.mem_range.2 (Nat.lt_succ_of_le (by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S)))
    (fun S => (shapWeight (n + 1) S.card / (2 : ℚ) ^ (n + 1 - S.card)) * (satCountAt M S : ℚ))
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfilt : (Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext S; simp [Finset.mem_powersetCard, Finset.subset_univ]
  rw [hfilt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [(Finset.mem_powersetCard.1 hS).2]

/-- Complement-count identity: `#SAT(¬M, S) + #SAT(M, S) = 2^(n - |S|)`. -/
theorem satCountAt_not_add {n : Nat} (M : Entity n → Bool) (S : Finset (Fin n)) :
    satCountAt (fun e => !M e) S + satCountAt M S = 2 ^ (n - S.card) := by
  let e₁ : Entity n := fun _ => true
  have hdisj : Disjoint
      (Finset.univ.filter fun e : Entity n => (!M e) = true ∧ ∀ y ∈ S, e y = true)
      (Finset.univ.filter fun e : Entity n => M e = true ∧ ∀ y ∈ S, e y = true) :=
    Finset.disjoint_left.2 fun e h1 h2 => by
      have hm1 := (Finset.mem_filter.1 h1).2.1
      have hm2 := (Finset.mem_filter.1 h2).2.1
      simp [hm2] at hm1
  have hunion :
      (Finset.univ.filter fun e : Entity n => (!M e) = true ∧ ∀ y ∈ S, e y = true) ∪
      (Finset.univ.filter fun e : Entity n => M e = true ∧ ∀ y ∈ S, e y = true) = cw e₁ S := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_cw, e₁]
    cases M e <;> simp
  unfold satCountAt
  rw [← Finset.card_union_of_disjoint hdisj, hunion, card_cw]

/-- First auxiliary feature index `x := n` in `Fin (n + 2)`. -/
def auxVarX (n : Nat) : Fin (n + 2) := (Fin.last n).castSucc

/-- Second auxiliary feature index `y := n + 1` in `Fin (n + 2)`. -/
def auxVarY (n : Nat) : Fin (n + 2) := Fin.last (n + 1)

/-- `auxVarX n` and `auxVarY n` are distinct feature indices in `Fin (n + 2)`. -/
theorem auxVarX_ne_auxVarY (n : Nat) : auxVarX n ≠ auxVarY n := by
  intro h
  have hv := congrArg Fin.val h
  simp [auxVarX, auxVarY] at hv

/-- Restrict an entity on `Fin (n + 2)` to its first `n` coordinates. -/
def dropTwo {n : Nat} (e : Entity (n + 2)) : Entity n :=
  fun v => e v.castSucc.castSucc

/-- Extend an entity `e₀ : Entity n` with values `bx, by_` at `auxVarX n` and `auxVarY n`. -/
def extendTwo {n : Nat} (e₀ : Entity n) (bx by_ : Bool) : Entity (n + 2) :=
  fun i => if h : i.val < n then e₀ ⟨i.val, h⟩ else if i.val = n then bx else by_

/-- Restricting an extended entity recovers the base entity `e₀`. -/
@[simp] theorem dropTwo_extendTwo {n : Nat} (e₀ : Entity n) (bx by_ : Bool) :
    dropTwo (extendTwo e₀ bx by_) = e₀ := by
  funext v
  simp [dropTwo, extendTwo, v.isLt]

/-- Evaluating an extended entity at `auxVarX n` returns `bx`. -/
@[simp] theorem extendTwo_x {n : Nat} (e₀ : Entity n) (bx by_ : Bool) :
    extendTwo e₀ bx by_ (auxVarX n) = bx := by
  simp [extendTwo, auxVarX]

/-- Evaluating an extended entity at `auxVarY n` returns `by_`. -/
@[simp] theorem extendTwo_y {n : Nat} (e₀ : Entity n) (bx by_ : Bool) :
    extendTwo e₀ bx by_ (auxVarY n) = by_ := by
  simp [extendTwo, auxVarY]

/-- Evaluating `extendTwo` at `v.castSucc.castSucc` recovers `e₀ v`. -/
@[simp] theorem extendTwo_castSucc {n : Nat} (e₀ : Entity n) (bx by_ : Bool) (v : Fin n) :
    extendTwo e₀ bx by_ v.castSucc.castSucc = e₀ v := by
  simp [extendTwo, v.isLt]

/-- Extending `dropTwo e` with `e x` and `e y` reconstructs `e`. -/
theorem extendTwo_dropTwo {n : Nat} (e : Entity (n + 2)) :
    extendTwo (dropTwo e) (e (auxVarX n)) (e (auxVarY n)) = e := by
  funext i
  by_cases hi : i.val < n
  · simp [extendTwo, dropTwo, hi]
  · by_cases hin : i.val = n
    · have hix : i = auxVarX n := Fin.ext (by simp [auxVarX, hin])
      subst hix; simp [extendTwo, auxVarX]
    · have hiy : i = auxVarY n := Fin.ext (by have := i.isLt; simp [auxVarY]; omega)
      subst hiy; simp [extendTwo, auxVarY]

/-- Embed a subset `S : Finset (Fin n)` into `Finset (Fin (n + 2))`. -/
def liftSub2 {n : Nat} (S : Finset (Fin n)) : Finset (Fin (n + 2)) :=
  S.image fun v => v.castSucc.castSucc

/-- Membership characterization for `liftSub2`. -/
@[simp] theorem mem_liftSub2 {n : Nat} {S : Finset (Fin n)} {v : Fin n} :
    v.castSucc.castSucc ∈ liftSub2 S ↔ v ∈ S := by
  simp [liftSub2, Fin.castSucc_inj]

/-- `liftSub2` preserves subset cardinality. -/
@[simp] theorem card_liftSub2 {n : Nat} (S : Finset (Fin n)) : (liftSub2 S).card = S.card :=
  Finset.card_image_of_injective S (fun _ _ h => Fin.castSucc_injective _ (Fin.castSucc_injective _ h))

/-- `auxVarX n` never belongs to `liftSub2 S`. -/
theorem auxVarX_notMem_liftSub2 {n : Nat} (S : Finset (Fin n)) : auxVarX n ∉ liftSub2 S := by
  intro h
  rcases Finset.mem_image.1 h with ⟨v, _, hv⟩
  have hval := congrArg Fin.val hv
  have := v.isLt
  simp [auxVarX] at hval
  omega

/-- `auxVarY n` never belongs to `liftSub2 S`. -/
theorem auxVarY_notMem_liftSub2 {n : Nat} (S : Finset (Fin n)) : auxVarY n ∉ liftSub2 S := by
  intro h
  rcases Finset.mem_image.1 h with ⟨v, _, hv⟩
  have hval := congrArg Fin.val hv
  have := v.isLt
  simp [auxVarY] at hval
  omega

/-- **Lemma 21**: Expresses `SHAP(M ∧ ¬x, e|x, x) - SHAP(M' ∧ ¬y, e|y, y)` as the single
comparison `SHAP((¬M' ∧ x) ∨ (¬M ∧ y), e, y) - SHAP((¬M' ∧ x) ∨ (¬M ∧ y), e, x)`. -/
theorem lemma21_dist_to_comp {n : Nat} (M M' : Entity n → Bool) :
    let e_single : Entity (n + 1) := extendLast (fun _ => true) false
    let e_xy : Entity (n + 2) := extendTwo (fun _ => true) false false
    let x := auxVarX n
    let y := auxVarY n
    let H : Entity (n + 2) → Bool := fun e => (!M' (dropTwo e) && e x) || (!M (dropTwo e) && e y)
    shapUnif (fun e => M (restrictInit e) && !e (Fin.last n)) e_single (Fin.last n) -
      shapUnif (fun e => M' (restrictInit e) && !e (Fin.last n)) e_single (Fin.last n) =
      shapUnif H e_xy y - shapUnif H e_xy x := by
  intro e_single e_xy x y H
  have hceX : ∀ S : Finset (Fin n),
      condExpUnif H e_xy (insert x (liftSub2 S)) =
        (satCountAt (fun e₀ => !M e₀) S : ℚ) / (2 : ℚ) ^ (n + 1 - S.card) := by
    intro S
    have hcard_ins : (insert x (liftSub2 S)).card = S.card + 1 := by
      rw [Finset.card_insert_of_notMem (auxVarX_notMem_liftSub2 S), card_liftSub2]
    have hbij : ((cw e_xy (insert x (liftSub2 S))).filter fun e' => H e' = true).card =
        satCountAt (fun e₀ => !M e₀) S := by
      unfold satCountAt
      refine Finset.card_bij (fun e' _ => dropTwo e') ?_ ?_ ?_
      · intro e' he'
        simp only [Finset.mem_filter, mem_cw] at he'
        have hx : e' x = false := by
          simpa [e_xy, x] using he'.1 x (Finset.mem_insert_self ..)
        have hH : (!M (dropTwo e')) = true ∧ e' y = true := by
          simpa [H, hx] using he'.2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hH.1, fun v hv => ?_⟩
        have hv' := he'.1 v.castSucc.castSucc (Finset.mem_insert_of_mem (mem_liftSub2.2 hv))
        simpa [dropTwo, e_xy] using hv'
      · intro e₁ he₁ e₂ he₂ hreq
        simp only [Finset.mem_filter, mem_cw] at he₁ he₂
        have hx1 : e₁ x = false := by simpa [e_xy, x] using he₁.1 x (Finset.mem_insert_self ..)
        have hx2 : e₂ x = false := by simpa [e_xy, x] using he₂.1 x (Finset.mem_insert_self ..)
        have hy1 : (!M (dropTwo e₁)) = true ∧ e₁ y = true := by simpa [H, hx1] using he₁.2
        have hy2 : (!M (dropTwo e₂)) = true ∧ e₂ y = true := by simpa [H, hx2] using he₂.2
        rw [← extendTwo_dropTwo e₁, ← extendTwo_dropTwo e₂, hreq]
        change extendTwo (dropTwo e₂) (e₁ x) (e₁ y) = extendTwo (dropTwo e₂) (e₂ x) (e₂ y)
        rw [hx1, hx2, hy1.2, hy2.2]
      · intro e₀ he₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₀
        refine ⟨extendTwo e₀ false true, Finset.mem_filter.2 ⟨mem_cw.2 fun z hz => ?_, ?_⟩,
          dropTwo_extendTwo e₀ false true⟩
        · rcases Finset.mem_insert.1 hz with rfl | hz'
          · simp [e_xy, x]
          · rcases Finset.mem_image.1 hz' with ⟨v, hv, rfl⟩
            simp [e_xy, he₀.2 v hv]
        · simp [H, x, y, he₀.1]
    unfold condExpUnif
    rw [hcard_ins, show n + 2 - (S.card + 1) = n + 1 - S.card by omega, ← hbij, Finset.card_filter]
    push_cast
    refine congrArg (· / (2 : ℚ) ^ (n + 1 - S.card)) (Finset.sum_congr rfl fun e' _ => ?_)
    cases H e' <;> simp
  have hceY : ∀ S : Finset (Fin n),
      condExpUnif H e_xy (insert y (liftSub2 S)) =
        (satCountAt (fun e₀ => !M' e₀) S : ℚ) / (2 : ℚ) ^ (n + 1 - S.card) := by
    intro S
    have hcard_ins : (insert y (liftSub2 S)).card = S.card + 1 := by
      rw [Finset.card_insert_of_notMem (auxVarY_notMem_liftSub2 S), card_liftSub2]
    have hbij : ((cw e_xy (insert y (liftSub2 S))).filter fun e' => H e' = true).card =
        satCountAt (fun e₀ => !M' e₀) S := by
      unfold satCountAt
      refine Finset.card_bij (fun e' _ => dropTwo e') ?_ ?_ ?_
      · intro e' he'
        simp only [Finset.mem_filter, mem_cw] at he'
        have hy : e' y = false := by
          simpa [e_xy, y] using he'.1 y (Finset.mem_insert_self ..)
        have hH : (!M' (dropTwo e')) = true ∧ e' x = true := by
          simpa [H, hy] using he'.2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hH.1, fun v hv => ?_⟩
        have hv' := he'.1 v.castSucc.castSucc (Finset.mem_insert_of_mem (mem_liftSub2.2 hv))
        simpa [dropTwo, e_xy] using hv'
      · intro e₁ he₁ e₂ he₂ hreq
        simp only [Finset.mem_filter, mem_cw] at he₁ he₂
        have hy1 : e₁ y = false := by simpa [e_xy, y] using he₁.1 y (Finset.mem_insert_self ..)
        have hy2 : e₂ y = false := by simpa [e_xy, y] using he₂.1 y (Finset.mem_insert_self ..)
        have hx1 : (!M' (dropTwo e₁)) = true ∧ e₁ x = true := by simpa [H, hy1] using he₁.2
        have hx2 : (!M' (dropTwo e₂)) = true ∧ e₂ x = true := by simpa [H, hy2] using he₂.2
        rw [← extendTwo_dropTwo e₁, ← extendTwo_dropTwo e₂, hreq]
        change extendTwo (dropTwo e₂) (e₁ x) (e₁ y) = extendTwo (dropTwo e₂) (e₂ x) (e₂ y)
        rw [hx1.2, hx2.2, hy1, hy2]
      · intro e₀ he₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₀
        refine ⟨extendTwo e₀ true false, Finset.mem_filter.2 ⟨mem_cw.2 fun z hz => ?_, ?_⟩,
          dropTwo_extendTwo e₀ true false⟩
        · rcases Finset.mem_insert.1 hz with rfl | hz'
          · simp [e_xy, y]
          · rcases Finset.mem_image.1 hz' with ⟨v, hv, rfl⟩
            simp [e_xy, he₀.2 v hv]
        · simp [H, x, y, he₀.1]
    unfold condExpUnif
    rw [hcard_ins, show n + 2 - (S.card + 1) = n + 1 - S.card by omega, ← hbij, Finset.card_filter]
    push_cast
    refine congrArg (· / (2 : ℚ) ^ (n + 1 - S.card)) (Finset.sum_congr rfl fun e' _ => ?_)
    cases H e' <;> simp
  rw [lemma19_shapUnif_sub H e_xy (auxVarX_ne_auxVarY n).symm]
  have hrhs_bij :
      (∑ S ∈ ((Finset.univ.erase y).erase x).powerset,
        (((Nat.factorial S.card * Nat.factorial (n + 2 - S.card - 2) : Nat) : ℚ) /
          (Nat.factorial (n + 2 - 1) : ℚ)) *
        (condExpUnif H e_xy (insert y S) - condExpUnif H e_xy (insert x S))) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (shapWeight (n + 1) S.card / (2 : ℚ) ^ (n + 1 - S.card)) *
          ((satCountAt M S : ℚ) - (satCountAt M' S : ℚ)) := by
    symm
    refine Finset.sum_bij (fun S _ => liftSub2 S) ?_ ?_ ?_ ?_
    · intro S _
      refine Finset.mem_powerset.2 fun z hz => ?_
      rcases Finset.mem_image.1 hz with ⟨v, _, rfl⟩
      have hne_x : v.castSucc.castSucc ≠ x := fun h => by
        have hv := congrArg Fin.val h; have := v.isLt; simp [x, auxVarX] at hv; omega
      have hne_y : v.castSucc.castSucc ≠ y := fun h => by
        have hv := congrArg Fin.val h; have := v.isLt; simp [y, auxVarY] at hv; omega
      exact Finset.mem_erase.2 ⟨hne_x, Finset.mem_erase.2 ⟨hne_y, Finset.mem_univ _⟩⟩
    · intro S₁ _ S₂ _ h
      ext v
      have := congrArg (fun T => v.castSucc.castSucc ∈ T) h
      simpa [mem_liftSub2] using this
    · intro T hT
      have hTsub := Finset.mem_powerset.1 hT
      let S : Finset (Fin n) := Finset.univ.filter fun v => v.castSucc.castSucc ∈ T
      refine ⟨S, Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩
      ext z
      constructor
      · intro hz
        rcases Finset.mem_image.1 hz with ⟨v, hv, rfl⟩
        exact (Finset.mem_filter.1 hv).2
      · intro hz
        have hzx : z ≠ x := (Finset.mem_erase.1 (hTsub hz)).1
        have hzy : z ≠ y := (Finset.mem_erase.1 (Finset.mem_erase.1 (hTsub hz)).2).1
        have hzlt : z.val < n := by
          have := z.isLt
          have h1 : z.val ≠ n := fun h => hzx (Fin.ext (by simp [x, auxVarX, h]))
          have h2 : z.val ≠ n + 1 := fun h => hzy (Fin.ext (by simp [y, auxVarY, h]))
          omega
        refine Finset.mem_image.2 ⟨⟨z.val, hzlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
          Fin.ext rfl⟩
        exact (show (⟨z.val, hzlt⟩ : Fin n).castSucc.castSucc = z from Fin.ext rfl).symm ▸ hz
    · intro S _
      rw [card_liftSub2, hceY S, hceX S]
      have hSlen : S.card ≤ n := by
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
      have h1 : n + 2 - S.card - 2 = n - S.card := by omega
      have h2 : n + 2 - 1 = n + 1 := by omega
      have h3 : n + 1 - S.card - 1 = n - S.card := by omega
      have hs1 : (satCountAt (fun e₀ => !M' e₀) S : ℚ) + (satCountAt M' S : ℚ) =
          (2 : ℚ) ^ (n - S.card) := by exact_mod_cast satCountAt_not_add M' S
      have hs2 : (satCountAt (fun e₀ => !M e₀) S : ℚ) + (satCountAt M S : ℚ) =
          (2 : ℚ) ^ (n - S.card) := by exact_mod_cast satCountAt_not_add M S
      have hdiff : (satCountAt (fun e₀ => !M' e₀) S : ℚ) - (satCountAt (fun e₀ => !M e₀) S : ℚ) =
          (satCountAt M S : ℚ) - (satCountAt M' S : ℚ) := by linarith
      rw [h1, h2]
      unfold shapWeight
      rw [h3]
      rw [← sub_div, hdiff]
      ring
  rw [hrhs_bij]
  rw [lemma20_shap_and_notLast M, lemma20_shap_and_notLast M', ← Finset.sum_sub_distrib]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin n)).powerset)
    (t := Finset.range (n + 1))
    (g := Finset.card)
    (fun S _ => Finset.mem_range.2 (Nat.lt_succ_of_le (by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S)))
    (fun S => (shapWeight (n + 1) S.card / (2 : ℚ) ^ (n + 1 - S.card)) *
      ((satCountAt M S : ℚ) - (satCountAt M' S : ℚ)))
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfilt : (Finset.univ : Finset (Fin n)).powerset.filter (fun S => S.card = k) =
      (Finset.univ : Finset (Fin n)).powersetCard k := by
    ext S; simp [Finset.mem_powersetCard, Finset.subset_univ]
  rw [hfilt, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [(Finset.mem_powersetCard.1 hS).2, mul_sub]

/-- Dualize a `DM02.CNF` formula into a `DM02.DNF` formula via De Morgan's law (`¬ψ`). -/
def negateCNFToDNF {n : Nat} (ψ : CNF n) : DNF n :=
  ψ.map (List.map fun (v, b) => (v, !b))

/-- `evalDNF (negateCNFToDNF ψ) e` equals `!evalCNF ψ e`. -/
theorem evalDNF_negateCNFToDNF {n : Nat} (ψ : CNF n) (e : Entity n) :
    evalDNF (negateCNFToDNF ψ) e = !evalCNF ψ e := by
  induction ψ with
  | nil => rfl
  | cons c rest ih =>
    simp only [negateCNFToDNF, List.map_cons, evalDNF, List.any_cons, evalCNF, List.all_cons] at ih ⊢
    have hc : evalTerm (c.map fun (v, b) => (v, !b)) e = !evalClause c e := by
      induction c with
      | nil => rfl
      | cons l r ihr =>
        rcases l with ⟨v, b⟩
        simp only [List.map_cons, evalTerm, List.all_cons, evalClause, List.any_cons, evalLit] at ihr ⊢
        cases b <;> cases e v <;> simp [ihr]
    rw [hc, ih, Bool.not_and]

/-- Lift a `DM02.DNF` formula from `Fin n` to `Fin (n + 2)` via `v ↦ v.castSucc.castSucc`. -/
def liftDNF2 {n : Nat} (φ : DNF n) : DNF (n + 2) :=
  φ.map (List.map fun (v, b) => (v.castSucc.castSucc, b))

/-- Conjoin positive literal `(z, true)` to every term of `φ : DNF (n + 2)`. -/
def conjoinVarDNF {m : Nat} (z : Fin m) (φ : DNF m) : DNF m :=
  φ.map fun t => (z, true) :: t

/-- Build the `3-POS-DNF` formula `(¬ψ' ∧ x) ∨ (¬ψ ∧ y)` for **Lemma 18**. -/
def lemma18Formula {n : Nat} (ψ ψ' : CNF n) : DNF (n + 2) :=
  conjoinVarDNF (auxVarX n) (liftDNF2 (negateCNFToDNF ψ')) ++
  conjoinVarDNF (auxVarY n) (liftDNF2 (negateCNFToDNF ψ))

/-- Extend a `DM02.CNF` formula on `Fin n` by adding unit clause `[(Fin.last n, false)]` (`ψ ∧ ¬x`). -/
def cnfAndNotLast {n : Nat} (ψ : CNF n) : CNF (n + 1) :=
  [(Fin.last n, false)] :: ψ.map (List.map liftLit)

/-- Evaluation of `cnfAndNotLast ψ` equals `evalCNF ψ (restrictInit e) && !e (Fin.last n)`. -/
theorem evalCNF_cnfAndNotLast {n : Nat} (ψ : CNF n) (e : Entity (n + 1)) :
    evalCNF (cnfAndNotLast ψ) e = (evalCNF ψ (restrictInit e) && !e (Fin.last n)) := by
  have h1 : evalClause [(Fin.last n, false)] e = !e (Fin.last n) := by
    simp [evalClause, evalLit]
  have h2 : evalCNF (ψ.map (List.map liftLit)) e = evalCNF ψ (restrictInit e) := by
    induction ψ with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.map_cons, evalCNF, List.all_cons] at ih ⊢
      have hc : evalClause (c.map liftLit) e = evalClause c (restrictInit e) := by
        induction c with
        | nil => rfl
        | cons l r ihr =>
          rcases l with ⟨v, b⟩
          simp only [List.map_cons, evalClause, List.any_cons, evalLit, liftLit, restrictInit] at ihr ⊢
          rw [ihr]
      rw [hc, ih]
  change (evalClause [(Fin.last n, false)] e && evalCNF (ψ.map (List.map liftLit)) e) = _
  rw [h1, h2, Bool.and_comm]

private theorem evalDNF_liftDNF2 {n : Nat} (φ : DNF n) (e : Entity (n + 2)) :
    evalDNF (liftDNF2 φ) e = evalDNF φ (dropTwo e) := by
  induction φ with
  | nil => rfl
  | cons t rest ih =>
    simp only [liftDNF2, List.map_cons, evalDNF, List.any_cons] at ih ⊢
    have ht : evalTerm (t.map fun (v, b) => (v.castSucc.castSucc, b)) e = evalTerm t (dropTwo e) := by
      induction t with
      | nil => rfl
      | cons l r ihr =>
        rcases l with ⟨v, b⟩
        simp only [List.map_cons, evalTerm, List.all_cons, evalLit, dropTwo] at ihr ⊢
        rw [ihr]
    rw [ht, ih]

private theorem evalDNF_conjoinVarDNF {m : Nat} (z : Fin m) (φ : DNF m) (e : Entity m) :
    evalDNF (conjoinVarDNF z φ) e = (evalDNF φ e && e z) := by
  induction φ with
  | nil => simp [conjoinVarDNF, evalDNF]
  | cons t rest ih =>
    simp only [conjoinVarDNF, List.map_cons, evalDNF, List.any_cons] at ih ⊢
    have ht : evalTerm ((z, true) :: t) e = (evalTerm t e && e z) := by
      simp [evalTerm, evalLit, Bool.and_comm]
    rw [ht, ih, Bool.and_or_distrib_right]

private theorem evalDNF_append {m : Nat} (φ₁ φ₂ : DNF m) (e : Entity m) :
    evalDNF (φ₁ ++ φ₂) e = (evalDNF φ₁ e || evalDNF φ₂ e) := by
  induction φ₁ with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.cons_append, evalDNF, List.any_cons]
    change (evalTerm t e || evalDNF (rest ++ φ₂) e) = ((evalTerm t e || evalDNF rest e) || evalDNF φ₂ e)
    rw [ih, Bool.or_assoc]

/-- **`[Arenas23-E3]` & Lemma 18**: Polynomial-time many-one reduction from `DistCompSHAP(2-NEG-CNF)`
to `CompSHAP(3-POS-DNF)` (note: paper prose above Lemma 18 misprints `3-NEG-CNF`; the true
target formula `lemma18Formula ψ ψ'` is in `3-POS-DNF`). -/
theorem lemma18_distComp_2negCNF_to_comp_3posDNF {n : Nat} {ψ ψ' : CNF n}
    (hψ : IsKNegCNF 2 ψ) (hψ' : IsKNegCNF 2 ψ') :
    let φ := lemma18Formula ψ ψ'
    let e_single : Entity (n + 1) := extendLast (fun _ => true) false
    let e_xy : Entity (n + 2) := extendTwo (fun _ => true) false false
    IsKPosDNF 3 φ ∧
    (shapUnif (evalCNF (cnfAndNotLast ψ)) e_single (Fin.last n) >
      shapUnif (evalCNF (cnfAndNotLast ψ')) e_single (Fin.last n) ↔
     shapUnif (evalDNF φ) e_xy (auxVarY n) >
      shapUnif (evalDNF φ) e_xy (auxVarX n)) := by
  intro φ e_single e_xy
  have hpos_neg : ∀ {χ : CNF n}, IsKNegCNF 2 χ → IsKPosDNF 2 (negateCNFToDNF χ) := by
    intro χ hχ t ht
    rcases List.mem_map.1 ht with ⟨c, hc, rfl⟩
    refine ⟨by simpa using (hχ c hc).1, fun l hl => ?_⟩
    rcases List.mem_map.1 hl with ⟨⟨v, b⟩, hvb, rfl⟩
    have hb : b = false := (hχ c hc).2 (v, b) hvb
    simp [hb]
  have hpos_con : ∀ (z : Fin (n + 2)) {χ : CNF n}, IsKNegCNF 2 χ →
      IsKPosDNF 3 (conjoinVarDNF z (liftDNF2 (negateCNFToDNF χ))) := by
    intro z χ hχ t ht
    rcases List.mem_map.1 ht with ⟨t₁, ht₁, rfl⟩
    rcases List.mem_map.1 ht₁ with ⟨t₀, ht₀, rfl⟩
    have h0 := hpos_neg hχ t₀ ht₀
    refine ⟨by simp; omega, fun l hl => ?_⟩
    rcases List.mem_cons.1 hl with rfl | hl'
    · rfl
    · rcases List.mem_map.1 hl' with ⟨⟨v, b⟩, hvb, rfl⟩
      exact h0.2 (v, b) hvb
  have h3pos : IsKPosDNF 3 φ := by
    intro t ht
    rcases List.mem_append.1 ht with ht1 | ht2
    · exact hpos_con (auxVarX n) hψ' t ht1
    · exact hpos_con (auxVarY n) hψ t ht2
  have hev_φ : evalDNF φ = fun e : Entity (n + 2) =>
      (!evalCNF ψ' (dropTwo e) && e (auxVarX n)) || (!evalCNF ψ (dropTwo e) && e (auxVarY n)) := by
    funext e
    dsimp only [φ, lemma18Formula]
    rw [evalDNF_append, evalDNF_conjoinVarDNF, evalDNF_conjoinVarDNF,
      evalDNF_liftDNF2, evalDNF_liftDNF2, evalDNF_negateCNFToDNF, evalDNF_negateCNFToDNF]
  have hev_l : evalCNF (cnfAndNotLast ψ) = fun e : Entity (n + 1) =>
      evalCNF ψ (restrictInit e) && !e (Fin.last n) := funext (evalCNF_cnfAndNotLast ψ)
  have hev_r : evalCNF (cnfAndNotLast ψ') = fun e : Entity (n + 1) =>
      evalCNF ψ' (restrictInit e) && !e (Fin.last n) := funext (evalCNF_cnfAndNotLast ψ')
  have h21 := lemma21_dist_to_comp (evalCNF ψ) (evalCNF ψ')
  rw [hev_φ, hev_l, hev_r]
  refine ⟨h3pos, ?_⟩
  constructor <;> intro h <;> linarith

/-! ## Section 3: `Lemmas 22–23`, `G_{n,t}`, Repaired `Lemma 24` & Counterexamples -/

/-- Negating `thetaDNF G` produces a `2-NEG-CNF` formula. -/
theorem negTheta_is2NegCNF {n : Nat} (G : UGraph n) :
    IsKNegCNF 2 (negateDNFToCNF (thetaDNF G)) := by
  intro c hc
  rcases List.mem_map.1 hc with ⟨t, ht, rfl⟩
  have ht' := thetaDNF_is2PosDNF G t ht
  refine ⟨by simpa using ht'.1, fun l hl => ?_⟩
  rcases List.mem_map.1 hl with ⟨⟨v, b⟩, hvb, rfl⟩
  have hb : b = true := ht'.2 (v, b) hvb
  simp [hb]

/-- `cnfAndNotLast (negateDNFToCNF (thetaDNF G))` is syntactically in `2-NEG-CNF`. -/
theorem cnfAndNotLast_negTheta_is2NegCNF {n : Nat} (G : UGraph n) :
    IsKNegCNF 2 (cnfAndNotLast (negateDNFToCNF (thetaDNF G))) := by
  have hbase : IsKNegCNF 2 (negateDNFToCNF (thetaDNF G)) := negTheta_is2NegCNF G
  intro c hc
  simp only [cnfAndNotLast, List.mem_cons] at hc
  rcases hc with rfl | hc'
  · refine ⟨by simp, fun l hl => ?_⟩
    simp at hl; subst hl; rfl
  · rcases List.mem_map.1 hc' with ⟨c₀, hc₀, rfl⟩
    have h0 := hbase c₀ hc₀
    refine ⟨by simpa using h0.1, fun l hl => ?_⟩
    rcases List.mem_map.1 hl with ⟨⟨v, b⟩, hvb, rfl⟩
    exact h0.2 (v, b) hvb

/-- **Lemma 22**: Exact clique-sum formula for `SHAP(¬θ(G) ∧ ¬x, e, x)`. -/
theorem lemma22_negTheta_shap {n : Nat} (G : UGraph n) :
    let ψ := cnfAndNotLast (negateDNFToCNF (thetaDNF G))
    let e_n : Entity (n + 1) := extendLast (fun _ => true) false
    shapUnif (evalCNF ψ) e_n (Fin.last n) =
      ∑ k ∈ Finset.range (n + 1),
        (1 / (2 * ((n + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n - k) : Nat) : ℚ) / (Nat.factorial n : ℚ)) *
          (1 / (2 : ℚ) ^ (n - k)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (cliqueCountAt G S : ℚ) := by
  intro ψ e_n
  have hev : evalCNF ψ = fun e : Entity (n + 1) =>
      (!evalDNF (thetaDNF G) (restrictInit e)) && !e (Fin.last n) := by
    funext e
    dsimp only [ψ]
    rw [evalCNF_cnfAndNotLast, evalCNF_negateDNFToCNF]
  rw [hev, lemma20_shap_and_notLast (fun e₀ => !evalDNF (thetaDNF G) e₀)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hwt : shapWeight (n + 1) k / (2 : ℚ) ^ (n + 1 - k) =
      (1 / (2 * ((n + 1 : Nat) : ℚ))) *
        (((Nat.factorial k * Nat.factorial (n - k) : Nat) : ℚ) / (Nat.factorial n : ℚ)) *
        (1 / (2 : ℚ) ^ (n - k)) := by
    unfold shapWeight
    have hn1k : n + 1 - k - 1 = n - k := by omega
    have hpow_exp : n + 1 - k = (n - k) + 1 := by omega
    rw [hn1k, hpow_exp, pow_succ, Nat.factorial_succ]
    push_cast
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (Nat.factorial n : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have h3 : (2 : ℚ) ^ (n - k) ≠ 0 := by positivity
    field_simp [h1, h2, h3]
  rw [hwt]
  refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
  rw [cliqueCountAt_eq_satCountAt]

/-- Equivalence between `Lemma 22` and `Lemma 12` SHAP values on any graph `G`. -/
theorem lemma22_eq_lemma12 {n : Nat} (G : UGraph n) :
    shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G))))
        (extendLast (fun _ => true) false) (Fin.last n) =
      shapUnif (evalDNF (dnfOrLastVar (thetaDNF G))) (fun _ => true) (Fin.last n) := by
  rw [lemma22_negTheta_shap, lemma12_thetaDNF_shap]

/-- Disjoint union `G ⊔ 2 K_1` adding two isolated vertices (`auxVarX m` and `auxVarY m`)
so Condition (A) (`HasIsolatedPair`) holds unconditionally (`[ArenasBBL21-P2-2]`). -/
def addTwoIsolated {m : Nat} (G : UGraph m) : UGraph (m + 2) where
  adj u v :=
    if h : u.val < m ∧ v.val < m then G.adj ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ else false
  symm u v := by
    by_cases h : u.val < m ∧ v.val < m
    · simp [h, G.symm]
    · have h' : ¬(v.val < m ∧ u.val < m) := fun ⟨hv, hu⟩ => h ⟨hu, hv⟩
      simp [h, h']
  loopless u := by
    by_cases h : u.val < m
    · simp [h, G.loopless]
    · simp [h]

/-- `addTwoIsolated G` always satisfies Condition (A) (`HasIsolatedPair`). -/
theorem addTwoIsolated_hasIsolatedPair {m : Nat} (G : UGraph m) :
    (addTwoIsolated G).HasIsolatedPair := by
  refine ⟨auxVarX m, auxVarY m, auxVarX_ne_auxVarY m, ?_, ?_⟩
  · intro c
    have hx : ¬(auxVarX m).val < m := by simp [auxVarX]
    simp [addTwoIsolated, hx]
  · intro c
    have hy : ¬(auxVarY m).val < m := by simp [auxVarY]
    simp [addTwoIsolated, hy]

private theorem addTwoIsolated_isClique_cases {m : Nat} {G : UGraph m}
    {T : Finset (Fin (m + 2))} (hT : (addTwoIsolated G).IsClique T) :
    (∃ Y : Finset (Fin m), G.IsClique Y ∧ T = liftSub2 Y) ∨
      T = {auxVarX m} ∨ T = {auxVarY m} := by
  by_cases hx : auxVarX m ∈ T
  · right; left
    ext z; constructor
    · intro hz
      by_contra hne
      have hne' : z ≠ auxVarX m := fun h => hne (Finset.mem_singleton.2 h)
      have hadj := hT (auxVarX m) hx z hz (Ne.symm hne')
      have hnot : ¬(auxVarX m).val < m := by simp [auxVarX]
      simp [addTwoIsolated, hnot] at hadj
    · intro hz; rw [Finset.mem_singleton.1 hz]; exact hx
  · by_cases hy : auxVarY m ∈ T
    · right; right
      ext z; constructor
      · intro hz
        by_contra hne
        have hne' : z ≠ auxVarY m := fun h => hne (Finset.mem_singleton.2 h)
        have hadj := hT (auxVarY m) hy z hz (Ne.symm hne')
        have hnot : ¬(auxVarY m).val < m := by simp [auxVarY]
        simp [addTwoIsolated, hnot] at hadj
      · intro hz; rw [Finset.mem_singleton.1 hz]; exact hy
    · left
      let Y : Finset (Fin m) := Finset.univ.filter fun v => v.castSucc.castSucc ∈ T
      refine ⟨Y, ?_, ?_⟩
      · intro u hu v hv huv
        have huT : u.castSucc.castSucc ∈ T := (Finset.mem_filter.1 hu).2
        have hvT : v.castSucc.castSucc ∈ T := (Finset.mem_filter.1 hv).2
        have hne : u.castSucc.castSucc ≠ v.castSucc.castSucc :=
          fun h => huv (Fin.castSucc_injective _ (Fin.castSucc_injective _ h))
        have hadj := hT _ huT _ hvT hne
        simp only [addTwoIsolated, Fin.val_castSucc, u.isLt, v.isLt, and_self, ↓reduceDIte] at hadj
        exact hadj
      · ext z; constructor
        · intro hz
          have hzlt : z.val < m := by
            have := z.isLt
            have h1 : z.val ≠ m := fun h => hx ((Fin.ext (by simpa [auxVarX] using h) : z = auxVarX m) ▸ hz)
            have h2 : z.val ≠ m + 1 := fun h => hy ((Fin.ext (by simpa [auxVarY] using h) : z = auxVarY m) ▸ hz)
            omega
          exact Finset.mem_image.2 ⟨⟨z.val, hzlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (show (⟨z.val, hzlt⟩ : Fin m).castSucc.castSucc = z from Fin.ext rfl).symm ▸ hz⟩,
            Fin.ext rfl⟩
        · intro hz
          rcases Finset.mem_image.1 hz with ⟨v, hv, rfl⟩
          exact (Finset.mem_filter.1 hv).2

private theorem liftSub2_isClique_addTwoIsolated {m : Nat} {G : UGraph m}
    {Y : Finset (Fin m)} (hY : G.IsClique Y) : (addTwoIsolated G).IsClique (liftSub2 Y) := by
  intro u hu v hv huv
  rcases Finset.mem_image.1 hu with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.1 hv with ⟨b, hb, rfl⟩
  have hab : a ≠ b := fun h => huv (by subst h; rfl)
  simp only [addTwoIsolated, Fin.val_castSucc, a.isLt, b.isLt, and_self, ↓reduceDIte]
  exact hY a ha b hb hab

private theorem addTwoIsolated_clique_card_le {m M : Nat} {G : UGraph m}
    (hmax : ∀ Y : Finset (Fin m), G.IsClique Y → Y.card ≤ M)
    {T : Finset (Fin (m + 2))} (hT : (addTwoIsolated G).IsClique T) :
    T.card ≤ max 1 M := by
  rcases addTwoIsolated_isClique_cases hT with ⟨Y, hY, rfl⟩ | rfl | rfl
  · rw [card_liftSub2]; exact le_trans (hmax Y hY) (le_max_right _ _)
  · exact le_trans (by simp) (le_max_left 1 M)
  · exact le_trans (by simp) (le_max_left 1 M)

private theorem addTwoIsolated_cliqueFinset_card_le {m : Nat} (G : UGraph m) :
    (cliqueFinset (addTwoIsolated G)).card ≤ (cliqueFinset G).card + 2 := by
  have hsub : cliqueFinset (addTwoIsolated G) ⊆
      ((cliqueFinset G).image liftSub2) ∪ ({({auxVarX m} : Finset (Fin (m + 2))), {auxVarY m}} :
        Finset (Finset (Fin (m + 2)))) := by
    intro T hT
    rcases addTwoIsolated_isClique_cases (Finset.mem_filter.1 hT).2 with ⟨Y, hY, rfl⟩ | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨Y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hY⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_insert_self ..)
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((cliqueFinset G).image liftSub2)
    ({({auxVarX m} : Finset (Fin (m + 2))), {auxVarY m}} : Finset (Finset (Fin (m + 2))))
  have h3 : ((cliqueFinset G).image liftSub2).card ≤ (cliqueFinset G).card :=
    Finset.card_image_le
  have h4 : ({({auxVarX m} : Finset (Fin (m + 2))), {auxVarY m}} :
      Finset (Finset (Fin (m + 2)))).card ≤ 2 := Finset.card_le_two
  omega

private theorem addTwoIsolated_double_count {m : Nat} (G : UGraph m) (k M : Nat)
    (hM : ∀ Y : Finset (Fin m), G.IsClique Y → Y.card ≤ M) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, cliqueCountAt G S =
      ∑ ℓ ∈ Finset.range (M + 1), Nat.choose ℓ k * cliqueCountOfCard G ℓ := by
  have hLHS : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, cliqueCountAt G S =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        ∑ Y ∈ cliqueFinset G, (if S ⊆ Y then 1 else 0) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold cliqueCountAt cliqueFinset
    rw [Finset.card_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ => by by_cases h1 : G.IsClique Y <;> by_cases h2 : S ⊆ Y <;> simp [h1, h2]
  rw [hLHS, Finset.sum_comm]
  have hYterm : ∀ Y ∈ cliqueFinset G,
      (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, if S ⊆ Y then 1 else 0) =
        Nat.choose Y.card k := fun Y _ => by
    rw [← Finset.card_filter]
    have hflt : ((Finset.univ : Finset (Fin m)).powersetCard k).filter (fun S => S ⊆ Y) =
        Y.powersetCard k := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Finset.subset_univ _, h.2⟩, h.1⟩⟩
    rw [hflt, Finset.card_powersetCard]
  rw [Finset.sum_congr rfl hYterm]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := cliqueFinset G)
    (t := Finset.range (M + 1))
    (g := Finset.card)
    (fun Y hY => Finset.mem_range.2 (Nat.lt_succ_of_le (hM Y (Finset.mem_filter.1 hY).2)))
    (fun Y => Nat.choose Y.card k)
  rw [← hfib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hcong : ∀ Y ∈ (cliqueFinset G).filter (fun Y => Y.card = ℓ), Nat.choose Y.card k = Nat.choose ℓ k :=
    fun Y hY => by rw [(Finset.mem_filter.1 hY).2]
  rw [Finset.sum_congr rfl hcong, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hflt2 : (cliqueFinset G).filter (fun Y => Y.card = ℓ) =
      Finset.univ.filter (fun Y : Finset (Fin m) => G.IsClique Y ∧ Y.card = ℓ) := by
    ext Y; simp [cliqueFinset]
  rw [hflt2]; rfl

private theorem addTwoIsolated_sum_card {m : Nat} (G : UGraph m) (M : Nat)
    (hM : ∀ Y : Finset (Fin m), G.IsClique Y → Y.card ≤ M) :
    ∑ ℓ ∈ Finset.range (M + 1), cliqueCountOfCard G ℓ = (cliqueFinset G).card := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := cliqueFinset G)
    (t := Finset.range (M + 1))
    (g := Finset.card)
    (fun Y hY => Finset.mem_range.2 (Nat.lt_succ_of_le (hM Y (Finset.mem_filter.1 hY).2)))
    (fun _ => (1 : Nat))
  have hcard : (cliqueFinset G).card = ∑ _Y ∈ cliqueFinset G, (1 : Nat) := by simp
  rw [hcard, ← hfib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hflt : (cliqueFinset G).filter (fun Y => Y.card = ℓ) =
      Finset.univ.filter (fun Y : Finset (Fin m) => G.IsClique Y ∧ Y.card = ℓ) := by
    ext Y; simp [cliqueFinset]
  rw [hflt]; rfl

/-- `[ArenasBBL21-P2-2]` helper: upper bound on `H := (G^r) ⊔ 2 K_1` when all cliques of `G`
have cardinality `≤ ⌊m/3⌋`. -/
theorem lemma23_upper {n m r : Nat} (G : UGraph n) (hm1 : 1 ≤ m) (hmn : m ≤ n) (hr : 1 ≤ r)
    (hno : ∀ Y : Finset (Fin n), G.IsClique Y → Y.card ≤ m / 3) :
    let H := addTwoIsolated (blowupGraph G r)
    shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF H))))
        (extendLast (fun _ => true) false) (Fin.last (n * r + 2)) ≤
      (2 : ℚ) ^ (2 * (m / 3) * r + n) / (2 : ℚ) ^ (n * r + 1) := by
  intro H
  let M : Nat := (m / 3) * r
  let M' : Nat := max 1 M
  have hn1 : 1 ≤ n := le_trans hm1 hmn
  have hm3 : m / 3 ≤ n := le_trans (Nat.div_le_self m 3) hmn
  have hMle : M ≤ n * r := Nat.mul_le_mul_right r hm3
  have hnr1 : 1 ≤ n * r := Nat.mul_pos hn1 hr
  have hM'le : M' ≤ n * r + 2 := by dsimp only [M']; omega
  have hmaxH : ∀ T : Finset (Fin (n * r + 2)), H.IsClique T → T.card ≤ M' := fun T hT =>
    addTwoIsolated_clique_card_le (fun Y hY => blowup_clique_card_le hno hY) hT
  have hcl_Gr : (cliqueFinset (blowupGraph G r)).card ≤ 2 ^ (n + M) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := cliqueFinset (blowupGraph G r))
      (t := (cliqueFinset G).filter fun S => S.card ≤ m / 3)
      (g := witnessBase)
      (fun T hT => by
        have hBc := blowup_witnessBase_isClique (Finset.mem_filter.1 hT).2
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hBc⟩, hno _ hBc⟩)
      (fun _ => (1 : Nat))
    have hcard : (cliqueFinset (blowupGraph G r)).card =
        ∑ _T ∈ cliqueFinset (blowupGraph G r), (1 : Nat) := by simp
    have hwit_sum : (cliqueFinset (blowupGraph G r)).card =
        ∑ S ∈ (cliqueFinset G).filter (fun S => S.card ≤ m / 3), (blowupWit G r S).card := by
      rw [hcard, ← hfib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_const, smul_eq_mul, mul_one]
      exact congrArg Finset.card (by
        unfold blowupWit cliqueFinset
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    rw [hwit_sum]
    have hterm_le : ∀ S ∈ (cliqueFinset G).filter (fun S => S.card ≤ m / 3),
        (blowupWit G r S).card ≤ 2 ^ M := fun S hS => by
      have hSc := (Finset.mem_filter.1 (Finset.mem_filter.1 hS).1).2
      have hSlen := (Finset.mem_filter.1 hS).2
      rw [blowupWit_card G r hr hSc]
      calc (2 ^ r - 1) ^ S.card ≤ (2 ^ r) ^ S.card := Nat.pow_le_pow_left (Nat.sub_le _ _) _
        _ ≤ (2 ^ r) ^ (m / 3) := Nat.pow_le_pow_right (Nat.one_le_pow r 2 (by omega)) hSlen
        _ = 2 ^ M := by rw [← pow_mul, mul_comm]
    calc ∑ S ∈ (cliqueFinset G).filter (fun S => S.card ≤ m / 3), (blowupWit G r S).card
        ≤ ∑ _S ∈ (cliqueFinset G).filter (fun S => S.card ≤ m / 3), 2 ^ M := Finset.sum_le_sum hterm_le
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powerset, 2 ^ M :=
          Finset.sum_le_sum_of_subset (fun S _ => Finset.mem_powerset.2 (Finset.subset_univ _))
      _ = 2 ^ (n + M) := by
          rw [Finset.sum_const, Finset.card_powerset, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, pow_add]
  have hcl_H : (cliqueFinset H).card ≤ 2 ^ (n + M + 1) := by
    have h1 := addTwoIsolated_cliqueFinset_card_le (blowupGraph G r)
    have h2 : 2 ≤ 2 ^ (n + M) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ n + M)
      simpa using this
    calc (cliqueFinset H).card ≤ (cliqueFinset (blowupGraph G r)).card + 2 := h1
      _ ≤ 2 ^ (n + M) + 2 ^ (n + M) := by omega
      _ = 2 ^ (n + M + 1) := by rw [pow_succ']; ring
  rw [lemma22_negTheta_shap]
  have htrunc : ∀ k ∈ Finset.range (n * r + 2 + 1), M' < k →
      (1 / (2 * ((n * r + 2 + 1 : Nat) : ℚ))) *
        (((Nat.factorial k * Nat.factorial (n * r + 2 - k) : Nat) : ℚ) /
          (Nat.factorial (n * r + 2) : ℚ)) *
        (1 / (2 : ℚ) ^ (n * r + 2 - k)) *
        ∑ S ∈ (Finset.univ : Finset (Fin (n * r + 2))).powersetCard k,
          (cliqueCountAt H S : ℚ) = 0 := by
    intro k _ hMk
    have hzero : ∑ S ∈ (Finset.univ : Finset (Fin (n * r + 2))).powersetCard k,
        (cliqueCountAt H S : ℚ) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hSc : S.card = k := (Finset.mem_powersetCard.1 hS).2
      have hcnt : cliqueCountAt H S = 0 := by
        rw [cliqueCountAt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro Y _ hY
        have hYle := hmaxH Y hY.1
        have hSY := Finset.card_le_card hY.2
        omega
      simp [hcnt]
    rw [hzero, mul_zero]
  have hsplit :
      (∑ k ∈ Finset.range (n * r + 2 + 1),
        (1 / (2 * ((n * r + 2 + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n * r + 2 - k) : Nat) : ℚ) /
            (Nat.factorial (n * r + 2) : ℚ)) *
          (1 / (2 : ℚ) ^ (n * r + 2 - k)) *
          ∑ S ∈ (Finset.univ : Finset (Fin (n * r + 2))).powersetCard k,
            (cliqueCountAt H S : ℚ)) =
      ∑ k ∈ Finset.range (M' + 1),
        (1 / (2 * ((n * r + 2 + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n * r + 2 - k) : Nat) : ℚ) /
            (Nat.factorial (n * r + 2) : ℚ)) *
          (1 / (2 : ℚ) ^ (n * r + 2 - k)) *
          ∑ S ∈ (Finset.univ : Finset (Fin (n * r + 2))).powersetCard k,
            (cliqueCountAt H S : ℚ) := by
    symm
    refine Finset.sum_subset (fun k hk => Finset.mem_range.2
      (lt_of_lt_of_le (Finset.mem_range.1 hk) (Nat.succ_le_succ hM'le))) ?_
    intro k hk hkn
    rw [Finset.mem_range] at hk hkn
    exact htrunc k (Finset.mem_range.2 hk) (by omega)
  rw [hsplit]
  have hterm_le_card : ∀ k ∈ Finset.range (M' + 1),
      (1 / (2 * ((n * r + 2 + 1 : Nat) : ℚ))) *
        (((Nat.factorial k * Nat.factorial (n * r + 2 - k) : Nat) : ℚ) /
          (Nat.factorial (n * r + 2) : ℚ)) *
        (1 / (2 : ℚ) ^ (n * r + 2 - k)) *
        (∑ S ∈ (Finset.univ : Finset (Fin (n * r + 2))).powersetCard k,
          (cliqueCountAt H S : ℚ)) ≤
      (1 / (2 * ((n * r + 2 + 1 : Nat) : ℚ))) * (1 / (2 : ℚ) ^ (n * r + 2 - M')) *
        ((cliqueFinset H).card : ℚ) := by
    intro k hk
    have hk_le_M' : k ≤ M' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hk_le_N : k ≤ n * r + 2 := le_trans hk_le_M' hM'le
    have hpow_le : (1 / (2 : ℚ) ^ (n * r + 2 - k)) ≤ 1 / (2 : ℚ) ^ (n * r + 2 - M') := by
      have hpow_nat : (2 : ℚ) ^ (n * r + 2 - M') ≤ (2 : ℚ) ^ (n * r + 2 - k) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : n * r + 2 - M' ≤ n * r + 2 - k)
      exact one_div_le_one_div_of_le (by positivity) hpow_nat
    have hdc : ∑ S ∈ (Finset.univ : Finset (Fin (n * r + 2))).powersetCard k,
        (cliqueCountAt H S : ℚ) =
        ∑ ℓ ∈ Finset.range (M' + 1),
          ((Nat.choose ℓ k : Nat) : ℚ) * (cliqueCountOfCard H ℓ : ℚ) := by
      exact_mod_cast addTwoIsolated_double_count H k M' hmaxH
    have hchoose_id : ((Nat.factorial k * Nat.factorial (n * r + 2 - k) : Nat) : ℚ) /
        (Nat.factorial (n * r + 2) : ℚ) = 1 / ((Nat.choose (n * r + 2) k : Nat) : ℚ) := by
      have hmul := Nat.choose_mul_factorial_mul_factorial hk_le_N
      have hmulq : ((Nat.choose (n * r + 2) k : Nat) : ℚ) *
          ((Nat.factorial k * Nat.factorial (n * r + 2 - k) : Nat) : ℚ) =
          (Nat.factorial (n * r + 2) : ℚ) := by
        exact_mod_cast (by rw [← mul_assoc]; exact hmul)
      have hch_pos : ((Nat.choose (n * r + 2) k : Nat) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hk_le_N).ne'
      have hfac_pos : (Nat.factorial (n * r + 2) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (n * r + 2)).ne'
      rw [div_eq_div_iff hfac_pos hch_pos, one_mul, mul_comm, hmulq]
    have hsum_dc_le : (((Nat.factorial k * Nat.factorial (n * r + 2 - k) : Nat) : ℚ) /
        (Nat.factorial (n * r + 2) : ℚ)) *
        (∑ S ∈ (Finset.univ : Finset (Fin (n * r + 2))).powersetCard k,
          (cliqueCountAt H S : ℚ)) ≤
        ((cliqueFinset H).card : ℚ) := by
      rw [hdc, hchoose_id, Finset.mul_sum]
      calc ∑ ℓ ∈ Finset.range (M' + 1),
            (1 / ((Nat.choose (n * r + 2) k : Nat) : ℚ)) *
              (((Nat.choose ℓ k : Nat) : ℚ) * (cliqueCountOfCard H ℓ : ℚ))
          ≤ ∑ ℓ ∈ Finset.range (M' + 1), (cliqueCountOfCard H ℓ : ℚ) := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have hℓM' : ℓ ≤ M' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hℓ)
            have hch_le : ((Nat.choose ℓ k : Nat) : ℚ) ≤ ((Nat.choose (n * r + 2) k : Nat) : ℚ) := by
              exact_mod_cast Nat.choose_le_choose k (le_trans hℓM' hM'le)
            have hch_pos : (0 : ℚ) < ((Nat.choose (n * r + 2) k : Nat) : ℚ) := by
              exact_mod_cast Nat.choose_pos hk_le_N
            have hratio : (1 / ((Nat.choose (n * r + 2) k : Nat) : ℚ)) * ((Nat.choose ℓ k : Nat) : ℚ) ≤ 1 := by
              rw [one_div_mul_eq_div, div_le_one hch_pos]; exact hch_le
            calc (1 / ((Nat.choose (n * r + 2) k : Nat) : ℚ)) *
                  (((Nat.choose ℓ k : Nat) : ℚ) * (cliqueCountOfCard H ℓ : ℚ))
                = ((1 / ((Nat.choose (n * r + 2) k : Nat) : ℚ)) * ((Nat.choose ℓ k : Nat) : ℚ)) *
                    (cliqueCountOfCard H ℓ : ℚ) := by ring
              _ ≤ 1 * (cliqueCountOfCard H ℓ : ℚ) :=
                  mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
              _ = (cliqueCountOfCard H ℓ : ℚ) := one_mul _
        _ = ((cliqueFinset H).card : ℚ) := by
            exact_mod_cast addTwoIsolated_sum_card H M' hmaxH
    calc (1 / (2 * ((n * r + 2 + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n * r + 2 - k) : Nat) : ℚ) /
            (Nat.factorial (n * r + 2) : ℚ)) *
          (1 / (2 : ℚ) ^ (n * r + 2 - k)) *
          (∑ S ∈ (Finset.univ : Finset (Fin (n * r + 2))).powersetCard k,
            (cliqueCountAt H S : ℚ))
        = (1 / (2 * ((n * r + 2 + 1 : Nat) : ℚ))) * (1 / (2 : ℚ) ^ (n * r + 2 - k)) *
            ((((Nat.factorial k * Nat.factorial (n * r + 2 - k) : Nat) : ℚ) /
              (Nat.factorial (n * r + 2) : ℚ)) *
              ∑ S ∈ (Finset.univ : Finset (Fin (n * r + 2))).powersetCard k,
                (cliqueCountAt H S : ℚ)) := by ring
      _ ≤ (1 / (2 * ((n * r + 2 + 1 : Nat) : ℚ))) * (1 / (2 : ℚ) ^ (n * r + 2 - k)) *
            ((cliqueFinset H).card : ℚ) :=
          mul_le_mul_of_nonneg_left hsum_dc_le (by positivity)
      _ ≤ (1 / (2 * ((n * r + 2 + 1 : Nat) : ℚ))) * (1 / (2 : ℚ) ^ (n * r + 2 - M')) *
            ((cliqueFinset H).card : ℚ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hM'_le_N_q : ((M' + 1 : Nat) : ℚ) ≤ ((n * r + 2 + 1 : Nat) : ℚ) := by
    exact_mod_cast Nat.succ_le_succ hM'le
  have hN1_pos : ((n * r + 2 + 1 : Nat) : ℚ) ≠ 0 := by positivity
  have hpowM' : (2 : ℚ) ^ (n * r + 2 - M') * (2 : ℚ) ^ M' = (2 : ℚ) ^ (n * r + 2) := by
    rw [← pow_add, Nat.sub_add_cancel hM'le]
  have hM'_le_M1 : n + M + 1 + M' ≤ 2 * M + n + 2 := by dsimp only [M']; omega
  calc ∑ k ∈ Finset.range (M' + 1),
        (1 / (2 * ((n * r + 2 + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n * r + 2 - k) : Nat) : ℚ) /
            (Nat.factorial (n * r + 2) : ℚ)) *
          (1 / (2 : ℚ) ^ (n * r + 2 - k)) *
          ∑ S ∈ (Finset.univ : Finset (Fin (n * r + 2))).powersetCard k,
            (cliqueCountAt H S : ℚ)
      ≤ ∑ _k ∈ Finset.range (M' + 1),
          (1 / (2 * ((n * r + 2 + 1 : Nat) : ℚ))) * (1 / (2 : ℚ) ^ (n * r + 2 - M')) *
            ((cliqueFinset H).card : ℚ) := Finset.sum_le_sum hterm_le_card
    _ = ((M' + 1 : Nat) : ℚ) * ((1 / (2 * ((n * r + 2 + 1 : Nat) : ℚ))) *
          (1 / (2 : ℚ) ^ (n * r + 2 - M')) * ((cliqueFinset H).card : ℚ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((n * r + 2 + 1 : Nat) : ℚ) * ((1 / (2 * ((n * r + 2 + 1 : Nat) : ℚ))) *
          (1 / (2 : ℚ) ^ (n * r + 2 - M')) * ((cliqueFinset H).card : ℚ)) :=
        mul_le_mul_of_nonneg_right hM'_le_N_q (by positivity)
    _ = (1 / (2 * (2 : ℚ) ^ (n * r + 2 - M'))) * ((cliqueFinset H).card : ℚ) := by
        field_simp [hN1_pos]
    _ ≤ (1 / (2 * (2 : ℚ) ^ (n * r + 2 - M'))) * (2 : ℚ) ^ (n + M + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast hcl_H
    _ ≤ (2 : ℚ) ^ (2 * (m / 3) * r + n) / (2 : ℚ) ^ (n * r + 1) := by
        have hpow_le : (2 : ℚ) ^ (n + M + 1 + M') ≤ (2 : ℚ) ^ (2 * M + n + 2) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hM'_le_M1
        have h2M : 2 * (m / 3) * r + n + 2 = 2 * M + n + 2 := by dsimp only [M]; ring
        have hnr3 : n * r + 3 = (n * r + 1) + 2 := by ring
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc (2 : ℚ) ^ (n + M + 1) * (2 : ℚ) ^ (n * r + 1)
            = ((2 : ℚ) ^ (n + M + 1 + M') * (2 : ℚ) ^ (n * r + 1)) / (2 : ℚ) ^ M' := by
              have hpM' : (2 : ℚ) ^ M' ≠ 0 := by positivity
              rw [eq_div_iff hpM', pow_add (2 : ℚ) (n + M + 1) M']
              ring
          _ ≤ ((2 : ℚ) ^ (2 * M + n + 2) * (2 : ℚ) ^ (n * r + 1)) / (2 : ℚ) ^ M' := by
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hpow_le (by positivity)) (by positivity)
          _ = (2 : ℚ) ^ (2 * (m / 3) * r + n) * (2 * (2 : ℚ) ^ (n * r + 2 - M')) := by
              have hA : (2 : ℚ) ^ (2 * M + n + 2) = (2 : ℚ) ^ (2 * (m / 3) * r + n) * 4 := by
                rw [← h2M, pow_add]; norm_num
              have hB : 4 * (2 : ℚ) ^ (n * r + 1) = 2 * (2 : ℚ) ^ (n * r + 2) := by
                rw [pow_succ']; ring
              rw [hA, mul_assoc, hB, ← hpowM']
              have hpM' : (2 : ℚ) ^ M' ≠ 0 := by positivity
              field_simp [hpM']

/-- `[ArenasBBL21-P2-2]` helper: lower bound on `H := (G^r) ⊔ 2 K_1` when `G` has an `m`-clique. -/
theorem lemma23_lower {n m r : Nat} (G : UGraph n) (hr : 1 ≤ r)
    (hyes : ∃ S : Finset (Fin n), G.IsClique S ∧ S.card = m) :
    let H := addTwoIsolated (blowupGraph G r)
    (2 : ℚ) ^ (m * r) / (((n * r + 3 : Nat) : ℚ) * (2 : ℚ) ^ (n * r + 3)) ≤
      shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF H))))
        (extendLast (fun _ => true) false) (Fin.last (n * r + 2)) := by
  intro H
  rcases hyes with ⟨S, hS_cl, hS_card⟩
  have hsub_cl : ∀ S' ∈ S.powerset, G.IsClique S' := fun S' hS' u hu v hv huv =>
    hS_cl u (Finset.mem_powerset.1 hS' hu) v (Finset.mem_powerset.1 hS' hv) huv
  have hcl_ge : 2 ^ (m * r) ≤ cliqueCountAt H ∅ := by
    have hdisj : (S.powerset : Set (Finset (Fin n))).PairwiseDisjoint (blowupWit G r) :=
      fun S₁ _ S₂ _ hne => blowupWit_disjoint G r hne
    have hbi_sub : (S.powerset.biUnion (blowupWit G r)).image liftSub2 ⊆
        Finset.univ.filter fun Y : Finset (Fin (n * r + 2)) => H.IsClique Y ∧ ∅ ⊆ Y := by
      intro T hT
      rcases Finset.mem_image.1 hT with ⟨T₀, hT₀, rfl⟩
      rcases Finset.mem_biUnion.1 hT₀ with ⟨S', _, hTS'⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        liftSub2_isClique_addTwoIsolated (Finset.mem_filter.1 hTS').2.1, Finset.empty_subset _⟩
    have hcard_le := Finset.card_le_card hbi_sub
    rw [Finset.card_image_of_injective _ (fun _ _ h => by
      ext v; simpa [mem_liftSub2] using congrArg (fun T => v.castSucc.castSucc ∈ T) h),
      Finset.card_biUnion hdisj] at hcard_le
    have hsum_eq : ∑ S' ∈ S.powerset, (blowupWit G r S').card =
        ∑ S' ∈ S.powerset, (2 ^ r - 1) ^ S'.card :=
      Finset.sum_congr rfl fun S' hS' => blowupWit_card G r hr (hsub_cl S' hS')
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := S.powerset)
      (t := Finset.range (m + 1))
      (g := Finset.card)
      (fun S' hS' => Finset.mem_range.2 (Nat.lt_succ_of_le (hS_card ▸ Finset.card_le_card (Finset.mem_powerset.1 hS'))))
      (fun S' => (2 ^ r - 1) ^ S'.card)
    have hsum_range : ∑ S' ∈ S.powerset, (2 ^ r - 1) ^ S'.card =
        ∑ ℓ ∈ Finset.range (m + 1), Nat.choose m ℓ * (2 ^ r - 1) ^ ℓ * 1 ^ (m - ℓ) := by
      rw [← hfib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hflt : S.powerset.filter (fun S' => S'.card = ℓ) = S.powersetCard ℓ := by
        ext S'; simp [Finset.mem_powersetCard]
      have hcong : ∀ S' ∈ S.powersetCard ℓ, (2 ^ r - 1) ^ S'.card = (2 ^ r - 1) ^ ℓ :=
        fun S' hS' => by rw [(Finset.mem_powersetCard.1 hS').2]
      rw [hflt, Finset.sum_congr rfl hcong, Finset.sum_const, Finset.card_powersetCard, hS_card,
        smul_eq_mul, one_pow, mul_one]
    have hpow_bin : ∑ ℓ ∈ Finset.range (m + 1), Nat.choose m ℓ * (2 ^ r - 1) ^ ℓ * 1 ^ (m - ℓ) =
        2 ^ (m * r) := by
      have hb := add_pow (2 ^ r - 1) 1 m
      have h1 : 2 ^ r - 1 + 1 = 2 ^ r := Nat.sub_add_cancel (Nat.one_le_pow r 2 (by omega))
      rw [h1, ← pow_mul, mul_comm r m] at hb
      rw [hb]
      simp only [Nat.cast_id]
      refine Finset.sum_congr rfl fun ℓ _ => by ring
    unfold cliqueCountAt
    omega
  rw [lemma22_negTheta_shap]
  have hnonneg : ∀ k ∈ Finset.range (n * r + 2 + 1),
      0 ≤ (1 / (2 * ((n * r + 2 + 1 : Nat) : ℚ))) *
        (((Nat.factorial k * Nat.factorial (n * r + 2 - k) : Nat) : ℚ) /
          (Nat.factorial (n * r + 2) : ℚ)) *
        (1 / (2 : ℚ) ^ (n * r + 2 - k)) *
        ∑ S ∈ (Finset.univ : Finset (Fin (n * r + 2))).powersetCard k,
          (cliqueCountAt H S : ℚ) := fun k _ => by positivity
  have hk0 := Finset.single_le_sum hnonneg (Finset.mem_range.2 (Nat.zero_lt_succ (n * r + 2)))
  have hterm0 : (1 / (2 * ((n * r + 2 + 1 : Nat) : ℚ))) *
      (((Nat.factorial 0 * Nat.factorial (n * r + 2 - 0) : Nat) : ℚ) /
        (Nat.factorial (n * r + 2) : ℚ)) *
      (1 / (2 : ℚ) ^ (n * r + 2 - 0)) *
      ∑ S ∈ (Finset.univ : Finset (Fin (n * r + 2))).powersetCard 0,
        (cliqueCountAt H S : ℚ) =
      (cliqueCountAt H ∅ : ℚ) / (((n * r + 3 : Nat) : ℚ) * (2 : ℚ) ^ (n * r + 3)) := by
    rw [Finset.powersetCard_zero, Finset.sum_singleton, Nat.sub_zero, Nat.factorial_zero, one_mul]
    have hfac : (Nat.factorial (n * r + 2) : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (n * r + 2)).ne'
    rw [div_self hfac, mul_one, show n * r + 2 + 1 = n * r + 3 by ring, pow_succ']
    ring
  rw [hterm0] at hk0
  have hcl_q : (2 : ℚ) ^ (m * r) ≤ (cliqueCountAt H ∅ : ℚ) := by exact_mod_cast hcl_ge
  exact le_trans (div_le_div_of_nonneg_right hcl_q (by positivity)) hk0

private theorem cube_add_three_le_two_pow {n : Nat} (hn : 10 ≤ n) : n ^ 3 + 3 ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h10 : 10 ≤ k + 10 := by omega
    have hpow : (k + 10) ^ 3 + 3 ≤ 2 ^ (k + 10) := ih h10
    have hm2 : 10 * (k + 10) ^ 2 ≤ (k + 10) ^ 3 := by
      rw [show (k + 10) ^ 3 = (k + 10) * (k + 10) ^ 2 by ring]
      exact Nat.mul_le_mul_right ((k + 10) ^ 2) h10
    have halg : (k + 1 + 10) ^ 3 + 3 ≤ 2 * ((k + 10) ^ 3 + 3) := by nlinarith
    have h2 : 2 ^ (k + 1 + 10) = 2 * 2 ^ (k + 10) := by rw [Nat.add_right_comm, pow_succ']
    linarith

private theorem lemma23_threshold {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {n m : Nat}
    (hn : gapThreshold ε ≤ n) (hm : 1 ≤ m) :
    (1 + ε) * ((2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n) / (2 : ℚ) ^ (n ^ 3 + 1)) <
      (1 - ε) * ((2 : ℚ) ^ (m * n ^ 2) / (((n ^ 3 + 3 : Nat) : ℚ) * (2 : ℚ) ^ (n ^ 3 + 3))) := by
  have hn10 : 10 ≤ n := le_trans (le_max_left _ _) hn
  have h1mε : 0 < 1 - ε := sub_pos.2 hε1
  let q : ℚ := (1 + ε) / (1 - ε)
  have hq0 : 0 ≤ q := div_nonneg (by linarith) h1mε.le
  have hqnum0 : (0 : Int) ≤ q.num := Rat.num_nonneg.2 hq0
  have hq_le_num : q ≤ (q.num.toNat : ℚ) := by
    have hden : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.pos
    have hnum_eq : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hqnum0
    calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      _ ≤ (q.num : ℚ) := div_le_self (by exact_mod_cast hqnum0) hden
      _ = (q.num.toNat : ℚ) := hnum_eq.symm
  have hq_lt_n : q < (n : ℚ) := by
    have hnK : q.num.toNat + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hlt1 : (q.num.toNat : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : q.num.toNat < n)
    exact lt_of_le_of_lt hq_le_num hlt1
  have hn_lt_pow : (n : ℚ) < (2 : ℚ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have hcube_le_pow : ((n ^ 3 + 3 : Nat) : ℚ) ≤ (2 : ℚ) ^ n := by
    exact_mod_cast cube_add_three_le_two_pow hn10
  have h3n2_le_n2 : 3 * n + 2 ≤ n ^ 2 := by nlinarith
  have hm_gap : 2 * (m / 3) * n ^ 2 + n ^ 2 ≤ m * n ^ 2 := by
    have hm3 : 2 * (m / 3) + 1 ≤ m := by omega
    calc 2 * (m / 3) * n ^ 2 + n ^ 2 = (2 * (m / 3) + 1) * n ^ 2 := by ring
      _ ≤ m * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hm3
  have hcore : q * (4 * (((n ^ 3 + 3 : Nat) : ℚ) * (2 : ℚ) ^ n)) < (2 : ℚ) ^ (n ^ 2) := by
    have hq_lt_pow : q < (2 : ℚ) ^ n := lt_trans hq_lt_n hn_lt_pow
    have hprod1 : q * (4 * (((n ^ 3 + 3 : Nat) : ℚ) * (2 : ℚ) ^ n)) <
        4 * ((2 : ℚ) ^ n * ((2 : ℚ) ^ n * (2 : ℚ) ^ n)) := by
      have h1 : q * (4 * (((n ^ 3 + 3 : Nat) : ℚ) * (2 : ℚ) ^ n)) <
          (2 : ℚ) ^ n * (4 * (((n ^ 3 + 3 : Nat) : ℚ) * (2 : ℚ) ^ n)) :=
        mul_lt_mul_of_pos_right hq_lt_pow (by positivity)
      have h2 : (2 : ℚ) ^ n * (4 * (((n ^ 3 + 3 : Nat) : ℚ) * (2 : ℚ) ^ n)) ≤
          4 * ((2 : ℚ) ^ n * ((2 : ℚ) ^ n * (2 : ℚ) ^ n)) := by
        have h' : ((n ^ 3 + 3 : Nat) : ℚ) * (2 : ℚ) ^ n ≤ (2 : ℚ) ^ n * (2 : ℚ) ^ n :=
          mul_le_mul_of_nonneg_right hcube_le_pow (by positivity)
        linarith [mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℚ) ≤ 4 * (2 : ℚ) ^ n)]
      exact lt_of_lt_of_le h1 h2
    have h23 : 4 * ((2 : ℚ) ^ n * ((2 : ℚ) ^ n * (2 : ℚ) ^ n)) = (2 : ℚ) ^ (3 * n + 2) := by
      rw [show 3 * n + 2 = n + (n + n) + 2 by ring, pow_add, pow_add, pow_add]; norm_num; ring
    have h2n2 : (2 : ℚ) ^ (3 * n + 2) ≤ (2 : ℚ) ^ (n ^ 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) h3n2_le_n2
    exact lt_of_lt_of_le (h23 ▸ hprod1) h2n2
  have hscaled : q * (4 * (((n ^ 3 + 3 : Nat) : ℚ) * (2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n))) <
      (2 : ℚ) ^ (m * n ^ 2) := by
    have hmul := mul_lt_mul_of_pos_left hcore (by positivity : (0 : ℚ) < (2 : ℚ) ^ (2 * (m / 3) * n ^ 2))
    have hlhs : (2 : ℚ) ^ (2 * (m / 3) * n ^ 2) * (q * (4 * (((n ^ 3 + 3 : Nat) : ℚ) * (2 : ℚ) ^ n))) =
        q * (4 * (((n ^ 3 + 3 : Nat) : ℚ) * (2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n))) := by
      rw [pow_add]; ring
    have hrhs : (2 : ℚ) ^ (2 * (m / 3) * n ^ 2) * (2 : ℚ) ^ (n ^ 2) ≤ (2 : ℚ) ^ (m * n ^ 2) := by
      rw [← pow_add]
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hm_gap
    exact lt_of_lt_of_le (hlhs ▸ hmul) hrhs
  have h1 : (1 + ε) * ((2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n) / (2 : ℚ) ^ (n ^ 3 + 1)) <
      (1 - ε) * ((2 : ℚ) ^ (m * n ^ 2) / (((n ^ 3 + 3 : Nat) : ℚ) * (2 : ℚ) ^ (n ^ 3 + 3))) ↔
      q * (4 * (((n ^ 3 + 3 : Nat) : ℚ) * (2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n))) <
        (2 : ℚ) ^ (m * n ^ 2) := by
    have hp1 : (2 : ℚ) ^ (n ^ 3 + 1) ≠ 0 := by positivity
    have hp3 : (2 : ℚ) ^ (n ^ 3 + 3) = 4 * (2 : ℚ) ^ (n ^ 3 + 1) := by
      rw [show n ^ 3 + 3 = (n ^ 3 + 1) + 2 by ring, pow_add]; norm_num; ring
    have hnp : ((n ^ 3 + 3 : Nat) : ℚ) ≠ 0 := by positivity
    dsimp only [q]
    rw [hp3]
    field_simp [h1mε.ne', hp1, hnp]
  exact h1.2 hscaled

private theorem lemma22_negTheta_nonneg {n : Nat} (G : UGraph n) :
    0 ≤ shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G))))
      (extendLast (fun _ => true) false) (Fin.last n) := by
  rw [lemma22_negTheta_shap]
  exact Finset.sum_nonneg fun k _ => by positivity

private theorem lemma23_arith_upper {ε s v upper : ℚ} (hε0 : 0 ≤ ε) (hv0 : 0 ≤ v)
    (herr : |s - v| ≤ ε * |v|) (hv : v ≤ upper) : s ≤ (1 + ε) * upper := by
  rw [abs_of_nonneg hv0] at herr
  have hs : s ≤ (1 + ε) * v := by linarith [(abs_le.1 herr).2]
  exact le_trans hs (mul_le_mul_of_nonneg_left hv (by linarith))

private theorem lemma23_arith_lower {ε s v lower τ : ℚ} (hε1 : ε < 1) (hv0 : 0 ≤ v)
    (herr : |s - v| ≤ ε * |v|) (hv : lower ≤ v) (hgap : τ < (1 - ε) * lower) : τ < s := by
  rw [abs_of_nonneg hv0] at herr
  have hs : (1 - ε) * v ≤ s := by linarith [(abs_le.1 herr).1]
  exact lt_of_lt_of_le hgap (le_trans (mul_le_mul_of_nonneg_left hv (sub_nonneg.2 hε1.le)) hs)

/-- **Lemma 23 (`[ArenasBBL21-P2-2]`)**: Unconditional reduction from `GapClique` on `G` to
`ε`-approximating `SHAP(¬θ(H) ∧ ¬x, e, x)` where `H := G^{n^2} ⊔ 2 K_1` explicitly satisfies
Condition (A) (`HasIsolatedPair H`). -/
theorem lemma23_gapClique_to_pra {ε : ℚ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {n m : Nat}
    (G : UGraph n) (hn : gapThreshold ε ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n) (s : ℚ)
    (herr : |s - shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF
        (addTwoIsolated (blowupGraph G (n ^ 2)))))))
        (extendLast (fun _ => true) false) (Fin.last (n * n ^ 2 + 2))| ≤
      ε * |shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF
        (addTwoIsolated (blowupGraph G (n ^ 2)))))))
        (extendLast (fun _ => true) false) (Fin.last (n * n ^ 2 + 2))|) :
    let H := addTwoIsolated (blowupGraph G (n ^ 2))
    let τ : ℚ := (1 + ε) * ((2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n) / (2 : ℚ) ^ (n ^ 3 + 1))
    H.HasIsolatedPair ∧
    IsKNegCNF 2 (cnfAndNotLast (negateDNFToCNF (thetaDNF H))) ∧
    ((∀ Y : Finset (Fin n), G.IsClique Y → Y.card ≤ m / 3) → s ≤ τ) ∧
    ((∃ Y : Finset (Fin n), G.IsClique Y ∧ Y.card = m) → τ < s) := by
  intro H τ
  have hr1 : 1 ≤ n ^ 2 := by
    have hn10 : 10 ≤ n := le_trans (le_max_left _ _) hn
    exact Nat.one_le_pow 2 n (by omega)
  have hpow_eq : n * n ^ 2 = n ^ 3 := by ring
  refine ⟨addTwoIsolated_hasIsolatedPair _, cnfAndNotLast_negTheta_is2NegCNF H, ?_, ?_⟩
  · intro hno
    have h23a := lemma23_upper G hm1 hmn hr1 hno
    have hupper : (2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n) / (2 : ℚ) ^ (n * n ^ 2 + 1) =
        (2 : ℚ) ^ (2 * (m / 3) * n ^ 2 + n) / (2 : ℚ) ^ (n ^ 3 + 1) := by rw [hpow_eq]
    exact lemma23_arith_upper hε0 (lemma22_negTheta_nonneg _) herr (hupper ▸ h23a)
  · intro hyes
    have h23b := lemma23_lower G hr1 hyes
    have hlower : (2 : ℚ) ^ (m * n ^ 2) / (((n * n ^ 2 + 3 : Nat) : ℚ) * (2 : ℚ) ^ (n * n ^ 2 + 3)) =
        (2 : ℚ) ^ (m * n ^ 2) / (((n ^ 3 + 3 : Nat) : ℚ) * (2 : ℚ) ^ (n ^ 3 + 3)) := by rw [hpow_eq]
    exact lemma23_arith_lower hε1 (lemma22_negTheta_nonneg _) herr (hlower ▸ h23b)
      (lemma23_threshold hε0 hε1 hn hm1)

/-- Benchmark graph `G_{n,t}`: `t` isolated vertices (`0 .. t - 1`) and a `(n - t)`-clique (`t .. n - 1`). -/
def gntGraph (n t : Nat) : UGraph n where
  adj u v := decide (u ≠ v) && decide (t ≤ u.val) && decide (t ≤ v.val)
  symm u v := by
    have hne : decide (v ≠ u) = decide (u ≠ v) := decide_eq_decide.2 ne_comm
    rw [hne, Bool.and_assoc, Bool.and_assoc, Bool.and_comm (decide (t ≤ u.val))]
  loopless u := by simp

/-- `gntGraph n t` satisfies Condition (A) (`HasIsolatedPair`) whenever `2 ≤ t ≤ n`. -/
theorem gntGraph_hasIsolatedPair {n t : Nat} (ht2 : 2 ≤ t) (htn : t ≤ n) :
    (gntGraph n t).HasIsolatedPair := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩
  · intro h
    simp [Fin.ext_iff] at h
  · intro c
    have ht0 : ¬(t ≤ 0) := by omega
    simp [gntGraph, ht0]
  · intro c
    have ht1 : ¬(t ≤ 1) := by omega
    simp [gntGraph, ht1]

/-- Structural equality `G_{n, n - 1} = G_{n, n}` (both are the edgeless graph on `n` vertices). -/
theorem gntGraph_n_sub_one_eq_n {n : Nat} (hn : 1 ≤ n) : gntGraph n (n - 1) = gntGraph n n := by
  have hadj : (gntGraph n (n - 1)).adj = (gntGraph n n).adj := by
    funext u v
    dsimp only [gntGraph]
    by_cases huv : u = v
    · subst huv; simp
    · have hu := u.isLt; have hv := v.isLt
      have hb1 : (decide (n - 1 ≤ u.val) && decide (n - 1 ≤ v.val)) = false := by
        by_cases hu' : n - 1 ≤ u.val
        · have huv_eq : u.val = v.val → False := fun h => huv (Fin.ext h)
          have hv' : ¬(n - 1 ≤ v.val) := fun hv'' => huv_eq (by omega)
          rw [decide_eq_false_iff_not.2 hv', Bool.and_false]
        · rw [decide_eq_false_iff_not.2 hu', Bool.false_and]
      have hb2 : decide (n ≤ u.val) = false := decide_eq_false_iff_not.2 (by omega)
      rw [Bool.and_assoc, hb1, Bool.and_false, hb2, Bool.and_false, Bool.false_and]
  cases h1 : gntGraph n (n - 1)
  cases h2 : gntGraph n n
  simp [h1, h2] at hadj
  subst hadj
  rfl

/-- Published (buggy) formula from Lemma 24 of Arenas–Barceló–Bertossi–Monet (missing the
`k = 0` singleton cliques `{a_i}`, losing `t / ((n + 1) * 2^(n + 1))`). -/
def publishedLemma24RHS (n t : Nat) : ℚ :=
  (t : ℚ) / (((n * (n + 1) : Nat) : ℚ) * (2 : ℚ) ^ n) +
    1 / (((t + 1 : Nat) : ℚ) * (2 : ℚ) ^ (t + 1))

/-- Repaired Lemma 24 closed form (`[Arenas23-E2]`):
`t (n + 2) / (n (n + 1) 2^(n + 1)) + 1 / ((t + 1) 2^(t + 1))`. -/
def repairedLemma24RHS (n t : Nat) : ℚ :=
  ((t * (n + 2) : Nat) : ℚ) / (((n * (n + 1) : Nat) : ℚ) * (2 : ℚ) ^ (n + 1)) +
    1 / (((t + 1 : Nat) : ℚ) * (2 : ℚ) ^ (t + 1))

/-- Appendix C.3 hockey-stick identity: `∑_{k=0}^s C(t + k, k) = C(s + t + 1, s)`. -/
theorem hockey_stick_choose (t s : Nat) :
    ∑ k ∈ Finset.range (s + 1), Nat.choose (t + k) k = Nat.choose (s + t + 1) s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, show s + 1 + t + 1 = (s + t + 1) + 1 by ring,
      show t + (s + 1) = s + t + 1 by ring, Nat.choose_succ_succ (s + t + 1) s]

/-- Appendix C.3 exact rational factorial identity:
`∑_{k=0}^s s! (s + t - k)! / ((s + t)! (s - k)!) = (s + t + 1) / (t + 1)`. -/
theorem appendixC3_factorial_sum (t s : Nat) :
    ∑ k ∈ Finset.range (s + 1),
      ((Nat.factorial s * Nat.factorial (s + t - k) : Nat) : ℚ) /
        ((Nat.factorial (s + t) * Nat.factorial (s - k) : Nat) : ℚ) =
      ((s + t + 1 : Nat) : ℚ) / ((t + 1 : Nat) : ℚ) := by
  have hterm : ∀ k ∈ Finset.range (s + 1),
      ((Nat.factorial s * Nat.factorial (s + t - k) : Nat) : ℚ) /
        ((Nat.factorial (s + t) * Nat.factorial (s - k) : Nat) : ℚ) =
      (((Nat.factorial s * Nat.factorial t : Nat) : ℚ) / (Nat.factorial (s + t) : ℚ)) *
        ((Nat.choose (s + t - k) (s - k) : Nat) : ℚ) := by
    intro k hk
    have hks : k ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hle : s - k ≤ s + t - k := by omega
    have hmul := Nat.choose_mul_factorial_mul_factorial hle
    have hsub : s + t - k - (s - k) = t := by omega
    rw [hsub] at hmul
    have hmulq : ((Nat.choose (s + t - k) (s - k) : Nat) : ℚ) *
        (Nat.factorial (s - k) : ℚ) * (Nat.factorial t : ℚ) =
        (Nat.factorial (s + t - k) : ℚ) := by exact_mod_cast hmul
    have hf1 : (Nat.factorial (s + t) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (s + t)).ne'
    have hf2 : (Nat.factorial (s - k) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (s - k)).ne'
    push_cast
    rw [← hmulq]
    field_simp [hf1, hf2]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hrefl : ∑ k ∈ Finset.range (s + 1), ((Nat.choose (s + t - k) (s - k) : Nat) : ℚ) =
      ∑ k ∈ Finset.range (s + 1), ((Nat.choose (t + k) k : Nat) : ℚ) := by
    have hsum := Finset.sum_range_reflect (fun k => ((Nat.choose (t + k) k : Nat) : ℚ)) (s + 1)
    rw [← hsum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hks : k ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [show s + 1 - 1 - k = s - k by omega, show t + (s - k) = s + t - k by omega]
  rw [hrefl]
  have hhs : ∑ k ∈ Finset.range (s + 1), ((Nat.choose (t + k) k : Nat) : ℚ) =
      ((Nat.choose (s + t + 1) s : Nat) : ℚ) := by exact_mod_cast hockey_stick_choose t s
  rw [hhs, ← Nat.choose_symm (by omega : s ≤ s + t + 1), show s + t + 1 - s = t + 1 by omega]
  have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : t + 1 ≤ s + t + 1)
  rw [show s + t + 1 - (t + 1) = s by omega] at hmul
  have hmulq : ((Nat.choose (s + t + 1) (t + 1) : Nat) : ℚ) *
      (Nat.factorial (t + 1) : ℚ) * (Nat.factorial s : ℚ) =
      (Nat.factorial (s + t + 1) : ℚ) := by exact_mod_cast hmul
  have hf1 : (Nat.factorial (s + t) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (s + t)).ne'
  have hf2 : (Nat.factorial (t + 1) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (t + 1)).ne'
  have hfs : (Nat.factorial s : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos s).ne'
  have hst1 : ((Nat.factorial (s + t + 1) : Nat) : ℚ) =
      ((s + t + 1 : Nat) : ℚ) * (Nat.factorial (s + t) : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have ht1 : ((Nat.factorial (t + 1) : Nat) : ℚ) =
      ((t + 1 : Nat) : ℚ) * (Nat.factorial t : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hch_eq : ((Nat.choose (s + t + 1) (t + 1) : Nat) : ℚ) =
      (Nat.factorial (s + t + 1) : ℚ) / ((Nat.factorial (t + 1) : ℚ) * (Nat.factorial s : ℚ)) := by
    rw [eq_div_iff (mul_ne_zero hf2 hfs)]; linarith
  rw [hch_eq, hst1, ht1]
  have hft : (Nat.factorial t : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
  have ht1_ne : ((t + 1 : Nat) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [hf1, hfs, hft, ht1_ne]

private theorem gntGraph_cliqueCountAt {n t : Nat} (htn : t ≤ n) (S : Finset (Fin n)) :
    let A : Finset (Fin n) := Finset.univ.filter fun u => u.val < t
    let B : Finset (Fin n) := Finset.univ.filter fun u => t ≤ u.val
    cliqueCountAt (gntGraph n t) S =
      (if S = ∅ then t else 0) +
      (if ∃ a ∈ A, S = {a} then 1 else 0) +
      (if S ⊆ B then 2 ^ (n - t - S.card) else 0) := by
  intro A B
  have hA_card : A.card = t := by
    rw [← Finset.card_range t]
    refine Finset.card_bij (fun u _ => u.val)
      (fun u hu => Finset.mem_range.2 (Finset.mem_filter.1 hu).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun i hi => ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.1 hi) htn⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hi⟩, rfl⟩)
  have hB_card : B.card = n - t := by
    have hdisj : Disjoint A B := Finset.disjoint_left.2 fun u h1 h2 => by
      have := (Finset.mem_filter.1 h1).2
      have := (Finset.mem_filter.1 h2).2
      omega
    have hunion : A ∪ B = Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
      exact iff_true_intro (lt_or_ge u.val t)
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hunion, hA_card, Finset.card_univ, Fintype.card_fin] at hu
    omega
  have hcl_iff : ∀ Y : Finset (Fin n),
      (gntGraph n t).IsClique Y ↔ Y ⊆ B ∨ ∃ a ∈ A, Y = {a} := by
    intro Y
    constructor
    · intro hY
      by_cases hsub : Y ⊆ B
      · exact Or.inl hsub
      · obtain ⟨a, haY, haB⟩ := Finset.not_subset.1 hsub
        have haA : a ∈ A := by
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at haB ⊢; exact haB
        right; refine ⟨a, haA, ?_⟩
        ext z; constructor
        · intro hz
          by_contra hne
          have hne' : z ≠ a := fun h => hne (Finset.mem_singleton.2 h)
          have hadj := hY a haY z hz (Ne.symm hne')
          have ha_lt : a.val < t := (Finset.mem_filter.1 haA).2
          simp [gntGraph, show ¬(t ≤ a.val) by omega] at hadj
        · intro hz; rw [Finset.mem_singleton.1 hz]; exact haY
    · rintro (hsub | ⟨a, _, rfl⟩)
      · intro u hu v hv huv
        have huB : t ≤ u.val := (Finset.mem_filter.1 (hsub hu)).2
        have hvB : t ≤ v.val := (Finset.mem_filter.1 (hsub hv)).2
        simp [gntGraph, huv, huB, hvB]
      · intro u hu v hv huv
        rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv] at huv
        exact (huv rfl).elim
  let clB := B.powerset.filter (fun Y => S ⊆ Y)
  let clA := (A.map ⟨singleton, Finset.singleton_injective⟩).filter (fun Y => S ⊆ Y)
  have hclB_card : clB.card = if S ⊆ B then 2 ^ (n - t - S.card) else 0 := by
    by_cases hSB : S ⊆ B
    · simp only [hSB, ↓reduceIte]
      have heq : clB.card = (B \ S).powerset.card := by
        refine Finset.card_bij (fun Y _ => Y \ S) ?_ ?_ ?_
        · intro Y hY
          have hYB := Finset.mem_powerset.1 (Finset.mem_filter.1 hY).1
          exact Finset.mem_powerset.2 (Finset.sdiff_subset_sdiff hYB Finset.Subset.rfl)
        · intro Y₁ hY₁ Y₂ hY₂ h
          have h1 := (Finset.mem_filter.1 hY₁).2
          have h2 := (Finset.mem_filter.1 hY₂).2
          rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, h]
        · intro Z hZ
          have hZB := Finset.mem_powerset.1 hZ
          refine ⟨Z ∪ S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
            (Finset.union_subset (hZB.trans Finset.sdiff_subset) hSB), Finset.subset_union_right⟩, ?_⟩
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxZ | hxS, hnx⟩
            · exact hxZ
            · exact (hnx hxS).elim
          · intro hxZ
            have hxB := hZB hxZ
            exact ⟨Or.inl hxZ, (Finset.mem_sdiff.1 hxB).2⟩
      rw [heq, Finset.card_powerset, Finset.card_sdiff_of_subset hSB, hB_card]
    · dsimp only [clB]
      simp only [hSB, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro Y hY hSY
      exact hSB (hSY.trans (Finset.mem_powerset.1 hY))
  have hclA_card : clA.card = (if S = ∅ then t else 0) + (if ∃ a ∈ A, S = {a} then 1 else 0) := by
    by_cases hSe : S = ∅
    · subst hSe
      have hflt : clA = A.map ⟨singleton, Finset.singleton_injective⟩ := by
        ext Y; simp [clA]
      rw [hflt, Finset.card_map, hA_card]
      have hno : ¬∃ a ∈ A, (∅ : Finset (Fin n)) = {a} := by
        rintro ⟨a, _, ha⟩; exact Finset.singleton_ne_empty a ha.symm
      simp only [↓reduceIte, hno, add_zero]
    · by_cases hSa : ∃ a ∈ A, S = {a}
      · rcases hSa with ⟨a, haA, rfl⟩
        have hflt : clA = {{a}} := by
          ext Y; simp only [clA, Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨b, _, rfl⟩, hsub⟩
            have := Finset.singleton_subset_iff.1 hsub
            rw [Finset.mem_singleton.1 this]
          · intro hY; subst hY; exact ⟨⟨a, haA, rfl⟩, Finset.Subset.rfl⟩
        rw [hflt, Finset.card_singleton]
        have hne : ({a} : Finset (Fin n)) ≠ ∅ := Finset.singleton_ne_empty a
        have hEx : ∃ a' ∈ A, ({a} : Finset (Fin n)) = {a'} := ⟨a, haA, rfl⟩
        simp only [hne, hEx, ↓reduceIte, zero_add]
      · dsimp only [clA]
        simp only [hSe, ↓reduceIte, hSa, add_zero, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro Y hY hSY
        rcases Finset.mem_map.1 hY with ⟨a, haA, rfl⟩
        rcases Finset.subset_singleton_iff.1 hSY with rfl | rfl
        · exact hSe rfl
        · exact hSa ⟨a, haA, rfl⟩
  have hdisj_AB : Disjoint clB clA := by
    refine Finset.disjoint_left.2 fun Y hYB hYA => ?_
    have hYB' := Finset.mem_powerset.1 (Finset.mem_filter.1 hYB).1
    rcases Finset.mem_map.1 (Finset.mem_filter.1 hYA).1 with ⟨a, haA, rfl⟩
    have haB := hYB' (Finset.mem_singleton_self a)
    have h1 := (Finset.mem_filter.1 haA).2
    have h2 := (Finset.mem_filter.1 haB).2
    omega
  have hunion : clB ∪ clA = Finset.univ.filter fun Y : Finset (Fin n) => (gntGraph n t).IsClique Y ∧ S ⊆ Y := by
    ext Y
    simp only [Finset.mem_union, clB, clA, Finset.mem_filter, Finset.mem_powerset, Finset.mem_map,
      Function.Embedding.coeFn_mk, Finset.mem_univ, true_and, hcl_iff Y]
    constructor
    · rintro (⟨hYB, hSY⟩ | ⟨⟨a, haA, rfl⟩, hSY⟩)
      · exact ⟨Or.inl hYB, hSY⟩
      · exact ⟨Or.inr ⟨a, haA, rfl⟩, hSY⟩
    · rintro ⟨(hYB | ⟨a, haA, rfl⟩), hSY⟩
      · exact Or.inl ⟨hYB, hSY⟩
      · exact Or.inr ⟨⟨a, haA, rfl⟩, hSY⟩
  unfold cliqueCountAt
  rw [← hunion, Finset.card_union_of_disjoint hdisj_AB, hclB_card, hclA_card]
  ring

/-- **Repaired Lemma 24 (`[Arenas23-E2]`)**: For every `n ≥ 1` and `t ≤ n`,
`SHAP(¬θ(G_{n,t}) ∧ ¬x, e, x) = t(n + 2) / (n(n + 1) 2^(n + 1)) + 1 / ((t + 1) 2^(t + 1))`. -/
theorem lemma24_repaired {n t : Nat} (hn : 1 ≤ n) (htn : t ≤ n) :
    shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF (gntGraph n t)))))
        (extendLast (fun _ => true) false) (Fin.last n) =
      repairedLemma24RHS n t := by
  let A : Finset (Fin n) := Finset.univ.filter fun u => u.val < t
  let B : Finset (Fin n) := Finset.univ.filter fun u => t ≤ u.val
  have hA_card : A.card = t := by
    rw [← Finset.card_range t]
    refine Finset.card_bij (fun u _ => u.val)
      (fun u hu => Finset.mem_range.2 (Finset.mem_filter.1 hu).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun i hi => ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.1 hi) htn⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hi⟩, rfl⟩)
  have hB_card : B.card = n - t := by
    have hdisj : Disjoint A B := Finset.disjoint_left.2 fun u h1 h2 => by
      have := (Finset.mem_filter.1 h1).2
      have := (Finset.mem_filter.1 h2).2
      omega
    have hunion : A ∪ B = Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
      exact iff_true_intro (lt_or_ge u.val t)
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hunion, hA_card, Finset.card_univ, Fintype.card_fin] at hu
    omega
  have hsum_k : ∀ k ∈ Finset.range (n + 1),
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (cliqueCountAt (gntGraph n t) S : ℚ) =
        (if k = 0 then (t : ℚ) else 0) + (if k = 1 then (t : ℚ) else 0) +
        (if k ≤ n - t then ((Nat.choose (n - t) k * 2 ^ (n - t - k) : Nat) : ℚ) else 0) := by
    intro k _
    have hpt : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (cliqueCountAt (gntGraph n t) S : ℚ) =
          (if S = ∅ then (t : ℚ) else 0) +
          (if ∃ a ∈ A, S = {a} then (1 : ℚ) else 0) +
          (if S ⊆ B then ((2 ^ (n - t - S.card) : Nat) : ℚ) else 0) := fun S _ => by
      have h := gntGraph_cliqueCountAt htn S
      dsimp only [A, B] at h ⊢
      rw [h]
      simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (if S = ∅ then (t : ℚ) else 0) =
        if k = 0 then (t : ℚ) else 0 := by
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun S hS => ?_
        have hSc := (Finset.mem_powersetCard.1 hS).2
        have hne : S ≠ ∅ := fun h => by subst h; simp at hSc
        simp [hne]
    have h2 : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (if ∃ a ∈ A, S = {a} then (1 : ℚ) else 0) = if k = 1 then (t : ℚ) else 0 := by
      by_cases hk1 : k = 1
      · subst hk1
        simp only [↓reduceIte, Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk]
        have hcong : ∀ a : Fin n, (if ∃ a' ∈ A, ({a} : Finset (Fin n)) = {a'} then (1 : ℚ) else 0) =
            if a ∈ A then 1 else 0 := fun a => by
          by_cases ha : a ∈ A
          · simp [ha]
          · simp [ha]
        simp_rw [hcong]
        rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter,
          hA_card, nsmul_eq_mul, mul_one]
      · simp only [hk1, ↓reduceIte]
        refine Finset.sum_eq_zero fun S hS => ?_
        have hSc := (Finset.mem_powersetCard.1 hS).2
        have hnex : ¬∃ a ∈ A, S = {a} := by
          rintro ⟨a, _, rfl⟩; simp at hSc; exact hk1 hSc.symm
        simp [hnex]
    have h3 : ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (if S ⊆ B then ((2 ^ (n - t - S.card) : Nat) : ℚ) else 0) =
        if k ≤ n - t then ((Nat.choose (n - t) k * 2 ^ (n - t - k) : Nat) : ℚ) else 0 := by
      by_cases hkt : k ≤ n - t
      · simp only [hkt, ↓reduceIte]
        have hflt : ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun S => S ⊆ B) =
            B.powersetCard k := by
          ext S; simp only [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨Finset.subset_univ _, h.2⟩, h.1⟩⟩
        rw [← Finset.sum_filter, hflt]
        have hcong : ∀ S ∈ B.powersetCard k, ((2 ^ (n - t - S.card) : Nat) : ℚ) =
            ((2 ^ (n - t - k) : Nat) : ℚ) := fun S hS => by rw [(Finset.mem_powersetCard.1 hS).2]
        rw [Finset.sum_congr rfl hcong, Finset.sum_const, Finset.card_powersetCard, hB_card,
          nsmul_eq_mul, ← Nat.cast_mul]
      · simp only [hkt, ↓reduceIte]
        refine Finset.sum_eq_zero fun S hS => ?_
        have hSc := (Finset.mem_powersetCard.1 hS).2
        have hnsub : ¬S ⊆ B := fun hsub => by
          have := Finset.card_le_card hsub
          rw [hB_card, hSc] at this; exact hkt this
        simp [hnsub]
    rw [h1, h2, h3]
  rw [lemma22_negTheta_shap]
  have hrewrite :
      (∑ k ∈ Finset.range (n + 1),
        (1 / (2 * ((n + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n - k) : Nat) : ℚ) / (Nat.factorial n : ℚ)) *
          (1 / (2 : ℚ) ^ (n - k)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (cliqueCountAt (gntGraph n t) S : ℚ)) =
      (∑ k ∈ Finset.range (n + 1),
        (1 / (2 * ((n + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n - k) : Nat) : ℚ) / (Nat.factorial n : ℚ)) *
          (1 / (2 : ℚ) ^ (n - k)) * (if k = 0 then (t : ℚ) else 0)) +
      (∑ k ∈ Finset.range (n + 1),
        (1 / (2 * ((n + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n - k) : Nat) : ℚ) / (Nat.factorial n : ℚ)) *
          (1 / (2 : ℚ) ^ (n - k)) * (if k = 1 then (t : ℚ) else 0)) +
      (∑ k ∈ Finset.range (n + 1),
        (1 / (2 * ((n + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n - k) : Nat) : ℚ) / (Nat.factorial n : ℚ)) *
          (1 / (2 : ℚ) ^ (n - k)) *
          (if k ≤ n - t then ((Nat.choose (n - t) k * 2 ^ (n - t - k) : Nat) : ℚ) else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hsum_k k hk]
    ring
  rw [hrewrite]
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hpart0 :
      (∑ k ∈ Finset.range (n + 1),
        (1 / (2 * ((n + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n - k) : Nat) : ℚ) / (Nat.factorial n : ℚ)) *
          (1 / (2 : ℚ) ^ (n - k)) * (if k = 0 then (t : ℚ) else 0)) =
      (t : ℚ) / (((n + 1 : Nat) : ℚ) * (2 : ℚ) ^ (n + 1)) := by
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, Nat.factorial_zero, Nat.sub_zero, one_mul, div_self hfn, mul_one]
      rw [pow_succ']
      ring
    · intro k _ hk0; simp [hk0]
    · intro h; simp at h
  have hpart1 :
      (∑ k ∈ Finset.range (n + 1),
        (1 / (2 * ((n + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n - k) : Nat) : ℚ) / (Nat.factorial n : ℚ)) *
          (1 / (2 : ℚ) ^ (n - k)) * (if k = 1 then (t : ℚ) else 0)) =
      (t : ℚ) / (((n * (n + 1) : Nat) : ℚ) * (2 : ℚ) ^ n) := by
    rw [Finset.sum_eq_single 1]
    · simp only [↓reduceIte, Nat.factorial_one, one_mul]
      have hns : n = (n - 1) + 1 := by omega
      have hfac_n : (Nat.factorial n : ℚ) = (n : ℚ) * (Nat.factorial (n - 1) : ℚ) := by
        conv_lhs => rw [hns, Nat.factorial_succ, ← hns]
        push_cast; rfl
      have hfn1 : (Nat.factorial (n - 1) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (n - 1)).ne'
      have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hpow_n : (2 : ℚ) ^ n = 2 * (2 : ℚ) ^ (n - 1) := by
        conv_lhs => rw [hns, pow_succ']
      rw [hfac_n, hpow_n]
      push_cast
      field_simp [hfn1, hn_ne]
    · intro k _ hk1; simp [hk1]
    · intro h; exfalso; exact h (Finset.mem_range.2 (by omega))
  let s := n - t
  have hsn : s + t = n := Nat.sub_add_cancel htn
  have hpartB :
      (∑ k ∈ Finset.range (n + 1),
        (1 / (2 * ((n + 1 : Nat) : ℚ))) *
          (((Nat.factorial k * Nat.factorial (n - k) : Nat) : ℚ) / (Nat.factorial n : ℚ)) *
          (1 / (2 : ℚ) ^ (n - k)) *
          (if k ≤ n - t then ((Nat.choose (n - t) k * 2 ^ (n - t - k) : Nat) : ℚ) else 0)) =
      1 / (((t + 1 : Nat) : ℚ) * (2 : ℚ) ^ (t + 1)) := by
    have hsub_sum :
        (∑ k ∈ Finset.range (n + 1),
          (1 / (2 * ((n + 1 : Nat) : ℚ))) *
            (((Nat.factorial k * Nat.factorial (n - k) : Nat) : ℚ) / (Nat.factorial n : ℚ)) *
            (1 / (2 : ℚ) ^ (n - k)) *
            (if k ≤ n - t then ((Nat.choose (n - t) k * 2 ^ (n - t - k) : Nat) : ℚ) else 0)) =
        ∑ k ∈ Finset.range (s + 1),
          (1 / (2 * ((n + 1 : Nat) : ℚ) * (2 : ℚ) ^ t)) *
            (((Nat.factorial s * Nat.factorial (s + t - k) : Nat) : ℚ) /
              ((Nat.factorial (s + t) * Nat.factorial (s - k) : Nat) : ℚ)) := by
      rw [← Finset.sum_subset (fun k hk => Finset.mem_range.2
        (lt_of_lt_of_le (Finset.mem_range.1 hk) (Nat.succ_le_succ (Nat.sub_le n t))))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hks : k ≤ s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hkt : k ≤ n - t := hks
        simp only [hkt, ↓reduceIte]
        have hmul := Nat.choose_mul_factorial_mul_factorial hks
        have hmulq : ((Nat.choose s k : Nat) : ℚ) * (Nat.factorial k : ℚ) *
            (Nat.factorial (s - k) : ℚ) = (Nat.factorial s : ℚ) := by exact_mod_cast hmul
        have hpow_split : (2 : ℚ) ^ (n - k) = (2 : ℚ) ^ t * (2 : ℚ) ^ (s - k) := by
          rw [← pow_add, show t + (s - k) = n - k by omega]
        have hfk : (Nat.factorial k : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        have hfs_k : (Nat.factorial (s - k) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (s - k)).ne'
        have hp2sk : (2 : ℚ) ^ (s - k) ≠ 0 := by positivity
        have hp2t : (2 : ℚ) ^ t ≠ 0 := by positivity
        have hn1_ne : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
        rw [show n - t = s from rfl, hpow_split, ← hsn]
        push_cast
        rw [← hmulq]
        field_simp [hfn, hfk, hfs_k, hp2sk, hp2t, hn1_ne]
      · intro k hk hkn
        rw [Finset.mem_range] at hk hkn
        have hgt : ¬(k ≤ n - t) := by change ¬(k ≤ s); omega
        simp [hgt]
    rw [hsub_sum, ← Finset.mul_sum, appendixC3_factorial_sum t s, hsn]
    have hn1_ne : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
    have ht1_ne : ((t + 1 : Nat) : ℚ) ≠ 0 := by positivity
    rw [pow_succ']
    field_simp [hn1_ne, ht1_ne]
  rw [hpart0, hpart1, hpartB]
  unfold repairedLemma24RHS
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1_ne : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
  have hp2n : (2 : ℚ) ^ n ≠ 0 := by positivity
  rw [pow_succ (2 : ℚ) n]
  push_cast
  field_simp [hn_ne, hn1_ne, hp2n]

/-- **Formal Counterexample (`[Arenas23-E2]`)**: Published `Lemma 24` fails at `n = 2, t = 2`:
true SHAP value is `5/24`, whereas published formula gives `1/8`. -/
theorem published_lemma24_false_at_n2_t2 :
    shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF (gntGraph 2 2)))))
        (extendLast (fun _ => true) false) (Fin.last 2) = 5 / 24 ∧
    publishedLemma24RHS 2 2 = 1 / 8 ∧
    shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF (gntGraph 2 2)))))
        (extendLast (fun _ => true) false) (Fin.last 2) ≠ publishedLemma24RHS 2 2 := by
  have hrep : shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF (gntGraph 2 2)))))
      (extendLast (fun _ => true) false) (Fin.last 2) = 5 / 24 := by
    rw [lemma24_repaired (by omega) (by omega)]
    unfold repairedLemma24RHS
    norm_num
  have hpub : publishedLemma24RHS 2 2 = 1 / 8 := by
    unfold publishedLemma24RHS
    norm_num
  refine ⟨hrep, hpub, ?_⟩
  rw [hrep, hpub]
  norm_num

/-- **Structural Consistency Check (`[Arenas23-E2]`)**: Repaired `Lemma 24` gives the identical
value across the isomorphic edgeless representations `G_{n, n - 1} = G_{n, n}`, whereas the
published formula gives distinct values at `n = 4` (`1/40 ≠ 3/160`). -/
theorem repaired_lemma24_consistent_g_n_n1_eq_n (n : Nat) (hn : 1 ≤ n) :
    gntGraph n (n - 1) = gntGraph n n ∧
    repairedLemma24RHS n (n - 1) = repairedLemma24RHS n n ∧
    publishedLemma24RHS 4 3 ≠ publishedLemma24RHS 4 4 := by
  refine ⟨gntGraph_n_sub_one_eq_n hn, ?_, ?_⟩
  · unfold repairedLemma24RHS
    have hns : (n - 1 + 1 : Nat) = n := Nat.sub_add_cancel hn
    rw [hns]
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1_ne : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
    have hp2n : (2 : ℚ) ^ n ≠ 0 := by positivity
    have h2 : (2 : ℚ) ^ (n + 1) = 2 * (2 : ℚ) ^ n := by rw [pow_succ']
    rw [h2, Nat.cast_mul, Nat.cast_sub hn]
    push_cast
    field_simp [hn_ne, hn1_ne, hp2n]
    ring
  · unfold publishedLemma24RHS
    norm_num

/-- **Unbounded Algorithm B Failure (`[Arenas23-E2]`)**: Using published `Lemma 24` in Step 3
on edgeless `G_{n,n}` violates `9/10`-PRA for every `n ≥ 28` (at `n = 28`, relative error is
`28 / 31 > 9 / 10`). -/
theorem published_algB_violates_pra_ge_28 {n : Nat} (hn : 28 ≤ n) :
    (9 / 10 : ℚ) * repairedLemma24RHS n n <
      repairedLemma24RHS n n - publishedLemma24RHS n n := by
  have h1 : repairedLemma24RHS n n =
      ((n + 3 : Nat) : ℚ) / (((n + 1 : Nat) : ℚ) * (2 : ℚ) ^ (n + 1)) := by
    unfold repairedLemma24RHS
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1_ne : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
    have hp2 : (2 : ℚ) ^ (n + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hn_ne, hn1_ne, hp2]
    ring
  have h2 : publishedLemma24RHS n n =
      (3 : ℚ) / (((n + 1 : Nat) : ℚ) * (2 : ℚ) ^ (n + 1)) := by
    unfold publishedLemma24RHS
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1_ne : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
    have hp2 : (2 : ℚ) ^ n ≠ 0 := by positivity
    rw [pow_succ']
    push_cast
    field_simp [hn_ne, hn1_ne, hp2]
    ring
  rw [h1, h2]
  have hden : (0 : ℚ) < ((n + 1 : Nat) : ℚ) * (2 : ℚ) ^ (n + 1) := by positivity
  rw [← sub_div, mul_div_assoc', div_lt_div_iff_of_pos_right hden]
  have hnq : (28 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  push_cast
  linarith

/-! ## Section 4: `Lemma 25`, Pure-`ℚ` Bernoulli, Repaired `Algorithm B` & `Theorem 16` / `Corollary 17` -/

/-- Edge-monotonicity of `SHAP(¬θ(G) ∧ ¬x, e, x)`: adding edges can only increase the SHAP score. -/
theorem shap_negTheta_edge_mono {n : Nat} {G₁ G₂ : UGraph n}
    (hsub : ∀ u v : Fin n, G₁.adj u v = true → G₂.adj u v = true) :
    shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G₁))))
        (extendLast (fun _ => true) false) (Fin.last n) ≤
      shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G₂))))
        (extendLast (fun _ => true) false) (Fin.last n) := by
  rw [lemma22_negTheta_shap, lemma22_negTheta_shap]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun S _ => ?_
  have hcnt : cliqueCountAt G₁ S ≤ cliqueCountAt G₂ S := by
    refine Finset.card_le_card fun Y hY => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
    exact ⟨fun u hu v hv huv => hsub u v (hY.1 u hu v hv huv), hY.2⟩
  exact_mod_cast hcnt

/-- Permute vertex labels of a graph `G : UGraph n` along `σ : Equiv.Perm (Fin n)`. -/
def permGraph {n : Nat} (σ : Equiv.Perm (Fin n)) (G : UGraph n) : UGraph n where
  adj u v := G.adj (σ u) (σ v)
  symm u v := G.symm (σ u) (σ v)
  loopless u := G.loopless (σ u)

/-- Invariance of `SHAP(¬θ(G) ∧ ¬x, e, x)` under vertex relabeling `σ`. -/
theorem shap_negTheta_perm_eq {n : Nat} (σ : Equiv.Perm (Fin n)) (G : UGraph n) :
    shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF (permGraph σ G)))))
        (extendLast (fun _ => true) false) (Fin.last n) =
      shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G))))
        (extendLast (fun _ => true) false) (Fin.last n) := by
  have hcnt : ∀ S : Finset (Fin n),
      cliqueCountAt (permGraph σ G) S = cliqueCountAt G (S.image σ) := fun S => by
    unfold cliqueCountAt
    refine Finset.card_bij (fun Y _ => Y.image σ) ?_ ?_ ?_
    · intro Y hY
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, Finset.image_subset_image hY.2⟩
      intro u hu v hv huv
      rcases Finset.mem_image.1 hu with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.1 hv with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => huv (by subst h; rfl)
      exact hY.1 a ha b hb hab
    · intro Y₁ _ Y₂ _ h
      exact Finset.image_injective σ.injective h
    · intro Y' hY'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY'
      refine ⟨Y'.image σ.symm, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.1 hb with ⟨v, hv, rfl⟩
        have huv : u ≠ v := fun h => hab (by subst h; rfl)
        simp only [permGraph, Equiv.apply_symm_apply]
        exact hY'.1 u hu v hv huv
      · intro a ha
        exact Finset.mem_image.2 ⟨σ a, hY'.2 (Finset.mem_image_of_mem σ ha), by simp⟩
      · ext x
        simp only [Finset.mem_image]
        exact ⟨by rintro ⟨a, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu,
          fun hx => ⟨σ.symm x, ⟨x, hx, rfl⟩, by simp⟩⟩
  rw [lemma22_negTheta_shap, lemma22_negTheta_shap]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  refine Finset.sum_bij (fun S _ => S.image σ) ?_ ?_ ?_ (fun S _ => by rw [hcnt S])
  · intro S hS
    have hSc := (Finset.mem_powersetCard.1 hS).2
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _,
      by rw [Finset.card_image_of_injective _ σ.injective, hSc]⟩
  · intro S₁ _ S₂ _ h; exact Finset.image_injective σ.injective h
  · intro T hT
    have hTc := (Finset.mem_powersetCard.1 hT).2
    refine ⟨T.image σ.symm, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _,
      by rw [Finset.card_image_of_injective _ σ.symm.injective, hTc]⟩, ?_⟩
    ext x; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨a, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu,
      fun hx => ⟨σ.symm x, ⟨x, hx, rfl⟩, by simp⟩⟩

/-- **Lemma 25**: Every graph `G` with `HasIsolatedPair` is sandwiched between `G_{n,n}`
and `G_{n,2}` under `SHAP(¬θ(·) ∧ ¬x, e, x)`. -/
theorem lemma25_gnt_sandwich {n : Nat} (G : UGraph n) (hiso : G.HasIsolatedPair) :
    let e_n : Entity (n + 1) := extendLast (fun _ => true) false
    shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF (gntGraph n n))))) e_n (Fin.last n) ≤
      shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G)))) e_n (Fin.last n) ∧
    shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G)))) e_n (Fin.last n) ≤
      shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF (gntGraph n 2))))) e_n (Fin.last n) := by
  intro e_n
  rcases hiso with ⟨a, b, hab, ha_iso, hb_iso⟩
  have h2n : 2 ≤ n := by
    have hle : ({a, b} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_univ _
    rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by simp [i0, i1] at h
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i0 a
  let σ : Equiv.Perm (Fin n) := Equiv.trans (Equiv.swap i1 (σ₁.symm b)) σ₁
  have hσ0 : σ i0 = a := by
    dsimp only [σ, Equiv.trans_apply]
    have hne1 : i0 ≠ i1 := hi01
    have hne2 : i0 ≠ σ₁.symm b := fun h => hab (by
      have := congrArg σ₁ h
      simpa [σ₁] using this)
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    simp [σ₁]
  have hσ1 : σ i1 = b := by
    dsimp only [σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_left]
    simp
  constructor
  · refine shap_negTheta_edge_mono fun u v hadj => ?_
    simp [gntGraph] at hadj
    exfalso; have := u.isLt; omega
  · rw [← shap_negTheta_perm_eq σ G]
    refine shap_negTheta_edge_mono fun u v hadj => ?_
    dsimp only [permGraph] at hadj
    have huv : u ≠ v := fun h => by subst h; simp [G.loopless] at hadj
    have hu2 : 2 ≤ u.val := by
      by_contra hlt
      rcases (show u = i0 ∨ u = i1 by
        cases h : u.val with
        | zero => left; exact Fin.ext h
        | succ m =>
          have : m = 0 := by omega
          subst this; right; exact Fin.ext h) with rfl | rfl
      · rw [hσ0, ha_iso] at hadj; simp at hadj
      · rw [hσ1, hb_iso] at hadj; simp at hadj
    have hv2 : 2 ≤ v.val := by
      by_contra hlt
      rcases (show v = i0 ∨ v = i1 by
        cases h : v.val with
        | zero => left; exact Fin.ext h
        | succ m =>
          have : m = 0 := by omega
          subst this; right; exact Fin.ext h) with rfl | rfl
      · rw [hσ0, G.symm, ha_iso] at hadj; simp at hadj
      · rw [hσ1, G.symm, hb_iso] at hadj; simp at hadj
    simp [gntGraph, huv, hu2, hv2]

/-- Strict monotonicity of `repairedLemma24RHS n t` for `1 ≤ t < n` (`t` strictly decreases
from `t - 1` to `t` on `1 ≤ t ≤ n - 1`, and stabilizes at `t = n - 1, n`). -/
theorem repairedLemma24RHS_strict_anti {n t : Nat} (ht1 : 1 ≤ t) (htn : t < n) :
    repairedLemma24RHS n t < repairedLemma24RHS n (t - 1) := by
  unfold repairedLemma24RHS
  have hts : t - 1 + 1 = t := Nat.sub_add_cancel ht1
  rw [hts]
  have hgoal :
      ((t * (n + 2) : Nat) : ℚ) / (((n * (n + 1) : Nat) : ℚ) * (2 : ℚ) ^ (n + 1)) +
        1 / (((t + 1 : Nat) : ℚ) * (2 : ℚ) ^ (t + 1)) <
      (((t - 1) * (n + 2) : Nat) : ℚ) / (((n * (n + 1) : Nat) : ℚ) * (2 : ℚ) ^ (n + 1)) +
        1 / ((t : ℚ) * (2 : ℚ) ^ t) ↔
      ((n + 2 : Nat) : ℚ) / (((n * (n + 1) : Nat) : ℚ) * (2 : ℚ) ^ (n + 1)) <
        ((t + 2 : Nat) : ℚ) / (((t * (t + 1) : Nat) : ℚ) * (2 : ℚ) ^ (t + 1)) := by
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1_ne : ((n + 1 : Nat) : ℚ) ≠ 0 := by positivity
    have ht_ne : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    have ht1_ne : ((t + 1 : Nat) : ℚ) ≠ 0 := by positivity
    have hp2n : (2 : ℚ) ^ (n + 1) ≠ 0 := by positivity
    have hp2t : (2 : ℚ) ^ t ≠ 0 := by positivity
    rw [pow_succ' (2 : ℚ) t]
    simp_rw [Nat.cast_mul]
    rw [Nat.cast_sub ht1]
    push_cast
    have hdiff1 : (((t : ℚ) - 1) * ((n : ℚ) + 2) / ((n : ℚ) * ((n : ℚ) + 1) * (2 : ℚ) ^ (n + 1)) -
        (t : ℚ) * ((n : ℚ) + 2) / ((n : ℚ) * ((n : ℚ) + 1) * (2 : ℚ) ^ (n + 1))) =
        -(((n : ℚ) + 2) / ((n : ℚ) * ((n : ℚ) + 1) * (2 : ℚ) ^ (n + 1))) := by
      field_simp [hn_ne, hn1_ne, hp2n]; ring
    have hdiff2 : 1 / ((t : ℚ) * (2 : ℚ) ^ t) -
        1 / (((t : ℚ) + 1) * (2 * (2 : ℚ) ^ t)) =
        ((t : ℚ) + 2) / ((t : ℚ) * ((t : ℚ) + 1) * (2 * (2 : ℚ) ^ t)) := by
      field_simp [ht_ne, ht1_ne, hp2t]; ring
    constructor <;> intro h
    · have h' : ((t : ℚ) + 2) / ((t : ℚ) * ((t : ℚ) + 1) * (2 * (2 : ℚ) ^ t)) -
          ((n : ℚ) + 2) / ((n : ℚ) * ((n : ℚ) + 1) * (2 : ℚ) ^ (n + 1)) > 0 := by
        linarith [h, hdiff1, hdiff2]
      linarith
    · linarith [h, hdiff1, hdiff2]
  rw [hgoal]
  have hden1 : (0 : ℚ) < ((n * (n + 1) : Nat) : ℚ) * (2 : ℚ) ^ (n + 1) := by
    have : 0 < n := by omega
    positivity
  have hden2 : (0 : ℚ) < ((t * (t + 1) : Nat) : ℚ) * (2 : ℚ) ^ (t + 1) := by
    have : 0 < t := by omega
    positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  have hpow_le : (2 : ℚ) ^ (t + 1) ≤ (2 : ℚ) ^ (n + 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : t + 1 ≤ n + 1)
  have hnum_lt : (n + 2 : Nat) * (t * (t + 1)) < (t + 2) * (n * (n + 1)) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (htn : t + 1 ≤ n)
    rw [hd]
    have hid : (t + 2) * ((t + 1 + d) * (t + 1 + d + 1)) =
        ((t + 1 + d) + 2) * (t * (t + 1)) +
          ((t + 1) * (t + 4) + d * (t ^ 2 + 6 * t + 6) + d ^ 2 * (t + 2)) := by ring
    rw [hid]
    exact Nat.lt_add_of_pos_right (by positivity)
  have hnum_lt_q : ((n + 2 : Nat) : ℚ) * ((t * (t + 1) : Nat) : ℚ) <
      ((t + 2 : Nat) : ℚ) * ((n * (n + 1) : Nat) : ℚ) := by exact_mod_cast hnum_lt
  calc ((n + 2 : Nat) : ℚ) * (((t * (t + 1) : Nat) : ℚ) * (2 : ℚ) ^ (t + 1))
      = (((n + 2 : Nat) : ℚ) * ((t * (t + 1) : Nat) : ℚ)) * (2 : ℚ) ^ (t + 1) := by ring
    _ < (((t + 2 : Nat) : ℚ) * ((n * (n + 1) : Nat) : ℚ)) * (2 : ℚ) ^ (t + 1) :=
        mul_lt_mul_of_pos_right hnum_lt_q (by positivity)
    _ ≤ (((t + 2 : Nat) : ℚ) * ((n * (n + 1) : Nat) : ℚ)) * (2 : ℚ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = ((t + 2 : Nat) : ℚ) * (((n * (n + 1) : Nat) : ℚ) * (2 : ℚ) ^ (n + 1)) := by ring

/-- Equation (21) under repaired `Lemma 24`: for `n ≥ 4` and `3 ≤ t ≤ n`,
`(1/2) * (repairedLemma24RHS n (t - 1) - repairedLemma24RHS n t) ≤ (9/10) * repairedLemma24RHS n t`. -/
theorem repairedLemma24RHS_midpoint_bound {n t : Nat} (hn : 4 ≤ n) (ht3 : 3 ≤ t) (_htn : t ≤ n) :
    (1 / 2 : ℚ) * (repairedLemma24RHS n (t - 1) - repairedLemma24RHS n t) ≤
      (9 / 10 : ℚ) * repairedLemma24RHS n t := by
  unfold repairedLemma24RHS
  have hts : t - 1 + 1 = t := Nat.sub_add_cancel (by omega)
  rw [hts]
  have hneg : (((t - 1) * (n + 2) : Nat) : ℚ) / (((n * (n + 1) : Nat) : ℚ) * (2 : ℚ) ^ (n + 1)) ≤
      ((t * (n + 2) : Nat) : ℚ) / (((n * (n + 1) : Nat) : ℚ) * (2 : ℚ) ^ (n + 1)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.mul_le_mul_right (n + 2) (Nat.sub_le t 1)
  have hfirst_nonneg : (0 : ℚ) ≤
      ((t * (n + 2) : Nat) : ℚ) / (((n * (n + 1) : Nat) : ℚ) * (2 : ℚ) ^ (n + 1)) := by positivity
  have hstep1 :
      (1 / 2 : ℚ) *
        ((((t - 1) * (n + 2) : Nat) : ℚ) / (((n * (n + 1) : Nat) : ℚ) * (2 : ℚ) ^ (n + 1)) +
          1 / ((t : ℚ) * (2 : ℚ) ^ t) -
        (((t * (n + 2) : Nat) : ℚ) / (((n * (n + 1) : Nat) : ℚ) * (2 : ℚ) ^ (n + 1)) +
          1 / (((t + 1 : Nat) : ℚ) * (2 : ℚ) ^ (t + 1)))) ≤
      (1 / 2 : ℚ) * (1 / ((t : ℚ) * (2 : ℚ) ^ t) -
        1 / (((t + 1 : Nat) : ℚ) * (2 : ℚ) ^ (t + 1))) := by linarith
  have hstep2 :
      (1 / 2 : ℚ) * (1 / ((t : ℚ) * (2 : ℚ) ^ t) -
        1 / (((t + 1 : Nat) : ℚ) * (2 : ℚ) ^ (t + 1))) ≤
      (9 / 10 : ℚ) * (1 / (((t + 1 : Nat) : ℚ) * (2 : ℚ) ^ (t + 1))) := by
    have ht_ne : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    have ht1_ne : ((t + 1 : Nat) : ℚ) ≠ 0 := by positivity
    have hp2t : (2 : ℚ) ^ t ≠ 0 := by positivity
    have hpow : (2 : ℚ) ^ (t + 1) = 2 * (2 : ℚ) ^ t := by rw [pow_succ']
    have hlhs : (1 / 2 : ℚ) * (1 / ((t : ℚ) * (2 : ℚ) ^ t) -
        1 / (((t + 1 : Nat) : ℚ) * (2 : ℚ) ^ (t + 1))) =
        ((t : ℚ) + 2) / (2 * (t : ℚ) * ((t + 1 : Nat) : ℚ) * (2 : ℚ) ^ (t + 1)) := by
      rw [hpow]; push_cast; field_simp [ht_ne, ht1_ne, hp2t]; ring
    have hcmp : ((t : ℚ) + 2) / (2 * (t : ℚ)) ≤ 9 / 10 := by
      have htq : (3 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht3
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    calc (1 / 2 : ℚ) * (1 / ((t : ℚ) * (2 : ℚ) ^ t) -
          1 / (((t + 1 : Nat) : ℚ) * (2 : ℚ) ^ (t + 1)))
        = (((t : ℚ) + 2) / (2 * (t : ℚ))) * (1 / (((t + 1 : Nat) : ℚ) * (2 : ℚ) ^ (t + 1))) := by
          rw [hlhs]; ring
      _ ≤ (9 / 10 : ℚ) * (1 / (((t + 1 : Nat) : ℚ) * (2 : ℚ) ^ (t + 1))) :=
          mul_le_mul_of_nonneg_right hcmp (by positivity)
  linarith

/-- Pure-`ℚ` Bernoulli inequality: `1 - k * x ≤ (1 - x)^k` for `0 ≤ x ≤ 1`. -/
theorem bernoulli_lower_bound (x : ℚ) (k : Nat) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (k : ℚ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1x : 0 ≤ 1 - x := sub_nonneg.2 hx1
    have hstep : (1 - (k : ℚ) * x) * (1 - x) ≤ (1 - x) ^ (k + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih h1x
    have hpoly : 1 - ((k + 1 : Nat) : ℚ) * x ≤ (1 - (k : ℚ) * x) * (1 - x) := by
      have hkx2 : 0 ≤ (k : ℚ) * x ^ 2 := by positivity
      push_cast; linarith
    exact le_trans hpoly hstep

/-- Pure-`ℚ` amplification bound: `(1 - 1 / (4 * n)) ^ (n - 1) > 3 / 4` for every `n ≥ 1`. -/
theorem bernoulli_inv4n_gt_three_quarters {n : Nat} (hn : 1 ≤ n) :
    (3 / 4 : ℚ) < (1 - 1 / (4 * (n : ℚ))) ^ (n - 1) := by
  have hx0 : 0 ≤ 1 / (4 * (n : ℚ)) := by positivity
  have hx1 : 1 / (4 * (n : ℚ)) ≤ 1 := by
    have : (1 : ℚ) ≤ 4 * (n : ℚ) := by
      have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith
    exact div_le_one_of_le₀ this (by positivity)
  have hb := bernoulli_lower_bound (1 / (4 * (n : ℚ))) (n - 1) hx0 hx1
  have hgt : (3 / 4 : ℚ) < 1 - ((n - 1 : Nat) : ℚ) * (1 / (4 * (n : ℚ))) := by
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hns : ((n - 1 : Nat) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub hn]; norm_num
    rw [hns]
    have hpos : (0 : ℚ) < 1 / (4 * (n : ℚ)) := by positivity
    have hid : 1 - ((n : ℚ) - 1) * (1 / (4 * (n : ℚ))) = 3 / 4 + 1 / (4 * (n : ℚ)) := by
      field_simp [hn_ne]; ring
    linarith
  exact lt_of_lt_of_le hgt hb

/-- Repaired **Algorithm B** scanning `t = 2 .. n - 1` (`List.range' 2 (n - 2)`), returning the
midpoint `(repairedLemma24RHS n (t - 1) + repairedLemma24RHS n t) / 2` on the first `t` where
`oracle t = true`, and `repairedLemma24RHS n n` otherwise (`exactSmall` when `n < 4`). -/
def repairedAlgB (n : Nat) (exactSmall : ℚ) (oracle : Nat → Bool) : ℚ :=
  if n < 4 then exactSmall
  else
    match (List.range' 2 (n - 2)).find? oracle with
    | some t => (repairedLemma24RHS n (t - 1) + repairedLemma24RHS n t) / 2
    | none => repairedLemma24RHS n n

private theorem find?_range'_spec (p : Nat → Bool) (a len t : Nat)
    (h : (List.range' a len).find? p = some t) :
    a ≤ t ∧ t < a + len ∧ p t = true ∧ ∀ u : Nat, a ≤ u → u < t → p u = false := by
  induction len generalizing a with
  | zero => simp at h
  | succ len ih =>
    change (a :: List.range' (a + 1) len).find? p = some t at h
    rw [List.find?_cons] at h
    cases ha : p a <;> rw [ha] at h
    · obtain ⟨h1, h2, h3, h4⟩ := ih (a + 1) h
      refine ⟨by omega, by omega, h3, fun u hu1 hu2 => ?_⟩
      by_cases hua : u = a
      · subst hua; exact ha
      · exact h4 u (by omega) hu2
    · injection h with hta
      subst hta
      exact ⟨le_rfl, by omega, ha, fun u hu1 hu2 => by omega⟩

private theorem find?_range'_none (p : Nat → Bool) (a len : Nat)
    (h : (List.range' a len).find? p = none) :
    ∀ u : Nat, a ≤ u → u < a + len → p u = false := by
  induction len generalizing a with
  | zero => intro u _ _; omega
  | succ len ih =>
    change (a :: List.range' (a + 1) len).find? p = none at h
    rw [List.find?_cons] at h
    cases ha : p a <;> rw [ha] at h
    · intro u hu1 hu2
      by_cases hua : u = a
      · subst hua; exact ha
      · exact ih (a + 1) h u (by omega) (by omega)
    · cases h

/-- Exact deterministic guarantee for repaired `Algorithm B`: when every `oracle t` (`2 ≤ t ≤ n - 1`)
correctly answers `SHAP(G) > SHAP(G_{n,t})`, `repairedAlgB` achieves `9/10` relative accuracy on
any graph `G` with `HasIsolatedPair`. -/
theorem repairedAlgB_deterministic_pra {n : Nat} (G : UGraph n) (hiso : G.HasIsolatedPair)
    (exactSmall : ℚ) (hexact : exactSmall =
      shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G))))
        (extendLast (fun _ => true) false) (Fin.last n))
    (oracle : Nat → Bool)
    (horacle : ∀ t : Nat, 2 ≤ t → t ≤ n - 1 →
      oracle t = decide (repairedLemma24RHS n t <
        shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G))))
          (extendLast (fun _ => true) false) (Fin.last n))) :
    let v := shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G))))
      (extendLast (fun _ => true) false) (Fin.last n)
    |repairedAlgB n exactSmall oracle - v| ≤ (9 / 10 : ℚ) * |v| := by
  intro v
  by_cases hn4 : n < 4
  · dsimp only [repairedAlgB, v]
    simp only [hn4, ↓reduceIte, hexact, sub_self, abs_zero]
    positivity
  · have hn : 4 ≤ n := Nat.le_of_not_lt hn4
    have hsw := lemma25_gnt_sandwich G hiso
    have hv_lower : repairedLemma24RHS n n ≤ v := by
      rw [← lemma24_repaired (by omega) le_rfl]
      exact hsw.1
    have hv_upper : v ≤ repairedLemma24RHS n 2 := by
      rw [← lemma24_repaired (by omega) (by omega)]
      exact hsw.2
    have hv_pos : 0 ≤ v := by
      have hpos : 0 ≤ repairedLemma24RHS n n := by unfold repairedLemma24RHS; positivity
      exact le_trans hpos hv_lower
    dsimp only [repairedAlgB]
    simp only [hn4, ↓reduceIte]
    cases hfind : (List.range' 2 (n - 2)).find? oracle with
    | none =>
      have hor := find?_range'_none oracle 2 (n - 2) hfind (n - 1) (by omega) (by omega)
      rw [horacle (n - 1) (by omega) le_rfl] at hor
      have hle_n1 : v ≤ repairedLemma24RHS n (n - 1) := by
        by_contra hlt
        have hlt' : repairedLemma24RHS n (n - 1) < v := lt_of_not_ge hlt
        rw [decide_eq_true hlt'] at hor
        cases hor
      have heq_nn1 := (repaired_lemma24_consistent_g_n_n1_eq_n n (by omega)).2.1
      have hveq : repairedLemma24RHS n n = v := le_antisymm hv_lower (heq_nn1 ▸ hle_n1)
      rw [hveq, sub_self, abs_zero]
      positivity
    | some t =>
      obtain ⟨ht2, ht_lt, htrue, hprev⟩ := find?_range'_spec oracle 2 (n - 2) t hfind
      have ht_le : t ≤ n - 1 := by omega
      have hlt_v : repairedLemma24RHS n t < v := by
        rw [horacle t ht2 ht_le] at htrue
        simpa using htrue
      have ht3 : 3 ≤ t := by
        by_contra hlt3
        have ht_eq2 : t = 2 := by omega
        subst ht_eq2
        linarith [hv_upper, hlt_v]
      have hprev_false := hprev (t - 1) (by omega) (by omega)
      rw [horacle (t - 1) (by omega) (by omega)] at hprev_false
      have hv_le_prev : v ≤ repairedLemma24RHS n (t - 1) := by
        by_contra hgt
        have hgt' : repairedLemma24RHS n (t - 1) < v := lt_of_not_ge hgt
        rw [decide_eq_true hgt'] at hprev_false
        cases hprev_false
      have hmid := repairedLemma24RHS_midpoint_bound hn ht3 (by omega : t ≤ n)
      rw [abs_of_nonneg hv_pos, abs_le]
      constructor <;> linarith

/-- Construct the `3-POS-DNF` comparison formula (`Lemma 18`) testing `SHAP(G) > SHAP(G_{n,t})`. -/
def algBCompDNF {n : Nat} (G : UGraph n) (t : Nat) : DNF (n + 2) :=
  lemma18Formula (negateDNFToCNF (thetaDNF G)) (negateDNFToCNF (thetaDNF (gntGraph n t)))

/-- Every query formula `algBCompDNF G t` is syntactically in `3-POS-DNF`. -/
theorem algBCompDNF_is3PosDNF {n : Nat} (G : UGraph n) (t : Nat) :
    IsKPosDNF 3 (algBCompDNF G t) :=
  (lemma18_distComp_2negCNF_to_comp_3posDNF (negTheta_is2NegCNF G)
    (negTheta_is2NegCNF (gntGraph n t))).1

/-- Exact equivalence between the `Algorithm B` threshold comparison `SHAP(G) > SHAP(G_{n,t})`
and the `CompSHAP(3-POS-DNF)` instance `algBCompDNF G t`. -/
theorem algBCompDNF_iff {n t : Nat} (G : UGraph n) (hn : 1 ≤ n) (htn : t ≤ n) :
    repairedLemma24RHS n t <
      shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G))))
        (extendLast (fun _ => true) false) (Fin.last n) ↔
    shapUnif (evalDNF (algBCompDNF G t)) (extendTwo (fun _ => true) false false) (auxVarX n) <
      shapUnif (evalDNF (algBCompDNF G t)) (extendTwo (fun _ => true) false false) (auxVarY n) := by
  have h18 := (lemma18_distComp_2negCNF_to_comp_3posDNF (negTheta_is2NegCNF G)
    (negTheta_is2NegCNF (gntGraph n t))).2
  rw [← lemma24_repaired hn htn]
  exact h18

/-- Assemble an `Algorithm B` step oracle from a per-step coin-indexed subroutine `trial`. -/
def vecOracle (n : Nat) {Coin : Type*} (trial : Nat → Coin → Bool)
    (ω : Fin n → Coin) (t : Nat) : Bool :=
  if ht : t < n then trial t (ω ⟨t, ht⟩) else false

/-- **Theorem 16 (Randomized Amplification & `CompSHAP(3-POS-DNF)` Reduction)**:
Running repaired `Algorithm B` with independent coin trials for `t ∈ {2, ..., n - 1}` where each
step `CompSHAP(3-POS-DNF)` call errs with fraction `≤ 1 / (4 * n)` succeeds within `9/10`-PRA
with probability at least `(1 - 1 / (4 * n)) ^ (n - 1) > 3 / 4`. -/
theorem theorem16_repaired_algB_pra {n : Nat} (hn : 4 ≤ n) (G : UGraph n) (hiso : G.HasIsolatedPair)
    (exactSmall : ℚ) (hexact : exactSmall =
      shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G))))
        (extendLast (fun _ => true) false) (Fin.last n))
    {Coin : Type*} [Fintype Coin] [Nonempty Coin] [DecidableEq Coin]
    (trial : Nat → Coin → Bool)
    (hstep : ∀ t : Nat, 2 ≤ t → t ≤ n - 1 →
      ((Finset.univ.filter fun c : Coin =>
          trial t c ≠ decide (shapUnif (evalDNF (algBCompDNF G t))
            (extendTwo (fun _ => true) false false) (auxVarX n) <
            shapUnif (evalDNF (algBCompDNF G t))
            (extendTwo (fun _ => true) false false) (auxVarY n))).card : ℚ) ≤
        (Fintype.card Coin : ℚ) / (4 * (n : ℚ))) :
    let v := shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF G))))
      (extendLast (fun _ => true) false) (Fin.last n)
    (3 / 4 : ℚ) < (1 - 1 / (4 * (n : ℚ))) ^ (n - 1) ∧
    (1 - 1 / (4 * (n : ℚ))) ^ (n - 1) ≤
      ((Finset.univ.filter fun ω : Fin n → Coin =>
        |repairedAlgB n exactSmall (vecOracle n trial ω) - v| ≤ (9 / 10 : ℚ) * |v|).card : ℚ) /
        (Fintype.card (Fin n → Coin) : ℚ) := by
  intro v
  refine ⟨bernoulli_inv4n_gt_three_quarters (by omega), ?_⟩
  let target : Nat → Bool := fun t => decide (repairedLemma24RHS n t < v)
  let S_good : Fin n → Finset Coin := fun i =>
    if 2 ≤ i.val ∧ i.val ≤ n - 1 then Finset.univ.filter fun c => trial i.val c = target i.val
    else Finset.univ
  have hsub_good : Fintype.piFinset S_good ⊆
      Finset.univ.filter fun ω : Fin n → Coin =>
        |repairedAlgB n exactSmall (vecOracle n trial ω) - v| ≤ (9 / 10 : ℚ) * |v| := by
    intro ω hω
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    refine repairedAlgB_deterministic_pra G hiso exactSmall hexact (vecOracle n trial ω) ?_
    intro t ht2 ht_le
    have hmem := Fintype.mem_piFinset.1 hω ⟨t, by omega⟩
    have hcond : 2 ≤ (⟨t, by omega⟩ : Fin n).val ∧ (⟨t, by omega⟩ : Fin n).val ≤ n - 1 :=
      ⟨ht2, ht_le⟩
    simp only [S_good, hcond, and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      at hmem
    simp only [vecOracle, show t < n by omega, ↓reduceDIte]
    exact hmem
  have hcard_pi : (Fintype.piFinset S_good).card = ∏ i : Fin n, (S_good i).card := by
    rw [Fintype.piFinset, Finset.card_map, Finset.card_pi]
  have hC_pos : (0 : ℚ) < (Fintype.card Coin : ℚ) := by exact_mod_cast Fintype.card_pos
  have hC_ne : (Fintype.card Coin : ℚ) ≠ 0 := hC_pos.ne'
  have hden_eq : (Fintype.card (Fin n → Coin) : ℚ) = (Fintype.card Coin : ℚ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast; rfl
  have hratio_eq :
      ((Fintype.piFinset S_good).card : ℚ) / (Fintype.card (Fin n → Coin) : ℚ) =
        ∏ i : Fin n, ((S_good i).card : ℚ) / (Fintype.card Coin : ℚ) := by
    have hden_prod : (Fintype.card Coin : ℚ) ^ n = ∏ _i : Fin n, (Fintype.card Coin : ℚ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hcard_pi, hden_eq, hden_prod, Nat.cast_prod, Finset.prod_div_distrib]
  have hfac_lb : ∀ i : Fin n, 1 - 1 / (4 * (n : ℚ)) ≤
      ((S_good i).card : ℚ) / (Fintype.card Coin : ℚ) := by
    intro i
    by_cases hcond : 2 ≤ i.val ∧ i.val ≤ n - 1
    · have hbad_eq : (Finset.univ.filter fun c : Coin => trial i.val c ≠ target i.val) =
          Finset.univ.filter fun c : Coin => trial i.val c ≠
            decide (shapUnif (evalDNF (algBCompDNF G i.val))
              (extendTwo (fun _ => true) false false) (auxVarX n) <
              shapUnif (evalDNF (algBCompDNF G i.val))
              (extendTwo (fun _ => true) false false) (auxVarY n)) := by
        ext c
        have hiff := algBCompDNF_iff G (by omega) (by omega : i.val ≤ n)
        simp [target, v, hiff]
      have hbad_le : ((Finset.univ.filter fun c : Coin => trial i.val c ≠ target i.val).card : ℚ) ≤
          (Fintype.card Coin : ℚ) / (4 * (n : ℚ)) := by
        rw [hbad_eq]; exact hstep i.val hcond.1 hcond.2
      have hdisj : Disjoint (Finset.univ.filter fun c : Coin => trial i.val c = target i.val)
          (Finset.univ.filter fun c : Coin => trial i.val c ≠ target i.val) :=
        Finset.disjoint_left.2 fun c h1 h2 =>
          (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
      have hunion : (Finset.univ.filter fun c : Coin => trial i.val c = target i.val) ∪
          (Finset.univ.filter fun c : Coin => trial i.val c ≠ target i.val) = Finset.univ := by
        ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em _)
      have hpart : (Finset.univ.filter fun c : Coin => trial i.val c = target i.val).card +
          (Finset.univ.filter fun c : Coin => trial i.val c ≠ target i.val).card =
          Fintype.card Coin := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
      have hpart_q : ((S_good i).card : ℚ) +
          ((Finset.univ.filter fun c : Coin => trial i.val c ≠ target i.val).card : ℚ) =
          (Fintype.card Coin : ℚ) := by
        simp only [S_good, hcond, and_self, ↓reduceIte]
        exact_mod_cast hpart
      have hgood_lb : (Fintype.card Coin : ℚ) * (1 - 1 / (4 * (n : ℚ))) ≤ ((S_good i).card : ℚ) := by
        calc (Fintype.card Coin : ℚ) * (1 - 1 / (4 * (n : ℚ)))
            = (Fintype.card Coin : ℚ) - (Fintype.card Coin : ℚ) / (4 * (n : ℚ)) := by ring
          _ ≤ (Fintype.card Coin : ℚ) -
              ((Finset.univ.filter fun c : Coin => trial i.val c ≠ target i.val).card : ℚ) := by linarith
          _ = ((S_good i).card : ℚ) := by linarith
      calc 1 - 1 / (4 * (n : ℚ))
          = ((Fintype.card Coin : ℚ) * (1 - 1 / (4 * (n : ℚ)))) / (Fintype.card Coin : ℚ) := by
            field_simp [hC_ne]
        _ ≤ ((S_good i).card : ℚ) / (Fintype.card Coin : ℚ) :=
            div_le_div_of_nonneg_right hgood_lb hC_pos.le
    · simp only [S_good, hcond, ↓reduceIte, Finset.card_univ, div_self hC_ne]
      have hn_pos : (0 : ℚ) < 4 * (n : ℚ) := by
        have : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
        positivity
      linarith [div_nonneg zero_le_one hn_pos.le]
  let i0 : Fin n := ⟨0, by omega⟩
  have hi0_cond : ¬(2 ≤ i0.val ∧ i0.val ≤ n - 1) := by simp [i0]
  have hi0_eq : ((S_good i0).card : ℚ) / (Fintype.card Coin : ℚ) = 1 := by
    simp [S_good, hi0_cond]
  have h1m_nonneg : 0 ≤ 1 - 1 / (4 * (n : ℚ)) := by
    have : (1 : ℚ) ≤ 4 * (n : ℚ) := by
      have : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      linarith
    linarith [div_le_one_of_le₀ this (by positivity)]
  have hprod_lb : (1 - 1 / (4 * (n : ℚ))) ^ (n - 1) ≤
      ∏ i : Fin n, ((S_good i).card : ℚ) / (Fintype.card Coin : ℚ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0), hi0_eq, one_mul]
    have hcard_erase : (Finset.univ.erase i0 : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    have hpow_prod : (1 - 1 / (4 * (n : ℚ))) ^ (n - 1) =
        ∏ _i ∈ (Finset.univ : Finset (Fin n)).erase i0, (1 - 1 / (4 * (n : ℚ))) := by
      rw [Finset.prod_const, hcard_erase]
    rw [hpow_prod]
    have hprod_ind : ∀ s : Finset (Fin n),
        (∀ i ∈ s, 0 ≤ (1 - 1 / (4 * (n : ℚ)) : ℚ)) →
        (∀ i ∈ s, (1 - 1 / (4 * (n : ℚ))) ≤ ((S_good i).card : ℚ) / (Fintype.card Coin : ℚ)) →
        ∏ _i ∈ s, (1 - 1 / (4 * (n : ℚ))) ≤ ∏ i ∈ s, ((S_good i).card : ℚ) / (Fintype.card Coin : ℚ) := by
      intro s hf0 hfg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' has ih =>
        rw [Finset.prod_insert has, Finset.prod_insert has]
        have ha0 := hf0 a (Finset.mem_insert_self a s')
        have hag := hfg a (Finset.mem_insert_self a s')
        have hs0 : 0 ≤ ∏ _i ∈ s', (1 - 1 / (4 * (n : ℚ))) :=
          Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
        exact mul_le_mul hag (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hs0 (le_trans ha0 hag)
    exact hprod_ind _ (fun _ _ => h1m_nonneg) (fun i _ => hfac_lb i)
  have hcard_mono : ((Fintype.piFinset S_good).card : ℚ) ≤
      ((Finset.univ.filter fun ω : Fin n → Coin =>
        |repairedAlgB n exactSmall (vecOracle n trial ω) - v| ≤ (9 / 10 : ℚ) * |v|).card : ℚ) := by
    exact_mod_cast Finset.card_le_card hsub_good
  exact le_trans hprod_lb (le_trans (le_of_eq hratio_eq.symm)
    (div_le_div_of_nonneg_right hcard_mono (by positivity)))

/-- **Theorem 16 End-to-End `GapClique` Reduction**: Composing `Lemma 23` on
`H := (G^{m^2}) ⊔ 2 K_1`, `Lemma 18` (`algBCompDNF`), and `repairedAlgB` reduces `GapClique`
unconditionally to bounded-error `CompSHAP(3-POS-DNF)` with acceptance probability `> 3/4`. -/
theorem theorem16_gapClique_via_compSHAP {m k : Nat} (G : UGraph m)
    (hm : gapThreshold (9 / 10) ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (exactSmall : ℚ)
    (hexact : exactSmall =
      shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF
          (thetaDNF (addTwoIsolated (blowupGraph G (m ^ 2)))))))
        (extendLast (fun _ => true) false) (Fin.last (m * m ^ 2 + 2)))
    {Coin : Type*} [Fintype Coin] [Nonempty Coin] [DecidableEq Coin]
    (trial : Nat → Coin → Bool)
    (hstep : ∀ t : Nat, 2 ≤ t → t ≤ (m * m ^ 2 + 2) - 1 →
      ((Finset.univ.filter fun c : Coin =>
          trial t c ≠ decide (shapUnif (evalDNF (algBCompDNF (addTwoIsolated (blowupGraph G (m ^ 2))) t))
            (extendTwo (fun _ => true) false false) (auxVarX (m * m ^ 2 + 2)) <
            shapUnif (evalDNF (algBCompDNF (addTwoIsolated (blowupGraph G (m ^ 2))) t))
            (extendTwo (fun _ => true) false false) (auxVarY (m * m ^ 2 + 2)))).card : ℚ) ≤
        (Fintype.card Coin : ℚ) / (4 * ((m * m ^ 2 + 2 : Nat) : ℚ))) :
    let H := addTwoIsolated (blowupGraph G (m ^ 2))
    let N := m * m ^ 2 + 2
    let τ : ℚ := (1 + (9 / 10 : ℚ)) * ((2 : ℚ) ^ (2 * (k / 3) * m ^ 2 + m) / (2 : ℚ) ^ (m ^ 3 + 1))
    H.HasIsolatedPair ∧
    (∀ t, IsKPosDNF 3 (algBCompDNF H t)) ∧
    ((∀ Y : Finset (Fin m), G.IsClique Y → Y.card ≤ k / 3) →
      (3 / 4 : ℚ) < ((Finset.univ.filter fun ω : Fin N → Coin =>
        repairedAlgB N exactSmall (vecOracle N trial ω) ≤ τ).card : ℚ) /
        (Fintype.card (Fin N → Coin) : ℚ)) ∧
    ((∃ Y : Finset (Fin m), G.IsClique Y ∧ Y.card = k) →
      (3 / 4 : ℚ) < ((Finset.univ.filter fun ω : Fin N → Coin =>
        τ < repairedAlgB N exactSmall (vecOracle N trial ω)).card : ℚ) /
        (Fintype.card (Fin N → Coin) : ℚ)) := by
  intro H N τ
  have hm10 : 10 ≤ m := le_trans (le_max_left _ _) hm
  have hN4 : 4 ≤ N := by
    have hpow : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
    dsimp only [N]
    nlinarith
  have ht16 := theorem16_repaired_algB_pra hN4 H (addTwoIsolated_hasIsolatedPair _)
    exactSmall hexact trial hstep
  have hprob : (3 / 4 : ℚ) <
      ((Finset.univ.filter fun ω : Fin N → Coin =>
        |repairedAlgB N exactSmall (vecOracle N trial ω) -
          shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF H))))
            (extendLast (fun _ => true) false) (Fin.last N)| ≤
          (9 / 10 : ℚ) * |shapUnif (evalCNF (cnfAndNotLast (negateDNFToCNF (thetaDNF H))))
            (extendLast (fun _ => true) false) (Fin.last N)|).card : ℚ) /
        (Fintype.card (Fin N → Coin) : ℚ) := lt_of_lt_of_le ht16.1 ht16.2
  refine ⟨addTwoIsolated_hasIsolatedPair _, fun t => algBCompDNF_is3PosDNF H t, ?_, ?_⟩
  · intro hno
    refine lt_of_lt_of_le hprob (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast Finset.card_le_card fun ω hω => by
      have herr := (Finset.mem_filter.1 hω).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (lemma23_gapClique_to_pra (by norm_num : (0 : ℚ) ≤ 9 / 10)
          (by norm_num : (9 / 10 : ℚ) < 1) G hm hk1 hkm
          (repairedAlgB N exactSmall (vecOracle N trial ω)) herr).2.2.1 hno⟩
  · intro hyes
    refine lt_of_lt_of_le hprob (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast Finset.card_le_card fun ω hω => by
      have herr := (Finset.mem_filter.1 hω).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (lemma23_gapClique_to_pra (by norm_num : (0 : ℚ) ≤ 9 / 10)
          (by norm_num : (9 / 10 : ℚ) < 1) G hm hk1 hkm
          (repairedAlgB N exactSmall (vecOracle N trial ω)) herr).2.2.2 hyes⟩

/-- **Corollary 17**: Exact linear-time comparison reductions transferring `CompSHAP` hardness
from `3-POS-DNF` to `3-NEG-DNF`, `3-NEG-CNF` (Horn), and `3-POS-CNF` (note that formula negation
swaps the two compared instances). -/
theorem corollary17_four_classes {n : Nat} (φ : DNF n) (hφ : IsKPosDNF 3 φ)
    (e₁ e₂ : Entity n) (x₁ x₂ : Fin n) :
    let φ_negDNF := invPolDNF φ
    let ψ_negCNF := negateDNFToCNF φ
    let ψ_posCNF := invPolCNF ψ_negCNF
    IsKNegDNF 3 φ_negDNF ∧ IsKNegCNF 3 ψ_negCNF ∧ IsHornCNF ψ_negCNF ∧ IsKPosCNF 3 ψ_posCNF ∧
    (shapUnif (evalDNF φ) e₁ x₁ < shapUnif (evalDNF φ) e₂ x₂ ↔
      shapUnif (evalDNF φ_negDNF) (invPolEntity e₁) x₁ <
        shapUnif (evalDNF φ_negDNF) (invPolEntity e₂) x₂) ∧
    (shapUnif (evalDNF φ) e₁ x₁ < shapUnif (evalDNF φ) e₂ x₂ ↔
      shapUnif (evalCNF ψ_negCNF) e₂ x₂ < shapUnif (evalCNF ψ_negCNF) e₁ x₁) ∧
    (shapUnif (evalDNF φ) e₁ x₁ < shapUnif (evalDNF φ) e₂ x₂ ↔
      shapUnif (evalCNF ψ_posCNF) (invPolEntity e₂) x₂ <
        shapUnif (evalCNF ψ_posCNF) (invPolEntity e₁) x₁) := by
  intro φ_negDNF ψ_negCNF ψ_posCNF
  have h1 : IsKNegDNF 3 φ_negDNF := by
    intro t ht
    rcases List.mem_map.1 ht with ⟨t₀, ht₀, rfl⟩
    refine ⟨by simpa using (hφ t₀ ht₀).1, fun l hl => ?_⟩
    rcases List.mem_map.1 hl with ⟨⟨v, b⟩, hvb, rfl⟩
    have hb : b = true := (hφ t₀ ht₀).2 (v, b) hvb
    simp [hb]
  have h2 : IsKNegCNF 3 ψ_negCNF := by
    intro c hc
    rcases List.mem_map.1 hc with ⟨t₀, ht₀, rfl⟩
    refine ⟨by simpa using (hφ t₀ ht₀).1, fun l hl => ?_⟩
    rcases List.mem_map.1 hl with ⟨⟨v, b⟩, hvb, rfl⟩
    have hb : b = true := (hφ t₀ ht₀).2 (v, b) hvb
    simp [hb]
  have h3 : IsHornCNF ψ_negCNF := isKNegCNF_isHornCNF h2
  have h4 : IsKPosCNF 3 ψ_posCNF := by
    intro c hc
    rcases List.mem_map.1 hc with ⟨c₀, hc₀, rfl⟩
    refine ⟨by simpa using (h2 c₀ hc₀).1, fun l hl => ?_⟩
    rcases List.mem_map.1 hl with ⟨⟨v, b⟩, hvb, rfl⟩
    have hb : b = false := (h2 c₀ hc₀).2 (v, b) hvb
    simp [hb]
  have hs1 : ∀ e x, shapUnif (evalDNF φ_negDNF) (invPolEntity e) x = shapUnif (evalDNF φ) e x :=
    fun e x => by
      rw [show evalDNF φ_negDNF = invPolPred (evalDNF φ) from funext (evalDNF_invPolDNF φ)]
      exact lemma15_invPol (evalDNF φ) e x
  have hs2 : ∀ e x, shapUnif (evalCNF ψ_negCNF) e x = -shapUnif (evalDNF φ) e x :=
    fun e x => by
      rw [show evalCNF ψ_negCNF = fun e' => !evalDNF φ e' from funext (evalCNF_negateDNFToCNF φ)]
      exact shapUnif_not (evalDNF φ) e x
  have hs3 : ∀ e x, shapUnif (evalCNF ψ_posCNF) (invPolEntity e) x = -shapUnif (evalDNF φ) e x :=
    fun e x => by
      rw [show evalCNF ψ_posCNF = invPolPred (evalCNF ψ_negCNF) from funext (evalCNF_invPolCNF ψ_negCNF),
        lemma15_invPol (evalCNF ψ_negCNF) e x, hs2 e x]
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
  · rw [hs1 e₁ x₁, hs1 e₂ x₂]
  · rw [hs2 e₂ x₂, hs2 e₁ x₁]; exact neg_lt_neg_iff.symm
  · rw [hs3 e₂ x₂, hs3 e₁ x₁]; exact neg_lt_neg_iff.symm

end PNP.ArenasBBL23SHAPCompCore
