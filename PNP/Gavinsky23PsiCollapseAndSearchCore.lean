/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Gavinsky23PatternedNondetCore

/-!
# Constructive `Psi` Collapse (`Lemma 2`), Witness Search (`Corollary 1`), and `Xi` (`Theorem 1`)

This module formalizes the core deterministic simulation and exhaustive witness-search protocols
from Dmytro Gavinsky (2023), *"Patterned non-determinism in communication complexity"*
(`arXiv:2311.02659`, `doi:10.48550/arXiv.2311.02659`), with `Lemma 1` excluded and the corrected
communication bounds verified constructively:

1. **Disjoint Rectangle Cartesian Products (`rectCoverProd`):**
   - Builds `rectCoverProd P δ` for any nonempty index list `δ` and proves length bounds
     (`≤ 2 ^ (δ.length * k)`), coverage, soundness, and pairwise disjointness
     (`rectCoverProd_pairwiseDisjoint`).
2. **Constructive `Psi` Protocol (`psiAux`, `Lemma 2`, `Corollary 1`):**
   - Formalizes `Psi` with explicit `Π_j \ {∅}` filtering in Step 5 (`buildPi`), deterministic
     `Claim 1` hitting sets (`pickSigma`), and a 4-level budget potential
     (`psiBudget k ℓ sRem sigRem tRem piRem`) showing `O((k + 1) ^ 2 * (ℓ + 1) ^ 5)` deterministic
     communication complexity (`O((k + 1) ^ 7)` when `ℓ = k`, and `O((k + 1) ^ 5)` for
     `PNP_{rect}`).
   - Proves `gavinsky23_corollary1_witness_search` (total witness extraction returning `some i`
     with `fs i x y = true` on `1`-inputs and `none` on `0`-inputs, bridged to `HasRelCCCost`)
     and `gavinsky23_lemma2_patterned_collapse` (`PNP_{rect} = PNP = P`).
3. **Exhaustive Witness Search `Xi` (`Theorem 1`):**
   - Formalizes `xiAux` (`gavinsky23_theorem1_exhaustive_search`) computing the full accepting
     witness set `{i : Fin m | fs i x y = true}` in deterministic communication
     `O((k + 1) ^ 2 * (ℓ + 1) ^ 6)` for arbitrary `m` (including `m ≫ 2 ^ ℓ`) via
     irredundant pruning inside `Corollary 1` calls on `W_j^-` and `W_j^+`.
-/

set_option autoImplicit false

namespace PNP.Gavinsky23PsiCollapseAndSearchCore

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost HasRelCCCost)
open PNP.CommunicationComplexityClassesCore (BoolRect UnambigRectPartition
  detComm_to_unambigRectPartition protMapOut protMapOut_eval protMapOut_ccCost
  protBind protBind_eval protBind_ccCost_le sendFinAlice sendFinAlice_eval
  sendFinAlice_ccCost_le sendFinBob sendFinBob_eval sendFinBob_ccCost_le negFn)
open PNP.Gavinsky23PatternedNondetCore (HasRectPatternedCost HasPatternedDecompCost
  HasPatternedCost disjPatternAt disjPatternFamilyOn disjPatternFamily
  mem_disjPatternFamilyOn disjPatternFamilyOn_subset_of_subset
  hasRectPatternedCost_to_hasPatternedDecompCost pruneDisjuncts
  pruneDisjuncts_length_le_patternCard gavinsky23_repaired_claim1_hitting_set
  clog2_two_pow_add_one)

/-! ## Section 1: Disjoint Rectangle Cartesian Products (`rectCoverProd`) -/

/-- Intersection of two combinatorial rectangles `r₁` and `r₂`. -/
def rectInter {X Y : Type} (r₁ r₂ : BoolRect X Y) : BoolRect X Y where
  A x := r₁.A x && r₂.A x
  B y := r₁.B y && r₂.B y

/-- Universal rectangle `X × Y`. -/
def rectTop {X Y : Type} : BoolRect X Y where
  A _ := true
  B _ := true

/-- Rectangle indicator for a finite product set `A × B`. -/
def rectOfFinset {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) : BoolRect X Y where
  A x := decide (x ∈ A)
  B y := decide (y ∈ B)

/-- Membership in `rectInter r₁ r₂` is the conjunction of memberships. -/
theorem rectInter_mem {X Y : Type} (r₁ r₂ : BoolRect X Y) (x : X) (y : Y) :
    (rectInter r₁ r₂).mem x y = (r₁.mem x y && r₂.mem x y) := by
  dsimp only [rectInter, BoolRect.mem]
  cases r₁.A x <;> cases r₁.B y <;> cases r₂.A x <;> cases r₂.B y <;> rfl

/-- Membership in `rectOfFinset A B` characterizes `x ∈ A ∧ y ∈ B`. -/
theorem rectOfFinset_mem {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) (x : X) (y : Y) :
    (rectOfFinset A B).mem x y = true ↔ x ∈ A ∧ y ∈ B := by
  simp [rectOfFinset, BoolRect.mem]

/-- Pairwise disjointness across distinct list indices of a rectangle list. -/
def PairwiseDisjointRects {X Y : Type} (R : List (BoolRect X Y)) : Prop :=
  ∀ (i j : Nat) (hi : i < R.length) (hj : j < R.length),
    i ≠ j → ∀ x y, (R[i]'hi).mem x y = true → (R[j]'hj).mem x y = false

/-- Cartesian intersection of rectangle lists indexed by `δ : List (Fin m)`. -/
def rectCoverProd {X Y : Type} {m : Nat} (P : Fin m → List (BoolRect X Y)) :
    List (Fin m) → List (BoolRect X Y)
  | [] => [rectTop]
  | i :: rest =>
      (P i).flatMap fun r => (rectCoverProd P rest).map fun rRest => rectInter r rRest

/-- Helper bound on `List.flatMap` length when every mapped list has length `≤ M`. -/
private theorem length_flatMap_le {α β : Type} (f : α → List β) (M : Nat) :
    ∀ (L : List α), (∀ a ∈ L, (f a).length ≤ M) → (L.flatMap f).length ≤ L.length * M
  | [], _ => by simp
  | a :: as, h => by
      have ha : (f a).length ≤ M := h a List.mem_cons_self
      have has : (as.flatMap f).length ≤ as.length * M :=
        length_flatMap_le f M as fun b hb => h b (List.mem_cons_of_mem _ hb)
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Length upper bound `(rectCoverProd P δ).length ≤ 2 ^ (δ.length * k)` when each
`|(P i)| ≤ 2 ^ k`. -/
theorem rectCoverProd_length_le {X Y : Type} {m k : Nat} (P : Fin m → List (BoolRect X Y))
    (hP : ∀ i, (P i).length ≤ 2 ^ k) :
    ∀ δ : List (Fin m), (rectCoverProd P δ).length ≤ 2 ^ (δ.length * k)
  | [] => by simp [rectCoverProd]
  | i :: rest => by
      have ih := rectCoverProd_length_le P hP rest
      have hi : (P i).length ≤ 2 ^ k := hP i
      have hfm : (rectCoverProd P (i :: rest)).length ≤
          (P i).length * (rectCoverProd P rest).length := by
        dsimp only [rectCoverProd]
        refine length_flatMap_le _ _ _ fun r _ => ?_
        simp
      calc (rectCoverProd P (i :: rest)).length
          ≤ (P i).length * (rectCoverProd P rest).length := hfm
        _ ≤ 2 ^ k * 2 ^ (rest.length * k) := Nat.mul_le_mul hi ih
        _ = 2 ^ (k + rest.length * k) := (Nat.pow_add 2 k (rest.length * k)).symm
        _ = 2 ^ ((i :: rest).length * k) := by
            congr 1; simp [List.length_cons, Nat.add_mul, Nat.add_comm]

/-- Soundness of `rectCoverProd`: any `(x, y)` inside `r ∈ rectCoverProd P δ` lies in a
rectangle of `P i` for every `i ∈ δ`. -/
theorem rectCoverProd_mem_imp {X Y : Type} {m : Nat} (P : Fin m → List (BoolRect X Y)) :
    ∀ (δ : List (Fin m)) (r : BoolRect X Y), r ∈ rectCoverProd P δ →
      ∀ x y, r.mem x y = true → ∀ i ∈ δ, ∃ ri ∈ P i, ri.mem x y = true
  | [], r, hr, x, y, hm, i, hi => by cases hi
  | j :: rest, r, hr, x, y, hm, i, hi => by
      dsimp only [rectCoverProd] at hr
      obtain ⟨rj, hrj, hr_in⟩ := List.mem_flatMap.mp hr
      obtain ⟨rRest, hrRest, rfl⟩ := List.mem_map.mp hr_in
      rw [rectInter_mem, Bool.and_eq_true] at hm
      rcases List.mem_cons.mp hi with rfl | hi_rest
      · exact ⟨rj, hrj, hm.1⟩
      · exact rectCoverProd_mem_imp P rest rRest hrRest x y hm.2 i hi_rest

/-- Coverage of `rectCoverProd`: if `(x, y)` lies in some `ri ∈ P i` for each `i ∈ δ`, then it
lies in some `r ∈ rectCoverProd P δ`. -/
theorem rectCoverProd_covers {X Y : Type} {m : Nat} (P : Fin m → List (BoolRect X Y)) :
    ∀ (δ : List (Fin m)) (x : X) (y : Y),
      (∀ i ∈ δ, ∃ ri ∈ P i, ri.mem x y = true) →
      ∃ r ∈ rectCoverProd P δ, r.mem x y = true
  | [], _, _, _ => ⟨rectTop, List.mem_cons_self, rfl⟩
  | j :: rest, x, y, h => by
      obtain ⟨rj, hrj, hmj⟩ := h j List.mem_cons_self
      obtain ⟨rRest, hrRest, hmRest⟩ :=
        rectCoverProd_covers P rest x y fun i hi => h i (List.mem_cons_of_mem _ hi)
      refine ⟨rectInter rj rRest, ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨rj, hrj, List.mem_map.mpr ⟨rRest, hrRest, rfl⟩⟩
      · rw [rectInter_mem, hmj, hmRest]; rfl

/-- Extracting the first-factor witness from an indexed entry of `L₁.flatMap (L₂.map rectInter)`.
-/
private theorem flatMap_rectInter_first {X Y : Type} (L₂ : List (BoolRect X Y)) :
    ∀ (L₁ : List (BoolRect X Y)) (idx : Nat)
      (hidx : idx < (L₁.flatMap fun r₁ => L₂.map fun r₂ => rectInter r₁ r₂).length),
      ∃ (a : Nat) (ha : a < L₁.length), ∀ x y,
        let fm := L₁.flatMap fun r₁ => L₂.map fun r₂ => rectInter r₁ r₂
        (fm[idx]'(by simpa [fm] using hidx)).mem x y = true →
        (L₁[a]'ha).mem x y = true
  | [], idx, hidx => by simp at hidx
  | r₁ :: rest, idx, hidx => by
      rw [List.flatMap_cons] at hidx
      by_cases hlt : idx < (L₂.map fun r₂ => rectInter r₁ r₂).length
      · refine ⟨0, Nat.zero_lt_succ _, fun x y hm => ?_⟩
        simp only [List.flatMap_cons] at hm
        rw [List.getElem_append_left hlt, List.getElem_map, rectInter_mem,
          Bool.and_eq_true] at hm
        exact hm.1
      · have hge : (L₂.map fun r₂ => rectInter r₁ r₂).length ≤ idx := by omega
        have hlt2 : idx - (L₂.map fun r₂ => rectInter r₁ r₂).length <
            (rest.flatMap fun r₁ => L₂.map fun r₂ => rectInter r₁ r₂).length := by
          rw [List.length_append] at hidx
          omega
        obtain ⟨a, ha, hmem⟩ := flatMap_rectInter_first L₂ rest
          (idx - (L₂.map fun r₂ => rectInter r₁ r₂).length) hlt2
        refine ⟨a + 1, Nat.succ_lt_succ ha, fun x y hm => ?_⟩
        simp only [List.flatMap_cons] at hm
        rw [List.getElem_append_right hge] at hm
        exact hmem x y hm

/-- Pairwise disjointness is preserved by the Cartesian `flatMap` rectangle product. -/
private theorem pairwiseDisjoint_flatMap_rectInter {X Y : Type} (L₂ : List (BoolRect X Y)) :
    ∀ (L₁ : List (BoolRect X Y)),
      PairwiseDisjointRects L₁ → PairwiseDisjointRects L₂ →
      PairwiseDisjointRects (L₁.flatMap fun r₁ => L₂.map fun r₂ => rectInter r₁ r₂)
  | [], _, _ => fun i _ hi => by simp at hi
  | r₁ :: rest, h1, h2 => by
      have h1_tail : PairwiseDisjointRects rest := fun a b ha hb hab x y hm =>
        h1 (a + 1) (b + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb) (by omega) x y hm
      have ih := pairwiseDisjoint_flatMap_rectInter L₂ rest h1_tail h2
      intro i j hi hj hij x y hmi
      let head := L₂.map fun r₂ => rectInter r₁ r₂
      let tail := rest.flatMap fun r₁' => L₂.map fun r₂ => rectInter r₁' r₂
      have hfm : (r₁ :: rest).flatMap (fun r₁ => L₂.map fun r₂ => rectInter r₁ r₂) =
          head ++ tail := List.flatMap_cons
      simp only [hfm] at hi hj hmi ⊢
      by_cases hi_h : i < head.length <;> by_cases hj_h : j < head.length
      · rw [List.getElem_append_left hi_h] at hmi
        rw [List.getElem_append_left hj_h]
        have hi2 : i < L₂.length := by simpa [head] using hi_h
        have hj2 : j < L₂.length := by simpa [head] using hj_h
        simp only [head, List.getElem_map, rectInter_mem] at hmi ⊢
        by_contra hmt
        have hmt' : r₁.mem x y = true ∧ (L₂[j]'hj2).mem x y = true := by
          simpa using hmt
        have hf := h2 i j hi2 hj2 hij x y (Bool.and_eq_true_iff.mp hmi).2
        rw [hmt'.2] at hf
        cases hf
      · have hj_ge : head.length ≤ j := by omega
        have hj_t : j - head.length < tail.length := by
          rw [List.length_append] at hj; omega
        rw [List.getElem_append_left hi_h] at hmi
        rw [List.getElem_append_right hj_ge]
        simp only [head, List.getElem_map, rectInter_mem] at hmi
        obtain ⟨a, ha, ha_mem⟩ := flatMap_rectInter_first L₂ rest (j - head.length) hj_t
        have hdisj := h1 0 (a + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ ha) (by omega)
          x y (Bool.and_eq_true_iff.mp hmi).1
        by_contra hmt
        have hmt' : (tail[j - head.length]'hj_t).mem x y = true := by
          cases hval : (tail[j - head.length]'hj_t).mem x y <;> simp [hval] at hmt ⊢
        have hrest_mem := ha_mem x y hmt'
        let Lcons := r₁ :: rest
        have heq_rest : Lcons[a + 1]'(Nat.succ_lt_succ ha) = rest[a]'ha := rfl
        rw [heq_rest, hrest_mem] at hdisj
        cases hdisj
      · have hi_ge : head.length ≤ i := by omega
        have hi_t : i - head.length < tail.length := by
          rw [List.length_append] at hi; omega
        rw [List.getElem_append_right hi_ge] at hmi
        rw [List.getElem_append_left hj_h]
        simp only [head, List.getElem_map, rectInter_mem]
        obtain ⟨a, ha, ha_mem⟩ := flatMap_rectInter_first L₂ rest (i - head.length) hi_t
        have hrest_mem := ha_mem x y hmi
        have hdisj := h1 (a + 1) 0 (Nat.succ_lt_succ ha) (Nat.zero_lt_succ _) (by omega) x y
          hrest_mem
        by_contra hmt
        have hmt' : r₁.mem x y = true ∧ (L₂[j]'(by simpa [head] using hj_h)).mem x y = true := by
          simpa using hmt
        let Lcons := r₁ :: rest
        have heq_0 : Lcons[0]'(Nat.zero_lt_succ _) = r₁ := rfl
        rw [heq_0, hmt'.1] at hdisj
        cases hdisj
      · have hi_ge : head.length ≤ i := by omega
        have hj_ge : head.length ≤ j := by omega
        have hi_t : i - head.length < tail.length := by
          rw [List.length_append] at hi; omega
        have hj_t : j - head.length < tail.length := by
          rw [List.length_append] at hj; omega
        rw [List.getElem_append_right hi_ge] at hmi
        rw [List.getElem_append_right hj_ge]
        exact ih (i - head.length) (j - head.length) hi_t hj_t (by omega) x y hmi

/-- Pairwise disjointness of `rectCoverProd P δ` whenever each `P i` is pairwise disjoint. -/
theorem rectCoverProd_pairwiseDisjoint {X Y : Type} {m : Nat} (P : Fin m → List (BoolRect X Y))
    (hP : ∀ i, PairwiseDisjointRects (P i)) :
    ∀ δ : List (Fin m), PairwiseDisjointRects (rectCoverProd P δ)
  | [] => fun i j hi hj hij _ _ _ => by
      simp only [rectCoverProd, List.length_singleton] at hi hj
      omega
  | i :: rest =>
      pairwiseDisjoint_flatMap_rectInter (rectCoverProd P rest) (P i) (hP i)
        (rectCoverProd_pairwiseDisjoint P hP rest)

/-! ## Section 2: Constructive `Psi` Protocol (`psiAux`, `O((k + 1)^2 (ℓ + 1)^5)`) -/

/-- Upper bound on the number of bits per iteration and iterations per `(s, σ, t)` epoch of `Psi`.
-/
def psiPiStepBound (k ℓ : Nat) : Nat :=
  25 * (k + 1) * (ℓ + 1)

/-- Lexicographic fuel budget for `Psi` collapsing `(sRem, sigRem, tRem, piRem)` into a single
natural number. -/
def psiBudget (k ℓ sRem sigRem tRem piRem : Nat) : Nat :=
  let B_pi := psiPiStepBound k ℓ
  let B_t := ℓ + 25
  let B_sig := ℓ
  (((sRem * (B_sig + 1) + sigRem) * (B_t + 1) + tRem) * (B_pi + 1) + piRem)

/-- Initial fuel sufficient for `Psi` across all four nested epochs. -/
def psiFuel (k ℓ : Nat) : Nat :=
  (ℓ + 1) * (ℓ + 1) * (ℓ + 26) * (psiPiStepBound k ℓ + 1)

/-- Total deterministic communication bound for `Psi` and `Corollary 1`:
`19000 * (k + 1) ^ 2 * (ℓ + 1) ^ 5` (`O((k + 1) ^ 2 (ℓ + 1) ^ 5)`). -/
def psiCostBound (k ℓ : Nat) : Nat :=
  19000 * (k + 1) ^ 2 * (ℓ + 1) ^ 5

/-- Total deterministic communication bound for `Theorem 1` (`Xi`):
`38000 * (k + 1) ^ 2 * (ℓ + 1) ^ 6` (`O((k + 1) ^ 2 (ℓ + 1) ^ 6)`). -/
def xiCostBound (k ℓ : Nat) : Nat :=
  38000 * (k + 1) ^ 2 * (ℓ + 1) ^ 6

/-- `psiBudget k ℓ ℓ ℓ (ℓ + 25) (psiPiStepBound k ℓ) < psiFuel k ℓ`. -/
theorem psiBudget_max_lt_psiFuel (k ℓ : Nat) :
    psiBudget k ℓ ℓ ℓ (ℓ + 25) (psiPiStepBound k ℓ) < psiFuel k ℓ := by
  dsimp only [psiBudget, psiFuel]
  nlinarith

/-- Product arithmetic bound showing `psiFuel k ℓ * (psiPiStepBound k ℓ + 3) ≤ psiCostBound k ℓ`.
-/
theorem psiFuel_mul_step_le_costBound (k ℓ : Nat) :
    psiFuel k ℓ * (psiPiStepBound k ℓ + 3) ≤ psiCostBound k ℓ := by
  dsimp only [psiFuel, psiPiStepBound, psiCostBound]
  have h1 : ℓ + 26 ≤ 26 * (ℓ + 1) := by omega
  have h2 : 25 * (k + 1) * (ℓ + 1) + 1 ≤ 26 * (k + 1) * (ℓ + 1) := by nlinarith
  have h3 : 25 * (k + 1) * (ℓ + 1) + 3 ≤ 28 * (k + 1) * (ℓ + 1) := by nlinarith
  calc (ℓ + 1) * (ℓ + 1) * (ℓ + 26) * (25 * (k + 1) * (ℓ + 1) + 1) *
        (25 * (k + 1) * (ℓ + 1) + 3)
      ≤ (ℓ + 1) * (ℓ + 1) * (26 * (ℓ + 1)) * (26 * (k + 1) * (ℓ + 1)) *
          (28 * (k + 1) * (ℓ + 1)) := by
        gcongr
    _ = 18928 * (k + 1) ^ 2 * (ℓ + 1) ^ 5 := by ring
    _ ≤ 19000 * (k + 1) ^ 2 * (ℓ + 1) ^ 5 := by gcongr; decide

/-- Maximum pattern cardinality over `Γ`. -/
def maxPatCard {m : Nat} (Γ : Finset (Finset (Fin m))) : Nat :=
  Γ.sup Finset.card

/-- Subset of patterns in `Γ` of size at least `⌈s / 2⌉ = (s + 1) / 2`. -/
def heavyPatSet {m : Nat} (Γ : Finset (Finset (Fin m))) (s : Nat) :
    Finset (Finset (Fin m)) :=
  Γ.filter fun γ => (s + 1) / 2 ≤ γ.card

/-- Number of heavy patterns in `Γ` disjoint from `σ`. -/
def missHeavyCount {m : Nat} (Γ : Finset (Finset (Fin m))) (s : Nat) (σ : Finset (Fin m)) :
    Nat :=
  ((heavyPatSet Γ s).filter fun γ => Disjoint γ σ).card

/-- Maximum intersection size `t_j = max_{γ ∈ Γ} |γ ∩ σ|`. -/
def computeMaxInter {m : Nat} (Γ : Finset (Finset (Fin m))) (σ : Finset (Fin m)) : Nat :=
  Γ.sup fun γ => (γ ∩ σ).card

/-- Restricted `t`-size intersection family `Δ_j`. -/
def computeDelta {m : Nat} (Γ : Finset (Finset (Fin m))) (σ : Finset (Fin m)) (t : Nat) :
    Finset (Finset (Fin m)) :=
  (Γ.image fun γ => γ ∩ σ).filter fun δ => δ.card = t

/-- Noncomputable deterministic selector invoking Repaired `Claim 1` for `t = (s + 1) / 2`. -/
noncomputable def pickSigma {m : Nat} (s : Nat) (Γ : Finset (Finset (Fin m))) :
    Finset (Fin m) :=
  let t := (s + 1) / 2
  if h : 1 ≤ t ∧ ∀ γ ∈ Γ, γ.card ≤ 2 * t then
    Classical.choose (gavinsky23_repaired_claim1_hitting_set h.1 Γ h.2)
  else ∅

/-- Specification of `pickSigma`: when `1 ≤ s` and `∀ γ ∈ Γ, γ.card ≤ s`, `pickSigma s Γ`
intersects every `γ ∈ Γ` in at most `24 + Nat.clog 2 (Γ.card + 1)` elements and hits at least
half of `heavyPatSet Γ s`. -/
theorem pickSigma_spec {m : Nat} {s : Nat} {Γ : Finset (Finset (Fin m))}
    (hs : 1 ≤ s) (hle : ∀ γ ∈ Γ, γ.card ≤ s) :
    (∀ γ ∈ Γ, (γ ∩ pickSigma s Γ).card ≤ 24 + Nat.clog 2 (Γ.card + 1)) ∧
    (heavyPatSet Γ s).card ≤
      2 * ((heavyPatSet Γ s).filter fun γ => (γ ∩ pickSigma s Γ).Nonempty).card := by
  let t := (s + 1) / 2
  have ht : 1 ≤ t := by dsimp only [t]; omega
  have hle2t : ∀ γ ∈ Γ, γ.card ≤ 2 * t := fun γ hγ => by
    have := hle γ hγ
    dsimp only [t]
    omega
  have hc : 1 ≤ t ∧ ∀ γ ∈ Γ, γ.card ≤ 2 * t := ⟨ht, hle2t⟩
  have hclaim := Classical.choose_spec (gavinsky23_repaired_claim1_hitting_set hc.1 Γ hc.2)
  have hσ : pickSigma s Γ =
      Classical.choose (gavinsky23_repaired_claim1_hitting_set hc.1 Γ hc.2) := by
    dsimp only [pickSigma]
    split_ifs with h
    · rfl
    · exact absurd hc h
  refine ⟨fun γ hγ => by rw [hσ]; exact hclaim.1 γ hγ, ?_⟩
  have hcard_eq :
      ((heavyPatSet Γ s).filter fun γ => (γ ∩ pickSigma s Γ).Nonempty).card =
      (Γ.filter fun γ => t ≤ γ.card ∧
        (γ ∩ Classical.choose (gavinsky23_repaired_claim1_hitting_set hc.1 Γ hc.2)).Nonempty).card := by
    congr 1
    ext γ
    simp only [Finset.mem_filter, heavyPatSet, t, hσ, and_assoc]
  rw [hcard_eq]
  exact hclaim.2

/-- Build `Π_j` (`Step 5`) as tagged nonempty rectangle intersections `(δ, idx, r')`,
explicitly filtering out empty rectangles (`Π_j \ {∅}`). -/
noncomputable def buildPi {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {m : Nat} (P : Fin m → List (BoolRect X Y)) (A : Finset X) (B : Finset Y)
    (Δ : Finset (Finset (Fin m))) : List (Finset (Fin m) × Nat × BoolRect X Y) :=
  (Δ.toList.flatMap fun δ =>
    let rs := rectCoverProd P (δ.sort (· ≤ ·))
    (List.finRange rs.length).map fun idx =>
      (δ, idx.val, rectInter (rectOfFinset A B) (rs[idx]'idx.isLt))).filter fun e =>
    decide (∃ x ∈ A, ∃ y ∈ B, e.2.2.mem x y = true)

/-- Alice-side row-disjointness predicate defining `Π_j^A`. -/
noncomputable def isPiA {X Y : Type} [Fintype X] {m : Nat}
    (piList : List (Finset (Fin m) × Nat × BoolRect X Y))
    (e : Finset (Fin m) × Nat × BoolRect X Y) : Bool :=
  decide (piList.length ≤ 2 * (piList.filter fun e' =>
    decide (∀ x : X, !(e.2.2.A x && e'.2.2.A x))).length + 1)

/-- Bob-side column-disjointness predicate defining `Π_j^B`. -/
noncomputable def isPiB {X Y : Type} [Fintype Y] {m : Nat}
    (piList : List (Finset (Fin m) × Nat × BoolRect X Y))
    (e : Finset (Fin m) × Nat × BoolRect X Y) : Bool :=
  decide (piList.length ≤ 2 * (piList.filter fun e' =>
    decide (∀ y : Y, !(e.2.2.B y && e'.2.2.B y))).length + 1)

/-- Pick a canonical witness `i ∈ δ` when `δ` is nonempty, defaulting to `⟨0, _⟩`. -/
noncomputable def pickWitness {m : Nat} (hm : 0 < m) (δ : Finset (Fin m)) : Fin m :=
  if h : δ.Nonempty then δ.min' h else ⟨0, hm⟩

-- One-round helper protocol for `Psi` parameterized by continuation `cont`.
private noncomputable def psiRoundProto {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : Nat} (hm : 0 < m) (k ℓ : Nat)
    (cont : Finset X → Finset Y → Nat → Finset (Fin m) → DetCommProtocol X Y (Option (Fin m)))
    (A : Finset X) (B : Finset Y) (sCur : Nat) (σCur : Finset (Fin m))
    (piList : List (Finset (Fin m) × Nat × BoolRect X Y)) :
    DetCommProtocol X Y (Option (Fin m)) :=
  let bUsed := min (Nat.clog 2 piList.length) (psiPiStepBound k ℓ)
  let aliceFind : X → Option Nat := fun x =>
    piList.findIdx? fun e => isPiA piList e && e.2.2.A x
  let bobFind : Y → Option Nat := fun y =>
    piList.findIdx? fun e => isPiB piList e && e.2.2.B y
  .alice (fun x => (aliceFind x).isSome)
    (.bob (fun y => (bobFind y).isSome)
      (cont
        (A.filter fun x' => !(piList.any fun e => isPiA piList e && e.2.2.A x'))
        (B.filter fun y' => !(piList.any fun e => isPiB piList e && e.2.2.B y'))
        sCur σCur)
      (sendFinBob bUsed
        (fun y => ⟨if h : (bobFind y).getD 0 < 2 ^ bUsed then (bobFind y).getD 0 else 0,
          by split_ifs with h; exact h; exact Nat.one_le_two_pow⟩)
        (fun idx =>
          if h : idx.val < piList.length then
            let e := piList[idx.val]'h
            .alice (fun x => e.2.2.A x)
              (cont
                (A.filter fun x' => !e.2.2.A x')
                (B.filter fun y' => e.2.2.B y')
                sCur σCur)
              (.leaf (some (pickWitness hm e.1)))
          else .leaf none)))
    (sendFinAlice bUsed
      (fun x => ⟨if h : (aliceFind x).getD 0 < 2 ^ bUsed then (aliceFind x).getD 0 else 0,
        by split_ifs with h; exact h; exact Nat.one_le_two_pow⟩)
      (fun idx =>
        if h : idx.val < piList.length then
          let e := piList[idx.val]'h
          .bob (fun y => e.2.2.B y)
            (cont
              (A.filter fun x' => e.2.2.A x')
              (B.filter fun y' => !e.2.2.B y')
              sCur σCur)
            (.leaf (some (pickWitness hm e.1)))
        else .leaf none))

/-- Communication cost bound for `psiRoundProto`. -/
private theorem psiRoundProto_ccCost_le {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : Nat} (hm : 0 < m) (k ℓ B : Nat)
    (cont : Finset X → Finset Y → Nat → Finset (Fin m) → DetCommProtocol X Y (Option (Fin m)))
    (hcont : ∀ A' B' s' σ', (cont A' B' s' σ').ccCost ≤ B)
    (A : Finset X) (Bset : Finset Y) (sCur : Nat) (σCur : Finset (Fin m))
    (piList : List (Finset (Fin m) × Nat × BoolRect X Y)) :
    (psiRoundProto hm k ℓ cont A Bset sCur σCur piList).ccCost ≤ B + psiPiStepBound k ℓ + 3 := by
  dsimp only [psiRoundProto, DetCommProtocol.ccCost]
  refine Nat.add_le_add_right (max_le ?_ ?_) 1
  · refine Nat.add_le_add_right (max_le (le_trans (hcont _ _ _ _) (by omega)) ?_) 1
    refine le_trans (sendFinBob_ccCost_le (B + 1) _ _ _ fun idx => ?_) ?_
    · split_ifs
      · dsimp only [DetCommProtocol.ccCost]
        exact Nat.add_le_add_right (max_le (hcont _ _ _ _) (Nat.zero_le _)) 1
      · simp [DetCommProtocol.ccCost]
    · have hmin := Nat.min_le_right (Nat.clog 2 piList.length) (psiPiStepBound k ℓ)
      omega
  · refine le_trans (sendFinAlice_ccCost_le (B + 1) _ _ _ fun idx => ?_) ?_
    · split_ifs
      · dsimp only [DetCommProtocol.ccCost]
        exact Nat.add_le_add_right (max_le (hcont _ _ _ _) (Nat.zero_le _)) 1
      · simp [DetCommProtocol.ccCost]
    · have hmin := Nat.min_le_right (Nat.clog 2 piList.length) (psiPiStepBound k ℓ)
      omega

/-- Constructive `Psi` protocol tree (`DetCommProtocol X Y (Option (Fin m))`) with bounded
pointer width `min (Nat.clog 2 piList.length) (psiPiStepBound k ℓ)`. -/
noncomputable def psiAux {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {m : Nat} (hm : 0 < m) (fs : Fin m → X → Y → Bool) (P : Fin m → List (BoolRect X Y))
    (k ℓ : Nat) :
    Nat → Finset X → Finset Y → Nat → Finset (Fin m) → DetCommProtocol X Y (Option (Fin m))
  | 0, _, _, _, _ => .leaf none
  | fuel + 1, A, B, sPrev, σPrev =>
      let Γ := disjPatternFamilyOn A B fs
      if Γ = ∅ ∨ Γ = {∅} then .leaf none
      else
        let sCur :=
          if (∀ γ ∈ Γ, Disjoint γ σPrev) ∧ ¬(heavyPatSet Γ sPrev).Nonempty then
            maxPatCard Γ
          else sPrev
        let σCur :=
          if ∀ γ ∈ Γ, Disjoint γ σPrev then pickSigma sCur Γ else σPrev
        let tCur := computeMaxInter Γ σCur
        let Δ := computeDelta Γ σCur tCur
        let piList := buildPi P A B Δ
        psiRoundProto hm k ℓ (psiAux hm fs P k ℓ fuel) A B sCur σCur piList

/-- Single-step unfolding equality for `psiAux` keeping `psiRoundProto` intact. -/
private theorem psiAux_succ_eq {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : Nat} (hm : 0 < m)
    (fs : Fin m → X → Y → Bool) (P : Fin m → List (BoolRect X Y))
    (k ℓ fuel : Nat) (A : Finset X) (B : Finset Y) (sPrev : Nat) (σPrev : Finset (Fin m)) :
    psiAux hm fs P k ℓ (fuel + 1) A B sPrev σPrev =
      let Γ := disjPatternFamilyOn A B fs
      if Γ = ∅ ∨ Γ = {∅} then .leaf none
      else
        let sCur :=
          if (∀ γ ∈ Γ, Disjoint γ σPrev) ∧ ¬(heavyPatSet Γ sPrev).Nonempty then
            maxPatCard Γ
          else sPrev
        let σCur :=
          if ∀ γ ∈ Γ, Disjoint γ σPrev then pickSigma sCur Γ else σPrev
        let tCur := computeMaxInter Γ σCur
        let Δ := computeDelta Γ σCur tCur
        let piList := buildPi P A B Δ
        psiRoundProto hm k ℓ (psiAux hm fs P k ℓ fuel) A B sCur σCur piList := rfl

/-- Communication cost bound for `psiAux` by simple induction on `fuel`. -/
theorem psiAux_ccCost_le {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {m : Nat} (hm : 0 < m) (fs : Fin m → X → Y → Bool) (P : Fin m → List (BoolRect X Y))
    (k ℓ : Nat) :
    ∀ (fuel : Nat) (A : Finset X) (B : Finset Y) (sPrev : Nat) (σPrev : Finset (Fin m)),
      (psiAux hm fs P k ℓ fuel A B sPrev σPrev).ccCost ≤ fuel * (psiPiStepBound k ℓ + 3)
  | 0, _, _, _, _ => by simp [psiAux, DetCommProtocol.ccCost]
  | fuel + 1, A, B, sPrev, σPrev => by
      rw [psiAux_succ_eq]
      dsimp only
      by_cases hhalt : disjPatternFamilyOn A B fs = ∅ ∨ disjPatternFamilyOn A B fs = {∅}
      · simp only [hhalt, ↓reduceIte, DetCommProtocol.ccCost]
        omega
      · simp only [hhalt, ↓reduceIte]
        refine le_trans (psiRoundProto_ccCost_le hm k ℓ (fuel * (psiPiStepBound k ℓ + 3))
          (psiAux hm fs P k ℓ fuel) (psiAux_ccCost_le hm fs P k ℓ fuel) A B _ _ _) ?_
        rw [Nat.succ_mul]
        omega

/-! ## Section 3: Invariants, `Π_j` Shrinkage, and `Psi` Correctness -/

/-- Helper lemma: `findIdx?` returning `none` means every list element fails the predicate. -/
private theorem findIdx_none_forall {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.findIdx? p = none → ∀ a ∈ l, p a = false
  | [], _, _, ha => False.elim (List.not_mem_nil ha)
  | a :: as, h, b, hb => by
      dsimp only [List.findIdx?, List.findIdx?.go] at h
      have hgo : ∀ (l : List α) (i : Nat), List.findIdx?.go p l i = none →
          ∀ c ∈ l, p c = false := by
        intro l
        induction l with
        | nil => intro _ _ _ hc; cases hc
        | cons x xs ih =>
            intro i hx c hc
            dsimp only [List.findIdx?.go] at hx
            cases hpx : p x with
            | true => simp [hpx] at hx
            | false =>
                simp only [hpx, Bool.false_eq_true, ↓reduceIte] at hx
                rcases List.mem_cons.mp hc with rfl | hcs
                · exact hpx
                · exact ih (i + 1) hx c hcs
      exact hgo (a :: as) 0 h b hb

/-- Helper lemma: `findIdx?` returning `some idx` locates an element satisfying `p`. -/
private theorem findIdx_some_get {α : Type} (p : α → Bool) (l : List α) {idx : Nat}
    (h : l.findIdx? p = some idx) : ∃ hlt : idx < l.length, p (l[idx]'hlt) = true := by
  have hgo : ∀ (xs : List α) (off : Nat) {res : Nat},
      List.findIdx?.go p xs off = some res →
      ∃ (j : Nat) (hj : j < xs.length), res = off + j ∧ p (xs[j]'hj) = true := by
    intro xs
    induction xs with
    | nil => intro off res hr; simp [List.findIdx?.go] at hr
    | cons x xs ih =>
        intro off res hr
        dsimp only [List.findIdx?.go] at hr
        cases hpx : p x with
        | true =>
            simp only [hpx, ↓reduceIte, Option.some.injEq] at hr
            exact ⟨0, Nat.zero_lt_succ _, hr.symm, hpx⟩
        | false =>
            simp only [hpx, Bool.false_eq_true, ↓reduceIte] at hr
            obtain ⟨j, hj, rfl, hpj⟩ := ih (off + 1) hr
            exact ⟨j + 1, Nat.succ_lt_succ hj, by omega, hpj⟩
  obtain ⟨j, hj, rfl, hpj⟩ := hgo l 0 h
  simpa using ⟨hj, hpj⟩

/-- Elementary list filter counting lemma avoiding index `idx`. -/
private theorem list_filter_two_cover {α : Type} (L : List α) (p q : α → Bool) :
    ∀ idx : Nat,
      (∀ j (hj : j < L.length), j ≠ idx → p (L[j]'hj) = true ∨ q (L[j]'hj) = true) →
      L.length - 1 ≤ (L.filter p).length + (L.filter q).length := by
  induction L with
  | nil => intro _ _; simp
  | cons a as ih =>
      intro idx hcov
      cases idx with
      | zero =>
          have hall : ∀ b ∈ as, p b = true ∨ q b = true := by
            intro b hb
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
            exact hcov (j + 1) (Nat.succ_lt_succ hj) (by omega)
          have hsub : as.length ≤ (as.filter p).length + (as.filter q).length := by
            clear ih hcov
            induction as with
            | nil => simp
            | cons c cs ihc =>
                have ih' := ihc fun b hb => hall b (List.mem_cons_of_mem _ hb)
                rcases hall c List.mem_cons_self with hp | hq
                · simp only [List.filter_cons, hp, ↓reduceIte, List.length_cons]
                  cases q c <;> simp <;> omega
                · simp only [List.filter_cons, hq, ↓reduceIte, List.length_cons]
                  cases p c <;> simp <;> omega
          rw [List.filter_cons, List.filter_cons]
          simp only [List.length_cons, Nat.add_sub_cancel]
          cases p a <;> cases q a <;> simp <;> omega
      | succ idx' =>
          have ih' := ih idx' fun j hj hne =>
            hcov (j + 1) (Nat.succ_lt_succ hj) (by omega)
          have ha : p a = true ∨ q a = true := hcov 0 (Nat.zero_lt_succ _) (by omega)
          rw [List.filter_cons, List.filter_cons]
          simp only [List.length_cons] at ih' ⊢
          rcases ha with hp | hq
          · simp only [hp, ↓reduceIte, List.length_cons]
            cases q a <;> simp <;> omega
          · simp only [hq, ↓reduceIte, List.length_cons]
            cases p a <;> simp <;> omega

/-- Helper `Nodup` lemma for `(e.1, e.2.1)` keys across blocks of `L`. -/
private theorem flatMap_block_nodup_key {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : Nat} (P : Fin m → List (BoolRect X Y))
    (A : Finset X) (B : Finset Y) :
    ∀ (L : List (Finset (Fin m))), L.Nodup →
      ((L.flatMap fun δ =>
        let rs := rectCoverProd P (δ.sort (· ≤ ·))
        (List.finRange rs.length).map fun idx =>
          (δ, idx.val, rectInter (rectOfFinset A B) (rs[idx]'idx.isLt))).map
        fun e => (e.1, e.2.1)).Nodup
  | [], _ => by simp
  | δ :: rest, hnd => by
      obtain ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
      rw [List.flatMap_cons, List.map_append, List.nodup_append]
      refine ⟨?_, flatMap_block_nodup_key P A B rest hrest, ?_⟩
      · rw [List.map_map]
        refine List.Nodup.map ?_ (List.nodup_finRange _)
        intro a b hab
        exact Fin.ext (congrArg Prod.snd hab)
      · intro p hp1 p' hp2 heq
        subst heq
        obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨e₂, he₂, hkey⟩ := List.mem_map.mp hp2
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp he₁
        obtain ⟨δ', hδ', he₂'⟩ := List.mem_flatMap.mp he₂
        obtain ⟨idx', _, rfl⟩ := List.mem_map.mp he₂'
        have hδ_eq : δ' = δ := congrArg Prod.fst hkey
        subst hδ_eq
        exact hnot hδ'

/-- `Nodup` of `(e.1, e.2.1)` pairs inside `buildPi`. -/
private theorem buildPi_nodup_key {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : Nat} (P : Fin m → List (BoolRect X Y))
    (A : Finset X) (B : Finset Y) (Δ : Finset (Finset (Fin m))) :
    ((buildPi P A B Δ).map fun e => (e.1, e.2.1)).Nodup := by
  have hraw := flatMap_block_nodup_key P A B Δ.toList (Finset.nodup_toList Δ)
  dsimp only [buildPi]
  exact (List.filter_sublist.map
    (fun e : Finset (Fin m) × Nat × BoolRect X Y => (e.1, e.2.1))).nodup hraw

/-- Every element in `buildPi P A B Δ` comes from some `δ ∈ Δ`, is nonempty on `A × B`,
and satisfies `fs i x y = true` for all `i ∈ δ` whenever `P i` is valid for `fs i`. -/
private theorem buildPi_mem_props {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : Nat} {fs : Fin m → X → Y → Bool}
    (P : ∀ i : Fin m, UnambigRectPartition (fs i) true)
    (A : Finset X) (B : Finset Y) (Δ : Finset (Finset (Fin m)))
    {e : Finset (Fin m) × Nat × BoolRect X Y}
    (he : e ∈ buildPi (fun i => (P i).rects) A B Δ) :
    e.1 ∈ Δ ∧
    (∃ x ∈ A, ∃ y ∈ B, e.2.2.mem x y = true) ∧
    (∀ x y, e.2.2.mem x y = true → x ∈ A ∧ y ∈ B ∧ ∀ i ∈ e.1, fs i x y = true) := by
  dsimp only [buildPi] at he
  obtain ⟨he_raw, he_ne⟩ := List.mem_filter.mp he
  obtain ⟨δ, hδ_list, he_block⟩ := List.mem_flatMap.mp he_raw
  obtain ⟨idx, _, rfl⟩ := List.mem_map.mp he_block
  have hδ : δ ∈ Δ := Finset.mem_toList.mp hδ_list
  have hne : ∃ x ∈ A, ∃ y ∈ B,
      let rs := rectCoverProd (fun i => (P i).rects) (δ.sort (· ≤ ·))
      (rectInter (rectOfFinset A B) (rs[idx]'idx.isLt)).mem x y = true := by
    simpa using he_ne
  refine ⟨hδ, hne, fun x y hm => ?_⟩
  rw [rectInter_mem, Bool.and_eq_true, rectOfFinset_mem] at hm
  refine ⟨hm.1.1, hm.1.2, fun i hi => ?_⟩
  have hi_sort : i ∈ δ.sort (· ≤ ·) := (Finset.mem_sort _).mpr hi
  have hmem_rcp := List.getElem_mem idx.isLt
  obtain ⟨ri, hri, hrim⟩ :=
    rectCoverProd_mem_imp (fun i => (P i).rects) (δ.sort (· ≤ ·)) _ hmem_rcp x y hm.2 i hi_sort
  exact (P i).mono ri hri x y hrim

/-- Any point `(x, y)` belonging to `buildPi` entries `(δ₁, c₁, r₁)` and `(δ₂, c₂, r₂)` under
matching `t = computeMaxInter Γ σ` must have `(δ₁, c₁) = (δ₂, c₂)`. -/
private theorem buildPi_key_unique_at_point {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : Nat} {fs : Fin m → X → Y → Bool}
    (P : ∀ i : Fin m, UnambigRectPartition (fs i) true)
    (A₁ A₂ : Finset X) (B₁ B₂ : Finset Y) (σ : Finset (Fin m)) (t : Nat)
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂)
    (ht₂ : t = computeMaxInter (disjPatternFamilyOn A₂ B₂ fs) σ)
    {e₁ e₂ : Finset (Fin m) × Nat × BoolRect X Y}
    (he₁ : e₁ ∈ buildPi (fun i => (P i).rects) A₁ B₁
      (computeDelta (disjPatternFamilyOn A₁ B₁ fs) σ t))
    (he₂ : e₂ ∈ buildPi (fun i => (P i).rects) A₂ B₂
      (computeDelta (disjPatternFamilyOn A₂ B₂ fs) σ t))
    {x : X} {y : Y} (hm₁ : e₁.2.2.mem x y = true) (hm₂ : e₂.2.2.mem x y = true) :
    (e₁.1, e₁.2.1) = (e₂.1, e₂.2.1) := by
  have unpack : ∀ {A : Finset X} {B : Finset Y} {e : Finset (Fin m) × Nat × BoolRect X Y},
      e ∈ buildPi (fun i => (P i).rects) A B (computeDelta (disjPatternFamilyOn A B fs) σ t) →
      e.2.2.mem x y = true →
      ∃ hc : e.2.1 < (rectCoverProd (fun i => (P i).rects) (e.1.sort (· ≤ ·))).length,
        let rs := rectCoverProd (fun i => (P i).rects) (e.1.sort (· ≤ ·))
        (rs[e.2.1]'(by simpa [rs] using hc)).mem x y = true ∧
        e.1 ∈ computeDelta (disjPatternFamilyOn A B fs) σ t ∧
        x ∈ A ∧ y ∈ B ∧ ∀ i ∈ e.1, fs i x y = true := by
    intro A B e he hm
    dsimp only [buildPi] at he
    obtain ⟨he_raw, _⟩ := List.mem_filter.mp he
    obtain ⟨δ, hδ_list, he_block⟩ := List.mem_flatMap.mp he_raw
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp he_block
    have hδ : δ ∈ computeDelta (disjPatternFamilyOn A B fs) σ t := Finset.mem_toList.mp hδ_list
    rw [rectInter_mem, Bool.and_eq_true, rectOfFinset_mem] at hm
    refine ⟨idx.isLt, hm.2, hδ, hm.1.1, hm.1.2, fun i hi => ?_⟩
    obtain ⟨ri, hri, hrim⟩ := rectCoverProd_mem_imp (fun i => (P i).rects)
      (δ.sort (· ≤ ·)) _ (List.getElem_mem idx.isLt) x y hm.2 i ((Finset.mem_sort _).mpr hi)
    exact (P i).mono ri hri x y hrim
  obtain ⟨hc₁, hr₁, hδ₁, hx₁, hy₁, hfs₁⟩ := unpack he₁ hm₁
  obtain ⟨hc₂, hr₂, hδ₂, _, _, hfs₂⟩ := unpack he₂ hm₂
  simp only [computeDelta, Finset.mem_filter, Finset.mem_image] at hδ₁ hδ₂
  obtain ⟨⟨γ₁, _, heq₁⟩, hcard₁⟩ := hδ₁
  obtain ⟨⟨γ₂, _, heq₂⟩, hcard₂⟩ := hδ₂
  let γxy := disjPatternAt fs x y
  have hγxy : γxy ∈ disjPatternFamilyOn A₂ B₂ fs :=
    mem_disjPatternFamilyOn.mpr ⟨x, hA hx₁, y, hB hy₁, rfl⟩
  have hsub₁ : e₁.1 ⊆ γxy ∩ σ := by
    intro i hi
    have hσ : i ∈ σ := by rw [← heq₁] at hi; exact (Finset.mem_inter.mp hi).2
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfs₁ i hi⟩, hσ⟩
  have hsub₂ : e₂.1 ⊆ γxy ∩ σ := by
    intro i hi
    have hσ : i ∈ σ := by rw [← heq₂] at hi; exact (Finset.mem_inter.mp hi).2
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfs₂ i hi⟩, hσ⟩
  have hle_t : (γxy ∩ σ).card ≤ t := by
    rw [ht₂]
    exact Finset.le_sup (f := fun γ => (γ ∩ σ).card) hγxy
  have h1_eq : e₁.1 = γxy ∩ σ := Finset.eq_of_subset_of_card_le hsub₁ (by omega)
  have h2_eq : e₂.1 = γxy ∩ σ := Finset.eq_of_subset_of_card_le hsub₂ (by omega)
  have hδ_eq : e₁.1 = e₂.1 := h1_eq.trans h2_eq.symm
  refine Prod.ext hδ_eq ?_
  have hc₂' : e₂.2.1 < (rectCoverProd (fun i => (P i).rects) (e₁.1.sort (· ≤ ·))).length := by
    rw [hδ_eq]; exact hc₂
  let rs₁ := rectCoverProd (fun i => (P i).rects) (e₁.1.sort (· ≤ ·))
  have hr₂' : (rs₁[e₂.2.1]'hc₂').mem x y = true := by
    revert hc₂ hr₂
    rw [← hδ_eq]
    intro _ hr
    exact hr
  by_contra hne
  have hdisj := rectCoverProd_pairwiseDisjoint (fun i => (P i).rects)
    (fun i => (P i).disjoint) (e₁.1.sort (· ≤ ·)) e₁.2.1 e₂.2.1 hc₁ hc₂' hne x y hr₁
  dsimp only [rs₁] at hr₂'
  rw [hr₂'] at hdisj
  cases hdisj

/-- Pairwise disjointness across distinct list indices of `buildPi`. -/
private theorem buildPi_pairwiseDisjoint {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : Nat} {fs : Fin m → X → Y → Bool}
    (P : ∀ i : Fin m, UnambigRectPartition (fs i) true)
    (A : Finset X) (B : Finset Y) (σ : Finset (Fin m)) (t : Nat)
    (ht : t = computeMaxInter (disjPatternFamilyOn A B fs) σ) :
    PairwiseDisjointRects
      ((buildPi (fun i => (P i).rects) A B
        (computeDelta (disjPatternFamilyOn A B fs) σ t)).map (·.2.2)) := by
  let piList := buildPi (fun i => (P i).rects) A B (computeDelta (disjPatternFamilyOn A B fs) σ t)
  have hnd := buildPi_nodup_key (fun i => (P i).rects) A B
    (computeDelta (disjPatternFamilyOn A B fs) σ t)
  intro i j hi hj hij x y hmi
  have hi' : i < piList.length := by simpa [piList] using hi
  have hj' : j < piList.length := by simpa [piList] using hj
  by_contra hmj
  have hmj' : (piList[j]'hj').2.2.mem x y = true := by
    let mp := piList.map (·.2.2)
    have h' : (mp[j]'(by simpa [mp] using hj)).mem x y = true := Bool.eq_true_of_not_eq_false hmj
    simpa [mp] using h'
  have hmi' : (piList[i]'hi').2.2.mem x y = true := by simpa [piList] using hmi
  have hkey := buildPi_key_unique_at_point P A A B B σ t Finset.Subset.rfl Finset.Subset.rfl ht
    (List.getElem_mem hi') (List.getElem_mem hj') hmi' hmj'
  have hinj := (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨i, by simpa [piList] using hi'⟩) (a₂ := ⟨j, by simpa [piList] using hj'⟩)
    (by simpa [piList] using hkey)
  exact hij (congrArg Fin.val hinj)

/-- Every element `e ∈ Π` lies in `Π^A` or `Π^B` when `Π` is nonempty and pairwise disjoint. -/
private theorem pi_eq_piA_union_piB {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : Nat}
    (piList : List (Finset (Fin m) × Nat × BoolRect X Y))
    (hdisj : PairwiseDisjointRects (piList.map (·.2.2)))
    {e : Finset (Fin m) × Nat × BoolRect X Y} (he : e ∈ piList) :
    isPiA piList e = true ∨ isPiB piList e = true := by
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp he
  let rowDisj : (Finset (Fin m) × Nat × BoolRect X Y) → Bool := fun e' =>
    decide (∀ x : X, !((piList[idx]'hidx).2.2.A x && e'.2.2.A x))
  let colDisj : (Finset (Fin m) × Nat × BoolRect X Y) → Bool := fun e' =>
    decide (∀ y : Y, !((piList[idx]'hidx).2.2.B y && e'.2.2.B y))
  have hcov : ∀ j (hj : j < piList.length), j ≠ idx →
      rowDisj (piList[j]'hj) = true ∨ colDisj (piList[j]'hj) = true := by
    intro j hj hne
    by_cases hr : rowDisj (piList[j]'hj) = true
    · exact Or.inl hr
    · right
      simp only [rowDisj, decide_eq_true_eq, not_forall] at hr
      obtain ⟨x, hx⟩ := hr
      have hx' := Bool.and_eq_true_iff.mp (by
        cases h : ((piList[idx]'hidx).2.2.A x && (piList[j]'hj).2.2.A x) <;> simp [h] at hx ⊢)
      simp only [colDisj, decide_eq_true_eq]
      intro y
      by_contra hy
      have hy' := Bool.and_eq_true_iff.mp (by
        cases h : ((piList[idx]'hidx).2.2.B y && (piList[j]'hj).2.2.B y) <;> simp [h] at hy ⊢)
      let mp := piList.map (·.2.2)
      have hm1 : (mp[idx]'(by simp [mp, hidx])).mem x y = true := by
        simp [mp, BoolRect.mem, hx'.1, hy'.1]
      have hm2 : (mp[j]'(by simp [mp, hj])).mem x y = true := by
        simp [mp, BoolRect.mem, hx'.2, hy'.2]
      have hf := hdisj idx j (by simp [hidx]) (by simp [hj]) hne.symm x y hm1
      rw [hm2] at hf
      cases hf
  have hcnt := list_filter_two_cover piList rowDisj colDisj idx hcov
  by_cases h1 : piList.length ≤ 2 * (piList.filter rowDisj).length + 1
  · left; simp only [isPiA, rowDisj] at *; exact decide_eq_true h1
  · right
    dsimp only [isPiB]
    change decide (piList.length ≤ 2 * (piList.filter colDisj).length + 1) = true
    exact decide_eq_true (by omega)

/-- `buildPi` covers every pair `(x, y) ∈ A × B` whose intersection size with `σ` equals `t`,
and hence `buildPi` is nonempty whenever `Γ` is nonempty. -/
private theorem buildPi_nonempty_and_covers {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : Nat} {fs : Fin m → X → Y → Bool}
    (P : ∀ i : Fin m, UnambigRectPartition (fs i) true)
    (A : Finset X) (B : Finset Y) (σ : Finset (Fin m)) :
    let Γ := disjPatternFamilyOn A B fs
    let t := computeMaxInter Γ σ
    let Δ := computeDelta Γ σ t
    let piList := buildPi (fun i => (P i).rects) A B Δ
    (∀ x ∈ A, ∀ y ∈ B, (disjPatternAt fs x y ∩ σ).card = t →
      ∃ e ∈ piList, e.2.2.mem x y = true) ∧
    (Γ.Nonempty → 1 ≤ piList.length) := by
  intro Γ t Δ piList
  have hcov : ∀ x ∈ A, ∀ y ∈ B, (disjPatternAt fs x y ∩ σ).card = t →
      ∃ e ∈ piList, e.2.2.mem x y = true := by
    intro x hx y hy hc
    let δ := disjPatternAt fs x y ∩ σ
    have hδ : δ ∈ Δ := by
      simp only [Δ, computeDelta, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨disjPatternAt fs x y, mem_disjPatternFamilyOn.mpr ⟨x, hx, y, hy, rfl⟩, rfl⟩, hc⟩
    have hcov_rcp : ∀ i ∈ δ.sort (· ≤ ·), ∃ ri ∈ (P i).rects, ri.mem x y = true := by
      intro i hi
      have hii := (Finset.mem_sort _).mp hi
      have hfs : fs i x y = true := by
        simpa [disjPatternAt] using (Finset.mem_inter.mp hii).1
      exact (P i).covers x y hfs
    obtain ⟨r, hr, hrm⟩ := rectCoverProd_covers (fun i => (P i).rects) (δ.sort (· ≤ ·)) x y hcov_rcp
    obtain ⟨idx, hidx, hr_eq⟩ := List.mem_iff_getElem.mp hr
    let rs := rectCoverProd (fun i => (P i).rects) (δ.sort (· ≤ ·))
    let r' := rectInter (rectOfFinset A B) (rs[idx]'(by simpa [rs] using hidx))
    have hr'm : r'.mem x y = true := by
      dsimp only [r']
      rw [rectInter_mem, Bool.and_eq_true, rectOfFinset_mem, hr_eq]
      exact ⟨⟨hx, hy⟩, hrm⟩
    refine ⟨(δ, idx, r'), ?_, hr'm⟩
    dsimp only [piList, buildPi]
    refine List.mem_filter.mpr ⟨?_, decide_eq_true ⟨x, hx, y, hy, hr'm⟩⟩
    exact List.mem_flatMap.mpr ⟨δ, Finset.mem_toList.mpr hδ,
      List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩⟩
  refine ⟨hcov, fun hΓ => ?_⟩
  obtain ⟨γ₀, hγ₀, hsup⟩ := Finset.exists_mem_eq_sup Γ hΓ (fun γ => (γ ∩ σ).card)
  obtain ⟨x₀, hx₀, y₀, hy₀, rfl⟩ := mem_disjPatternFamilyOn.mp hγ₀
  obtain ⟨e, he, _⟩ := hcov x₀ hx₀ y₀ hy₀ hsup.symm
  exact List.length_pos_of_mem he

/-- Cardinality bound on `buildPi`: `piList.length ≤ 2 ^ (t * k + ℓ)` whenever `|Γ| ≤ 2 ^ ℓ` and
each `|(P i).rects| ≤ 2 ^ k`. -/
private theorem buildPi_length_le {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m k ℓ : Nat} {fs : Fin m → X → Y → Bool}
    (P : ∀ i : Fin m, UnambigRectPartition (fs i) true)
    (hP : ∀ i, (P i).rects.length ≤ 2 ^ k)
    (A : Finset X) (B : Finset Y) (σ : Finset (Fin m)) (t : Nat)
    (hΓ : (disjPatternFamilyOn A B fs).card ≤ 2 ^ ℓ) :
    (buildPi (fun i => (P i).rects) A B
      (computeDelta (disjPatternFamilyOn A B fs) σ t)).length ≤ 2 ^ (t * k + ℓ) := by
  let Γ := disjPatternFamilyOn A B fs
  let Δ := computeDelta Γ σ t
  let piList := buildPi (fun i => (P i).rects) A B Δ
  have hfilt : piList.length ≤ (Δ.toList.flatMap fun δ =>
      let rs := rectCoverProd (fun i => (P i).rects) (δ.sort (· ≤ ·))
      (List.finRange rs.length).map fun idx =>
        (δ, idx.val, rectInter (rectOfFinset A B) (rs[idx]'idx.isLt))).length :=
    List.length_filter_le _ _
  have hflat : (Δ.toList.flatMap fun δ =>
      let rs := rectCoverProd (fun i => (P i).rects) (δ.sort (· ≤ ·))
      (List.finRange rs.length).map fun idx =>
        (δ, idx.val, rectInter (rectOfFinset A B) (rs[idx]'idx.isLt))).length ≤
      Δ.toList.length * 2 ^ (t * k) := by
    refine length_flatMap_le _ (2 ^ (t * k)) Δ.toList fun δ hδ => ?_
    simp only [List.length_map, List.length_finRange]
    have hδ' : δ ∈ Δ := Finset.mem_toList.mp hδ
    have hδ_card : δ.card = t := (Finset.mem_filter.mp hδ').2
    have hlen := rectCoverProd_length_le (fun i => (P i).rects) hP (δ.sort (· ≤ ·))
    simpa [Finset.length_sort, hδ_card] using hlen
  have hΔ_le : Δ.toList.length ≤ 2 ^ ℓ := by
    have hΓ' : Γ.card ≤ 2 ^ ℓ := hΓ
    have hlen_list : Δ.toList.length = Δ.card := Finset.length_toList Δ
    have h1 : Δ.card ≤ (Γ.image fun γ => γ ∩ σ).card := Finset.card_filter_le _ _
    have h2 : (Γ.image fun γ => γ ∩ σ).card ≤ Γ.card := Finset.card_image_le
    omega
  calc piList.length
      ≤ Δ.toList.length * 2 ^ (t * k) := le_trans hfilt hflat
    _ ≤ 2 ^ ℓ * 2 ^ (t * k) := Nat.mul_le_mul_right _ hΔ_le
    _ = 2 ^ (t * k + ℓ) := by rw [← Nat.pow_add, Nat.add_comm]

/-- Generic shrinkage lemma bounding `Π'.length ≤ S.card` via injective matching to `Π`. -/
private theorem buildPi_length_le_card_allowed {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : Nat} {fs : Fin m → X → Y → Bool}
    (P : ∀ i : Fin m, UnambigRectPartition (fs i) true)
    (A' A : Finset X) (B' B : Finset Y) (σ : Finset (Fin m)) (t : Nat)
    (hA : A' ⊆ A) (hB : B' ⊆ B)
    (ht : t = computeMaxInter (disjPatternFamilyOn A B fs) σ)
    (_ht' : t = computeMaxInter (disjPatternFamilyOn A' B' fs) σ) :
    let piList := buildPi (fun i => (P i).rects) A B (computeDelta (disjPatternFamilyOn A B fs) σ t)
    let piList' := buildPi (fun i => (P i).rects) A' B'
      (computeDelta (disjPatternFamilyOn A' B' fs) σ t)
    ∀ (S : Finset (Fin piList.length)),
      (∀ e' ∈ piList', ∃ x ∈ A', ∃ y ∈ B', e'.2.2.mem x y = true ∧
        ∃ j : Fin piList.length, (piList[j]'j.isLt).2.2.mem x y = true ∧ j ∈ S) →
      piList'.length ≤ S.card := by
  intro piList piList' S hS
  have hmap : ∀ i' : Fin piList'.length,
      ∃ j : Fin piList.length, ∃ x ∈ A', ∃ y ∈ B',
        (piList'[i']'i'.isLt).2.2.mem x y = true ∧ (piList[j]'j.isLt).2.2.mem x y = true ∧ j ∈ S := by
    intro i'
    obtain ⟨x, hx, y, hy, hm', j, hm, hjS⟩ := hS (piList'[i']'i'.isLt) (List.getElem_mem i'.isLt)
    exact ⟨j, x, hx, y, hy, hm', hm, hjS⟩
  choose φ xw yw hxw hyw hm'w hmw hSw using hmap
  have hinj : Function.Injective φ := by
    intro a b hab
    have hk1 := buildPi_key_unique_at_point P A' A B' B σ t hA hB ht
      (List.getElem_mem a.isLt) (List.getElem_mem (φ a).isLt) (hm'w a) (hmw a)
    have hk2 := buildPi_key_unique_at_point P A' A B' B σ t hA hB ht
      (List.getElem_mem b.isLt) (List.getElem_mem (φ b).isLt) (hm'w b) (hmw b)
    rw [hab] at hk1
    have hkey_eq : ((piList'[a]'a.isLt).1, (piList'[a]'a.isLt).2.1) =
        ((piList'[b]'b.isLt).1, (piList'[b]'b.isLt).2.1) := hk1.trans hk2.symm
    have hnd := buildPi_nodup_key (fun i => (P i).rects) A' B'
      (computeDelta (disjPatternFamilyOn A' B' fs) σ t)
    have hget := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨a.val, by simp [piList', a.isLt]⟩) (a₂ := ⟨b.val, by simp [piList', b.isLt]⟩)
      (by simpa [piList'] using hkey_eq)
    exact Fin.ext (congrArg (fun k : Fin (piList'.map fun e => (e.1, e.2.1)).length => k.val) hget)
  calc piList'.length
      = (Finset.univ : Finset (Fin piList'.length)).card := (Finset.card_fin piList'.length).symm
    _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ S.card := Finset.card_le_card (by
        intro j hj
        obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hj
        exact hSw i')

/-- Relates Fin-indexed filtering cardinality over `L` to `List.filter` length. -/
private theorem card_filter_fin_eq_list_filter {α : Type} (q : α → Bool) (L : List α) :
    (Finset.univ.filter fun j : Fin L.length => q (L[j]'j.isLt) = true).card =
      (L.filter q).length := by
  have hmap : L = (List.finRange L.length).map fun j => L[j]'j.isLt := by
    refine List.ext_getElem ?_ fun i h1 h2 => by simp
    simp
  conv_rhs => rw [hmap]
  rw [List.filter_map, List.length_map, Function.comp_def]
  have hsub : ((List.finRange L.length).filter fun j => q (L[j]'j.isLt)).toFinset =
      Finset.univ.filter fun j : Fin L.length => q (L[j]'j.isLt) = true := by
    ext j; simp
  rw [← hsub, List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange _))]

-- Helper proving all post-Step-4 budget and invariant bounds for one round of `psiAux`.
private theorem psiStep4_invariants {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m k ℓ : Nat}
    (fs : Fin m → X → Y → Bool) (P : ∀ i : Fin m, UnambigRectPartition (fs i) true)
    (hP : ∀ i, (P i).rects.length ≤ 2 ^ k)
    (hΓ_top : (disjPatternFamily fs).card ≤ 2 ^ ℓ)
    (A : Finset X) (B : Finset Y) (sPrev : Nat) (σPrev : Finset (Fin m))
    (sRem sigRem tRem piRem : Nat)
    (sCur : Nat) (σCur : Finset (Fin m)) (tCur : Nat)
    (piList : List (Finset (Fin m) × Nat × BoolRect X Y))
    (hs_def : sCur =
      if (∀ γ ∈ disjPatternFamilyOn A B fs, Disjoint γ σPrev) ∧
          ¬(heavyPatSet (disjPatternFamilyOn A B fs) sPrev).Nonempty then
        maxPatCard (disjPatternFamilyOn A B fs)
      else sPrev)
    (hσ_def : σCur =
      if ∀ γ ∈ disjPatternFamilyOn A B fs, Disjoint γ σPrev then
        pickSigma sCur (disjPatternFamilyOn A B fs)
      else σPrev)
    (ht_def : tCur = computeMaxInter (disjPatternFamilyOn A B fs) σCur)
    (hpi_def : piList = buildPi (fun i => (P i).rects) A B
      (computeDelta (disjPatternFamilyOn A B fs) σCur tCur))
    (hΓ_ne : (disjPatternFamilyOn A B fs).Nonempty)
    (hΓ_nonempty_pat : ∃ γ ∈ disjPatternFamilyOn A B fs, γ.Nonempty)
    (hs_pos : 1 ≤ sPrev)
    (hs_ub : ∀ γ ∈ disjPatternFamilyOn A B fs, γ.card ≤ sPrev)
    (hs_rem : sPrev ≤ 2 ^ sRem)
    (hσ_miss : missHeavyCount (disjPatternFamilyOn A B fs) sPrev σPrev < 2 ^ sigRem)
    (hσ_ub : ∀ γ ∈ disjPatternFamilyOn A B fs, (γ ∩ σPrev).card ≤ ℓ + 25)
    (htpi : ¬(∀ γ ∈ disjPatternFamilyOn A B fs, Disjoint γ σPrev) →
      computeMaxInter (disjPatternFamilyOn A B fs) σPrev ≤ tRem ∧
      (buildPi (fun i => (P i).rects) A B (computeDelta (disjPatternFamilyOn A B fs) σPrev
        (computeMaxInter (disjPatternFamilyOn A B fs) σPrev))).length < 2 ^ (piRem + 1)) :
    ∃ sRem' sigRem' tRem' piRem',
      psiBudget k ℓ sRem' sigRem' tRem' piRem' ≤ psiBudget k ℓ sRem sigRem tRem piRem ∧
      1 ≤ sCur ∧
      (∀ γ ∈ disjPatternFamilyOn A B fs, γ.card ≤ sCur) ∧
      sCur ≤ 2 ^ sRem' ∧
      missHeavyCount (disjPatternFamilyOn A B fs) sCur σCur < 2 ^ sigRem' ∧
      (∀ γ ∈ disjPatternFamilyOn A B fs, (γ ∩ σCur).card ≤ ℓ + 25) ∧
      1 ≤ tCur ∧ tCur ≤ tRem' ∧
      1 ≤ piList.length ∧ piList.length < 2 ^ (piRem' + 1) := by
  let Γ := disjPatternFamilyOn A B fs
  let Δ := computeDelta Γ σCur tCur
  change ∀ γ ∈ Γ, γ.card ≤ sPrev at hs_ub
  change missHeavyCount Γ sPrev σPrev < 2 ^ sigRem at hσ_miss
  change ∀ γ ∈ Γ, (γ ∩ σPrev).card ≤ ℓ + 25 at hσ_ub
  change (¬(∀ γ ∈ Γ, Disjoint γ σPrev) →
    computeMaxInter Γ σPrev ≤ tRem ∧
    (buildPi (fun i => (P i).rects) A B
      (computeDelta Γ σPrev (computeMaxInter Γ σPrev))).length < 2 ^ (piRem + 1)) at htpi
  have hΓ_sub : Γ ⊆ disjPatternFamily fs :=
    disjPatternFamilyOn_subset_of_subset (Finset.subset_univ _) (Finset.subset_univ _) fs
  have hΓ_card : Γ.card ≤ 2 ^ ℓ := le_trans (Finset.card_le_card hΓ_sub) hΓ_top
  by_cases htrig : ∀ γ ∈ Γ, Disjoint γ σPrev
  · by_cases hheavy : (heavyPatSet Γ sPrev).Nonempty
    · have hs_eq : sCur = sPrev := by
        rw [hs_def]
        split_ifs with h
        · exact absurd hheavy h.2
        · rfl
      have hσ_eq : σCur = pickSigma sPrev Γ := by
        have htrig' : ∀ γ ∈ disjPatternFamilyOn A B fs, Disjoint γ σPrev := htrig
        rw [hσ_def]
        split_ifs
        rw [hs_eq]
      have hmiss_prev : missHeavyCount Γ sPrev σPrev = (heavyPatSet Γ sPrev).card := by
        dsimp only [missHeavyCount]
        congr 1
        ext γ
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hγ
        exact htrig γ (Finset.mem_filter.mp hγ).1
      have hsig_pos : 1 ≤ sigRem := by
        have hcard_pos : 1 ≤ (heavyPatSet Γ sPrev).card := hheavy.card_pos
        rw [← hmiss_prev] at hcard_pos
        by_contra h0
        have hsig0 : sigRem = 0 := by omega
        rw [hsig0, pow_zero] at hσ_miss
        omega
      have hspec := pickSigma_spec (Γ := Γ) hs_pos hs_ub
      have hclog : Nat.clog 2 (Γ.card + 1) ≤ ℓ + 1 := by
        have hle : Γ.card + 1 ≤ 2 ^ ℓ + 1 := Nat.add_le_add_right hΓ_card 1
        rw [← clog2_two_pow_add_one ℓ]
        exact Nat.clog_mono_right 2 hle
      have hσ_bd' : ∀ γ ∈ Γ, (γ ∩ σCur).card ≤ ℓ + 25 := fun γ hγ => by
        rw [hσ_eq]; have := hspec.1 γ hγ; omega
      have hmiss_new : missHeavyCount Γ sCur σCur < 2 ^ (sigRem - 1) := by
        rw [hs_eq, hσ_eq]
        have hpart :
            ((heavyPatSet Γ sPrev).filter fun γ =>
              (γ ∩ pickSigma sPrev Γ).Nonempty).card +
            ((heavyPatSet Γ sPrev).filter fun γ =>
              Disjoint γ (pickSigma sPrev Γ)).card = (heavyPatSet Γ sPrev).card := by
          have hdisj : Disjoint
              ((heavyPatSet Γ sPrev).filter fun γ => (γ ∩ pickSigma sPrev Γ).Nonempty)
              ((heavyPatSet Γ sPrev).filter fun γ => Disjoint γ (pickSigma sPrev Γ)) := by
            rw [Finset.disjoint_filter]
            intro γ _ h1 h2
            exact (Finset.not_nonempty_iff_eq_empty.mpr
              (Finset.disjoint_iff_inter_eq_empty.mp h2)) h1
          have hun :
              ((heavyPatSet Γ sPrev).filter fun γ => (γ ∩ pickSigma sPrev Γ).Nonempty) ∪
              ((heavyPatSet Γ sPrev).filter fun γ => Disjoint γ (pickSigma sPrev Γ)) =
              heavyPatSet Γ sPrev := by
            ext γ
            simp only [Finset.mem_union, Finset.mem_filter]
            by_cases hne : (γ ∩ pickSigma sPrev Γ).Nonempty
            · have hnd : ¬Disjoint γ (pickSigma sPrev Γ) := fun hd =>
                (Finset.not_nonempty_iff_eq_empty.mpr
                  (Finset.disjoint_iff_inter_eq_empty.mp hd)) hne
              simp [hne, hnd]
            · have hd : Disjoint γ (pickSigma sPrev Γ) :=
                Finset.disjoint_iff_inter_eq_empty.mpr
                  (Finset.not_nonempty_iff_eq_empty.mp hne)
              simp [hne, hd]
          have := Finset.card_union_of_disjoint hdisj
          rw [hun] at this
          exact this.symm
        have h2m : 2 * missHeavyCount Γ sPrev (pickSigma sPrev Γ) ≤
            (heavyPatSet Γ sPrev).card := by
          dsimp only [missHeavyCount]
          have := hspec.2
          omega
        have h2p : 2 ^ sigRem = 2 * 2 ^ (sigRem - 1) := by
          calc 2 ^ sigRem
              = 2 ^ ((sigRem - 1) + 1) := by congr 1; omega
            _ = 2 ^ (sigRem - 1) * 2 := Nat.pow_succ _ _
            _ = 2 * 2 ^ (sigRem - 1) := Nat.mul_comm _ _
        omega
      have ht_ge1 : 1 ≤ tCur := by
        have hhit_pos : 0 < ((heavyPatSet Γ sPrev).filter fun γ =>
            (γ ∩ pickSigma sPrev Γ).Nonempty).card := by
          have := hspec.2
          have hcp := hheavy.card_pos
          omega
        obtain ⟨γ₁, hγ₁⟩ := Finset.card_pos.mp hhit_pos
        have hγ₁_in : γ₁ ∈ Γ := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ₁).1).1
        have hγ₁_ne : 1 ≤ (γ₁ ∩ σCur).card := by
          rw [hσ_eq]; exact (Finset.mem_filter.mp hγ₁).2.card_pos
        rw [ht_def]
        exact le_trans hγ₁_ne (Finset.le_sup (s := disjPatternFamilyOn A B fs)
          (f := fun γ => (γ ∩ σCur).card) hγ₁_in)
      have ht_ub' : tCur ≤ ℓ + 25 := by
        rw [ht_def]
        dsimp only [computeMaxInter]
        exact Finset.sup_le hσ_bd'
      have hpi_ge1 : 1 ≤ piList.length := by
        rw [hpi_def, ht_def]
        exact (buildPi_nonempty_and_covers P A B σCur).2 hΓ_ne
      have hpi_lt : piList.length < 2 ^ (psiPiStepBound k ℓ + 1) := by
        have hle : piList.length ≤ 2 ^ (tCur * k + ℓ) := by
          rw [hpi_def]
          exact buildPi_length_le P hP A B σCur tCur hΓ_card
        have htk : tCur * k + ℓ ≤ psiPiStepBound k ℓ := by
          dsimp only [psiPiStepBound]
          calc tCur * k + ℓ
              ≤ (ℓ + 25) * k + ℓ := by gcongr
            _ ≤ 25 * (k + 1) * (ℓ + 1) := by nlinarith
        have hpow : 2 ^ (tCur * k + ℓ) < 2 ^ (psiPiStepBound k ℓ + 1) :=
          Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      have hbd_le : psiBudget k ℓ sRem (sigRem - 1) (ℓ + 25) (psiPiStepBound k ℓ) ≤
          psiBudget k ℓ sRem sigRem tRem piRem := by
        dsimp only [psiBudget]
        have h0 : sigRem - 1 + 1 ≤ sigRem := by omega
        have h1 : (sRem * (ℓ + 1) + (sigRem - 1)) + 1 ≤ sRem * (ℓ + 1) + sigRem := by
          omega
        have h2 := Nat.mul_le_mul_right (ℓ + 25 + 1) h1
        rw [Nat.add_mul, Nat.one_mul] at h2
        have h3 : ((sRem * (ℓ + 1) + (sigRem - 1)) * (ℓ + 25 + 1) + (ℓ + 25)) + 1 ≤
            (sRem * (ℓ + 1) + sigRem) * (ℓ + 25 + 1) + tRem := by omega
        have h4 := Nat.mul_le_mul_right (psiPiStepBound k ℓ + 1) h3
        rw [Nat.add_mul, Nat.one_mul] at h4
        omega
      exact ⟨sRem, sigRem - 1, ℓ + 25, psiPiStepBound k ℓ, hbd_le,
        hs_eq ▸ hs_pos, fun γ hγ => hs_eq ▸ hs_ub γ hγ, hs_eq ▸ hs_rem,
        hmiss_new, hσ_bd', ht_ge1, ht_ub', hpi_ge1, hpi_lt⟩
    · have hs_eq : sCur = maxPatCard Γ := by
        rw [hs_def]
        split_ifs with h
        · rfl
        · exact absurd ⟨htrig, hheavy⟩ h
      have hσ_eq : σCur = pickSigma sCur Γ := by
        have htrig' : ∀ γ ∈ disjPatternFamilyOn A B fs, Disjoint γ σPrev := htrig
        rw [hσ_def]
        split_ifs
        rfl
      have hlt_half : sCur < (sPrev + 1) / 2 := by
        rw [hs_eq]
        dsimp only [maxPatCard]
        have hnot_mem : ∀ γ ∈ Γ, γ.card < (sPrev + 1) / 2 := by
          intro γ hγ
          by_contra hge
          exact hheavy ⟨γ, Finset.mem_filter.mpr ⟨hγ, by omega⟩⟩
        by_contra hge_sup
        obtain ⟨γ₀, hγ₀, hsup⟩ := Finset.exists_mem_eq_sup Γ hΓ_ne Finset.card
        have := hnot_mem γ₀ hγ₀
        omega
      have h2s : 2 * sCur ≤ sPrev := by omega
      have hs_pos' : 1 ≤ sCur := by
        obtain ⟨γ₁, hγ₁, hγ₁_ne⟩ := hΓ_nonempty_pat
        have h1 : 1 ≤ γ₁.card := hγ₁_ne.card_pos
        have h2 := Finset.le_sup (f := Finset.card) hγ₁
        rw [hs_eq]
        exact le_trans h1 h2
      have hs_rem_pos : 1 ≤ sRem := by
        by_contra h0
        have hs0 : sRem = 0 := by omega
        rw [hs0, pow_zero] at hs_rem
        omega
      have hs_rem' : sCur ≤ 2 ^ (sRem - 1) := by
        have h2p : 2 ^ sRem = 2 * 2 ^ (sRem - 1) := by
          calc 2 ^ sRem
              = 2 ^ ((sRem - 1) + 1) := by congr 1; omega
            _ = 2 ^ (sRem - 1) * 2 := Nat.pow_succ _ _
            _ = 2 * 2 ^ (sRem - 1) := Nat.mul_comm _ _
        omega
      have hs_ub' : ∀ γ ∈ Γ, γ.card ≤ sCur := fun γ hγ => by
        rw [hs_eq]; exact Finset.le_sup (f := Finset.card) hγ
      have hspec := pickSigma_spec (Γ := Γ) hs_pos' hs_ub'
      have hclog : Nat.clog 2 (Γ.card + 1) ≤ ℓ + 1 := by
        have hle : Γ.card + 1 ≤ 2 ^ ℓ + 1 := Nat.add_le_add_right hΓ_card 1
        rw [← clog2_two_pow_add_one ℓ]
        exact Nat.clog_mono_right 2 hle
      have hσ_bd' : ∀ γ ∈ Γ, (γ ∩ σCur).card ≤ ℓ + 25 := fun γ hγ => by
        rw [hσ_eq]; have := hspec.1 γ hγ; omega
      have hmiss_new : missHeavyCount Γ sCur σCur < 2 ^ ℓ := by
        dsimp only [missHeavyCount]
        rw [hσ_eq]
        have hpart :
            ((heavyPatSet Γ sCur).filter fun γ =>
              (γ ∩ pickSigma sCur Γ).Nonempty).card +
            ((heavyPatSet Γ sCur).filter fun γ =>
              Disjoint γ (pickSigma sCur Γ)).card = (heavyPatSet Γ sCur).card := by
          have hdisj : Disjoint
              ((heavyPatSet Γ sCur).filter fun γ => (γ ∩ pickSigma sCur Γ).Nonempty)
              ((heavyPatSet Γ sCur).filter fun γ => Disjoint γ (pickSigma sCur Γ)) := by
            rw [Finset.disjoint_filter]
            intro γ _ h1 h2
            exact (Finset.not_nonempty_iff_eq_empty.mpr
              (Finset.disjoint_iff_inter_eq_empty.mp h2)) h1
          have hun :
              ((heavyPatSet Γ sCur).filter fun γ => (γ ∩ pickSigma sCur Γ).Nonempty) ∪
              ((heavyPatSet Γ sCur).filter fun γ => Disjoint γ (pickSigma sCur Γ)) =
              heavyPatSet Γ sCur := by
            ext γ
            simp only [Finset.mem_union, Finset.mem_filter]
            by_cases hne : (γ ∩ pickSigma sCur Γ).Nonempty
            · have hnd : ¬Disjoint γ (pickSigma sCur Γ) := fun hd =>
                (Finset.not_nonempty_iff_eq_empty.mpr
                  (Finset.disjoint_iff_inter_eq_empty.mp hd)) hne
              simp [hne, hnd]
            · have hd : Disjoint γ (pickSigma sCur Γ) :=
                Finset.disjoint_iff_inter_eq_empty.mpr
                  (Finset.not_nonempty_iff_eq_empty.mp hne)
              simp [hne, hd]
          have := Finset.card_union_of_disjoint hdisj
          rw [hun] at this
          exact this.symm
        have hle_tot : (heavyPatSet Γ sCur).card ≤ 2 ^ ℓ :=
          le_trans (Finset.card_filter_le _ _) hΓ_card
        have h2pos : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
        have h2m := hspec.2
        omega
      have hheavy' : (heavyPatSet Γ sCur).Nonempty := by
        obtain ⟨γ₀, hγ₀, hsup⟩ := Finset.exists_mem_eq_sup Γ hΓ_ne Finset.card
        refine ⟨γ₀, Finset.mem_filter.mpr ⟨hγ₀, ?_⟩⟩
        have : γ₀.card = sCur := by rw [hs_eq]; exact hsup.symm
        omega
      have ht_ge1 : 1 ≤ tCur := by
        have hhit_pos : 0 < ((heavyPatSet Γ sCur).filter fun γ =>
            (γ ∩ pickSigma sCur Γ).Nonempty).card := by
          have := hspec.2
          have hcp := hheavy'.card_pos
          omega
        obtain ⟨γ₁, hγ₁⟩ := Finset.card_pos.mp hhit_pos
        have hγ₁_in : γ₁ ∈ Γ := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ₁).1).1
        have hγ₁_ne : 1 ≤ (γ₁ ∩ σCur).card := by
          rw [hσ_eq]; exact (Finset.mem_filter.mp hγ₁).2.card_pos
        rw [ht_def]
        exact le_trans hγ₁_ne (Finset.le_sup (s := disjPatternFamilyOn A B fs)
          (f := fun γ => (γ ∩ σCur).card) hγ₁_in)
      have ht_ub' : tCur ≤ ℓ + 25 := by
        rw [ht_def]
        dsimp only [computeMaxInter]
        exact Finset.sup_le hσ_bd'
      have hpi_ge1 : 1 ≤ piList.length := by
        rw [hpi_def, ht_def]
        exact (buildPi_nonempty_and_covers P A B σCur).2 hΓ_ne
      have hpi_lt : piList.length < 2 ^ (psiPiStepBound k ℓ + 1) := by
        have hle : piList.length ≤ 2 ^ (tCur * k + ℓ) := by
          rw [hpi_def]
          exact buildPi_length_le P hP A B σCur tCur hΓ_card
        have htk : tCur * k + ℓ ≤ psiPiStepBound k ℓ := by
          dsimp only [psiPiStepBound]
          calc tCur * k + ℓ
              ≤ (ℓ + 25) * k + ℓ := by gcongr
            _ ≤ 25 * (k + 1) * (ℓ + 1) := by nlinarith
        have hpow : 2 ^ (tCur * k + ℓ) < 2 ^ (psiPiStepBound k ℓ + 1) :=
          Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      have hbd_le : psiBudget k ℓ (sRem - 1) ℓ (ℓ + 25) (psiPiStepBound k ℓ) ≤
          psiBudget k ℓ sRem sigRem tRem piRem := by
        dsimp only [psiBudget]
        have h0 : sRem - 1 + 1 ≤ sRem := by omega
        have h1 := Nat.mul_le_mul_right (ℓ + 1) h0
        rw [Nat.add_mul, Nat.one_mul] at h1
        have h1b : (sRem - 1) * (ℓ + 1) + ℓ + 1 ≤ sRem * (ℓ + 1) + sigRem := by omega
        have h2 := Nat.mul_le_mul_right (ℓ + 25 + 1) h1b
        rw [Nat.add_mul, Nat.one_mul] at h2
        have h2b : ((sRem - 1) * (ℓ + 1) + ℓ) * (ℓ + 25 + 1) + (ℓ + 25) + 1 ≤
            (sRem * (ℓ + 1) + sigRem) * (ℓ + 25 + 1) + tRem := by omega
        have h3 := Nat.mul_le_mul_right (psiPiStepBound k ℓ + 1) h2b
        rw [Nat.add_mul, Nat.one_mul] at h3
        omega
      exact ⟨sRem - 1, ℓ, ℓ + 25, psiPiStepBound k ℓ, hbd_le,
        hs_pos', hs_ub', hs_rem', hmiss_new, hσ_bd', ht_ge1, ht_ub', hpi_ge1, hpi_lt⟩
  · have hs_eq : sCur = sPrev := by
      rw [hs_def]
      split_ifs with h
      · exact absurd h.1 htrig
      · rfl
    have hσ_eq : σCur = σPrev := by
      have hntrig' : ¬∀ γ ∈ disjPatternFamilyOn A B fs, Disjoint γ σPrev := htrig
      rw [hσ_def]
      split_ifs
      rfl
    obtain ⟨ht_old, hpi_old⟩ := htpi htrig
    have ht_ge1 : 1 ≤ tCur := by
      push Not at htrig
      obtain ⟨γ₁, hγ₁, hndisj⟩ := htrig
      have hne : (γ₁ ∩ σPrev).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        exact hndisj (Finset.disjoint_iff_inter_eq_empty.mpr h0)
      rw [ht_def, hσ_eq]
      exact le_trans hne.card_pos (Finset.le_sup (s := disjPatternFamilyOn A B fs)
        (f := fun γ => (γ ∩ σPrev).card) hγ₁)
    have ht_ub' : tCur ≤ tRem := by
      rw [ht_def, hσ_eq]
      exact ht_old
    have hpi_ge1 : 1 ≤ piList.length := by
      rw [hpi_def, ht_def]
      exact (buildPi_nonempty_and_covers P A B σCur).2 hΓ_ne
    have hpi_lt : piList.length < 2 ^ (piRem + 1) := by
      rw [hpi_def, ht_def, hσ_eq]
      exact hpi_old
    exact ⟨sRem, sigRem, tRem, piRem, le_rfl,
      hs_eq ▸ hs_pos, fun γ hγ => hs_eq ▸ hs_ub γ hγ, hs_eq ▸ hs_rem,
      hs_eq ▸ hσ_eq ▸ hσ_miss, fun γ hγ => hσ_eq ▸ hσ_ub γ hγ,
      ht_ge1, ht_ub', hpi_ge1, hpi_lt⟩

-- Helper proving `(disjPatternAt fs x₀ y₀ ∩ σCur).card = tCur` from sub-rectangle membership.
private theorem mem_buildPi_sub_pat_card {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : Nat} {fs : Fin m → X → Y → Bool}
    (P : ∀ i : Fin m, UnambigRectPartition (fs i) true)
    {A A' : Finset X} {B B' : Finset Y} (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (σCur : Finset (Fin m)) (tCur : Nat)
    (ht : tCur = computeMaxInter (disjPatternFamilyOn A B fs) σCur)
    (ht' : tCur = computeMaxInter (disjPatternFamilyOn A' B' fs) σCur)
    {e' : Finset (Fin m) × Nat × BoolRect X Y}
    (he' : e' ∈ buildPi (fun i => (P i).rects) A' B'
      (computeDelta (disjPatternFamilyOn A' B' fs) σCur tCur))
    {x₀ : X} {y₀ : Y} (hx₀ : x₀ ∈ A') (hy₀ : y₀ ∈ B') (hm₀ : e'.2.2.mem x₀ y₀ = true) :
    (disjPatternAt fs x₀ y₀ ∩ σCur).card = tCur := by
  obtain ⟨hδ', _, hsound'⟩ := buildPi_mem_props P A' B' _ he'
  have hx₀A : x₀ ∈ A := hA' hx₀
  have hy₀B : y₀ ∈ B := hB' hy₀
  have he'_mem : e'.1 ∈ computeDelta (disjPatternFamilyOn A' B' fs) σCur tCur := ht' ▸ hδ'
  simp only [computeDelta, Finset.mem_filter, Finset.mem_image] at he'_mem
  obtain ⟨⟨γ, _, heq_γ⟩, hc_e'⟩ := he'_mem
  have hsub : e'.1 ⊆ disjPatternAt fs x₀ y₀ ∩ σCur := by
    intro i hi
    have hi' : i ∈ γ ∩ σCur := heq_γ.symm ▸ hi
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsound' x₀ y₀ hm₀).2.2 i hi⟩,
        (Finset.mem_inter.mp hi').2⟩
  have hle_t : (disjPatternAt fs x₀ y₀ ∩ σCur).card ≤ tCur := by
    rw [ht]
    exact Finset.le_sup (s := disjPatternFamilyOn A B fs)
      (f := fun γ => (γ ∩ σCur).card)
      (mem_disjPatternFamilyOn.mpr ⟨x₀, hx₀A, y₀, hy₀B, rfl⟩)
  have := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← this, hc_e']

-- Halving bound in Alice's `Π_A` branch of `psiAux_correct`.
private theorem psi_piA_halving {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : Nat}
    (fs : Fin m → X → Y → Bool) (P : ∀ i : Fin m, UnambigRectPartition (fs i) true)
    (A : Finset X) (B : Finset Y) (σCur : Finset (Fin m)) (tCur : Nat)
    (piList : List (Finset (Fin m) × Nat × BoolRect X Y))
    (ht : tCur = computeMaxInter (disjPatternFamilyOn A B fs) σCur)
    (hpi_eq : piList = buildPi (fun i => (P i).rects) A B
      (computeDelta (disjPatternFamilyOn A B fs) σCur tCur))
    (idx : Nat) (hidx : idx < piList.length)
    (hPiA : isPiA piList (piList[idx]'hidx) = true)
    (ht' : tCur = computeMaxInter (disjPatternFamilyOn
      (A.filter fun x' => (piList[idx]'hidx).2.2.A x')
      (B.filter fun y' => !(piList[idx]'hidx).2.2.B y') fs) σCur) :
    (buildPi (fun i => (P i).rects)
      (A.filter fun x' => (piList[idx]'hidx).2.2.A x')
      (B.filter fun y' => !(piList[idx]'hidx).2.2.B y')
      (computeDelta (disjPatternFamilyOn
        (A.filter fun x' => (piList[idx]'hidx).2.2.A x')
        (B.filter fun y' => !(piList[idx]'hidx).2.2.B y') fs) σCur tCur)).length ≤
    piList.length / 2 := by
  let e := piList[idx]'hidx
  let A' := A.filter fun x' => e.2.2.A x'
  let B' := B.filter fun y' => !e.2.2.B y'
  change (buildPi (fun i => (P i).rects) A' B'
    (computeDelta (disjPatternFamilyOn A' B' fs) σCur tCur)).length ≤ piList.length / 2
  let rowDisj : Finset (Fin piList.length) :=
    Finset.univ.filter fun j : Fin piList.length =>
      decide (∀ x' : X, !(e.2.2.A x' && (piList[j]'j.isLt).2.2.A x'))
  let S : Finset (Fin piList.length) :=
    (Finset.univ.filter fun j : Fin piList.length => j.val ≠ idx) \ rowDisj
  have hle_S :
      (buildPi (fun i => (P i).rects) A' B'
        (computeDelta (disjPatternFamilyOn A' B' fs) σCur tCur)).length ≤ S.card := by
    have hraw := buildPi_length_le_card_allowed P A' A B' B σCur tCur
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) ht ht'
    let S0 : Finset (Fin (buildPi (fun i => (P i).rects) A B
        (computeDelta (disjPatternFamilyOn A B fs) σCur tCur)).length) :=
      S.map ⟨fun j => ⟨j.val, hpi_eq ▸ j.isLt⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
    have hS0 := hraw S0 (by
      intro e' he'
      obtain ⟨_, ⟨x₀, hx₀, y₀, hy₀, hm₀⟩, _⟩ := buildPi_mem_props P A' B' _ he'
      have hx₀A : x₀ ∈ A := (Finset.mem_filter.mp hx₀).1
      have hy₀B : y₀ ∈ B := (Finset.mem_filter.mp hy₀).1
      have hx₀e : e.2.2.A x₀ = true := (Finset.mem_filter.mp hx₀).2
      have hy₀e : e.2.2.B y₀ = false := by simpa using (Finset.mem_filter.mp hy₀).2
      have hpat_card : (disjPatternAt fs x₀ y₀ ∩ σCur).card = tCur :=
        mem_buildPi_sub_pat_card P (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          σCur tCur ht ht' he' hx₀ hy₀ hm₀
      have hcov := (buildPi_nonempty_and_covers P A B σCur).1 x₀ hx₀A y₀ hy₀B
        (hpat_card.trans ht)
      rw [← ht, ← hpi_eq] at hcov
      obtain ⟨e_par, he_par, hm_par⟩ := hcov
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he_par
      have hj_ne : j ≠ idx := by
        intro heq
        subst heq
        have hBy : e.2.2.B y₀ = true := (Bool.and_eq_true_iff.mp hm_par).2
        rw [hy₀e] at hBy
        cases hBy
      have hj_nrow : ⟨j, hj⟩ ∉ rowDisj := by
        intro hmem
        have hall := decide_eq_true_eq.mp (Finset.mem_filter.mp hmem).2
        have hfal := hall x₀
        have hx₀j : (piList[j]'hj).2.2.A x₀ = true := (Bool.and_eq_true_iff.mp hm_par).1
        simp [hx₀e, hx₀j] at hfal
      have hjS : (⟨j, hj⟩ : Fin piList.length) ∈ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ne⟩, hj_nrow⟩
      refine ⟨x₀, hx₀, y₀, hy₀, hm₀, ⟨j, hpi_eq ▸ hj⟩, ?_,
        Finset.mem_map.mpr ⟨⟨j, hj⟩, hjS, rfl⟩⟩
      have hcongr : ∀ (l₁ l₂ : List (Finset (Fin m) × Nat × BoolRect X Y))
          (_ : l₁ = l₂) (h1 : j < l₁.length) (h2 : j < l₂.length),
          l₁[(⟨j, h1⟩ : Fin l₁.length)] = l₂[j]'h2 := by
        rintro l₁ _ rfl h1 h2; rfl
      rw [hcongr _ _ hpi_eq.symm _ hj]
      exact hm_par)
    simpa [S0] using hS0
  have he_mem : e ∈ buildPi (fun i => (P i).rects) A B
      (computeDelta (disjPatternFamilyOn A B fs) σCur tCur) :=
    hpi_eq ▸ List.getElem_mem hidx
  obtain ⟨_, ⟨x₀, _, y₀, _, hm₀⟩, _⟩ := buildPi_mem_props P A B _ he_mem
  have hx₀ : e.2.2.A x₀ = true := (Bool.and_eq_true_iff.mp hm₀).1
  have hnot_self : ⟨idx, hidx⟩ ∉ rowDisj := by
    intro hmem
    have hall := decide_eq_true_eq.mp (Finset.mem_filter.mp hmem).2
    have hfal := hall x₀
    simp [hx₀, e] at hfal
  have hsub_row : rowDisj ⊆ Finset.univ.filter fun j : Fin piList.length => j.val ≠ idx := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hjeq => ?_⟩
    have : j = ⟨idx, hidx⟩ := Fin.ext hjeq
    subst this
    exact hnot_self hj
  have hcard_filt :
      (Finset.univ.filter fun j : Fin piList.length => j.val ≠ idx).card = piList.length - 1 := by
    have heq : (Finset.univ.filter fun j : Fin piList.length => j.val ≠ idx) =
        (Finset.univ : Finset (Fin piList.length)).erase ⟨idx, hidx⟩ := by
      ext j
      simp [Fin.ext_iff]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hrow_card : rowDisj.card = (piList.filter fun e' =>
      decide (∀ x' : X, !(e.2.2.A x' && e'.2.2.A x'))).length := by
    let q : (Finset (Fin m) × Nat × BoolRect X Y) → Bool := fun e' =>
      decide (∀ x' : X, !(e.2.2.A x' && e'.2.2.A x'))
    simpa [rowDisj, q] using card_filter_fin_eq_list_filter q piList
  have hPiA_cnt : piList.length ≤ 2 * rowDisj.card + 1 := by
    rw [hrow_card]
    simpa [isPiA, e] using decide_eq_true_eq.mp hPiA
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_row, hcard_filt] at hle_S
  omega

-- Halving bound in Bob's `Π_B` branch of `psiAux_correct`.
private theorem psi_piB_halving {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : Nat}
    (fs : Fin m → X → Y → Bool) (P : ∀ i : Fin m, UnambigRectPartition (fs i) true)
    (A : Finset X) (B : Finset Y) (σCur : Finset (Fin m)) (tCur : Nat)
    (piList : List (Finset (Fin m) × Nat × BoolRect X Y))
    (ht : tCur = computeMaxInter (disjPatternFamilyOn A B fs) σCur)
    (hpi_eq : piList = buildPi (fun i => (P i).rects) A B
      (computeDelta (disjPatternFamilyOn A B fs) σCur tCur))
    (idx : Nat) (hidx : idx < piList.length)
    (hPiB : isPiB piList (piList[idx]'hidx) = true)
    (ht' : tCur = computeMaxInter (disjPatternFamilyOn
      (A.filter fun x' => !(piList[idx]'hidx).2.2.A x')
      (B.filter fun y' => (piList[idx]'hidx).2.2.B y') fs) σCur) :
    (buildPi (fun i => (P i).rects)
      (A.filter fun x' => !(piList[idx]'hidx).2.2.A x')
      (B.filter fun y' => (piList[idx]'hidx).2.2.B y')
      (computeDelta (disjPatternFamilyOn
        (A.filter fun x' => !(piList[idx]'hidx).2.2.A x')
        (B.filter fun y' => (piList[idx]'hidx).2.2.B y') fs) σCur tCur)).length ≤
    piList.length / 2 := by
  let e := piList[idx]'hidx
  let A' := A.filter fun x' => !e.2.2.A x'
  let B' := B.filter fun y' => e.2.2.B y'
  change (buildPi (fun i => (P i).rects) A' B'
    (computeDelta (disjPatternFamilyOn A' B' fs) σCur tCur)).length ≤ piList.length / 2
  let colDisj : Finset (Fin piList.length) :=
    Finset.univ.filter fun j : Fin piList.length =>
      decide (∀ y' : Y, !(e.2.2.B y' && (piList[j]'j.isLt).2.2.B y'))
  let S : Finset (Fin piList.length) :=
    (Finset.univ.filter fun j : Fin piList.length => j.val ≠ idx) \ colDisj
  have hle_S :
      (buildPi (fun i => (P i).rects) A' B'
        (computeDelta (disjPatternFamilyOn A' B' fs) σCur tCur)).length ≤ S.card := by
    have hraw := buildPi_length_le_card_allowed P A' A B' B σCur tCur
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) ht ht'
    let S0 : Finset (Fin (buildPi (fun i => (P i).rects) A B
        (computeDelta (disjPatternFamilyOn A B fs) σCur tCur)).length) :=
      S.map ⟨fun j => ⟨j.val, hpi_eq ▸ j.isLt⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
    have hS0 := hraw S0 (by
      intro e' he'
      obtain ⟨_, ⟨x₀, hx₀, y₀, hy₀, hm₀⟩, _⟩ := buildPi_mem_props P A' B' _ he'
      have hx₀A : x₀ ∈ A := (Finset.mem_filter.mp hx₀).1
      have hy₀B : y₀ ∈ B := (Finset.mem_filter.mp hy₀).1
      have hx₀e : e.2.2.A x₀ = false := by simpa using (Finset.mem_filter.mp hx₀).2
      have hy₀e : e.2.2.B y₀ = true := (Finset.mem_filter.mp hy₀).2
      have hpat_card : (disjPatternAt fs x₀ y₀ ∩ σCur).card = tCur :=
        mem_buildPi_sub_pat_card P (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          σCur tCur ht ht' he' hx₀ hy₀ hm₀
      have hcov := (buildPi_nonempty_and_covers P A B σCur).1 x₀ hx₀A y₀ hy₀B
        (hpat_card.trans ht)
      rw [← ht, ← hpi_eq] at hcov
      obtain ⟨e_par, he_par, hm_par⟩ := hcov
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he_par
      have hj_ne : j ≠ idx := by
        intro heq
        subst heq
        have hAx : e.2.2.A x₀ = true := (Bool.and_eq_true_iff.mp hm_par).1
        rw [hx₀e] at hAx
        cases hAx
      have hj_ncol : ⟨j, hj⟩ ∉ colDisj := by
        intro hmem
        have hall := decide_eq_true_eq.mp (Finset.mem_filter.mp hmem).2
        have hfal := hall y₀
        have hy₀j : (piList[j]'hj).2.2.B y₀ = true := (Bool.and_eq_true_iff.mp hm_par).2
        simp [hy₀e, hy₀j] at hfal
      have hjS : (⟨j, hj⟩ : Fin piList.length) ∈ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ne⟩, hj_ncol⟩
      refine ⟨x₀, hx₀, y₀, hy₀, hm₀, ⟨j, hpi_eq ▸ hj⟩, ?_,
        Finset.mem_map.mpr ⟨⟨j, hj⟩, hjS, rfl⟩⟩
      have hcongr : ∀ (l₁ l₂ : List (Finset (Fin m) × Nat × BoolRect X Y))
          (_ : l₁ = l₂) (h1 : j < l₁.length) (h2 : j < l₂.length),
          l₁[(⟨j, h1⟩ : Fin l₁.length)] = l₂[j]'h2 := by
        rintro l₁ _ rfl h1 h2; rfl
      rw [hcongr _ _ hpi_eq.symm _ hj]
      exact hm_par)
    simpa [S0] using hS0
  have he_mem : e ∈ buildPi (fun i => (P i).rects) A B
      (computeDelta (disjPatternFamilyOn A B fs) σCur tCur) :=
    hpi_eq ▸ List.getElem_mem hidx
  obtain ⟨_, ⟨x₀, _, y₀, _, hm₀⟩, _⟩ := buildPi_mem_props P A B _ he_mem
  have hy₀ : e.2.2.B y₀ = true := (Bool.and_eq_true_iff.mp hm₀).2
  have hnot_self : ⟨idx, hidx⟩ ∉ colDisj := by
    intro hmem
    have hall := decide_eq_true_eq.mp (Finset.mem_filter.mp hmem).2
    have hfal := hall y₀
    simp [hy₀, e] at hfal
  have hsub_col : colDisj ⊆ Finset.univ.filter fun j : Fin piList.length => j.val ≠ idx := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hjeq => ?_⟩
    have : j = ⟨idx, hidx⟩ := Fin.ext hjeq
    subst this
    exact hnot_self hj
  have hcard_filt :
      (Finset.univ.filter fun j : Fin piList.length => j.val ≠ idx).card = piList.length - 1 := by
    have heq : (Finset.univ.filter fun j : Fin piList.length => j.val ≠ idx) =
        (Finset.univ : Finset (Fin piList.length)).erase ⟨idx, hidx⟩ := by
      ext j
      simp [Fin.ext_iff]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcol_card : colDisj.card = (piList.filter fun e' =>
      decide (∀ y' : Y, !(e.2.2.B y' && e'.2.2.B y'))).length := by
    let q : (Finset (Fin m) × Nat × BoolRect X Y) → Bool := fun e' =>
      decide (∀ y' : Y, !(e.2.2.B y' && e'.2.2.B y'))
    simpa [colDisj, q] using card_filter_fin_eq_list_filter q piList
  have hPiB_cnt : piList.length ≤ 2 * colDisj.card + 1 := by
    rw [hcol_card]
    simpa [isPiB, e] using decide_eq_true_eq.mp hPiB
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_col, hcard_filt] at hle_S
  omega

-- Halving bound in the fallback (both `Π_A` and `Π_B` miss) branch of `psiAux_correct`.
private theorem psi_none_halving {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m : Nat}
    (fs : Fin m → X → Y → Bool) (P : ∀ i : Fin m, UnambigRectPartition (fs i) true)
    (A : Finset X) (B : Finset Y) (σCur : Finset (Fin m)) (tCur : Nat)
    (piList : List (Finset (Fin m) × Nat × BoolRect X Y))
    (ht : tCur = computeMaxInter (disjPatternFamilyOn A B fs) σCur)
    (hpi_eq : piList = buildPi (fun i => (P i).rects) A B
      (computeDelta (disjPatternFamilyOn A B fs) σCur tCur))
    (hdisj_pi : PairwiseDisjointRects (piList.map (·.2.2)))
    (ht' : tCur = computeMaxInter (disjPatternFamilyOn
      (A.filter fun x' => !(piList.any fun e => isPiA piList e && e.2.2.A x'))
      (B.filter fun y' => !(piList.any fun e => isPiB piList e && e.2.2.B y')) fs) σCur) :
    (buildPi (fun i => (P i).rects)
      (A.filter fun x' => !(piList.any fun e => isPiA piList e && e.2.2.A x'))
      (B.filter fun y' => !(piList.any fun e => isPiB piList e && e.2.2.B y'))
      (computeDelta (disjPatternFamilyOn
        (A.filter fun x' => !(piList.any fun e => isPiA piList e && e.2.2.A x'))
        (B.filter fun y' => !(piList.any fun e => isPiB piList e && e.2.2.B y')) fs)
        σCur tCur)).length ≤ piList.length / 2 := by
  let A' := A.filter fun x' => !(piList.any fun e => isPiA piList e && e.2.2.A x')
  let B' := B.filter fun y' => !(piList.any fun e => isPiB piList e && e.2.2.B y')
  have hle_0 := buildPi_length_le_card_allowed P A' A B' B σCur tCur
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) ht ht' ∅ (by
      intro e' he'
      obtain ⟨_, ⟨x₀, hx₀, y₀, hy₀, hm₀⟩, _⟩ := buildPi_mem_props P A' B' _ he'
      have hx₀A : x₀ ∈ A := (Finset.mem_filter.mp hx₀).1
      have hy₀B : y₀ ∈ B := (Finset.mem_filter.mp hy₀).1
      have hpat_card : (disjPatternAt fs x₀ y₀ ∩ σCur).card = tCur :=
        mem_buildPi_sub_pat_card P (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          σCur tCur ht ht' he' hx₀ hy₀ hm₀
      have hcov := (buildPi_nonempty_and_covers P A B σCur).1 x₀ hx₀A y₀ hy₀B
        (hpat_card.trans ht)
      rw [← ht, ← hpi_eq] at hcov
      obtain ⟨e_par, he_par, hm_par⟩ := hcov
      exfalso
      rcases pi_eq_piA_union_piB piList hdisj_pi he_par with hpiA | hpiB
      · have hx₀_not := (Finset.mem_filter.mp hx₀).2
        have hany_true : (piList.any fun e => isPiA piList e && e.2.2.A x₀) = true :=
          List.any_eq_true.mpr ⟨e_par, he_par, by
            rw [hpiA, (Bool.and_eq_true_iff.mp hm_par).1]; rfl⟩
        rw [hany_true] at hx₀_not
        cases hx₀_not
      · have hy₀_not := (Finset.mem_filter.mp hy₀).2
        have hany_true : (piList.any fun e => isPiB piList e && e.2.2.B y₀) = true :=
          List.any_eq_true.mpr ⟨e_par, he_par, by
            rw [hpiB, (Bool.and_eq_true_iff.mp hm_par).2]; rfl⟩
        rw [hany_true] at hy₀_not
        cases hy₀_not)
  simp only [Finset.card_empty] at hle_0
  exact Nat.le_trans hle_0 (Nat.zero_le _)

/-- Core correctness theorem for `psiAux` under the 4-level budget invariant. -/
private theorem psiAux_correct {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {m k ℓ : Nat} (hm : 0 < m)
    (fs : Fin m → X → Y → Bool) (P : ∀ i : Fin m, UnambigRectPartition (fs i) true)
    (hP : ∀ i, (P i).rects.length ≤ 2 ^ k)
    (hΓ_top : (disjPatternFamily fs).card ≤ 2 ^ ℓ)
    (x : X) (y : Y) :
    ∀ (fuel : Nat) (A : Finset X) (B : Finset Y) (sPrev : Nat) (σPrev : Finset (Fin m))
      (sRem sigRem tRem piRem : Nat),
      x ∈ A → y ∈ B →
      1 ≤ sPrev →
      (∀ γ ∈ disjPatternFamilyOn A B fs, γ.card ≤ sPrev) →
      sPrev ≤ 2 ^ sRem →
      missHeavyCount (disjPatternFamilyOn A B fs) sPrev σPrev < 2 ^ sigRem →
      (∀ γ ∈ disjPatternFamilyOn A B fs, (γ ∩ σPrev).card ≤ ℓ + 25) →
      (¬(∀ γ ∈ disjPatternFamilyOn A B fs, Disjoint γ σPrev) →
        computeMaxInter (disjPatternFamilyOn A B fs) σPrev ≤ tRem ∧
        (buildPi (fun i => (P i).rects) A B (computeDelta (disjPatternFamilyOn A B fs) σPrev
          (computeMaxInter (disjPatternFamilyOn A B fs) σPrev))).length < 2 ^ (piRem + 1)) →
      psiBudget k ℓ sRem sigRem tRem piRem < fuel →
      match (psiAux hm fs (fun i => (P i).rects) k ℓ fuel A B sPrev σPrev).eval x y with
      | some i => fs i x y = true
      | none => ∀ i : Fin m, fs i x y = false := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfuel; omega
  | succ fuel ih =>
      intro A B sPrev σPrev sRem sigRem tRem piRem hxA hyB hs_pos hs_ub hs_rem
        hσ_miss hσ_ub htpi hfuel
      let Γ := disjPatternFamilyOn A B fs
      change ∀ γ ∈ Γ, γ.card ≤ sPrev at hs_ub
      change missHeavyCount Γ sPrev σPrev < 2 ^ sigRem at hσ_miss
      change ∀ γ ∈ Γ, (γ ∩ σPrev).card ≤ ℓ + 25 at hσ_ub
      change (¬(∀ γ ∈ Γ, Disjoint γ σPrev) →
        computeMaxInter Γ σPrev ≤ tRem ∧
        (buildPi (fun i => (P i).rects) A B
          (computeDelta Γ σPrev (computeMaxInter Γ σPrev))).length < 2 ^ (piRem + 1)) at htpi
      rw [psiAux_succ_eq]
      have hΓ_sub : Γ ⊆ disjPatternFamily fs :=
        disjPatternFamilyOn_subset_of_subset (Finset.subset_univ _) (Finset.subset_univ _) fs
      have hΓ_card : Γ.card ≤ 2 ^ ℓ := le_trans (Finset.card_le_card hΓ_sub) hΓ_top
      have hΓ_ne : Γ.Nonempty := ⟨disjPatternAt fs x y, mem_disjPatternFamilyOn.mpr ⟨x, hxA, y, hyB, rfl⟩⟩
      by_cases hhalt : Γ = ∅ ∨ Γ = {∅}
      · have hhalt' : disjPatternFamilyOn A B fs = ∅ ∨ disjPatternFamilyOn A B fs = {∅} := hhalt
        simp only [hhalt', ↓reduceIte, DetCommProtocol.eval]
        intro i
        rcases hhalt with h0 | h1
        · exact absurd h0 hΓ_ne.ne_empty
        · have hpat : disjPatternAt fs x y = ∅ := by
            have hmem : disjPatternAt fs x y ∈ Γ := mem_disjPatternFamilyOn.mpr ⟨x, hxA, y, hyB, rfl⟩
            rw [h1, Finset.mem_singleton] at hmem
            exact hmem
          by_contra htrue
          have hfalse : fs i x y = true := Bool.eq_true_of_not_eq_false htrue
          have hi : i ∈ disjPatternAt fs x y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfalse⟩
          rw [hpat] at hi
          cases hi
      · have hhalt' : ¬(disjPatternFamilyOn A B fs = ∅ ∨ disjPatternFamilyOn A B fs = {∅}) := hhalt
        simp only [hhalt', ↓reduceIte]
        have hΓ_nonempty_pat : ∃ γ ∈ Γ, γ.Nonempty := by
          by_contra hno
          push Not at hno
          have heq : Γ = {∅} := by
            ext γ
            simp only [Finset.mem_singleton]
            constructor
            · intro hγ; exact hno γ hγ
            · intro h; subst h
              obtain ⟨γ₀, hγ₀⟩ := hΓ_ne
              have h0 := hno γ₀ hγ₀
              rwa [h0] at hγ₀
          exact hhalt (Or.inr heq)
        let sCur :=
          if (∀ γ ∈ Γ, Disjoint γ σPrev) ∧ ¬(heavyPatSet Γ sPrev).Nonempty then
            maxPatCard Γ
          else sPrev
        let σCur :=
          if ∀ γ ∈ Γ, Disjoint γ σPrev then pickSigma sCur Γ else σPrev
        let tCur := computeMaxInter Γ σCur
        let Δ := computeDelta Γ σCur tCur
        let piList := buildPi (fun i => (P i).rects) A B Δ
        change match (psiRoundProto hm k ℓ (psiAux hm fs (fun i => (P i).rects) k ℓ fuel)
            A B sCur σCur piList).eval x y with
          | some i => fs i x y = true
          | none => ∀ i : Fin m, fs i x y = false
        -- Establish the post-Step-4 budgets `(sRem', sigRem', tRem', piRem')` and invariants.
        have hpost := psiStep4_invariants fs P hP hΓ_top A B sPrev σPrev sRem sigRem tRem piRem
          sCur σCur tCur piList rfl rfl rfl rfl
          hΓ_ne hΓ_nonempty_pat hs_pos hs_ub hs_rem hσ_miss hσ_ub htpi
        obtain ⟨sRem', sigRem', tRem', piRem', hbd_le, hs_pos', hs_ub', hs_rem',
          hσ_miss', hσ_bd', ht_ge1, ht_ub', hpi_ge1, hpi_lt⟩ := hpost
        change ∀ γ ∈ Γ, γ.card ≤ sCur at hs_ub'
        change missHeavyCount Γ sCur σCur < 2 ^ sigRem' at hσ_miss'
        change ∀ γ ∈ Γ, (γ ∩ σCur).card ≤ ℓ + 25 at hσ_bd'
        have hdisj_pi : PairwiseDisjointRects (piList.map (·.2.2)) :=
          buildPi_pairwiseDisjoint P A B σCur tCur rfl
        have hpi_le_step : Nat.clog 2 piList.length ≤ psiPiStepBound k ℓ := by
          have hle := buildPi_length_le P hP A B σCur tCur hΓ_card
          have htk : tCur * k + ℓ ≤ psiPiStepBound k ℓ := by
            dsimp only [psiPiStepBound]
            have h1 : tCur ≤ ℓ + 25 := by
              dsimp only [tCur, computeMaxInter]
              exact Finset.sup_le hσ_bd'
            calc tCur * k + ℓ
                ≤ (ℓ + 25) * k + ℓ := by gcongr
              _ ≤ 25 * (k + 1) * (ℓ + 1) := by nlinarith
          exact le_trans (Nat.clog_mono_right 2 hle)
            (le_trans (Nat.clog_pow 2 (tCur * k + ℓ) (by decide)).le htk)
        have hbUsed : min (Nat.clog 2 piList.length) (psiPiStepBound k ℓ) = Nat.clog 2 piList.length :=
          Nat.min_eq_left hpi_le_step
        -- Helper to deduce all recursive invariants whenever `(x ∈ A', y ∈ B')` and `(A' ⊆ A, B' ⊆ B)`.
        have hrec_step :
            ∀ (A' : Finset X) (B' : Finset Y),
              A' ⊆ A → B' ⊆ B → x ∈ A' → y ∈ B' →
              (tCur = computeMaxInter (disjPatternFamilyOn A' B' fs) σCur →
                (buildPi (fun i => (P i).rects) A' B'
                  (computeDelta (disjPatternFamilyOn A' B' fs) σCur tCur)).length ≤
                piList.length / 2) →
              match (psiAux hm fs (fun i => (P i).rects) k ℓ fuel A' B' sCur σCur).eval x y with
              | some i => fs i x y = true
              | none => ∀ i : Fin m, fs i x y = false := by
          intro A' B' hA' hB' hxA' hyB' hpi_half
          let Γ' := disjPatternFamilyOn A' B' fs
          have hΓ'_sub : Γ' ⊆ Γ := disjPatternFamilyOn_subset_of_subset hA' hB' fs
          have hs_ub_next : ∀ γ ∈ Γ', γ.card ≤ sCur := fun γ hγ => hs_ub' γ (hΓ'_sub hγ)
          have hσ_ub_next : ∀ γ ∈ Γ', (γ ∩ σCur).card ≤ ℓ + 25 :=
            fun γ hγ => hσ_bd' γ (hΓ'_sub hγ)
          have hσ_miss_next : missHeavyCount Γ' sCur σCur < 2 ^ sigRem' := by
            refine lt_of_le_of_lt (Finset.card_le_card ?_) hσ_miss'
            intro γ hγ
            simp only [Finset.mem_filter, heavyPatSet] at hγ ⊢
            exact ⟨⟨hΓ'_sub hγ.1.1, hγ.1.2⟩, hγ.2⟩
          by_cases ht_drop : computeMaxInter Γ' σCur < tCur
          · have htre_pos : 1 ≤ tRem' := le_trans ht_ge1 ht_ub'
            have hnext_fuel :
                psiBudget k ℓ sRem' sigRem' (tRem' - 1) (psiPiStepBound k ℓ) < fuel := by
              have hdrop :
                  psiBudget k ℓ sRem' sigRem' (tRem' - 1) (psiPiStepBound k ℓ) <
                  psiBudget k ℓ sRem' sigRem' tRem' piRem' := by
                dsimp only [psiBudget]
                have h1 : (sRem' * (ℓ + 1) + sigRem') * (ℓ + 25 + 1) + (tRem' - 1) + 1 ≤
                    (sRem' * (ℓ + 1) + sigRem') * (ℓ + 25 + 1) + tRem' := by omega
                have h2 := Nat.mul_le_mul_right (psiPiStepBound k ℓ + 1) h1
                rw [Nat.add_mul, Nat.one_mul] at h2
                omega
              omega
            refine ih A' B' sCur σCur sRem' sigRem' (tRem' - 1) (psiPiStepBound k ℓ)
              hxA' hyB' hs_pos' hs_ub_next hs_rem' hσ_miss_next hσ_ub_next ?_ hnext_fuel
            intro _
            have hΓ'_card : Γ'.card ≤ 2 ^ ℓ := le_trans (Finset.card_le_card hΓ'_sub) hΓ_card
            have hle_t : computeMaxInter Γ' σCur ≤ tRem' - 1 := by omega
            have hpi_le := buildPi_length_le P hP A' B' σCur (computeMaxInter Γ' σCur) hΓ'_card
            have h1 : computeMaxInter Γ' σCur ≤ ℓ + 25 := by
              dsimp only [computeMaxInter]
              exact Finset.sup_le hσ_ub_next
            have htk : computeMaxInter Γ' σCur * k + ℓ ≤ psiPiStepBound k ℓ := by
              dsimp only [psiPiStepBound]
              calc computeMaxInter Γ' σCur * k + ℓ
                  ≤ (ℓ + 25) * k + ℓ := by gcongr
                _ ≤ 25 * (k + 1) * (ℓ + 1) := by nlinarith
            have hpow : 2 ^ (computeMaxInter Γ' σCur * k + ℓ) < 2 ^ (psiPiStepBound k ℓ + 1) :=
              Nat.pow_lt_pow_right (by decide) (by omega)
            exact ⟨hle_t, lt_of_le_of_lt hpi_le hpow⟩
          · have ht_le : computeMaxInter Γ' σCur ≤ tCur :=
              Finset.sup_mono hΓ'_sub
            have ht_eq : computeMaxInter Γ' σCur = tCur := by omega
            by_cases htrig' : ∀ γ ∈ Γ', Disjoint γ σCur
            · exfalso
              have hzero : computeMaxInter Γ' σCur = 0 := by
                dsimp only [computeMaxInter]
                refine Finset.sup_eq_zero.mpr fun γ hγ => ?_
                rw [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
                exact htrig' γ hγ
              omega
            · have hpi_half' := hpi_half ht_eq.symm
              have hΓ'_ne : Γ'.Nonempty :=
                ⟨disjPatternAt fs x y, mem_disjPatternFamilyOn.mpr ⟨x, hxA', y, hyB', rfl⟩⟩
              have hpi'_pos : 1 ≤ (buildPi (fun i => (P i).rects) A' B'
                  (computeDelta Γ' σCur (computeMaxInter Γ' σCur))).length :=
                (buildPi_nonempty_and_covers P A' B' σCur).2 hΓ'_ne
              have hpi'_rw : (buildPi (fun i => (P i).rects) A' B'
                  (computeDelta Γ' σCur (computeMaxInter Γ' σCur))).length ≤ piList.length / 2 := by
                rw [ht_eq]; exact hpi_half'
              have hpi_rem_pos : 1 ≤ piRem' := by
                by_contra h0
                have hp0 : piRem' = 0 := by omega
                rw [hp0, zero_add, pow_one] at hpi_lt
                omega
              have hpi'_lt : (buildPi (fun i => (P i).rects) A' B'
                  (computeDelta Γ' σCur (computeMaxInter Γ' σCur))).length <
                  2 ^ ((piRem' - 1) + 1) := by
                have h2p : 2 ^ (piRem' + 1) = 2 * 2 ^ ((piRem' - 1) + 1) := by
                  calc 2 ^ (piRem' + 1)
                      = 2 ^ (((piRem' - 1) + 1) + 1) := by congr 1; omega
                    _ = 2 ^ ((piRem' - 1) + 1) * 2 := Nat.pow_succ _ _
                    _ = 2 * 2 ^ ((piRem' - 1) + 1) := Nat.mul_comm _ _
                omega
              have hnext_fuel :
                  psiBudget k ℓ sRem' sigRem' tRem' (piRem' - 1) < fuel := by
                have hdrop :
                    psiBudget k ℓ sRem' sigRem' tRem' (piRem' - 1) <
                    psiBudget k ℓ sRem' sigRem' tRem' piRem' := by
                  dsimp only [psiBudget]; omega
                omega
              refine ih A' B' sCur σCur sRem' sigRem' tRem' (piRem' - 1)
                hxA' hyB' hs_pos' hs_ub_next hs_rem' hσ_miss_next hσ_ub_next ?_ hnext_fuel
              intro _
              exact ⟨le_trans ht_le ht_ub', hpi'_lt⟩
        -- Evaluate the protocol at round `fuel + 1`.
        dsimp only [psiRoundProto, DetCommProtocol.eval]
        by_cases ha_some : (piList.findIdx? fun e => isPiA piList e && e.2.2.A x).isSome = true
        · have ha_ex : ∃ idx, (piList.findIdx? fun e => isPiA piList e && e.2.2.A x) = some idx := by
            cases h : (piList.findIdx? fun e => isPiA piList e && e.2.2.A x) with
            | none => simp [h] at ha_some
            | some idx => exact ⟨idx, rfl⟩
          obtain ⟨idx, ha⟩ := ha_ex
          simp only [ha_some, ↓reduceIte]
          rw [sendFinAlice_eval]
          obtain ⟨hidx, hpred⟩ := findIdx_some_get _ piList ha
          have hlt2 : idx < 2 ^ (min (Nat.clog 2 piList.length) (psiPiStepBound k ℓ)) := by
            rw [hbUsed]
            exact lt_of_lt_of_le hidx (Nat.le_pow_clog (by decide) piList.length)
          simp only [ha, Option.getD_some, hlt2, ↓reduceDIte, hidx]
          dsimp only [DetCommProtocol.eval]
          have hA : (piList[idx]'hidx).2.2.A x = true := (Bool.and_eq_true_iff.mp hpred).2
          have hPiA : isPiA piList (piList[idx]'hidx) = true := (Bool.and_eq_true_iff.mp hpred).1
          by_cases hB : (piList[idx]'hidx).2.2.B y = true
          · simp only [hB, ↓reduceIte]
            have he_mem := List.getElem_mem hidx
            obtain ⟨hδ, _, hsound⟩ := buildPi_mem_props P A B Δ he_mem
            have hne_δ : (piList[idx]'hidx).1.Nonempty := by
              have hc : (piList[idx]'hidx).1.card = tCur := (Finset.mem_filter.mp hδ).2
              exact Finset.card_pos.mp (by omega)
            have hpw : pickWitness hm (piList[idx]'hidx).1 ∈ (piList[idx]'hidx).1 := by
              dsimp only [pickWitness]
              simp only [hne_δ, ↓reduceDIte]
              exact Finset.min'_mem _ hne_δ
            have hmem_e : (piList[idx]'hidx).2.2.mem x y = true := by
              simp [BoolRect.mem, hA, hB]
            exact (hsound x y hmem_e).2.2 (pickWitness hm (piList[idx]'hidx).1) hpw
          · have hBf : (piList[idx]'hidx).2.2.B y = false := Bool.eq_false_iff.mpr hB
            simp only [hB]
            let A' := A.filter fun x' => (piList[idx]'hidx).2.2.A x'
            let B' := B.filter fun y' => !(piList[idx]'hidx).2.2.B y'
            exact hrec_step A' B' (Finset.filter_subset _ _) (Finset.filter_subset _ _)
              (Finset.mem_filter.mpr ⟨hxA, hA⟩)
              (Finset.mem_filter.mpr ⟨hyB, by simp [hBf]⟩)
              (psi_piA_halving fs P A B σCur tCur piList rfl rfl idx hidx hPiA)
        · have ha : (piList.findIdx? fun e => isPiA piList e && e.2.2.A x) = none := by
            cases h : (piList.findIdx? fun e => isPiA piList e && e.2.2.A x) with
            | none => rfl
            | some idx => simp [h] at ha_some
          have hnoneA : (piList.findIdx? fun e => isPiA piList e && e.2.2.A x).isSome = false := by
            simp [ha]
          simp only [hnoneA, Bool.false_eq_true, ↓reduceIte]
          by_cases hb_some : (piList.findIdx? fun e => isPiB piList e && e.2.2.B y).isSome = true
          · have hb_ex : ∃ idx, (piList.findIdx? fun e => isPiB piList e && e.2.2.B y) = some idx := by
              cases h : (piList.findIdx? fun e => isPiB piList e && e.2.2.B y) with
              | none => simp [h] at hb_some
              | some idx => exact ⟨idx, rfl⟩
            obtain ⟨idx, hb⟩ := hb_ex
            simp only [hb_some, ↓reduceIte]
            rw [sendFinBob_eval]
            obtain ⟨hidx, hpred⟩ := findIdx_some_get _ piList hb
            have hlt2 : idx < 2 ^ (min (Nat.clog 2 piList.length) (psiPiStepBound k ℓ)) := by
              rw [hbUsed]
              exact lt_of_lt_of_le hidx (Nat.le_pow_clog (by decide) piList.length)
            simp only [hb, Option.getD_some, hlt2, ↓reduceDIte, hidx]
            dsimp only [DetCommProtocol.eval]
            have hB : (piList[idx]'hidx).2.2.B y = true := (Bool.and_eq_true_iff.mp hpred).2
            have hPiB : isPiB piList (piList[idx]'hidx) = true := (Bool.and_eq_true_iff.mp hpred).1
            by_cases hA : (piList[idx]'hidx).2.2.A x = true
            · simp only [hA, ↓reduceIte]
              have he_mem := List.getElem_mem hidx
              obtain ⟨hδ, _, hsound⟩ := buildPi_mem_props P A B Δ he_mem
              have hne_δ : (piList[idx]'hidx).1.Nonempty := by
                have hc : (piList[idx]'hidx).1.card = tCur := (Finset.mem_filter.mp hδ).2
                exact Finset.card_pos.mp (by omega)
              have hpw : pickWitness hm (piList[idx]'hidx).1 ∈ (piList[idx]'hidx).1 := by
                dsimp only [pickWitness]
                simp only [hne_δ, ↓reduceDIte]
                exact Finset.min'_mem _ hne_δ
              have hmem_e : (piList[idx]'hidx).2.2.mem x y = true := by
                simp [BoolRect.mem, hA, hB]
              exact (hsound x y hmem_e).2.2 (pickWitness hm (piList[idx]'hidx).1) hpw
            · have hAf : (piList[idx]'hidx).2.2.A x = false := Bool.eq_false_iff.mpr hA
              simp only [hA]
              let A' := A.filter fun x' => !(piList[idx]'hidx).2.2.A x'
              let B' := B.filter fun y' => (piList[idx]'hidx).2.2.B y'
              exact hrec_step A' B' (Finset.filter_subset _ _) (Finset.filter_subset _ _)
                (Finset.mem_filter.mpr ⟨hxA, by simp [hAf]⟩)
                (Finset.mem_filter.mpr ⟨hyB, hB⟩)
                (psi_piB_halving fs P A B σCur tCur piList rfl rfl idx hidx hPiB)
          · have hb : (piList.findIdx? fun e => isPiB piList e && e.2.2.B y) = none := by
              cases h : (piList.findIdx? fun e => isPiB piList e && e.2.2.B y) with
              | none => rfl
              | some idx => simp [h] at hb_some
            have hnoneB : (piList.findIdx? fun e => isPiB piList e && e.2.2.B y).isSome = false := by
              simp [hb]
            simp only [hnoneB, Bool.false_eq_true, ↓reduceIte]
            let A' := A.filter fun x' => !(piList.any fun e => isPiA piList e && e.2.2.A x')
            let B' := B.filter fun y' => !(piList.any fun e => isPiB piList e && e.2.2.B y')
            have hxA' : x ∈ A' := by
              refine Finset.mem_filter.mpr ⟨hxA, ?_⟩
              have hfalse := findIdx_none_forall _ piList ha
              cases hany : piList.any fun e => isPiA piList e && e.2.2.A x with
              | false => rfl
              | true =>
                  exfalso
                  obtain ⟨e, he, hpe⟩ := List.any_eq_true.mp hany
                  have hfal := hfalse e he
                  rw [hpe] at hfal
                  cases hfal
            have hyB' : y ∈ B' := by
              refine Finset.mem_filter.mpr ⟨hyB, ?_⟩
              have hfalse := findIdx_none_forall _ piList hb
              cases hany : piList.any fun e => isPiB piList e && e.2.2.B y with
              | false => rfl
              | true =>
                  exfalso
                  obtain ⟨e, he, hpe⟩ := List.any_eq_true.mp hany
                  have hfal := hfalse e he
                  rw [hpe] at hfal
                  cases hfal
            exact hrec_step A' B' (Finset.filter_subset _ _) (Finset.filter_subset _ _)
              hxA' hyB' (psi_none_halving fs P A B σCur tCur piList rfl rfl hdisj_pi)

/-! ## Section 4: `Corollary 1` (Witness Search) and `Lemma 2` (`PNP_{rect} = PNP = P`) -/

/-- **Corollary 1 (`gavinsky23_corollary1_witness_search`):**
Given any finite family `fs : Fin m → X → Y → Bool` with `∀ i, HasCCCost (fs i) k` and
`|(disjPatternFamily fs)| ≤ 2 ^ ℓ` (for **arbitrary `m`**, including `m ≫ 2 ^ ℓ`), there exists
a deterministic protocol `π : DetCommProtocol X Y (Option (Fin m))` of communication cost at most
`psiCostBound k ℓ = 19000 * (k + 1) ^ 2 * (ℓ + 1) ^ 5` such that:
- `π.eval x y = some i` implies `fs i x y = true`;
- `π.eval x y = none` implies `∀ i, fs i x y = false`. -/
theorem gavinsky23_corollary1_witness_search {X Y : Type} [Fintype X] [Fintype Y]
    {m k ℓ : Nat} (fs : Fin m → X → Y → Bool)
    (hcc : ∀ i : Fin m, HasCCCost (fs i) k)
    (hΓ : (disjPatternFamily fs).card ≤ 2 ^ ℓ) :
    HasRelCCCost (fun x y (o : Option (Fin m)) =>
      match o with
      | some i => fs i x y = true
      | none => ∀ i : Fin m, fs i x y = false) (psiCostBound k ℓ) := by
  classical
  let keep := pruneDisjuncts fs (List.finRange m) []
  have hpack := pruneDisjuncts_length_le_patternCard fs
  let m' := keep.length
  let fs' : Fin m' → X → Y → Bool := fun idx => fs (keep[idx]'idx.isLt)
  have hΓ' : (disjPatternFamily fs').card ≤ 2 ^ ℓ := by
    let proj : Finset (Fin m) → Finset (Fin m') := fun γ =>
      Finset.univ.filter fun idx : Fin m' => keep[idx]'idx.isLt ∈ γ
    have hsub : disjPatternFamily fs' ⊆ (disjPatternFamily fs).image proj := by
      intro γ' hγ'
      obtain ⟨x, _, y, _, rfl⟩ := mem_disjPatternFamilyOn.mp hγ'
      refine Finset.mem_image.mpr ⟨disjPatternAt fs x y,
        mem_disjPatternFamilyOn.mpr ⟨x, Finset.mem_univ _, y, Finset.mem_univ _, rfl⟩, ?_⟩
      ext idx
      simp [proj, disjPatternAt, fs']
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hΓ)
  have hm'_le : m' ≤ 2 ^ ℓ := le_trans hpack.2.2 hΓ
  by_cases hm'_pos : 0 < m'
  · let Γ₁ := disjPatternFamily fs'
    by_cases hhalt : Γ₁ = ∅ ∨ Γ₁ = {∅}
    · refine ⟨.leaf none, by simp [DetCommProtocol.ccCost], fun x y => ?_⟩
      dsimp only [DetCommProtocol.eval]
      intro i
      by_contra htrue
      have hfs_true : fs i x y = true := Bool.eq_true_of_not_eq_false htrue
      obtain ⟨j, hj, hfj⟩ := (hpack.2.1 x y).mp ⟨i, hfs_true⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hj
      rcases hhalt with h0 | h1
      · have hmem : disjPatternAt fs' x y ∈ Γ₁ :=
          mem_disjPatternFamilyOn.mpr ⟨x, Finset.mem_univ _, y, Finset.mem_univ _, rfl⟩
        rw [h0] at hmem
        cases hmem
      · have hmem : disjPatternAt fs' x y ∈ Γ₁ :=
          mem_disjPatternFamilyOn.mpr ⟨x, Finset.mem_univ _, y, Finset.mem_univ _, rfl⟩
        rw [h1, Finset.mem_singleton] at hmem
        have hid : (⟨idx, hidx⟩ : Fin m') ∈ disjPatternAt fs' x y :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj⟩
        rw [hmem] at hid
        cases hid
    · have hpart : ∀ idx : Fin m', ∃ P : UnambigRectPartition (fs' idx) true,
          P.rects.length ≤ 2 ^ k := fun idx =>
        detComm_to_unambigRectPartition true (hcc (keep[idx]'idx.isLt))
      choose P hP using hpart
      have hΓ₁_ne : Γ₁.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        exact hhalt (Or.inl h0)
      have hΓ₁_pos : ∃ γ ∈ Γ₁, γ.Nonempty := by
        by_contra hno
        push Not at hno
        have heq : Γ₁ = {∅} := by
          ext γ
          simp only [Finset.mem_singleton]
          constructor
          · intro hγ; exact hno γ hγ
          · intro h; subst h
            obtain ⟨γ₀, hγ₀⟩ := hΓ₁_ne
            have h0 := hno γ₀ hγ₀
            rwa [h0] at hγ₀
        exact hhalt (Or.inr heq)
      let s₀ := maxPatCard Γ₁
      have hs₀_pos : 1 ≤ s₀ := by
        obtain ⟨γ₀, hγ₀, hne⟩ := hΓ₁_pos
        exact le_trans hne.card_pos (Finset.le_sup (f := Finset.card) hγ₀)
      have hs₀_ub : ∀ γ ∈ Γ₁, γ.card ≤ s₀ := fun γ hγ => Finset.le_sup (f := Finset.card) hγ
      have hs₀_rem : s₀ ≤ 2 ^ ℓ := by
        dsimp only [s₀, maxPatCard]
        refine Finset.sup_le fun γ _ => ?_
        have : γ.card ≤ m' := by simpa using Finset.card_le_univ γ
        omega
      let σ₀ := pickSigma s₀ Γ₁
      have hspec₀ := pickSigma_spec hs₀_pos hs₀_ub
      have hclog : Nat.clog 2 (Γ₁.card + 1) ≤ ℓ + 1 := by
        have hle : Γ₁.card + 1 ≤ 2 ^ ℓ + 1 := Nat.add_le_add_right hΓ' 1
        rw [← clog2_two_pow_add_one ℓ]
        exact Nat.clog_mono_right 2 hle
      have hσ₀_ub : ∀ γ ∈ Γ₁, (γ ∩ σ₀).card ≤ ℓ + 25 := fun γ hγ => by
        dsimp only [σ₀]
        have := hspec₀.1 γ hγ; omega
      have hσ₀_miss : missHeavyCount Γ₁ s₀ σ₀ < 2 ^ ℓ := by
        dsimp only [missHeavyCount]
        have hpart_s :
            ((heavyPatSet Γ₁ s₀).filter fun γ => (γ ∩ σ₀).Nonempty).card +
            ((heavyPatSet Γ₁ s₀).filter fun γ => Disjoint γ σ₀).card =
            (heavyPatSet Γ₁ s₀).card := by
          have hdisj : Disjoint
              ((heavyPatSet Γ₁ s₀).filter fun γ => (γ ∩ σ₀).Nonempty)
              ((heavyPatSet Γ₁ s₀).filter fun γ => Disjoint γ σ₀) := by
            rw [Finset.disjoint_filter]
            intro γ _ h1 h2
            exact (Finset.not_nonempty_iff_eq_empty.mpr
              (Finset.disjoint_iff_inter_eq_empty.mp h2)) h1
          have hun :
              ((heavyPatSet Γ₁ s₀).filter fun γ => (γ ∩ σ₀).Nonempty) ∪
              ((heavyPatSet Γ₁ s₀).filter fun γ => Disjoint γ σ₀) =
              heavyPatSet Γ₁ s₀ := by
            ext γ
            simp only [Finset.mem_union, Finset.mem_filter]
            by_cases hne : (γ ∩ σ₀).Nonempty
            · have hnd : ¬Disjoint γ σ₀ := fun hd =>
                (Finset.not_nonempty_iff_eq_empty.mpr
                  (Finset.disjoint_iff_inter_eq_empty.mp hd)) hne
              simp [hne, hnd]
            · have hd : Disjoint γ σ₀ :=
                Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
              simp [hne, hd]
          have := Finset.card_union_of_disjoint hdisj
          rw [hun] at this
          exact this.symm
        have hle_tot : (heavyPatSet Γ₁ s₀).card ≤ 2 ^ ℓ :=
          le_trans (Finset.card_filter_le _ _) hΓ'
        dsimp only [σ₀] at hpart_s ⊢
        have h2m := hspec₀.2
        omega
      let π' := psiAux hm'_pos fs' (fun i => (P i).rects) k ℓ (psiFuel k ℓ)
        Finset.univ Finset.univ s₀ σ₀
      let π := protMapOut (Option.map fun idx : Fin m' => keep[idx]'idx.isLt) π'
      refine ⟨π, ?_, fun x y => ?_⟩
      · dsimp only [π, π']
        rw [protMapOut_ccCost]
        exact le_trans (psiAux_ccCost_le hm'_pos fs' (fun i => (P i).rects) k ℓ
          (psiFuel k ℓ) Finset.univ Finset.univ s₀ σ₀) (psiFuel_mul_step_le_costBound k ℓ)
      · have hcorr := psiAux_correct hm'_pos fs' P hP hΓ' x y (psiFuel k ℓ)
          Finset.univ Finset.univ s₀ σ₀ ℓ ℓ (ℓ + 25) (psiPiStepBound k ℓ)
          (Finset.mem_univ _) (Finset.mem_univ _) hs₀_pos hs₀_ub hs₀_rem hσ₀_miss hσ₀_ub
          (fun _ => ⟨Finset.sup_le fun γ hγ => hσ₀_ub γ hγ, by
            have hle_pi := buildPi_length_le P hP Finset.univ Finset.univ σ₀
              (computeMaxInter Γ₁ σ₀) hΓ'
            have htk : computeMaxInter Γ₁ σ₀ * k + ℓ ≤ psiPiStepBound k ℓ := by
              dsimp only [psiPiStepBound]
              have h1 : computeMaxInter Γ₁ σ₀ ≤ ℓ + 25 :=
                Finset.sup_le fun γ hγ => hσ₀_ub γ hγ
              calc computeMaxInter Γ₁ σ₀ * k + ℓ
                  ≤ (ℓ + 25) * k + ℓ := by gcongr
                _ ≤ 25 * (k + 1) * (ℓ + 1) := by nlinarith
            exact lt_of_le_of_lt hle_pi (Nat.pow_lt_pow_right (by decide) (by omega))⟩)
          (psiBudget_max_lt_psiFuel k ℓ)
        dsimp only [π]
        rw [protMapOut_eval]
        change match π'.eval x y with
          | some idx => fs' idx x y = true
          | none => ∀ idx : Fin m', fs' idx x y = false at hcorr
        cases hev : π'.eval x y with
        | none =>
            simp only [hev] at hcorr
            simp only [Option.map_none]
            intro i
            by_contra htrue
            have hfs_true : fs i x y = true := Bool.eq_true_of_not_eq_false htrue
            obtain ⟨j, hj, hfj⟩ := (hpack.2.1 x y).mp ⟨i, hfs_true⟩
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hj
            have hfal := hcorr ⟨idx, hidx⟩
            dsimp only [fs'] at hfal
            have hfal' : fs keep[idx] x y = false := hfal
            have hfj' : fs keep[idx] x y = true := hfj
            rw [hfj'] at hfal'
            cases hfal'
        | some idx =>
            simp only [hev] at hcorr
            simp only [Option.map_some]
            exact hcorr
  · have hm'0 : m' = 0 := by omega
    refine ⟨.leaf none, by simp [DetCommProtocol.ccCost], fun x y => ?_⟩
    dsimp only [DetCommProtocol.eval]
    intro i
    by_contra htrue
    have hfs_true : fs i x y = true := Bool.eq_true_of_not_eq_false htrue
    obtain ⟨j, hj, _⟩ := (hpack.2.1 x y).mp ⟨i, hfs_true⟩
    have hnil : pruneDisjuncts fs (List.finRange m) [] = [] :=
      List.eq_nil_of_length_eq_zero hm'0
    rw [hnil] at hj
    cases hj

/-- **Lemma 2 (`gavinsky23_lemma2_patterned_collapse`, two-parameter):**
`HasPatternedDecompCost f k ℓ → HasCCCost f (psiCostBound k ℓ)`. -/
theorem gavinsky23_lemma2_patterned_collapse {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {k ℓ : Nat} (h : HasPatternedDecompCost f k ℓ) :
    HasCCCost f (psiCostBound k ℓ) := by
  obtain ⟨m, fs, hor, hcc, hΓ⟩ := h
  obtain ⟨π, hcost, hrel⟩ := gavinsky23_corollary1_witness_search fs hcc hΓ
  refine ⟨protMapOut Option.isSome π, by rw [protMapOut_ccCost]; exact hcost, fun x y => ?_⟩
  rw [protMapOut_eval]
  have hspec := hrel x y
  cases hev : π.eval x y with
  | none =>
      simp only [hev] at hspec
      simp only [Option.isSome_none]
      symm
      cases hf : f x y with
      | false => rfl
      | true =>
          obtain ⟨i, hi⟩ := (hor x y).mp hf
          rw [hspec i] at hi
          cases hi
  | some i =>
      simp only [hev] at hspec
      simp only [Option.isSome_some]
      exact ((hor x y).mpr ⟨i, hspec⟩).symm

/-- **Lemma 2 (`PNP ⊆ P`, `O((k + 1) ^ 7)`):**
`HasPatternedCost f k → HasCCCost f (psiCostBound k k)`. -/
theorem gavinsky23_pnp_to_pcc {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {k : Nat} (h : HasPatternedCost f k) :
    HasCCCost f (psiCostBound k k) :=
  gavinsky23_lemma2_patterned_collapse h

/-- **Rectangle-Patterned Collapse (`PNP_{rect} ⊆ P`, `O((k + 1) ^ 5)`):**
`HasRectPatternedCost f k → HasCCCost f (psiCostBound 2 k)`. -/
theorem gavinsky23_rect_patterned_to_pcc {X Y : Type} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {k : Nat} (h : HasRectPatternedCost f k) :
    HasCCCost f (psiCostBound 2 k) :=
  gavinsky23_lemma2_patterned_collapse (hasRectPatternedCost_to_hasPatternedDecompCost h)

/-! ## Section 5: Exhaustive Witness Search `Xi` (`Theorem 1`, `O((k + 1)^2 (ℓ + 1)^6)`) -/

/-- Helper protocol selecting a witness `i ∈ I` where `fs i x y = true`, or `none` if none
exists, built directly from `gavinsky23_corollary1_witness_search` via irredundant pruning on
sublist `I.sort (· ≤ ·)`. -/
private theorem corollary1_on_subset {X Y : Type} [Fintype X] [Fintype Y]
    {m k ℓ : Nat} (fs : Fin m → X → Y → Bool) (hcc : ∀ i : Fin m, HasCCCost (fs i) k)
    (hΓ : (disjPatternFamily fs).card ≤ 2 ^ ℓ) (I : Finset (Fin m)) (negate : Bool) :
    ∃ π : DetCommProtocol X Y (Option (Fin m)),
      π.ccCost ≤ psiCostBound k ℓ ∧
      ∀ x y, match π.eval x y with
        | some i => i ∈ I ∧ (if negate then !fs i x y else fs i x y) = true
        | none => ∀ i ∈ I, (if negate then !fs i x y else fs i x y) = false := by
  let L := I.sort (fun a b : Fin m => a ≤ b)
  let gs : Fin L.length → X → Y → Bool := fun idx x y =>
    if negate then !fs (L[idx]'idx.isLt) x y else fs (L[idx]'idx.isLt) x y
  have hcc_g : ∀ idx : Fin L.length, HasCCCost (gs idx) k := fun idx => by
    obtain ⟨πᵢ, hcostᵢ, hcompᵢ⟩ := hcc (L[idx]'idx.isLt)
    cases negate with
    | false => exact ⟨πᵢ, hcostᵢ, fun x y => by simpa [gs] using hcompᵢ x y⟩
    | true =>
        exact ⟨protMapOut (!·) πᵢ, by rw [protMapOut_ccCost]; exact hcostᵢ,
          fun x y => by rw [protMapOut_eval, hcompᵢ x y]; rfl⟩
  have hΓ_g : (disjPatternFamily gs).card ≤ 2 ^ ℓ := by
    let mapFn : Finset (Fin m) → Finset (Fin L.length) := fun γ =>
      Finset.univ.filter fun idx : Fin L.length =>
        if negate then L[idx]'idx.isLt ∉ γ else L[idx]'idx.isLt ∈ γ
    have hsub : disjPatternFamily gs ⊆ (disjPatternFamily fs).image mapFn := by
      intro γ' hγ'
      obtain ⟨x, _, y, _, rfl⟩ := mem_disjPatternFamilyOn.mp hγ'
      refine Finset.mem_image.mpr ⟨disjPatternAt fs x y,
        mem_disjPatternFamilyOn.mpr ⟨x, Finset.mem_univ _, y, Finset.mem_univ _, rfl⟩, ?_⟩
      ext idx
      cases negate <;> simp [mapFn, disjPatternAt, gs]
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le hΓ)
  obtain ⟨π, hcost, hrel⟩ := gavinsky23_corollary1_witness_search gs hcc_g hΓ_g
  refine ⟨protMapOut (Option.map fun idx : Fin L.length => L[idx]'idx.isLt) π,
    by rw [protMapOut_ccCost]; exact hcost, fun x y => ?_⟩
  rw [protMapOut_eval]
  have hspec := hrel x y
  cases hev : π.eval x y with
  | none =>
      simp only [hev] at hspec
      simp only [Option.map_none]
      intro i hi
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp
        ((Finset.mem_sort (fun a b : Fin m => a ≤ b)).mpr hi)
      exact hspec ⟨idx, hidx⟩
  | some idx =>
      simp only [hev] at hspec
      simp only [Option.map_some]
      exact ⟨(Finset.mem_sort (fun a b : Fin m => a ≤ b)).mp (List.getElem_mem idx.isLt), hspec⟩

-- Recursive exhaustive-search protocol `Xi` (`Theorem 1`) halving `|Γ_j|` at every round.
private noncomputable def xiAux {X Y : Type} [Fintype X] [Fintype Y]
    {m k ℓ : Nat} (fs : Fin m → X → Y → Bool) (hcc : ∀ i : Fin m, HasCCCost (fs i) k)
    (hΓ : (disjPatternFamily fs).card ≤ 2 ^ ℓ) :
    Nat → Finset (Finset (Fin m)) → DetCommProtocol X Y (Finset (Fin m))
  | 0, Γ =>
      if hne : Γ.Nonempty then .leaf (Classical.choose hne) else .leaf ∅
  | fuel + 1, Γ =>
      if Γ.card ≤ 1 then
        if hne : Γ.Nonempty then .leaf (Classical.choose hne) else .leaf ∅
      else
        let Wplus : Finset (Fin m) :=
          Finset.univ.filter fun i => Γ.card ≤ 2 * (Γ.filter fun γ => i ∈ γ).card
        let Wminus : Finset (Fin m) := Finset.univ \ Wplus
        let prot1 := Classical.choose (corollary1_on_subset fs hcc hΓ Wminus false)
        let prot2 := Classical.choose (corollary1_on_subset fs hcc hΓ Wplus true)
        protBind prot1 fun o₁ =>
          match o₁ with
          | some i₀ => xiAux fs hcc hΓ fuel (Γ.filter fun γ => i₀ ∈ γ)
          | none =>
              protBind prot2 fun o₂ =>
                match o₂ with
                | some i₀ => xiAux fs hcc hΓ fuel (Γ.filter fun γ => i₀ ∉ γ)
                | none => .leaf Wplus

/-- Communication cost bound for `xiAux`: `ccCost ≤ 2 * fuel * psiCostBound k ℓ`. -/
private theorem xiAux_ccCost_le {X Y : Type} [Fintype X] [Fintype Y]
    {m k ℓ : Nat} (fs : Fin m → X → Y → Bool) (hcc : ∀ i : Fin m, HasCCCost (fs i) k)
    (hΓ : (disjPatternFamily fs).card ≤ 2 ^ ℓ) :
    ∀ (fuel : Nat) (Γ : Finset (Finset (Fin m))),
      (xiAux fs hcc hΓ fuel Γ).ccCost ≤ 2 * fuel * psiCostBound k ℓ
  | 0, Γ => by
      dsimp only [xiAux]
      split_ifs <;> simp [DetCommProtocol.ccCost]
  | fuel + 1, Γ => by
      dsimp only [xiAux]
      by_cases h1 : Γ.card ≤ 1
      · simp only [h1, ↓reduceIte]
        split_ifs <;> simp [DetCommProtocol.ccCost]
      · simp only [h1, ↓reduceIte]
        have hπ₁ : (Classical.choose (corollary1_on_subset fs hcc hΓ
            (Finset.univ \ (Finset.univ.filter fun i =>
              Γ.card ≤ 2 * (Γ.filter fun γ => i ∈ γ).card)) false)).ccCost ≤
            psiCostBound k ℓ :=
          (Classical.choose_spec (corollary1_on_subset fs hcc hΓ _ false)).1
        have hπ₂ : (Classical.choose (corollary1_on_subset fs hcc hΓ
            (Finset.univ.filter fun i =>
              Γ.card ≤ 2 * (Γ.filter fun γ => i ∈ γ).card) true)).ccCost ≤
            psiCostBound k ℓ :=
          (Classical.choose_spec (corollary1_on_subset fs hcc hΓ _ true)).1
        refine le_trans (protBind_ccCost_le (psiCostBound k ℓ + 2 * fuel * psiCostBound k ℓ)
          _ _ fun o₁ => ?_) ?_
        · cases o₁ with
          | some i₀ =>
              exact le_trans (xiAux_ccCost_le fs hcc hΓ fuel _) (Nat.le_add_left _ _)
          | none =>
              refine le_trans (protBind_ccCost_le (2 * fuel * psiCostBound k ℓ)
                _ _ fun o₂ => ?_) (Nat.add_le_add_right hπ₂ _)
              cases o₂ with
              | some i₀ => exact xiAux_ccCost_le fs hcc hΓ fuel _
              | none => simp [DetCommProtocol.ccCost]
        · calc _ + (psiCostBound k ℓ + 2 * fuel * psiCostBound k ℓ)
              ≤ psiCostBound k ℓ + (psiCostBound k ℓ + 2 * fuel * psiCostBound k ℓ) :=
                Nat.add_le_add_right hπ₁ _
            _ = 2 * (fuel + 1) * psiCostBound k ℓ := by ring

/-- Correctness invariant for `xiAux`: if `disjPatternAt fs x y ∈ Γ` and `Γ.card ≤ 2 ^ fuel`,
then `(xiAux fs hcc hΓ fuel Γ).eval x y = disjPatternAt fs x y`. -/
private theorem xiAux_correct {X Y : Type} [Fintype X] [Fintype Y]
    {m k ℓ : Nat} (fs : Fin m → X → Y → Bool) (hcc : ∀ i : Fin m, HasCCCost (fs i) k)
    (hΓ : (disjPatternFamily fs).card ≤ 2 ^ ℓ) (x : X) (y : Y) :
    ∀ (fuel : Nat) (Γ : Finset (Finset (Fin m))),
      disjPatternAt fs x y ∈ Γ → Γ.card ≤ 2 ^ fuel →
      (xiAux fs hcc hΓ fuel Γ).eval x y = disjPatternAt fs x y
  | 0, Γ, hmem, hcard => by
      dsimp only [xiAux]
      have hne : Γ.Nonempty := ⟨disjPatternAt fs x y, hmem⟩
      simp only [hne, ↓reduceDIte, DetCommProtocol.eval]
      have hmin_mem : Classical.choose hne ∈ Γ := Classical.choose_spec hne
      have hcard1 : Γ.card ≤ 1 := by simpa using hcard
      exact Finset.card_le_one.mp hcard1 (Classical.choose hne) hmin_mem
        (disjPatternAt fs x y) hmem
  | fuel + 1, Γ, hmem, hcard => by
      dsimp only [xiAux]
      have hne : Γ.Nonempty := ⟨disjPatternAt fs x y, hmem⟩
      by_cases h1 : Γ.card ≤ 1
      · simp only [h1, ↓reduceIte, hne, ↓reduceDIte, DetCommProtocol.eval]
        exact Finset.card_le_one.mp h1 (Classical.choose hne)
          (Classical.choose_spec hne) (disjPatternAt fs x y) hmem
      · simp only [h1, ↓reduceIte]
        let Wplus : Finset (Fin m) :=
          Finset.univ.filter fun i => Γ.card ≤ 2 * (Γ.filter fun γ => i ∈ γ).card
        let Wminus : Finset (Fin m) := Finset.univ \ Wplus
        have hspec₁ := (Classical.choose_spec (corollary1_on_subset fs hcc hΓ Wminus false)).2 x y
        have hspec₂ := (Classical.choose_spec (corollary1_on_subset fs hcc hΓ Wplus true)).2 x y
        rw [protBind_eval]
        cases hev₁ :
            (Classical.choose (corollary1_on_subset fs hcc hΓ Wminus false)).eval x y with
        | some i₀ =>
            simp only [hev₁] at hspec₁ ⊢
            have hi₀_n : i₀ ∉ Wplus := (Finset.mem_sdiff.mp hspec₁.1).2
            have hlt : 2 * (Γ.filter fun γ => i₀ ∈ γ).card < Γ.card := by
              by_contra hge
              exact hi₀_n (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
            have hmem' : disjPatternAt fs x y ∈ Γ.filter fun γ => i₀ ∈ γ :=
              Finset.mem_filter.mpr ⟨hmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec₁.2⟩⟩
            have hcard' : (Γ.filter fun γ => i₀ ∈ γ).card ≤ 2 ^ fuel := by
              have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by
                calc 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ _ _
                  _ = 2 * 2 ^ fuel := Nat.mul_comm _ _
              omega
            exact xiAux_correct fs hcc hΓ x y fuel _ hmem' hcard'
        | none =>
            simp only [hev₁] at hspec₁ ⊢
            rw [protBind_eval]
            cases hev₂ :
                (Classical.choose (corollary1_on_subset fs hcc hΓ Wplus true)).eval x y with
            | some i₀ =>
                simp only [hev₂] at hspec₂ ⊢
                have hi₀_p : i₀ ∈ Wplus := hspec₂.1
                have hge : Γ.card ≤ 2 * (Γ.filter fun γ => i₀ ∈ γ).card :=
                  (Finset.mem_filter.mp hi₀_p).2
                have hpart : (Γ.filter fun γ => i₀ ∈ γ).card +
                    (Γ.filter fun γ => i₀ ∉ γ).card = Γ.card := by
                  have hdisj : Disjoint (Γ.filter fun γ => i₀ ∈ γ)
                      (Γ.filter fun γ => i₀ ∉ γ) := by
                    rw [Finset.disjoint_filter]; intro γ _ h1 h2; exact h2 h1
                  have hun : (Γ.filter fun γ => i₀ ∈ γ) ∪ (Γ.filter fun γ => i₀ ∉ γ) = Γ := by
                    ext γ
                    simp only [Finset.mem_union, Finset.mem_filter]
                    by_cases h : i₀ ∈ γ <;> simp [h]
                  have := Finset.card_union_of_disjoint hdisj
                  rw [hun] at this
                  exact this.symm
                have hfs_false : fs i₀ x y = false := by simpa using hspec₂.2
                have hmem' : disjPatternAt fs x y ∈ Γ.filter fun γ => i₀ ∉ γ :=
                  Finset.mem_filter.mpr ⟨hmem, fun hi => by
                    have htrue : fs i₀ x y = true := by simpa [disjPatternAt] using hi
                    rw [hfs_false] at htrue; cases htrue⟩
                have hcard' : (Γ.filter fun γ => i₀ ∉ γ).card ≤ 2 ^ fuel := by
                  have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by
                    calc 2 ^ (fuel + 1) = 2 ^ fuel * 2 := Nat.pow_succ _ _
                      _ = 2 * 2 ^ fuel := Nat.mul_comm _ _
                  omega
                exact xiAux_correct fs hcc hΓ x y fuel _ hmem' hcard'
            | none =>
                simp only [hev₂, DetCommProtocol.eval] at hspec₂ ⊢
                ext i
                simp only [disjPatternAt, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hi
                  by_contra hfalse
                  have hi_w : i ∈ Wplus := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
                  have hne : (!fs i x y) = false := hspec₂ i hi_w
                  have htrue : fs i x y = true := by simpa using hne
                  exact hfalse htrue
                · intro hfs_true
                  by_contra hi
                  have hi_nw : i ∉ Wplus := fun hm => hi (Finset.mem_filter.mp hm).2
                  have hwm : i ∈ Wminus := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi_nw⟩
                  have hfalse : fs i x y = false := hspec₁ i hwm
                  rw [hfs_true] at hfalse
                  cases hfalse

/-- **Theorem 1 (`gavinsky23_theorem1_exhaustive_search`, Protocol `Ξ`):**
For any finite family `fs : Fin m → X → Y → Bool` (with **arbitrary `m`**, including `m ≫ 2 ^ ℓ`)
satisfying `∀ i, HasCCCost (fs i) k` and `|(disjPatternFamily fs)| ≤ 2 ^ ℓ`, there exists a
deterministic communication protocol computing `disjPatternAt fs x y = {i | fs i x y = true}` in
at most `xiCostBound k ℓ = 38000 * (k + 1) ^ 2 * (ℓ + 1) ^ 6` bits. -/
theorem gavinsky23_theorem1_exhaustive_search {X Y : Type} [Fintype X] [Fintype Y]
    {m k ℓ : Nat} (fs : Fin m → X → Y → Bool)
    (hcc : ∀ i : Fin m, HasCCCost (fs i) k)
    (hΓ : (disjPatternFamily fs).card ≤ 2 ^ ℓ) :
    HasCCCost (fun x y => disjPatternAt fs x y) (xiCostBound k ℓ) := by
  classical
  refine ⟨xiAux fs hcc hΓ ℓ (disjPatternFamily fs), ?_, fun x y => ?_⟩
  · have h1 := xiAux_ccCost_le fs hcc hΓ ℓ (disjPatternFamily fs)
    have h2 : 2 * ℓ * psiCostBound k ℓ ≤ xiCostBound k ℓ := by
      dsimp only [psiCostBound, xiCostBound]
      have hℓ : ℓ ≤ ℓ + 1 := Nat.le_succ ℓ
      calc 2 * ℓ * (19000 * (k + 1) ^ 2 * (ℓ + 1) ^ 5)
          ≤ 2 * (ℓ + 1) * (19000 * (k + 1) ^ 2 * (ℓ + 1) ^ 5) := by gcongr
        _ = 38000 * (k + 1) ^ 2 * (ℓ + 1) ^ 6 := by ring
    exact le_trans h1 h2
  · exact xiAux_correct fs hcc hΓ x y ℓ (disjPatternFamily fs)
      (mem_disjPatternFamilyOn.mpr ⟨x, Finset.mem_univ _, y, Finset.mem_univ _, rfl⟩) hΓ

end PNP.Gavinsky23PsiCollapseAndSearchCore
