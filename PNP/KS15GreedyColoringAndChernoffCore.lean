/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KS15MultiKicHardPolyCore
import PNP.GKPV12XORCircuitAndChernoffCore
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Greedy Conflict Coloring, `τ_j` Threshold Splitting, & Finite-Hypercube Chernoff Core (`KS '15`)

This module formalizes the structural partitioning, greedy conflict-graph coloring, threshold
splitting (`[KS15-E2]`), and finite-hypercube disjoint-block Chernoff / binomial expectation engine
underlying Section 5 of Neeraj Kayal and Chandan Saha (*Multi-k-ic Depth Three Circuit Lower Bound*,
*STACS 2015*, LIPIcs **30**, pp. 527–539, `https://doi.org/10.4230/LIPIcs.STACS.2015.527`):

1. **Three-Way Gate Partition & Variable Occurrence Double-Counting (`Section 1`, `§5.1`, Eq. (2)):**
   - Splits every product gate `P : List (AffLinearForm F (4 * n))` into `gateP1 P` (`|xSupport| ≤ 1`),
     `gateP2 c k P` (`2 ≤ |xSupport| ≤ c * k`), and `gateP3 c k P` (`max 2 (c * k + 1) ≤ |xSupport|`).
   - Proves `List.Perm` factorization, `occCount` additivity, double-counting
     `rVarCount Q = ∑ x, occCount Q (xVar x) = ∑ ℓ ∈ Q, |xSupport ℓ|`, and `r2 + r3 ≤ 2 * k * n`.
2. **Constructive Greedy Conflict-Graph Coloring (`Section 2`, `§5.2.1`):**
   - Proves `greedy_coloring_exists` for symmetric bounded-degree conflict relations on `Fin m` and
     applies it to `gateP2 c k P` with color bound `q := (k - 1) * (c * k) + 1 ≤ c * k ^ 2`, giving
     pairwise `xSupport`-disjoint color classes `colorClass` whose `flatMap` permutes back to `Q`.
3. **Threshold Splitting with Degenerate Guard (`Section 3`, `§5.2.2`, `[KS15-E2]`, Eqs. (4)–(6)):**
   - Defines `tauThreshold C M thr`, cleanly returning `0` whenever `∑_{l=2}^M m_{l,j} < thr`, and
     unifies both degenerate (`τ_j = 0`) and non-degenerate (`1 ≤ τ_j ≤ M - 1`) cases into a
     single `primeForms` bound `< thr` and `tildeForms` expectation floor `≥ thr / 2^(M - 1)`.
4. **Hypercube Bernoulli Chernoff (`[KS15-E4]`), Disjoint-Block Pushforward, & `Eq. (9)` (`Section 4`):**
   - Proves `(1 + δ) ln(1 + δ) - δ ≥ δ^2 / 3` (`0 ≤ δ ≤ 1`), deriving one-sided `exp(-δ^2 μ / 3)`
     and two-sided `2 * exp(-δ^2 μ / 3)` Chernoff tails over `bernoulliProdIndepDist` and
     `uniformCubeDist`.
   - Establishes exact distribution pushforward from `uniformCubeDist (2 * n)` onto pairwise
     disjoint `xSupport` blocks inside each color class, proving `rCount` expectation bounds,
     two-sided Chernoff tails (`[KS15-E4]`), and the `§5.2.3` weighted sum bound (`Eq. (9)`).
-/

set_option autoImplicit false

namespace PNP.KS15GreedyColoringAndChernoffCore

open scoped BigOperators
open PNP.KNS16ExpanderEvalDimROABPCore
open PNP.KS15MultiKicHardPolyCore
open PNP.GKPV12Depth2And3CodeWireBounds
open PNP.GKPV12XORCircuitAndChernoffCore

/-! ## Section 1: Gate Partition (`P^{(1)}, P^{(2)}, P^{(3)}`), `Perm`, & Double-Counting -/

section GatePartition

/-- Pointwise inequality lifts to `List.map ... |>.sum`. -/
theorem list_map_sum_le {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a List.mem_cons_self)
        (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- General three-way `List.Perm` partition whenever `p₁, p₂, p₃` partition all elements of `L`
into mutually exclusive Boolean buckets. -/
theorem perm_filter_partition_three {α : Type} (L : List α) (p₁ p₂ p₃ : α → Bool)
    (hpart : ∀ a ∈ L,
      (p₁ a = true ∧ p₂ a = false ∧ p₃ a = false) ∨
      (p₁ a = false ∧ p₂ a = true ∧ p₃ a = false) ∨
      (p₁ a = false ∧ p₂ a = false ∧ p₃ a = true)) :
    L.Perm (L.filter p₁ ++ L.filter p₂ ++ L.filter p₃) := by
  induction L with
  | nil => simp
  | cons a L ih =>
      have ha := hpart a List.mem_cons_self
      have ih' := ih fun x hx => hpart x (List.mem_cons_of_mem a hx)
      rcases ha with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [List.filter_cons_of_pos h1, List.filter_cons_of_neg (by simp [h2]),
          List.filter_cons_of_neg (by simp [h3])]
        exact ih'.cons a
      · rw [List.filter_cons_of_neg (by simp [h1]), List.filter_cons_of_pos h2,
          List.filter_cons_of_neg (by simp [h3])]
        have hperm1 : (a :: (L.filter p₁ ++ L.filter p₂ ++ L.filter p₃)).Perm
            (a :: (L.filter p₁ ++ (L.filter p₂ ++ L.filter p₃))) := by
          simp only [List.append_assoc]
          exact List.Perm.refl _
        have hperm2 : (a :: (L.filter p₁ ++ (L.filter p₂ ++ L.filter p₃))).Perm
            (L.filter p₁ ++ a :: (L.filter p₂ ++ L.filter p₃)) :=
          List.perm_middle.symm
        have hperm3 : (L.filter p₁ ++ a :: (L.filter p₂ ++ L.filter p₃)).Perm
            (L.filter p₁ ++ (a :: L.filter p₂) ++ L.filter p₃) := by
          simp only [List.append_assoc, List.cons_append]
          exact List.Perm.refl _
        exact ((ih'.cons a).trans hperm1).trans (hperm2.trans hperm3)
      · rw [List.filter_cons_of_neg (by simp [h1]), List.filter_cons_of_neg (by simp [h2]),
          List.filter_cons_of_pos h3]
        exact (ih'.cons a).trans List.perm_middle.symm

/-- `prodGatePoly` distributes over list append. -/
theorem prodGatePoly_append {F : Type} [CommSemiring F] {N : Nat}
    (L₁ L₂ : List (AffLinearForm F N)) :
    prodGatePoly (L₁ ++ L₂) = prodGatePoly L₁ * prodGatePoly L₂ := by
  unfold prodGatePoly
  rw [List.map_append, List.prod_append]

/-- Permuted lists of affine linear forms compute the exact same polynomial under `prodGatePoly`. -/
theorem prodGatePoly_perm_eq {F : Type} [CommSemiring F] {N : Nat}
    {L₁ L₂ : List (AffLinearForm F N)} (hperm : L₁.Perm L₂) :
    prodGatePoly L₁ = prodGatePoly L₂ := by
  unfold prodGatePoly
  exact (hperm.map AffLinearForm.toMvPoly).prod_eq

/-- Small-support subgate `P^{(1)}`: forms with at most `1` `x`-variable. -/
noncomputable def gateP1 {F : Type} [Zero F] {n : Nat}
    (P : List (AffLinearForm F (4 * n))) : List (AffLinearForm F (4 * n)) := by
  classical
  exact P.filter fun ℓ => decide ((xSupport ℓ).card ≤ 1)

/-- Medium-support subgate `P^{(2)}`: forms with `2 ≤ |xSupport ℓ| ≤ c * k`. -/
noncomputable def gateP2 {F : Type} [Zero F] {n : Nat} (c k : Nat)
    (P : List (AffLinearForm F (4 * n))) : List (AffLinearForm F (4 * n)) := by
  classical
  exact P.filter fun ℓ => decide (2 ≤ (xSupport ℓ).card ∧ (xSupport ℓ).card ≤ c * k)

/-- Large-support subgate `P^{(3)}`: forms with `max 2 (c * k + 1) ≤ |xSupport ℓ|`. -/
noncomputable def gateP3 {F : Type} [Zero F] {n : Nat} (c k : Nat)
    (P : List (AffLinearForm F (4 * n))) : List (AffLinearForm F (4 * n)) := by
  classical
  exact P.filter fun ℓ => decide (max 2 (c * k + 1) ≤ (xSupport ℓ).card)

/-- Three-way `List.Perm` decomposition `P ~ gateP1 P ++ gateP2 c k P ++ gateP3 c k P`. -/
theorem perm_gatePartition {F : Type} [Zero F] {n : Nat} (c k : Nat)
    (P : List (AffLinearForm F (4 * n))) :
    P.Perm (gateP1 P ++ gateP2 c k P ++ gateP3 c k P) := by
  classical
  unfold gateP1 gateP2 gateP3
  refine perm_filter_partition_three P _ _ _ fun ℓ _ => ?_
  by_cases h1 : (xSupport ℓ).card ≤ 1
  · left
    refine ⟨decide_eq_true h1, decide_eq_false (by omega), decide_eq_false (by omega)⟩
  · by_cases h2 : (xSupport ℓ).card ≤ c * k
    · right; left
      refine ⟨decide_eq_false h1, decide_eq_true ⟨by omega, h2⟩, decide_eq_false (by omega)⟩
    · right; right
      refine ⟨decide_eq_false h1, decide_eq_false (by omega), decide_eq_true (by omega)⟩

/-- Every form in `gateP1 P` has `|xSupport ℓ| ≤ 1`. -/
theorem mem_gateP1_card {F : Type} [Zero F] {n : Nat} {P : List (AffLinearForm F (4 * n))}
    {ℓ : AffLinearForm F (4 * n)} (hℓ : ℓ ∈ gateP1 P) : (xSupport ℓ).card ≤ 1 := by
  classical
  unfold gateP1 at hℓ
  exact of_decide_eq_true (List.mem_filter.mp hℓ).2

/-- Every form in `gateP2 c k P` has `2 ≤ |xSupport ℓ| ≤ c * k`. -/
theorem mem_gateP2_card {F : Type} [Zero F] {n : Nat} {c k : Nat}
    {P : List (AffLinearForm F (4 * n))} {ℓ : AffLinearForm F (4 * n)}
    (hℓ : ℓ ∈ gateP2 c k P) : 2 ≤ (xSupport ℓ).card ∧ (xSupport ℓ).card ≤ c * k := by
  classical
  unfold gateP2 at hℓ
  exact of_decide_eq_true (List.mem_filter.mp hℓ).2

/-- Every form in `gateP3 c k P` has `max 2 (c * k + 1) ≤ |xSupport ℓ|`. -/
theorem mem_gateP3_card {F : Type} [Zero F] {n : Nat} {c k : Nat}
    {P : List (AffLinearForm F (4 * n))} {ℓ : AffLinearForm F (4 * n)}
    (hℓ : ℓ ∈ gateP3 c k P) : max 2 (c * k + 1) ≤ (xSupport ℓ).card := by
  classical
  unfold gateP3 at hℓ
  exact of_decide_eq_true (List.mem_filter.mp hℓ).2

/-- `occCount` of any list at `xVar i` equals the count of forms with `i ∈ xSupport ℓ`. -/
theorem occCount_xVar_eq_countP {F : Type} [Zero F] {n : Nat}
    (Q : List (AffLinearForm F (4 * n))) (i : Fin (2 * n)) :
    occCount Q (xVar i) = by classical exact Q.countP fun ℓ => decide (i ∈ xSupport ℓ) := by
  classical
  unfold occCount xSupport
  congr 1
  ext ℓ
  simp

/-- Filtering preserves `IsMultiKicGate k`. -/
theorem isMultiKicGate_filter {F : Type} [Zero F] {N k : Nat}
    (p : AffLinearForm F N → Bool) {P : List (AffLinearForm F N)} (hP : IsMultiKicGate k P) :
    IsMultiKicGate k (P.filter p) := fun v =>
  (occCount_filter_le p P v).trans (hP v)

/-- Additive split of `occCount` across `gateP1`, `gateP2`, `gateP3`. -/
theorem occCount_gate_partition {F : Type} [Zero F] {n : Nat} (c k : Nat)
    (P : List (AffLinearForm F (4 * n))) (v : Fin (4 * n)) :
    occCount P v =
      occCount (gateP1 P) v + occCount (gateP2 c k P) v + occCount (gateP3 c k P) v := by
  classical
  unfold occCount
  rw [(perm_gatePartition c k P).countP_eq, List.countP_append, List.countP_append]

/-- Total `x`-variable occurrences inside a subgate `Q : List (AffLinearForm F (4 * n))`. -/
noncomputable def rVarCount {F : Type} [Zero F] {n : Nat}
    (Q : List (AffLinearForm F (4 * n))) : Nat :=
  ∑ i : Fin (2 * n), occCount Q (xVar i)

/-- Double-counting identity over an arbitrary `x`-variable subset `A`:
`∑ i ∈ A, occCount Q (xVar i) = ∑ ℓ ∈ Q, (xSupport ℓ ∩ A).card`. -/
theorem sum_occCount_subset_eq {F : Type} [Zero F] {n : Nat}
    (Q : List (AffLinearForm F (4 * n))) (A : Finset (Fin (2 * n))) :
    (∑ i ∈ A, occCount Q (xVar i)) = (Q.map fun ℓ => (xSupport ℓ ∩ A).card).sum := by
  classical
  induction Q with
  | nil =>
      simp [occCount]
  | cons ℓ Q ih =>
      simp only [List.map_cons, List.sum_cons]
      have hterm : ∀ i : Fin (2 * n),
          occCount (ℓ :: Q) (xVar i) = occCount Q (xVar i) + if i ∈ xSupport ℓ then 1 else 0 := by
        intro i
        rw [occCount_xVar_eq_countP, occCount_xVar_eq_countP, List.countP_cons]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (of_decide_eq_true h1) h2
        · exact absurd (decide_eq_true h2) h1
        · rfl
      have hsum : (∑ i ∈ A, occCount (ℓ :: Q) (xVar i)) =
          (∑ i ∈ A, occCount Q (xVar i)) + (∑ i ∈ A, if i ∈ xSupport ℓ then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => hterm i
      have hcard : (∑ i ∈ A, if i ∈ xSupport ℓ then 1 else 0) = (xSupport ℓ ∩ A).card := by
        rw [← Finset.card_filter]
        congr 1
        ext i
        simp [Finset.mem_inter, and_comm]
      rw [hsum, ih, hcard, Nat.add_comm]

/-- Double-counting identity across all `2 * n` `x`-variables:
`rVarCount Q = ∑ ℓ ∈ Q, (xSupport ℓ).card`. -/
theorem rVarCount_eq_sum_card_xSupport {F : Type} [Zero F] {n : Nat}
    (Q : List (AffLinearForm F (4 * n))) :
    rVarCount Q = (Q.map fun ℓ => (xSupport ℓ).card).sum := by
  unfold rVarCount
  have h := sum_occCount_subset_eq Q Finset.univ
  simpa using h

/-- For every multi-`k`-ic gate `P`, `r_2 + r_3 ≤ 2 * k * n` (`KS '15 Eq. (2)`). -/
theorem rVarCount_p2_add_p3_le {F : Type} [Zero F] {n : Nat} (c k : Nat)
    {P : List (AffLinearForm F (4 * n))} (hP : IsMultiKicGate k P) :
    rVarCount (gateP2 c k P) + rVarCount (gateP3 c k P) ≤ 2 * k * n := by
  unfold rVarCount
  rw [← Finset.sum_add_distrib]
  have hvar : ∀ i : Fin (2 * n),
      occCount (gateP2 c k P) (xVar i) + occCount (gateP3 c k P) (xVar i) ≤ k := by
    intro i
    have hsum := occCount_gate_partition c k P (xVar i)
    have hle := hP (xVar i)
    omega
  calc
    ∑ i : Fin (2 * n), (occCount (gateP2 c k P) (xVar i) + occCount (gateP3 c k P) (xVar i))
        ≤ ∑ _i : Fin (2 * n), k := Finset.sum_le_sum fun i _ => hvar i
    _ = 2 * k * n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

/-- Every form in `gateP3 c k P` has at least `c * k + 1` `x`-variables (and unconditionally
at least `c * k`), so `(gateP3 c k P).length * (c * k) ≤ rVarCount (gateP3 c k P)`. -/
theorem gateP3_length_mul_le_r3 {F : Type} [Zero F] {n : Nat} (c k : Nat)
    (P : List (AffLinearForm F (4 * n))) :
    (gateP3 c k P).length * (c * k) ≤ rVarCount (gateP3 c k P) := by
  rw [rVarCount_eq_sum_card_xSupport]
  have hsum : ((gateP3 c k P).map fun _ => c * k).sum ≤
      ((gateP3 c k P).map fun ℓ => (xSupport ℓ).card).sum := by
    refine list_map_sum_le (gateP3 c k P) _ _ fun ℓ hℓ => ?_
    have hm := mem_gateP3_card hℓ
    omega
  simpa [List.map_const', List.sum_replicate, smul_eq_mul] using hsum

/-- Submultiplicative split of `evalDim F A (evalUAlgHom A (prodGatePoly P))` across
`gateP1`, `gateP2`, and `gateP3`. -/
theorem evalDim_evalU_gate_le_prod {F : Type} [Field F] {n : Nat} (c k : Nat)
    (A : Finset (Fin (2 * n))) (P : List (AffLinearForm F (4 * n))) :
    evalDim F A (evalUAlgHom A (prodGatePoly P)) ≤
      evalDim F A (prodGatePoly (evalUGate A (gateP1 P))) *
      evalDim F A (prodGatePoly (evalUGate A (gateP2 c k P))) *
      evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P))) := by
  rw [evalUAlgHom_prodGatePoly]
  have hperm : (evalUGate A P).Perm
      (evalUGate A (gateP1 P) ++ evalUGate A (gateP2 c k P) ++ evalUGate A (gateP3 c k P)) := by
    unfold evalUGate
    rw [← List.map_append, ← List.map_append]
    exact (perm_gatePartition c k P).map (restrictX A)
  rw [prodGatePoly_perm_eq hperm, prodGatePoly_append, prodGatePoly_append]
  calc
    evalDim F A (prodGatePoly (evalUGate A (gateP1 P)) *
        prodGatePoly (evalUGate A (gateP2 c k P)) *
        prodGatePoly (evalUGate A (gateP3 c k P)))
        ≤ evalDim F A (prodGatePoly (evalUGate A (gateP1 P)) *
            prodGatePoly (evalUGate A (gateP2 c k P))) *
          evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P))) :=
        ks15_lemma4_evalDim_mul F A _ _
    _ ≤ (evalDim F A (prodGatePoly (evalUGate A (gateP1 P))) *
            evalDim F A (prodGatePoly (evalUGate A (gateP2 c k P)))) *
          evalDim F A (prodGatePoly (evalUGate A (gateP3 c k P))) :=
        Nat.mul_le_mul_right _ (ks15_lemma4_evalDim_mul F A _ _)

end GatePartition

/-! ## Section 2: Constructive Greedy Conflict-Graph Coloring (`§5.2.1`) -/

section GreedyColoring

/-- Constructive greedy graph coloring on `Fin m`: any symmetric Boolean conflict relation with
maximum degree `≤ D` admits a proper `(D + 1)`-coloring. -/
theorem greedy_coloring_exists {m D : Nat} (adj : Fin m → Fin m → Bool)
    (hsym : ∀ i j : Fin m, adj i j = adj j i)
    (hdeg : ∀ i : Fin m, (Finset.univ.filter fun j : Fin m => adj i j = true ∧ j ≠ i).card ≤ D) :
    ∃ col : Fin m → Fin (D + 1), ∀ i j : Fin m, adj i j = true → j ≠ i → col i ≠ col j := by
  have hprefix : ∀ (t : Nat), t ≤ m →
      ∃ col : Fin m → Fin (D + 1),
        ∀ i j : Fin m, i.val < t → j.val < t → adj i j = true → j ≠ i → col i ≠ col j := by
    intro t
    induction t with
    | zero =>
        intro _
        exact ⟨fun _ => 0, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ t ih =>
        intro ht
        obtain ⟨colPrev, hprev⟩ := ih (by omega)
        let i₀ : Fin m := ⟨t, ht⟩
        let nbrs : Finset (Fin m) :=
          Finset.univ.filter fun j : Fin m => j.val < t ∧ adj i₀ j = true
        let used : Finset (Fin (D + 1)) := nbrs.image colPrev
        have hnbr_sub : nbrs ⊆ Finset.univ.filter fun j : Fin m => adj i₀ j = true ∧ j ≠ i₀ := by
          intro j hj
          simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨hj.2, fun hji => by have := congrArg Fin.val hji; dsimp [i₀] at this; omega⟩
        have hcard_lt : used.card < (Finset.univ : Finset (Fin (D + 1))).card := by
          calc used.card
              ≤ nbrs.card := Finset.card_image_le
            _ ≤ (Finset.univ.filter fun j : Fin m => adj i₀ j = true ∧ j ≠ i₀).card :=
                Finset.card_le_card hnbr_sub
            _ ≤ D := hdeg i₀
            _ < D + 1 := Nat.lt_succ_self D
            _ = (Finset.univ : Finset (Fin (D + 1))).card := (Fintype.card_fin (D + 1)).symm
        have hnonempty : (Finset.univ \ used).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff]
          have hsub : used ⊆ Finset.univ := Finset.subset_univ _
          rw [Finset.inter_eq_left.mpr hsub]
          omega
        obtain ⟨c, hc⟩ := hnonempty
        have hc_not : c ∉ used := (Finset.mem_sdiff.mp hc).2
        refine ⟨fun x => if x = i₀ then c else colPrev x, ?_⟩
        intro i j hi hj hadj hne
        by_cases hi0 : i = i₀
        · subst hi0
          have hne' : j ≠ i₀ := hne
          have hjt : j.val < t := by
            have hval : j.val ≠ t := fun hv => hne' (Fin.ext hv)
            omega
          have hmem : j ∈ nbrs := by
            simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hjt, hadj⟩
          have hcol_used : colPrev j ∈ used := Finset.mem_image.mpr ⟨j, hmem, rfl⟩
          simp only [↓reduceIte, hne']
          exact fun hceq => hc_not (hceq ▸ hcol_used)
        · by_cases hj0 : j = i₀
          · subst hj0
            have hit : i.val < t := by
              have hval : i.val ≠ t := fun hv => hi0 (Fin.ext hv)
              omega
            have hadj' : adj i₀ i = true := by rw [hsym]; exact hadj
            have hmem : i ∈ nbrs := by
              simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hit, hadj'⟩
            have hcol_used : colPrev i ∈ used := Finset.mem_image.mpr ⟨i, hmem, rfl⟩
            simp only [hi0, ↓reduceIte]
            exact fun hceq => hc_not (hceq.symm ▸ hcol_used)
          · have hit : i.val < t := by
              have hval : i.val ≠ t := fun hv => hi0 (Fin.ext hv)
              omega
            have hjt : j.val < t := by
              have hval : j.val ≠ t := fun hv => hj0 (Fin.ext hv)
              omega
            simp only [hi0, hj0, ↓reduceIte]
            exact hprev i j hit hjt hadj hne
  obtain ⟨col, hcol⟩ := hprefix m (le_refl m)
  exact ⟨col, fun i j hadj hne => hcol i j i.isLt j.isLt hadj hne⟩

/-- Arithmetic color bound `(k - 1) * (c * k) + 1 ≤ c * k ^ 2` whenever `1 ≤ c` and `1 ≤ k`. -/
theorem numColors_le_c_mul_k_sq {c k : Nat} (hc : 1 ≤ c) (hk : 1 ≤ k) :
    (k - 1) * (c * k) + 1 ≤ c * k ^ 2 := by
  have hck : 1 ≤ c * k := Nat.mul_pos hc hk
  have hsq : (k - 1) * (c * k) + c * k = c * k ^ 2 := by
    calc (k - 1) * (c * k) + c * k
        = (k - 1 + 1) * (c * k) := by ring
      _ = k * (c * k) := by rw [Nat.sub_add_cancel hk]
      _ = c * k ^ 2 := by ring
  omega

/-- **Constructive Conflict-Graph Coloring (`exists_ks15_conflict_coloring`, `§5.2.1`):**
Given any list `Q` of affine linear forms in which every form depends on at most `M` `x`-variables
and every `x`-variable occurs at most `k` times, there exists a coloring
`col : Fin Q.length → Fin ((k - 1) * M + 1)` such that distinct positions sharing the same color
have pairwise disjoint `xSupport`s. -/
theorem exists_ks15_conflict_coloring {F : Type} [Zero F] {n M k : Nat}
    (Q : List (AffLinearForm F (4 * n)))
    (hsize : ∀ ℓ ∈ Q, (xSupport ℓ).card ≤ M)
    (hocc : ∀ i : Fin (2 * n), occCount Q (xVar i) ≤ k) :
    ∃ col : Fin Q.length → Fin ((k - 1) * M + 1),
      ∀ a b : Fin Q.length, a ≠ b → col a = col b →
        Disjoint (xSupport Q[a.val]) (xSupport Q[b.val]) := by
  classical
  let adj : Fin Q.length → Fin Q.length → Bool := fun a b =>
    decide (¬ Disjoint (xSupport Q[a.val]) (xSupport Q[b.val]))
  have hsym : ∀ a b, adj a b = adj b a := fun a b => by
    simp only [adj, disjoint_comm]
  have hdeg : ∀ a : Fin Q.length,
      (Finset.univ.filter fun b : Fin Q.length => adj a b = true ∧ b ≠ a).card ≤ (k - 1) * M := by
    intro a
    let S (i : Fin (2 * n)) : Finset (Fin Q.length) :=
      Finset.univ.filter fun b : Fin Q.length => b ≠ a ∧ i ∈ xSupport Q[b.val]
    have hsub : (Finset.univ.filter fun b : Fin Q.length => adj a b = true ∧ b ≠ a) ⊆
        (xSupport Q[a.val]).biUnion S := by
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, adj, decide_eq_true_eq,
        Finset.not_disjoint_iff] at hb
      obtain ⟨⟨i, hia, hib⟩, hne⟩ := hb
      exact Finset.mem_biUnion.mpr ⟨i, hia, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hne, hib⟩⟩
    have hS_le : ∀ i ∈ xSupport Q[a.val], (S i).card ≤ k - 1 := by
      intro i hi
      let allWith := Finset.univ.filter fun b : Fin Q.length => i ∈ xSupport Q[b.val]
      have ha_not : a ∉ S i := by simp [S]
      have hsub_all : insert a (S i) ⊆ allWith := by
        intro b hb
        rcases Finset.mem_insert.mp hb with hba | hbS
        · rw [hba]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hi⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hbS).2.2⟩
      have hcard_all : allWith.card ≤ k := by
        have hocc_i := hocc i
        rw [occCount_xVar_eq_countP, list_countP_eq_card_fin] at hocc_i
        have hflt : allWith = Finset.univ.filter fun t : Fin Q.length =>
            decide (i ∈ xSupport Q[t.val]) = true := by
          ext t
          simp [allWith]
        rw [hflt]
        exact hocc_i
      have hcard_ins := Finset.card_le_card hsub_all
      rw [Finset.card_insert_of_notMem ha_not] at hcard_ins
      omega
    have hcard_Q : (xSupport Q[a.val]).card ≤ M := hsize Q[a.val] (List.getElem_mem a.isLt)
    calc (Finset.univ.filter fun b : Fin Q.length => adj a b = true ∧ b ≠ a).card
        ≤ ((xSupport Q[a.val]).biUnion S).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ xSupport Q[a.val], (S i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ xSupport Q[a.val], (k - 1) := Finset.sum_le_sum hS_le
      _ = (xSupport Q[a.val]).card * (k - 1) := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ M * (k - 1) := Nat.mul_le_mul_right (k - 1) hcard_Q
      _ = (k - 1) * M := Nat.mul_comm _ _
  obtain ⟨col, hcol⟩ := greedy_coloring_exists adj hsym hdeg
  refine ⟨col, fun a b hne heq => ?_⟩
  by_contra hnd
  have hadj : adj a b = true := by simp [adj, hnd]
  exact hcol a b hadj hne.symm heq

/-- List of gate indices assigned color `j : Fin q`. -/
def colorClassIdx {q m : Nat} (col : Fin m → Fin q) (j : Fin q) : List (Fin m) :=
  (List.finRange m).filter fun idx => decide (col idx = j)

/-- Color class subgate `Q^{(j)}` preserving multiplicities at distinct list positions. -/
def colorClass {F : Type} {N q : Nat} (Q : List (AffLinearForm F N))
    (col : Fin Q.length → Fin q) (j : Fin q) : List (AffLinearForm F N) :=
  (colorClassIdx col j).map fun idx => Q[idx.val]

/-- Every index list `colorClassIdx col j` has no duplicates. -/
theorem colorClassIdx_nodup {q m : Nat} (col : Fin m → Fin q) (j : Fin q) :
    (colorClassIdx col j).Nodup :=
  (List.nodup_finRange m).filter _

/-- Every valid conflict coloring yields pairwise `xSupport`-disjoint `colorClassIdx col j`. -/
theorem colorClassIdx_pairwise_disjoint {F : Type} [Zero F] {n q : Nat}
    (Q : List (AffLinearForm F (4 * n))) (col : Fin Q.length → Fin q)
    (hvalid : ∀ a b : Fin Q.length, a ≠ b → col a = col b →
      Disjoint (xSupport Q[a.val]) (xSupport Q[b.val])) (j : Fin q) :
    (colorClassIdx col j).Pairwise fun a b => Disjoint (xSupport Q[a.val]) (xSupport Q[b.val]) := by
  have hpw : ∀ (L : List (Fin Q.length)), L.Nodup → (∀ a ∈ L, col a = j) →
      L.Pairwise fun a b => Disjoint (xSupport Q[a.val]) (xSupport Q[b.val]) := by
    intro L hndL hmemL
    induction hndL with
    | nil => exact List.Pairwise.nil
    | @cons a l ha hl ih =>
        refine List.Pairwise.cons (fun b hb => ?_) (ih fun x hx => hmemL x (List.mem_cons_of_mem a hx))
        have hne : a ≠ b := ha b hb
        have hca : col a = j := hmemL a List.mem_cons_self
        have hcb : col b = j := hmemL b (List.mem_cons_of_mem a hb)
        exact hvalid a b hne (hca.trans hcb.symm)
  exact hpw (colorClassIdx col j) (colorClassIdx_nodup col j) fun a ha => by
    unfold colorClassIdx at ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2

/-- Flat-mapping `colorClassIdx col j` across `j : Fin q` permutes to `List.finRange m`. -/
theorem perm_flatMap_colorClassIdx {q m : Nat} (col : Fin m → Fin q) :
    ((List.finRange q).flatMap (colorClassIdx col)).Perm (List.finRange m) := by
  have hnd_lhs : ((List.finRange q).flatMap (colorClassIdx col)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => colorClassIdx_nodup col j, ?_⟩
    have hpw : (List.finRange q).Pairwise (fun j₁ j₂ : Fin q => j₁ ≠ j₂) :=
      List.nodup_finRange q
    refine hpw.imp fun {j₁ j₂} hne idx h1 h2 => ?_
    unfold colorClassIdx at h1 h2
    have c1 : col idx = j₁ := of_decide_eq_true (List.mem_filter.mp h1).2
    have c2 : col idx = j₂ := of_decide_eq_true (List.mem_filter.mp h2).2
    exact hne (c1.symm.trans c2)
  rw [List.perm_ext_iff_of_nodup hnd_lhs (List.nodup_finRange m)]
  intro idx
  simp only [List.mem_flatMap, List.mem_finRange, true_and, iff_true]
  refine ⟨col idx, ?_⟩
  simp [colorClassIdx]

/-- Flat-mapping `colorClass Q col j` across all `j : Fin q` permutes back to `Q`. -/
theorem perm_flatMap_colorClass {F : Type} {N q : Nat}
    (Q : List (AffLinearForm F N)) (col : Fin Q.length → Fin q) :
    ((List.finRange q).flatMap (colorClass Q col)).Perm Q := by
  have hmap : ((List.finRange q).flatMap (colorClass Q col)) =
      ((List.finRange q).flatMap (colorClassIdx col)).map fun idx => Q[idx.val] := by
    change ((List.finRange q).flatMap fun j => (colorClassIdx col j).map fun idx => Q[idx.val]) = _
    rw [← List.map_flatMap]
  rw [hmap]
  have hp := (perm_flatMap_colorClassIdx col).map fun idx : Fin Q.length => Q[idx.val]
  have hget : ((List.finRange Q.length).map fun idx : Fin Q.length => Q[idx.val]) = Q := by
    refine List.ext_getElem ?_ fun i h1 h2 => ?_
    · simp
    · simp
  rwa [hget] at hp

/-- Helper: `countP p (L.flatMap f) = (L.map fun x => (f x).countP p).sum`. -/
theorem list_countP_flatMap {α β : Type} (p : β → Bool) (L : List α) (f : α → List β) :
    (L.flatMap f).countP p = (L.map fun x => (f x).countP p).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.countP_append, ih]

/-- Every single color class `colorClass Q col j` is syntactically multilinear in the `x`-variables:
each `x_i` appears at most once across all linear forms in `colorClass Q col j`. -/
theorem colorClass_occCount_le_one {F : Type} [Zero F] {n q : Nat}
    (Q : List (AffLinearForm F (4 * n))) (col : Fin Q.length → Fin q)
    (hvalid : ∀ a b : Fin Q.length, a ≠ b → col a = col b →
      Disjoint (xSupport Q[a.val]) (xSupport Q[b.val]))
    (j : Fin q) (i : Fin (2 * n)) :
    occCount (colorClass Q col j) (xVar i) ≤ 1 := by
  classical
  rw [occCount_xVar_eq_countP]
  unfold colorClass
  rw [List.countP_map]
  have hpw := colorClassIdx_pairwise_disjoint Q col hvalid j
  have hcount : ∀ L : List (Fin Q.length),
      L.Pairwise (fun a b => Disjoint (xSupport Q[a.val]) (xSupport Q[b.val])) →
      L.countP ((fun ℓ => decide (i ∈ xSupport ℓ)) ∘ fun idx => Q[idx.val]) ≤ 1 := by
    intro L hL
    induction hL with
    | nil => simp
    | @cons a l ha hl ih =>
        rw [List.countP_cons]
        dsimp only [Function.comp_apply]
        by_cases hi : i ∈ xSupport Q[a.val]
        · have hl0 : l.countP (fun idx => decide (i ∈ xSupport Q[idx.val])) = 0 := by
            rw [List.countP_eq_zero]
            intro b hb
            simp only [decide_eq_true_eq]
            exact Finset.disjoint_left.mp (ha b hb) hi
          change l.countP (fun idx => decide (i ∈ xSupport Q[idx.val])) +
              (if decide (i ∈ xSupport Q[a.val]) = true then 1 else 0) ≤ 1
          rw [hl0, decide_eq_true hi]
          simp
        · have hzero : (if decide (i ∈ xSupport Q[a.val]) = true then 1 else 0) = 0 := by
            split_ifs with h
            · exact absurd (of_decide_eq_true h) hi
            · rfl
          rw [hzero, Nat.add_zero]
          exact ih
  exact hcount (colorClassIdx col j) hpw

/-- Number of forms in subgate `Q` having exact `xSupport` cardinality `l` (`m_l` / `m_{l, j}`). -/
noncomputable def mFormSize {F : Type} [Zero F] {n : Nat}
    (Q : List (AffLinearForm F (4 * n))) (l : Nat) : Nat := by
  classical
  exact Q.countP fun ℓ => decide ((xSupport ℓ).card = l)

/-- Summing `m_{l, j}` over all color classes `j : Fin q` recovers `m_l`. -/
theorem sum_mFormSize_colorClass {F : Type} [Zero F] {n q : Nat}
    (Q : List (AffLinearForm F (4 * n))) (col : Fin Q.length → Fin q) (l : Nat) :
    (∑ j : Fin q, mFormSize (colorClass Q col j) l) = mFormSize Q l := by
  classical
  unfold mFormSize
  have h1 : (∑ j : Fin q, (colorClass Q col j).countP fun ℓ => decide ((xSupport ℓ).card = l)) =
      ((List.finRange q).map fun j =>
        (colorClass Q col j).countP fun ℓ => decide ((xSupport ℓ).card = l)).sum := by
    rw [Fin.sum_univ_def]
  rw [h1, ← list_countP_flatMap, (perm_flatMap_colorClass Q col).countP_eq]

/-- Total occurrence count `rVarCount Q` decomposes as `∑ l ∈ Icc 2 M, l * mFormSize Q l` when
every form in `Q` has `2 ≤ |xSupport ℓ| ≤ M`. -/
theorem rVarCount_eq_sum_mFormSize {F : Type} [Zero F] {n M : Nat}
    (Q : List (AffLinearForm F (4 * n)))
    (hbnd : ∀ ℓ ∈ Q, 2 ≤ (xSupport ℓ).card ∧ (xSupport ℓ).card ≤ M) :
    rVarCount Q = ∑ l ∈ Finset.Icc 2 M, l * mFormSize Q l := by
  classical
  rw [rVarCount_eq_sum_card_xSupport]
  have hind : ∀ L : List (AffLinearForm F (4 * n)),
      (∀ ℓ ∈ L, 2 ≤ (xSupport ℓ).card ∧ (xSupport ℓ).card ≤ M) →
      (L.map fun ℓ => (xSupport ℓ).card).sum = ∑ l ∈ Finset.Icc 2 M, l * mFormSize L l := by
    intro L hL
    induction L with
    | nil => simp [mFormSize]
    | cons ℓ L ih =>
        have hℓ := hL ℓ List.mem_cons_self
        have ih' := ih fun x hx => hL x (List.mem_cons_of_mem ℓ hx)
        simp only [List.map_cons, List.sum_cons, mFormSize, List.countP_cons]
        have hsplit : (∑ l ∈ Finset.Icc 2 M, l *
            (L.countP (fun ℓ' => decide ((xSupport ℓ').card = l)) +
              if decide ((xSupport ℓ).card = l) = true then 1 else 0)) =
            (∑ l ∈ Finset.Icc 2 M, l * L.countP (fun ℓ' => decide ((xSupport ℓ').card = l))) +
            (∑ l ∈ Finset.Icc 2 M, l * if decide ((xSupport ℓ).card = l) = true then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => mul_add _ _ _
        have hsingle : (∑ l ∈ Finset.Icc 2 M, l *
            if decide ((xSupport ℓ).card = l) = true then 1 else 0) = (xSupport ℓ).card := by
          rw [Finset.sum_eq_single (xSupport ℓ).card]
          · simp
          · intro l _ hl
            split_ifs with h
            · exact absurd (of_decide_eq_true h).symm hl
            · ring
          · intro hmem
            exact absurd (Finset.mem_Icc.mpr hℓ) hmem
        dsimp only [mFormSize] at ih'
        rw [hsplit, hsingle, ← ih']
        ring
  exact hind Q hbnd

end GreedyColoring

/-! ## Section 3: Threshold Splitting with Degenerate Guard (`§5.2.2`, `[KS15-E2]`) -/

section ThresholdSplitting

/-- Tail count of linear forms in `C` with `(xSupport ℓ).card ≥ t + 1`. -/
noncomputable def tailCount {F : Type} [Zero F] {n : Nat}
    (C : List (AffLinearForm F (4 * n))) (t : Nat) : Nat := by
  classical
  exact C.countP fun ℓ => decide (t + 1 ≤ (xSupport ℓ).card)

/-- `tailCount C t` equals `∑ l ∈ Finset.Icc (t + 1) M, mFormSize C l` whenever all forms in `C`
have `(xSupport ℓ).card ≤ M`. -/
theorem tailCount_eq_sum_mFormSize {F : Type} [Zero F] {n M : Nat}
    (C : List (AffLinearForm F (4 * n))) (t : Nat)
    (hM : ∀ ℓ ∈ C, (xSupport ℓ).card ≤ M) :
    tailCount C t = ∑ l ∈ Finset.Icc (t + 1) M, mFormSize C l := by
  classical
  induction C with
  | nil => simp [tailCount, mFormSize]
  | cons ℓ C ih =>
      have hℓ := hM ℓ List.mem_cons_self
      have ih' := ih fun x hx => hM x (List.mem_cons_of_mem ℓ hx)
      simp only [tailCount, mFormSize, List.countP_cons] at ih' ⊢
      have hsplit : (∑ l ∈ Finset.Icc (t + 1) M,
          (C.countP (fun ℓ' => decide ((xSupport ℓ').card = l)) +
            if decide ((xSupport ℓ).card = l) = true then 1 else 0)) =
          (∑ l ∈ Finset.Icc (t + 1) M, C.countP (fun ℓ' => decide ((xSupport ℓ').card = l))) +
          (∑ l ∈ Finset.Icc (t + 1) M, if decide ((xSupport ℓ).card = l) = true then 1 else 0) :=
        Finset.sum_add_distrib
      rw [hsplit, ← ih']
      congr 1
      by_cases ht : t + 1 ≤ (xSupport ℓ).card
      · have hmem : (xSupport ℓ).card ∈ Finset.Icc (t + 1) M := Finset.mem_Icc.mpr ⟨ht, hℓ⟩
        have hs1 : (if decide (t + 1 ≤ (xSupport ℓ).card) = true then 1 else 0) = 1 := by
          split_ifs with h
          · rfl
          · exact absurd ht (fun h' => h (decide_eq_true h'))
        rw [hs1, Finset.sum_eq_single (xSupport ℓ).card]
        · simp
        · intro l _ hl
          split_ifs with h
          · exact absurd (of_decide_eq_true h).symm hl
          · rfl
        · intro hno; exact absurd hmem hno
      · have hs0 : (if decide (t + 1 ≤ (xSupport ℓ).card) = true then 1 else 0) = 0 := by
          split_ifs with h
          · exact absurd (of_decide_eq_true h) ht
          · rfl
        rw [hs0]
        symm
        refine Finset.sum_eq_zero fun l hl => ?_
        have hl_ge : t + 1 ≤ l := (Finset.mem_Icc.mp hl).1
        split_ifs with h
        · have heq := of_decide_eq_true h; omega
        · rfl

/-- **`τ_j` Threshold (`tauThreshold C M thr`, `[KS15-E2]`):**
Returns the largest `t ∈ Finset.Icc 1 (M - 1)` such that `(tailCount C t : ℝ) ≥ thr`, or `0`
if the tail set is empty (handling small color classes cleanly with zero degenerate vacuity). -/
noncomputable def tauThreshold {F : Type} [Zero F] {n : Nat}
    (C : List (AffLinearForm F (4 * n))) (M : Nat) (thr : ℝ) : Nat := by
  classical
  let s := (Finset.Icc 1 (M - 1)).filter fun t => thr ≤ (tailCount C t : ℝ)
  exact if h : s.Nonempty then s.max' h else 0

/-- Whenever `1 ≤ M`, `tauThreshold C M thr < M`. -/
theorem tauThreshold_lt {F : Type} [Zero F] {n M : Nat} (hM : 1 ≤ M)
    (C : List (AffLinearForm F (4 * n))) (thr : ℝ) :
    tauThreshold C M thr < M := by
  classical
  unfold tauThreshold
  dsimp only
  split_ifs with h
  · have hmem := Finset.max'_mem _ h
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
    omega
  · omega

/-- For every `i ∈ Finset.Icc 1 (tauThreshold C M thr)`, `thr ≤ (tailCount C i : ℝ)`. -/
theorem tauThreshold_lower {F : Type} [Zero F] {n : Nat}
    (C : List (AffLinearForm F (4 * n))) (M : Nat) (thr : ℝ)
    {i : Nat} (hi : i ∈ Finset.Icc 1 (tauThreshold C M thr)) :
    thr ≤ (tailCount C i : ℝ) := by
  classical
  have hi_le : i ≤ tauThreshold C M thr := (Finset.mem_Icc.mp hi).2
  have hi_ge : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  unfold tauThreshold at hi_le
  dsimp only at hi_le
  split_ifs at hi_le with h
  · set τ := _
    have hmem := Finset.max'_mem _ h
    have hτ_thr : thr ≤ (tailCount C τ : ℝ) := (Finset.mem_filter.mp hmem).2
    have hmono : ∀ L : List (AffLinearForm F (4 * n)),
        L.countP (fun ℓ => decide (τ + 1 ≤ (xSupport ℓ).card)) ≤
        L.countP (fun ℓ => decide (i + 1 ≤ (xSupport ℓ).card)) := by
      intro L
      induction L with
      | nil => simp
      | cons ℓ L ihL =>
          simp only [List.countP_cons]
          by_cases h1 : τ + 1 ≤ (xSupport ℓ).card
          · have h2 : i + 1 ≤ (xSupport ℓ).card := by omega
            have s1 : (if decide (τ + 1 ≤ (xSupport ℓ).card) = true then 1 else 0) = 1 := by
              split_ifs with h'; rfl; exact absurd h1 (fun hx => h' (decide_eq_true hx))
            have s2 : (if decide (i + 1 ≤ (xSupport ℓ).card) = true then 1 else 0) = 1 := by
              split_ifs with h'; rfl; exact absurd h2 (fun hx => h' (decide_eq_true hx))
            rw [s1, s2]; omega
          · have s1 : (if decide (τ + 1 ≤ (xSupport ℓ).card) = true then 1 else 0) = 0 := by
              split_ifs with h'; exact absurd (of_decide_eq_true h') h1; rfl
            rw [s1, Nat.add_zero]
            omega
    exact hτ_thr.trans (by exact_mod_cast (hmono C : tailCount C τ ≤ tailCount C i))
  · omega

/-- **Unified Upper Tail Bound (`[KS15-E2]`, `Eq. (5)`):**
Assuming `0 < thr` and every form in `C` has `2 ≤ |xSupport ℓ| ≤ M`,
`(tailCount C (tauThreshold C M thr + 1) : ℝ) < thr` holds uniformly in BOTH `τ_j = 0` and
`1 ≤ τ_j ≤ M - 1` cases. -/
theorem tauThreshold_upper {F : Type} [Zero F] {n M : Nat}
    (C : List (AffLinearForm F (4 * n))) (thr : ℝ) (hthr : 0 < thr)
    (hbnd : ∀ ℓ ∈ C, 2 ≤ (xSupport ℓ).card ∧ (xSupport ℓ).card ≤ M) :
    (tailCount C (tauThreshold C M thr + 1) : ℝ) < thr := by
  classical
  unfold tauThreshold
  dsimp only
  split_ifs with h
  · set s := (Finset.Icc 1 (M - 1)).filter fun t => thr ≤ (tailCount C t : ℝ)
    set τ := s.max' h
    have hτ_mem : τ ∈ Finset.Icc 1 (M - 1) := (Finset.mem_filter.mp (Finset.max'_mem s h)).1
    have hτ_le : τ ≤ M - 1 := (Finset.mem_Icc.mp hτ_mem).2
    by_cases htop : τ + 1 ≤ M - 1
    · have hnot : τ + 1 ∉ s := fun hmem => by
        have hle := Finset.le_max' s (τ + 1) hmem
        omega
      simp only [s, Finset.mem_filter, Finset.mem_Icc, not_and] at hnot
      have hnot_thr : ¬ thr ≤ (tailCount C (τ + 1) : ℝ) :=
        hnot ⟨by have := (Finset.mem_Icc.mp hτ_mem).1; omega, htop⟩
      exact lt_of_not_ge hnot_thr
    · have h0 : tailCount C (τ + 1) = 0 := by
        unfold tailCount
        rw [List.countP_eq_zero]
        intro ℓ hℓ
        have hle := (hbnd ℓ hℓ).2
        simp only [decide_eq_true_eq]
        omega
      rw [h0]; simpa using hthr
  · by_cases hM2 : 2 ≤ M
    · have h1_not : 1 ∉ (Finset.Icc 1 (M - 1)).filter fun t => thr ≤ (tailCount C t : ℝ) := by
        intro hmem
        exact h ⟨1, hmem⟩
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and] at h1_not
      have hnot_thr : ¬ thr ≤ (tailCount C 1 : ℝ) := h1_not ⟨le_refl 1, by omega⟩
      have h01 : (0 : Nat) + 1 = 1 := rfl
      rw [h01]
      exact lt_of_not_ge hnot_thr
    · have h0 : tailCount C (0 + 1) = 0 := by
        unfold tailCount
        rw [List.countP_eq_zero]
        intro ℓ hℓ
        have h2 := (hbnd ℓ hℓ).1
        have hM := (hbnd ℓ hℓ).2
        omega
      rw [h0]; simpa using hthr

/-- Untouched (fully disjoint or fully contained in `A`) linear forms of `C`. -/
noncomputable def untouchedForms {F : Type} [Zero F] {n : Nat}
    (C : List (AffLinearForm F (4 * n))) (A : Finset (Fin (2 * n))) :
    List (AffLinearForm F (4 * n)) := by
  classical
  exact C.filter fun ℓ =>
    decide ((xSupport ℓ ∩ A).card = 0 ∨ (xSupport ℓ ∩ A).card = (xSupport ℓ).card)

/-- `Q̃^{(j)}` subgate: partially touched forms with `1 ≤ |(xSupport ℓ ∩ A)| ≤ τ`. -/
noncomputable def tildeForms {F : Type} [Zero F] {n : Nat}
    (C : List (AffLinearForm F (4 * n))) (A : Finset (Fin (2 * n))) (tau : Nat) :
    List (AffLinearForm F (4 * n)) := by
  classical
  exact C.filter fun ℓ =>
    decide (1 ≤ (xSupport ℓ ∩ A).card ∧
      (xSupport ℓ ∩ A).card < (xSupport ℓ).card ∧
      (xSupport ℓ ∩ A).card ≤ tau)

/-- `Q'^{(j)}` subgate: partially touched forms with `τ + 1 ≤ |(xSupport ℓ ∩ A)| < |xSupport ℓ|`. -/
noncomputable def primeForms {F : Type} [Zero F] {n : Nat}
    (C : List (AffLinearForm F (4 * n))) (A : Finset (Fin (2 * n))) (tau : Nat) :
    List (AffLinearForm F (4 * n)) := by
  classical
  exact C.filter fun ℓ =>
    decide ((xSupport ℓ ∩ A).card < (xSupport ℓ).card ∧ tau + 1 ≤ (xSupport ℓ ∩ A).card)

/-- Three-way `List.Perm` split of any subgate `C` into `untouchedForms`, `tildeForms`, and
`primeForms`. -/
theorem perm_split_by_tau {F : Type} [Zero F] {n : Nat}
    (C : List (AffLinearForm F (4 * n))) (A : Finset (Fin (2 * n))) (tau : Nat) :
    C.Perm (untouchedForms C A ++ tildeForms C A tau ++ primeForms C A tau) := by
  classical
  unfold untouchedForms tildeForms primeForms
  refine perm_filter_partition_three C _ _ _ fun ℓ _ => ?_
  have hle : (xSupport ℓ ∩ A).card ≤ (xSupport ℓ).card :=
    Finset.card_le_card Finset.inter_subset_left
  by_cases h0 : (xSupport ℓ ∩ A).card = 0 ∨ (xSupport ℓ ∩ A).card = (xSupport ℓ).card
  · left
    rcases h0 with hz | heq
    · refine ⟨decide_eq_true (Or.inl hz), decide_eq_false (by omega), decide_eq_false (by omega)⟩
    · refine ⟨decide_eq_true (Or.inr heq), decide_eq_false (by omega), decide_eq_false (by omega)⟩
  · have hpos : 1 ≤ (xSupport ℓ ∩ A).card := by
      rcases not_or.mp h0 with ⟨hnz, _⟩; omega
    have hlt : (xSupport ℓ ∩ A).card < (xSupport ℓ).card := by
      rcases not_or.mp h0 with ⟨_, hne⟩; omega
    by_cases htau : (xSupport ℓ ∩ A).card ≤ tau
    · right; left
      refine ⟨decide_eq_false h0, decide_eq_true ⟨hpos, hlt, htau⟩, decide_eq_false (by omega)⟩
    · right; right
      refine ⟨decide_eq_false h0, decide_eq_false (by omega), decide_eq_true ⟨hlt, by omega⟩⟩

/-- Every untouched form evaluates under `evalUGate A` to a polynomial of `evalDim ≤ 1` (`Claim 7`
/ untouched case): either `xSupport ℓ ∩ A = ∅` or `xSupport ℓ ⊆ A`. -/
theorem evalDim_untouchedForms_le_one {F : Type} [Field F] {n : Nat}
    (C : List (AffLinearForm F (4 * n))) (A : Finset (Fin (2 * n))) :
    evalDim F A (prodGatePoly (evalUGate A (untouchedForms C A))) ≤ 1 := by
  classical
  unfold prodGatePoly evalUGate
  calc
    evalDim F A (((untouchedForms C A).map (restrictX A)).map AffLinearForm.toMvPoly).prod
        ≤ (((untouchedForms C A).map (restrictX A)).map
            fun ℓ' => evalDim F A ℓ'.toMvPoly).prod :=
          evalDim_list_prod_le F A _ AffLinearForm.toMvPoly
    _ ≤ 1 := by
        rw [List.map_map]
        have h1 : ∀ L : List (AffLinearForm F (4 * n)),
            (∀ ℓ ∈ L, (xSupport ℓ ∩ A).card = 0 ∨ (xSupport ℓ ∩ A).card = (xSupport ℓ).card) →
            (L.map fun ℓ => evalDim F A (restrictX A ℓ).toMvPoly).prod ≤ 1 := by
          intro L hL
          induction L with
          | nil => simp
          | cons ℓ L ih =>
              simp only [List.map_cons, List.prod_cons]
              have hℓ := hL ℓ List.mem_cons_self
              have hone : evalDim F A (restrictX A ℓ).toMvPoly ≤ 1 := by
                rcases hℓ with hz | heq
                · apply evalDim_affLinearForm_le_one_of_disjoint
                  rw [varSupport_restrictX, Finset.disjoint_iff_inter_eq_empty]
                  exact Finset.card_eq_zero.mp hz
                · apply evalDim_affLinearForm_le_one_of_subset
                  rw [varSupport_restrictX]
                  have hsub := Finset.eq_of_subset_of_card_le (s := xSupport ℓ ∩ A) (t := xSupport ℓ)
                    Finset.inter_subset_left (by omega)
                  rw [← hsub]
                  exact Finset.inter_subset_right
              exact Nat.mul_le_mul hone (ih fun x hx => hL x (List.mem_cons_of_mem ℓ hx))
        exact h1 (untouchedForms C A) fun ℓ hℓ =>
          of_decide_eq_true (List.mem_filter.mp hℓ).2

/-- Every form in `primeForms C A tau` has `(xSupport ℓ).card ≥ tau + 2`, so
`(primeForms C A tau).length ≤ tailCount C (tau + 1)`. -/
theorem primeForms_length_le_tailCount {F : Type} [Zero F] {n : Nat}
    (C : List (AffLinearForm F (4 * n))) (A : Finset (Fin (2 * n))) (tau : Nat) :
    (primeForms C A tau).length ≤ tailCount C (tau + 1) := by
  classical
  unfold primeForms tailCount
  rw [← List.countP_eq_length_filter]
  induction C with
  | nil => simp
  | cons ℓ C ih =>
      simp only [List.countP_cons]
      by_cases hp : (xSupport ℓ ∩ A).card < (xSupport ℓ).card ∧ tau + 1 ≤ (xSupport ℓ ∩ A).card
      · have ht : tau + 1 + 1 ≤ (xSupport ℓ).card := by omega
        have h1 : (if decide ((xSupport ℓ ∩ A).card < (xSupport ℓ).card ∧
            tau + 1 ≤ (xSupport ℓ ∩ A).card) = true then 1 else 0) = 1 := by
          split_ifs with h; rfl; exact absurd hp (fun h' => h (decide_eq_true h'))
        have h2 : (if decide (tau + 1 + 1 ≤ (xSupport ℓ).card) = true then 1 else 0) = 1 := by
          split_ifs with h; rfl; exact absurd ht (fun h' => h (decide_eq_true h'))
        rw [h1, h2]
        omega
      · have h1 : (if decide ((xSupport ℓ ∩ A).card < (xSupport ℓ).card ∧
            tau + 1 ≤ (xSupport ℓ ∩ A).card) = true then 1 else 0) = 0 := by
          split_ifs with h; exact absurd (of_decide_eq_true h) hp; rfl
        rw [h1, Nat.add_zero]
        omega

/-- Number of forms in `C` contributing to `r_{i, j}(A)`: strictly more than `i` `x`-variables
and exactly `i` `x`-variables in `A`. -/
noncomputable def rCount {F : Type} [Zero F] {n : Nat}
    (C : List (AffLinearForm F (4 * n))) (A : Finset (Fin (2 * n))) (i : Nat) : Nat := by
  classical
  exact C.countP fun ℓ => decide (i < (xSupport ℓ).card ∧ (xSupport ℓ ∩ A).card = i)

/-- Occurrence sum of `A`-variables across `tildeForms C A tau` equals `∑ i ∈ Icc 1 tau, i * rCount C A i`. -/
theorem sum_occCount_tildeForms_eq {F : Type} [CommSemiring F] {n : Nat}
    (C : List (AffLinearForm F (4 * n))) (A : Finset (Fin (2 * n))) (tau : Nat) :
    (∑ x ∈ A, occCount (evalUGate A (tildeForms C A tau)) x) =
      ∑ i ∈ Finset.Icc 1 tau, i * rCount C A i := by
  classical
  have hocc_eq : ∀ x : Fin (2 * n),
      occCount (evalUGate A (tildeForms C A tau)) x = occCount (tildeForms C A tau) (xVar x) := by
    intro x
    exact occCount_evalUGate A (tildeForms C A tau) x
  have hsum1 : (∑ x ∈ A, occCount (evalUGate A (tildeForms C A tau)) x) =
      ((tildeForms C A tau).map fun ℓ => (xSupport ℓ ∩ A).card).sum := by
    rw [Finset.sum_congr rfl fun x _ => hocc_eq x]
    exact sum_occCount_subset_eq (tildeForms C A tau) A
  rw [hsum1]
  have hcnt : ∀ i ∈ Finset.Icc 1 tau,
      rCount C A i = (tildeForms C A tau).countP fun ℓ => decide ((xSupport ℓ ∩ A).card = i) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hitau : i ≤ tau := (Finset.mem_Icc.mp hi).2
    unfold rCount tildeForms
    rw [List.countP_filter]
    congr 1
    funext ℓ
    by_cases hieq : (xSupport ℓ ∩ A).card = i
    · by_cases hi0 : i < (xSupport ℓ).card
      · simp [hi0, hieq]; omega
      · simp [hi0, hieq]
    · simp [hieq]
  rw [Finset.sum_congr rfl fun i hi => by rw [hcnt i hi]]
  have hind : ∀ L : List (AffLinearForm F (4 * n)),
      (∀ ℓ ∈ L, 1 ≤ (xSupport ℓ ∩ A).card ∧ (xSupport ℓ ∩ A).card ≤ tau) →
      (L.map fun ℓ => (xSupport ℓ ∩ A).card).sum =
        ∑ i ∈ Finset.Icc 1 tau, i * L.countP fun ℓ => decide ((xSupport ℓ ∩ A).card = i) := by
    intro L hL
    induction L with
    | nil => simp
    | cons ℓ L ih =>
        have hℓ := hL ℓ List.mem_cons_self
        have ih' := ih fun x hx => hL x (List.mem_cons_of_mem ℓ hx)
        simp only [List.map_cons, List.sum_cons, List.countP_cons]
        have hsplit : (∑ i ∈ Finset.Icc 1 tau, i *
            (L.countP (fun ℓ' => decide ((xSupport ℓ' ∩ A).card = i)) +
              if decide ((xSupport ℓ ∩ A).card = i) = true then 1 else 0)) =
            (∑ i ∈ Finset.Icc 1 tau, i * L.countP (fun ℓ' => decide ((xSupport ℓ' ∩ A).card = i))) +
            (∑ i ∈ Finset.Icc 1 tau, i * if decide ((xSupport ℓ ∩ A).card = i) = true then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
        have hsingle : (∑ i ∈ Finset.Icc 1 tau, i *
            if decide ((xSupport ℓ ∩ A).card = i) = true then 1 else 0) = (xSupport ℓ ∩ A).card := by
          rw [Finset.sum_eq_single (xSupport ℓ ∩ A).card]
          · simp
          · intro i _ hi
            split_ifs with h
            · exact absurd (of_decide_eq_true h).symm hi
            · ring
          · intro hmem
            exact absurd (Finset.mem_Icc.mpr hℓ) hmem
        rw [hsplit, hsingle, ← ih']
        ring
  refine hind (tildeForms C A tau) fun ℓ hℓ => ?_
  unfold tildeForms at hℓ
  have hh := of_decide_eq_true (List.mem_filter.mp hℓ).2
  exact ⟨hh.1, hh.2.2⟩

/-- Combined `P̃(A)` gate formed by concatenating `tildeForms (colorClass Q col j) A (tau j)`. -/
noncomputable def tildeGate {F : Type} [Zero F] {n q : Nat}
    (Q : List (AffLinearForm F (4 * n))) (col : Fin Q.length → Fin q)
    (tau : Fin q → Nat) (A : Finset (Fin (2 * n))) : List (AffLinearForm F (4 * n)) :=
  (List.finRange q).flatMap fun j => tildeForms (colorClass Q col j) A (tau j)

/-- Combined `P'(A)` gate formed by concatenating `primeForms (colorClass Q col j) A (tau j)`. -/
noncomputable def primeGate {F : Type} [Zero F] {n q : Nat}
    (Q : List (AffLinearForm F (4 * n))) (col : Fin Q.length → Fin q)
    (tau : Fin q → Nat) (A : Finset (Fin (2 * n))) : List (AffLinearForm F (4 * n)) :=
  (List.finRange q).flatMap fun j => primeForms (colorClass Q col j) A (tau j)

/-- Upper bound `evalDim F A (prodGatePoly (evalUGate A Q)) ≤ evalDim (tildeGate) * 2^(primeGate.length)`. -/
theorem evalDim_colorSplit_le {F : Type} [Field F] {n q : Nat}
    (Q : List (AffLinearForm F (4 * n))) (col : Fin Q.length → Fin q)
    (tau : Fin q → Nat) (A : Finset (Fin (2 * n))) :
    evalDim F A (prodGatePoly (evalUGate A Q)) ≤
      evalDim F A (prodGatePoly (evalUGate A (tildeGate Q col tau A))) *
        2 ^ (primeGate Q col tau A).length := by
  let untouchedGate : List (AffLinearForm F (4 * n)) :=
    (List.finRange q).flatMap fun j => untouchedForms (colorClass Q col j) A
  have hperm_one : ∀ j : Fin q,
      (colorClass Q col j).Perm
        (untouchedForms (colorClass Q col j) A ++
          tildeForms (colorClass Q col j) A (tau j) ++
          primeForms (colorClass Q col j) A (tau j)) :=
    fun j => perm_split_by_tau (colorClass Q col j) A (tau j)
  have hperm_all : Q.Perm (untouchedGate ++ tildeGate Q col tau A ++ primeGate Q col tau A) := by
    have hp1 := (perm_flatMap_colorClass Q col).symm
    have hstep : ∀ L : List (Fin q),
        (L.flatMap (colorClass Q col)).Perm
          ((L.flatMap fun j => untouchedForms (colorClass Q col j) A) ++
           (L.flatMap fun j => tildeForms (colorClass Q col j) A (tau j)) ++
           (L.flatMap fun j => primeForms (colorClass Q col j) A (tau j))) := by
      intro L
      induction L with
      | nil => simp
      | cons j L ih =>
          simp only [List.flatMap_cons]
          refine ((hperm_one j).append ih).trans ?_
          have hp_perm : ∀ {α : Type} (u₁ t₁ p₁ u₂ t₂ p₂ : List α),
              ((u₁ ++ t₁ ++ p₁) ++ (u₂ ++ t₂ ++ p₂)).Perm
                ((u₁ ++ u₂) ++ (t₁ ++ t₂) ++ (p₁ ++ p₂)) := by
            intro α u₁ t₁ p₁ u₂ t₂ p₂
            have h1 : ((u₁ ++ t₁ ++ p₁) ++ (u₂ ++ t₂ ++ p₂)).Perm
                (u₁ ++ t₁ ++ u₂ ++ (p₁ ++ t₂ ++ p₂)) := by
              have hc : (p₁ ++ (u₂ ++ (t₂ ++ p₂))).Perm (u₂ ++ (p₁ ++ (t₂ ++ p₂))) := by
                rw [← List.append_assoc p₁ u₂]
                have hs := List.perm_append_comm (l₁ := p₁) (l₂ := u₂)
                exact (hs.append_right (t₂ ++ p₂)).trans (by rw [List.append_assoc])
              simpa only [List.append_assoc] using List.Perm.append_left (u₁ ++ t₁) hc
            have h2 : (u₁ ++ t₁ ++ u₂ ++ (p₁ ++ t₂ ++ p₂)).Perm
                ((u₁ ++ u₂) ++ t₁ ++ (p₁ ++ t₂ ++ p₂)) := by
              have hc : (t₁ ++ u₂).Perm (u₂ ++ t₁) := List.perm_append_comm
              simpa only [List.append_assoc] using
                (List.Perm.append_left u₁ hc).append_right (p₁ ++ t₂ ++ p₂)
            have h3 : ((u₁ ++ u₂) ++ t₁ ++ (p₁ ++ t₂ ++ p₂)).Perm
                ((u₁ ++ u₂) ++ (t₁ ++ t₂) ++ (p₁ ++ p₂)) := by
              have hc : (p₁ ++ t₂).Perm (t₂ ++ p₁) := List.perm_append_comm
              have hc' : (t₁ ++ (p₁ ++ t₂ ++ p₂)).Perm ((t₁ ++ t₂) ++ (p₁ ++ p₂)) := by
                simpa only [List.append_assoc] using List.Perm.append_left t₁ (hc.append_right p₂)
              simpa only [List.append_assoc] using List.Perm.append_left (u₁ ++ u₂) hc'
            exact (h1.trans h2).trans h3
          exact hp_perm _ _ _ _ _ _
    exact hp1.trans (hstep (List.finRange q))
  have hperm_eval : (evalUGate A Q).Perm
      (evalUGate A untouchedGate ++ evalUGate A (tildeGate Q col tau A) ++
        evalUGate A (primeGate Q col tau A)) := by
    unfold evalUGate
    rw [← List.map_append, ← List.map_append]
    exact hperm_all.map (restrictX A)
  rw [prodGatePoly_perm_eq hperm_eval, prodGatePoly_append, prodGatePoly_append]
  have hunt : evalDim F A (prodGatePoly (evalUGate A untouchedGate)) ≤ 1 := by
    have hmap : evalUGate A untouchedGate =
        (List.finRange q).flatMap fun j => evalUGate A (untouchedForms (colorClass Q col j) A) := by
      unfold evalUGate untouchedGate
      rw [List.map_flatMap]
    rw [hmap]
    unfold prodGatePoly
    have hprod_eq : (((List.finRange q).flatMap fun j =>
        evalUGate A (untouchedForms (colorClass Q col j) A)).map AffLinearForm.toMvPoly).prod =
        ((List.finRange q).map fun j =>
          prodGatePoly (evalUGate A (untouchedForms (colorClass Q col j) A))).prod := by
      rw [List.map_flatMap]
      clear hperm_all hperm_eval hperm_one
      induction List.finRange q with
      | nil => simp
      | cons j L ih =>
          simp only [List.flatMap_cons, List.map_cons, List.prod_append, List.prod_cons]
          dsimp only [prodGatePoly] at ih ⊢
          rw [ih]
    rw [hprod_eq]
    calc
      evalDim F A _
          ≤ ((List.finRange q).map fun j =>
              evalDim F A (prodGatePoly (evalUGate A (untouchedForms (colorClass Q col j) A)))).prod :=
            evalDim_list_prod_le F A _ _
      _ ≤ 1 := by
          clear hperm_all hperm_eval hperm_one
          induction List.finRange q with
          | nil => simp
          | cons j L ih =>
              simp only [List.map_cons, List.prod_cons]
              exact Nat.mul_le_mul (evalDim_untouchedForms_le_one (colorClass Q col j) A) ih
  have hprime : evalDim F A (prodGatePoly (evalUGate A (primeGate Q col tau A))) ≤
      2 ^ (primeGate Q col tau A).length := by
    have hlen : (evalUGate A (primeGate Q col tau A)).length = (primeGate Q col tau A).length := by
      simp [evalUGate]
    rw [← hlen]
    exact evalDim_prodGatePoly_le_two_pow F A (evalUGate A (primeGate Q col tau A))
  calc
    evalDim F A (prodGatePoly (evalUGate A untouchedGate) *
        prodGatePoly (evalUGate A (tildeGate Q col tau A)) *
        prodGatePoly (evalUGate A (primeGate Q col tau A)))
        ≤ evalDim F A (prodGatePoly (evalUGate A untouchedGate) *
            prodGatePoly (evalUGate A (tildeGate Q col tau A))) *
          evalDim F A (prodGatePoly (evalUGate A (primeGate Q col tau A))) :=
        ks15_lemma4_evalDim_mul F A _ _
    _ ≤ (evalDim F A (prodGatePoly (evalUGate A untouchedGate)) *
            evalDim F A (prodGatePoly (evalUGate A (tildeGate Q col tau A)))) *
          evalDim F A (prodGatePoly (evalUGate A (primeGate Q col tau A))) :=
        Nat.mul_le_mul_right _ (ks15_lemma4_evalDim_mul F A _ _)
    _ ≤ (1 * evalDim F A (prodGatePoly (evalUGate A (tildeGate Q col tau A)))) *
          2 ^ (primeGate Q col tau A).length :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hunt) hprime
    _ = evalDim F A (prodGatePoly (evalUGate A (tildeGate Q col tau A))) *
          2 ^ (primeGate Q col tau A).length := by ring

/-- Length bound on `primeGate`: `< q * thr` (hence `(primeGate ...).length : ℝ < q * thr`)
whenever `1 ≤ q` and each `tau j = tauThreshold (colorClass Q col j) M thr`. -/
theorem primeGate_length_lt {F : Type} [Zero F] {n M q : Nat}
    (hq : 1 ≤ q) (Q : List (AffLinearForm F (4 * n))) (col : Fin Q.length → Fin q)
    (hbnd : ∀ ℓ ∈ Q, 2 ≤ (xSupport ℓ).card ∧ (xSupport ℓ).card ≤ M)
    {thr : ℝ} (hthr : 0 < thr) (A : Finset (Fin (2 * n))) :
    let tau : Fin q → Nat := fun j => tauThreshold (colorClass Q col j) M thr
    ((primeGate Q col tau A).length : ℝ) < (q : ℝ) * thr := by
  intro tau
  have hlen : (primeGate Q col tau A).length =
      ∑ j : Fin q, (primeForms (colorClass Q col j) A (tau j)).length := by
    unfold primeGate
    rw [List.length_flatMap, ← Fin.sum_univ_def]
  rw [hlen, Nat.cast_sum]
  have hlt_j : ∀ j : Fin q,
      ((primeForms (colorClass Q col j) A (tau j)).length : ℝ) < thr := by
    intro j
    have hC_bnd : ∀ ℓ ∈ colorClass Q col j, 2 ≤ (xSupport ℓ).card ∧ (xSupport ℓ).card ≤ M := by
      intro ℓ hℓ
      have hmem : ℓ ∈ (List.finRange q).flatMap (colorClass Q col) :=
        List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hℓ⟩
      exact hbnd ℓ ((perm_flatMap_colorClass Q col).mem_iff.mp hmem)
    have h1 := primeForms_length_le_tailCount (colorClass Q col j) A (tau j)
    have h2 := tauThreshold_upper (colorClass Q col j) thr hthr hC_bnd
    exact lt_of_le_of_lt (by exact_mod_cast h1) h2
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  calc
    ∑ j : Fin q, ((primeForms (colorClass Q col j) A (tau j)).length : ℝ)
        < ∑ _j : Fin q, thr := Finset.sum_lt_sum_of_nonempty hne fun j _ => hlt_j j
    _ = (q : ℝ) * thr := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Total `A`-occurrences across `tildeGate` equals the double sum over active `(j, i)` pairs. -/
theorem sum_occCount_tildeGate_eq {F : Type} [CommSemiring F] {n q M : Nat}
    (Q : List (AffLinearForm F (4 * n))) (col : Fin Q.length → Fin q)
    (tau : Fin q → Nat) (htau : ∀ j, tau j ≤ M - 1) (A : Finset (Fin (2 * n))) :
    (∑ x ∈ A, occCount (evalUGate A (tildeGate Q col tau A)) x) =
      ∑ i ∈ Finset.Icc 1 (M - 1),
        i * ∑ j ∈ Finset.univ.filter (fun j : Fin q => i ≤ tau j),
          rCount (colorClass Q col j) A i := by
  classical
  have hocc_flat : ∀ x : Fin (2 * n),
      occCount (evalUGate A (tildeGate Q col tau A)) x =
        ∑ j : Fin q, occCount (evalUGate A (tildeForms (colorClass Q col j) A (tau j))) x := by
    intro x
    rw [occCount_evalUGate]
    unfold tildeGate occCount
    rw [list_countP_flatMap, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (occCount_evalUGate A (tildeForms (colorClass Q col j) A (tau j)) x).symm
  rw [Finset.sum_congr rfl fun x _ => hocc_flat x, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ => sum_occCount_tildeForms_eq (colorClass Q col j) A (tau j)]
  have hexp : ∀ j : Fin q,
      (∑ i ∈ Finset.Icc 1 (tau j), i * rCount (colorClass Q col j) A i) =
      ∑ i ∈ Finset.Icc 1 (M - 1),
        if i ≤ tau j then i * rCount (colorClass Q col j) A i else 0 := by
    intro j
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro hi; exact ⟨⟨hi.1, hi.2.trans (htau j)⟩, hi.2⟩
    · intro hi; exact ⟨hi.1.1, hi.2⟩
  rw [Finset.sum_congr rfl fun j _ => hexp j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_filter]

end ThresholdSplitting

/-! ## Section 4: Hypercube Chernoff (`[KS15-E4]`), Disjoint Blocks, & `Eq. (9)` -/

section HypercubeChernoff

/-- Uniform probability distribution over the Boolean hypercube `Fin M → Bool` (`wt ω = 1 / 2^M`). -/
noncomputable def uniformCubeDist (M : Nat) : FinDist (Fin M → Bool) where
  wt _ := 1 / (2 : ℝ) ^ M
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    have hpos : (2 : ℝ) ^ M ≠ 0 := by positivity
    simp only [Nat.cast_ofNat]
    field_simp

/-- Two finite distributions with identical weights are equal. -/
theorem finDist_eq_of_wt {Ω : Type*} [Fintype Ω] {μ ν : FinDist Ω} (h : ∀ ω, μ.wt ω = ν.wt ω) :
    μ = ν := by
  cases μ
  cases ν
  congr
  funext ω
  exact h ω

/-- `uniformCubeDist M` coincides identically with `bernoulliProdIndepDist M (fun _ => 1 / 2)`. -/
theorem uniformCubeDist_eq_bernoulli (M : Nat) :
    uniformCubeDist M =
      bernoulliProdIndepDist M (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num) := by
  refine finDist_eq_of_wt fun ω => ?_
  dsimp [uniformCubeDist, bernoulliProdIndepDist]
  have hhalf : ∀ i : Fin M, (if ω i = true then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := by
    intro i; split_ifs <;> norm_num
  simp_rw [hhalf, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [one_div_pow]

/-- Exponential upper bound `Real.exp (2 / 3 : ℝ) ≤ 2` needed for `chernoff_upper_log_ineq`. -/
theorem exp_two_thirds_le_two : Real.exp (2 / 3 : ℝ) ≤ 2 := by
  have h15 : (14 / 15 : ℝ) ≤ Real.exp (-(1 / 15 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 15 : ℝ))]
  have hinv : Real.exp (1 / 15 : ℝ) ≤ 15 / 14 := by
    rw [Real.exp_neg] at h15
    have hpos : 0 < Real.exp (1 / 15 : ℝ) := Real.exp_pos _
    have h1 : (14 / 15 : ℝ) * Real.exp (1 / 15 : ℝ) ≤ 1 := by
      calc (14 / 15 : ℝ) * Real.exp (1 / 15 : ℝ)
          ≤ (Real.exp (1 / 15 : ℝ))⁻¹ * Real.exp (1 / 15 : ℝ) :=
            mul_le_mul_of_nonneg_right h15 (le_of_lt hpos)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
    linarith
  have hpow : Real.exp (2 / 3 : ℝ) = (Real.exp (1 / 15 : ℝ)) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hpow]
  calc (Real.exp (1 / 15 : ℝ)) ^ 10
      ≤ (15 / 14 : ℝ) ^ 10 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hinv 10
    _ ≤ 2 := by norm_num

/-- For all `0 ≤ x ≤ 1`, `(2 / 3) * x ≤ Real.log (1 + x)`. -/
theorem two_thirds_mul_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (2 / 3 : ℝ) * x ≤ Real.log (1 + x) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 / 3 : ℝ))
    (by linarith : (0 : ℝ) ≤ 1 - x) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hexp_le : Real.exp ((2 / 3 : ℝ) * x) ≤ 1 + x := by
    calc Real.exp ((2 / 3 : ℝ) * x)
        = Real.exp (x * (2 / 3)) := by rw [mul_comm]
      _ ≤ (1 - x) + x * Real.exp (2 / 3) := hconv
      _ ≤ (1 - x) + x * 2 := by nlinarith [exp_two_thirds_le_two]
      _ = 1 + x := by ring
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact hexp_le

/-- Elementary calculus inequality for **Chernoff Upper Tail**:
for all `0 ≤ δ ≤ 1`, `δ ^ 2 / 3 ≤ (1 + δ) * Real.log (1 + δ) - δ`. -/
theorem chernoff_upper_log_ineq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ ^ 2 / 3 ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  let g (x : ℝ) : ℝ := (1 + x) * Real.log (1 + x) - x - x ^ 2 / 3
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (Real.log (1 + x) - 2 / 3 * x) x := by
    intro x hx
    have h1x : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hadd : HasDerivAt (fun t : ℝ => 1 + t) 1 x :=
      (hasDerivAt_id x).const_add 1
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := hadd.log h1x
    have hprod : HasDerivAt (fun t : ℝ => (1 + t) * Real.log (1 + t))
        (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x := hadd.mul hlog
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 3) ((2 * x ^ (2 - 1)) / 3) x :=
      (hasDerivAt_pow 2 x).div_const 3
    have hcomb := (hprod.sub (hasDerivAt_id x)).sub hsq
    have hval : 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 - (2 * x ^ (2 - 1)) / 3 =
        Real.log (1 + x) - 2 / 3 * x := by
      field_simp [h1x]
      ring
    rw [← hval]
    exact hcomb
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).deriv]
      linarith [two_thirds_mul_le_log_one_add (le_of_lt hx.1) (le_of_lt hx.2)]
  have h0 : g 0 = 0 := by simp [g]
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hδ0, hδ1⟩ hδ0
  rw [h0] at hle
  dsimp only [g] at hle
  linarith

/-- **One-Sided Chernoff Upper Tail in `exp(-δ^2 μ / 3)` Form:**
For `0 < δ ≤ 1` and any independent Bernoulli product `bernoulliProdIndepDist M p hp0 hp1`
with mean `μ = ∑ i, p i`, `Pr[∑ X_i ≥ (1 + δ) μ] ≤ exp(-(δ^2 μ / 3))`. -/
theorem bernoulli_chernoff_upper_exp {M : Nat} {p : Fin M → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let μ : ℝ := ∑ i : Fin M, p i
    let dist := bernoulliProdIndepDist M p hp0 hp1
    dist.prob (fun ω => (1 + δ) * μ ≤ ∑ i : Fin M, if ω i = true then (1 : ℝ) else 0) ≤
      Real.exp (-(δ ^ 2 * μ / 3)) := by
  intro μ dist
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ => hp0 i
  have h1δ : 0 < 1 + δ := by linarith
  have hup := (lemma35_chernoff_upper hp0 hp1 hδ0).1
  have hbase : Real.exp δ / (1 + δ) ^ (1 + δ) ≤ Real.exp (-(δ ^ 2 / 3)) := by
    rw [Real.rpow_def_of_pos h1δ, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    linarith [chernoff_upper_log_ineq (le_of_lt hδ0) hδ1]
  calc
    dist.prob (fun ω => (1 + δ) * μ ≤ ∑ i : Fin M, if ω i = true then (1 : ℝ) else 0)
        ≤ (Real.exp δ / (1 + δ) ^ (1 + δ)) ^ μ := hup
    _ ≤ (Real.exp (-(δ ^ 2 / 3))) ^ μ := Real.rpow_le_rpow (by positivity) hbase hμ0
    _ = Real.exp (-(δ ^ 2 * μ / 3)) := by rw [← Real.exp_mul]; congr 1; ring

/-- **Two-Sided Chernoff Tail (`[KS15-E4]`):**
For `0 < δ < 1` and `bernoulliProdIndepDist M p hp0 hp1` with mean `μ = ∑ i, p i`,
`Pr[∑ X_i ≤ (1 - δ) μ ∨ (1 + δ) μ ≤ ∑ X_i] ≤ 2 * exp(-(δ^2 μ / 3))`. -/
theorem bernoulli_chernoff_two_sided {M : Nat} {p : Fin M → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let μ : ℝ := ∑ i : Fin M, p i
    let dist := bernoulliProdIndepDist M p hp0 hp1
    dist.prob (fun ω =>
        (∑ i : Fin M, if ω i = true then (1 : ℝ) else 0) ≤ (1 - δ) * μ ∨
        (1 + δ) * μ ≤ ∑ i : Fin M, if ω i = true then (1 : ℝ) else 0) ≤
      2 * Real.exp (-(δ ^ 2 * μ / 3)) := by
  intro μ dist
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ => hp0 i
  have hlo : dist.prob (fun ω =>
      (∑ i : Fin M, if ω i = true then (1 : ℝ) else 0) ≤ (1 - δ) * μ) ≤
      Real.exp (-(δ ^ 2 * μ / 3)) := by
    have h35 := (lemma35_chernoff_lower hp0 hp1 hδ0 hδ1).1.trans
      (lemma35_chernoff_lower hp0 hp1 hδ0 hδ1).2
    refine h35.trans (Real.exp_le_exp.mpr ?_)
    have hnn : 0 ≤ δ ^ 2 * μ := by positivity
    linarith
  have hhi := bernoulli_chernoff_upper_exp hp0 hp1 hδ0 (le_of_lt hδ1)
  have hunion := dist.prob_or_le
    (fun ω => (∑ i : Fin M, if ω i = true then (1 : ℝ) else 0) ≤ (1 - δ) * μ)
    (fun ω => (1 + δ) * μ ≤ ∑ i : Fin M, if ω i = true then (1 : ℝ) else 0)
  linarith

/-- Two-sided Chernoff tail for Hamming weight on the uniform Boolean hypercube `uniformCubeDist n`:
`Pr[#{v | ω v = true} ≤ (1 - δ) * (n / 2) ∨ (1 + δ) * (n / 2) ≤ #{v | ω v = true}] ≤ 2 * exp(-δ^2 n / 6)`. -/
theorem uniformCube_hamming_two_sided_chernoff {n : Nat} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (uniformCubeDist n).prob (fun ω =>
        ((Finset.univ.filter fun v : Fin n => ω v = true).card : ℝ) ≤ (1 - δ) * (n / 2 : ℝ) ∨
        (1 + δ) * (n / 2 : ℝ) ≤ ((Finset.univ.filter fun v : Fin n => ω v = true).card : ℝ)) ≤
      2 * Real.exp (-(δ ^ 2 * (n : ℝ) / 6)) := by
  classical
  rw [uniformCubeDist_eq_bernoulli]
  have hsum_card : ∀ ω : Fin n → Bool,
      ((Finset.univ.filter fun v : Fin n => ω v = true).card : ℝ) =
        ∑ i : Fin n, if ω i = true then (1 : ℝ) else 0 := fun ω => by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  simp_rw [hsum_card]
  have hμ : (∑ _i : Fin n, (1 / 2 : ℝ)) = (n : ℝ) / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2 := bernoulli_chernoff_two_sided (M := n) (p := fun _ => (1 / 2 : ℝ))
    (fun _ => by norm_num) (fun _ => by norm_num) hδ0 hδ1
  dsimp only at h2
  rw [hμ] at h2
  refine h2.trans_eq ?_
  congr 2
  ring

/-- Helper: general induction pushing uniform Boolean assignments on `B : Finset (Fin N)` onto
independent Bernoulli coordinates over pairwise disjoint blocks `S : Fin m → Finset (Fin N)`. -/
private theorem finset_bool_disjoint_block_pushforward {N : Nat} :
    ∀ (m : Nat) (B : Finset (Fin N)) (S : Fin m → Finset (Fin N))
      (hsub : ∀ a : Fin m, S a ⊆ B),
      (∀ a b : Fin m, a ≠ b → Disjoint (S a) (S b)) →
      ∀ (hit : ∀ a : Fin m, (S a → Bool) → Bool)
      (P : (Fin m → Bool) → Prop) [DecidablePred P],
      let hp0 : ∀ a, 0 ≤ ((Finset.univ.filter fun σ : S a → Bool => hit a σ = true).card : ℝ) /
          (2 : ℝ) ^ (S a).card := fun _ => by positivity
      let hp1 : ∀ a, ((Finset.univ.filter fun σ : S a → Bool => hit a σ = true).card : ℝ) /
          (2 : ℝ) ^ (S a).card ≤ 1 := fun a => by
        rw [div_le_one (by positivity)]
        have hle := Finset.card_filter_le (Finset.univ : Finset (S a → Bool))
          (fun σ => hit a σ = true)
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hle
        exact_mod_cast hle
      ((Finset.univ.filter fun f : B → Bool =>
          P fun a : Fin m => hit a (fun v => f ⟨v.1, hsub a v.2⟩)).card : ℝ) / (2 : ℝ) ^ B.card =
        (bernoulliProdIndepDist m
          (fun a => ((Finset.univ.filter fun σ : S a → Bool => hit a σ = true).card : ℝ) /
            (2 : ℝ) ^ (S a).card) hp0 hp1).prob P := by
  classical
  intro m
  induction m with
  | zero =>
      intro B S hsub _ hit P _ hp0 hp1
      have hcard0 : (Finset.univ.filter fun f : B → Bool =>
          P fun a => hit a (fun v => f ⟨v.1, hsub a v.2⟩)).card =
          if P Fin.elim0 then 2 ^ B.card else 0 := by
        by_cases hp : P Fin.elim0
        · simp only [hp, ↓reduceIte]
          have hall : (Finset.univ.filter fun f : B → Bool =>
              P fun a => hit a (fun v => f ⟨v.1, hsub a v.2⟩)) = Finset.univ := by
            ext f
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rwa [show (fun a : Fin 0 => hit a _) = Fin.elim0 from funext fun a => Fin.elim0 a]
          rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        · simp only [hp, ↓reduceIte]
          have h0 : (Finset.univ.filter fun f : B → Bool =>
              P fun a => hit a (fun v => f ⟨v.1, hsub a v.2⟩)) = ∅ := by
            ext f
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rwa [show (fun a : Fin 0 => hit a _) = Fin.elim0 from funext fun a => Fin.elim0 a]
          rw [h0, Finset.card_empty]
      have hprob0 : (bernoulliProdIndepDist 0 _ hp0 hp1).prob P = if P Fin.elim0 then 1 else 0 := by
        unfold FinDist.prob bernoulliProdIndepDist
        by_cases hp : P Fin.elim0
        · simp only [hp, ↓reduceIte]
          have hall : (Finset.univ.filter P : Finset (Fin 0 → Bool)) = Finset.univ := by
            ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            rwa [show T = Fin.elim0 from funext fun a => Fin.elim0 a]
          rw [hall]
          simp_rw [Fin.prod_univ_zero]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin]
          norm_num
        · simp only [hp, ↓reduceIte]
          have h0 : (Finset.univ.filter P : Finset (Fin 0 → Bool)) = ∅ := by
            ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            rwa [show T = Fin.elim0 from funext fun a => Fin.elim0 a]
          rw [h0, Finset.sum_empty]
      rw [hcard0, hprob0]
      split_ifs with hp
      · simp
      · simp
  | succ m ih =>
      intro B S hsub hdisj hit P _ hp0 hp1
      let B' := B \ S 0
      let S' : Fin m → Finset (Fin N) := fun j => S j.succ
      have hsub' : ∀ j : Fin m, S' j ⊆ B' := fun j v hv =>
        Finset.mem_sdiff.mpr ⟨hsub j.succ hv,
          Finset.disjoint_left.mp (hdisj j.succ 0 (Fin.succ_ne_zero j)) hv⟩
      have hdisj' : ∀ a b : Fin m, a ≠ b → Disjoint (S' a) (S' b) := fun a b hab =>
        hdisj a.succ b.succ (Fin.succ_injective m |>.ne hab)
      let eB : (B → Bool) ≃ (S 0 → Bool) × (B' → Bool) :=
        { toFun := fun f => (fun v => f ⟨v.1, hsub 0 v.2⟩, fun v => f ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩)
          invFun := fun p v =>
            if h0 : v.1 ∈ S 0 then p.1 ⟨v.1, h0⟩ else p.2 ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, h0⟩⟩
          left_inv := fun f => funext fun v => by
            by_cases h0 : v.1 ∈ S 0
            · simp [h0]
            · simp [h0]
          right_inv := fun p => Prod.ext
            (funext fun v => by simp [v.2])
            (funext fun v => by
              have hnv : v.1 ∉ S 0 := (Finset.mem_sdiff.mp v.2).2
              simp [hnv]) }
      let eT : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun T => (T 0, fun j => T j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun T => by
            funext i
            refine Fin.cases rfl (fun j => rfl) i
          right_inv := fun p => Prod.ext rfl rfl }
      let hit' : ∀ j : Fin m, (S' j → Bool) → Bool := fun j σ => hit j.succ σ
      let Ptrue : (Fin m → Bool) → Prop := fun T => P (Fin.cons true T)
      let Pfalse : (Fin m → Bool) → Prop := fun T => P (Fin.cons false T)
      let c0T := (Finset.univ.filter fun σ : S 0 → Bool => hit 0 σ = true).card
      let c0F := (Finset.univ.filter fun σ : S 0 → Bool => hit 0 σ = false).card
      have hc0_sum : c0T + c0F = 2 ^ (S 0).card := by
        have h1 : ∀ σ : S 0 → Bool,
            (if hit 0 σ = true then 1 else 0) + (if hit 0 σ = false then 1 else 0) = 1 :=
          fun σ => by cases hit 0 σ <;> simp
        dsimp only [c0T, c0F]
        rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe, smul_eq_mul, mul_one]
      have hB_card : B.card = (S 0).card + B'.card := by
        have h : B'.card + (S 0).card = B.card := Finset.card_sdiff_add_card_eq_card (hsub 0)
        omega
      let N_true := (Finset.univ.filter fun f' : B' → Bool =>
        Ptrue fun j => hit' j (fun v => f' ⟨v.1, hsub' j v.2⟩)).card
      let N_false := (Finset.univ.filter fun f' : B' → Bool =>
        Pfalse fun j => hit' j (fun v => f' ⟨v.1, hsub' j v.2⟩)).card
      have hcard_split : (Finset.univ.filter fun f : B → Bool =>
          P fun a => hit a (fun v => f ⟨v.1, hsub a v.2⟩)).card = c0T * N_true + c0F * N_false := by
        let G : Finset ((S 0 → Bool) × (B' → Bool)) :=
          Finset.univ.filter fun p => P (Fin.cons (hit 0 p.1) fun j =>
            hit' j (fun v => p.2 ⟨v.1, hsub' j v.2⟩))
        have heq_eB : (Finset.univ.filter fun f : B → Bool =>
            P fun a => hit a (fun v => f ⟨v.1, hsub a v.2⟩)).card = G.card := by
          refine Finset.card_bij (fun f _ => eB f) (fun f hf => ?_)
            (fun _ _ _ _ h => eB.injective h) (fun p hp => ?_)
          · simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
            have hcons : (Fin.cons (hit 0 (eB f).1) fun j =>
                hit' j fun v => (eB f).2 ⟨v.1, hsub' j v.2⟩) =
                fun a => hit a fun v => f ⟨v.1, hsub a v.2⟩ := by
              funext a
              refine Fin.cases rfl (fun j => rfl) a
            rwa [hcons]
          · refine ⟨eB.symm p, ?_, eB.apply_symm_apply p⟩
            simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            have hcons : (fun a => hit a fun v => (eB.symm p) ⟨v.1, hsub a v.2⟩) =
                Fin.cons (hit 0 p.1) fun j => hit' j fun v => p.2 ⟨v.1, hsub' j v.2⟩ := by
              funext a
              refine Fin.cases ?_ (fun j => ?_) a
              · simp only [Fin.cons_zero]
                congr 1; funext v; simp [eB]
              · simp only [Fin.cons_succ, hit']
                congr 1; funext v
                have hnv : v.1 ∉ S 0 := Finset.disjoint_left.mp (hdisj j.succ 0 (Fin.succ_ne_zero j)) v.2
                simp [eB, hnv]
            rwa [hcons]
        rw [heq_eB]
        have hG_part : G =
            ((Finset.univ.filter fun σ : S 0 → Bool => hit 0 σ = true) ×ˢ
              (Finset.univ.filter fun f' : B' → Bool =>
                Ptrue fun j => hit' j (fun v => f' ⟨v.1, hsub' j v.2⟩))) ∪
            ((Finset.univ.filter fun σ : S 0 → Bool => hit 0 σ = false) ×ˢ
              (Finset.univ.filter fun f' : B' → Bool =>
                Pfalse fun j => hit' j (fun v => f' ⟨v.1, hsub' j v.2⟩))) := by
          ext ⟨σ, f'⟩
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_product, Ptrue, Pfalse]
          cases hit 0 σ <;> simp
        have hG_disj : Disjoint
            ((Finset.univ.filter fun σ : S 0 → Bool => hit 0 σ = true) ×ˢ
              (Finset.univ.filter fun f' : B' → Bool =>
                Ptrue fun j => hit' j (fun v => f' ⟨v.1, hsub' j v.2⟩)))
            ((Finset.univ.filter fun σ : S 0 → Bool => hit 0 σ = false) ×ˢ
              (Finset.univ.filter fun f' : B' → Bool =>
                Pfalse fun j => hit' j (fun v => f' ⟨v.1, hsub' j v.2⟩))) := by
          rw [Finset.disjoint_left]
          rintro ⟨σ, _⟩ h1 h2
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          have := h1.1.symm.trans h2.1
          contradiction
        rw [hG_part, Finset.card_union_of_disjoint hG_disj, Finset.card_product, Finset.card_product]
      have ihT := ih B' S' hsub' hdisj' hit' Ptrue
      have ihF := ih B' S' hsub' hdisj' hit' Pfalse
      dsimp only at ihT ihF
      have hp_eq : ∀ b : Bool, (if b = true then
          ((Finset.univ.filter fun σ : S 0 → Bool => hit 0 σ = true).card : ℝ) / (2 : ℝ) ^ (S 0).card
          else 1 - ((Finset.univ.filter fun σ : S 0 → Bool => hit 0 σ = true).card : ℝ) /
            (2 : ℝ) ^ (S 0).card) =
          if b = true then (c0T : ℝ) / (2 : ℝ) ^ (S 0).card else (c0F : ℝ) / (2 : ℝ) ^ (S 0).card := by
        intro b
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hhc : (c0T : ℝ) + (c0F : ℝ) = (2 : ℝ) ^ (S 0).card := by exact_mod_cast hc0_sum
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (S 0).card := by positivity
          field_simp
          linarith
        · rfl
      have hprob_split :
          (bernoulliProdIndepDist (m + 1) _ hp0 hp1).prob P =
            ((c0T : ℝ) / (2 : ℝ) ^ (S 0).card) * (bernoulliProdIndepDist m _ (fun j => hp0 j.succ)
              (fun j => hp1 j.succ)).prob Ptrue +
            ((c0F : ℝ) / (2 : ℝ) ^ (S 0).card) * (bernoulliProdIndepDist m _ (fun j => hp0 j.succ)
              (fun j => hp1 j.succ)).prob Pfalse := by
        unfold FinDist.prob bernoulliProdIndepDist
        have hsum_eT : (∑ T ∈ (Finset.univ.filter P : Finset (Fin (m + 1) → Bool)),
            ∏ a : Fin (m + 1), if T a = true then
              ((Finset.univ.filter fun σ : S a → Bool => hit a σ = true).card : ℝ) / (2 : ℝ) ^ (S a).card
            else 1 - ((Finset.univ.filter fun σ : S a → Bool => hit a σ = true).card : ℝ) /
              (2 : ℝ) ^ (S a).card) =
            ∑ b : Bool, ∑ T' ∈ (Finset.univ.filter fun T' => P (Fin.cons b T')),
              (if b = true then (c0T : ℝ) / (2 : ℝ) ^ (S 0).card
                else (c0F : ℝ) / (2 : ℝ) ^ (S 0).card) *
              ∏ j : Fin m, if T' j = true then
                ((Finset.univ.filter fun σ : S j.succ → Bool => hit j.succ σ = true).card : ℝ) /
                  (2 : ℝ) ^ (S j.succ).card
              else 1 - ((Finset.univ.filter fun σ : S j.succ → Bool => hit j.succ σ = true).card : ℝ) /
                (2 : ℝ) ^ (S j.succ).card := by
          rw [Finset.sum_filter]
          refine (Fintype.sum_equiv eT _
            (fun p => if P (Fin.cons p.1 p.2) then
              (if p.1 = true then (c0T : ℝ) / (2 : ℝ) ^ (S 0).card
                else (c0F : ℝ) / (2 : ℝ) ^ (S 0).card) *
              ∏ j : Fin m, if p.2 j = true then
                ((Finset.univ.filter fun σ : S j.succ → Bool => hit j.succ σ = true).card : ℝ) /
                  (2 : ℝ) ^ (S j.succ).card
              else 1 - ((Finset.univ.filter fun σ : S j.succ → Bool => hit j.succ σ = true).card : ℝ) /
                (2 : ℝ) ^ (S j.succ).card
            else 0) ?_).trans ?_
          · intro T
            simp only [eT, Equiv.coe_fn_mk]
            have hcons : Fin.cons (T 0) (fun j => T j.succ) = T :=
              funext (Fin.cases rfl (fun j => rfl))
            rw [hcons, Fin.prod_univ_succ, hp_eq (T 0)]
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.sum_filter]
        rw [hsum_eT, Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, ← Finset.mul_sum]
        rfl
      dsimp only [N_true, N_false] at hcard_split
      dsimp only [S', hit'] at ihT ihF hcard_split
      rw [hprob_split, ← ihT, ← ihF, hcard_split, hB_card, pow_add]
      push_cast
      have h2_0 : (2 : ℝ) ^ (S 0).card ≠ 0 := by positivity
      have h2_B : (2 : ℝ) ^ B'.card ≠ 0 := by positivity
      field_simp

/-- Cardinality of `{σ : U → Bool | #{v | σ v = true} = i}` equals `U.card.choose i`. -/
theorem card_bool_fun_card_true_eq_choose {N : Nat} (U : Finset (Fin N)) (i : Nat) :
    (Finset.univ.filter fun σ : U → Bool =>
      (Finset.univ.filter fun v : U => σ v = true).card = i).card = U.card.choose i := by
  classical
  let eqv : (U → Bool) ≃ Finset U :=
    { toFun := fun σ => Finset.univ.filter fun v => σ v = true
      invFun := fun s v => decide (v ∈ s)
      left_inv := fun σ => funext fun v => by by_cases h : σ v = true <;> simp [h]
      right_inv := fun s => by ext v; simp }
  have hbij : (Finset.univ.filter fun σ : U → Bool =>
      (Finset.univ.filter fun v : U => σ v = true).card = i).card =
      ((Finset.univ : Finset U).powersetCard i).card := by
    refine Finset.card_bij (fun σ _ => eqv σ) (fun σ hσ => ?_)
      (fun _ _ _ _ h => eqv.injective h) (fun s hs => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hσ⟩
    · refine ⟨eqv.symm s, ?_, eqv.apply_symm_apply s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcard := (Finset.mem_powersetCard.mp hs).2
      change (eqv (eqv.symm s)).card = i
      rw [eqv.apply_symm_apply s]
      exact hcard
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]

/-- Indicator on `ω : Fin N → Bool` firing when `i < (S a).card` and `|(S a ∩ A ω)| = i`. -/
noncomputable def blockHit {N m : Nat} (S : Fin m → Finset (Fin N)) (i : Nat)
    (a : Fin m) (ω : Fin N → Bool) : Bool := by
  classical
  exact decide (i < (S a).card ∧ (Finset.univ.filter fun v : Fin N => v ∈ S a ∧ ω v = true).card = i)

/-- **Disjoint-Block Hypercube Pushforward (`uniformCube_prob_disjoint_block_eq`):**
When blocks `S : Fin m → Finset (Fin N)` are pairwise disjoint, the joint vector of indicators
`fun a => blockHit S i a ω` under `uniformCubeDist N` has the exact same law as independent
Bernoulli trials `bernoulliProdIndepDist m p` with `p a = (S a).card.choose i / 2 ^ (S a).card`
(when `i < (S a).card`, else `0`). -/
theorem uniformCube_prob_disjoint_block_eq {N m : Nat} (S : Fin m → Finset (Fin N))
    (hdisj : ∀ a b : Fin m, a ≠ b → Disjoint (S a) (S b)) (i : Nat)
    (P : (Fin m → Bool) → Prop) [DecidablePred P] :
    let p : Fin m → ℝ := fun a =>
      if i < (S a).card then ((S a).card.choose i : ℝ) / (2 : ℝ) ^ (S a).card else 0
    let hp0 : ∀ a, 0 ≤ p a := fun a => by dsimp only [p]; split_ifs <;> positivity
    let hp1 : ∀ a, p a ≤ 1 := fun a => by
      dsimp only [p]
      split_ifs with h
      · rw [div_le_one (by positivity)]
        have hle : (S a).card.choose i ≤ 2 ^ (S a).card := by
          have hs := Nat.sum_range_choose (S a).card
          have hmem : i ∈ Finset.range ((S a).card + 1) := Finset.mem_range.mpr (by omega)
          exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans hs.le
        exact_mod_cast hle
      · norm_num
    (uniformCubeDist N).prob (fun ω => P (fun a => blockHit S i a ω)) =
      (bernoulliProdIndepDist m p hp0 hp1).prob P := by
  classical
  intro p hp0 hp1
  let hit : ∀ a : Fin m, (S a → Bool) → Bool := fun a σ =>
    decide (i < (S a).card ∧ (Finset.univ.filter fun v : S a => σ v = true).card = i)
  have hpush := finset_bool_disjoint_block_pushforward m (Finset.univ : Finset (Fin N)) S
    (fun _ => Finset.subset_univ _) hdisj hit P
  dsimp only at hpush
  have hc_eq : ∀ a : Fin m,
      ((Finset.univ.filter fun σ : S a → Bool => hit a σ = true).card : ℝ) / (2 : ℝ) ^ (S a).card =
      p a := by
    intro a
    by_cases hlt : i < (S a).card
    · have hflt : (Finset.univ.filter fun σ : S a → Bool => hit a σ = true) =
          Finset.univ.filter fun σ : S a → Bool =>
            (Finset.univ.filter fun v : S a => σ v = true).card = i := by
        ext σ; simp only [hit, hlt, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      rw [hflt, card_bool_fun_card_true_eq_choose]
      dsimp only [p]
      simp [hlt]
    · have hflt : (Finset.univ.filter fun σ : S a → Bool => hit a σ = true) = ∅ := by
        ext σ; simp only [hit, hlt, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq, false_and, Finset.notMem_empty]
      rw [hflt, Finset.card_empty]
      dsimp only [p]
      simp [hlt]
  let eU : (Fin N → Bool) ≃ (↥(Finset.univ : Finset (Fin N)) → Bool) :=
    { toFun := fun ω v => ω v.1
      invFun := fun f v => f ⟨v, Finset.mem_univ v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hlhs_eq : (uniformCubeDist N).prob (fun ω => P (fun a => blockHit S i a ω)) =
      ((Finset.univ.filter fun f : (↥(Finset.univ : Finset (Fin N)) → Bool) =>
        P fun a => hit a (fun v => f ⟨v.1, Finset.mem_univ v.1⟩)).card : ℝ) /
        (2 : ℝ) ^ (Finset.univ : Finset (Fin N)).card := by
    unfold FinDist.prob uniformCubeDist
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have hbij : (Finset.univ.filter fun ω : Fin N → Bool => P fun a => blockHit S i a ω).card =
        (Finset.univ.filter fun f : (↥(Finset.univ : Finset (Fin N)) → Bool) =>
          P fun a => hit a (fun v => f ⟨v.1, Finset.mem_univ v.1⟩)).card := by
      refine Finset.card_bij (fun ω _ => eU ω) (fun ω hω => ?_)
        (fun _ _ _ _ h => eU.injective h) (fun f hf => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        have hfn : (fun a : Fin m => hit a fun v => (eU ω) ⟨v.1, Finset.mem_univ v.1⟩) =
            fun a => blockHit S i a ω := by
          funext a
          have hcard : (Finset.univ.filter fun v : S a => ω v.1 = true).card =
              (Finset.univ.filter fun v : Fin N => v ∈ S a ∧ ω v = true).card := by
            refine Finset.card_bij (fun v _ => v.1)
              (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, v.2, (Finset.mem_filter.mp hv).2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun v hv => by
                have hmv := Finset.mem_filter.mp hv
                exact ⟨⟨v, hmv.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmv.2.2⟩, rfl⟩)
          change decide (i < (S a).card ∧ (Finset.univ.filter fun v : S a => ω v.1 = true).card = i) =
            decide (i < (S a).card ∧
              (Finset.univ.filter fun v : Fin N => v ∈ S a ∧ ω v = true).card = i)
          rw [hcard]
        rwa [hfn]
      · refine ⟨eU.symm f, ?_, eU.apply_symm_apply f⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        have hfn : (fun a : Fin m => blockHit S i a (eU.symm f)) =
            fun a => hit a fun v => f ⟨v.1, Finset.mem_univ v.1⟩ := by
          funext a
          have hcard : (Finset.univ.filter fun v : Fin N => v ∈ S a ∧ (eU.symm f) v = true).card =
              (Finset.univ.filter fun v : S a => f ⟨v.1, Finset.mem_univ v.1⟩ = true).card := by
            refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2.1⟩)
              (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun v hv => ⟨v.1, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, v.2, (Finset.mem_filter.mp hv).2⟩, Subtype.ext rfl⟩)
          change decide (i < (S a).card ∧
              (Finset.univ.filter fun v : Fin N => v ∈ S a ∧ (eU.symm f) v = true).card = i) =
            decide (i < (S a).card ∧
              (Finset.univ.filter fun v : S a => f ⟨v.1, Finset.mem_univ v.1⟩ = true).card = i)
          rw [hcard]
        rwa [hfn]
    rw [hbij]
    ring
  rw [hlhs_eq, hpush]
  unfold FinDist.prob bernoulliProdIndepDist
  dsimp only
  refine Finset.sum_congr rfl fun T _ => Finset.prod_congr rfl fun a _ => ?_
  rw [hc_eq a]

/-- **Color-Class `r_{i, j}` Distribution Equivalence:**
Over uniform random `ω : Fin (2 * n) → Bool` (`A ω := {v | ω v = true}`), `rCount (colorClass Q col j) (A ω) i`
is distributed identically to a sum of independent Bernoulli variables with success probabilities
`p a = (xSupport C[a]).card.choose i / 2 ^ (xSupport C[a]).card` (when `i < (xSupport C[a]).card`, else `0`). -/
theorem rCount_colorClass_eq_sum_blockHit {F : Type} [Zero F] {n q : Nat}
    (Q : List (AffLinearForm F (4 * n))) (col : Fin Q.length → Fin q) (j : Fin q) (i : Nat)
    (ω : Fin (2 * n) → Bool) :
    let A : Finset (Fin (2 * n)) := Finset.univ.filter fun v => ω v = true
    let C := colorClass Q col j
    let S : Fin C.length → Finset (Fin (2 * n)) := fun a => xSupport C[a.val]
    (rCount C A i : ℝ) = ∑ a : Fin C.length, if blockHit S i a ω = true then (1 : ℝ) else 0 := by
  classical
  intro A C S
  unfold rCount
  rw [list_countP_eq_card_fin, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hinter : xSupport C[a.val] ∩ A =
      Finset.univ.filter fun v : Fin (2 * n) => v ∈ S a ∧ ω v = true := by
    ext v
    simp [A, S, Finset.mem_inter, Finset.mem_filter]
  dsimp only [S] at hinter
  rw [hinter]
  have hbool : decide (i < (xSupport C[a.val]).card ∧
      (Finset.univ.filter fun v : Fin (2 * n) => v ∈ xSupport C[a.val] ∧ ω v = true).card = i) =
      blockHit S i a ω := by
    unfold blockHit
    rfl
  rw [hbool]
  split_ifs <;> simp

/-- Any valid conflict coloring guarantees pairwise disjointness across index positions inside
`colorClass Q col j`. -/
theorem colorClass_disjoint_at_idx {F : Type} [Zero F] {n q : Nat}
    (Q : List (AffLinearForm F (4 * n))) (col : Fin Q.length → Fin q)
    (hvalid : ∀ a b : Fin Q.length, a ≠ b → col a = col b →
      Disjoint (xSupport Q[a.val]) (xSupport Q[b.val]))
    (j : Fin q) :
    let C := colorClass Q col j
    ∀ a b : Fin C.length, a ≠ b → Disjoint (xSupport C[a.val]) (xSupport C[b.val]) := by
  intro C
  have hpw := colorClassIdx_pairwise_disjoint Q col hvalid j
  rw [List.pairwise_iff_getElem] at hpw
  intro a b hab
  have hlen : C.length = (colorClassIdx col j).length := by simp [C, colorClass]
  rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt
  · have ha' : a.val < (colorClassIdx col j).length := hlen ▸ a.isLt
    have hb' : b.val < (colorClassIdx col j).length := hlen ▸ b.isLt
    simpa [C, colorClass] using hpw a.val b.val ha' hb' hlt
  · exact absurd (Fin.ext heq) hab
  · have ha' : a.val < (colorClassIdx col j).length := hlen ▸ a.isLt
    have hb' : b.val < (colorClassIdx col j).length := hlen ▸ b.isLt
    simpa [C, colorClass] using (hpw b.val a.val hb' ha' hgt).symm

/-- Exact expectation of `r_{i, j}(A)` over uniform random `A ⊆ Fin (2 * n)` (`KS '15 Eq. (3)`):
`E[r_{i, j}] = ∑ l ∈ Icc (i + 1) M, (l.choose i : ℝ) / 2^l * (mFormSize C l : ℝ)`. -/
theorem rCount_colorClass_expect {F : Type} [Zero F] {n M q : Nat}
    (Q : List (AffLinearForm F (4 * n))) (col : Fin Q.length → Fin q) (j : Fin q) (i : Nat)
    (hM : ∀ ℓ ∈ colorClass Q col j, (xSupport ℓ).card ≤ M) :
    let C := colorClass Q col j
    (uniformCubeDist (2 * n)).expect
        (fun ω => (rCount C (Finset.univ.filter fun v => ω v = true) i : ℝ)) =
      ∑ l ∈ Finset.Icc (i + 1) M, ((l.choose i : ℝ) / (2 : ℝ) ^ l) * (mFormSize C l : ℝ) := by
  classical
  intro C
  let S : Fin C.length → Finset (Fin (2 * n)) := fun a => xSupport C[a.val]
  have hsum_ω : (fun ω : Fin (2 * n) → Bool =>
        (rCount C (Finset.univ.filter fun v => ω v = true) i : ℝ)) =
      fun ω => ∑ a : Fin C.length, if blockHit S i a ω = true then (1 : ℝ) else 0 :=
    funext fun ω => rCount_colorClass_eq_sum_blockHit Q col j i ω
  rw [hsum_ω, FinDist.expect_sum]
  have hterm : ∀ a : Fin C.length,
      (uniformCubeDist (2 * n)).expect (fun ω => if blockHit S i a ω = true then (1 : ℝ) else 0) =
        if i < (S a).card then ((S a).card.choose i : ℝ) / (2 : ℝ) ^ (S a).card else 0 := by
    intro a
    rw [← FinDist.prob_eq_expect_ite]
    let S1 : Fin 1 → Finset (Fin (2 * n)) := fun _ => S a
    have hdisj1 : ∀ x y : Fin 1, x ≠ y → Disjoint (S1 x) (S1 y) := fun x y hxy =>
      absurd (Subsingleton.elim x y) hxy
    have hprob_eq : (uniformCubeDist (2 * n)).prob (fun ω => blockHit S i a ω = true) =
        (uniformCubeDist (2 * n)).prob (fun ω => (fun t : Fin 1 => blockHit S1 i t ω) 0 = true) :=
      rfl
    rw [hprob_eq]
    have hpush := uniformCube_prob_disjoint_block_eq S1 hdisj1 i (fun T : Fin 1 → Bool => T 0 = true)
    dsimp only at hpush
    rw [hpush]
    rw [FinDist.prob_eq_expect_ite]
    have hmul_prod : (fun T : Fin 1 → Bool => if T 0 = true then (1 : ℝ) else 0) =
        fun T => ∏ t : Fin 1, if T t = true then (1 : ℝ) else 0 := by
      funext T; rw [Fin.prod_univ_one]
    rw [hmul_prod, bernoulliProdIndep_expect_prod (f := fun _ b => if b = true then (1 : ℝ) else 0)]
    simp [S1]
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  let f : Nat → ℝ := fun l => if i < l then ((l.choose i : ℝ) / (2 : ℝ) ^ l) else 0
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin C.length)))
    (t := Finset.range (M + 1)) (g := fun a : Fin C.length => (S a).card)
    (fun a _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hM C[a.val] (List.getElem_mem a.isLt))))
    (fun a => f (S a).card)
  dsimp only [f] at hfib ⊢
  rw [← hfib]
  have hsplit_range : (∑ l ∈ Finset.range (M + 1),
      ∑ a ∈ (Finset.univ.filter fun a : Fin C.length => (S a).card = l),
        if i < (S a).card then ((S a).card.choose i : ℝ) / (2 : ℝ) ^ (S a).card else 0) =
      ∑ l ∈ Finset.Icc (i + 1) M, ((l.choose i : ℝ) / (2 : ℝ) ^ l) * (mFormSize C l : ℝ) := by
    have hterm_l : ∀ l ∈ Finset.range (M + 1),
        (∑ a ∈ (Finset.univ.filter fun a : Fin C.length => (S a).card = l),
          if i < (S a).card then ((S a).card.choose i : ℝ) / (2 : ℝ) ^ (S a).card else 0) =
        if i < l then ((l.choose i : ℝ) / (2 : ℝ) ^ l) * (mFormSize C l : ℝ) else 0 := by
      intro l _
      have hconst : (∑ a ∈ (Finset.univ.filter fun a : Fin C.length => (S a).card = l),
          if i < (S a).card then ((S a).card.choose i : ℝ) / (2 : ℝ) ^ (S a).card else 0) =
          ∑ _a ∈ (Finset.univ.filter fun a : Fin C.length => (S a).card = l),
            if i < l then ((l.choose i : ℝ) / (2 : ℝ) ^ l) else 0 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [(Finset.mem_filter.mp ha).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard_m : (Finset.univ.filter fun a : Fin C.length => (S a).card = l).card =
          mFormSize C l := by
        unfold mFormSize
        rw [list_countP_eq_card_fin]
        congr 1; ext a; simp [S]
      rw [hcard_m]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm_l]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun l hl => by simp
    ext l
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  exact hsplit_range

/-- Every proper binomial coefficient `l.choose i` (`1 ≤ i`, `i + 1 ≤ l`) is at least `2`. -/
theorem two_le_choose_of_pos_lt {l i : Nat} (hi : 1 ≤ i) (hil : i + 1 ≤ l) :
    2 ≤ l.choose i := by
  induction l generalizing i with
  | zero => omega
  | succ l ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hil) with rfl | hlt
      · simp only [Nat.choose_succ_self_right]
        omega
      · rw [Nat.choose_succ_left _ _ (by omega : 0 < i)]
        by_cases hi1 : i = 1
        · subst hi1
          have h1 : 1 ≤ l.choose 1 := Nat.choose_pos (by omega)
          have h0 : l.choose 0 = 1 := Nat.choose_zero_right l
          rw [Nat.sub_self, h0]
          omega
        · have h1 : 1 ≤ l.choose i := Nat.choose_pos (by omega)
          have h2 : 1 ≤ l.choose (i - 1) := Nat.choose_pos (by omega)
          omega

/-- **Lower Bound on Active `E[r_{i, j}]` (`KS '15 §5.2.3`):**
For every `i ∈ Icc 1 (tauThreshold C M thr)`, assuming `∀ ℓ ∈ C, (xSupport ℓ).card ≤ M` and
`1 ≤ M`, we have `thr / 2 ^ (M - 1) ≤ E[r_{i, j}]`. -/
theorem rCount_colorClass_expect_ge_of_tau {F : Type} [Zero F] {n M q : Nat}
    (hM_pos : 1 ≤ M) (Q : List (AffLinearForm F (4 * n))) (col : Fin Q.length → Fin q)
    (j : Fin q) (thr : ℝ)
    (hM : ∀ ℓ ∈ colorClass Q col j, (xSupport ℓ).card ≤ M)
    {i : Nat} (hi : i ∈ Finset.Icc 1 (tauThreshold (colorClass Q col j) M thr)) :
    let C := colorClass Q col j
    thr / (2 : ℝ) ^ (M - 1) ≤
      (uniformCubeDist (2 * n)).expect
        (fun ω => (rCount C (Finset.univ.filter fun v => ω v = true) i : ℝ)) := by
  intro C
  rw [rCount_colorClass_expect Q col j i hM]
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hterm_ge : ∀ l ∈ Finset.Icc (i + 1) M,
      ((1 / (2 : ℝ) ^ (M - 1)) * (mFormSize C l : ℝ)) ≤
        ((l.choose i : ℝ) / (2 : ℝ) ^ l) * (mFormSize C l : ℝ) := by
    intro l hl
    have hl1 : i + 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hlM : l ≤ M := (Finset.mem_Icc.mp hl).2
    have hch : (2 : ℝ) ≤ (l.choose i : ℝ) := by exact_mod_cast two_le_choose_of_pos_lt hi1 hl1
    have hpow : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ M := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hlM
    have h2M : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
      have heq : M = 1 + (M - 1) := by omega
      conv_lhs => rw [heq, pow_add, pow_one]
    have hcoeff : 1 / (2 : ℝ) ^ (M - 1) ≤ (l.choose i : ℝ) / (2 : ℝ) ^ l := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * (2 : ℝ) ^ l = (2 : ℝ) ^ l := one_mul _
        _ ≤ (2 : ℝ) ^ M := hpow
        _ = 2 * (2 : ℝ) ^ (M - 1) := h2M
        _ ≤ (l.choose i : ℝ) * (2 : ℝ) ^ (M - 1) := by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (M - 1) by positivity]
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  calc
    thr / (2 : ℝ) ^ (M - 1)
        ≤ (tailCount C i : ℝ) / (2 : ℝ) ^ (M - 1) :=
          div_le_div_of_nonneg_right (tauThreshold_lower C M thr hi) (by positivity)
    _ = (1 / (2 : ℝ) ^ (M - 1)) * (∑ l ∈ Finset.Icc (i + 1) M, (mFormSize C l : ℝ)) := by
          rw [tailCount_eq_sum_mFormSize C i hM, Nat.cast_sum]; ring
    _ = ∑ l ∈ Finset.Icc (i + 1) M, ((1 / (2 : ℝ) ^ (M - 1)) * (mFormSize C l : ℝ)) :=
          Finset.mul_sum _ _ _
    _ ≤ ∑ l ∈ Finset.Icc (i + 1) M, ((l.choose i : ℝ) / (2 : ℝ) ^ l) * (mFormSize C l : ℝ) :=
          Finset.sum_le_sum hterm_ge

/-- **Active Pair Chernoff Tail (`[KS15-E4]`, `KS '15 Eq. (7)`):**
For any active `(j, i)` (`i ∈ Icc 1 (tauThreshold (colorClass Q col j) M thr)`) and `0 < δ < 1`,
`Pr[|r_{i,j}(A) - E[r_{i,j}]| ≥ δ · E[r_{i,j}]] ≤ 2 * exp(-δ^2 · thr / (3 · 2^{M - 1}))`. -/
theorem rCount_colorClass_two_sided_chernoff {F : Type} [Zero F] {n M q : Nat}
    (hM_pos : 1 ≤ M) (Q : List (AffLinearForm F (4 * n))) (col : Fin Q.length → Fin q)
    (hvalid : ∀ a b : Fin Q.length, a ≠ b → col a = col b →
      Disjoint (xSupport Q[a.val]) (xSupport Q[b.val]))
    (j : Fin q) (thr : ℝ)
    (hM : ∀ ℓ ∈ colorClass Q col j, (xSupport ℓ).card ≤ M)
    {i : Nat} (hi : i ∈ Finset.Icc 1 (tauThreshold (colorClass Q col j) M thr))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let C := colorClass Q col j
    let μ := (uniformCubeDist (2 * n)).expect
      (fun ω => (rCount C (Finset.univ.filter fun v => ω v = true) i : ℝ))
    (uniformCubeDist (2 * n)).prob (fun ω =>
        (rCount C (Finset.univ.filter fun v => ω v = true) i : ℝ) ≤ (1 - δ) * μ ∨
        (1 + δ) * μ ≤ (rCount C (Finset.univ.filter fun v => ω v = true) i : ℝ)) ≤
      2 * Real.exp (-(δ ^ 2 * thr / (3 * (2 : ℝ) ^ (M - 1)))) := by
  classical
  intro C μ
  let S : Fin C.length → Finset (Fin (2 * n)) := fun a => xSupport C[a.val]
  have hdisj : ∀ a b : Fin C.length, a ≠ b → Disjoint (S a) (S b) :=
    colorClass_disjoint_at_idx Q col hvalid j
  let p : Fin C.length → ℝ := fun a =>
    if i < (S a).card then ((S a).card.choose i : ℝ) / (2 : ℝ) ^ (S a).card else 0
  have hp0 : ∀ a, 0 ≤ p a := fun a => by dsimp only [p]; split_ifs <;> positivity
  have hp1 : ∀ a, p a ≤ 1 := fun a => by
    dsimp only [p]
    split_ifs with h
    · rw [div_le_one (by positivity)]
      have hle : (S a).card.choose i ≤ 2 ^ (S a).card := by
        have hs := Nat.sum_range_choose (S a).card
        have hmem : i ∈ Finset.range ((S a).card + 1) := Finset.mem_range.mpr (by omega)
        exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans hs.le
      exact_mod_cast hle
    · norm_num
  have hμ_eq : μ = ∑ a : Fin C.length, p a := by
    have hexp := rCount_colorClass_expect Q col j i hM
    dsimp only [C] at hexp
    have hsum_p : (∑ a : Fin C.length, p a) =
        ∑ l ∈ Finset.Icc (i + 1) M, ((l.choose i : ℝ) / (2 : ℝ) ^ l) * (mFormSize C l : ℝ) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin C.length)))
        (t := Finset.range (M + 1)) (g := fun a : Fin C.length => (S a).card)
        (fun a _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hM C[a.val] (List.getElem_mem a.isLt))))
        (fun a => if i < (S a).card then ((S a).card.choose i : ℝ) / (2 : ℝ) ^ (S a).card else 0)
      rw [← hfib]
      have hterm_l : ∀ l ∈ Finset.range (M + 1),
          (∑ a ∈ (Finset.univ.filter fun a : Fin C.length => (S a).card = l),
            if i < (S a).card then ((S a).card.choose i : ℝ) / (2 : ℝ) ^ (S a).card else 0) =
          if i < l then ((l.choose i : ℝ) / (2 : ℝ) ^ l) * (mFormSize C l : ℝ) else 0 := by
        intro l _
        have hconst : (∑ a ∈ (Finset.univ.filter fun a : Fin C.length => (S a).card = l),
            if i < (S a).card then ((S a).card.choose i : ℝ) / (2 : ℝ) ^ (S a).card else 0) =
            ∑ _a ∈ (Finset.univ.filter fun a : Fin C.length => (S a).card = l),
              if i < l then ((l.choose i : ℝ) / (2 : ℝ) ^ l) else 0 := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [(Finset.mem_filter.mp ha).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul]
        have hcard_m : (Finset.univ.filter fun a : Fin C.length => (S a).card = l).card =
            mFormSize C l := by
          unfold mFormSize
          rw [list_countP_eq_card_fin]
          congr 1; ext a; simp [S]
        rw [hcard_m]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm_l, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun l hl => by simp
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      omega
    exact hexp.trans hsum_p.symm
  have hrew : (uniformCubeDist (2 * n)).prob (fun ω =>
      (rCount C (Finset.univ.filter fun v => ω v = true) i : ℝ) ≤ (1 - δ) * μ ∨
      (1 + δ) * μ ≤ (rCount C (Finset.univ.filter fun v => ω v = true) i : ℝ)) =
      (uniformCubeDist (2 * n)).prob (fun ω =>
        (∑ a : Fin C.length, if blockHit S i a ω = true then (1 : ℝ) else 0) ≤
          (1 - δ) * (∑ a : Fin C.length, p a) ∨
        (1 + δ) * (∑ a : Fin C.length, p a) ≤
          ∑ a : Fin C.length, if blockHit S i a ω = true then (1 : ℝ) else 0) := by
    unfold FinDist.prob
    congr 1
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rCount_colorClass_eq_sum_blockHit Q col j i ω, hμ_eq]
  rw [hrew]
  have hpush := uniformCube_prob_disjoint_block_eq S hdisj i (fun T : Fin C.length → Bool =>
    (∑ a : Fin C.length, if T a = true then (1 : ℝ) else 0) ≤
      (1 - δ) * (∑ a : Fin C.length, p a) ∨
    (1 + δ) * (∑ a : Fin C.length, p a) ≤
      ∑ a : Fin C.length, if T a = true then (1 : ℝ) else 0)
  dsimp only at hpush
  rw [hpush]
  have hch := bernoulli_chernoff_two_sided hp0 hp1 hδ0 hδ1
  dsimp only at hch
  have hμ_ge := rCount_colorClass_expect_ge_of_tau hM_pos Q col j thr hM hi
  dsimp only at hμ_ge
  have hμ_ge' : thr / (2 : ℝ) ^ (M - 1) ≤ ∑ a : Fin C.length, p a := by
    rw [← hμ_eq]
    exact hμ_ge
  refine hch.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  have hneg : δ ^ 2 * (thr / (2 : ℝ) ^ (M - 1)) / 3 ≤ δ ^ 2 * (∑ a : Fin C.length, p a) / 3 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left hμ_ge' (sq_nonneg δ)
  linarith [show δ ^ 2 * (thr / (2 : ℝ) ^ (M - 1)) / 3 = δ ^ 2 * thr / (3 * (2 : ℝ) ^ (M - 1)) by ring]

private theorem add_one_mul_choose_eq :
    ∀ m s : Nat, (m + 1) * m.choose s = (s + 1) * (m + 1).choose (s + 1)
  | 0, 0 => by simp
  | 0, s + 1 => by
      rw [Nat.choose_eq_zero_of_lt (by omega : 0 < s + 1),
        Nat.choose_eq_zero_of_lt (by omega : 0 + 1 < s + 1 + 1)]
      ring
  | m + 1, 0 => by simp
  | m + 1, s + 1 => by
      have ih1 := add_one_mul_choose_eq m (s + 1)
      have ih2 := add_one_mul_choose_eq m s
      have hpas : (m + 1).choose (s + 1) = m.choose s + m.choose (s + 1) := by
        simpa [Nat.succ_eq_add_one] using Nat.choose_succ_succ m s
      have hpas2 : (m + 1 + 1).choose (s + 1 + 1) =
          (m + 1).choose (s + 1) + (m + 1).choose (s + 1 + 1) := by
        simpa [Nat.succ_eq_add_one] using Nat.choose_succ_succ (m + 1) (s + 1)
      calc (m + 1 + 1) * (m + 1).choose (s + 1)
          = (m + 1) * (m + 1).choose (s + 1) + (m + 1).choose (s + 1) := by ring
        _ = (m + 1) * (m.choose s + m.choose (s + 1)) + (m + 1).choose (s + 1) := by rw [hpas]
        _ = (m + 1) * m.choose s + (m + 1) * m.choose (s + 1) + (m + 1).choose (s + 1) := by ring
        _ = (s + 1) * (m + 1).choose (s + 1) + (s + 1 + 1) * (m + 1).choose (s + 1 + 1) +
              (m + 1).choose (s + 1) := by rw [ih2, ih1]
        _ = (s + 1 + 1) * ((m + 1).choose (s + 1) + (m + 1).choose (s + 1 + 1)) := by ring
        _ = (s + 1 + 1) * (m + 1 + 1).choose (s + 1 + 1) := by rw [← hpas2]

/-- Combinatorial identity for `KS '15 Eq. (9)`: for every `l ≥ 2`,
`∑ i ∈ Finset.Icc 1 (l - 1), i * l.choose i = l * (2 ^ (l - 1) - 1)`. -/
theorem sum_Icc_mul_choose {l : Nat} (hl : 2 ≤ l) :
    ∑ i ∈ Finset.Icc 1 (l - 1), i * l.choose i = l * (2 ^ (l - 1) - 1) := by
  have hterm : ∀ i ∈ Finset.Icc 1 (l - 1), i * l.choose i = l * (l - 1).choose (i - 1) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, i = s + 1 := ⟨i - 1, by omega⟩
    simpa [Nat.succ_sub_one] using (add_one_mul_choose_eq m s).symm
  rw [Finset.sum_congr rfl hterm]
  have hbij : (∑ i ∈ Finset.Icc 1 (l - 1), l * (l - 1).choose (i - 1)) =
      ∑ s ∈ Finset.range (l - 1), l * (l - 1).choose s := by
    refine Finset.sum_bij (fun i _ => i - 1)
      (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ heq => by
        have := (Finset.mem_Icc.mp hi₁).1
        have := (Finset.mem_Icc.mp hi₂).1
        omega)
      (fun s hs => ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hs; omega⟩,
        by omega⟩)
      (fun _ _ => rfl)
  rw [hbij, ← Finset.mul_sum]
  congr 1
  have hfull := Nat.sum_range_choose (l - 1)
  have heq_rng : l - 1 + 1 = l := by omega
  have hsplit : (∑ s ∈ Finset.range (l - 1 + 1), (l - 1).choose s) =
      (∑ s ∈ Finset.range (l - 1), (l - 1).choose s) + (l - 1).choose (l - 1) :=
    Finset.sum_range_succ _ _
  rw [hfull, Nat.choose_self] at hsplit
  omega

/-- **`KS '15 Eq. (9)` Double-Sum Expectation Bound:**
For any `1 ≤ M` and list `Q` whose forms satisfy `2 ≤ |xSupport ℓ| ≤ M`,
`∑ i ∈ Icc 1 (M - 1), i * ∑ l ∈ Icc (i + 1) M, (l.choose i / 2^l) * m_l ≤ (1 - 2^(-(M - 1))) * r_Q / 2`. -/
theorem ks15_eq9_sum_i_mul_expect_le {F : Type} [Zero F] {n M : Nat} (hM : 1 ≤ M)
    (Q : List (AffLinearForm F (4 * n)))
    (hbnd : ∀ ℓ ∈ Q, 2 ≤ (xSupport ℓ).card ∧ (xSupport ℓ).card ≤ M) :
    (∑ i ∈ Finset.Icc 1 (M - 1), (i : ℝ) *
        ∑ l ∈ Finset.Icc (i + 1) M, ((l.choose i : ℝ) / (2 : ℝ) ^ l) * (mFormSize Q l : ℝ)) ≤
      (1 - 1 / (2 : ℝ) ^ (M - 1)) * (rVarCount Q : ℝ) / 2 := by
  have hswap :
      (∑ i ∈ Finset.Icc 1 (M - 1), (i : ℝ) *
        ∑ l ∈ Finset.Icc (i + 1) M, ((l.choose i : ℝ) / (2 : ℝ) ^ l) * (mFormSize Q l : ℝ)) =
      ∑ l ∈ Finset.Icc 2 M,
        (((∑ i ∈ Finset.Icc 1 (l - 1), i * l.choose i : Nat) : ℝ) / (2 : ℝ) ^ l) *
          (mFormSize Q l : ℝ) := by
    have hfilt1 : ∀ i ∈ Finset.Icc 1 (M - 1),
        ((i : ℝ) * ∑ l ∈ Finset.Icc (i + 1) M, ((l.choose i : ℝ) / (2 : ℝ) ^ l) * (mFormSize Q l : ℝ)) =
        ∑ l ∈ Finset.Icc 2 M,
          if i < l then (i : ℝ) * (((l.choose i : ℝ) / (2 : ℝ) ^ l) * (mFormSize Q l : ℝ)) else 0 := by
      intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext l
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [Finset.sum_congr rfl hfilt1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
    have hlM : l ≤ M := (Finset.mem_Icc.mp hl).2
    rw [← Finset.sum_filter]
    have hflt : (Finset.Icc 1 (M - 1)).filter (fun i => i < l) = Finset.Icc 1 (l - 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hflt]
    simp_rw [Nat.cast_sum, Nat.cast_mul]
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hswap]
  have hterm_le : ∀ l ∈ Finset.Icc 2 M,
      (((∑ i ∈ Finset.Icc 1 (l - 1), i * l.choose i : Nat) : ℝ) / (2 : ℝ) ^ l) * (mFormSize Q l : ℝ) ≤
        ((1 - 1 / (2 : ℝ) ^ (M - 1)) / 2) * ((l : ℝ) * (mFormSize Q l : ℝ)) := by
    intro l hl
    have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
    have hlM : l ≤ M := (Finset.mem_Icc.mp hl).2
    rw [sum_Icc_mul_choose hl2]
    have hpow_ge1 : 1 ≤ 2 ^ (l - 1) := Nat.one_le_pow _ _ (by norm_num)
    have hcast : ((l * (2 ^ (l - 1) - 1) : Nat) : ℝ) = (l : ℝ) * ((2 : ℝ) ^ (l - 1) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hpow_ge1]
      simp
    rw [hcast]
    have h2l : (2 : ℝ) ^ l = 2 * (2 : ℝ) ^ (l - 1) := by
      have heq : l = 1 + (l - 1) := by omega
      conv_lhs => rw [heq, pow_add, pow_one]
    rw [h2l]
    have hmono : 1 - 1 / (2 : ℝ) ^ (l - 1) ≤ 1 - 1 / (2 : ℝ) ^ (M - 1) := by
      have hpow_le : (2 : ℝ) ^ (l - 1) ≤ (2 : ℝ) ^ (M - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : l - 1 ≤ M - 1)
      have hdiv : 1 / (2 : ℝ) ^ (M - 1) ≤ 1 / (2 : ℝ) ^ (l - 1) :=
        one_div_le_one_div_of_le (by positivity) hpow_le
      linarith
    have hpos_l : 0 ≤ (l : ℝ) * (mFormSize Q l : ℝ) := by positivity
    have hid : (l : ℝ) * ((2 : ℝ) ^ (l - 1) - 1) / (2 * (2 : ℝ) ^ (l - 1)) * (mFormSize Q l : ℝ) =
        ((1 - 1 / (2 : ℝ) ^ (l - 1)) / 2) * ((l : ℝ) * (mFormSize Q l : ℝ)) := by
      have h2ne : (2 : ℝ) ^ (l - 1) ≠ 0 := by positivity
      field_simp
    rw [hid]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmono (by norm_num)) hpos_l
  calc
    ∑ l ∈ Finset.Icc 2 M,
        (((∑ i ∈ Finset.Icc 1 (l - 1), i * l.choose i : Nat) : ℝ) / (2 : ℝ) ^ l) * (mFormSize Q l : ℝ)
        ≤ ∑ l ∈ Finset.Icc 2 M, ((1 - 1 / (2 : ℝ) ^ (M - 1)) / 2) * ((l : ℝ) * (mFormSize Q l : ℝ)) :=
          Finset.sum_le_sum hterm_le
    _ = ((1 - 1 / (2 : ℝ) ^ (M - 1)) / 2) * ∑ l ∈ Finset.Icc 2 M, (l : ℝ) * (mFormSize Q l : ℝ) := by
          rw [← Finset.mul_sum]
    _ = (1 - 1 / (2 : ℝ) ^ (M - 1)) * (rVarCount Q : ℝ) / 2 := by
          rw [rVarCount_eq_sum_mFormSize Q hbnd, Nat.cast_sum]
          simp_rw [Nat.cast_mul]
          ring

end HypercubeChernoff

end PNP.KS15GreedyColoringAndChernoffCore
