/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.RossmanAC0GraphPatternCore

/-!
# Planting Sensitivity, Approximation Accounting, and the Bounded-Pattern Barrier

This module develops the probabilistic machinery that sits around the core of Benjamin
Rossman's *"On the Constant-Depth Complexity of `k`-Clique"* (STOC 2008,
`doi:10.1145/1374376.1374480`). Throughout, `X ~ G(n, p)`, `A` is a uniformly random `k`-set,
and `disagreeProb k p f = Pr[f(X ∪ K_A) ≠ f(X)]` is the planting sensitivity of `f`
(defined in `PNP.RossmanAC0GraphPatternCore`).

Rossman's proof shows that every small constant-depth circuit has small planting sensitivity.
His argument replaces each gate by an approximator that "sees" only small patterns, tracks the
approximation errors on both distributions (the circuit is non-monotone, so false positives and
false negatives both matter), and then shows that small patterns cannot detect the planted
clique because every proper sub-pattern of `K_k` has positive threshold potential. This module
proves the parts of that pipeline that do not depend on the gate-by-gate construction:

1. **Locality bound (`disagreeProb_le_of_dependsOnlyOn`).** If `f` depends only on the edge
   set `T`, then `Pr[f(X ∪ K_A) ≠ f(X)] ≤ |T| C(k, 2) / C(n, 2)`. For circuits, `T` is the set of
   edges read, so `disagreeProb ≤ wires · C(k, 2) / C(n, 2)` (`Circuit.disagreeProb_le_wires`).
2. **Advantage is at most sensitivity (`advantage_le_disagreeProb`).** The gap between the
   acceptance probabilities on planted and plain graphs is at most the planting sensitivity.
3. **Approximation accounting (`disagreeProb_triangle`).** For any approximator `g`,
   `Pr[f(X ∪ K_A) ≠ f(X)] ≤ Pr[f ≠ g on X] + Pr[f ≠ g on X ∪ K_A] + Pr[g(X ∪ K_A) ≠ g(X)]`,
   with each error split into false positives and false negatives (`erProb_ne_eq_fp_add_fn`).
4. **Single-pattern barrier (`plantedProb_pattern_le`).** For `k ≥ 3` and `p = c n^{-2/(k-1)}`,
   every pattern `E` that contains no `k`-clique satisfies
   `Pr[E ⊆ X ∪ K_A] ≤ p^{|E|} (1 + 2^{|E|} k^k max(1, 1/c)^{|E|} n^{-2/(k-1)})`, while the
   `k`-clique pattern itself is boosted by a factor of at least `1 / (C(n, k) p^{C(k,2)})`
   (`plantedProb_clique_ge`).
5. **Bounded-pattern discrimination barrier (`patternDNF_disagreeProb_le`).** A non-monotone
   DNF whose terms have `k`-clique-free positive parts has planting sensitivity at most
   `Σ_t p^{|P_t|} (2^{|P_t|} k^k max(1, 1/c)^{|P_t|} n^{-2/(k-1)} + |N_t| C(k, 2) / C(n, 2))`.
   The same bound holds for the dual CNFs (`patternCNF_disagreeProb_le`).

## Scope

The step these results leave open is the construction of the approximators themselves:
Rossman's argument that each gate of a depth-`d`, size-`O(n^{k/4})` circuit has an
approximator whose planting sensitivity and errors are both `o(1)`. That step is not proved
here; `PNP.RossmanAC0KCliqueLowerBound` isolates it as an explicit hypothesis.
-/

namespace PNP.RossmanAC0

open Finset

/-! ## Section 1: Locality and the Support Bound -/

/-- `f` depends only on the edges in `T`: graphs that agree on `T` get the same value. -/
def DependsOnlyOn {n : ℕ} (f : Graph n → Bool) (T : Finset (Edge n)) : Prop :=
  ∀ G G' : Graph n, (∀ e ∈ T, G e = G' e) → f G = f G'

/-- Every circuit depends only on the edges it reads. -/
theorem Circuit.dependsOnlyOn_readEdges {n : ℕ} (C : Circuit n) :
    DependsOnlyOn C.eval C.readEdges :=
  fun _ _ h => C.eval_congr h

/-- The impossible event has probability `0`. -/
theorem erProb_false {n : ℕ} (p : ℝ) : erProb p (fun _ : Graph n => False) = 0 := by
  unfold erProb; simp

/-- Planting a clique that avoids the support of `f` never changes `f`. -/
theorem plant_invisible_of_disjoint {n : ℕ} {f : Graph n → Bool} {T : Finset (Edge n)}
    (hf : DependsOnlyOn f T) {S : Finset (Fin n)} (hS : Disjoint (cliqueEdges S) T)
    (X : Graph n) : f (plant X S) = f X :=
  hf _ _ fun _ he => plant_of_not_mem X fun h => Finset.disjoint_left.mp hS h he

/-- The `k`-sets whose clique contains a fixed edge are those containing both endpoints, and
there are exactly `C(n - 2, k - 2)` of them. -/
theorem card_kSets_containing_edge {n k : ℕ} (hk2 : 2 ≤ k) (e : Edge n) :
    ((kSets n k).filter fun S => e ∈ cliqueEdges S).card = (n - 2).choose (k - 2) := by
  have hpair : ({e.val.1, e.val.2} : Finset (Fin n)).card = 2 :=
    Finset.card_pair (ne_of_lt e.property)
  have hfil : ((kSets n k).filter fun S => e ∈ cliqueEdges S) =
      (kSets n k).filter (({e.val.1, e.val.2} : Finset (Fin n)) ⊆ ·) := by
    refine Finset.filter_congr fun S _ => ?_
    rw [mem_cliqueEdges, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [hfil, card_kSets_superset _ (by omega), hpair]

/-- At most `|T| C(n - 2, k - 2)` of the `k`-sets have a clique meeting `T`. -/
theorem card_kSets_touching_le {n k : ℕ} (hk2 : 2 ≤ k) (T : Finset (Edge n)) :
    ((kSets n k).filter fun S => ¬ Disjoint (cliqueEdges S) T).card ≤
      T.card * (n - 2).choose (k - 2) := by
  classical
  have hsub : ((kSets n k).filter fun S => ¬ Disjoint (cliqueEdges S) T) ⊆
      T.biUnion fun e => (kSets n k).filter fun S => e ∈ cliqueEdges S := by
    intro S hS
    rw [Finset.mem_filter, Finset.not_disjoint_iff] at hS
    obtain ⟨hSk, e, heS, heT⟩ := hS
    exact Finset.mem_biUnion.mpr ⟨e, heT, Finset.mem_filter.mpr ⟨hSk, heS⟩⟩
  calc _ ≤ (T.biUnion fun e => (kSets n k).filter fun S => e ∈ cliqueEdges S).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ e ∈ T, ((kSets n k).filter fun S => e ∈ cliqueEdges S).card := Finset.card_biUnion_le
    _ = ∑ _e ∈ T, (n - 2).choose (k - 2) :=
        Finset.sum_congr rfl fun e _ => card_kSets_containing_edge hk2 e
    _ = T.card * (n - 2).choose (k - 2) := by rw [Finset.sum_const, smul_eq_mul]

/-- Edge-hitting ratio: `C(n - 2, k - 2) / C(n, k) = C(k, 2) / C(n, 2)`, the probability that a
fixed edge lies inside a uniformly random `k`-clique. -/
theorem edge_hit_ratio {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ((n - 2).choose (k - 2) : ℝ) / (n.choose k : ℝ) = (k.choose 2 : ℝ) / (n.choose 2 : ℝ) := by
  have hmul := Nat.choose_mul (n := n) (k := k) (s := 2) hk2
  have hc : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  have hc2 : (n.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hk2.trans hkn)).ne'
  rw [div_eq_div_iff hc hc2]
  have hcast : ((n.choose k * k.choose 2 : ℕ) : ℝ) = ((n.choose 2 * (n - 2).choose (k - 2) : ℕ) : ℝ) :=
    by rw [hmul]
  push_cast at hcast
  linarith

/-- **Locality bound.** If `f` depends only on `T`, its planting sensitivity is at most
`|T| C(k, 2) / C(n, 2)`. -/
theorem disagreeProb_le_of_dependsOnlyOn {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {f : Graph n → Bool} {T : Finset (Edge n)}
    (hf : DependsOnlyOn f T) :
    disagreeProb k p f ≤ (T.card : ℝ) * (k.choose 2 : ℝ) / (n.choose 2 : ℝ) := by
  classical
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hterm : ∀ S ∈ kSets n k, erProb p (fun X => f (plant X S) ≠ f X) ≤
      if Disjoint (cliqueEdges S) T then 0 else 1 := by
    intro S _
    split_ifs with hS
    · rw [erProb_congr p (E₂ := fun _ => False) fun X =>
        iff_false_intro (not_not.mpr (plant_invisible_of_disjoint hf hS X)), erProb_false]
    · exact erProb_le_one hp0 hp1 _
  have hsum : ∑ S ∈ kSets n k, erProb p (fun X => f (plant X S) ≠ f X) ≤
      (T.card * (n - 2).choose (k - 2) : ℕ) := by
    calc _ ≤ ∑ S ∈ kSets n k, (if Disjoint (cliqueEdges S) T then (0 : ℝ) else 1) :=
          Finset.sum_le_sum hterm
      _ = (((kSets n k).filter fun S => ¬ Disjoint (cliqueEdges S) T).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
            mul_one]
      _ ≤ _ := by exact_mod_cast card_kSets_touching_le hk2 T
  unfold disagreeProb
  calc (∑ S ∈ kSets n k, erProb p (fun X => f (plant X S) ≠ f X)) / (n.choose k : ℝ)
      ≤ ((T.card * (n - 2).choose (k - 2) : ℕ) : ℝ) / (n.choose k : ℝ) :=
        div_le_div_of_nonneg_right hsum hc.le
    _ = (T.card : ℝ) * (((n - 2).choose (k - 2) : ℝ) / (n.choose k : ℝ)) := by
        push_cast; ring
    _ = (T.card : ℝ) * (k.choose 2 : ℝ) / (n.choose 2 : ℝ) := by
        rw [edge_hit_ratio hk2 hkn]; ring

/-- **Circuit locality bound.** Every non-monotone circuit, of any depth, has planting
sensitivity at most `wires · C(k, 2) / C(n, 2)`. -/
theorem Circuit.disagreeProb_le_wires {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (C : Circuit n) :
    disagreeProb k p C.eval ≤ (C.wires : ℝ) * (k.choose 2 : ℝ) / (n.choose 2 : ℝ) := by
  have h := disagreeProb_le_of_dependsOnlyOn hk2 hkn hp0 hp1 C.dependsOnlyOn_readEdges
  have hw : (C.readEdges.card : ℝ) ≤ C.wires := by exact_mod_cast C.card_readEdges_le
  have hn2 : (0 : ℝ) ≤ (k.choose 2 : ℝ) / (n.choose 2 : ℝ) := by positivity
  calc disagreeProb k p C.eval ≤ (C.readEdges.card : ℝ) * (k.choose 2 : ℝ) / (n.choose 2 : ℝ) := h
    _ = (C.readEdges.card : ℝ) * ((k.choose 2 : ℝ) / (n.choose 2 : ℝ)) := by ring
    _ ≤ (C.wires : ℝ) * ((k.choose 2 : ℝ) / (n.choose 2 : ℝ)) := by gcongr
    _ = (C.wires : ℝ) * (k.choose 2 : ℝ) / (n.choose 2 : ℝ) := by ring

/-! ## Section 2: Distinguishing Advantage Versus Planting Sensitivity -/

/-- Splitting an event along a second event: `Pr[E₁] = Pr[E₁ ∧ ¬E₂] + Pr[E₁ ∧ E₂]`. -/
theorem erProb_split {n : ℕ} (p : ℝ) (E₁ E₂ : Graph n → Prop) :
    erProb p E₁ = erProb p (fun G => E₁ G ∧ ¬ E₂ G) + erProb p (fun G => E₁ G ∧ E₂ G) := by
  classical
  unfold erProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun G _ => ?_
  by_cases h1 : E₁ G <;> by_cases h2 : E₂ G <;> simp [h1, h2]

/-- `Pr[E₁] - Pr[E₂] ≤ Pr[E₁ ∧ ¬E₂]`. -/
theorem erProb_sub_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E₁ E₂ : Graph n → Prop) :
    erProb p E₁ - erProb p E₂ ≤ erProb p (fun G => E₁ G ∧ ¬ E₂ G) := by
  have h := erProb_split p E₁ E₂
  have hle : erProb p (fun G => E₁ G ∧ E₂ G) ≤ erProb p E₂ :=
    erProb_mono hp0 hp1 fun _ h => h.2
  linarith

/-- The acceptance probability on plain graphs, written as an average over planted locations. -/
theorem erProb_eq_avg {n k : ℕ} (hkn : k ≤ n) (p : ℝ) (E : Graph n → Prop) :
    erProb p E = (∑ _S ∈ kSets n k, erProb p E) / (n.choose k : ℝ) :=
  (avg_const hkn _).symm

/-- **Advantage is at most planting sensitivity.** For any Boolean function `f`,
`|Pr[f(X ∪ K_A)] - Pr[f(X)]| ≤ Pr[f(X ∪ K_A) ≠ f(X)]`. -/
theorem advantage_le_disagreeProb {n k : ℕ} (hkn : k ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Graph n → Bool) :
    |plantedProb k p (fun G => f G = true) - erProb p (fun G => f G = true)| ≤
      disagreeProb k p f := by
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  unfold plantedProb disagreeProb
  rw [erProb_eq_avg hkn p, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos hc]
  refine div_le_div_of_nonneg_right ?_ hc.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  rw [abs_sub_le_iff]
  constructor
  · refine (erProb_sub_le hp0 hp1 _ _).trans (erProb_mono hp0 hp1 fun X h => ?_)
    rw [h.1]; exact fun h' => h.2 h'.symm
  · refine (erProb_sub_le hp0 hp1 _ _).trans (erProb_mono hp0 hp1 fun X h => ?_)
    rw [h.1]; exact fun h' => h.2 h'

/-! ## Section 3: Approximation Accounting with False Positives and False Negatives -/

/-- Two-sided error decomposition: `Pr[f ≠ g] = Pr[f ∧ ¬g] + Pr[¬f ∧ g]`, so a non-monotone
approximator must control both false positives and false negatives. -/
theorem erProb_ne_eq_fp_add_fn {n : ℕ} (p : ℝ) (f g : Graph n → Bool) :
    erProb p (fun G => f G ≠ g G) =
      erProb p (fun G => f G = true ∧ g G = false) +
        erProb p (fun G => f G = false ∧ g G = true) := by
  classical
  unfold erProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun G _ => ?_
  cases h1 : f G <;> cases h2 : g G <;> simp [h1, h2]

/-- Planted acceptance probabilities lie in `[0, 1]`: the upper half. -/
theorem plantedProb_le_one {n k : ℕ} (hkn : k ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : Graph n → Prop) : plantedProb k p E ≤ 1 :=
  avg_le_of_forall_le hkn _ fun _ _ => erProb_le_one hp0 hp1 _

/-- **Approximation accounting.** For any approximator `g`, the planting sensitivity of `f` is
at most the error of `g` on `G(n, p)`, plus its error on the planted distribution, plus the
planting sensitivity of `g` itself. -/
theorem disagreeProb_triangle {n k : ℕ} (hkn : k ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g : Graph n → Bool) :
    disagreeProb k p f ≤ erProb p (fun G => f G ≠ g G) +
      plantedProb k p (fun G => f G ≠ g G) + disagreeProb k p g := by
  have hc : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hterm : ∀ S ∈ kSets n k, erProb p (fun X => f (plant X S) ≠ f X) ≤
      erProb p (fun X => f X ≠ g X) + erProb p (fun X => f (plant X S) ≠ g (plant X S)) +
        erProb p (fun X => g (plant X S) ≠ g X) := by
    intro S _
    calc erProb p (fun X => f (plant X S) ≠ f X)
        ≤ erProb p (fun X => f X ≠ g X ∨ (f (plant X S) ≠ g (plant X S) ∨
            g (plant X S) ≠ g X)) := by
          refine erProb_mono hp0 hp1 fun X h => ?_
          by_contra hc'
          push Not at hc'
          exact h (by rw [hc'.2.1, hc'.2.2, hc'.1])
      _ ≤ erProb p (fun X => f X ≠ g X) + erProb p (fun X => f (plant X S) ≠ g (plant X S) ∨
            g (plant X S) ≠ g X) := erProb_or_le hp0 hp1 _ _
      _ ≤ _ := by
          have := erProb_or_le hp0 hp1 (fun X => f (plant X S) ≠ g (plant X S))
            (fun X => g (plant X S) ≠ g X)
          linarith
  unfold disagreeProb plantedProb
  rw [erProb_eq_avg hkn p (fun G => f G ≠ g G), ← add_div, ← add_div,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) hc.le

/-- Negating a function does not change its planting sensitivity. -/
theorem disagreeProb_not {n k : ℕ} (p : ℝ) (f : Graph n → Bool) :
    disagreeProb k p (fun G => !f G) = disagreeProb k p f := by
  unfold disagreeProb
  congr 1
  refine Finset.sum_congr rfl fun S _ => erProb_congr p fun X => ?_
  cases h1 : f (plant X S) <;> cases h2 : f X <;> simp [h1, h2]

/-- Union bound for planting sensitivity: if `f` is an `OR` of the functions `g t` over a finite
family, its sensitivity is at most the sum of theirs. -/
theorem disagreeProb_exists_le {n k : ℕ} {α : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset α) (g : α → Graph n → Prop) (f : Graph n → Bool)
    (hf : ∀ G, f G = true ↔ ∃ t ∈ F, g t G) :
    disagreeProb k p f ≤ ∑ t ∈ F, disagreeProb k p (fun G => @decide (g t G) (Classical.dec _)) := by
  classical
  unfold disagreeProb
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine Finset.sum_le_sum fun S _ => ?_
  refine (erProb_mono hp0 hp1 (E₂ := fun X => ∃ t ∈ F,
    @decide (g t (plant X S)) (Classical.dec _) ≠ @decide (g t X) (Classical.dec _))
    fun X h => ?_).trans (erProb_exists_le hp0 hp1 F _)
  by_contra hcon
  push Not at hcon
  apply h
  have hiff : (∃ t ∈ F, g t (plant X S)) ↔ ∃ t ∈ F, g t X := by
    constructor
    · rintro ⟨t, ht, hg⟩
      have := hcon t ht
      exact ⟨t, ht, by simpa [hg] using this⟩
    · rintro ⟨t, ht, hg⟩
      have := hcon t ht
      exact ⟨t, ht, by simpa [hg] using this⟩
  cases h1 : f (plant X S) <;> cases h2 : f X
  · rfl
  · exact absurd ((hf _).mpr (hiff.mpr ((hf X).mp h2))) (by simp [h1])
  · exact absurd ((hf _).mpr (hiff.mp ((hf _).mp h1))) (by simp [h2])
  · rfl


/-! ## Section 4: The Single-Pattern Barrier -/

/-- Planted containment probability of a pattern: `Pr[E ⊆ X ∪ K_A] = avg_A p^{|E \ K_A|}`. -/
theorem plantedProb_contains {n k : ℕ} (p : ℝ) (E : Finset (Edge n)) :
    plantedProb k p (fun G => ∀ e ∈ E, G e = true) =
      (∑ S ∈ kSets n k, p ^ (E \ cliqueEdges S).card) / (n.choose k : ℝ) := by
  unfold plantedProb
  congr 1
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← erProb_contains_union p E (cliqueEdges S)]
  refine erProb_congr p fun X => ?_
  simp [plant, Bool.or_eq_true]

/-- The constant `k^k max(1, 1/c)^m` that multiplies `n^{-2/(k-1)}` in the pattern barrier. -/
noncomputable def patternConst (k : ℕ) (c : ℝ) (m : ℕ) : ℝ :=
  (k : ℝ) ^ k * (max 1 c⁻¹) ^ m

/-- The pattern constant is nonnegative. -/
theorem patternConst_nonneg (k : ℕ) (c : ℝ) (m : ℕ) : 0 ≤ patternConst k c m := by
  unfold patternConst
  have : (0 : ℝ) ≤ max 1 c⁻¹ := le_trans zero_le_one (le_max_left _ _)
  positivity

/-- Fiber bound: for a nonempty sub-pattern `B ⊆ E` of a `k`-clique-free pattern `E`, the
`k`-sets `A` with `E ∩ K_A = B`, weighted by `p^{-|B|}`, contribute at most
`C(n, k) · patternConst · n^{-2/(k-1)}`. The proof combines the superset count with the
positivity of proper sub-patterns of `K_k`. -/
theorem fiber_term_le {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) {c p : ℝ} (hc : 0 < c)
    (hp : p = c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))) (E : Finset (Edge n))
    (hfree : ∀ S ∈ kSets n k, ¬ cliqueEdges S ⊆ E) (B : Finset (Edge n)) (hB : B.Nonempty)
    (hBE : B ⊆ E) :
    (((kSets n k).filter fun S => E ∩ cliqueEdges S = B).card : ℝ) * (p ^ B.card)⁻¹ ≤
      (n.choose k : ℝ) * (patternConst k c E.card * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1)))) := by
  have hn : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp0 : 0 < p := by rw [hp]; positivity
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hRHS : 0 ≤ (n.choose k : ℝ) * (patternConst k c E.card * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1)))) :=
    mul_nonneg hC.le (mul_nonneg (patternConst_nonneg _ _ _) (by positivity))
  rcases Finset.eq_empty_or_nonempty ((kSets n k).filter fun S => E ∩ cliqueEdges S = B) with
    hemp | ⟨S0, hS0⟩
  · rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]; exact hRHS
  obtain ⟨hS0k, hS0B⟩ := Finset.mem_filter.mp hS0
  have hS0card : S0.card = k := mem_kSets.mp hS0k
  have hBK : B ⊆ cliqueEdges S0 := by rw [← hS0B]; exact Finset.inter_subset_right
  have hVS : patternVerts B ⊆ S0 := (subset_cliqueEdges_iff B S0).mp hBK
  have hvk : (patternVerts B).card ≤ k := hS0card ▸ Finset.card_le_card hVS
  have hfib_le : ((kSets n k).filter fun S => E ∩ cliqueEdges S = B).card ≤
      (n - (patternVerts B).card).choose (k - (patternVerts B).card) := by
    rw [← card_kSets_superset (patternVerts B) hvk]
    refine Finset.card_le_card fun S hS => ?_
    obtain ⟨hSk, hSB⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨hSk, ?_⟩
    have hBS : B ⊆ cliqueEdges S := by rw [← hSB]; exact Finset.inter_subset_right
    exact (subset_cliqueEdges_iff B S).mp hBS
  have hv1 : 1 ≤ (patternVerts B).card := by
    obtain ⟨e, he⟩ := hB
    exact Finset.card_pos.mpr ⟨e.val.1, mem_patternVerts.mpr ⟨e, he, Or.inl rfl⟩⟩
  have hfull : (patternVerts B).card = k → B.card < k.choose 2 := by
    intro hVk
    have hVeq : patternVerts B = S0 :=
      Finset.eq_of_subset_of_card_le hVS (by rw [hS0card, hVk])
    have hBle : B.card ≤ k.choose 2 := by
      rw [← hS0card, ← card_cliqueEdges]; exact Finset.card_le_card hBK
    rcases lt_or_eq_of_le hBle with hlt | heq
    · exact hlt
    · exfalso
      have hBeq : B = cliqueEdges S0 :=
        Finset.eq_of_subset_of_card_le hBK (by rw [card_cliqueEdges, hS0card, heq])
      exact hfree S0 hS0k (hBeq ▸ hBE)
  have hpot := potential_proper_ge hk3 hv1 hvk (card_le_choose_patternVerts B) hfull
  have hratio := pattern_ratio_le (m := E.card) hn (by omega) hc hp hvk
    (Finset.card_le_card hBE) hpot
  have hsup := superset_ratio_le (v := (patternVerts B).card) hvk hkn (by omega)
  have hinv : 0 ≤ (p ^ B.card)⁻¹ := by positivity
  calc (((kSets n k).filter fun S => E ∩ cliqueEdges S = B).card : ℝ) * (p ^ B.card)⁻¹
      ≤ ((n - (patternVerts B).card).choose (k - (patternVerts B).card) : ℝ) * (p ^ B.card)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_le) hinv
    _ = (n.choose k : ℝ) * ((((n - (patternVerts B).card).choose (k - (patternVerts B).card) : ℝ) /
          n.choose k) * (p ^ B.card)⁻¹) := by
        field_simp
    _ ≤ (n.choose k : ℝ) * (((k : ℝ) / n) ^ (patternVerts B).card * (p ^ B.card)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsup hinv) hC.le
    _ ≤ (n.choose k : ℝ) * (patternConst k c E.card * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1)))) :=
        mul_le_mul_of_nonneg_left (by unfold patternConst; exact hratio) hC.le

/-- **Single-pattern barrier.** For `k ≥ 3` and `p = c n^{-2/(k-1)}`, a pattern `E` containing
no `k`-clique is almost invisible to planting:
`Pr[E ⊆ X ∪ K_A] ≤ p^{|E|} (1 + 2^{|E|} · patternConst k c |E| · n^{-2/(k-1)})`. -/
theorem plantedProb_pattern_le {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) {c p : ℝ} (hc : 0 < c)
    (hp : p = c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))) (E : Finset (Edge n))
    (hfree : ∀ S ∈ kSets n k, ¬ cliqueEdges S ⊆ E) :
    plantedProb k p (fun G => ∀ e ∈ E, G e = true) ≤
      p ^ E.card * (1 + 2 ^ E.card * patternConst k c E.card *
        (n : ℝ) ^ (-(2 / ((k : ℝ) - 1)))) := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp0 : 0 < p := by rw [hp]; positivity
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hDN : 0 ≤ patternConst k c E.card * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1))) :=
    mul_nonneg (patternConst_nonneg _ _ _) (by positivity)
  rw [plantedProb_contains]
  have hterm : ∀ S : Finset (Fin n), p ^ (E \ cliqueEdges S).card =
      p ^ E.card * (p ^ (E ∩ cliqueEdges S).card)⁻¹ := by
    intro S
    have hcard := Finset.card_sdiff_add_card_inter E (cliqueEdges S)
    have hne : p ^ (E ∩ cliqueEdges S).card ≠ 0 := by positivity
    rw [← hcard, pow_add]
    field_simp
  simp_rw [hterm]
  rw [← Finset.mul_sum, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ hC]
  have hfib : ∑ S ∈ kSets n k, (p ^ (E ∩ cliqueEdges S).card)⁻¹ =
      ∑ B ∈ E.powerset, (((kSets n k).filter fun S => E ∩ cliqueEdges S = B).card : ℝ) *
        (p ^ B.card)⁻¹ := by
    refine (Finset.sum_fiberwise_of_maps_to' (s := kSets n k) (t := E.powerset)
      (g := fun S => E ∩ cliqueEdges S) (fun S _ => Finset.mem_powerset.mpr Finset.inter_subset_left)
      (fun B => (p ^ B.card)⁻¹)).symm.trans ?_
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  have hbound : ∀ B ∈ E.powerset,
      (((kSets n k).filter fun S => E ∩ cliqueEdges S = B).card : ℝ) * (p ^ B.card)⁻¹ ≤
        (if B = ∅ then (((kSets n k).filter fun S => E ∩ cliqueEdges S = B).card : ℝ) else 0) +
          (n.choose k : ℝ) * (patternConst k c E.card * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1)))) := by
    intro B hB
    split_ifs with hB0
    · subst hB0
      simp only [Finset.card_empty, pow_zero, inv_one, mul_one]
      linarith [mul_nonneg hC.le hDN]
    · rw [zero_add]
      exact fiber_term_le hk3 hkn hc hp E hfree B (Finset.nonempty_iff_ne_empty.mpr hB0)
        (Finset.mem_powerset.mp hB)
  have hempty : (((kSets n k).filter fun S => E ∩ cliqueEdges S = ∅).card : ℝ) ≤ n.choose k := by
    rw [← card_kSets n k]; exact_mod_cast Finset.card_filter_le _ _
  calc ∑ B ∈ E.powerset, (((kSets n k).filter fun S => E ∩ cliqueEdges S = B).card : ℝ) *
        (p ^ B.card)⁻¹
      ≤ ∑ B ∈ E.powerset, ((if B = ∅ then
          (((kSets n k).filter fun S => E ∩ cliqueEdges S = B).card : ℝ) else 0) +
          (n.choose k : ℝ) * (patternConst k c E.card * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1))))) :=
        Finset.sum_le_sum hbound
    _ = (((kSets n k).filter fun S => E ∩ cliqueEdges S = ∅).card : ℝ) +
          2 ^ E.card * ((n.choose k : ℝ) *
            (patternConst k c E.card * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1))))) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' E.powerset ∅
          (fun B => (((kSets n k).filter fun S => E ∩ cliqueEdges S = B).card : ℝ))]
        simp only [Finset.empty_mem_powerset, ↓reduceIte, Finset.sum_const, Finset.card_powerset,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (n.choose k : ℝ) + 2 ^ E.card * ((n.choose k : ℝ) *
            (patternConst k c E.card * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1))))) := by linarith
    _ = (1 + 2 ^ E.card * patternConst k c E.card * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1)))) *
          (n.choose k : ℝ) := by ring

/-- **The `k`-clique pattern is visible.** For a fixed `k`-set `T`,
`Pr[K_T ⊆ X ∪ K_A] ≥ 1 / C(n, k)`, while `Pr[K_T ⊆ X] = p^{C(k, 2)}`. At the threshold
`C(n, k) p^{C(k,2)} = Θ(1)`, so planting boosts this pattern by a constant factor, in contrast
with `plantedProb_pattern_le` for `k`-clique-free patterns. -/
theorem plantedProb_clique_ge {n k : ℕ} (hkn : k ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (T : Finset (Fin n)) (hT : T.card = k) :
    1 / (n.choose k : ℝ) ≤ plantedProb k p (fun G => ∀ e ∈ cliqueEdges T, G e = true) ∧
      erProb p (fun G : Graph n => ∀ e ∈ cliqueEdges T, G e = true) = p ^ k.choose 2 := by
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  refine ⟨?_, by rw [erProb_contains, card_cliqueEdges, hT]⟩
  rw [plantedProb_contains]
  refine div_le_div_of_nonneg_right ?_ hC.le
  calc (1 : ℝ) = p ^ (cliqueEdges T \ cliqueEdges T).card := by simp
    _ ≤ ∑ S ∈ kSets n k, p ^ (cliqueEdges T \ cliqueEdges S).card :=
      Finset.single_le_sum (f := fun S => p ^ (cliqueEdges T \ cliqueEdges S).card)
        (fun S _ => pow_nonneg hp0 _) (mem_kSets.mpr hT)

/-! ## Section 5: The Bounded-Pattern Discrimination Barrier for Non-Monotone DNFs and CNFs -/

/-- A non-monotone pattern term: all edges of `pos` present and all edges of `neg` absent. -/
structure PatternTerm (n : ℕ) where
  -- Edges required to be present.
  pos : Finset (Edge n)
  -- Edges required to be absent.
  neg : Finset (Edge n)

/-- The term `t` holds on graph `G`. -/
def PatternTerm.Holds {n : ℕ} (t : PatternTerm n) (G : Graph n) : Prop :=
  (∀ e ∈ t.pos, G e = true) ∧ ∀ e ∈ t.neg, G e = false

/-- Boolean value of a pattern term. -/
noncomputable def PatternTerm.eval {n : ℕ} (t : PatternTerm n) (G : Graph n) : Bool :=
  @decide (t.Holds G) (Classical.dec _)

/-- The non-monotone DNF `⋁_{t ∈ F} t`. -/
noncomputable def patternDNF {n : ℕ} (F : Finset (PatternTerm n)) (G : Graph n) : Bool :=
  @decide (∃ t ∈ F, t.Holds G) (Classical.dec _)

/-- The dual CNF `⋀_{t ∈ F} ¬t`, whose clauses are the negated terms. -/
noncomputable def patternCNF {n : ℕ} (F : Finset (PatternTerm n)) (G : Graph n) : Bool :=
  !patternDNF F G

/-- **Sensitivity of a single non-monotone pattern term.** If the positive part of `t` contains
no `k`-clique, then
`Pr[t(X ∪ K_A) ≠ t(X)] ≤ p^{|P|} (2^{|P|} · patternConst k c |P| · n^{-2/(k-1)} +
|N| C(k, 2) / C(n, 2))`. -/
theorem PatternTerm.disagreeProb_le {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) {c p : ℝ}
    (hc : 0 < c) (hp1 : p ≤ 1) (hp : p = c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    (t : PatternTerm n) (hfree : ∀ S ∈ kSets n k, ¬ cliqueEdges S ⊆ t.pos) :
    disagreeProb k p t.eval ≤ p ^ t.pos.card *
      (2 ^ t.pos.card * patternConst k c t.pos.card * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1))) +
        (t.neg.card : ℝ) * (k.choose 2 : ℝ) / (n.choose 2 : ℝ)) := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp0' : 0 < p := by rw [hp]; positivity
  have hp0 := hp0'.le
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hkey : ∀ S ∈ kSets n k, erProb p (fun X => t.eval (plant X S) ≠ t.eval X) ≤
      (erProb p (fun X => ∀ e ∈ t.pos, plant X S e = true) - p ^ t.pos.card) +
        (if Disjoint (cliqueEdges S) t.neg then 0 else p ^ t.pos.card) := by
    intro S _
    have hA : erProb p (fun X => (∀ e ∈ t.pos, plant X S e = true) ∧ ¬ ∀ e ∈ t.pos, X e = true) =
        erProb p (fun X => ∀ e ∈ t.pos, plant X S e = true) - p ^ t.pos.card := by
      have hs := erProb_split p (fun X => ∀ e ∈ t.pos, plant X S e = true)
        (fun X => ∀ e ∈ t.pos, X e = true)
      have h2 : erProb p (fun X => (∀ e ∈ t.pos, plant X S e = true) ∧
          ∀ e ∈ t.pos, X e = true) = p ^ t.pos.card := by
        rw [← erProb_contains p t.pos]
        exact erProb_congr p fun X =>
          ⟨fun h => h.2, fun h => ⟨fun e he => plant_of_true S (h e he), h⟩⟩
      linarith
    have hB : erProb p (fun X => (∀ e ∈ t.pos, X e = true) ∧
        ¬ Disjoint (cliqueEdges S) t.neg) =
        if Disjoint (cliqueEdges S) t.neg then 0 else p ^ t.pos.card := by
      split_ifs with hd
      · rw [erProb_congr p (E₂ := fun _ => False) (fun X => by simp [hd]), erProb_false]
      · rw [← erProb_contains p t.pos]; exact erProb_congr p fun X => by simp [hd]
    rw [← hA, ← hB]
    refine (erProb_mono hp0 hp1 ?_).trans (erProb_or_le hp0 hp1 _ _)
    intro X hX
    unfold PatternTerm.eval at hX
    by_cases hP : ∀ e ∈ t.pos, X e = true
    · refine Or.inr ⟨hP, fun hd => hX ?_⟩
      rw [decide_eq_decide]
      unfold PatternTerm.Holds
      constructor
      · rintro ⟨_, hN⟩
        refine ⟨hP, fun e he => ?_⟩
        rw [← hN e he, plant_of_not_mem X fun h => Finset.disjoint_left.mp hd h he]
      · rintro ⟨_, hN⟩
        refine ⟨fun e he => plant_of_true S (hP e he), fun e he => ?_⟩
        rw [plant_of_not_mem X fun h => Finset.disjoint_left.mp hd h he, hN e he]
    · refine Or.inl ⟨?_, hP⟩
      have hXf : @decide (t.Holds X) (Classical.dec _) = false :=
        decide_eq_false fun h => hP h.1
      rw [hXf] at hX
      have hpl : t.Holds (plant X S) := of_decide_eq_true (by simpa using hX)
      exact hpl.1
  have hplant := plantedProb_pattern_le hk3 hkn hc hp t.pos hfree
  have htouch : (∑ S ∈ kSets n k, if Disjoint (cliqueEdges S) t.neg then (0 : ℝ)
      else p ^ t.pos.card) ≤ ((t.neg.card * (n - 2).choose (k - 2) : ℕ) : ℝ) * p ^ t.pos.card := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_kSets_touching_le (by omega) t.neg)
      (by positivity)
  unfold disagreeProb
  calc (∑ S ∈ kSets n k, erProb p (fun X => t.eval (plant X S) ≠ t.eval X)) / (n.choose k : ℝ)
      ≤ (∑ S ∈ kSets n k, ((erProb p (fun X => ∀ e ∈ t.pos, plant X S e = true) -
          p ^ t.pos.card) + (if Disjoint (cliqueEdges S) t.neg then 0 else p ^ t.pos.card))) /
          (n.choose k : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hkey) hC.le
    _ = (plantedProb k p (fun G => ∀ e ∈ t.pos, G e = true) - p ^ t.pos.card) +
          (∑ S ∈ kSets n k, if Disjoint (cliqueEdges S) t.neg then (0 : ℝ)
            else p ^ t.pos.card) / (n.choose k : ℝ) := by
        rw [Finset.sum_add_distrib, add_div, Finset.sum_sub_distrib, sub_div,
          avg_const hkn]
        rfl
    _ ≤ p ^ t.pos.card * (2 ^ t.pos.card * patternConst k c t.pos.card *
          (n : ℝ) ^ (-(2 / ((k : ℝ) - 1)))) +
          ((t.neg.card * (n - 2).choose (k - 2) : ℕ) : ℝ) * p ^ t.pos.card /
            (n.choose k : ℝ) := by
        gcongr
        linarith
    _ = p ^ t.pos.card *
          (2 ^ t.pos.card * patternConst k c t.pos.card * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1))) +
            (t.neg.card : ℝ) * (((n - 2).choose (k - 2) : ℝ) / (n.choose k : ℝ))) := by
        push_cast; ring
    _ = _ := by rw [edge_hit_ratio (by omega) hkn]; ring

/-- **Bounded-pattern discrimination barrier (DNF form).** A non-monotone DNF whose terms have
`k`-clique-free positive parts has planting sensitivity at most
`Σ_t p^{|P_t|} (2^{|P_t|} · patternConst k c |P_t| · n^{-2/(k-1)} + |N_t| C(k, 2) / C(n, 2))`.
In particular, a family of small patterns cannot distinguish `G(n, p)` from `G(n, p) ∪ K_k`
unless its expected number of satisfied positive parts is large. -/
theorem patternDNF_disagreeProb_le {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) {c p : ℝ}
    (hc : 0 < c) (hp1 : p ≤ 1) (hp : p = c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    (F : Finset (PatternTerm n)) (hfree : ∀ t ∈ F, ∀ S ∈ kSets n k, ¬ cliqueEdges S ⊆ t.pos) :
    disagreeProb k p (patternDNF F) ≤ ∑ t ∈ F, p ^ t.pos.card *
      (2 ^ t.pos.card * patternConst k c t.pos.card * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1))) +
        (t.neg.card : ℝ) * (k.choose 2 : ℝ) / (n.choose 2 : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  refine (disagreeProb_exists_le hp0 hp1 F (fun t G => t.Holds G) (patternDNF F)
    (fun G => by simp [patternDNF])).trans (Finset.sum_le_sum fun t ht => ?_)
  exact PatternTerm.disagreeProb_le hk3 hkn hc hp1 hp t (hfree t ht)

/-- **Bounded-pattern discrimination barrier (CNF form).** The dual CNF `⋀_t ¬t` has exactly
the same planting sensitivity as `⋁_t t`, so it obeys the same bound. -/
theorem patternCNF_disagreeProb_le {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n) {c p : ℝ}
    (hc : 0 < c) (hp1 : p ≤ 1) (hp : p = c * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    (F : Finset (PatternTerm n)) (hfree : ∀ t ∈ F, ∀ S ∈ kSets n k, ¬ cliqueEdges S ⊆ t.pos) :
    disagreeProb k p (patternCNF F) ≤ ∑ t ∈ F, p ^ t.pos.card *
      (2 ^ t.pos.card * patternConst k c t.pos.card * (n : ℝ) ^ (-(2 / ((k : ℝ) - 1))) +
        (t.neg.card : ℝ) * (k.choose 2 : ℝ) / (n.choose 2 : ℝ)) := by
  have h := disagreeProb_not (k := k) p (patternDNF F)
  unfold patternCNF
  rw [h]
  exact patternDNF_disagreeProb_le hk3 hkn hc hp1 hp F hfree

end PNP.RossmanAC0
