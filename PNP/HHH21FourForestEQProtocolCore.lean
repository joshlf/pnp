/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.ExactlyNRandomizedEqualityCore
import PNP.HHH21DiscrepancyMatrixCore

/-!
# Four-Forest Sparse Peeling, `GT₁₆` Exclusion, & `41`-Bit `ipBit` Equality Protocol (`HHH21`)

This module formalizes the structural and upper-bound half of Section 4 of Lianna Hambardzumyan,
Hamed Hatami, and Pooya Hatami, *"A counter-example to the probabilistic universal graph conjecture
via randomized communication complexity"* (`https://arxiv.org/abs/2111.10436`; *Discrete Applied
Mathematics*, `https://doi.org/10.1016/j.dam.2022.07.023`):

1. **Sparse Peeling & Four-Forest Decomposition (`Section 1`):**
   - Defines `edgeCount G`, the hereditary `1`-degenerate forest predicate `IsBipartiteForest G`,
     explicit cycle absence `NoBipartiteCycle G` (`isBipartiteForest_noCycle`), and the exact
     edge bound `edgeCount G ≤ a + b - 1` (`isBipartiteForest_edgeCount_le`).
   - Defines `StarPair a b` (one partial neighbor map from `Fin a` and one from `Fin b`, splitting
     every forest into two vertex-disjoint star-forests) and proves `sparsePeelable_to_fourForests`:
     every `a × b` matrix whose nonempty submatrices have a row or column with at most `4` ones
     decomposes into a union of `4` `StarPair` forests.
2. **Elimination of External `GT_k` Lower Bounds via `GT₁₆` Edge Counting (`Section 2`):**
   - Proves `edgeCount (greaterThanMat k) = k * (k + 1) / 2` and `edgeCount F ≤ 4 * (a + b - 1)`
     for any union of `4` bipartite forests.
   - At `k = 16`, `136 > 124` (`gt16_not_fourForests`, vs. boundary `k = 14` where `105 ≤ 108`).
   - Combined with zero-padding `M_n = 0` for `n < max N₀ 256`, every matrix sequence whose
     `(≤ √n) × (≤ √n)` submatrices for `n ≥ max N₀ 256` are `4`-sparse-peelable automatically
     excludes `GT₁₆` from `cl(M)` (`isStable_of_submatrix_sparse`), giving `IsStable M` with
     zero external `GT_k` communication lower bounds.
3. **Isolated-Vertex-Safe Star-ID Reduction to `EQ` & `41`-Bit `ipBit` Protocol (`Section 3`):**
   - Assigns each of the `8` star-forest layers disjoint sentinel IDs (`b` for isolated rows, `a`
     for isolated columns) so `(u, v) ∈ H_ℓ ↔ starLayerAliceId ps ℓ u = starLayerBobId ps ℓ v`
     holds uniformly for all vertices, including isolated ones.
   - Runs `8` parallel `5`-bit inner-product hashes (`ipBit` from
     `PNP.ExactlyNRandomizedEqualityCore`), costing `40` Alice bits plus `1` Bob decision bit
     (`41` bits total) with error at most `8 / 32 = 1 / 4 ≤ 1 / 3` (`fourForests_hasRandCCCost_41`,
     `sparsePeelable_hasRandCCCost_41`).

## References

- Lianna Hambardzumyan, Hamed Hatami, and Pooya Hatami (2022), *A counter-example to the
  probabilistic universal graph conjecture via randomized communication complexity*,
  *Discrete Applied Mathematics*, `https://doi.org/10.1016/j.dam.2022.07.023`;
  `https://arxiv.org/abs/2111.10436`.
-/

set_option autoImplicit false

namespace PNP.HHH21FourForestEQProtocolCore

open scoped BigOperators
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.GoosPitassiCBSLiftingEngine (RandProtocol)
open PNP.RandomizedQueryAndCommCore (HasRandCCCost randProtocolToRandComm
  randProtocolToRandComm_spec)
open PNP.ExactlyNRandomizedEqualityCore (ipBit ipAgree card_ipAgree)
open PNP.HHH21DiscrepancyMatrixCore (BoolMat MatSeq InClosure greaterThanMat IsStable
  randCCThird randCC_le_of_has randCCThird_zero_mat)

/-! ## Section 1: Sparse Peeling, Bipartite Forests, & Four-Forest Decomposition -/

/-- Number of `1`-entries (bipartite edges) in `G : BoolMat a b`. -/
def edgeCount {a b : Nat} (G : BoolMat a b) : Nat :=
  (Finset.univ.filter fun p : Fin a × Fin b => G p.1 p.2 = true).card

/-- A bipartite graph `G : BoolMat a b` is a forest if every nonempty induced subgraph
`(U, V)` contains a vertex of degree at most `1`. -/
def IsBipartiteForest {a b : Nat} (G : BoolMat a b) : Prop :=
  ∀ (U : Finset (Fin a)) (V : Finset (Fin b)),
    U.Nonempty → V.Nonempty →
      (∃ u ∈ U, (V.filter fun v => G u v = true).card ≤ 1) ∨
      (∃ v ∈ V, (U.filter fun u => G u v = true).card ≤ 1)

/-- Explicit bipartite cycle absence: no sequence of `k ≥ 2` distinct left vertices and `k`
distinct right vertices forms an alternating closed cycle in `G`. -/
def NoBipartiteCycle {a b : Nat} (G : BoolMat a b) : Prop :=
  ¬ ∃ (k : Nat) (_hk : 2 ≤ k) (u : Fin k → Fin a) (v : Fin k → Fin b),
    Function.Injective u ∧ Function.Injective v ∧
    ∀ r : Fin k,
      G (u r) (v r) = true ∧
      G (u ⟨(r.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (v r) = true

/-- Every `IsBipartiteForest` is cycle-free (`NoBipartiteCycle`). -/
theorem isBipartiteForest_noCycle {a b : Nat} (G : BoolMat a b) (hF : IsBipartiteForest G) :
    NoBipartiteCycle G := by
  rintro ⟨k, hk, u, v, hu_inj, hv_inj, hcyc⟩
  let U : Finset (Fin a) := Finset.univ.image u
  let V : Finset (Fin b) := Finset.univ.image v
  have hk_pos : 0 < k := by omega
  have hU_ne : U.Nonempty := ⟨u ⟨0, hk_pos⟩, Finset.mem_image_of_mem u (Finset.mem_univ _)⟩
  have hV_ne : V.Nonempty := ⟨v ⟨0, hk_pos⟩, Finset.mem_image_of_mem v (Finset.mem_univ _)⟩
  rcases hF U V hU_ne hV_ne with ⟨u₀, hu₀, hdeg⟩ | ⟨v₀, hv₀, hdeg⟩
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu₀
    let rPrev : Fin k := ⟨(r.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩
    have hrPrev_succ : (⟨(rPrev.val + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = r := by
      apply Fin.ext
      have hlt := r.isLt
      dsimp only [rPrev]
      by_cases hr0 : r.val = 0
      · have hsub : (0 + k - 1) % k = k - 1 := by
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hr0, hsub, show k - 1 + 1 = k by omega, Nat.mod_self]
      · have hmod : (r.val + k - 1) % k = r.val - 1 := by
          have : r.val + k - 1 = (r.val - 1) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt hlt]
    have hne_idx : rPrev ≠ r := by
      intro heq
      have hv_eq := congrArg Fin.val heq
      dsimp only [rPrev] at hv_eq
      have h1 : (r.val + k - 1) % k = r.val := hv_eq
      have hlt := r.isLt
      by_cases hr0 : r.val = 0
      · rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · have hmod : (r.val + k - 1) % k = r.val - 1 := by
          have : r.val + k - 1 = (r.val - 1) + k := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h1; omega
    have hne_v : v rPrev ≠ v r := fun heq => hne_idx (hv_inj heq)
    have hmem1 : v r ∈ V.filter (fun w => G (u r) w = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ _), (hcyc r).1⟩
    have hmem2 : v rPrev ∈ V.filter (fun w => G (u r) w = true) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ _), ?_⟩
      have h2 := (hcyc rPrev).2
      rwa [hrPrev_succ] at h2
    have hpair : ({v rPrev, v r} : Finset (Fin b)) ⊆ V.filter (fun w => G (u r) w = true) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hcard2 : 2 ≤ (V.filter (fun w => G (u r) w = true)).card := by
      have hc := Finset.card_le_card hpair
      rwa [Finset.card_pair hne_v] at hc
    omega
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv₀
    let rNext : Fin k := ⟨(r.val + 1) % k, Nat.mod_lt _ hk_pos⟩
    have hne_idx : rNext ≠ r := by
      intro heq
      have hv_eq := congrArg Fin.val heq
      dsimp only [rNext] at hv_eq
      have hlt := r.isLt
      by_cases hrtop : r.val + 1 = k
      · rw [hrtop, Nat.mod_self] at hv_eq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv_eq; omega
    have hne_u : u rNext ≠ u r := fun heq => hne_idx (hu_inj heq)
    have hmem1 : u r ∈ U.filter (fun w => G w (v r) = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ _), (hcyc r).1⟩
    have hmem2 : u rNext ∈ U.filter (fun w => G w (v r) = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ _), (hcyc r).2⟩
    have hpair : ({u rNext, u r} : Finset (Fin a)) ⊆ U.filter (fun w => G w (v r) = true) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hcard2 : 2 ≤ (U.filter (fun w => G w (v r) = true)).card := by
      have hc := Finset.card_le_card hpair
      rwa [Finset.card_pair hne_u] at hc
    omega

private theorem isBipartiteForest_sub_edgeCount_le {a b : Nat} (G : BoolMat a b)
    (hF : IsBipartiteForest G) :
    ∀ (m : Nat) (U : Finset (Fin a)) (V : Finset (Fin b)),
      U.card + V.card = m → 1 ≤ m →
      ((U ×ˢ V).filter fun p => G p.1 p.2 = true).card ≤ m - 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro U V hm hm1
      by_cases hU : U = ∅
      · subst hU
        simp only [Finset.empty_product, Finset.filter_empty, Finset.card_empty]
        exact Nat.zero_le _
      · by_cases hV : V = ∅
        · subst hV
          simp only [Finset.product_empty, Finset.filter_empty, Finset.card_empty]
          exact Nat.zero_le _
        · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
          have hVne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hV
          rcases hF U V hUne hVne with ⟨u₀, hu₀, hdeg⟩ | ⟨v₀, hv₀, hdeg⟩
          · let U' := U.erase u₀
            have hU'card : U'.card = U.card - 1 := Finset.card_erase_of_mem hu₀
            have hUpos : 1 ≤ U.card := Finset.card_pos.mpr hUne
            have hVpos : 1 ≤ V.card := Finset.card_pos.mpr hVne
            have hm' : U'.card + V.card = m - 1 := by omega
            have hih := ih (m - 1) (by omega) U' V hm' (by omega)
            have hsplit : ((U ×ˢ V).filter fun p => G p.1 p.2 = true) ⊆
                ((U' ×ˢ V).filter fun p => G p.1 p.2 = true) ∪
                ((V.filter fun v => G u₀ v = true).map
                  ⟨fun v => (u₀, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
              intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hpUV, hpG⟩
              rcases Finset.mem_product.mp hpUV with ⟨hpU, hpV⟩
              by_cases hpu : p.1 = u₀
              · refine Finset.mem_union_right _ (Finset.mem_map.mpr ?_)
                refine ⟨p.2, Finset.mem_filter.mpr ⟨hpV, hpu ▸ hpG⟩, ?_⟩
                exact Prod.ext hpu.symm rfl
              · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ?_)
                exact ⟨Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hpu, hpU⟩, hpV⟩, hpG⟩
            have hle_sum := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
            rw [Finset.card_map] at hle_sum
            omega
          · let V' := V.erase v₀
            have hV'card : V'.card = V.card - 1 := Finset.card_erase_of_mem hv₀
            have hUpos : 1 ≤ U.card := Finset.card_pos.mpr hUne
            have hVpos : 1 ≤ V.card := Finset.card_pos.mpr hVne
            have hm' : U.card + V'.card = m - 1 := by omega
            have hih := ih (m - 1) (by omega) U V' hm' (by omega)
            have hsplit : ((U ×ˢ V).filter fun p => G p.1 p.2 = true) ⊆
                ((U ×ˢ V').filter fun p => G p.1 p.2 = true) ∪
                ((U.filter fun u => G u v₀ = true).map
                  ⟨fun u => (u, v₀), fun _ _ h => (Prod.mk.inj h).1⟩) := by
              intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hpUV, hpG⟩
              rcases Finset.mem_product.mp hpUV with ⟨hpU, hpV⟩
              by_cases hpv : p.2 = v₀
              · refine Finset.mem_union_right _ (Finset.mem_map.mpr ?_)
                refine ⟨p.1, Finset.mem_filter.mpr ⟨hpU, hpv ▸ hpG⟩, ?_⟩
                exact Prod.ext rfl hpv.symm
              · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ?_)
                exact ⟨Finset.mem_product.mpr ⟨hpU, Finset.mem_erase.mpr ⟨hpv, hpV⟩⟩, hpG⟩
            have hle_sum := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
            rw [Finset.card_map] at hle_sum
            omega

/-- Every `a × b` bipartite forest (`a + b ≥ 1`) has at most `a + b - 1` edges. -/
theorem isBipartiteForest_edgeCount_le {a b : Nat} (G : BoolMat a b)
    (hF : IsBipartiteForest G) (hab : 1 ≤ a + b) :
    edgeCount G ≤ a + b - 1 := by
  have h := isBipartiteForest_sub_edgeCount_le G hF (a + b) Finset.univ Finset.univ
    (by simp) hab
  have huniv : (Finset.univ : Finset (Fin a)) ×ˢ (Finset.univ : Finset (Fin b)) =
      (Finset.univ : Finset (Fin a × Fin b)) := by
    ext p; simp
  rwa [huniv] at h

/-- A directed star-pair encoding a bipartite forest as the union of two star-forests:
`uNbr` (stars centered on `Fin b`, each `i` has degree `≤ 1`) and `vNbr` (stars centered
on `Fin a`, each `j` has degree `≤ 1`). -/
structure StarPair (a b : Nat) where
  -- Right-centered star map (`i` connects to at most one `j`).
  uNbr : Fin a → Option (Fin b)
  -- Left-centered star map (`j` connects to at most one `i`).
  vNbr : Fin b → Option (Fin a)

/-- The bipartite Boolean matrix represented by a `StarPair a b`. -/
def StarPair.mat {a b : Nat} (p : StarPair a b) : BoolMat a b :=
  fun i j => decide (p.uNbr i = some j) || decide (p.vNbr j = some i)

/-- Sparse-peeling predicate: every nonempty submatrix `(U, V)` of `F` contains a row in `U`
with at most `4` ones in `V` or a column in `V` with at most `4` ones in `U`. -/
def IsSparsePeelable {a b : Nat} (F : BoolMat a b) : Prop :=
  ∀ (U : Finset (Fin a)) (V : Finset (Fin b)),
    U.Nonempty → V.Nonempty →
      (∃ u ∈ U, (V.filter fun v => F u v = true).card ≤ 4) ∨
      (∃ v ∈ V, (U.filter fun u => F u v = true).card ≤ 4)

/-- Entrywise smaller matrices inherit `IsSparsePeelable`. -/
theorem isSparsePeelable_of_le {a b : Nat} {F₁ F₂ : BoolMat a b}
    (hle : ∀ i j, F₁ i j = true → F₂ i j = true) (h2 : IsSparsePeelable F₂) :
    IsSparsePeelable F₁ := by
  intro U V hUne hVne
  rcases h2 U V hUne hVne with ⟨u, hu, hdeg⟩ | ⟨v, hv, hdeg⟩
  · refine Or.inl ⟨u, hu, le_trans (Finset.card_le_card ?_) hdeg⟩
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvV, hF1⟩
    exact Finset.mem_filter.mpr ⟨hvV, hle u v hF1⟩
  · refine Or.inr ⟨v, hv, le_trans (Finset.card_le_card ?_) hdeg⟩
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huU, hF1⟩
    exact Finset.mem_filter.mpr ⟨huU, hle u v hF1⟩

private theorem zero_starPair_isBipartiteForest (a b : Nat) :
    IsBipartiteForest (StarPair.mat ⟨fun _ => none, fun _ => none⟩ : BoolMat a b) := by
  intro U V hUne _
  obtain ⟨u, hu⟩ := hUne
  refine Or.inl ⟨u, hu, ?_⟩
  have hemp : (V.filter fun v =>
      (StarPair.mat ⟨fun (_ : Fin a) => none, fun (_ : Fin b) => none⟩) u v = true) = ∅ := by
    ext v; simp [StarPair.mat]
  rw [hemp, Finset.card_empty]
  exact Nat.zero_le 1

private theorem sparsePeelable_subset_fourForests {a b : Nat} (F : BoolMat a b)
    (hF : IsSparsePeelable F) :
    ∀ (m : Nat) (U : Finset (Fin a)) (V : Finset (Fin b)), U.card + V.card = m →
      ∃ ps : Fin 4 → StarPair a b,
        (∀ t : Fin 4, IsBipartiteForest (ps t).mat) ∧
        (∀ t i j, (ps t).mat i j = true → i ∈ U ∧ j ∈ V) ∧
        (∀ i ∈ U, ∀ j ∈ V, F i j = true ↔ ∃ t : Fin 4, (ps t).mat i j = true) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro U V hm
      by_cases hU : U = ∅
      · subst hU
        refine ⟨fun _ => ⟨fun _ => none, fun _ => none⟩,
          fun _ => zero_starPair_isBipartiteForest a b, ?_, ?_⟩
        · intro _ _ _ h; simp [StarPair.mat] at h
        · intro i hi; simp at hi
      · by_cases hV : V = ∅
        · subst hV
          refine ⟨fun _ => ⟨fun _ => none, fun _ => none⟩,
            fun _ => zero_starPair_isBipartiteForest a b, ?_, ?_⟩
          · intro _ _ _ h; simp [StarPair.mat] at h
          · intro _ _ _ hj; simp at hj
        · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
          have hVne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hV
          rcases hF U V hUne hVne with ⟨u₀, hu₀, hdeg⟩ | ⟨v₀, hv₀, hdeg⟩
          · let U' := U.erase u₀
            have hU'card : U'.card = U.card - 1 := Finset.card_erase_of_mem hu₀
            have hUpos : 1 ≤ U.card := Finset.card_pos.mpr hUne
            obtain ⟨ps', hF', hsupp', heq'⟩ := ih (m - 1) (by omega) U' V (by omega)
            let J := V.filter fun v => F u₀ v = true
            let L := J.toList
            have hL_len : L.length ≤ 4 := by simpa [L, J] using hdeg
            let ps : Fin 4 → StarPair a b := fun t =>
              if ht : t.val < L.length then
                ⟨fun i => if i = u₀ then some (L[t.val]'ht) else (ps' t).uNbr i, (ps' t).vNbr⟩
              else ps' t
            have hu₀_not : ∀ (t : Fin 4) (j : Fin b), (ps' t).mat u₀ j = false := by
              intro t j
              by_contra h
              have ht := Bool.eq_true_of_not_eq_false h
              have hu'_mem := (hsupp' t u₀ j ht).1
              exact (Finset.mem_erase.mp hu'_mem).1 rfl
            have hvNbr_ne : ∀ (t : Fin 4) (j : Fin b), (ps' t).vNbr j ≠ some u₀ := by
              intro t j hsome
              have ht : (ps' t).mat u₀ j = true := by simp [StarPair.mat, hsome]
              have hu'_mem := (hsupp' t u₀ j ht).1
              exact (Finset.mem_erase.mp hu'_mem).1 rfl
            have huNbr_none : ∀ (t : Fin 4), (ps' t).uNbr u₀ = none := by
              intro t
              by_contra hne
              cases hval : (ps' t).uNbr u₀ with
              | none => exact hne hval
              | some j =>
                  have ht : (ps' t).mat u₀ j = true := by simp [StarPair.mat, hval]
                  have hu'_mem := (hsupp' t u₀ j ht).1
                  exact (Finset.mem_erase.mp hu'_mem).1 rfl
            have hmat_ne : ∀ (t : Fin 4) (i : Fin a) (j : Fin b), i ≠ u₀ →
                (ps t).mat i j = (ps' t).mat i j := by
              intro t i j hne
              dsimp only [ps]
              split_ifs with ht <;> simp [StarPair.mat, hne]
            refine ⟨ps, ?_, ?_, ?_⟩
            · intro t U₁ V₁ hU₁ hV₁
              by_cases hu₀_in : u₀ ∈ U₁
              · refine Or.inl ⟨u₀, hu₀_in, ?_⟩
                by_cases ht : t.val < L.length
                · let vStar := L[t.val]'ht
                  have hsub : (V₁.filter fun v => (ps t).mat u₀ v = true) ⊆ {vStar} := by
                    intro v hv
                    have hm := (Finset.mem_filter.mp hv).2
                    have hne_v : (ps' t).vNbr v ≠ some u₀ := hvNbr_ne t v
                    have hps_eq : (ps t).uNbr u₀ = some vStar := by
                      dsimp only [ps]
                      simp [ht, vStar]
                    have hor : (ps t).uNbr u₀ = some v ∨ (ps t).vNbr v = some u₀ := by
                      simpa [StarPair.mat] using hm
                    rcases hor with hu_eq | hv_eq
                    · rw [hps_eq] at hu_eq
                      exact Finset.mem_singleton.mpr (Option.some.inj hu_eq).symm
                    · exfalso
                      have hv_eq' : (ps' t).vNbr v = some u₀ := by
                        dsimp only [ps] at hv_eq; split_ifs at hv_eq; exact hv_eq
                      exact hne_v hv_eq'
                  exact (Finset.card_le_card hsub).trans (by simp)
                · have hemp : (V₁.filter fun v => (ps t).mat u₀ v = true) = ∅ := by
                    ext v
                    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                    intro _
                    have hps_eq : (ps t).mat u₀ v = (ps' t).mat u₀ v := by
                      dsimp only [ps]; simp [ht]
                    rw [hps_eq, hu₀_not t v]
                    decide
                  rw [hemp, Finset.card_empty]
                  exact Nat.zero_le 1
              · have hcongrU : ∀ u ∈ U₁, ∀ v ∈ V₁, (ps t).mat u v = (ps' t).mat u v := by
                  intro u hu v _
                  exact hmat_ne t u v (fun h => hu₀_in (h ▸ hu))
                rcases hF' t U₁ V₁ hU₁ hV₁ with ⟨u, hu, hdeg1⟩ | ⟨v, hv, hdeg1⟩
                · refine Or.inl ⟨u, hu, ?_⟩
                  have hfeq : (V₁.filter fun v => (ps t).mat u v = true) =
                      (V₁.filter fun v => (ps' t).mat u v = true) := by
                    ext v; simp only [Finset.mem_filter]
                    exact ⟨fun ⟨hv, hm⟩ => ⟨hv, by rwa [← hcongrU u hu v hv]⟩,
                      fun ⟨hv, hm⟩ => ⟨hv, by rwa [hcongrU u hu v hv]⟩⟩
                  rwa [hfeq]
                · refine Or.inr ⟨v, hv, ?_⟩
                  have hfeq : (U₁.filter fun u => (ps t).mat u v = true) =
                      (U₁.filter fun u => (ps' t).mat u v = true) := by
                    ext u; simp only [Finset.mem_filter]
                    exact ⟨fun ⟨hu, hm⟩ => ⟨hu, by rwa [← hcongrU u hu v hv]⟩,
                      fun ⟨hu, hm⟩ => ⟨hu, by rwa [hcongrU u hu v hv]⟩⟩
                  rwa [hfeq]
            · intro t i j hm_ij
              by_cases hiu : i = u₀
              · subst hiu
                by_cases ht : t.val < L.length
                · have hne_v : (ps' t).vNbr j ≠ some i := hvNbr_ne t j
                  have hps_eq : (ps t).uNbr i = some (L[t.val]'ht) := by
                    dsimp only [ps]; simp [ht]
                  have hor : (ps t).uNbr i = some j ∨ (ps t).vNbr j = some i := by
                    simpa [StarPair.mat] using hm_ij
                  rcases hor with hu_eq | hv_eq
                  · rw [hps_eq] at hu_eq
                    have hj_mem : j ∈ L := by
                      rw [← Option.some.inj hu_eq]
                      exact List.getElem_mem ..
                    have hj_J : j ∈ J := Finset.mem_toList.mp hj_mem
                    exact ⟨hu₀, (Finset.mem_filter.mp hj_J).1⟩
                  · exfalso
                    have hv_eq' : (ps' t).vNbr j = some i := by
                      dsimp only [ps] at hv_eq; split_ifs at hv_eq; exact hv_eq
                    exact hne_v hv_eq'
                · have hfalse : (ps t).mat i j = false := by
                    dsimp only [ps]; simp [ht, hu₀_not t j]
                  rw [hfalse] at hm_ij; contradiction
              · rw [hmat_ne t i j hiu] at hm_ij
                have hmem := hsupp' t i j hm_ij
                exact ⟨(Finset.mem_erase.mp hmem.1).2, hmem.2⟩
            · intro i hiU j hjV
              by_cases hiu : i = u₀
              · subst hiu
                constructor
                · intro hFij
                  have hj_J : j ∈ J := Finset.mem_filter.mpr ⟨hjV, hFij⟩
                  have hj_L : j ∈ L := Finset.mem_toList.mpr hj_J
                  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hj_L
                  have hk4 : k < 4 := lt_of_lt_of_le hk hL_len
                  refine ⟨⟨k, hk4⟩, ?_⟩
                  dsimp only [ps]
                  simp [hk, StarPair.mat, hget]
                · rintro ⟨t, hm_ij⟩
                  by_cases ht : t.val < L.length
                  · have hne_v : (ps' t).vNbr j ≠ some i := hvNbr_ne t j
                    have hor : (ps t).uNbr i = some j ∨ (ps t).vNbr j = some i := by
                      simpa [StarPair.mat] using hm_ij
                    rcases hor with hu_eq | hv_eq
                    · have hps_eq : (ps t).uNbr i = some (L[t.val]'ht) := by
                        dsimp only [ps]; simp [ht]
                      rw [hps_eq] at hu_eq
                      have hj_L : j ∈ L := by
                        rw [← Option.some.inj hu_eq]; exact List.getElem_mem ..
                      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hj_L)).2
                    · exfalso
                      have hv_eq' : (ps' t).vNbr j = some i := by
                        dsimp only [ps] at hv_eq; split_ifs at hv_eq; exact hv_eq
                      exact hne_v hv_eq'
                  · have hfalse : (ps t).mat i j = false := by
                      dsimp only [ps]; simp [ht, hu₀_not t j]
                    rw [hfalse] at hm_ij; contradiction
              · have hiU' : i ∈ U' := Finset.mem_erase.mpr ⟨hiu, hiU⟩
                simp_rw [hmat_ne _ i j hiu]
                exact heq' i hiU' j hjV
          · let V' := V.erase v₀
            have hV'card : V'.card = V.card - 1 := Finset.card_erase_of_mem hv₀
            have hVpos : 1 ≤ V.card := Finset.card_pos.mpr hVne
            obtain ⟨ps', hF', hsupp', heq'⟩ := ih (m - 1) (by omega) U V' (by omega)
            let I := U.filter fun u => F u v₀ = true
            let L := I.toList
            have hL_len : L.length ≤ 4 := by simpa [L, I] using hdeg
            let ps : Fin 4 → StarPair a b := fun t =>
              if ht : t.val < L.length then
                ⟨(ps' t).uNbr, fun j => if j = v₀ then some (L[t.val]'ht) else (ps' t).vNbr j⟩
              else ps' t
            have hv₀_not : ∀ (t : Fin 4) (i : Fin a), (ps' t).mat i v₀ = false := by
              intro t i
              by_contra h
              have ht := Bool.eq_true_of_not_eq_false h
              have hv'_mem := (hsupp' t i v₀ ht).2
              exact (Finset.mem_erase.mp hv'_mem).1 rfl
            have huNbr_ne : ∀ (t : Fin 4) (i : Fin a), (ps' t).uNbr i ≠ some v₀ := by
              intro t i hsome
              have ht : (ps' t).mat i v₀ = true := by simp [StarPair.mat, hsome]
              have hv'_mem := (hsupp' t i v₀ ht).2
              exact (Finset.mem_erase.mp hv'_mem).1 rfl
            have hmat_ne : ∀ (t : Fin 4) (i : Fin a) (j : Fin b), j ≠ v₀ →
                (ps t).mat i j = (ps' t).mat i j := by
              intro t i j hne
              dsimp only [ps]
              split_ifs with ht <;> simp [StarPair.mat, hne]
            refine ⟨ps, ?_, ?_, ?_⟩
            · intro t U₁ V₁ hU₁ hV₁
              by_cases hv₀_in : v₀ ∈ V₁
              · refine Or.inr ⟨v₀, hv₀_in, ?_⟩
                by_cases ht : t.val < L.length
                · let uStar := L[t.val]'ht
                  have hsub : (U₁.filter fun u => (ps t).mat u v₀ = true) ⊆ {uStar} := by
                    intro u hu
                    have hm := (Finset.mem_filter.mp hu).2
                    have hne_u : (ps' t).uNbr u ≠ some v₀ := huNbr_ne t u
                    have hps_eq : (ps t).vNbr v₀ = some uStar := by
                      dsimp only [ps]; simp [ht, uStar]
                    have hor : (ps t).uNbr u = some v₀ ∨ (ps t).vNbr v₀ = some u := by
                      simpa [StarPair.mat] using hm
                    rcases hor with hu_eq | hv_eq
                    · exfalso
                      have hu_eq' : (ps' t).uNbr u = some v₀ := by
                        dsimp only [ps] at hu_eq; split_ifs at hu_eq; exact hu_eq
                      exact hne_u hu_eq'
                    · rw [hps_eq] at hv_eq
                      exact Finset.mem_singleton.mpr (Option.some.inj hv_eq).symm
                  exact (Finset.card_le_card hsub).trans (by simp)
                · have hemp : (U₁.filter fun u => (ps t).mat u v₀ = true) = ∅ := by
                    ext u
                    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                    intro _
                    have hps_eq : (ps t).mat u v₀ = (ps' t).mat u v₀ := by
                      dsimp only [ps]; simp [ht]
                    rw [hps_eq, hv₀_not t u]
                    decide
                  rw [hemp, Finset.card_empty]
                  exact Nat.zero_le 1
              · have hcongrV : ∀ u ∈ U₁, ∀ v ∈ V₁, (ps t).mat u v = (ps' t).mat u v := by
                  intro u _ v hv
                  exact hmat_ne t u v (fun h => hv₀_in (h ▸ hv))
                rcases hF' t U₁ V₁ hU₁ hV₁ with ⟨u, hu, hdeg1⟩ | ⟨v, hv, hdeg1⟩
                · refine Or.inl ⟨u, hu, ?_⟩
                  have hfeq : (V₁.filter fun v => (ps t).mat u v = true) =
                      (V₁.filter fun v => (ps' t).mat u v = true) := by
                    ext v; simp only [Finset.mem_filter]
                    exact ⟨fun ⟨hv, hm⟩ => ⟨hv, by rwa [← hcongrV u hu v hv]⟩,
                      fun ⟨hv, hm⟩ => ⟨hv, by rwa [hcongrV u hu v hv]⟩⟩
                  rwa [hfeq]
                · refine Or.inr ⟨v, hv, ?_⟩
                  have hfeq : (U₁.filter fun u => (ps t).mat u v = true) =
                      (U₁.filter fun u => (ps' t).mat u v = true) := by
                    ext u; simp only [Finset.mem_filter]
                    exact ⟨fun ⟨hu, hm⟩ => ⟨hu, by rwa [← hcongrV u hu v hv]⟩,
                      fun ⟨hu, hm⟩ => ⟨hu, by rwa [hcongrV u hu v hv]⟩⟩
                  rwa [hfeq]
            · intro t i j hm_ij
              by_cases hjv : j = v₀
              · subst hjv
                by_cases ht : t.val < L.length
                · have hne_u : (ps' t).uNbr i ≠ some j := huNbr_ne t i
                  have hps_eq : (ps t).vNbr j = some (L[t.val]'ht) := by
                    dsimp only [ps]; simp [ht]
                  have hor : (ps t).uNbr i = some j ∨ (ps t).vNbr j = some i := by
                    simpa [StarPair.mat] using hm_ij
                  rcases hor with hu_eq | hv_eq
                  · exfalso
                    have hu_eq' : (ps' t).uNbr i = some j := by
                      dsimp only [ps] at hu_eq; split_ifs at hu_eq; exact hu_eq
                    exact hne_u hu_eq'
                  · rw [hps_eq] at hv_eq
                    have hi_mem : i ∈ L := by
                      rw [← Option.some.inj hv_eq]; exact List.getElem_mem ..
                    have hi_I : i ∈ I := Finset.mem_toList.mp hi_mem
                    exact ⟨(Finset.mem_filter.mp hi_I).1, hv₀⟩
                · have hfalse : (ps t).mat i j = false := by
                    dsimp only [ps]; simp [ht, hv₀_not t i]
                  rw [hfalse] at hm_ij; contradiction
              · rw [hmat_ne t i j hjv] at hm_ij
                have hmem := hsupp' t i j hm_ij
                exact ⟨hmem.1, (Finset.mem_erase.mp hmem.2).2⟩
            · intro i hiU j hjV
              by_cases hjv : j = v₀
              · subst hjv
                constructor
                · intro hFij
                  have hi_I : i ∈ I := Finset.mem_filter.mpr ⟨hiU, hFij⟩
                  have hi_L : i ∈ L := Finset.mem_toList.mpr hi_I
                  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hi_L
                  have hk4 : k < 4 := lt_of_lt_of_le hk hL_len
                  refine ⟨⟨k, hk4⟩, ?_⟩
                  dsimp only [ps]
                  simp [hk, StarPair.mat, hget]
                · rintro ⟨t, hm_ij⟩
                  by_cases ht : t.val < L.length
                  · have hne_u : (ps' t).uNbr i ≠ some j := huNbr_ne t i
                    have hor : (ps t).uNbr i = some j ∨ (ps t).vNbr j = some i := by
                      simpa [StarPair.mat] using hm_ij
                    rcases hor with hu_eq | hv_eq
                    · exfalso
                      have hu_eq' : (ps' t).uNbr i = some j := by
                        dsimp only [ps] at hu_eq; split_ifs at hu_eq; exact hu_eq
                      exact hne_u hu_eq'
                    · have hps_eq : (ps t).vNbr j = some (L[t.val]'ht) := by
                        dsimp only [ps]; simp [ht]
                      rw [hps_eq] at hv_eq
                      have hi_L : i ∈ L := by
                        rw [← Option.some.inj hv_eq]; exact List.getElem_mem ..
                      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hi_L)).2
                  · have hfalse : (ps t).mat i j = false := by
                      dsimp only [ps]; simp [ht, hv₀_not t i]
                    rw [hfalse] at hm_ij; contradiction
              · have hjV' : j ∈ V' := Finset.mem_erase.mpr ⟨hjv, hjV⟩
                simp_rw [hmat_ne _ i j hjv]
                exact heq' i hiU j hjV'

/-- **Four-Forest Decomposition (`sparsePeelable_to_fourForests`):**
Any `IsSparsePeelable` matrix `F : BoolMat a b` is a union of `4` `StarPair` bipartite forests. -/
theorem sparsePeelable_to_fourForests {a b : Nat} (F : BoolMat a b) (hF : IsSparsePeelable F) :
    ∃ ps : Fin 4 → StarPair a b,
      (∀ t : Fin 4, IsBipartiteForest (ps t).mat) ∧
      (∀ i j, F i j = true ↔ ∃ t : Fin 4, (ps t).mat i j = true) := by
  obtain ⟨ps, hFor, _, heq⟩ := sparsePeelable_subset_fourForests F hF (a + b)
    Finset.univ Finset.univ (by simp)
  exact ⟨ps, hFor, fun i j => heq i (Finset.mem_univ i) j (Finset.mem_univ j)⟩

/-! ## Section 2: `GT₁₆` Edge-Count Exclusion & Zero-Row Closure Stability -/

/-- Any matrix covered by `4` bipartite forests (`a + b ≥ 1`) has at most `4 * (a + b - 1)` edges. -/
theorem edgeCount_union_four_forests_le {a b : Nat} (F : BoolMat a b)
    (Gs : Fin 4 → BoolMat a b) (hFor : ∀ t, IsBipartiteForest (Gs t))
    (hcov : ∀ i j, F i j = true → ∃ t, Gs t i j = true) (hab : 1 ≤ a + b) :
    edgeCount F ≤ 4 * (a + b - 1) := by
  have hsub : (Finset.univ.filter fun p : Fin a × Fin b => F p.1 p.2 = true) ⊆
      Finset.univ.biUnion fun t : Fin 4 =>
        Finset.univ.filter fun p : Fin a × Fin b => Gs t p.1 p.2 = true := by
    intro p hp
    obtain ⟨t, ht⟩ := hcov p.1 p.2 (Finset.mem_filter.mp hp).2
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ht⟩⟩
  calc edgeCount F
      ≤ ∑ t : Fin 4, edgeCount (Gs t) := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin 4, (a + b - 1) :=
        Finset.sum_le_sum fun t _ => isBipartiteForest_edgeCount_le (Gs t) (hFor t) hab
    _ = 4 * (a + b - 1) := by simp [Finset.sum_const]

/-- Exact edge count `edgeCount (greaterThanMat k) = k * (k + 1) / 2`. -/
theorem edgeCount_greaterThanMat (k : Nat) :
    edgeCount (greaterThanMat k) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp [edgeCount]
  | succ k ih =>
      let S := Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) =>
        greaterThanMat (k + 1) p.1 p.2 = true
      let S_lo := S.filter fun p => p.2.val < k
      let S_hi := S.filter fun p => p.2.val = k
      have hdisj : Disjoint S_lo S_hi :=
        Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega
      have hunion : S_lo ∪ S_hi = S := by
        ext p
        simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        · intro hp
          have hlt := p.2.isLt
          by_cases hk : p.2.val = k
          · exact Or.inr ⟨hp, hk⟩
          · exact Or.inl ⟨hp, by omega⟩
      have hlo_card : S_lo.card = edgeCount (greaterThanMat k) := by
        by_cases hk0 : k = 0
        · subst hk0
          have hemp : S_lo = ∅ := by
            ext p; simp only [S_lo, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _; omega
          simp [hemp, edgeCount]
        · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
          refine Finset.card_nbij'
            (fun p => if h : p.1.val < k ∧ p.2.val < k then
              (⟨p.1.val, h.1⟩, ⟨p.2.val, h.2⟩)
              else (⟨0, hk_pos⟩, ⟨0, hk_pos⟩))
            (fun q => (q.1.castSucc, q.2.castSucc)) ?_ ?_ ?_ ?_
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpS, hp2⟩
            have hpG : p.1.val ≤ p.2.val := by
              simpa [S, greaterThanMat] using (Finset.mem_filter.mp hpS).2
            have hp1 : p.1.val < k := by omega
            simp only [hp1, hp2, and_self, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter,
              Finset.mem_univ, true_and, greaterThanMat, decide_eq_true_eq]
            exact hpG
          · intro q hq
            have hqG : q.1.val ≤ q.2.val := by
              simpa [greaterThanMat] using (Finset.mem_filter.mp hq).2
            simp only [Finset.mem_coe, S_lo, S, Finset.mem_filter, Finset.mem_univ, true_and,
              greaterThanMat, decide_eq_true_eq, Fin.val_castSucc]
            exact ⟨hqG, q.2.isLt⟩
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpS, hp2⟩
            have hpG : p.1.val ≤ p.2.val := by
              simpa [S, greaterThanMat] using (Finset.mem_filter.mp hpS).2
            have hp1 : p.1.val < k := by omega
            simp only [hp1, hp2, and_self, ↓reduceDIte]
            ext <;> rfl
          · intro q _
            simp only [Fin.val_castSucc, q.1.isLt, q.2.isLt, and_self, ↓reduceDIte]
      have hhi_card : S_hi.card = k + 1 := by
        calc S_hi.card
            = (Finset.univ : Finset (Fin (k + 1))).card := by
              refine Finset.card_nbij' (fun p => p.1)
                (fun i => (i, (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)))) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_coe.2 (Finset.mem_univ _)
              · intro i _
                simp only [Finset.mem_coe, S_hi, S, Finset.mem_filter, Finset.mem_univ, true_and,
                  greaterThanMat, decide_eq_true_eq]
                exact ⟨Nat.le_of_lt_succ i.isLt, trivial⟩
              · intro p hp
                have hp2 : p.2.val = k := (Finset.mem_filter.mp hp).2
                ext <;> simp [hp2]
              · intro _ _; rfl
          _ = k + 1 := by simp
      have hcard_eq : edgeCount (greaterThanMat (k + 1)) = S_lo.card + S_hi.card := by
        change S.card = S_lo.card + S_hi.card
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      rw [hcard_eq, hlo_card, hhi_card, ih]
      have hdiv : (k * (k + 1)) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
        have heq : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2) := by ring
        rw [← heq, Nat.add_mul_div_left _ _ (by decide)]
      exact hdiv

/-- **Sharp `GT₁₆` Non-Representability:**
`GT₁₆` has `136` edges, strictly exceeding the `4 * (32 - 1) = 124` edge ceiling of any union
of `4` bipartite forests (whereas `k = 14` satisfies `105 ≤ 108`). -/
theorem gt16_not_fourForests (Gs : Fin 4 → BoolMat 16 16)
    (hFor : ∀ t, IsBipartiteForest (Gs t)) :
    ¬ (∀ i j, greaterThanMat 16 i j = true → ∃ t, Gs t i j = true) := by
  intro hcov
  have hub := edgeCount_union_four_forests_le (greaterThanMat 16) Gs hFor hcov (by decide)
  rw [edgeCount_greaterThanMat 16] at hub
  omega

/-- Sharp `GT₁₅` non-representability (`120 > 116`). -/
theorem gt15_not_fourForests (Gs : Fin 4 → BoolMat 15 15)
    (hFor : ∀ t, IsBipartiteForest (Gs t)) :
    ¬ (∀ i j, greaterThanMat 15 i j = true → ∃ t, Gs t i j = true) := by
  intro hcov
  have hub := edgeCount_union_four_forests_le (greaterThanMat 15) Gs hFor hcov (by decide)
  rw [edgeCount_greaterThanMat 15] at hub
  omega

/-- Boundary check at `k = 14`: `edgeCount (greaterThanMat 14) = 105 ≤ 108 = 4 * (2 * 14 - 1)`. -/
theorem gt14_edgeCount_le_fourForest_bound :
    edgeCount (greaterThanMat 14) = 105 ∧ 4 * (14 + 14 - 1) = 108 ∧
    edgeCount (greaterThanMat 14) ≤ 4 * (14 + 14 - 1) := by
  rw [edgeCount_greaterThanMat 14]
  decide

/-- **Stability Without External `GT_k` Lower Bounds (`isStable_of_submatrix_sparse`):**
If `M n = 0` for `n < N₀` (with `256 ≤ N₀`) and for every `n ≥ N₀`, every `a × b` submatrix
`F` with `a, b ≤ √n` is `IsSparsePeelable F`, then `GT₁₆ ∉ cl(M)`, so `IsStable M`. -/
theorem isStable_of_submatrix_sparse (M : MatSeq) (N₀ : Nat) (h256 : 256 ≤ N₀)
    (hzero : ∀ n < N₀, M n = fun _ _ => false)
    (hsparse : ∀ n ≥ N₀, ∀ {a b : Nat} (F : BoolMat a b),
      a ≤ Nat.sqrt n → b ≤ Nat.sqrt n → F.IsSubmatrix (M n) → IsSparsePeelable F) :
    ¬ InClosure M (greaterThanMat 16) ∧ IsStable M := by
  have hnot : ¬ InClosure M (greaterThanMat 16) := by
    rintro ⟨n, hsub⟩
    by_cases hn : n < N₀
    · obtain ⟨rx, ry, _, _, hFG⟩ := hsub
      have h0 : greaterThanMat 16 ⟨0, by decide⟩ ⟨0, by decide⟩ = true := by
        simp [greaterThanMat]
      have h1 := hFG ⟨0, by decide⟩ ⟨0, by decide⟩
      rw [h0, hzero n hn] at h1
      contradiction
    · have hn_ge : N₀ ≤ n := by omega
      have h16 : 16 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
      have hsp := hsparse n hn_ge (greaterThanMat 16) h16 h16 hsub
      obtain ⟨ps, hFor, heq⟩ := sparsePeelable_to_fourForests (greaterThanMat 16) hsp
      exact gt16_not_fourForests (fun t => (ps t).mat) hFor (fun i j hij => (heq i j).mp hij)
  exact ⟨hnot, ⟨16, hnot⟩⟩

/-! ## Section 3: Star-Forest ID Reduction to `EQ` & `41`-Bit `ipBit` Protocol -/

/-- Alice's layer identifier for layer `ℓ : Fin 8` across `4` `StarPair` forests:
even layers `2 * t` test `(ps t).uNbr` (sentinel `b` for isolated rows), while odd layers
`2 * t + 1` test `(ps t).vNbr` (row index `i.val`). -/
def starLayerAliceId {a b : Nat} (ps : Fin 4 → StarPair a b) (ℓ : Fin 8) (i : Fin a) : Nat :=
  let t : Fin 4 := ⟨ℓ.val / 2, by omega⟩
  if ℓ.val % 2 = 0 then
    match (ps t).uNbr i with
    | some j => j.val
    | none => b
  else
    i.val

/-- Bob's layer identifier for layer `ℓ : Fin 8` across `4` `StarPair` forests:
even layers `2 * t` use column index `j.val`, while odd layers `2 * t + 1` test `(ps t).vNbr`
(sentinel `a` for isolated columns). -/
def starLayerBobId {a b : Nat} (ps : Fin 4 → StarPair a b) (ℓ : Fin 8) (j : Fin b) : Nat :=
  let t : Fin 4 := ⟨ℓ.val / 2, by omega⟩
  if ℓ.val % 2 = 0 then
    j.val
  else
    match (ps t).vNbr j with
    | some i => i.val
    | none => a

private theorem val_lt_two_pow_succ_max (x m : Nat) (hx : x ≤ m) :
    x < 2 ^ (m + 1) := by
  have h1 : m < 2 ^ m := Nat.lt_two_pow_self
  have h2 : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
  have h3 : m + 1 ≤ 2 ^ m := by omega
  have h4 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  omega

/-- Every star-layer identifier for Alice is strictly below `2 ^ (max a b + 1)`. -/
theorem starLayerAliceId_lt {a b : Nat} (ps : Fin 4 → StarPair a b) (ℓ : Fin 8) (i : Fin a) :
    starLayerAliceId ps ℓ i < 2 ^ (max a b + 1) := by
  dsimp only [starLayerAliceId]
  split_ifs with hev
  · cases (ps ⟨ℓ.val / 2, by omega⟩).uNbr i with
    | none => exact val_lt_two_pow_succ_max b (max a b) (le_max_right a b)
    | some j => exact val_lt_two_pow_succ_max j.val (max a b) (by omega)
  · exact val_lt_two_pow_succ_max i.val (max a b) (by omega)

/-- Every star-layer identifier for Bob is strictly below `2 ^ (max a b + 1)`. -/
theorem starLayerBobId_lt {a b : Nat} (ps : Fin 4 → StarPair a b) (ℓ : Fin 8) (j : Fin b) :
    starLayerBobId ps ℓ j < 2 ^ (max a b + 1) := by
  dsimp only [starLayerBobId]
  split_ifs with hev
  · exact val_lt_two_pow_succ_max j.val (max a b) (by omega)
  · cases (ps ⟨ℓ.val / 2, by omega⟩).vNbr j with
    | none => exact val_lt_two_pow_succ_max a (max a b) (le_max_left a b)
    | some i => exact val_lt_two_pow_succ_max i.val (max a b) (by omega)

/-- Isolated-vertex-safe star-ID equivalence: `∃ ℓ : Fin 8, aliceId ℓ i = bobId ℓ j` holds if and
only if `(i, j)` is an edge of some `(ps t).mat`. -/
theorem starLayer_id_eq_iff {a b : Nat} (ps : Fin 4 → StarPair a b) (i : Fin a) (j : Fin b) :
    (∃ ℓ : Fin 8, starLayerAliceId ps ℓ i = starLayerBobId ps ℓ j) ↔
      ∃ t : Fin 4, (ps t).mat i j = true := by
  constructor
  · rintro ⟨ℓ, hℓ⟩
    let t : Fin 4 := ⟨ℓ.val / 2, by omega⟩
    refine ⟨t, ?_⟩
    dsimp only [starLayerAliceId, starLayerBobId] at hℓ
    by_cases heven : ℓ.val % 2 = 0
    · simp only [heven, ↓reduceIte] at hℓ
      cases h : (ps t).uNbr i with
      | none =>
          simp only [t, h] at hℓ
          have := j.isLt
          omega
      | some j' =>
          simp only [t, h] at hℓ
          have hj' : j' = j := Fin.ext hℓ
          simp [StarPair.mat, h, hj']
    · simp only [heven, ↓reduceIte] at hℓ
      cases h : (ps t).vNbr j with
      | none =>
          simp only [t, h] at hℓ
          have := i.isLt
          omega
      | some i' =>
          simp only [t, h] at hℓ
          have hi' : i' = i := Fin.ext hℓ.symm
          simp [StarPair.mat, h, hi']
  · rintro ⟨t, ht⟩
    have hor : (ps t).uNbr i = some j ∨ (ps t).vNbr j = some i := by
      simpa [StarPair.mat] using ht
    rcases hor with hu | hv
    · refine ⟨⟨2 * t.val, by omega⟩, ?_⟩
      dsimp only [starLayerAliceId, starLayerBobId]
      have hdiv : (2 * t.val) / 2 = t.val := by omega
      simp [hdiv, hu]
    · refine ⟨⟨2 * t.val + 1, by omega⟩, ?_⟩
      dsimp only [starLayerAliceId, starLayerBobId]
      have hdiv : (2 * t.val + 1) / 2 = t.val := by omega
      simp [hdiv, hv]

/-- Alice sends a `k`-bit Boolean vector `f i : Fin k → Bool` in `k` bits and invokes `cont`. -/
def aliceSendVec {a b : Nat} :
    (k : Nat) → (Fin a → Fin k → Bool) → ((Fin k → Bool) → DetCommProtocol (Fin a) (Fin b) Bool) →
      DetCommProtocol (Fin a) (Fin b) Bool
  | 0, _, cont => cont Fin.elim0
  | k + 1, f, cont =>
      .alice (fun i => f i 0)
        (aliceSendVec k (fun i r => f i r.succ) (fun v => cont (Fin.cons false v)))
        (aliceSendVec k (fun i r => f i r.succ) (fun v => cont (Fin.cons true v)))

/-- Exact evaluation semantics of `aliceSendVec`. -/
theorem aliceSendVec_eval {a b : Nat} :
    ∀ (k : Nat) (f : Fin a → Fin k → Bool)
      (cont : (Fin k → Bool) → DetCommProtocol (Fin a) (Fin b) Bool) (i : Fin a) (j : Fin b),
      (aliceSendVec k f cont).eval i j = (cont (f i)).eval i j
  | 0, f, cont, i, j => by
      have h0 : f i = Fin.elim0 := funext fun r => Fin.elim0 r
      simp [aliceSendVec, h0]
  | k + 1, f, cont, i, j => by
      dsimp only [aliceSendVec, DetCommProtocol.eval]
      by_cases hfi : f i 0 = true
      · simp only [hfi, ↓reduceIte]
        rw [aliceSendVec_eval k]
        have heq : Fin.cons true (fun r : Fin k => f i r.succ) = f i := by
          funext r
          refine Fin.cases ?_ (fun r' => rfl) r
          simpa using hfi.symm
        rw [heq]
      · have hfi' : f i 0 = false := Bool.eq_false_iff.mpr hfi
        simp only [hfi', Bool.false_eq_true, ↓reduceIte]
        rw [aliceSendVec_eval k]
        have heq : Fin.cons false (fun r : Fin k => f i r.succ) = f i := by
          funext r
          refine Fin.cases ?_ (fun r' => rfl) r
          simpa using hfi'.symm
        rw [heq]

/-- Communication cost upper bound for `aliceSendVec`. -/
theorem aliceSendVec_ccCost_le {a b C : Nat} :
    ∀ (k : Nat) (f : Fin a → Fin k → Bool)
      (cont : (Fin k → Bool) → DetCommProtocol (Fin a) (Fin b) Bool),
      (∀ v, (cont v).ccCost ≤ C) → (aliceSendVec k f cont).ccCost ≤ k + C
  | 0, _, cont, hC => by simpa [aliceSendVec] using hC Fin.elim0
  | k + 1, f, cont, hC => by
      dsimp only [aliceSendVec, DetCommProtocol.ccCost]
      have hl := aliceSendVec_ccCost_le k (fun i r => f i r.succ)
        (fun v => cont (Fin.cons false v)) (fun v => hC _)
      have hr := aliceSendVec_ccCost_le k (fun i r => f i r.succ)
        (fun v => cont (Fin.cons true v)) (fun v => hC _)
      omega

private theorem zmod2_eq_iff_decide_eq_one (x y : ZMod 2) :
    (x = y) ↔ (decide (x = 1) = decide (y = 1)) := by
  revert x y
  decide

/-- Deterministic `41`-bit inner-product hashing protocol for `8` parallel `EQ` layers using `5`
hash bits per layer (`40` Alice bits + `1` Bob decision bit). -/
def eightLayerEQDet {a b : Nat} (ps : Fin 4 → StarPair a b)
    (s : Fin 8 → Fin 5 → Fin (max a b + 1) → Bool) :
    DetCommProtocol (Fin a) (Fin b) Bool :=
  let e40 : Fin 40 ≃ Fin 8 × Fin 5 := (finProdFinEquiv (m := 8) (n := 5)).symm
  let aliceBits : Fin a → Fin 40 → Bool := fun i idx =>
    let p := e40 idx
    decide (ipBit (s p.1 p.2) (starLayerAliceId ps p.1 i) = 1)
  let cont : (Fin 40 → Bool) → DetCommProtocol (Fin a) (Fin b) Bool := fun v =>
    .bob (fun j => decide (∃ ℓ : Fin 8, ∀ m : Fin 5,
      v (finProdFinEquiv (ℓ, m)) =
        decide (ipBit (s ℓ m) (starLayerBobId ps ℓ j) = 1)))
      (.leaf false) (.leaf true)
  aliceSendVec 40 aliceBits cont

/-- `eightLayerEQDet` has deterministic communication cost at most `41`. -/
theorem eightLayerEQDet_ccCost_le {a b : Nat} (ps : Fin 4 → StarPair a b)
    (s : Fin 8 → Fin 5 → Fin (max a b + 1) → Bool) :
    (eightLayerEQDet ps s).ccCost ≤ 41 := by
  dsimp only [eightLayerEQDet]
  exact aliceSendVec_ccCost_le (C := 1) 40 _ _ fun v => by simp [DetCommProtocol.ccCost]

/-- Exact evaluation semantics of `eightLayerEQDet`. -/
theorem eightLayerEQDet_eval {a b : Nat} (ps : Fin 4 → StarPair a b)
    (s : Fin 8 → Fin 5 → Fin (max a b + 1) → Bool) (i : Fin a) (j : Fin b) :
    (eightLayerEQDet ps s).eval i j =
      decide (∃ ℓ : Fin 8, ∀ m : Fin 5,
        ipBit (s ℓ m) (starLayerAliceId ps ℓ i) =
        ipBit (s ℓ m) (starLayerBobId ps ℓ j)) := by
  dsimp only [eightLayerEQDet]
  rw [aliceSendVec_eval]
  dsimp only [DetCommProtocol.eval]
  have hcond : (∃ ℓ : Fin 8, ∀ m : Fin 5,
      decide (ipBit (s (finProdFinEquiv.symm (finProdFinEquiv (ℓ, m))).1
        (finProdFinEquiv.symm (finProdFinEquiv (ℓ, m))).2)
        (starLayerAliceId ps (finProdFinEquiv.symm (finProdFinEquiv (ℓ, m))).1 i) = 1) =
      decide (ipBit (s ℓ m) (starLayerBobId ps ℓ j) = 1)) ↔
      (∃ ℓ : Fin 8, ∀ m : Fin 5,
        ipBit (s ℓ m) (starLayerAliceId ps ℓ i) =
        ipBit (s ℓ m) (starLayerBobId ps ℓ j)) := by
    constructor <;> rintro ⟨ℓ, hℓ⟩ <;> refine ⟨ℓ, fun m => ?_⟩
    · have hm := hℓ m
      rw [finProdFinEquiv.symm_apply_apply] at hm
      exact (zmod2_eq_iff_decide_eq_one _ _).mpr hm
    · rw [finProdFinEquiv.symm_apply_apply]
      exact (zmod2_eq_iff_decide_eq_one _ _).mp (hℓ m)
  have hite_id : ∀ b : Bool, (if b = true then true else false) = b := by decide
  rw [hite_id]
  by_cases h : ∃ ℓ : Fin 8, ∀ m : Fin 5,
      ipBit (s ℓ m) (starLayerAliceId ps ℓ i) =
      ipBit (s ℓ m) (starLayerBobId ps ℓ j)
  · rw [decide_eq_true (hcond.mpr h), decide_eq_true h]
  · rw [decide_eq_false (fun hc => h (hcond.mp hc)), decide_eq_false h]

/-- Public-coin `41`-bit randomized `RandProtocol` for a `4`-`StarPair` matrix. -/
def eightLayerEQRand {a b : Nat} (ps : Fin 4 → StarPair a b) :
    RandProtocol (Fin a) (Fin b) Bool where
  Seed := Fin 8 → Fin 5 → Fin (max a b + 1) → Bool
  run := eightLayerEQDet ps

/-- Worst-case cost of `eightLayerEQRand` is at most `41`. -/
theorem eightLayerEQRand_cost_le {a b : Nat} (ps : Fin 4 → StarPair a b) :
    (eightLayerEQRand ps).cost ≤ 41 := by
  dsimp only [RandProtocol.cost, eightLayerEQRand]
  exact Finset.sup_le fun s _ => eightLayerEQDet_ccCost_le ps s

/-- Error probability of `eightLayerEQRand` on any matrix `F` covered by `ps` is at most `1 / 3`
(in fact `0` on `1`-inputs and `≤ 1 / 4` on `0`-inputs). -/
theorem eightLayerEQRand_errLe {a b : Nat} (F : BoolMat a b) (ps : Fin 4 → StarPair a b)
    (hcov : ∀ i j, F i j = true ↔ ∃ t : Fin 4, (ps t).mat i j = true) :
    (eightLayerEQRand ps).ErrLe (fun i j v => v = F i j) (1 / 3) := by
  classical
  intro i j
  let B := max a b + 1
  let LayerMask := Fin 5 → Fin B → Bool
  let Seed := Fin 8 → LayerMask
  cases hFij : F i j
  · have hnone_t : ¬ ∃ t : Fin 4, (ps t).mat i j = true := by
      intro h; have := (hcov i j).mpr h; rw [hFij] at this; contradiction
    have hne_id : ∀ ℓ : Fin 8, starLayerAliceId ps ℓ i ≠ starLayerBobId ps ℓ j := by
      intro ℓ heq
      exact hnone_t ((starLayer_id_eq_iff ps i j).mp ⟨ℓ, heq⟩)
    have hlayer_card : ∀ ℓ : Fin 8,
        32 * (Finset.univ.filter fun s : Seed =>
          ∀ m : Fin 5, ipBit (s ℓ m) (starLayerAliceId ps ℓ i) =
            ipBit (s ℓ m) (starLayerBobId ps ℓ j)).card = Fintype.card Seed := by
      intro ℓ
      let A1 : Finset (Fin B → Bool) := ipAgree B (starLayerAliceId ps ℓ i) (starLayerBobId ps ℓ j)
      have hA1 : 2 * A1.card = 2 ^ B :=
        card_ipAgree (starLayerAliceId_lt ps ℓ i) (starLayerBobId_lt ps ℓ j) (hne_id ℓ)
      let A5 : Finset LayerMask := Fintype.piFinset fun _ : Fin 5 => A1
      have hA5 : A5.card = A1.card ^ 5 := by
        rw [Fintype.card_piFinset]; simp
      have h32_A5 : 32 * A5.card = Fintype.card LayerMask := by
        calc 32 * A5.card
            = 2 ^ 5 * A1.card ^ 5 := by rw [hA5]; norm_num
          _ = (2 * A1.card) ^ 5 := by rw [← mul_pow]
          _ = (2 ^ B) ^ 5 := by rw [hA1]
          _ = Fintype.card LayerMask := by
              simp [LayerMask, Fintype.card_bool, Fintype.card_fin]
      let S_ℓ : Finset Seed := Fintype.piFinset fun ℓ' : Fin 8 =>
        if ℓ' = ℓ then A5 else Finset.univ
      have hS_eq : (Finset.univ.filter fun s : Seed =>
          ∀ m : Fin 5, ipBit (s ℓ m) (starLayerAliceId ps ℓ i) =
            ipBit (s ℓ m) (starLayerBobId ps ℓ j)) = S_ℓ := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [S_ℓ]
        rw [Fintype.mem_piFinset]
        constructor
        · intro hs ℓ'
          by_cases hℓ' : ℓ' = ℓ
          · subst hℓ'
            simp only [↓reduceIte, A5]
            rw [Fintype.mem_piFinset]
            intro m
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs m⟩
          · simp [hℓ']
        · intro hs m
          have hℓ := hs ℓ
          simp only [↓reduceIte, A5] at hℓ
          rw [Fintype.mem_piFinset] at hℓ
          exact (Finset.mem_filter.mp (hℓ m)).2
      have hS_card : S_ℓ.card = A5.card * (Fintype.card LayerMask) ^ 7 := by
        dsimp only [S_ℓ]
        rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ℓ)]
        have hself : (if ℓ = ℓ then A5 else Finset.univ).card = A5.card := by simp
        have hrest : ∏ x ∈ Finset.univ.erase ℓ,
            (if x = ℓ then A5 else Finset.univ).card =
            (Fintype.card LayerMask) ^ 7 := by
          have hpt : ∀ x ∈ Finset.univ.erase ℓ,
              (if x = ℓ then A5 else Finset.univ).card = Fintype.card LayerMask := by
            intro x hx
            have hne := Finset.ne_of_mem_erase hx
            simp [hne]
          rw [Finset.prod_congr rfl hpt, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ ℓ),
            Finset.card_univ, Fintype.card_fin]
        rw [hself, hrest]
      calc 32 * (Finset.univ.filter fun s : Seed =>
            ∀ m : Fin 5, ipBit (s ℓ m) (starLayerAliceId ps ℓ i) =
              ipBit (s ℓ m) (starLayerBobId ps ℓ j)).card
          = 32 * S_ℓ.card := by rw [hS_eq]
        _ = (32 * A5.card) * (Fintype.card LayerMask) ^ 7 := by rw [hS_card]; ring
        _ = Fintype.card LayerMask * (Fintype.card LayerMask) ^ 7 := by rw [h32_A5]
        _ = (Fintype.card LayerMask) ^ 8 := by ring
        _ = Fintype.card Seed := by simp [Seed, Fintype.card_fin]
    have hcount_le : (eightLayerEQRand ps).count (fun o => ¬ o = false) i j ≤
        (Finset.univ.biUnion fun ℓ : Fin 8 => Finset.univ.filter fun s : Seed =>
          ∀ m : Fin 5, ipBit (s ℓ m) (starLayerAliceId ps ℓ i) =
            ipBit (s ℓ m) (starLayerBobId ps ℓ j)).card := by
      dsimp only [RandProtocol.count, eightLayerEQRand]
      let U := Finset.univ.biUnion fun ℓ : Fin 8 => Finset.univ.filter fun s : Seed =>
        ∀ m : Fin 5, ipBit (s ℓ m) (starLayerAliceId ps ℓ i) =
          ipBit (s ℓ m) (starLayerBobId ps ℓ j)
      refine le_trans (Finset.sum_le_sum (g := fun s : Seed => if s ∈ U then (1 : Nat) else 0)
        fun s _ => ?_) ?_
      · by_cases hne : ¬ (eightLayerEQDet ps s).eval i j = false
        · have hne' := hne
          rw [eightLayerEQDet_eval] at hne'
          have hex : ∃ ℓ : Fin 8, ∀ m : Fin 5, ipBit (s ℓ m) (starLayerAliceId ps ℓ i) =
              ipBit (s ℓ m) (starLayerBobId ps ℓ j) := by
            by_contra hc; exact hne' (decide_eq_false hc)
          obtain ⟨ℓ, hℓ⟩ := hex
          have hsU : s ∈ U := Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ,
            Finset.mem_filter.mpr ⟨Finset.mem_univ s, hℓ⟩⟩
          simp [hne, hsU]
        · simp [hne]
      · simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
        exact le_rfl
    have hnat_bound : 32 * (eightLayerEQRand ps).count (fun o => ¬ o = false) i j ≤
        8 * Fintype.card Seed := by
      calc 32 * (eightLayerEQRand ps).count (fun o => ¬ o = false) i j
          ≤ 32 * ∑ ℓ : Fin 8, (Finset.univ.filter fun s : Seed =>
              ∀ m : Fin 5, ipBit (s ℓ m) (starLayerAliceId ps ℓ i) =
                ipBit (s ℓ m) (starLayerBobId ps ℓ j)).card :=
            Nat.mul_le_mul_left 32 (hcount_le.trans Finset.card_biUnion_le)
        _ = ∑ ℓ : Fin 8, 32 * (Finset.univ.filter fun s : Seed =>
              ∀ m : Fin 5, ipBit (s ℓ m) (starLayerAliceId ps ℓ i) =
                ipBit (s ℓ m) (starLayerBobId ps ℓ j)).card := Finset.mul_sum _ _ _
        _ = ∑ _ℓ : Fin 8, Fintype.card Seed := Finset.sum_congr rfl fun ℓ _ => hlayer_card ℓ
        _ = 8 * Fintype.card Seed := by simp [Finset.sum_const]
    have hnat3 : 3 * (eightLayerEQRand ps).count (fun o => ¬ o = false) i j ≤ Fintype.card Seed := by
      omega
    have hreal : (3 : ℝ) * ((eightLayerEQRand ps).count (fun o => ¬ o = false) i j : ℝ) ≤
        Fintype.card Seed := by exact_mod_cast hnat3
    have hcnt_eq : (eightLayerEQRand ps).count (fun o => ¬ (fun i j v => v = F i j) i j o) i j =
        (eightLayerEQRand ps).count (fun o => ¬ o = false) i j := by
      simp [hFij]
    rw [hcnt_eq]
    change ((eightLayerEQRand ps).count (fun o => ¬ o = false) i j : ℝ) ≤
      1 / 3 * Fintype.card Seed
    linarith
  · have hex_t : ∃ t : Fin 4, (ps t).mat i j = true := (hcov i j).mp hFij
    obtain ⟨ℓ₀, hℓ₀⟩ := (starLayer_id_eq_iff ps i j).mpr hex_t
    have hzero : (eightLayerEQRand ps).count (fun o => ¬ o = true) i j = 0 := by
      dsimp only [RandProtocol.count, eightLayerEQRand]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [eightLayerEQDet_eval]
      have hagree : ∃ ℓ : Fin 8, ∀ m : Fin 5, ipBit (s ℓ m) (starLayerAliceId ps ℓ i) =
          ipBit (s ℓ m) (starLayerBobId ps ℓ j) := ⟨ℓ₀, fun _ => by rw [hℓ₀]⟩
      simp [hagree]
    have hcnt_eq : (eightLayerEQRand ps).count (fun o => ¬ (fun i j v => v = F i j) i j o) i j =
        (eightLayerEQRand ps).count (fun o => ¬ o = true) i j := by
      simp [hFij]
    rw [hcnt_eq, hzero]
    simp only [Nat.cast_zero]
    positivity

/-- **Constant-Cost Protocol for `4`-Forest Unions (`fourForests_hasRandCCCost_41`):**
Every matrix covered by `4` `StarPair` forests admits a `41`-bit randomized protocol with error
`≤ 1 / 3` (`HasRandCCCost F (1 / 3) 41` and `randCCThird F ≤ 41`). -/
theorem fourForests_hasRandCCCost_41 {a b : Nat} (F : BoolMat a b) (ps : Fin 4 → StarPair a b)
    (hcov : ∀ i j, F i j = true ↔ ∃ t : Fin 4, (ps t).mat i j = true) :
    HasRandCCCost F (1 / 3) 41 ∧ randCCThird F ≤ 41 := by
  classical
  let P := randProtocolToRandComm (eightLayerEQRand ps)
  have hspec := randProtocolToRandComm_spec (eightLayerEQRand ps)
    (fun i j v => v = F i j) (eightLayerEQRand_errLe F ps hcov)
  have hhas : HasRandCCCost F (1 / 3) 41 := by
    refine ⟨P, hspec.1.trans (eightLayerEQRand_cost_le ps), fun i j => ?_⟩
    have hrel := hspec.2 i j
    dsimp only [PNP.RandomizedQueryAndCommCore.RandCommProtocol.fnErrProb,
      PNP.RandomizedQueryAndCommCore.RandCommProtocol.relErrProb] at hrel ⊢
    exact hrel
  exact ⟨hhas, randCC_le_of_has hhas⟩

/-- **Constant-Cost Protocol for Sparse-Peelable Matrices (`sparsePeelable_hasRandCCCost_41`):**
Every `IsSparsePeelable` matrix `F : BoolMat a b` satisfies `HasRandCCCost F (1 / 3) 41` and
`randCCThird F ≤ 41`. -/
theorem sparsePeelable_hasRandCCCost_41 {a b : Nat} (F : BoolMat a b)
    (hF : IsSparsePeelable F) :
    HasRandCCCost F (1 / 3) 41 ∧ randCCThird F ≤ 41 := by
  obtain ⟨ps, _, heq⟩ := sparsePeelable_to_fourForests F hF
  exact fourForests_hasRandCCCost_41 F ps heq

end PNP.HHH21FourForestEQProtocolCore
