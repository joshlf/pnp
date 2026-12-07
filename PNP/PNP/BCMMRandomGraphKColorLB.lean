/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PNP.ABSRWGeneratorLowerBounds
import PNP.BCMMSubcriticalColoringWidthLB

/-!
# Beame–Culberson–Mitchell–Moore High-Probability `2^{Ω(n)}` Random-Graph `k`-Coloring LBs

Formalizes the finite uniform probabilistic-method concentration and main theorem of Beame,
Culberson, Mitchell, and Moore (*Discrete Appl. Math.* 153(1–3):25–47, 2005) for random
`m = Δ · n`-edge graphs (`EdgeSeq n m := Fin m → DistinctPair n`) and every `k ≥ 3`:

1. **Finite Uniform Random Graph Space `EdgeSeq n m` (`Section 1`):**
   - Models `m` independent uniform directed distinct vertex pairs `DistinctPair n` projected to
     an undirected `SimpleGraphSpec n` (`E.toGraph`) with exact cardinality
     `Fintype.card (EdgeSeq n m) = (n * (n - 1)) ^ m` and `edgeCount E.toGraph ≤ m`.

2. **First-Moment Non-`k`-Colorability Threshold Above `Δ ≥ k ln k` (`Section 2`):**
   - Proves the integer Cauchy–Schwarz bichromatic-pair bound
     `k * (bichromPairs n k χ).card ≤ (k - 1) * n ^ 2` for every coloring `χ : Fin n → Fin k`.
   - Proves `kcolor_unsat_base_lt`: for `2 ≤ k` and `(k : ℝ) * Real.log (k : ℝ) ≤ (Δ : ℝ)`
     (corresponding to average degree `c = 2 * Δ ≥ 2 * k * ln k`, covering `k = 3, Δ ≥ 4` and
     `k = 2, Δ ≥ 2`), `k * (k - 1) ^ Δ < k ^ Δ`.
   - Deduces exponential decay `2 ^ (- n / (k * (k - 1) ^ Δ))` (`random_graph_kcolor_unsat_exp_decay`)
     and explicit `O(1 / n)` failure bounds (`random_graph_kcolor_unsat_O_inv_n`) for the fraction
     of `k`-colorable graphs in `EdgeSeq n (Δ * n)`.

3. **Small-Subset `(5 / 4)`-Sparsity Concentration (`Section 3`):**
   - Proves exact finite slice counting for `badDenseGraphs n m r` (graphs containing a subset `U`
     of size `1 ≤ |U| ≤ r` with `5 * |U| < 4 * |E(G[U])|`).
   - Proves `badDenseGraphs_card_linear_O_inv_n`: at linear radius `r = graphLinRadius Δ n =
     n / (2 * (27 * Δ ^ 2) ^ 4)`, the failure fraction is at most `graphBadConst Δ / n`
     (`O(1 / n)`), so outside an `O(1 / n)` event every random graph satisfies
     `IsSubcriticalEdgeSparse E.toGraph (graphLinRadius Δ n) 5 4` (hence `k`-degeneracy and
     subcritical `k`-colorability for every `k ≥ 3`).

4. **Main BCMM Random-Graph Theorem & Sharp `k = 2` vs. `k = 3` Phase Transition (`Section 4`):**
   - Proves `bcmm_random_graph_kcolor_exp_dagRes_lb` and its `k = 3, Δ ≥ 4` specialization
     `bcmm_random_graph_3color_exp_dagRes_lb`: outside an `O(1 / n)` bad event, every
     `E ∈ goodRandomKColorGraphs n k Δ` is simultaneously non-`k`-colorable and forces `Ω(n)`
     Resolution width, `2 ^ Ω(n)` `DAGRes` size (on both `kColorCNF` and `kColorFuncCNF`), and
     `2 ^ Ω(n)` `TreeRes` size.
   - Lifts to `2 ^ Ω(n)` `CDCL + Restarts` size (`bcmm_random_graph_cdcl_exp_lb_of_family`) and
     proves the sharp random-graph `k = 2` (width-`2`, `O(n)` `DAGRes`) vs. `k = 3` (`Ω(n)` width,
     `2 ^ Ω(n)` `DAGRes`/`TreeRes`/`CDCL`) phase transition on the exact same `EdgeSeq n (Δ * n)`
     space (`random_graph_2color_vs_3color_phase_transition`).

## References

- Paul Beame, Joseph C. Culberson, David G. Mitchell, and Cristopher Moore (2005),
  *"The Resolution Complexity of Random Graph `k`-Colorability"*, *Discrete Applied Mathematics*
  153(1–3):25–47 (`doi:10.1016/j.dam.2005.05.004`).
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short proofs are narrow — resolution made simple"*,
  *J. ACM* 48(2):149–169 (`doi:10.1145/375827.375835`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BCMMRandomGraphKColorLB

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.BCMMSubcriticalColoringWidthLB
open PNP.ABSRWGenerator (succ_pow_le_three_mul_pow)
open PNP.CDCLAssertingLearningCore (CDCLRefutation)

/-! ## Section 1: Finite Uniform Random Graph Space `EdgeSeq n m` -/

/-- Ordered pair of distinct vertices in `Fin n`. -/
abbrev DistinctPair (n : Nat) := { p : Fin n × Fin n // p.1 ≠ p.2 }

/-- Exact cardinality of `DistinctPair n`: `n * (n - 1)`. -/
theorem card_distinctPair (n : Nat) : Fintype.card (DistinctPair n) = n * (n - 1) := by
  classical
  have hcompl := Fintype.card_subtype_compl (fun p : Fin n × Fin n => p.1 = p.2)
  have hdiag : Fintype.card { p : Fin n × Fin n // p.1 = p.2 } = n := by
    have heq : Fintype.card { p : Fin n × Fin n // p.1 = p.2 } = Fintype.card (Fin n) := by
      refine Fintype.card_congr
        { toFun := fun p => p.val.1
          invFun := fun v => ⟨(v, v), rfl⟩
          left_inv := fun ⟨⟨u, v⟩, h⟩ => by
            dsimp only at h
            subst h
            rfl
          right_inv := fun _ => rfl }
    simpa [Fintype.card_fin] using heq
  have htot : Fintype.card (Fin n × Fin n) = n * n := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hsub : n * n - n = n * (n - 1) := by
    cases n with
    | zero => simp
    | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [Nat.mul_succ]
        omega
  have hcompl' : Fintype.card (DistinctPair n) =
      Fintype.card (Fin n × Fin n) - Fintype.card { p : Fin n × Fin n // p.1 = p.2 } := by
    simp only [DistinctPair, ne_eq]
    exact hcompl
  rw [hcompl', htot, hdiag, hsub]

/-- Finite uniform probability space of `m` independently sampled ordered distinct vertex pairs
on `n` vertices. -/
abbrev EdgeSeq (n m : Nat) := Fin m → DistinctPair n

/-- Exact cardinality of `EdgeSeq n m`: `(n * (n - 1)) ^ m`. -/
theorem card_edgeSeq (n m : Nat) :
    Fintype.card (EdgeSeq n m) = (n * (n - 1)) ^ m := by
  rw [Fintype.card_fun, card_distinctPair, Fintype.card_fin]

/-- Undirected simple graph obtained by taking the union of all edges in `E : EdgeSeq n m`. -/
def EdgeSeq.toGraph {n m : Nat} (E : EdgeSeq n m) : SimpleGraphSpec n where
  adj := fun u v => decide (∃ i : Fin m,
    ((E i).val.1 = u ∧ (E i).val.2 = v) ∨ ((E i).val.1 = v ∧ (E i).val.2 = u))
  symm := fun u v => by
    simp only [decide_eq_decide]
    constructor
    · rintro ⟨i, h | h⟩
      · exact ⟨i, Or.inr h⟩
      · exact ⟨i, Or.inl h⟩
    · rintro ⟨i, h | h⟩
      · exact ⟨i, Or.inr h⟩
      · exact ⟨i, Or.inl h⟩
  irrefl := fun u => by
    simp only [decide_eq_false_iff_not]
    rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact (E i).property (h1.trans h2.symm)
    · exact (E i).property (h1.trans h2.symm)

/-- Adjacency characterization for `E.toGraph`. -/
theorem EdgeSeq.toGraph_adj_iff {n m : Nat} (E : EdgeSeq n m) (u v : Fin n) :
    E.toGraph.adj u v = true ↔
      ∃ i : Fin m, ((E i).val.1 = u ∧ (E i).val.2 = v) ∨ ((E i).val.1 = v ∧ (E i).val.2 = u) := by
  simp [EdgeSeq.toGraph]

/-- Every `E : EdgeSeq n m` has at most `m` undirected edges in `E.toGraph`. -/
theorem edgeCount_toGraph_le {n m : Nat} (E : EdgeSeq n m) :
    edgeCount E.toGraph ≤ m := by
  classical
  let Eset : Finset (Fin n × Fin n) := (orderedEdges E.toGraph).toFinset
  have hcard_eq : Eset.card = edgeCount E.toGraph :=
    List.toFinset_card_of_nodup (nodup_orderedEdges E.toGraph)
  have hex : ∀ p : Fin n × Fin n, p ∈ Eset →
      ∃ i : Fin m, ((E i).val.1 = p.1 ∧ (E i).val.2 = p.2) ∨
        ((E i).val.1 = p.2 ∧ (E i).val.2 = p.1) := by
    intro ⟨u, v⟩ hp
    rw [List.mem_toFinset, mem_orderedEdges_iff] at hp
    exact (E.toGraph_adj_iff u v).mp hp.2
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hzero : Eset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨i, _⟩ := hex p hp
      exact Fin.elim0 i
    rw [← hcard_eq, hzero, Finset.card_empty]
  · let f : Fin n × Fin n → Fin m := fun p =>
      if h : p ∈ Eset then Classical.choose (hex p h) else ⟨0, hm_pos⟩
    have hf_inj : Set.InjOn f Eset := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' : p₁ ∈ Eset := Finset.mem_coe.mp hp₁
      have hp₂' : p₂ ∈ Eset := Finset.mem_coe.mp hp₂
      have h1 := Classical.choose_spec (hex p₁ hp₁')
      have h2 := Classical.choose_spec (hex p₂ hp₂')
      have hf1 : f p₁ = Classical.choose (hex p₁ hp₁') := by simp [f, hp₁']
      have hf2 : f p₂ = Classical.choose (hex p₂ hp₂') := by simp [f, hp₂']
      rw [hf1, hf2] at heq
      rw [heq] at h1
      have hlt1 : p₁.1.val < p₁.2.val := ((mem_orderedEdges_iff E.toGraph p₁.1 p₁.2).mp
        (List.mem_toFinset.mp hp₁')).1
      have hlt2 : p₂.1.val < p₂.2.val := ((mem_orderedEdges_iff E.toGraph p₂.1 p₂.2).mp
        (List.mem_toFinset.mp hp₂')).1
      rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · exact Prod.ext (a1.symm.trans a2) (b1.symm.trans b2)
      · exfalso
        have e1 : p₁.1 = p₂.2 := a1.symm.trans a2
        have e2 : p₁.2 = p₂.1 := b1.symm.trans b2
        rw [e1, e2] at hlt1
        omega
      · exfalso
        have e1 : p₁.2 = p₂.1 := a1.symm.trans a2
        have e2 : p₁.1 = p₂.2 := b1.symm.trans b2
        rw [e1, e2] at hlt1
        omega
      · exact Prod.ext (b1.symm.trans b2) (a1.symm.trans a2)
    calc edgeCount E.toGraph
        = Eset.card := hcard_eq.symm
      _ = (Eset.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := by rw [Finset.card_univ, Fintype.card_fin]

/-! ## Section 2: First-Moment Non-`k`-Colorability Threshold Above `Δ ≥ k ln k` -/

/-- Event of `m`-edge random graphs `E : EdgeSeq n m` whose simple graph `E.toGraph` is
`k`-colorable. -/
noncomputable def kColorableGraphs (n k m : Nat) : Finset (EdgeSeq n m) := by
  classical
  exact (Finset.univ : Finset (EdgeSeq n m)).filter fun E => IsKColorable E.toGraph k

/-- Set of distinct vertex pairs colored with distinct colors under `χ : Fin n → Fin k`. -/
def bichromPairs (n k : Nat) (χ : Fin n → Fin k) : Finset (DistinctPair n) :=
  (Finset.univ : Finset (DistinctPair n)).filter fun p => χ p.val.1 ≠ χ p.val.2

/-- Exact characterization of when `χ` is a proper `k`-coloring of `E.toGraph`. -/
theorem isProperKColoring_toGraph_iff {n k m : Nat} (E : EdgeSeq n m) (χ : Fin n → Fin k) :
    IsProperKColoring E.toGraph k χ ↔ ∀ i : Fin m, χ (E i).val.1 ≠ χ (E i).val.2 := by
  constructor
  · intro h i
    have hadj : E.toGraph.adj (E i).val.1 (E i).val.2 = true :=
      (E.toGraph_adj_iff _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    exact h _ _ hadj
  · intro h u v hadj
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (E.toGraph_adj_iff u v).mp hadj
    · exact h i
    · exact (h i).symm

/-- Integer Cauchy–Schwarz bound on the number of bichromatic vertex pairs under any `k`-coloring
`χ : Fin n → Fin k`: `k * (bichromPairs n k χ).card ≤ (k - 1) * n ^ 2`. -/
theorem k_mul_bichromPairs_card_le (n k : Nat) (χ : Fin n → Fin k) :
    k * (bichromPairs n k χ).card ≤ (k - 1) * n ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  let mono : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter fun p => χ p.1 = χ p.2
  let bich : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter fun p => χ p.1 ≠ χ p.2
  have hbich_eq : (bichromPairs n k χ).card = bich.card := by
    refine Finset.card_bij (fun p _ => p.val) ?_ ?_ ?_
    · intro p hp
      simp only [bichromPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [bich, hp]
    · intro p₁ _ p₂ _ h
      exact Subtype.ext h
    · intro p hp
      simp only [bich, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hne : p.1 ≠ p.2 := fun h => hp (congrArg χ h)
      refine ⟨⟨p, hne⟩, ?_, rfl⟩
      simp [bichromPairs, hp]
  have hpart : bich.card + mono.card = n ^ 2 := by
    have hdisj : Disjoint bich mono := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [bich, mono, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact hp1 hp2
    have hunion : bich ∪ mono = Finset.univ := by
      ext p
      simp only [bich, mono, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact ne_or_eq (χ p.1) (χ p.2)
    have htot : (Finset.univ : Finset (Fin n × Fin n)).card = n ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, htot]
  let cls : Fin k → Finset (Fin n) := fun c => (Finset.univ : Finset (Fin n)).filter fun v => χ v = c
  have hsum_cls : ∑ c : Fin k, (cls c).card = n := by
    have hbi : (Finset.univ : Finset (Fin n)) = (Finset.univ : Finset (Fin k)).biUnion cls := by
      ext v
      simp [cls]
    have hcard := congrArg Finset.card hbi
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at hcard
    · exact hcard.symm
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hne (hv1.symm.trans hv2)
  have hmono_eq : mono.card = ∑ c : Fin k, (cls c).card ^ 2 := by
    have hbi : mono = (Finset.univ : Finset (Fin k)).biUnion (fun c => cls c ×ˢ cls c) := by
      ext ⟨u, v⟩
      simp only [mono, cls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product]
      constructor
      · intro h; exact ⟨χ u, rfl, h.symm⟩
      · rintro ⟨c, hu, hv⟩; exact hu.trans hv.symm
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.card_product, sq]
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ h1 h2
      simp only [cls, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  have hcs : n ^ 2 ≤ k * mono.card := by
    have hcs_int : ((∑ c : Fin k, ((cls c).card : ℤ)) ^ 2) ≤
        (k : ℤ) * ∑ c : Fin k, ((cls c).card : ℤ) ^ 2 := by
      have hnonneg : (0 : ℤ) ≤ ∑ c₁ : Fin k, ∑ c₂ : Fin k,
          (((cls c₁).card : ℤ) - ((cls c₂).card : ℤ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexpand : ∑ c₁ : Fin k, ∑ c₂ : Fin k,
            (((cls c₁).card : ℤ) - ((cls c₂).card : ℤ)) ^ 2 =
          2 * ((k : ℤ) * ∑ c : Fin k, ((cls c).card : ℤ) ^ 2) -
          2 * (∑ c : Fin k, ((cls c).card : ℤ)) ^ 2 := by
        have h1 : ∀ c₁ : Fin k, ∑ c₂ : Fin k, (((cls c₁).card : ℤ) - ((cls c₂).card : ℤ)) ^ 2 =
            (k : ℤ) * ((cls c₁).card : ℤ) ^ 2 -
            2 * ((cls c₁).card : ℤ) * (∑ c₂ : Fin k, ((cls c₂).card : ℤ)) +
            ∑ c₂ : Fin k, ((cls c₂).card : ℤ) ^ 2 := by
          intro c₁
          have hsub : ∀ c₂ : Fin k, (((cls c₁).card : ℤ) - ((cls c₂).card : ℤ)) ^ 2 =
              ((cls c₁).card : ℤ) ^ 2 - 2 * ((cls c₁).card : ℤ) * ((cls c₂).card : ℤ) +
              ((cls c₂).card : ℤ) ^ 2 := fun _ => by ring
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        have h2s : (∑ x : Fin k, 2 * ((cls x).card : ℤ)) = 2 * (∑ x : Fin k, ((cls x).card : ℤ)) :=
          (Finset.mul_sum Finset.univ (fun x : Fin k => ((cls x).card : ℤ)) 2).symm
        rw [h2s]
        ring
      linarith
    have hcs' : (∑ c : Fin k, (cls c).card) ^ 2 ≤ k * ∑ c : Fin k, (cls c).card ^ 2 := by
      exact_mod_cast hcs_int
    calc n ^ 2 = (∑ c : Fin k, (cls c).card) ^ 2 := by rw [hsum_cls]
      _ ≤ k * ∑ c : Fin k, (cls c).card ^ 2 := hcs'
      _ = k * mono.card := by rw [hmono_eq]
  rw [hbich_eq]
  have hmul : k * bich.card + k * mono.card = k * n ^ 2 := by
    rw [← Nat.mul_add, hpart]
  have hsub : (k - 1) * n ^ 2 = k * n ^ 2 - n ^ 2 := by
    rw [Nat.sub_mul, Nat.one_mul]
  have hkn : n ^ 2 ≤ k * n ^ 2 := by
    calc n ^ 2 = 1 * n ^ 2 := (Nat.one_mul _).symm
      _ ≤ k * n ^ 2 := Nat.mul_le_mul_right _ hk_pos
  omega

open Classical in
/-- Exact count of `E : EdgeSeq n m` for which a fixed coloring `χ` is proper:
`(bichromPairs n k χ).card ^ m`. -/
theorem card_edgeSeq_proper_eq (n k m : Nat) (χ : Fin n → Fin k) :
    ((Finset.univ : Finset (EdgeSeq n m)).filter
      fun E => IsProperKColoring (EdgeSeq.toGraph E) k χ).card = (bichromPairs n k χ).card ^ m := by
  have hfilt : (Finset.univ : Finset (EdgeSeq n m)).filter
      (fun E => IsProperKColoring (EdgeSeq.toGraph E) k χ) =
      (Fintype.piFinset fun _ : Fin m => bichromPairs n k χ) := by
    ext E
    simp [Fintype.mem_piFinset, isProperKColoring_toGraph_iff, bichromPairs]
  rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- First-moment upper bound on the number of `k`-colorable `m`-edge graphs in `EdgeSeq n m`:
`(kColorableGraphs n k m).card * k ^ m ≤ k ^ n * ((k - 1) * n ^ 2) ^ m`. -/
theorem kColorableGraphs_card_mul_pow_le (n k m : Nat) :
    (kColorableGraphs n k m).card * k ^ m ≤ k ^ n * ((k - 1) * n ^ 2) ^ m := by
  classical
  have hunion : kColorableGraphs n k m =
      (Finset.univ : Finset (Fin n → Fin k)).biUnion
        (fun χ => (Finset.univ : Finset (EdgeSeq n m)).filter
          fun E => IsProperKColoring (EdgeSeq.toGraph E) k χ) := by
    ext E
    dsimp only [kColorableGraphs]
    rw [Finset.mem_filter, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, IsKColorable]
  rw [hunion]
  have hbi := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin n → Fin k)))
    (t := fun χ => (Finset.univ : Finset (EdgeSeq n m)).filter
      fun E => IsProperKColoring E.toGraph k χ)
  calc ((Finset.univ : Finset (Fin n → Fin k)).biUnion _).card * k ^ m
      ≤ (∑ χ : Fin n → Fin k,
          ((Finset.univ : Finset (EdgeSeq n m)).filter
            fun E => IsProperKColoring E.toGraph k χ).card) * k ^ m :=
        Nat.mul_le_mul_right _ hbi
    _ = ∑ χ : Fin n → Fin k, ((bichromPairs n k χ).card ^ m * k ^ m) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [card_edgeSeq_proper_eq]
    _ ≤ ∑ _χ : Fin n → Fin k, ((k - 1) * n ^ 2) ^ m := by
        refine Finset.sum_le_sum fun χ _ => ?_
        rw [← Nat.mul_pow, Nat.mul_comm (bichromPairs n k χ).card k]
        exact Nat.pow_le_pow_left (k_mul_bichromPairs_card_le n k χ) m
    _ = k ^ n * ((k - 1) * n ^ 2) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]

/-- Exact finite-`Nat` threshold inequality above `Δ ≥ k ln k`:
whenever `2 ≤ k` and `(k : ℝ) * Real.log (k : ℝ) ≤ (Δ : ℝ)`, `k * (k - 1) ^ Δ < k ^ Δ`. -/
theorem kcolor_unsat_base_lt {k Δ : Nat} (hk : 2 ≤ k)
    (hΔ : (k : ℝ) * Real.log (k : ℝ) ≤ (Δ : ℝ)) :
    k * (k - 1) ^ Δ < k ^ Δ := by
  have hk_pos_R : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_gt1_R : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hlogk_pos : (0 : ℝ) < Real.log (k : ℝ) := Real.log_pos hk_gt1_R
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (mul_pos hk_pos_R hlogk_pos) hΔ
  have hΔ_pos : 0 < Δ := by
    by_contra h0
    have : Δ = 0 := by omega
    subst this
    norm_num at hΔ_pos_R
  have hexp_lt : (1 : ℝ) - 1 / (k : ℝ) < Real.exp (- (1 / (k : ℝ))) := by
    have hne : (- (1 / (k : ℝ))) ≠ 0 := neg_ne_zero.mpr (by positivity)
    have h := Real.add_one_lt_exp hne
    linarith
  have hbase_nn : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
    have hle : 1 / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos_R]
      exact le_of_lt hk_gt1_R
    linarith
  have hpow_lt : (1 - 1 / (k : ℝ)) ^ Δ < (Real.exp (- (1 / (k : ℝ)))) ^ Δ :=
    pow_lt_pow_left₀ hexp_lt hbase_nn hΔ_pos.ne'
  have hexp_eq : (Real.exp (- (1 / (k : ℝ)))) ^ Δ = Real.exp (- ((Δ : ℝ) / (k : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hlogk_le : Real.log (k : ℝ) ≤ (Δ : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos_R]
    linarith
  have hexp_le_inv : Real.exp (- ((Δ : ℝ) / (k : ℝ))) ≤ 1 / (k : ℝ) := by
    calc Real.exp (- ((Δ : ℝ) / (k : ℝ)))
        ≤ Real.exp (- Real.log (k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (k : ℝ)))⁻¹ := Real.exp_neg _
      _ = ((k : ℝ))⁻¹ := by rw [Real.exp_log hk_pos_R]
      _ = 1 / (k : ℝ) := one_div (k : ℝ) |>.symm
  have h1 : (1 - 1 / (k : ℝ)) = ((k - 1 : Nat) : ℝ) / (k : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    field_simp [hk_pos_R.ne']
  have hfrac_lt : ((k - 1 : Nat) : ℝ) ^ Δ / (k : ℝ) ^ Δ < 1 / (k : ℝ) := by
    rw [h1, div_pow] at hpow_lt
    exact lt_of_lt_of_le (by rw [← hexp_eq]; exact hpow_lt) hexp_le_inv
  have hmul_R : ((k : ℝ) * ((k - 1 : Nat) : ℝ) ^ Δ) < (k : ℝ) ^ Δ := by
    have hkpow_pos : (0 : ℝ) < (k : ℝ) ^ Δ := pow_pos hk_pos_R Δ
    have hlt' := (div_lt_div_iff₀ hkpow_pos hk_pos_R).mp hfrac_lt
    linarith
  exact_mod_cast hmul_R

/-- Unsatisfiability exponential-decay base `k * (k - 1) ^ Δ`. -/
def kColorUnsatBase (k Δ : Nat) : Nat :=
  k * (k - 1) ^ Δ

/-- Explicit `O(1 / n)` non-`k`-colorability failure constant. -/
def kColorUnsatBadConst (k Δ : Nat) : Nat :=
  6 ^ Δ * (2 * kColorUnsatBase k Δ) + 2

private theorem nat_pow_self_le_six_mul_pred_pow {n : Nat} (hn : 2 ≤ n) :
    n ^ n ≤ 6 * (n - 1) ^ n := by
  set a : Nat := n - 1
  have ha1 : 1 ≤ a := by omega
  have hn_eq : n = a + 1 := by omega
  rw [hn_eq]
  have h3 := succ_pow_le_three_mul_pow a ha1
  calc (a + 1) ^ (a + 1)
      = (a + 1) * (a + 1) ^ a := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ (2 * a) * (3 * a ^ a) := Nat.mul_le_mul (by omega) h3
    _ = 6 * (a * a ^ a) := by ring
    _ = 6 * a ^ (a + 1) := by rw [Nat.pow_succ, Nat.mul_comm a (a ^ a)]

private theorem two_mul_pow_self_le_succ_pow_local {a : Nat} (ha : 1 ≤ a) :
    2 * a ^ a ≤ (a + 1) ^ a := by
  have hbin : ∀ M : Nat, 1 ≤ M → a ^ M + M * a ^ (M - 1) ≤ (a + 1) ^ M := by
    intro M
    induction M with
    | zero => intro h; omega
    | succ M ih =>
        intro _
        cases M with
        | zero => simp [Nat.add_comm]
        | succ M' =>
            have ih' := ih (Nat.succ_pos M')
            have hexp : a ^ (M' + 2) + (M' + 2) * a ^ (M' + 1) ≤
                (a ^ (M' + 1) + (M' + 1) * a ^ M') * (a + 1) := by
              have hid : (a ^ (M' + 1) + (M' + 1) * a ^ M') * (a + 1) =
                  a ^ (M' + 2) + (M' + 2) * a ^ (M' + 1) + (M' + 1) * a ^ M' := by
                rw [Nat.pow_succ _ (M' + 1), Nat.pow_succ _ M']
                ring
              omega
            exact le_trans hexp (by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right (a + 1) ih')
  have hge := hbin a ha
  have hapow : a * a ^ (a - 1) = a ^ a := by
    have hsplit : a ^ a = a ^ (a - 1 + 1) := by rw [Nat.sub_add_cancel ha]
    rw [hsplit, Nat.pow_succ, Nat.mul_comm]
  omega

/-- **Exponential Non-`k`-Colorability Decay (`random_graph_kcolor_unsat_exp_decay`):**
for `2 ≤ k`, `2 ≤ n`, and `(k : ℝ) * Real.log (k : ℝ) ≤ (Δ : ℝ)`, the fraction of `k`-colorable
graphs in `EdgeSeq n (Δ * n)` decays exponentially as `6 ^ Δ * 2 ^ (- (n / (k * (k - 1) ^ Δ)))`. -/
theorem random_graph_kcolor_unsat_exp_decay {n k Δ : Nat} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hΔ : (k : ℝ) * Real.log (k : ℝ) ≤ (Δ : ℝ)) :
    (kColorableGraphs n k (Δ * n)).card * 2 ^ (n / kColorUnsatBase k Δ) ≤
      6 ^ Δ * Fintype.card (EdgeSeq n (Δ * n)) := by
  set B : Nat := kColorUnsatBase k Δ
  have hB_lt : B < k ^ Δ := kcolor_unsat_base_lt hk hΔ
  have hB1 : 1 ≤ B := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hraw := kColorableGraphs_card_mul_pow_le n k (Δ * n)
  have hn6 : n ^ (Δ * n) ≤ 6 ^ Δ * (n - 1) ^ (Δ * n) := by
    calc n ^ (Δ * n)
        = (n ^ n) ^ Δ := by rw [Nat.mul_comm Δ n, Nat.pow_mul]
      _ ≤ (6 * (n - 1) ^ n) ^ Δ := Nat.pow_le_pow_left (nat_pow_self_le_six_mul_pred_pow hn) Δ
      _ = 6 ^ Δ * ((n - 1) ^ n) ^ Δ := Nat.mul_pow _ _ _
      _ = 6 ^ Δ * (n - 1) ^ (Δ * n) := by rw [← Nat.pow_mul, Nat.mul_comm n Δ]
  have hN0_eq : Fintype.card (EdgeSeq n (Δ * n)) = n ^ (Δ * n) * (n - 1) ^ (Δ * n) := by
    rw [card_edgeSeq, Nat.mul_pow]
  have hRHS_le : k ^ n * ((k - 1) * n ^ 2) ^ (Δ * n) ≤
      6 ^ Δ * B ^ n * Fintype.card (EdgeSeq n (Δ * n)) := by
    have hpow_id : ((k - 1) * n ^ 2) ^ (Δ * n) =
        ((k - 1) ^ Δ) ^ n * n ^ (Δ * n) * n ^ (Δ * n) := by
      rw [Nat.mul_pow, sq, Nat.mul_pow, Nat.pow_mul]
      ring
    rw [hpow_id, hN0_eq]
    calc k ^ n * (((k - 1) ^ Δ) ^ n * n ^ (Δ * n) * n ^ (Δ * n))
        = (k * (k - 1) ^ Δ) ^ n * (n ^ (Δ * n) * n ^ (Δ * n)) := by
            rw [Nat.mul_pow]; ring
      _ = B ^ n * (n ^ (Δ * n) * n ^ (Δ * n)) := rfl
      _ ≤ B ^ n * (n ^ (Δ * n) * (6 ^ Δ * (n - 1) ^ (Δ * n))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn6)
      _ = 6 ^ Δ * B ^ n * (n ^ (Δ * n) * (n - 1) ^ (Δ * n)) := by ring
  have hbase_step : (kColorableGraphs n k (Δ * n)).card * (k ^ Δ) ^ n ≤
      6 ^ Δ * B ^ n * Fintype.card (EdgeSeq n (Δ * n)) := by
    have hpow_k : (k ^ Δ) ^ n = k ^ (Δ * n) := (Nat.pow_mul k Δ n).symm
    rw [hpow_k]
    exact le_trans hraw hRHS_le
  -- Now prove `2 ^ (n / B) * B ^ n ≤ (k ^ Δ) ^ n`.
  have h2B : 2 * B ^ B ≤ (k ^ Δ) ^ B := by
    calc 2 * B ^ B ≤ (B + 1) ^ B := two_mul_pow_self_le_succ_pow_local hB1
      _ ≤ (k ^ Δ) ^ B := Nat.pow_le_pow_left (by omega) B
  set q : Nat := n / B
  have hqB_le : q * B ≤ n := by rw [Nat.mul_comm]; exact Nat.mul_div_le n B
  have hB_le_kD : B ≤ k ^ Δ := le_of_lt hB_lt
  have hpow_ratio : 2 ^ q * B ^ n ≤ (k ^ Δ) ^ n := by
    have hsplit_B : B ^ n = B ^ (q * B) * B ^ (n - q * B) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hqB_le]
    have hsplit_K : (k ^ Δ) ^ n = (k ^ Δ) ^ (q * B) * (k ^ Δ) ^ (n - q * B) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hqB_le]
    rw [hsplit_B, hsplit_K]
    have hpart1 : 2 ^ q * B ^ (q * B) ≤ (k ^ Δ) ^ (q * B) := by
      calc 2 ^ q * B ^ (q * B)
          = 2 ^ q * (B ^ B) ^ q := by rw [Nat.mul_comm q B, Nat.pow_mul]
        _ = (2 * B ^ B) ^ q := (Nat.mul_pow _ _ _).symm
        _ ≤ ((k ^ Δ) ^ B) ^ q := Nat.pow_le_pow_left h2B q
        _ = (k ^ Δ) ^ (q * B) := by rw [← Nat.pow_mul, Nat.mul_comm B q]
    have hpart2 : B ^ (n - q * B) ≤ (k ^ Δ) ^ (n - q * B) :=
      Nat.pow_le_pow_left hB_le_kD _
    calc 2 ^ q * (B ^ (q * B) * B ^ (n - q * B))
        = (2 ^ q * B ^ (q * B)) * B ^ (n - q * B) := by ring
      _ ≤ (k ^ Δ) ^ (q * B) * (k ^ Δ) ^ (n - q * B) := Nat.mul_le_mul hpart1 hpart2
  have hB_pow_pos : 0 < B ^ n := Nat.pow_pos hB1
  have hscaled : (kColorableGraphs n k (Δ * n)).card * 2 ^ q * B ^ n ≤
      6 ^ Δ * Fintype.card (EdgeSeq n (Δ * n)) * B ^ n := by
    calc (kColorableGraphs n k (Δ * n)).card * 2 ^ q * B ^ n
        = (kColorableGraphs n k (Δ * n)).card * (2 ^ q * B ^ n) := by ring
      _ ≤ (kColorableGraphs n k (Δ * n)).card * (k ^ Δ) ^ n :=
          Nat.mul_le_mul_left _ hpow_ratio
      _ ≤ 6 ^ Δ * B ^ n * Fintype.card (EdgeSeq n (Δ * n)) := hbase_step
      _ = 6 ^ Δ * Fintype.card (EdgeSeq n (Δ * n)) * B ^ n := by ring
  exact Nat.le_of_mul_le_mul_right hscaled hB_pow_pos

/-- **`O(1 / n)` Non-`k`-Colorability Concentration (`random_graph_kcolor_unsat_O_inv_n`):**
for all `1 ≤ n`, `2 ≤ k`, and `(k : ℝ) * Real.log (k : ℝ) ≤ (Δ : ℝ)`,
`(kColorableGraphs n k (Δ * n)).card * n ≤ kColorUnsatBadConst k Δ * Fintype.card (EdgeSeq n (Δ * n))`. -/
theorem random_graph_kcolor_unsat_O_inv_n {n k Δ : Nat} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hΔ : (k : ℝ) * Real.log (k : ℝ) ≤ (Δ : ℝ)) :
    (kColorableGraphs n k (Δ * n)).card * n ≤
      kColorUnsatBadConst k Δ * Fintype.card (EdgeSeq n (Δ * n)) := by
  by_cases hn2 : n < 2
  · have hn1 : n = 1 := by omega
    subst hn1
    have hle : (kColorableGraphs 1 k (Δ * 1)).card ≤ Fintype.card (EdgeSeq 1 (Δ * 1)) :=
      Finset.card_le_univ _
    have hC1 : 1 ≤ kColorUnsatBadConst k Δ := by dsimp only [kColorUnsatBadConst]; omega
    calc (kColorableGraphs 1 k (Δ * 1)).card * 1
        = (kColorableGraphs 1 k (Δ * 1)).card := Nat.mul_one _
      _ ≤ Fintype.card (EdgeSeq 1 (Δ * 1)) := hle
      _ = 1 * Fintype.card (EdgeSeq 1 (Δ * 1)) := (Nat.one_mul _).symm
      _ ≤ kColorUnsatBadConst k Δ * Fintype.card (EdgeSeq 1 (Δ * 1)) :=
          Nat.mul_le_mul_right _ hC1
  · have hn2' : 2 ≤ n := Nat.le_of_not_lt hn2
    set B : Nat := kColorUnsatBase k Δ
    have hB1 : 1 ≤ B := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hexp := random_graph_kcolor_unsat_exp_decay hn2' hk hΔ
    have hn_le : n ≤ 2 * B * 2 ^ (n / B) := by
      have hdiv : n < (n / B + 1) * B := by
        have h := Nat.lt_div_mul_add (a := n) (b := B) hB1
        linarith
      have hpow : n / B + 1 ≤ 2 * 2 ^ (n / B) := by
        have hlt : n / B + 1 < 2 ^ (n / B + 1) := Nat.lt_two_pow_self
        rw [Nat.pow_succ, Nat.mul_comm] at hlt
        omega
      calc n ≤ (n / B + 1) * B := hdiv.le
        _ ≤ (2 * 2 ^ (n / B)) * B := Nat.mul_le_mul_right B hpow
        _ = 2 * B * 2 ^ (n / B) := by ring
    calc (kColorableGraphs n k (Δ * n)).card * n
        ≤ (kColorableGraphs n k (Δ * n)).card * (2 * B * 2 ^ (n / B)) :=
          Nat.mul_le_mul_left _ hn_le
      _ = (2 * B) * ((kColorableGraphs n k (Δ * n)).card * 2 ^ (n / B)) := by ring
      _ ≤ (2 * B) * (6 ^ Δ * Fintype.card (EdgeSeq n (Δ * n))) :=
          Nat.mul_le_mul_left _ hexp
      _ = (6 ^ Δ * (2 * B)) * Fintype.card (EdgeSeq n (Δ * n)) := by ring
      _ ≤ kColorUnsatBadConst k Δ * Fintype.card (EdgeSeq n (Δ * n)) :=
          Nat.mul_le_mul_right _ (by dsimp only [kColorUnsatBadConst, B]; omega)

/-! ## Section 3: Small-Subset `(5 / 4)`-Sparsity Concentration -/

/-- Concentration scale constant `M₀(Δ) := (27 * Δ ^ 2) ^ 4` for small-subset `(5 / 4)`-sparsity. -/
def graphM0 (Δ : Nat) : Nat :=
  (27 * Δ ^ 2) ^ 4

/-- Linear-regime subcritical sparsity radius `n / (2 * graphM0 Δ)`. -/
def graphLinRadius (Δ n : Nat) : Nat :=
  n / (2 * graphM0 Δ)

/-- Explicit `O(1 / n)` constant bounding the probability of violating `(5 / 4)`-sparsity up to
radius `graphLinRadius Δ n`. -/
def graphBadConst (Δ : Nat) : Nat :=
  max (196 * (graphM0 Δ) ^ 2 + (graphM0 Δ) ^ 3 + 2) 65536

/-- Bad event of `m`-edge graphs containing a vertex subset `U` of size `1 ≤ |U| ≤ r` with
strictly more than `(5 / 4) * |U|` induced undirected edges. -/
noncomputable def badDenseGraphs (n m r : Nat) : Finset (EdgeSeq n m) := by
  classical
  exact (Finset.univ : Finset (EdgeSeq n m)).filter fun E =>
    ∃ U : Finset (Fin n), 1 ≤ U.card ∧ U.card ≤ r ∧ 5 * U.card < 4 * inducedEdgeCount E.toGraph U

/-- Fixed-size slice of `badDenseGraphs` at vertex-subset cardinality `s`. -/
noncomputable def badDenseSlice (n m s : Nat) : Finset (EdgeSeq n m) := by
  classical
  exact (Finset.univ : Finset (EdgeSeq n m)).filter fun E =>
    ∃ U : Finset (Fin n), U.card = s ∧ 5 * s < 4 * inducedEdgeCount E.toGraph U

/-- Every graph outside `badDenseGraphs n m r` satisfies `IsSubcriticalEdgeSparse E.toGraph r 5 4`. -/
theorem not_mem_badDenseGraphs_implies_subcritical {n m r : Nat} {E : EdgeSeq n m}
    (h : E ∉ badDenseGraphs n m r) :
    IsSubcriticalEdgeSparse E.toGraph r 5 4 := by
  classical
  intro U hU1 hUr
  by_contra hlt
  apply h
  simp only [badDenseGraphs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨U, hU1, hUr, by omega⟩

private theorem inducedEdgeCount_two_mul_le {n : Nat} (G : SimpleGraphSpec n)
    (U : Finset (Fin n)) :
    2 * inducedEdgeCount G U ≤ U.card * (U.card - 1) := by
  classical
  rw [← sum_inducedDeg_eq_two_mul_inducedEdgeCount]
  calc ∑ v ∈ U, inducedDeg G U v
      ≤ ∑ _v ∈ U, (U.card - 1) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hsub : (U.filter fun u => G.adj v u = true) ⊆ U.erase v := by
          intro u hu
          simp only [Finset.mem_filter] at hu
          refine Finset.mem_erase.mpr ⟨?_, hu.1⟩
          intro heq
          subst heq
          rw [G.irrefl u] at hu
          cases hu.2
        calc inducedDeg G U v
            ≤ (U.erase v).card := Finset.card_le_card hsub
          _ = U.card - 1 := Finset.card_erase_of_mem hv
    _ = U.card * (U.card - 1) := by rw [Finset.sum_const, smul_eq_mul]

private theorem badDenseSlice_empty_of_le_three {n m s : Nat} (hs : s ≤ 3) :
    badDenseSlice n m s = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro E hE
  simp only [badDenseSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hE
  obtain ⟨U, hUs, hgt⟩ := hE
  have h2 := inducedEdgeCount_two_mul_le E.toGraph U
  rw [hUs] at h2
  have hsmall : s * (s - 1) ≤ 2 * s := by
    have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  omega

private theorem pow_self_le_three_pow_mul_fact (s : Nat) :
    s ^ s ≤ 3 ^ s * Nat.factorial s := by
  induction s with
  | zero => simp
  | succ s ih =>
      rcases Nat.eq_zero_or_pos s with rfl | hs1
      · decide
      · have h3 := succ_pow_le_three_mul_pow s hs1
        calc (s + 1) ^ (s + 1)
            = (s + 1) * (s + 1) ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ (s + 1) * (3 * s ^ s) := Nat.mul_le_mul_left _ h3
          _ ≤ (s + 1) * (3 * (3 ^ s * Nat.factorial s)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
          _ = 3 ^ (s + 1) * Nat.factorial (s + 1) := by
              rw [Nat.pow_succ, Nat.factorial_succ]
              ring

private theorem choose_mul_pow_le_three_mul_pow (N s : Nat) :
    Nat.choose N s * s ^ s ≤ (3 * N) ^ s := by
  have hdesc : Nat.choose N s * Nat.factorial s ≤ N ^ s := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N s
  calc Nat.choose N s * s ^ s
      ≤ Nat.choose N s * (3 ^ s * Nat.factorial s) :=
        Nat.mul_le_mul_left _ (pow_self_le_three_pow_mul_fact s)
    _ = 3 ^ s * (Nat.choose N s * Nat.factorial s) := by ring
    _ ≤ 3 ^ s * N ^ s := Nat.mul_le_mul_left _ hdesc
    _ = (3 * N) ^ s := (Nat.mul_pow 3 N s).symm

/-- Exact count of `EdgeSeq n m` landing every slot `i ∈ I` inside `U × U`. -/
private theorem card_edgeSeq_slots_in_U_mul_pow {n m : Nat}
    (U : Finset (Fin n)) (I : Finset (Fin m)) :
    ((Finset.univ : Finset (EdgeSeq n m)).filter
      fun E => ∀ i ∈ I, (E i).val.1 ∈ U ∧ (E i).val.2 ∈ U).card * n ^ (2 * I.card) ≤
      U.card ^ (2 * I.card) * Fintype.card (EdgeSeq n m) := by
  classical
  let goodPair : Finset (DistinctPair n) :=
    (Finset.univ : Finset (DistinctPair n)).filter fun p => p.val.1 ∈ U ∧ p.val.2 ∈ U
  have hgp_card : goodPair.card = U.card * (U.card - 1) := by
    let pairsU : Finset (Fin n × Fin n) := (U ×ˢ U).filter fun p => p.1 ≠ p.2
    have hbij : goodPair.card = pairsU.card := by
      refine Finset.card_bij (fun p _ => p.val) ?_ ?_ ?_
      · intro p hp
        simp only [goodPair, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [pairsU, hp, p.property]
      · intro p₁ _ p₂ _ h; exact Subtype.ext h
      · intro p hp
        simp only [pairsU, Finset.mem_filter, Finset.mem_product] at hp
        refine ⟨⟨p, hp.2⟩, ?_, rfl⟩
        simp [goodPair, hp.1]
    have hdiag : ((U ×ˢ U).filter fun p => p.1 = p.2).card = U.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
      · intro v hv; exact ⟨(v, v), by simp [hv], rfl⟩
    have hpart : ((U ×ˢ U).filter fun p => p.1 = p.2).card + pairsU.card = (U ×ˢ U).card := by
      have hdisj : Disjoint ((U ×ˢ U).filter fun p => p.1 = p.2) pairsU := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [pairsU, Finset.mem_filter] at hp1 hp2
        exact hp2.2 hp1.2
      have hunion : ((U ×ˢ U).filter fun p => p.1 = p.2) ∪ pairsU = U ×ˢ U := by
        ext p
        simp only [pairsU, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases heq : p.1 = p.2
          · exact Or.inl ⟨h, heq⟩
          · exact Or.inr ⟨h, heq⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hprod : (U ×ˢ U).card = U.card * U.card := Finset.card_product U U
    have hsub : U.card * U.card - U.card = U.card * (U.card - 1) := by
      cases hc : U.card with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ]; omega
    rw [hbij]
    omega
  let slotDom : Fin m → Finset (DistinctPair n) :=
    fun i => if i ∈ I then goodPair else Finset.univ
  have hfilt : ((Finset.univ : Finset (EdgeSeq n m)).filter
      fun E => ∀ i ∈ I, (E i).val.1 ∈ U ∧ (E i).val.2 ∈ U) = Fintype.piFinset slotDom := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, slotDom]
    constructor
    · intro h i
      by_cases hi : i ∈ I
      · simp [hi, goodPair, h i hi]
      · simp [hi]
    · intro h i hi
      have := h i
      simp only [hi, ↓reduceIte, goodPair, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
  rw [hfilt, Fintype.card_piFinset]
  have hprod_split : (∏ i : Fin m, (slotDom i).card) * (n * (n - 1)) ^ I.card =
      (U.card * (U.card - 1)) ^ I.card * Fintype.card (EdgeSeq n m) := by
    have h1 : ∏ i : Fin m, (slotDom i).card =
        (∏ i ∈ I, goodPair.card) * ∏ i ∈ (Finset.univ \ I), (Finset.univ : Finset (DistinctPair n)).card := by
      have hdisj : Disjoint I (Finset.univ \ I) := disjoint_sdiff_self_right
      have hunion : I ∪ (Finset.univ \ I) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
      conv_lhs => rw [← hunion]
      rw [Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by simp [slotDom, hi]
      · refine Finset.prod_congr rfl fun i hi => by
          have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
          simp [slotDom, hni]
    have hcard_sdiff : (Finset.univ \ I).card = m - I.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [h1, Finset.prod_const, Finset.prod_const, hgp_card, Finset.card_univ, card_distinctPair,
      hcard_sdiff, card_edgeSeq]
    have hle : I.card ≤ m := by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ I
    calc (U.card * (U.card - 1)) ^ I.card * (n * (n - 1)) ^ (m - I.card) * (n * (n - 1)) ^ I.card
        = (U.card * (U.card - 1)) ^ I.card * ((n * (n - 1)) ^ (m - I.card) * (n * (n - 1)) ^ I.card) := by ring
      _ = (U.card * (U.card - 1)) ^ I.card * (n * (n - 1)) ^ m := by
          rw [← Nat.pow_add, Nat.sub_add_cancel hle]
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · have hUle : U.card ≤ n := by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ U
    rcases Nat.eq_zero_or_pos I.card with hI0 | hIpos
    · rw [hI0]; simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      have hsub : Fintype.piFinset slotDom ⊆ (Finset.univ : Finset (EdgeSeq n m)) := Finset.subset_univ _
      simpa [Finset.card_univ] using Finset.card_le_card hsub
    · have hgp0 : goodPair.card = 0 := by
        rw [hgp_card]
        have h01 : U.card = 0 ∨ U.card = 1 := by omega
        rcases h01 with h0 | h1
        · simp [h0]
        · simp [h1]
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hIpos
      have hprod0 : ∏ i : Fin m, (slotDom i).card = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [slotDom, hi₀, hgp0]
      rw [hprod0, Nat.zero_mul]
      exact Nat.zero_le _
  · have hUle : U.card ≤ n := by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ U
    have hpair_ineq : U.card * (U.card - 1) * n ^ 2 ≤ U.card ^ 2 * (n * (n - 1)) := by
      cases hUc : U.card with
      | zero => simp
      | succ u =>
          have hu_le : u + 1 ≤ n := by omega
          have h1 : u * n ≤ (u + 1) * (n - 1) := by
            have hA : (u + 1) * (n - 1) + (u + 1) = (u + 1) * n := by
              rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
            have hB : u * n + n = (u + 1) * n := by rw [Nat.succ_mul]
            omega
          calc (u + 1) * (u + 1 - 1) * n ^ 2
              = (u + 1) * n * (u * n) := by simp only [Nat.add_sub_cancel]; ring
            _ ≤ (u + 1) * n * ((u + 1) * (n - 1)) := Nat.mul_le_mul_left _ h1
            _ = (u + 1) ^ 2 * (n * (n - 1)) := by ring
    have hpow_ineq : (U.card * (U.card - 1)) ^ I.card * n ^ (2 * I.card) ≤
        U.card ^ (2 * I.card) * (n * (n - 1)) ^ I.card := by
      have h1 : (U.card * (U.card - 1) * n ^ 2) ^ I.card ≤
          (U.card ^ 2 * (n * (n - 1))) ^ I.card := Nat.pow_le_pow_left hpair_ineq I.card
      simpa [Nat.mul_pow, Nat.pow_mul] using h1
    have hpos : 0 < (n * (n - 1)) ^ I.card := Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
    have hscaled : (∏ i : Fin m, (slotDom i).card) * n ^ (2 * I.card) * (n * (n - 1)) ^ I.card ≤
        U.card ^ (2 * I.card) * Fintype.card (EdgeSeq n m) * (n * (n - 1)) ^ I.card := by
      calc (∏ i : Fin m, (slotDom i).card) * n ^ (2 * I.card) * (n * (n - 1)) ^ I.card
          = ((∏ i : Fin m, (slotDom i).card) * (n * (n - 1)) ^ I.card) * n ^ (2 * I.card) := by ring
        _ = ((U.card * (U.card - 1)) ^ I.card * Fintype.card (EdgeSeq n m)) * n ^ (2 * I.card) := by
            rw [hprod_split]
        _ = ((U.card * (U.card - 1)) ^ I.card * n ^ (2 * I.card)) * Fintype.card (EdgeSeq n m) := by ring
        _ ≤ (U.card ^ (2 * I.card) * (n * (n - 1)) ^ I.card) * Fintype.card (EdgeSeq n m) :=
            Nat.mul_le_mul_right _ hpow_ineq
        _ = U.card ^ (2 * I.card) * Fintype.card (EdgeSeq n m) * (n * (n - 1)) ^ I.card := by ring
    exact Nat.le_of_mul_le_mul_right hscaled hpos

/-- Fixed-size slice bound: for all `4 ≤ s ≤ n`, `1 ≤ Δ`, `m ≤ Δ * n`, letting `e := (5 * s) / 4 + 1`,
`(badDenseSlice n m s).card * n ^ (e - s) ≤ (graphM0 Δ * s) ^ (e - s) * Fintype.card (EdgeSeq n m)`. -/
private theorem badDenseSlice_card_bound {n m Δ s : Nat} (hn : 1 ≤ n) (hΔ : 1 ≤ Δ)
    (hm : m ≤ Δ * n) (hs4 : 4 ≤ s) (_hsn : s ≤ n) :
    let e := (5 * s) / 4 + 1
    (badDenseSlice n m s).card * n ^ (e - s) ≤
      (graphM0 Δ * s) ^ (e - s) * Fintype.card (EdgeSeq n m) := by
  classical
  intro e
  have he_gt : 5 * s < 4 * e := by dsimp only [e]; omega
  have hes_ge : s + 2 ≤ e := by dsimp only [e]; omega
  have he_le_2s : e ≤ 2 * s := by dsimp only [e]; omega
  have hs_le_4diff : s ≤ 4 * (e - s) := by dsimp only [e]; omega
  let N0 : Nat := Fintype.card (EdgeSeq n m)
  let Usets : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard s
  let Isets : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard e
  let hit : Finset (Fin n) → Finset (Fin m) → Finset (EdgeSeq n m) :=
    fun U I => (Finset.univ : Finset (EdgeSeq n m)).filter
      fun E => ∀ i ∈ I, (E i).val.1 ∈ U ∧ (E i).val.2 ∈ U
  have hsub : badDenseSlice n m s ⊆ (Usets ×ˢ Isets).biUnion (fun p => hit p.1 p.2) := by
    intro E hE
    simp only [badDenseSlice, Finset.mem_filter, Finset.mem_univ, true_and] at hE
    obtain ⟨U, hUs, hgt⟩ := hE
    have he_le_ind : e ≤ (inducedEdges E.toGraph U).card := by
      change 5 * s < 4 * (inducedEdges E.toGraph U).card at hgt
      dsimp only [e]
      omega
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hemp : inducedEdges E.toGraph U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ⟨u, v⟩ hp
        simp only [inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨i, _⟩ := (E.toGraph_adj_iff u v).mp hp.2.2.2
        exact Fin.elim0 i
      rw [hemp, Finset.card_empty] at he_le_ind
      omega
    · have hex_slot : ∀ p : Fin n × Fin n, p ∈ inducedEdges E.toGraph U →
          ∃ i : Fin m, ((E i).val.1 = p.1 ∧ (E i).val.2 = p.2) ∨
            ((E i).val.1 = p.2 ∧ (E i).val.2 = p.1) := by
        intro ⟨u, v⟩ hp
        simp only [inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact (E.toGraph_adj_iff u v).mp hp.2.2.2
      let f : Fin n × Fin n → Fin m := fun p =>
        if h : p ∈ inducedEdges E.toGraph U then Classical.choose (hex_slot p h) else ⟨0, hm_pos⟩
      have hf_inj : Set.InjOn f (inducedEdges E.toGraph U) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hp₁' : p₁ ∈ inducedEdges E.toGraph U := Finset.mem_coe.mp hp₁
        have hp₂' : p₂ ∈ inducedEdges E.toGraph U := Finset.mem_coe.mp hp₂
        have h1 := Classical.choose_spec (hex_slot p₁ hp₁')
        have h2 := Classical.choose_spec (hex_slot p₂ hp₂')
        have hf1 : f p₁ = Classical.choose (hex_slot p₁ hp₁') := by simp [f, hp₁']
        have hf2 : f p₂ = Classical.choose (hex_slot p₂ hp₂') := by simp [f, hp₂']
        rw [hf1, hf2] at heq
        rw [heq] at h1
        simp only [inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁' hp₂'
        have hlt1 : p₁.1.val < p₁.2.val := hp₁'.2.2.1
        have hlt2 : p₂.1.val < p₂.2.val := hp₂'.2.2.1
        rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
        · exact Prod.ext (a1.symm.trans a2) (b1.symm.trans b2)
        · exfalso
          have e1 : p₁.1 = p₂.2 := a1.symm.trans a2
          have e2 : p₁.2 = p₂.1 := b1.symm.trans b2
          rw [e1, e2] at hlt1
          omega
        · exfalso
          have e1 : p₁.2 = p₂.1 := a1.symm.trans a2
          have e2 : p₁.1 = p₂.2 := b1.symm.trans b2
          rw [e1, e2] at hlt1
          omega
        · exact Prod.ext (b1.symm.trans b2) (a1.symm.trans a2)
      let I0 : Finset (Fin m) := (inducedEdges E.toGraph U).image f
      have hI0_card : e ≤ I0.card := by
        rw [Finset.card_image_of_injOn hf_inj]
        exact he_le_ind
      obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hI0_card
      refine Finset.mem_biUnion.mpr ⟨(U, I), ?_, ?_⟩
      · refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hUs⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI_card⟩
      · simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi
        have hi0 : i ∈ I0 := hI_sub hi
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi0
        have hspec := Classical.choose_spec (hex_slot p hp)
        have hfp : f p = Classical.choose (hex_slot p hp) := by simp [f, hp]
        rw [hfp]
        simp only [inducedEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1.symm ▸ hp.1, h2.symm ▸ hp.2.1⟩
        · exact ⟨h1.symm ▸ hp.2.1, h2.symm ▸ hp.1⟩
  have hcard_le : (badDenseSlice n m s).card * n ^ (2 * e) ≤
      Nat.choose n s * Nat.choose m e * s ^ (2 * e) * N0 := by
    calc (badDenseSlice n m s).card * n ^ (2 * e)
        ≤ ((Usets ×ˢ Isets).biUnion (fun p => hit p.1 p.2)).card * n ^ (2 * e) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ p ∈ Usets ×ˢ Isets, (hit p.1 p.2).card) * n ^ (2 * e) :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ p ∈ Usets ×ˢ Isets, ((hit p.1 p.2).card * n ^ (2 * e)) := Finset.sum_mul _ _ _
      _ ≤ ∑ _p ∈ Usets ×ˢ Isets, (s ^ (2 * e) * N0) := by
          refine Finset.sum_le_sum fun ⟨U, I⟩ hp => ?_
          obtain ⟨hU, hI⟩ := Finset.mem_product.mp hp
          have hUc : U.card = s := (Finset.mem_powersetCard.mp hU).2
          have hIc : I.card = e := (Finset.mem_powersetCard.mp hI).2
          have hslot := card_edgeSeq_slots_in_U_mul_pow U I
          rw [hUc, hIc] at hslot
          exact hslot
      _ = (Usets ×ˢ Isets).card * (s ^ (2 * e) * N0) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = Nat.choose n s * Nat.choose m e * s ^ (2 * e) * N0 := by
          rw [Finset.card_product]
          simp only [Usets, Isets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          ring
  -- Apply `choose_mul_pow_le_three_mul_pow` to `(n, s)` and `(m, e)`.
  have hc1 := choose_mul_pow_le_three_mul_pow n s
  have hc2 : Nat.choose m e * e ^ e ≤ (3 * Δ * n) ^ e := by
    calc Nat.choose m e * e ^ e
        ≤ (3 * m) ^ e := choose_mul_pow_le_three_mul_pow m e
      _ ≤ (3 * (Δ * n)) ^ e := Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hm) e
      _ = (3 * Δ * n) ^ e := by ring_nf
  have hs_le_e_pow : s ^ e ≤ e ^ e := Nat.pow_le_pow_left (by omega) e
  have hse_pos : 0 < s ^ s * e ^ e * n ^ (s + e) :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
      (Nat.pow_pos hn)
  have h2e_eq : 2 * e = (e - s) + (s + e) := by omega
  have h2e_s : s ^ (2 * e) = s ^ (e - s) * s ^ s * s ^ e := by
    have : 2 * e = (e - s) + s + e := by omega
    rw [this, Nat.pow_add, Nat.pow_add]
  have hM0_bound : 3 ^ s * (3 * Δ) ^ e ≤ (graphM0 Δ) ^ (e - s) := by
    have hbase : 3 ^ s * (3 * Δ) ^ e ≤ (27 * Δ ^ 2) ^ s := by
      have h1 : (3 * Δ) ^ e ≤ (3 * Δ) ^ (2 * s) :=
        Nat.pow_le_pow_right (Nat.mul_pos (by omega) hΔ) he_le_2s
      have h27 : 3 * (3 * Δ) ^ 2 = 27 * Δ ^ 2 := by ring
      calc 3 ^ s * (3 * Δ) ^ e
          ≤ 3 ^ s * (3 * Δ) ^ (2 * s) := Nat.mul_le_mul_left _ h1
        _ = 3 ^ s * ((3 * Δ) ^ 2) ^ s := by rw [Nat.pow_mul]
        _ = (3 * (3 * Δ) ^ 2) ^ s := (Nat.mul_pow _ _ _).symm
        _ = (27 * Δ ^ 2) ^ s := by rw [h27]
    calc 3 ^ s * (3 * Δ) ^ e
        ≤ (27 * Δ ^ 2) ^ s := hbase
      _ ≤ (27 * Δ ^ 2) ^ (4 * (e - s)) :=
          Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.pow_pos hΔ)) hs_le_4diff
      _ = (graphM0 Δ) ^ (e - s) := by dsimp only [graphM0]; rw [Nat.pow_mul]
  have hscaled : (badDenseSlice n m s).card * n ^ (e - s) * (s ^ s * e ^ e * n ^ (s + e)) ≤
      (graphM0 Δ * s) ^ (e - s) * N0 * (s ^ s * e ^ e * n ^ (s + e)) := by
    calc (badDenseSlice n m s).card * n ^ (e - s) * (s ^ s * e ^ e * n ^ (s + e))
        = ((badDenseSlice n m s).card * (n ^ (e - s) * n ^ (s + e))) * (s ^ s * e ^ e) := by ring
      _ = ((badDenseSlice n m s).card * n ^ (2 * e)) * (s ^ s * e ^ e) := by
          rw [← Nat.pow_add, ← h2e_eq]
      _ ≤ (Nat.choose n s * Nat.choose m e * s ^ (2 * e) * N0) * (s ^ s * e ^ e) :=
          Nat.mul_le_mul_right _ hcard_le
      _ = (Nat.choose n s * s ^ s) * (Nat.choose m e * e ^ e) * s ^ (2 * e) * N0 := by ring
      _ ≤ (3 * n) ^ s * (3 * Δ * n) ^ e * s ^ (2 * e) * N0 := by
          refine Nat.mul_le_mul_right N0 (Nat.mul_le_mul_right (s ^ (2 * e)) ?_)
          exact Nat.mul_le_mul hc1 hc2
      _ = (3 ^ s * (3 * Δ) ^ e) * s ^ (e - s) * N0 * (s ^ s * s ^ e * n ^ (s + e)) := by
          rw [Nat.mul_pow 3 n s, Nat.mul_pow (3 * Δ) n e, h2e_s, Nat.pow_add n s e]
          ring
      _ ≤ (graphM0 Δ) ^ (e - s) * s ^ (e - s) * N0 * (s ^ s * e ^ e * n ^ (s + e)) := by
          refine Nat.mul_le_mul ?_ ?_
          · exact Nat.mul_le_mul_right N0 (Nat.mul_le_mul_right _ hM0_bound)
          · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs_le_e_pow)
      _ = (graphM0 Δ * s) ^ (e - s) * N0 * (s ^ s * e ^ e * n ^ (s + e)) := by
          rw [Nat.mul_pow]
  exact Nat.le_of_mul_le_mul_right hscaled hse_pos

private theorem two_pow_ge_poly4_shift (x : Nat) (hx : 64 ≤ x) :
    65536 * (x + 1) ^ 4 ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
      have h4 : (x + 2) ^ 4 ≤ 2 * (x + 1) ^ 4 := by
        have hlin : 10 * (x + 2) ≤ 11 * (x + 1) := by omega
        have hpow : (10 * (x + 2)) ^ 4 ≤ (11 * (x + 1)) ^ 4 := Nat.pow_le_pow_left hlin 4
        have h1 : 10000 * (x + 2) ^ 4 ≤ 20000 * (x + 1) ^ 4 := by
          calc 10000 * (x + 2) ^ 4 = (10 * (x + 2)) ^ 4 := by ring
            _ ≤ (11 * (x + 1)) ^ 4 := hpow
            _ = 14641 * (x + 1) ^ 4 := by ring
            _ ≤ 20000 * (x + 1) ^ 4 := Nat.mul_le_mul_right _ (by omega)
        have h2 : 10000 * (x + 2) ^ 4 ≤ 10000 * (2 * (x + 1) ^ 4) := by omega
        exact Nat.le_of_mul_le_mul_left h2 (by omega : 0 < 10000)
      calc 65536 * (x + 1 + 1) ^ 4
          = 65536 * (x + 2) ^ 4 := by ring_nf
        _ ≤ 65536 * (2 * (x + 1) ^ 4) := Nat.mul_le_mul_left _ h4
        _ = 2 * (65536 * (x + 1) ^ 4) := by ring
        _ ≤ 2 * 2 ^ x := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (x + 1) := by rw [Nat.pow_succ]; ring

private theorem n_sq_le_two_pow_sqrt_div4 (n : Nat) (hn : 65536 ≤ n) :
    n ^ 2 ≤ 2 ^ (Nat.sqrt n / 4) := by
  set x : Nat := Nat.sqrt n / 4
  have hsqrt_ge : 256 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]
    norm_num
    exact hn
  have hx : 64 ≤ x := by dsimp only [x]; omega
  have hlt : n < (Nat.sqrt n + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.lt_succ_sqrt n
  have hsqrt_le : Nat.sqrt n + 1 ≤ 4 * (x + 1) := by dsimp only [x]; omega
  have hn_le : n ≤ 16 * (x + 1) ^ 2 := by
    calc n ≤ (Nat.sqrt n + 1) ^ 2 := hlt.le
      _ ≤ (4 * (x + 1)) ^ 2 := Nat.pow_le_pow_left hsqrt_le 2
      _ = 16 * (x + 1) ^ 2 := by ring
  have hsq : n ^ 2 ≤ 65536 * (x + 1) ^ 4 := by
    calc n ^ 2 ≤ (16 * (x + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hn_le 2
      _ = 256 * (x + 1) ^ 4 := by ring
      _ ≤ 65536 * (x + 1) ^ 4 := Nat.mul_le_mul_right _ (by omega)
  exact le_trans hsq (two_pow_ge_poly4_shift x hx)

/-- **Linear-Density `O(1 / n)` Small-Subset `(5 / 4)`-Sparsity Concentration
(`badDenseGraphs_card_linear_O_inv_n`):**
for all `1 ≤ n`, `1 ≤ Δ`, and `m ≤ Δ * n`, at linear radius `r = graphLinRadius Δ n`, the
fraction of `EdgeSeq n m` failing `(5 / 4)`-sparsity is at most `graphBadConst Δ / n`. -/
theorem badDenseGraphs_card_linear_O_inv_n {n m Δ : Nat} (hn : 1 ≤ n) (hΔ : 1 ≤ Δ)
    (hm : m ≤ Δ * n) :
    (badDenseGraphs n m (graphLinRadius Δ n)).card * n ≤
      graphBadConst Δ * Fintype.card (EdgeSeq n m) := by
  classical
  let N0 : Nat := Fintype.card (EdgeSeq n m)
  let r : Nat := graphLinRadius Δ n
  let M0 : Nat := graphM0 Δ
  by_cases hn_small : n < 65536
  · have hle : (badDenseGraphs n m r).card ≤ N0 := Finset.card_le_univ _
    calc (badDenseGraphs n m r).card * n
        ≤ N0 * 65536 := Nat.mul_le_mul hle hn_small.le
      _ = 65536 * N0 := Nat.mul_comm _ _
      _ ≤ graphBadConst Δ * N0 := Nat.mul_le_mul_right N0 (le_max_right _ 65536)
  · have hn65 : 65536 ≤ n := Nat.le_of_not_lt hn_small
    have hM01 : 1 ≤ M0 := Nat.pow_pos (Nat.mul_pos (by omega) (Nat.pow_pos hΔ))
    have h2M0r : 2 * M0 * r ≤ n := Nat.mul_div_le n (2 * M0)
    have hr_le_n : r ≤ n := by
      have : r ≤ 2 * M0 * r := by
        calc r = 1 * r := (Nat.one_mul r).symm
          _ ≤ (2 * M0) * r := Nat.mul_le_mul_right r (by omega)
      omega
    have hcov : badDenseGraphs n m r ⊆ (Finset.Icc 4 r).biUnion (badDenseSlice n m) := by
      intro E hE
      simp only [badDenseGraphs, Finset.mem_filter, Finset.mem_univ, true_and] at hE
      obtain ⟨U, hU1, hUr, hgt⟩ := hE
      have hU4 : 4 ≤ U.card := by
        by_contra hlt
        have hmem : E ∈ badDenseSlice n m U.card := by
          simp only [badDenseSlice, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨U, rfl, hgt⟩
        rw [badDenseSlice_empty_of_le_three (by omega)] at hmem
        exact Finset.notMem_empty E hmem
      refine Finset.mem_biUnion.mpr ⟨U.card, Finset.mem_Icc.mpr ⟨hU4, hUr⟩, ?_⟩
      simp only [badDenseSlice, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨U, rfl, hgt⟩
    have hsum_le : (badDenseGraphs n m r).card ≤ ∑ s ∈ Finset.Icc 4 r, (badDenseSlice n m s).card :=
      le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
    -- Split `Icc 4 r` into `I1 = Icc 4 (min r 7)`, `I2 = Icc 8 (min r (Nat.sqrt n))`,
    -- and `I3 = Icc (Nat.sqrt n + 1) r`.
    have hsum_union : ∀ (s t : Finset Nat) (f : Nat → Nat),
        (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := fun s t f => by
      have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
      omega
    set sqn : Nat := Nat.sqrt n
    have hsplit : ∑ s ∈ Finset.Icc 4 r, (badDenseSlice n m s).card ≤
        (∑ s ∈ Finset.Icc 4 (min r 7), (badDenseSlice n m s).card) +
        (∑ s ∈ Finset.Icc 8 (min r sqn), (badDenseSlice n m s).card) +
        (∑ s ∈ Finset.Icc (sqn + 1) r, (badDenseSlice n m s).card) := by
      have hsub_idx : Finset.Icc 4 r ⊆
          (Finset.Icc 4 (min r 7) ∪ Finset.Icc 8 (min r sqn)) ∪ Finset.Icc (sqn + 1) r := by
        intro s hs
        obtain ⟨hs4, hsr⟩ := Finset.mem_Icc.mp hs
        simp only [Finset.mem_union, Finset.mem_Icc]
        by_cases h7 : s ≤ 7
        · exact Or.inl (Or.inl ⟨hs4, le_min hsr h7⟩)
        · by_cases hsq : s ≤ sqn
          · exact Or.inl (Or.inr ⟨by omega, le_min hsr hsq⟩)
          · exact Or.inr ⟨by omega, hsr⟩
      calc ∑ s ∈ Finset.Icc 4 r, (badDenseSlice n m s).card
          ≤ ∑ s ∈ (Finset.Icc 4 (min r 7) ∪ Finset.Icc 8 (min r sqn)) ∪ Finset.Icc (sqn + 1) r,
              (badDenseSlice n m s).card := Finset.sum_le_sum_of_subset hsub_idx
        _ ≤ (∑ s ∈ Finset.Icc 4 (min r 7) ∪ Finset.Icc 8 (min r sqn), (badDenseSlice n m s).card) +
              ∑ s ∈ Finset.Icc (sqn + 1) r, (badDenseSlice n m s).card := hsum_union _ _ _
        _ ≤ ((∑ s ∈ Finset.Icc 4 (min r 7), (badDenseSlice n m s).card) +
              ∑ s ∈ Finset.Icc 8 (min r sqn), (badDenseSlice n m s).card) +
              ∑ s ∈ Finset.Icc (sqn + 1) r, (badDenseSlice n m s).card :=
            Nat.add_le_add_right (hsum_union _ _ _) _
    -- Bound Part 1: `4 ≤ s ≤ min r 7` (`e - s = 2`, `4` terms).
    have hpart1 : (∑ s ∈ Finset.Icc 4 (min r 7), (badDenseSlice n m s).card) * n ≤
        196 * M0 ^ 2 * N0 := by
      rw [Finset.sum_mul]
      have hterm : ∀ s ∈ Finset.Icc 4 (min r 7),
          (badDenseSlice n m s).card * n ≤ 49 * M0 ^ 2 * N0 := by
        intro s hs
        obtain ⟨hs4, hsmax⟩ := Finset.mem_Icc.mp hs
        have hsr : s ≤ r := le_trans hsmax (min_le_left _ _)
        have hs7 : s ≤ 7 := le_trans hsmax (min_le_right _ _)
        have hraw := badDenseSlice_card_bound hn hΔ hm hs4 (le_trans hsr hr_le_n)
        dsimp only at hraw
        have he_eq : (5 * s) / 4 + 1 - s = 2 := by omega
        rw [he_eq] at hraw
        have hn_le_n2 : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
        calc (badDenseSlice n m s).card * n
            ≤ (badDenseSlice n m s).card * n ^ 2 := Nat.mul_le_mul_left _ hn_le_n2
          _ ≤ (M0 * s) ^ 2 * N0 := hraw
          _ ≤ (M0 * 7) ^ 2 * N0 := Nat.mul_le_mul_right N0 (Nat.pow_le_pow_left (Nat.mul_le_mul_left M0 hs7) 2)
          _ = 49 * M0 ^ 2 * N0 := by ring
      have hcard1 : (Finset.Icc 4 (min r 7)).card ≤ 4 := by
        rw [Nat.card_Icc]; omega
      calc ∑ s ∈ Finset.Icc 4 (min r 7), (badDenseSlice n m s).card * n
          ≤ ∑ _s ∈ Finset.Icc 4 (min r 7), (49 * M0 ^ 2 * N0) := Finset.sum_le_sum hterm
        _ = (Finset.Icc 4 (min r 7)).card * (49 * M0 ^ 2 * N0) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 4 * (49 * M0 ^ 2 * N0) := Nat.mul_le_mul_right _ hcard1
        _ = 196 * M0 ^ 2 * N0 := by ring
    -- Bound Part 2: `8 ≤ s ≤ min r sqn` (`e - s ≥ 3`, `≤ sqn` terms).
    have hpart2 : (∑ s ∈ Finset.Icc 8 (min r sqn), (badDenseSlice n m s).card) * n ≤ M0 ^ 3 * N0 := by
      have hsq_sq : sqn * sqn ≤ n := Nat.sqrt_le n
      have hterm : ∀ s ∈ Finset.Icc 8 (min r sqn),
          (badDenseSlice n m s).card * n ^ 2 ≤ M0 ^ 3 * sqn * N0 := by
        intro s hs
        obtain ⟨hs8, hsmax⟩ := Finset.mem_Icc.mp hs
        have hsr : s ≤ r := le_trans hsmax (min_le_left _ _)
        have hssq : s ≤ sqn := le_trans hsmax (min_le_right _ _)
        have hraw := badDenseSlice_card_bound hn hΔ hm (by omega) (le_trans hsr hr_le_n)
        dsimp only at hraw
        set d : Nat := (5 * s) / 4 + 1 - s
        have hd3 : 3 ≤ d := by dsimp only [d]; omega
        have hM0s_le_n : M0 * s ≤ n := by
          have : M0 * s ≤ 2 * M0 * r := by
            calc M0 * s ≤ M0 * r := Nat.mul_le_mul_left M0 hsr
              _ ≤ 2 * (M0 * r) := by omega
              _ = 2 * M0 * r := by ring
          omega
        have h3 : (badDenseSlice n m s).card * n ^ 3 ≤ (M0 * s) ^ 3 * N0 := by
          have hpow_pos : 0 < n ^ (d - 3) := Nat.pow_pos hn
          have hd_eq : 3 + (d - 3) = d := by omega
          have hsc : (badDenseSlice n m s).card * n ^ 3 * n ^ (d - 3) ≤
              (M0 * s) ^ 3 * N0 * n ^ (d - 3) := by
            calc (badDenseSlice n m s).card * n ^ 3 * n ^ (d - 3)
                = (badDenseSlice n m s).card * n ^ d := by rw [Nat.mul_assoc, ← Nat.pow_add, hd_eq]
              _ ≤ (M0 * s) ^ d * N0 := hraw
              _ = (M0 * s) ^ 3 * (M0 * s) ^ (d - 3) * N0 := by rw [← Nat.pow_add, hd_eq]
              _ ≤ (M0 * s) ^ 3 * n ^ (d - 3) * N0 :=
                  Nat.mul_le_mul_right N0 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM0s_le_n _))
              _ = (M0 * s) ^ 3 * N0 * n ^ (d - 3) := by ring
          exact Nat.le_of_mul_le_mul_right hsc hpow_pos
        have hsc2 : (badDenseSlice n m s).card * n ^ 2 * n ≤ M0 ^ 3 * sqn * N0 * n := by
          calc (badDenseSlice n m s).card * n ^ 2 * n
              = (badDenseSlice n m s).card * n ^ 3 := by ring
            _ ≤ (M0 * s) ^ 3 * N0 := h3
            _ = M0 ^ 3 * (s * s) * s * N0 := by ring
            _ ≤ M0 ^ 3 * (sqn * sqn) * sqn * N0 := by
                refine Nat.mul_le_mul_right N0 ?_
                exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul hssq hssq)) hssq
            _ ≤ M0 ^ 3 * n * sqn * N0 :=
                Nat.mul_le_mul_right N0 (Nat.mul_le_mul_right sqn (Nat.mul_le_mul_left _ hsq_sq))
            _ = M0 ^ 3 * sqn * N0 * n := by ring
        exact Nat.le_of_mul_le_mul_right hsc2 hn
      have hcard2 : (Finset.Icc 8 (min r sqn)).card ≤ sqn := by
        rw [Nat.card_Icc]; omega
      have hsc_sum : (∑ s ∈ Finset.Icc 8 (min r sqn), (badDenseSlice n m s).card) * n * n ≤
          M0 ^ 3 * N0 * n := by
        calc (∑ s ∈ Finset.Icc 8 (min r sqn), (badDenseSlice n m s).card) * n * n
            = ∑ s ∈ Finset.Icc 8 (min r sqn), (badDenseSlice n m s).card * n ^ 2 := by
              rw [Nat.mul_assoc, ← sq, Finset.sum_mul]
          _ ≤ ∑ _s ∈ Finset.Icc 8 (min r sqn), (M0 ^ 3 * sqn * N0) := Finset.sum_le_sum hterm
          _ = (Finset.Icc 8 (min r sqn)).card * (M0 ^ 3 * sqn * N0) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ sqn * (M0 ^ 3 * sqn * N0) := Nat.mul_le_mul_right _ hcard2
          _ = M0 ^ 3 * N0 * (sqn * sqn) := by ring
          _ ≤ M0 ^ 3 * N0 * n := Nat.mul_le_mul_left _ hsq_sq
      exact Nat.le_of_mul_le_mul_right hsc_sum hn
    -- Bound Part 3: `sqn + 1 ≤ s ≤ r` (`2 * M0 * s ≤ n`, `e - s ≥ sqn / 4`, `n ^ 2 ≤ 2 ^ (sqn / 4)`).
    have hpart3 : (∑ s ∈ Finset.Icc (sqn + 1) r, (badDenseSlice n m s).card) * n ≤ N0 := by
      have hpow_ge : n ^ 2 ≤ 2 ^ (sqn / 4) := n_sq_le_two_pow_sqrt_div4 n hn65
      have hterm : ∀ s ∈ Finset.Icc (sqn + 1) r,
          (badDenseSlice n m s).card * 2 ^ (sqn / 4) ≤ N0 := by
        intro s hs
        obtain ⟨hs_gt, hsr⟩ := Finset.mem_Icc.mp hs
        have hsq_ge : 256 ≤ sqn := by rw [Nat.le_sqrt]; norm_num; exact hn65
        have hraw := badDenseSlice_card_bound hn hΔ hm (by omega) (le_trans hsr hr_le_n)
        dsimp only at hraw
        set d : Nat := (5 * s) / 4 + 1 - s
        have hd_ge : sqn / 4 ≤ d := by dsimp only [d]; omega
        have h2Ms : 2 * (M0 * s) ≤ n := by
          calc 2 * (M0 * s) = 2 * M0 * s := by ring
            _ ≤ 2 * M0 * r := Nat.mul_le_mul_left _ hsr
            _ ≤ n := h2M0r
        have h2d : (badDenseSlice n m s).card * 2 ^ d ≤ N0 := by
          have hpos : 0 < (M0 * s) ^ d := Nat.pow_pos (Nat.mul_pos hM01 (by omega))
          have hsc : (badDenseSlice n m s).card * 2 ^ d * (M0 * s) ^ d ≤ N0 * (M0 * s) ^ d := by
            calc (badDenseSlice n m s).card * 2 ^ d * (M0 * s) ^ d
                = (badDenseSlice n m s).card * (2 * (M0 * s)) ^ d := by rw [Nat.mul_pow]; ring
              _ ≤ (badDenseSlice n m s).card * n ^ d :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2Ms d)
              _ ≤ (M0 * s) ^ d * N0 := hraw
              _ = N0 * (M0 * s) ^ d := Nat.mul_comm _ _
          exact Nat.le_of_mul_le_mul_right hsc hpos
        exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd_ge)) h2d
      have hcard3 : (Finset.Icc (sqn + 1) r).card ≤ n := by
        rw [Nat.card_Icc]; omega
      have hsc_sum : (∑ s ∈ Finset.Icc (sqn + 1) r, (badDenseSlice n m s).card) * n * n ≤
          N0 * n := by
        calc (∑ s ∈ Finset.Icc (sqn + 1) r, (badDenseSlice n m s).card) * n * n
            = (∑ s ∈ Finset.Icc (sqn + 1) r, (badDenseSlice n m s).card) * n ^ 2 := by ring
          _ ≤ (∑ s ∈ Finset.Icc (sqn + 1) r, (badDenseSlice n m s).card) * 2 ^ (sqn / 4) :=
              Nat.mul_le_mul_left _ hpow_ge
          _ = ∑ s ∈ Finset.Icc (sqn + 1) r, (badDenseSlice n m s).card * 2 ^ (sqn / 4) :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ _s ∈ Finset.Icc (sqn + 1) r, N0 := Finset.sum_le_sum hterm
          _ = (Finset.Icc (sqn + 1) r).card * N0 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ n * N0 := Nat.mul_le_mul_right N0 hcard3
          _ = N0 * n := Nat.mul_comm _ _
      exact Nat.le_of_mul_le_mul_right hsc_sum hn
    calc (badDenseGraphs n m r).card * n
        ≤ (∑ s ∈ Finset.Icc 4 r, (badDenseSlice n m s).card) * n := Nat.mul_le_mul_right n hsum_le
      _ ≤ ((∑ s ∈ Finset.Icc 4 (min r 7), (badDenseSlice n m s).card) +
            (∑ s ∈ Finset.Icc 8 (min r sqn), (badDenseSlice n m s).card) +
            (∑ s ∈ Finset.Icc (sqn + 1) r, (badDenseSlice n m s).card)) * n :=
          Nat.mul_le_mul_right n hsplit
      _ = (∑ s ∈ Finset.Icc 4 (min r 7), (badDenseSlice n m s).card) * n +
          (∑ s ∈ Finset.Icc 8 (min r sqn), (badDenseSlice n m s).card) * n +
          (∑ s ∈ Finset.Icc (sqn + 1) r, (badDenseSlice n m s).card) * n := by ring
      _ ≤ 196 * M0 ^ 2 * N0 + M0 ^ 3 * N0 + N0 :=
          Nat.add_le_add (Nat.add_le_add hpart1 hpart2) hpart3
      _ = (196 * M0 ^ 2 + M0 ^ 3 + 1) * N0 := by ring
      _ ≤ graphBadConst Δ * N0 :=
          Nat.mul_le_mul_right N0 (le_trans (by dsimp only [M0]; omega) (le_max_left _ 65536))

/-! ## Section 4: Main BCMM Random-Graph Theorem & Sharp `k = 2` vs. `k = 3` Transition -/

/-- Good event of `m = Δ · n`-edge random graphs `E : EdgeSeq n (Δ * n)` that are simultaneously
non-`k`-colorable and `(graphLinRadius Δ n, 5, 4)`-subcritical edge-sparse. -/
noncomputable def goodRandomKColorGraphs (n k Δ : Nat) : Finset (EdgeSeq n (Δ * n)) := by
  classical
  exact ((Finset.univ : Finset (EdgeSeq n (Δ * n))) \ kColorableGraphs n k (Δ * n)) \
    badDenseGraphs n (Δ * n) (graphLinRadius Δ n)

/-- Combined `O(1 / n)` bad-event constant for `goodRandomKColorGraphs n k Δ`. -/
def bcmmGoodBadConst (k Δ : Nat) : Nat :=
  kColorUnsatBadConst k Δ + graphBadConst Δ

/-- Explicit linear width constant `48 * graphM0 Δ` for random `k`-coloring (`k ≥ 3`). -/
def bcmmWidthConst (Δ : Nat) : Nat :=
  48 * graphM0 Δ

/-- Explicit linear `TreeRes` size exponent constant `96 * graphM0 Δ`. -/
def bcmmTreeSizeConst (Δ : Nat) : Nat :=
  96 * graphM0 Δ

/-- Explicit linear `DAGRes` size exponent constant `294912 * k * (graphM0 Δ) ^ 2`. -/
def bcmmDAGSizeConst (k Δ : Nat) : Nat :=
  294912 * k * (graphM0 Δ) ^ 2

/-- Minimum vertex threshold `96 * k * graphM0 Δ` for the linear-regime BCMM bounds. -/
def bcmmRandomThreshold (k Δ : Nat) : Nat :=
  96 * k * graphM0 Δ

/-- Simultaneous `1 - O(1 / n)` concentration for `goodRandomKColorGraphs n k Δ`. -/
theorem goodRandomKColorGraphs_simultaneous_whp {n k Δ : Nat} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hΔ : (k : ℝ) * Real.log (k : ℝ) ≤ (Δ : ℝ)) :
    (Finset.univ \ goodRandomKColorGraphs n k Δ).card * n ≤
      bcmmGoodBadConst k Δ * Fintype.card (EdgeSeq n (Δ * n)) := by
  classical
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) :=
    lt_of_lt_of_le (mul_pos (by positivity) (Real.log_pos hk_gt1)) hΔ
  have hΔ1 : 1 ≤ Δ := by
    by_contra h0
    have : Δ = 0 := by omega
    subst this
    norm_num at hΔ_pos_R
  have hsub : Finset.univ \ goodRandomKColorGraphs n k Δ ⊆
      kColorableGraphs n k (Δ * n) ∪ badDenseGraphs n (Δ * n) (graphLinRadius Δ n) := by
    intro E hE
    simp only [goodRandomKColorGraphs, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union] at hE ⊢
    tauto
  have h1 := random_graph_kcolor_unsat_O_inv_n hn hk hΔ
  have h2 := badDenseGraphs_card_linear_O_inv_n (n := n) (m := Δ * n) (Δ := Δ) hn hΔ1 (Nat.le_refl _)
  calc (Finset.univ \ goodRandomKColorGraphs n k Δ).card * n
      ≤ (kColorableGraphs n k (Δ * n) ∪ badDenseGraphs n (Δ * n) (graphLinRadius Δ n)).card * n :=
        Nat.mul_le_mul_right n (Finset.card_le_card hsub)
    _ ≤ ((kColorableGraphs n k (Δ * n)).card +
          (badDenseGraphs n (Δ * n) (graphLinRadius Δ n)).card) * n :=
        Nat.mul_le_mul_right n (Finset.card_union_le _ _)
    _ = (kColorableGraphs n k (Δ * n)).card * n +
        (badDenseGraphs n (Δ * n) (graphLinRadius Δ n)).card * n := Nat.add_mul _ _ _
    _ ≤ kColorUnsatBadConst k Δ * Fintype.card (EdgeSeq n (Δ * n)) +
        graphBadConst Δ * Fintype.card (EdgeSeq n (Δ * n)) := Nat.add_le_add h1 h2
    _ = bcmmGoodBadConst k Δ * Fintype.card (EdgeSeq n (Δ * n)) := by
        dsimp only [bcmmGoodBadConst]; ring

/-- Existence of good non-`k`-colorable subcritical graphs whenever `bcmmGoodBadConst k Δ < n`. -/
theorem goodRandomKColorGraphs_nonempty_of_lt {n k Δ : Nat} (hk : 2 ≤ k)
    (hΔ : (k : ℝ) * Real.log (k : ℝ) ≤ (Δ : ℝ))
    (hn : bcmmGoodBadConst k Δ < n) :
    (goodRandomKColorGraphs n k Δ).Nonempty := by
  classical
  have hn2 : 2 ≤ n := by
    have : 2 ≤ bcmmGoodBadConst k Δ := by
      dsimp only [bcmmGoodBadConst, kColorUnsatBadConst]; omega
    omega
  have hbad := goodRandomKColorGraphs_simultaneous_whp (n := n) (by omega) hk hΔ
  have hN0_pos : 0 < Fintype.card (EdgeSeq n (Δ * n)) := by
    rw [card_edgeSeq]
    exact Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
  have hlt : (Finset.univ \ goodRandomKColorGraphs n k Δ).card <
      Fintype.card (EdgeSeq n (Δ * n)) := by
    nlinarith only [hbad, hn, hN0_pos]
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, Finset.sdiff_empty, Finset.card_univ] at hlt
  exact Nat.lt_irrefl _ hlt

/-- **Main BCMM Random-Graph Theorem (`bcmm_random_graph_kcolor_exp_dagRes_lb`):**
for every `k ≥ 3`, every integer edge density `Δ` above the first-moment chromatic threshold
`(k : ℝ) * Real.log (k : ℝ) ≤ (Δ : ℝ)` (average degree `c = 2 * Δ ≥ 2 * k * ln k`), and every
`n ≥ bcmmRandomThreshold k Δ`:
1. The fraction of `k`-colorable graphs in `EdgeSeq n (Δ * n)` decays exponentially as
   `6 ^ Δ * 2 ^ (- n / (k * (k - 1) ^ Δ))`;
2. Outside a bad event of fraction `≤ bcmmGoodBadConst k Δ / n` (`O(1 / n)`), every graph
   `E ∈ goodRandomKColorGraphs n k Δ` is simultaneously non-`k`-colorable (`kColorCNF` and
   `kColorFuncCNF` unsatisfiable), `(graphLinRadius Δ n, 5, 4)`-subcritical edge-sparse, and
   forces:
   - `DAGRes` width `≥ n / bcmmWidthConst Δ` and size `≥ 2 ^ (n / bcmmDAGSizeConst k Δ)` on BOTH
     `kColorCNF E.toGraph k` and `kColorFuncCNF E.toGraph k`,
   - `TreeRes` width `≥ n / bcmmWidthConst Δ` and leaves/size `≥ 2 ^ (n / bcmmTreeSizeConst Δ)`. -/
theorem bcmm_random_graph_kcolor_exp_dagRes_lb {n k Δ : Nat} (hk : 3 ≤ k)
    (hΔ : (k : ℝ) * Real.log (k : ℝ) ≤ (Δ : ℝ))
    (hn : bcmmRandomThreshold k Δ ≤ n) :
    (kColorableGraphs n k (Δ * n)).card * 2 ^ (n / kColorUnsatBase k Δ) ≤
      6 ^ Δ * Fintype.card (EdgeSeq n (Δ * n)) ∧
    (Finset.univ \ goodRandomKColorGraphs n k Δ).card * n ≤
      bcmmGoodBadConst k Δ * Fintype.card (EdgeSeq n (Δ * n)) ∧
    ∀ E ∈ goodRandomKColorGraphs n k Δ,
      ¬ IsKColorable E.toGraph k ∧
      (kColorCNF E.toGraph k).Unsatisfiable ∧
      (kColorFuncCNF E.toGraph k).Unsatisfiable ∧
      IsSubcriticalEdgeSparse E.toGraph (graphLinRadius Δ n) 5 4 ∧
      (∀ π : DAGResProof (kColorCNF E.toGraph k),
        n / bcmmWidthConst Δ ≤ π.width ∧ 2 ^ (n / bcmmDAGSizeConst k Δ) ≤ π.size) ∧
      (∀ π : DAGResProof (kColorFuncCNF E.toGraph k),
        n / bcmmWidthConst Δ ≤ π.width ∧ 2 ^ (n / bcmmDAGSizeConst k Δ) ≤ π.size) ∧
      (∀ t : TreeResProof (kColorCNF E.toGraph k),
        n / bcmmWidthConst Δ ≤ treeResWidth t.tree ∧
        2 ^ (n / bcmmTreeSizeConst Δ) ≤ t.tree.leaves ∧
        2 ^ (n / bcmmTreeSizeConst Δ) ≤ t.tree.size) := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) :=
    lt_of_lt_of_le (mul_pos (by positivity) (Real.log_pos hk_gt1)) hΔ
  have hΔ1 : 1 ≤ Δ := by
    by_contra h0
    have : Δ = 0 := by omega
    subst this
    norm_num at hΔ_pos_R
  have hM01 : 1 ≤ graphM0 Δ := Nat.pow_pos (Nat.mul_pos (by omega) (Nat.pow_pos hΔ1))
  have hn2 : 2 ≤ n := by
    have h1 : 1 ≤ k * graphM0 Δ := Nat.mul_pos (by omega) hM01
    have h2 : 2 ≤ bcmmRandomThreshold k Δ := by
      dsimp only [bcmmRandomThreshold]
      rw [Nat.mul_assoc]
      omega
    omega
  refine ⟨random_graph_kcolor_unsat_exp_decay hn2 (by omega) hΔ,
    goodRandomKColorGraphs_simultaneous_whp (by omega) (by omega) hΔ, fun E hE => ?_⟩
  simp only [goodRandomKColorGraphs, Finset.mem_sdiff, Finset.mem_univ, true_and] at hE
  obtain ⟨hnot_col_mem, hnot_dense⟩ := hE
  have hnot_col : ¬ IsKColorable E.toGraph k := by
    intro hcol
    apply hnot_col_mem
    simp [kColorableGraphs, hcol]
  have hsp : IsSubcriticalEdgeSparse E.toGraph (graphLinRadius Δ n) 5 4 :=
    not_mem_badDenseGraphs_implies_subcritical hnot_dense
  have hCs1 : 1 ≤ 2 * graphM0 Δ := by omega
  have hhn : 48 * k * (2 * graphM0 Δ) ≤ n := by
    have : 48 * k * (2 * graphM0 Δ) = bcmmRandomThreshold k Δ := by
      dsimp only [bcmmRandomThreshold]; ring
    omega
  have hlb := bcmm_linear_5_4_exp_lb_single E.toGraph hk hCs1 (Nat.le_refl _) hhn hsp
  have hw_eq : 24 * (2 * graphM0 Δ) = bcmmWidthConst Δ := by
    dsimp only [bcmmWidthConst]; ring
  have ht_eq : 48 * (2 * graphM0 Δ) = bcmmTreeSizeConst Δ := by
    dsimp only [bcmmTreeSizeConst]; ring
  have hd_eq : 73728 * k * (2 * graphM0 Δ) ^ 2 = bcmmDAGSizeConst k Δ := by
    dsimp only [bcmmDAGSizeConst]; ring
  rw [hw_eq, ht_eq, hd_eq] at hlb
  exact ⟨hnot_col,
    (kColorCNF_unsat_iff_not_kColorable E.toGraph).mpr hnot_col,
    (kColorFuncCNF_unsat_iff_not_kColorable E.toGraph).mpr hnot_col,
    hsp, hlb.1, hlb.2.1, hlb.2.2⟩

/-- Elementary bound `3 * Real.log 3 < 4` (so `Δ ≥ 4`, i.e., average degree `c ≥ 8`, already lies
strictly above the first-moment random `3`-colorability threshold). -/
theorem three_mul_log_three_lt_four : (3 : ℝ) * Real.log 3 < 4 := by
  have h3 : (3 : ℝ) < Real.exp (4 / 3) := by
    have hs := Real.sum_le_exp_of_nonneg (x := (4 : ℝ) / 3) (by norm_num) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    norm_num at hs
    linarith
  have hlog := Real.log_lt_log (by norm_num) h3
  rw [Real.log_exp] at hlog
  linarith

/-- Elementary bound `2 * Real.log 2 < 2` (so `Δ ≥ 2`, i.e., average degree `c ≥ 4`, already lies
strictly above the first-moment random `2`-colorability threshold). -/
theorem two_mul_log_two_lt_two : (2 : ℝ) * Real.log 2 < 2 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    norm_num at hs
    linarith
  have hlog := Real.log_lt_log (by norm_num) h2
  rw [Real.log_exp] at hlog
  linarith

/-- **BCMM Random `3`-Coloring Exponential Lower Bound (`bcmm_random_graph_3color_exp_dagRes_lb`):**
specialization of `bcmm_random_graph_kcolor_exp_dagRes_lb` to `k = 3` and every integer edge
density `Δ ≥ 4` (`m = Δ * n` edges, average degree `c = 2 * Δ ≥ 8 > 6 ln 3`). -/
theorem bcmm_random_graph_3color_exp_dagRes_lb {n Δ : Nat} (hΔ : 4 ≤ Δ)
    (hn : bcmmRandomThreshold 3 Δ ≤ n) :
    (kColorableGraphs n 3 (Δ * n)).card * 2 ^ (n / kColorUnsatBase 3 Δ) ≤
      6 ^ Δ * Fintype.card (EdgeSeq n (Δ * n)) ∧
    (Finset.univ \ goodRandomKColorGraphs n 3 Δ).card * n ≤
      bcmmGoodBadConst 3 Δ * Fintype.card (EdgeSeq n (Δ * n)) ∧
    ∀ E ∈ goodRandomKColorGraphs n 3 Δ,
      ¬ IsKColorable E.toGraph 3 ∧
      (kColorCNF E.toGraph 3).Unsatisfiable ∧
      (kColorFuncCNF E.toGraph 3).Unsatisfiable ∧
      IsSubcriticalEdgeSparse E.toGraph (graphLinRadius Δ n) 5 4 ∧
      (∀ π : DAGResProof (kColorCNF E.toGraph 3),
        n / bcmmWidthConst Δ ≤ π.width ∧ 2 ^ (n / bcmmDAGSizeConst 3 Δ) ≤ π.size) ∧
      (∀ π : DAGResProof (kColorFuncCNF E.toGraph 3),
        n / bcmmWidthConst Δ ≤ π.width ∧ 2 ^ (n / bcmmDAGSizeConst 3 Δ) ≤ π.size) ∧
      (∀ t : TreeResProof (kColorCNF E.toGraph 3),
        n / bcmmWidthConst Δ ≤ treeResWidth t.tree ∧
        2 ^ (n / bcmmTreeSizeConst Δ) ≤ t.tree.leaves ∧
        2 ^ (n / bcmmTreeSizeConst Δ) ≤ t.tree.size) := by
  have hthresh : (3 : ℝ) * Real.log (3 : ℝ) ≤ (Δ : ℝ) := by
    have hΔR : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith [three_mul_log_three_lt_four]
  exact bcmm_random_graph_kcolor_exp_dagRes_lb (by decide : 3 ≤ 3) hthresh hn

/-- **`CDCL + Restarts` Exponential Lower Bound Along Good Random `k`-Coloring Families
(`bcmm_random_graph_cdcl_exp_lb_of_family`):**
any family `E_fam : (n : Nat) → EdgeSeq n (Δ * n)` landing in `goodRandomKColorGraphs n k Δ`
above `bcmmRandomThreshold k Δ` forces unconditional `2 ^ (n / C)` refutation size for every
`CDCL + Restarts` refutation `π : CDCLRefutation (kColorCNF (E_fam n).toGraph k)`. -/
theorem bcmm_random_graph_cdcl_exp_lb_of_family {k Δ : Nat} (hk : 3 ≤ k)
    (hΔ : (k : ℝ) * Real.log (k : ℝ) ≤ (Δ : ℝ))
    (E_fam : (n : Nat) → EdgeSeq n (Δ * n))
    (hgood : ∀ n : Nat, bcmmRandomThreshold k Δ ≤ n → E_fam n ∈ goodRandomKColorGraphs n k Δ) :
    ∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
      ∀ π : CDCLRefutation (kColorCNF (E_fam n).toGraph k), 2 ^ (n / C) ≤ π.size := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hΔ_pos_R : (0 : ℝ) < (Δ : ℝ) :=
    lt_of_lt_of_le (mul_pos (by positivity) (Real.log_pos hk_gt1)) hΔ
  have hΔ1 : 1 ≤ Δ := by
    by_contra h0
    have : Δ = 0 := by omega
    subst this
    norm_num at hΔ_pos_R
  have hM01 : 1 ≤ graphM0 Δ := Nat.pow_pos (Nat.mul_pos (by omega) (Nat.pow_pos hΔ1))
  have hCs1 : 1 ≤ 2 * graphM0 Δ := by omega
  have hfam := bcmm_sparse_family_exp_dagRes_and_cdcl_lb hk hCs1
    (fun n => (E_fam n).toGraph)
    (fun n => edgeCount_toGraph_le (E_fam n))
    (fun n hn => by
      have hE := hgood n hn
      simp only [goodRandomKColorGraphs, Finset.mem_sdiff, Finset.mem_univ, true_and] at hE
      exact not_mem_badDenseGraphs_implies_subcritical hE.2)
  exact hfam.2

/-- **Sharp Random-Graph `k = 2` vs. `k = 3` Phase Transition
(`random_graph_2color_vs_3color_phase_transition`):**
on the exact same finite random-graph space `EdgeSeq n (Δ * n)` at any linear density `Δ ≥ 4`:
1. **At `k = 2` (Bipartiteness):** outside an `O(1 / n)` bad event, every graph is non-`2`-colorable
   AND admits an explicit **width-`2`, linear-size (`≤ 16 * n + 11`)** `DAGRes` refutation;
2. **At `k = 3` (`3`-Colorability):** outside an `O(1 / n)` bad event, every graph is
   non-`3`-colorable AND requires **`Ω(n)` width**, **`2 ^ Ω(n)` `DAGRes` size**, and
   **`2 ^ Ω(n)` `TreeRes` size** (and **`2 ^ Ω(n)` `CDCL + Restarts` size** along every good
   family). -/
theorem random_graph_2color_vs_3color_phase_transition {n Δ : Nat} (hΔ : 4 ≤ Δ)
    (hn : bcmmRandomThreshold 3 Δ ≤ n) :
    ((kColorableGraphs n 2 (Δ * n)).card * n ≤
      kColorUnsatBadConst 2 Δ * Fintype.card (EdgeSeq n (Δ * n)) ∧
    ∀ E ∈ Finset.univ \ kColorableGraphs n 2 (Δ * n),
      ¬ IsKColorable E.toGraph 2 ∧
      ∃ π : DAGResProof (kColorCNF E.toGraph 2), π.width ≤ 2 ∧ π.size ≤ 16 * n + 11) ∧
    ((Finset.univ \ goodRandomKColorGraphs n 3 Δ).card * n ≤
      bcmmGoodBadConst 3 Δ * Fintype.card (EdgeSeq n (Δ * n)) ∧
    ∀ E ∈ goodRandomKColorGraphs n 3 Δ,
      ¬ IsKColorable E.toGraph 3 ∧
      (∀ π : DAGResProof (kColorCNF E.toGraph 3),
        n / bcmmWidthConst Δ ≤ π.width ∧ 2 ^ (n / bcmmDAGSizeConst 3 Δ) ≤ π.size) ∧
      (∀ t : TreeResProof (kColorCNF E.toGraph 3),
        n / bcmmWidthConst Δ ≤ treeResWidth t.tree ∧
        2 ^ (n / bcmmTreeSizeConst Δ) ≤ t.tree.size)) := by
  have hM01 : 1 ≤ graphM0 Δ := Nat.pow_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  have hn1 : 1 ≤ n := by
    have : 1 ≤ bcmmRandomThreshold 3 Δ := by
      dsimp only [bcmmRandomThreshold]
      exact Nat.mul_pos (by omega) hM01
    omega
  have h2thresh : (2 : ℝ) * Real.log (2 : ℝ) ≤ (Δ : ℝ) := by
    have hΔR : (4 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith [two_mul_log_two_lt_two]
  have h3main := bcmm_random_graph_3color_exp_dagRes_lb hΔ hn
  refine ⟨⟨random_graph_kcolor_unsat_O_inv_n hn1 (by decide) h2thresh, fun E hE => ?_⟩,
    ⟨h3main.2.1, fun E hE => ?_⟩⟩
  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hE
    have hnot2 : ¬ IsKColorable E.toGraph 2 := fun h => hE (by simp [kColorableGraphs, h])
    exact ⟨hnot2, twoColorCNF_poly_dagRes hnot2⟩
  · have hrow := h3main.2.2 E hE
    exact ⟨hrow.1, hrow.2.2.2.2.1, fun t => ⟨(hrow.2.2.2.2.2.2 t).1, (hrow.2.2.2.2.2.2 t).2.2⟩⟩

end PNP.BCMMRandomGraphKColorLB
