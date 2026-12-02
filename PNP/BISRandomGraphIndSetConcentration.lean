/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PNP.ABSRWGeneratorLowerBounds
import PNP.BCMMRandomGraphKColorLB
import PNP.BISIndependentSetWidthAndSizeLB
import PNP.BeyersdorffGalesiLauriaCliqueDPLLLB

/-!
# Beame–Impagliazzo–Sabharwal High-Probability Random-Graph Independent-Set Concentration

Formalizes the finite uniform random-graph concentration theorems and main random-graph Resolution
lower bounds of Beame, Impagliazzo, and Sabharwal (*CCC 2001* / *Computational Complexity*
16(3):245–297, 2007) over the uniform finite space `EdgeSeq n (Δ * n)` of `Δ · n`-edge graphs
reused from `PNP.BCMMRandomGraphKColorLB`:

1. **First-Moment Independence-Number Upper Bound (`Section 1`):**
   - Defines `hasIndSetGraphs n k m` (all `E : EdgeSeq n m` with `HasIndSet E.toGraph k`) and proves
     the exact pair-avoidance counting inequality
     `(hasIndSetGraphs n k m).card ≤ Nat.choose n k * (n * (n - 1) - k * (k - 1)) ^ m`.
   - Proves `random_graph_alpha_upper_bound`: for every `2 ≤ Δ`, `2 ≤ k ≤ n`, and
     `(4 * n * Real.log (3 * Δ)) / Δ + 1 ≤ k`,
     `(hasIndSetGraphs n k (Δ * n)).card * 2 ^ k ≤ Fintype.card (EdgeSeq n (Δ * n))`,
     so `α(E.toGraph) < k` (and hence all four CNFs are unsatisfiable) with probability
     `≥ 1 - 2 ^ (- k)`.
   - Defines the explicit integer threshold `bisAlphaK n Δ := (4 * n * (Nat.log2 (3 * Δ) + 1)) / Δ + 2`
     and proves it lies strictly inside the non-trivial window `n / (512 * Δ) ≤ bisAlphaK n Δ ≤ n / 2 + 2`
     for all `Δ ≥ 64`.

2. **Simultaneous Exponential BIS-Sparsity Concentration (`Section 2`):**
   - Defines `bisSparseRadius Δ n := n / (512 * Δ)` and `badBISNbrGraphs n Δ` (all `E : EdgeSeq n (Δ * n)`
     violating `IsBISSparseGraph E.toGraph (bisSparseRadius Δ n) 1 4`).
   - Proves `random_graph_bis_sparse_concentration` by a purely combinatorial union bound over
     `R`-vertex subsets and `L = n / 8` edge slots: for every `1 ≤ Δ` and `8192 * Δ ≤ n`,
     `(badBISNbrGraphs n Δ).card * 2 ^ (n / 4) ≤ Fintype.card (EdgeSeq n (Δ * n))`.

3. **Main BIS (2007) Random-Graph Independent-Set & Vertex-Cover `2 ^ Ω(n)` Lower Bounds
   (`Section 3`):**
   - Defines `goodBISRandomGraphs n k Δ` and proves `goodBISRandomGraphs_exp_whp` and
     `goodBISRandomGraphs_nonempty`: simultaneous `≥ 1 - 2 ^ (- (n / (512 * Δ) - 1))` probability.
   - Proves `bis_random_graph_indSet_res_exp_lb`, `bis_random_graph_vertexCover_res_exp_lb`,
     `bis_random_graph_concrete_k_exp_lb` (`Δ ≥ 64`, `k = bisAlphaK n Δ`), and the `CDCL + Restarts`
     family lift `bis_random_graph_cdcl_exp_lb_of_family`.

4. **Structural Contrasts (`Section 4`):**
   - Proves `bis_random_vs_cliqueCover_and_turan_contrast`: directly contrasts the `2 ^ Ω(n)`
     `DAGRes` / `TreeRes` / `CDCL` lower bounds on `goodBISRandomGraphs` against the polynomial
     `O(n ^ 2)` `DAGRes` collapse on `(k - 1)`-clique-cover graphs (`cliqueUnionGraph`) and the
     `TreeRes` (`n ^ Ω(k)`) vs. `FPTDAGRes` (`2 ^ k · O(k ^ 2 · n ^ 2)`) separation on Turán
     `k`-clique formulas (`turanCliqueFam`).

## References

- Paul Beame, Russell Impagliazzo, and Ashish Sabharwal (2007), *"The Resolution Complexity of
  Independent Sets and Vertex Covers in Random Graphs"*, *Computational Complexity*
  16(3):245–297 (`doi:10.1007/s00037-007-0230-0`; conf. *CCC 2001*).
- Paul Beame, Joseph C. Culberson, David G. Mitchell, and Cristopher Moore (2005),
  *"The Resolution Complexity of Random Graph `k`-Colorability"*, *Discrete Applied Mathematics*
  153(1–3):25–47 (`doi:10.1016/j.dam.2005.05.004`).
- Olaf Beyersdorff, Nicola Galesi, and Massimo Lauria (2013), *"Parameterized complexity of DPLL
  search procedures"*, *ACM Trans. Comput. Logic* 14(3):Article 20.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BISRandomGraphIndSetConcentration

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.BCMMSubcriticalColoringWidthLB
open PNP.BCMMRandomGraphKColorLB
open PNP.ABSRWGenerator (succ_pow_le_three_mul_pow)
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.BISIndependentSetWidthAndSizeLB
open PNP.CDCLAssertingLearningCore (CDCLRefutation)
open PNP.ParameterizedProofSystemsCore (InFPTDAGRes InFPTTreeRes)
open PNP.BeyersdorffGalesiLauriaCliqueDPLLLB

/-! ## Section 1: First-Moment Independence-Number Upper Bound on `EdgeSeq n (Δ * n)` -/

private theorem pow_self_le_three_pow_mul_fact_local (s : Nat) :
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
              rw [Nat.pow_succ, Nat.factorial_succ]; ring

private theorem choose_mul_pow_le_three_mul_pow_local (N s : Nat) :
    Nat.choose N s * s ^ s ≤ (3 * N) ^ s := by
  have hdesc : Nat.choose N s * Nat.factorial s ≤ N ^ s := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N s
  calc Nat.choose N s * s ^ s
      ≤ Nat.choose N s * (3 ^ s * Nat.factorial s) :=
        Nat.mul_le_mul_left _ (pow_self_le_three_pow_mul_fact_local s)
    _ = 3 ^ s * (Nat.choose N s * Nat.factorial s) := by ring
    _ ≤ 3 ^ s * N ^ s := Nat.mul_le_mul_left _ hdesc
    _ = (3 * N) ^ s := (Nat.mul_pow 3 N s).symm

/-- Event of `m`-edge random graphs `E : EdgeSeq n m` containing an independent set of size `k`. -/
noncomputable def hasIndSetGraphs (n k m : Nat) : Finset (EdgeSeq n m) := by
  classical
  exact (Finset.univ : Finset (EdgeSeq n m)).filter fun E => HasIndSet E.toGraph k

/-- Ordered distinct vertex pairs on `Fin n` that do NOT have both endpoints inside `S`. -/
def avoidPairs (n : Nat) (S : Finset (Fin n)) : Finset (DistinctPair n) :=
  (Finset.univ : Finset (DistinctPair n)).filter fun p => ¬ (p.val.1 ∈ S ∧ p.val.2 ∈ S)

/-- `S` is an independent set of `E.toGraph` iff every sampled edge in `E` lies in `avoidPairs n S`. -/
theorem isIndSet_toGraph_iff_forall_avoidPairs {n m : Nat} (E : EdgeSeq n m) (S : Finset (Fin n)) :
    IsIndSet E.toGraph S ↔ ∀ i : Fin m, E i ∈ avoidPairs n S := by
  constructor
  · intro hS i
    simp only [avoidPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨h1, h2⟩
    have hadj : E.toGraph.adj (E i).val.1 (E i).val.2 = true :=
      (E.toGraph_adj_iff _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    have hf := hS _ h1 _ h2
    rw [hadj] at hf; cases hf
  · intro hall u hu v hv
    cases hadj : E.toGraph.adj u v with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (E.toGraph_adj_iff u v).mp hadj
        · have hi := hall i
          simp only [avoidPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi ⟨h1 ▸ hu, h2 ▸ hv⟩
        · have hi := hall i
          simp only [avoidPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact hi ⟨h1 ▸ hv, h2 ▸ hu⟩

/-- Exact cardinality of `avoidPairs n S`: `n * (n - 1) - S.card * (S.card - 1)`. -/
theorem card_avoidPairs (n : Nat) (S : Finset (Fin n)) :
    (avoidPairs n S).card = n * (n - 1) - S.card * (S.card - 1) := by
  classical
  let inS : Finset (DistinctPair n) :=
    (Finset.univ : Finset (DistinctPair n)).filter fun p => p.val.1 ∈ S ∧ p.val.2 ∈ S
  have hinS_card : inS.card = S.card * (S.card - 1) := by
    let pairsS : Finset (Fin n × Fin n) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
    have hbij : inS.card = pairsS.card := by
      refine Finset.card_bij (fun p _ => p.val) ?_ ?_ ?_
      · intro p hp
        simp only [inS, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp [pairsS, hp, p.property]
      · intro p₁ _ p₂ _ h; exact Subtype.ext h
      · intro p hp
        simp only [pairsS, Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨⟨p, hp.2⟩, by simp [inS, hp.1], rfl⟩
    have hdiag : ((S ×ˢ S).filter fun p => p.1 = p.2).card = S.card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
        exact Prod.ext h (hp₁.2.symm.trans (h.trans hp₂.2))
      · intro v hv; exact ⟨(v, v), by simp [hv], rfl⟩
    have hpart : ((S ×ˢ S).filter fun p => p.1 = p.2).card + pairsS.card = (S ×ˢ S).card := by
      have hd : Disjoint ((S ×ˢ S).filter fun p => p.1 = p.2) pairsS :=
        Finset.disjoint_left.mpr fun p hp1 hp2 => (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
      have hu : ((S ×ˢ S).filter fun p => p.1 = p.2) ∪ pairsS = S ×ˢ S := by
        ext p; simp only [pairsS, Finset.mem_union, Finset.mem_filter]
        by_cases h : p.1 = p.2 <;> simp [h]
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hprod : (S ×ˢ S).card = S.card * S.card := Finset.card_product S S
    have hsub : S.card * S.card - S.card = S.card * (S.card - 1) := by
      cases hc : S.card with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; rw [Nat.mul_succ]; omega
    rw [hbij]; omega
  have hpart : (avoidPairs n S).card + inS.card = n * (n - 1) := by
    have hd : Disjoint (avoidPairs n S) inS :=
      Finset.disjoint_left.mpr fun p hp1 hp2 =>
        (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hu : avoidPairs n S ∪ inS = Finset.univ := by
      ext p; simp only [avoidPairs, inS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact (Classical.em _).symm
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, card_distinctPair]
  omega

/-- Exact finite first-moment union bound for `hasIndSetGraphs n k m`:
`(hasIndSetGraphs n k m).card ≤ Nat.choose n k * (n * (n - 1) - k * (k - 1)) ^ m`. -/
theorem hasIndSetGraphs_card_le (n k m : Nat) :
    (hasIndSetGraphs n k m).card ≤ Nat.choose n k * (n * (n - 1) - k * (k - 1)) ^ m := by
  classical
  let slices := (Finset.univ : Finset (Fin n)).powersetCard k
  have hsub : hasIndSetGraphs n k m ⊆
      slices.biUnion (fun S => Fintype.piFinset (fun _ : Fin m => avoidPairs n S)) := by
    intro E hE
    simp only [hasIndSetGraphs, Finset.mem_filter, Finset.mem_univ, true_and] at hE
    obtain ⟨S, hScard, hSind⟩ := hE
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    exact (isIndSet_toGraph_iff_forall_avoidPairs E S).mp hSind
  calc (hasIndSetGraphs n k m).card
      ≤ (slices.biUnion (fun S => Fintype.piFinset (fun _ : Fin m => avoidPairs n S))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ S ∈ slices, (Fintype.piFinset (fun _ : Fin m => avoidPairs n S)).card :=
        Finset.card_biUnion_le
    _ = ∑ _S ∈ slices, (n * (n - 1) - k * (k - 1)) ^ m := by
        refine Finset.sum_congr rfl fun S hS => ?_
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          card_avoidPairs, hScard]
    _ = slices.card * (n * (n - 1) - k * (k - 1)) ^ m := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = Nat.choose n k * (n * (n - 1) - k * (k - 1)) ^ m := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem real_one_le_log_three_mul {Δ : Nat} (hΔ : 2 ≤ Δ) :
    (1 : ℝ) ≤ Real.log (3 * (Δ : ℝ)) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (- (1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (- (1 / 2 : ℝ))]
  have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul : Real.exp (- (1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have he4 : Real.exp 1 ≤ 4 := by
    have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h3Δ : (4 : ℝ) ≤ 3 * (Δ : ℝ) := by
    have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have := Real.log_le_log (Real.exp_pos 1) (le_trans he4 h3Δ)
  rwa [Real.log_exp] at this

/-- **First-Moment Independence-Number Concentration (`random_graph_alpha_upper_bound`):**
for all `2 ≤ Δ`, `2 ≤ k ≤ n`, and `(4 * n * Real.log (3 * Δ)) / Δ + 1 ≤ k`, the fraction of
`m = Δ · n`-edge random graphs `E : EdgeSeq n (Δ * n)` containing a `k`-independent set is at
most `2 ^ (- k)`. -/
theorem random_graph_alpha_upper_bound {n k Δ : Nat} (hΔ : 2 ≤ Δ) (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hk_thr : (4 * (n : ℝ) * Real.log (3 * (Δ : ℝ))) / (Δ : ℝ) + 1 ≤ (k : ℝ)) :
    (hasIndSetGraphs n k (Δ * n)).card * 2 ^ k ≤ Fintype.card (EdgeSeq n (Δ * n)) := by
  have hn2 : 2 ≤ n := le_trans hk2 hkn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hΔR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hnm1_pos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have hnm1R : (0 : ℝ) < ((n * (n - 1) : Nat) : ℝ) := by exact_mod_cast hnm1_pos
  have hkk_le : k * (k - 1) ≤ n * (n - 1) := Nat.mul_le_mul hkn (Nat.sub_le_sub_right hkn 1)
  have hlog_ge_one : (1 : ℝ) ≤ Real.log (3 * (Δ : ℝ)) := real_one_le_log_three_mul hΔ
  have hlog_pos : 0 < Real.log (3 * (Δ : ℝ)) := by linarith
  have hk_ge_div : (n : ℝ) / (Δ : ℝ) ≤ (k : ℝ) := by
    have h1 : (n : ℝ) / (Δ : ℝ) ≤ (4 * (n : ℝ) * Real.log (3 * (Δ : ℝ))) / (Δ : ℝ) := by
      rw [div_le_div_iff_of_pos_right hΔR]
      nlinarith
    linarith
  have h6nk_le : 6 * (n : ℝ) / (k : ℝ) ≤ (3 * (Δ : ℝ)) ^ 2 := by
    have h1 : 6 * (n : ℝ) / (k : ℝ) ≤ 6 * (Δ : ℝ) := by
      rw [div_le_iff₀ hkR]
      have hmul : (n : ℝ) ≤ (k : ℝ) * (Δ : ℝ) := (div_le_iff₀ hΔR).mp hk_ge_div
      linarith
    have hΔ2 : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    nlinarith
  have hlog_le : Real.log (6 * (n : ℝ) / (k : ℝ)) ≤ (Δ : ℝ) * ((k : ℝ) - 1) / (n : ℝ) := by
    have h6pos : 0 < 6 * (n : ℝ) / (k : ℝ) := by positivity
    have hA : Real.log (6 * (n : ℝ) / (k : ℝ)) ≤ 2 * Real.log (3 * (Δ : ℝ)) := by
      calc Real.log (6 * (n : ℝ) / (k : ℝ))
          ≤ Real.log ((3 * (Δ : ℝ)) ^ 2) := Real.log_le_log h6pos h6nk_le
        _ = 2 * Real.log (3 * (Δ : ℝ)) := by rw [Real.log_pow]; ring
    have hB : 4 * Real.log (3 * (Δ : ℝ)) ≤ (Δ : ℝ) * ((k : ℝ) - 1) / (n : ℝ) := by
      rw [le_div_iff₀ hnR]
      have hmul : 4 * (n : ℝ) * Real.log (3 * (Δ : ℝ)) ≤ ((k : ℝ) - 1) * (Δ : ℝ) :=
        (div_le_iff₀ hΔR).mp (by linarith)
      linarith
    linarith
  have hbase_le : 6 * (n : ℝ) / (k : ℝ) ≤ Real.exp ((Δ : ℝ) * ((k : ℝ) - 1) / (n : ℝ)) := by
    have h6pos : 0 < 6 * (n : ℝ) / (k : ℝ) := by positivity
    calc 6 * (n : ℝ) / (k : ℝ) = Real.exp (Real.log (6 * (n : ℝ) / (k : ℝ))) :=
          (Real.exp_log h6pos).symm
      _ ≤ Real.exp ((Δ : ℝ) * ((k : ℝ) - 1) / (n : ℝ)) := Real.exp_le_exp.mpr hlog_le
  have hexp_pow : (6 * (n : ℝ) / (k : ℝ)) ^ k ≤
      Real.exp (((Δ * n : Nat) : ℝ) * ((k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ)) := by
    have h6nn : 0 ≤ 6 * (n : ℝ) / (k : ℝ) := by positivity
    have harg : (k : ℝ) * ((Δ : ℝ) * ((k : ℝ) - 1) / (n : ℝ)) ≤
        ((Δ * n : Nat) : ℝ) * ((k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ) := by
      have hk1 : ((k - 1 : Nat) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      have hn1 : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      push_cast
      rw [hk1, hn1]
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      have h1 : (k : ℝ) * ((Δ : ℝ) * ((k : ℝ) - 1) / (n : ℝ)) =
          (Δ : ℝ) * (k : ℝ) * ((k : ℝ) - 1) / (n : ℝ) := by ring
      have h2 : (Δ : ℝ) * (n : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) =
          (Δ : ℝ) * (k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) - 1) := by
        field_simp [hnR.ne', hn1_pos.ne']
      rw [h1, h2]
      rw [div_le_div_iff₀ hnR hn1_pos]
      have hnum_nn : 0 ≤ (Δ : ℝ) * (k : ℝ) * ((k : ℝ) - 1) := by
        have hk1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        exact mul_nonneg (mul_nonneg hΔR.le hkR.le) hk1_nn
      nlinarith
    calc (6 * (n : ℝ) / (k : ℝ)) ^ k
        ≤ (Real.exp ((Δ : ℝ) * ((k : ℝ) - 1) / (n : ℝ))) ^ k := pow_le_pow_left₀ h6nn hbase_le k
      _ = Real.exp ((k : ℝ) * ((Δ : ℝ) * ((k : ℝ) - 1) / (n : ℝ))) := (Real.exp_nat_mul _ k).symm
      _ ≤ Real.exp (((Δ * n : Nat) : ℝ) * ((k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ)) :=
          Real.exp_le_exp.mpr harg
  have hchoose_real : (Nat.choose n k : ℝ) * (2 : ℝ) ^ k ≤ (6 * (n : ℝ) / (k : ℝ)) ^ k := by
    have hnat := choose_mul_pow_le_three_mul_pow_local n k
    have hR : (Nat.choose n k : ℝ) * (k : ℝ) ^ k ≤ (3 * (n : ℝ)) ^ k := by exact_mod_cast hnat
    have hk_pow_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hkR k
    have hdiv : (Nat.choose n k : ℝ) ≤ (3 * (n : ℝ) / (k : ℝ)) ^ k := by
      rw [div_pow, le_div_iff₀ hk_pow_pos]; exact hR
    calc (Nat.choose n k : ℝ) * (2 : ℝ) ^ k
        ≤ (3 * (n : ℝ) / (k : ℝ)) ^ k * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (3 * (n : ℝ) / (k : ℝ) * 2) ^ k := (mul_pow _ _ k).symm
      _ = (6 * (n : ℝ) / (k : ℝ)) ^ k := by congr 1; ring
  have hratio_pow :
      (((n * (n - 1) - k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ)) ^ (Δ * n) ≤
      Real.exp (- (((Δ * n : Nat) : ℝ) * ((k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ))) := by
    have hstep : ((n * (n - 1) - k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ) ≤
        Real.exp (- (((k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ))) := by
      have hsubR : ((n * (n - 1) - k * (k - 1) : Nat) : ℝ) =
          ((n * (n - 1) : Nat) : ℝ) - ((k * (k - 1) : Nat) : ℝ) := by
        rw [Nat.cast_sub hkk_le]
      rw [hsubR, sub_div, div_self hnm1R.ne']
      linarith [Real.add_one_le_exp (- (((k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ)))]
    have hnn : 0 ≤ ((n * (n - 1) - k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ) := by positivity
    calc _ ≤ (Real.exp (- (((k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ)))) ^ (Δ * n) :=
          pow_le_pow_left₀ hnn hstep (Δ * n)
      _ = Real.exp (((Δ * n : Nat) : ℝ) * (- (((k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ)))) :=
          (Real.exp_nat_mul _ (Δ * n)).symm
      _ = Real.exp (- (((Δ * n : Nat) : ℝ) * ((k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ))) := by
          congr 1; ring
  have hreal_final :
      ((hasIndSetGraphs n k (Δ * n)).card : ℝ) * (2 : ℝ) ^ k ≤
      ((n * (n - 1) : Nat) : ℝ) ^ (Δ * n) := by
    have hcardR : ((hasIndSetGraphs n k (Δ * n)).card : ℝ) ≤
        (Nat.choose n k : ℝ) * ((n * (n - 1) - k * (k - 1) : Nat) : ℝ) ^ (Δ * n) := by
      exact_mod_cast hasIndSetGraphs_card_le n k (Δ * n)
    have hden_pos : (0 : ℝ) < ((n * (n - 1) : Nat) : ℝ) ^ (Δ * n) := pow_pos hnm1R _
    rw [← div_le_one hden_pos]
    calc ((hasIndSetGraphs n k (Δ * n)).card : ℝ) * (2 : ℝ) ^ k / ((n * (n - 1) : Nat) : ℝ) ^ (Δ * n)
        ≤ ((Nat.choose n k : ℝ) * (2 : ℝ) ^ k) *
            (((n * (n - 1) - k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ)) ^ (Δ * n) := by
          rw [div_pow]
          have h1 := mul_le_mul_of_nonneg_right hcardR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
          have h2 := div_le_div_of_nonneg_right h1 hden_pos.le
          have hEq : (Nat.choose n k : ℝ) * ((n * (n - 1) - k * (k - 1) : Nat) : ℝ) ^ (Δ * n) * (2 : ℝ) ^ k /
              ((n * (n - 1) : Nat) : ℝ) ^ (Δ * n) =
              ((Nat.choose n k : ℝ) * (2 : ℝ) ^ k) *
                (((n * (n - 1) - k * (k - 1) : Nat) : ℝ) ^ (Δ * n) / ((n * (n - 1) : Nat) : ℝ) ^ (Δ * n)) := by
            ring
          linarith
      _ ≤ (6 * (n : ℝ) / (k : ℝ)) ^ k *
            Real.exp (- (((Δ * n : Nat) : ℝ) * ((k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ))) :=
          mul_le_mul hchoose_real hratio_pow (by positivity) (by positivity)
      _ ≤ Real.exp (((Δ * n : Nat) : ℝ) * ((k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ)) *
            Real.exp (- (((Δ * n : Nat) : ℝ) * ((k * (k - 1) : Nat) : ℝ) / ((n * (n - 1) : Nat) : ℝ))) :=
          mul_le_mul_of_nonneg_right hexp_pow (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [card_edgeSeq]
  exact_mod_cast hreal_final

/-- Explicit integer independence-number threshold `bisAlphaK n Δ := (4 * n * (Nat.log2 (3 * Δ) + 1)) / Δ + 2`,
strictly above `(4 * n * Real.log (3 * Δ)) / Δ + 1` for every `Δ ≥ 1`. -/
def bisAlphaK (n Δ : Nat) : Nat :=
  (4 * n * (Nat.log2 (3 * Δ) + 1)) / Δ + 2

/-- `bisAlphaK n Δ` always exceeds the real-logarithm first-moment threshold
`(4 * n * Real.log (3 * Δ)) / Δ + 1`. -/
theorem bisAlphaK_ge_log_threshold {n Δ : Nat} (hΔ : 1 ≤ Δ) :
    (4 * (n : ℝ) * Real.log (3 * (Δ : ℝ))) / (Δ : ℝ) + 1 ≤ (bisAlphaK n Δ : ℝ) := by
  have hlt_pow : 3 * Δ < 2 ^ (Nat.log2 (3 * Δ) + 1) :=
    (Nat.log2_lt (by omega : 3 * Δ ≠ 0)).mp (Nat.lt_succ_self _)
  have hlog_le : Real.log (3 * (Δ : ℝ)) ≤ (Nat.log2 (3 * Δ) : ℝ) + 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3Δ_pos : (0 : ℝ) < 3 * (Δ : ℝ) := by exact_mod_cast (by omega : 0 < 3 * Δ)
    have hleR : 3 * (Δ : ℝ) ≤ Real.exp ((Nat.log2 (3 * Δ) + 1 : Nat) : ℝ) := by
      calc 3 * (Δ : ℝ) ≤ ((2 ^ (Nat.log2 (3 * Δ) + 1) : Nat) : ℝ) := by exact_mod_cast hlt_pow.le
        _ = (2 : ℝ) ^ (Nat.log2 (3 * Δ) + 1) := by push_cast; rfl
        _ ≤ (Real.exp 1) ^ (Nat.log2 (3 * Δ) + 1) := pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp (((Nat.log2 (3 * Δ) + 1 : Nat) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
        _ = Real.exp ((Nat.log2 (3 * Δ) + 1 : Nat) : ℝ) := by rw [mul_one]
    have h : Real.log (3 * (Δ : ℝ)) ≤ ((Nat.log2 (3 * Δ) + 1 : Nat) : ℝ) := by
      calc Real.log (3 * (Δ : ℝ))
          ≤ Real.log (Real.exp ((Nat.log2 (3 * Δ) + 1 : Nat) : ℝ)) := Real.log_le_log h3Δ_pos hleR
        _ = ((Nat.log2 (3 * Δ) + 1 : Nat) : ℝ) := Real.log_exp _
    push_cast at h
    exact h
  have hΔR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ
  have hdiv_gt : 4 * (n : ℝ) * ((Nat.log2 (3 * Δ) : ℝ) + 1) / (Δ : ℝ) ≤
      (((4 * n * (Nat.log2 (3 * Δ) + 1)) / Δ : Nat) : ℝ) + 1 := by
    have hlt := Nat.lt_div_mul_add (a := 4 * n * (Nat.log2 (3 * Δ) + 1)) (b := Δ) hΔ
    have hR : ((4 * n * (Nat.log2 (3 * Δ) + 1) : Nat) : ℝ) ≤
        ((((4 * n * (Nat.log2 (3 * Δ) + 1)) / Δ : Nat) : ℝ) + 1) * (Δ : ℝ) := by
      have : 4 * n * (Nat.log2 (3 * Δ) + 1) ≤ ((4 * n * (Nat.log2 (3 * Δ) + 1)) / Δ + 1) * Δ := by
        linarith
      exact_mod_cast this
    have hdiv := (div_le_iff₀ hΔR).mpr hR
    push_cast at hdiv
    exact hdiv
  have hstep : 4 * (n : ℝ) * Real.log (3 * (Δ : ℝ)) / (Δ : ℝ) ≤
      4 * (n : ℝ) * ((Nat.log2 (3 * Δ) : ℝ) + 1) / (Δ : ℝ) := by
    rw [div_le_div_iff_of_pos_right hΔR]
    nlinarith
  dsimp only [bisAlphaK]
  push_cast
  linarith

/-- For every `Δ ≥ 64` and `4 ≤ n`, `bisAlphaK n Δ` lies in the non-trivial window
`max 2 (n / (512 * Δ)) ≤ bisAlphaK n Δ ≤ n / 2 + 2 ≤ n`. -/
theorem bisAlphaK_bounds {n Δ : Nat} (hΔ : 64 ≤ Δ) (hn : 4 ≤ n) :
    2 ≤ bisAlphaK n Δ ∧ n / (512 * Δ) ≤ bisAlphaK n Δ ∧ bisAlphaK n Δ ≤ n / 2 + 2 ∧ bisAlphaK n Δ ≤ n := by
  have h2_ge : 2 ≤ bisAlphaK n Δ := Nat.le_add_left 2 _
  have hlo : n / (512 * Δ) ≤ bisAlphaK n Δ := by
    dsimp only [bisAlphaK]
    have h1 : n / (512 * Δ) ≤ n / Δ := Nat.div_le_div_left (by omega) (by omega)
    have h2 : n ≤ 4 * n * (Nat.log2 (3 * Δ) + 1) := by
      have hpos : 1 ≤ 4 * (Nat.log2 (3 * Δ) + 1) := by omega
      calc n = n * 1 := (Nat.mul_one n).symm
        _ ≤ n * (4 * (Nat.log2 (3 * Δ) + 1)) := Nat.mul_le_mul_left n hpos
        _ = 4 * n * (Nat.log2 (3 * Δ) + 1) := by ring
    have h3 : n / Δ ≤ (4 * n * (Nat.log2 (3 * Δ) + 1)) / Δ := Nat.div_le_div_right h2
    omega
  have hpow : ∀ m : Nat, 8 ≤ m → 24 * m + 21 < 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        rw [Nat.pow_succ]; omega
  have hlog_ub : Nat.log2 (3 * Δ) + 1 ≤ Δ / 8 := by
    set m := Δ / 8
    have hm8 : 8 ≤ m := by omega
    have h3Δ_lt : 3 * Δ < 2 ^ m := by
      have hΔle : Δ ≤ 8 * m + 7 := by omega
      have h1 := hpow m hm8
      omega
    have hlog_lt : Nat.log2 (3 * Δ) < m := (Nat.log2_lt (by omega : 3 * Δ ≠ 0)).mpr h3Δ_lt
    omega
  have hhi : bisAlphaK n Δ ≤ n / 2 + 2 := by
    dsimp only [bisAlphaK]
    have hmul : 4 * (Nat.log2 (3 * Δ) + 1) ≤ Δ / 2 := by omega
    have hnum : 4 * n * (Nat.log2 (3 * Δ) + 1) ≤ Δ * (n / 2) + (Δ - 1) := by
      have h1 : 4 * n * (Nat.log2 (3 * Δ) + 1) = n * (4 * (Nat.log2 (3 * Δ) + 1)) := by ring
      have h2 : n * (4 * (Nat.log2 (3 * Δ) + 1)) ≤ n * (Δ / 2) := Nat.mul_le_mul_left n hmul
      have h3 : 2 * (n * (Δ / 2)) ≤ n * Δ := by
        calc 2 * (n * (Δ / 2)) = n * (2 * (Δ / 2)) := by ring
          _ ≤ n * Δ := Nat.mul_le_mul_left n (by omega)
      have h4 : n * Δ ≤ (2 * (n / 2) + 1) * Δ := Nat.mul_le_mul_right Δ (by omega)
      have h5 : (2 * (n / 2) + 1) * Δ = 2 * (Δ * (n / 2)) + Δ := by ring
      omega
    have hdiv : (4 * n * (Nat.log2 (3 * Δ) + 1)) / Δ ≤ n / 2 :=
      (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < Δ)).mpr hnum
    omega
  exact ⟨h2_ge, hlo, hhi, by omega⟩

/-! ## Section 2: Simultaneous Exponential BIS-Sparsity Concentration -/

/-- Linear BIS sparsity radius `n / (512 * Δ)` matching `bis_indSet_dagRes_exp_lb` and
`bis_vertexCover_dagRes_exp_lb`. -/
def bisSparseRadius (Δ n : Nat) : Nat :=
  n / (512 * Δ)

/-- Bad event of `Δ · n`-edge random graphs violating `IsBISSparseGraph E.toGraph (n / (512 * Δ)) 1 4`. -/
noncomputable def badBISNbrGraphs (n Δ : Nat) : Finset (EdgeSeq n (Δ * n)) := by
  classical
  exact (Finset.univ : Finset (EdgeSeq n (Δ * n))).filter fun E =>
    ¬ IsBISSparseGraph E.toGraph (bisSparseRadius Δ n) 1 4

/-- Ordered distinct vertex pairs having at least one endpoint in `I`. -/
def hitPairs (n : Nat) (I : Finset (Fin n)) : Finset (DistinctPair n) :=
  (Finset.univ : Finset (DistinctPair n)).filter fun p => p.val.1 ∈ I ∨ p.val.2 ∈ I

private theorem card_hitPairs_le (n : Nat) (I : Finset (Fin n)) :
    (hitPairs n I).card ≤ 2 * I.card * (n - 1) := by
  classical
  let L1 : Finset (DistinctPair n) := (Finset.univ : Finset (DistinctPair n)).filter fun p => p.val.1 ∈ I
  let L2 : Finset (DistinctPair n) := (Finset.univ : Finset (DistinctPair n)).filter fun p => p.val.2 ∈ I
  have hsub : hitPairs n I ⊆ L1 ∪ L2 := by
    intro p hp
    simp only [hitPairs, L1, L2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  have hL1_card : L1.card = I.card * (n - 1) := by
    have hbi : L1 = I.biUnion (fun u =>
        (Finset.univ : Finset (DistinctPair n)).filter fun p => p.val.1 = u) := by
      ext p; simp [L1]
    rw [hbi, Finset.card_biUnion]
    · calc ∑ u ∈ I, ((Finset.univ : Finset (DistinctPair n)).filter fun p => p.val.1 = u).card
          = ∑ _u ∈ I, (n - 1) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              have hbij : ((Finset.univ : Finset (DistinctPair n)).filter fun p => p.val.1 = u).card =
                  ((Finset.univ : Finset (Fin n)).erase u).card := by
                refine Finset.card_bij (fun p _ => p.val.2) ?_ ?_ ?_
                · intro p hp
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
                  exact Finset.mem_erase.mpr ⟨fun h => p.property (hp.trans h.symm), Finset.mem_univ _⟩
                · intro p₁ hp₁ p₂ hp₂ h
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
                  exact Subtype.ext (Prod.ext (hp₁.trans hp₂.symm) h)
                · intro v hv
                  obtain ⟨hne, _⟩ := Finset.mem_erase.mp hv
                  exact ⟨⟨(u, v), hne.symm⟩, by simp, rfl⟩
              rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        _ = I.card * (n - 1) := by rw [Finset.sum_const, smul_eq_mul]
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hL2_card : L2.card = L1.card := by
    refine Finset.card_bij (fun p _ => ⟨(p.val.2, p.val.1), p.property.symm⟩) ?_ ?_ ?_
    · intro p hp; simp only [L2, L1, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h
      have hval := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext (Prod.mk.inj hval).2 (Prod.mk.inj hval).1)
    · intro p hp
      refine ⟨⟨(p.val.2, p.val.1), p.property.symm⟩, ?_, by cases p; rfl⟩
      simp only [L1, L2, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
  have hu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le L1 L2)
  rw [hL2_card, hL1_card] at hu
  linarith

private theorem card_edgeSeq_hit_slots_mul_pow {n m : Nat} (hn : 2 ≤ n)
    (I : Finset (Fin n)) (J : Finset (Fin m)) :
    ((Finset.univ : Finset (EdgeSeq n m)).filter fun E => ∀ j ∈ J, E j ∈ hitPairs n I).card *
      n ^ J.card ≤ (2 * I.card) ^ J.card * Fintype.card (EdgeSeq n m) := by
  classical
  let slotDom : Fin m → Finset (DistinctPair n) :=
    fun j => if j ∈ J then hitPairs n I else Finset.univ
  have hfilt : ((Finset.univ : Finset (EdgeSeq n m)).filter fun E => ∀ j ∈ J, E j ∈ hitPairs n I) =
      Fintype.piFinset slotDom := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, slotDom]
    constructor
    · intro h j; split_ifs with hj; exact h j hj; exact Finset.mem_univ _
    · intro h j hj; have := h j; simp [hj] at this; exact this
  have hpi : (Fintype.piFinset slotDom).card =
      (hitPairs n I).card ^ J.card * (n * (n - 1)) ^ (m - J.card) := by
    rw [Fintype.card_piFinset]
    have hsplit : (Finset.univ : Finset (Fin m)) = J ∪ (Finset.univ \ J) := by
      ext j; by_cases h : j ∈ J <;> simp [h]
    have hdisj : Disjoint J (Finset.univ \ J) := Finset.disjoint_sdiff
    rw [hsplit, Finset.prod_union hdisj]
    have h1 : ∏ j ∈ J, (slotDom j).card = (hitPairs n I).card ^ J.card := by
      calc ∏ j ∈ J, (slotDom j).card
          = ∏ _j ∈ J, (hitPairs n I).card := Finset.prod_congr rfl fun j hj => by simp [slotDom, hj]
        _ = (hitPairs n I).card ^ J.card := Finset.prod_const _
    have h2 : ∏ j ∈ Finset.univ \ J, (slotDom j).card = (n * (n - 1)) ^ (m - J.card) := by
      have hcard_sdiff : (Finset.univ \ J).card = m - J.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      calc ∏ j ∈ Finset.univ \ J, (slotDom j).card
          = ∏ _j ∈ Finset.univ \ J, (n * (n - 1)) :=
              Finset.prod_congr rfl fun j hj => by
                have hnj : j ∉ J := (Finset.mem_sdiff.mp hj).2
                simp only [slotDom, hnj, ↓reduceIte, Finset.card_univ, card_distinctPair]
        _ = (n * (n - 1)) ^ (Finset.univ \ J).card := Finset.prod_const _
        _ = (n * (n - 1)) ^ (m - J.card) := by rw [hcard_sdiff]
    rw [h1, h2]
  have hJle : J.card ≤ m := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ J
  have hcard_mul : (Fintype.piFinset slotDom).card * (n * (n - 1)) ^ J.card ≤
      (2 * I.card * (n - 1)) ^ J.card * Fintype.card (EdgeSeq n m) := by
    rw [hpi, card_edgeSeq]
    have hpow_m : (n * (n - 1)) ^ (m - J.card) * (n * (n - 1)) ^ J.card = (n * (n - 1)) ^ m := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hJle]
    have hhit_pow : (hitPairs n I).card ^ J.card ≤ (2 * I.card * (n - 1)) ^ J.card :=
      Nat.pow_le_pow_left (card_hitPairs_le n I) J.card
    calc (hitPairs n I).card ^ J.card * (n * (n - 1)) ^ (m - J.card) * (n * (n - 1)) ^ J.card
        = (hitPairs n I).card ^ J.card * ((n * (n - 1)) ^ (m - J.card) * (n * (n - 1)) ^ J.card) := by ring
      _ = (hitPairs n I).card ^ J.card * (n * (n - 1)) ^ m := by rw [hpow_m]
      _ ≤ (2 * I.card * (n - 1)) ^ J.card * (n * (n - 1)) ^ m := Nat.mul_le_mul_right _ hhit_pow
  rw [hfilt]
  have hpos : 0 < (n - 1) ^ J.card := Nat.pow_pos (by omega)
  have hscaled : (Fintype.piFinset slotDom).card * n ^ J.card * (n - 1) ^ J.card ≤
      (2 * I.card) ^ J.card * Fintype.card (EdgeSeq n m) * (n - 1) ^ J.card := by
    have hL : (Fintype.piFinset slotDom).card * n ^ J.card * (n - 1) ^ J.card =
        (Fintype.piFinset slotDom).card * (n * (n - 1)) ^ J.card := by
      rw [Nat.mul_pow]; ring
    have hR : (2 * I.card) ^ J.card * Fintype.card (EdgeSeq n m) * (n - 1) ^ J.card =
        (2 * I.card * (n - 1)) ^ J.card * Fintype.card (EdgeSeq n m) := by
      rw [Nat.mul_pow]; ring
    rw [hL, hR]; exact hcard_mul
  exact Nat.le_of_mul_le_mul_right hscaled hpos

private theorem four_thousand_mul_le_two_pow_16_mul (Δ : Nat) (hΔ : 1 ≤ Δ) :
    4096 * Δ ≤ 2 ^ (16 * Δ) := by
  induction Δ, hΔ using Nat.le_induction with
  | base => decide
  | succ Δ hΔ ih =>
      have h2 : 4096 * (Δ + 1) ≤ 2 * (4096 * Δ) := by omega
      have hpow : 2 * 2 ^ (16 * Δ) ≤ 2 ^ (16 * (Δ + 1)) := by
        have h1 : 16 * Δ + 1 ≤ 16 * (Δ + 1) := by omega
        calc 2 * 2 ^ (16 * Δ) = 2 ^ (16 * Δ + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ 2 ^ (16 * (Δ + 1)) := Nat.pow_le_pow_right (by decide) h1
      calc 4096 * (Δ + 1) ≤ 2 * (4096 * Δ) := h2
        _ ≤ 2 * 2 ^ (16 * Δ) := Nat.mul_le_mul_left 2 ih
        _ ≤ 2 ^ (16 * (Δ + 1)) := hpow

/-- **Exponential BIS-Sparsity Concentration (`random_graph_bis_sparse_concentration`):**
for every `1 ≤ Δ` and `8192 * Δ ≤ n`, the fraction of `E : EdgeSeq n (Δ * n)` violating
`IsBISSparseGraph E.toGraph (n / (512 * Δ)) 1 4` is at most `2 ^ (- (n / 4))`. -/
theorem random_graph_bis_sparse_concentration {n Δ : Nat} (hΔ : 1 ≤ Δ) (hn : 8192 * Δ ≤ n) :
    (badBISNbrGraphs n Δ).card * 2 ^ (n / 4) ≤ Fintype.card (EdgeSeq n (Δ * n)) := by
  classical
  set R : Nat := bisSparseRadius Δ n
  set L : Nat := n / 8
  have hR16 : 16 ≤ R := (Nat.le_div_iff_mul_le (by omega : 0 < 512 * Δ)).mpr (by linarith)
  have hRle_n : R ≤ n := Nat.div_le_self n (512 * Δ)
  have h512R : 512 * Δ * R ≤ n := Nat.mul_div_le n (512 * Δ)
  have hR_le_L : R ≤ L := Nat.div_le_div_left (by omega) (by omega)
  have hL_le_m : L ≤ Δ * n := le_trans (Nat.div_le_self n 8) (Nat.le_mul_of_pos_left n hΔ)
  let ISets := (Finset.univ : Finset (Fin n)).powersetCard R
  let JSets := (Finset.univ : Finset (Fin (Δ * n))).powersetCard L
  have hcover : badBISNbrGraphs n Δ ⊆
      ISets.biUnion fun I => JSets.biUnion fun J =>
        (Finset.univ : Finset (EdgeSeq n (Δ * n))).filter fun E => ∀ j ∈ J, E j ∈ hitPairs n I := by
    intro E hE
    simp only [badBISNbrGraphs, Finset.mem_filter, Finset.mem_univ, true_and] at hE
    unfold IsBISSparseGraph at hE
    push Not at hE
    obtain ⟨I₀, hI₀_le, hI₀_big⟩ := hE
    have hrem_card : R - I₀.card ≤ (Finset.univ \ I₀).card := by
      have hc : (Finset.univ \ I₀).card = n - I₀.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem_card
    let I : Finset (Fin n) := I₀ ∪ T
    have hdisj : Disjoint I₀ T := Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp (hTsub hv2)).2 hv1
    have hIcard : I.card = R := by rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
    have hInbr : n < 4 * (closedNbrs E.toGraph I).card := by
      have hmono : (closedNbrs E.toGraph I₀).card ≤ (closedNbrs E.toGraph I).card :=
        Finset.card_le_card (closedNbrs_mono E.toGraph Finset.subset_union_left)
      omega
    let S := closedNbrs E.toGraph I \ I
    have hScard : L ≤ S.card := by
      have hsubI : I ⊆ closedNbrs E.toGraph I := subset_closedNbrs E.toGraph I
      have hc : S.card = (closedNbrs E.toGraph I).card - I.card := Finset.card_sdiff_of_subset hsubI
      omega
    have hex_slot : ∀ u ∈ S, ∃ j : Fin (Δ * n),
        ((E j).val.1 = u ∧ (E j).val.2 ∈ I) ∨ ((E j).val.2 = u ∧ (E j).val.1 ∈ I) := by
      intro u hu
      obtain ⟨huN, huNotI⟩ := Finset.mem_sdiff.mp hu
      rcases (mem_closedNbrs_iff E.toGraph I u).mp huN with hmem | ⟨w, hwI, hadj⟩
      · exact False.elim (huNotI hmem)
      · obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (E.toGraph_adj_iff w u).mp hadj
        · exact ⟨j, Or.inr ⟨h2, h1 ▸ hwI⟩⟩
        · exact ⟨j, Or.inl ⟨h1, h2 ▸ hwI⟩⟩
    have hm_pos : 0 < Δ * n := Nat.mul_pos hΔ (by omega)
    let f : Fin n → Fin (Δ * n) := fun u =>
      if h : u ∈ S then Classical.choose (hex_slot u h) else ⟨0, hm_pos⟩
    have hf_inj : Set.InjOn f S := by
      intro u₁ hu₁ u₂ hu₂ heq
      have hu₁' : u₁ ∈ S := Finset.mem_coe.mp hu₁
      have hu₂' : u₂ ∈ S := Finset.mem_coe.mp hu₂
      have hf1 : f u₁ = Classical.choose (hex_slot u₁ hu₁') := by simp [f, hu₁']
      have hf2 : f u₂ = Classical.choose (hex_slot u₂ hu₂') := by simp [f, hu₂']
      rw [hf1, hf2] at heq
      have h1 := Classical.choose_spec (hex_slot u₁ hu₁')
      have h2 := Classical.choose_spec (hex_slot u₂ hu₂')
      rw [heq] at h1
      have hnot1 : u₁ ∉ I := (Finset.mem_sdiff.mp hu₁').2
      have hnot2 : u₂ ∉ I := (Finset.mem_sdiff.mp hu₂').2
      rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · exact a1.symm.trans a2
      · exact False.elim (hnot1 (a1 ▸ b2))
      · exact False.elim (hnot2 (a2 ▸ b1))
      · exact a1.symm.trans a2
    have hJ0_card : L ≤ (S.image f).card := by
      rw [Finset.card_image_of_injOn hf_inj]; exact hScard
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hJ0_card
    refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIcard⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJcard⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    rcases Finset.mem_image.mp (hJsub hj) with ⟨u, huS, rfl⟩
    simp only [f, huS, ↓reduceDIte, hitPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Classical.choose_spec (hex_slot u huS) with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Or.inr h2
    · exact Or.inl h2
  have hraw : (badBISNbrGraphs n Δ).card * n ^ L ≤
      Nat.choose n R * Nat.choose (Δ * n) L * (2 * R) ^ L * Fintype.card (EdgeSeq n (Δ * n)) := by
    have hcard_le : (badBISNbrGraphs n Δ).card ≤
        ∑ I ∈ ISets, ∑ J ∈ JSets,
          ((Finset.univ : Finset (EdgeSeq n (Δ * n))).filter fun E => ∀ j ∈ J, E j ∈ hitPairs n I).card := by
      calc (badBISNbrGraphs n Δ).card
          ≤ (ISets.biUnion fun I => JSets.biUnion fun J =>
              (Finset.univ : Finset (EdgeSeq n (Δ * n))).filter fun E => ∀ j ∈ J, E j ∈ hitPairs n I).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ I ∈ ISets, (JSets.biUnion fun J =>
              (Finset.univ : Finset (EdgeSeq n (Δ * n))).filter fun E => ∀ j ∈ J, E j ∈ hitPairs n I).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ I ∈ ISets, ∑ J ∈ JSets,
              ((Finset.univ : Finset (EdgeSeq n (Δ * n))).filter fun E => ∀ j ∈ J, E j ∈ hitPairs n I).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    calc (badBISNbrGraphs n Δ).card * n ^ L
        ≤ (∑ I ∈ ISets, ∑ J ∈ JSets,
            ((Finset.univ : Finset (EdgeSeq n (Δ * n))).filter fun E => ∀ j ∈ J, E j ∈ hitPairs n I).card) *
            n ^ L := Nat.mul_le_mul_right _ hcard_le
      _ = ∑ I ∈ ISets, ∑ J ∈ JSets,
            ((Finset.univ : Finset (EdgeSeq n (Δ * n))).filter fun E => ∀ j ∈ J, E j ∈ hitPairs n I).card *
              n ^ L := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
      _ ≤ ∑ _I ∈ ISets, ∑ _J ∈ JSets, (2 * R) ^ L * Fintype.card (EdgeSeq n (Δ * n)) := by
          refine Finset.sum_le_sum fun I hI => Finset.sum_le_sum fun J hJ => ?_
          have hIc : I.card = R := (Finset.mem_powersetCard.mp hI).2
          have hJc : J.card = L := (Finset.mem_powersetCard.mp hJ).2
          have hstep := card_edgeSeq_hit_slots_mul_pow (m := Δ * n) (by omega : 2 ≤ n) I J
          rwa [hIc, hJc] at hstep
      _ = ISets.card * JSets.card * (2 * R) ^ L * Fintype.card (EdgeSeq n (Δ * n)) := by
          simp only [Finset.sum_const, smul_eq_mul]; ring
      _ = Nat.choose n R * Nat.choose (Δ * n) L * (2 * R) ^ L * Fintype.card (EdgeSeq n (Δ * n)) := by
          simp only [ISets, JSets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Cancel via pure-Nat factor `R ^ R * L ^ L * n ^ L > 0`.
  have hpos_fac : 0 < n ^ L * R ^ R * L ^ L :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have h512ΔR : 512 * (Δ * R) ≤ n := by linarith
  have h8_le_L : 8 * (6 * Δ * R) ≤ L := by
    have hEq : 8 * (6 * Δ * R) = 48 * (Δ * R) := by ring
    omega
  have hL_pow : (6 * Δ * R) ^ L * 2 ^ (3 * L) ≤ L ^ L := by
    calc (6 * Δ * R) ^ L * 2 ^ (3 * L)
        = (6 * Δ * R) ^ L * (2 ^ 3) ^ L := by rw [Nat.pow_mul]
      _ = (8 * (6 * Δ * R)) ^ L := by rw [← Nat.mul_pow]; ring_nf
      _ ≤ L ^ L := Nat.pow_le_pow_left h8_le_L L
  have h3n_le : 3 * n ≤ 4096 * Δ * R := by
    have hlt : n < (R + 1) * (512 * Δ) := by
      dsimp only [R, bisSparseRadius]
      have h := Nat.lt_div_mul_add (a := n) (b := 512 * Δ) (by omega)
      linarith
    have hR1 : R + 1 ≤ 2 * R := by omega
    have hmul : n ≤ 1024 * Δ * R := by
      calc n ≤ (R + 1) * (512 * Δ) := hlt.le
        _ ≤ (2 * R) * (512 * Δ) := Nat.mul_le_mul_right _ hR1
        _ = 1024 * Δ * R := by ring
    have h3 : 3 * (1024 * Δ * R) ≤ 4096 * Δ * R := by linarith
    linarith
  have h3n_pow : (3 * n) ^ R ≤ 2 ^ (16 * Δ * R) * R ^ R := by
    calc (3 * n) ^ R
        ≤ (4096 * Δ * R) ^ R := Nat.pow_le_pow_left h3n_le R
      _ = (4096 * Δ) ^ R * R ^ R := Nat.mul_pow _ R R
      _ ≤ (2 ^ (16 * Δ)) ^ R * R ^ R :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (four_thousand_mul_le_two_pow_16_mul Δ hΔ) R)
      _ = 2 ^ (16 * Δ * R) * R ^ R := by rw [← Nat.pow_mul]
  have hexp_le : n / 4 + 16 * Δ * R ≤ 3 * L := by
    have hEq : 16 * Δ * R = 16 * (Δ * R) := by ring
    omega
  have hcoeff_le :
      Nat.choose n R * Nat.choose (Δ * n) L * (2 * R) ^ L * 2 ^ (n / 4) * R ^ R * L ^ L ≤
      n ^ L * R ^ R * L ^ L := by
    have hc1 := choose_mul_pow_le_three_mul_pow_local n R
    have hc2 := choose_mul_pow_le_three_mul_pow_local (Δ * n) L
    calc Nat.choose n R * Nat.choose (Δ * n) L * (2 * R) ^ L * 2 ^ (n / 4) * R ^ R * L ^ L
        = (Nat.choose n R * R ^ R) * (Nat.choose (Δ * n) L * L ^ L) * (2 * R) ^ L * 2 ^ (n / 4) := by ring
      _ ≤ (3 * n) ^ R * (3 * (Δ * n)) ^ L * (2 * R) ^ L * 2 ^ (n / 4) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc1 hc2))
      _ = (3 * n) ^ R * ((3 * Δ * n) * (2 * R)) ^ L * 2 ^ (n / 4) := by
          rw [mul_assoc ((3 * n) ^ R), ← Nat.mul_pow]; ring_nf
      _ = (3 * n) ^ R * (6 * Δ * R) ^ L * 2 ^ (n / 4) * n ^ L := by
          have : ((3 * Δ * n) * (2 * R)) ^ L = (6 * Δ * R) ^ L * n ^ L := by
            rw [← Nat.mul_pow]; congr 1; ring
          rw [this]; ring
      _ ≤ (2 ^ (16 * Δ * R) * R ^ R) * (6 * Δ * R) ^ L * 2 ^ (n / 4) * n ^ L :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3n_pow))
      _ = (2 ^ (n / 4 + 16 * Δ * R)) * (6 * Δ * R) ^ L * n ^ L * R ^ R := by
          rw [Nat.pow_add]; ring
      _ ≤ 2 ^ (3 * L) * (6 * Δ * R) ^ L * n ^ L * R ^ R :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by decide) hexp_le)))
      _ = ((6 * Δ * R) ^ L * 2 ^ (3 * L)) * n ^ L * R ^ R := by ring
      _ ≤ L ^ L * n ^ L * R ^ R :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL_pow)
      _ = n ^ L * R ^ R * L ^ L := by ring
  have hscaled : (badBISNbrGraphs n Δ).card * 2 ^ (n / 4) * (n ^ L * R ^ R * L ^ L) ≤
      Fintype.card (EdgeSeq n (Δ * n)) * (n ^ L * R ^ R * L ^ L) := by
    calc (badBISNbrGraphs n Δ).card * 2 ^ (n / 4) * (n ^ L * R ^ R * L ^ L)
        = ((badBISNbrGraphs n Δ).card * n ^ L) * (2 ^ (n / 4) * R ^ R * L ^ L) := by ring
      _ ≤ (Nat.choose n R * Nat.choose (Δ * n) L * (2 * R) ^ L * Fintype.card (EdgeSeq n (Δ * n))) *
            (2 ^ (n / 4) * R ^ R * L ^ L) := Nat.mul_le_mul_right _ hraw
      _ = Fintype.card (EdgeSeq n (Δ * n)) *
            (Nat.choose n R * Nat.choose (Δ * n) L * (2 * R) ^ L * 2 ^ (n / 4) * R ^ R * L ^ L) := by ring
      _ ≤ Fintype.card (EdgeSeq n (Δ * n)) * (n ^ L * R ^ R * L ^ L) :=
          Nat.mul_le_mul_left _ hcoeff_le
  exact Nat.le_of_mul_le_mul_right hscaled hpos_fac

/-! ## Section 3: Main BIS (2007) Random-Graph Independent-Set & Vertex-Cover Lower Bounds -/

/-- Good random-graph event `goodBISRandomGraphs n k Δ`: `Δ · n`-edge graphs simultaneously having
`α(E.toGraph) < k` (`¬ HasIndSet E.toGraph k`) and `IsBISSparseGraph E.toGraph (n / (512 * Δ)) 1 4`. -/
noncomputable def goodBISRandomGraphs (n k Δ : Nat) : Finset (EdgeSeq n (Δ * n)) := by
  classical
  exact ((Finset.univ : Finset (EdgeSeq n (Δ * n))) \ hasIndSetGraphs n k (Δ * n)) \
    badBISNbrGraphs n Δ

/-- Every `E ∈ goodBISRandomGraphs n k Δ` simultaneously has `¬ HasIndSet E.toGraph k` and
`IsBISSparseGraph E.toGraph (n / (512 * Δ)) 1 4`. -/
theorem mem_goodBISRandomGraphs_iff {n k Δ : Nat} {E : EdgeSeq n (Δ * n)} :
    E ∈ goodBISRandomGraphs n k Δ ↔
      ¬ HasIndSet E.toGraph k ∧ IsBISSparseGraph E.toGraph (bisSparseRadius Δ n) 1 4 := by
  classical
  simp only [goodBISRandomGraphs, hasIndSetGraphs, badBISNbrGraphs, Finset.mem_sdiff,
    Finset.mem_filter, Finset.mem_univ, true_and, not_not]

/-- **Simultaneous Exponential High-Probability Concentration (`goodBISRandomGraphs_exp_whp`):**
for `2 ≤ Δ`, `8192 * Δ ≤ n`, `2 ≤ k ≤ n`, and `(4 * n * Real.log (3 * Δ)) / Δ + 1 ≤ k`, the
complement of `goodBISRandomGraphs n k Δ` has fraction at most `2 ^ (- (n / (512 * Δ) - 1))`. -/
theorem goodBISRandomGraphs_exp_whp {n k Δ : Nat} (hΔ : 2 ≤ Δ) (hn : 8192 * Δ ≤ n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hk_thr : (4 * (n : ℝ) * Real.log (3 * (Δ : ℝ))) / (Δ : ℝ) + 1 ≤ (k : ℝ)) :
    (Finset.univ \ goodBISRandomGraphs n k Δ).card * 2 ^ (n / (512 * Δ) - 1) ≤
      Fintype.card (EdgeSeq n (Δ * n)) := by
  classical
  have h1 := random_graph_alpha_upper_bound hΔ hk2 hkn hk_thr
  have h2 := random_graph_bis_sparse_concentration (by omega : 1 ≤ Δ) hn
  have hk_ge_R : n / (512 * Δ) ≤ k := by
    have hlog1 : (1 : ℝ) ≤ Real.log (3 * (Δ : ℝ)) := real_one_le_log_three_mul hΔ
    have hΔR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
    have hRle : ((n / (512 * Δ) : Nat) : ℝ) ≤ (n : ℝ) / (Δ : ℝ) := by
      have hdiv : n / (512 * Δ) ≤ n / Δ := Nat.div_le_div_left (by omega) (by omega)
      have hmul : (n / (512 * Δ)) * Δ ≤ n :=
        le_trans (Nat.mul_le_mul_right Δ hdiv) (Nat.div_mul_le_self n Δ)
      exact (le_div_iff₀ hΔR).mpr (by exact_mod_cast hmul)
    have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hstep : (n : ℝ) / (Δ : ℝ) ≤ (4 * (n : ℝ) * Real.log (3 * (Δ : ℝ))) / (Δ : ℝ) := by
      rw [div_le_div_iff_of_pos_right hΔR]; nlinarith
    have hkR : ((n / (512 * Δ) : Nat) : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast hkR
  have hR_le_n4 : n / (512 * Δ) ≤ n / 4 := Nat.div_le_div_left (by omega) (by decide)
  have hR16 : 16 ≤ n / (512 * Δ) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 512 * Δ)).mpr (by linarith)
  have hsub : Finset.univ \ goodBISRandomGraphs n k Δ ⊆
      hasIndSetGraphs n k (Δ * n) ∪ badBISNbrGraphs n Δ := by
    intro E hE
    simp only [goodBISRandomGraphs, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and,
      not_not, Finset.mem_union] at hE ⊢
    by_cases hI : E ∈ hasIndSetGraphs n k (Δ * n)
    · exact Or.inl hI
    · exact Or.inr (hE hI)
  have hcard_u : (Finset.univ \ goodBISRandomGraphs n k Δ).card ≤
      (hasIndSetGraphs n k (Δ * n)).card + (badBISNbrGraphs n Δ).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hpow1 : 2 ^ (n / (512 * Δ)) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge_R
  have hpow2 : 2 ^ (n / (512 * Δ)) ≤ 2 ^ (n / 4) := Nat.pow_le_pow_right (by decide) hR_le_n4
  have htwice : (Finset.univ \ goodBISRandomGraphs n k Δ).card * 2 ^ (n / (512 * Δ)) ≤
      2 * Fintype.card (EdgeSeq n (Δ * n)) := by
    calc (Finset.univ \ goodBISRandomGraphs n k Δ).card * 2 ^ (n / (512 * Δ))
        ≤ ((hasIndSetGraphs n k (Δ * n)).card + (badBISNbrGraphs n Δ).card) * 2 ^ (n / (512 * Δ)) :=
          Nat.mul_le_mul_right _ hcard_u
      _ = (hasIndSetGraphs n k (Δ * n)).card * 2 ^ (n / (512 * Δ)) +
          (badBISNbrGraphs n Δ).card * 2 ^ (n / (512 * Δ)) := Nat.add_mul _ _ _
      _ ≤ (hasIndSetGraphs n k (Δ * n)).card * 2 ^ k + (badBISNbrGraphs n Δ).card * 2 ^ (n / 4) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hpow1) (Nat.mul_le_mul_left _ hpow2)
      _ ≤ Fintype.card (EdgeSeq n (Δ * n)) + Fintype.card (EdgeSeq n (Δ * n)) := Nat.add_le_add h1 h2
      _ = 2 * Fintype.card (EdgeSeq n (Δ * n)) := by ring
  have hsplit : 2 ^ (n / (512 * Δ)) = 2 * 2 ^ (n / (512 * Δ) - 1) := by
    have : n / (512 * Δ) = (n / (512 * Δ) - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
  rw [hsplit] at htwice
  have htwice' : 2 * ((Finset.univ \ goodBISRandomGraphs n k Δ).card * 2 ^ (n / (512 * Δ) - 1)) ≤
      2 * Fintype.card (EdgeSeq n (Δ * n)) := by linarith
  exact Nat.le_of_mul_le_mul_left htwice' (by decide : 0 < 2)

/-- Nonemptiness of `goodBISRandomGraphs n k Δ` throughout the BIS parameter regime. -/
theorem goodBISRandomGraphs_nonempty {n k Δ : Nat} (hΔ : 2 ≤ Δ) (hn : 8192 * Δ ≤ n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hk_thr : (4 * (n : ℝ) * Real.log (3 * (Δ : ℝ))) / (Δ : ℝ) + 1 ≤ (k : ℝ)) :
    (goodBISRandomGraphs n k Δ).Nonempty := by
  classical
  have hexp := goodBISRandomGraphs_exp_whp hΔ hn hk2 hkn hk_thr
  have hR16 : 16 ≤ n / (512 * Δ) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 512 * Δ)).mpr (by linarith)
  have hpow2 : 2 ≤ 2 ^ (n / (512 * Δ) - 1) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have htot_pos : 0 < Fintype.card (EdgeSeq n (Δ * n)) := by
    rw [card_edgeSeq]
    exact Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
  have hcompl_lt : (Finset.univ \ goodBISRandomGraphs n k Δ).card < Fintype.card (EdgeSeq n (Δ * n)) := by
    have hmul : (Finset.univ \ goodBISRandomGraphs n k Δ).card * 2 ≤ Fintype.card (EdgeSeq n (Δ * n)) :=
      le_trans (Nat.mul_le_mul_left _ hpow2) hexp
    omega
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  rw [hemp, Finset.sdiff_empty, Finset.card_univ] at hcompl_lt
  exact Nat.lt_irrefl _ hcompl_lt

/-- **Main BIS (2007) Random-Graph Independent-Set Resolution Lower Bound
(`bis_random_graph_indSet_res_exp_lb`):**
for every `2 ≤ Δ`, `8192 * Δ ≤ n`, and `k ≤ n` above `(4 * n * Real.log (3 * Δ)) / Δ + 1`:
1. The event `goodBISRandomGraphs n k Δ` holds with probability `≥ 1 - 2 ^ (- (n / (512 * Δ) - 1))`
   (and is nonempty);
2. Every `E ∈ goodBISRandomGraphs n k Δ` has `α(E.toGraph) < k`, makes `indSetCNF E.toGraph k`,
   `indSetFuncCNF E.toGraph k`, and `vertexCoverDualCNF E.toGraph (n - k)` unsatisfiable, and
   forces `≥ 2 ^ (n / (134217728 * Δ ^ 2))` `DAGRes` and `TreeRes` refutation size. -/
theorem bis_random_graph_indSet_res_exp_lb {n k Δ : Nat} (hΔ : 2 ≤ Δ) (hn : 8192 * Δ ≤ n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hk_thr : (4 * (n : ℝ) * Real.log (3 * (Δ : ℝ))) / (Δ : ℝ) + 1 ≤ (k : ℝ)) :
    (hasIndSetGraphs n k (Δ * n)).card * 2 ^ k ≤ Fintype.card (EdgeSeq n (Δ * n)) ∧
    (badBISNbrGraphs n Δ).card * 2 ^ (n / 4) ≤ Fintype.card (EdgeSeq n (Δ * n)) ∧
    (Finset.univ \ goodBISRandomGraphs n k Δ).card * 2 ^ (n / (512 * Δ) - 1) ≤
      Fintype.card (EdgeSeq n (Δ * n)) ∧
    (goodBISRandomGraphs n k Δ).Nonempty ∧
    ∀ E ∈ goodBISRandomGraphs n k Δ,
      ¬ HasIndSet E.toGraph k ∧
      indNumber E.toGraph < k ∧
      (indSetCNF E.toGraph k).Unsatisfiable ∧
      (indSetFuncCNF E.toGraph k).Unsatisfiable ∧
      (vertexCoverDualCNF E.toGraph (n - k)).Unsatisfiable ∧
      IsBISSparseGraph E.toGraph (n / (512 * Δ)) 1 4 ∧
      (∀ π : DAGResProof (indSetCNF E.toGraph k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
      (∀ π : DAGResProof (indSetFuncCNF E.toGraph k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
      (∀ π : DAGResProof (vertexCoverDualCNF E.toGraph (n - k)),
        2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
      (∀ t : TreeResProof (indSetCNF E.toGraph k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ t.tree.size) := by
  have hk_ge_R : n / (512 * Δ) ≤ k := by
    have hlog1 : (1 : ℝ) ≤ Real.log (3 * (Δ : ℝ)) := real_one_le_log_three_mul hΔ
    have hΔR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
    have hRle : ((n / (512 * Δ) : Nat) : ℝ) ≤ (n : ℝ) / (Δ : ℝ) := by
      have hdiv : n / (512 * Δ) ≤ n / Δ := Nat.div_le_div_left (by omega) (by omega)
      have hmul : (n / (512 * Δ)) * Δ ≤ n :=
        le_trans (Nat.mul_le_mul_right Δ hdiv) (Nat.div_mul_le_self n Δ)
      exact (le_div_iff₀ hΔR).mpr (by exact_mod_cast hmul)
    have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hstep : (n : ℝ) / (Δ : ℝ) ≤ (4 * (n : ℝ) * Real.log (3 * (Δ : ℝ))) / (Δ : ℝ) := by
      rw [div_le_div_iff_of_pos_right hΔR]; nlinarith
    have hkR : ((n / (512 * Δ) : Nat) : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast hkR
  refine ⟨random_graph_alpha_upper_bound hΔ hk2 hkn hk_thr,
    random_graph_bis_sparse_concentration (by omega) hn,
    goodBISRandomGraphs_exp_whp hΔ hn hk2 hkn hk_thr,
    goodBISRandomGraphs_nonempty hΔ hn hk2 hkn hk_thr, fun E hE => ?_⟩
  obtain ⟨hnoIS, hsp⟩ := mem_goodBISRandomGraphs_iff.mp hE
  have halpha : indNumber E.toGraph < k := (indNumber_lt_iff_not_hasIndSet E.toGraph).mpr hnoIS
  have hunsat1 : (indSetCNF E.toGraph k).Unsatisfiable :=
    (indSetCNF_unsat_iff_alpha_lt_k E.toGraph).mpr halpha
  have hunsat2 : (indSetFuncCNF E.toGraph k).Unsatisfiable :=
    (indSetFuncCNF_unsat_iff_alpha_lt_k E.toGraph).mpr halpha
  have hnoVC : ¬ HasVertexCover E.toGraph (n - k) := by
    rw [hasVertexCover_iff_hasIndSet_sub E.toGraph]
    have hsub : n - (n - k) = k := by omega
    rwa [hsub]
  have hunsat3 : (vertexCoverDualCNF E.toGraph (n - k)).Unsatisfiable :=
    (vertexCoverDualCNF_unsat_iff_not_hasVertexCover E.toGraph).mpr hnoVC
  have hlb := bis_indSet_dagRes_exp_lb E.toGraph (by omega : 1 ≤ Δ) hn
    (edgeCount_toGraph_le E) hsp hk_ge_R hkn
  exact ⟨hnoIS, halpha, hunsat1, hunsat2, hunsat3, hsp, hlb.2.1, hlb.1, hlb.2.2.1, hlb.2.2.2⟩

/-- **Main BIS (2007) Random-Graph Vertex-Cover Resolution Lower Bound
(`bis_random_graph_vertexCover_res_exp_lb`):**
on the exact same high-probability event `goodBISRandomGraphs n k Δ`, every `E` has no
`(n - k)`-vertex cover, makes the explicit `y_v`-variable encoding `vertexCoverCNF E.toGraph (n - k)`
unsatisfiable, and forces `≥ 2 ^ (n / (268435456 * Δ ^ 2))` `DAGRes` and `TreeRes` refutation size. -/
theorem bis_random_graph_vertexCover_res_exp_lb {n k Δ : Nat} (hΔ : 2 ≤ Δ) (hn : 8192 * Δ ≤ n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (hk_thr : (4 * (n : ℝ) * Real.log (3 * (Δ : ℝ))) / (Δ : ℝ) + 1 ≤ (k : ℝ)) :
    (Finset.univ \ goodBISRandomGraphs n k Δ).card * 2 ^ (n / (512 * Δ) - 1) ≤
      Fintype.card (EdgeSeq n (Δ * n)) ∧
    (goodBISRandomGraphs n k Δ).Nonempty ∧
    ∀ E ∈ goodBISRandomGraphs n k Δ,
      ¬ HasVertexCover E.toGraph (n - k) ∧
      (vertexCoverCNF E.toGraph (n - k)).Unsatisfiable ∧
      (∀ π : DAGResProof (vertexCoverCNF E.toGraph (n - k)),
        2 ^ (n / (268435456 * Δ ^ 2)) ≤ π.size) ∧
      (∀ t : TreeResProof (vertexCoverCNF E.toGraph (n - k)),
        2 ^ (n / (268435456 * Δ ^ 2)) ≤ t.tree.size) := by
  have hk_ge_R : n / (512 * Δ) ≤ k := by
    have hlog1 : (1 : ℝ) ≤ Real.log (3 * (Δ : ℝ)) := real_one_le_log_three_mul hΔ
    have hΔR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
    have hRle : ((n / (512 * Δ) : Nat) : ℝ) ≤ (n : ℝ) / (Δ : ℝ) := by
      have hdiv : n / (512 * Δ) ≤ n / Δ := Nat.div_le_div_left (by omega) (by omega)
      have hmul : (n / (512 * Δ)) * Δ ≤ n :=
        le_trans (Nat.mul_le_mul_right Δ hdiv) (Nat.div_mul_le_self n Δ)
      exact (le_div_iff₀ hΔR).mpr (by exact_mod_cast hmul)
    have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hstep : (n : ℝ) / (Δ : ℝ) ≤ (4 * (n : ℝ) * Real.log (3 * (Δ : ℝ))) / (Δ : ℝ) := by
      rw [div_le_div_iff_of_pos_right hΔR]; nlinarith
    have hkR : ((n / (512 * Δ) : Nat) : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast hkR
  refine ⟨goodBISRandomGraphs_exp_whp hΔ hn hk2 hkn hk_thr,
    goodBISRandomGraphs_nonempty hΔ hn hk2 hkn hk_thr, fun E hE => ?_⟩
  obtain ⟨hnoIS, hsp⟩ := mem_goodBISRandomGraphs_iff.mp hE
  have hnoVC : ¬ HasVertexCover E.toGraph (n - k) := by
    rw [hasVertexCover_iff_hasIndSet_sub E.toGraph]
    have hsub : n - (n - k) = k := by omega
    rwa [hsub]
  have hunsat : (vertexCoverCNF E.toGraph (n - k)).Unsatisfiable :=
    (vertexCoverCNF_unsat_iff_not_hasVertexCover E.toGraph).mpr hnoVC
  have hlb := bis_vertexCover_dagRes_exp_lb E.toGraph (by omega : 1 ≤ Δ) hn
    (edgeCount_toGraph_le E) hsp hk_ge_R hkn
  exact ⟨hnoVC, hunsat, hlb.1, hlb.2⟩

/-- **Concrete-Target Random-Graph Specialization (`Δ ≥ 64`, `k = bisAlphaK n Δ ≤ n / 2 + 2`):**
eliminates all real-logarithm hypotheses via the explicit integer threshold `bisAlphaK n Δ`. -/
theorem bis_random_graph_concrete_k_exp_lb {n Δ : Nat} (hΔ : 64 ≤ Δ) (hn : 8192 * Δ ≤ n) :
    let k := bisAlphaK n Δ
    k ≤ n / 2 + 2 ∧
    (Finset.univ \ goodBISRandomGraphs n k Δ).card * 2 ^ (n / (512 * Δ) - 1) ≤
      Fintype.card (EdgeSeq n (Δ * n)) ∧
    (goodBISRandomGraphs n k Δ).Nonempty ∧
    ∀ E ∈ goodBISRandomGraphs n k Δ,
      indNumber E.toGraph < k ∧
      (indSetCNF E.toGraph k).Unsatisfiable ∧
      (vertexCoverCNF E.toGraph (n - k)).Unsatisfiable ∧
      (∀ π : DAGResProof (indSetCNF E.toGraph k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
      (∀ π : DAGResProof (vertexCoverCNF E.toGraph (n - k)),
        2 ^ (n / (268435456 * Δ ^ 2)) ≤ π.size) ∧
      (∀ t : TreeResProof (indSetCNF E.toGraph k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ t.tree.size) := by
  intro k
  obtain ⟨hk2, _, hk_half, hkn⟩ := bisAlphaK_bounds hΔ (by omega : 4 ≤ n)
  have hthr := bisAlphaK_ge_log_threshold (n := n) (by omega : 1 ≤ Δ)
  have h1 := bis_random_graph_indSet_res_exp_lb (by omega : 2 ≤ Δ) hn hk2 hkn hthr
  have h2 := bis_random_graph_vertexCover_res_exp_lb (by omega : 2 ≤ Δ) hn hk2 hkn hthr
  refine ⟨hk_half, h1.2.2.1, h1.2.2.2.1, fun E hE => ?_⟩
  obtain ⟨_, hα, hU1, _, _, _, hD1, _, _, hT1⟩ := h1.2.2.2.2 E hE
  obtain ⟨_, hU2, hD2, _⟩ := h2.2.2 E hE
  exact ⟨hα, hU1, hU2, hD1, hD2, hT1⟩

/-- **`CDCL + Restarts` `2 ^ Ω(n)` Lower Bound Along Any Good BIS Random-Graph Family
(`bis_random_graph_cdcl_exp_lb_of_family`):**
any sequence `E_fam n : EdgeSeq n (Δ * n)` landing in `goodBISRandomGraphs n (k_fam n) Δ` for all
`n ≥ 8192 * Δ` forces `2 ^ (n / C)` `CDCLRefutation` size for both `indSetCNF` and `vertexCoverCNF`. -/
theorem bis_random_graph_cdcl_exp_lb_of_family {Δ : Nat} (hΔ : 2 ≤ Δ)
    (E_fam : (n : Nat) → EdgeSeq n (Δ * n)) (k_fam : (n : Nat) → Nat)
    (hk_lo : ∀ n : Nat, 8192 * Δ ≤ n → n / (512 * Δ) ≤ k_fam n)
    (hk_hi : ∀ n : Nat, k_fam n ≤ n)
    (hgood : ∀ n : Nat, 8192 * Δ ≤ n → E_fam n ∈ goodBISRandomGraphs n (k_fam n) Δ) :
    (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
      ∀ π : CDCLRefutation (indSetCNF (E_fam n).toGraph (k_fam n)), 2 ^ (n / C) ≤ π.size) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
      ∀ π : CDCLRefutation (vertexCoverCNF (E_fam n).toGraph (n - k_fam n)),
        2 ^ (n / C) ≤ π.size) := by
  have hfam := bis_sparse_family_exp_dagRes_and_cdcl_lb (n₀ := 8192 * Δ) (by omega : 1 ≤ Δ)
    (fun n => (E_fam n).toGraph) k_fam (fun n => edgeCount_toGraph_le (E_fam n))
    (fun n hn => (mem_goodBISRandomGraphs_iff.mp (hgood n hn)).2) hk_lo hk_hi
  exact ⟨hfam.2.1, hfam.2.2⟩

/-! ## Section 4: Contrast with Clique-Cover Polynomial `DAGRes` & Turán `k`-Clique Separation -/

/-- **Random-Graph `2 ^ Ω(n)` Hardness vs. Clique-Cover Polynomial `DAGRes` & Turán `k`-Clique
(`bis_random_vs_cliqueCover_and_turan_contrast`):**
unites three contrasting independent-set / clique regimes in a single kernel-checked theorem:
1. **Clique-Cover Graphs (`cliqueUnionGraph`):** every `n`-vertex `(k - 1)`-clique union has
   `α(G) < k` and admits an `O(2 ^ (k - 1) · k · n ^ 2)` `DAGRes` refutation (`≤ 36 * n ^ 2 +
   8 * n + 9` for `k = 3`);
2. **Turán `k`-Clique (`turanCliqueFam`):** separates `TreeRes`/`DPLL` (`(n / (k - 1)) ^ (k - 1)`)
   from `FPTDAGRes` (`≤ 2 ^ k · (2 * k ^ 2 * n ^ 2 + 2 * k * n + 4 * k) + 3`);
3. **Random Sparse Graphs (`goodBISRandomGraphs`):** with probability `≥ 1 - 2 ^ (- (n / (512 * Δ) - 1))`
   for `Δ ≥ 64`, `E ∈ EdgeSeq n (Δ * n)` has `α(E.toGraph) < bisAlphaK n Δ ≤ n / 2 + 2` AND forces
   exponential `2 ^ Ω(n)` `DAGRes` and `TreeRes` size on BOTH `indSetCNF` and `vertexCoverCNF`. -/
theorem bis_random_vs_cliqueCover_and_turan_contrast :
    (∀ n : Nat,
      (indSetCNF (cliqueUnionGraph n 2) 3).Unsatisfiable ∧
      ∃ π : DAGResProof (indSetCNF (cliqueUnionGraph n 2) 3), π.size ≤ 36 * n ^ 2 + 8 * n + 9) ∧
    (∀ n k : Nat, 2 ≤ k →
      (∀ t : TreeResProof (paramCliqueCNF (turanGraph n (k - 1)) k),
        (n / (k - 1)) ^ (k - 1) ≤ t.tree.size) ∧
      (∃ π : DAGResProof (paramCliqueCNF (turanGraph n (k - 1)) k),
        π.size ≤ 2 ^ k * (2 * k ^ 2 * n ^ 2 + 2 * k * n + 4 * k) + 3)) ∧
    (InFPTDAGRes turanCliqueFam ∧ ¬ InFPTTreeRes turanCliqueFam) ∧
    (∀ {n Δ : Nat}, 64 ≤ Δ → 8192 * Δ ≤ n →
      let k := bisAlphaK n Δ
      k ≤ n / 2 + 2 ∧
      (Finset.univ \ goodBISRandomGraphs n k Δ).card * 2 ^ (n / (512 * Δ) - 1) ≤
        Fintype.card (EdgeSeq n (Δ * n)) ∧
      (goodBISRandomGraphs n k Δ).Nonempty ∧
      ∀ E ∈ goodBISRandomGraphs n k Δ,
        indNumber E.toGraph < k ∧
        (indSetCNF E.toGraph k).Unsatisfiable ∧
        (vertexCoverCNF E.toGraph (n - k)).Unsatisfiable ∧
        (∀ π : DAGResProof (indSetCNF E.toGraph k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ π.size) ∧
        (∀ π : DAGResProof (vertexCoverCNF E.toGraph (n - k)),
          2 ^ (n / (268435456 * Δ ^ 2)) ≤ π.size) ∧
        (∀ t : TreeResProof (indSetCNF E.toGraph k), 2 ^ (n / (134217728 * Δ ^ 2)) ≤ t.tree.size)) := by
  refine ⟨fun n => ?_, fun n k hk => ?_, ⟨turanCliqueFam_inFPTDAGRes, turanCliqueFam_not_inFPTTreeRes⟩,
    fun hΔ hn => bis_random_graph_concrete_k_exp_lb hΔ hn⟩
  · have hno : ¬ HasIndSet (cliqueUnionGraph n 2) 3 :=
      cliqueCover_no_indSet (by decide) (cliqueUnionGraph_hasCliqueCover n 2 (by decide))
    have halpha : indNumber (cliqueUnionGraph n 2) < 3 :=
      (indNumber_lt_iff_not_hasIndSet _).mpr hno
    exact ⟨(indSetCNF_unsat_iff_alpha_lt_k _).mpr halpha, (cliqueUnionGraph_3_indSetCNF_poly_dagRes n).2⟩
  · exact ⟨turanClique_treeRes_lower_bound n k hk,
      let ⟨π, hsz⟩ := turanClique_dagResProof n k hk; ⟨π, hsz⟩⟩

end PNP.BISRandomGraphIndSetConcentration
