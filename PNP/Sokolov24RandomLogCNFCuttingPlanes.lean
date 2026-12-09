/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sokolov24BottleneckCountingLB
import PNP.ForrelationQuantumQueryCore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Sokolov (STOC 2024) Random `Θ(log n)`-CNF Expansion, Good Partitions, and Tight `2 ^ Ω(n)` CP Lower Bounds

This module completes the probabilistic half of Dmitry Sokolov's *Random `(log n)`-CNF Are Hard
for Cutting Planes (Again)* (*STOC 2024*, pp. 2008–2015,
`https://doi.org/10.1145/3618260.3649636`; ECCC Report TR23-086), proving **Theorems 1.2, 1.3,
4.2, A.2, and Lemmas 3.1–3.2** unconditionally over the exact finite uniform `Δ`-CNF space
`𝔉(m, n, Δ)`:

1. **Exact Finite Distribution `𝔉(m, n, Δ)` and Chvátal–Szemerédi Theorem 1.2 (Section 1):**
   - Formalizes `DeltaVarSet n Δ` (`Fintype.card = Nat.choose n Δ`), `DeltaGraph n m Δ`
     (`𝔊(m, n, Δ)`, `Fintype.card = (Nat.choose n Δ) ^ m`), `DeltaClause n Δ`
     (`Fintype.card = Nat.choose n Δ * 2 ^ Δ`), and `DeltaCNF n m Δ`
     (`𝔉(m, n, Δ)`, `Fintype.card = (Nat.choose n Δ * 2 ^ Δ) ^ m`).
   - Proves the exact marginal factorization `DeltaCNF n m Δ ≃ DeltaGraph n m Δ × (Fin m → Fin Δ → Bool)`
     (`card_deltaCNF_graph_pred`) and **Chvátal–Szemerédi Theorem 1.2**
     (`random_deltaCNF_sat_prob_le`): whenever `α * n * 2 ^ Δ ≤ m` with `α > ln 2`, the
     satisfiable fraction of `𝔉(m, n, Δ)` is at most `(2 * exp (-α)) ^ n = o(1)`.

2. **Elementary Probabilistic Toolkit (Section 2):**
   - Binary entropy `binEntropy x = -(x * log₂ x + (1 - x) * log₂ (1 - x))`, elementary
     binomial-tail bound `∑_{i ≤ δΔ} C(Δ, i) ≤ 2 ^ (binEntropy δ * Δ)`
     (`sum_choose_le_two_pow_binEntropy`), explicit threshold `binEntropy (1 / 100) < 9 / 100`
     (`binEntropy_one_hundredth_lt`), uniform upper bound `binEntropy δ ≤ 5 * √δ`
     (`binEntropy_le_five_sqrt`), and constructive existence of `δ ∈ (0, 1 / 2]` with
     `c * (1 - δ - binEntropy δ) > 1` for every `c > 1` (`exists_delta_for_c_gt_one`).
   - Two-sided symmetric Hoeffding imbalance bound `Pr[||V_x| - |V_y|| > 10 * √n] ≤ 2 * exp(-50)`
     holding for all `n ≥ 1` (`hoeffding_partition_imbalance`, via
     `PNP.ForrelationQuantumQueryCore.symm_hoeffding_tail`).
   - Exact binomial slice counting (`card_side_filter_subset_eq`) and a telescoping
     hypergeometric-vs-binomial inequality `C(⌊n/2⌋, i) * C(⌈n/2⌉, Δ - i) / C(n, Δ) ≤ 2 * C(Δ, i) / 2^Δ`
     for all `2 * Δ ≤ n + 1` (`hypergeom_le_two_mul_binom`).

3. **Random-CNF Expansion — Lemma 3.1 / Theorem A.2 (Section 3):**
   - Proves `e * (2 * e) ^ Δ < 3 * 2 ^ (3 * Δ)` (`exp_mul_two_exp_pow_lt`), exact `s = 1`
     zero-failure guard (`prob_singleton_fails_expansion_eq_zero`), general expansion bound for
     every `0 < κ < 2 ^ (-(3 * c + 1) / (ε * c))` (`random_deltaGraph_not_expander_prob_le`), and
     the explicit quantitative `18 * α² / n²` instantiation at `κ = 2 ^ (-(3 * c + 2) / (ε * c))`
     (`random_deltaCNF_not_expander_quantitative`).

4. **Existence of `δ`-Good Partitions — Lemma 3.2 (Section 4):**
   - Proves BOTH:
     * **Coin-flip `10 * √n` partition** (`sokolov24_lem32_coinflip_good_partition`) via Hoeffding
       `2 * exp(-50)` and Markov factor `4` (`1 - 2 e^{-50} - 1/4 - 1/4 > 0`); and
     * **Exact-balanced `B = 1` partition** (`sokolov24_lem32_balanced_good_partition`) over
       `BalancedSide n` (`|V_x| = ⌊n / 2⌋`, `||V_x| - |V_y|| ≤ 1`) via the telescoping
       hypergeometric bound and Markov factor `4` (`1 - 1/4 - 1/4 = 1/2 > 0`), eliminating any
       `-10 * √n` loss in the `1 < c ≤ 800` regime.

5. **Main Theorems — Sokolov Theorem 1.3 / Theorem 4.2 (Section 5):**
   - **`sokolov24_thm42_general_c_gt_1` (`c > 1`):** High-probability unsatisfiability and
     `2 ^ (n ^ β)` lower bound (`β > 0`) for arbitrary `[LinearOrder R]` `TriangleDAGOver R`,
     real-coefficient semantic `SemCPProof`, and syntactic `CPProof`.
   - **`sokolov24_thm13_thm42_tight_c_gt_800` (`c > 800`, `δ = 1 / 100`):** High-probability
     unsatisfiability and **tight `2 ^ (λ * n) = 2 ^ Ω(n)`** lower bound for `TriangleDAGOver R`,
     `SemCPProof`, and `CPProof`.
   - **`sokolov24_thm13_canonical_log_cnf`:** Non-vacuous canonical instantiation at
     `Δ = ⌈c * log₂ n⌉` and `m = ⌈α * n * 2 ^ Δ⌉` for all `n ≥ N₀`.

## Prior Art and Attribution

External Lean 4 formalizations of semantic Cutting Planes and triangle-DAG communication
protocols include `cslib-community/cslib-frontier` (`CuttingPlanes/SemanticLowerBound.lean` and
`RealWPluck/{TriangleDAG,HarnikRazTriangleDAG}.lean`). This formalization of Sokolov's random
`Θ(log n)`-CNF bottleneck-counting lower bound is self-contained over
`PNP.Sokolov24BottleneckCountingLB`, `PNP.ForrelationQuantumQueryCore`, and Mathlib.

## References

- Dmitry Sokolov (2024), *Random `(log n)`-CNF Are Hard for Cutting Planes (Again)*,
  *STOC 2024*, pp. 2008–2015 (`https://doi.org/10.1145/3618260.3649636`); ECCC Report TR23-086.
- Vašek Chvátal and Endre Szemerédi (1988), *Many Hard Examples for Resolution*,
  *J. ACM* 35(4), pp. 759–768 (`https://doi.org/10.1145/48014.48016`).
- Pavel Hrubeš and Pavel Pudlák (2017), *Random Formulas, Monotone Circuits, and Interpolation*,
  *FOCS 2017*, pp. 121–131 (`https://doi.org/10.1109/FOCS.2017.20`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Sokolov24RandomLogCNFCuttingPlanes

open scoped BigOperators Classical
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.BoundedDepthFregeAndInterpolation (CPProof)
open PNP.ForrelationQuantumQueryCore (uniformExpect symm_hoeffding_tail)
open PNP.Sokolov24TwoWidthTriangleDAGCore
open PNP.Sokolov24BottleneckCountingLB

/-! ## Section 1: Finite Random `Δ`-CNF Space `𝔉(m, n, Δ)` and Chvátal–Szemerédi Theorem 1.2 -/

/-- A `Δ`-element subset of `Fin n` representing the variable support of a `Δ`-clause. -/
abbrev DeltaVarSet (n Δ : Nat) : Type :=
  {S : Finset (Fin n) // S.card = Δ}

/-- Exact cardinality of `DeltaVarSet n Δ`: `Nat.choose n Δ`. -/
theorem card_deltaVarSet (n Δ : Nat) :
    Fintype.card (DeltaVarSet n Δ) = Nat.choose n Δ := by
  have heq : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = Δ)) =
      (Finset.univ : Finset (Fin n)).powersetCard Δ := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [Fintype.card_subtype, heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Finite sample space `𝔊(m, n, Δ)` of `m`-clause `Δ`-uniform bipartite graphs on `Fin n`. -/
abbrev DeltaGraph (n m Δ : Nat) : Type :=
  Fin m → DeltaVarSet n Δ

/-- Exact cardinality of `DeltaGraph n m Δ`: `(Nat.choose n Δ) ^ m`. -/
theorem card_deltaGraph (n m Δ : Nat) :
    Fintype.card (DeltaGraph n m Δ) = (Nat.choose n Δ) ^ m := by
  rw [Fintype.card_fun, card_deltaVarSet, Fintype.card_fin]

/-- A `Δ`-clause with `Δ` distinct variables (`DeltaVarSet n Δ`) and an explicit sign for each
variable in canonical ascending order. -/
abbrev DeltaClause (n Δ : Nat) : Type :=
  DeltaVarSet n Δ × (Fin Δ → Bool)

/-- Exact cardinality of `DeltaClause n Δ`: `Nat.choose n Δ * 2 ^ Δ`. -/
theorem card_deltaClause (n Δ : Nat) :
    Fintype.card (DeltaClause n Δ) = Nat.choose n Δ * 2 ^ Δ := by
  rw [Fintype.card_prod, card_deltaVarSet, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Finite sample space `𝔉(m, n, Δ)` of random `m`-clause `Δ`-CNFs over `Fin n` sampled
uniformly with repetition (Sokolov Definition 1.1). -/
abbrev DeltaCNF (n m Δ : Nat) : Type :=
  Fin m → DeltaClause n Δ

/-- Exact cardinality of `DeltaCNF n m Δ`: `(Nat.choose n Δ * 2 ^ Δ) ^ m`. -/
theorem card_deltaCNF (n m Δ : Nat) :
    Fintype.card (DeltaCNF n m Δ) = (Nat.choose n Δ * 2 ^ Δ) ^ m := by
  rw [Fintype.card_fun, card_deltaClause, Fintype.card_fin]

/-- Compile a `DeltaClause n Δ` into a concrete `Clause n` (`List (Lit n)`) using the canonical
ascending list `S.sort (· ≤ ·)` of its `Δ` distinct variables. -/
def DeltaClause.toClause {n Δ : Nat} (c : DeltaClause n Δ) : Clause n :=
  let sorted := c.1.1.sort (· ≤ ·)
  have hlen : sorted.length = Δ := by rw [Finset.length_sort, c.1.2]
  (List.finRange Δ).map fun j => Lit.mk (sorted[j.val]'(by omega)) (c.2 j)

/-- The variable support `clauseVars c.toClause` of a `DeltaClause` is identically `c.1.1`. -/
theorem clauseVars_deltaClause_toClause {n Δ : Nat} (c : DeltaClause n Δ) :
    clauseVars c.toClause = c.1.1 := by
  let sorted := c.1.1.sort (· ≤ ·)
  have hlen : sorted.length = Δ := by rw [Finset.length_sort, c.1.2]
  ext v
  simp only [clauseVars, DeltaClause.toClause, List.mem_toFinset, List.mem_map, List.mem_finRange,
    true_and]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact (Finset.mem_sort (r := (· ≤ ·))).mp
      (List.getElem_mem (by rw [Finset.length_sort, c.1.2]; exact j.isLt))
  · intro hv
    have hv_s : v ∈ sorted := (Finset.mem_sort (r := (· ≤ ·))).mpr hv
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hv_s
    refine ⟨Lit.mk (sorted[idx]'hidx) (c.2 ⟨idx, by omega⟩), ⟨⟨idx, by omega⟩, rfl⟩, hget⟩

/-- Every `DeltaClause n Δ` has exact variable cardinality `Δ`. -/
theorem card_clauseVars_deltaClause {n Δ : Nat} (c : DeltaClause n Δ) :
    (clauseVars c.toClause).card = Δ := by
  rw [clauseVars_deltaClause_toClause]
  exact c.1.2

/-- Convert `φ : DeltaCNF n m Δ` into an `IndexedCNF n m`. -/
def DeltaCNF.toIndexedCNF {n m Δ : Nat} (φ : DeltaCNF n m Δ) : IndexedCNF n m :=
  fun i => (φ i).toClause

/-- Convert `φ : DeltaCNF n m Δ` into a concrete `CNF n`. -/
def DeltaCNF.toCNF {n m Δ : Nat} (φ : DeltaCNF n m Δ) : CNF n :=
  φ.toIndexedCNF.toCNF

/-- Extract the underlying `Δ`-uniform bipartite dependency graph `G : DeltaGraph n m Δ` of `φ`. -/
def DeltaCNF.graph {n m Δ : Nat} (φ : DeltaCNF n m Δ) : DeltaGraph n m Δ :=
  fun i => (φ i).1

/-- Canonical bijection factoring `DeltaCNF n m Δ` into its dependency graph and sign matrix. -/
def deltaCNFEquiv (n m Δ : Nat) :
    DeltaCNF n m Δ ≃ DeltaGraph n m Δ × (Fin m → Fin Δ → Bool) where
  toFun φ := (fun i => (φ i).1, fun i => (φ i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact marginal identity: for any graph property `P : DeltaGraph n m Δ → Prop`, the fraction
of `φ ∈ DeltaCNF n m Δ` satisfying `P φ.graph` equals the fraction of `G ∈ DeltaGraph n m Δ`
satisfying `P G`. -/
theorem card_deltaCNF_graph_pred {n m Δ : Nat} (P : DeltaGraph n m Δ → Prop) [DecidablePred P]
    (hpos : 0 < Nat.choose n Δ) :
    ((Finset.univ.filter (fun φ : DeltaCNF n m Δ => P φ.graph)).card : ℝ) /
        (Fintype.card (DeltaCNF n m Δ) : ℝ) =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card (DeltaGraph n m Δ) : ℝ) := by
  have hcard_eq :
      (Finset.univ.filter (fun φ : DeltaCNF n m Δ => P φ.graph)).card =
      (Finset.univ.filter P).card * (2 ^ Δ) ^ m := by
    let e := deltaCNFEquiv n m Δ
    have hbij : (Finset.univ.filter (fun φ : DeltaCNF n m Δ => P φ.graph)).card =
        ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin m → Fin Δ → Bool))).card := by
      refine Finset.card_bij (fun φ _ => e φ) ?_ ?_ ?_
      · intro φ hφ
        rw [Finset.mem_product, Finset.mem_filter]
        exact ⟨⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2⟩, Finset.mem_univ _⟩
      · intro φ₁ _ φ₂ _ h; exact e.injective h
      · intro p hp
        rw [Finset.mem_product, Finset.mem_filter] at hp
        refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.2⟩, e.apply_symm_apply p⟩
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
  rw [hcard_eq, card_deltaCNF, card_deltaGraph]
  have h2pos : (0 : ℝ) < ((2 : ℝ) ^ Δ) ^ m := by positivity
  have hch_pos : (0 : ℝ) < ((Nat.choose n Δ : ℝ)) ^ m := by
    have : (0 : ℝ) < (Nat.choose n Δ : ℝ) := Nat.cast_pos.mpr hpos
    positivity
  push_cast
  rw [mul_pow]
  field_simp [ne_of_gt h2pos, ne_of_gt hch_pos]

private theorem card_deltaClause_sat_eq {n Δ : Nat} (α : Assignment n) :
    (Finset.univ.filter (fun c : DeltaClause n Δ => c.toClause.eval α = true)).card =
      Nat.choose n Δ * (2 ^ Δ - 1) := by
  have hcompl :
      (Finset.univ.filter (fun c : DeltaClause n Δ => c.toClause.eval α = false)).card =
        Nat.choose n Δ := by
    have hbad_eq : ∀ S : DeltaVarSet n Δ,
        let sorted := S.1.sort (· ≤ ·)
        let badSign : Fin Δ → Bool := fun j => !(α (sorted[j.val]'(by rw [Finset.length_sort, S.2]; exact j.isLt)))
        ∀ signs : Fin Δ → Bool,
          (DeltaClause.toClause (S, signs)).eval α = false ↔ signs = badSign := by
      intro S sorted badSign signs
      simp only [DeltaClause.toClause, Clause.eval, List.any_eq_false, List.mem_map,
        List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff, Lit.eval,
        beq_eq_false_iff_ne]
      constructor
      · intro h
        funext j
        have hj := h j
        simp only [beq_iff_eq] at hj
        dsimp only [badSign]
        change ¬ (α (sorted[j.val]'(by rw [Finset.length_sort, S.2]; exact j.isLt)) = signs j) at hj
        cases ha : α (sorted[j.val]'(by rw [Finset.length_sort, S.2]; exact j.isLt)) <;>
        cases hs : signs j <;> simp_all
      · rintro rfl j
        dsimp only [badSign, sorted]
        cases α (sorted[j.val]'(by rw [Finset.length_sort, S.2]; exact j.isLt)) <;> decide
    rw [← card_deltaVarSet n Δ]
    refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ hc₁ c₂ hc₂ h1
      rcases c₁ with ⟨S₁, s₁⟩
      rcases c₂ with ⟨S₂, s₂⟩
      dsimp only at h1
      subst h1
      have h1f : (DeltaClause.toClause (S₁, s₁)).eval α = false := (Finset.mem_filter.mp hc₁).2
      have h2f : (DeltaClause.toClause (S₁, s₂)).eval α = false := (Finset.mem_filter.mp hc₂).2
      have hs1 := (hbad_eq S₁ s₁).mp h1f
      have hs2 := (hbad_eq S₁ s₂).mp h2f
      rw [hs1, hs2]
    · intro S _
      let sorted := S.1.sort (· ≤ ·)
      let badSign : Fin Δ → Bool := fun j =>
        !(α (sorted[j.val]'(by rw [Finset.length_sort, S.2]; exact j.isLt)))
      exact ⟨(S, badSign),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hbad_eq S badSign).mpr rfl⟩, rfl⟩
  have hsum :
      (Finset.univ.filter (fun c : DeltaClause n Δ => c.toClause.eval α = true)).card +
      (Finset.univ.filter (fun c : DeltaClause n Δ => c.toClause.eval α = false)).card =
      Fintype.card (DeltaClause n Δ) := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun c : DeltaClause n Δ => c.toClause.eval α = true))
        (Finset.univ.filter (fun c : DeltaClause n Δ => c.toClause.eval α = false)) := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      have ht := (Finset.mem_filter.mp h1).2
      have hf := (Finset.mem_filter.mp h2).2
      rw [ht] at hf; cases hf
    have hunion :
        (Finset.univ.filter (fun c : DeltaClause n Δ => c.toClause.eval α = true)) ∪
        (Finset.univ.filter (fun c : DeltaClause n Δ => c.toClause.eval α = false)) =
        Finset.univ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases c.toClause.eval α <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  rw [hcompl, card_deltaClause] at hsum
  have h1le : 1 ≤ 2 ^ Δ := Nat.one_le_pow Δ 2 (by omega)
  have hmul : Nat.choose n Δ * (2 ^ Δ - 1) + Nat.choose n Δ = Nat.choose n Δ * 2 ^ Δ := by
    calc Nat.choose n Δ * (2 ^ Δ - 1) + Nat.choose n Δ
        = Nat.choose n Δ * ((2 ^ Δ - 1) + 1) := by ring
      _ = Nat.choose n Δ * 2 ^ Δ := by rw [Nat.sub_add_cancel h1le]
  omega

/-- **Chvátal–Szemerédi Theorem 1.2 (`random_deltaCNF_sat_prob_le`):**
For any `Δ ≤ n` and `m`, the fraction of satisfiable formulas in `𝔉(m, n, Δ)` is at most
`2 ^ n * exp (-m / 2 ^ Δ)` (and hence at most `(2 * exp (-α)) ^ n` whenever `α * n * 2 ^ Δ ≤ m`). -/
theorem random_deltaCNF_sat_prob_le {n m Δ : Nat} (hΔ : Δ ≤ n) :
    ((Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
        ∃ α : Assignment n, φ.toCNF.eval α = true)).card : ℝ) /
      (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
      (2 : ℝ) ^ n * Real.exp (-(m : ℝ) / (2 : ℝ) ^ Δ) := by
  have hch_pos : 0 < Nat.choose n Δ := Nat.choose_pos hΔ
  have hcard_pos : (0 : ℝ) < (Fintype.card (DeltaCNF n m Δ) : ℝ) := by
    rw [card_deltaCNF]; positivity
  have hsub :
      Finset.univ.filter (fun φ : DeltaCNF n m Δ => ∃ α : Assignment n, φ.toCNF.eval α = true) ⊆
      (Finset.univ : Finset (Assignment n)).biUnion (fun α =>
        Finset.univ.filter (fun φ : DeltaCNF n m Δ => φ.toCNF.eval α = true)) := by
    intro φ hφ
    rcases (Finset.mem_filter.mp hφ).2 with ⟨α, hsat⟩
    exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ α,
      Finset.mem_filter.mpr ⟨Finset.mem_univ φ, hsat⟩⟩
  have hper_alpha : ∀ α : Assignment n,
      (Finset.univ.filter (fun φ : DeltaCNF n m Δ => φ.toCNF.eval α = true)).card =
        (Nat.choose n Δ * (2 ^ Δ - 1)) ^ m := by
    intro α
    let goodC := Finset.univ.filter (fun c : DeltaClause n Δ => c.toClause.eval α = true)
    have heq : Finset.univ.filter (fun φ : DeltaCNF n m Δ => φ.toCNF.eval α = true) =
        Fintype.piFinset (fun _ : Fin m => goodC) := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, goodC,
        DeltaCNF.toCNF, IndexedCNF.toCNF, DeltaCNF.toIndexedCNF, CNF.eval_eq_true_iff,
        List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    rw [heq, Fintype.card_piFinset_const, card_deltaClause_sat_eq α]
  have hunion_nat :
      (Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
        ∃ α : Assignment n, φ.toCNF.eval α = true)).card ≤
      2 ^ n * (Nat.choose n Δ * (2 ^ Δ - 1)) ^ m := by
    calc (Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
            ∃ α : Assignment n, φ.toCNF.eval α = true)).card
        ≤ ∑ α : Assignment n,
            (Finset.univ.filter (fun φ : DeltaCNF n m Δ => φ.toCNF.eval α = true)).card :=
          le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      _ = ∑ _α : Assignment n, (Nat.choose n Δ * (2 ^ Δ - 1)) ^ m :=
          Finset.sum_congr rfl fun α _ => hper_alpha α
      _ = Fintype.card (Assignment n) * (Nat.choose n Δ * (2 ^ Δ - 1)) ^ m := by simp
      _ = 2 ^ n * (Nat.choose n Δ * (2 ^ Δ - 1)) ^ m := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hbase_le : ((2 ^ Δ - 1 : Nat) : ℝ) / (2 : ℝ) ^ Δ ≤ Real.exp (-(1 : ℝ) / (2 : ℝ) ^ Δ) := by
    have h1le : 1 ≤ 2 ^ Δ := Nat.one_le_pow Δ 2 (by omega)
    have hsub_r : ((2 ^ Δ - 1 : Nat) : ℝ) = (2 : ℝ) ^ Δ - 1 := by
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hsub_r, sub_div, div_self (by positivity : (2 : ℝ) ^ Δ ≠ 0), neg_div]
    have hexp := Real.add_one_le_exp (-(1 / (2 : ℝ) ^ Δ))
    linarith
  have hpow_le : (((2 ^ Δ - 1 : Nat) : ℝ) / (2 : ℝ) ^ Δ) ^ m ≤
      Real.exp (-(m : ℝ) / (2 : ℝ) ^ Δ) := by
    calc (((2 ^ Δ - 1 : Nat) : ℝ) / (2 : ℝ) ^ Δ) ^ m
        ≤ (Real.exp (-(1 : ℝ) / (2 : ℝ) ^ Δ)) ^ m :=
          pow_le_pow_left₀ (by positivity) hbase_le m
      _ = Real.exp ((m : ℝ) * (-(1 : ℝ) / (2 : ℝ) ^ Δ)) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-(m : ℝ) / (2 : ℝ) ^ Δ) := by congr 1; ring
  have hratio : ((2 ^ n * (Nat.choose n Δ * (2 ^ Δ - 1)) ^ m : Nat) : ℝ) /
      (Fintype.card (DeltaCNF n m Δ) : ℝ) =
      (2 : ℝ) ^ n * (((2 ^ Δ - 1 : Nat) : ℝ) / (2 : ℝ) ^ Δ) ^ m := by
    rw [card_deltaCNF]
    push_cast
    rw [mul_pow, mul_pow, div_pow]
    have hch_ne : ((Nat.choose n Δ : ℝ)) ^ m ≠ 0 := by
      have : (0 : ℝ) < (Nat.choose n Δ : ℝ) := Nat.cast_pos.mpr hch_pos
      positivity
    have h2ne : ((2 : ℝ) ^ Δ) ^ m ≠ 0 := by positivity
    field_simp [hch_ne, h2ne]
  have h1 : ((Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
        ∃ α : Assignment n, φ.toCNF.eval α = true)).card : ℝ) /
      (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
      ((2 ^ n * (Nat.choose n Δ * (2 ^ Δ - 1)) ^ m : Nat) : ℝ) /
      (Fintype.card (DeltaCNF n m Δ) : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hunion_nat) (le_of_lt hcard_pos)
  rw [hratio] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left hpow_le (by positivity))

/-! ## Section 2: Elementary Probability Toolkit (Binary Entropy, Hoeffding, and Hypergeometric) -/

/-- Binary entropy function `H(x) = -x log₂ x - (1 - x) log₂ (1 - x)` on `(0, 1)` (extended by
`0` outside `(0, 1)`). -/
noncomputable def binEntropy (x : ℝ) : ℝ :=
  if x ≤ 0 ∨ 1 ≤ x then 0
  else -(x * Real.logb 2 x + (1 - x) * Real.logb 2 (1 - x))

/-- Exact identity: `δ ^ (δ * Δ) * (1 - δ) ^ ((1 - δ) * Δ) = 2 ^ (-(binEntropy δ * Δ))` for
`0 < δ < 1`. -/
theorem rpow_binEntropy_eq {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (Δ : ℝ) :
    δ ^ (δ * Δ) * (1 - δ) ^ ((1 - δ) * Δ) = (2 : ℝ) ^ (-(binEntropy δ * Δ)) := by
  have hnot : ¬ (δ ≤ 0 ∨ 1 ≤ δ) := by push Not; exact ⟨h0, h1⟩
  have h1pos : 0 < 1 - δ := by linarith
  have hδ_eq : δ = (2 : ℝ) ^ Real.logb 2 δ :=
    (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) h0).symm
  have h1δ_eq : 1 - δ = (2 : ℝ) ^ Real.logb 2 (1 - δ) :=
    (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) h1pos).symm
  have hrewrite : δ ^ (δ * Δ) * (1 - δ) ^ ((1 - δ) * Δ) =
      ((2 : ℝ) ^ Real.logb 2 δ) ^ (δ * Δ) * ((2 : ℝ) ^ Real.logb 2 (1 - δ)) ^ ((1 - δ) * Δ) := by
    rw [← hδ_eq, ← h1δ_eq]
  rw [hrewrite, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  unfold binEntropy
  simp only [hnot, ↓reduceIte]
  congr 1
  ring

/-- **Elementary Binary-Entropy Binomial Tail Bound (`sum_choose_le_two_pow_binEntropy`):**
For every `Δ : Nat` and `0 < δ ≤ 1 / 2`,
`∑_{i ≤ δ Δ} C(Δ, i) ≤ 2 ^ (binEntropy δ * Δ)`. -/
theorem sum_choose_le_two_pow_binEntropy (Δ : Nat) {δ : ℝ} (h0 : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    (∑ i ∈ (Finset.range (Δ + 1)).filter (fun i : Nat => (i : ℝ) ≤ δ * (Δ : ℝ)),
        (Nat.choose Δ i : ℝ)) ≤
      (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) := by
  have h1 : δ < 1 := by linarith
  have h1pos : 0 < 1 - δ := by linarith
  have hratio_le1 : δ / (1 - δ) ≤ 1 := (div_le_one h1pos).mpr (by linarith)
  have hratio_pos : 0 < δ / (1 - δ) := div_pos h0 h1pos
  have hterm : ∀ i ∈ (Finset.range (Δ + 1)).filter (fun i : Nat => (i : ℝ) ≤ δ * (Δ : ℝ)),
      δ ^ (δ * (Δ : ℝ)) * (1 - δ) ^ ((1 - δ) * (Δ : ℝ)) ≤ δ ^ i * (1 - δ) ^ (Δ - i) := by
    intro i hi
    have hi_le_Δ : i ≤ Δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have hi_le : (i : ℝ) ≤ δ * (Δ : ℝ) := (Finset.mem_filter.mp hi).2
    have hpow_dec : (δ / (1 - δ)) ^ (δ * (Δ : ℝ)) ≤ (δ / (1 - δ)) ^ (i : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 hi_le
    have hlhs : (δ / (1 - δ)) ^ (δ * (Δ : ℝ)) * (1 - δ) ^ (Δ : ℝ) =
        δ ^ (δ * (Δ : ℝ)) * (1 - δ) ^ ((1 - δ) * (Δ : ℝ)) := by
      rw [Real.div_rpow (le_of_lt h0) (le_of_lt h1pos), div_mul_eq_mul_div,
        mul_div_assoc, ← Real.rpow_sub h1pos]
      congr 2; ring
    have hrhs : (δ / (1 - δ)) ^ (i : ℝ) * (1 - δ) ^ (Δ : ℝ) = δ ^ i * (1 - δ) ^ (Δ - i) := by
      rw [Real.rpow_natCast, Real.rpow_natCast, div_pow, div_mul_eq_mul_div, mul_div_assoc]
      have hpow_split : (1 - δ) ^ Δ = (1 - δ) ^ (Δ - i) * (1 - δ) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hi_le_Δ]
      rw [hpow_split, mul_div_cancel_right₀ _ (pow_ne_zero i (ne_of_gt h1pos))]
    rw [← hlhs, ← hrhs]
    exact mul_le_mul_of_nonneg_right hpow_dec (Real.rpow_nonneg (le_of_lt h1pos) _)
  have hmul :
      (δ ^ (δ * (Δ : ℝ)) * (1 - δ) ^ ((1 - δ) * (Δ : ℝ))) *
        (∑ i ∈ (Finset.range (Δ + 1)).filter (fun i : Nat => (i : ℝ) ≤ δ * (Δ : ℝ)),
          (Nat.choose Δ i : ℝ)) ≤ 1 := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ (Finset.range (Δ + 1)).filter (fun i : Nat => (i : ℝ) ≤ δ * (Δ : ℝ)),
            (δ ^ (δ * (Δ : ℝ)) * (1 - δ) ^ ((1 - δ) * (Δ : ℝ))) * (Nat.choose Δ i : ℝ)
        ≤ ∑ i ∈ (Finset.range (Δ + 1)).filter (fun i : Nat => (i : ℝ) ≤ δ * (Δ : ℝ)),
            (δ ^ i * (1 - δ) ^ (Δ - i)) * (Nat.choose Δ i : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right (hterm i hi) (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ Finset.range (Δ + 1),
            (δ ^ i * (1 - δ) ^ (Δ - i)) * (Nat.choose Δ i : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro i _ _
          have h1nn : 0 ≤ 1 - δ := le_of_lt h1pos
          positivity
      _ = (δ + (1 - δ)) ^ Δ := (add_pow δ (1 - δ) Δ).symm
      _ = 1 := by norm_num
  rw [rpow_binEntropy_eq h0 h1 (Δ : ℝ), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hmul
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) := by positivity
  have hmul2 := mul_le_mul_of_nonneg_left hmul (le_of_lt h2pos)
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt h2pos), one_mul, mul_one] at hmul2
  exact hmul2

/-- Explicit threshold at `δ = 1 / 100`: `binEntropy (1 / 100) < 9 / 100`
(via `100 * (100 / 99) ^ 99 ≤ 100 * exp 1 < 300 < 512 = 2 ^ 9`). -/
theorem binEntropy_one_hundredth_lt : binEntropy (1 / 100 : ℝ) < 9 / 100 := by
  have hnot : ¬ ((1 / 100 : ℝ) ≤ 0 ∨ 1 ≤ (1 / 100 : ℝ)) := by norm_num
  unfold binEntropy
  simp only [hnot, ↓reduceIte]
  have h1 : ((100 / 99 : ℝ)) ^ 99 ≤ Real.exp 1 := by
    have hstep : (100 / 99 : ℝ) ≤ Real.exp (1 / 99 : ℝ) := by
      have := Real.add_one_le_exp (1 / 99 : ℝ)
      linarith
    calc ((100 / 99 : ℝ)) ^ 99 ≤ (Real.exp (1 / 99 : ℝ)) ^ 99 :=
          pow_le_pow_left₀ (by norm_num) hstep 99
      _ = Real.exp ((99 : ℝ) * (1 / 99 : ℝ)) := (Real.exp_nat_mul _ 99).symm
      _ = Real.exp 1 := by norm_num
  have h300 : (100 : ℝ) * (100 / 99 : ℝ) ^ 99 < (2 : ℝ) ^ 9 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : (100 : ℝ) * (100 / 99 : ℝ) ^ 99 < 300 := by nlinarith
    linarith [show (300 : ℝ) < (2 : ℝ) ^ 9 by norm_num]
  have hlog : Real.logb 2 ((100 : ℝ) * (100 / 99 : ℝ) ^ 99) < 9 := by
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h300
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlt
    linarith
  have hlog_expand : Real.logb 2 ((100 : ℝ) * (100 / 99 : ℝ) ^ 99) =
      -(Real.logb 2 (1 / 100 : ℝ) + 99 * Real.logb 2 (1 - 1 / 100 : ℝ)) := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
    have ha : Real.logb 2 (100 : ℝ) = -Real.logb 2 (1 / 100 : ℝ) := by
      rw [one_div, Real.logb_inv, neg_neg]
    have hb : Real.logb 2 (100 / 99 : ℝ) = -Real.logb 2 (1 - 1 / 100 : ℝ) := by
      have h99 : (100 / 99 : ℝ) = (1 - 1 / 100 : ℝ)⁻¹ := by norm_num
      rw [h99, Real.logb_inv]
    rw [ha, hb]; ring
  rw [hlog_expand] at hlog
  linarith

/-- Elementary upper bound `binEntropy δ ≤ 5 * Real.sqrt δ` for all `0 < δ ≤ 1 / 2`. -/
theorem binEntropy_le_five_sqrt {δ : ℝ} (h0 : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    binEntropy δ ≤ 5 * Real.sqrt δ := by
  have h1 : δ < 1 := by linarith
  have hnot : ¬ (δ ≤ 0 ∨ 1 ≤ δ) := by push Not; exact ⟨h0, h1⟩
  have hlog2_ge : (2 / 3 : ℝ) < Real.log 2 := by
    have hexp_23 : Real.exp (2 / 3 : ℝ) < 2 := by
      have hcube : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      have he_lt : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq_lt : Real.exp 1 ^ 2 < 8 := by nlinarith [Real.exp_pos 1]
      have hc_lt : Real.exp (2 / 3 : ℝ) ^ 3 < 2 ^ 3 := by linarith
      by_contra hge
      push Not at hge
      have : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    have := Real.log_lt_log (Real.exp_pos _) hexp_23
    rwa [Real.log_exp] at this
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr h0
  have hterm1 : -(δ * Real.logb 2 δ) ≤ 3 * Real.sqrt δ := by
    rw [Real.logb]
    have hlog_inv : -Real.log δ = 2 * Real.log ((Real.sqrt δ)⁻¹) := by
      rw [Real.log_inv, Real.log_sqrt (le_of_lt h0)]; ring
    have hlog_le : Real.log ((Real.sqrt δ)⁻¹) ≤ (Real.sqrt δ)⁻¹ :=
      le_trans (Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)) (by linarith)
    have hnum : -(δ * Real.log δ) ≤ 2 * Real.sqrt δ := by
      have hsq_eq : δ * (Real.sqrt δ)⁻¹ = Real.sqrt δ := by
        calc δ * (Real.sqrt δ)⁻¹ = (Real.sqrt δ * Real.sqrt δ) * (Real.sqrt δ)⁻¹ := by
              rw [Real.mul_self_sqrt (le_of_lt h0)]
          _ = Real.sqrt δ * (Real.sqrt δ * (Real.sqrt δ)⁻¹) := by ring
          _ = Real.sqrt δ := by rw [mul_inv_cancel₀ (ne_of_gt hsq_pos), mul_one]
      calc -(δ * Real.log δ) = δ * (-Real.log δ) := by ring
        _ = 2 * (δ * Real.log ((Real.sqrt δ)⁻¹)) := by rw [hlog_inv]; ring
        _ ≤ 2 * (δ * (Real.sqrt δ)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (le_of_lt h0)) (by norm_num)
        _ = 2 * Real.sqrt δ := by rw [hsq_eq]
    have hdiv : -(δ * Real.log δ) / Real.log 2 ≤ 3 * Real.sqrt δ := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    have heq : -(δ * (Real.log δ / Real.log 2)) = -(δ * Real.log δ) / Real.log 2 := by ring
    rw [heq]; exact hdiv
  have hterm2 : -((1 - δ) * Real.logb 2 (1 - δ)) ≤ 2 * Real.sqrt δ := by
    rw [Real.logb]
    have h1pos : 0 < 1 - δ := by linarith
    have hlog_inv : -Real.log (1 - δ) = Real.log (1 + δ / (1 - δ)) := by
      have heq : (1 - δ)⁻¹ = 1 + δ / (1 - δ) := by field_simp [ne_of_gt h1pos]; ring
      rw [← Real.log_inv, heq]
    have hlog_le : Real.log (1 + δ / (1 - δ)) ≤ δ / (1 - δ) :=
      le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
    have hnum : -((1 - δ) * Real.log (1 - δ)) ≤ δ := by
      calc -((1 - δ) * Real.log (1 - δ)) = (1 - δ) * (-Real.log (1 - δ)) := by ring
        _ = (1 - δ) * Real.log (1 + δ / (1 - δ)) := by rw [hlog_inv]
        _ ≤ (1 - δ) * (δ / (1 - δ)) := mul_le_mul_of_nonneg_left hlog_le (le_of_lt h1pos)
        _ = δ := mul_div_cancel₀ δ (ne_of_gt h1pos)
    have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
      have hsq : δ ^ 2 ≤ (Real.sqrt δ) ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt h0)]; nlinarith
      nlinarith [hsq_pos]
    have hdiv : -((1 - δ) * Real.log (1 - δ)) / Real.log 2 ≤ 2 * Real.sqrt δ := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    have heq : -((1 - δ) * (Real.log (1 - δ) / Real.log 2)) =
        -((1 - δ) * Real.log (1 - δ)) / Real.log 2 := by ring
    rw [heq]; exact hdiv
  unfold binEntropy
  simp only [hnot, ↓reduceIte]
  linarith

/-- Constructive existence of `δ ∈ (0, 1 / 2]` satisfying `c * (1 - δ - binEntropy δ) > 1` for
every constant `c > 1`. -/
theorem exists_delta_for_c_gt_one {c : ℝ} (hc : 1 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 1 < c * (1 - δ - binEntropy δ) := by
  let t : ℝ := min (1 / 2) ((1 - 1 / c) / 12)
  have ht_pos : 0 < t := by
    apply lt_min (by norm_num)
    have : 0 < 1 - 1 / c := by
      have h1 : 1 / c < 1 := (div_lt_one (by linarith)).mpr hc
      linarith
    linarith
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_gap : t ≤ (1 - 1 / c) / 12 := min_le_right _ _
  refine ⟨t ^ 2, by positivity, by nlinarith, ?_⟩
  have hsqrt : Real.sqrt (t ^ 2) = t := Real.sqrt_sq (le_of_lt ht_pos)
  have hH : binEntropy (t ^ 2) ≤ 5 * t := by
    have := binEntropy_le_five_sqrt (by positivity : 0 < t ^ 2) (by nlinarith : t ^ 2 ≤ 1 / 2)
    rwa [hsqrt] at this
  have hsum : t ^ 2 + binEntropy (t ^ 2) ≤ 6 * t := by nlinarith
  have hlt : 1 / c < 1 - t ^ 2 - binEntropy (t ^ 2) := by
    have hgap_pos : 0 < 1 - 1 / c := by
      have : 1 / c < 1 := (div_lt_one (by linarith)).mpr hc
      linarith
    linarith
  have hmul := mul_lt_mul_of_pos_left hlt (by linarith : 0 < c)
  rw [mul_one_div_cancel (by linarith : c ≠ 0)] at hmul
  exact hmul

/-- **Two-Sided Symmetric Hoeffding Partition Balance Bound (`hoeffding_partition_imbalance`):**
For EVERY `n ≥ 1` (zero `δ ≤ 1` side-condition!), a uniformly random variable partition
`side : Fin n → Bool` violates `||V_x| - |V_y|| ≤ 10 * √n` with probability at most
`2 * exp (-50) < 1 / 25`. -/
theorem hoeffding_partition_imbalance {n : Nat} (hn : 1 ≤ n) :
    ((Finset.univ.filter (fun side : Fin n → Bool =>
        10 * Real.sqrt (n : ℝ) < |((xVars side).card : ℝ) - ((yVars side).card : ℝ)|)).card : ℝ) /
      (2 : ℝ) ^ n ≤ 2 * Real.exp (-50) := by
  let X : Fin n → Bool → ℝ := fun _ b => if b then -1 else 1
  have hsymm : ∀ r b, X r (!b) = -X r b := by
    intro _ b; cases b <;> norm_num [X]
  have hB : ∀ r b, |X r b| ≤ (1 : ℝ) := by
    intro _ b; cases b <;> norm_num [X]
  have ha : (0 : ℝ) < 10 * Real.sqrt (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  have hhoeff := symm_hoeffding_tail (Ω := Bool) hn (fun b => !b) Bool.not_not X hsymm
    (by norm_num : (0 : ℝ) < 1) hB ha
  have hsum_eq : ∀ side : Fin n → Bool,
      (∑ r : Fin n, X r (side r)) = ((xVars side).card : ℝ) - ((yVars side).card : ℝ) := by
    intro side
    have hdisj : Disjoint (xVars side) (yVars side) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      rw [a1] at a2; cases a2
    have hunion : xVars side ∪ yVars side = Finset.univ := by
      ext v; simp only [xVars, yVars, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; cases side v <;> simp
    rw [← hunion, Finset.sum_union hdisj]
    have hx : ∑ v ∈ xVars side, X v (side v) = ((xVars side).card : ℝ) := by
      have : ∀ v ∈ xVars side, X v (side v) = 1 := fun v hv => by
        simp [X, (Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl this]; simp
    have hy : ∑ v ∈ yVars side, X v (side v) = -((yVars side).card : ℝ) := by
      have : ∀ v ∈ yVars side, X v (side v) = -1 := fun v hv => by
        simp [X, (Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl this]; simp
    rw [hx, hy]; ring
  have hexp_eq : -(10 * Real.sqrt (n : ℝ)) ^ 2 / (2 * (n : ℝ) * 1 ^ 2) = -50 := by
    have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp [hnpos]
    ring
  rw [hexp_eq] at hhoeff
  have hlhs_eq :
      uniformExpect (fun ωs : Fin n → Bool =>
        if 10 * Real.sqrt (n : ℝ) < |∑ r : Fin n, X r (ωs r)| then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun side : Fin n → Bool =>
        10 * Real.sqrt (n : ℝ) < |((xVars side).card : ℝ) - ((yVars side).card : ℝ)|)).card : ℝ) /
      (2 : ℝ) ^ n := by
    unfold uniformExpect
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_cast
    rw [hcard, inv_mul_eq_div]
    congr 1
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun side _ => ?_
    dsimp only
    rw [hsum_eq side]
    simp
  rw [← hlhs_eq]
  exact hhoeff

/-- Elementary bound `2 * Real.exp (-50) < 1 / 25`. -/
theorem two_mul_exp_neg_fifty_lt : 2 * Real.exp (-50) < 1 / 25 := by
  have h51 : (51 : ℝ) ≤ Real.exp 50 := by
    have := Real.add_one_le_exp (50 : ℝ); linarith
  have hinv : Real.exp (-50) ≤ 1 / 51 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h51
  linarith

/-- Exact binomial counting of random partitions `side : Fin n → Bool` assigning exactly `i`
variables of a `Δ`-subset `S` to `V_x`. -/
theorem card_side_filter_subset_eq {n Δ : Nat} (S : Finset (Fin n)) (hS : S.card = Δ) (i : Nat) :
    (Finset.univ.filter (fun side : Fin n → Bool =>
      (S.filter (fun v => side v = false)).card = i)).card =
      Nat.choose Δ i * 2 ^ (n - Δ) := by
  let SC := Finset.univ \ S
  have hSC_card : SC.card = n - Δ := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    change SC.card + S.card = Finset.univ.card at h
    rw [Finset.card_univ, Fintype.card_fin, hS] at h
    omega
  let e : (Fin n → Bool) ≃ ({v // v ∈ S} → Bool) × ({v // v ∈ SC} → Bool) :=
    { toFun := fun side => (fun v => side v.1, fun v => side v.1)
      invFun := fun p v => if h : v ∈ S then p.1 ⟨v, h⟩
        else p.2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩⟩
      left_inv := fun side => by funext v; by_cases h : v ∈ S <;> simp [h]
      right_inv := fun p => by
        ext v
        · simp [v.2]
        · have hv : v.1 ∉ S := (Finset.mem_sdiff.mp v.2).2
          simp [hv] }
  let goodS := (Finset.univ : Finset ({v // v ∈ S} → Bool)).filter
    (fun f => (Finset.univ.filter (fun v : {v // v ∈ S} => f v = false)).card = i)
  have hbij :
      (Finset.univ.filter (fun side : Fin n → Bool =>
        (S.filter (fun v => side v = false)).card = i)).card =
      (goodS ×ˢ (Finset.univ : Finset ({v // v ∈ SC} → Bool))).card := by
    refine Finset.card_bij (fun side _ => e side) ?_ ?_ ?_
    · intro side hside
      rw [Finset.mem_product]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      have heq_card : (Finset.univ.filter (fun v : {v // v ∈ S} => side v.1 = false)).card =
          (S.filter (fun v => side v = false)).card := by
        refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
        · intro v hv; exact Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩
        · intro v₁ _ v₂ _ h; exact Subtype.ext h
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwS, hwf⟩
          exact ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwf⟩, rfl⟩
      change (Finset.univ.filter (fun v : {v // v ∈ S} => side v.1 = false)).card = i
      rw [heq_card]
      exact (Finset.mem_filter.mp hside).2
    · intro s₁ _ s₂ _ h; exact e.injective h
    · intro p hp
      rw [Finset.mem_product] at hp
      refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply p⟩
      have heq_card : (S.filter (fun v => e.symm p v = false)).card =
          (Finset.univ.filter (fun v : {v // v ∈ S} => p.1 v = false)).card := by
        refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
        · intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvS, hvf⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa [e, hvS] using hvf
        · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
        · intro v hv
          refine ⟨v.1, Finset.mem_filter.mpr ⟨v.2, ?_⟩, rfl⟩
          simpa [e, v.2] using (Finset.mem_filter.mp hv).2
      rw [heq_card]
      exact (Finset.mem_filter.mp hp.1).2
  have hgoodS_card : goodS.card = Nat.choose Δ i := by
    have hbij2 : goodS.card = (S.powersetCard i).card := by
      refine Finset.card_bij (fun f _ => S.filter (fun v => if h : v ∈ S then f ⟨v, h⟩ = false else false))
        ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        have hce : (S.filter (fun v => if h : v ∈ S then f ⟨v, h⟩ = false else false)).card =
            (Finset.univ.filter (fun v : {v // v ∈ S} => f v = false)).card := by
          refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).1⟩) ?_ ?_ ?_
          · intro v hv
            rcases Finset.mem_filter.mp hv with ⟨hvS, hvf⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [hvS] using hvf
          · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
          · intro v hv
            exact ⟨v.1, Finset.mem_filter.mpr ⟨v.2, by simpa [v.2] using (Finset.mem_filter.mp hv).2⟩, rfl⟩
        rw [hce]
        exact (Finset.mem_filter.mp hf).2
      · intro f₁ _ f₂ _ h
        funext v
        have hv1 : v.1 ∈ S.filter (fun w => if hw : w ∈ S then f₁ ⟨w, hw⟩ = false else false) ↔
            f₁ v = false := by simp [v.2]
        have hv2 : v.1 ∈ S.filter (fun w => if hw : w ∈ S then f₂ ⟨w, hw⟩ = false else false) ↔
            f₂ v = false := by simp [v.2]
        rw [h] at hv1
        have hiff : f₁ v = false ↔ f₂ v = false := hv1.symm.trans hv2
        cases h1 : f₁ v <;> cases h2 : f₂ v <;> simp_all
      · intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨hTS, hTcard⟩
        let f : {v // v ∈ S} → Bool := fun v => decide (v.1 ∉ T)
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hce : (Finset.univ.filter (fun v : {v // v ∈ S} => f v = false)).card = T.card := by
            refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
            · intro v hv
              have := (Finset.mem_filter.mp hv).2
              simpa [f] using this
            · intro v₁ _ v₂ _ h; exact Subtype.ext h
            · intro w hw
              exact ⟨⟨w, hTS hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f, hw]⟩, rfl⟩
          rw [hce, hTcard]
        · ext w
          simp only [Finset.mem_filter, f]
          constructor
          · rintro ⟨hwS, hw⟩; simpa [hwS] using hw
          · intro hwT; exact ⟨hTS hwT, by simp [hTS hwT, hwT]⟩
    rw [hbij2, Finset.card_powersetCard, hS]
  rw [hbij, Finset.card_product, hgoodS_card, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe, hSC_card]

private theorem descFactorial_mul_two_pow_le {n Δ i : Nat} (hΔ : 2 * Δ ≤ n + 1) (hi : i ≤ Δ) :
    let h := n / 2
    2 ^ Δ * (h.descFactorial i * (n - h).descFactorial (Δ - i)) ≤
      2 * n.descFactorial Δ := by
  intro h
  by_cases hvalid : i ≤ h ∧ Δ - i ≤ n - h
  · have hstep1 : 2 ^ Δ * (h.descFactorial i * (n - h).descFactorial (Δ - i)) =
        (∏ a ∈ Finset.range i, (2 * (h - a))) *
        (∏ b ∈ Finset.range (Δ - i), (2 * ((n - h) - b))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_range, Finset.card_range, Nat.descFactorial_eq_prod_range,
        Nat.descFactorial_eq_prod_range]
      have hpow : 2 ^ i * 2 ^ (Δ - i) = 2 ^ Δ := by rw [← pow_add, Nat.add_sub_of_le hi]
      calc 2 ^ Δ * ((∏ a ∈ Finset.range i, (h - a)) * ∏ b ∈ Finset.range (Δ - i), (n - h - b))
          = (2 ^ i * 2 ^ (Δ - i)) *
              ((∏ a ∈ Finset.range i, (h - a)) * ∏ b ∈ Finset.range (Δ - i), (n - h - b)) := by
            rw [hpow]
        _ = (2 ^ i * ∏ a ∈ Finset.range i, (h - a)) *
              (2 ^ (Δ - i) * ∏ b ∈ Finset.range (Δ - i), (n - h - b)) := by ring
    let r := min i (Δ - i)
    -- Map `k ∈ Finset.range Δ` bijectively to the `Δ` factors `(2 * (h - a))` and `(2 * (n - h - b))`:
    let factor : Nat → Nat := fun k =>
      if k < 2 * r then
        if k % 2 = 0 then 2 * ((n - h) - k / 2) else 2 * (h - k / 2)
      else if i ≤ Δ - i then
        2 * ((n - h) - (k - r))
      else
        2 * (h - (k - r))
    have hfactor_le : ∀ k ∈ Finset.range Δ, factor k ≤ n + 1 - k := by
      intro k hk
      have hkΔ : k < Δ := Finset.mem_range.mp hk
      dsimp only [factor]
      split_ifs with h1 h2 h3
      · omega
      · omega
      · omega
      · omega
    have hprod_eq : (∏ a ∈ Finset.range i, (2 * (h - a))) *
        (∏ b ∈ Finset.range (Δ - i), (2 * ((n - h) - b))) =
        ∏ k ∈ Finset.range Δ, factor k := by
      let evens := (Finset.range Δ).filter (fun k => k < 2 * r ∧ k % 2 = 0)
      let odds := (Finset.range Δ).filter (fun k => k < 2 * r ∧ k % 2 ≠ 0)
      let tail := (Finset.range Δ).filter (fun k => ¬ (k < 2 * r))
      have hdisj_eo : Disjoint evens odds := by
        rw [Finset.disjoint_left]; intro k h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      have hdisj_eot : Disjoint (evens ∪ odds) tail := by
        rw [Finset.disjoint_left]; intro k h1 h2
        rcases Finset.mem_union.mp h1 with h1 | h1
        · exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
        · exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
      have hunion : (evens ∪ odds) ∪ tail = Finset.range Δ := by
        ext k
        simp only [evens, odds, tail, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
        · intro hk
          by_cases hlt : k < 2 * r
          · by_cases hev : k % 2 = 0
            · exact Or.inl (Or.inl ⟨hk, hlt, hev⟩)
            · exact Or.inl (Or.inr ⟨hk, hlt, hev⟩)
          · exact Or.inr ⟨hk, hlt⟩
      have hpe : ∏ k ∈ evens, factor k = ∏ m ∈ Finset.range r, (2 * ((n - h) - m)) := by
        symm
        refine Finset.prod_bij (fun m _ => 2 * m) ?_ ?_ ?_ ?_
        · intro m hm
          have hmr : m < r := Finset.mem_range.mp hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
        · intro m₁ _ m₂ _ heq; omega
        · intro k hk
          rcases Finset.mem_filter.mp hk with ⟨_, hlt, hev⟩
          exact ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m hm
          have hmr : m < r := Finset.mem_range.mp hm
          dsimp only [factor]
          have h1 : 2 * m < 2 * r := by omega
          have h2 : (2 * m) % 2 = 0 := by omega
          have h3 : (2 * m) / 2 = m := by omega
          simp [h1, h2, h3]
      have hpo : ∏ k ∈ odds, factor k = ∏ m ∈ Finset.range r, (2 * (h - m)) := by
        symm
        refine Finset.prod_bij (fun m _ => 2 * m + 1) ?_ ?_ ?_ ?_
        · intro m hm
          have hmr : m < r := Finset.mem_range.mp hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
        · intro m₁ _ m₂ _ heq; omega
        · intro k hk
          rcases Finset.mem_filter.mp hk with ⟨_, hlt, hodd⟩
          exact ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m hm
          have hmr : m < r := Finset.mem_range.mp hm
          dsimp only [factor]
          have h1 : 2 * m + 1 < 2 * r := by omega
          have h2 : ¬ ((2 * m + 1) % 2 = 0) := by omega
          have h3 : (2 * m + 1) / 2 = m := by omega
          simp [h1, h2, h3]
      rw [← hunion, Finset.prod_union hdisj_eot, Finset.prod_union hdisj_eo, hpe, hpo]
      by_cases hle : i ≤ Δ - i
      · have hr_eq : r = i := min_eq_left hle
        have hpt : ∏ k ∈ tail, factor k = ∏ b ∈ Finset.Ico r (Δ - i), (2 * ((n - h) - b)) := by
          symm
          refine Finset.prod_bij (fun b _ => b + r) ?_ ?_ ?_ ?_
          · intro b hb
            rcases Finset.mem_Ico.mp hb with ⟨hb1, hb2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
          · intro b₁ _ b₂ _ heq; omega
          · intro k hk
            rcases Finset.mem_filter.mp hk with ⟨hkΔ, hge⟩
            have hkΔ' := Finset.mem_range.mp hkΔ
            exact ⟨k - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro b hb
            rcases Finset.mem_Ico.mp hb with ⟨hb1, hb2⟩
            dsimp only [factor]
            have h1 : ¬ (b + r < 2 * r) := by omega
            have hsub : b + r - r = b := by omega
            simp [h1, hle, hsub]
        rw [hpt, mul_comm (∏ m ∈ Finset.range r, (2 * ((n - h) - m))), mul_assoc,
          ← Finset.prod_range_mul_prod_Ico _ (by omega : r ≤ Δ - i), hr_eq]
      · have hr_eq : r = Δ - i := min_eq_right (Nat.le_of_not_ge hle)
        have hpt : ∏ k ∈ tail, factor k = ∏ a ∈ Finset.Ico r i, (2 * (h - a)) := by
          symm
          refine Finset.prod_bij (fun a _ => a + r) ?_ ?_ ?_ ?_
          · intro a ha
            rcases Finset.mem_Ico.mp ha with ⟨ha1, ha2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
          · intro a₁ _ a₂ _ heq; omega
          · intro k hk
            rcases Finset.mem_filter.mp hk with ⟨hkΔ, hge⟩
            have hkΔ' := Finset.mem_range.mp hkΔ
            exact ⟨k - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro a ha
            rcases Finset.mem_Ico.mp ha with ⟨ha1, ha2⟩
            dsimp only [factor]
            have h1 : ¬ (a + r < 2 * r) := by omega
            have hsub : a + r - r = a := by omega
            simp [h1, hle, hsub]
        rw [hpt, mul_assoc, ← Finset.prod_range_mul_prod_Ico _ (by omega : r ≤ i), hr_eq, mul_comm]
    have htele : ∏ k ∈ Finset.range Δ, (n + 1 - k) ≤ 2 * n.descFactorial Δ := by
      rw [← Nat.descFactorial_eq_prod_range (n + 1) Δ]
      have hrel : (n + 1).descFactorial Δ * (n + 1 - Δ) = (n + 1) * n.descFactorial Δ := by
        have h1 := Nat.succ_descFactorial_succ n Δ
        have h2 := Nat.descFactorial_succ (n + 1) Δ
        rw [mul_comm, ← h2, h1]
      have h2le : n + 1 ≤ 2 * (n + 1 - Δ) := by omega
      have hpos_den : 0 < n + 1 - Δ := by omega
      have hmul_le : (n + 1).descFactorial Δ * (n + 1 - Δ) ≤
          (2 * n.descFactorial Δ) * (n + 1 - Δ) := by
        rw [hrel]
        calc (n + 1) * n.descFactorial Δ
            ≤ (2 * (n + 1 - Δ)) * n.descFactorial Δ := Nat.mul_le_mul_right _ h2le
          _ = (2 * n.descFactorial Δ) * (n + 1 - Δ) := by ring
      exact Nat.le_of_mul_le_mul_right hmul_le hpos_den
    rw [hstep1, hprod_eq]
    exact le_trans (Finset.prod_le_prod hfactor_le) htele
  · have hzero : h.descFactorial i * (n - h).descFactorial (Δ - i) = 0 := by
      by_cases h1 : i ≤ h
      · have h2 : n - h < Δ - i := by omega
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr h2, mul_zero]
      · have h1' : h < i := by omega
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr h1', zero_mul]
    rw [hzero, mul_zero]
    exact Nat.zero_le _

/-- **Telescoping Hypergeometric-vs-Binomial Inequality (`hypergeom_le_two_mul_binom`):**
For `2 * Δ ≤ n + 1`, `h = n / 2`, and `0 ≤ i ≤ Δ`, the exact balanced hypergeometric probability
satisfies `C(h, i) * C(n - h, Δ - i) / C(n, Δ) ≤ 2 * C(Δ, i) / 2 ^ Δ`. -/
theorem hypergeom_le_two_mul_binom {n Δ i : Nat} (hΔ : 2 * Δ ≤ n + 1) (hi : i ≤ Δ) :
    ((Nat.choose (n / 2) i * Nat.choose (n - n / 2) (Δ - i) : Nat) : ℝ) / (Nat.choose n Δ : ℝ) ≤
      2 * ((Nat.choose Δ i : ℝ) / (2 : ℝ) ^ Δ) := by
  have hΔ_le_n : Δ ≤ n := by omega
  have hch_pos : (0 : ℝ) < (Nat.choose n Δ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hΔ_le_n)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Δ := by positivity
  have hnat : 2 ^ Δ * (Nat.choose (n / 2) i * Nat.choose (n - n / 2) (Δ - i)) ≤
      2 * (Nat.choose Δ i * Nat.choose n Δ) := by
    have hdf := descFactorial_mul_two_pow_le hΔ hi
    have hfact_pos : 0 < i.factorial * (Δ - i).factorial * Δ.factorial := by
      have h1 := Nat.factorial_pos i
      have h2 := Nat.factorial_pos (Δ - i)
      have h3 := Nat.factorial_pos Δ
      positivity
    apply Nat.le_of_mul_le_mul_right _ hfact_pos
    have hL : (2 ^ Δ * (Nat.choose (n / 2) i * Nat.choose (n - n / 2) (Δ - i))) *
        (i.factorial * (Δ - i).factorial * Δ.factorial) =
        (2 ^ Δ * ((n / 2).descFactorial i * (n - n / 2).descFactorial (Δ - i))) * Δ.factorial := by
      have h1 : Nat.choose (n / 2) i * i.factorial = (n / 2).descFactorial i := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      have h2 : Nat.choose (n - n / 2) (Δ - i) * (Δ - i).factorial =
          (n - n / 2).descFactorial (Δ - i) := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      calc (2 ^ Δ * (Nat.choose (n / 2) i * Nat.choose (n - n / 2) (Δ - i))) *
              (i.factorial * (Δ - i).factorial * Δ.factorial)
          = 2 ^ Δ * ((Nat.choose (n / 2) i * i.factorial) *
              (Nat.choose (n - n / 2) (Δ - i) * (Δ - i).factorial)) * Δ.factorial := by ring
        _ = (2 ^ Δ * ((n / 2).descFactorial i * (n - n / 2).descFactorial (Δ - i))) *
              Δ.factorial := by rw [h1, h2]
    have hR : (2 * (Nat.choose Δ i * Nat.choose n Δ)) *
        (i.factorial * (Δ - i).factorial * Δ.factorial) =
        (2 * n.descFactorial Δ) * Δ.factorial := by
      have h1 : Nat.choose Δ i * (i.factorial * (Δ - i).factorial) = Δ.factorial := by
        rw [← Nat.mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hi
      have h2 : Nat.choose n Δ * Δ.factorial = n.descFactorial Δ := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      calc (2 * (Nat.choose Δ i * Nat.choose n Δ)) *
              (i.factorial * (Δ - i).factorial * Δ.factorial)
          = 2 * (Nat.choose n Δ * Δ.factorial) *
              (Nat.choose Δ i * (i.factorial * (Δ - i).factorial)) := by ring
        _ = (2 * n.descFactorial Δ) * Δ.factorial := by rw [h1, h2]
    rw [hL, hR]
    exact Nat.mul_le_mul_right _ hdf
  rw [mul_div_assoc', div_le_div_iff₀ hch_pos h2pos]
  have hr : (2 : ℝ) ^ Δ * ((Nat.choose (n / 2) i * Nat.choose (n - n / 2) (Δ - i) : Nat) : ℝ) ≤
      2 * ((Nat.choose Δ i : ℝ) * (Nat.choose n Δ : ℝ)) := by exact_mod_cast hnat
  linarith

/-- Exact-balanced variable partitions `side : Fin n → Bool` with `|V_x| = n / 2` (so
`||V_x| - |V_y|| ≤ 1` deterministically). -/
abbrev BalancedSide (n : Nat) : Type :=
  {side : Fin n → Bool // (xVars side).card = n / 2}

/-- Exact cardinality of `BalancedSide n`: `Nat.choose n (n / 2)`. -/
theorem card_balancedSide (n : Nat) :
    Fintype.card (BalancedSide n) = Nat.choose n (n / 2) := by
  rw [Fintype.card_subtype]
  have hbij : (Finset.univ.filter (fun side : Fin n → Bool => (xVars side).card = n / 2)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard (n / 2)).card := by
    refine Finset.card_bij (fun side _ => xVars side) ?_ ?_ ?_
    · intro side hside
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hside).2⟩
    · intro s₁ _ s₂ _ h
      funext v
      have hv1 : v ∈ xVars s₁ ↔ s₁ v = false := by simp [xVars]
      have hv2 : v ∈ xVars s₂ ↔ s₂ v = false := by simp [xVars]
      rw [h] at hv1
      have hiff : s₁ v = false ↔ s₂ v = false := hv1.symm.trans hv2
      cases h1 : s₁ v <;> cases h2 : s₂ v <;> simp_all
    · intro A hA
      rcases Finset.mem_powersetCard.mp hA with ⟨_, hAcard⟩
      let s : Fin n → Bool := fun v => decide (v ∉ A)
      have hx_eq : xVars s = A := by
        ext v; simp [xVars, s]
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hx_eq, hAcard]⟩, hx_eq⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact hypergeometric counting of `BalancedSide n` partitions placing `i` variables of a
`Δ`-subset `S` into `V_x`. -/
theorem card_balancedSide_filter_subset_eq {n Δ : Nat} (S : Finset (Fin n)) (hS : S.card = Δ)
    {i : Nat} (hi : i ≤ n / 2) :
    (Finset.univ.filter (fun b : BalancedSide n =>
      (S.filter (fun v => b.1 v = false)).card = i)).card =
      Nat.choose Δ i * Nat.choose (n - Δ) (n / 2 - i) := by
  let SC := Finset.univ \ S
  have hSC_card : SC.card = n - Δ := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    change SC.card + S.card = Finset.univ.card at h
    rw [Finset.card_univ, Fintype.card_fin, hS] at h
    omega
  have hbij :
      (Finset.univ.filter (fun b : BalancedSide n =>
        (S.filter (fun v => b.1 v = false)).card = i)).card =
      ((S.powersetCard i) ×ˢ (SC.powersetCard (n / 2 - i))).card := by
    refine Finset.card_bij
      (fun b _ => (S.filter (fun v => b.1 v = false), SC.filter (fun v => b.1 v = false)))
      ?_ ?_ ?_
    · intro b hb
      have hbi : (S.filter (fun v => b.1 v = false)).card = i := (Finset.mem_filter.mp hb).2
      have hdisj : Disjoint (S.filter (fun v => b.1 v = false))
          (SC.filter (fun v => b.1 v = false)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      have hunion : S.filter (fun v => b.1 v = false) ∪ SC.filter (fun v => b.1 v = false) =
          xVars b.1 := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, SC, Finset.mem_sdiff, Finset.mem_univ,
          true_and, xVars]
        by_cases hv : v ∈ S <;> simp [hv]
      have hsum : (S.filter (fun v => b.1 v = false)).card +
          (SC.filter (fun v => b.1 v = false)).card = n / 2 := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, b.2]
      rw [hbi] at hsum
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      dsimp only
      exact ⟨⟨Finset.filter_subset _ _, hbi⟩, ⟨Finset.filter_subset _ _, by omega⟩⟩
    · intro b₁ _ b₂ _ heq
      have h1 : S.filter (fun v => b₁.1 v = false) = S.filter (fun v => b₂.1 v = false) :=
        congrArg Prod.fst heq
      have h2 : SC.filter (fun v => b₁.1 v = false) = SC.filter (fun v => b₂.1 v = false) :=
        congrArg Prod.snd heq
      apply Subtype.ext
      funext v
      by_cases hv : v ∈ S
      · have ha : v ∈ S.filter (fun w => b₁.1 w = false) ↔ b₁.1 v = false := by simp [hv]
        have hb : v ∈ S.filter (fun w => b₂.1 w = false) ↔ b₂.1 v = false := by simp [hv]
        rw [h1] at ha
        have hiff : b₁.1 v = false ↔ b₂.1 v = false := ha.symm.trans hb
        cases hb1 : b₁.1 v <;> cases hb2 : b₂.1 v <;> simp_all
      · have hv' : v ∈ SC := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        have ha : v ∈ SC.filter (fun w => b₁.1 w = false) ↔ b₁.1 v = false := by simp [hv']
        have hb : v ∈ SC.filter (fun w => b₂.1 w = false) ↔ b₂.1 v = false := by simp [hv']
        rw [h2] at ha
        have hiff : b₁.1 v = false ↔ b₂.1 v = false := ha.symm.trans hb
        cases hb1 : b₁.1 v <;> cases hb2 : b₂.1 v <;> simp_all
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rcases Finset.mem_powersetCard.mp h1 with ⟨h1S, h1c⟩
      rcases Finset.mem_powersetCard.mp h2 with ⟨h2SC, h2c⟩
      let s : Fin n → Bool := fun v => decide (v ∉ p.1 ∪ p.2)
      have hdisj : Disjoint p.1 p.2 := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        exact (Finset.mem_sdiff.mp (h2SC hv2)).2 (h1S hv1)
      have hx_eq : xVars s = p.1 ∪ p.2 := by
        ext v; simp only [xVars, Finset.mem_filter, Finset.mem_univ, true_and, s,
          decide_eq_false_iff_not, not_not]
      have hs_card : (xVars s).card = n / 2 := by
        rw [hx_eq, Finset.card_union_of_disjoint hdisj, h1c, h2c]; omega
      have hf1 : S.filter (fun v => s v = false) = p.1 := by
        ext v
        simp only [Finset.mem_filter, s, decide_eq_false_iff_not, not_not, Finset.mem_union]
        constructor
        · rintro ⟨hvS, hv1 | hv2⟩
          · exact hv1
          · exact absurd hvS (Finset.mem_sdiff.mp (h2SC hv2)).2
        · intro hv1; exact ⟨h1S hv1, Or.inl hv1⟩
      have hf2 : SC.filter (fun v => s v = false) = p.2 := by
        ext v
        simp only [Finset.mem_filter, s, decide_eq_false_iff_not, not_not, Finset.mem_union]
        constructor
        · rintro ⟨hvSC, hv1 | hv2⟩
          · exact absurd (h1S hv1) (Finset.mem_sdiff.mp hvSC).2
          · exact hv2
        · intro hv2; exact ⟨h2SC hv2, Or.inr hv2⟩
      refine ⟨⟨s, hs_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf1, h1c]⟩,
        Prod.ext hf1 hf2⟩
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hS, hSC_card]

/-- Exact hypergeometric probability identity for `BalancedSide n` (`i ≤ Δ ≤ n` and `i ≤ n / 2`):
`Pr_{b ∈ BalancedSide n}[|S ∩ V_x(b)| = i] = C(⌊n/2⌋, i) * C(⌈n/2⌉, Δ - i) / C(n, Δ)`. -/
theorem balancedSide_subset_prob_eq {n Δ i : Nat} (S : Finset (Fin n)) (hS : S.card = Δ)
    (hΔ : Δ ≤ n) (hiΔ : i ≤ Δ) (hih : i ≤ n / 2) :
    ((Finset.univ.filter (fun b : BalancedSide n =>
        (S.filter (fun v => b.1 v = false)).card = i)).card : ℝ) /
      (Fintype.card (BalancedSide n) : ℝ) =
      ((Nat.choose (n / 2) i * Nat.choose (n - n / 2) (Δ - i) : Nat) : ℝ) /
      (Nat.choose n Δ : ℝ) := by
  have hcard_pos_h : (0 : ℝ) < (Nat.choose n (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hcard_pos_Δ : (0 : ℝ) < (Nat.choose n Δ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hΔ)
  rw [card_balancedSide_filter_subset_eq S hS hih, card_balancedSide,
    div_eq_div_iff hcard_pos_h.ne' hcard_pos_Δ.ne']
  have hnat : Nat.choose Δ i * Nat.choose (n - Δ) (n / 2 - i) * Nat.choose n Δ =
      Nat.choose (n / 2) i * Nat.choose (n - n / 2) (Δ - i) * Nat.choose n (n / 2) := by
    have h1 : Nat.choose n Δ * Nat.choose Δ i = Nat.choose n i * Nat.choose (n - i) (Δ - i) :=
      Nat.choose_mul hiΔ
    have h2 : Nat.choose n (n / 2) * Nat.choose (n / 2) i =
        Nat.choose n i * Nat.choose (n - i) (n / 2 - i) :=
      Nat.choose_mul hih
    by_cases hvalid : Δ - i ≤ n - n / 2
    · have h3 : Nat.choose (n - i) (Δ - i) * Nat.choose (n - Δ) (n / 2 - i) =
          Nat.choose (n - i) (n / 2 - i) * Nat.choose (n - n / 2) (Δ - i) := by
        have hsub1 : n - i - (Δ - i) = n - Δ := by omega
        have hsub2 : n - i - (n / 2 - i) = n - n / 2 := by omega
        have ha : Nat.choose (n - i) (Δ - i) * Nat.choose (n - Δ) (n / 2 - i) =
            Nat.choose (n - i) (Δ - i + (n / 2 - i)) *
            Nat.choose (Δ - i + (n / 2 - i)) (Δ - i) := by
          have := Nat.choose_mul (n := n - i) (k := Δ - i + (n / 2 - i)) (s := Δ - i) (by omega)
          rw [show Δ - i + (n / 2 - i) - (Δ - i) = n / 2 - i from by omega,
            show n - i - (Δ - i) = n - Δ from hsub1] at this
          linarith
        have hb : Nat.choose (n - i) (n / 2 - i) * Nat.choose (n - n / 2) (Δ - i) =
            Nat.choose (n - i) (Δ - i + (n / 2 - i)) *
            Nat.choose (Δ - i + (n / 2 - i)) (n / 2 - i) := by
          have := Nat.choose_mul (n := n - i) (k := Δ - i + (n / 2 - i)) (s := n / 2 - i) (by omega)
          rw [show Δ - i + (n / 2 - i) - (n / 2 - i) = Δ - i from by omega,
            show n - i - (n / 2 - i) = n - n / 2 from hsub2] at this
          linarith
        have hsymm : Nat.choose (Δ - i + (n / 2 - i)) (Δ - i) =
            Nat.choose (Δ - i + (n / 2 - i)) (n / 2 - i) := by
          rw [← Nat.choose_symm (by omega : Δ - i ≤ Δ - i + (n / 2 - i))]
          congr 1; omega
        rw [ha, hb, hsymm]
      calc Nat.choose Δ i * Nat.choose (n - Δ) (n / 2 - i) * Nat.choose n Δ
          = (Nat.choose n Δ * Nat.choose Δ i) * Nat.choose (n - Δ) (n / 2 - i) := by ring
        _ = Nat.choose n i * (Nat.choose (n - i) (Δ - i) * Nat.choose (n - Δ) (n / 2 - i)) := by
            rw [h1]; ring
        _ = Nat.choose n i * (Nat.choose (n - i) (n / 2 - i) * Nat.choose (n - n / 2) (Δ - i)) := by
            rw [h3]
        _ = (Nat.choose n i * Nat.choose (n - i) (n / 2 - i)) * Nat.choose (n - n / 2) (Δ - i) := by
            ring
        _ = (Nat.choose n (n / 2) * Nat.choose (n / 2) i) * Nat.choose (n - n / 2) (Δ - i) := by
            rw [← h2]
        _ = Nat.choose (n / 2) i * Nat.choose (n - n / 2) (Δ - i) * Nat.choose n (n / 2) := by ring
    · have hzero1 : Nat.choose (n - n / 2) (Δ - i) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      have hzero2 : Nat.choose (n - Δ) (n / 2 - i) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero1, hzero2]; ring
  exact_mod_cast hnat

/-- Tail probability of a `Δ`-subset `S` having `≤ δ * Δ` variables on the `V_x` side under a
uniformly random exact-balanced partition `BalancedSide n` (for `2 * Δ ≤ n + 1`, `0 < δ ≤ 1 / 2`):
`Pr[|S ∩ V_x| ≤ δ * Δ] ≤ 2 * 2 ^ ((binEntropy δ - 1) * Δ)`. -/
theorem balancedSide_small_x_prob_le {n Δ : Nat} (S : Finset (Fin n)) (hS : S.card = Δ)
    (hΔ : 2 * Δ ≤ n + 1) {δ : ℝ} (h0 : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    ((Finset.univ.filter (fun b : BalancedSide n =>
        ((S.filter (fun v => b.1 v = false)).card : ℝ) ≤ δ * (Δ : ℝ))).card : ℝ) /
      (Fintype.card (BalancedSide n) : ℝ) ≤
      2 * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) := by
  have hΔ_le_n : Δ ≤ n := by omega
  have hcard_pos : (0 : ℝ) < (Fintype.card (BalancedSide n) : ℝ) := by
    rw [card_balancedSide]
    exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  let Iset := (Finset.range (Δ + 1)).filter (fun i : Nat => (i : ℝ) ≤ δ * (Δ : ℝ))
  have hsub : Finset.univ.filter (fun b : BalancedSide n =>
        ((S.filter (fun v => b.1 v = false)).card : ℝ) ≤ δ * (Δ : ℝ)) ⊆
      Iset.biUnion (fun i =>
        Finset.univ.filter (fun b : BalancedSide n =>
          (S.filter (fun v => b.1 v = false)).card = i)) := by
    intro b hb
    have hle_δ := (Finset.mem_filter.mp hb).2
    have hle_Δ : (S.filter (fun v => b.1 v = false)).card ≤ Δ := by
      rw [← hS]; exact Finset.card_le_card (Finset.filter_subset _ _)
    exact Finset.mem_biUnion.mpr ⟨(S.filter (fun v => b.1 v = false)).card,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle_δ⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, rfl⟩⟩
  have hsum_card :
      ((Finset.univ.filter (fun b : BalancedSide n =>
          ((S.filter (fun v => b.1 v = false)).card : ℝ) ≤ δ * (Δ : ℝ))).card : ℝ) /
        (Fintype.card (BalancedSide n) : ℝ) ≤
      ∑ i ∈ Iset,
        ((Finset.univ.filter (fun b : BalancedSide n =>
          (S.filter (fun v => b.1 v = false)).card = i)).card : ℝ) /
        (Fintype.card (BalancedSide n) : ℝ) := by
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hcard_pos)
    exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hterm : ∀ i ∈ Iset,
      ((Finset.univ.filter (fun b : BalancedSide n =>
        (S.filter (fun v => b.1 v = false)).card = i)).card : ℝ) /
      (Fintype.card (BalancedSide n) : ℝ) ≤
      2 * ((Nat.choose Δ i : ℝ) / (2 : ℝ) ^ Δ) := by
    intro i hi
    have hiΔ : i ≤ Δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    by_cases hih : i ≤ n / 2
    · rw [balancedSide_subset_prob_eq S hS hΔ_le_n hiΔ hih]
      exact hypergeom_le_two_mul_binom hΔ hiΔ
    · have hzero : (Finset.univ.filter (fun b : BalancedSide n =>
          (S.filter (fun v => b.1 v = false)).card = i)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro b _ heq
        have hle := Finset.card_le_card (show S.filter (fun v => b.1 v = false) ⊆ xVars b.1 from
          fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩)
        rw [b.2] at hle; omega
      rw [hzero, Nat.cast_zero, zero_div]
      positivity
  calc ((Finset.univ.filter (fun b : BalancedSide n =>
          ((S.filter (fun v => b.1 v = false)).card : ℝ) ≤ δ * (Δ : ℝ))).card : ℝ) /
        (Fintype.card (BalancedSide n) : ℝ)
      ≤ ∑ i ∈ Iset, 2 * ((Nat.choose Δ i : ℝ) / (2 : ℝ) ^ Δ) :=
        le_trans hsum_card (Finset.sum_le_sum hterm)
    _ = 2 * ((∑ i ∈ Iset, (Nat.choose Δ i : ℝ)) / (2 : ℝ) ^ Δ) := by
        rw [← Finset.mul_sum, Finset.sum_div]
    _ ≤ 2 * ((2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) / (2 : ℝ) ^ Δ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact div_le_div_of_nonneg_right (sum_choose_le_two_pow_binEntropy Δ h0 hhalf) (by positivity)
    _ = 2 * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) := by
        congr 1
        rw [← Real.rpow_natCast (2 : ℝ) Δ, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring

/-! ## Section 3: Random-CNF Expansion — Sokolov Lemma 3.1 / Theorem A.2 -/

/-- Elementary ratio bound: for `Δ ≤ t ≤ n`, `C(t, Δ) / C(n, Δ) ≤ (t / n) ^ Δ`. -/
theorem choose_ratio_le_pow {n t Δ : Nat} (hΔt : Δ ≤ t) (htn : t ≤ n) (hn : 1 ≤ n) :
    (Nat.choose t Δ : ℝ) / (Nat.choose n Δ : ℝ) ≤ ((t : ℝ) / (n : ℝ)) ^ Δ := by
  have hch_pos : (0 : ℝ) < (Nat.choose n Δ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (le_trans hΔt htn))
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdf_le_nat : t.descFactorial Δ * n ^ Δ ≤ n.descFactorial Δ * t ^ Δ := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    have hn_prod : n ^ Δ = ∏ _j ∈ Finset.range Δ, n := by simp
    have ht_prod : t ^ Δ = ∏ _j ∈ Finset.range Δ, t := by simp
    rw [hn_prod, ht_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro j hj
    have hj' : j < Δ := Finset.mem_range.mp hj
    have hsub_t : (t - j) * n + j * n = t * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : j ≤ t)]
    have hsub_n : (n - j) * t + j * t = n * t := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : j ≤ n)]
    have hjnt : j * t ≤ j * n := Nat.mul_le_mul_left j htn
    have hcomm : t * n = n * t := Nat.mul_comm t n
    omega
  have hmul_nat : Nat.choose t Δ * n ^ Δ ≤ Nat.choose n Δ * t ^ Δ := by
    have h1 : Nat.choose t Δ * Δ.factorial = t.descFactorial Δ := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have h2 : Nat.choose n Δ * Δ.factorial = n.descFactorial Δ := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos Δ)
    calc (Nat.choose t Δ * n ^ Δ) * Δ.factorial
        = (Nat.choose t Δ * Δ.factorial) * n ^ Δ := by ring
      _ = t.descFactorial Δ * n ^ Δ := by rw [h1]
      _ ≤ n.descFactorial Δ * t ^ Δ := hdf_le_nat
      _ = (Nat.choose n Δ * Δ.factorial) * t ^ Δ := by rw [h2]
      _ = (Nat.choose n Δ * t ^ Δ) * Δ.factorial := by ring
  have hmul : (Nat.choose t Δ : ℝ) * (n : ℝ) ^ Δ ≤ (Nat.choose n Δ : ℝ) * (t : ℝ) ^ Δ := by
    exact_mod_cast hmul_nat
  rw [div_pow, div_le_div_iff₀ hch_pos (by positivity)]
  rw [mul_comm ((t : ℝ) ^ Δ)]
  exact hmul

/-- Elementary Stirling-free upper bound: `C(N, k) ≤ (e * N / k) ^ k` for `1 ≤ k`. -/
theorem choose_le_exp_pow {N k : Nat} (hk : 1 ≤ k) :
    (Nat.choose N k : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hseries : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hterm_le : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) hmem
    exact le_trans hterm_le hsum
  have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul]; simp
  have hdf_le : (N.descFactorial k : ℝ) ≤ (N : ℝ) ^ k := by
    have hdf_nat : N.descFactorial k ≤ N ^ k := by
      rw [Nat.descFactorial_eq_prod_range]
      calc ∏ j ∈ Finset.range k, (N - j)
          ≤ ∏ _j ∈ Finset.range k, N := Finset.prod_le_prod (fun j _ => Nat.sub_le N j)
        _ = N ^ k := by simp
    exact_mod_cast hdf_nat
  have hchoose_eq : (Nat.choose N k : ℝ) = (N.descFactorial k : ℝ) / (k.factorial : ℝ) := by
    rw [eq_div_iff (ne_of_gt hfact_pos)]
    have := Nat.descFactorial_eq_factorial_mul_choose N k
    exact_mod_cast (by linarith : Nat.choose N k * k.factorial = N.descFactorial k)
  rw [hchoose_eq, div_pow, mul_pow, ← hexp_pow]
  have hinv_fact : (1 : ℝ) / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) / (k : ℝ) ^ k := by
    rw [div_le_div_iff₀ hfact_pos (by positivity)]
    rw [div_le_iff₀ hfact_pos] at hseries
    linarith
  calc (N.descFactorial k : ℝ) / (k.factorial : ℝ)
      ≤ (N : ℝ) ^ k / (k.factorial : ℝ) := div_le_div_of_nonneg_right hdf_le (le_of_lt hfact_pos)
    _ = (N : ℝ) ^ k * ((1 : ℝ) / (k.factorial : ℝ)) := by ring
    _ ≤ (N : ℝ) ^ k * (Real.exp (k : ℝ) / (k : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hinv_fact (by positivity)
    _ = Real.exp (k : ℝ) * (N : ℝ) ^ k / (k : ℝ) ^ k := by ring

/-- Exact base estimate replacing Sokolov line 852's loose `2 ^ 2`:
`e * (2 * e) ^ Δ < 3 * 2 ^ (3 * Δ)` for all `Δ : Nat`. -/
theorem exp_mul_two_exp_pow_lt (Δ : Nat) :
    Real.exp 1 * (2 * Real.exp 1) ^ Δ < 3 * (2 : ℝ) ^ (3 * Δ) := by
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2e8 : 2 * Real.exp 1 ≤ (2 : ℝ) ^ 3 := by
    have : 2 * Real.exp 1 < 6 := by linarith
    linarith [show (6 : ℝ) ≤ (2 : ℝ) ^ 3 by norm_num]
  have hpow : (2 * Real.exp 1) ^ Δ ≤ (2 : ℝ) ^ (3 * Δ) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h2e8 Δ
  have hpos : (0 : ℝ) < (2 * Real.exp 1) ^ Δ := by positivity
  calc Real.exp 1 * (2 * Real.exp 1) ^ Δ
      < 3 * (2 * Real.exp 1) ^ Δ := mul_lt_mul_of_pos_right he3 hpos
    _ ≤ 3 * (2 : ℝ) ^ (3 * Δ) := mul_le_mul_of_nonneg_left hpow (by norm_num)

/-- Expansion failure event for a single clause subset `S ⊆ Fin m` in `G : DeltaGraph n m Δ`. -/
def FailsExpansionOn {n m Δ : Nat} (G : DeltaGraph n m Δ) (S : Finset (Fin m)) (c_exp : ℝ) : Prop :=
  ((S.biUnion (fun i => (G i).1)).card : ℝ) < c_exp * (S.card : ℝ)

/-- **`s = 1` Guard (`singleton_never_fails_expansion`):**
Every singleton `{u}` in `G : DeltaGraph n m Δ` has exact neighborhood size `Δ`, so it never fails
`(1 - ε) * Δ`-expansion when `0 ≤ ε`. -/
theorem singleton_never_fails_expansion {n m Δ : Nat} (G : DeltaGraph n m Δ) (u : Fin m)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ¬ FailsExpansionOn G {u} ((1 - ε) * (Δ : ℝ)) := by
  unfold FailsExpansionOn
  simp only [Finset.singleton_biUnion, Finset.card_singleton, Nat.cast_one, mul_one, (G u).2]
  have hΔnn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
  nlinarith

/-- Fixed-subset expansion failure bound for `S ⊆ Fin m` of size `s ≥ 2`:
if `(1 - ε) * Δ * s ≤ n` and `0 < ε < 1 / 2`, then
`Pr_G[|N_G(S)| < (1 - ε) * Δ * s] ≤ (exp ((1 - ε) * Δ) * ((1 - ε) * Δ * s / n) ^ (ε * Δ)) ^ s`. -/
theorem prob_subset_fails_expansion_le {n m Δ : Nat} (hn : 1 ≤ n) (hΔ1 : 1 ≤ Δ) (hΔn : Δ ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (S : Finset (Fin m))
    (hs2 : 2 ≤ S.card) (hds_le : (1 - ε) * (Δ : ℝ) * (S.card : ℝ) ≤ (n : ℝ)) :
    ((Finset.univ.filter (fun G : DeltaGraph n m Δ =>
        FailsExpansionOn G S ((1 - ε) * (Δ : ℝ)))).card : ℝ) /
      (Fintype.card (DeltaGraph n m Δ) : ℝ) ≤
      (Real.exp ((1 - ε) * (Δ : ℝ)) *
        (((1 - ε) * (Δ : ℝ) * (S.card : ℝ) / (n : ℝ)) ^ (ε * (Δ : ℝ)))) ^ S.card := by
  have hch_pos : 0 < Nat.choose n Δ := Nat.choose_pos hΔn
  have hG_pos : (0 : ℝ) < (Fintype.card (DeltaGraph n m Δ) : ℝ) := by
    rw [card_deltaGraph]; positivity
  let s := S.card
  let d : ℝ := (1 - ε) * (Δ : ℝ)
  let t : Nat := Nat.ceil (d * (s : ℝ)) - 1
  by_cases htΔ : t < Δ
  · -- Impossible: since `s ≥ 2`, `S` is nonempty so `|N(S)| ≥ Δ > t`, hence no graph fails!
    have hempty : Finset.univ.filter (fun G : DeltaGraph n m Δ =>
        FailsExpansionOn G S ((1 - ε) * (Δ : ℝ))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro G _ hfail
      unfold FailsExpansionOn at hfail
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hgeΔ : Δ ≤ (S.biUnion (fun i => (G i).1)).card := by
        calc Δ = (G u).1.card := (G u).2.symm
          _ ≤ (S.biUnion (fun i => (G i).1)).card :=
              Finset.card_le_card (Finset.subset_biUnion_of_mem (fun i => (G i).1) hu)
      have hlt_ceil : (S.biUnion (fun i => (G i).1)).card < Nat.ceil (d * (s : ℝ)) := by
        have h1 : ((S.biUnion (fun i => (G i).1)).card : ℝ) < d * (s : ℝ) := hfail
        have h2 : d * (s : ℝ) ≤ (Nat.ceil (d * (s : ℝ)) : ℝ) := Nat.le_ceil _
        exact_mod_cast lt_of_lt_of_le h1 h2
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    have hbase_nn : (0 : ℝ) ≤ Real.exp d * ((d * (s : ℝ) / (n : ℝ)) ^ (ε * (Δ : ℝ))) := by
      have hd_pos : 0 < d := by
        have : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ1
        dsimp only [d]; nlinarith
      positivity
    exact pow_nonneg hbase_nn s
  · have hΔ_le_t : Δ ≤ t := Nat.le_of_not_lt htΔ
    have ht_pos : 1 ≤ t := le_trans hΔ1 hΔ_le_t
    have ht_lt_ds : (t : ℝ) < d * (s : ℝ) := by
      have hds_pos : 0 < d * (s : ℝ) := by
        have hΔp : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ1
        have hsp : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
        have hd_pos : 0 < d := by dsimp only [d]; nlinarith
        positivity
      have hceil_pos : 1 ≤ Nat.ceil (d * (s : ℝ)) := Nat.one_le_iff_ne_zero.mpr
        (by intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
      have h1 : ((Nat.ceil (d * (s : ℝ)) - 1 : Nat) : ℝ) < d * (s : ℝ) := by
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]
        have hlt2 : (Nat.ceil (d * (s : ℝ)) : ℝ) < d * (s : ℝ) + 1 :=
          Nat.ceil_lt_add_one (le_of_lt hds_pos)
        linarith
      exact h1
    have ht_le_n : t ≤ n := by
      have : (t : ℝ) < (n : ℝ) := lt_of_lt_of_le ht_lt_ds hds_le
      exact_mod_cast le_of_lt this
    -- Every failing graph has `N_G(S) ⊆ T` for some `T : DeltaVarSet n t`:
    have hsub :
        Finset.univ.filter (fun G : DeltaGraph n m Δ => FailsExpansionOn G S d) ⊆
        (Finset.univ : Finset (DeltaVarSet n t)).biUnion (fun T =>
          Finset.univ.filter (fun G : DeltaGraph n m Δ => ∀ i ∈ S, (G i).1 ⊆ T.1)) := by
      intro G hG
      have hfail : ((S.biUnion (fun i => (G i).1)).card : ℝ) < d * (s : ℝ) :=
        (Finset.mem_filter.mp hG).2
      have hcard_le_t : (S.biUnion (fun i => (G i).1)).card ≤ t := by
        have hlt_ceil : (S.biUnion (fun i => (G i).1)).card < Nat.ceil (d * (s : ℝ)) := by
          exact_mod_cast lt_of_lt_of_le hfail (Nat.le_ceil _)
        omega
      obtain ⟨Tset, hsubT, hTcard⟩ :=
        Finset.exists_superset_card_eq hcard_le_t (by rw [Fintype.card_fin]; exact ht_le_n)
      refine Finset.mem_biUnion.mpr ⟨⟨Tset, hTcard⟩, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ G, fun i hi =>
          Finset.Subset.trans (Finset.subset_biUnion_of_mem (fun j => (G j).1) hi) hsubT⟩⟩
    have hper_T : ∀ T : DeltaVarSet n t,
        (Finset.univ.filter (fun G : DeltaGraph n m Δ => ∀ i ∈ S, (G i).1 ⊆ T.1)).card =
          (Nat.choose t Δ) ^ s * (Nat.choose n Δ) ^ (m - s) := by
      intro T
      let allowed : Fin m → Finset (DeltaVarSet n Δ) := fun i =>
        if i ∈ S then Finset.univ.filter (fun v : DeltaVarSet n Δ => v.1 ⊆ T.1) else Finset.univ
      have heq : Finset.univ.filter (fun G : DeltaGraph n m Δ => ∀ i ∈ S, (G i).1 ⊆ T.1) =
          Fintype.piFinset allowed := by
        ext G
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, allowed]
        constructor
        · intro h i; by_cases hi : i ∈ S <;> simp [hi]; exact h i hi
        · intro h i hi; have := h i; simpa [hi] using this
      rw [heq, Fintype.card_piFinset]
      have hcard_T : (Finset.univ.filter (fun v : DeltaVarSet n Δ => v.1 ⊆ T.1)).card =
          Nat.choose t Δ := by
        have hbij : (Finset.univ.filter (fun v : DeltaVarSet n Δ => v.1 ⊆ T.1)).card =
            (T.1.powersetCard Δ).card := by
          refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
          · intro v hv
            rw [Finset.mem_powersetCard]
            exact ⟨(Finset.mem_filter.mp hv).2, v.2⟩
          · intro v₁ _ v₂ _ h; exact Subtype.ext h
          · intro A hA
            rcases Finset.mem_powersetCard.mp hA with ⟨hAT, hAc⟩
            exact ⟨⟨A, hAc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAT⟩, rfl⟩
        rw [hbij, Finset.card_powersetCard, T.2]
      have hsplit : ∏ i : Fin m, (allowed i).card =
          (∏ i ∈ S, (allowed i).card) * (∏ i ∈ Finset.univ \ S, (allowed i).card) := by
        rw [← Finset.prod_union disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      rw [hsplit]
      have hp1 : ∏ i ∈ S, (allowed i).card = (Nat.choose t Δ) ^ s := by
        have : ∀ i ∈ S, (allowed i).card = Nat.choose t Δ := fun i hi => by
          simp [allowed, hi, hcard_T]
        rw [Finset.prod_congr rfl this, Finset.prod_const]
      have hp2 : ∏ i ∈ Finset.univ \ S, (allowed i).card = (Nat.choose n Δ) ^ (m - s) := by
        have : ∀ i ∈ Finset.univ \ S, (allowed i).card = Nat.choose n Δ := fun i hi => by
          have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
          simp [allowed, hni, card_deltaVarSet]
        rw [Finset.prod_congr rfl this, Finset.prod_const]
        congr 1
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
        rw [Finset.card_univ, Fintype.card_fin] at h
        omega
      rw [hp1, hp2]
    have hunion_nat :
        (Finset.univ.filter (fun G : DeltaGraph n m Δ => FailsExpansionOn G S d)).card ≤
        Nat.choose n t * ((Nat.choose t Δ) ^ s * (Nat.choose n Δ) ^ (m - s)) := by
      calc (Finset.univ.filter (fun G : DeltaGraph n m Δ => FailsExpansionOn G S d)).card
          ≤ ∑ T : DeltaVarSet n t,
              (Finset.univ.filter (fun G : DeltaGraph n m Δ => ∀ i ∈ S, (G i).1 ⊆ T.1)).card :=
            le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        _ = ∑ _T : DeltaVarSet n t, (Nat.choose t Δ) ^ s * (Nat.choose n Δ) ^ (m - s) :=
            Finset.sum_congr rfl fun T _ => hper_T T
        _ = Fintype.card (DeltaVarSet n t) *
              ((Nat.choose t Δ) ^ s * (Nat.choose n Δ) ^ (m - s)) := by simp
        _ = Nat.choose n t * ((Nat.choose t Δ) ^ s * (Nat.choose n Δ) ^ (m - s)) := by
            rw [card_deltaVarSet]
    have hs_le_m : s ≤ m := by
      calc s = S.card := rfl
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ S)
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
    have hprob1 :
        ((Finset.univ.filter (fun G : DeltaGraph n m Δ => FailsExpansionOn G S d)).card : ℝ) /
          (Fintype.card (DeltaGraph n m Δ) : ℝ) ≤
        (Nat.choose n t : ℝ) * (((Nat.choose t Δ : ℝ) / (Nat.choose n Δ : ℝ)) ^ s) := by
      have hunion_r :
          ((Finset.univ.filter (fun G : DeltaGraph n m Δ => FailsExpansionOn G S d)).card : ℝ) ≤
          ((Nat.choose n t * ((Nat.choose t Δ) ^ s * (Nat.choose n Δ) ^ (m - s)) : Nat) : ℝ) :=
        Nat.cast_le.mpr hunion_nat
      have hdiv := div_le_div_of_nonneg_right hunion_r (le_of_lt hG_pos)
      refine le_trans hdiv ?_
      rw [card_deltaGraph]
      have hm_split : (Nat.choose n Δ : ℝ) ^ m =
          (Nat.choose n Δ : ℝ) ^ s * (Nat.choose n Δ : ℝ) ^ (m - s) := by
        rw [← pow_add, Nat.add_sub_of_le hs_le_m]
      push_cast
      rw [hm_split, div_pow]
      have hch_s : (Nat.choose n Δ : ℝ) ^ s ≠ 0 := by
        have : (0 : ℝ) < (Nat.choose n Δ : ℝ) := Nat.cast_pos.mpr hch_pos
        positivity
      have hch_ms : (Nat.choose n Δ : ℝ) ^ (m - s) ≠ 0 := by
        have : (0 : ℝ) < (Nat.choose n Δ : ℝ) := Nat.cast_pos.mpr hch_pos
        positivity
      field_simp [hch_s, hch_ms]
      exact le_refl _
    have hstep2 : (Nat.choose n t : ℝ) * (((Nat.choose t Δ : ℝ) / (Nat.choose n Δ : ℝ)) ^ s) ≤
        (Real.exp 1 * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ (Δ * s) := by
      have h1 := choose_le_exp_pow (N := n) ht_pos
      have h2 : ((Nat.choose t Δ : ℝ) / (Nat.choose n Δ : ℝ)) ^ s ≤
          (((t : ℝ) / (n : ℝ)) ^ Δ) ^ s :=
        pow_le_pow_left₀ (by positivity) (choose_ratio_le_pow hΔ_le_t ht_le_n hn) s
      rw [← pow_mul] at h2
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have ht_le_Δs : t ≤ Δ * s := by
      have h1 : (t : ℝ) < d * (s : ℝ) := ht_lt_ds
      have h2 : d * (s : ℝ) ≤ (Δ : ℝ) * (s : ℝ) := by
        have : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
        have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        nlinarith
      exact_mod_cast le_of_lt (lt_of_lt_of_le h1 h2)
    have hstep3 : (Real.exp 1 * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ (Δ * s) =
        Real.exp (t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (Δ * s - t) := by
      have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow_split : ((t : ℝ) / (n : ℝ)) ^ (Δ * s) =
          ((t : ℝ) / (n : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ (Δ * s - t) := by
        rw [← pow_add, Nat.add_sub_of_le ht_le_Δs]
      have hexp_t : (Real.exp 1) ^ t = Real.exp (t : ℝ) := by rw [← Real.exp_nat_mul]; simp
      rw [hpow_split, div_pow, mul_pow, div_pow, hexp_t]
      field_simp [ht_ne, hn_ne]
    have hstep4 : Real.exp (t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (Δ * s - t) ≤
        Real.exp (d * (s : ℝ)) * (d * (s : ℝ) / (n : ℝ)) ^ (ε * (Δ : ℝ) * (s : ℝ)) := by
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have ht_pos_r : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
      have hds_div_pos : 0 < d * (s : ℝ) / (n : ℝ) := by
        have : (0 : ℝ) < (t : ℝ) / (n : ℝ) := div_pos ht_pos_r hnpos
        have : (t : ℝ) / (n : ℝ) ≤ d * (s : ℝ) / (n : ℝ) :=
          div_le_div_of_nonneg_right (le_of_lt ht_lt_ds) (le_of_lt hnpos)
        linarith
      have hds_div_le1 : d * (s : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnpos).mpr hds_le
      have hexp_le : Real.exp (t : ℝ) ≤ Real.exp (d * (s : ℝ)) :=
        Real.exp_le_exp.mpr (le_of_lt ht_lt_ds)
      have hbase_le : ((t : ℝ) / (n : ℝ)) ^ (Δ * s - t) ≤
          (d * (s : ℝ) / (n : ℝ)) ^ (Δ * s - t) :=
        pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (le_of_lt ht_lt_ds) (le_of_lt hnpos)) _
      have hexp_ge : ε * (Δ : ℝ) * (s : ℝ) ≤ ((Δ * s - t : Nat) : ℝ) := by
        rw [Nat.cast_sub ht_le_Δs, Nat.cast_mul]
        have : (t : ℝ) ≤ d * (s : ℝ) := le_of_lt ht_lt_ds
        dsimp only [d] at this
        linarith
      have hrpow_le : (d * (s : ℝ) / (n : ℝ)) ^ (Δ * s - t) ≤
          (d * (s : ℝ) / (n : ℝ)) ^ (ε * (Δ : ℝ) * (s : ℝ)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hds_div_pos hds_div_le1 hexp_ge
      exact mul_le_mul hexp_le (le_trans hbase_le hrpow_le) (by positivity) (by positivity)
    have hstep5 : Real.exp (d * (s : ℝ)) * (d * (s : ℝ) / (n : ℝ)) ^ (ε * (Δ : ℝ) * (s : ℝ)) =
        (Real.exp d * (d * (s : ℝ) / (n : ℝ)) ^ (ε * (Δ : ℝ))) ^ s := by
      have hds_div_nn : 0 ≤ d * (s : ℝ) / (n : ℝ) := by
        have : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ1
        have : 0 ≤ d := by nlinarith
        positivity
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast ((d * (s : ℝ) / (n : ℝ)) ^ (ε * (Δ : ℝ))) s,
        ← Real.rpow_mul hds_div_nn]
      congr 1
      · congr 1; ring
    exact le_trans (le_trans hprob1 hstep2) (by rw [hstep3, ← hstep5]; exact hstep4)

/-- **Sokolov Theorem A.2 / Lemma 3.1 (`random_deltaGraph_not_expander_prob_le`):**
Over `G ~ 𝔊(m, n, Δ)` with `1 ≤ Δ ≤ n`, `m ≤ α * n * 2 ^ Δ`, `0 < ε < 1 / 2`, `0 < κ ≤ 1`,
`r ≤ κ * n / Δ`, setting `B := 3 * α * n * 2 ^ (3 * Δ) * κ ^ (ε * Δ)`:
whenever `B ≤ 1 / 2`, the probability that `G` fails to be an `(r, Δ, (1 - ε) * Δ)`-expander is
at most `2 * B ^ 2`. In particular, for any `0 < κ < 2 ^ (-(3 * c + 1) / (ε * c))` with
`Δ ≥ c * log₂ n`, `B = o(1)` and hence `2 * B ^ 2 = o(1)`. -/
theorem random_deltaGraph_not_expander_prob_le {n m r Δ : Nat}
    (hn : 1 ≤ n) (hΔ1 : 1 ≤ Δ) (hΔn : Δ ≤ n)
    {α ε κ : ℝ} (hα : 0 < α) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hm_ub : (m : ℝ) ≤ α * (n : ℝ) * (2 : ℝ) ^ Δ)
    (hr_ub : (r : ℝ) ≤ κ * (n : ℝ) / (Δ : ℝ))
    (hB_half : 3 * α * (n : ℝ) * (2 : ℝ) ^ (3 * Δ) * κ ^ (ε * (Δ : ℝ)) ≤ 1 / 2) :
    let B : ℝ := 3 * α * (n : ℝ) * (2 : ℝ) ^ (3 * Δ) * κ ^ (ε * (Δ : ℝ))
    ((Finset.univ.filter (fun G : DeltaGraph n m Δ =>
        ∃ S : Finset (Fin m), 1 ≤ S.card ∧ S.card ≤ r ∧
          FailsExpansionOn G S ((1 - ε) * (Δ : ℝ)))).card : ℝ) /
      (Fintype.card (DeltaGraph n m Δ) : ℝ) ≤ 2 * B ^ 2 := by
  intro B
  have hch_pos : 0 < Nat.choose n Δ := Nat.choose_pos hΔn
  have hG_pos : (0 : ℝ) < (Fintype.card (DeltaGraph n m Δ) : ℝ) := by
    rw [card_deltaGraph]; positivity
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  -- Drop `s = 1` using `singleton_never_fails_expansion`:
  have hsub :
      Finset.univ.filter (fun G : DeltaGraph n m Δ =>
        ∃ S : Finset (Fin m), 1 ≤ S.card ∧ S.card ≤ r ∧
          FailsExpansionOn G S ((1 - ε) * (Δ : ℝ))) ⊆
      (Finset.Icc 2 r).biUnion (fun s =>
        ((Finset.univ : Finset (Fin m)).powersetCard s).biUnion (fun S =>
          Finset.univ.filter (fun G : DeltaGraph n m Δ =>
            FailsExpansionOn G S ((1 - ε) * (Δ : ℝ))))) := by
    intro G hG
    rcases (Finset.mem_filter.mp hG).2 with ⟨S, hS1, hSr, hfail⟩
    have hS2 : 2 ≤ S.card := by
      by_contra hlt
      have hSc1 : S.card = 1 := by omega
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hSc1
      exact singleton_never_fails_expansion G u (le_of_lt hε0) hfail
    exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_Icc.mpr ⟨hS2, hSr⟩,
      Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ G, hfail⟩⟩⟩
  have hsum_s :
      ((Finset.univ.filter (fun G : DeltaGraph n m Δ =>
          ∃ S : Finset (Fin m), 1 ≤ S.card ∧ S.card ≤ r ∧
            FailsExpansionOn G S ((1 - ε) * (Δ : ℝ)))).card : ℝ) /
        (Fintype.card (DeltaGraph n m Δ) : ℝ) ≤
      ∑ s ∈ Finset.Icc 2 r, B ^ s := by
    have h1 :
        ((Finset.univ.filter (fun G : DeltaGraph n m Δ =>
            ∃ S : Finset (Fin m), 1 ≤ S.card ∧ S.card ≤ r ∧
              FailsExpansionOn G S ((1 - ε) * (Δ : ℝ)))).card : ℝ) /
          (Fintype.card (DeltaGraph n m Δ) : ℝ) ≤
        ∑ s ∈ Finset.Icc 2 r, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
          ((Finset.univ.filter (fun G : DeltaGraph n m Δ =>
              FailsExpansionOn G S ((1 - ε) * (Δ : ℝ)))).card : ℝ) /
          (Fintype.card (DeltaGraph n m Δ) : ℝ) := by
      simp_rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hG_pos)
      have hnat : (Finset.univ.filter (fun G : DeltaGraph n m Δ =>
            ∃ S : Finset (Fin m), 1 ≤ S.card ∧ S.card ≤ r ∧
              FailsExpansionOn G S ((1 - ε) * (Δ : ℝ)))).card ≤
          ∑ s ∈ Finset.Icc 2 r, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            (Finset.univ.filter (fun G : DeltaGraph n m Δ =>
              FailsExpansionOn G S ((1 - ε) * (Δ : ℝ)))).card := by
        refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
        apply Finset.sum_le_sum
        intro s _
        exact Finset.card_biUnion_le
      exact_mod_cast hnat
    refine le_trans h1 (Finset.sum_le_sum fun s hs => ?_)
    rcases Finset.mem_Icc.mp hs with ⟨hs2, hsr⟩
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hds_over_n : (1 - ε) * (Δ : ℝ) * (s : ℝ) / (n : ℝ) ≤ κ := by
      have hs_le_r : (s : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hsr
      have hrΔ : (r : ℝ) * (Δ : ℝ) ≤ κ * (n : ℝ) := (le_div_iff₀ hΔ_pos).mp hr_ub
      have hds : (1 - ε) * (Δ : ℝ) * (s : ℝ) ≤ κ * (n : ℝ) := by
        have hΔs_nn : 0 ≤ (Δ : ℝ) * (s : ℝ) := by positivity
        have h1 : (1 - ε) * (Δ : ℝ) * (s : ℝ) ≤ (Δ : ℝ) * (s : ℝ) := by nlinarith
        have h2 : (Δ : ℝ) * (s : ℝ) ≤ (r : ℝ) * (Δ : ℝ) := by nlinarith
        linarith
      exact (div_le_iff₀ hnpos).mpr hds
    have hds_le_n : (1 - ε) * (Δ : ℝ) * (s : ℝ) ≤ (n : ℝ) := by
      have := (div_le_iff₀ hnpos).mp hds_over_n
      nlinarith
    have hper_S : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
        ((Finset.univ.filter (fun G : DeltaGraph n m Δ =>
            FailsExpansionOn G S ((1 - ε) * (Δ : ℝ)))).card : ℝ) /
          (Fintype.card (DeltaGraph n m Δ) : ℝ) ≤
        (Real.exp (Δ : ℝ) * κ ^ (ε * (Δ : ℝ))) ^ s := by
      intro S hS
      have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
      have hp := prob_subset_fails_expansion_le hn hΔ1 hΔn hε0 hε1 S
        (by rw [hScard]; exact hs2) (by rw [hScard]; exact hds_le_n)
      rw [hScard] at hp
      refine le_trans hp ?_
      have h1m : 0 ≤ 1 - ε := by linarith
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
        (Real.rpow_le_rpow (by positivity) hds_over_n (by positivity))
        (by positivity) (by positivity)
    calc ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            ((Finset.univ.filter (fun G : DeltaGraph n m Δ =>
              FailsExpansionOn G S ((1 - ε) * (Δ : ℝ)))).card : ℝ) /
            (Fintype.card (DeltaGraph n m Δ) : ℝ)
        ≤ ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard s,
            (Real.exp (Δ : ℝ) * κ ^ (ε * (Δ : ℝ))) ^ s := Finset.sum_le_sum hper_S
      _ = (Nat.choose m s : ℝ) * (Real.exp (Δ : ℝ) * κ ^ (ε * (Δ : ℝ))) ^ s := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s * (Real.exp (Δ : ℝ) * κ ^ (ε * (Δ : ℝ))) ^ s :=
          mul_le_mul_of_nonneg_right (choose_le_exp_pow (by omega)) (by positivity)
      _ = ((Real.exp 1 * (m : ℝ) / (s : ℝ)) * (Real.exp (Δ : ℝ) * κ ^ (ε * (Δ : ℝ)))) ^ s := by
          rw [← mul_pow]
      _ ≤ B ^ s := by
          apply pow_le_pow_left₀ (by positivity)
          have hm_div : (m : ℝ) / (s : ℝ) ≤ (m : ℝ) := by
            have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
            exact div_le_self (Nat.cast_nonneg m) hs1
          have hexp_Δ : Real.exp (Δ : ℝ) = (Real.exp 1) ^ Δ := by
            rw [← Real.exp_nat_mul]; simp
          have hbase := le_of_lt (exp_mul_two_exp_pow_lt Δ)
          calc (Real.exp 1 * (m : ℝ) / (s : ℝ)) * (Real.exp (Δ : ℝ) * κ ^ (ε * (Δ : ℝ)))
              = Real.exp 1 * ((m : ℝ) / (s : ℝ)) * Real.exp (Δ : ℝ) * κ ^ (ε * (Δ : ℝ)) := by ring
            _ ≤ Real.exp 1 * (m : ℝ) * Real.exp (Δ : ℝ) * κ ^ (ε * (Δ : ℝ)) := by
                have hnn : 0 ≤ Real.exp 1 * Real.exp (Δ : ℝ) * κ ^ (ε * (Δ : ℝ)) := by positivity
                nlinarith
            _ ≤ Real.exp 1 * (α * (n : ℝ) * (2 : ℝ) ^ Δ) * Real.exp (Δ : ℝ) *
                  κ ^ (ε * (Δ : ℝ)) := by
                have hnn : 0 ≤ Real.exp 1 * Real.exp (Δ : ℝ) * κ ^ (ε * (Δ : ℝ)) := by positivity
                nlinarith
            _ = α * (n : ℝ) * (Real.exp 1 * (2 * Real.exp 1) ^ Δ) * κ ^ (ε * (Δ : ℝ)) := by
                rw [hexp_Δ, mul_pow]; ring
            _ ≤ α * (n : ℝ) * (3 * (2 : ℝ) ^ (3 * Δ)) * κ ^ (ε * (Δ : ℝ)) := by
                have hnn : 0 ≤ α * (n : ℝ) * κ ^ (ε * (Δ : ℝ)) := by positivity
                nlinarith
            _ = B := by dsimp only [B]; ring
  -- Bound geometric tail `∑_{s=2}^r B^s ≤ 2 * B^2` for `0 ≤ B ≤ 1 / 2`:
  have hgeom : ∑ s ∈ Finset.Icc 2 r, B ^ s ≤ 2 * B ^ 2 := by
    by_cases hr2 : r < 2
    · have : Finset.Icc 2 r = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty]; positivity
    · have hgeom_id : (1 - B) * (∑ s ∈ Finset.Icc 2 r, B ^ s) ≤ B ^ 2 := by
        have hshift : ∑ s ∈ Finset.Icc 2 r, B ^ s =
            ∑ j ∈ Finset.range (r - 1), B ^ (j + 2) := by
          refine Finset.sum_bij (fun s _ => s - 2) ?_ ?_ ?_ ?_
          · intro s hs; rcases Finset.mem_Icc.mp hs with ⟨h1, h2⟩
            exact Finset.mem_range.mpr (by omega)
          · intro s₁ h1 s₂ h2 heq
            rcases Finset.mem_Icc.mp h1 with ⟨ha1, _⟩
            rcases Finset.mem_Icc.mp h2 with ⟨ha2, _⟩
            omega
          · intro j hj
            have hj' := Finset.mem_range.mp hj
            exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro s hs
            rcases Finset.mem_Icc.mp hs with ⟨h1, _⟩
            congr 1; omega
        rw [hshift]
        have hpull : ∑ j ∈ Finset.range (r - 1), B ^ (j + 2) =
            B ^ 2 * ∑ j ∈ Finset.range (r - 1), B ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_add, mul_comm]
        rw [hpull]
        have hgs := geom_sum_mul_neg B (r - 1)
        have hnn : 0 ≤ B ^ (r - 1) := pow_nonneg hB_nn _
        have h1 : (∑ j ∈ Finset.range (r - 1), B ^ j) * (1 - B) ≤ 1 := by linarith
        calc (1 - B) * (B ^ 2 * ∑ j ∈ Finset.range (r - 1), B ^ j)
            = B ^ 2 * ((∑ j ∈ Finset.range (r - 1), B ^ j) * (1 - B)) := by ring
          _ ≤ B ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg B)
          _ = B ^ 2 := mul_one _
      have hhalf_le : (1 / 2 : ℝ) ≤ 1 - B := by linarith
      have hsum_nn : 0 ≤ ∑ s ∈ Finset.Icc 2 r, B ^ s :=
        Finset.sum_nonneg fun _ _ => pow_nonneg hB_nn _
      nlinarith
  exact le_trans hsum_s hgeom

/-- Explicit quantitative Lemma 3.1 / Theorem A.2 on `DeltaCNF n m Δ` at
`κ = 2 ^ (-(3 * c + 2) / (ε * c))`: whenever `6 * α ≤ n`, `c * log₂ n ≤ Δ ≤ n`,
`m ≤ α * n * 2 ^ Δ`, and `r ≤ κ * n / Δ`, the probability that `φ.toIndexedCNF` fails to be an
`(r, Δ, (1 - ε) * Δ)`-expander is at most `18 * α ^ 2 / n ^ 2`. -/
theorem random_deltaCNF_not_expander_quantitative {n m r Δ : Nat}
    (hn : 1 ≤ n) (hΔ1 : 1 ≤ Δ) (hΔn : Δ ≤ n)
    {α c ε : ℝ} (hα : 0 < α) (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hΔ_log : c * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ))
    (hm_ub : (m : ℝ) ≤ α * (n : ℝ) * (2 : ℝ) ^ Δ)
    (hr_ub : (r : ℝ) ≤ (2 : ℝ) ^ (-(3 * c + 2) / (ε * c)) * (n : ℝ) / (Δ : ℝ))
    (hn_big : 6 * α ≤ (n : ℝ)) :
    ((Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
        ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - ε) * (Δ : ℝ)))).card : ℝ) /
      (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤ 18 * α ^ 2 / (n : ℝ) ^ 2 := by
  let κ : ℝ := (2 : ℝ) ^ (-(3 * c + 2) / (ε * c))
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by
    dsimp only [κ]
    have hexp_neg : -(3 * c + 2) / (ε * c) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp_neg
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB_le : 3 * α * (n : ℝ) * (2 : ℝ) ^ (3 * Δ) * κ ^ (ε * (Δ : ℝ)) ≤ 3 * α / (n : ℝ) := by
    have hpow_comb : (2 : ℝ) ^ (3 * Δ) * κ ^ (ε * (Δ : ℝ)) = (2 : ℝ) ^ (-(2 : ℝ) * (Δ : ℝ) / c) := by
      dsimp only [κ]
      rw [← Real.rpow_natCast (2 : ℝ) (3 * Δ),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      have hε_ne : ε ≠ 0 := ne_of_gt hε0
      have hc_ne : c ≠ 0 := ne_of_gt hc
      field_simp [hε_ne, hc_ne]
      ring
    have hpow_le_inv_sq : (2 : ℝ) ^ (-(2 : ℝ) * (Δ : ℝ) / c) ≤ 1 / (n : ℝ) ^ 2 := by
      have hexp : -(2 : ℝ) * (Δ : ℝ) / c ≤ -(2 : ℝ) * Real.logb 2 (n : ℝ) := by
        rw [div_le_iff₀ hc]
        linarith
      calc (2 : ℝ) ^ (-(2 : ℝ) * (Δ : ℝ) / c)
          ≤ (2 : ℝ) ^ (-(2 : ℝ) * Real.logb 2 (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
        _ = (n : ℝ) ^ (-(2 : ℝ)) := by
            rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnpos]
        _ = 1 / (n : ℝ) ^ 2 := by
            rw [Real.rpow_neg (le_of_lt hnpos), one_div]; norm_cast
    rw [mul_assoc (3 * α * (n : ℝ)), hpow_comb]
    calc 3 * α * (n : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) * (Δ : ℝ) / c)
        ≤ 3 * α * (n : ℝ) * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hpow_le_inv_sq (by positivity)
      _ = 3 * α / (n : ℝ) := by field_simp [ne_of_gt hnpos]
  have hB_half : 3 * α * (n : ℝ) * (2 : ℝ) ^ (3 * Δ) * κ ^ (ε * (Δ : ℝ)) ≤ 1 / 2 := by
    have : 3 * α / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hnpos).mpr (by linarith)
    exact le_trans hB_le this
  -- Relate `¬ IsBipartiteExpander φ.toIndexedCNF` to the graph event `P φ.graph`:
  let P : DeltaGraph n m Δ → Prop := fun G =>
    ∃ S : Finset (Fin m), 1 ≤ S.card ∧ S.card ≤ r ∧ FailsExpansionOn G S ((1 - ε) * (Δ : ℝ))
  have hsub_ev :
      Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
        ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - ε) * (Δ : ℝ))) ⊆
      Finset.univ.filter (fun φ : DeltaCNF n m Δ => P φ.graph) := by
    intro φ hφ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ φ, ?_⟩
    have hnot := (Finset.mem_filter.mp hφ).2
    by_contra hnotP
    apply hnot
    refine ⟨fun i => ?_, fun S hSr => ?_⟩
    · simp only [DeltaCNF.toIndexedCNF, card_clauseVars_deltaClause]; exact le_refl Δ
    · by_cases hS0 : S.card = 0
      · rw [hS0, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _
      · have hS1 : 1 ≤ S.card := by omega
        have hnotfail : ¬ FailsExpansionOn φ.graph S ((1 - ε) * (Δ : ℝ)) :=
          fun hf => hnotP ⟨S, hS1, hSr, hf⟩
        unfold FailsExpansionOn at hnotfail
        push Not at hnotfail
        have heq_vars : S.biUnion (fun i => clauseVars (φ.toIndexedCNF i)) =
            S.biUnion (fun i => (φ.graph i).1) := by
          ext v; simp [DeltaCNF.toIndexedCNF, DeltaCNF.graph, clauseVars_deltaClause_toClause]
        rw [heq_vars]
        exact hnotfail
  have hG_bound := random_deltaGraph_not_expander_prob_le hn hΔ1 hΔn hα hε0 hε1 hκ0 hκ1 hm_ub hr_ub
    hB_half
  have hmarg := card_deltaCNF_graph_pred P (Nat.choose_pos hΔn)
  have hpos_cnf : (0 : ℝ) < (Fintype.card (DeltaCNF n m Δ) : ℝ) := by
    rw [card_deltaCNF]
    have : 0 < Nat.choose n Δ := Nat.choose_pos hΔn
    positivity
  have hstep1 :
      ((Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
          ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - ε) * (Δ : ℝ)))).card : ℝ) /
        (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
      2 * (3 * α * (n : ℝ) * (2 : ℝ) ^ (3 * Δ) * κ ^ (ε * (Δ : ℝ))) ^ 2 := by
    calc ((Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
            ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - ε) * (Δ : ℝ)))).card : ℝ) /
          (Fintype.card (DeltaCNF n m Δ) : ℝ)
        ≤ ((Finset.univ.filter (fun φ : DeltaCNF n m Δ => P φ.graph)).card : ℝ) /
          (Fintype.card (DeltaCNF n m Δ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_ev) (le_of_lt hpos_cnf)
      _ = ((Finset.univ.filter P).card : ℝ) / (Fintype.card (DeltaGraph n m Δ) : ℝ) := hmarg
      _ ≤ 2 * (3 * α * (n : ℝ) * (2 : ℝ) ^ (3 * Δ) * κ ^ (ε * (Δ : ℝ))) ^ 2 := hG_bound
  have hsq : 2 * (3 * α * (n : ℝ) * (2 : ℝ) ^ (3 * Δ) * κ ^ (ε * (Δ : ℝ))) ^ 2 ≤
      2 * (3 * α / (n : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hB_le 2) (by norm_num)
  have heq : 2 * (3 * α / (n : ℝ)) ^ 2 = 18 * α ^ 2 / (n : ℝ) ^ 2 := by ring
  rw [heq] at hsq
  exact le_trans hstep1 hsq

/-! ## Section 4: Existence of `δ`-Good Partitions — Sokolov Lemma 3.2 -/

private theorem sat_density_from_heavy_card {n m Δ : Nat} (φ : DeltaCNF n m Δ)
    (side : Fin n → Bool) {δ : ℝ} (ψ_x : Finset (Fin m))
    (hheavy : ∀ i ∈ ψ_x, (1 - δ) * (Δ : ℝ) ≤ ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ))
    (hcard_ub : (ψ_x.card : ℝ) ≤ (1 / 10 : ℝ) * (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ))) :
    (9 / 10 : ℝ) * (Fintype.card (XDom side) : ℝ) ≤
      ((Finset.univ.filter (fun x : XDom side =>
          ∀ i ∈ ψ_x, clauseSatX side (φ.toIndexedCNF i) x = true)).card : ℝ) := by
  let badX := Finset.univ.filter (fun x : XDom side =>
    ∃ i ∈ ψ_x, clauseSatX side (φ.toIndexedCNF i) x = false)
  let goodX := Finset.univ.filter (fun x : XDom side =>
    ∀ i ∈ ψ_x, clauseSatX side (φ.toIndexedCNF i) x = true)
  have hdisj : Disjoint goodX badX := by
    rw [Finset.disjoint_left]; intro x hg hb
    rcases (Finset.mem_filter.mp hb).2 with ⟨i, hi, hf⟩
    have ht := (Finset.mem_filter.mp hg).2 i hi
    rw [ht] at hf; cases hf
  have hunion : goodX ∪ badX = Finset.univ := by
    ext x
    simp only [goodX, badX, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h : ∀ i ∈ ψ_x, clauseSatX side (φ.toIndexedCNF i) x = true
    · exact Or.inl h
    · push Not at h
      rcases h with ⟨i, hi, hnt⟩
      exact Or.inr ⟨i, hi, Bool.eq_false_iff.mpr hnt⟩
  have hsum : (goodX.card : ℝ) + (badX.card : ℝ) = (Fintype.card (XDom side) : ℝ) := by
    have hnat : goodX.card + badX.card = Fintype.card (XDom side) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    exact_mod_cast hnat
  have hbad_sub : badX ⊆ ψ_x.biUnion (fun i => clauseRectX side (φ.toIndexedCNF i)) := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨i, hi, hf⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hf⟩⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) := by positivity
  have hbad_ub : (badX.card : ℝ) ≤ (1 / 10 : ℝ) * (Fintype.card (XDom side) : ℝ) := by
    have hterm : ∀ i ∈ ψ_x, ((clauseRectX side (φ.toIndexedCNF i)).card : ℝ) ≤
        (Fintype.card (XDom side) : ℝ) / (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) := by
      intro i hi
      have hmul := card_clauseRectX_le side (φ.toIndexedCNF i)
      have hmul_r : (2 : ℝ) ^ (clauseVarsX side (φ.toIndexedCNF i)).card *
          ((clauseRectX side (φ.toIndexedCNF i)).card : ℝ) ≤ (Fintype.card (XDom side) : ℝ) := by
        rw [card_xDom]; exact_mod_cast hmul
      have hpow : (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) ≤
          (2 : ℝ) ^ (clauseVarsX side (φ.toIndexedCNF i)).card := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hheavy i hi)
      rw [le_div_iff₀ h2pos]
      have := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (clauseRectX side (φ.toIndexedCNF i)).card)
      linarith
    have hsum_bad : (badX.card : ℝ) ≤
        (ψ_x.card : ℝ) * ((Fintype.card (XDom side) : ℝ) / (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ))) := by
      calc (badX.card : ℝ)
          ≤ ∑ i ∈ ψ_x, ((clauseRectX side (φ.toIndexedCNF i)).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ ψ_x, ((Fintype.card (XDom side) : ℝ) / (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = (ψ_x.card : ℝ) * ((Fintype.card (XDom side) : ℝ) / (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ))) := by
            simp
    calc (badX.card : ℝ)
        ≤ (ψ_x.card : ℝ) * ((Fintype.card (XDom side) : ℝ) / (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ))) := hsum_bad
      _ ≤ ((1 / 10 : ℝ) * (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ))) *
            ((Fintype.card (XDom side) : ℝ) / (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_ub (by positivity)
      _ = (1 / 10 : ℝ) * (Fintype.card (XDom side) : ℝ) := by field_simp [ne_of_gt h2pos]
  linarith

private theorem satY_density_from_heavy_card {n m Δ : Nat} (φ : DeltaCNF n m Δ)
    (side : Fin n → Bool) {δ : ℝ} (ψ_y : Finset (Fin m))
    (hheavy : ∀ i ∈ ψ_y, (1 - δ) * (Δ : ℝ) ≤ ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ))
    (hcard_ub : (ψ_y.card : ℝ) ≤ (1 / 10 : ℝ) * (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ))) :
    (9 / 10 : ℝ) * (Fintype.card (YDom side) : ℝ) ≤
      ((Finset.univ.filter (fun y : YDom side =>
          ∀ i ∈ ψ_y, clauseSatY side (φ.toIndexedCNF i) y = true)).card : ℝ) := by
  let badY := Finset.univ.filter (fun y : YDom side =>
    ∃ i ∈ ψ_y, clauseSatY side (φ.toIndexedCNF i) y = false)
  let goodY := Finset.univ.filter (fun y : YDom side =>
    ∀ i ∈ ψ_y, clauseSatY side (φ.toIndexedCNF i) y = true)
  have hdisj : Disjoint goodY badY := by
    rw [Finset.disjoint_left]; intro y hg hb
    rcases (Finset.mem_filter.mp hb).2 with ⟨i, hi, hf⟩
    have ht := (Finset.mem_filter.mp hg).2 i hi
    rw [ht] at hf; cases hf
  have hunion : goodY ∪ badY = Finset.univ := by
    ext y
    simp only [goodY, badY, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h : ∀ i ∈ ψ_y, clauseSatY side (φ.toIndexedCNF i) y = true
    · exact Or.inl h
    · push Not at h
      rcases h with ⟨i, hi, hnt⟩
      exact Or.inr ⟨i, hi, Bool.eq_false_iff.mpr hnt⟩
  have hsum : (goodY.card : ℝ) + (badY.card : ℝ) = (Fintype.card (YDom side) : ℝ) := by
    have hnat : goodY.card + badY.card = Fintype.card (YDom side) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    exact_mod_cast hnat
  have hbad_sub : badY ⊆ ψ_y.biUnion (fun i => clauseRectY side (φ.toIndexedCNF i)) := by
    intro y hy
    rcases (Finset.mem_filter.mp hy).2 with ⟨i, hi, hf⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hf⟩⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) := by positivity
  have hbad_ub : (badY.card : ℝ) ≤ (1 / 10 : ℝ) * (Fintype.card (YDom side) : ℝ) := by
    have hterm : ∀ i ∈ ψ_y, ((clauseRectY side (φ.toIndexedCNF i)).card : ℝ) ≤
        (Fintype.card (YDom side) : ℝ) / (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) := by
      intro i hi
      have hmul := card_clauseRectY_le side (φ.toIndexedCNF i)
      have hmul_r : (2 : ℝ) ^ (clauseVarsY side (φ.toIndexedCNF i)).card *
          ((clauseRectY side (φ.toIndexedCNF i)).card : ℝ) ≤ (Fintype.card (YDom side) : ℝ) := by
        rw [card_yDom]; exact_mod_cast hmul
      have hpow : (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) ≤
          (2 : ℝ) ^ (clauseVarsY side (φ.toIndexedCNF i)).card := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hheavy i hi)
      rw [le_div_iff₀ h2pos]
      have := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (clauseRectY side (φ.toIndexedCNF i)).card)
      linarith
    have hsum_bad : (badY.card : ℝ) ≤
        (ψ_y.card : ℝ) * ((Fintype.card (YDom side) : ℝ) / (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ))) := by
      calc (badY.card : ℝ)
          ≤ ∑ i ∈ ψ_y, ((clauseRectY side (φ.toIndexedCNF i)).card : ℝ) := by
            exact_mod_cast le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ ψ_y, ((Fintype.card (YDom side) : ℝ) / (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = (ψ_y.card : ℝ) * ((Fintype.card (YDom side) : ℝ) / (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ))) := by
            simp
    calc (badY.card : ℝ)
        ≤ (ψ_y.card : ℝ) * ((Fintype.card (YDom side) : ℝ) / (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ))) := hsum_bad
      _ ≤ ((1 / 10 : ℝ) * (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ))) *
            ((Fintype.card (YDom side) : ℝ) / (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_ub (by positivity)
      _ = (1 / 10 : ℝ) * (Fintype.card (YDom side) : ℝ) := by field_simp [ne_of_gt h2pos]
  linarith

private theorem finite_markov_le {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (hf_nn : ∀ ω, 0 ≤ f ω) {T : ℝ} (hT : 0 < T)
    (hmean : (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ) ≤ T / 4) :
    ((Finset.univ.filter (fun ω : Ω => T < f ω)).card : ℝ) / (Fintype.card Ω : ℝ) ≤ 1 / 4 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : T * ((Finset.univ.filter (fun ω : Ω => T < f ω)).card : ℝ) ≤ ∑ ω : Ω, f ω := by
    calc T * ((Finset.univ.filter (fun ω : Ω => T < f ω)).card : ℝ)
        = ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => T < f ω), T := by simp [mul_comm]
      _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Ω => T < f ω), f ω :=
          Finset.sum_le_sum fun ω hω => le_of_lt (Finset.mem_filter.mp hω).2
      _ ≤ ∑ ω : Ω, f ω := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun ω _ _ => hf_nn ω)
  have h2 : T * (((Finset.univ.filter (fun ω : Ω => T < f ω)).card : ℝ) / (Fintype.card Ω : ℝ)) ≤
      T / 4 := by
    rw [← mul_div_assoc]
    exact le_trans (div_le_div_of_nonneg_right h1 (le_of_lt hcard_pos)) hmean
  nlinarith

/-- **Sokolov Lemma 3.2 (Coin-Flip `10 * √n` Partition, `sokolov24_lem32_coinflip_good_partition`):**
For ANY `φ : DeltaCNF n m Δ` with `1 ≤ n`, `Δ ≤ n`, `m ≤ α * n * 2 ^ Δ`, `c * log₂ n ≤ Δ`,
`0 < δ ≤ 1 / 2`, `γ = c * (1 - δ - binEntropy δ) - 1 > 0`, and `40 * α ≤ n ^ γ`, there exists a
`δ`-good variable partition of `φ` with balance `||V_x| - |V_y|| ≤ 10 * √n` (proved via two-sided
Hoeffding `2 * exp (-50)` and Markov factor `4`). -/
theorem sokolov24_lem32_coinflip_good_partition {n m Δ : Nat} (φ : DeltaCNF n m Δ)
    (hn : 1 ≤ n) (hΔn : Δ ≤ n)
    {α c δ : ℝ} (hα : 0 < α) (hc : 0 < c) (h0 : 0 < δ) (hhalf : δ ≤ 1 / 2)
    (hgap : 1 < c * (1 - δ - binEntropy δ))
    (hΔ_log : c * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ))
    (hm_ub : (m : ℝ) ≤ α * (n : ℝ) * (2 : ℝ) ^ Δ)
    (hn_big : 40 * α ≤ (n : ℝ) ^ (c * (1 - δ - binEntropy δ) - 1)) :
    Nonempty (DeltaGoodPartition φ.toIndexedCNF Δ δ (10 * Real.sqrt (n : ℝ))) := by
  let psiX : (Fin n → Bool) → Finset (Fin m) := fun side =>
    Finset.univ.filter (fun i : Fin m =>
      ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))
  let psiY : (Fin n → Bool) → Finset (Fin m) := fun side =>
    Finset.univ.filter (fun i : Fin m =>
      ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))
  have htailX : ∀ i : Fin m,
      ((Finset.univ.filter (fun side : Fin n → Bool =>
          ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) /
        (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) := by
    intro i
    let S := (φ i).1.1
    have hS : S.card = Δ := (φ i).1.2
    let Iset := (Finset.range (Δ + 1)).filter (fun j : Nat => (j : ℝ) ≤ δ * (Δ : ℝ))
    have hsub :
        Finset.univ.filter (fun side : Fin n → Bool =>
          ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ)) ⊆
        Iset.biUnion (fun j =>
          Finset.univ.filter (fun side : Fin n → Bool =>
            (S.filter (fun v => side v = false)).card = j)) := by
      intro side hside
      have heq_vars : clauseVarsX side (φ.toIndexedCNF i) = S.filter (fun v => side v = false) := by
        simp [clauseVarsX, DeltaCNF.toIndexedCNF, clauseVars_deltaClause_toClause, S]
      have hlt := (Finset.mem_filter.mp hside).2
      rw [heq_vars] at hlt
      have hle_Δ : (S.filter (fun v => side v = false)).card ≤ Δ := by
        rw [← hS]; exact Finset.card_le_card (Finset.filter_subset _ _)
      exact Finset.mem_biUnion.mpr ⟨(S.filter (fun v => side v = false)).card,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_of_lt hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ side, rfl⟩⟩
    have hcard_le :
        ((Finset.univ.filter (fun side : Fin n → Bool =>
            ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) ≤
        (∑ j ∈ Iset, (Nat.choose Δ j : ℝ)) * (2 : ℝ) ^ (n - Δ) := by
      have hnat :
          (Finset.univ.filter (fun side : Fin n → Bool =>
            ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card ≤
          ∑ j ∈ Iset, Nat.choose Δ j * 2 ^ (n - Δ) := by
        calc _ ≤ ∑ j ∈ Iset, (Finset.univ.filter (fun side : Fin n → Bool =>
                (S.filter (fun v => side v = false)).card = j)).card :=
              le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
          _ = ∑ j ∈ Iset, Nat.choose Δ j * 2 ^ (n - Δ) :=
              Finset.sum_congr rfl fun j _ => card_side_filter_subset_eq S hS j
      rw [Finset.sum_mul]
      exact_mod_cast hnat
    have h2n_split : (2 : ℝ) ^ n = (2 : ℝ) ^ Δ * (2 : ℝ) ^ (n - Δ) := by
      rw [← pow_add, Nat.add_sub_of_le hΔn]
    calc ((Finset.univ.filter (fun side : Fin n → Bool =>
            ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) /
          (2 : ℝ) ^ n
        ≤ ((∑ j ∈ Iset, (Nat.choose Δ j : ℝ)) * (2 : ℝ) ^ (n - Δ)) /
            ((2 : ℝ) ^ Δ * (2 : ℝ) ^ (n - Δ)) := by
          rw [← h2n_split]
          exact div_le_div_of_nonneg_right hcard_le (by positivity)
      _ = (∑ j ∈ Iset, (Nat.choose Δ j : ℝ)) / (2 : ℝ) ^ Δ := by
          rw [mul_div_mul_right _ _ (by positivity : (2 : ℝ) ^ (n - Δ) ≠ 0)]
      _ ≤ (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) / (2 : ℝ) ^ Δ :=
          div_le_div_of_nonneg_right (sum_choose_le_two_pow_binEntropy Δ h0 hhalf) (by positivity)
      _ = (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) Δ, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
  have htailY : ∀ i : Fin m,
      ((Finset.univ.filter (fun side : Fin n → Bool =>
          ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) /
        (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) := by
    intro i
    have hbij : (Finset.univ.filter (fun side : Fin n → Bool =>
          ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card =
        (Finset.univ.filter (fun side : Fin n → Bool =>
          ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card := by
      refine Finset.card_bij (fun side _ v => !side v) ?_ ?_ ?_
      · intro side hside
        have heq : clauseVarsX (fun v => !side v) (φ.toIndexedCNF i) =
            clauseVarsY side (φ.toIndexedCNF i) := by
          ext v; simp [clauseVarsX, clauseVarsY]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact (Finset.mem_filter.mp hside).2⟩
      · intro s₁ _ s₂ _ h
        funext v
        have hv := congrFun h v
        cases h1 : s₁ v <;> cases h2 : s₂ v <;> simp_all
      · intro s hs
        refine ⟨fun v => !s v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          by funext v; simp⟩
        have heq : clauseVarsY (fun v => !s v) (φ.toIndexedCNF i) =
            clauseVarsX s (φ.toIndexedCNF i) := by
          ext v; simp [clauseVarsX, clauseVarsY]
        rw [heq]; exact (Finset.mem_filter.mp hs).2
    rw [hbij]
    exact htailX i
  let T : ℝ := 4 * α * (n : ℝ) * (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ))
  have hT_pos : 0 < T := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [T]; positivity
  have hcard_side : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_cast
  have hmean_psiX : (∑ side : Fin n → Bool, ((psiX side).card : ℝ)) /
      (Fintype.card (Fin n → Bool) : ℝ) ≤ T / 4 := by
    have hswap : ∑ side : Fin n → Bool, ((psiX side).card : ℝ) =
        ∑ i : Fin m, ((Finset.univ.filter (fun side : Fin n → Bool =>
          ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) := by
      dsimp only [psiX]
      simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap, hcard_side, Finset.sum_div]
    calc ∑ i : Fin m, ((Finset.univ.filter (fun side : Fin n → Bool =>
            ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) / (2 : ℝ) ^ n
        ≤ ∑ _i : Fin m, (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) :=
          Finset.sum_le_sum fun i _ => htailY i
      _ = (m : ℝ) * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) := by simp
      _ ≤ (α * (n : ℝ) * (2 : ℝ) ^ Δ) * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_right hm_ub (by positivity)
      _ = α * (n : ℝ) * (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) := by
          rw [mul_assoc (α * (n : ℝ)), ← Real.rpow_natCast (2 : ℝ) Δ,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2; ring
      _ = T / 4 := by dsimp only [T]; ring
  have hmean_psiY : (∑ side : Fin n → Bool, ((psiY side).card : ℝ)) /
      (Fintype.card (Fin n → Bool) : ℝ) ≤ T / 4 := by
    have hswap : ∑ side : Fin n → Bool, ((psiY side).card : ℝ) =
        ∑ i : Fin m, ((Finset.univ.filter (fun side : Fin n → Bool =>
          ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) := by
      dsimp only [psiY]
      simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap, hcard_side, Finset.sum_div]
    calc ∑ i : Fin m, ((Finset.univ.filter (fun side : Fin n → Bool =>
            ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) / (2 : ℝ) ^ n
        ≤ ∑ _i : Fin m, (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) :=
          Finset.sum_le_sum fun i _ => htailX i
      _ = (m : ℝ) * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) := by simp
      _ ≤ (α * (n : ℝ) * (2 : ℝ) ^ Δ) * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_right hm_ub (by positivity)
      _ = α * (n : ℝ) * (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) := by
          rw [mul_assoc (α * (n : ℝ)), ← Real.rpow_natCast (2 : ℝ) Δ,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2; ring
      _ = T / 4 := by dsimp only [T]; ring
  have hmkX := finite_markov_le (fun side => ((psiX side).card : ℝ)) (fun _ => Nat.cast_nonneg _)
    hT_pos hmean_psiX
  have hmkY := finite_markov_le (fun side => ((psiY side).card : ℝ)) (fun _ => Nat.cast_nonneg _)
    hT_pos hmean_psiY
  have hbal := hoeffding_partition_imbalance hn
  have he50 := two_mul_exp_neg_fifty_lt
  let E1 := Finset.univ.filter (fun side : Fin n → Bool =>
    10 * Real.sqrt (n : ℝ) < |((xVars side).card : ℝ) - ((yVars side).card : ℝ)|)
  let E2 := Finset.univ.filter (fun side : Fin n → Bool => T < ((psiX side).card : ℝ))
  let E3 := Finset.univ.filter (fun side : Fin n → Bool => T < ((psiY side).card : ℝ))
  have hbad_lt : ((E1 ∪ E2 ∪ E3).card : ℝ) < (2 : ℝ) ^ n := by
    have h1 : (E1.card : ℝ) < (1 / 25 : ℝ) * (2 : ℝ) ^ n := by
      have := lt_of_le_of_lt hbal he50
      rwa [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)] at this
    have h2 : (E2.card : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ n := by
      rw [hcard_side, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)] at hmkX
      exact hmkX
    have h3 : (E3.card : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ n := by
      rw [hcard_side, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)] at hmkY
      exact hmkY
    have hun : ((E1 ∪ E2 ∪ E3).card : ℝ) ≤ (E1.card : ℝ) + (E2.card : ℝ) + (E3.card : ℝ) := by
      exact_mod_cast le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_right (Finset.card_union_le E1 E2) E3.card)
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    linarith
  have hlt_nat : (E1 ∪ E2 ∪ E3).card < (Finset.univ : Finset (Fin n → Bool)).card := by
    rw [Finset.card_univ]
    have h2n_eq : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := hcard_side
    exact_mod_cast (by linarith : ((E1 ∪ E2 ∪ E3).card : ℝ) < (Fintype.card (Fin n → Bool) : ℝ))
  obtain ⟨side, _, hgood_side⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
  have hnot1 : side ∉ E1 := fun h => hgood_side (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hnot2 : side ∉ E2 := fun h => hgood_side (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hnot3 : side ∉ E3 := fun h => hgood_side (Finset.mem_union_right _ h)
  have hbal_ok : |((xVars side).card : ℝ) - ((yVars side).card : ℝ)| ≤ 10 * Real.sqrt (n : ℝ) := by
    simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot1; exact hnot1
  have hX_ok : ((psiX side).card : ℝ) ≤ T := by
    simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot2; exact hnot2
  have hY_ok : ((psiY side).card : ℝ) ≤ T := by
    simp only [E3, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot3; exact hnot3
  -- Show `T ≤ (1 / 10) * 2 ^ ((1 - δ) * Δ)`:
  have hT_le : T ≤ (1 / 10 : ℝ) * (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcoeff_pos : 0 < 1 - δ - binEntropy δ := by nlinarith
    have hpow_ge : (n : ℝ) ^ (c * (1 - δ - binEntropy δ)) ≤
        (2 : ℝ) ^ ((1 - δ - binEntropy δ) * (Δ : ℝ)) := by
      have h1 : (n : ℝ) ^ (c * (1 - δ - binEntropy δ)) =
          (2 : ℝ) ^ (c * (1 - δ - binEntropy δ) * Real.logb 2 (n : ℝ)) := by
        conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnpos]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [h1]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have := mul_le_mul_of_nonneg_left hΔ_log (le_of_lt hcoeff_pos)
      linarith
    have hn_mul : 40 * α * (n : ℝ) ≤ (n : ℝ) ^ (c * (1 - δ - binEntropy δ)) := by
      have := mul_le_mul_of_nonneg_right hn_big (le_of_lt hnpos)
      have hr : (n : ℝ) ^ (c * (1 - δ - binEntropy δ) - 1) * (n : ℝ) =
          (n : ℝ) ^ (c * (1 - δ - binEntropy δ)) := by
        rw [Real.rpow_sub hnpos, Real.rpow_one, div_mul_cancel₀ _ (ne_of_gt hnpos)]
      linarith
    have h40 : 40 * α * (n : ℝ) ≤ (2 : ℝ) ^ ((1 - δ - binEntropy δ) * (Δ : ℝ)) :=
      le_trans hn_mul hpow_ge
    have hmul2 := mul_le_mul_of_nonneg_right h40 (by positivity : 0 ≤ (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)))
    have hrhs : (2 : ℝ) ^ ((1 - δ - binEntropy δ) * (Δ : ℝ)) * (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) =
        (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    rw [hrhs] at hmul2
    dsimp only [T]
    linarith
  let ψ := Finset.univ \ (psiX side ∪ psiY side)
  refine ⟨{
    side := side
    ψ := ψ
    ψ_x := psiX side
    ψ_y := psiY side
    cover := fun i => by
      by_cases hx : i ∈ psiX side
      · exact Or.inr (Or.inl hx)
      · by_cases hy : i ∈ psiY side
        · exact Or.inr (Or.inr hy)
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [hx, hy]⟩)
    balance := hbal_ok
    psi_x_deg := fun i hi => by
      have hnotY : i ∉ psiY side := fun h =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
      simp only [psiY, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotY
      exact hnotY
    psi_y_deg := fun i hi => by
      have hnotX : i ∉ psiX side := fun h =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
      simp only [psiX, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotX
      exact hnotX
    satX_density := sat_density_from_heavy_card φ side (psiX side) (fun i hi => by
      have hlt := (Finset.mem_filter.mp hi).2
      have hsum := card_clauseVarsX_add_Y side (φ.toIndexedCNF i)
      rw [DeltaCNF.toIndexedCNF, card_clauseVars_deltaClause] at hsum
      have hsum_r : ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) +
          ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) = (Δ : ℝ) := by exact_mod_cast hsum
      linarith) (le_trans hX_ok hT_le)
    satY_density := satY_density_from_heavy_card φ side (psiY side) (fun i hi => by
      have hlt := (Finset.mem_filter.mp hi).2
      have hsum := card_clauseVarsX_add_Y side (φ.toIndexedCNF i)
      rw [DeltaCNF.toIndexedCNF, card_clauseVars_deltaClause] at hsum
      have hsum_r : ((clauseVarsX side (φ.toIndexedCNF i)).card : ℝ) +
          ((clauseVarsY side (φ.toIndexedCNF i)).card : ℝ) = (Δ : ℝ) := by exact_mod_cast hsum
      linarith) (le_trans hY_ok hT_le) }⟩

/-- **Sharpened Exact-Balanced Lemma 3.2 (`sokolov24_lem32_balanced_good_partition`):**
Sampling uniformly from exact-balanced partitions `BalancedSide n` (`|V_x| = ⌊n / 2⌋`, hence
`||V_x| - |V_y|| ≤ 1` deterministically!) and applying our telescoping hypergeometric bound
(`balancedSide_small_x_prob_le`) + Markov factor `4` (`1 - 1/4 - 1/4 = 1/2 > 0`) yields a `δ`-good
partition with balance `B = 1` for EVERY `c > 1` (eliminating `-10 * √n` cancellation in the
`1 < c ≤ 800` regime). -/
theorem sokolov24_lem32_balanced_good_partition {n m Δ : Nat} (φ : DeltaCNF n m Δ)
    (hn : 1 ≤ n) (hΔ : 2 * Δ ≤ n + 1)
    {α c δ : ℝ} (hα : 0 < α) (hc : 0 < c) (h0 : 0 < δ) (hhalf : δ ≤ 1 / 2)
    (hgap : 1 < c * (1 - δ - binEntropy δ))
    (hΔ_log : c * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ))
    (hm_ub : (m : ℝ) ≤ α * (n : ℝ) * (2 : ℝ) ^ Δ)
    (hn_big : 80 * α ≤ (n : ℝ) ^ (c * (1 - δ - binEntropy δ) - 1)) :
    Nonempty (DeltaGoodPartition φ.toIndexedCNF Δ δ 1) := by
  have hne_bal : Nonempty (BalancedSide n) := by
    have hpos : 0 < Fintype.card (BalancedSide n) := by
      rw [card_balancedSide]
      exact Nat.choose_pos (Nat.div_le_self n 2)
    exact Fintype.card_pos_iff.mp hpos
  let psiX : BalancedSide n → Finset (Fin m) := fun b =>
    Finset.univ.filter (fun i : Fin m =>
      ((clauseVarsY b.1 (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))
  let psiY : BalancedSide n → Finset (Fin m) := fun b =>
    Finset.univ.filter (fun i : Fin m =>
      ((clauseVarsX b.1 (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))
  have htailY : ∀ i : Fin m,
      ((Finset.univ.filter (fun b : BalancedSide n =>
          ((clauseVarsX b.1 (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) /
        (Fintype.card (BalancedSide n) : ℝ) ≤
      2 * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) := by
    intro i
    let S := (φ i).1.1
    have hS : S.card = Δ := (φ i).1.2
    have hcard_pos : (0 : ℝ) < (Fintype.card (BalancedSide n) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne_bal)
    have hsub :
        Finset.univ.filter (fun b : BalancedSide n =>
          ((clauseVarsX b.1 (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ)) ⊆
        Finset.univ.filter (fun b : BalancedSide n =>
          ((S.filter (fun v => b.1 v = false)).card : ℝ) ≤ δ * (Δ : ℝ)) := by
      intro b hb
      have heq : clauseVarsX b.1 (φ.toIndexedCNF i) = S.filter (fun v => b.1 v = false) := by
        simp [clauseVarsX, DeltaCNF.toIndexedCNF, clauseVars_deltaClause_toClause, S]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, le_of_lt (by rw [← heq]; exact (Finset.mem_filter.mp hb).2)⟩
    exact le_trans
      (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (le_of_lt hcard_pos))
      (balancedSide_small_x_prob_le S hS hΔ h0 hhalf)
  -- For `clauseVarsY < δ Δ` on `BalancedSide n`: note `|V_y| = n - n/2 = n/2` or `n/2 + 1`.
  -- Flipping `b.1` gives `|V_x| = n - n/2`. Even simpler: directly use `hS - |V_x|` symmetry or
  -- observe `|S ∩ V_y| = Δ - |S ∩ V_x|`, so `|S ∩ V_y| < δ Δ ↔ |S ∩ V_x| > (1 - δ) Δ`!
  -- And `C(h, Δ - j) * C(n - h, j) / C(n, Δ) ≤ 2 * C(Δ, j) / 2^Δ` by the EXACT same bound!
  have htailX : ∀ i : Fin m,
      ((Finset.univ.filter (fun b : BalancedSide n =>
          ((clauseVarsY b.1 (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) /
        (Fintype.card (BalancedSide n) : ℝ) ≤
      2 * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) := by
    intro i
    let S := (φ i).1.1
    have hS : S.card = Δ := (φ i).1.2
    have hΔ_le_n : Δ ≤ n := by omega
    have hcard_pos : (0 : ℝ) < (Fintype.card (BalancedSide n) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne_bal)
    let Iset := (Finset.range (Δ + 1)).filter (fun j : Nat => (j : ℝ) ≤ δ * (Δ : ℝ))
    have hsub :
        Finset.univ.filter (fun b : BalancedSide n =>
          ((clauseVarsY b.1 (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ)) ⊆
        Iset.biUnion (fun j =>
          Finset.univ.filter (fun b : BalancedSide n =>
            (S.filter (fun v => b.1 v = false)).card = Δ - j)) := by
      intro b hb
      have hlt := (Finset.mem_filter.mp hb).2
      have hsum := card_clauseVarsX_add_Y b.1 (φ.toIndexedCNF i)
      have hcard_c : (clauseVars (φ.toIndexedCNF i)).card = Δ := card_clauseVars_deltaClause (φ i)
      rw [hcard_c] at hsum
      have heqX : clauseVarsX b.1 (φ.toIndexedCNF i) = S.filter (fun v => b.1 v = false) := by
        simp [clauseVarsX, DeltaCNF.toIndexedCNF, clauseVars_deltaClause_toClause, S]
      let j := (clauseVarsY b.1 (φ.toIndexedCNF i)).card
      have hj_le_Δ : j ≤ Δ := by dsimp only [j]; omega
      exact Finset.mem_biUnion.mpr ⟨j,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_of_lt hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, by rw [← heqX]; dsimp only [j]; omega⟩⟩
    have hsum_prob :
        ((Finset.univ.filter (fun b : BalancedSide n =>
            ((clauseVarsY b.1 (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) /
          (Fintype.card (BalancedSide n) : ℝ) ≤
        ∑ j ∈ Iset,
          ((Finset.univ.filter (fun b : BalancedSide n =>
            (S.filter (fun v => b.1 v = false)).card = Δ - j)).card : ℝ) /
          (Fintype.card (BalancedSide n) : ℝ) := by
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hcard_pos)
      exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hterm : ∀ j ∈ Iset,
        ((Finset.univ.filter (fun b : BalancedSide n =>
          (S.filter (fun v => b.1 v = false)).card = Δ - j)).card : ℝ) /
        (Fintype.card (BalancedSide n) : ℝ) ≤
        2 * ((Nat.choose Δ j : ℝ) / (2 : ℝ) ^ Δ) := by
      intro j hj
      have hjΔ : j ≤ Δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      by_cases hih : Δ - j ≤ n / 2
      · rw [balancedSide_subset_prob_eq S hS hΔ_le_n (Nat.sub_le Δ j) hih]
        have h1 := hypergeom_le_two_mul_binom hΔ (Nat.sub_le Δ j)
        rw [Nat.choose_symm hjΔ] at h1
        exact h1
      · have hzero : (Finset.univ.filter (fun b : BalancedSide n =>
            (S.filter (fun v => b.1 v = false)).card = Δ - j)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro b _ heq
          have hle := Finset.card_le_card (show S.filter (fun v => b.1 v = false) ⊆ xVars b.1 from
            fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩)
          rw [b.2] at hle; omega
        rw [hzero, Nat.cast_zero, zero_div]
        positivity
    calc ((Finset.univ.filter (fun b : BalancedSide n =>
            ((clauseVarsY b.1 (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) /
          (Fintype.card (BalancedSide n) : ℝ)
        ≤ ∑ j ∈ Iset, 2 * ((Nat.choose Δ j : ℝ) / (2 : ℝ) ^ Δ) :=
          le_trans hsum_prob (Finset.sum_le_sum hterm)
      _ = 2 * ((∑ j ∈ Iset, (Nat.choose Δ j : ℝ)) / (2 : ℝ) ^ Δ) := by
          rw [← Finset.mul_sum, Finset.sum_div]
      _ ≤ 2 * ((2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) / (2 : ℝ) ^ Δ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact div_le_div_of_nonneg_right (sum_choose_le_two_pow_binEntropy Δ h0 hhalf) (by positivity)
      _ = 2 * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) := by
          congr 1
          rw [← Real.rpow_natCast (2 : ℝ) Δ, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
  let T : ℝ := 8 * α * (n : ℝ) * (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ))
  have hT_pos : 0 < T := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp only [T]; positivity
  have hmean_psiX : (∑ b : BalancedSide n, ((psiX b).card : ℝ)) /
      (Fintype.card (BalancedSide n) : ℝ) ≤ T / 4 := by
    have hswap : ∑ b : BalancedSide n, ((psiX b).card : ℝ) =
        ∑ i : Fin m, ((Finset.univ.filter (fun b : BalancedSide n =>
          ((clauseVarsY b.1 (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) := by
      dsimp only [psiX]
      simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.sum_div]
    calc ∑ i : Fin m, ((Finset.univ.filter (fun b : BalancedSide n =>
            ((clauseVarsY b.1 (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) /
          (Fintype.card (BalancedSide n) : ℝ)
        ≤ ∑ _i : Fin m, (2 * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ))) :=
          Finset.sum_le_sum fun i _ => htailX i
      _ = (m : ℝ) * (2 * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ))) := by simp
      _ ≤ (α * (n : ℝ) * (2 : ℝ) ^ Δ) * (2 * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ))) :=
          mul_le_mul_of_nonneg_right hm_ub (by positivity)
      _ = 2 * α * (n : ℝ) * (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) := by
          have hpow : (2 : ℝ) ^ Δ * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) =
              (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) := by
            rw [← Real.rpow_natCast (2 : ℝ) Δ, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          calc (α * (n : ℝ) * (2 : ℝ) ^ Δ) * (2 * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)))
              = 2 * α * (n : ℝ) * ((2 : ℝ) ^ Δ * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ))) := by ring
            _ = 2 * α * (n : ℝ) * (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) := by rw [hpow]
      _ = T / 4 := by dsimp only [T]; ring
  have hmean_psiY : (∑ b : BalancedSide n, ((psiY b).card : ℝ)) /
      (Fintype.card (BalancedSide n) : ℝ) ≤ T / 4 := by
    have hswap : ∑ b : BalancedSide n, ((psiY b).card : ℝ) =
        ∑ i : Fin m, ((Finset.univ.filter (fun b : BalancedSide n =>
          ((clauseVarsX b.1 (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) := by
      dsimp only [psiY]
      simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap, Finset.sum_div]
    calc ∑ i : Fin m, ((Finset.univ.filter (fun b : BalancedSide n =>
            ((clauseVarsX b.1 (φ.toIndexedCNF i)).card : ℝ) < δ * (Δ : ℝ))).card : ℝ) /
          (Fintype.card (BalancedSide n) : ℝ)
        ≤ ∑ _i : Fin m, (2 * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ))) :=
          Finset.sum_le_sum fun i _ => htailY i
      _ = (m : ℝ) * (2 * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ))) := by simp
      _ ≤ (α * (n : ℝ) * (2 : ℝ) ^ Δ) * (2 * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ))) :=
          mul_le_mul_of_nonneg_right hm_ub (by positivity)
      _ = 2 * α * (n : ℝ) * (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) := by
          have hpow : (2 : ℝ) ^ Δ * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)) =
              (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) := by
            rw [← Real.rpow_natCast (2 : ℝ) Δ, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          calc (α * (n : ℝ) * (2 : ℝ) ^ Δ) * (2 * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ)))
              = 2 * α * (n : ℝ) * ((2 : ℝ) ^ Δ * (2 : ℝ) ^ ((binEntropy δ - 1) * (Δ : ℝ))) := by ring
            _ = 2 * α * (n : ℝ) * (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) := by rw [hpow]
      _ = T / 4 := by dsimp only [T]; ring
  have hmkX := finite_markov_le (fun b => ((psiX b).card : ℝ)) (fun _ => Nat.cast_nonneg _)
    hT_pos hmean_psiX
  have hmkY := finite_markov_le (fun b => ((psiY b).card : ℝ)) (fun _ => Nat.cast_nonneg _)
    hT_pos hmean_psiY
  let E2 := Finset.univ.filter (fun b : BalancedSide n => T < ((psiX b).card : ℝ))
  let E3 := Finset.univ.filter (fun b : BalancedSide n => T < ((psiY b).card : ℝ))
  have hcard_pos : (0 : ℝ) < (Fintype.card (BalancedSide n) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne_bal)
  have hbad_lt : ((E2 ∪ E3).card : ℝ) < (Fintype.card (BalancedSide n) : ℝ) := by
    have h2 : (E2.card : ℝ) ≤ (1 / 4 : ℝ) * (Fintype.card (BalancedSide n) : ℝ) := by
      rwa [div_le_iff₀ hcard_pos] at hmkX
    have h3 : (E3.card : ℝ) ≤ (1 / 4 : ℝ) * (Fintype.card (BalancedSide n) : ℝ) := by
      rwa [div_le_iff₀ hcard_pos] at hmkY
    have hun : ((E2 ∪ E3).card : ℝ) ≤ (E2.card : ℝ) + (E3.card : ℝ) := by
      exact_mod_cast Finset.card_union_le E2 E3
    linarith
  have hlt_nat : (E2 ∪ E3).card < (Finset.univ : Finset (BalancedSide n)).card := by
    rw [Finset.card_univ]; exact_mod_cast hbad_lt
  obtain ⟨b, _, hgood_b⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_nat
  have hnot2 : b ∉ E2 := fun h => hgood_b (Finset.mem_union_left _ h)
  have hnot3 : b ∉ E3 := fun h => hgood_b (Finset.mem_union_right _ h)
  have hX_ok : ((psiX b).card : ℝ) ≤ T := by
    simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot2; exact hnot2
  have hY_ok : ((psiY b).card : ℝ) ≤ T := by
    simp only [E3, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot3; exact hnot3
  have hbal_ok : |((xVars b.1).card : ℝ) - ((yVars b.1).card : ℝ)| ≤ 1 := by
    have hsum := card_xVars_add_yVars b.1
    have hx := b.2
    have hy : (yVars b.1).card = n - n / 2 := by omega
    rw [hx, hy]
    have h1 : (n / 2 : Nat) ≤ n - n / 2 := by omega
    have h2 : n - n / 2 ≤ n / 2 + 1 := by omega
    have hr1 : ((n / 2 : Nat) : ℝ) ≤ ((n - n / 2 : Nat) : ℝ) := Nat.cast_le.mpr h1
    have hr2 : ((n - n / 2 : Nat) : ℝ) ≤ ((n / 2 : Nat) : ℝ) + 1 := by exact_mod_cast h2
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hT_le : T ≤ (1 / 10 : ℝ) * (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcoeff_pos : 0 < 1 - δ - binEntropy δ := by nlinarith
    have hpow_ge : (n : ℝ) ^ (c * (1 - δ - binEntropy δ)) ≤
        (2 : ℝ) ^ ((1 - δ - binEntropy δ) * (Δ : ℝ)) := by
      have h1 : (n : ℝ) ^ (c * (1 - δ - binEntropy δ)) =
          (2 : ℝ) ^ (c * (1 - δ - binEntropy δ) * Real.logb 2 (n : ℝ)) := by
        conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnpos]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      rw [h1]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have := mul_le_mul_of_nonneg_left hΔ_log (le_of_lt hcoeff_pos)
      linarith
    have hn_mul : 80 * α * (n : ℝ) ≤ (n : ℝ) ^ (c * (1 - δ - binEntropy δ)) := by
      have := mul_le_mul_of_nonneg_right hn_big (le_of_lt hnpos)
      have hr : (n : ℝ) ^ (c * (1 - δ - binEntropy δ) - 1) * (n : ℝ) =
          (n : ℝ) ^ (c * (1 - δ - binEntropy δ)) := by
        rw [Real.rpow_sub hnpos, Real.rpow_one, div_mul_cancel₀ _ (ne_of_gt hnpos)]
      linarith
    have h80 : 80 * α * (n : ℝ) ≤ (2 : ℝ) ^ ((1 - δ - binEntropy δ) * (Δ : ℝ)) :=
      le_trans hn_mul hpow_ge
    have hmul2 := mul_le_mul_of_nonneg_right h80 (by positivity : 0 ≤ (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)))
    have hrhs : (2 : ℝ) ^ ((1 - δ - binEntropy δ) * (Δ : ℝ)) * (2 : ℝ) ^ (binEntropy δ * (Δ : ℝ)) =
        (2 : ℝ) ^ ((1 - δ) * (Δ : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    rw [hrhs] at hmul2
    dsimp only [T]
    linarith
  let ψ := Finset.univ \ (psiX b ∪ psiY b)
  refine ⟨{
    side := b.1
    ψ := ψ
    ψ_x := psiX b
    ψ_y := psiY b
    cover := fun i => by
      by_cases hx : i ∈ psiX b
      · exact Or.inr (Or.inl hx)
      · by_cases hy : i ∈ psiY b
        · exact Or.inr (Or.inr hy)
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [hx, hy]⟩)
    balance := hbal_ok
    psi_x_deg := fun i hi => by
      have hnotY : i ∉ psiY b := fun h =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ h)
      simp only [psiY, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotY
      exact hnotY
    psi_y_deg := fun i hi => by
      have hnotX : i ∉ psiX b := fun h =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ h)
      simp only [psiX, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotX
      exact hnotX
    satX_density := sat_density_from_heavy_card φ b.1 (psiX b) (fun i hi => by
      have hlt := (Finset.mem_filter.mp hi).2
      have hsum := card_clauseVarsX_add_Y b.1 (φ.toIndexedCNF i)
      rw [DeltaCNF.toIndexedCNF, card_clauseVars_deltaClause] at hsum
      have hsum_r : ((clauseVarsX b.1 (φ.toIndexedCNF i)).card : ℝ) +
          ((clauseVarsY b.1 (φ.toIndexedCNF i)).card : ℝ) = (Δ : ℝ) := by exact_mod_cast hsum
      linarith) (le_trans hX_ok hT_le)
    satY_density := satY_density_from_heavy_card φ b.1 (psiY b) (fun i hi => by
      have hlt := (Finset.mem_filter.mp hi).2
      have hsum := card_clauseVarsX_add_Y b.1 (φ.toIndexedCNF i)
      rw [DeltaCNF.toIndexedCNF, card_clauseVars_deltaClause] at hsum
      have hsum_r : ((clauseVarsX b.1 (φ.toIndexedCNF i)).card : ℝ) +
          ((clauseVarsY b.1 (φ.toIndexedCNF i)).card : ℝ) = (Δ : ℝ) := by exact_mod_cast hsum
      linarith) (le_trans hY_ok hT_le) }⟩

/-! ## Section 5: Sokolov Theorem 1.3 and Theorem 4.2 (`c > 1` and Tight `c > 800`) -/

private theorem logb_two_le_rpow_const {η : ℝ} (hη : 0 < η) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ η := by
  have hlog2_pos : 0 < Real.log 2 := by
    have : (1 : ℝ) < 2 := by norm_num
    exact Real.log_pos this
  let C : ℝ := 1 / (η * Real.log 2)
  have hC_pos : 0 < C := by positivity
  -- Use `log(n^η) ≤ n^η - 1` so `log n ≤ n^η / η`, hence `log₂ n ≤ n^η / (η * log 2)`.
  -- Even better, for `η / 2`: `log₂ n ≤ C' * n^(η/2) ≤ n^η` once `n^(η/2) ≥ C'`!
  let C' : ℝ := 2 / (η * Real.log 2)
  have hC'_pos : 0 < C' := by positivity
  let N₀ : Nat := max 2 (Nat.ceil (C' ^ (2 / η)))
  refine ⟨N₀, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_step : Real.log (n : ℝ) ≤ (2 / η) * (n : ℝ) ^ (η / 2) := by
    have h1 : Real.log ((n : ℝ) ^ (η / 2)) ≤ (n : ℝ) ^ (η / 2) :=
      le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
    rw [Real.log_rpow hnpos] at h1
    have : Real.log (n : ℝ) ≤ (n : ℝ) ^ (η / 2) / (η / 2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    calc Real.log (n : ℝ) ≤ (n : ℝ) ^ (η / 2) / (η / 2) := this
      _ = (2 / η) * (n : ℝ) ^ (η / 2) := by ring
  have hlogb_step : Real.logb 2 (n : ℝ) ≤ C' * (n : ℝ) ^ (η / 2) := by
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    dsimp only [C']
    have h1 : 2 / (η * Real.log 2) * (n : ℝ) ^ (η / 2) * Real.log 2 =
        (2 / η) * (n : ℝ) ^ (η / 2) := by
      field_simp [ne_of_gt hlog2_pos, ne_of_gt hη]
    linarith
  have hC'_le : C' ≤ (n : ℝ) ^ (η / 2) := by
    have hceil : C' ^ (2 / η) ≤ (n : ℝ) := by
      have h1 : Nat.ceil (C' ^ (2 / η)) ≤ n := le_trans (le_max_right _ _) hn
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
    have hpow := Real.rpow_le_rpow (by positivity) hceil (by positivity : 0 ≤ η / 2)
    rw [← Real.rpow_mul (le_of_lt hC'_pos)] at hpow
    have h1 : (2 / η) * (η / 2) = 1 := by field_simp [ne_of_gt hη]
    rw [h1, Real.rpow_one] at hpow
    exact hpow
  calc Real.logb 2 (n : ℝ)
      ≤ C' * (n : ℝ) ^ (η / 2) := hlogb_step
    _ ≤ (n : ℝ) ^ (η / 2) * (n : ℝ) ^ (η / 2) :=
        mul_le_mul_of_nonneg_right hC'_le (by positivity)
    _ = (n : ℝ) ^ η := by
        rw [← Real.rpow_add hnpos]; congr 1; ring

private theorem thm42_general_exp_ge {n Δ r : Nat} {c δ κ β : ℝ}
    (hn1 : 1 ≤ n) (hΔ1 : 1 ≤ Δ) (hδ0 : 0 < δ) (hκ0 : 0 < κ) (hβ0 : 0 < β)
    (hβ_half : β ≤ 1 / 2) (hβ_cd : β ≤ c * δ / 16)
    (hΔ_log : c * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ))
    (hΔδ_ge16 : 16 ≤ (Δ : ℝ) * δ)
    (hr_ge4 : 4 ≤ r) (hr_ge_half : κ * (n : ℝ) / (2 * (Δ : ℝ)) ≤ (r : ℝ))
    (hn_β_ge4 : 4 ≤ (n : ℝ) ^ β)
    (hn_lin : (8 / (κ * δ)) ^ (2 : ℝ) ≤ (n : ℝ)) :
    let k := min r (Nat.floor ((2 : ℝ) ^ ((Δ : ℝ) * δ / 8)))
    2 ≤ k ∧ k ≤ r ∧ (k : ℝ) ≤ (2 : ℝ) ^ ((Δ : ℝ) * δ / 8) ∧
      (n : ℝ) ^ β ≤ (k : ℝ) * (Δ : ℝ) * δ / 4 := by
  intro k
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hk_le_r : k ≤ r := min_le_left _ _
  have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ ((Δ : ℝ) * δ / 8) :=
    le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le (by positivity))
  have hpow_ge_n2β : (n : ℝ) ^ (2 * β) ≤ (2 : ℝ) ^ ((Δ : ℝ) * δ / 8) := by
    have hn_rpow : (n : ℝ) ^ (2 * β) = (2 : ℝ) ^ (2 * β * Real.logb 2 (n : ℝ)) := by
      conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnpos]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [hn_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn1)
    have h1 : 2 * β ≤ c * δ / 8 := by linarith
    have h2 : 2 * β * Real.logb 2 (n : ℝ) ≤ (c * δ / 8) * Real.logb 2 (n : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hlog_nn
    have h3 : (c * δ / 8) * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ) * δ / 8 := by nlinarith
    linarith
  have hsq_ge4 : (4 : ℝ) ≤ (n : ℝ) ^ (2 * β) := by
    have hsq : (n : ℝ) ^ (2 * β) = (n : ℝ) ^ β * (n : ℝ) ^ β := by
      rw [← Real.rpow_add hnpos]; congr 1; ring
    rw [hsq]; nlinarith
  have hk2 : 2 ≤ k := by
    have hfloor_ge4 : 4 ≤ Nat.floor ((2 : ℝ) ^ ((Δ : ℝ) * δ / 8)) :=
      Nat.le_floor (le_trans hsq_ge4 hpow_ge_n2β)
    exact le_trans (by omega : 2 ≤ 4) (le_min hr_ge4 hfloor_ge4)
  refine ⟨hk2, hk_le_r, hk_le_pow, ?_⟩
  by_cases hmin_case : r ≤ Nat.floor ((2 : ℝ) ^ ((Δ : ℝ) * δ / 8))
  · have hk_eq : k = r := min_eq_left hmin_case
    rw [hk_eq]
    have h1 : κ * δ / 8 * (n : ℝ) ≤ (r : ℝ) * (Δ : ℝ) * δ / 4 := by
      have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ1
      have hmul := mul_le_mul_of_nonneg_right hr_ge_half (by positivity : 0 ≤ (Δ : ℝ) * δ / 4)
      have hlhs : κ * (n : ℝ) / (2 * (Δ : ℝ)) * ((Δ : ℝ) * δ / 4) = κ * δ / 8 * (n : ℝ) := by
        field_simp [ne_of_gt hΔ_pos]; ring
      have hrhs : (r : ℝ) * ((Δ : ℝ) * δ / 4) = (r : ℝ) * (Δ : ℝ) * δ / 4 := by ring
      linarith
    have h2 : (n : ℝ) ^ β ≤ κ * δ / 8 * (n : ℝ) := by
      have hsqrt : 8 / (κ * δ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hpow := Real.rpow_le_rpow (by positivity) hn_lin (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_mul (by positivity)] at hpow
        norm_num at hpow
        exact hpow
      have hn_half : (n : ℝ) ^ β ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hβ_half
      have hsq_n : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hnpos]; norm_num
      have h3 : (n : ℝ) ^ (1 / 2 : ℝ) ≤ κ * δ / 8 * (n : ℝ) := by
        have hκδ_pos : 0 < κ * δ := by positivity
        have hmul := mul_le_mul_of_nonneg_right hsqrt (by positivity : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ))
        rw [hsq_n] at hmul
        have h4 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ κ * δ / 8)
        have hl : κ * δ / 8 * (8 / (κ * δ) * (n : ℝ) ^ (1 / 2 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) := by
          field_simp [ne_of_gt hκδ_pos]
        linarith
      exact le_trans hn_half h3
    exact le_trans h2 h1
  · have hk_eq : k = Nat.floor ((2 : ℝ) ^ ((Δ : ℝ) * δ / 8)) :=
      min_eq_right (Nat.le_of_not_ge hmin_case)
    rw [hk_eq]
    have hfl : (2 : ℝ) ^ ((Δ : ℝ) * δ / 8) / 2 ≤
        ((Nat.floor ((2 : ℝ) ^ ((Δ : ℝ) * δ / 8)) : Nat) : ℝ) := by
      have h1 : (2 : ℝ) ^ ((Δ : ℝ) * δ / 8) - 1 <
          ((Nat.floor ((2 : ℝ) ^ ((Δ : ℝ) * δ / 8)) : Nat) : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ ((Δ : ℝ) * δ / 8) := le_trans hsq_ge4 hpow_ge_n2β
      linarith
    have hge_half_n2β : (n : ℝ) ^ (2 * β) / 2 ≤
        ((Nat.floor ((2 : ℝ) ^ ((Δ : ℝ) * δ / 8)) : Nat) : ℝ) :=
      le_trans (div_le_div_of_nonneg_right hpow_ge_n2β (by norm_num)) hfl
    have hnβ_le : (n : ℝ) ^ β ≤ (n : ℝ) ^ (2 * β) / 2 := by
      have hsq : (n : ℝ) ^ (2 * β) = (n : ℝ) ^ β * (n : ℝ) ^ β := by
        rw [← Real.rpow_add hnpos]; congr 1; ring
      rw [hsq]; nlinarith
    have hfac : (4 : ℝ) ≤ (Δ : ℝ) * δ / 4 := by linarith
    nlinarith

/-- **Sokolov Theorem 4.2(1) (`sokolov24_thm42_general_c_gt_1`):**
For EVERY `α > Real.log 2`, `α_max ≥ α`, and `c > 1`, there exist explicit positive constants
`δ ∈ (0, 1 / 2]`, `κ > 0`, `β > 0`, and `N₀ : Nat` such that for all `n ≥ N₀`, all `Δ` in
`c * log₂ n ≤ Δ ≤ (κ / 4) * n`, and all `m` in `α * n * 2 ^ Δ ≤ m ≤ α_max * n * 2 ^ Δ`:
- the fraction of bad (satisfiable or non-expanding) formulas in `𝔉(m, n, Δ)` is at most
  `18 * α_max ^ 2 / n ^ 2 + (2 * exp (-α)) ^ n` (with `2 * exp (-α) < 1`); and
- every remaining good formula `φ ∈ DeltaCNF n m Δ` is simultaneously:
  1. **unsatisfiable** (`φ.toCNF.Unsatisfiable`),
  2. admits a balanced `δ`-good partition `G` such that EVERY `TriangleDAGOver R` (over ANY
     `[LinearOrder R]`) solving `IndexedSearchRel φ.toIndexedCNF G.side` has size `≥ 2 ^ (n ^ β)`,
  3. every real-coefficient semantic Cutting Planes refutation `π : SemCPProof φ.toCNF` has size
     `≥ 2 ^ (n ^ β)`, and
  4. every syntactic Cutting Planes refutation `ρ : CPProof φ.toCNF` has size `≥ 2 ^ (n ^ β)`. -/
theorem sokolov24_thm42_general_c_gt_1 {α α_max c : ℝ}
    (hα_ln2 : Real.log 2 < α) (hα_le : α ≤ α_max) (hc : 1 < c) :
    ∃ (δ κ β : ℝ) (N₀ : Nat),
      0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < κ ∧ 0 < β ∧ 2 * Real.exp (-α) < 1 ∧
      ∀ (n Δ m : Nat), N₀ ≤ n →
        c * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ) → (Δ : ℝ) ≤ (κ / 4) * (n : ℝ) →
        α * (n : ℝ) * (2 : ℝ) ^ Δ ≤ (m : ℝ) → (m : ℝ) ≤ α_max * (n : ℝ) * (2 : ℝ) ^ Δ →
        let bad := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
          (∃ a : Assignment n, φ.toCNF.eval a = true) ∨
          ¬ IsBipartiteExpander φ.toIndexedCNF (Nat.floor (κ * (n : ℝ) / (Δ : ℝ))) Δ
              ((1 - δ / 2) * (Δ : ℝ)))
        (bad.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
          18 * α_max ^ 2 / (n : ℝ) ^ 2 + (2 * Real.exp (-α)) ^ n ∧
        ∀ φ : DeltaCNF n m Δ, φ ∉ bad →
          φ.toCNF.Unsatisfiable ∧
          (∃ G : DeltaGoodPartition φ.toIndexedCNF Δ δ 1,
            ∀ (R : Type) [LinearOrder R]
              (D : TriangleDAGOver R (XDom G.side) (YDom G.side) (Fin m)
                (IndexedSearchRel φ.toIndexedCNF G.side)),
              (2 : ℝ) ^ ((n : ℝ) ^ β) ≤ (D.size : ℝ)) ∧
          (∀ π : SemCPProof φ.toCNF, (2 : ℝ) ^ ((n : ℝ) ^ β) ≤ (π.size : ℝ)) ∧
          (∀ ρ : CPProof φ.toCNF, (2 : ℝ) ^ ((n : ℝ) ^ β) ≤ (ρ.size : ℝ)) := by
  obtain ⟨δ, hδ0, hδhalf, hgap⟩ := exists_delta_for_c_gt_one hc
  have hα_pos : 0 < α := lt_trans (Real.log_pos (by norm_num)) hα_ln2
  have hαmax_pos : 0 < α_max := lt_of_lt_of_le hα_pos hα_le
  have h2exp_lt1 : 2 * Real.exp (-α) < 1 := by
    have hlt : Real.exp (Real.log 2) < Real.exp α := Real.exp_lt_exp.mpr hα_ln2
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hlt
    rw [Real.exp_neg]
    have h1 := mul_lt_mul_of_pos_right hlt (inv_pos.mpr (Real.exp_pos α))
    rw [mul_inv_cancel₀ (ne_of_gt (Real.exp_pos α))] at h1
    exact h1
  let ε : ℝ := δ / 2
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  have hε1 : ε < 1 / 2 := by dsimp only [ε]; linarith
  let κ : ℝ := (2 : ℝ) ^ (-(3 * c + 2) / (ε * c))
  have hκ0 : 0 < κ := by positivity
  have hκ_le1 : κ ≤ 1 := by
    dsimp only [κ]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  let β : ℝ := min (1 / 2) (c * δ / 16)
  have hβ0 : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ_le_half : β ≤ 1 / 2 := min_le_left _ _
  have hβ_le_cd : β ≤ c * δ / 16 := min_le_right _ _
  let γ : ℝ := c * (1 - δ - binEntropy δ) - 1
  have hγ0 : 0 < γ := by dsimp only [γ]; linarith
  -- Choose threshold `N₀` covering all elementary inequalities simultaneously:
  let N_exp := Nat.ceil (6 * α_max)
  let N_part := Nat.ceil ((80 * α_max) ^ (1 / γ))
  let N_dd := Nat.ceil ((2 : ℝ) ^ (16 / (c * δ)))
  let N_k2 := Nat.ceil ((4 : ℝ) ^ (1 / β))
  let N_lin := Nat.ceil ((8 / (κ * δ)) ^ (2 : ℝ))
  let N₀ := max (max (max N_exp N_part) (max N_dd N_k2)) (max N_lin 16)
  refine ⟨δ, κ, β, N₀, hδ0, hδhalf, hκ0, hβ0, h2exp_lt1, ?_⟩
  intro n Δ m hn hΔ_log hΔ_ub hm_lb hm_ub
  have hn16 : 16 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_exp : 6 * α_max ≤ (n : ℝ) := by
    have : N_exp ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_left _ _)) hn
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr this)
  have hn_part : 80 * α_max ≤ (n : ℝ) ^ γ := by
    have h1 : N_part ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_max_left _ _)) hn
    have h2 : (80 * α_max) ^ (1 / γ) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
    have hpow := Real.rpow_le_rpow (by positivity) h2 (le_of_lt hγ0)
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hmul1 : (1 / γ) * γ = 1 := by field_simp [ne_of_gt hγ0]
    rw [hmul1, Real.rpow_one] at hpow
    exact hpow
  have hΔδ_ge16 : 16 ≤ (Δ : ℝ) * δ := by
    have h1 : N_dd ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_max_left _ _)) hn
    have h2 : (2 : ℝ) ^ (16 / (c * δ)) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
    have hlog : 16 / (c * δ) ≤ Real.logb 2 (n : ℝ) := by
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2
      rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at this
      exact this
    have hcd_pos : 0 < c * δ := by positivity
    have h16 : 16 ≤ c * Real.logb 2 (n : ℝ) * δ := by
      have := (div_le_iff₀ hcd_pos).mp hlog
      nlinarith
    nlinarith
  have hΔ1 : 1 ≤ Δ := by
    have : (1 : ℝ) < (Δ : ℝ) := by nlinarith
    exact_mod_cast le_of_lt this
  have h2Δ_le : 2 * Δ ≤ n + 1 := by
    have : (2 * Δ : ℝ) ≤ (n : ℝ) := by nlinarith
    have hnat : 2 * Δ ≤ n := by exact_mod_cast this
    omega
  have hΔn : Δ ≤ n := by omega
  let r := Nat.floor (κ * (n : ℝ) / (Δ : ℝ))
  have hr_ub : (r : ℝ) ≤ κ * (n : ℝ) / (Δ : ℝ) := Nat.floor_le (by positivity)
  have hr_ge4 : 4 ≤ r := by
    have h1 : (4 : ℝ) ≤ κ * (n : ℝ) / (Δ : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hΔ1)]
      linarith
    exact Nat.le_floor h1
  have hr_ge_half : κ * (n : ℝ) / (2 * (Δ : ℝ)) ≤ (r : ℝ) := by
    have hfl : κ * (n : ℝ) / (Δ : ℝ) - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
    have h1 : (4 : ℝ) ≤ κ * (n : ℝ) / (Δ : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hΔ1)]; linarith
    have h2 : κ * (n : ℝ) / (2 * (Δ : ℝ)) = (κ * (n : ℝ) / (Δ : ℝ)) / 2 := by ring
    rw [h2]; linarith
  -- Probability bound on `bad`:
  have hbad_prob :
      let bad := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
        (∃ a : Assignment n, φ.toCNF.eval a = true) ∨
        ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ)))
      (bad.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
        18 * α_max ^ 2 / (n : ℝ) ^ 2 + (2 * Real.exp (-α)) ^ n := by
    intro bad
    let satSet := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
      ∃ a : Assignment n, φ.toCNF.eval a = true)
    let nonExpSet := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
      ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ)))
    have hsub : bad ⊆ satSet ∪ nonExpSet := by
      intro φ hφ
      rcases (Finset.mem_filter.mp hφ).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, h2⟩)
    have hcard_pos : (0 : ℝ) < (Fintype.card (DeltaCNF n m Δ) : ℝ) := by
      rw [card_deltaCNF]; have := Nat.choose_pos hΔn; positivity
    have hsplit : (bad.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
        (nonExpSet.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) +
        (satSet.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hcard_pos)
      have hnat : bad.card ≤ nonExpSet.card + satSet.card := by
        have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le satSet nonExpSet)
        omega
      exact_mod_cast hnat
    have hexp_ub := random_deltaCNF_not_expander_quantitative hn1 hΔ1 hΔn hαmax_pos (by linarith)
      hε0 hε1 hΔ_log hm_ub hr_ub hn_exp
    have hsat_ub : (satSet.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
        (2 * Real.exp (-α)) ^ n := by
      have h1 := random_deltaCNF_sat_prob_le (m := m) hΔn
      refine le_trans h1 ?_
      have hdiv : α * (n : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ Δ :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ Δ)).mpr hm_lb
      have hexp_le : Real.exp (-(m : ℝ) / (2 : ℝ) ^ Δ) ≤ Real.exp (-(α * (n : ℝ))) :=
        Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      have heq : (2 : ℝ) ^ n * Real.exp (-(α * (n : ℝ))) = (2 * Real.exp (-α)) ^ n := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2; ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    exact le_trans hsplit (add_le_add hexp_ub hsat_ub)
  refine ⟨hbad_prob, fun φ hgood => ?_⟩
  have hnot_or : ¬ ((∃ a : Assignment n, φ.toCNF.eval a = true) ∨
      ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ))) := fun h =>
    hgood (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, h⟩)
  have hunsat : φ.toCNF.Unsatisfiable := fun a => by
    by_contra hne
    exact hnot_or (Or.inl ⟨a, Bool.eq_true_of_not_eq_false hne⟩)
  have hexp : IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ)) := by
    by_contra hne; exact hnot_or (Or.inr hne)
  obtain ⟨G⟩ := sokolov24_lem32_balanced_good_partition φ hn1 h2Δ_le hαmax_pos (by linarith)
    hδ0 hδhalf hgap hΔ_log hm_ub hn_part
  have hn_β_ge4 : 4 ≤ (n : ℝ) ^ β := by
    have h1 : N_k2 ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_left _ _)) hn
    have h2 : (4 : ℝ) ^ (1 / β) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
    have hpow := Real.rpow_le_rpow (by positivity) h2 (le_of_lt hβ0)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)] at hpow
    have hmul1 : (1 / β) * β = 1 := by field_simp [ne_of_gt hβ0]
    rw [hmul1, Real.rpow_one] at hpow
    exact hpow
  have hn_lin : (8 / (κ * δ)) ^ (2 : ℝ) ≤ (n : ℝ) := by
    have hN_lin : N_lin ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hN_lin)
  let k := min r (Nat.floor ((2 : ℝ) ^ ((Δ : ℝ) * δ / 8)))
  obtain ⟨hk2, hk_le_r, hk_le_pow, hexp_ge⟩ :=
    thm42_general_exp_ge hn1 hΔ1 hδ0 hκ0 hβ0 hβ_le_half hβ_le_cd hΔ_log hΔδ_ge16 hr_ge4 hr_ge_half
      hn_β_ge4 hn_lin
  have hpow_mono : (2 : ℝ) ^ ((n : ℝ) ^ β) ≤ (2 : ℝ) ^ ((k : ℝ) * (Δ : ℝ) * δ / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
  refine ⟨hunsat, ⟨G, fun R _ D => ?_⟩, fun π => ?_, fun ρ => ?_⟩
  · exact le_trans hpow_mono (sokolov24_thm41_unit_balance (le_refl 1) hexp G D hk2 hk_le_r
      hΔδ_ge16 hk_le_pow)
  · exact le_trans hpow_mono ((sokolov24_thm41_semCP_lb hexp G hk2 hk_le_r hΔδ_ge16 hk_le_pow π).2
      (le_refl 1))
  · exact le_trans hpow_mono ((sokolov24_thm41_cp_lb hexp G hk2 hk_le_r hΔδ_ge16 hk_le_pow ρ).2
      (le_refl 1))

/-- **Sokolov Theorem 1.3 / Theorem 4.2(2) — Tight `2 ^ Ω(n)` Lower Bound for `c > 800`
(`sokolov24_thm13_thm42_tight_c_gt_800`):**
Fixing `δ = 1 / 100` (where `binEntropy (1 / 100) < 9 / 100`, `c * (1 - δ - binEntropy δ) > 720 > 1`,
and `2 ^ (Δ * δ / 8) > n ≥ r`), for EVERY `α > Real.log 2`, `α_max ≥ α`, and `c > 800`, there exist
explicit positive constants `κ > 0`, `lam = κ / 1600 > 0`, and `N₀ : Nat` such that for all
`n ≥ N₀`, all `Δ` in `c * log₂ n ≤ Δ ≤ (κ / 4) * n`, and all `m` in
`α * n * 2 ^ Δ ≤ m ≤ α_max * n * 2 ^ Δ`:
- the bad fraction of `𝔉(m, n, Δ)` is at most `18 * α_max ^ 2 / n ^ 2 + (2 * exp (-α)) ^ n = o(1)`;
- every remaining good formula `φ ∈ DeltaCNF n m Δ` is simultaneously **unsatisfiable** and
  requires size **`≥ 2 ^ (lam * n) = 2 ^ Ω(n)`** in:
  1. EVERY `TriangleDAGOver R` (over ANY `[LinearOrder R]`) solving `Search_φ` on its
     `1 / 100`-good partition,
  2. EVERY real-coefficient semantic Cutting Planes refutation `SemCPProof φ.toCNF`, and
  3. EVERY live syntactic Cutting Planes refutation `CPProof φ.toCNF`! -/
theorem sokolov24_thm13_thm42_tight_c_gt_800 {α α_max c : ℝ}
    (hα_ln2 : Real.log 2 < α) (hα_le : α ≤ α_max) (hc : 800 < c) :
    ∃ (κ lam : ℝ) (N₀ : Nat),
      0 < κ ∧ 0 < lam ∧ 2 * Real.exp (-α) < 1 ∧
      ∀ (n Δ m : Nat), N₀ ≤ n →
        c * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ) → (Δ : ℝ) ≤ (κ / 4) * (n : ℝ) →
        α * (n : ℝ) * (2 : ℝ) ^ Δ ≤ (m : ℝ) → (m : ℝ) ≤ α_max * (n : ℝ) * (2 : ℝ) ^ Δ →
        let bad := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
          (∃ a : Assignment n, φ.toCNF.eval a = true) ∨
          ¬ IsBipartiteExpander φ.toIndexedCNF (Nat.floor (κ * (n : ℝ) / (Δ : ℝ))) Δ
              ((1 - (1 / 100 : ℝ) / 2) * (Δ : ℝ)))
        (bad.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
          18 * α_max ^ 2 / (n : ℝ) ^ 2 + (2 * Real.exp (-α)) ^ n ∧
        ∀ φ : DeltaCNF n m Δ, φ ∉ bad →
          φ.toCNF.Unsatisfiable ∧
          (∃ G : DeltaGoodPartition φ.toIndexedCNF Δ (1 / 100 : ℝ) (10 * Real.sqrt (n : ℝ)),
            ∀ (R : Type) [LinearOrder R]
              (D : TriangleDAGOver R (XDom G.side) (YDom G.side) (Fin m)
                (IndexedSearchRel φ.toIndexedCNF G.side)),
              (2 : ℝ) ^ (lam * (n : ℝ)) ≤ (D.size : ℝ)) ∧
          (∀ π : SemCPProof φ.toCNF, (2 : ℝ) ^ (lam * (n : ℝ)) ≤ (π.size : ℝ)) ∧
          (∀ ρ : CPProof φ.toCNF, (2 : ℝ) ^ (lam * (n : ℝ)) ≤ (ρ.size : ℝ)) := by
  let δ : ℝ := 1 / 100
  let ε : ℝ := δ / 2
  have hα_pos : 0 < α := lt_trans (Real.log_pos (by norm_num)) hα_ln2
  have hαmax_pos : 0 < α_max := lt_of_lt_of_le hα_pos hα_le
  have h2exp_lt1 : 2 * Real.exp (-α) < 1 := by
    have hlt : Real.exp (Real.log 2) < Real.exp α := Real.exp_lt_exp.mpr hα_ln2
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hlt
    rw [Real.exp_neg]
    have h1 := mul_lt_mul_of_pos_right hlt (inv_pos.mpr (Real.exp_pos α))
    rw [mul_inv_cancel₀ (ne_of_gt (Real.exp_pos α))] at h1
    exact h1
  have hH_lt : binEntropy δ < 9 / 100 := binEntropy_one_hundredth_lt
  have hprod_gt : (720 : ℝ) < c * (1 - δ - binEntropy δ) := by
    have h910 : (9 / 10 : ℝ) < 1 - δ - binEntropy δ := by dsimp only [δ]; linarith
    calc (720 : ℝ) = 800 * (9 / 10) := by norm_num
      _ < c * (1 - δ - binEntropy δ) :=
          mul_lt_mul hc (le_of_lt h910) (by norm_num) (by linarith)
  have hgap : 1 < c * (1 - δ - binEntropy δ) := by linarith
  have hγ_ge : (700 : ℝ) ≤ c * (1 - δ - binEntropy δ) - 1 := by linarith
  let κ : ℝ := (2 : ℝ) ^ (-(3 * c + 2) / (ε * c))
  have hκ0 : 0 < κ := by positivity
  have hκ_le1 : κ ≤ 1 := by
    dsimp only [κ]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  let lam : ℝ := κ / 1600
  have hlam0 : 0 < lam := by dsimp only [lam]; positivity
  -- Threshold `N₀`: note we can use Sokolov's original coin-flip `10 * √n` partition directly!
  let N_exp := Nat.ceil (6 * α_max)
  let N_part := Nat.ceil (40 * α_max)
  let N_sqrt := Nat.ceil ((16000 / κ) ^ 2)
  let N₀ := max (max N_exp N_part) (max N_sqrt 16)
  refine ⟨κ, lam, N₀, hκ0, hlam0, h2exp_lt1, ?_⟩
  intro n Δ m hn hΔ_log hΔ_ub hm_lb hm_ub
  have hn16 : 16 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_exp : 6 * α_max ≤ (n : ℝ) := by
    have : N_exp ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr this)
  have hn_part : 40 * α_max ≤ (n : ℝ) ^ (c * (1 - δ - binEntropy δ) - 1) := by
    have h1 : N_part ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have h2 : 40 * α_max ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ (c * (1 - δ - binEntropy δ) - 1) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
    exact le_trans h2 hpow
  have hlog_ge4 : (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h16 : (2 : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) := by
      norm_num; exact_mod_cast hn16
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h16
    rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at this
  have hΔδ_ge16 : 16 ≤ (Δ : ℝ) * δ := by
    dsimp only [δ]; nlinarith
  have hΔ1 : 1 ≤ Δ := by
    have : (1 : ℝ) < (Δ : ℝ) := by dsimp only [δ] at hΔδ_ge16; linarith
    exact_mod_cast le_of_lt this
  have hΔn : Δ ≤ n := by
    have : (Δ : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  let r := Nat.floor (κ * (n : ℝ) / (Δ : ℝ))
  have hr_ub : (r : ℝ) ≤ κ * (n : ℝ) / (Δ : ℝ) := Nat.floor_le (by positivity)
  have hr_ge4 : 4 ≤ r := by
    apply Nat.le_floor
    rw [le_div_iff₀ (Nat.cast_pos.mpr hΔ1)]
    push_cast
    linarith
  have hr_ge_half : κ * (n : ℝ) / (2 * (Δ : ℝ)) ≤ (r : ℝ) := by
    have hfl : κ * (n : ℝ) / (Δ : ℝ) - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
    have h1 : (4 : ℝ) ≤ κ * (n : ℝ) / (Δ : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hΔ1)]; linarith
    have h2 : κ * (n : ℝ) / (2 * (Δ : ℝ)) = (κ * (n : ℝ) / (Δ : ℝ)) / 2 := by ring
    rw [h2]; linarith
  -- Since `c > 800`, `2 ^ (Δ * δ / 8) ≥ n ≥ r`, so we pick `k = r`!
  have hr_le_pow : (r : ℝ) ≤ (2 : ℝ) ^ ((Δ : ℝ) * δ / 8) := by
    have hr_le_n : (r : ℝ) ≤ (n : ℝ) := by
      have h1 : κ * (n : ℝ) / (Δ : ℝ) ≤ (n : ℝ) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hΔ1)]
        have hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := Nat.one_le_cast.mpr hΔ1
        nlinarith
      exact le_trans hr_ub h1
    have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ ((Δ : ℝ) * δ / 8) := by
      conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hnpos]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      dsimp only [δ]
      nlinarith
    exact le_trans hr_le_n hn_le_pow
  -- Probability bound on `bad`:
  have hbad_prob :
      let bad := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
        (∃ a : Assignment n, φ.toCNF.eval a = true) ∨
        ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ)))
      (bad.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
        18 * α_max ^ 2 / (n : ℝ) ^ 2 + (2 * Real.exp (-α)) ^ n := by
    intro bad
    let satSet := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
      ∃ a : Assignment n, φ.toCNF.eval a = true)
    let nonExpSet := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
      ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ)))
    have hsub : bad ⊆ satSet ∪ nonExpSet := by
      intro φ hφ
      rcases (Finset.mem_filter.mp hφ).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, h2⟩)
    have hcard_pos : (0 : ℝ) < (Fintype.card (DeltaCNF n m Δ) : ℝ) := by
      rw [card_deltaCNF]; have := Nat.choose_pos hΔn; positivity
    have hsplit : (bad.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
        (nonExpSet.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) +
        (satSet.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hcard_pos)
      have hnat : bad.card ≤ nonExpSet.card + satSet.card := by
        have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le satSet nonExpSet)
        omega
      exact_mod_cast hnat
    have hexp_ub := random_deltaCNF_not_expander_quantitative hn1 hΔ1 hΔn hαmax_pos (by linarith)
      (by dsimp only [ε, δ]; norm_num) (by dsimp only [ε, δ]; norm_num) hΔ_log hm_ub hr_ub hn_exp
    have hsat_ub : (satSet.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
        (2 * Real.exp (-α)) ^ n := by
      have h1 := random_deltaCNF_sat_prob_le (m := m) hΔn
      refine le_trans h1 ?_
      have hdiv : α * (n : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ Δ :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ Δ)).mpr hm_lb
      have hexp_le : Real.exp (-(m : ℝ) / (2 : ℝ) ^ Δ) ≤ Real.exp (-(α * (n : ℝ))) :=
        Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      have heq : (2 : ℝ) ^ n * Real.exp (-(α * (n : ℝ))) = (2 * Real.exp (-α)) ^ n := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    exact le_trans hsplit (add_le_add hexp_ub hsat_ub)
  refine ⟨hbad_prob, fun φ hgood => ?_⟩
  have hnot_or : ¬ ((∃ a : Assignment n, φ.toCNF.eval a = true) ∨
      ¬ IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ))) := fun h =>
    hgood (Finset.mem_filter.mpr ⟨Finset.mem_univ φ, h⟩)
  have hunsat : φ.toCNF.Unsatisfiable := fun a => by
    by_contra hne
    exact hnot_or (Or.inl ⟨a, Bool.eq_true_of_not_eq_false hne⟩)
  have hexp : IsBipartiteExpander φ.toIndexedCNF r Δ ((1 - δ / 2) * (Δ : ℝ)) := by
    by_contra hne; exact hnot_or (Or.inr hne)
  obtain ⟨G⟩ := sokolov24_lem32_coinflip_good_partition φ hn1 hΔn hαmax_pos (by linarith)
    (by dsimp only [δ]; norm_num) (by dsimp only [δ]; norm_num) hgap hΔ_log hm_ub hn_part
  -- Show `lam * n ≤ r * Δ * δ / 4 - 10 * √n`:
  have hexp_ge : lam * (n : ℝ) ≤ (r : ℝ) * (Δ : ℝ) * δ / 4 - 10 * Real.sqrt (n : ℝ) := by
    have hrΔ : κ / 800 * (n : ℝ) ≤ (r : ℝ) * (Δ : ℝ) * δ / 4 := by
      have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ1
      have hmul := mul_le_mul_of_nonneg_right hr_ge_half
        (by dsimp only [δ]; positivity : 0 ≤ (Δ : ℝ) * δ / 4)
      have hlhs : κ * (n : ℝ) / (2 * (Δ : ℝ)) * ((Δ : ℝ) * δ / 4) = κ / 800 * (n : ℝ) := by
        dsimp only [δ]; field_simp [ne_of_gt hΔ_pos]; ring
      have hrhs : (r : ℝ) * ((Δ : ℝ) * δ / 4) = (r : ℝ) * (Δ : ℝ) * δ / 4 := by ring
      linarith
    have hsqrt_le : 10 * Real.sqrt (n : ℝ) ≤ κ / 1600 * (n : ℝ) := by
      have h1 : N_sqrt ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have h2 : (16000 / κ) ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
      have h3 : 16000 / κ ≤ Real.sqrt (n : ℝ) := by
        have := Real.sqrt_le_sqrt h2
        rwa [Real.sqrt_sq (by positivity)] at this
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (n : ℝ))
      rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at h4
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ κ / 1600)
      have hl : κ / 1600 * (16000 / κ * Real.sqrt (n : ℝ)) = 10 * Real.sqrt (n : ℝ) := by
        field_simp [ne_of_gt hκ0]; ring
      linarith
    dsimp only [lam]
    linarith
  have hpow_mono : (2 : ℝ) ^ (lam * (n : ℝ)) ≤
      (2 : ℝ) ^ ((r : ℝ) * (Δ : ℝ) * δ / 4 - 10 * Real.sqrt (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
  refine ⟨hunsat, ⟨G, fun R _ D => ?_⟩, fun π => ?_, fun ρ => ?_⟩
  · exact le_trans hpow_mono
      (sokolov24_thm41_sqrt_balance hexp G D (by omega) (le_refl r) hΔδ_ge16 hr_le_pow).2
  · exact le_trans hpow_mono
      (sokolov24_thm41_semCP_lb hexp G (by omega) (le_refl r) hΔδ_ge16 hr_le_pow π).1
  · exact le_trans hpow_mono
      (sokolov24_thm41_cp_lb hexp G (by omega) (le_refl r) hΔδ_ge16 hr_le_pow ρ).1

/-- **Non-Vacuous Canonical Random `Θ(log n)`-CNF Instantiation (`sokolov24_thm13_canonical_log_cnf`):**
Instantiates `sokolov24_thm13_thm42_tight_c_gt_800` explicitly at `c = 801`, `α = 1 > ln 2`,
`Δ(n) = ⌈801 * log₂ n⌉`, and `m(n) = n * 2 ^ Δ(n)`, proving that for EVERY `n ≥ N₁`, the
parameter constraints are satisfied and all but an `18 / n² + (2 / e) ^ n` fraction of
`𝔉(m(n), n, Δ(n))` are simultaneously unsatisfiable and require tight `2 ^ (lam * n)` semantic
and syntactic Cutting Planes proofs. -/
theorem sokolov24_thm13_canonical_log_cnf :
    ∃ (κ lam : ℝ) (N₁ : Nat),
      0 < κ ∧ 0 < lam ∧ 2 * Real.exp (-1) < 1 ∧
      ∀ n : Nat, N₁ ≤ n →
        let Δ := Nat.ceil ((801 : ℝ) * Real.logb 2 (n : ℝ))
        let m := n * 2 ^ Δ
        let bad := Finset.univ.filter (fun φ : DeltaCNF n m Δ =>
          (∃ a : Assignment n, φ.toCNF.eval a = true) ∨
          ¬ IsBipartiteExpander φ.toIndexedCNF (Nat.floor (κ * (n : ℝ) / (Δ : ℝ))) Δ
              ((1 - (1 / 100 : ℝ) / 2) * (Δ : ℝ)))
        (bad.card : ℝ) / (Fintype.card (DeltaCNF n m Δ) : ℝ) ≤
          18 / (n : ℝ) ^ 2 + (2 * Real.exp (-1)) ^ n ∧
        ∀ φ : DeltaCNF n m Δ, φ ∉ bad →
          φ.toCNF.Unsatisfiable ∧
          (∀ π : SemCPProof φ.toCNF, (2 : ℝ) ^ (lam * (n : ℝ)) ≤ (π.size : ℝ)) ∧
          (∀ ρ : CPProof φ.toCNF, (2 : ℝ) ^ (lam * (n : ℝ)) ≤ (ρ.size : ℝ)) := by
  have hln2_lt1 : Real.log 2 < (1 : ℝ) := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h2e
    rwa [Real.log_exp] at this
  obtain ⟨κ, lam, N₀, hκ0, hlam0, h2e, hmain⟩ :=
    sokolov24_thm13_thm42_tight_c_gt_800 (α := 1) (α_max := 1) (c := 801)
      hln2_lt1 (le_refl 1) (by norm_num)
  obtain ⟨N_log, hN_log⟩ := logb_two_le_rpow_const (η := 1 / 2) (by norm_num)
  let N_ub := Nat.ceil ((3208 / κ) ^ 2)
  let N₁ := max (max N₀ N_log) (max N_ub 4)
  refine ⟨κ, lam, N₁, hκ0, hlam0, h2e, fun n hn => ?_⟩
  let Δ := Nat.ceil ((801 : ℝ) * Real.logb 2 (n : ℝ))
  let m := n * 2 ^ Δ
  have hn₀ : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_log : N_log ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_ub : N_ub ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hΔ_log : (801 : ℝ) * Real.logb 2 (n : ℝ) ≤ (Δ : ℝ) := Nat.le_ceil _
  have hΔ_ub : (Δ : ℝ) ≤ (κ / 4) * (n : ℝ) := by
    have hlog_pos : 0 ≤ (801 : ℝ) * Real.logb 2 (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1
      linarith
    have hceil_lt : (Δ : ℝ) < (801 : ℝ) * Real.logb 2 (n : ℝ) + 1 := Nat.ceil_lt_add_one hlog_pos
    have hlog_le := hN_log n hn_log
    have h1_le_sqrt : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have hΔ_le_sqrt : (Δ : ℝ) ≤ 802 * (n : ℝ) ^ (1 / 2 : ℝ) := by linarith
    have h2 : (3208 / κ) ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn_ub)
    have h3 : 3208 / κ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at hsq
      exact hsq
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ))
    have hsq_n : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hnpos]; norm_num
    rw [hsq_n] at hmul
    have h4 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ κ / 4)
    have hl : κ / 4 * (3208 / κ * (n : ℝ) ^ (1 / 2 : ℝ)) = 802 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      field_simp [ne_of_gt hκ0]; ring
    linarith
  have hm_eq : (m : ℝ) = 1 * (n : ℝ) * (2 : ℝ) ^ Δ := by
    dsimp only [m]; push_cast; ring
  have hres := hmain n Δ m hn₀ hΔ_log hΔ_ub (le_of_eq hm_eq.symm) (le_of_eq hm_eq)
  refine ⟨by simpa using hres.1, fun φ hφ => ?_⟩
  obtain ⟨hunsat, _, hsem, hcp⟩ := hres.2 φ hφ
  exact ⟨hunsat, hsem, hcp⟩

end PNP.Sokolov24RandomLogCNFCuttingPlanes
