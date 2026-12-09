/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BM25ProperLiftingComparisonCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Clique-Sunflower Approximation Method & `2^{Ω(√n / log^{3/2} n)}` Clique Lower Bound (BM '25)

This module formalizes Section 2 of Jarosław Błasiok and Linus Meierhöfer (*CCC 2025*, LIPIcs
Vol. 339, Art. 4, pp. 4:1–4:20, `doi:10.4230/LIPIcs.CCC.2025.4`), lifting the proper-lifting
`RCB ≤ RB` comparison bound of `PNP.BM25ProperLiftingComparisonCore` through Razborov's monotone
approximation method to break the 38-year Razborov–Alon–Boppana–CKR `2^{Ω̃(n^{1/3})}` barrier for
monotone `Clique` circuits to `2^{Ω(√n / (log n)^{3/2})}`:

1. **Clique Indicators, `T_β^+` / `T_α^-` Distributions, Lemma 22, & `GAP_{α,β}` Reduction (Section 1):**
   - Defines `cliqueIndicator A G`, proving `cliqueIndicator A G = true` identically when
     `A.card ≤ 1` (singleton-core constant-`1` invariant) and `cliqueIndicator A (cliqueGraph B) =
     true ↔ A ⊆ B` for `2 ≤ A.card`.
   - Proves exact **Lemma 22** (`bm25_lemma22_randomCliqueProb_cliqueIndicator_eq`,
     `bm25_lemma22_randomCliqueProb_cliqueIndicator_le`) with non-strict `≤ (β / n) ^ ℓ` valid at
     `β = n`, plus an explicit refutation of the paper's printed binomial typo
     (`bm25_lemma22_printed_typo_refutation`: `1/15 ≠ 2/5` at `n = 6, β = 4, ℓ = 2`).
   - Defines `SolvesDistClique` (`D(T_α^-, T_β^+)`) and `SolvesGapClique` (`GAP_{α,β}`), proving
     the exact `1/3` advantage gap (fixing the `2/3` typo in Definition 17) and the `GAP_{α,β}`
     reduction (`solvesGapClique_implies_solvesDistClique`, `α ≥ 4`), together with an explicit
     `α = 2` counterexample (`45/100 > 1/3`).

2. **`CliqueApprox`, Singleton-Core Collapse, Robust Closure `cl_{p,ε}`, & Lemmas 23–25 (Section 2):**
   - Represents approximators via `inductive CliqueApprox n | top | family sets` enforcing the
     `2 ≤ |S| ≤ c` invariant so any core with `|C| ≤ 1` collapses immediately to `.top` (`≡ 1`).
   - Constructs `robustClose` by well-founded recursion on `coreUniverse n c \ seenCores`,
     proving **Fact 21** (`M_ℓ < RCB(ℓ, p, ε)`), **Lemma 25** (`≤ n^{2c}` closure steps, negative
     error `≤ n^{2c} · ε`, zero positive error), **Lemma 24** (`trimApprox` positive error summed
     over `ℓ = c + 1 .. 2c`), and **Lemma 23** (simple approximator advantage `≤ ∑_{ℓ=2}^c`).

3. **Gate-by-Gate Induction, Theorem 14, Theorem 3, & Corollary 5 (Section 3):**
   - Compiles any well-formed `MonotoneCircuit (n * n)` inductively via `compressAnd` /
     `compressOr` (`c ≥ 2` leaf guard), proving **Lemma 18** and **Theorem 14**
     (`bm25_thm14_general_rcb_lb`, `bm25_thm14_power_corollary`).
   - Plugs in `bm25_cor13_rcb_upper_bound` to prove **Theorem 3** (`bm25_thm3_dist_clique_lb`,
     `bm25_thm3_gap_clique_lb`: `(1 / 12) * n ^ (δ² α / 64) ≤ C.size` whenever
     `6291456 * α * β * Real.log n ≤ n ^ (1 - δ)`), **Corollary 5**
     (`bm25_cor5_clique_k_lb` and `bm25_cor5_clique_exp_sqrt_lb`:
     `2 ^ (√n / (200000 * log n * √(log n))) ≤ C.size` for all sufficiently large `n`), and the
     superpolynomial `G_{n, 1/2}` planted-clique lower bound (`bm25_g_n_half_superpoly_lb`).

## References

- Jarosław Błasiok and Linus Meierhöfer (2025), *"Hardness of Clique Approximation for Monotone
  Circuits"*, *40th Computational Complexity Conference (CCC 2025)*, LIPIcs Vol. 339, Art. 4,
  pp. 4:1–4:20, `doi:10.4230/LIPIcs.CCC.2025.4`.
- Noga Alon and Ravi B. Boppana (1987), *"The Monotone Circuit Complexity of Boolean Functions"*,
  *Combinatorica* 7(1):1–22, `doi:10.1007/BF02579196`.
- Bruno Pasqualotto Cavalar, Mrinal Kumar, and Benjamin Rossman (2022), *"Monotone Circuit Lower
  Bounds from Robust Sunflowers"*, *Algorithmica* 84(12):3655–3685,
  `doi:10.1007/s00453-022-01000-3`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BM25RobustCliqueSunflowerApproximationCore

open scoped BigOperators
open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.RossmanThresholdGraphPatternCore
open PNP.ALWZSpreadDistributionCore
open PNP.BM25ProperLiftingComparisonCore

/-! ## Section 1: Clique Indicators, `T_β^+` / `T_α^-` Distributions, Lemma 22, & `GAP_{α,β}` -/

/-- Clique indicator Boolean function `K_A(G) = 1 ↔ K_A ⊆ G` on `UGraph n`. -/
def cliqueIndicator {n : Nat} (A : Finset (Fin n)) (G : UGraph n) : Bool :=
  decide (containsEdges (cliqueEdges A) G)

/-- Singleton and empty vertex sets have empty clique edge sets (`K_A = ∅`). -/
theorem cliqueEdges_eq_empty_of_card_le_one {n : Nat} {A : Finset (Fin n)} (hA : A.card ≤ 1) :
    cliqueEdges A = ∅ := by
  ext e
  simp only [mem_cliqueEdges, Finset.notMem_empty, iff_false, not_and]
  intro h1 h2
  have heq : e.val.1 = e.val.2 := Finset.card_le_one.mp hA _ h1 _ h2
  exact ne_of_lt e.property heq

/-- Every vertex set of cardinality at most `1` induces the constant-`true` clique indicator. -/
theorem cliqueIndicator_card_le_one {n : Nat} {A : Finset (Fin n)} (hA : A.card ≤ 1)
    (G : UGraph n) : cliqueIndicator A G = true := by
  simp [cliqueIndicator, containsEdges, cliqueEdges_eq_empty_of_card_le_one hA]

/-- Monotonicity of `cliqueIndicator`: if `A ⊆ B`, then `K_B(G) = true → K_A(G) = true`. -/
theorem cliqueIndicator_antimono {n : Nat} {A B : Finset (Fin n)} (hAB : A ⊆ B) (G : UGraph n)
    (hB : cliqueIndicator B G = true) : cliqueIndicator A G = true := by
  rw [cliqueIndicator, decide_eq_true_eq] at hB ⊢
  intro e he
  rw [mem_cliqueEdges] at he
  exact hB e ((mem_cliqueEdges B e).mpr ⟨hAB he.1, hAB he.2⟩)

/-- For `2 ≤ A.card`, `K_A` accepts the pure clique graph `cliqueGraph B` iff `A ⊆ B`. -/
theorem cliqueIndicator_cliqueGraph_iff {n : Nat} {A B : Finset (Fin n)} (hA : 2 ≤ A.card) :
    cliqueIndicator A (cliqueGraph B) = true ↔ A ⊆ B := by
  simp only [cliqueIndicator, decide_eq_true_eq, containsEdges, cliqueGraph, edgesToGraph,
    decide_eq_true_eq, mem_cliqueEdges]
  constructor
  · intro h a ha
    have hother : ∃ b ∈ A, b ≠ a := by
      have hpos : 0 < (A.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      exact ⟨b, Finset.mem_of_mem_erase hb, Finset.ne_of_mem_erase hb⟩
    obtain ⟨b, hb, hba⟩ := hother
    have hmem := h (mkUndirEdge a b hba.symm)
    unfold mkUndirEdge at hmem
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceDIte] at hmem
      exact (hmem ⟨ha, hb⟩).1
    · simp only [hlt, ↓reduceDIte] at hmem
      exact (hmem ⟨hb, ha⟩).2
  · intro hAB e ⟨h1, h2⟩
    exact ⟨hAB h1, hAB h2⟩

/-- Exact Erdős–Rényi acceptance probability of a clique indicator `K_A` equals `p ^ C(|A|, 2)`. -/
theorem erProb_cliqueIndicator {n : Nat} (p : ℝ) (A : Finset (Fin n)) :
    erProb n p (fun G => cliqueIndicator A G = true) = p ^ (A.card.choose 2) := by
  have heq : (fun G : UGraph n => cliqueIndicator A G = true) =
      (fun G : UGraph n => containsEdges (cliqueEdges A) G) := by
    funext G; simp [cliqueIndicator]
  rw [heq, erProb_containsEdges, card_cliqueEdges]

/-- Nonnegativity of `randomCliqueProb n β E`. -/
theorem randomCliqueProb_nonneg (n β : Nat) (E : UGraph n → Prop) :
    0 ≤ randomCliqueProb n β E := by
  unfold randomCliqueProb
  positivity

/-- Monotonicity of `randomCliqueProb n β` under pointwise implication. -/
theorem randomCliqueProb_mono (n β : Nat) {E₁ E₂ : UGraph n → Prop}
    (himp : ∀ G, E₁ G → E₂ G) :
    randomCliqueProb n β E₁ ≤ randomCliqueProb n β E₂ := by
  classical
  unfold randomCliqueProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : ((kSubsets n β).filter fun S => E₁ (cliqueGraph S)) ⊆
      ((kSubsets n β).filter fun S => E₂ (cliqueGraph S)) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSk, h1⟩
    exact Finset.mem_filter.mpr ⟨hSk, himp _ h1⟩
  exact_mod_cast Finset.card_le_card hsub

/-- `randomCliqueProb n β` of the constant-true event equals `1` whenever `β ≤ n`. -/
theorem randomCliqueProb_true {n β : Nat} (hβn : β ≤ n) :
    randomCliqueProb n β (fun _ => True) = 1 := by
  classical
  unfold randomCliqueProb
  have hpos : (0 : ℝ) < (n.choose β : ℝ) := by exact_mod_cast Nat.choose_pos hβn
  simp [card_kSubsets, ne_of_gt hpos]

/-- `randomCliqueProb n β` of the constant-false event equals `0`. -/
theorem randomCliqueProb_false (n β : Nat) :
    randomCliqueProb n β (fun _ => False) = 0 := by
  classical
  simp [randomCliqueProb]

/-- `randomCliqueProb n β E ≤ 1` whenever `β ≤ n`. -/
theorem randomCliqueProb_le_one {n β : Nat} (hβn : β ≤ n) (E : UGraph n → Prop) :
    randomCliqueProb n β E ≤ 1 := by
  calc randomCliqueProb n β E ≤ randomCliqueProb n β (fun _ => True) :=
        randomCliqueProb_mono n β (fun _ _ => trivial)
    _ = 1 := randomCliqueProb_true hβn

/-- Complement rule for `randomCliqueProb n β` when `β ≤ n`. -/
theorem randomCliqueProb_not {n β : Nat} (hβn : β ≤ n) (E : UGraph n → Prop) :
    randomCliqueProb n β (fun G => ¬ E G) = 1 - randomCliqueProb n β E := by
  classical
  unfold randomCliqueProb
  have hpos : (0 : ℝ) < (n.choose β : ℝ) := by exact_mod_cast Nat.choose_pos hβn
  have hsum : (((kSubsets n β).filter fun S => E (cliqueGraph S)).card : ℝ) +
      (((kSubsets n β).filter fun S => ¬ E (cliqueGraph S)).card : ℝ) = (n.choose β : ℝ) := by
    have hdisj : Disjoint ((kSubsets n β).filter fun S => E (cliqueGraph S))
        ((kSubsets n β).filter fun S => ¬ E (cliqueGraph S)) := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2; exact h2 h1
    have hunion : ((kSubsets n β).filter fun S => E (cliqueGraph S)) ∪
        ((kSubsets n β).filter fun S => ¬ E (cliqueGraph S)) = kSubsets n β := by
      ext S
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun h => (em (E (cliqueGraph S))).imp
        (fun he => ⟨h, he⟩) (fun hne => ⟨h, hne⟩)⟩
    have hnat : ((kSubsets n β).filter fun S => E (cliqueGraph S)).card +
        ((kSubsets n β).filter fun S => ¬ E (cliqueGraph S)).card = n.choose β := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, card_kSubsets]
    exact_mod_cast hnat
  field_simp [ne_of_gt hpos]
  linarith

/-- Binary union bound for `randomCliqueProb n β`. -/
theorem randomCliqueProb_or_le (n β : Nat) (E₁ E₂ : UGraph n → Prop) :
    randomCliqueProb n β (fun G => E₁ G ∨ E₂ G) ≤
      randomCliqueProb n β E₁ + randomCliqueProb n β E₂ := by
  classical
  unfold randomCliqueProb
  dsimp only
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : ((kSubsets n β).filter fun S => E₁ (cliqueGraph S) ∨ E₂ (cliqueGraph S)) ⊆
      ((kSubsets n β).filter fun S => E₁ (cliqueGraph S)) ∪
      ((kSubsets n β).filter fun S => E₂ (cliqueGraph S)) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSk, h1 | h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hSk, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSk, h2⟩)
  have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcardR : (((kSubsets n β).filter fun S => E₁ (cliqueGraph S) ∨ E₂ (cliqueGraph S)).card : ℝ) ≤
      (((kSubsets n β).filter fun S => E₁ (cliqueGraph S)).card : ℝ) +
      (((kSubsets n β).filter fun S => E₂ (cliqueGraph S)).card : ℝ) := by exact_mod_cast hcard
  convert hcardR

/-- Finite union bound over a `Finset` of indices for `randomCliqueProb n β`. -/
theorem randomCliqueProb_exists_le {α : Type*} (n β : Nat) (S : Finset α)
    (E : α → UGraph n → Prop) :
    randomCliqueProb n β (fun G => ∃ a ∈ S, E a G) ≤
      ∑ a ∈ S, randomCliqueProb n β (E a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [randomCliqueProb_false]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hsub : ∀ G, (∃ b ∈ insert a s, E b G) → E a G ∨ ∃ b ∈ s, E b G := by
        intro G ⟨b, hb, hbG⟩
        rcases Finset.mem_insert.mp hb with rfl | hbs
        · exact Or.inl hbG
        · exact Or.inr ⟨b, hbs, hbG⟩
      calc randomCliqueProb n β (fun G => ∃ b ∈ insert a s, E b G)
          ≤ randomCliqueProb n β (fun G => E a G ∨ ∃ b ∈ s, E b G) :=
            randomCliqueProb_mono n β hsub
        _ ≤ randomCliqueProb n β (E a) + randomCliqueProb n β (fun G => ∃ b ∈ s, E b G) :=
            randomCliqueProb_or_le n β _ _
        _ ≤ randomCliqueProb n β (E a) + ∑ b ∈ s, randomCliqueProb n β (E b) :=
            add_le_add_right ih _

/-- Elementary descending-factorial ratio inequality: for `β ≤ n`,
`β.descFactorial ℓ * n ^ ℓ ≤ n.descFactorial ℓ * β ^ ℓ`. -/
theorem descFactorial_mul_pow_le {n β : Nat} (hβn : β ≤ n) (ℓ : Nat) :
    β.descFactorial ℓ * n ^ ℓ ≤ n.descFactorial ℓ * β ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      by_cases hm : m ≤ β
      · have hstep : (β - m) * n ≤ (n - m) * β := by
          have h1 : m * β ≤ m * n := Nat.mul_le_mul_left m hβn
          zify [hm, le_trans hm hβn]
          nlinarith
        calc (β - m) * β.descFactorial m * (n ^ m * n)
            = ((β - m) * n) * (β.descFactorial m * n ^ m) := by ring
          _ ≤ ((n - m) * β) * (n.descFactorial m * β ^ m) := Nat.mul_le_mul hstep ih
          _ = (n - m) * n.descFactorial m * (β ^ m * β) := by ring
      · have hz : β - m = 0 := by omega
        simp [hz]

/-- Binomial identity: for `ℓ ≤ β ≤ n`, `C(n - ℓ, β - ℓ) * C(n, ℓ) = C(β, ℓ) * C(n, β)`. -/
theorem choose_sub_mul_choose_eq {n β ℓ : Nat} (hℓβ : ℓ ≤ β) (_hβn : β ≤ n) :
    (n - ℓ).choose (β - ℓ) * n.choose ℓ = β.choose ℓ * n.choose β := by
  have h1 := Nat.choose_mul (n := n) hℓβ
  rw [Nat.mul_comm ((n - ℓ).choose (β - ℓ)), ← h1, Nat.mul_comm]

/-- **BM '25 Lemma 22 (Exact Identity on `T_β^+`):**
For every vertex subset `A ⊆ Fin n` with `2 ≤ A.card` and `β ≤ n`, the exact probability that
`K_A` accepts `G ~ T_β^+` equals `C(n - |A|, β - |A|) / C(n, β) = C(β, |A|) / C(n, |A|)` when
`|A| ≤ β`, and `0` when `β < |A|`. -/
theorem bm25_lemma22_randomCliqueProb_cliqueIndicator_eq {n β : Nat} (hβn : β ≤ n)
    {A : Finset (Fin n)} (hA : 2 ≤ A.card) :
    randomCliqueProb n β (fun G => cliqueIndicator A G = true) =
      (β.choose A.card : ℝ) / (n.choose A.card : ℝ) := by
  classical
  unfold randomCliqueProb
  dsimp only
  have hcard_filt_eq :
      (@Finset.filter _ (fun S => cliqueIndicator A (cliqueGraph S) = true)
        (Classical.decPred _) (kSubsets n β)).card =
      ((kSubsets n β).filter fun S => A ⊆ S).card := by
    refine Finset.card_bij (fun S _ => S) ?_ ?_ ?_
    · intro S hS
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hS
      exact Finset.mem_filter.mpr ⟨hS.1, (cliqueIndicator_cliqueGraph_iff hA).mp hS.2⟩
    · intro _ _ _ _ h; exact h
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSk, hAS⟩
      refine ⟨S, ?_, rfl⟩
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨hSk, (cliqueIndicator_cliqueGraph_iff hA).mpr hAS⟩
  rw [show (((@Finset.filter _ (fun S => cliqueIndicator A (cliqueGraph S) = true)
      (Classical.decPred _) (kSubsets n β)).card : ℝ)) =
      (((kSubsets n β).filter fun S => A ⊆ S).card : ℝ) by exact_mod_cast hcard_filt_eq]
  by_cases hAβ : A.card ≤ β
  · have hcard_filt : ((kSubsets n β).filter fun S => A ⊆ S).card =
        (n - A.card).choose (β - A.card) := by
      have hbij : ((kSubsets n β).filter fun S => A ⊆ S).card =
          ((Finset.univ \ A).powersetCard (β - A.card)).card := by
        refine Finset.card_bij (fun S _ => S \ A) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSk, hAS⟩
          rcases Finset.mem_powersetCard.mp hSk with ⟨_, hScard⟩
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_sdiff.mp hx with ⟨_, hxA⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxA⟩
          · rw [Finset.card_sdiff_of_subset hAS, hScard]
        · intro S₁ hS₁ S₂ hS₂ heq
          have h1 := (Finset.mem_filter.mp hS₁).2
          have h2 := (Finset.mem_filter.mp hS₂).2
          rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
        · intro T hT
          rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
          have hdisj : Disjoint T A := by
            rw [Finset.disjoint_left]
            intro x hxT hxA
            exact (Finset.mem_sdiff.mp (hTsub hxT)).2 hxA
          refine ⟨T ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
          · exact Finset.union_sdiff_cancel_right hdisj
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
        Finset.card_univ, Fintype.card_fin]
    rw [hcard_filt]
    have hpos1 : (0 : ℝ) < (n.choose β : ℝ) := by exact_mod_cast Nat.choose_pos hβn
    have hpos2 : (0 : ℝ) < (n.choose A.card : ℝ) := by
      exact_mod_cast Nat.choose_pos (le_trans hAβ hβn)
    rw [div_eq_div_iff (ne_of_gt hpos1) (ne_of_gt hpos2)]
    exact_mod_cast choose_sub_mul_choose_eq hAβ hβn
  · have hlt : β < A.card := lt_of_not_ge hAβ
    have hemp : ((kSubsets n β).filter fun S => A ⊆ S) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hSk hAS
      have hScard : S.card = β := (Finset.mem_powersetCard.mp hSk).2
      have hle : A.card ≤ S.card := Finset.card_le_card hAS
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div, Nat.choose_eq_zero_of_lt hlt,
      Nat.cast_zero, zero_div]

/-- **BM '25 Lemma 22 (Repaired Non-Strict Upper Bound on `T_β^+`):**
For every `A ⊆ Fin n` with `2 ≤ A.card`, `1 ≤ n`, and `β ≤ n`,
`randomCliqueProb n β (K_A = 1) ≤ (β / n) ^ |A|` (valid including at `β = n`). -/
theorem bm25_lemma22_randomCliqueProb_cliqueIndicator_le {n β : Nat} (hn : 1 ≤ n) (hβn : β ≤ n)
    {A : Finset (Fin n)} (hA : 2 ≤ A.card) :
    randomCliqueProb n β (fun G => cliqueIndicator A G = true) ≤
      ((β : ℝ) / (n : ℝ)) ^ A.card := by
  rw [bm25_lemma22_randomCliqueProb_cliqueIndicator_eq hβn hA]
  by_cases hAn : A.card ≤ n
  · have hpos_ch : (0 : ℝ) < (n.choose A.card : ℝ) := by exact_mod_cast Nat.choose_pos hAn
    have hpos_n : (0 : ℝ) < (n : ℝ) ^ A.card := by positivity
    rw [div_pow, div_le_div_iff₀ hpos_ch hpos_n]
    have hfac_pos : (0 : ℝ) < (A.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos A.card
    have hdesc : (β.descFactorial A.card : ℝ) * (n : ℝ) ^ A.card ≤
        (n.descFactorial A.card : ℝ) * (β : ℝ) ^ A.card := by
      exact_mod_cast descFactorial_mul_pow_le hβn A.card
    have hβ_eq : (β.descFactorial A.card : ℝ) = (A.card.factorial : ℝ) * (β.choose A.card : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose β A.card
    have hn_eq : (n.descFactorial A.card : ℝ) = (A.card.factorial : ℝ) * (n.choose A.card : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n A.card
    rw [hβ_eq, hn_eq] at hdesc
    nlinarith
  · have hlt : n < A.card := lt_of_not_ge hAn
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, div_zero]
    positivity

/-- Exact refutation of BM '25's printed Lemma 22 binomial typo (`C(n - β, β - ℓ) / C(n, β)`):
at `n = 6, β = 4, ℓ = 2`, the printed formula equals `1/15`, whereas the true hit probability
equals `C(4, 2) / C(6, 2) = 2/5`. -/
theorem bm25_lemma22_printed_typo_refutation :
    (((6 - 4).choose (4 - 2) : ℝ) / ((6).choose 4 : ℝ)) = 1 / 15 ∧
    (((4).choose 2 : ℝ) / ((6).choose 2 : ℝ)) = 2 / 5 ∧
    (((6 - 4).choose (4 - 2) : ℝ) / ((6).choose 4 : ℝ)) ≠ (((4).choose 2 : ℝ) / ((6).choose 2 : ℝ)) := by
  norm_num [Nat.choose]

/-- Erdős–Rényi negative-distribution edge parameter `p(n, α) = n ^ (-2 / (α - 1))`. -/
noncomputable def erNegParam (n α : Nat) : ℝ :=
  (n : ℝ) ^ (-(2 : ℝ) / ((α : ℝ) - 1))

/-- `erNegParam n α ∈ (0, 1]` whenever `1 ≤ n` and `2 ≤ α`. -/
theorem erNegParam_bounds {n α : Nat} (hn : 1 ≤ n) (hα : 2 ≤ α) :
    0 < erNegParam n α ∧ erNegParam n α ≤ 1 := by
  unfold erNegParam
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα_pos : (0 : ℝ) < (α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  refine ⟨Real.rpow_pos_of_pos hn_pos _, ?_⟩
  exact Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hα_pos))

/-- General distributional clique distinguishing predicate `D(G(n, p), T_β^+)` (BM '25 Def 2):
accepts `T_β^+` with probability `≥ 2/3` and rejects `G(n, p)` with probability `≥ 2/3`. -/
def SolvesDistCliqueAt (n : Nat) (p : ℝ) (β : Nat) (C : MonotoneCircuit (n * n)) : Prop :=
  (2 : ℝ) / 3 ≤ randomCliqueProb n β (fun G => C.eval (graphToAssign G) = true) ∧
  (2 : ℝ) / 3 ≤ erProb n p (fun G => C.eval (graphToAssign G) = false)

/-- Canonical distributional clique distinguishing problem `D(T_α^-, T_β^+)` at
`p = n ^ (-2 / (α - 1))`. -/
def SolvesDistClique (n α β : Nat) (C : MonotoneCircuit (n * n)) : Prop :=
  SolvesDistCliqueAt n (erNegParam n α) β C

/-- Worst-case promise clique-approximation problem `GAP_{α,β}(n)` (BM '25 Definition 1):
rejects every graph without an `α`-clique and accepts every graph containing a `β`-clique. -/
def SolvesGapClique (n α β : Nat) (C : MonotoneCircuit (n * n)) : Prop :=
  (∀ G : UGraph n, kCliqueBool n α G = false → C.eval (graphToAssign G) = false) ∧
  (∀ G : UGraph n, kCliqueBool n β G = true → C.eval (graphToAssign G) = true)

/-- Exact distinguishing gap of `SolvesDistCliqueAt`: acceptance on `T_β^+` minus acceptance on
`G(n, p)` is at least `1/3` (correcting the `2/3` misstatement in Definition 17). -/
theorem solvesDistCliqueAt_advantage {n β : Nat} {p : ℝ} {C : MonotoneCircuit (n * n)}
    (hsol : SolvesDistCliqueAt n p β C) :
    (1 : ℝ) / 3 ≤
      randomCliqueProb n β (fun G => C.eval (graphToAssign G) = true) -
      erProb n p (fun G => C.eval (graphToAssign G) = true) := by
  have hneg : erProb n p (fun G => C.eval (graphToAssign G) = false) =
      1 - erProb n p (fun G => C.eval (graphToAssign G) = true) := by
    have heq : (fun G : UGraph n => C.eval (graphToAssign G) = false) =
        (fun G : UGraph n => ¬ (C.eval (graphToAssign G) = true)) := by
      funext G; simp
    rw [heq]
    exact bernoulliProb_not p _
  linarith [hsol.1, hsol.2]

/-- Exact `α`-clique union-bound ceiling on `G(n, n ^ (-2 / (α - 1)))`:
`erProb n (erNegParam n α) (kCliqueBool n α = true) ≤ 1 / α!`. -/
theorem erProb_alpha_clique_le_inv_factorial {n α : Nat} (hn : 1 ≤ n) (hα : 2 ≤ α) :
    erProb n (erNegParam n α) (fun G => kCliqueBool n α G = true) ≤
      (1 : ℝ) / (α.factorial : ℝ) := by
  have hb := erNegParam_bounds hn hα
  have hmk := erProb_kClique_le_expect n α (le_of_lt hb.1) hb.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hα_sub : (0 : ℝ) < (α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    linarith
  have hpow : (erNegParam n α) ^ (α.choose 2) = ((n : ℝ) ^ α)⁻¹ := by
    unfold erNegParam
    rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (le_of_lt hn_pos)]
    have hch : (α.choose 2 : ℝ) = (α : ℝ) * ((α : ℝ) - 1) / 2 := by
      have h2 := Nat.choose_two_right α
      have hmul : 2 * α.choose 2 = α * (α - 1) := by
        rw [h2]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self α).two_dvd
      have hmulR : (2 : ℝ) * (α.choose 2 : ℝ) = (α : ℝ) * ((α : ℝ) - 1) := by
        have h1 : 1 ≤ α := by omega
        have hc : ((α - 1 : Nat) : ℝ) = (α : ℝ) - 1 := by rw [Nat.cast_sub h1]; simp
        rw [← hc]; exact_mod_cast hmul
      linarith
    have hexp : -(2 : ℝ) / ((α : ℝ) - 1) * (α.choose 2 : ℝ) = -(α : ℝ) := by
      rw [hch]; field_simp [ne_of_gt hα_sub]
    rw [hexp, Real.rpow_neg (le_of_lt hn_pos), Real.rpow_natCast]
  have hch_le : (n.choose α : ℝ) ≤ (n : ℝ) ^ α / (α.factorial : ℝ) := by
    have hfac_pos : (0 : ℝ) < (α.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos α
    rw [le_div_iff₀ hfac_pos]
    have hnat : n.choose α * α.factorial ≤ n ^ α := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n α
    exact_mod_cast hnat
  calc erProb n (erNegParam n α) (fun G => kCliqueBool n α G = true)
      ≤ (n.choose α : ℝ) * (erNegParam n α) ^ (α.choose 2) := hmk
    _ = (n.choose α : ℝ) * ((n : ℝ) ^ α)⁻¹ := by rw [hpow]
    _ ≤ ((n : ℝ) ^ α / (α.factorial : ℝ)) * ((n : ℝ) ^ α)⁻¹ :=
        mul_le_mul_of_nonneg_right hch_le (by positivity)
    _ = (1 : ℝ) / (α.factorial : ℝ) := by
        have hnpow : (n : ℝ) ^ α ≠ 0 := pow_ne_zero α (ne_of_gt hn_pos)
        field_simp [hnpow]

/-- **Reduction from `GAP_{α,β}(n)` to `D(T_α^-, T_β^+)` (BM '25 Section 1.1):**
For every `4 ≤ α` and `β ≤ n` (`1 ≤ n`), every monotone circuit solving `GAP_{α,β}(n)` solves
`D(T_α^-, T_β^+)` (since `1 / α! ≤ 1 / 24 < 1 / 3`). -/
theorem solvesGapClique_implies_solvesDistClique {n α β : Nat} (hn : 1 ≤ n) (hα : 4 ≤ α)
    (hβn : β ≤ n) {C : MonotoneCircuit (n * n)} (hgap : SolvesGapClique n α β C) :
    SolvesDistClique n α β C := by
  have hb := erNegParam_bounds hn (by omega : 2 ≤ α)
  constructor
  · have h1 : randomCliqueProb n β (fun G => C.eval (graphToAssign G) = true) = 1 := by
      have hall : ∀ S ∈ kSubsets n β, C.eval (graphToAssign (cliqueGraph S)) = true := by
        intro S hS
        apply hgap.2
        rw [kCliqueBool, decide_eq_true_eq]
        exact ⟨S, (Finset.mem_powersetCard.mp hS).2, fun e he => by
          simp [cliqueGraph, edgesToGraph, he]⟩
      have hpos : (0 : ℝ) < (n.choose β : ℝ) := by exact_mod_cast Nat.choose_pos hβn
      classical
      unfold randomCliqueProb
      dsimp only
      have hcard_eq :
          (@Finset.filter _ (fun S => C.eval (graphToAssign (cliqueGraph S)) = true)
            (Classical.decPred _) (kSubsets n β)).card = n.choose β := by
        rw [← card_kSubsets n β]
        refine Finset.card_bij (fun S _ => S)
          (fun S hS => by rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hS; exact hS.1)
          (fun _ _ _ _ h => h)
          (fun S hS => ⟨S, by rw [@Finset.mem_filter _ _ (Classical.decPred _)]; exact ⟨hS, hall S hS⟩, rfl⟩)
      rw [hcard_eq, div_self (ne_of_gt hpos)]
    linarith
  · have hle_clq : erProb n (erNegParam n α) (fun G => C.eval (graphToAssign G) = true) ≤
        erProb n (erNegParam n α) (fun G => kCliqueBool n α G = true) := by
      refine bernoulliProb_mono (le_of_lt hb.1) hb.2 fun G hC => ?_
      by_contra hno
      have hfl : kCliqueBool n α G = false := Bool.eq_false_iff.mpr hno
      have hCf := hgap.1 G hfl
      rw [hC] at hCf
      cases hCf
    have hfac24 : (24 : ℝ) ≤ (α.factorial : ℝ) := by
      have hnat : Nat.factorial 4 ≤ α.factorial := Nat.factorial_le hα
      have h24 : Nat.factorial 4 = 24 := by decide
      rw [h24] at hnat
      exact_mod_cast hnat
    have hinv : (1 : ℝ) / (α.factorial : ℝ) ≤ 1 / 24 :=
      one_div_le_one_div_of_le (by norm_num) hfac24
    have htrue_le : erProb n (erNegParam n α) (fun G => C.eval (graphToAssign G) = true) ≤ 1 / 3 :=
      le_trans hle_clq (le_trans (erProb_alpha_clique_le_inv_factorial hn (by omega))
        (by linarith))
    have hneg : erProb n (erNegParam n α) (fun G => C.eval (graphToAssign G) = false) =
        1 - erProb n (erNegParam n α) (fun G => C.eval (graphToAssign G) = true) := by
      have heq : (fun G : UGraph n => C.eval (graphToAssign G) = false) =
          (fun G : UGraph n => ¬ (C.eval (graphToAssign G) = true)) := by funext G; simp
      rw [heq]; exact bernoulliProb_not _ _
    linarith

/-- Sharpness witness for `α ≥ 4`: at `α = 2, n = 10`, the expected number of `2`-cliques (edges)
at `p = n^{-2}` is `C(10, 2) * (1/100) = 45/100 > 1/3`. -/
theorem alpha_two_union_bound_exceeds_one_third :
    (1 : ℝ) / 3 < ((Nat.choose 10 2 : Nat) : ℝ) * ((1 : ℝ) / 100) := by
  norm_num [Nat.choose]

/-! ## Section 2: `CliqueApprox`, Singleton-Core Collapse, Robust Closure, & Lemmas 23–25 -/

/-- Clique-indicator DNF approximator with explicit `.top` (`≡ 1`) variant so that any core of
size `≤ 1` collapses cleanly to constant `1` without breaking the `2 ≤ |A|` invariant. -/
inductive CliqueApprox (n : Nat) where
  | top : CliqueApprox n
  | family (sets : Finset (Finset (Fin n))) : CliqueApprox n
  deriving DecidableEq

/-- Evaluate a `CliqueApprox n` on a graph `G : UGraph n`. -/
def CliqueApprox.eval {n : Nat} : CliqueApprox n → UGraph n → Bool
  | .top, _ => true
  | .family A, G => decide (∃ S ∈ A, cliqueIndicator S G = true)

/-- Invariant asserting that every clique indicator in `.family A` has cardinality at least `2`. -/
def CliqueApprox.NoSmall {n : Nat} : CliqueApprox n → Prop
  | .top => True
  | .family A => ∀ S ∈ A, 2 ≤ S.card

/-- Invariant asserting that every clique indicator in `.family A` has cardinality at most `c`. -/
def CliqueApprox.CardBounded {n : Nat} (c : Nat) : CliqueApprox n → Prop
  | .top => True
  | .family A => ∀ S ∈ A, S.card ≤ c

/-- Layer-wise `(p, ε)`-closure: no uniform layer `A.filter (·.card = ℓ)` contains a non-trivial
(`≥ 2`-set) `(p, ε)`-robust clique sunflower. -/
def CliqueApprox.IsLayerClosed {n : Nat} (p ε : ℝ) : CliqueApprox n → Prop
  | .top => True
  | .family A =>
      ∀ (ℓ : Nat) (𝒮 : Finset (Finset (Fin n))),
        𝒮 ⊆ A.filter (fun S => S.card = ℓ) → 2 ≤ 𝒮.card →
        ¬ IsRobustCliqueSunflowerWithCore 𝒮 (familyCore 𝒮) p ε

/-- **BM '25 Fact 21 (Layer Cardinality Bound for Closed Approximators):**
In any `(p, ε)`-layer-closed family `A`, the number of sets of size `ℓ` (`1 ≤ ℓ`) is strictly
less than `RCB ℓ p ε`. -/
theorem bm25_fact21_layer_card_lt_rcb {n ℓ : Nat} (hℓ : 1 ≤ ℓ)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {A : Finset (Finset (Fin n))} (hcl : (CliqueApprox.family A).IsLayerClosed p ε) :
    (A.filter fun S => S.card = ℓ).card < RCB ℓ p ε := by
  by_contra hge
  push Not at hge
  have hrcb := (bm25_thm12_rcb_le_rb hℓ hp0 hp1 hε0 hε1).1
  have hunif : ∀ S ∈ A.filter (fun S => S.card = ℓ), S.card = ℓ :=
    fun S hS => (Finset.mem_filter.mp hS).2
  obtain ⟨𝒮, h𝒮sub, h𝒮2, hrob⟩ := hrcb n (A.filter fun S => S.card = ℓ) hunif hge
  exact hcl ℓ 𝒮 h𝒮sub h𝒮2 hrob

/-- Universe of candidate non-trivial cores of size `2 ≤ |S| ≤ 2 * c - 1`. -/
def coreUniverse (n c : Nat) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powerset.filter fun S => 2 ≤ S.card ∧ S.card ≤ 2 * c - 1

/-- Geometric sum bound in `Nat`: for `2 ≤ n` and any `m`, `∑ j < m, n ^ j < n ^ m` when `1 ≤ m`. -/
private theorem sum_pow_lt_pow {n : Nat} (hn : 2 ≤ n) (m : Nat) :
    (∑ j ∈ Finset.range m, n ^ j) ≤ n ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hpos : 1 ≤ n ^ k := Nat.pow_pos (by omega)
      have h2 : 2 * n ^ k ≤ n ^ k * n := by nlinarith
      omega

/-- Cardinality ceiling for `coreUniverse n c`: `1 + (coreUniverse n c).card ≤ n ^ (2 * c)` for
every `2 ≤ n` and `1 ≤ c`. -/
theorem card_coreUniverse_add_one_le {n c : Nat} (hn : 2 ≤ n) (hc : 1 ≤ c) :
    (coreUniverse n c).card + 1 ≤ n ^ (2 * c) := by
  have hpart : (coreUniverse n c).card =
      ∑ j ∈ Finset.Ico 2 (2 * c), ((coreUniverse n c).filter fun S => S.card = j).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := Finset.card) ?_
    intro S hS
    have hmem := (Finset.mem_filter.mp hS).2
    exact Finset.mem_Ico.mpr ⟨hmem.1, by omega⟩
  have hlayer : ∀ j ∈ Finset.Ico 2 (2 * c),
      ((coreUniverse n c).filter fun S => S.card = j).card ≤ n.choose j := by
    intro j _
    have hsub : ((coreUniverse n c).filter fun S => S.card = j) ⊆
        (Finset.univ : Finset (Fin n)).powersetCard j := by
      intro S hS
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, (Finset.mem_filter.mp hS).2⟩
    calc ((coreUniverse n c).filter fun S => S.card = j).card
        ≤ ((Finset.univ : Finset (Fin n)).powersetCard j).card := Finset.card_le_card hsub
      _ = n.choose j := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hch_le_pow : ∀ j : Nat, n.choose j ≤ n ^ j := by
    intro j
    calc n.choose j ≤ j.factorial * n.choose j :=
          Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
      _ = n.descFactorial j := (Nat.descFactorial_eq_factorial_mul_choose n j).symm
      _ ≤ n ^ j := Nat.descFactorial_le_pow n j
  have hsum_le : (coreUniverse n c).card + 1 ≤ ∑ j ∈ Finset.range (2 * c), n ^ j := by
    have h0mem : (0 : Nat) ∈ Finset.range (2 * c) := Finset.mem_range.mpr (by omega)
    have hsub : Finset.Ico 2 (2 * c) ⊆ (Finset.range (2 * c)).erase 0 := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hj.2⟩
    have hsum_ico : ∑ j ∈ Finset.Ico 2 (2 * c), n ^ j ≤
        ∑ j ∈ (Finset.range (2 * c)).erase 0, n ^ j :=
      Finset.sum_le_sum_of_subset hsub
    have hadd0 : n ^ 0 + ∑ j ∈ (Finset.range (2 * c)).erase 0, n ^ j =
        ∑ j ∈ Finset.range (2 * c), n ^ j :=
      Finset.add_sum_erase (Finset.range (2 * c)) (fun j => n ^ j) h0mem
    have hcore_le : (coreUniverse n c).card ≤ ∑ j ∈ Finset.Ico 2 (2 * c), n ^ j := by
      rw [hpart]
      exact Finset.sum_le_sum fun j hj => le_trans (hlayer j hj) (hch_le_pow j)
    rw [pow_zero] at hadd0
    omega
  have hpow_pos : 1 ≤ n ^ (2 * c) := Nat.pow_pos (by omega)
  have hgeo := sum_pow_lt_pow hn (2 * c)
  omega

/-- Single-step robust-closure witness predicate: there exists a uniform non-trivial `(p, ε)`-robust
clique sunflower `𝒮 ⊆ A` of cardinality `ℓ ≤ 2 * c`. -/
private abbrev HasRobustCliqueSunflowerIn {n : Nat} (c : Nat) (p ε : ℝ)
    (A : Finset (Finset (Fin n))) : Prop :=
  ∃ ℓ : Nat, ℓ ≤ 2 * c ∧ ∃ 𝒮 : Finset (Finset (Fin n)),
    𝒮 ⊆ A.filter (fun S => S.card = ℓ) ∧ 2 ≤ 𝒮.card ∧
    IsRobustCliqueSunflowerWithCore 𝒮 (familyCore 𝒮) p ε

/-- Well-founded recursive implementation of robust closure `cl_{p,ε}` with seen-core tracking `D`
and invariant `∀ C ∈ D, ∀ X ∈ A, ¬ (C ⊂ X)` (ensuring every core of size `2 ≤ |C| ≤ 2c - 1` is
plucked at most once, and any core of size `≤ 1` immediately collapses to `.top`). -/
noncomputable def robustCloseAux {n : Nat} (c : Nat) (p ε : ℝ)
    (A : Finset (Finset (Fin n))) (D : Finset (Finset (Fin n)))
    (hSmall : ∀ S ∈ A, 2 ≤ S.card) (hBound : ∀ S ∈ A, S.card ≤ 2 * c)
    (hInv : ∀ C ∈ D, ∀ X ∈ A, ¬ (C ⊂ X)) : CliqueApprox n := by
  classical
  exact
    if h : HasRobustCliqueSunflowerIn c p ε A then
      let ℓ := Classical.choose h
      let hℓ := Classical.choose_spec h
      let 𝒮 := Classical.choose hℓ.2
      let h𝒮 := Classical.choose_spec hℓ.2
      let C := familyCore 𝒮
      if hC1 : C.card ≤ 1 then
        .top
      else
        let A' : Finset (Finset (Fin n)) := insert C (A.filter fun X => ¬ (C ⊂ X))
        let D' : Finset (Finset (Fin n)) := insert C D
        have h𝒮ne : 𝒮.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2) h𝒮.2.1)
        let S₀ := Classical.choose h𝒮ne
        have hS₀𝒮 : S₀ ∈ 𝒮 := Classical.choose_spec h𝒮ne
        have hS₀A : S₀ ∈ A := (Finset.mem_filter.mp (h𝒮.1 hS₀𝒮)).1
        have hunif𝒮 : ∀ S ∈ 𝒮, S.card = ℓ := fun S hS => (Finset.mem_filter.mp (h𝒮.1 hS)).2
        have hCS₀ : C ⊂ S₀ := familyCore_ssubset_of_uniform h𝒮.2.1 hunif𝒮 hS₀𝒮
        have hC_card_lt : C.card < S₀.card := Finset.card_lt_card hCS₀
        have hC_univ : C ∈ coreUniverse n c := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ C), ?_, ?_⟩
          · omega
          · have hS₀b := hBound S₀ hS₀A; omega
        have hC_notD : C ∉ D := fun hCD => hInv C hCD S₀ hS₀A hCS₀
        have hSmall' : ∀ S ∈ A', 2 ≤ S.card := by
          intro S hS
          rcases Finset.mem_insert.mp hS with rfl | hSf
          · omega
          · exact hSmall S (Finset.mem_filter.mp hSf).1
        have hBound' : ∀ S ∈ A', S.card ≤ 2 * c := by
          intro S hS
          rcases Finset.mem_insert.mp hS with rfl | hSf
          · have hS₀b := hBound S₀ hS₀A; omega
          · exact hBound S (Finset.mem_filter.mp hSf).1
        have hInv' : ∀ K ∈ D', ∀ X ∈ A', ¬ (K ⊂ X) := by
          intro K hK X hX hKX
          rcases Finset.mem_insert.mp hK with rfl | hKD
          · rcases Finset.mem_insert.mp hX with rfl | hXf
            · exact lt_irrefl C hKX
            · exact (Finset.mem_filter.mp hXf).2 hKX
          · rcases Finset.mem_insert.mp hX with rfl | hXf
            · exact hInv K hKD S₀ hS₀A (lt_trans hKX hCS₀)
            · exact hInv K hKD X (Finset.mem_filter.mp hXf).1 hKX
        have hdec : (coreUniverse n c \ D').card < (coreUniverse n c \ D).card := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => ?_, fun heq => ?_⟩
          · rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxD'⟩
            exact Finset.mem_sdiff.mpr ⟨hxU, fun hxD => hxD' (Finset.mem_insert_of_mem hxD)⟩
          · have hmem : C ∈ coreUniverse n c \ D := Finset.mem_sdiff.mpr ⟨hC_univ, hC_notD⟩
            rw [← heq] at hmem
            exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self C D)
        robustCloseAux c p ε A' D' hSmall' hBound' hInv'
    else
      .family A
termination_by (coreUniverse n c \ D).card

/-- Master structural and error specification of `robustCloseAux` (combining Fact 21 closure,
zero positive error, and Lemma 25 negative error `≤ (|coreUniverse \ D| + 1) * ε`). -/
private theorem robustCloseAux_spec {n : Nat} (c : Nat) {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hε0 : 0 ≤ ε) (A D : Finset (Finset (Fin n)))
    (hSmall : ∀ S ∈ A, 2 ≤ S.card) (hBound : ∀ S ∈ A, S.card ≤ 2 * c)
    (hInv : ∀ C ∈ D, ∀ X ∈ A, ¬ (C ⊂ X)) :
    let R := robustCloseAux c p ε A D hSmall hBound hInv
    R.NoSmall ∧ R.CardBounded (2 * c) ∧ R.IsLayerClosed p ε ∧
    (∀ G : UGraph n, (CliqueApprox.family A).eval G = true → R.eval G = true) ∧
    erProb n p (fun G => R.eval G = true ∧ (CliqueApprox.family A).eval G = false) ≤
      (((coreUniverse n c \ D).card + 1 : Nat) : ℝ) * ε := by
  classical
  -- Strong induction on `m = (coreUniverse n c \ D).card`.
  suffices hgen : ∀ (m : Nat) (A D : Finset (Finset (Fin n)))
      (hSmall : ∀ S ∈ A, 2 ≤ S.card) (hBound : ∀ S ∈ A, S.card ≤ 2 * c)
      (hInv : ∀ C ∈ D, ∀ X ∈ A, ¬ (C ⊂ X)),
      (coreUniverse n c \ D).card = m →
      let R := robustCloseAux c p ε A D hSmall hBound hInv
      R.NoSmall ∧ R.CardBounded (2 * c) ∧ R.IsLayerClosed p ε ∧
      (∀ G : UGraph n, (CliqueApprox.family A).eval G = true → R.eval G = true) ∧
      erProb n p (fun G => R.eval G = true ∧ (CliqueApprox.family A).eval G = false) ≤
        ((m + 1 : Nat) : ℝ) * ε by
    exact hgen (coreUniverse n c \ D).card A D hSmall hBound hInv rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro A D hSmall hBound hInv hm
      rw [robustCloseAux]
      by_cases h : HasRobustCliqueSunflowerIn c p ε A
      · simp only [h, ↓reduceDIte]
        set ℓ := Classical.choose h
        have hℓ := Classical.choose_spec h
        set 𝒮 := Classical.choose hℓ.2
        have h𝒮 := Classical.choose_spec hℓ.2
        set C := familyCore 𝒮
        -- Single-step error on `G(n, p)` when replacing `𝒮` by `C`:
        have hstep_neg : erProb n p (fun G =>
            cliqueIndicator C G = true ∧ (CliqueApprox.family A).eval G = false) ≤ ε := by
          have himp : ∀ G : UGraph n,
              (cliqueIndicator C G = true ∧ (CliqueApprox.family A).eval G = false) →
              ∀ S ∈ 𝒮, ¬ containsEdges (cliqueEdges S) (graphUnion G (cliqueGraph C)) := by
            intro G ⟨hCG, hAf⟩ S hS hcont
            have hSA : S ∈ A := (Finset.mem_filter.mp (h𝒮.1 hS)).1
            have hCG' : containsEdges (cliqueEdges C) G := by
              simpa [cliqueIndicator] using hCG
            have hSG : containsEdges (cliqueEdges S) G := by
              intro e he
              have hu := hcont e he
              simp only [graphUnion, cliqueGraph, edgesToGraph, Bool.or_eq_true,
                decide_eq_true_eq] at hu
              rcases hu with hGe | heC
              · exact hGe
              · exact hCG' e heC
            have hAt : (CliqueApprox.family A).eval G = true := by
              simp only [CliqueApprox.eval, decide_eq_true_eq]
              exact ⟨S, hSA, by simpa [cliqueIndicator] using hSG⟩
            rw [hAt] at hAf; cases hAf
          have hrob := (isRobustCliqueSunflowerWithCore_iff_complement 𝒮 C p ε).mp h𝒮.2.2
          exact le_trans (bernoulliProb_mono hp0 hp1 himp) hrob
        split_ifs with hC1
        · change C.card ≤ 1 at hC1
          refine ⟨trivial, trivial, trivial, fun _ _ => rfl, ?_⟩
          have htop_eq : (fun G : UGraph n =>
              CliqueApprox.top.eval G = true ∧ (CliqueApprox.family A).eval G = false) =
              (fun G : UGraph n =>
                cliqueIndicator C G = true ∧ (CliqueApprox.family A).eval G = false) := by
            funext G
            simp [CliqueApprox.eval, cliqueIndicator_card_le_one hC1]
          rw [htop_eq]
          have h1le : (1 : ℝ) ≤ ((m + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
          calc erProb n p (fun G => cliqueIndicator C G = true ∧
                (CliqueApprox.family A).eval G = false)
              ≤ ε := hstep_neg
            _ = 1 * ε := (one_mul ε).symm
            _ ≤ ((m + 1 : Nat) : ℝ) * ε := mul_le_mul_of_nonneg_right h1le hε0
        · change ¬ C.card ≤ 1 at hC1
          set A' : Finset (Finset (Fin n)) := insert C (A.filter fun X => ¬ (C ⊂ X))
          set D' : Finset (Finset (Fin n)) := insert C D
          have h𝒮ne : 𝒮.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2) h𝒮.2.1)
          let S₀ := Classical.choose h𝒮ne
          have hS₀𝒮 : S₀ ∈ 𝒮 := Classical.choose_spec h𝒮ne
          have hS₀A : S₀ ∈ A := (Finset.mem_filter.mp (h𝒮.1 hS₀𝒮)).1
          have hunif𝒮 : ∀ S ∈ 𝒮, S.card = ℓ := fun S hS => (Finset.mem_filter.mp (h𝒮.1 hS)).2
          have hCS₀ : C ⊂ S₀ := familyCore_ssubset_of_uniform h𝒮.2.1 hunif𝒮 hS₀𝒮
          have hC_card_lt : C.card < S₀.card := Finset.card_lt_card hCS₀
          have hC_univ : C ∈ coreUniverse n c := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ C), ?_, ?_⟩
            · omega
            · have hS₀b := hBound S₀ hS₀A; omega
          have hC_notD : C ∉ D := fun hCD => hInv C hCD S₀ hS₀A hCS₀
          have hSmall' : ∀ S ∈ A', 2 ≤ S.card := by
            intro S hS
            rcases Finset.mem_insert.mp hS with rfl | hSf
            · omega
            · exact hSmall S (Finset.mem_filter.mp hSf).1
          have hBound' : ∀ S ∈ A', S.card ≤ 2 * c := by
            intro S hS
            rcases Finset.mem_insert.mp hS with rfl | hSf
            · have hS₀b := hBound S₀ hS₀A; omega
            · exact hBound S (Finset.mem_filter.mp hSf).1
          have hInv' : ∀ K ∈ D', ∀ X ∈ A', ¬ (K ⊂ X) := by
            intro K hK X hX hKX
            rcases Finset.mem_insert.mp hK with rfl | hKD
            · rcases Finset.mem_insert.mp hX with rfl | hXf
              · exact lt_irrefl C hKX
              · exact (Finset.mem_filter.mp hXf).2 hKX
            · rcases Finset.mem_insert.mp hX with rfl | hXf
              · exact hInv K hKD S₀ hS₀A (lt_trans hKX hCS₀)
              · exact hInv K hKD X (Finset.mem_filter.mp hXf).1 hKX
          have hdec_lt : (coreUniverse n c \ D').card < m := by
            rw [← hm]
            refine Finset.card_lt_card ?_
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun x hx => ?_, fun heq => ?_⟩
            · rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxD'⟩
              exact Finset.mem_sdiff.mpr ⟨hxU, fun hxD => hxD' (Finset.mem_insert_of_mem hxD)⟩
            · have hmem : C ∈ coreUniverse n c \ D := Finset.mem_sdiff.mpr ⟨hC_univ, hC_notD⟩
              rw [← heq] at hmem
              exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_insert_self C D)
          have hrec := ih (coreUniverse n c \ D').card hdec_lt A' D' hSmall' hBound' hInv' rfl
          set R := robustCloseAux c p ε A' D' hSmall' hBound' hInv'
          -- Single-step monotonicity `A ≤ A'`:
          have hstep_pos : ∀ G : UGraph n,
              (CliqueApprox.family A).eval G = true → (CliqueApprox.family A').eval G = true := by
            intro G hAG
            simp only [CliqueApprox.eval, decide_eq_true_eq] at hAG ⊢
            rcases hAG with ⟨X, hXA, hXG⟩
            by_cases hCX : C ⊂ X
            · exact ⟨C, Finset.mem_insert_self _ _, cliqueIndicator_antimono hCX.subset G hXG⟩
            · exact ⟨X, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hXA, hCX⟩), hXG⟩
          -- Single-step negative error `A' = 1 ∧ A = 0 → K_C = 1 ∧ A = 0`:
          have hstep_A'_neg : ∀ G : UGraph n,
              ((CliqueApprox.family A').eval G = true ∧ (CliqueApprox.family A).eval G = false) →
              (cliqueIndicator C G = true ∧ (CliqueApprox.family A).eval G = false) := by
            intro G ⟨hA't, hAf⟩
            refine ⟨?_, hAf⟩
            simp only [CliqueApprox.eval, decide_eq_true_eq] at hA't
            rcases hA't with ⟨X, hXA', hXG⟩
            rcases Finset.mem_insert.mp hXA' with rfl | hXf
            · exact hXG
            · exfalso
              have hXA : X ∈ A := (Finset.mem_filter.mp hXf).1
              have hAt : (CliqueApprox.family A).eval G = true := by
                simp only [CliqueApprox.eval, decide_eq_true_eq]; exact ⟨X, hXA, hXG⟩
              rw [hAt] at hAf; cases hAf
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun G hAG => hrec.2.2.2.1 G (hstep_pos G hAG), ?_⟩
          -- Union bound over recursive error + current step error:
          have hsplit : ∀ G : UGraph n,
              (R.eval G = true ∧ (CliqueApprox.family A).eval G = false) →
              (R.eval G = true ∧ (CliqueApprox.family A').eval G = false) ∨
              ((CliqueApprox.family A').eval G = true ∧ (CliqueApprox.family A).eval G = false) := by
            intro G ⟨hRt, hAf⟩
            cases hA' : (CliqueApprox.family A').eval G
            · exact Or.inl ⟨hRt, rfl⟩
            · exact Or.inr ⟨rfl, hAf⟩
          have hle_m : ((coreUniverse n c \ D').card + 1 : Nat) ≤ m := by omega
          calc erProb n p (fun G => R.eval G = true ∧ (CliqueApprox.family A).eval G = false)
              ≤ erProb n p (fun G =>
                  (R.eval G = true ∧ (CliqueApprox.family A').eval G = false) ∨
                  ((CliqueApprox.family A').eval G = true ∧
                    (CliqueApprox.family A).eval G = false)) :=
                bernoulliProb_mono hp0 hp1 hsplit
            _ ≤ erProb n p (fun G => R.eval G = true ∧ (CliqueApprox.family A').eval G = false) +
                erProb n p (fun G => (CliqueApprox.family A').eval G = true ∧
                  (CliqueApprox.family A).eval G = false) :=
                bernoulliProb_or_le hp0 hp1 _ _
            _ ≤ (((coreUniverse n c \ D').card + 1 : Nat) : ℝ) * ε + ε := by
                have hcur : erProb n p (fun G => (CliqueApprox.family A').eval G = true ∧
                    (CliqueApprox.family A).eval G = false) ≤ ε :=
                  le_trans (bernoulliProb_mono hp0 hp1 hstep_A'_neg) hstep_neg
                exact add_le_add hrec.2.2.2.2 hcur
            _ ≤ (m : ℝ) * ε + ε := by
                have hmR : (((coreUniverse n c \ D').card + 1 : Nat) : ℝ) ≤ (m : ℝ) := by
                  exact_mod_cast hle_m
                nlinarith
            _ = ((m + 1 : Nat) : ℝ) * ε := by push_cast; ring
      · simp only [h, ↓reduceDIte]
        refine ⟨hSmall, hBound, ?_, fun _ hA => hA, ?_⟩
        · intro ℓ 𝒮 h𝒮sub h𝒮2 hrob
          apply h
          by_cases hℓle : ℓ ≤ 2 * c
          · exact ⟨ℓ, hℓle, 𝒮, h𝒮sub, h𝒮2, hrob⟩
          · obtain ⟨S₀, hS₀⟩ := Finset.card_pos.mp (by omega : 0 < 𝒮.card)
            have hmem := Finset.mem_filter.mp (h𝒮sub hS₀)
            have hb := hBound S₀ hmem.1
            omega
        · have hzero : (fun G : UGraph n =>
              (CliqueApprox.family A).eval G = true ∧ (CliqueApprox.family A).eval G = false) =
              fun _ => False := by
            funext G; simp
          rw [hzero, erProb, bernoulliProb_false]
          positivity

/-- Robust closure `cl_{p,ε}` on a `CliqueApprox n` satisfying `NoSmall` and `CardBounded (2 * c)`. -/
noncomputable def robustClose {n : Nat} (c : Nat) (p ε : ℝ) (A : CliqueApprox n)
    (hSmall : A.NoSmall) (hBound : A.CardBounded (2 * c)) : CliqueApprox n :=
  match A with
  | .top => .top
  | .family F => robustCloseAux c p ε F ∅ hSmall hBound (fun _ hC => False.elim (Finset.notMem_empty _ hC))

/-- **BM '25 Lemma 25 (Robust Closure Specification):**
For `2 ≤ n`, `1 ≤ c`, `p ∈ [0, 1]`, and `0 ≤ ε`, `robustClose c p ε A` produces a `NoSmall`,
`CardBounded (2 * c)`, `(p, ε)`-layer-closed approximator with zero positive error on every graph
and negative error at most `ε * n ^ (2 * c)` on `G(n, p)`. -/
theorem bm25_lemma25_robustClose_spec {n c : Nat} (hn : 2 ≤ n) (hc : 1 ≤ c)
    {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 ≤ ε)
    (A : CliqueApprox n) (hSmall : A.NoSmall) (hBound : A.CardBounded (2 * c)) :
    let R := robustClose c p ε A hSmall hBound
    R.NoSmall ∧ R.CardBounded (2 * c) ∧ R.IsLayerClosed p ε ∧
    (∀ G : UGraph n, A.eval G = true → R.eval G = true) ∧
    erProb n p (fun G => R.eval G = true ∧ A.eval G = false) ≤ (n : ℝ) ^ (2 * c) * ε := by
  cases A with
  | top =>
      refine ⟨trivial, trivial, trivial, fun _ h => h, ?_⟩
      have hzero : (fun G : UGraph n =>
          CliqueApprox.top.eval G = true ∧ CliqueApprox.top.eval G = false) = fun _ => False := by
        funext G; simp [CliqueApprox.eval]
      simp only [robustClose, hzero, erProb, bernoulliProb_false]
      positivity
  | family F =>
      have hspec := robustCloseAux_spec c hp0 hp1 hε0 F ∅ hSmall hBound
        (fun _ hC => False.elim (Finset.notMem_empty _ hC))
      refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, ?_⟩
      have hcard_le : ((coreUniverse n c \ ∅).card + 1 : ℝ) ≤ (n : ℝ) ^ (2 * c) := by
        rw [Finset.sdiff_empty]
        exact_mod_cast card_coreUniverse_add_one_le hn hc
      calc erProb n p (fun G => (robustClose c p ε (.family F) hSmall hBound).eval G = true ∧
              (CliqueApprox.family F).eval G = false)
          ≤ (((coreUniverse n c \ ∅).card + 1 : Nat) : ℝ) * ε := hspec.2.2.2.2
        _ ≤ (n : ℝ) ^ (2 * c) * ε := by
            have hcast : (((coreUniverse n c \ ∅).card + 1 : Nat) : ℝ) =
                ((coreUniverse n c \ ∅).card : ℝ) + 1 := by push_cast; ring
            rw [hcast]
            exact mul_le_mul_of_nonneg_right hcard_le hε0

/-- Trimming operator `trim_c` discarding every clique indicator of size strictly exceeding `c`. -/
def trimApprox {n : Nat} (c : Nat) : CliqueApprox n → CliqueApprox n
  | .top => .top
  | .family A => .family (A.filter fun S => S.card ≤ c)

/-- `trimApprox c` preserves `NoSmall`, enforces `CardBounded c`, preserves `IsLayerClosed p ε`,
and introduces zero negative error on every graph `G`. -/
theorem trimApprox_invariants {n : Nat} (c : Nat) (p ε : ℝ) {A : CliqueApprox n}
    (hSmall : A.NoSmall) (hcl : A.IsLayerClosed p ε) :
    (trimApprox c A).NoSmall ∧
    (trimApprox c A).CardBounded c ∧
    (trimApprox c A).IsLayerClosed p ε ∧
    (∀ G : UGraph n, (trimApprox c A).eval G = true → A.eval G = true) := by
  cases A with
  | top => exact ⟨trivial, trivial, trivial, fun _ h => h⟩
  | family F =>
      refine ⟨fun S hS => hSmall S (Finset.mem_filter.mp hS).1,
        fun S hS => (Finset.mem_filter.mp hS).2, ?_, ?_⟩
      · intro ℓ 𝒮 h𝒮sub h𝒮2 hrob
        have hsub' : 𝒮 ⊆ F.filter (fun S => S.card = ℓ) := by
          intro S hS
          rcases Finset.mem_filter.mp (h𝒮sub hS) with ⟨hSFc, hScard⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hSFc).1, hScard⟩
        exact hcl ℓ 𝒮 hsub' h𝒮2 hrob
      · intro G hG
        simp only [trimApprox, CliqueApprox.eval, decide_eq_true_eq] at hG ⊢
        rcases hG with ⟨S, hS, hSG⟩
        exact ⟨S, (Finset.mem_filter.mp hS).1, hSG⟩

/-- **BM '25 Lemma 24 (Positive Trimming Error Bound, Summed over `ℓ = c + 1 .. 2c`):**
For any `NoSmall`, `CardBounded (2 * c)`, `(p, ε)`-layer-closed approximator `A` (`1 ≤ n`,
`β ≤ n`, `p, ε ∈ (0, 1]`), the positive error on `T_β^+` introduced by `trimApprox c` is at most
`∑ ℓ ∈ Icc (c + 1) (2 * c), (β / n) ^ ℓ * RCB ℓ p ε`. -/
theorem bm25_lemma24_trim_pos_error {n c β : Nat} (hn : 1 ≤ n) (hc : 1 ≤ c) (hβn : β ≤ n)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {A : CliqueApprox n} (hSmall : A.NoSmall) (hBound : A.CardBounded (2 * c))
    (hcl : A.IsLayerClosed p ε) :
    randomCliqueProb n β (fun G => A.eval G = true ∧ (trimApprox c A).eval G = false) ≤
      ∑ ℓ ∈ Finset.Icc (c + 1) (2 * c), ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ) := by
  cases A with
  | top =>
      have hzero : (fun G : UGraph n =>
          CliqueApprox.top.eval G = true ∧ (trimApprox c .top).eval G = false) = fun _ => False := by
        funext G; simp [trimApprox, CliqueApprox.eval]
      rw [hzero, randomCliqueProb_false]
      exact Finset.sum_nonneg fun ℓ _ => by positivity
  | family F =>
      let dropped : Finset (Finset (Fin n)) := F.filter fun S => c < S.card
      have himp : ∀ G : UGraph n,
          ((CliqueApprox.family F).eval G = true ∧ (trimApprox c (.family F)).eval G = false) →
          ∃ S ∈ dropped, cliqueIndicator S G = true := by
        intro G ⟨hFt, hTf⟩
        simp only [CliqueApprox.eval, decide_eq_true_eq] at hFt
        rcases hFt with ⟨S, hSF, hSG⟩
        by_cases hle : S.card ≤ c
        · exfalso
          have hTt : (trimApprox c (.family F)).eval G = true := by
            simp only [trimApprox, CliqueApprox.eval, decide_eq_true_eq]
            exact ⟨S, Finset.mem_filter.mpr ⟨hSF, hle⟩, hSG⟩
          rw [hTt] at hTf; cases hTf
        · exact ⟨S, Finset.mem_filter.mpr ⟨hSF, lt_of_not_ge hle⟩, hSG⟩
      have hsub_layer : ∀ ℓ ∈ Finset.Icc (c + 1) (2 * c),
          (dropped.filter fun S => S.card = ℓ) = (F.filter fun S => S.card = ℓ) := by
        intro ℓ hℓ
        have hℓc : c < ℓ := by have := (Finset.mem_Icc.mp hℓ).1; omega
        ext S
        simp only [dropped, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hSF, _⟩, rfl⟩; exact ⟨hSF, rfl⟩
        · rintro ⟨hSF, rfl⟩; exact ⟨⟨hSF, hℓc⟩, rfl⟩
      have hsum_drop : ∑ S ∈ dropped, randomCliqueProb n β (fun G => cliqueIndicator S G = true) ≤
          ∑ ℓ ∈ Finset.Icc (c + 1) (2 * c), ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc (c + 1) (2 * c)) (g := Finset.card)
          (fun S hS => by
            rcases Finset.mem_filter.mp hS with ⟨hSF, hgt⟩
            exact Finset.mem_Icc.mpr ⟨by omega, hBound S hSF⟩)]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        rw [hsub_layer ℓ hℓ]
        have hℓ2 : 2 ≤ ℓ := by have := (Finset.mem_Icc.mp hℓ).1; omega
        have hterm : ∀ S ∈ F.filter (fun S => S.card = ℓ),
            randomCliqueProb n β (fun G => cliqueIndicator S G = true) ≤
              ((β : ℝ) / (n : ℝ)) ^ ℓ := by
          intro S hS
          have hScard : S.card = ℓ := (Finset.mem_filter.mp hS).2
          rw [← hScard]
          exact bm25_lemma22_randomCliqueProb_cliqueIndicator_le hn hβn (by omega)
        have hcnt : (F.filter fun S => S.card = ℓ).card ≤ RCB ℓ p ε :=
          le_of_lt (bm25_fact21_layer_card_lt_rcb (by omega) hp0 hp1 hε0 hε1 hcl)
        calc ∑ S ∈ F.filter (fun S => S.card = ℓ),
              randomCliqueProb n β (fun G => cliqueIndicator S G = true)
            ≤ ∑ _S ∈ F.filter (fun S => S.card = ℓ), ((β : ℝ) / (n : ℝ)) ^ ℓ :=
              Finset.sum_le_sum hterm
          _ = ((F.filter fun S => S.card = ℓ).card : ℝ) * ((β : ℝ) / (n : ℝ)) ^ ℓ := by
              simp [mul_comm]
          _ ≤ (RCB ℓ p ε : ℝ) * ((β : ℝ) / (n : ℝ)) ^ ℓ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (by positivity)
          _ = ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ) := mul_comm _ _
      exact le_trans (randomCliqueProb_mono n β himp)
        (le_trans (randomCliqueProb_exists_le n β dropped _) hsum_drop)

/-- **BM '25 Lemma 23 (Simple Approximator Advantage Bound):**
Every `NoSmall`, `CardBounded c`, `(p, ε)`-layer-closed approximator `A` (whether `.top` or
`.family F`) satisfies
`randomCliqueProb n β (A = 1) - erProb n p (A = 1) ≤ ∑ ℓ ∈ Icc 2 c, (β / n) ^ ℓ * RCB ℓ p ε`. -/
theorem bm25_lemma23_simple_advantage_le {n c β : Nat} (hn : 1 ≤ n) (hβn : β ≤ n)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {A : CliqueApprox n} (hSmall : A.NoSmall) (hBound : A.CardBounded c)
    (hcl : A.IsLayerClosed p ε) :
    randomCliqueProb n β (fun G => A.eval G = true) -
      erProb n p (fun G => A.eval G = true) ≤
      ∑ ℓ ∈ Finset.Icc 2 c, ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ) := by
  cases A with
  | top =>
      have h1 : randomCliqueProb n β (fun G => CliqueApprox.top.eval G = true) = 1 := by
        simpa [CliqueApprox.eval] using randomCliqueProb_true hβn
      have h2 : erProb n p (fun G => CliqueApprox.top.eval G = true) = 1 := by
        simpa [erProb, CliqueApprox.eval] using bernoulliProb_true (ι := UndirEdge n) p
      rw [h1, h2, sub_self]
      exact Finset.sum_nonneg fun ℓ _ => by positivity
  | family F =>
      have hneg_nn : 0 ≤ erProb n p (fun G => (CliqueApprox.family F).eval G = true) :=
        bernoulliProb_nonneg (le_of_lt hp0) hp1 _
      have hpos_le : randomCliqueProb n β (fun G => (CliqueApprox.family F).eval G = true) ≤
          ∑ ℓ ∈ Finset.Icc 2 c, ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ) := by
        have himp : ∀ G : UGraph n,
            (CliqueApprox.family F).eval G = true → ∃ S ∈ F, cliqueIndicator S G = true := by
          intro G hG; simpa [CliqueApprox.eval] using hG
        refine le_trans (randomCliqueProb_mono n β himp)
          (le_trans (randomCliqueProb_exists_le n β F _) ?_)
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 2 c) (g := Finset.card)
          (fun S hS => Finset.mem_Icc.mpr ⟨hSmall S hS, hBound S hS⟩)]
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
        have hterm : ∀ S ∈ F.filter (fun S => S.card = ℓ),
            randomCliqueProb n β (fun G => cliqueIndicator S G = true) ≤
              ((β : ℝ) / (n : ℝ)) ^ ℓ := by
          intro S hS
          have hScard : S.card = ℓ := (Finset.mem_filter.mp hS).2
          rw [← hScard]
          exact bm25_lemma22_randomCliqueProb_cliqueIndicator_le hn hβn (by omega)
        have hcnt : (F.filter fun S => S.card = ℓ).card ≤ RCB ℓ p ε :=
          le_of_lt (bm25_fact21_layer_card_lt_rcb (by omega) hp0 hp1 hε0 hε1 hcl)
        calc ∑ S ∈ F.filter (fun S => S.card = ℓ),
              randomCliqueProb n β (fun G => cliqueIndicator S G = true)
            ≤ ∑ _S ∈ F.filter (fun S => S.card = ℓ), ((β : ℝ) / (n : ℝ)) ^ ℓ :=
              Finset.sum_le_sum hterm
          _ = ((F.filter fun S => S.card = ℓ).card : ℝ) * ((β : ℝ) / (n : ℝ)) ^ ℓ := by
              simp [mul_comm]
          _ ≤ (RCB ℓ p ε : ℝ) * ((β : ℝ) / (n : ℝ)) ^ ℓ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (by positivity)
          _ = ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ) := mul_comm _ _
      linarith

/-! ## Section 3: Gate-by-Gate Approximation, Theorem 14, Theorem 3, & Corollary 5 -/

/-- Valid `P`-simple approximator bundling its invariants (`NoSmall`, `CardBounded c`,
`IsLayerClosed p ε`). -/
structure SimpleApprox (n c : Nat) (p ε : ℝ) where
  approx : CliqueApprox n
  noSmall : approx.NoSmall
  cardBounded : approx.CardBounded c
  isClosed : approx.IsLayerClosed p ε

/-- Constant-`false` simple approximator `.family ∅`. -/
def simpleBot (n c : Nat) (p ε : ℝ) : SimpleApprox n c p ε where
  approx := .family ∅
  noSmall := fun _ h => False.elim (Finset.notMem_empty _ h)
  cardBounded := fun _ h => False.elim (Finset.notMem_empty _ h)
  isClosed := fun _ 𝒮 hsub h2 _ => by
    have hcard : 𝒮.card ≤ 0 := le_trans (Finset.card_le_card hsub) (by simp)
    omega

/-- Constant-`true` simple approximator `.top`. -/
def simpleTop (n c : Nat) (p ε : ℝ) : SimpleApprox n c p ε where
  approx := .top
  noSmall := trivial
  cardBounded := trivial
  isClosed := trivial

/-- Single-edge leaf simple approximator `{{u, v}}` for `u ≠ v` and `2 ≤ c`. -/
def simpleEdge {n c : Nat} (hc : 2 ≤ c) (p ε : ℝ) (u v : Fin n) (huv : u ≠ v) :
    SimpleApprox n c p ε where
  approx := .family {{u, v}}
  noSmall := fun S hS => by
    rw [Finset.mem_singleton.mp hS, Finset.card_pair huv]
  cardBounded := fun S hS => by
    rw [Finset.mem_singleton.mp hS, Finset.card_pair huv]; exact hc
  isClosed := fun _ 𝒮 hsub h2 _ => by
    have hcard : 𝒮.card ≤ 1 := le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_filter_le _ _) (by simp))
    omega

/-- Exactness of `simpleEdge`: evaluates identically to `graphToAssign G (edgeVar n u v)`. -/
theorem simpleEdge_eval {n c : Nat} (hc : 2 ≤ c) (p ε : ℝ) {u v : Fin n} (huv : u ≠ v)
    (G : UGraph n) :
    (simpleEdge hc p ε u v huv).approx.eval G = G (mkUndirEdge u v huv) := by
  apply Bool.eq_iff_iff.mpr
  simp only [simpleEdge, CliqueApprox.eval, decide_eq_true_eq, Finset.mem_singleton, exists_eq_left]
  rw [cliqueIndicator, decide_eq_true_eq, containsEdges]
  constructor
  · intro h
    apply h (mkUndirEdge u v huv)
    rw [mem_cliqueEdges]
    unfold mkUndirEdge
    by_cases hlt : u < v <;> simp [hlt]
  · intro hG e he
    rw [mem_cliqueEdges] at he
    have he_eq : e = mkUndirEdge u v huv := by
      rcases Finset.mem_insert.mp he.1 with h1 | h1 <;>
      rcases Finset.mem_insert.mp he.2 with h2 | h2
      · exfalso; exact ne_of_lt e.property (h1.trans h2.symm)
      · rw [Finset.mem_singleton] at h2
        have hlt : u < v := by rw [← h1, ← h2]; exact e.property
        apply Subtype.ext
        unfold mkUndirEdge
        simp only [hlt, ↓reduceDIte]
        exact Prod.ext h1 h2
      · rw [Finset.mem_singleton] at h1
        have hlt : v < u := by rw [← h1, ← h2]; exact e.property
        have hng : ¬ u < v := not_lt.mpr (le_of_lt hlt)
        apply Subtype.ext
        unfold mkUndirEdge
        simp only [hng, ↓reduceDIte]
        exact Prod.ext h1 h2
      · rw [Finset.mem_singleton] at h1 h2
        exfalso; exact ne_of_lt e.property (h1.trans h2.symm)
    rw [he_eq]; exact hG

/-- Inner compression `τ(A) = trim_c(cl_{p,ε}(A))` producing a `SimpleApprox n c p ε`. -/
noncomputable def compressInner {n c : Nat} (p ε : ℝ) (A : CliqueApprox n)
    (hSmall : A.NoSmall) (hBound : A.CardBounded (2 * c))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 ≤ ε) : SimpleApprox n c p ε :=
  let R := robustClose c p ε A hSmall hBound
  have hR_spec : R.NoSmall ∧ R.IsLayerClosed p ε := by
    cases A with
    | top => exact ⟨trivial, trivial⟩
    | family F =>
        have hs := robustCloseAux_spec c hp0 hp1 hε0 F ∅ hSmall hBound
          (fun _ hC => False.elim (Finset.notMem_empty _ hC))
        exact ⟨hs.1, hs.2.2.1⟩
  have hT := trimApprox_invariants c p ε hR_spec.1 hR_spec.2
  ⟨trimApprox c R, hT.1, hT.2.1, hT.2.2.1⟩

/-- Compressed `OR` gate `P^∨(A, B) = τ(A ∪ B)`. -/
noncomputable def compressOr {n c : Nat} {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 ≤ ε)
    (A B : SimpleApprox n c p ε) : SimpleApprox n c p ε :=
  match A.approx, B.approx, A.noSmall, A.cardBounded, B.noSmall, B.cardBounded with
  | .top, _, _, _, _, _ => simpleTop n c p ε
  | _, .top, _, _, _, _ => simpleTop n c p ε
  | .family F₁, .family F₂, hS1, hB1, hS2, hB2 =>
      let U : CliqueApprox n := .family (F₁ ∪ F₂)
      have hSU : U.NoSmall := fun S hS => by
        rcases Finset.mem_union.mp hS with h | h
        · exact hS1 S h
        · exact hS2 S h
      have hBU : U.CardBounded (2 * c) := fun S hS => by
        rcases Finset.mem_union.mp hS with h | h
        · exact le_trans (hB1 S h) (by omega)
        · exact le_trans (hB2 S h) (by omega)
      compressInner p ε U hSU hBU hp0 hp1 hε0

/-- Compressed `AND` gate `P^∧(A, B) = τ({X ∪ Y | X ∈ A, Y ∈ B})`. -/
noncomputable def compressAnd {n c : Nat} {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε0 : 0 ≤ ε)
    (A B : SimpleApprox n c p ε) : SimpleApprox n c p ε :=
  match A.approx, B.approx, A.noSmall, A.cardBounded, B.noSmall, B.cardBounded with
  | .top, _, _, _, _, _ => B
  | _, .top, _, _, _, _ => A
  | .family F₁, .family F₂, hS1, hB1, hS2, hB2 =>
      let P : CliqueApprox n := .family ((F₁ ×ˢ F₂).image fun q => q.1 ∪ q.2)
      have hSP : P.NoSmall := fun S hS => by
        rcases Finset.mem_image.mp hS with ⟨⟨X, Y⟩, hXY, rfl⟩
        have hX := hS1 X (Finset.mem_product.mp hXY).1
        exact le_trans hX (Finset.card_le_card Finset.subset_union_left)
      have hBP : P.CardBounded (2 * c) := fun S hS => by
        rcases Finset.mem_image.mp hS with ⟨⟨X, Y⟩, hXY, rfl⟩
        have hX := hB1 X (Finset.mem_product.mp hXY).1
        have hY := hB2 Y (Finset.mem_product.mp hXY).2
        have hu := Finset.card_union_le X Y
        dsimp only
        omega
      compressInner p ε P hSP hBP hp0 hp1 hε0

/-- Positive and negative error bounds for a single `compressOr` gate. -/
theorem compressOr_errors {n c β : Nat} (hn : 2 ≤ n) (hc : 1 ≤ c) (hβn : β ≤ n)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (A B : SimpleApprox n c p ε) :
    let C := compressOr (le_of_lt hp0) hp1 (le_of_lt hε0) A B
    randomCliqueProb n β (fun G => (A.approx.eval G || B.approx.eval G) = true ∧
        C.approx.eval G = false) ≤
      ∑ ℓ ∈ Finset.Icc (c + 1) (2 * c), ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ) ∧
    erProb n p (fun G => C.approx.eval G = true ∧
        (A.approx.eval G || B.approx.eval G) = false) ≤ (n : ℝ) ^ (2 * c) * ε := by
  rcases A with ⟨aA, hSA, hBA, hCA⟩
  rcases B with ⟨aB, hSB, hBB, hCB⟩
  cases aA with
  | top =>
      constructor
      · have hz : (fun G : UGraph n => (CliqueApprox.top.eval G || aB.eval G) = true ∧
            (simpleTop n c p ε).approx.eval G = false) = fun _ => False := by
          funext G; simp [simpleTop, CliqueApprox.eval]
        simp only [compressOr, hz, randomCliqueProb_false]
        exact Finset.sum_nonneg fun ℓ _ => by positivity
      · have hz : (fun G : UGraph n => (simpleTop n c p ε).approx.eval G = true ∧
            (CliqueApprox.top.eval G || aB.eval G) = false) = fun _ => False := by
          funext G; simp [simpleTop, CliqueApprox.eval]
        simp only [compressOr, hz, erProb, bernoulliProb_false]
        positivity
  | family F₁ =>
      cases aB with
      | top =>
          constructor
          · have hz : (fun G : UGraph n => ((CliqueApprox.family F₁).eval G ||
                CliqueApprox.top.eval G) = true ∧
                (simpleTop n c p ε).approx.eval G = false) = fun _ => False := by
              funext G; simp [simpleTop, CliqueApprox.eval]
            simp only [compressOr, hz, randomCliqueProb_false]
            exact Finset.sum_nonneg fun ℓ _ => by positivity
          · have hz : (fun G : UGraph n => (simpleTop n c p ε).approx.eval G = true ∧
                ((CliqueApprox.family F₁).eval G || CliqueApprox.top.eval G) = false) =
                fun _ => False := by
              funext G; simp [simpleTop, CliqueApprox.eval]
            simp only [compressOr, hz, erProb, bernoulliProb_false]
            positivity
      | family F₂ =>
          let U : CliqueApprox n := .family (F₁ ∪ F₂)
          have hU_eval : ∀ G : UGraph n,
              U.eval G = ((CliqueApprox.family F₁).eval G || (CliqueApprox.family F₂).eval G) := by
            intro G
            apply Bool.eq_iff_iff.mpr
            simp only [U, CliqueApprox.eval, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_union]
            constructor
            · rintro ⟨S, h1 | h2, hSG⟩
              · exact Or.inl ⟨S, h1, hSG⟩
              · exact Or.inr ⟨S, h2, hSG⟩
            · rintro (⟨S, h1, hSG⟩ | ⟨S, h2, hSG⟩)
              · exact ⟨S, Or.inl h1, hSG⟩
              · exact ⟨S, Or.inr h2, hSG⟩
          have hSU : U.NoSmall := fun S hS =>
            (Finset.mem_union.mp hS).elim (hSA S) (hSB S)
          have hBU : U.CardBounded (2 * c) := fun S hS =>
            (Finset.mem_union.mp hS).elim (fun h => le_trans (hBA S h) (by omega))
              (fun h => le_trans (hBB S h) (by omega))
          have hcl := bm25_lemma25_robustClose_spec hn hc (le_of_lt hp0) hp1 (le_of_lt hε0)
            U hSU hBU
          set R := robustClose c p ε U hSU hBU
          have htr_inv := trimApprox_invariants c p ε hcl.1 hcl.2.2.1
          have htr_pos := bm25_lemma24_trim_pos_error (by omega : 1 ≤ n) hc hβn hp0 hp1 hε0 hε1
            hcl.1 hcl.2.1 hcl.2.2.1
          change randomCliqueProb n β (fun G =>
              ((CliqueApprox.family F₁).eval G || (CliqueApprox.family F₂).eval G) = true ∧
              (trimApprox c R).eval G = false) ≤ _ ∧
            erProb n p (fun G => (trimApprox c R).eval G = true ∧
              ((CliqueApprox.family F₁).eval G || (CliqueApprox.family F₂).eval G) = false) ≤ _
          constructor
          · refine le_trans (randomCliqueProb_mono n β fun G ⟨h1, h2⟩ => ?_) htr_pos
            rw [← hU_eval G] at h1
            exact ⟨hcl.2.2.2.1 G h1, h2⟩
          · refine le_trans (bernoulliProb_mono (le_of_lt hp0) hp1 fun G ⟨h1, h2⟩ => ?_)
              hcl.2.2.2.2
            rw [← hU_eval G] at h2
            exact ⟨htr_inv.2.2.2 G h1, h2⟩

/-- Positive and negative error bounds for a single `compressAnd` gate. -/
theorem compressAnd_errors {n c β : Nat} (hn : 2 ≤ n) (hc : 1 ≤ c) (hβn : β ≤ n)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (A B : SimpleApprox n c p ε) :
    let C := compressAnd (le_of_lt hp0) hp1 (le_of_lt hε0) A B
    randomCliqueProb n β (fun G => (A.approx.eval G && B.approx.eval G) = true ∧
        C.approx.eval G = false) ≤
      ∑ ℓ ∈ Finset.Icc (c + 1) (2 * c), ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ) ∧
    erProb n p (fun G => C.approx.eval G = true ∧
        (A.approx.eval G && B.approx.eval G) = false) ≤ (n : ℝ) ^ (2 * c) * ε := by
  rcases A with ⟨aA, hSA, hBA, hCA⟩
  rcases B with ⟨aB, hSB, hBB, hCB⟩
  cases aA with
  | top =>
      constructor
      · have hz : (fun G : UGraph n => (CliqueApprox.top.eval G && aB.eval G) = true ∧
            aB.eval G = false) = fun _ => False := by
          funext G; simp [CliqueApprox.eval]
        simp only [compressAnd, hz, randomCliqueProb_false]
        exact Finset.sum_nonneg fun ℓ _ => by positivity
      · have hz : (fun G : UGraph n => aB.eval G = true ∧
            (CliqueApprox.top.eval G && aB.eval G) = false) = fun _ => False := by
          funext G; simp [CliqueApprox.eval]
        simp only [compressAnd, hz, erProb, bernoulliProb_false]
        positivity
  | family F₁ =>
      cases aB with
      | top =>
          constructor
          · have hz : (fun G : UGraph n => ((CliqueApprox.family F₁).eval G &&
                CliqueApprox.top.eval G) = true ∧
                (CliqueApprox.family F₁).eval G = false) = fun _ => False := by
              funext G; simp [CliqueApprox.eval]
            simp only [compressAnd, hz, randomCliqueProb_false]
            exact Finset.sum_nonneg fun ℓ _ => by positivity
          · have hz : (fun G : UGraph n => (CliqueApprox.family F₁).eval G = true ∧
                ((CliqueApprox.family F₁).eval G && CliqueApprox.top.eval G) = false) =
                fun _ => False := by
              funext G; simp [CliqueApprox.eval]
            simp only [compressAnd, hz, erProb, bernoulliProb_false]
            positivity
      | family F₂ =>
          let P : CliqueApprox n := .family ((F₁ ×ˢ F₂).image fun q => q.1 ∪ q.2)
          have hSP : P.NoSmall := fun S hS => by
            rcases Finset.mem_image.mp hS with ⟨⟨X, Y⟩, hXY, rfl⟩
            exact le_trans (hSA X (Finset.mem_product.mp hXY).1)
              (Finset.card_le_card Finset.subset_union_left)
          have hBP : P.CardBounded (2 * c) := fun S hS => by
            rcases Finset.mem_image.mp hS with ⟨⟨X, Y⟩, hXY, rfl⟩
            have hX := hBA X (Finset.mem_product.mp hXY).1
            have hY := hBB Y (Finset.mem_product.mp hXY).2
            have hu := Finset.card_union_le X Y
            dsimp only
            omega
          -- On any pure clique graph `cliqueGraph K`, `P` agrees with `F₁ ∧ F₂` (0 pos error).
          have hP_pos : ∀ K : Finset (Fin n),
              ((CliqueApprox.family F₁).eval (cliqueGraph K) &&
                (CliqueApprox.family F₂).eval (cliqueGraph K)) = true →
              P.eval (cliqueGraph K) = true := by
            intro K hK
            simp only [P, Bool.and_eq_true, CliqueApprox.eval, decide_eq_true_eq] at hK ⊢
            rcases hK with ⟨⟨X, hXF₁, hXK⟩, ⟨Y, hYF₂, hYK⟩⟩
            have hXK' : X ⊆ K := (cliqueIndicator_cliqueGraph_iff (hSA X hXF₁)).mp hXK
            have hYK' : Y ⊆ K := (cliqueIndicator_cliqueGraph_iff (hSB Y hYF₂)).mp hYK
            have hXY2 : 2 ≤ (X ∪ Y).card :=
              le_trans (hSA X hXF₁) (Finset.card_le_card Finset.subset_union_left)
            exact ⟨X ∪ Y, Finset.mem_image.mpr ⟨(X, Y), Finset.mem_product.mpr ⟨hXF₁, hYF₂⟩, rfl⟩,
              (cliqueIndicator_cliqueGraph_iff hXY2).mpr (Finset.union_subset hXK' hYK')⟩
          -- On ANY graph `G`, `P.eval G = true → F₁.eval G && F₂.eval G = true` (0 neg error).
          have hP_neg : ∀ G : UGraph n, P.eval G = true →
              ((CliqueApprox.family F₁).eval G && (CliqueApprox.family F₂).eval G) = true := by
            intro G hPG
            simp only [P, CliqueApprox.eval, decide_eq_true_eq, Bool.and_eq_true] at hPG ⊢
            rcases hPG with ⟨S, hS, hSG⟩
            rcases Finset.mem_image.mp hS with ⟨⟨X, Y⟩, hXY, rfl⟩
            rcases Finset.mem_product.mp hXY with ⟨hXF₁, hYF₂⟩
            exact ⟨⟨X, hXF₁, cliqueIndicator_antimono Finset.subset_union_left G hSG⟩,
              ⟨Y, hYF₂, cliqueIndicator_antimono Finset.subset_union_right G hSG⟩⟩
          have hcl := bm25_lemma25_robustClose_spec hn hc (le_of_lt hp0) hp1 (le_of_lt hε0)
            P hSP hBP
          set R := robustClose c p ε P hSP hBP
          have htr_inv := trimApprox_invariants c p ε hcl.1 hcl.2.2.1
          have htr_pos := bm25_lemma24_trim_pos_error (by omega : 1 ≤ n) hc hβn hp0 hp1 hε0 hε1
            hcl.1 hcl.2.1 hcl.2.2.1
          change randomCliqueProb n β (fun G =>
              ((CliqueApprox.family F₁).eval G && (CliqueApprox.family F₂).eval G) = true ∧
              (trimApprox c R).eval G = false) ≤ _ ∧
            erProb n p (fun G => (trimApprox c R).eval G = true ∧
              ((CliqueApprox.family F₁).eval G && (CliqueApprox.family F₂).eval G) = false) ≤ _
          constructor
          · -- Restrict to `kSubsets n β` where every graph is `cliqueGraph K`:
            have hle_R : randomCliqueProb n β (fun G =>
                ((CliqueApprox.family F₁).eval G && (CliqueApprox.family F₂).eval G) = true ∧
                (trimApprox c R).eval G = false) ≤
                randomCliqueProb n β (fun G => R.eval G = true ∧
                  (trimApprox c R).eval G = false) := by
              classical
              unfold randomCliqueProb
              dsimp only
              apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
              have hsub : ((kSubsets n β).filter fun K =>
                  ((CliqueApprox.family F₁).eval (cliqueGraph K) &&
                    (CliqueApprox.family F₂).eval (cliqueGraph K)) = true ∧
                  (trimApprox c R).eval (cliqueGraph K) = false) ⊆
                  ((kSubsets n β).filter fun K =>
                    R.eval (cliqueGraph K) = true ∧
                    (trimApprox c R).eval (cliqueGraph K) = false) := by
                intro K hK
                rcases Finset.mem_filter.mp hK with ⟨hKsub, h1, h2⟩
                exact Finset.mem_filter.mpr ⟨hKsub, hcl.2.2.2.1 (cliqueGraph K) (hP_pos K h1), h2⟩
              have hcardR : (((kSubsets n β).filter fun K =>
                  ((CliqueApprox.family F₁).eval (cliqueGraph K) &&
                    (CliqueApprox.family F₂).eval (cliqueGraph K)) = true ∧
                  (trimApprox c R).eval (cliqueGraph K) = false).card : ℝ) ≤
                  (((kSubsets n β).filter fun K =>
                    R.eval (cliqueGraph K) = true ∧
                    (trimApprox c R).eval (cliqueGraph K) = false).card : ℝ) := by
                exact_mod_cast Finset.card_le_card hsub
              convert hcardR
            exact le_trans hle_R htr_pos
          · refine le_trans (bernoulliProb_mono (le_of_lt hp0) hp1 fun G ⟨h1, h2⟩ => ?_)
              hcl.2.2.2.2
            refine ⟨htr_inv.2.2.2 G h1, ?_⟩
            cases hPG : P.eval G
            · rfl
            · exfalso
              have hboth := hP_neg G hPG
              rw [hboth] at h2; cases h2

/-- Approximate a `MonoWire (n * n)` relative to already-computed gate approximators `acc`. -/
def approxMonoWire {n c : Nat} (hc : 2 ≤ c) (p ε : ℝ) (acc : List (SimpleApprox n c p ε)) :
    MonoWire (n * n) → SimpleApprox n c p ε
  | .const false => simpleBot n c p ε
  | .const true => simpleTop n c p ε
  | .var x =>
      let u := edgeSrc x
      let v := edgeDst x
      if h : u = v then simpleBot n c p ε else simpleEdge hc p ε u v h
  | .gate idx => acc.getD idx (simpleBot n c p ε)

/-- Approximate a `MonoGate (n * n)` via `compressAnd` or `compressOr`. -/
noncomputable def approxMonoGate {n c : Nat} (hc : 2 ≤ c) {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hε0 : 0 ≤ ε) (acc : List (SimpleApprox n c p ε)) :
    MonoGate (n * n) → SimpleApprox n c p ε
  | .and l r => compressAnd hp0 hp1 hε0 (approxMonoWire hc p ε acc l) (approxMonoWire hc p ε acc r)
  | .or l r => compressOr hp0 hp1 hε0 (approxMonoWire hc p ε acc l) (approxMonoWire hc p ε acc r)

/-- Sequentially approximate a list of `MonoGate`s, appending each gate's `SimpleApprox`. -/
noncomputable def approxMonoGates {n c : Nat} (hc : 2 ≤ c) {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hε0 : 0 ≤ ε) (gs : List (MonoGate (n * n))) (acc : List (SimpleApprox n c p ε)) :
    List (SimpleApprox n c p ε) :=
  gs.foldl (fun vals g => vals ++ [approxMonoGate hc hp0 hp1 hε0 vals g]) acc

/-- Gate-by-gate `P`-simple approximator of a `MonotoneCircuit (n * n)` (BM '25 Definition 15). -/
noncomputable def approxMonotoneCircuit {n c : Nat} (hc : 2 ≤ c) {p ε : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hε0 : 0 ≤ ε) (C : MonotoneCircuit (n * n)) : SimpleApprox n c p ε :=
  approxMonoWire hc p ε (approxMonoGates hc hp0 hp1 hε0 C.gates []) C.output

/-- Length of `approxMonoGates`. -/
private theorem approxMonoGates_length {n c : Nat} (hc : 2 ≤ c) {p ε : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hε0 : 0 ≤ ε) (gs : List (MonoGate (n * n)))
    (acc : List (SimpleApprox n c p ε)) :
    (approxMonoGates hc hp0 hp1 hε0 gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [approxMonoGates]
  | cons g gs ih =>
      simp only [approxMonoGates, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Prefix preservation of `approxMonoGates`. -/
private theorem approxMonoGates_getD_prefix {n c : Nat} (hc : 2 ≤ c) {p ε : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hε0 : 0 ≤ ε) (gs : List (MonoGate (n * n)))
    (acc : List (SimpleApprox n c p ε)) {i : Nat} (hi : i < acc.length) :
    (approxMonoGates hc hp0 hp1 hε0 gs acc).getD i (simpleBot n c p ε) =
      acc.getD i (simpleBot n c p ε) := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [approxMonoGates, List.foldl_cons] at ih ⊢
      have hi' : i < (acc ++ [approxMonoGate hc hp0 hp1 hε0 acc g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [ih _ hi']
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Prefix preservation of `evalMonoGates`. -/
private theorem evalMonoGates_getD_prefix {n : Nat} (z : Assignment n) (gs : List (MonoGate n))
    (acc : List Bool) {i : Nat} (hi : i < acc.length) :
    (evalMonoGates z gs acc).getD i false = acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalMonoGates, List.foldl_cons] at ih ⊢
      have hi' : i < (acc ++ [g.eval z acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [ih _ hi']
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Exact wire agreement when every earlier gate `i < bound` agrees between `vals` and `approxVals`. -/
private theorem approxMonoWire_eval_of_agree {n c : Nat} (hc : 2 ≤ c) (p ε : ℝ)
    (G : UGraph n) (vals : List Bool) (approxVals : List (SimpleApprox n c p ε))
    (bound : Nat) (w : MonoWire (n * n)) (hw : w.valid bound = true)
    (hpos : ∀ i < bound, vals.getD i false = true →
      (approxVals.getD i (simpleBot n c p ε)).approx.eval G = true)
    (hneg : ∀ i < bound, (approxVals.getD i (simpleBot n c p ε)).approx.eval G = true →
      vals.getD i false = true) :
    (w.eval (graphToAssign G) vals = true →
      (approxMonoWire hc p ε approxVals w).approx.eval G = true) ∧
    ((approxMonoWire hc p ε approxVals w).approx.eval G = true →
      w.eval (graphToAssign G) vals = true) := by
  cases w with
  | const b =>
      cases b <;> simp [MonoWire.eval, approxMonoWire, simpleBot, simpleTop, CliqueApprox.eval]
  | var x =>
      simp only [MonoWire.eval, approxMonoWire, graphToAssign]
      by_cases h : edgeSrc x = edgeDst x
      · simp [h, simpleBot, CliqueApprox.eval]
      · simp only [h, ↓reduceDIte, simpleEdge_eval hc p ε h G]
        exact ⟨id, id⟩
  | gate idx =>
      have hlt : idx < bound := of_decide_eq_true hw
      exact ⟨hpos idx hlt, hneg idx hlt⟩

/-- Uncompressed gate evaluation on already-computed wire approximators `apk`. -/
private def gateApproxEval {n c : Nat} (hc : 2 ≤ c) (p ε : ℝ)
    (apk : List (SimpleApprox n c p ε)) (g : MonoGate (n * n)) (G : UGraph n) : Bool :=
  match g with
  | .and l r =>
      (approxMonoWire hc p ε apk l).approx.eval G &&
      (approxMonoWire hc p ε apk r).approx.eval G
  | .or l r =>
      (approxMonoWire hc p ε apk l).approx.eval G ||
      (approxMonoWire hc p ε apk r).approx.eval G

/-- Single-gate local error bounds between `gateApproxEval` and `approxMonoGate`. -/
private theorem gateApproxEval_errors {n c β : Nat} (hn : 2 ≤ n) (hc : 2 ≤ c) (hβn : β ≤ n)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (apk : List (SimpleApprox n c p ε)) (g : MonoGate (n * n)) :
    randomCliqueProb n β (fun G => gateApproxEval hc p ε apk g G = true ∧
        (approxMonoGate hc (le_of_lt hp0) hp1 (le_of_lt hε0) apk g).approx.eval G = false) ≤
      ∑ ℓ ∈ Finset.Icc (c + 1) (2 * c), ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ) ∧
    erProb n p (fun G =>
        (approxMonoGate hc (le_of_lt hp0) hp1 (le_of_lt hε0) apk g).approx.eval G = true ∧
        gateApproxEval hc p ε apk g G = false) ≤ (n : ℝ) ^ (2 * c) * ε := by
  cases g with
  | and l r =>
      exact compressAnd_errors hn (by omega) hβn hp0 hp1 hε0 hε1
        (approxMonoWire hc p ε apk l) (approxMonoWire hc p ε apk r)
  | or l r =>
      exact compressOr_errors hn (by omega) hβn hp0 hp1 hε0 hε1
        (approxMonoWire hc p ε apk l) (approxMonoWire hc p ε apk r)

/-- Positive agreement propagation for a single gate `g`. -/
private theorem gateApproxEval_pos_of_agree {n c : Nat} (hc : 2 ≤ c) (p ε : ℝ)
    (G : UGraph n) (vals : List Bool) (apk : List (SimpleApprox n c p ε)) (bound : Nat)
    (g : MonoGate (n * n)) (hg : g.valid bound = true)
    (hpos : ∀ j < bound, vals.getD j false = true →
      (apk.getD j (simpleBot n c p ε)).approx.eval G = true)
    (hev : g.eval (graphToAssign G) vals = true) :
    gateApproxEval hc p ε apk g G = true := by
  have hwire : ∀ w : MonoWire (n * n), w.valid bound = true →
      w.eval (graphToAssign G) vals = true →
      (approxMonoWire hc p ε apk w).approx.eval G = true := by
    intro w hw hevw
    cases w with
    | const b =>
        cases b
        · simp [MonoWire.eval] at hevw
        · simp [approxMonoWire, simpleTop, CliqueApprox.eval]
    | var x =>
        simp only [MonoWire.eval, graphToAssign] at hevw
        simp only [approxMonoWire]
        by_cases heq : edgeSrc x = edgeDst x
        · simp [heq] at hevw
        · simp only [heq, ↓reduceDIte] at hevw ⊢
          rw [simpleEdge_eval hc p ε heq G]; exact hevw
    | gate idx =>
        exact hpos idx (of_decide_eq_true hw) hevw
  cases g with
  | and l r =>
      simp only [MonoGate.valid, Bool.and_eq_true] at hg
      simp only [MonoGate.eval, Bool.and_eq_true] at hev
      simp [gateApproxEval, hwire l hg.1 hev.1, hwire r hg.2 hev.2]
  | or l r =>
      simp only [MonoGate.valid, Bool.and_eq_true] at hg
      simp only [MonoGate.eval, Bool.or_eq_true] at hev
      rcases hev with hl | hr
      · simp [gateApproxEval, hwire l hg.1 hl]
      · simp [gateApproxEval, hwire r hg.2 hr]

/-- Negative agreement propagation for a single gate `g`. -/
private theorem gateApproxEval_neg_of_agree {n c : Nat} (hc : 2 ≤ c) (p ε : ℝ)
    (G : UGraph n) (vals : List Bool) (apk : List (SimpleApprox n c p ε)) (bound : Nat)
    (g : MonoGate (n * n)) (hg : g.valid bound = true)
    (hneg : ∀ j < bound, (apk.getD j (simpleBot n c p ε)).approx.eval G = true →
      vals.getD j false = true)
    (hev : g.eval (graphToAssign G) vals = false) :
    gateApproxEval hc p ε apk g G = false := by
  have hwire : ∀ w : MonoWire (n * n), w.valid bound = true →
      (approxMonoWire hc p ε apk w).approx.eval G = true →
      w.eval (graphToAssign G) vals = true := by
    intro w hw hapw
    cases w with
    | const b =>
        cases b
        · simp [approxMonoWire, simpleBot, CliqueApprox.eval] at hapw
        · rfl
    | var x =>
        simp only [approxMonoWire] at hapw
        simp only [MonoWire.eval, graphToAssign]
        by_cases heq : edgeSrc x = edgeDst x
        · simp [heq, simpleBot, CliqueApprox.eval] at hapw
        · simp only [heq, ↓reduceDIte] at hapw ⊢
          rw [simpleEdge_eval hc p ε heq G] at hapw; exact hapw
    | gate idx =>
        exact hneg idx (of_decide_eq_true hw) hapw
  cases g with
  | and l r =>
      simp only [MonoGate.valid, Bool.and_eq_true] at hg
      simp only [MonoGate.eval, Bool.and_eq_false_iff] at hev
      rcases hev with hl | hr
      · have hfl : (approxMonoWire hc p ε apk l).approx.eval G = false := by
          by_contra hne
          have ht := hwire l hg.1 (Bool.eq_true_of_not_eq_false hne)
          rw [ht] at hl; cases hl
        simp [gateApproxEval, hfl]
      · have hfr : (approxMonoWire hc p ε apk r).approx.eval G = false := by
          by_contra hne
          have ht := hwire r hg.2 (Bool.eq_true_of_not_eq_false hne)
          rw [ht] at hr; cases hr
        simp [gateApproxEval, hfr]
  | or l r =>
      simp only [MonoGate.valid, Bool.and_eq_true] at hg
      simp only [MonoGate.eval, Bool.or_eq_false_iff] at hev
      have hfl : (approxMonoWire hc p ε apk l).approx.eval G = false := by
        by_contra hne
        have ht := hwire l hg.1 (Bool.eq_true_of_not_eq_false hne)
        rw [ht] at hev; cases hev.1
      have hfr : (approxMonoWire hc p ε apk r).approx.eval G = false := by
        by_contra hne
        have ht := hwire r hg.2 (Bool.eq_true_of_not_eq_false hne)
        rw [ht] at hev; cases hev.2
      simp [gateApproxEval, hfl, hfr]

/-- **Gate-by-Gate Approximation Error Theorem (`bm25_circuit_approx_errors`):**
For every well-formed `MonotoneCircuit (n * n)` (`2 ≤ n`, `2 ≤ c`, `β ≤ n`, `p, ε ∈ (0, 1]`),
the `P`-simple approximator `Ĉ = approxMonotoneCircuit hc hp0 hp1 hε0 C` introduces at most
`C.size * ζ_P^+` positive error on `T_β^+` and at most `C.size * (n ^ (2 * c) * ε)` negative error
on `G(n, p)`. -/
theorem bm25_circuit_approx_errors {n c β : Nat} (hn : 2 ≤ n) (hc : 2 ≤ c) (hβn : β ≤ n)
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (C : MonotoneCircuit (n * n)) (hWF : C.WellFormed) :
    let ζp : ℝ := ∑ ℓ ∈ Finset.Icc (c + 1) (2 * c), ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ)
    let ζn : ℝ := (n : ℝ) ^ (2 * c) * ε
    let C_hat := approxMonotoneCircuit hc (le_of_lt hp0) hp1 (le_of_lt hε0) C
    randomCliqueProb n β (fun G => C.eval (graphToAssign G) = true ∧
        C_hat.approx.eval G = false) ≤ (C.size : ℝ) * ζp ∧
    erProb n p (fun G => C_hat.approx.eval G = true ∧
        C.eval (graphToAssign G) = false) ≤ (C.size : ℝ) * ζn := by
  intro ζp ζn C_hat
  let allApprox := approxMonoGates hc (le_of_lt hp0) hp1 (le_of_lt hε0) C.gates []
  -- Define per-gate local positive and negative error events on prefix `C.gates.take k`.
  have hprefix : ∀ (k : Nat), k ≤ C.gates.length →
      let gs := C.gates.take k
      let evG (G : UGraph n) := evalMonoGates (graphToAssign G) gs []
      let apG := approxMonoGates hc (le_of_lt hp0) hp1 (le_of_lt hε0) gs []
      randomCliqueProb n β (fun G => ∃ i < k, (evG G).getD i false = true ∧
          (apG.getD i (simpleBot n c p ε)).approx.eval G = false) ≤ (k : ℝ) * ζp ∧
      erProb n p (fun G => ∃ i < k, (apG.getD i (simpleBot n c p ε)).approx.eval G = true ∧
          (evG G).getD i false = false) ≤ (k : ℝ) * ζn := by
    intro k hk
    induction k with
    | zero =>
        simp [randomCliqueProb_false, erProb, bernoulliProb_false]
    | succ k ih =>
        have hk_lt : k < C.gates.length := Nat.lt_of_succ_le hk
        have hprev := ih (Nat.le_of_succ_le hk)
        let gs := C.gates.take k
        let g := C.gates[k]
        have htake : C.gates.take (k + 1) = gs ++ [g] := List.take_succ_eq_append_getElem hk_lt
        let evk (G : UGraph n) := evalMonoGates (graphToAssign G) gs []
        let apk := approxMonoGates hc (le_of_lt hp0) hp1 (le_of_lt hε0) gs []
        have hlen_ev : ∀ G, (evk G).length = k := fun G => by
          simp [evk, evalMonoGates_length, gs, List.length_take_of_le (Nat.le_of_succ_le hk)]
        have hlen_ap : apk.length = k := by
          simp [apk, approxMonoGates_length, gs, List.length_take_of_le (Nat.le_of_succ_le hk)]
        have hev_step : ∀ G, evalMonoGates (graphToAssign G) (C.gates.take (k + 1)) [] =
            evk G ++ [g.eval (graphToAssign G) (evk G)] := fun G => by
          rw [htake, evalMonoGates_append]; rfl
        have hap_step : approxMonoGates hc (le_of_lt hp0) hp1 (le_of_lt hε0)
            (C.gates.take (k + 1)) [] =
            apk ++ [approxMonoGate hc (le_of_lt hp0) hp1 (le_of_lt hε0) apk g] := by
          rw [htake]
          simp [approxMonoGates, List.foldl_append, apk]
        have hg_valid : g.valid k = true := hWF.2 k hk_lt
        have hlocal := gateApproxEval_errors hn hc hβn hp0 hp1 hε0 hε1 apk g
        constructor
        · have himp_pos : ∀ G : UGraph n,
              (∃ i < k + 1,
                (evalMonoGates (graphToAssign G) (C.gates.take (k + 1)) []).getD i false = true ∧
                ((approxMonoGates hc (le_of_lt hp0) hp1 (le_of_lt hε0)
                  (C.gates.take (k + 1)) []).getD i (simpleBot n c p ε)).approx.eval G = false) →
              (∃ i < k, (evk G).getD i false = true ∧
                (apk.getD i (simpleBot n c p ε)).approx.eval G = false) ∨
              (gateApproxEval hc p ε apk g G = true ∧
                (approxMonoGate hc (le_of_lt hp0) hp1 (le_of_lt hε0) apk g).approx.eval G = false) := by
            intro G ⟨i, hi, hev_i, hap_i⟩
            by_cases hprev_err : ∃ j < k, (evk G).getD j false = true ∧
                (apk.getD j (simpleBot n c p ε)).approx.eval G = false
            · exact Or.inl hprev_err
            · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with hieq | hik
              · rw [hieq] at hev_i hap_i
                right
                have hev_k : g.eval (graphToAssign G) (evk G) = true := by
                  rw [hev_step, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (by rw [hlen_ev]), hlen_ev, Nat.sub_self] at hev_i
                  simpa using hev_i
                have hap_k : (approxMonoGate hc (le_of_lt hp0) hp1 (le_of_lt hε0) apk g).approx.eval G = false := by
                  rw [hap_step, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (by rw [hlen_ap]), hlen_ap, Nat.sub_self] at hap_i
                  simpa using hap_i
                have hpos_ok : ∀ j < k, (evk G).getD j false = true →
                    (apk.getD j (simpleBot n c p ε)).approx.eval G = true := by
                  intro j hj hevj
                  by_contra hfl
                  exact hprev_err ⟨j, hj, hevj, Bool.eq_false_iff.mpr hfl⟩
                exact ⟨gateApproxEval_pos_of_agree hc p ε G (evk G) apk k g hg_valid hpos_ok hev_k,
                  hap_k⟩
              · exfalso
                apply hprev_err
                refine ⟨i, hik, ?_, ?_⟩
                · rw [hev_step, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by rw [hlen_ev]; exact hik)] at hev_i
                  simpa [List.getD_eq_getElem?_getD] using hev_i
                · rw [hap_step, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by rw [hlen_ap]; exact hik)] at hap_i
                  simpa [List.getD_eq_getElem?_getD] using hap_i
          calc randomCliqueProb n β _
              ≤ randomCliqueProb n β _ + randomCliqueProb n β _ :=
                le_trans (randomCliqueProb_mono n β himp_pos) (randomCliqueProb_or_le n β _ _)
            _ ≤ (k : ℝ) * ζp + ζp := add_le_add hprev.1 hlocal.1
            _ = ((k + 1 : Nat) : ℝ) * ζp := by push_cast; ring
        · have himp_neg : ∀ G : UGraph n,
              (∃ i < k + 1,
                ((approxMonoGates hc (le_of_lt hp0) hp1 (le_of_lt hε0)
                  (C.gates.take (k + 1)) []).getD i (simpleBot n c p ε)).approx.eval G = true ∧
                (evalMonoGates (graphToAssign G) (C.gates.take (k + 1)) []).getD i false = false) →
              (∃ i < k, (apk.getD i (simpleBot n c p ε)).approx.eval G = true ∧
                (evk G).getD i false = false) ∨
              ((approxMonoGate hc (le_of_lt hp0) hp1 (le_of_lt hε0) apk g).approx.eval G = true ∧
                gateApproxEval hc p ε apk g G = false) := by
            intro G ⟨i, hi, hap_i, hev_i⟩
            by_cases hprev_err : ∃ j < k, (apk.getD j (simpleBot n c p ε)).approx.eval G = true ∧
                (evk G).getD j false = false
            · exact Or.inl hprev_err
            · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with hieq | hik
              · rw [hieq] at hap_i hev_i
                right
                have hev_k : g.eval (graphToAssign G) (evk G) = false := by
                  rw [hev_step, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (by rw [hlen_ev]), hlen_ev, Nat.sub_self] at hev_i
                  simpa using hev_i
                have hap_k : (approxMonoGate hc (le_of_lt hp0) hp1 (le_of_lt hε0) apk g).approx.eval G = true := by
                  rw [hap_step, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (by rw [hlen_ap]), hlen_ap, Nat.sub_self] at hap_i
                  simpa using hap_i
                have hneg_ok : ∀ j < k, (apk.getD j (simpleBot n c p ε)).approx.eval G = true →
                    (evk G).getD j false = true := by
                  intro j hj hapj
                  by_contra hfl
                  exact hprev_err ⟨j, hj, hapj, Bool.eq_false_iff.mpr hfl⟩
                exact ⟨hap_k,
                  gateApproxEval_neg_of_agree hc p ε G (evk G) apk k g hg_valid hneg_ok hev_k⟩
              · exfalso
                apply hprev_err
                refine ⟨i, hik, ?_, ?_⟩
                · rw [hap_step, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by rw [hlen_ap]; exact hik)] at hap_i
                  simpa [List.getD_eq_getElem?_getD] using hap_i
                · rw [hev_step, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by rw [hlen_ev]; exact hik)] at hev_i
                  simpa [List.getD_eq_getElem?_getD] using hev_i
          calc erProb n p _
              ≤ erProb n p _ + erProb n p _ :=
                le_trans (bernoulliProb_mono (le_of_lt hp0) hp1 himp_neg)
                  (bernoulliProb_or_le (le_of_lt hp0) hp1 _ _)
            _ ≤ (k : ℝ) * ζn + ζn := add_le_add hprev.2 hlocal.2
            _ = ((k + 1 : Nat) : ℝ) * ζn := by push_cast; ring
  have hfull := hprefix C.gates.length le_rfl
  rw [List.take_length] at hfull
  constructor
  · refine le_trans (randomCliqueProb_mono n β fun G ⟨hCt, hCf⟩ => ?_) hfull.1
    cases hout : C.output with
    | const b =>
        cases b
        · simp [MonotoneCircuit.eval, hout, MonoWire.eval] at hCt
        · simp [C_hat, approxMonotoneCircuit, hout, approxMonoWire, simpleTop,
            CliqueApprox.eval] at hCf
    | var x =>
        simp only [MonotoneCircuit.eval, hout, MonoWire.eval, graphToAssign] at hCt
        simp only [C_hat, approxMonotoneCircuit, hout, approxMonoWire] at hCf
        by_cases heq : edgeSrc x = edgeDst x
        · simp [heq] at hCt
        · simp only [heq, ↓reduceDIte] at hCt hCf
          rw [simpleEdge_eval hc p ε heq G, hCt] at hCf; cases hCf
    | gate idx =>
        have hlt : idx < C.gates.length := by
          have hv := hWF.1; rw [hout] at hv; exact of_decide_eq_true hv
        refine ⟨idx, hlt, ?_, ?_⟩
        · simpa [MonotoneCircuit.eval, hout, MonoWire.eval] using hCt
        · simpa [C_hat, approxMonotoneCircuit, hout, approxMonoWire] using hCf
  · refine le_trans (bernoulliProb_mono (le_of_lt hp0) hp1 fun G ⟨hCt, hCf⟩ => ?_) hfull.2
    cases hout : C.output with
    | const b =>
        cases b
        · simp [C_hat, approxMonotoneCircuit, hout, approxMonoWire, simpleBot,
            CliqueApprox.eval] at hCt
        · simp [MonotoneCircuit.eval, hout, MonoWire.eval] at hCf
    | var x =>
        simp only [MonotoneCircuit.eval, hout, MonoWire.eval, graphToAssign] at hCf
        simp only [C_hat, approxMonotoneCircuit, hout, approxMonoWire] at hCt
        by_cases heq : edgeSrc x = edgeDst x
        · simp [heq, simpleBot, CliqueApprox.eval] at hCt
        · simp only [heq, ↓reduceDIte] at hCt hCf
          rw [simpleEdge_eval hc p ε heq G, hCf] at hCt; cases hCt
    | gate idx =>
        have hlt : idx < C.gates.length := by
          have hv := hWF.1; rw [hout] at hv; exact of_decide_eq_true hv
        refine ⟨idx, hlt, ?_, ?_⟩
        · simpa [C_hat, approxMonotoneCircuit, hout, approxMonoWire] using hCt
        · simpa [MonotoneCircuit.eval, hout, MonoWire.eval] using hCf

/-- Geometric tail helper: for `0 ≤ γ ≤ 1/3`, `∑ ℓ ∈ Icc a b, γ ^ ℓ ≤ (3 / 2) * γ ^ a`. -/
private theorem sum_Icc_geom_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ13 : γ ≤ 1 / 3) (a b : Nat) :
    ∑ ℓ ∈ Finset.Icc a b, γ ^ ℓ ≤ (3 / 2 : ℝ) * γ ^ a := by
  have hmul : (1 - γ) * ∑ ℓ ∈ Finset.Icc a b, γ ^ ℓ ≤ γ ^ a := by
    by_cases hab : a ≤ b
    · have htelesc : (1 - γ) * ∑ ℓ ∈ Finset.Icc a b, γ ^ ℓ = γ ^ a - γ ^ (b + 1) := by
        induction b with
        | zero =>
            have ha0 : a = 0 := by omega
            subst ha0; simp
        | succ m ih =>
            by_cases ham : a ≤ m
            · rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih ham]
              rw [pow_succ]; ring
            · have haeq : a = m + 1 := by omega
              subst haeq
              simp [pow_succ]; ring
      rw [htelesc]
      linarith [pow_nonneg hγ0 (b + 1)]
    · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
      rw [hemp, Finset.sum_empty, mul_zero]
      exact pow_nonneg hγ0 a
  have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.Icc a b, γ ^ ℓ :=
    Finset.sum_nonneg fun ℓ _ => pow_nonneg hγ0 ℓ
  nlinarith

/-- **BM '25 Lemma 18 & Theorem 14 (General `RCB`-Parameterized Monotone Size Lower Bound):**
For `2 ≤ n`, `2 ≤ c`, `β ≤ n`, `p, ε ∈ (0, 1]`, and `0 ≤ γ ≤ 1 / 3`, if every
`ℓ ∈ [2, 2c]` satisfies `((β : ℝ) / n) ^ ℓ * RCB ℓ p ε ≤ γ ^ ℓ`, then every well-formed
monotone circuit `C` solving `D(G(n, p), T_β^+)` satisfies
`1 / 6 ≤ C.size * (γ ^ c / 2 + n ^ (2 * c) * ε)`. -/
theorem bm25_thm14_general_rcb_lb {n c β : Nat} (hn : 2 ≤ n) (hc : 2 ≤ c) (hβn : β ≤ n)
    {p ε γ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ13 : γ ≤ 1 / 3)
    (hrcb : ∀ ℓ ∈ Finset.Icc 2 (2 * c),
      ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ) ≤ γ ^ ℓ)
    (C : MonotoneCircuit (n * n)) (hWF : C.WellFormed)
    (hsol : SolvesDistCliqueAt n p β C) :
    (1 : ℝ) / 6 ≤ (C.size : ℝ) * (γ ^ c / 2 + (n : ℝ) ^ (2 * c) * ε) := by
  have herr := bm25_circuit_approx_errors hn hc hβn hp0 hp1 hε0 hε1 C hWF
  set C_hat := approxMonotoneCircuit hc (le_of_lt hp0) hp1 (le_of_lt hε0) C
  have hbias := bm25_lemma23_simple_advantage_le (by omega) hβn hp0 hp1 hε0 hε1
    C_hat.noSmall C_hat.cardBounded C_hat.isClosed
  have hbias_le : ∑ ℓ ∈ Finset.Icc 2 c, ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ) ≤ 1 / 6 := by
    calc ∑ ℓ ∈ Finset.Icc 2 c, ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ)
        ≤ ∑ ℓ ∈ Finset.Icc 2 c, γ ^ ℓ :=
          Finset.sum_le_sum fun ℓ hℓ => hrcb ℓ (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hℓ).1, le_trans (Finset.mem_Icc.mp hℓ).2 (by omega)⟩)
      _ ≤ (3 / 2 : ℝ) * γ ^ 2 := sum_Icc_geom_le hγ0 hγ13 2 c
      _ ≤ (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ0 hγ13 2) (by norm_num)
      _ = 1 / 6 := by norm_num
  have hζp_le : ∑ ℓ ∈ Finset.Icc (c + 1) (2 * c), ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ) ≤
      γ ^ c / 2 := by
    calc ∑ ℓ ∈ Finset.Icc (c + 1) (2 * c), ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ)
        ≤ ∑ ℓ ∈ Finset.Icc (c + 1) (2 * c), γ ^ ℓ :=
          Finset.sum_le_sum fun ℓ hℓ => hrcb ℓ (Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hℓ).1; omega, (Finset.mem_Icc.mp hℓ).2⟩)
      _ ≤ (3 / 2 : ℝ) * γ ^ (c + 1) := sum_Icc_geom_le hγ0 hγ13 (c + 1) (2 * c)
      _ = ((3 / 2 : ℝ) * γ) * γ ^ c := by rw [pow_succ]; ring
      _ ≤ (1 / 2 : ℝ) * γ ^ c := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hγ0 c)
      _ = γ ^ c / 2 := by ring
  -- Relate circuit advantage to approximator advantage + positive & negative errors.
  have hpos_tri : randomCliqueProb n β (fun G => C.eval (graphToAssign G) = true) ≤
      randomCliqueProb n β (fun G => C_hat.approx.eval G = true) +
      randomCliqueProb n β (fun G => C.eval (graphToAssign G) = true ∧
        C_hat.approx.eval G = false) := by
    refine le_trans (randomCliqueProb_mono n β fun G hCt => ?_) (randomCliqueProb_or_le n β _ _)
    cases h : C_hat.approx.eval G
    · exact Or.inr ⟨hCt, rfl⟩
    · exact Or.inl rfl
  have hneg_tri : erProb n p (fun G => C_hat.approx.eval G = true) ≤
      erProb n p (fun G => C.eval (graphToAssign G) = true) +
      erProb n p (fun G => C_hat.approx.eval G = true ∧ C.eval (graphToAssign G) = false) := by
    refine le_trans (bernoulliProb_mono (le_of_lt hp0) hp1 fun G hCt => ?_)
      (bernoulliProb_or_le (le_of_lt hp0) hp1 _ _)
    cases h : C.eval (graphToAssign G)
    · exact Or.inr ⟨hCt, rfl⟩
    · exact Or.inl rfl
  have hadv := solvesDistCliqueAt_advantage hsol
  have hpos_err : randomCliqueProb n β (fun G => C.eval (graphToAssign G) = true ∧
      C_hat.approx.eval G = false) ≤ (C.size : ℝ) * (γ ^ c / 2) :=
    le_trans herr.1 (mul_le_mul_of_nonneg_left hζp_le (Nat.cast_nonneg _))
  linarith [herr.2]

/-- **BM '25 Theorem 14 (Power-Form Specialization, `ε = n^{-4c}`, `γ = n^{-δ}`):**
When `ε = n ^ (-4c)`, `γ = n ^ (-δ) ≤ 1 / 3`, and `0 < δ ≤ 2`, every well-formed monotone circuit
solving `D(G(n, p), T_β^+)` has size at least `(1 / 12) * n ^ (δ * c)`. -/
theorem bm25_thm14_power_corollary {n c β : Nat} (hn : 2 ≤ n) (hc : 2 ≤ c) (hβn : β ≤ n)
    {p δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (_hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hγ13 : (n : ℝ) ^ (-δ) ≤ 1 / 3)
    (hrcb : ∀ ℓ ∈ Finset.Icc 2 (2 * c),
      ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ((n : ℝ) ^ (-(4 * c : Nat) : ℝ)) : ℝ) ≤
        ((n : ℝ) ^ (-δ)) ^ ℓ)
    (C : MonotoneCircuit (n * n)) (hWF : C.WellFormed)
    (hsol : SolvesDistCliqueAt n p β C) :
    (1 : ℝ) / 12 * (n : ℝ) ^ (δ * (c : ℝ)) ≤ (C.size : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let ε : ℝ := (n : ℝ) ^ (-((4 * c : Nat) : ℝ))
  let γ : ℝ := (n : ℝ) ^ (-δ)
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hn_pos _
  have hε1 : ε ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hγ0 : 0 ≤ γ := le_of_lt (Real.rpow_pos_of_pos hn_pos _)
  have h14 := bm25_thm14_general_rcb_lb hn hc hβn hp0 hp1 hε0 hε1 hγ0 hγ13 hrcb C hWF hsol
  have hγc : γ ^ c = (n : ℝ) ^ (-(δ * (c : ℝ))) := by
    dsimp [γ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
    congr 1; ring
  have hneg_term : (n : ℝ) ^ (2 * c) * ε = (n : ℝ) ^ (-((2 * c : Nat) : ℝ)) := by
    dsimp [ε]
    rw [← Real.rpow_natCast (n : ℝ) (2 * c), ← Real.rpow_add hn_pos]
    congr 1; push_cast; ring
  have hneg_le : (n : ℝ) ^ (-((2 * c : Nat) : ℝ)) ≤ (n : ℝ) ^ (-(δ * (c : ℝ))) := by
    refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
    push_cast
    nlinarith [show (0 : ℝ) ≤ (c : ℝ) from Nat.cast_nonneg c]
  have hsum_le : γ ^ c / 2 + (n : ℝ) ^ (2 * c) * ε ≤ 2 * (n : ℝ) ^ (-(δ * (c : ℝ))) := by
    rw [hγc, hneg_term]
    have hpos : 0 < (n : ℝ) ^ (-(δ * (c : ℝ))) := Real.rpow_pos_of_pos hn_pos _
    linarith
  have h16 : (1 : ℝ) / 6 ≤ (C.size : ℝ) * (2 * (n : ℝ) ^ (-(δ * (c : ℝ)))) :=
    le_trans h14 (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
  have hpos_pow : 0 < (n : ℝ) ^ (δ * (c : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hinv : (n : ℝ) ^ (-(δ * (c : ℝ))) * (n : ℝ) ^ (δ * (c : ℝ)) = 1 := by
    rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_right h16 (le_of_lt hpos_pow)
  have hrhs : (C.size : ℝ) * (2 * (n : ℝ) ^ (-(δ * (c : ℝ)))) * (n : ℝ) ^ (δ * (c : ℝ)) =
      2 * (C.size : ℝ) := by
    calc (C.size : ℝ) * (2 * (n : ℝ) ^ (-(δ * (c : ℝ)))) * (n : ℝ) ^ (δ * (c : ℝ))
        = 2 * (C.size : ℝ) * ((n : ℝ) ^ (-(δ * (c : ℝ))) * (n : ℝ) ^ (δ * (c : ℝ))) := by ring
      _ = 2 * (C.size : ℝ) := by rw [hinv, mul_one]
  linarith

/-- Elementary log bound: `1 ≤ Real.log 3` (since `e < 3`). -/
private theorem one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have h2 : (8 / 7 : ℝ) ^ 5 ≤ 2 := by norm_num
  have h78 : Real.log (7 / 8 : ℝ) ≤ 7 / 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h87 : (1 / 8 : ℝ) ≤ Real.log (8 / 7 : ℝ) := by
    rw [show (7 / 8 : ℝ) = (8 / 7 : ℝ)⁻¹ by norm_num, Real.log_inv] at h78
    linarith
  have h3 : (8 / 7 : ℝ) ^ 8 ≤ 3 := by norm_num
  have hlog3 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at hlog3
  linarith

/-- **BM '25 Theorem 3 (`D(T_α^-, T_β^+)` Monotone Circuit Lower Bound `n^{Ω(δ² α)}`):**
With explicit universal constant `C₀ = 6291456`, whenever `3 ≤ n`, `2 ≤ α`, `1 ≤ β ≤ n`,
`0 < δ ≤ 1`, `16 ≤ δ * (α - 1)`, `3 ≤ n ^ (δ / 2)`, and
`6291456 * α * β * Real.log n ≤ n ^ (1 - δ)`, every well-formed monotone circuit solving
`D(T_α^-, T_β^+)` has size at least `(1 / 12) * n ^ (δ² α / 64)`. -/
theorem bm25_thm3_dist_clique_lb {n α β : Nat} (hn : 3 ≤ n) (hα : 2 ≤ α) (hβ1 : 1 ≤ β)
    (hβn : β ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδα : 16 ≤ δ * ((α : ℝ) - 1))
    (hnδ : (3 : ℝ) ≤ (n : ℝ) ^ (δ / 2))
    (hcond : 6291456 * (α : ℝ) * (β : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 - δ))
    (C : MonotoneCircuit (n * n)) (hWF : C.WellFormed)
    (hsol : SolvesDistClique n α β C) :
    (1 : ℝ) / 12 * (n : ℝ) ^ (δ ^ 2 * (α : ℝ) / 64) ≤ (C.size : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) :=
    le_trans one_le_log_three (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  let c : Nat := Nat.floor (δ * ((α : ℝ) - 1) / 8)
  have hc_ge2 : 2 ≤ c := Nat.le_floor (by linarith)
  have hc_le_real : (c : ℝ) ≤ δ * ((α : ℝ) - 1) / 8 := Nat.floor_le (by linarith)
  have hc_ge_real : δ * ((α : ℝ) - 1) / 16 ≤ (c : ℝ) := by
    have hlt := Nat.lt_floor_add_one (δ * ((α : ℝ) - 1) / 8)
    dsimp [c]; linarith
  have hα_le_n : (α : ℝ) ≤ (n : ℝ) := by
    have h1 : (α : ℝ) ≤ 6291456 * (α : ℝ) * (β : ℝ) * Real.log (n : ℝ) := by
      have hβR : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ1
      have hαR : (0 : ℝ) ≤ (α : ℝ) := Nat.cast_nonneg α
      have hprod : (1 : ℝ) ≤ 6291456 * (β : ℝ) * Real.log (n : ℝ) := by nlinarith
      nlinarith
    have h2 : (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
        _ = (n : ℝ) := Real.rpow_one _
    linarith
  have h2c1_le_n : ((2 * c + 1 : Nat) : ℝ) ≤ (n : ℝ) := by
    have hαR : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    have hc_le_α : (c : ℝ) ≤ (α : ℝ) / 8 := by nlinarith
    push_cast; linarith
  have hp_b := erNegParam_bounds (n := n) (by omega) hα
  let p : ℝ := erNegParam n α
  let ε : ℝ := (n : ℝ) ^ (-((4 * c : Nat) : ℝ))
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hn_pos _
  have hε1 : ε ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (neg_nonpos.mpr (Nat.cast_nonneg _))
  have hγ13 : (n : ℝ) ^ (-(δ / 2)) ≤ 1 / 3 := by
    rw [Real.rpow_neg (le_of_lt hn_pos), ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hnδ
  have hrcb : ∀ ℓ ∈ Finset.Icc 2 (2 * c),
      ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ) ≤ ((n : ℝ) ^ (-(δ / 2))) ^ ℓ := by
    intro ℓ hℓ
    have hℓ2 : 2 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hℓ2c : ℓ ≤ 2 * c := (Finset.mem_Icc.mp hℓ).2
    have hcor := bm25_cor13_rcb_upper_bound (by omega : 1 ≤ ℓ) hp_b.1 hp_b.2 hε0 hε1
    -- Bound the base `((β / n) * 1048576 * (log((ℓ + 1) / ε) + 1) / p ^ ℓ) ≤ n ^ (-δ / 2)`.
    have hℓ1_le_n : ((ℓ + 1 : Nat) : ℝ) ≤ (n : ℝ) := by
      have hnat : ℓ + 1 ≤ 2 * c + 1 := by omega
      exact le_trans (by exact_mod_cast hnat) h2c1_le_n
    have hlog_ub : Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1 ≤ 6 * (c : ℝ) * Real.log (n : ℝ) := by
      have harg : ((ℓ + 1 : Nat) : ℝ) / ε ≤ (n : ℝ) ^ ((4 * c + 1 : Nat) : ℝ) := by
        dsimp [ε]
        rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hn_pos), neg_neg]
        calc ((ℓ + 1 : Nat) : ℝ) * (n : ℝ) ^ ((4 * c : Nat) : ℝ)
            ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((4 * c : Nat) : ℝ) := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_right hℓ1_le_n (le_of_lt (Real.rpow_pos_of_pos hn_pos _))
          _ = (n : ℝ) ^ ((4 * c + 1 : Nat) : ℝ) := by
              rw [← Real.rpow_add hn_pos]; congr 1; push_cast; ring
      have hlog1 : Real.log (((ℓ + 1 : Nat) : ℝ) / ε) ≤
          ((4 * c + 1 : Nat) : ℝ) * Real.log (n : ℝ) := by
        have hl := Real.log_le_log (by positivity) harg
        rwa [Real.log_rpow hn_pos] at hl
      have hc2R : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_ge2
      have h4c1 : ((4 * c + 1 : Nat) : ℝ) = 4 * (c : ℝ) + 1 := by push_cast; ring
      rw [h4c1] at hlog1
      nlinarith
    have hp_inv : (1 : ℝ) / p ^ ℓ ≤ (n : ℝ) ^ (δ / 2) := by
      have hp_eq : p ^ ℓ = (n : ℝ) ^ (-(2 * (ℓ : ℝ) / ((α : ℝ) - 1))) := by
        dsimp [p, erNegParam]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
        congr 1; ring
      rw [hp_eq, one_div, ← Real.rpow_neg (le_of_lt hn_pos), neg_neg]
      refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
      have hα_pos : (0 : ℝ) < (α : ℝ) - 1 := by
        have hα2 : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
        linarith
      rw [div_le_iff₀ hα_pos]
      have hℓR : (ℓ : ℝ) ≤ 2 * (c : ℝ) := by exact_mod_cast hℓ2c
      nlinarith
    have hbase : ((β : ℝ) / (n : ℝ)) *
        (1048576 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p ^ ℓ) ≤
        (n : ℝ) ^ (-(δ / 2)) := by
      have hc_le_α : (c : ℝ) ≤ (α : ℝ) := by
        have hαR : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
        nlinarith
      have hstep1 : 1048576 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p ^ ℓ ≤
          6291456 * (α : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (δ / 2) := by
        rw [div_eq_mul_one_div]
        have hnum : 1048576 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) ≤
            6291456 * (α : ℝ) * Real.log (n : ℝ) := by
          have h1 : 1048576 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) ≤
              1048576 * (6 * (c : ℝ) * Real.log (n : ℝ)) := by linarith
          nlinarith [show (0 : ℝ) ≤ Real.log (n : ℝ) by linarith]
        have hnum_nn : 0 ≤ 1048576 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) := by
          have hln0 : 0 ≤ Real.log (((ℓ + 1 : Nat) : ℝ) / ε) :=
            Real.log_nonneg ((one_le_div hε0).mpr (by
              have : (1 : ℝ) ≤ ((ℓ + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ + 1)
              linarith))
          positivity
        have hp0' : 0 < p := hp_b.1
        exact mul_le_mul hnum hp_inv (by positivity) (by positivity)
      calc ((β : ℝ) / (n : ℝ)) *
            (1048576 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p ^ ℓ)
          ≤ ((β : ℝ) / (n : ℝ)) * (6291456 * (α : ℝ) * Real.log (n : ℝ) * (n : ℝ) ^ (δ / 2)) :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
        _ = (6291456 * (α : ℝ) * (β : ℝ) * Real.log (n : ℝ)) *
              ((n : ℝ) ^ (δ / 2) / (n : ℝ)) := by ring
        _ ≤ (n : ℝ) ^ (1 - δ) * ((n : ℝ) ^ (δ / 2) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcond (by positivity)
        _ = (n : ℝ) ^ (-(δ / 2)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos,
              ← Real.rpow_add hn_pos]
            congr 1; ring
    calc ((β : ℝ) / (n : ℝ)) ^ ℓ * (RCB ℓ p ε : ℝ)
        ≤ ((β : ℝ) / (n : ℝ)) ^ ℓ *
            (1048576 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p ^ ℓ) ^ ℓ :=
          mul_le_mul_of_nonneg_left hcor (by positivity)
      _ = (((β : ℝ) / (n : ℝ)) *
            (1048576 * (Real.log (((ℓ + 1 : Nat) : ℝ) / ε) + 1) / p ^ ℓ)) ^ ℓ :=
          (mul_pow _ _ ℓ).symm
      _ ≤ ((n : ℝ) ^ (-(δ / 2))) ^ ℓ := by
          refine pow_le_pow_left₀ ?_ hbase ℓ
          have hln0 : 0 ≤ Real.log (((ℓ + 1 : Nat) : ℝ) / ε) :=
            Real.log_nonneg ((one_le_div hε0).mpr (by
              have : (1 : ℝ) ≤ ((ℓ + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ + 1)
              linarith))
          have hp0' := hp_b.1
          positivity
  have h14 := bm25_thm14_power_corollary (by omega) hc_ge2 hβn hp_b.1 hp_b.2
    (by linarith : 0 < δ / 2) (by linarith : δ / 2 ≤ 2) hγ13 hrcb C hWF hsol
  have hexp_ge : δ ^ 2 * (α : ℝ) / 64 ≤ (δ / 2) * (c : ℝ) := by
    have hα_half : (α : ℝ) / 2 ≤ (α : ℝ) - 1 := by
      have hα2 : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
      linarith
    have h1 : δ ^ 2 * ((α : ℝ) - 1) / 32 ≤ (δ / 2) * (c : ℝ) := by nlinarith
    have h2 : δ ^ 2 * (α : ℝ) / 64 ≤ δ ^ 2 * ((α : ℝ) - 1) / 32 := by nlinarith
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_ge) (by norm_num)) h14

/-- **BM '25 Theorem 3 (`GAP_{α,β}(n)` Monotone Circuit Lower Bound):**
Under the same hypotheses with `4 ≤ α`, every well-formed monotone circuit solving `GAP_{α,β}(n)`
has size at least `(1 / 12) * n ^ (δ² α / 64)`. -/
theorem bm25_thm3_gap_clique_lb {n α β : Nat} (hn : 3 ≤ n) (hα : 4 ≤ α) (hβ1 : 1 ≤ β)
    (hβn : β ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδα : 16 ≤ δ * ((α : ℝ) - 1))
    (hnδ : (3 : ℝ) ≤ (n : ℝ) ^ (δ / 2))
    (hcond : 6291456 * (α : ℝ) * (β : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 - δ))
    (C : MonotoneCircuit (n * n)) (hWF : C.WellFormed)
    (hgap : SolvesGapClique n α β C) :
    (1 : ℝ) / 12 * (n : ℝ) ^ (δ ^ 2 * (α : ℝ) / 64) ≤ (C.size : ℝ) :=
  bm25_thm3_dist_clique_lb hn (by omega) hβ1 hβn hδ0 hδ1 hδα hnδ hcond C hWF
    (solvesGapClique_implies_solvesDistClique (by omega) hα hβn hgap)

/-- **BM '25 Corollary 5 (Part 1 — Parameterized `Clique_k` Lower Bound `n^{Ω(δ² k)}` up to
`k ≤ n^{1/2 - δ/2} / √(C₀ log n)`):**
Every well-formed monotone circuit computing `kCliqueBool n k` has size at least
`(1 / 12) * n ^ (δ² k / 64)`. -/
theorem bm25_cor5_clique_k_lb {n k : Nat} (hn : 3 ≤ n) (hk : 4 ≤ k) (hkn : k ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hδk : 16 ≤ δ * ((k : ℝ) - 1))
    (hnδ : (3 : ℝ) ≤ (n : ℝ) ^ (δ / 2))
    (hcond : 6291456 * (k : ℝ) * (k : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 - δ))
    (C : MonotoneCircuit (n * n)) (hWF : C.WellFormed)
    (hcomp : ∀ G : UGraph n, C.eval (graphToAssign G) = kCliqueBool n k G) :
    (1 : ℝ) / 12 * (n : ℝ) ^ (δ ^ 2 * (k : ℝ) / 64) ≤ (C.size : ℝ) := by
  refine bm25_thm3_gap_clique_lb hn hk (by omega) hkn hδ0 hδ1 hδk hnδ hcond C hWF ?_
  exact ⟨fun G h => by rw [hcomp G, h], fun G h => by rw [hcomp G, h]⟩

/-- Elementary upper bound `Real.exp 2 ≤ 8`. -/
private theorem exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h16 : Real.exp (1 / 16 : ℝ) ≤ 16 / 15 := by
    have h := Real.add_one_le_exp (-(1 / 16 : ℝ))
    rw [Real.exp_neg] at h
    have hpos : 0 < Real.exp (1 / 16 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hpos)
    rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
    linarith
  have hpow32 : Real.exp 2 = (Real.exp (1 / 16 : ℝ)) ^ 32 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hpow32]
  calc (Real.exp (1 / 16 : ℝ)) ^ 32 ≤ (16 / 15 : ℝ) ^ 32 :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h16 32
    _ ≤ 8 := by norm_num

/-- **BM '25 Corollary 5 (Part 2 — Unrestricted `2^{Ω(√n / (log n)^{3/2})}` Monotone `Clique`
Lower Bound):**
Choosing `δ = 4 / Real.log n` and `k = ⌊√(n / (6291456 * Real.exp 4 * Real.log n))⌋`, for every
`n ≥ 3` satisfying `6291456 * Real.exp 4 * (32 * Real.log n + 16) ^ 2 * Real.log n ≤ n`,
there exists `4 ≤ k ≤ n` such that every well-formed monotone circuit computing `kCliqueBool n k`
has size at least `2 ^ (√n / (200000 * Real.log n * √(Real.log n)))` (breaking the 38-year
`2^{Ω̃(n^{1/3})}` barrier). -/
theorem bm25_cor5_clique_exp_sqrt_lb {n : Nat} (hn : 3 ≤ n)
    (hthresh : 6291456 * Real.exp 4 * (32 * Real.log (n : ℝ) + 16) ^ 2 * Real.log (n : ℝ) ≤
      (n : ℝ)) :
    ∃ k : Nat, 4 ≤ k ∧ k ≤ n ∧
      ∀ C : MonotoneCircuit (n * n), C.WellFormed →
        (∀ G : UGraph n, C.eval (graphToAssign G) = kCliqueBool n k G) →
        (2 : ℝ) ^ (Real.sqrt (n : ℝ) /
          (200000 * Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) ≤ (C.size : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) :=
    le_trans one_le_log_three (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have he4_le64 : Real.exp 4 ≤ 64 := by
    have h8 := exp_two_le_eight
    have h4eq : Real.exp 4 = (Real.exp 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [h4eq]
    nlinarith [Real.exp_pos 2]
  have hlog_ge4 : (4 : ℝ) ≤ Real.log (n : ℝ) := by
    have he4_ge1 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    have hsq_ge : (256 : ℝ) ≤ (32 * Real.log (n : ℝ) + 16) ^ 2 := by nlinarith
    have hprod1 : (6291456 : ℝ) * 256 ≤
        6291456 * Real.exp 4 * (32 * Real.log (n : ℝ) + 16) ^ 2 := by
      have h1 : (6291456 : ℝ) ≤ 6291456 * Real.exp 4 := by nlinarith
      nlinarith
    have hn64 : (64 : ℝ) ≤ (n : ℝ) := by nlinarith
    have hlog := Real.log_le_log (Real.exp_pos 4) (le_trans he4_le64 hn64)
    rwa [Real.log_exp] at hlog
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let δ : ℝ := 4 / Real.log (n : ℝ)
  have hδ0 : 0 < δ := div_pos (by norm_num) hlog_pos
  have hδ1 : δ ≤ 1 := (div_le_one hlog_pos).mpr hlog_ge4
  let rad : ℝ := (n : ℝ) / (6291456 * Real.exp 4 * Real.log (n : ℝ))
  have hrad_ge : (32 * Real.log (n : ℝ) + 16) ^ 2 ≤ rad := by
    dsimp [rad]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsqrt_ge : 32 * Real.log (n : ℝ) + 16 ≤ Real.sqrt rad := by
    have h := Real.sqrt_le_sqrt hrad_ge
    rwa [Real.sqrt_sq (by linarith)] at h
  let k : Nat := Nat.floor (Real.sqrt rad)
  have hk_ge_real : Real.sqrt rad - 1 ≤ (k : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt rad)
    dsimp [k]; linarith
  have hk_le_real : (k : ℝ) ≤ Real.sqrt rad := Nat.floor_le (Real.sqrt_nonneg _)
  have hk4 : 4 ≤ k := Nat.le_floor (show ((4 : Nat) : ℝ) ≤ Real.sqrt rad by norm_num; linarith)
  have hkn : k ≤ n := by
    have hrad_le_n : rad ≤ (n : ℝ) := by
      dsimp [rad]
      refine div_le_self (le_of_lt hn_pos) ?_
      have he4 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
      nlinarith
    have hsq_le : Real.sqrt rad ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hle : rad ≤ (n : ℝ) ^ 2 := by nlinarith
      calc Real.sqrt rad ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
        _ = (n : ℝ) := Real.sqrt_sq (le_of_lt hn_pos)
    have hnat : (k : ℝ) ≤ (n : ℝ) := le_trans hk_le_real hsq_le
    exact_mod_cast hnat
  refine ⟨k, hk4, hkn, fun C hWF hcomp => ?_⟩
  have hδk : 16 ≤ δ * ((k : ℝ) - 1) := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog_pos]
    linarith
  have hnδ : (3 : ℝ) ≤ (n : ℝ) ^ (δ / 2) := by
    have heq : (n : ℝ) ^ (δ / 2) = Real.exp 2 := by
      rw [Real.rpow_def_of_pos hn_pos]
      congr 1; dsimp [δ]; field_simp [ne_of_gt hlog_pos]; ring
    rw [heq]
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have hcond : 6291456 * (k : ℝ) * (k : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 - δ) := by
    have hrpow : (n : ℝ) ^ (1 - δ) = (n : ℝ) / Real.exp 4 := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
      congr 1
      rw [Real.rpow_def_of_pos hn_pos]
      congr 1; dsimp [δ]; field_simp [ne_of_gt hlog_pos]
    rw [hrpow]
    have hk2 : (k : ℝ) * (k : ℝ) ≤ rad := by
      calc (k : ℝ) * (k : ℝ) ≤ Real.sqrt rad * Real.sqrt rad :=
            mul_le_mul hk_le_real hk_le_real (Nat.cast_nonneg k) (Real.sqrt_nonneg _)
        _ = rad := Real.mul_self_sqrt (by positivity)
    calc 6291456 * (k : ℝ) * (k : ℝ) * Real.log (n : ℝ)
        = 6291456 * Real.log (n : ℝ) * ((k : ℝ) * (k : ℝ)) := by ring
      _ ≤ 6291456 * Real.log (n : ℝ) * rad :=
          mul_le_mul_of_nonneg_left hk2 (by positivity)
      _ = (n : ℝ) / Real.exp 4 := by
          dsimp [rad]
          have hden : 6291456 * Real.exp 4 * Real.log (n : ℝ) ≠ 0 := by positivity
          field_simp [hden]
  have hlb := bm25_cor5_clique_k_lb hn hk4 hkn hδ0 hδ1 hδk hnδ hcond C hWF hcomp
  have hpow_exp : (n : ℝ) ^ (δ ^ 2 * (k : ℝ) / 64) =
      Real.exp ((k : ℝ) / (4 * Real.log (n : ℝ))) := by
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1; dsimp [δ]; field_simp [ne_of_gt hlog_pos]; ring
  rw [hpow_exp] at hlb
  have hsqrt_rad : Real.sqrt rad =
      Real.sqrt (n : ℝ) / (Real.sqrt (6291456 * Real.exp 4) * Real.sqrt (Real.log (n : ℝ))) := by
    dsimp [rad]
    rw [Real.sqrt_div (le_of_lt hn_pos), Real.sqrt_mul (by positivity)]
  have hconst_le : Real.sqrt (6291456 * Real.exp 4) ≤ 25000 := by
    have hsq : 6291456 * Real.exp 4 ≤ (25000 : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt (6291456 * Real.exp 4) ≤ Real.sqrt ((25000 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 25000 := Real.sqrt_sq (by norm_num)
  have hlog12 : Real.log 12 ≤ 4 := by
    have h12 : (12 : ℝ) ≤ Real.exp 4 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h16 : (16 : ℝ) ≤ (Real.exp 1) ^ 4 := by
        calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2e 4
      rw [← Real.exp_nat_mul] at h16
      norm_num at h16; linarith
    have hl := Real.log_le_log (by norm_num) h12
    rwa [Real.log_exp] at hl
  let E : ℝ := Real.sqrt (n : ℝ) / (200000 * Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))
  have hE_nn : 0 ≤ E := by positivity
  have hE_le : E ≤ Real.sqrt rad / (8 * Real.log (n : ℝ)) := by
    dsimp [E]
    rw [hsqrt_rad, div_div]
    refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) ?_
    have hmul : Real.sqrt (6291456 * Real.exp 4) * Real.sqrt (Real.log (n : ℝ)) *
        (8 * Real.log (n : ℝ)) =
        (8 * Real.sqrt (6291456 * Real.exp 4)) *
          (Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by ring
    rw [hmul]
    have hlog_sq_pos : 0 < Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by positivity
    nlinarith
  have hexp_gap : E + Real.log 12 ≤ (k : ℝ) / (4 * Real.log (n : ℝ)) := by
    have hdiff : Real.sqrt rad / (8 * Real.log (n : ℝ)) + 4 ≤ (k : ℝ) / (4 * Real.log (n : ℝ)) := by
      have hnum : Real.sqrt rad + 32 * Real.log (n : ℝ) ≤ 2 * (k : ℝ) := by linarith
      have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 8 * Real.log (n : ℝ))
      have hrew1 : (Real.sqrt rad + 32 * Real.log (n : ℝ)) / (8 * Real.log (n : ℝ)) =
          Real.sqrt rad / (8 * Real.log (n : ℝ)) + 4 := by
        field_simp [ne_of_gt hlog_pos]; ring
      have hrew2 : 2 * (k : ℝ) / (8 * Real.log (n : ℝ)) = (k : ℝ) / (4 * Real.log (n : ℝ)) := by
        field_simp [ne_of_gt hlog_pos]; ring
      linarith
    linarith
  have hexp_lb : Real.exp E ≤ (1 : ℝ) / 12 * Real.exp ((k : ℝ) / (4 * Real.log (n : ℝ))) := by
    have h1 := Real.exp_le_exp.mpr hexp_gap
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
    linarith
  have h2_le_exp : (2 : ℝ) ^ E ≤ Real.exp E := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] :
        (2 : ℝ) ≤ Real.exp 1)
      rwa [Real.log_exp] at h
    nlinarith
  exact le_trans h2_le_exp (le_trans hexp_lb hlb)

/-- Existential asymptotic form of Corollary 5: for every `n ≥ 10 ^ 30`, there exists a clique size
`4 ≤ k ≤ n` whose monotone circuit complexity is at least
`2 ^ (√n / (200000 * Real.log n * √(Real.log n)))`. -/
theorem bm25_cor5_clique_exp_sqrt_asymptotic :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      ∃ k : Nat, 4 ≤ k ∧ k ≤ n ∧
        ∀ C : MonotoneCircuit (n * n), C.WellFormed →
          (∀ G : UGraph n, C.eval (graphToAssign G) = kCliqueBool n k G) →
          (2 : ℝ) ^ (Real.sqrt (n : ℝ) /
            (200000 * Real.log (n : ℝ) * Real.sqrt (Real.log (n : ℝ)))) ≤ (C.size : ℝ) := by
  refine ⟨10 ^ 30, fun n hn => ?_⟩
  have hn3 : 3 ≤ n := le_trans (by norm_num) hn
  refine bm25_cor5_clique_exp_sqrt_lb hn3 ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) :=
    le_trans one_le_log_three (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
  -- Prove `Real.log n ≤ 6 * n ^ (1 / 6)` via `log(x) ≤ x - 1` at `x = n ^ (1 / 6)`.
  have hlog_sixth : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
    have hpos6 : 0 < (n : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hn_pos _
    have hl := Real.log_le_sub_one_of_pos hpos6
    rw [Real.log_rpow hn_pos] at hl
    linarith
  have hlog_cube : (Real.log (n : ℝ)) ^ 3 ≤ 216 * Real.sqrt (n : ℝ) := by
    have hcube : (Real.log (n : ℝ)) ^ 3 ≤ (6 * (n : ℝ) ^ ((1 : ℝ) / 6)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hlog_sixth 3
    have hrpow : ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 3 = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos), Real.sqrt_eq_rpow]
      congr 1; norm_num
    rw [mul_pow, hrpow] at hcube
    norm_num at hcube ⊢
    exact hcube
  have hquad : (32 * Real.log (n : ℝ) + 16) ^ 2 * Real.log (n : ℝ) ≤
      2304 * (Real.log (n : ℝ)) ^ 3 := by
    have h48 : 32 * Real.log (n : ℝ) + 16 ≤ 48 * Real.log (n : ℝ) := by linarith
    have hsq : (32 * Real.log (n : ℝ) + 16) ^ 2 ≤ (48 * Real.log (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h48 2
    have hmul := mul_le_mul_of_nonneg_right hsq (by linarith : 0 ≤ Real.log (n : ℝ))
    linarith [show (48 * Real.log (n : ℝ)) ^ 2 * Real.log (n : ℝ) =
      2304 * (Real.log (n : ℝ)) ^ 3 by ring]
  have he4_le64 : Real.exp 4 ≤ 64 := by
    have h8 := exp_two_le_eight
    have h4eq : Real.exp 4 = (Real.exp 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [h4eq]; nlinarith [Real.exp_pos 2]
  have hsqrt_big : (10 ^ 15 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hn_real : ((10 ^ 15 : ℝ)) ^ 2 ≤ (n : ℝ) := by
      have : (10 ^ 30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      norm_num at this ⊢
      linarith
    calc (10 ^ 15 : ℝ) = Real.sqrt ((10 ^ 15 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn_real
  have hsqrt_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hn_pos)
  calc 6291456 * Real.exp 4 * (32 * Real.log (n : ℝ) + 16) ^ 2 * Real.log (n : ℝ)
      = (6291456 * Real.exp 4) * ((32 * Real.log (n : ℝ) + 16) ^ 2 * Real.log (n : ℝ)) := by ring
    _ ≤ (6291456 * 64) * (2304 * (Real.log (n : ℝ)) ^ 3) :=
        mul_le_mul (by linarith) hquad (by positivity) (by positivity)
    _ ≤ (6291456 * 64) * (2304 * (216 * Real.sqrt (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (10 ^ 15 : ℝ) * Real.sqrt (n : ℝ) := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
    _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_big (Real.sqrt_nonneg _)
    _ = (n : ℝ) := hsqrt_sq

/-- Exact `G_{n, 1/2}` instantiation: at `n = 2 ^ m` (`1 ≤ m`) and `α = 2 * m + 1`,
`erNegParam n α = 1 / 2`. -/
theorem erNegParam_two_pow_eq_half {m : Nat} (hm : 1 ≤ m) :
    erNegParam (2 ^ m) (2 * m + 1) = 1 / 2 := by
  unfold erNegParam
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcast : ((2 ^ m : Nat) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hα : ((2 * m + 1 : Nat) : ℝ) - 1 = 2 * (m : ℝ) := by push_cast; ring
  rw [hcast, hα, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : (m : ℝ) * (-(2 : ℝ) / (2 * (m : ℝ))) = -1 := by
    field_simp [ne_of_gt hm_pos]
  rw [hexp, Real.rpow_neg_one]
  norm_num

/-- **BM '25 `G_{n, 1/2}` Superpolynomial Monotone Lower Bound (`β ≤ n / 2^{ω(√(log n))}`):**
For every polynomial degree `d : Nat`, every `m ≥ max 4 ((8 * (d + 2)) ^ 2)`, setting `n = 2 ^ m`,
`α = 2 * m + 1` (so `T_α^- = G_{n, 1/2}` exactly), and any `1 ≤ β ≤ n` satisfying
`6291456 * (2 * m + 1) * β * (m * Real.log 2) ≤ n / 2 ^ (8 * (d + 2) * √m)`,
every well-formed monotone circuit distinguishing `G_{n, 1/2}` from `T_β^+` has size strictly
exceeding `n ^ d`. -/
theorem bm25_g_n_half_superpoly_lb (d m β : Nat)
    (hm4 : 4 ≤ m) (hmd : (8 * (d + 2)) ^ 2 ≤ m)
    (hβ1 : 1 ≤ β) (hβn : β ≤ 2 ^ m)
    (hβ_ub : 6291456 * ((2 * m + 1 : Nat) : ℝ) * (β : ℝ) * ((m : ℝ) * Real.log 2) ≤
      ((2 ^ m : Nat) : ℝ) / (2 : ℝ) ^ ((8 * (d + 2) : ℝ) * Real.sqrt (m : ℝ)))
    (C : MonotoneCircuit (2 ^ m * 2 ^ m)) (hWF : C.WellFormed)
    (hsol : SolvesDistCliqueAt (2 ^ m) (1 / 2) β C) :
    ((2 ^ m : Nat) : ℝ) ^ d < (C.size : ℝ) := by
  let n : Nat := 2 ^ m
  let α : Nat := 2 * m + 1
  have hn16 : 16 ≤ n := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
  have hn3 : 3 ≤ n := by omega
  have hα2 : 2 ≤ α := by dsimp [α]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_ge : (8 * (d + 2) : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have hsq : ((8 * (d + 2) : ℝ)) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hmd
    calc (8 * (d + 2) : ℝ) = Real.sqrt (((8 * (d + 2) : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hsq
  let δ : ℝ := (8 * (d + 2) : ℝ) / Real.sqrt (m : ℝ)
  have hδ0 : 0 < δ := div_pos (by positivity) hsqrt_pos
  have hδ1 : δ ≤ 1 := (div_le_one hsqrt_pos).mpr hsqrt_ge
  have hδα : 16 ≤ δ * ((α : ℝ) - 1) := by
    have hα_sub : (α : ℝ) - 1 = 2 * (m : ℝ) := by dsimp [α]; push_cast; ring
    rw [hα_sub]
    have hrew : δ * (2 * (m : ℝ)) = 16 * ((d + 2 : Nat) : ℝ) * Real.sqrt (m : ℝ) := by
      dsimp [δ]
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (le_of_lt hm_pos)
      field_simp [ne_of_gt hsqrt_pos]
      push_cast; nlinarith
    rw [hrew]
    have hd2 : (2 : ℝ) ≤ ((d + 2 : Nat) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 2)
    have hsm1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ m))
    nlinarith
  have hn_cast : (n : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
    dsimp [n]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hlogn : Real.log (n : ℝ) = (m : ℝ) * Real.log 2 := by
    rw [hn_cast, Real.log_rpow (by norm_num)]
  have hnδ : (3 : ℝ) ≤ (n : ℝ) ^ (δ / 2) := by
    rw [hn_cast, ← Real.rpow_mul (by norm_num)]
    have hexp : (2 : ℝ) ≤ (m : ℝ) * (δ / 2) := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (le_of_lt hm_pos)
      have hrew : (m : ℝ) * (δ / 2) = 4 * ((d + 2 : Nat) : ℝ) * Real.sqrt (m : ℝ) := by
        dsimp [δ]; field_simp [ne_of_gt hsqrt_pos]; push_cast; nlinarith
      rw [hrew]
      have hd2 : (2 : ℝ) ≤ ((d + 2 : Nat) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 2)
      have hsm1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ m))
      nlinarith
    calc (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((m : ℝ) * (δ / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hcond : 6291456 * (α : ℝ) * (β : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 - δ) := by
    rw [hlogn]
    have hrhs : (n : ℝ) ^ (1 - δ) =
        ((2 ^ m : Nat) : ℝ) / (2 : ℝ) ^ ((8 * (d + 2) : ℝ) * Real.sqrt (m : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
      congr 1
      rw [hn_cast, ← Real.rpow_mul (by norm_num)]
      congr 1
      dsimp [δ]
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (le_of_lt hm_pos)
      field_simp [ne_of_gt hsqrt_pos]
      nlinarith
    rw [hrhs]
    exact hβ_ub
  have hsol' : SolvesDistClique n α β C := by
    unfold SolvesDistClique
    rwa [erNegParam_two_pow_eq_half (by omega)]
  have hlb := bm25_thm3_dist_clique_lb hn3 hα2 hβ1 hβn hδ0 hδ1 hδα hnδ hcond C hWF hsol'
  have hexp_ge : ((d + 2 : Nat) : ℝ) ≤ δ ^ 2 * (α : ℝ) / 64 := by
    have hα_ge : 2 * (m : ℝ) ≤ (α : ℝ) := by dsimp [α]; push_cast; linarith
    have hδsq : δ ^ 2 * (2 * (m : ℝ)) / 64 = 2 * ((d + 2 : Nat) : ℝ) ^ 2 := by
      dsimp [δ]
      rw [div_pow, Real.sq_sqrt (le_of_lt hm_pos)]
      field_simp [ne_of_gt hm_pos]
      push_cast; ring
    have hd2 : (2 : ℝ) ≤ ((d + 2 : Nat) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 2)
    have h1 : 2 * ((d + 2 : Nat) : ℝ) ^ 2 ≤ δ ^ 2 * (α : ℝ) / 64 := by
      rw [← hδsq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hα_ge (sq_nonneg δ)) (by norm_num)
    nlinarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hpow_ge : (n : ℝ) ^ (d + 2) ≤ (n : ℝ) ^ (δ ^ 2 * (α : ℝ) / 64) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_ge
  have hstrict : (n : ℝ) ^ d < (1 : ℝ) / 12 * (n : ℝ) ^ (d + 2) := by
    have hnd_pos : 0 < (n : ℝ) ^ d := by positivity
    have hn2 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have hsq : (12 : ℝ) < (n : ℝ) ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith
  exact lt_of_lt_of_le hstrict (le_trans (mul_le_mul_of_nonneg_left hpow_ge (by norm_num)) hlb)

end PNP.BM25RobustCliqueSunflowerApproximationCore
