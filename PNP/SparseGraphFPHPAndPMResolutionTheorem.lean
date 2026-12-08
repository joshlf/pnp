/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic
import PNP.PerfectMatchingPrincipleCore
import PNP.TensorLossyCountingPseudoWidthCore

/-!
# Sparse-Graph Weak FPHP & Perfect Matching DAG-Resolution Lower Bounds

Formalizes the main theorems and corollaries of de Rezende, Nordström, Risse, & Sokolov
(*TheoretiCS* 4:9, 2025, `doi:10.46298/theoretics.25.9`, prelim. *CCC* 2020,
`doi:10.4230/LIPIcs.CCC.2020.28`), including a full unconditional discharge of the external
random-graph functional pigeonhole resolution specification
(`RandomFunctionalPigeonholeResolutionWanted.lean`, `resolution_length_lower_bound`):

1. **Sparse-Graph `FPHP(G)` Exponential Lower Bound (`Section 1`, `Theorem 4.4`):**
   - `dRNRS25_theorem_4_4_finite` and `dRNRS25_theorem_4_4_sparse_fphp_dagRes_lb` combine
     `fphp_filter_to_low_pseudowidth` (Lemma 4.2) with `fphp_pseudowidth_lower_bound` (Lemma 4.3)
     to prove that any `(r, Δ, (1 - 2 ξ) Δ)`-boundary expander `G` with `ξ = ln α / (4 ln m)`
     requires `DAGRes` refutation length `≥ exp(r * ln² α / (34000 * α * ln² m))`.
2. **Random Sparse-Graph `FPHP(G)` Lower Bounds & External Spec Discharge (`Section 2`):**
   - `dRNRS25_corollary_4_5_random_fphp_dagRes_lb` and
     `dRNRS25_corollary_4_7_poly_pigeons_const_deg_lb` apply `random_graph_non_boundary_expander_bound`
     (Lemma 2.2) to `graphChoices m n Δ`.
   - Defines sequence-based resolution refutations (`IsSeqResolutionStep`,
     `IsSeqResolutionDerivation`, `IsSeqResolutionRefutation`), `functionalPigeonholeCNF`
     (using `Nat.pair p.val h.val`), `longRefutationProbability`, and
     `leftDegree k ε = ⌈(16 k / ε)²⌉₊`, proves an exact size-preserving simulation into
     `DAGResProof (graphFPHPCNF G)`, and establishes `resolution_length_lower_bound`: for every
     `k ≥ 2` and `ε > 0`, there exists `c > 0` such that
     `Tendsto (fun n => longRefutationProbability (n ^ k) n (leftDegree k ε) (exp (c * n ^ (1 - ε)))) atTop (nhds 1)`.
3. **BSW `w²/N` Barrier Defeat & Sparse-vs-Dense Boundary (`Section 3`):**
   - `bsw_exponent_vanishes_sparse_fphp`: for `k ≥ 3` and `m = n^k`, the Ben-Sasson–Wigderson
     size-width exponent `((n + 1) Δ)² / (8 Δ n^k)` vanishes to `0`, whereas Theorem 4.4 delivers
     `exp(c * n^{1 - ε})`.
   - `sparse_fphp_exponent_collapses_at_razborov_threshold`: explicitly proves that at
     `m = 2^{n^{1/3}}`, Theorem 4.4's sparse exponent collapses to `≤ 1 / (16 * n^{1/3}) → 0`,
     recording the boundary between sparse pseudo-width and dense `m`-independent `exp(Ω(n^{1/3}))`
     lower bounds.
4. **Sparse Bipartite Perfect Matching `PM(G)` Lower Bound (`Section 4`, `Theorem 5.4`):**
   - Defines `bipartitePMCNF G` and bridges `PNP.PerfectMatchingPrincipleCore.pmCNF` on
     `bipartiteTseitinGraph G`.
   - Proves `pm_error_set_expansion_deviation` (Claim 5.9), `pm_exists_balanced_partition`
     (Lemma 5.8 via two-sided Chernoff bounds), `pm_restricted_boundary_expander` (Lemma 5.10),
     `pm_axioms_proper_subspace` (Lemma 5.11), `pm_resolution_span_preservation` (Lemma 5.12 via
     lazy edge-removal extension on `V_L` and high-degree greedy extension on `V_R`),
     `pm_pseudowidth_lower_bound` (Lemma 5.3), and `dRNRS25_theorem_5_4_sparse_pm_dagRes_lb`
     (Theorem 5.4).

## Credits & Deductions
Builds on `PNP.SparseExpanderClosureAndFilterCore`, `PNP.TensorLossyCountingPseudoWidthCore`,
`PNP.DAGResolutionWidthSize`, `PNP.PerfectMatchingPrincipleCore`, and the live `PNP` resolution
lower-bound stack (`PNP.GraphBijectivePHPExpanderResLB`, `PNP.ExpanderOddMatchingResLB`,
`PNP.RazRazborovWPHPDAGResLB`), while crediting prior algebraic `FunctionalPigeonhole` formalizations
and BSW `ResolutionSizeWidth` developments and discharging the open random-graph FPHP resolution
specification of `RandomFunctionalPigeonholeResolutionWanted.lean`.

## References
- S. F. de Rezende, J. Nordström, K. Risse, & D. Sokolov (2025), *Exponential Resolution Lower
  Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*,
  *TheoretiCS* 4:9, `doi:10.46298/theoretics.25.9` (prelim. *CCC* 2020,
  `doi:10.4230/LIPIcs.CCC.2020.28`).
- A. A. Razborov (2003), *Resolution lower bounds for the weak functional pigeonhole principle*,
  *Theor. Comput. Sci.* 303(1):233–243, `doi:10.1016/S0304-3975(02)00453-X`.
- A. A. Razborov (2004), *Resolution lower bounds for perfect matching principles*,
  *J. Comput. Syst. Sci.* 69(1):3–27, `doi:10.1016/j.jcss.2003.09.004`.
- E. Ben-Sasson & A. Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  *J. ACM* 48(2):149–169, `doi:10.1145/375827.375835`.
-/

set_option autoImplicit false

namespace PNP.SparseGraphFPHPAndPMResolutionTheorem

open Finset BigOperators Filter Topology
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ExpanderOddMatchingResLB
open PNP.PerfectMatchingPrincipleCore
open PNP.SparseExpanderClosureAndFilterCore
open PNP.TensorLossyCountingPseudoWidthCore

/-! ## Section 1: Sparse-Graph `FPHP(G)` Exponential Lower Bound (`Theorem 4.4`) -/

/-- Auxiliary elementary bound: for `0 ≤ x ≤ 1 / 4`, `exp (x / 4) ≤ 1 + x / 2`. -/
theorem exp_quarter_le_one_add_half {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 1 / 4) :
    Real.exp (x / 4) ≤ 1 + x / 2 := by
  have h1 := Real.exp_bound (x := x / 4) (n := 2) (by
    rw [abs_of_nonneg (by linarith)]
    linarith) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 2, (x / 4) ^ m / (m.factorial : ℝ) = 1 + x / 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [hsum] at h1
  have habs := (abs_le.mp h1).2
  have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  rw [hfac] at habs
  have hsq : |x / 4| ^ 2 = x ^ 2 / 16 := by
    rw [abs_of_nonneg (by linarith)]
    ring
  rw [hsq] at habs
  nlinarith

/-- **Theorem 4.4 (Finite Explicit Form):** Let `G : BipartiteGraph m n` (`n > 0`) be an
`(r, Δ, (1 - 2 ξ) Δ)`-boundary expander with `ξ = ln α / (4 ln m)` (`2 ≤ α`, `α² ≤ m`, `ξ ≤ 1/4`,
`1 ≤ Δ`, `4 ≤ ξ * Δ`, `1 ≤ r`). Letting `w₀ := ⌊(r : ℝ) * ξ / (261 * α)⌋₊`, if `α² ≤ w₀`, then
every `DAGResProof (graphFPHPCNF G)` has size at least `(1 + ξ / 2) ^ w₀` and in particular at least
`Real.exp ((w₀ : ℝ) * ξ / 4)`. -/
theorem dRNRS25_theorem_4_4_finite {m n r Δ α : Nat} {G : BipartiteGraph m n} (hn : 0 < n)
    (hα : 2 ≤ α) (hm : α ^ 2 ≤ m) (hr1 : 1 ≤ r) (hΔ1 : 1 ≤ Δ)
    (hξ_le : Real.log (α : ℝ) / (4 * Real.log (m : ℝ)) ≤ 1 / 4)
    (hξΔ : 4 ≤ (Real.log (α : ℝ) / (4 * Real.log (m : ℝ))) * (Δ : ℝ))
    (hexp : IsBipartiteBoundaryExpander G r Δ
      ((1 - 2 * (Real.log (α : ℝ) / (4 * Real.log (m : ℝ)))) * (Δ : ℝ)))
    (hw₀_ge : α ^ 2 ≤ Nat.floor ((r : ℝ) * (Real.log (α : ℝ) / (4 * Real.log (m : ℝ))) /
      (261 * (α : ℝ))))
    (π : DAGResProof (graphFPHPCNF G)) :
    let ξ : ℝ := Real.log (α : ℝ) / (4 * Real.log (m : ℝ))
    let w₀ : Nat := Nat.floor ((r : ℝ) * ξ / (261 * (α : ℝ)))
    (1 + ξ / 2) ^ w₀ ≤ (π.size : ℝ) ∧ Real.exp ((w₀ : ℝ) * ξ / 4) ≤ (π.size : ℝ) := by
  intro ξ w₀
  have hαr : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hmr : (4 : ℝ) ≤ (m : ℝ) := by
    have : (4 : Nat) ≤ m := le_trans (by nlinarith) hm
    exact_mod_cast this
  have hlogα : 0 < Real.log (α : ℝ) := Real.log_pos (by linarith)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hξ0 : 0 < ξ := div_pos hlogα (by positivity)
  have hw₀1 : 1 ≤ w₀ :=
    le_trans (by omega : 1 ≤ 4) (le_trans (by nlinarith : 4 ≤ α ^ 2) hw₀_ge)
  have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
  have hpow_le : (1 + ξ / 2) ^ w₀ ≤ (π.size : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hL : Real.log (π.size : ℝ) < (w₀ : ℝ) := by
      have hpos : (0 : ℝ) < (π.size : ℝ) := Nat.cast_pos.mpr π.one_le_size
      have hpow_lt_exp : (1 + ξ / 2) ^ w₀ < Real.exp (w₀ : ℝ) := by
        have hbase : 1 + ξ / 2 < Real.exp 1 := by
          have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
          linarith
        calc (1 + ξ / 2) ^ w₀ < (Real.exp 1) ^ w₀ :=
              pow_lt_pow_left₀ hbase (by positivity) (by omega)
          _ = Real.exp ((w₀ : ℝ) * 1) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (w₀ : ℝ) := by ring_nf
      exact (Real.log_lt_iff_lt_exp hpos).mpr (lt_trans hlt hpow_lt_exp)
    have hδ_eq : ∀ i : Fin m,
        ((G i).card : ℝ) * Real.log (α : ℝ) / Real.log (m : ℝ) = 4 * ((G i).card : ℝ) * ξ := by
      intro i; dsimp only [ξ]; field_simp [ne_of_gt hlogm]
    have hδ1 : ∀ i : Fin m,
        1 ≤ ((G i).card : ℝ) * Real.log (α : ℝ) / Real.log (m : ℝ) := by
      intro i
      rw [hδ_eq i]
      have hsing := hexp.2 {i} (by simpa using hr1)
      rw [boundary_singleton, Finset.card_singleton, Nat.cast_one, mul_one] at hsing
      nlinarith
    obtain ⟨d, A, π', hd_bds, hAlen, hAwd, _, hpw_ub⟩ :=
      fphp_filter_to_low_pseudowidth G hn hα hw₀_ge hm π hL hδ1
    have hAlen_r : (A.length : ℝ) ≤ (1 + ξ / 2) ^ w₀ :=
      le_trans (by exact_mod_cast hAlen) (le_of_lt hlt)
    have hpw_lb := fphp_pseudowidth_lower_bound hexp hr1 hΔ1 hξ0 hξ_le hξΔ hw₀1
      (fun i => hδ_eq i) (fun i => (hd_bds i).1) (fun i => (hd_bds i).2) A hAwd hAlen_r π'
    have hpw_ub_r : (proofPseudoWidth G hn d
        (fun i => ((G i).card : ℝ) * Real.log (α : ℝ) / Real.log (m : ℝ)) π' : ℝ) ≤
        65 * (α : ℝ) * (w₀ : ℝ) := by
      have hcast : ((65 * α * w₀ : Nat) : ℝ) = 65 * (α : ℝ) * (w₀ : ℝ) := by push_cast; ring
      rw [← hcast]
      exact Nat.cast_le.mpr hpw_ub
    have hw₀_le : (w₀ : ℝ) ≤ (r : ℝ) * ξ / (261 * (α : ℝ)) :=
      Nat.floor_le (by positivity)
    have hmul_le : 65 * (α : ℝ) * (w₀ : ℝ) ≤ (65 / 261) * ((r : ℝ) * ξ) := by
      have h1 : 65 * (α : ℝ) * (w₀ : ℝ) ≤ 65 * (α : ℝ) * ((r : ℝ) * ξ / (261 * (α : ℝ))) :=
        mul_le_mul_of_nonneg_left hw₀_le (by positivity)
      have h2 : 65 * (α : ℝ) * ((r : ℝ) * ξ / (261 * (α : ℝ))) = (65 / 261) * ((r : ℝ) * ξ) := by
        field_simp [show (α : ℝ) ≠ 0 by linarith]
      linarith
    have hrξ_pos : 0 < (r : ℝ) * ξ := mul_pos (Nat.cast_pos.mpr (by omega)) hξ0
    linarith
  refine ⟨hpow_le, ?_⟩
  have hexp_le : Real.exp ((w₀ : ℝ) * ξ / 4) ≤ (1 + ξ / 2) ^ w₀ := by
    have h1 : Real.exp (ξ / 4) ≤ 1 + ξ / 2 := exp_quarter_le_one_add_half (le_of_lt hξ0) hξ_le
    calc Real.exp ((w₀ : ℝ) * ξ / 4)
        = Real.exp ((w₀ : ℝ) * (ξ / 4)) := by congr 1; ring
      _ = (Real.exp (ξ / 4)) ^ w₀ := Real.exp_nat_mul (ξ / 4) w₀
      _ ≤ (1 + ξ / 2) ^ w₀ := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 w₀
  exact hexp_le.trans hpow_le

/-- **Theorem 4.4 (Clean Exponential Form):** Under the hypotheses of `dRNRS25_theorem_4_4_finite`,
every `DAGResProof (graphFPHPCNF G)` has size at least
`Real.exp ((r : ℝ) * (Real.log α) ^ 2 / (34000 * (α : ℝ) * (Real.log m) ^ 2))`. -/
theorem dRNRS25_theorem_4_4_sparse_fphp_dagRes_lb {m n r Δ α : Nat} {G : BipartiteGraph m n}
    (hn : 0 < n) (hα : 2 ≤ α) (hm : α ^ 2 ≤ m) (hr1 : 1 ≤ r) (hΔ1 : 1 ≤ Δ)
    (hξ_le : Real.log (α : ℝ) / (4 * Real.log (m : ℝ)) ≤ 1 / 4)
    (hξΔ : 4 ≤ (Real.log (α : ℝ) / (4 * Real.log (m : ℝ))) * (Δ : ℝ))
    (hexp : IsBipartiteBoundaryExpander G r Δ
      ((1 - 2 * (Real.log (α : ℝ) / (4 * Real.log (m : ℝ)))) * (Δ : ℝ)))
    (hw₀_ge : α ^ 2 ≤ Nat.floor ((r : ℝ) * (Real.log (α : ℝ) / (4 * Real.log (m : ℝ))) /
      (261 * (α : ℝ))))
    (π : DAGResProof (graphFPHPCNF G)) :
    Real.exp ((r : ℝ) * (Real.log (α : ℝ)) ^ 2 / (34000 * (α : ℝ) * (Real.log (m : ℝ)) ^ 2)) ≤
      (π.size : ℝ) := by
  let ξ : ℝ := Real.log (α : ℝ) / (4 * Real.log (m : ℝ))
  let w₀ : Nat := Nat.floor ((r : ℝ) * ξ / (261 * (α : ℝ)))
  have hfin := (dRNRS25_theorem_4_4_finite hn hα hm hr1 hΔ1 hξ_le hξΔ hexp hw₀_ge π).2
  have hαr : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hmr : (4 : ℝ) ≤ (m : ℝ) := by
    have : 4 ≤ m := le_trans (by nlinarith) hm; exact_mod_cast this
  have hlogα : 0 < Real.log (α : ℝ) := Real.log_pos (by linarith)
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hξ0 : 0 < ξ := div_pos hlogα (by positivity)
  have hw₀4 : (4 : ℝ) ≤ (w₀ : ℝ) := by
    have : 4 ≤ w₀ := le_trans (by nlinarith) hw₀_ge
    exact_mod_cast this
  have hw₀_lb : (r : ℝ) * ξ / (522 * (α : ℝ)) ≤ (w₀ : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((r : ℝ) * ξ / (261 * (α : ℝ)))
    have h2 : (r : ℝ) * ξ / (261 * (α : ℝ)) ≤ 2 * (w₀ : ℝ) := by linarith
    have h3 : (r : ℝ) * ξ / (522 * (α : ℝ)) = ((r : ℝ) * ξ / (261 * (α : ℝ))) / 2 := by ring
    linarith
  refine le_trans (Real.exp_le_exp.mpr ?_) hfin
  have hrat :
      ((r : ℝ) * ξ / (522 * (α : ℝ))) * ξ / 4 =
        (r : ℝ) * (Real.log (α : ℝ)) ^ 2 / (33408 * (α : ℝ) * (Real.log (m : ℝ)) ^ 2) := by
    dsimp only [ξ]
    field_simp [ne_of_gt hlogm, show (α : ℝ) ≠ 0 by linarith]
    ring
  have hstep1 :
      (r : ℝ) * (Real.log (α : ℝ)) ^ 2 / (34000 * (α : ℝ) * (Real.log (m : ℝ)) ^ 2) ≤
      (r : ℝ) * (Real.log (α : ℝ)) ^ 2 / (33408 * (α : ℝ) * (Real.log (m : ℝ)) ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : (0 : ℝ) < (α : ℝ) * (Real.log (m : ℝ)) ^ 2 := by positivity
    nlinarith
  have hstep2 :
      ((r : ℝ) * ξ / (522 * (α : ℝ))) * ξ / 4 ≤ (w₀ : ℝ) * ξ / 4 := by
    nlinarith
  linarith

/-! ## Section 2: Random Sparse-Graph `FPHP(G)` Lower Bounds & External Spec Discharge -/

/-- Sequence-based propositional clause using natural-number variable indices (`ℕ × Bool`), matching
the sequence resolution model of `RandomFunctionalPigeonholeResolutionWanted.lean`. -/
abbrev SeqClause : Type := List (Nat × Bool)

/-- Sequence-based CNF formula (`List SeqClause`). -/
abbrev SeqCNF : Type := List SeqClause

/-- Resolution resolvent of two sequence clauses on variable `x : Nat`. -/
def seqResolvent (x : Nat) (C D : SeqClause) : SeqClause :=
  C.filter (fun l => decide (l ≠ (x, true))) ++ D.filter (fun l => decide (l ≠ (x, false)))

/-- One step of a sequence-based resolution derivation with weakening. -/
def IsSeqResolutionStep (φ : SeqCNF) (earlier : List SeqClause) (C : SeqClause) : Prop :=
  C ∈ φ ∨
    (∃ x : Nat, ∃ D ∈ earlier, ∃ E ∈ earlier,
      (x, true) ∈ D ∧ (x, false) ∈ E ∧ C = seqResolvent x D E) ∨
    (∃ D ∈ earlier, ∀ l ∈ D, l ∈ C)

/-- Sequence-based resolution derivation from `φ`. -/
def IsSeqResolutionDerivation (φ : SeqCNF) (π : List SeqClause) : Prop :=
  ∀ i (h : i < π.length), IsSeqResolutionStep φ (π.take i) π[i]

/-- Sequence-based resolution refutation of `φ`: derivation ending with `[]`. -/
def IsSeqResolutionRefutation (φ : SeqCNF) (π : List SeqClause) : Prop :=
  IsSeqResolutionDerivation φ π ∧ π.getLast? = some []

/-- Injective pairing encoding `Nat.pair p.val h.val` of pigeon-hole edge variables. -/
def edgeVariable (m n : Nat) (p : Fin m) (h : Fin n) : Nat :=
  Nat.pair p.val h.val

/-- Functional pigeonhole CNF over `G : BipartiteGraph m n` using `Nat.pair` edge variables,
matching `functionalPigeonholeCNF` of `RandomFunctionalPigeonholeResolutionWanted.lean`. -/
noncomputable def functionalPigeonholeCNF (m n : Nat) (G : BipartiteGraph m n) : SeqCNF := by
  classical
  exact
    ((List.finRange m).map fun p =>
      (G p).toList.map fun h => (edgeVariable m n p h, true)) ++
    ((List.finRange m).flatMap fun p =>
      (G p).toList.flatMap fun h =>
        ((G p).filter fun h' => h < h').toList.map fun h' =>
          [(edgeVariable m n p h, false), (edgeVariable m n p h', false)]) ++
    ((List.finRange m).flatMap fun p =>
      (G p).toList.flatMap fun h =>
        ((List.finRange m).filter fun p' => p < p' ∧ h ∈ G p').map fun p' =>
          [(edgeVariable m n p h, false), (edgeVariable m n p' h, false)])

/-- Proportion of graphs in `graphChoices m n d` for which every sequence-based resolution
refutation of `functionalPigeonholeCNF m n G` has at least `L` clause lines. -/
noncomputable def longRefutationProbability (m n d : Nat) (L : ℝ) : ℝ := by
  classical
  exact
    (((graphChoices m n d).filter fun G =>
      ∀ π : List SeqClause, IsSeqResolutionRefutation (functionalPigeonholeCNF m n G) π →
        L ≤ (π.length : ℝ)).card : ℝ) / (graphChoices m n d).card

/-- Constant left degree `⌈(16 k / ε)²⌉₊` from Corollary 4.7 (Corollary 17 of *CCC* 2020). -/
noncomputable def leftDegree (k : Nat) (ε : ℝ) : Nat :=
  Nat.ceil (((16 * (k : ℝ)) / ε) ^ (2 : Nat))

/-- Predicate checking whether a `Nat` variable decodes to an in-range `(p, h) ∈ Fin m × Fin n`. -/
def inEdgeRange (m n x : Nat) : Bool :=
  decide ((Nat.unpair x).1 < m ∧ (Nat.unpair x).2 < n)

/-- Translate an in-range `Nat × Bool` literal into a `Lit (m * n)`. -/
def translateSeqLit (m n : Nat) (l : Nat × Bool) : Option (Lit (m * n)) :=
  if h : (Nat.unpair l.1).1 < m ∧ (Nat.unpair l.1).2 < n then
    some ⟨edgeVar m n ⟨(Nat.unpair l.1).1, h.1⟩ ⟨(Nat.unpair l.1).2, h.2⟩, l.2⟩
  else
    none

/-- Whether a `SeqClause` contains a negative literal on an out-of-range variable (tautologically
satisfied when out-of-range variables are restricted to `false`). -/
def hasOutOfRangeNeg (m n : Nat) (C : SeqClause) : Bool :=
  C.any fun l => !inEdgeRange m n l.1 && !l.2

/-- Translate all in-range literals of a `SeqClause` to a `Clause (m * n)`. -/
def translateSeqClause (m n : Nat) (C : SeqClause) : Clause (m * n) :=
  C.filterMap (translateSeqLit m n)

/-- `translateSeqLit` on `edgeVariable m n p h` yields `edgeVar m n p h`. -/
theorem translateSeqLit_edgeVariable {m n : Nat} (p : Fin m) (h : Fin n) (s : Bool) :
    translateSeqLit m n (edgeVariable m n p h, s) = some ⟨edgeVar m n p h, s⟩ := by
  have hp : Nat.unpair (edgeVariable m n p h) = (p.val, h.val) := Nat.unpair_pair p.val h.val
  unfold translateSeqLit
  split_ifs with hr
  · congr 1
    have h1 : (⟨(Nat.unpair (edgeVariable m n p h)).1, hr.1⟩ : Fin m) = p :=
      Fin.ext (by simp [hp])
    have h2 : (⟨(Nat.unpair (edgeVariable m n p h)).2, hr.2⟩ : Fin n) = h :=
      Fin.ext (by simp [hp])
    rw [h1, h2]
  · exact hr (by simp [hp, p.isLt, h.isLt])

/-- `inEdgeRange` is `true` for every `edgeVariable m n p h`. -/
theorem inEdgeRange_edgeVariable {m n : Nat} (p : Fin m) (h : Fin n) :
    inEdgeRange m n (edgeVariable m n p h) = true := by
  unfold inEdgeRange edgeVariable
  rw [Nat.unpair_pair]
  exact decide_eq_true ⟨p.isLt, h.isLt⟩

/-- Injectivity of `translateSeqLit` on in-range literals. -/
theorem translateSeqLit_inj {m n : Nat} (hn : 0 < n) {l₁ l₂ : Nat × Bool} {u : Lit (m * n)}
    (h₁ : translateSeqLit m n l₁ = some u) (h₂ : translateSeqLit m n l₂ = some u) : l₁ = l₂ := by
  unfold translateSeqLit at h₁ h₂
  split_ifs at h₁ with hr1
  · split_ifs at h₂ with hr2
    · have heq := Option.some.inj (h₁.trans h₂.symm)
      have hvar : edgeVar m n ⟨(Nat.unpair l₁.1).1, hr1.1⟩ ⟨(Nat.unpair l₁.1).2, hr1.2⟩ =
          edgeVar m n ⟨(Nat.unpair l₂.1).1, hr2.1⟩ ⟨(Nat.unpair l₂.1).2, hr2.2⟩ :=
        congrArg Lit.var heq
      have hsign : l₁.2 = l₂.2 := congrArg Lit.sign heq
      obtain ⟨hp, hh⟩ := edgeVar_injective hn hvar
      have hpair : Nat.unpair l₁.1 = Nat.unpair l₂.1 :=
        Prod.ext (congrArg Fin.val hp) (congrArg Fin.val hh)
      have hv : l₁.1 = l₂.1 := by
        rw [← Nat.pair_unpair l₁.1, ← Nat.pair_unpair l₂.1, hpair]
      exact Prod.ext hv hsign

/-- Every clause of `functionalPigeonholeCNF m n G` has no out-of-range negative literal and
contains (after translation) a clause of `graphFPHPCNF G`. -/
theorem functionalPigeonholeCNF_subsumed_by_graphFPHPCNF {m n : Nat} (G : BipartiteGraph m n)
    {C : SeqClause} (hC : C ∈ functionalPigeonholeCNF m n G) :
    hasOutOfRangeNeg m n C = false ∧
      ∃ c₀ ∈ graphFPHPCNF G, ∀ l ∈ c₀, l ∈ translateSeqClause m n C := by
  classical
  unfold functionalPigeonholeCNF at hC
  rcases List.mem_append.mp hC with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · -- Pigeon existence clause
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp h1
      refine ⟨?_, graphPigeonClause G p,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩)),
        ?_⟩
      · simp [hasOutOfRangeNeg]
      · intro l hl
        unfold graphPigeonClause at hl
        obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hl
        have hhG : h ∈ G p := of_decide_eq_true (List.mem_filter.mp hh).2
        unfold translateSeqClause
        exact List.mem_filterMap.mpr
          ⟨(edgeVariable m n p h, true),
            List.mem_map.mpr ⟨h, Finset.mem_toList.mpr hhG, rfl⟩,
            translateSeqLit_edgeVariable p h true⟩
    · -- Functionality clause
      obtain ⟨p, _, h2a⟩ := List.mem_flatMap.mp h2
      obtain ⟨h, hh, h2b⟩ := List.mem_flatMap.mp h2a
      obtain ⟨h', hh', rfl⟩ := List.mem_map.mp h2b
      have hhG : h ∈ G p := Finset.mem_toList.mp hh
      have hh'f := Finset.mem_filter.mp (Finset.mem_toList.mp hh')
      have hmem : [⟨edgeVar m n p h, false⟩, ⟨edgeVar m n p h', false⟩] ∈ graphFPHPCNF G := by
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        refine List.mem_flatMap.mpr ⟨p, List.mem_finRange p, ?_⟩
        refine List.mem_flatMap.mpr ⟨h, List.mem_filter.mpr ⟨List.mem_finRange h, decide_eq_true hhG⟩, ?_⟩
        exact List.mem_map.mpr
          ⟨h', List.mem_filter.mpr ⟨List.mem_finRange h', decide_eq_true ⟨hh'f.2, hh'f.1⟩⟩, rfl⟩
      refine ⟨?_, _, hmem, ?_⟩
      · simp [hasOutOfRangeNeg, inEdgeRange_edgeVariable]
      · intro l hl
        unfold translateSeqClause
        rcases List.mem_cons.mp hl with rfl | hl2
        · exact List.mem_filterMap.mpr ⟨(edgeVariable m n p h, false), List.mem_cons_self,
            translateSeqLit_edgeVariable p h false⟩
        · rw [List.mem_singleton.mp hl2]
          exact List.mem_filterMap.mpr ⟨(edgeVariable m n p h', false),
            List.mem_cons_of_mem _ List.mem_cons_self, translateSeqLit_edgeVariable p h' false⟩
  · -- Hole injectivity clause
    obtain ⟨p, _, h3a⟩ := List.mem_flatMap.mp h3
    obtain ⟨h, hh, h3b⟩ := List.mem_flatMap.mp h3a
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp h3b
    have hhG : h ∈ G p := Finset.mem_toList.mp hh
    have hp'f := of_decide_eq_true (List.mem_filter.mp hp').2
    have hmem : [⟨edgeVar m n p h, false⟩, ⟨edgeVar m n p' h, false⟩] ∈ graphFPHPCNF G := by
      refine List.mem_append_right _ ?_
      refine List.mem_flatMap.mpr ⟨p, List.mem_finRange p, ?_⟩
      refine List.mem_flatMap.mpr ⟨h, List.mem_filter.mpr ⟨List.mem_finRange h, decide_eq_true hhG⟩, ?_⟩
      exact List.mem_map.mpr
        ⟨p', List.mem_filter.mpr ⟨List.mem_finRange p', decide_eq_true hp'f⟩, rfl⟩
    refine ⟨?_, _, hmem, ?_⟩
    · simp [hasOutOfRangeNeg, inEdgeRange_edgeVariable]
    · intro l hl
      unfold translateSeqClause
      rcases List.mem_cons.mp hl with rfl | hl2
      · exact List.mem_filterMap.mpr ⟨(edgeVariable m n p h, false), List.mem_cons_self,
          translateSeqLit_edgeVariable p h false⟩
      · rw [List.mem_singleton.mp hl2]
        exact List.mem_filterMap.mpr ⟨(edgeVariable m n p' h, false),
          List.mem_cons_of_mem _ List.mem_cons_self, translateSeqLit_edgeVariable p' h false⟩

/-- **Exact Size-Preserving Simulation (`seqRefutation_to_dagResProof`):** Every sequence-based
resolution refutation `π` of `functionalPigeonholeCNF m n G` simulates to a
`DAGResProof (graphFPHPCNF G)` of size at most `π.length`. -/
theorem seqRefutation_to_dagResProof {m n : Nat} (G : BipartiteGraph m n)
    {π : List SeqClause} (hπ : IsSeqResolutionRefutation (functionalPigeonholeCNF m n G) π) :
    ∃ ρ : DAGResProof (graphFPHPCNF G), ρ.size ≤ π.length := by
  classical
  -- Build a valid `DAGResStep` prefix covering every non-dropped line of `π` up to `k`.
  have hbuild : ∀ (k : Nat) (hk : k ≤ π.length),
      ∃ (steps : List (DAGResStep (m * n))) (idxMap : Fin k → Option Nat),
        steps.length ≤ k ∧
        dagStepsValid (graphFPHPCNF G) [] steps = true ∧
        ∀ i : Fin k,
          if hasOutOfRangeNeg m n (π[i.val]'(lt_of_lt_of_le i.isLt hk)) = true then
            idxMap i = none
          else
            ∃ j : Nat, idxMap i = some j ∧ ∃ hj : j < steps.length,
              ∀ l ∈ (steps[j]'hj).clause,
                l ∈ translateSeqClause m n (π[i.val]'(lt_of_lt_of_le i.isLt hk)) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨[], (fun i => nomatch i), le_rfl, rfl, (fun i => nomatch i)⟩
    | succ k ih =>
        intro hk
        obtain ⟨steps, idxMap, hlen, hval, hinv⟩ := ih (by omega)
        set C := π[k]'(by omega)
        have hstep := hπ.1 k (by omega)
        by_cases hdrop : hasOutOfRangeNeg m n C = true
        · -- Line `k` is dropped; keep `steps` unchanged.
          refine ⟨steps, fun i => if h : i.val < k then idxMap ⟨i.val, h⟩ else none,
            by omega, hval, fun i => ?_⟩
          by_cases hik : i.val < k
          · simp only [hik, ↓reduceDIte]
            exact hinv ⟨i.val, hik⟩
          · have heq : i.val = k := by omega
            have hpi : π[i.val]'(lt_of_lt_of_le i.isLt hk) = C := by
              dsimp only [C]; congr 1
            simp only [hik, ↓reduceDIte, hpi, hdrop, ↓reduceIte]
        · -- Line `k` is kept; construct a single new valid step `sNew` whose clause `⊆ translateSeqClause C`.
          have hkeep : hasOutOfRangeNeg m n C = false := Bool.eq_false_iff.mpr hdrop
          let clauses := steps.map DAGResStep.clause
          have hnew : ∃ sNew : DAGResStep (m * n),
              sNew.isValid (graphFPHPCNF G) clauses = true ∧
              ∀ l ∈ sNew.clause, l ∈ translateSeqClause m n C := by
            rcases hstep with hax | ⟨x, D, hD, E, hE, hxD, hxE, hCeq⟩ | ⟨D, hD, hsub⟩
            · -- Axiom step
              obtain ⟨_, c₀, hc₀, hsub₀⟩ := functionalPigeonholeCNF_subsumed_by_graphFPHPCNF G hax
              exact ⟨.axiomClause c₀, by simp [DAGResStep.isValid, hc₀], hsub₀⟩
            · -- Resolution step on `x` from earlier `D`, `E`
              obtain ⟨iD, hiD_len, hDeq⟩ := List.getElem_of_mem hD
              rw [List.length_take] at hiD_len
              have hiD : iD < k := lt_of_lt_of_le hiD_len (min_le_left _ _)
              rw [List.getElem_take] at hDeq
              obtain ⟨iE, hiE_len, hEeq⟩ := List.getElem_of_mem hE
              rw [List.length_take] at hiE_len
              have hiE : iE < k := lt_of_lt_of_le hiE_len (min_le_left _ _)
              rw [List.getElem_take] at hEeq
              -- Neither `D` nor `E` can have an out-of-range negative literal other than `(x, false)`.
              have hD_keep : hasOutOfRangeNeg m n D = false := by
                by_contra hDt
                have hDtrue : hasOutOfRangeNeg m n D = true := Bool.eq_true_of_not_eq_false hDt
                simp only [hasOutOfRangeNeg, List.any_eq_true, Bool.and_eq_true,
                  Bool.not_eq_true'] at hDtrue
                obtain ⟨l, hlD, hrange, hneg⟩ := hDtrue
                have hne : l ≠ (x, true) := by intro heq; rw [heq] at hneg; cases hneg
                have hlC : l ∈ C := by
                  dsimp only [C]; rw [hCeq]
                  exact List.mem_append_left _ (List.mem_filter.mpr ⟨hlD, decide_eq_true hne⟩)
                have hCtrue : hasOutOfRangeNeg m n C = true := by
                  simp only [hasOutOfRangeNeg, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
                  exact ⟨l, hlC, hrange, hneg⟩
                rw [hkeep] at hCtrue; cases hCtrue
              have hD_inv := hinv ⟨iD, hiD⟩
              rw [hDeq, hD_keep] at hD_inv
              simp only [Bool.false_eq_true, ↓reduceIte] at hD_inv
              obtain ⟨jD, _, hjD, hsubD⟩ := hD_inv
              have hgetD : clauses[jD]? = some (steps[jD]'hjD).clause := by
                simp only [clauses, List.getElem?_map, List.getElem?_eq_getElem hjD]; rfl
              by_cases hxr : inEdgeRange m n x = true
              · -- `x` is in-range: `E` is also not dropped!
                have hE_keep : hasOutOfRangeNeg m n E = false := by
                  by_contra hEt
                  have hEtrue : hasOutOfRangeNeg m n E = true := Bool.eq_true_of_not_eq_false hEt
                  simp only [hasOutOfRangeNeg, List.any_eq_true, Bool.and_eq_true,
                    Bool.not_eq_true'] at hEtrue
                  obtain ⟨l, hlE, hrange, hneg⟩ := hEtrue
                  have hne : l ≠ (x, false) := by
                    intro heq; rw [heq] at hrange; rw [hxr] at hrange; cases hrange
                  have hlC : l ∈ C := by
                    dsimp only [C]; rw [hCeq]
                    exact List.mem_append_right _ (List.mem_filter.mpr ⟨hlE, decide_eq_true hne⟩)
                  have hCtrue : hasOutOfRangeNeg m n C = true := by
                    simp only [hasOutOfRangeNeg, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
                    exact ⟨l, hlC, hrange, hneg⟩
                  rw [hkeep] at hCtrue; cases hCtrue
                have hE_inv := hinv ⟨iE, hiE⟩
                rw [hEeq, hE_keep] at hE_inv
                simp only [Bool.false_eq_true, ↓reduceIte] at hE_inv
                obtain ⟨jE, _, hjE, hsubE⟩ := hE_inv
                have hgetE : clauses[jE]? = some (steps[jE]'hjE).clause := by
                  simp only [clauses, List.getElem?_map, List.getElem?_eq_getElem hjE]; rfl
                have hxr' := of_decide_eq_true hxr
                let v : Fin (m * n) :=
                  edgeVar m n ⟨(Nat.unpair x).1, hxr'.1⟩ ⟨(Nat.unpair x).2, hxr'.2⟩
                set cD := (steps[jD]'hjD).clause
                set cE := (steps[jE]'hjE).clause
                have hsubD_res : ∀ l ∈ cD, l ≠ ⟨v, true⟩ → l ∈ translateSeqClause m n C := by
                  intro l hl hne
                  have hl' := hsubD l hl
                  obtain ⟨lx, hlxD, htr⟩ := List.mem_filterMap.mp hl'
                  have hne_x : lx ≠ (x, true) := by
                    intro heq
                    rw [heq] at htr
                    have htr_x : translateSeqLit m n (x, true) = some ⟨v, true⟩ := by
                      unfold translateSeqLit; simp only [hxr'.1, hxr'.2, and_self, ↓reduceDIte, v]
                    rw [htr_x] at htr
                    exact hne (Option.some.inj htr.symm)
                  exact List.mem_filterMap.mpr
                    ⟨lx, (by
                      dsimp only [C]; rw [hCeq]
                      exact List.mem_append_left _
                        (List.mem_filter.mpr ⟨hlxD, decide_eq_true hne_x⟩)), htr⟩
                have hsubE_res : ∀ l ∈ cE, l ≠ ⟨v, false⟩ → l ∈ translateSeqClause m n C := by
                  intro l hl hne
                  have hl' := hsubE l hl
                  obtain ⟨lx, hlxE, htr⟩ := List.mem_filterMap.mp hl'
                  have hne_x : lx ≠ (x, false) := by
                    intro heq
                    rw [heq] at htr
                    have htr_x : translateSeqLit m n (x, false) = some ⟨v, false⟩ := by
                      unfold translateSeqLit; simp only [hxr'.1, hxr'.2, and_self, ↓reduceDIte, v]
                    rw [htr_x] at htr
                    exact hne (Option.some.inj htr.symm)
                  exact List.mem_filterMap.mpr
                    ⟨lx, (by
                      dsimp only [C]; rw [hCeq]
                      exact List.mem_append_right _
                        (List.mem_filter.mpr ⟨hlxE, decide_eq_true hne_x⟩)), htr⟩
                by_cases hpD : ⟨v, true⟩ ∈ cD
                · by_cases hpE : ⟨v, false⟩ ∈ cE
                  · let res := (cD.filter fun l => decide (l ≠ ⟨v, true⟩)) ++
                      (cE.filter fun l => decide (l ≠ ⟨v, false⟩))
                    refine ⟨.resolve v jD jE res, ?_, ?_⟩
                    · refine resolve_isValid_of hgetD hgetE ?_
                      simp only [resolveCond, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                        decide_eq_true_eq, res, List.mem_append, List.mem_filter]
                      refine ⟨⟨⟨hpD, hpE⟩, fun l hl => ?_⟩, fun l hl => ?_⟩
                      · by_cases hlv : l = ⟨v, true⟩
                        · exact Or.inl hlv
                        · exact Or.inr (Or.inl ⟨hl, hlv⟩)
                      · by_cases hlv : l = ⟨v, false⟩
                        · exact Or.inl hlv
                        · exact Or.inr (Or.inr ⟨hl, hlv⟩)
                    · intro l hl
                      simp only [DAGResStep.clause, res, List.mem_append, List.mem_filter,
                        decide_eq_true_eq] at hl
                      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
                      · exact hsubD_res l h1 h2
                      · exact hsubE_res l h1 h2
                  · refine ⟨.weaken jE cE, weaken_isValid_of hgetE (fun _ h => h), fun l hl => ?_⟩
                    exact hsubE_res l hl (fun heq => hpE (heq ▸ hl))
                · refine ⟨.weaken jD cD, weaken_isValid_of hgetD (fun _ h => h), fun l hl => ?_⟩
                  exact hsubD_res l hl (fun heq => hpD (heq ▸ hl))
              · -- `x` is out-of-range: every translated literal of `D` survives into `C`!
                have hxr_f : inEdgeRange m n x = false := Bool.eq_false_iff.mpr hxr
                refine ⟨.weaken jD (steps[jD]'hjD).clause,
                  weaken_isValid_of hgetD (fun _ h => h), fun l hl => ?_⟩
                have hl' := hsubD l hl
                obtain ⟨lx, hlxD, htr⟩ := List.mem_filterMap.mp hl'
                have hne_x : lx ≠ (x, true) := by
                  intro heq
                  rw [heq] at htr
                  unfold translateSeqLit at htr
                  have hnot : ¬ ((Nat.unpair x).1 < m ∧ (Nat.unpair x).2 < n) := by
                    intro h; rw [inEdgeRange, decide_eq_true h] at hxr_f; cases hxr_f
                  simp only [hnot, ↓reduceDIte] at htr
                  cases htr
                exact List.mem_filterMap.mpr
                  ⟨lx, (by
                    dsimp only [C]; rw [hCeq]
                    exact List.mem_append_left _
                      (List.mem_filter.mpr ⟨hlxD, decide_eq_true hne_x⟩)), htr⟩
            · -- Weakening step `D ⊆ C`
              obtain ⟨iD, hiD_len, hDeq⟩ := List.getElem_of_mem hD
              rw [List.length_take] at hiD_len
              have hiD : iD < k := lt_of_lt_of_le hiD_len (min_le_left _ _)
              rw [List.getElem_take] at hDeq
              have hD_keep : hasOutOfRangeNeg m n D = false := by
                by_contra hDt
                have hDtrue : hasOutOfRangeNeg m n D = true := Bool.eq_true_of_not_eq_false hDt
                simp only [hasOutOfRangeNeg, List.any_eq_true] at hDtrue
                obtain ⟨l, hlD, hlbad⟩ := hDtrue
                have hCtrue : hasOutOfRangeNeg m n C = true :=
                  List.any_eq_true.mpr ⟨l, hsub l hlD, hlbad⟩
                rw [hkeep] at hCtrue; cases hCtrue
              have hD_inv := hinv ⟨iD, hiD⟩
              rw [hDeq, hD_keep] at hD_inv
              simp only [Bool.false_eq_true, ↓reduceIte] at hD_inv
              obtain ⟨jD, _, hjD, hsubD⟩ := hD_inv
              have hgetD : clauses[jD]? = some (steps[jD]'hjD).clause := by
                simp only [clauses, List.getElem?_map, List.getElem?_eq_getElem hjD]; rfl
              refine ⟨.weaken jD (steps[jD]'hjD).clause,
                weaken_isValid_of hgetD (fun _ h => h), fun l hl => ?_⟩
              obtain ⟨lx, hlxD, htr⟩ := List.mem_filterMap.mp (hsubD l hl)
              exact List.mem_filterMap.mpr ⟨lx, hsub lx hlxD, htr⟩
          obtain ⟨sNew, hvalNew, hsubNew⟩ := hnew
          have hval_app : dagStepsValid (graphFPHPCNF G) [] (steps ++ [sNew]) = true := by
            have haux : ∀ (prev : List (Clause (m * n))) (ss : List (DAGResStep (m * n))),
                dagStepsValid (graphFPHPCNF G) prev ss = true →
                sNew.isValid (graphFPHPCNF G) (prev ++ ss.map DAGResStep.clause) = true →
                dagStepsValid (graphFPHPCNF G) prev (ss ++ [sNew]) = true := by
              intro prev ss
              induction ss generalizing prev with
              | nil =>
                  intro _ hv
                  simp only [List.nil_append, List.map_nil, List.append_nil] at hv ⊢
                  simp [dagStepsValid, hv]
              | cons s0 ss0 ih0 =>
                  intro hv1 hv2
                  simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at hv1 ⊢
                  refine ⟨hv1.1, ih0 (prev ++ [s0.clause]) hv1.2 ?_⟩
                  simpa [List.append_assoc] using hv2
            exact haux [] steps hval (by simpa using hvalNew)
          refine ⟨steps ++ [sNew],
            fun i => if h : i.val < k then idxMap ⟨i.val, h⟩ else some steps.length,
            by simp; omega, hval_app, fun i => ?_⟩
          by_cases hik : i.val < k
          · simp only [hik, ↓reduceDIte]
            have hi := hinv ⟨i.val, hik⟩
            split_ifs at hi ⊢
            · exact hi
            · obtain ⟨j, hjm, hj, hsub_j⟩ := hi
              refine ⟨j, hjm, by simp; omega, fun l hl => ?_⟩
              rw [List.getElem_append_left hj] at hl
              exact hsub_j l hl
          · have heq : i.val = k := by omega
            have hpi : π[i.val]'(lt_of_lt_of_le i.isLt hk) = C := by
              dsimp only [C]; congr 1
            simp only [hik, ↓reduceDIte, hpi, hkeep, Bool.false_eq_true, ↓reduceIte]
            refine ⟨steps.length, rfl, by simp, fun l hl => ?_⟩
            simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hl
            exact hsubNew l hl
  obtain ⟨steps, idxMap, hlen, hval, hinv⟩ := hbuild π.length le_rfl
  have hπne : π ≠ [] := by
    intro h
    have hlast := hπ.2
    rw [h, List.getLast?_nil] at hlast
    cases hlast
  have hpos : 0 < π.length := List.length_pos_iff.mpr hπne
  have hlast_eq : π[π.length - 1]'(by omega) = [] := by
    have h1 := List.getLast?_eq_some_getLast hπne
    rw [hπ.2] at h1
    have h2 : π.getLast hπne = [] := Option.some.inj h1.symm
    rw [← List.getLast_eq_getElem hπne]
    exact h2
  have hinv_last := hinv ⟨π.length - 1, by omega⟩
  rw [hlast_eq] at hinv_last
  simp only [hasOutOfRangeNeg, List.any_nil, Bool.false_eq_true, ↓reduceIte] at hinv_last
  obtain ⟨jLast, _, hjLast, hsubLast⟩ := hinv_last
  -- Truncate `steps` to `steps.take (jLast + 1)` so the last step is literally `[]`.
  let pref := steps.take (jLast + 1)
  have hpref_len : pref.length = jLast + 1 := by
    simp [pref, Nat.min_eq_left (by omega : jLast + 1 ≤ steps.length)]
  have hpref_ne : pref ≠ [] := by
    intro h; rw [h, List.length_nil] at hpref_len; omega
  have hpref_val : dagStepsValid (graphFPHPCNF G) [] pref = true := by
    have htake : ∀ (prev : List (Clause (m * n))) (ss : List (DAGResStep (m * n))) (t : Nat),
        dagStepsValid (graphFPHPCNF G) prev ss = true →
        dagStepsValid (graphFPHPCNF G) prev (ss.take t) = true := by
      intro prev ss
      induction ss generalizing prev with
      | nil => intro t _; simp [dagStepsValid]
      | cons s0 ss0 ih0 =>
          intro t hv
          cases t with
          | zero => rfl
          | succ t =>
              simp only [List.take_succ_cons, dagStepsValid, Bool.and_eq_true] at hv ⊢
              exact ⟨hv.1, ih0 _ t hv.2⟩
    exact htake [] steps (jLast + 1) hval
  have hpref_last : (pref.getLast hpref_ne).clause = [] := by
    rw [List.getLast_eq_getElem hpref_ne]
    have hidx : pref.length - 1 = jLast := by omega
    have hget : pref[pref.length - 1] = steps[jLast]'hjLast := by
      simp only [pref, List.getElem_take, hidx]
    rw [hget]
    cases hcl : (steps[jLast]'hjLast).clause with
    | nil => rfl
    | cons l _ =>
        have hmem := hsubLast l (hcl ▸ List.mem_cons_self)
        simp [translateSeqClause] at hmem
  exact ⟨{ steps := pref, valid := hpref_val, nonempty := hpref_ne, last_nil := hpref_last },
    by change pref.length ≤ π.length; omega⟩

/-- **Corollary 4.5 (Random Sparse-Graph `FPHP(G)` Lower Bound):** Under the combined expansion
parameters of Lemma 2.2 and Theorem 4.4, the fraction of graphs `G ∈ graphChoices m n Δ` admitting a
`DAGResProof (graphFPHPCNF G)` shorter than
`Real.exp ((r : ℝ) * (Real.log α) ^ 2 / (34000 * (α : ℝ) * (Real.log m) ^ 2))` is at most
`1 / (m - 1)`. -/
theorem dRNRS25_corollary_4_5_random_fphp_dagRes_lb {m n r Δ α : Nat} {χ : ℝ}
    (hΔ1 : 1 ≤ Δ) (hΔn : Δ ≤ n) (hnm : n < m)
    (hα : 2 ≤ α) (hm : α ^ 2 ≤ m) (hr1 : 1 ≤ r)
    (hχ1 : 1 < χ)
    (hξ_le : Real.log (α : ℝ) / (4 * Real.log (m : ℝ)) ≤ 1 / 4)
    (hξΔ : 4 ≤ (Real.log (α : ℝ) / (4 * Real.log (m : ℝ))) * (Δ : ℝ))
    (hξχ : 2 ≤ (Real.log (α : ℝ) / (4 * Real.log (m : ℝ))) * Real.log χ)
    (hξΔχ : 4 * Real.log (m : ℝ) ≤
      (Real.log (α : ℝ) / (4 * Real.log (m : ℝ))) * (Δ : ℝ) * Real.log χ)
    (hr_ub : (r : ℝ) ≤ (n : ℝ) / ((Δ : ℝ) * χ))
    (hw₀_ge : α ^ 2 ≤ Nat.floor ((r : ℝ) * (Real.log (α : ℝ) / (4 * Real.log (m : ℝ))) /
      (261 * (α : ℝ)))) :
    let L : ℝ := Real.exp ((r : ℝ) * (Real.log (α : ℝ)) ^ 2 /
      (34000 * (α : ℝ) * (Real.log (m : ℝ)) ^ 2))
    1 - 1 / ((m : ℝ) - 1) ≤ longRefutationProbability m n Δ L := by
  classical
  intro L
  let ξ : ℝ := Real.log (α : ℝ) / (4 * Real.log (m : ℝ))
  have hαr : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hmr : (4 : ℝ) ≤ (m : ℝ) := by
    have : 4 ≤ m := le_trans (by nlinarith) hm; exact_mod_cast this
  have hξ0 : 0 < ξ := div_pos (Real.log_pos (by linarith)) (by
    have := Real.log_pos (show (1 : ℝ) < (m : ℝ) by linarith); positivity)
  have hξhalf : ξ < 1 / 2 := by linarith
  have hfail := random_graph_non_boundary_expander_bound hΔ1 hΔn hnm hξ0 hξhalf hχ1 hξχ hξΔχ hr_ub
  have htot_pos : (0 : ℝ) < ((graphChoices m n Δ).card : ℝ) := by
    rw [graphChoices_card]
    have : 0 < Nat.choose n Δ := Nat.choose_pos hΔn
    positivity
  have hgood_sub :
      (graphChoices m n Δ).filter (fun G =>
        IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ))) ⊆
      (graphChoices m n Δ).filter (fun G =>
        ∀ π : List SeqClause, IsSeqResolutionRefutation (functionalPigeonholeCNF m n G) π →
          L ≤ (π.length : ℝ)) := by
    intro G hG
    rw [Finset.mem_filter] at hG ⊢
    refine ⟨hG.1, fun π hπ => ?_⟩
    obtain ⟨ρ, hρ_sz⟩ := seqRefutation_to_dagResProof G hπ
    have hlb := dRNRS25_theorem_4_4_sparse_fphp_dagRes_lb (by omega : 0 < n) hα hm hr1 hΔ1
      hξ_le hξΔ hG.2 hw₀_ge ρ
    exact hlb.trans (by exact_mod_cast hρ_sz)
  have hcomp :
      ((graphChoices m n Δ).filter (fun G =>
        IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))).card +
      ((graphChoices m n Δ).filter (fun G =>
        ¬ IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))).card =
      (graphChoices m n Δ).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1
    ext G
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hcomp_r :
      (((graphChoices m n Δ).filter (fun G =>
        IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))).card : ℝ) /
      ((graphChoices m n Δ).card : ℝ) =
      1 - (((graphChoices m n Δ).filter (fun G =>
        ¬ IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))).card : ℝ) /
      ((graphChoices m n Δ).card : ℝ) := by
    have hcr : (((graphChoices m n Δ).filter (fun G =>
        IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))).card : ℝ) +
      (((graphChoices m n Δ).filter (fun G =>
        ¬ IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))).card : ℝ) =
      ((graphChoices m n Δ).card : ℝ) := by exact_mod_cast hcomp
    field_simp [ne_of_gt htot_pos]
    linarith
  have hprob_ge :
      (((graphChoices m n Δ).filter (fun G =>
        IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))).card : ℝ) /
      ((graphChoices m n Δ).card : ℝ) ≤ longRefutationProbability m n Δ L := by
    unfold longRefutationProbability
    refine div_le_div_of_nonneg_right ?_ (le_of_lt htot_pos)
    exact_mod_cast Finset.card_le_card hgood_sub
  linarith

/-- Helper: `Real.log x / x ^ a → 0` for any `a > 0`, expressed as an eventual bound `C ≤ n ^ a`. -/
private theorem eventually_le_rpow_nat {a C : ℝ} (ha : 0 < a) :
    ∀ᶠ n : Nat in atTop, C ≤ (n : ℝ) ^ a := by
  have ht : Tendsto (fun n : Nat => (n : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  exact ht.eventually_ge_atTop C

/-- Helper: `Real.log n` grows without bound. -/
private theorem eventually_le_log_nat (C : ℝ) :
    ∀ᶠ n : Nat in atTop, C ≤ Real.log (n : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

/-- Exponent comparison helper for `poly_pigeons_step_lb`. -/
private theorem poly_pigeons_exp_bound {k Δ n α r : Nat} {ε : ℝ}
    (hk : 2 ≤ k) (hε0 : 0 < ε) (hΔ1 : 1 ≤ Δ) (hn4 : 4 ≤ n) (hα2 : 2 ≤ α)
    (hα_le : (α : ℝ) ≤ (n : ℝ) ^ (ε / 8))
    (hr_lb : (n : ℝ) ^ (1 - 5 * ε / 8) / (2 * (Δ : ℝ)) ≤ (r : ℝ))
    (hlogα_lb : (9 * ε / 80) * Real.log (n : ℝ) ≤ Real.log (α : ℝ))
    (hexp_big : (2000000000 : ℝ) * (Δ : ℝ) * (k : ℝ) ^ 2 / ε ^ 2 ≤ (n : ℝ) ^ (ε / 4)) :
    (1 / 10 : ℝ) * (n : ℝ) ^ (1 - ε) ≤
      (r : ℝ) * (Real.log (α : ℝ)) ^ 2 /
        (34000 * (α : ℝ) * (Real.log ((n ^ k : Nat) : ℝ)) ^ 2) := by
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
  have hnr : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnr]
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith only [hnr])
  have hlogm : Real.log ((n ^ k : Nat) : ℝ) = (k : ℝ) * Real.log (n : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hlogm_pos : 0 < Real.log ((n ^ k : Nat) : ℝ) := by rw [hlogm]; positivity
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio :
      (r : ℝ) * (Real.log (α : ℝ)) ^ 2 /
          (34000 * (α : ℝ) * (Real.log ((n ^ k : Nat) : ℝ)) ^ 2) =
        ((r : ℝ) / (α : ℝ)) * ((Real.log (α : ℝ) / Real.log ((n ^ k : Nat) : ℝ)) ^ 2 / 34000) := by
    field_simp [ne_of_gt hα_pos, ne_of_gt hlogm_pos]
  rw [hratio]
  have hlog_rat : 9 * ε / (80 * (k : ℝ)) ≤ Real.log (α : ℝ) / Real.log ((n ^ k : Nat) : ℝ) := by
    rw [hlogm, le_div_iff₀ (by positivity)]
    have hmul : 9 * ε / (80 * (k : ℝ)) * ((k : ℝ) * Real.log (n : ℝ)) =
        (9 * ε / 80) * Real.log (n : ℝ) := by
      field_simp [show (k : ℝ) ≠ 0 by linarith only [hkr]]
    linarith only [hmul, hlogα_lb]
  have hsq_rat : (9 * ε / (80 * (k : ℝ))) ^ 2 ≤
      (Real.log (α : ℝ) / Real.log ((n ^ k : Nat) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlog_rat 2
  have hr_div_α : (n : ℝ) ^ (1 - 3 * ε / 4) / (2 * (Δ : ℝ)) ≤ (r : ℝ) / (α : ℝ) := by
    have h1 : (n : ℝ) ^ (1 - 5 * ε / 8) / (2 * (Δ : ℝ)) / (n : ℝ) ^ (ε / 8) ≤ (r : ℝ) / (α : ℝ) :=
      div_le_div₀ (by positivity) hr_lb hα_pos hα_le
    have hsub : (n : ℝ) ^ (1 - 3 * ε / 4) = (n : ℝ) ^ (1 - 5 * ε / 8) / (n : ℝ) ^ (ε / 8) := by
      rw [← Real.rpow_sub hn_pos]; congr 1; ring
    have h2 : (n : ℝ) ^ (1 - 5 * ε / 8) / (2 * (Δ : ℝ)) / (n : ℝ) ^ (ε / 8) =
        (n : ℝ) ^ (1 - 3 * ε / 4) / (2 * (Δ : ℝ)) := by rw [hsub]; ring
    linarith only [h1, h2]
  have hprod_lb :
      ((n : ℝ) ^ (1 - 3 * ε / 4) / (2 * (Δ : ℝ))) * ((9 * ε / (80 * (k : ℝ))) ^ 2 / 34000) ≤
      ((r : ℝ) / (α : ℝ)) * ((Real.log (α : ℝ) / Real.log ((n ^ k : Nat) : ℝ)) ^ 2 / 34000) :=
    mul_le_mul hr_div_α (div_le_div_of_nonneg_right hsq_rat (by norm_num))
      (by positivity) (by positivity)
  have hpow_split : (n : ℝ) ^ (1 - 3 * ε / 4) = (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ (ε / 4) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have h1 : (2000000000 : ℝ) * (Δ : ℝ) * (k : ℝ) ^ 2 ≤ ε ^ 2 * (n : ℝ) ^ (ε / 4) := by
    have h1' := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).mp hexp_big
    linarith only [h1']
  have h2 : (1 / 10 : ℝ) ≤
      ((n : ℝ) ^ (ε / 4) / (2 * (Δ : ℝ))) * ((9 * ε / (80 * (k : ℝ))) ^ 2 / 34000) := by
    have hden : 0 < 2 * (Δ : ℝ) * (6400 * (k : ℝ) ^ 2) * 34000 := by positivity
    have heq : ((n : ℝ) ^ (ε / 4) / (2 * (Δ : ℝ))) * ((9 * ε / (80 * (k : ℝ))) ^ 2 / 34000) =
        (81 * (ε ^ 2 * (n : ℝ) ^ (ε / 4))) /
          (2 * (Δ : ℝ) * (6400 * (k : ℝ) ^ 2) * 34000) := by ring
    rw [heq, le_div_iff₀ hden]
    have hΔk2 : 0 ≤ (Δ : ℝ) * (k : ℝ) ^ 2 := by positivity
    linarith only [h1, hΔk2]
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (n : ℝ) ^ (1 - ε) by positivity)
  have heq2 :
      ((n : ℝ) ^ (ε / 4) / (2 * (Δ : ℝ))) * ((9 * ε / (80 * (k : ℝ))) ^ 2 / 34000) *
        (n : ℝ) ^ (1 - ε) =
      ((n : ℝ) ^ (1 - 3 * ε / 4) / (2 * (Δ : ℝ))) *
        ((9 * ε / (80 * (k : ℝ))) ^ 2 / 34000) := by rw [hpow_split]; ring
  linarith only [hprod_lb, h3, heq2]

/-- Single-`n` quantitative step for Corollary 4.7, factoring `Δ` as a plain variable to keep
unification instantaneous. -/
private theorem poly_pigeons_step_lb {k Δ n : Nat} {ε : ℝ}
    (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1) (hΔ1 : 1 ≤ Δ) (hΔn : Δ ≤ n) (hn4 : 4 ≤ n)
    (hΔ_ge : ((16 * (k : ℝ)) / ε) ^ (2 : Nat) ≤ (Δ : ℝ))
    (hα_r : (4 : ℝ) ≤ (n : ℝ) ^ (ε / 8))
    (hlog1 : (80 * Real.log 2) / ε ≤ Real.log (n : ℝ))
    (hlog2 : (2560 * (k : ℝ)) / (9 * ε ^ 2) ≤ Real.log (n : ℝ))
    (hr_big : (4 : ℝ) * (Δ : ℝ) ≤ (n : ℝ) ^ (1 - 5 * ε / 8))
    (hw0_big : (200000 : ℝ) * (Δ : ℝ) * (k : ℝ) / ε ≤ (n : ℝ) ^ (1 - ε))
    (hexp_big : (2000000000 : ℝ) * (Δ : ℝ) * (k : ℝ) ^ 2 / ε ^ 2 ≤ (n : ℝ) ^ (ε / 4)) :
    1 - 1 / (((n ^ k : Nat) : ℝ) - 1) ≤
      longRefutationProbability (n ^ k) n Δ (Real.exp ((1 / 10 : ℝ) * (n : ℝ) ^ (1 - ε))) := by
  classical
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
  have hnr : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hnm : n < n ^ k := by
    have h2 : n * n ≤ n ^ k := by
      calc n * n = n ^ 2 := by ring
        _ ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
    nlinarith
  have hm_r : ((n ^ k : Nat) : ℝ) = (n : ℝ) ^ k := by push_cast; rfl
  have hlogm : Real.log ((n ^ k : Nat) : ℝ) = (k : ℝ) * Real.log (n : ℝ) := by
    rw [hm_r, Real.log_pow]
  have hlogm_pos : 0 < Real.log ((n ^ k : Nat) : ℝ) := by rw [hlogm]; positivity
  -- Introduce `α, χ, r` via `generalize` so they remain opaque variables during arithmetic.
  generalize hα_eq : Nat.floor ((n : ℝ) ^ (ε / 8)) = α
  generalize hχ_eq : (n : ℝ) ^ (5 * ε / 8) = χ
  generalize hr_eq : Nat.floor ((n : ℝ) / ((Δ : ℝ) * χ)) = r
  have hα_ge4 : 4 ≤ α := by rw [← hα_eq]; exact Nat.le_floor hα_r
  have hα2 : 2 ≤ α := by omega
  have hα_le : (α : ℝ) ≤ (n : ℝ) ^ (ε / 8) := by rw [← hα_eq]; exact Nat.floor_le (by positivity)
  have hα_ge_half : (n : ℝ) ^ (ε / 8) / 2 ≤ (α : ℝ) := by
    have hfl : (n : ℝ) ^ (ε / 8) < (α : ℝ) + 1 := by
      rw [← hα_eq]; exact Nat.lt_floor_add_one _
    have hαr : (4 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα_ge4
    linarith
  have hm_ge_α2 : α ^ 2 ≤ n ^ k := by
    have hsq : ((α ^ 2 : Nat) : ℝ) ≤ ((n ^ k : Nat) : ℝ) := by
      push_cast
      have h1 : (α : ℝ) ^ 2 ≤ ((n : ℝ) ^ (ε / 8)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hα_le 2
      have h2 : ((n : ℝ) ^ (ε / 8)) ^ 2 = (n : ℝ) ^ (ε / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; congr 1; ring
      have h3 : (n : ℝ) ^ (ε / 4) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h4 : (n : ℝ) ≤ ((n ^ k : Nat) : ℝ) := by exact_mod_cast (le_of_lt hnm)
      rw [Real.rpow_one] at h3
      rw [hm_r] at h4
      linarith
    exact_mod_cast hsq
  have hχ_gt1 : 1 < χ := by rw [← hχ_eq]; exact Real.one_lt_rpow (by linarith) (by linarith)
  have hχ_pos : 0 < χ := by linarith
  have hlogχ : Real.log χ = (5 * ε / 8) * Real.log (n : ℝ) := by
    rw [← hχ_eq, Real.log_rpow hn_pos]
  have hlogα_ub : Real.log (α : ℝ) ≤ (ε / 8) * Real.log (n : ℝ) := by
    calc Real.log (α : ℝ) ≤ Real.log ((n : ℝ) ^ (ε / 8)) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) hα_le
      _ = (ε / 8) * Real.log (n : ℝ) := Real.log_rpow hn_pos _
  have hlogα_lb : (9 * ε / 80) * Real.log (n : ℝ) ≤ Real.log (α : ℝ) := by
    have h1 : Real.log ((n : ℝ) ^ (ε / 8) / 2) ≤ Real.log (α : ℝ) :=
      Real.log_le_log (by positivity) hα_ge_half
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hn_pos _)) (by norm_num),
      Real.log_rpow hn_pos] at h1
    have h2 : Real.log 2 ≤ (ε / 80) * Real.log (n : ℝ) := by
      have := (div_le_iff₀ hε0).mp hlog1
      linarith
    linarith
  generalize hξ_eq : Real.log (α : ℝ) / (4 * Real.log ((n ^ k : Nat) : ℝ)) = ξ
  have hξ_ub : ξ ≤ ε / (32 * (k : ℝ)) := by
    rw [← hξ_eq, hlogm, div_le_iff₀ (by positivity)]
    have h1 : ε / (32 * (k : ℝ)) * (4 * ((k : ℝ) * Real.log (n : ℝ))) = (ε / 8) * Real.log (n : ℝ) := by
      field_simp [show (k : ℝ) ≠ 0 by linarith]; ring
    linarith
  have hξ_lb : 9 * ε / (320 * (k : ℝ)) ≤ ξ := by
    rw [← hξ_eq, hlogm, le_div_iff₀ (by positivity)]
    have h1 : 9 * ε / (320 * (k : ℝ)) * (4 * ((k : ℝ) * Real.log (n : ℝ))) =
        (9 * ε / 80) * Real.log (n : ℝ) := by
      field_simp [show (k : ℝ) ≠ 0 by linarith]; ring
    linarith
  have hξ_le : ξ ≤ 1 / 4 := by
    have : ε / (32 * (k : ℝ)) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hξ_pos : 0 ≤ ξ := le_trans (by positivity : (0 : ℝ) ≤ 9 * ε / (320 * (k : ℝ))) hξ_lb
  have hξΔ : 4 ≤ ξ * (Δ : ℝ) := by
    have h1 : 9 * ε / (320 * (k : ℝ)) * (((16 * (k : ℝ)) / ε) ^ (2 : Nat)) =
        (36 / 5) * ((k : ℝ) / ε) := by
      field_simp [ne_of_gt hε0, show (k : ℝ) ≠ 0 by linarith]; ring
    have h2 : 9 * ε / (320 * (k : ℝ)) * (((16 * (k : ℝ)) / ε) ^ (2 : Nat)) ≤ ξ * (Δ : ℝ) :=
      mul_le_mul hξ_lb hΔ_ge (by positivity) hξ_pos
    have h3 : (2 : ℝ) ≤ (k : ℝ) / ε := by rw [le_div_iff₀ hε0]; nlinarith
    calc (4 : ℝ) ≤ (36 / 5) * ((k : ℝ) / ε) := by linarith [h3]
      _ = 9 * ε / (320 * (k : ℝ)) * (((16 * (k : ℝ)) / ε) ^ (2 : Nat)) := h1.symm
      _ ≤ ξ * (Δ : ℝ) := h2
  have hξχ : 2 ≤ ξ * Real.log χ := by
    rw [hlogχ]
    have h1 : (9 * ε / (320 * (k : ℝ))) * ((5 * ε / 8) * Real.log (n : ℝ)) =
        (9 * ε ^ 2 / (512 * (k : ℝ))) * Real.log (n : ℝ) := by ring
    have h2 : (9 * ε / (320 * (k : ℝ))) * ((5 * ε / 8) * Real.log (n : ℝ)) ≤
        ξ * ((5 * ε / 8) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hξ_lb (by positivity)
    have h4 : 2560 * (k : ℝ) ≤ (9 * ε ^ 2) * Real.log (n : ℝ) := by
      have h4' := (div_le_iff₀ (by positivity : (0 : ℝ) < 9 * ε ^ 2)).mp hlog2
      linarith [h4']
    have h5 : (2560 * (k : ℝ)) / (512 * (k : ℝ)) = 5 := by
      field_simp [show (k : ℝ) ≠ 0 by linarith]; norm_num
    have h6 : (2560 * (k : ℝ)) / (512 * (k : ℝ)) ≤
        ((9 * ε ^ 2) * Real.log (n : ℝ)) / (512 * (k : ℝ)) :=
      div_le_div_of_nonneg_right h4 (by positivity)
    have h7 : ((9 * ε ^ 2) * Real.log (n : ℝ)) / (512 * (k : ℝ)) =
        (9 * ε ^ 2 / (512 * (k : ℝ))) * Real.log (n : ℝ) := by ring
    calc (2 : ℝ) ≤ 5 := by norm_num
      _ = (2560 * (k : ℝ)) / (512 * (k : ℝ)) := h5.symm
      _ ≤ ((9 * ε ^ 2) * Real.log (n : ℝ)) / (512 * (k : ℝ)) := h6
      _ = (9 * ε ^ 2 / (512 * (k : ℝ))) * Real.log (n : ℝ) := h7
      _ = (9 * ε / (320 * (k : ℝ))) * ((5 * ε / 8) * Real.log (n : ℝ)) := h1.symm
      _ ≤ ξ * ((5 * ε / 8) * Real.log (n : ℝ)) := h2
  have hξΔχ : 4 * Real.log ((n ^ k : Nat) : ℝ) ≤ ξ * (Δ : ℝ) * Real.log χ := by
    rw [hlogm, hlogχ]
    have h1 : (9 * ε / (320 * (k : ℝ))) * (((16 * (k : ℝ)) / ε) ^ (2 : Nat)) *
        ((5 * ε / 8) * Real.log (n : ℝ)) = (9 / 2) * ((k : ℝ) * Real.log (n : ℝ)) := by
      field_simp [ne_of_gt hε0, show (k : ℝ) ≠ 0 by linarith]; ring
    have h2 : (9 * ε / (320 * (k : ℝ))) * (((16 * (k : ℝ)) / ε) ^ (2 : Nat)) ≤ ξ * (Δ : ℝ) :=
      mul_le_mul hξ_lb hΔ_ge (by positivity) hξ_pos
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (5 * ε / 8) * Real.log (n : ℝ) by positivity)
    have h4 : 4 * ((k : ℝ) * Real.log (n : ℝ)) ≤ (9 / 2) * ((k : ℝ) * Real.log (n : ℝ)) := by
      have hkln : 0 ≤ (k : ℝ) * Real.log (n : ℝ) := by positivity
      linarith [hkln]
    exact h4.trans (h1 ▸ h3)
  have hdiv_r : (n : ℝ) / ((Δ : ℝ) * χ) = (n : ℝ) ^ (1 - 5 * ε / 8) / (Δ : ℝ) := by
    rw [← hχ_eq, Real.rpow_sub hn_pos, Real.rpow_one]
    field_simp [show (Δ : ℝ) ≠ 0 by linarith, ne_of_gt (Real.rpow_pos_of_pos hn_pos _)]
  have hr_ge4 : 4 ≤ r := by
    rw [← hr_eq]
    refine Nat.le_floor ?_
    rw [hdiv_r]
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hr1 : 1 ≤ r := by omega
  have hr_ub : (r : ℝ) ≤ (n : ℝ) / ((Δ : ℝ) * χ) := by
    rw [← hr_eq]; exact Nat.floor_le (by positivity)
  have hr_lb : (n : ℝ) ^ (1 - 5 * ε / 8) / (2 * (Δ : ℝ)) ≤ (r : ℝ) := by
    have hfl : (n : ℝ) / ((Δ : ℝ) * χ) < (r : ℝ) + 1 := by
      rw [← hr_eq]; exact Nat.lt_floor_add_one _
    rw [hdiv_r] at hfl
    have hrr : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge4
    have h1 : (n : ℝ) ^ (1 - 5 * ε / 8) / (2 * (Δ : ℝ)) =
        ((n : ℝ) ^ (1 - 5 * ε / 8) / (Δ : ℝ)) / 2 := by ring
    linarith
  have hw₀_ge : α ^ 2 ≤ Nat.floor ((r : ℝ) * ξ / (261 * (α : ℝ))) := by
    refine Nat.le_floor ?_
    have hα_cubed : (α : ℝ) ^ 3 ≤ (n : ℝ) ^ (3 * ε / 8) := by
      calc (α : ℝ) ^ 3 ≤ ((n : ℝ) ^ (ε / 8)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hα_le 3
        _ = (n : ℝ) ^ (3 * ε / 8) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; congr 1; ring
    have hmul_pow : (n : ℝ) ^ (1 - 5 * ε / 8) = (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ (3 * ε / 8) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have h1 : (n : ℝ) ^ (1 - 5 * ε / 8) / (2 * (Δ : ℝ)) * (9 * ε / (320 * (k : ℝ))) ≤
        (r : ℝ) * ξ :=
      mul_le_mul hr_lb hξ_lb (by positivity) (by positivity)
    have h3 : (200000 : ℝ) * (Δ : ℝ) * (k : ℝ) ≤ ε * (n : ℝ) ^ (1 - ε) := by
      have h3' := (div_le_iff₀ hε0).mp hw0_big
      linarith only [h3']
    have h4 : (261 : ℝ) ≤ (n : ℝ) ^ (1 - ε) / (2 * (Δ : ℝ)) * (9 * ε / (320 * (k : ℝ))) := by
      have hden : 0 < 2 * (Δ : ℝ) * (320 * (k : ℝ)) := by positivity
      have heq : (n : ℝ) ^ (1 - ε) / (2 * (Δ : ℝ)) * (9 * ε / (320 * (k : ℝ))) =
          (9 * (ε * (n : ℝ) ^ (1 - ε))) / (2 * (Δ : ℝ) * (320 * (k : ℝ))) := by ring
      rw [heq, le_div_iff₀ hden]
      have hΔk : 0 ≤ (Δ : ℝ) * (k : ℝ) := by positivity
      linarith only [h3, hΔk]
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ (n : ℝ) ^ (3 * ε / 8) by positivity)
    have heq2 : (n : ℝ) ^ (1 - ε) / (2 * (Δ : ℝ)) * (9 * ε / (320 * (k : ℝ))) *
          (n : ℝ) ^ (3 * ε / 8) =
        (n : ℝ) ^ (1 - 5 * ε / 8) / (2 * (Δ : ℝ)) * (9 * ε / (320 * (k : ℝ))) := by
      rw [hmul_pow]; ring
    have htarget : 261 * (α : ℝ) ^ 3 ≤ (r : ℝ) * ξ := by
      calc 261 * (α : ℝ) ^ 3 ≤ 261 * (n : ℝ) ^ (3 * ε / 8) := by linarith only [hα_cubed]
        _ ≤ (n : ℝ) ^ (1 - ε) / (2 * (Δ : ℝ)) * (9 * ε / (320 * (k : ℝ))) * (n : ℝ) ^ (3 * ε / 8) := h5
        _ = (n : ℝ) ^ (1 - 5 * ε / 8) / (2 * (Δ : ℝ)) * (9 * ε / (320 * (k : ℝ))) := heq2
        _ ≤ (r : ℝ) * ξ := h1
    have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ (by positivity)]
    push_cast
    have hcub : (α : ℝ) ^ 2 * (261 * (α : ℝ)) = 261 * (α : ℝ) ^ 3 := by ring
    rw [hcub]
    exact htarget
  have hcor := dRNRS25_corollary_4_5_random_fphp_dagRes_lb hΔ1 hΔn hnm hα2 hm_ge_α2 hr1
    hχ_gt1 (hξ_eq.symm ▸ hξ_le) (hξ_eq.symm ▸ hξΔ) (hξ_eq.symm ▸ hξχ) (hξ_eq.symm ▸ hξΔχ)
    hr_ub (hξ_eq.symm ▸ hw₀_ge)
  have hexp_ge := poly_pigeons_exp_bound hk hε0 hΔ1 hn4 hα2 hα_le hr_lb hlogα_lb hexp_big
  have hmono :
      longRefutationProbability (n ^ k) n Δ
        (Real.exp ((r : ℝ) * (Real.log (α : ℝ)) ^ 2 /
          (34000 * (α : ℝ) * (Real.log ((n ^ k : Nat) : ℝ)) ^ 2))) ≤
      longRefutationProbability (n ^ k) n Δ (Real.exp ((1 / 10 : ℝ) * (n : ℝ) ^ (1 - ε))) := by
    unfold longRefutationProbability
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (Finset.card_le_card (fun G hG => by
      rw [Finset.mem_filter] at hG ⊢
      exact ⟨hG.1, fun π hπ => (Real.exp_le_exp.mpr hexp_ge).trans (hG.2 π hπ)⟩))
  exact hcor.trans hmono

/-- **Corollary 4.7 (`dRNRS25_corollary_4_7_poly_pigeons_const_deg_lb`):** For every `k ≥ 2` and
`0 < ε < 1`, setting `m = n ^ k` and constant left degree `Δ = leftDegree k ε = ⌈(16 k / ε)²⌉₊`,
for all sufficiently large `n` we have
`1 - 1 / (n ^ k - 1) ≤ longRefutationProbability (n ^ k) n (leftDegree k ε) (Real.exp ((1 / 10) * n ^ (1 - ε)))`. -/
theorem dRNRS25_corollary_4_7_poly_pigeons_const_deg_lb (k : Nat) (hk : 2 ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : Nat in atTop,
      1 - 1 / (((n ^ k : Nat) : ℝ) - 1) ≤
        longRefutationProbability (n ^ k) n (leftDegree k ε)
          (Real.exp ((1 / 10 : ℝ) * (n : ℝ) ^ (1 - ε))) := by
  have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hΔ_ge : ((16 * (k : ℝ)) / ε) ^ (2 : Nat) ≤ ((leftDegree k ε : Nat) : ℝ) := Nat.le_ceil _
  have hΔ1 : 1 ≤ leftDegree k ε := Nat.ceil_pos.mpr (by positivity)
  have hev1 : ∀ᶠ n : Nat in atTop, max 4 (leftDegree k ε) ≤ n := eventually_ge_atTop _
  have hev_α : ∀ᶠ n : Nat in atTop, (4 : ℝ) ≤ (n : ℝ) ^ (ε / 8) :=
    eventually_le_rpow_nat (by linarith)
  have hev_log1 : ∀ᶠ n : Nat in atTop, (80 * Real.log 2) / ε ≤ Real.log (n : ℝ) :=
    eventually_le_log_nat _
  have hev_log2 : ∀ᶠ n : Nat in atTop, (2560 * (k : ℝ)) / (9 * ε ^ 2) ≤ Real.log (n : ℝ) :=
    eventually_le_log_nat _
  have hev_r : ∀ᶠ n : Nat in atTop,
      (4 : ℝ) * (leftDegree k ε : ℝ) ≤ (n : ℝ) ^ (1 - 5 * ε / 8) :=
    eventually_le_rpow_nat (by linarith)
  have hev_w0 : ∀ᶠ n : Nat in atTop,
      (200000 : ℝ) * (leftDegree k ε : ℝ) * (k : ℝ) / ε ≤ (n : ℝ) ^ (1 - ε) :=
    eventually_le_rpow_nat (by linarith)
  have hev_exp : ∀ᶠ n : Nat in atTop,
      (2000000000 : ℝ) * (leftDegree k ε : ℝ) * (k : ℝ) ^ 2 / ε ^ 2 ≤ (n : ℝ) ^ (ε / 4) :=
    eventually_le_rpow_nat (by linarith)
  filter_upwards [hev1, hev_α, hev_log1, hev_log2, hev_r, hev_w0, hev_exp]
    with n hn hα_r hlog1 hlog2 hr_big hw0_big hexp_big
  exact poly_pigeons_step_lb hk hε0 hε1 hΔ1 (le_trans (le_max_right _ _) hn)
    (le_trans (le_max_left _ _) hn) hΔ_ge hα_r hlog1 hlog2 hr_big hw0_big hexp_big

/-- **Discharge of External Open Spec (`resolution_length_lower_bound`):**
For every integer `k ≥ 2` and real `ε > 0`, with `m = n ^ k` pigeons and constant left degree
`leftDegree k ε = ⌈(16 k / ε)²⌉₊`, there exists `c > 0` (explicitly `c = 1 / 10`) such that
`Tendsto (fun n => longRefutationProbability (n ^ k) n (leftDegree k ε) (Real.exp (c * n ^ (1 - ε)))) atTop (nhds 1)`.
Discharges `RandomFunctionalPigeonholeResolutionWanted.lean` unconditionally across all `ε > 0`. -/
theorem resolution_length_lower_bound (k : Nat) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : Nat =>
        longRefutationProbability (n ^ k) n (leftDegree k ε)
          (Real.exp (c * (n : ℝ) ^ (1 - ε)))) atTop (nhds 1) := by
  classical
  refine ⟨1 / 10, by norm_num, ?_⟩
  by_cases hε1 : ε < 1
  · -- Regime `0 < ε < 1`: squeeze between `1 - 1 / (n^k - 1)` and `1`.
    have hlow := dRNRS25_corollary_4_7_poly_pigeons_const_deg_lb k hk hε hε1
    have hup : ∀ᶠ n : Nat in atTop,
        longRefutationProbability (n ^ k) n (leftDegree k ε)
          (Real.exp ((1 / 10 : ℝ) * (n : ℝ) ^ (1 - ε))) ≤ 1 := by
      filter_upwards [eventually_ge_atTop (max 2 (leftDegree k ε))] with n hn
      unfold longRefutationProbability
      have htot_pos : (0 : ℝ) < ((graphChoices (n ^ k) n (leftDegree k ε)).card : ℝ) := by
        rw [graphChoices_card]
        have : 0 < Nat.choose n (leftDegree k ε) := Nat.choose_pos (le_trans (le_max_right _ _) hn)
        positivity
      rw [div_le_one htot_pos]
      exact_mod_cast Finset.card_filter_le _ _
    have hlim_low : Tendsto (fun n : Nat => 1 - 1 / (((n ^ k : Nat) : ℝ) - 1)) atTop (nhds 1) := by
      have hpow : Tendsto (fun n : Nat => ((n ^ k : Nat) : ℝ) - 1) atTop atTop := by
        have h1 : Tendsto (fun n : Nat => ((n : ℝ) ^ k)) atTop atTop :=
          (tendsto_pow_atTop (by omega : k ≠ 0)).comp tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun n : Nat => ((n ^ k : Nat) : ℝ)) atTop atTop := by
          simpa using h1
        exact h2.atTop_add tendsto_const_nhds
      have hinv : Tendsto (fun n : Nat => 1 / (((n ^ k : Nat) : ℝ) - 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hpow
      simpa using tendsto_const_nhds.sub hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow hup
  · -- Regime `1 ≤ ε`: `exp((1/10) * n^(1-ε)) < 2 ≤ π.length` for every refutation, so prob = `1`.
    push Not at hε1
    have heq1 : ∀ᶠ n : Nat in atTop,
        longRefutationProbability (n ^ k) n (leftDegree k ε)
          (Real.exp ((1 / 10 : ℝ) * (n : ℝ) ^ (1 - ε))) = 1 := by
      filter_upwards [eventually_ge_atTop (max 2 (leftDegree k ε))] with n hn
      have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
      have hdn : leftDegree k ε ≤ n := le_trans (le_max_right _ _) hn
      have hd1 : 1 ≤ leftDegree k ε := by
        unfold leftDegree
        have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        exact Nat.ceil_pos.mpr (by positivity)
      have htot_pos : (0 : ℝ) < ((graphChoices (n ^ k) n (leftDegree k ε)).card : ℝ) := by
        rw [graphChoices_card]
        have : 0 < Nat.choose n (leftDegree k ε) := Nat.choose_pos hdn
        positivity
      have hexp_lt2 : Real.exp ((1 / 10 : ℝ) * (n : ℝ) ^ (1 - ε)) ≤ 2 := by
        have hrpow_le1 : (n : ℝ) ^ (1 - ε) ≤ 1 := by
          have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          calc (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (0 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
            _ = 1 := Real.rpow_zero _
        have harg : (1 / 10 : ℝ) * (n : ℝ) ^ (1 - ε) ≤ 1 / 10 := by
          have : 0 ≤ (n : ℝ) ^ (1 - ε) := by positivity
          linarith
        have hb := exp_quarter_le_one_add_half (x := 1 / 4) (by norm_num) (le_rfl)
        have hsq : Real.exp (1 / 10) ≤ (Real.exp (1 / 16)) ^ 2 := by
          rw [← Real.exp_nat_mul]
          exact Real.exp_le_exp.mpr (by norm_num)
        have hb' : Real.exp (1 / 16) ≤ 1 + (1 / 4 : ℝ) / 2 := by
          have : (1 / 4 : ℝ) / 4 = 1 / 16 := by norm_num
          rw [← this]
          exact hb
        have hle2 : (Real.exp (1 / 16)) ^ 2 ≤ (1 + (1 / 4 : ℝ) / 2) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hb' 2
        calc Real.exp ((1 / 10 : ℝ) * (n : ℝ) ^ (1 - ε))
            ≤ Real.exp (1 / 10) := Real.exp_le_exp.mpr harg
          _ ≤ (Real.exp (1 / 16)) ^ 2 := hsq
          _ ≤ (1 + (1 / 4 : ℝ) / 2) ^ 2 := hle2
          _ ≤ 2 := by norm_num
      unfold longRefutationProbability
      have hall :
          ((graphChoices (n ^ k) n (leftDegree k ε)).filter fun G =>
            ∀ π : List SeqClause, IsSeqResolutionRefutation (functionalPigeonholeCNF (n ^ k) n G) π →
              Real.exp ((1 / 10 : ℝ) * (n : ℝ) ^ (1 - ε)) ≤ (π.length : ℝ)) =
          graphChoices (n ^ k) n (leftDegree k ε) := by
        apply Finset.filter_true_of_mem
        intro G hG π hπ
        have hlen2 : 2 ≤ π.length := by
          have hne : π ≠ [] := by
            intro h
            have hlast := hπ.2
            rw [h, List.getLast?_nil] at hlast
            cases hlast
          by_contra hlt
          have hlen1 : π.length = 1 := by
            have := List.length_pos_iff.mpr hne; omega
          have h0 : π[0]'(by omega) = [] := by
            have h1 := List.getLast?_eq_some_getLast hne
            rw [hπ.2] at h1
            have h2 := Option.some.inj h1.symm
            rw [List.getLast_eq_getElem hne] at h2
            simpa [hlen1] using h2
          have hs0 := hπ.1 0 (by omega)
          rw [h0, List.take_zero] at hs0
          rcases hs0 with hax | ⟨_, _, hD, _, _, _, _, _⟩ | ⟨_, hD, _⟩
          · -- No clause of `functionalPigeonholeCNF (n^k) n G` is empty!
            classical
            unfold functionalPigeonholeCNF at hax
            rcases List.mem_append.mp hax with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · obtain ⟨p, _, hp⟩ := List.mem_map.mp h1
                have hcard : (G p).card = leftDegree k ε :=
                  (Finset.mem_powersetCard.mp ((Fintype.mem_piFinset.mp hG) p)).2
                have hclen := congrArg List.length hp
                simp [Finset.length_toList, hcard] at hclen
                omega
              · obtain ⟨_, _, h2a⟩ := List.mem_flatMap.mp h2
                obtain ⟨_, _, h2b⟩ := List.mem_flatMap.mp h2a
                obtain ⟨_, _, h2c⟩ := List.mem_map.mp h2b
                cases h2c
            · obtain ⟨_, _, h3a⟩ := List.mem_flatMap.mp h3
              obtain ⟨_, _, h3b⟩ := List.mem_flatMap.mp h3a
              obtain ⟨_, _, h3c⟩ := List.mem_map.mp h3b
              cases h3c
          · cases hD
          · cases hD
        exact hexp_lt2.trans (by exact_mod_cast hlen2)
      rw [hall, div_self (ne_of_gt htot_pos)]
    exact tendsto_const_nhds.congr' (heq1.mono fun _ h => h.symm)

/-! ## Section 3: BSW `w²/N` Barrier Defeat & Sparse-vs-Dense Exponent Boundary -/

/-- **BSW `w²/N` Barrier Defeat on Sparse `FPHP(G)` (`bsw_exponent_vanishes_sparse_fphp`):**
For `k ≥ 3`, `m = n^k` pigeons, and constant left degree `Δ ≥ 1`, even with maximum possible
resolution width `w = (n + 1) * Δ` (all edges incident to `n + 1` pigeons) and `N = Δ * n^k`
variables, the Ben-Sasson–Wigderson size-width exponent `w² / (8 * N)` vanishes to `0` as `n → ∞`,
whereas `resolution_length_lower_bound` proves `exp(Ω(n^{1 - ε}))` length lower bounds. -/
theorem bsw_exponent_vanishes_sparse_fphp (k Δ : Nat) (hk : 3 ≤ k) (hΔ : 1 ≤ Δ) :
    Tendsto (fun n : Nat =>
      (((n + 1 : ℝ) * (Δ : ℝ)) ^ 2) / (8 * ((Δ : ℝ) * (n : ℝ) ^ k))) atTop (nhds 0) := by
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : ∀ᶠ n : Nat in atTop,
      0 ≤ (((n + 1 : ℝ) * (Δ : ℝ)) ^ 2) / (8 * ((Δ : ℝ) * (n : ℝ) ^ k)) ∧
      (((n + 1 : ℝ) * (Δ : ℝ)) ^ 2) / (8 * ((Δ : ℝ) * (n : ℝ) ^ k)) ≤ (Δ : ℝ) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ k :=
      pow_le_pow_right₀ (by linarith) hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    have hsq : ((n + 1 : ℝ) * (Δ : ℝ)) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * (Δ : ℝ) ^ 2 := by nlinarith
    have h1 : 4 * (n : ℝ) ^ 2 * (Δ : ℝ) ^ 2 * (n : ℝ) = 4 * (Δ : ℝ) ^ 2 * (n : ℝ) ^ 3 := by ring
    have h2 : 8 * ((Δ : ℝ) * (n : ℝ) ^ k) * (Δ : ℝ) = 8 * (Δ : ℝ) ^ 2 * (n : ℝ) ^ k := by ring
    nlinarith
  have hlim : Tendsto (fun n : Nat => (Δ : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (hle.mono fun _ h => h.1) (hle.mono fun _ h => h.2)

/-- **Sparse-vs-Dense Exponent Collapse Boundary (`sparse_fphp_exponent_collapses_at_razborov_threshold`):**
At the dense Razborov threshold `m = exp(n ^ (1/3))` (even with `r ≤ n` and optimal `α ≤ n`),
the sparse Theorem 4.4 exponent `r * (ln α)² / (34000 * α * (ln m)²)` collapses to
`≤ 1 / (1000 * n ^ (1/3)) → 0` (using `(ln α)² / α ≤ 4 / e² ≤ 1`). Thus the sparse
pseudo-width bound of de Rezende–Nordström–Risse–Sokolov does not discharge Razborov's
`m`-independent dense `exp(Ω(n^{1/3}))` bound (`RazborovCoreBound` at `m = 2^{n^{1/3}}`). -/
theorem sparse_fphp_exponent_collapses_at_razborov_threshold :
    (∀ (n r α : Nat), 1 ≤ n → r ≤ n → 2 ≤ α →
      let m_log : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
      (r : ℝ) * (Real.log (α : ℝ)) ^ 2 / (34000 * (α : ℝ) * m_log ^ 2) ≤
        ((n : ℝ) ^ ((1 : ℝ) / 3)) / 34000) ∧
    (∀ (n r α : Nat), 1 ≤ n → r ≤ n → 2 ≤ α →
      let m_log : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3)
      (r : ℝ) * (Real.log (α : ℝ)) ^ 2 / (34000 * (α : ℝ) * m_log ^ 2) ≤
        1 / (34000 * (n : ℝ) ^ ((1 : ℝ) / 3))) := by
  -- Elementary inequality: `(ln x)² ≤ x` for all `x ≥ 1` (since `ln x ≤ 2 (√x - 1) ≤ √x`? Even simpler:
  -- `ln(√x) ≤ √x - 1 ≤ √x`, so `(ln x)² = 4 (ln √x)² ≤ 4 x`, wait: `(ln x) ≤ x^(1/2)`!
  -- Actually `ln(x^(1/3)) ≤ x^(1/3) - 1 < x^(1/3)` ⇒ `ln x ≤ 3 x^(1/3)`, and `(ln x)² ≤ 9 x^(2/3) ≤ 9 x`,
  -- OR `ln(x^(1/2)) ≤ x^(1/2) - 1` ⇒ `ln x ≤ 2 x^(1/2)` ⇒ `(ln x)² ≤ 4 x`!
  -- Wait: for `x ≥ 1`, let `t = x^(1/2) ≥ 1`, `ln t ≤ t - 1 < t`, so `ln x = 2 ln t ≤ 2 t`, `(ln x)² ≤ 4 t² = 4 x`!
  -- Even tighter: `ln(x^(1/2)) ≤ x^(1/2) - 1`, and for `u = x^(1/2) ≥ 1`, `4 (u - 1)² / u² < 4`? Wait:
  -- let's check `max_{x ≥ 1} (ln x)² / x = (2/e)² = 4 / e² < 4 / 7.38 < 1`!
  -- Proof of `ln x ≤ √x` for all `x > 0`: `ln(√x) = (1/2) ln x`, and `ln u ≤ u / e`!
  -- Specifically `e * u / e = u`, `ln(u / e) ≤ u / e - 1` ⇒ `ln u ≤ u / e`!
  -- Plug in `u = √x`: `ln(√x) ≤ √x / e` ⇒ `ln x ≤ (2 / e) * √x ≤ √x` (since `e ≥ 2`)!
  -- Square both sides: `(ln x)² ≤ x`!!
  have hlog_sq_le : ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ 2 ≤ x := by
    intro x hx
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hlog_u : Real.log (Real.sqrt x / Real.exp 1) ≤ Real.sqrt x / Real.exp 1 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hsqrt_pos (Real.exp_pos 1))
    rw [Real.log_div (ne_of_gt hsqrt_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp] at hlog_u
    have hlog_sqrt : Real.log (Real.sqrt x) ≤ Real.sqrt x / Real.exp 1 := by linarith
    have hlog_x : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt (by linarith)]; ring
    have hlog_le : Real.log x ≤ Real.sqrt x := by
      have hdiv : 2 * (Real.sqrt x / Real.exp 1) ≤ Real.sqrt x := by
        rw [mul_div_assoc', div_le_iff₀ (Real.exp_pos 1)]
        nlinarith
      linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    calc (Real.log x) ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = x := Real.sq_sqrt (by linarith)
  refine ⟨fun n r α hn hr hα => ?_, fun n r α hn hr hα => ?_⟩
  · intro m_log
    have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrr : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr
    have hαr : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    have hls := hlog_sq_le (α : ℝ) (by linarith)
    have hmlog_pos : 0 < m_log := Real.rpow_pos_of_pos (by linarith) _
    have hmlog_sq : m_log ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp only [m_log]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; norm_num
    have hsplit : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 3) * m_log ^ 2 := by
      rw [hmlog_sq, ← Real.rpow_add (by linarith)]
      norm_num
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hnum : (r : ℝ) * (Real.log (α : ℝ)) ^ 2 ≤ (n : ℝ) * (α : ℝ) :=
      mul_le_mul hrr hls (by positivity) (by linarith)
    nlinarith
  · intro m_log
    have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrr : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr
    have hαr : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    have hls := hlog_sq_le (α : ℝ) (by linarith)
    have hmlog_pos : 0 < m_log := Real.rpow_pos_of_pos (by linarith) _
    have hmlog_sq : m_log ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 3) := by
      dsimp only [m_log]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; norm_num
    have hsplit : m_log ^ 2 = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [hmlog_sq]
      have hmul : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((1 : ℝ) + 1 / 3) := by
        rw [Real.rpow_add (by linarith), Real.rpow_one]
      rw [hmul]
      congr 1; norm_num
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : (r : ℝ) * (Real.log (α : ℝ)) ^ 2 ≤ (n : ℝ) * (α : ℝ) :=
      mul_le_mul hrr hls (by positivity) (by linarith)
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith

/-! ## Section 4: Sparse Bipartite Perfect Matching `PM(G)` Lower Bound (`Theorem 5.4`) -/

/-- Right-vertex cover clause `⋁_{p : h ∈ G p} x_{p, h}` for hole `h : Fin n`. -/
def graphHoleCoverClause {m n : Nat} (G : BipartiteGraph m n) (h : Fin n) : Clause (m * n) :=
  ((List.finRange m).filter fun p => decide (h ∈ G p)).map fun p => ⟨edgeVar m n p h, true⟩

/-- **Bipartite Perfect Matching CNF `bipartitePMCNF G`:** `graphFPHPCNF G` together with the
right-vertex cover clauses `graphHoleCoverClause G h` (`h : Fin n`). -/
def bipartitePMCNF {m n : Nat} (G : BipartiteGraph m n) : CNF (m * n) :=
  graphFPHPCNF G ++ (List.finRange n).map (graphHoleCoverClause G)

/-- Duplicate-free enumeration of all edges `(p, h)` of `G : BipartiteGraph m n`. -/
def bipartiteEdgeList {m n : Nat} (G : BipartiteGraph m n) : List (Fin m × Fin n) :=
  (List.finRange m).flatMap fun p =>
    ((List.finRange n).filter fun h => decide (h ∈ G p)).map fun h => (p, h)

/-- Membership characterization for `bipartiteEdgeList G`. -/
theorem mem_bipartiteEdgeList_iff {m n : Nat} (G : BipartiteGraph m n) (p : Fin m) (h : Fin n) :
    (p, h) ∈ bipartiteEdgeList G ↔ h ∈ G p := by
  simp [bipartiteEdgeList]

/-- `bipartiteEdgeList G` has no duplicate edges. -/
theorem bipartiteEdgeList_nodup {m n : Nat} (G : BipartiteGraph m n) :
    (bipartiteEdgeList G).Nodup := by
  unfold bipartiteEdgeList
  refine List.nodup_flatMap.mpr ⟨fun p _ => ?_, ?_⟩
  · exact ((List.nodup_finRange n).filter _).map fun _ _ heq => (Prod.mk.inj heq).2
  · refine (List.nodup_finRange m).imp_of_mem fun {p₁ p₂} _ _ hne e he₁ he₂ => ?_
    obtain ⟨h₁, _, rfl⟩ := List.mem_map.mp he₁
    obtain ⟨h₂, _, heq⟩ := List.mem_map.mp he₂
    exact hne (Prod.mk.inj heq).1.symm

/-- View a bipartite graph `G : BipartiteGraph m n` as a loopless `TseitinGraph` on `m + n`
vertices (`Fin.castAdd n p` left, `Fin.natAdd m h` right) so `PNP.PerfectMatchingPrincipleCore.pmCNF`
applies directly. -/
def bipartiteTseitinGraph {m n : Nat} (G : BipartiteGraph m n) : TseitinGraph where
  numV := m + n
  numE := (bipartiteEdgeList G).length
  endpoints e :=
    let pair := (bipartiteEdgeList G).get e
    (Fin.castAdd n pair.1, Fin.natAdd m pair.2)
  no_self_loop e := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    have hlt := ((bipartiteEdgeList G).get e).1.isLt
    omega

/-- Embed an edge index of `bipartiteTseitinGraph G` into the `Fin (m * n)` variable grid. -/
def bipartiteEdgeVar {m n : Nat} (G : BipartiteGraph m n)
    (e : Fin (bipartiteTseitinGraph G).numE) : Fin (m * n) :=
  let pair := (bipartiteEdgeList G).get e
  edgeVar m n pair.1 pair.2

/-- `bipartiteEdgeVar G` is injective whenever `0 < n`. -/
theorem bipartiteEdgeVar_inj {m n : Nat} (hn : 0 < n) (G : BipartiteGraph m n) :
    Function.Injective (bipartiteEdgeVar G) := by
  intro e₁ e₂ heq
  obtain ⟨hp, hh⟩ := edgeVar_injective hn heq
  let edges := bipartiteEdgeList G
  have hpair : edges[e₁.val]'e₁.isLt = edges[e₂.val]'e₂.isLt := Prod.ext hp hh
  exact Fin.ext ((List.Nodup.getElem_inj_iff (bipartiteEdgeList_nodup G)).mp hpair)

/-- Map a clause of `bipartiteTseitinGraph G` into `Clause (m * n)`. -/
def mapEdgeClause {m n : Nat} (G : BipartiteGraph m n)
    (C : Clause (bipartiteTseitinGraph G).numE) : Clause (m * n) :=
  C.map fun l => ⟨bipartiteEdgeVar G l.var, l.sign⟩

/-- Every clause of `pmCNF (bipartiteTseitinGraph G)` maps onto a clause subsumed by
`bipartitePMCNF G`. -/
theorem pmCNF_bipartiteTseitinGraph_subsumed {m n : Nat} (G : BipartiteGraph m n)
    {C : Clause (bipartiteTseitinGraph G).numE} (hC : C ∈ pmCNF (bipartiteTseitinGraph G)) :
    ∃ c₀ ∈ bipartitePMCNF G, ∀ l ∈ c₀, l ∈ mapEdgeClause G C := by
  rcases mem_pmCNF_iff.mp hC with ⟨v, rfl⟩ | ⟨v, hcv⟩
  · -- Vertex cover clause at `v : Fin (m + n)`
    by_cases hv : v.val < m
    · let p : Fin m := ⟨v.val, hv⟩
      have hveq : v = Fin.castAdd n p := Fin.ext rfl
      refine ⟨graphPigeonClause G p,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩))), ?_⟩
      intro l hl
      obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hl
      have hhG : h ∈ G p := of_decide_eq_true (List.mem_filter.mp hh).2
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((mem_bipartiteEdgeList_iff G p h).mpr hhG)
      let e : Fin (bipartiteTseitinGraph G).numE := ⟨idx, hidx⟩
      have hget' : (bipartiteEdgeList G).get e = (p, h) := hget
      have he_inc : e ∈ incEdges (bipartiteTseitinGraph G) v := by
        rw [mem_incEdges_iff]
        left
        simp only [bipartiteTseitinGraph, hget', hveq]
      refine List.mem_map.mpr ⟨⟨e, true⟩, List.mem_map.mpr ⟨e, he_inc, rfl⟩, ?_⟩
      simp only [bipartiteEdgeVar, hget']
    · have hvlt : v.val < m + n := v.isLt
      let h : Fin n := ⟨v.val - m, by omega⟩
      have hveq : v = Fin.natAdd m h := Fin.ext (by simp [h]; omega)
      refine ⟨graphHoleCoverClause G h,
        List.mem_append_right _ (List.mem_map.mpr ⟨h, List.mem_finRange h, rfl⟩), ?_⟩
      intro l hl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      have hhG : h ∈ G p := of_decide_eq_true (List.mem_filter.mp hp).2
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((mem_bipartiteEdgeList_iff G p h).mpr hhG)
      let e : Fin (bipartiteTseitinGraph G).numE := ⟨idx, hidx⟩
      have hget' : (bipartiteEdgeList G).get e = (p, h) := hget
      have he_inc : e ∈ incEdges (bipartiteTseitinGraph G) v := by
        rw [mem_incEdges_iff]
        right
        simp only [bipartiteTseitinGraph, hget', hveq]
      refine List.mem_map.mpr ⟨⟨e, true⟩, List.mem_map.mpr ⟨e, he_inc, rfl⟩, ?_⟩
      simp only [bipartiteEdgeVar, hget']
  · -- Exclusion clause `[⟨e₁, false⟩, ⟨e₂, false⟩]` at vertex `v`
    obtain ⟨e₁, e₂, rfl, he₁, he₂, hne⟩ := mem_pairwiseNegClauses_shape hcv
    have hne' : e₁ ≠ e₂ := hne (incEdges_nodup _ v)
    set p₁ := ((bipartiteEdgeList G).get e₁).1
    set h₁ := ((bipartiteEdgeList G).get e₁).2
    set p₂ := ((bipartiteEdgeList G).get e₂).1
    set h₂ := ((bipartiteEdgeList G).get e₂).2
    have hmem₁ : h₁ ∈ G p₁ :=
      (mem_bipartiteEdgeList_iff G p₁ h₁).mp (by simpa [p₁, h₁] using List.get_mem (bipartiteEdgeList G) e₁)
    have hmem₂ : h₂ ∈ G p₂ :=
      (mem_bipartiteEdgeList_iff G p₂ h₂).mp (by simpa [p₂, h₂] using List.get_mem (bipartiteEdgeList G) e₂)
    have hpair_ne : (p₁, h₁) ≠ (p₂, h₂) := fun heq => by
      let edges := bipartiteEdgeList G
      have hget : edges[e₁.val]'e₁.isLt = edges[e₂.val]'e₂.isLt := by
        have h1 : edges[e₁.val]'e₁.isLt = (p₁, h₁) := Prod.eta _
        have h2 : edges[e₂.val]'e₂.isLt = (p₂, h₂) := Prod.eta _
        exact h1.trans (heq.trans h2.symm)
      exact hne' (Fin.ext ((List.Nodup.getElem_inj_iff (bipartiteEdgeList_nodup G)).mp hget))
    rw [mem_incEdges_iff] at he₁ he₂
    by_cases hv : v.val < m
    · have hp₁ : p₁.val = v.val := by
        rcases he₁ with h1 | h1
        · exact congrArg Fin.val h1
        · have := congrArg Fin.val h1; simp only [bipartiteTseitinGraph, Fin.val_natAdd] at this; omega
      have hp₂ : p₂.val = v.val := by
        rcases he₂ with h2 | h2
        · exact congrArg Fin.val h2
        · have := congrArg Fin.val h2; simp only [bipartiteTseitinGraph, Fin.val_natAdd] at this; omega
      have hp_eq : p₁ = p₂ := Fin.ext (hp₁.trans hp₂.symm)
      have hh_ne : h₁ ≠ h₂ := fun hh => hpair_ne (Prod.ext hp_eq hh)
      rcases lt_or_gt_of_ne hh_ne with hlt | hgt
      · refine ⟨[⟨edgeVar m n p₁ h₁, false⟩, ⟨edgeVar m n p₁ h₂, false⟩], ?_, ?_⟩
        · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
          refine List.mem_flatMap.mpr ⟨p₁, List.mem_finRange p₁, ?_⟩
          refine List.mem_flatMap.mpr ⟨h₁, List.mem_filter.mpr ⟨List.mem_finRange h₁, decide_eq_true hmem₁⟩, ?_⟩
          exact List.mem_map.mpr ⟨h₂, List.mem_filter.mpr ⟨List.mem_finRange h₂,
            decide_eq_true ⟨hlt, hp_eq ▸ hmem₂⟩⟩, rfl⟩
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl2
          · exact List.mem_map.mpr ⟨⟨e₁, false⟩, List.mem_cons_self, rfl⟩
          · rw [List.mem_singleton.mp hl2, hp_eq]
            exact List.mem_map.mpr ⟨⟨e₂, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      · refine ⟨[⟨edgeVar m n p₁ h₂, false⟩, ⟨edgeVar m n p₁ h₁, false⟩], ?_, ?_⟩
        · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
          refine List.mem_flatMap.mpr ⟨p₁, List.mem_finRange p₁, ?_⟩
          refine List.mem_flatMap.mpr ⟨h₂, List.mem_filter.mpr ⟨List.mem_finRange h₂,
            decide_eq_true (hp_eq ▸ hmem₂)⟩, ?_⟩
          exact List.mem_map.mpr ⟨h₁, List.mem_filter.mpr ⟨List.mem_finRange h₁,
            decide_eq_true ⟨hgt, hmem₁⟩⟩, rfl⟩
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl2
          · rw [hp_eq]
            exact List.mem_map.mpr ⟨⟨e₂, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
          · rw [List.mem_singleton.mp hl2]
            exact List.mem_map.mpr ⟨⟨e₁, false⟩, List.mem_cons_self, rfl⟩
    · have hh₁ : m + h₁.val = v.val := by
        rcases he₁ with h1 | h1
        · have := congrArg Fin.val h1; simp only [bipartiteTseitinGraph, Fin.val_castAdd] at this
          have := p₁.isLt; omega
        · have := congrArg Fin.val h1; simpa only [bipartiteTseitinGraph, Fin.val_natAdd] using this
      have hh₂ : m + h₂.val = v.val := by
        rcases he₂ with h2 | h2
        · have := congrArg Fin.val h2; simp only [bipartiteTseitinGraph, Fin.val_castAdd] at this
          have := p₂.isLt; omega
        · have := congrArg Fin.val h2; simpa only [bipartiteTseitinGraph, Fin.val_natAdd] using this
      have hh_eq : h₁ = h₂ := Fin.ext (by omega)
      have hp_ne : p₁ ≠ p₂ := fun hp => hpair_ne (Prod.ext hp hh_eq)
      rcases lt_or_gt_of_ne hp_ne with hlt | hgt
      · refine ⟨[⟨edgeVar m n p₁ h₁, false⟩, ⟨edgeVar m n p₂ h₁, false⟩], ?_, ?_⟩
        · refine List.mem_append_left _ (List.mem_append_right _ ?_)
          refine List.mem_flatMap.mpr ⟨p₁, List.mem_finRange p₁, ?_⟩
          refine List.mem_flatMap.mpr ⟨h₁, List.mem_filter.mpr ⟨List.mem_finRange h₁, decide_eq_true hmem₁⟩, ?_⟩
          exact List.mem_map.mpr ⟨p₂, List.mem_filter.mpr ⟨List.mem_finRange p₂,
            decide_eq_true ⟨hlt, hh_eq ▸ hmem₂⟩⟩, rfl⟩
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl2
          · exact List.mem_map.mpr ⟨⟨e₁, false⟩, List.mem_cons_self, rfl⟩
          · rw [List.mem_singleton.mp hl2, hh_eq]
            exact List.mem_map.mpr ⟨⟨e₂, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
      · refine ⟨[⟨edgeVar m n p₂ h₁, false⟩, ⟨edgeVar m n p₁ h₁, false⟩], ?_, ?_⟩
        · refine List.mem_append_left _ (List.mem_append_right _ ?_)
          refine List.mem_flatMap.mpr ⟨p₂, List.mem_finRange p₂, ?_⟩
          refine List.mem_flatMap.mpr ⟨h₁, List.mem_filter.mpr ⟨List.mem_finRange h₁,
            decide_eq_true (hh_eq ▸ hmem₂)⟩, ?_⟩
          exact List.mem_map.mpr ⟨p₁, List.mem_filter.mpr ⟨List.mem_finRange p₁,
            decide_eq_true ⟨hgt, hmem₁⟩⟩, rfl⟩
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl2
          · rw [hh_eq]
            exact List.mem_map.mpr ⟨⟨e₂, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
          · rw [List.mem_singleton.mp hl2]
            exact List.mem_map.mpr ⟨⟨e₁, false⟩, List.mem_cons_self, rfl⟩

/-- **Bridge from `PNP.PerfectMatchingPrincipleCore.pmCNF` to `bipartitePMCNF`:**
Every `DAGResProof` of `pmCNF (bipartiteTseitinGraph G)` simulates to a `DAGResProof` of
`bipartitePMCNF G` of the exact same size (`ρ.size = π.size`). -/
theorem pmCNF_bipartiteTseitinGraph_to_bipartitePMCNF {m n : Nat} (_hn : 0 < n)
    (G : BipartiteGraph m n) (π : DAGResProof (pmCNF (bipartiteTseitinGraph G))) :
    ∃ ρ : DAGResProof (bipartitePMCNF G), ρ.size = π.size := by
  classical
  have hbuild : ∀ (k : Nat) (hk : k ≤ π.steps.length),
      ∃ (steps : List (DAGResStep (m * n))) (hlen : steps.length = k),
        dagStepsValid (bipartitePMCNF G) [] steps = true ∧
        ∀ i : Fin k, ∀ l ∈ (steps[i.val]'(hlen ▸ i.isLt)).clause,
          l ∈ mapEdgeClause G (π.steps[i.val]'(lt_of_lt_of_le i.isLt hk)).clause := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], rfl, rfl, fun i => nomatch i⟩
    | succ k ih =>
        intro hk
        obtain ⟨steps, hlen, hval, hinv⟩ := ih (by omega)
        let clauses := steps.map DAGResStep.clause
        set s := π.steps[k]'(by omega)
        -- Extract validity of step `k` in `π`.
        have hs_val : s.isValid (pmCNF (bipartiteTseitinGraph G))
            ((π.steps.take k).map DAGResStep.clause) = true := by
          have haux : ∀ (prev : List (Clause (bipartiteTseitinGraph G).numE))
              (ss : List (DAGResStep (bipartiteTseitinGraph G).numE)) (idx : Nat)
              (hidx : idx < ss.length),
              dagStepsValid (pmCNF (bipartiteTseitinGraph G)) prev ss = true →
              (ss[idx]'hidx).isValid (pmCNF (bipartiteTseitinGraph G))
                (prev ++ (ss.take idx).map DAGResStep.clause) = true := by
            intro prev ss
            induction ss generalizing prev with
            | nil => intro idx hidx; simp at hidx
            | cons a as ih0 =>
                intro idx hidx hv
                simp only [dagStepsValid, Bool.and_eq_true] at hv
                cases idx with
                | zero => simpa using hv.1
                | succ j =>
                    have hrec := ih0 (prev ++ [a.clause]) j (by simpa using hidx) hv.2
                    simpa [List.take_succ_cons, List.append_assoc] using hrec
          simpa [s] using haux [] π.steps k (by omega) π.valid
        have hnew : ∃ sNew : DAGResStep (m * n),
            sNew.isValid (bipartitePMCNF G) clauses = true ∧
            ∀ l ∈ sNew.clause, l ∈ mapEdgeClause G s.clause := by
          cases hs : s with
          | axiomClause c =>
              rw [hs] at hs_val
              have hc : c ∈ pmCNF (bipartiteTseitinGraph G) := of_decide_eq_true hs_val
              obtain ⟨c₀, hc₀, hsub₀⟩ := pmCNF_bipartiteTseitinGraph_subsumed G hc
              exact ⟨.axiomClause c₀, by simp [DAGResStep.isValid, hc₀], hsub₀⟩
          | weaken idx c =>
              rw [hs] at hs_val
              obtain ⟨c0, hget, hsub0⟩ := weaken_isValid_elim hs_val
              obtain ⟨hidx_lt, hc0_eq⟩ := List.getElem?_eq_some_iff.mp hget
              simp only [List.length_map, List.length_take, Nat.min_eq_left (by omega : k ≤ π.steps.length)] at hidx_lt
              have hidx_s : idx < steps.length := by omega
              have hget' : clauses[idx]? = some (steps[idx]'hidx_s).clause := by
                simp only [clauses, List.getElem?_map, List.getElem?_eq_getElem hidx_s]; rfl
              refine ⟨.weaken idx (steps[idx]'hidx_s).clause,
                weaken_isValid_of hget' (fun _ h => h), fun l hl => ?_⟩
              have h1 := hinv ⟨idx, hidx_lt⟩ l hl
              have hceq : c0 = (π.steps[idx]'(by omega)).clause := by
                rw [← hc0_eq]; simp [List.getElem_take]
              rw [← hceq] at h1
              obtain ⟨lx, hlx, rfl⟩ := List.mem_map.mp h1
              exact List.mem_map.mpr ⟨lx, hsub0 lx hlx, rfl⟩
          | resolve v iL iR c =>
              rw [hs] at hs_val
              obtain ⟨cL, cR, hL, hR, hcond⟩ := resolve_isValid_elim hs_val
              obtain ⟨hiL_lt, hcL_eq⟩ := List.getElem?_eq_some_iff.mp hL
              obtain ⟨hiR_lt, hcR_eq⟩ := List.getElem?_eq_some_iff.mp hR
              simp only [List.length_map, List.length_take,
                Nat.min_eq_left (by omega : k ≤ π.steps.length)] at hiL_lt hiR_lt
              have hiL_s : iL < steps.length := by omega
              have hiR_s : iR < steps.length := by omega
              have hgetL' : clauses[iL]? = some (steps[iL]'hiL_s).clause := by
                simp only [clauses, List.getElem?_map, List.getElem?_eq_getElem hiL_s]; rfl
              have hgetR' : clauses[iR]? = some (steps[iR]'hiR_s).clause := by
                simp only [clauses, List.getElem?_map, List.getElem?_eq_getElem hiR_s]; rfl
              set cL' := (steps[iL]'hiL_s).clause
              set cR' := (steps[iR]'hiR_s).clause
              have hcL_s : cL = (π.steps[iL]'(by omega)).clause := by
                rw [← hcL_eq]; simp [List.getElem_take]
              have hcR_s : cR = (π.steps[iR]'(by omega)).clause := by
                rw [← hcR_eq]; simp [List.getElem_take]
              simp only [resolveCond, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                decide_eq_true_eq] at hcond
              rcases hcond with ⟨⟨⟨_, _⟩, hLall⟩, hRall⟩
              let v' := bipartiteEdgeVar G v
              have hsubL : ∀ l ∈ cL', l ≠ ⟨v', true⟩ → l ∈ mapEdgeClause G c := by
                intro l hl hne
                have hm := hinv ⟨iL, hiL_lt⟩ l hl
                rw [← hcL_s] at hm
                obtain ⟨lx, hlx, rfl⟩ := List.mem_map.mp hm
                have hne_x : lx ≠ ⟨v, true⟩ := fun heq => hne (by rw [heq])
                exact List.mem_map.mpr ⟨lx, (hLall lx hlx).resolve_left hne_x, rfl⟩
              have hsubR : ∀ l ∈ cR', l ≠ ⟨v', false⟩ → l ∈ mapEdgeClause G c := by
                intro l hl hne
                have hm := hinv ⟨iR, hiR_lt⟩ l hl
                rw [← hcR_s] at hm
                obtain ⟨lx, hlx, rfl⟩ := List.mem_map.mp hm
                have hne_x : lx ≠ ⟨v, false⟩ := fun heq => hne (by rw [heq])
                exact List.mem_map.mpr ⟨lx, (hRall lx hlx).resolve_left hne_x, rfl⟩
              by_cases hpL : ⟨v', true⟩ ∈ cL'
              · by_cases hpR : ⟨v', false⟩ ∈ cR'
                · let res := (cL'.filter fun l => decide (l ≠ ⟨v', true⟩)) ++
                    (cR'.filter fun l => decide (l ≠ ⟨v', false⟩))
                  refine ⟨.resolve v' iL iR res, ?_, ?_⟩
                  · refine resolve_isValid_of hgetL' hgetR' ?_
                    simp only [resolveCond, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                      decide_eq_true_eq, res, List.mem_append, List.mem_filter]
                    refine ⟨⟨⟨hpL, hpR⟩, fun l hl => ?_⟩, fun l hl => ?_⟩
                    · by_cases hlv : l = ⟨v', true⟩
                      · exact Or.inl hlv
                      · exact Or.inr (Or.inl ⟨hl, hlv⟩)
                    · by_cases hlv : l = ⟨v', false⟩
                      · exact Or.inl hlv
                      · exact Or.inr (Or.inr ⟨hl, hlv⟩)
                  · intro l hl
                    simp only [DAGResStep.clause, res, List.mem_append, List.mem_filter,
                      decide_eq_true_eq] at hl
                    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · exact hsubL l h1 h2
                    · exact hsubR l h1 h2
                · refine ⟨.weaken iR cR', weaken_isValid_of hgetR' (fun _ h => h), fun l hl => ?_⟩
                  exact hsubR l hl (fun heq => hpR (heq ▸ hl))
              · refine ⟨.weaken iL cL', weaken_isValid_of hgetL' (fun _ h => h), fun l hl => ?_⟩
                exact hsubL l hl (fun heq => hpL (heq ▸ hl))
        obtain ⟨sNew, hvalNew, hsubNew⟩ := hnew
        have hval_app : dagStepsValid (bipartitePMCNF G) [] (steps ++ [sNew]) = true := by
          have haux : ∀ (prev : List (Clause (m * n))) (ss : List (DAGResStep (m * n))),
              dagStepsValid (bipartitePMCNF G) prev ss = true →
              sNew.isValid (bipartitePMCNF G) (prev ++ ss.map DAGResStep.clause) = true →
              dagStepsValid (bipartitePMCNF G) prev (ss ++ [sNew]) = true := by
            intro prev ss
            induction ss generalizing prev with
            | nil => intro _ hv; simpa [dagStepsValid] using hv
            | cons a as ih0 =>
                intro hv1 hv2
                simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at hv1 ⊢
                exact ⟨hv1.1, ih0 (prev ++ [a.clause]) hv1.2 (by simpa [List.append_assoc] using hv2)⟩
          exact haux [] steps hval (by simpa [clauses] using hvalNew)
        refine ⟨steps ++ [sNew], by simp [hlen], hval_app, fun i l hl => ?_⟩
        by_cases hik : i.val < k
        · rw [List.getElem_append_left (by omega)] at hl
          exact hinv ⟨i.val, hik⟩ l hl
        · have heq : i.val = k := by omega
          have hl' : l ∈ sNew.clause := by
            have hge : steps.length ≤ i.val := by omega
            rw [List.getElem_append_right hge] at hl
            have hz : i.val - steps.length = 0 := by omega
            simpa [hz] using hl
          have hseq : π.steps[i.val]'(lt_of_lt_of_le i.isLt hk) = s := by
            dsimp only [s]; congr 1
          rw [hseq]
          exact hsubNew l hl'
  obtain ⟨steps, hlen, hval, hinv⟩ := hbuild π.steps.length le_rfl
  have hne : steps ≠ [] := by
    intro h; rw [h, List.length_nil] at hlen
    exact π.nonempty (List.eq_nil_of_length_eq_zero hlen.symm)
  have hpos : 0 < π.steps.length := List.length_pos_iff.mpr π.nonempty
  have hlast : (steps.getLast hne).clause = [] := by
    rw [List.getLast_eq_getElem hne]
    have hsub := hinv ⟨π.steps.length - 1, by omega⟩
    have hpi_last : (π.steps[π.steps.length - 1]'(by omega)).clause = [] := by
      rw [← List.getLast_eq_getElem π.nonempty]; exact π.last_nil
    cases hcl : (steps[steps.length - 1]'(by omega)).clause with
    | nil => rfl
    | cons l _ =>
        have hl' : l ∈ (steps[π.steps.length - 1]'(by omega)).clause := by
          have heq : steps[π.steps.length - 1]'(by omega) = steps[steps.length - 1]'(by omega) := by
            congr 1; omega
          rw [heq, hcl]
          exact List.mem_cons_self
        have hmem := hsub l hl'
        rw [hpi_last] at hmem
        simp [mapEdgeClause] at hmem
  exact ⟨{ steps := steps, valid := hval, nonempty := hne, last_nil := hlast }, hlen⟩


/-! ### Section 4.1: Axiom Subspace Witness, Lazy Extension (`Lemma 5.12`), & Theorem 5.4 (`PM(G)`) -/

/-- Every axiom `A ∈ bipartitePMCNF G` has a single witness vertex `v` (`S.card + R.card = 1`)
whose covering forces `pmClauseSubspace = ⊥` (Lemma 5.11, first part). -/
theorem pm_axiom_witness_bot {m n : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    (dims : Fin (m + n) → Nat) (V_H : Finset (Fin (m + n)))
    {A : Clause (m * n)} (hA : A ∈ bipartitePMCNF G) :
    ∃ (S : Finset (Fin m)) (R : Finset (Fin n)),
      S.card + R.card = 1 ∧ pmClauseSubspace G hn dims V_H A S R = ⊥ := by
  have hsat_v : ∀ (S : Finset (Fin m)) (R : Finset (Fin n)),
      (∀ φ : PartialMatching G, S ⊆ φ.dom → R ⊆ φ.dom.image φ.toFun →
        pmMatchingSatClause hn φ A = true) →
      pmClauseSubspace G hn dims V_H A S R = ⊥ := by
    intro S R hforce
    rw [eq_bot_iff]
    refine iSup₂_le fun φ hφ => ?_
    have ht := hforce φ hφ.2.1 hφ.2.2.1
    have hf := hφ.2.2.2
    rw [ht] at hf; cases hf
  unfold bipartitePMCNF graphFPHPCNF graphFuncClauses graphHoleClauses at hA
  simp only [List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hA
  rcases hA with (((⟨p, rfl⟩ | ⟨p, h₁, hh₁, h₂, ⟨hne, hh₂⟩, rfl⟩) |
      ⟨p₁, h, hh₁, p₂, ⟨hne, hh₂⟩, rfl⟩) | ⟨h, rfl⟩)
  · refine ⟨{p}, ∅, by simp, hsat_v {p} ∅ fun φ hS _ => ?_⟩
    have hp : p ∈ φ.dom := hS (Finset.mem_singleton_self p)
    simp only [pmMatchingSatClause, List.any_eq_true]
    refine ⟨⟨edgeVar m n p (φ.toFun p), true⟩, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨φ.toFun p, List.mem_filter.mpr
        ⟨List.mem_finRange _, decide_eq_true (φ.mem_graph p hp)⟩, rfl⟩
    · exact pmMatchingSatLit_of_edge hp rfl (by
        simp [pmSingleEdgeSatLit, varPigeon_edgeVar, varHole_edgeVar])
  · refine ⟨{p}, ∅, by simp, hsat_v {p} ∅ fun φ hS _ => ?_⟩
    have hp : p ∈ φ.dom := hS (Finset.mem_singleton_self p)
    simp only [pmMatchingSatClause, List.any_eq_true]
    by_cases heq : φ.toFun p = h₁
    · refine ⟨⟨edgeVar m n p h₂, false⟩, List.mem_cons_of_mem _ List.mem_cons_self,
        pmMatchingSatLit_of_edge hp rfl ?_⟩
      have hne' : h₂ ≠ φ.toFun p := fun h' => ne_of_lt hne (heq.symm.trans h'.symm)
      simp [pmSingleEdgeSatLit, varPigeon_edgeVar, varHole_edgeVar, hne']
    · refine ⟨⟨edgeVar m n p h₁, false⟩, List.mem_cons_self, pmMatchingSatLit_of_edge hp rfl ?_⟩
      simp [pmSingleEdgeSatLit, varPigeon_edgeVar, varHole_edgeVar, Ne.symm heq]
  · refine ⟨∅, {h}, by simp, hsat_v ∅ {h} fun φ _ hR => ?_⟩
    obtain ⟨p, hp, hph⟩ := Finset.mem_image.mp (hR (Finset.mem_singleton_self h))
    simp only [pmMatchingSatClause, List.any_eq_true]
    by_cases heq : p = p₁
    · refine ⟨⟨edgeVar m n p₂ h, false⟩, List.mem_cons_of_mem _ List.mem_cons_self,
        pmMatchingSatLit_of_edge hp hph ?_⟩
      have hne' : p₂ ≠ p := fun h' => ne_of_lt hne (heq.symm.trans h'.symm)
      simp [pmSingleEdgeSatLit, varPigeon_edgeVar, varHole_edgeVar, hne']
    · refine ⟨⟨edgeVar m n p₁ h, false⟩, List.mem_cons_self, pmMatchingSatLit_of_edge hp hph ?_⟩
      simp [pmSingleEdgeSatLit, varPigeon_edgeVar, varHole_edgeVar, Ne.symm heq]
  · refine ⟨∅, {h}, by simp, hsat_v ∅ {h} fun φ _ hR => ?_⟩
    obtain ⟨p, hp, hph⟩ := Finset.mem_image.mp (hR (Finset.mem_singleton_self h))
    simp only [pmMatchingSatClause, List.any_eq_true]
    refine ⟨⟨edgeVar m n p h, true⟩, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨p, List.mem_filter.mpr
        ⟨List.mem_finRange _, decide_eq_true (hph ▸ φ.mem_graph p hp)⟩, rfl⟩
    · exact pmMatchingSatLit_of_edge hp hph (by
        simp [pmSingleEdgeSatLit, varPigeon_edgeVar, varHole_edgeVar])


/-- **Claims 5.13–5.15 (`pm_lazy_extend_left_span`):** Algorithm 1 (`ExtendMatching`) lazily
extends `φ` over `T ⊆ V_L` using pairwise-disjoint private hole sets `H' p ⊆ G p` lying in
`V_H \ N_{G'}(S_keep)`, preserving `S_keep`, `R_keep`, `NoPigeonPigeonEdge`, and `C|_ψ = false`
while spanning `pmMatchingSubspace dims V_H φ`. -/
theorem pm_lazy_extend_left_span {m n : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    (dims : Fin (m + n) → Nat) (V_H : Finset (Fin (m + n))) (C : Clause (m * n))
    (M : Submodule ℚ (TensorSpace dims)) (S_keep : Finset (Fin m)) (R_keep : Finset (Fin n))
    (T : Finset (Fin m)) (H' : Fin m → Finset (Fin n))
    (hHsub : ∀ p ∈ T, H' p ⊆ G p)
    (hHVH : ∀ p ∈ T, ∀ h ∈ H' p, pmToRight h ∈ V_H)
    (hHnoS : ∀ p ∈ T, ∀ h ∈ H' p, ∀ q ∈ S_keep, h ∉ G q)
    (hHnoC : ∀ p ∈ T, ∀ h ∈ H' p, pmSingleEdgeSatClause hn p h C = false)
    (hHcard : ∀ p ∈ T, dims (pmToLeft p) ≤ (H' p).card)
    (hHpos : ∀ p ∈ T, 1 ≤ (H' p).card)
    (hHdisj : ∀ p₁ ∈ T, ∀ p₂ ∈ T, p₁ ≠ p₂ → Disjoint (H' p₁) (H' p₂)) :
    ∀ (k : Nat) (φ : PartialMatching G),
      (T.filter fun p => ¬ (p ∈ φ.dom ∧ φ.toFun p ∈ H' p)).card ≤ k →
      NoPigeonPigeonEdge V_H φ →
      S_keep ⊆ φ.dom →
      R_keep ⊆ φ.dom.image φ.toFun →
      pmMatchingSatClause hn φ C = false →
      (∀ ψ : PartialMatching G,
        NoPigeonPigeonEdge V_H ψ →
        S_keep ∪ T ⊆ ψ.dom →
        R_keep ⊆ ψ.dom.image ψ.toFun →
        ψ.dom.card ≤ φ.dom.card + k →
        pmMatchingSatClause hn ψ C = false →
        pmMatchingSubspace dims V_H ψ ≤ M) →
      pmMatchingSubspace dims V_H φ ≤ M := by
  classical
  intro k
  induction k with
  | zero =>
      intro φ hrem hnoPP hS hR hnotC hext
      have hTsub : T ⊆ φ.dom := fun p hp => by
        by_contra hnot
        have hmem : p ∈ T.filter fun q => ¬ (q ∈ φ.dom ∧ φ.toFun q ∈ H' q) :=
          Finset.mem_filter.mpr ⟨hp, fun h => hnot h.1⟩
        have hpos := Finset.card_pos.mpr ⟨p, hmem⟩
        omega
      exact hext φ hnoPP (Finset.union_subset hS hTsub) hR (by omega) hnotC
  | succ k ih =>
      intro φ hrem hnoPP hS hR hnotC hext
      by_cases hdone : T ⊆ φ.dom
      · exact hext φ hnoPP (Finset.union_subset hS hdone) hR (by omega) hnotC
      · obtain ⟨p₀, hp₀T, hp₀_dom⟩ := Finset.not_subset.mp hdone
        -- For every `h ∈ H' p₀`, the lazy update `ψ_h` satisfies `λ(ψ_h) ≤ M` by IH.
        have hstep : ∀ (h : Fin n) (hh : h ∈ H' p₀),
            pmMatchingSubspace dims V_H (pmLazyUpdate φ p₀ h hp₀_dom (hHsub p₀ hp₀T hh)) ≤ M := by
          intro h hh
          set φ' := pmLazyUpdate φ p₀ h hp₀_dom (hHsub p₀ hp₀T hh)
          have hrem' : (T.filter fun p => ¬ (p ∈ φ'.dom ∧ φ'.toFun p ∈ H' p)).card ≤ k := by
            have hssub : (T.filter fun p => ¬ (p ∈ φ'.dom ∧ φ'.toFun p ∈ H' p)) ⊂
                (T.filter fun p => ¬ (p ∈ φ.dom ∧ φ.toFun p ∈ H' p)) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun p hp => ?_, fun heq => ?_⟩
              · rcases Finset.mem_filter.mp hp with ⟨hpT, hpnot⟩
                refine Finset.mem_filter.mpr ⟨hpT, fun ⟨hpdom, hph⟩ => hpnot ?_⟩
                have hne : p ≠ p₀ := fun h' => hp₀_dom (h' ▸ hpdom)
                have hne_h : φ.toFun p ≠ h := fun heq_h =>
                  Finset.disjoint_left.mp (hHdisj p hpT p₀ hp₀T hne) hph (heq_h ▸ hh)
                refine ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpdom, hne_h⟩), ?_⟩
                simpa [φ', pmLazyUpdate, hne] using hph
              · have hp₀_in : p₀ ∈ T.filter fun p => ¬ (p ∈ φ.dom ∧ φ.toFun p ∈ H' p) :=
                  Finset.mem_filter.mpr ⟨hp₀T, fun h1 => hp₀_dom h1.1⟩
                rw [← heq] at hp₀_in
                exact (Finset.mem_filter.mp hp₀_in).2
                  ⟨Finset.mem_insert_self _ _, by simpa [φ', pmLazyUpdate] using hh⟩
            have hlt := Finset.card_lt_card hssub
            omega
          have hnoPP' : NoPigeonPigeonEdge V_H φ' := fun p hp => by
            by_cases hp0 : p = p₀
            · rw [hp0]; right; simpa [φ', pmLazyUpdate] using hHVH p₀ hp₀T h hh
            · have hp1 := (Finset.mem_insert.mp hp).resolve_left hp0
              have hq := (Finset.mem_filter.mp hp1).1
              simpa [φ', pmLazyUpdate, hp0] using hnoPP p hq
          have hS' : S_keep ⊆ φ'.dom := fun q hqS =>
            Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hS hqS, fun heq =>
              hHnoS p₀ hp₀T h hh q hqS (heq ▸ φ.mem_graph q (hS hqS))⟩)
          have hR' : R_keep ⊆ φ'.dom.image φ'.toFun := fun r hr => by
            obtain ⟨q, hq, hqr⟩ := Finset.mem_image.mp (hR hr)
            by_cases hrh : r = h
            · exact Finset.mem_image.mpr ⟨p₀, Finset.mem_insert_self _ _, by simp [φ', pmLazyUpdate, hrh]⟩
            · have hne : q ≠ p₀ := fun h' => hp₀_dom (h' ▸ hq)
              exact Finset.mem_image.mpr ⟨q,
                Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq, hqr.symm ▸ hrh⟩),
                by simpa [φ', pmLazyUpdate, hne] using hqr⟩
          have hnotC' : pmMatchingSatClause hn φ' C = false := by
            let φ_drop : PartialMatching G :=
              { dom := φ.dom.filter fun q => φ.toFun q ≠ h
                toFun := φ.toFun
                mem_graph := fun q hq => φ.mem_graph q (Finset.mem_filter.mp hq).1
                injOn := fun q₁ hq₁ q₂ hq₂ =>
                  φ.injOn q₁ (Finset.mem_filter.mp hq₁).1 q₂ (Finset.mem_filter.mp hq₂).1 }
            have hdrop_sub : φ_drop.dom ⊆ φ.dom := Finset.filter_subset _ φ.dom
            have hdrop_not : pmMatchingSatClause hn φ_drop C = false :=
              not_pmMatchingSatClause_of_sub hdrop_sub (fun _ _ => rfl) hnotC
            have hp0_drop : p₀ ∉ φ_drop.dom := fun h1 => hp₀_dom (Finset.mem_filter.mp h1).1
            have hh_drop : h ∉ φ_drop.dom.image φ_drop.toFun := by
              intro him; obtain ⟨q, hq, hqh⟩ := Finset.mem_image.mp him
              exact (Finset.mem_filter.mp hq).2 hqh
            exact not_pmMatchingSatClause_insert (hHsub p₀ hp₀T hh) hp0_drop hh_drop hdrop_not
              (hHnoC p₀ hp₀T h hh)
          have hcard' : φ'.dom.card ≤ φ.dom.card + 1 := by
            have h1 : φ'.dom.card ≤ (φ.dom.filter fun q => φ.toFun q ≠ h).card + 1 :=
              Finset.card_insert_le _ _
            have h2 : (φ.dom.filter fun q => φ.toFun q ≠ h).card ≤ φ.dom.card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            omega
          exact ih φ' hrem' hnoPP' hS' hR' hnotC' fun ψ h1 h2 h3 h4 h5 =>
            hext ψ h1 h2 h3 (by omega) h5
        -- Helper: any generator `v` of `λ(φ)` with coordinate `toLeft p₀` replaced by `vandermondeVec h`
        -- lies in `λ(pmLazyUpdate φ p₀ h ...)`.
        have hlift : ∀ (v : ∀ u : Fin (m + n), Fin (dims u) → ℚ),
            (∀ u, v u ∈ pmMatchingCoordSet dims V_H φ u) →
            ∀ h ∈ H' p₀,
              pureTensor (setCoord v (pmToLeft p₀)
                (if pmToLeft p₀ ∈ V_H then v (pmToLeft p₀)
                 else vandermondeVec (dims (pmToLeft p₀)) (h.val : ℚ))) ∈ M := by
          intro v hv h hh
          refine hstep h hh (Submodule.subset_span ⟨_, fun u => ?_, rfl⟩)
          set φ' := pmLazyUpdate φ p₀ h hp₀_dom (hHsub p₀ hp₀T hh)
          by_cases hu : u = pmToLeft p₀
          · subst hu
            rw [setCoord_self]
            unfold pmMatchingCoordSet
            dsimp only
            by_cases huH : pmToLeft p₀ ∈ V_H
            · simp only [huH, ↓reduceIte]; trivial
            · have hlt_p0 : (pmToLeft (n := n) p₀).val < m := p₀.isLt
              simp only [huH, ↓reduceIte, hlt_p0, ↓reduceDIte]
              have hp0_eq : (⟨(pmToLeft (n := n) p₀).val, hlt_p0⟩ : Fin m) = p₀ :=
                Fin.ext rfl
              have hp0in : (⟨(pmToLeft (n := n) p₀).val, hlt_p0⟩ : Fin m) ∈ φ'.dom := by
                rw [hp0_eq]; exact Finset.mem_insert_self p₀ _
              simp only [hp0in, ↓reduceIte, Set.mem_singleton_iff]
              rw [hp0_eq]; simp [φ', pmLazyUpdate]
          · rw [setCoord_ne v hu]
            have hvu := hv u
            unfold pmMatchingCoordSet at hvu ⊢
            dsimp only at hvu ⊢
            by_cases huH : u ∈ V_H
            · simp only [huH, ↓reduceIte]; trivial
            · simp only [huH, ↓reduceIte] at hvu ⊢
              by_cases hum : u.val < m
              · simp only [hum, ↓reduceDIte] at hvu ⊢
                have hne_p : (⟨u.val, hum⟩ : Fin m) ≠ p₀ := fun h' =>
                  hu (Fin.ext (by rw [pmToLeft, Fin.val_castAdd]; exact congrArg Fin.val h'))
                by_cases hdom' : (⟨u.val, hum⟩ : Fin m) ∈ φ'.dom
                · have hdom_φ : (⟨u.val, hum⟩ : Fin m) ∈ φ.dom := by
                    rcases Finset.mem_insert.mp hdom' with h1 | h1
                    · exact False.elim (hne_p h1)
                    · exact (Finset.mem_filter.mp h1).1
                  simp only [hdom', hdom_φ, ↓reduceIte] at hvu ⊢
                  have htofun : φ'.toFun ⟨u.val, hum⟩ = φ.toFun ⟨u.val, hum⟩ := by
                    simp [φ', pmLazyUpdate, hne_p]
                  rwa [htofun]
                · simp only [hdom', ↓reduceIte]; trivial
              · simp only [hum, ↓reduceDIte] at hvu ⊢
                have hhr_ne : (⟨u.val - m, by have := u.isLt; omega⟩ : Fin n) ≠ h := fun heq => by
                  have hu_eq : u = pmToRight h :=
                    Fin.ext (by
                      have h1 := congrArg Fin.val heq
                      dsimp only at h1
                      simp only [pmToRight, Fin.val_natAdd]
                      have := u.isLt; omega)
                  exact huH (hu_eq ▸ hHVH p₀ hp₀T h hh)
                split_ifs at hvu ⊢ with hex' hex hex
                · have hch : Classical.choose hex' = Classical.choose hex := by
                    have h1 := Classical.choose_spec hex'
                    have h2 := Classical.choose_spec hex
                    have h1_in : Classical.choose hex' ∈ φ.dom ∧
                        φ.toFun (Classical.choose hex') = ⟨u.val - m, by have := u.isLt; omega⟩ := by
                      rcases Finset.mem_insert.mp h1.1 with h1e | h1m
                      · have h2' := h1.2; rw [h1e] at h2'
                        simp only [φ', pmLazyUpdate, ↓reduceIte] at h2'
                        exact False.elim (hhr_ne h2'.symm)
                      · have hq := (Finset.mem_filter.mp h1m).1
                        have hne : Classical.choose hex' ≠ p₀ := fun h' => hp₀_dom (h' ▸ hq)
                        have h12 := h1.2
                        dsimp only [φ', pmLazyUpdate] at h12
                        split_ifs at h12 with hEq
                        · exact False.elim (hne hEq)
                        · exact ⟨hq, h12⟩
                    exact φ.injOn _ h1_in.1 _ h2.1 (h1_in.2.trans h2.2.symm)
                  rwa [hch]
                · exfalso
                  obtain ⟨p, hp, hpr⟩ := hex'
                  by_cases hp0 : p = p₀
                  · subst hp0; simp only [φ', pmLazyUpdate, ↓reduceIte] at hpr; exact hhr_ne hpr.symm
                  · have hq := (Finset.mem_filter.mp ((Finset.mem_insert.mp hp).resolve_left hp0)).1
                    exact hex ⟨p, hq, by simpa [φ', pmLazyUpdate, hp0] using hpr⟩
                · trivial
                · trivial
        -- Combine via Vandermonde spanning (if `toLeft p₀ ∉ V_H`) or a single choice (if `∈ V_H`).
        refine Submodule.span_le.mpr ?_
        rintro x ⟨v, hv, rfl⟩
        have hv_eq : setCoord v (pmToLeft p₀)
            (v (pmToLeft p₀)) = v := by
          funext u; by_cases h : u = pmToLeft p₀
          · rw [h]; exact setCoord_self v _ _
          · exact setCoord_ne v h _
        by_cases hp0H : pmToLeft p₀ ∈ V_H
        · have hpos0 : 1 ≤ (H' p₀).card := hHpos p₀ hp₀T
          obtain ⟨h, hh⟩ := Finset.card_pos.mp (by omega : 0 < (H' p₀).card)
          have h1 := hlift v hv h hh
          simpa [hp0H, hv_eq] using h1
        · rw [← hv_eq]
          have hspan_top := vandermonde_span_top_of_card_ge (hHcard p₀ hp₀T)
          refine pureTensor_mem_of_coord_span v (pmToLeft p₀) (hspan_top ▸ Submodule.mem_top) ?_
          rintro _ ⟨h, hh, rfl⟩
          simpa [hp0H] using hlift v hv h hh

/-- Greedy right-vertex extension (`Section 5.4`, Part 2): extends `φ` to cover `D_R ⊆ V_R`
using high-degree neighbors in `V_H \ (N_C(pmToRight h) ∪ φ.dom)`. -/
theorem pm_greedy_extend_right_span {m n : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    (dims : Fin (m + n) → Nat) (V_H : Finset (Fin (m + n))) (C : Clause (m * n))
    (M : Submodule ℚ (TensorSpace dims)) (S_keep : Finset (Fin m)) (R_keep : Finset (Fin n))
    (D_R : Finset (Fin n)) (B : Nat)
    (hdeg_avail : ∀ h ∈ D_R,
      dims (pmToRight h) + B + D_R.card ≤
        ((Finset.univ.filter fun p : Fin m =>
          h ∈ G p ∧ pmToLeft p ∈ V_H ∧ pmSingleEdgeSatClause hn p h C = false)).card)
    (hpos_avail : ∀ h ∈ D_R,
      1 + B + D_R.card ≤
        ((Finset.univ.filter fun p : Fin m =>
          h ∈ G p ∧ pmToLeft p ∈ V_H ∧ pmSingleEdgeSatClause hn p h C = false)).card) :
    ∀ (k : Nat) (φ : PartialMatching G),
      (D_R.filter fun h => h ∉ φ.dom.image φ.toFun).card ≤ k →
      φ.dom.card + (D_R.filter fun h => h ∉ φ.dom.image φ.toFun).card ≤ B + D_R.card →
      NoPigeonPigeonEdge V_H φ →
      S_keep ⊆ φ.dom →
      R_keep ⊆ φ.dom.image φ.toFun →
      pmMatchingSatClause hn φ C = false →
      (∀ ψ : PartialMatching G,
        NoPigeonPigeonEdge V_H ψ →
        S_keep ⊆ ψ.dom →
        R_keep ∪ D_R ⊆ ψ.dom.image ψ.toFun →
        pmMatchingSatClause hn ψ C = false →
        pmMatchingSubspace dims V_H ψ ≤ M) →
      pmMatchingSubspace dims V_H φ ≤ M := by
  classical
  intro k
  induction k with
  | zero =>
      intro φ hrem _ hnoPP hS hR hnotC hext
      have hDRsub : D_R ⊆ φ.dom.image φ.toFun := fun h hh => by
        by_contra hnot
        have hmem : h ∈ D_R.filter fun r => r ∉ φ.dom.image φ.toFun :=
          Finset.mem_filter.mpr ⟨hh, hnot⟩
        have hpos := Finset.card_pos.mpr ⟨h, hmem⟩
        omega
      exact hext φ hnoPP hS (Finset.union_subset hR hDRsub) hnotC
  | succ k ih =>
      intro φ hrem hbound hnoPP hS hR hnotC hext
      by_cases hdone : D_R ⊆ φ.dom.image φ.toFun
      · exact hext φ hnoPP hS (Finset.union_subset hR hdone) hnotC
      · obtain ⟨h₀, hh₀D, hh₀_im⟩ := Finset.not_subset.mp hdone
        let avail : Finset (Fin m) :=
          (Finset.univ.filter fun p : Fin m =>
            h₀ ∈ G p ∧ pmToLeft p ∈ V_H ∧ pmSingleEdgeSatClause hn p h₀ C = false) \ φ.dom
        have hrem_pos : 1 ≤ (D_R.filter fun h => h ∉ φ.dom.image φ.toFun).card :=
          Finset.card_pos.mpr ⟨h₀, Finset.mem_filter.mpr ⟨hh₀D, hh₀_im⟩⟩
        have havail_card : dims (pmToRight h₀) ≤ avail.card := by
          have h1 := hdeg_avail h₀ hh₀D
          have h2 : (Finset.univ.filter fun p : Fin m =>
              h₀ ∈ G p ∧ pmToLeft p ∈ V_H ∧ pmSingleEdgeSatClause hn p h₀ C = false).card ≤
              avail.card + φ.dom.card := by
            have hs : (Finset.univ.filter fun p : Fin m =>
                h₀ ∈ G p ∧ pmToLeft p ∈ V_H ∧ pmSingleEdgeSatClause hn p h₀ C = false) ⊆
                avail ∪ φ.dom := fun p hp => by
              by_cases hpd : p ∈ φ.dom
              · exact Finset.mem_union_right _ hpd
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hpd⟩)
            exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
          omega
        have havail_pos : 1 ≤ avail.card := by
          have h1 := hpos_avail h₀ hh₀D
          have h2 : (Finset.univ.filter fun p : Fin m =>
              h₀ ∈ G p ∧ pmToLeft p ∈ V_H ∧ pmSingleEdgeSatClause hn p h₀ C = false).card ≤
              avail.card + φ.dom.card := by
            have hs : (Finset.univ.filter fun p : Fin m =>
                h₀ ∈ G p ∧ pmToLeft p ∈ V_H ∧ pmSingleEdgeSatClause hn p h₀ C = false) ⊆
                avail ∪ φ.dom := fun p hp => by
              by_cases hpd : p ∈ φ.dom
              · exact Finset.mem_union_right _ hpd
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, hpd⟩)
            exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
          omega
        have hstep : ∀ (p : Fin m) (hp : p ∈ avail),
            let hps := Finset.mem_sdiff.mp hp
            let hpf := (Finset.mem_filter.mp hps.1).2
            pmMatchingSubspace dims V_H (pmLazyUpdate φ p h₀ hps.2 hpf.1) ≤ M := by
          intro p hp
          have hps := Finset.mem_sdiff.mp hp
          have hpf := (Finset.mem_filter.mp hps.1).2
          have hfilt_eq : (φ.dom.filter fun q => φ.toFun q ≠ h₀) = φ.dom :=
            Finset.filter_true_of_mem fun q hq heq => hh₀_im (Finset.mem_image.mpr ⟨q, hq, heq⟩)
          set φ' := pmLazyUpdate φ p h₀ hps.2 hpf.1
          have hdom_eq : φ'.dom = insert p φ.dom := by simp [φ', pmLazyUpdate, hfilt_eq]
          have him_eq : φ'.dom.image φ'.toFun = insert h₀ (φ.dom.image φ.toFun) := by
            ext r; simp only [hdom_eq, Finset.mem_image, Finset.mem_insert]
            constructor
            · rintro ⟨q, rfl | hq, hqr⟩
              · left; simpa [φ', pmLazyUpdate] using hqr.symm
              · right; have hne : q ≠ p := fun h' => hps.2 (h' ▸ hq)
                exact ⟨q, hq, by simpa [φ', pmLazyUpdate, hne] using hqr⟩
            · rintro (rfl | ⟨q, hq, hqr⟩)
              · exact ⟨p, Or.inl rfl, by simp [φ', pmLazyUpdate]⟩
              · have hne : q ≠ p := fun h' => hps.2 (h' ▸ hq)
                exact ⟨q, Or.inr hq, by simpa [φ', pmLazyUpdate, hne] using hqr⟩
          have hrem_eq : (D_R.filter fun h => h ∉ φ'.dom.image φ'.toFun).card + 1 =
              (D_R.filter fun h => h ∉ φ.dom.image φ.toFun).card := by
            have heq : (D_R.filter fun h => h ∉ φ.dom.image φ.toFun) =
                insert h₀ (D_R.filter fun h => h ∉ φ'.dom.image φ'.toFun) := by
              ext r; simp only [him_eq, Finset.mem_filter, Finset.mem_insert, not_or]
              constructor
              · rintro ⟨hrD, hrnot⟩
                by_cases hrh : r = h₀
                · exact Or.inl hrh
                · exact Or.inr ⟨hrD, hrh, hrnot⟩
              · rintro (rfl | ⟨hrD, _, hrnot⟩)
                · exact ⟨hh₀D, hh₀_im⟩
                · exact ⟨hrD, hrnot⟩
            have hnot_in : h₀ ∉ D_R.filter fun h => h ∉ φ'.dom.image φ'.toFun := by
              simp [him_eq]
            rw [heq, Finset.card_insert_of_notMem hnot_in]
          have hcard' : φ'.dom.card = φ.dom.card + 1 := by
            rw [hdom_eq, Finset.card_insert_of_notMem hps.2]
          have hnoPP' : NoPigeonPigeonEdge V_H φ' := fun q hq => by
            rw [hdom_eq] at hq
            by_cases hqp : q = p
            · subst hqp; left; exact hpf.2.1
            · have hq1 := (Finset.mem_insert.mp hq).resolve_left hqp
              simpa [φ', pmLazyUpdate, hqp] using hnoPP q hq1
          have hnotC' : pmMatchingSatClause hn φ' C = false := by
            have h := not_pmMatchingSatClause_insert hpf.1 hps.2 hh₀_im hnotC hpf.2.2
            dsimp only at h
            have hagree : ∀ q ∈ φ'.dom, (if q = p then h₀ else φ.toFun q) = φ'.toFun q :=
              fun q _ => by dsimp only [φ', pmLazyUpdate]
            exact not_pmMatchingSatClause_of_sub (by rw [hdom_eq]) hagree h
          exact ih φ' (by omega) (by omega) hnoPP'
            (hS.trans (by rw [hdom_eq]; exact Finset.subset_insert _ _))
            (hR.trans (by rw [him_eq]; exact Finset.subset_insert _ _)) hnotC' hext
        have hlift : ∀ (v : ∀ u : Fin (m + n), Fin (dims u) → ℚ),
            (∀ u, v u ∈ pmMatchingCoordSet dims V_H φ u) →
            ∀ p ∈ avail,
              pureTensor (setCoord v (pmToRight h₀)
                (if pmToRight h₀ ∈ V_H then v (pmToRight h₀)
                 else vandermondeVec (dims (pmToRight h₀)) (p.val : ℚ))) ∈ M := by
          intro v hv p hp
          have hps := Finset.mem_sdiff.mp hp
          have hpf := (Finset.mem_filter.mp hps.1).2
          have hfilt_eq : (φ.dom.filter fun q => φ.toFun q ≠ h₀) = φ.dom :=
            Finset.filter_true_of_mem fun q hq heq => hh₀_im (Finset.mem_image.mpr ⟨q, hq, heq⟩)
          set φ' := pmLazyUpdate φ p h₀ hps.2 hpf.1
          have hdom_eq : φ'.dom = insert p φ.dom := by simp [φ', pmLazyUpdate, hfilt_eq]
          refine hstep p hp (Submodule.subset_span ⟨_, fun u => ?_, rfl⟩)
          by_cases hu : u = pmToRight h₀
          · subst hu
            rw [setCoord_self]
            unfold pmMatchingCoordSet
            dsimp only
            by_cases huH : pmToRight h₀ ∈ V_H
            · simp only [huH, ↓reduceIte]; trivial
            · have hnotlt : ¬ ((pmToRight (m := m) h₀).val < m) := by
                simp [pmToRight]
              simp only [huH, ↓reduceIte, hnotlt, ↓reduceDIte]
              split_ifs with hex'
              · rw [Set.mem_singleton_iff]
                have h1 := Classical.choose_spec hex'
                have h11 : Classical.choose hex' ∈ insert p φ.dom := hdom_eq ▸ h1.1
                have hch : Classical.choose hex' = p := by
                  rcases Finset.mem_insert.mp h11 with heq | hq
                  · exact heq
                  · have hne : Classical.choose hex' ≠ p := fun h' => hps.2 (h' ▸ hq)
                    have hval : φ.toFun (Classical.choose hex') = h₀ := by
                      have h2 := h1.2
                      dsimp only [φ', pmLazyUpdate] at h2
                      split_ifs at h2 with hEq
                      · exact False.elim (hne hEq)
                      · exact h2.trans (Fin.ext (Nat.add_sub_cancel_left m h₀.val))
                    exact False.elim (hh₀_im (Finset.mem_image.mpr ⟨_, hq, hval⟩))
                rw [hch]
              · trivial
          · rw [setCoord_ne v hu]
            have hvu := hv u
            unfold pmMatchingCoordSet at hvu ⊢
            dsimp only at hvu ⊢
            by_cases huH : u ∈ V_H
            · simp only [huH, ↓reduceIte]; trivial
            · simp only [huH, ↓reduceIte] at hvu ⊢
              by_cases hum : u.val < m
              · simp only [hum, ↓reduceDIte] at hvu ⊢
                have hne_p : (⟨u.val, hum⟩ : Fin m) ≠ p := fun h' =>
                  huH (by
                    have : u = pmToLeft p :=
                      Fin.ext (by rw [pmToLeft, Fin.val_castAdd]; exact congrArg Fin.val h')
                    exact this ▸ hpf.2.1)
                have hdom_iff : (⟨u.val, hum⟩ : Fin m) ∈ φ'.dom ↔ (⟨u.val, hum⟩ : Fin m) ∈ φ.dom := by
                  rw [hdom_eq, Finset.mem_insert]; exact ⟨fun h1 => h1.resolve_left hne_p, Or.inr⟩
                split_ifs at hvu ⊢ with hd' hd hd
                · have htf : φ'.toFun ⟨u.val, hum⟩ = φ.toFun ⟨u.val, hum⟩ := by
                    simp only [φ', pmLazyUpdate, hne_p, ↓reduceIte]
                  exact htf.symm ▸ hvu
                · exact False.elim (hd (hdom_iff.mp hd'))
                · trivial
                · trivial
              · simp only [hum, ↓reduceDIte] at hvu ⊢
                have hhr_ne : (⟨u.val - m, by have := u.isLt; omega⟩ : Fin n) ≠ h₀ := fun heq =>
                  hu (Fin.ext (by
                    have h1 := congrArg Fin.val heq
                    dsimp only at h1
                    simp only [pmToRight, Fin.val_natAdd]
                    have := u.isLt; omega))
                split_ifs at hvu ⊢ with hex' hex hex
                · have hch : Classical.choose hex' = Classical.choose hex := by
                    have h1 := Classical.choose_spec hex'
                    have h2 := Classical.choose_spec hex
                    have h11 : Classical.choose hex' ∈ insert p φ.dom := hdom_eq ▸ h1.1
                    rcases Finset.mem_insert.mp h11 with heq | hq1
                    · have h2' := h1.2; rw [heq] at h2'
                      simp only [pmLazyUpdate, ↓reduceIte] at h2'
                      exact False.elim (hhr_ne h2'.symm)
                    · have hne : Classical.choose hex' ≠ p := fun h' => hps.2 (h' ▸ hq1)
                      have h12 := h1.2
                      dsimp only [φ', pmLazyUpdate] at h12
                      split_ifs at h12 with hEq
                      · exact False.elim (hne hEq)
                      · exact φ.injOn _ hq1 _ h2.1 (h12.trans h2.2.symm)
                  rwa [hch]
                · exfalso
                  obtain ⟨q, hq, hqr⟩ := hex'
                  have hq' : q ∈ insert p φ.dom := hdom_eq ▸ hq
                  by_cases hqp : q = p
                  · subst hqp; simp only [pmLazyUpdate, ↓reduceIte] at hqr
                    exact hhr_ne hqr.symm
                  · have hq1 := (Finset.mem_insert.mp hq').resolve_left hqp
                    simp only [pmLazyUpdate, hqp, ↓reduceIte] at hqr
                    exact hex ⟨q, hq1, hqr⟩
                · trivial
                · trivial
        refine Submodule.span_le.mpr ?_
        rintro x ⟨v, hv, rfl⟩
        have hv_eq : setCoord v (pmToRight h₀) (v (pmToRight h₀)) = v := by
          funext u; by_cases h : u = pmToRight h₀
          · rw [h]; exact setCoord_self v _ _
          · exact setCoord_ne v h _
        by_cases hh0H : pmToRight h₀ ∈ V_H
        · obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < avail.card)
          simpa [hh0H, hv_eq] using hlift v hv p hp
        · rw [← hv_eq]
          have hspan_top := vandermonde_span_top_of_card_ge havail_card
          refine pureTensor_mem_of_coord_span v (pmToRight h₀) (hspan_top ▸ Submodule.mem_top) ?_
          rintro _ ⟨p, hp, rfl⟩
          simpa [hh0H] using hlift v hv p hp

/-- Auxiliary left-vertex private-hole cardinality bound for Lemma 5.12 (`pm_resolution_span_preservation`). -/
theorem pm_left_private_holes_card {m n r Δ : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {ξ : ℝ} {d : Fin (m + n) → Nat} {δ : Fin (m + n) → ℝ} {V_H : Finset (Fin (m + n))}
    (hexp : IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))
    (hΔ1 : 1 ≤ Δ) (h1r : 1 ≤ r) (hξ0 : 0 < ξ) (hξ64 : ξ ≤ 1 / 64)
    (hδ_def : ∀ v, δ v = 64 * ξ * ((pmNhbd G v).card : ℝ))
    (hd_le : ∀ v, d v ≤ (pmNhbd G v).card)
    {C : Clause (m * n)} {p : Fin m} {Hp : Finset (Fin n)}
    (hHp_sub : Hp ⊆ pmRestrictedGraph G V_H p)
    (hHp_card : (1 - 20 * ξ) * (Δ : ℝ) / 2 ≤ (Hp.card : ℝ))
    (hp_not_hv : pmToLeft p ∉ pmHeavy G hn d δ C)
    (hp_not_err : p ∉ pmErrorSet G hn Δ ξ V_H C) :
    max 1 (pmDims G V_H d ξ (pmToLeft p)) ≤
      (Hp.filter fun h => pmSingleEdgeSatClause hn p h C = false).card := by
  classical
  simp only [pmHeavy, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp_not_hv
  simp only [pmErrorSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp_not_err
  let H'p := Hp.filter fun h => pmSingleEdgeSatClause hn p h C = false
  have hbad_le : (Hp.filter fun h => pmSingleEdgeSatClause hn p h C = true).card ≤
      (pmClauseNhbd G hn C (pmToLeft p) ∩ V_H).card := by
    refine Finset.card_le_card_of_injOn pmToRight (fun h hh => ?_)
      (fun h₁ _ h₂ _ heq => Fin.ext (by
        have := congrArg Fin.val heq
        simp only [pmToRight, Fin.val_natAdd] at this; omega))
    rcases Finset.mem_filter.mp hh with ⟨hhH, hsat⟩
    rcases Finset.mem_filter.mp (hHp_sub hhH) with ⟨hhG, hhVH⟩
    refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, hhVH⟩
    · rw [pmNhbd_toLeft]; exact Finset.mem_image_of_mem _ hhG
    · rw [pmSingleVertSatClause_toLeft_toRight]; exact hsat
  have hsplit : Hp.card ≤ H'p.card + (Hp.filter fun h => pmSingleEdgeSatClause hn p h C = true).card := by
    have hs : Hp ⊆ H'p ∪ Hp.filter fun h => pmSingleEdgeSatClause hn p h C = true := fun h hh => by
      cases hc : pmSingleEdgeSatClause hn p h C
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh, hc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh, hc⟩)
    exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have herr_ub := (abs_le.mp hp_not_err).2
  set D := (pmNhbd G (pmToLeft p)).card
  have hD_le_Δ : (D : ℝ) ≤ (Δ : ℝ) := by
    have : D = (G p).card := pmNhbd_toLeft_card G p
    rw [this]; exact Nat.cast_le.mpr (hexp.1 p)
  have hD_ge : (1 - 2 * ξ) * (Δ : ℝ) ≤ (D : ℝ) := by
    have hbd1 := hexp.2 {p} (by rw [Finset.card_singleton]; omega)
    rw [Finset.card_singleton, Nat.cast_one, mul_one] at hbd1
    have hsub1 : G.boundary {p} ⊆ G p := fun h hh => by
      obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [mem_boundary_iff.mp hh]; omega)
      have hq' := Finset.mem_filter.mp hq
      rw [Finset.mem_singleton.mp hq'.1] at hq'; exact hq'.2
    have hDeq : D = (G p).card := pmNhbd_toLeft_card G p
    rw [hDeq]; exact hbd1.trans (Nat.cast_le.mpr (Finset.card_le_card hsub1))
  have hfl_le : (pmDim G d ξ (pmToLeft p) : ℝ) ≤
      ((D - d (pmToLeft p) : Nat) : ℝ) / 2 + 16 * (D : ℝ) * ξ :=
    Nat.floor_le (by positivity)
  have hsub_eq : ((D - d (pmToLeft p) : Nat) : ℝ) =
      (D : ℝ) - (d (pmToLeft p) : ℝ) :=
    Nat.cast_sub (hd_le (pmToLeft p))
  have hδp : δ (pmToLeft p) = 64 * ξ * (D : ℝ) :=
    hδ_def (pmToLeft p)
  have hH'_r : (Hp.card : ℝ) - ((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H).card : ℝ) ≤
      (H'p.card : ℝ) := by
    have hnat : Hp.card ≤ H'p.card + (pmClauseNhbd G hn C (pmToLeft p) ∩ V_H).card :=
      hsplit.trans (Nat.add_le_add_left hbad_le H'p.card)
    have hr : (Hp.card : ℝ) ≤ (H'p.card : ℝ) +
        ((pmClauseNhbd G hn C (pmToLeft p) ∩ V_H).card : ℝ) := by exact_mod_cast hnat
    linarith only [hr]
  have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
  have h16ξD : 14 * ξ * (Δ : ℝ) ≤ 16 * ξ * (D : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hD_ge (show 0 ≤ 16 * ξ by positivity)
    have h14 : 14 * ξ ≤ 16 * ξ * (1 - 2 * ξ) := by nlinarith only [hξ0, hξ64]
    have hmul2 := mul_le_mul_of_nonneg_right h14 (show (0 : ℝ) ≤ (Δ : ℝ) by linarith only [hΔr])
    have hrw : 16 * ξ * ((1 - 2 * ξ) * (Δ : ℝ)) = 16 * ξ * (1 - 2 * ξ) * (Δ : ℝ) := by ring
    linarith only [hmul, hmul2, hrw]
  have hpmDim_le : (pmDim G d ξ (pmToLeft p) : ℝ) ≤ (H'p.card : ℝ) := by
    linarith only [hH'_r, hHp_card, herr_ub, hp_not_hv, hD_le_Δ, hfl_le, hsub_eq, hδp, h16ξD]
  have h1_le : 1 ≤ H'p.card := by
    have hnn : (0 : ℝ) ≤ (D : ℝ) - (d (pmToLeft p) : ℝ) := by
      have : (d (pmToLeft p) : ℝ) ≤ (D : ℝ) :=
        Nat.cast_le.mpr (hd_le (pmToLeft p))
      linarith only [this]
    have hpos_r : (0 : ℝ) < (H'p.card : ℝ) := by
      have h16ξpos : 0 < 16 * ξ * (D : ℝ) := by
        have hDp : (0 : ℝ) < (D : ℝ) := by nlinarith only [hD_ge, hξ64, hΔr]
        positivity
      linarith only [hH'_r, hHp_card, herr_ub, hp_not_hv, hD_le_Δ, hδp, h16ξD, hnn, h16ξpos]
    have hpos_n : 0 < H'p.card := Nat.cast_pos.mp hpos_r
    omega
  have hpm_nat : pmDim G d ξ (pmToLeft p) ≤ H'p.card := by exact_mod_cast hpmDim_le
  change max 1 (pmDims G V_H d ξ (pmToLeft p)) ≤ H'p.card
  dsimp only [pmDims]
  split_ifs <;> omega

/-- Auxiliary right-vertex availability bound for Lemma 5.12 (`pm_resolution_span_preservation`). -/
theorem pm_right_avail_card {m n r : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {ξ : ℝ} {d : Fin (m + n) → Nat} {δ : Fin (m + n) → ℝ} {V_H : Finset (Fin (m + n))}
    (h1r : 1 ≤ r) (hξ0 : 0 < ξ)
    (hδ_def : ∀ v, δ v = 64 * ξ * ((pmNhbd G v).card : ℝ))
    (hd_le : ∀ v, d v ≤ (pmNhbd G v).card)
    (hRdeg : ∀ h : Fin n, (r : ℝ) / ξ ≤ (G.rightDeg h : ℝ))
    (hprop2 : ∀ v : Fin (m + n),
      |((pmNhbd G v ∩ V_H).card : ℝ) - ((pmNhbd G v).card : ℝ) / 2| ≤
        4 * ξ * ((pmNhbd G v).card : ℝ))
    {C : Clause (m * n)} {h : Fin n} {DR_card : Nat} (hDR : DR_card ≤ r / 2)
    (hprop3 : |((pmClauseNhbd G hn C (pmToRight h) ∩ V_H).card : ℝ) -
      ((pmClauseDeg G hn C (pmToRight h) : ℝ) / 2)| ≤
      4 * ξ * (G.rightDeg h : ℝ))
    (hh_not_hv : pmToRight h ∉ pmHeavy G hn d δ C) :
    max 1 (pmDims G V_H d ξ (pmToRight h)) + r + DR_card ≤
      ((Finset.univ.filter fun p : Fin m =>
        h ∈ G p ∧ pmToLeft p ∈ V_H ∧
          pmSingleEdgeSatClause hn p h C = false)).card := by
  classical
  simp only [pmHeavy, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hh_not_hv
  have hcard_eq :
      ((Finset.univ.filter fun p : Fin m =>
        h ∈ G p ∧ pmToLeft p ∈ V_H ∧
          pmSingleEdgeSatClause hn p h C = false)).card =
      ((pmNhbd G (pmToRight h) \
        pmClauseNhbd G hn C (pmToRight h)) ∩ V_H).card := by
    refine Finset.card_bij (fun p _ => pmToLeft p) ?_ ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hhG, hpVH, hnot⟩
      refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hpVH⟩
      · rw [pmNhbd_toRight]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhG⟩)
      · intro hmem
        have hsat := (Finset.mem_filter.mp hmem).2
        rw [pmSingleVertSatClause_toRight_toLeft] at hsat
        rw [hsat] at hnot; cases hnot
    · intro p₁ _ p₂ _ heq
      have hv := congrArg Fin.val heq
      simp only [pmToLeft, Fin.val_castAdd] at hv
      exact Fin.ext hv
    · intro u hu
      rcases Finset.mem_inter.mp hu with ⟨hsd, huVH⟩
      rcases Finset.mem_sdiff.mp hsd with ⟨hun, hunot⟩
      rw [pmNhbd_toRight] at hun
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hun
      have hhG : h ∈ G p := (Finset.mem_filter.mp hp).2
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhG, huVH, ?_⟩, rfl⟩
      cases hs : pmSingleEdgeSatClause hn p h C
      · rfl
      · exfalso
        refine hunot (Finset.mem_filter.mpr ⟨by rw [pmNhbd_toRight]; exact Finset.mem_image_of_mem _ hp, ?_⟩)
        rw [pmSingleVertSatClause_toRight_toLeft]; exact hs
  rw [hcard_eq]
  have hsub : pmClauseNhbd G hn C (pmToRight h) ∩ V_H ⊆
      pmNhbd G (pmToRight h) ∩ V_H :=
    Finset.inter_subset_inter_right (Finset.filter_subset _ _)
  have hsd_eq : (pmNhbd G (pmToRight h) \
      pmClauseNhbd G hn C (pmToRight h)) ∩ V_H =
      (pmNhbd G (pmToRight h) ∩ V_H) \
      (pmClauseNhbd G hn C (pmToRight h) ∩ V_H) := by
    ext u; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hcard_r :
      ((pmNhbd G (pmToRight h) ∩ V_H).card : ℝ) -
      ((pmClauseNhbd G hn C (pmToRight h) ∩ V_H).card : ℝ) =
      (((pmNhbd G (pmToRight h) \
        pmClauseNhbd G hn C (pmToRight h)) ∩ V_H).card : ℝ) := by
    have hnat := Finset.card_sdiff_add_card_eq_card hsub
    rw [← hsd_eq] at hnat
    have hr : (((pmNhbd G (pmToRight h) \
        pmClauseNhbd G hn C (pmToRight h)) ∩ V_H).card : ℝ) +
        ((pmClauseNhbd G hn C (pmToRight h) ∩ V_H).card : ℝ) =
        ((pmNhbd G (pmToRight h) ∩ V_H).card : ℝ) := by exact_mod_cast hnat
    linarith only [hr]
  set D := G.rightDeg h
  have hDeq : (pmNhbd G (pmToRight h)).card = D := pmNhbd_toRight_card G h
  have hp2 := (abs_le.mp (hprop2 (pmToRight h))).1
  rw [hDeq] at hp2
  have hp3 := (abs_le.mp hprop3).2
  have hδh : δ (pmToRight h) = 64 * ξ * (D : ℝ) := by rw [hδ_def, hDeq]
  have hfl_le : (pmDim G d ξ (pmToRight h) : ℝ) ≤
      ((D - d (pmToRight h) : Nat) : ℝ) / 2 + 16 * (D : ℝ) * ξ := by
    dsimp only [pmDim]; rw [hDeq]; exact Nat.floor_le (by positivity)
  have hsub_eq : ((D - d (pmToRight h) : Nat) : ℝ) =
      (D : ℝ) - (d (pmToRight h) : ℝ) :=
    Nat.cast_sub (hDeq ▸ hd_le (pmToRight h))
  have hDξ_ge : (r : ℝ) ≤ ξ * (D : ℝ) := (div_le_iff₀ hξ0).mp (hRdeg h) |>.trans_eq (mul_comm _ _)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1r
  have hDR_r : (DR_card : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (by omega)
  have hpm_le : (pmDim G d ξ (pmToRight h) : ℝ) + (r : ℝ) + (DR_card : ℝ) ≤
      (((pmNhbd G (pmToRight h) \
        pmClauseNhbd G hn C (pmToRight h)) ∩ V_H).card : ℝ) := by
    linarith only [hcard_r, hp2, hp3, hh_not_hv, hδh, hfl_le, hsub_eq, hDξ_ge, hDR_r, hr1]
  have h1_le : (1 : ℝ) + (r : ℝ) + (DR_card : ℝ) ≤
      (((pmNhbd G (pmToRight h) \
        pmClauseNhbd G hn C (pmToRight h)) ∩ V_H).card : ℝ) := by
    have hnn : (0 : ℝ) ≤ (D : ℝ) - (d (pmToRight h) : ℝ) := by
      have : (d (pmToRight h) : ℝ) ≤ (D : ℝ) :=
        Nat.cast_le.mpr (hDeq ▸ hd_le (pmToRight h))
      linarith only [this]
    linarith only [hcard_r, hp2, hp3, hh_not_hv, hδh, hDξ_ge, hDR_r, hr1, hnn]
  have hpm_nat : pmDim G d ξ (pmToRight h) + r + DR_card ≤
      ((pmNhbd G (pmToRight h) \
        pmClauseNhbd G hn C (pmToRight h)) ∩ V_H).card := by exact_mod_cast hpm_le
  have h1_nat : 1 + r + DR_card ≤
      ((pmNhbd G (pmToRight h) \
        pmClauseNhbd G hn C (pmToRight h)) ∩ V_H).card := by exact_mod_cast h1_le
  dsimp only [pmDims]
  split_ifs <;> omega

/-- **Lemma 5.12 (`pm_resolution_span_preservation`):** If `C` is derived from `C_L, C_R`
soundly under `pmMatchingSatClause`, `S = closure_{G'}(pmHeavyLeft C ∪ pmErrorSet C)`,
`R = pmHeavyRight C`, and all three relevant sets have size `≤ r / 4`, then
`λ(C; S, R) ≤ λ(C_L; S_L, R_L) ⊔ λ(C_R; S_R, R_R)`. -/
theorem pm_resolution_span_preservation {m n r Δ : Nat} {G : BipartiteGraph m n} {hn : 0 < n}
    {ξ : ℝ} {d : Fin (m + n) → Nat} {δ : Fin (m + n) → ℝ} {V_H : Finset (Fin (m + n))}
    (hexp : IsBipartiteBoundaryExpander G r Δ ((1 - 2 * ξ) * (Δ : ℝ)))
    (hΔ1 : 1 ≤ Δ) (h1r : 1 ≤ r) (hξ0 : 0 < ξ) (hξ64 : ξ ≤ 1 / 64)
    (hδ_def : ∀ v, δ v = 64 * ξ * ((pmNhbd G v).card : ℝ))
    (hd_le : ∀ v, d v ≤ (pmNhbd G v).card)
    (hRdeg : ∀ h : Fin n, (r : ℝ) / ξ ≤ (G.rightDeg h : ℝ))
    (hprop2 : ∀ v : Fin (m + n),
      |((pmNhbd G v ∩ V_H).card : ℝ) - ((pmNhbd G v).card : ℝ) / 2| ≤
        4 * ξ * ((pmNhbd G v).card : ℝ))
    {C C_L C_R : Clause (m * n)}
    (hprop3 : ∀ h : Fin n,
      |((pmClauseNhbd G hn C (pmToRight h) ∩ V_H).card : ℝ) -
        ((pmClauseDeg G hn C (pmToRight h) : ℝ) / 2)| ≤ 4 * ξ * (G.rightDeg h : ℝ))
    (hsound : ∀ φ : PartialMatching G, pmMatchingSatClause hn φ C = false →
      pmMatchingSatClause hn φ C_L = false ∨ pmMatchingSatClause hn φ C_R = false)
    {S_L S_R : Finset (Fin m)} {R_L R_R : Finset (Fin n)}
    (hSR_L : S_L.card + R_L.card ≤ r / 4) (hSR_R : S_R.card + R_R.card ≤ r / 4)
    (hseed_le : ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C) ∪
        pmErrorSet G hn Δ ξ V_H C).card ≤ r)
    (hSR_C : (bipartiteClosure (pmRestrictedGraph G V_H) r ((1 - 20 * ξ) * (Δ : ℝ) / 2)
        ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C) ∪
          pmErrorSet G hn Δ ξ V_H C)).card +
      (Finset.univ.filter fun h : Fin n => pmToRight h ∈ pmHeavy G hn d δ C).card ≤ r / 4) :
    let G' := pmRestrictedGraph G V_H
    let S := bipartiteClosure G' r ((1 - 20 * ξ) * (Δ : ℝ) / 2)
      ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C) ∪
        pmErrorSet G hn Δ ξ V_H C)
    let R := Finset.univ.filter fun h : Fin n => pmToRight h ∈ pmHeavy G hn d δ C
    pmClauseSubspace G hn (pmDims G V_H d ξ) V_H C S R ≤
      pmClauseSubspace G hn (pmDims G V_H d ξ) V_H C_L S_L R_L ⊔
      pmClauseSubspace G hn (pmDims G V_H d ξ) V_H C_R S_R R_R := by
  classical
  intro G' S R
  let dims := pmDims G V_H d ξ
  let M := pmClauseSubspace G hn dims V_H C_L S_L R_L ⊔ pmClauseSubspace G hn dims V_H C_R S_R R_R
  let ν : ℝ := (1 - 20 * ξ) * (Δ : ℝ) / 2
  have hν_pos : 0 < ν := by
    have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
    dsimp only [ν]; nlinarith only [hΔr, hξ64]
  let T := (S_L ∪ S_R) \ S
  let D_R := (R_L ∪ R_R) \ R
  have hT_le : T.card ≤ r / 2 := by
    have h1 : T.card ≤ (S_L ∪ S_R).card := Finset.card_le_card Finset.sdiff_subset
    have h2 : (S_L ∪ S_R).card ≤ S_L.card + S_R.card := Finset.card_union_le S_L S_R
    omega
  have hDR_le : D_R.card ≤ r / 2 := by
    have h1 : D_R.card ≤ (R_L ∪ R_R).card := Finset.card_le_card Finset.sdiff_subset
    have h2 : (R_L ∪ R_R).card ≤ R_L.card + R_R.card := Finset.card_union_le R_L R_R
    omega
  have hS_card_le : S.card ≤ r / 4 := by
    have h : S.card + R.card ≤ r / 4 := hSR_C
    omega
  have hT_exp : ∀ D' ⊆ T, ν * (D'.card : ℝ) ≤ ((G'.boundary D' \ G'.nhbd S).card : ℝ) := by
    intro D' hD'
    have hdisj : Disjoint S D' :=
      Finset.disjoint_left.mpr fun x hxS hxD' => (Finset.mem_sdiff.mp (hD' hxD')).2 hxS
    have hS2 : S.card ≤ r / 2 := by omega
    exact bipartiteClosure_residual_boundary_expander G' hν_pos hseed_le hS2 hdisj
      ((Finset.card_le_card hD').trans hT_le)
  obtain ⟨H, hHsub, hHcard, hHdisj⟩ := peeling_disjoint_private_holes G' (G'.nhbd S) ν T hT_exp
  let H' : Fin m → Finset (Fin n) := fun p =>
    (H p).filter fun h => pmSingleEdgeSatClause hn p h C = false
  have hH'_sub : ∀ p ∈ T, H' p ⊆ G p := fun p hp h hh =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hHsub p hp (Finset.mem_filter.mp hh).1)).1).1
  have hH'_VH : ∀ p ∈ T, ∀ h ∈ H' p, pmToRight h ∈ V_H := fun p hp h hh =>
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hHsub p hp (Finset.mem_filter.mp hh).1)).1).2
  have hH'_noS : ∀ p ∈ T, ∀ h ∈ H' p, ∀ q ∈ S, h ∉ G q := fun p hp h hh q hqS hqG => by
    have hnotN := (Finset.mem_sdiff.mp (hHsub p hp (Finset.mem_filter.mp hh).1)).2
    have hVH := hH'_VH p hp h hh
    exact hnotN (Finset.mem_biUnion.mpr ⟨q, hqS, Finset.mem_filter.mpr ⟨hqG, hVH⟩⟩)
  have hH'_card_both : ∀ p ∈ T, max 1 (dims (pmToLeft p)) ≤ (H' p).card := by
    intro p hp
    have hp_notS : p ∉ S := (Finset.mem_sdiff.mp hp).2
    have hp_not_hv : pmToLeft p ∉ pmHeavy G hn d δ C := fun h =>
      hp_notS (subset_bipartiteClosure G' r ν _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    have hp_not_err : p ∉ pmErrorSet G hn Δ ξ V_H C := fun h =>
      hp_notS (subset_bipartiteClosure G' r ν _ (Finset.mem_union_right _ h))
    exact pm_left_private_holes_card hexp hΔ1 h1r hξ0 hξ64 hδ_def hd_le
      (fun h hh => (Finset.mem_sdiff.mp (hHsub p hp hh)).1) (hHcard p hp) hp_not_hv hp_not_err
  have hR_avail : ∀ h ∈ D_R,
      max 1 (dims (pmToRight h)) + r + D_R.card ≤
        ((Finset.univ.filter fun p : Fin m =>
          h ∈ G p ∧ pmToLeft p ∈ V_H ∧
            pmSingleEdgeSatClause hn p h C = false)).card := by
    intro h hh
    have hh_notR : h ∉ R := (Finset.mem_sdiff.mp hh).2
    have hh_not_hv : pmToRight h ∉ pmHeavy G hn d δ C := fun hm =>
      hh_notR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    exact pm_right_avail_card h1r hξ0 hδ_def hd_le hRdeg hprop2 hDR_le (hprop3 h) hh_not_hv
  -- Main proof: for each `φ ∈ PMZeroSpace ... C S R`, restrict to `φ_min`, extend left then right.
  refine iSup₂_le fun φ hφ => ?_
  let φ_min : PartialMatching G :=
    { dom := φ.dom.filter fun p => p ∈ S ∨ φ.toFun p ∈ R
      toFun := φ.toFun
      mem_graph := fun p hp => φ.mem_graph p (Finset.mem_filter.mp hp).1
      injOn := fun p₁ hp₁ p₂ hp₂ =>
        φ.injOn p₁ (Finset.mem_filter.mp hp₁).1 p₂ (Finset.mem_filter.mp hp₂).1 }
  have hle_min : pmMatchingSubspace dims V_H φ ≤ pmMatchingSubspace dims V_H φ_min :=
    pmMatchingSubspace_le_of_sub dims V_H (Finset.filter_subset _ _) (fun _ _ => rfl)
  refine hle_min.trans ?_
  have hmin_card : φ_min.dom.card ≤ S.card + R.card := by
    have hs : φ_min.dom ⊆ S ∪ (φ.dom.filter fun p => φ.toFun p ∈ R) := fun p hp => by
      rcases (Finset.mem_filter.mp hp).2 with h1 | h2
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, h2⟩)
    have hRcard : (φ.dom.filter fun p => φ.toFun p ∈ R).card ≤ R.card :=
      Finset.card_le_card_of_injOn φ.toFun (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p₁ hp₁ p₂ hp₂ => φ.injOn p₁ (Finset.mem_filter.mp hp₁).1 p₂ (Finset.mem_filter.mp hp₂).1)
    exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hRcard _))
  have hmin_S : S ⊆ φ_min.dom := fun p hp => Finset.mem_filter.mpr ⟨hφ.2.1 hp, Or.inl hp⟩
  have hmin_R : R ⊆ φ_min.dom.image φ_min.toFun := fun h hh => by
    obtain ⟨p, hp, hph⟩ := Finset.mem_image.mp (hφ.2.2.1 hh)
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, Or.inr (hph.symm ▸ hh)⟩, hph⟩
  have hmin_notC : pmMatchingSatClause hn φ_min C = false :=
    not_pmMatchingSatClause_of_sub (φ := φ_min) (Finset.filter_subset _ φ.dom) (fun _ _ => rfl) hφ.2.2.2
  refine pm_lazy_extend_left_span dims V_H C M S R T H' hH'_sub hH'_VH hH'_noS
    (fun p _ h hh => (Finset.mem_filter.mp hh).2)
    (fun p hp => (le_max_right 1 _).trans (hH'_card_both p hp))
    (fun p hp => (le_max_left 1 _).trans (hH'_card_both p hp))
    (fun p₁ hp₁ p₂ hp₂ hne => (hHdisj p₁ hp₁ p₂ hp₂ hne).mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
    T.card φ_min (Finset.card_le_card (Finset.filter_subset _ _))
    (fun p hp => hφ.1 p (Finset.mem_filter.mp hp).1) hmin_S hmin_R hmin_notC ?_
  intro ψ₁ hnoPP₁ hS₁ hR₁ hcard₁ hnotC₁
  refine pm_greedy_extend_right_span dims V_H C M (S ∪ T) R D_R r
    (fun h hh => (Nat.add_le_add_right (Nat.add_le_add_right (le_max_right 1 _) _) _).trans (hR_avail h hh))
    (fun h hh => (Nat.add_le_add_right (Nat.add_le_add_right (le_max_left 1 _) _) _).trans (hR_avail h hh))
    D_R.card ψ₁ (Finset.card_le_card (Finset.filter_subset _ _))
    (by
      have hSR_C' : S.card + R.card ≤ r / 4 := hSR_C
      have := Finset.card_le_card (Finset.filter_subset (fun h => h ∉ ψ₁.dom.image ψ₁.toFun) D_R)
      omega)
    hnoPP₁ hS₁ hR₁ hnotC₁ ?_
  intro ψ₂ hnoPP₂ hS₂ hR₂ hnotC₂
  have hSL : S_L ⊆ ψ₂.dom := (fun p hp => by
    by_cases hpS : p ∈ S
    · exact hS₂ (Finset.mem_union_left _ hpS)
    · exact hS₂ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hp, hpS⟩)))
  have hSR : S_R ⊆ ψ₂.dom := (fun p hp => by
    by_cases hpS : p ∈ S
    · exact hS₂ (Finset.mem_union_left _ hpS)
    · exact hS₂ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hp, hpS⟩)))
  have hRL : R_L ⊆ ψ₂.dom.image ψ₂.toFun := (fun h hh => by
    by_cases hhR : h ∈ R
    · exact hR₂ (Finset.mem_union_left _ hhR)
    · exact hR₂ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hh, hhR⟩)))
  have hRR : R_R ⊆ ψ₂.dom.image ψ₂.toFun := (fun h hh => by
    by_cases hhR : h ∈ R
    · exact hR₂ (Finset.mem_union_left _ hhR)
    · exact hR₂ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hh, hhR⟩)))
  rcases hsound ψ₂ hnotC₂ with hCL | hCR
  · exact le_sup_of_le_left (le_biSup (fun φ => pmMatchingSubspace dims V_H φ) ⟨hnoPP₂, hSL, hRL, hCL⟩)
  · exact le_sup_of_le_right (le_biSup (fun φ => pmMatchingSubspace dims V_H φ) ⟨hnoPP₂, hSR, hRR, hCR⟩)

/-- **Theorem 5.4 (`dRNRS25_theorem_5_4_sparse_pm_dagRes_lb`):** Every general DAG-Resolution
refutation of `bipartitePMCNF G` on a sparse `(r, Δ, (1 - 2 ξ) Δ)`-boundary expander `G` with
`ξ = ln α / (64 ln (m + n))`, `Δ ≥ ln (m + n) / ξ²`, and
`min_{h ∈ V_R} deg_G(h) ≥ (r + ln (m + n) / ξ) / ξ` requires length
`≥ exp(r (ln α)² / (8000000 α (ln (m + n))²))`. -/
theorem dRNRS25_theorem_5_4_sparse_pm_dagRes_lb {m n r Δ α : Nat} {G : BipartiteGraph m n}
    (hn : 0 < n) (hmn : 32 ≤ m + n) (hα : 2 ≤ α) (hα2_mn : α ^ 2 ≤ m + n)
    (hΔ1 : 1 ≤ Δ)
    (hexp : IsBipartiteBoundaryExpander G r Δ
      ((1 - 2 * (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ)))) * (Δ : ℝ)))
    (hΔ_lb : Real.log ((m + n : Nat) : ℝ) /
      (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))) ^ 2 ≤ (Δ : ℝ))
    (hRdeg : ∀ h : Fin n,
      ((r : ℝ) + Real.log ((m + n : Nat) : ℝ) /
        (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ)))) /
      (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))) ≤ (G.rightDeg h : ℝ))
    (hr_lb : ((max 64 (α ^ 2) : Nat) : ℝ) ≤
      (r : ℝ) * (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))) / (160 * (α : ℝ)))
    (π : DAGResProof (bipartitePMCNF G)) :
    Real.exp ((r : ℝ) * (Real.log (α : ℝ)) ^ 2 /
      (8000000 * (α : ℝ) * (Real.log ((m + n : Nat) : ℝ)) ^ 2)) ≤ (π.size : ℝ) := by
  classical
  set ξ : ℝ := Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))
  have hαr : (2 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hmn_r : (32 : ℝ) ≤ ((m + n : Nat) : ℝ) := by exact_mod_cast hmn
  have hlogα : 0 < Real.log (α : ℝ) := Real.log_pos (by linarith only [hαr])
  have hlogmn : 0 < Real.log ((m + n : Nat) : ℝ) := Real.log_pos (by linarith only [hmn_r])
  have hlogmn_gt3 : (3 : ℝ) < Real.log ((m + n : Nat) : ℝ) := by
    have hlt32 : Real.exp 3 < (32 : ℝ) := by
      have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
      have h2 : Real.exp (1 / 4) ≤ 4 / 3 := by
        rw [show (1 / 4 : ℝ) = -(-1 / 4 : ℝ) by ring, Real.exp_neg]
        rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith only [h1]
      have h3 : Real.exp 3 = (Real.exp (1 / 4)) ^ 12 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [h3]
      exact (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h2 12).trans_lt (by norm_num)
    exact ((Real.lt_log_iff_exp_lt (by norm_num)).mpr hlt32).trans_le
      (Real.log_le_log (by norm_num) hmn_r)
  have hξ0 : 0 < ξ := by dsimp only [ξ]; positivity
  have hα_le_mn : (α : ℝ) ≤ ((m + n : Nat) : ℝ) := by
    have : α ≤ m + n := le_trans (by nlinarith) hα2_mn
    exact_mod_cast this
  have hξ64 : ξ ≤ 1 / 64 := by
    dsimp only [ξ]
    have hlog_le : Real.log (α : ℝ) ≤ Real.log ((m + n : Nat) : ℝ) :=
      Real.log_le_log (by linarith only [hαr]) hα_le_mn
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hlog_le]
  set w₀ : Nat := Nat.floor ((r : ℝ) * ξ / (160 * (α : ℝ)))
  have hw₀_ge_max : max 64 (α ^ 2) ≤ w₀ := Nat.le_floor hr_lb
  have hw₀64 : 64 ≤ w₀ := le_trans (le_max_left _ _) hw₀_ge_max
  have hw₀α2 : α ^ 2 ≤ w₀ := le_trans (le_max_right _ _) hw₀_ge_max
  have hw₀_le_real : (w₀ : ℝ) ≤ (r : ℝ) * ξ / (160 * (α : ℝ)) := Nat.floor_le (by positivity)
  have hw₀_le_r : w₀ ≤ r := by
    have hr_le : (w₀ : ℝ) ≤ (r : ℝ) := by
      have h1 : (r : ℝ) * ξ / (160 * (α : ℝ)) ≤ (r : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
        nlinarith only [hrnn, hξ64, hαr]
      exact hw₀_le_real.trans h1
    exact_mod_cast hr_le
  have h1r : 1 ≤ r := by omega
  by_contra hlt
  push Not at hlt
  have hbase_exp : Real.exp (3 * ξ) ≤ 1 + 6 * ξ := by
    have h1 := exp_quarter_le_one_add_half (x := 12 * ξ) (by positivity) (by linarith only [hξ64])
    have h2 : (12 * ξ) / 4 = 3 * ξ := by ring
    have h3 : (12 * ξ) / 2 = 6 * ξ := by ring
    rwa [h2, h3] at h1
  have hpow_lb : Real.exp ((r : ℝ) * (Real.log (α : ℝ)) ^ 2 /
      (8000000 * (α : ℝ) * (Real.log ((m + n : Nat) : ℝ)) ^ 2)) ≤ (1 + 6 * ξ) ^ (w₀ / 8) := by
    have hw₀_half : (r : ℝ) * ξ / (320 * (α : ℝ)) ≤ (w₀ : ℝ) := by
      have hlt_fl : (r : ℝ) * ξ / (160 * (α : ℝ)) < (w₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hw64r : (64 : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast hw₀64
      have hhalf : (r : ℝ) * ξ / (320 * (α : ℝ)) = ((r : ℝ) * ξ / (160 * (α : ℝ))) / 2 := by ring
      linarith only [hlt_fl, hw64r, hhalf]
    have hw8 : (w₀ : ℝ) / 16 ≤ ((w₀ / 8 : Nat) : ℝ) := by
      have : w₀ ≤ 16 * (w₀ / 8) := by omega
      have hr : (w₀ : ℝ) ≤ 16 * ((w₀ / 8 : Nat) : ℝ) := by exact_mod_cast this
      linarith only [hr]
    have hexp_pow : Real.exp (3 * ξ * ((w₀ / 8 : Nat) : ℝ)) ≤ (1 + 6 * ξ) ^ (w₀ / 8) := by
      rw [mul_comm (3 * ξ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hbase_exp _
    refine (Real.exp_le_exp.mpr ?_).trans hexp_pow
    have hmul1 : 3 * ξ * ((r : ℝ) * ξ / (320 * (α : ℝ)) / 16) ≤ 3 * ξ * ((w₀ / 8 : Nat) : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [hw₀_half, hw8]
    have hξsq : 3 * ξ * ((r : ℝ) * ξ / (320 * (α : ℝ)) / 16) =
        3 * (r : ℝ) * (Real.log (α : ℝ)) ^ 2 /
          (320 * 16 * 4096 * (α : ℝ) * (Real.log ((m + n : Nat) : ℝ)) ^ 2) := by
      dsimp only [ξ]
      have hne1 : Real.log ((m + n : Nat) : ℝ) ≠ 0 := ne_of_gt hlogmn
      have hne2 : (α : ℝ) ≠ 0 := by linarith only [hαr]
      field_simp [hne1, hne2]; ring
    have hnum_nn : 0 ≤ (r : ℝ) * (Real.log (α : ℝ)) ^ 2 := by positivity
    have hden_pos : 0 < (α : ℝ) * (Real.log ((m + n : Nat) : ℝ)) ^ 2 := by positivity
    have hcmp : (r : ℝ) * (Real.log (α : ℝ)) ^ 2 /
        (8000000 * (α : ℝ) * (Real.log ((m + n : Nat) : ℝ)) ^ 2) ≤
        3 * (r : ℝ) * (Real.log (α : ℝ)) ^ 2 /
          (320 * 16 * 4096 * (α : ℝ) * (Real.log ((m + n : Nat) : ℝ)) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hnum_nn, hden_pos]
    linarith only [hcmp, hξsq, hmul1]
  have hpi_lt_pow : (π.size : ℝ) < (1 + 6 * ξ) ^ (w₀ / 8) := lt_of_lt_of_le hlt hpow_lb
  have hpow_le_exp : (1 + 6 * ξ) ^ (w₀ / 8) ≤ Real.exp ((w₀ : ℝ) / 32) := by
    have h1 : (1 + 6 * ξ) ^ (w₀ / 8) ≤ (Real.exp (6 * ξ)) ^ (w₀ / 8) :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (6 * ξ)]) _
    rw [← Real.exp_nat_mul] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hwdiv : ((w₀ / 8 : Nat) : ℝ) ≤ (w₀ : ℝ) / 8 := by
      have : 8 * (w₀ / 8) ≤ w₀ := Nat.mul_div_le w₀ 8
      have hr : 8 * ((w₀ / 8 : Nat) : ℝ) ≤ (w₀ : ℝ) := by exact_mod_cast this
      linarith only [hr]
    have hwnn : (0 : ℝ) ≤ (w₀ : ℝ) := Nat.cast_nonneg _
    nlinarith only [hwdiv, hξ64, hξ0, hwnn]
  have hpi_le_exp : (π.size : ℝ) ≤ Real.exp ((w₀ : ℝ) / 32) := le_of_lt (hpi_lt_pow.trans_le hpow_le_exp)
  have hpi_pos : 0 < π.size := List.length_pos_of_ne_nil π.nonempty
  have hlog_pi : Real.log (π.size : ℝ) < (w₀ : ℝ) := by
    have h1 : (π.size : ℝ) < Real.exp (w₀ : ℝ) := by
      have hwpos : (0 : ℝ) < (w₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      exact hpi_le_exp.trans_lt (Real.exp_lt_exp.mpr (by linarith only [hwpos]))
    exact (Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr hpi_pos)).mpr h1
  -- Minimum degree × ξ ≥ 1 for every vertex `v : Fin (m + n)`.
  have hdeg_ξ : ∀ v : Fin (m + n), 1 ≤ ((pmNhbd G v).card : ℝ) * ξ := by
    intro v
    by_cases hv : v.val < m
    · let p : Fin m := ⟨v.val, hv⟩
      have hveq : v = pmToLeft p := Fin.ext rfl
      rw [hveq, pmNhbd_toLeft_card]
      have hGp_lb : (1 - 2 * ξ) * (Δ : ℝ) ≤ ((G p).card : ℝ) := by
        have hbd1 := hexp.2 {p} (by rw [Finset.card_singleton]; omega)
        rw [Finset.card_singleton, Nat.cast_one, mul_one] at hbd1
        have hsub1 : G.boundary {p} ⊆ G p := fun h hh => by
          obtain ⟨q, hq⟩ := Finset.card_pos.mp (by rw [mem_boundary_iff.mp hh]; omega)
          have hq' := Finset.mem_filter.mp hq
          rw [Finset.mem_singleton.mp hq'.1] at hq'; exact hq'.2
        exact hbd1.trans (Nat.cast_le.mpr (Finset.card_le_card hsub1))
      have h1 : (31 / 32 : ℝ) * (Real.log ((m + n : Nat) : ℝ) / ξ ^ 2) ≤ ((G p).card : ℝ) :=
        (mul_le_mul (by linarith only [hξ64]) hΔ_lb (by positivity) (by linarith only [hξ64])).trans hGp_lb
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hξ0)
      have hsimp : (31 / 32 : ℝ) * (Real.log ((m + n : Nat) : ℝ) / ξ ^ 2) * ξ =
          (31 / 32 : ℝ) * (Real.log ((m + n : Nat) : ℝ) / ξ) := by
        field_simp [ne_of_gt hξ0]
      rw [hsimp] at hmul
      have hdiv_ge : (3 : ℝ) ≤ Real.log ((m + n : Nat) : ℝ) / ξ := by
        rw [le_div_iff₀ hξ0]; nlinarith only [hlogmn_gt3, hξ64, hξ0]
      linarith only [hmul, hdiv_ge]
    · have hvlt : v.val < m + n := v.isLt
      let h : Fin n := ⟨v.val - m, by omega⟩
      have hveq : v = pmToRight h :=
        Fin.ext (by simp [pmToRight, h]; omega)
      rw [hveq, pmNhbd_toRight_card]
      have h1 : Real.log ((m + n : Nat) : ℝ) / ξ ^ 2 ≤ (G.rightDeg h : ℝ) := by
        have hr := hRdeg h
        have h2 : Real.log ((m + n : Nat) : ℝ) / ξ / ξ ≤
            ((r : ℝ) + Real.log ((m + n : Nat) : ℝ) / ξ) / ξ :=
          div_le_div_of_nonneg_right (by have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _; linarith only [this])
            (le_of_lt hξ0)
        rw [div_div, ← sq] at h2
        exact h2.trans hr
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hξ0)
      have hsimp : Real.log ((m + n : Nat) : ℝ) / ξ ^ 2 * ξ = Real.log ((m + n : Nat) : ℝ) / ξ := by
        field_simp [ne_of_gt hξ0]
      rw [hsimp] at hmul
      have hdiv_ge : (3 : ℝ) ≤ Real.log ((m + n : Nat) : ℝ) / ξ := by
        rw [le_div_iff₀ hξ0]; nlinarith only [hlogmn_gt3, hξ64, hξ0]
      linarith only [hmul, hdiv_ge]
  -- Apply `pigeon_filter_lemma` to all clauses of `π` over `Fin (m + n)`.
  let δ : Fin (m + n) → ℝ := fun v => 64 * ξ * ((pmNhbd G v).card : ℝ)
  have hδ_ge64 : ∀ v, 64 ≤ δ v := fun v => by
    dsimp only [δ]; linarith only [hdeg_ξ v]
  let rVec : Fin π.steps.length → Fin (m + n) → Nat := fun ℓ v =>
    Nat.floor ((((pmNhbd G v).card - pmClauseDeg G hn (π.steps[ℓ.val]'ℓ.isLt).clause v : Nat) : ℝ) / δ v) + 1
  obtain ⟨r_th, hr_th_bounds, hfilt⟩ :=
    pigeon_filter_lemma hα hw₀α2 hlog_pi hα2_mn rVec (fun _ _ => Nat.le_add_left 1 _)
  let d : Fin (m + n) → Nat := fun v =>
    Nat.floor (((pmNhbd G v).card : ℝ) - (r_th v : ℝ) * δ v) + 1
  have hr_th_δ : ∀ v, ((r_th v : ℝ) + 1) * δ v ≤ ((pmNhbd G v).card : ℝ) := by
    intro v
    have htb := (hr_th_bounds v).2
    have hfl_le : ((Nat.floor (Real.log ((m + n : Nat) : ℝ) / Real.log (α : ℝ)) : Nat) : ℝ) ≤
        Real.log ((m + n : Nat) : ℝ) / Real.log (α : ℝ) := Nat.floor_le (by positivity)
    have ht_le : ((r_th v : ℝ) + 1) ≤ Real.log ((m + n : Nat) : ℝ) / Real.log (α : ℝ) := by
      have hnat : r_th v + 1 ≤ Nat.floor (Real.log ((m + n : Nat) : ℝ) / Real.log (α : ℝ)) := by
        have h2 : 2 ≤ Nat.floor (Real.log ((m + n : Nat) : ℝ) / Real.log (α : ℝ)) :=
          Nat.le_floor (by
            rw [le_div_iff₀ hlogα]
            have h1 : Real.log ((α : ℝ) ^ 2) ≤ Real.log ((m + n : Nat) : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast hα2_mn)
            rw [Real.log_pow] at h1; simpa using h1)
        omega
      exact (by exact_mod_cast hnat : (r_th v : ℝ) + 1 ≤ _).trans hfl_le
    have hinv : Real.log ((m + n : Nat) : ℝ) / Real.log (α : ℝ) * (64 * ξ) = 1 := by
      dsimp only [ξ]
      have hne1 : Real.log (α : ℝ) ≠ 0 := ne_of_gt hlogα
      have hne2 : Real.log ((m + n : Nat) : ℝ) ≠ 0 := ne_of_gt hlogmn
      field_simp [hne1, hne2]
    calc ((r_th v : ℝ) + 1) * δ v
        = (((r_th v : ℝ) + 1) * (64 * ξ)) * ((pmNhbd G v).card : ℝ) := by dsimp only [δ]; ring
      _ ≤ ((Real.log ((m + n : Nat) : ℝ) / Real.log (α : ℝ)) * (64 * ξ)) * ((pmNhbd G v).card : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht_le (by positivity)) (Nat.cast_nonneg _)
      _ = ((pmNhbd G v).card : ℝ) := by rw [hinv, one_mul]
  have hd_le : ∀ v, d v ≤ (pmNhbd G v).card := by
    intro v
    have h1 : (1 : ℝ) ≤ (r_th v : ℝ) := by exact_mod_cast (hr_th_bounds v).1
    have h64 := hδ_ge64 v
    have hsub : ((pmNhbd G v).card : ℝ) - (r_th v : ℝ) * δ v ≤ ((pmNhbd G v).card : ℝ) - 1 := by
      nlinarith only [h1, h64]
    have hDpos : 1 ≤ (pmNhbd G v).card := by
      by_contra hz; have : (pmNhbd G v).card = 0 := by omega
      have h := hdeg_ξ v; rw [this, Nat.cast_zero, zero_mul] at h; linarith only [h]
    have hfl : Nat.floor (((pmNhbd G v).card : ℝ) - (r_th v : ℝ) * δ v) ≤ (pmNhbd G v).card - 1 :=
      Nat.floor_le_of_le (by rw [Nat.cast_sub hDpos, Nat.cast_one]; exact hsub)
    dsimp only [d]; omega
  -- Connect `rVec` buckets to `pmSuperHeavy` and `pmHeavy`.
  have hrVec_sh : ∀ (ℓ : Fin π.steps.length) (v : Fin (m + n)),
      rVec ℓ v ≤ r_th v → v ∈ pmSuperHeavy G hn d (π.steps[ℓ.val]'ℓ.isLt).clause := by
    intro ℓ v hle
    have hfl_lt : Nat.floor ((((pmNhbd G v).card -
        pmClauseDeg G hn (π.steps[ℓ.val]'ℓ.isLt).clause v : Nat) : ℝ) / δ v) < r_th v := by
      dsimp only [rVec] at hle; omega
    have hdiv_lt : ((((pmNhbd G v).card -
        pmClauseDeg G hn (π.steps[ℓ.val]'ℓ.isLt).clause v : Nat) : ℝ) / δ v) < (r_th v : ℝ) :=
      (Nat.floor_lt (by positivity)).mp hfl_lt
    have hδp : 0 < δ v := by linarith only [hδ_ge64 v]
    have hmul_lt := (div_lt_iff₀ hδp).mp hdiv_lt
    have hdeg_le : pmClauseDeg G hn (π.steps[ℓ.val]'ℓ.isLt).clause v ≤ (pmNhbd G v).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.cast_sub hdeg_le] at hmul_lt
    have hlt_deg : ((pmNhbd G v).card : ℝ) - (r_th v : ℝ) * δ v <
        (pmClauseDeg G hn (π.steps[ℓ.val]'ℓ.isLt).clause v : ℝ) := by linarith only [hmul_lt]
    have hnn : 0 ≤ ((pmNhbd G v).card : ℝ) - (r_th v : ℝ) * δ v := by
      have := hr_th_δ v; have := hδ_ge64 v; nlinarith only [this, hr_th_δ v]
    have hfl_lt' : Nat.floor (((pmNhbd G v).card : ℝ) - (r_th v : ℝ) * δ v) <
        pmClauseDeg G hn (π.steps[ℓ.val]'ℓ.isLt).clause v :=
      (Nat.floor_lt hnn).mpr hlt_deg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [d]; omega⟩
  have hhv_rVec : ∀ (ℓ : Fin π.steps.length) (v : Fin (m + n)),
      v ∈ pmHeavy G hn d δ (π.steps[ℓ.val]'ℓ.isLt).clause → rVec ℓ v ≤ r_th v + 1 := by
    intro ℓ v hhv
    have hge : (d v : ℝ) - δ v ≤ (pmClauseDeg G hn (π.steps[ℓ.val]'ℓ.isLt).clause v : ℝ) :=
      (Finset.mem_filter.mp hhv).2
    have hfl_gt : ((pmNhbd G v).card : ℝ) - (r_th v : ℝ) * δ v < (d v : ℝ) := by
      dsimp only [d]; push_cast; exact Nat.lt_floor_add_one _
    have hdeg_le : pmClauseDeg G hn (π.steps[ℓ.val]'ℓ.isLt).clause v ≤ (pmNhbd G v).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hδp : 0 < δ v := by linarith only [hδ_ge64 v]
    have hsub_lt : ((((pmNhbd G v).card -
        pmClauseDeg G hn (π.steps[ℓ.val]'ℓ.isLt).clause v : Nat) : ℝ) / δ v) < ((r_th v + 1 : Nat) : ℝ) := by
      rw [div_lt_iff₀ hδp, Nat.cast_sub hdeg_le]; push_cast
      linarith only [hge, hfl_gt]
    have hfl_lt := (Nat.floor_lt (by positivity)).mpr hsub_lt
    dsimp only [rVec]; omega
  -- Construct `axSets` for clauses with `w₀ ≤ |pmSuperHeavy C|` and apply Lemma 5.8.
  let clauses : List (Clause (m * n)) := π.steps.map DAGResStep.clause
  let chooseW : Clause (m * n) → Finset (Fin (m + n)) := fun C =>
    if h : w₀ ≤ (pmSuperHeavy G hn d C).card then
      Classical.choose (Finset.exists_subset_card_eq h)
    else ∅
  have hchooseW_spec : ∀ C, w₀ ≤ (pmSuperHeavy G hn d C).card →
      chooseW C ⊆ pmSuperHeavy G hn d C ∧ (chooseW C).card = w₀ := fun C h => by
    simp only [chooseW, h, ↓reduceDIte]
    exact Classical.choose_spec (Finset.exists_subset_card_eq h)
  let axClauses := clauses.filter fun C => decide (w₀ ≤ (pmSuperHeavy G hn d C).card)
  let axSets := axClauses.map chooseW
  have hax_len : (axSets.length : ℝ) ≤ Real.exp ((w₀ : ℝ) / 32) := by
    have hle : axSets.length ≤ π.size := by
      dsimp only [axSets, axClauses, clauses, DAGResProof.size]
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_map])
    exact (Nat.cast_le.mpr hle).trans hpi_le_exp
  have hRdeg_58 : ∀ h : Fin n,
      (Real.log ((m + n : Nat) : ℝ) + (w₀ : ℝ)) / ξ ^ 2 ≤ (G.rightDeg h : ℝ) := by
    intro h
    have hr := hRdeg h
    have hw_le_rξ : (w₀ : ℝ) ≤ (r : ℝ) * ξ := by
      have h1 : (r : ℝ) * ξ / (160 * (α : ℝ)) ≤ (r : ℝ) * ξ := by
        rw [div_le_iff₀ (by positivity)]
        have : 0 ≤ (r : ℝ) * ξ := by positivity
        nlinarith only [this, hαr]
      exact hw₀_le_real.trans h1
    have hstep : (Real.log ((m + n : Nat) : ℝ) + (w₀ : ℝ)) / ξ ^ 2 ≤
        ((r : ℝ) + Real.log ((m + n : Nat) : ℝ) / ξ) / ξ := by
      have hne : ξ ≠ 0 := ne_of_gt hξ0
      have hrw : ((r : ℝ) + Real.log ((m + n : Nat) : ℝ) / ξ) / ξ =
          (Real.log ((m + n : Nat) : ℝ) + (r : ℝ) * ξ) / ξ ^ 2 := by field_simp [hne]; ring
      rw [hrw]
      exact div_le_div_of_nonneg_right (by linarith only [hw_le_rξ]) (by positivity)
    exact hstep.trans hr
  obtain ⟨V_H, hprop1, hprop2, hprop3, hprop4⟩ := pm_exists_balanced_partition hexp hmn hξ0 hξ64
    hw₀64 hw₀_le_r hΔ_lb hRdeg_58 axSets
    (fun W hW => by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hW
      exact (hchooseW_spec C (of_decide_eq_true (List.mem_filter.mp hC).2)).2)
    hax_len clauses (by simpa [clauses, DAGResProof.size] using hpi_le_exp)
  -- Restricted expander `G'` (Lemma 5.10) and ambient tensor space `dims`.
  let G' := pmRestrictedGraph G V_H
  have hexp' := pm_restricted_boundary_expander hexp hξ0 hξ64 hprop2
  let dims := pmDims G V_H d ξ
  -- Assign relevant sets `(relL C, relR C)` to every clause `C`.
  let relPair : Clause (m * n) → Finset (Fin m) × Finset (Fin n) := fun C =>
    if hax : C ∈ bipartitePMCNF G then
      let S := Classical.choose (pm_axiom_witness_bot (hn := hn) dims V_H hax)
      let R := Classical.choose (Classical.choose_spec (pm_axiom_witness_bot (hn := hn) dims V_H hax))
      (S, R)
    else if w₀ ≤ (pmSuperHeavy G hn d C).card then
      (Finset.univ.filter fun p : Fin m => pmToLeft p ∈ chooseW C,
       Finset.univ.filter fun h : Fin n => pmToRight h ∈ chooseW C)
    else
      (bipartiteClosure G' r ((1 - 20 * ξ) * (Δ : ℝ) / 2)
        ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C) ∪
          pmErrorSet G hn Δ ξ V_H C),
       Finset.univ.filter fun h : Fin n => pmToRight h ∈ pmHeavy G hn d δ C)
  -- `AxSpan`: supremum over `(w₀, d)`-axioms in `clauses`, strictly `< ⊤`.
  let AxSpan : Submodule ℚ (TensorSpace dims) :=
    ⨆ C ∈ axClauses.toFinset,
      pmClauseSubspace G hn dims V_H C
        (Finset.univ.filter fun p : Fin m => pmToLeft p ∈ chooseW C)
        (Finset.univ.filter fun h : Fin n => pmToRight h ∈ chooseW C)
  have hAxSpan_ne_top : AxSpan ≠ ⊤ := by
    have hdim_pos : 0 < Module.finrank ℚ (TensorSpace dims) := by
      rw [tensorSpace_finrank]
      refine Finset.prod_pos fun v _ => ?_
      dsimp only [dims, pmDims]
      split_ifs
      · omega
      · have hfl : 1 ≤ pmDim G d ξ v := by
          dsimp only [pmDim]
          refine Nat.le_floor ?_
          have hnn : (0 : ℝ) ≤ (((pmNhbd G v).card - d v : Nat) : ℝ) / 2 := by positivity
          have h1 := hdeg_ξ v
          rw [Nat.cast_one]; linarith only [hnn, h1]
        omega
    apply biSup_ne_top_of_sum_finrank_lt
    have hsum_r :
        ((∑ C ∈ axClauses.toFinset,
          Module.finrank ℚ (pmClauseSubspace G hn dims V_H C
            (Finset.univ.filter fun p : Fin m => pmToLeft p ∈ chooseW C)
            (Finset.univ.filter fun h : Fin n => pmToRight h ∈ chooseW C)) : Nat) : ℝ) <
        (Module.finrank ℚ (TensorSpace dims) : ℝ) := by
      rw [Nat.cast_sum]
      have hterm : ∀ C ∈ axClauses.toFinset,
          (Module.finrank ℚ (pmClauseSubspace G hn dims V_H C
            (Finset.univ.filter fun p : Fin m => pmToLeft p ∈ chooseW C)
            (Finset.univ.filter fun h : Fin n => pmToRight h ∈ chooseW C)) : ℝ) ≤
          (1 - 6 * ξ) ^ (w₀ / 8) * (Module.finrank ℚ (TensorSpace dims) : ℝ) := by
        intro C hC
        have hCm := List.mem_toFinset.mp hC
        have hCcl : C ∈ clauses := (List.mem_filter.mp hCm).1
        have hCsh : w₀ ≤ (pmSuperHeavy G hn d C).card := of_decide_eq_true (List.mem_filter.mp hCm).2
        have hW_mem : chooseW C ∈ axSets := List.mem_map.mpr ⟨C, hCm, rfl⟩
        exact pm_wd_axiom_finrank_le hexp hξ0 hξ64 hw₀64 h1r hd_le hdeg_ξ hprop2
          (hchooseW_spec C hCsh).1 (hprop1 _ hW_mem) (hprop3 C hCcl) (hprop4 C hCcl)
      have hcard_le : (axClauses.toFinset.card : ℝ) < (1 + 6 * ξ) ^ (w₀ / 8) := by
        have h1 : axClauses.toFinset.card ≤ π.size :=
          (List.toFinset_card_le axClauses).trans
            ((List.length_filter_le _ _).trans (by simp [clauses, DAGResProof.size]))
        exact (Nat.cast_le.mpr h1).trans_lt hpi_lt_pow
      have hprod_lt : (1 + 6 * ξ) ^ (w₀ / 8) * (1 - 6 * ξ) ^ (w₀ / 8) < 1 := by
        rw [← mul_pow]
        have hbase : (1 + 6 * ξ) * (1 - 6 * ξ) < 1 := by nlinarith only [hξ0]
        have hnn : 0 ≤ (1 + 6 * ξ) * (1 - 6 * ξ) := by nlinarith only [hξ64, hξ0]
        exact pow_lt_one₀ hnn hbase (by omega)
      have hdp : (0 : ℝ) < (Module.finrank ℚ (TensorSpace dims) : ℝ) := Nat.cast_pos.mpr hdim_pos
      have h16nn : 0 ≤ (1 - 6 * ξ) ^ (w₀ / 8) := pow_nonneg (by linarith only [hξ64]) _
      calc ∑ C ∈ axClauses.toFinset,
              (Module.finrank ℚ (pmClauseSubspace G hn dims V_H C _ _) : ℝ)
          ≤ ∑ _C ∈ axClauses.toFinset, ((1 - 6 * ξ) ^ (w₀ / 8) * (Module.finrank ℚ (TensorSpace dims) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (axClauses.toFinset.card : ℝ) *
              ((1 - 6 * ξ) ^ (w₀ / 8) * (Module.finrank ℚ (TensorSpace dims) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 + 6 * ξ) ^ (w₀ / 8) *
              ((1 - 6 * ξ) ^ (w₀ / 8) * (Module.finrank ℚ (TensorSpace dims) : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_of_lt hcard_le) (mul_nonneg h16nn (le_of_lt hdp))
        _ = ((1 + 6 * ξ) ^ (w₀ / 8) * (1 - 6 * ξ) ^ (w₀ / 8)) * (Module.finrank ℚ (TensorSpace dims) : ℝ) := by ring
        _ < 1 * (Module.finrank ℚ (TensorSpace dims) : ℝ) := mul_lt_mul_of_pos_right hprod_lt hdp
        _ = (Module.finrank ℚ (TensorSpace dims) : ℝ) := one_mul _
    exact_mod_cast hsum_r
  -- Every proof step `ℓ` satisfies `(relPair C).1.card + (relPair C).2.card ≤ r / 4`.
  have hrel_size : ∀ (ℓ : Fin π.steps.length),
      let C := (π.steps[ℓ.val]'ℓ.isLt).clause
      (relPair C).1.card + (relPair C).2.card ≤ r / 4 := by
    intro ℓ C
    dsimp only [relPair]
    by_cases hax : C ∈ bipartitePMCNF G
    · simp only [hax, ↓reduceDIte]
      have h1 := (Classical.choose_spec (Classical.choose_spec (pm_axiom_witness_bot (hn := hn) dims V_H hax))).1
      omega
    · simp only [hax, ↓reduceDIte]
      by_cases hsh : w₀ ≤ (pmSuperHeavy G hn d C).card
      · simp only [hsh, ↓reduceIte]
        have hW_card := (hchooseW_spec C hsh).2
        have hsum_le : (Finset.univ.filter fun p : Fin m => pmToLeft p ∈ chooseW C).card +
            (Finset.univ.filter fun h : Fin n => pmToRight h ∈ chooseW C).card ≤ (chooseW C).card := by
          have hdisj : Disjoint ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ chooseW C).image pmToLeft)
              ((Finset.univ.filter fun h : Fin n => pmToRight h ∈ chooseW C).image pmToRight) := by
            rw [Finset.disjoint_left]
            intro u h1 h2
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨h, _, heq⟩ := Finset.mem_image.mp h2
            have hv := congrArg Fin.val heq
            simp only [pmToLeft, pmToRight, Fin.val_castAdd, Fin.val_natAdd] at hv
            have := p.isLt; omega
          have hsub : ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ chooseW C).image pmToLeft) ∪
              ((Finset.univ.filter fun h : Fin n => pmToRight h ∈ chooseW C).image pmToRight) ⊆ chooseW C := by
            intro u hu
            rcases Finset.mem_union.mp hu with h1 | h2
            · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1; exact (Finset.mem_filter.mp hp).2
            · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp h2; exact (Finset.mem_filter.mp hh).2
          have hc1 : ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ chooseW C).image
              (pmToLeft (n := n))).card =
              (Finset.univ.filter fun p : Fin m => pmToLeft p ∈ chooseW C).card :=
            Finset.card_image_of_injective _ fun _ _ heq =>
              Fin.ext (by
                have hv := congrArg Fin.val heq
                simpa only [pmToLeft, Fin.val_castAdd] using hv)
          have hc2 : ((Finset.univ.filter fun h : Fin n => pmToRight h ∈ chooseW C).image
              (pmToRight (m := m))).card =
              (Finset.univ.filter fun h : Fin n => pmToRight h ∈ chooseW C).card :=
            Finset.card_image_of_injective _ fun _ _ heq =>
              Fin.ext (by have := congrArg Fin.val heq; simp only [pmToRight, Fin.val_natAdd] at this; omega)
          have hcu := Finset.card_union_of_disjoint hdisj
          have hle := Finset.card_le_card hsub
          omega
        have hw4 : w₀ ≤ r / 4 := by
          have hr1 : (4 * w₀ : ℝ) ≤ (r : ℝ) := by
            have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
            have : (w₀ : ℝ) ≤ (r : ℝ) * (1 / 64) / (160 * 2) :=
              hw₀_le_real.trans (div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hξ64 hrnn) (by norm_num) (by linarith only [hαr]))
            linarith only [this, hrnn]
          have : 4 * w₀ ≤ r := by exact_mod_cast hr1
          omega
        omega
      · simp only [hsh, ↓reduceIte]
        have hhv_le : (pmHeavy G hn d δ C).card ≤ 65 * α * w₀ := by
          rcases hfilt ℓ with hcase1 | hcase2
          · exfalso
            have hle : (Finset.univ.filter fun v : Fin (m + n) => rVec ℓ v ≤ r_th v).card ≤
                (pmSuperHeavy G hn d C).card :=
              Finset.card_le_card fun v hv => hrVec_sh ℓ v (Finset.mem_filter.mp hv).2
            omega
          · exact (Finset.card_le_card fun v hv =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhv_rVec ℓ v hv⟩).trans hcase2
        have hCcl : C ∈ clauses := List.mem_map.mpr ⟨π.steps[ℓ.val]'ℓ.isLt, List.getElem_mem _, rfl⟩
        have herr_le : (pmErrorSet G hn Δ ξ V_H C).card ≤ w₀ := by
          have := hprop4 C hCcl; omega
        have hhvL_le : (Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C).card ≤ 65 * α * w₀ :=
          (Finset.card_le_card_of_injOn pmToLeft (fun p hp => (Finset.mem_filter.mp hp).2)
            (fun _ _ _ _ heq => Fin.ext (by simpa [pmToLeft] using congrArg Fin.val heq))).trans hhv_le
        have hhvR_le : (Finset.univ.filter fun h : Fin n => pmToRight h ∈ pmHeavy G hn d δ C).card ≤ 65 * α * w₀ :=
          (Finset.card_le_card_of_injOn pmToRight (fun h hh => (Finset.mem_filter.mp hh).2)
            (fun _ _ _ _ heq => Fin.ext (by
              have := congrArg Fin.val heq; simp only [pmToRight, Fin.val_natAdd] at this; omega))).trans hhv_le
        have hseed_card : ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C) ∪
            pmErrorSet G hn Δ ξ V_H C).card ≤ 66 * α * w₀ := by
          have h1 := Finset.card_union_le (Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C)
            (pmErrorSet G hn Δ ξ V_H C)
          have h2 : w₀ ≤ α * w₀ := Nat.le_mul_of_pos_left w₀ (by omega)
          have h3 : 65 * α * w₀ + α * w₀ = 66 * α * w₀ := by ring
          omega
        have hseed_le_r : ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C) ∪
            pmErrorSet G hn Δ ξ V_H C).card ≤ r := by
          have hr1 : ((66 * α * w₀ : Nat) : ℝ) ≤ (r : ℝ) := by
            push_cast
            have h1 : (α : ℝ) * (w₀ : ℝ) ≤ (r : ℝ) * ξ / 160 := by
              have h := mul_le_mul_of_nonneg_left hw₀_le_real (show 0 ≤ (α : ℝ) by linarith only [hαr])
              have hsimp : (α : ℝ) * ((r : ℝ) * ξ / (160 * (α : ℝ))) = (r : ℝ) * ξ / 160 := by
                field_simp [show (α : ℝ) ≠ 0 by linarith only [hαr]]
              linarith only [h, hsimp]
            have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
            nlinarith only [h1, hξ64, hrnn]
          exact hseed_card.trans (by exact_mod_cast hr1)
        have hcl_bd := bipartiteClosure_card_le hexp'
          (ν := (1 - 20 * ξ) * (Δ : ℝ) / 2)
          (by have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
              nlinarith only [hΔr, hξ64])
          hseed_le_r
        have hΔ8 : (8 : ℝ) ≤ (Δ : ℝ) := by
          have h1 : (3 : ℝ) / (1 / 64) ^ 2 ≤ Real.log ((m + n : Nat) : ℝ) / ξ ^ 2 :=
            div_le_div₀ (by positivity) (le_of_lt hlogmn_gt3) (by positivity)
              (pow_le_pow_left₀ (le_of_lt hξ0) hξ64 2)
          linarith only [h1, hΔ_lb]
        have hΔ'_le : ((Nat.ceil ((1 + 8 * ξ) * (Δ : ℝ) / 2) : Nat) : ℝ) ≤ (3 / 4 : ℝ) * (Δ : ℝ) := by
          have hlt1 := Nat.ceil_lt_add_one (show 0 ≤ (1 + 8 * ξ) * (Δ : ℝ) / 2 by positivity)
          nlinarith only [hlt1, hξ64, hΔ8]
        have hαw_le : (α : ℝ) * (w₀ : ℝ) ≤ (r : ℝ) * ξ / 160 := by
          have h := mul_le_mul_of_nonneg_left hw₀_le_real (show 0 ≤ (α : ℝ) by linarith only [hαr])
          have hsimp : (α : ℝ) * ((r : ℝ) * ξ / (160 * (α : ℝ))) = (r : ℝ) * ξ / 160 := by
            field_simp [show (α : ℝ) ≠ 0 by linarith only [hαr]]
          linarith only [h, hsimp]
        have hcl_le_r : ((bipartiteClosure G' r ((1 - 20 * ξ) * (Δ : ℝ) / 2)
            ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C) ∪
              pmErrorSet G hn Δ ξ V_H C)).card : ℝ) ≤ (33 / 320 : ℝ) * (r : ℝ) := by
          have hdiff : (1 - 14 * ξ) * (Δ : ℝ) / 2 - (1 - 20 * ξ) * (Δ : ℝ) / 2 = 3 * ξ * (Δ : ℝ) := by ring
          rw [hdiff] at hcl_bd
          have hseed_r : (((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C) ∪
              pmErrorSet G hn Δ ξ V_H C).card : ℝ) ≤ 66 * (α : ℝ) * (w₀ : ℝ) := by
            exact_mod_cast hseed_card
          have h3ξΔ : 0 < 3 * ξ * (Δ : ℝ) := by nlinarith only [hξ0, hΔ8]
          have hprod : 3 * ξ * (Δ : ℝ) *
              ((bipartiteClosure G' r ((1 - 20 * ξ) * (Δ : ℝ) / 2)
                ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C) ∪
                  pmErrorSet G hn Δ ξ V_H C)).card : ℝ) ≤
              3 * ξ * (Δ : ℝ) * ((33 / 320 : ℝ) * (r : ℝ)) := by
            have h1 := hcl_bd.trans (mul_le_mul hΔ'_le hseed_r (Nat.cast_nonneg _) (by positivity))
            have h2 : (3 / 4 : ℝ) * (Δ : ℝ) * (66 * (α : ℝ) * (w₀ : ℝ)) ≤
                3 * ξ * (Δ : ℝ) * ((33 / 320 : ℝ) * (r : ℝ)) := by
              nlinarith only [hαw_le, hΔ8]
            exact h1.trans h2
          exact le_of_mul_le_mul_left hprod h3ξΔ
        have hR_le_r : ((Finset.univ.filter fun h : Fin n => pmToRight h ∈ pmHeavy G hn d δ C).card : ℝ) ≤
            (1 / 16 : ℝ) * (r : ℝ) := by
          have hr1 : ((Finset.univ.filter fun h : Fin n => pmToRight h ∈ pmHeavy G hn d δ C).card : ℝ) ≤
              65 * (α : ℝ) * (w₀ : ℝ) := by exact_mod_cast hhvR_le
          have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
          nlinarith only [hr1, hαw_le, hξ64, hrnn]
        have htot_r : 4 * (((bipartiteClosure G' r ((1 - 20 * ξ) * (Δ : ℝ) / 2)
            ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C) ∪
              pmErrorSet G hn Δ ξ V_H C)).card +
            (Finset.univ.filter fun h : Fin n => pmToRight h ∈ pmHeavy G hn d δ C).card : Nat) : ℝ) ≤ (r : ℝ) := by
          push_cast; linarith only [hcl_le_r, hR_le_r]
        have htot_nat : 4 * ((bipartiteClosure G' r ((1 - 20 * ξ) * (Δ : ℝ) / 2)
            ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C) ∪
              pmErrorSet G hn Δ ξ V_H C)).card +
            (Finset.univ.filter fun h : Fin n => pmToRight h ∈ pmHeavy G hn d δ C).card) ≤ r := by
          exact_mod_cast htot_r
        omega
  -- Inductively prove `pmClauseSubspace C (relPair C).1 (relPair C).2 ≤ AxSpan` for all steps of `π`.
  have hstep_le : ∀ k : Nat, ∀ hk : k < π.steps.length,
      let C := (π.steps[k]'hk).clause
      pmClauseSubspace G hn dims V_H C (relPair C).1 (relPair C).2 ≤ AxSpan := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk C
        by_cases hax : C ∈ bipartitePMCNF G
        · dsimp only [relPair]; simp only [hax, ↓reduceDIte]
          rw [(Classical.choose_spec (Classical.choose_spec (pm_axiom_witness_bot (hn := hn) dims V_H hax))).2]
          exact bot_le
        · by_cases hsh : w₀ ≤ (pmSuperHeavy G hn d C).card
          · dsimp only [relPair]; simp only [hax, hsh, ↓reduceDIte, ↓reduceIte]
            have hCcl : C ∈ clauses := List.mem_map.mpr ⟨π.steps[k]'hk, List.getElem_mem hk, rfl⟩
            have hCax : C ∈ axClauses.toFinset :=
              List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hCcl, decide_eq_true hsh⟩)
            exact le_biSup (fun D => pmClauseSubspace G hn dims V_H D
              (Finset.univ.filter fun p : Fin m => pmToLeft p ∈ chooseW D)
              (Finset.univ.filter fun h : Fin n => pmToRight h ∈ chooseW D)) hCax
          · -- Case-2 non-axiom step: extract step validity from `π.valid`.
            have hs_val : (π.steps[k]'hk).isValid (bipartitePMCNF G)
                ((π.steps.take k).map DAGResStep.clause) = true := by
              have haux : ∀ (prev : List (Clause (m * n))) (ss : List (DAGResStep (m * n)))
                  (idx : Nat) (hidx : idx < ss.length),
                  dagStepsValid (bipartitePMCNF G) prev ss = true →
                  (ss[idx]'hidx).isValid (bipartitePMCNF G)
                    (prev ++ (ss.take idx).map DAGResStep.clause) = true := by
                intro prev ss
                induction ss generalizing prev with
                | nil => intro idx hidx; simp at hidx
                | cons a as ih0 =>
                    intro idx hidx hv
                    simp only [dagStepsValid, Bool.and_eq_true] at hv
                    cases idx with
                    | zero => simpa using hv.1
                    | succ j =>
                        simpa [List.take_succ_cons, List.append_assoc] using
                          ih0 (prev ++ [a.clause]) j (by simpa using hidx) hv.2
              simpa using haux [] π.steps k hk π.valid
            have hCcl : C ∈ clauses := List.mem_map.mpr ⟨π.steps[k]'hk, List.getElem_mem hk, rfl⟩
            have hrelC : (relPair C).1.card + (relPair C).2.card ≤ r / 4 := hrel_size ⟨k, hk⟩
            have hseed_le_r : ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C) ∪
                pmErrorSet G hn Δ ξ V_H C).card ≤ r := by
              have hcl := hrelC
              dsimp only [relPair] at hcl
              simp only [hax, hsh, ↓reduceDIte, ↓reduceIte] at hcl
              have hsub := Finset.card_le_card (subset_bipartiteClosure G' r ((1 - 20 * ξ) * (Δ : ℝ) / 2)
                ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C) ∪
                  pmErrorSet G hn Δ ξ V_H C))
              omega
            have hSR_C : (bipartiteClosure G' r ((1 - 20 * ξ) * (Δ : ℝ) / 2)
                ((Finset.univ.filter fun p : Fin m => pmToLeft p ∈ pmHeavy G hn d δ C) ∪
                  pmErrorSet G hn Δ ξ V_H C)).card +
                (Finset.univ.filter fun h : Fin n => pmToRight h ∈ pmHeavy G hn d δ C).card ≤ r / 4 := by
              have hcl := hrelC; dsimp only [relPair] at hcl
              simp only [hax, hsh, ↓reduceDIte, ↓reduceIte] at hcl; exact hcl
            have hRdeg_r : ∀ h : Fin n, (r : ℝ) / ξ ≤ (G.rightDeg h : ℝ) := fun h =>
              (div_le_div_of_nonneg_right (by
                have hnn : 0 ≤ Real.log ((m + n : Nat) : ℝ) / ξ := by positivity
                linarith only [hnn]) (le_of_lt hξ0)).trans (hRdeg h)
            have hCeq : C = (π.steps[k]'hk).clause := rfl
            cases hs : π.steps[k]'hk with
            | axiomClause c =>
                rw [hs] at hs_val hCeq
                exact False.elim (hax (hCeq ▸ of_decide_eq_true hs_val))
            | weaken idx c =>
                rw [hs] at hs_val hCeq
                obtain ⟨c0, hget, hsub0⟩ := weaken_isValid_elim hs_val
                have hidx_lt : idx < k := by
                  have hlt' : idx < ((π.steps.take k).map DAGResStep.clause).length := by
                    by_contra hge; push Not at hge; rw [List.getElem?_eq_none hge] at hget; cases hget
                  rw [List.length_map, List.length_take] at hlt'; omega
                have hc0_eq : c0 = (π.steps[idx]'(by omega)).clause := by
                  let prevClauses := (π.steps.take k).map DAGResStep.clause
                  have h1 : prevClauses[idx]? = some ((π.steps[idx]'(by omega)).clause) := by
                    rw [List.getElem?_eq_getElem (by
                      dsimp only [prevClauses]; rw [List.length_map, List.length_take]; omega)]
                    simp [prevClauses, List.getElem_take]
                  rw [h1] at hget; exact (Option.some.inj hget).symm
                have h0_le : pmClauseSubspace G hn dims V_H c0 (relPair c0).1 (relPair c0).2 ≤ AxSpan :=
                  hc0_eq ▸ ih idx hidx_lt (by omega)
                have h0_sz : (relPair c0).1.card + (relPair c0).2.card ≤ r / 4 :=
                  hc0_eq ▸ hrel_size ⟨idx, by omega⟩
                have hpres := pm_resolution_span_preservation hexp hΔ1 h1r hξ0 hξ64 (fun _ => rfl) hd_le
                  hRdeg_r hprop2 (hprop3 C hCcl)
                  (C_L := c0) (C_R := c0)
                  (fun φ hnot => Or.inl (not_pmMatchingSatClause_of_subset
                    (fun l hl => hCeq.symm ▸ hsub0 l hl) hnot))
                  h0_sz h0_sz hseed_le_r hSR_C
                dsimp only [relPair]; simp only [hax, hsh, ↓reduceDIte, ↓reduceIte]
                exact hpres.trans (sup_le h0_le h0_le)
            | resolve v idxL idxR c =>
                rw [hs] at hs_val hCeq
                obtain ⟨cL, cR, hgetL, hgetR, hcond⟩ := resolve_isValid_elim hs_val
                have hL_lt : idxL < k := by
                  have hlt' : idxL < ((π.steps.take k).map DAGResStep.clause).length := by
                    by_contra hge; push Not at hge; rw [List.getElem?_eq_none hge] at hgetL; cases hgetL
                  rw [List.length_map, List.length_take] at hlt'; omega
                have hR_lt : idxR < k := by
                  have hlt' : idxR < ((π.steps.take k).map DAGResStep.clause).length := by
                    by_contra hge; push Not at hge; rw [List.getElem?_eq_none hge] at hgetR; cases hgetR
                  rw [List.length_map, List.length_take] at hlt'; omega
                have hcL_eq : cL = (π.steps[idxL]'(by omega)).clause := by
                  let prevClauses := (π.steps.take k).map DAGResStep.clause
                  have h1 : prevClauses[idxL]? = some ((π.steps[idxL]'(by omega)).clause) := by
                    rw [List.getElem?_eq_getElem (by
                      dsimp only [prevClauses]; rw [List.length_map, List.length_take]; omega)]
                    simp [prevClauses, List.getElem_take]
                  rw [h1] at hgetL; exact (Option.some.inj hgetL).symm
                have hcR_eq : cR = (π.steps[idxR]'(by omega)).clause := by
                  let prevClauses := (π.steps.take k).map DAGResStep.clause
                  have h1 : prevClauses[idxR]? = some ((π.steps[idxR]'(by omega)).clause) := by
                    rw [List.getElem?_eq_getElem (by
                      dsimp only [prevClauses]; rw [List.length_map, List.length_take]; omega)]
                    simp [prevClauses, List.getElem_take]
                  rw [h1] at hgetR; exact (Option.some.inj hgetR).symm
                have hL_le : pmClauseSubspace G hn dims V_H cL (relPair cL).1 (relPair cL).2 ≤ AxSpan :=
                  hcL_eq ▸ ih idxL hL_lt (by omega)
                have hR_le : pmClauseSubspace G hn dims V_H cR (relPair cR).1 (relPair cR).2 ≤ AxSpan :=
                  hcR_eq ▸ ih idxR hR_lt (by omega)
                have hL_sz : (relPair cL).1.card + (relPair cL).2.card ≤ r / 4 :=
                  hcL_eq ▸ hrel_size ⟨idxL, by omega⟩
                have hR_sz : (relPair cR).1.card + (relPair cR).2.card ≤ r / 4 :=
                  hcR_eq ▸ hrel_size ⟨idxR, by omega⟩
                have hpres := pm_resolution_span_preservation hexp hΔ1 h1r hξ0 hξ64 (fun _ => rfl) hd_le
                  hRdeg_r hprop2 (hprop3 C hCcl)
                  (C_L := cL) (C_R := cR)
                  (fun φ hnot => not_pmMatchingSatClause_resolve hcond (by change C = c at hCeq; exact hCeq ▸ hnot))
                  hL_sz hR_sz hseed_le_r hSR_C
                dsimp only [relPair]; simp only [hax, hsh, ↓reduceDIte, ↓reduceIte]
                exact hpres.trans (sup_le hL_le hR_le)
  have hlen_pos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_eq : (π.steps[π.steps.length - 1]'(by omega)).clause = [] := by
    rw [← List.getLast_eq_getElem π.nonempty]; exact π.last_nil
  have hlast_le := hstep_le (π.steps.length - 1) (by omega)
  dsimp only at hlast_le
  rw [hlast_eq] at hlast_le
  have hnil_not_ax : ([] : Clause (m * n)) ∉ bipartitePMCNF G := by
    intro hmem
    unfold bipartitePMCNF graphFPHPCNF graphFuncClauses graphHoleClauses at hmem
    simp only [List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
    rcases hmem with (((⟨p, hp⟩ | ⟨_, _, _, _, _, heq⟩) | ⟨_, _, _, _, _, heq⟩) | ⟨h, hh⟩)
    · have hGp_pos : 0 < (G p).card := by
        have h := hdeg_ξ (pmToLeft p); rw [pmNhbd_toLeft_card] at h
        by_contra hz; have : (G p).card = 0 := by omega
        rw [this, Nat.cast_zero, zero_mul] at h; linarith only [h]
      obtain ⟨h, hhG⟩ := Finset.card_pos.mp hGp_pos
      have hmem1 : ⟨edgeVar m n p h, true⟩ ∈ graphPigeonClause G p :=
        List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hhG⟩, rfl⟩
      rw [hp] at hmem1; cases hmem1
    · cases heq
    · cases heq
    · have hGh_pos : 0 < G.rightDeg h := by
        have h1 := hdeg_ξ (pmToRight h); rw [pmNhbd_toRight_card] at h1
        by_contra hz; have : G.rightDeg h = 0 := by omega
        rw [this, Nat.cast_zero, zero_mul] at h1; linarith only [h1]
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hGh_pos
      have hmem1 : ⟨edgeVar m n p h, true⟩ ∈ graphHoleCoverClause G h :=
        List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (Finset.mem_filter.mp hp).2⟩, rfl⟩
      rw [hh] at hmem1; cases hmem1
  have hnil_deg : ∀ v : Fin (m + n), pmClauseDeg G hn [] v = 0 := fun v => by
    simp [pmClauseDeg, pmClauseNhbd, pmSingleVertSatClause, pmSingleEdgeSatClause]
  have hnil_sh : pmSuperHeavy G hn d [] = ∅ := by
    ext v; simp only [pmSuperHeavy, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_le, hnil_deg]
    dsimp only [d]; omega
  have hnil_hv : pmHeavy G hn d δ [] = ∅ := by
    ext v; simp only [pmHeavy, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_le, hnil_deg, Nat.cast_zero]
    have hfl_gt : ((pmNhbd G v).card : ℝ) - (r_th v : ℝ) * δ v < (d v : ℝ) := by
      dsimp only [d]; push_cast; exact Nat.lt_floor_add_one _
    have h1 := hr_th_δ v
    linarith only [hfl_gt, h1]
  have hnil_err : pmErrorSet G hn Δ ξ V_H [] = ∅ := by
    ext p
    have hcl0 : pmClauseNhbd G hn [] (pmToLeft p) = ∅ := by
      ext u; simp [pmClauseNhbd, pmSingleVertSatClause, pmSingleEdgeSatClause]
    simp only [pmErrorSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_lt, hcl0, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, hnil_deg,
      zero_div, sub_self, abs_zero]
    positivity
  have hnil_rel : relPair [] = (∅, ∅) := by
    dsimp only [relPair]
    have hnot_sh : ¬ (w₀ ≤ (pmSuperHeavy G hn d []).card) := by rw [hnil_sh]; simp; omega
    simp only [hnil_not_ax, hnot_sh, ↓reduceDIte, ↓reduceIte, hnil_hv, hnil_err,
      Finset.notMem_empty, Finset.filter_false, Finset.empty_union]
    have hcl_empty : bipartiteClosure G' r ((1 - 20 * ξ) * (Δ : ℝ) / 2) ∅ = ∅ :=
      bipartiteClosure_empty hexp'
        (by have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
            nlinarith only [hΔr, hξ64])
        (by have hΔr : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
            nlinarith only [hΔr, hξ0])
    simp [hcl_empty]
  rw [hnil_rel, pmClauseSubspace_nil] at hlast_le
  exact hAxSpan_ne_top (top_le_iff.mp hlast_le)

/-- **Theorem 5.4 for `PNP.PerfectMatchingPrincipleCore.pmCNF` (`dRNRS25_theorem_5_4_pmCNF_dagRes_lb`):**
Transfers `dRNRS25_theorem_5_4_sparse_pm_dagRes_lb` directly to the canonical `TseitinGraph`
perfect-matching formula `pmCNF (bipartiteTseitinGraph G)` via exact size-preserving simulation. -/
theorem dRNRS25_theorem_5_4_pmCNF_dagRes_lb {m n r Δ α : Nat} {G : BipartiteGraph m n}
    (hn : 0 < n) (hmn : 32 ≤ m + n) (hα : 2 ≤ α) (hα2_mn : α ^ 2 ≤ m + n)
    (hΔ1 : 1 ≤ Δ)
    (hexp : IsBipartiteBoundaryExpander G r Δ
      ((1 - 2 * (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ)))) * (Δ : ℝ)))
    (hΔ_lb : Real.log ((m + n : Nat) : ℝ) /
      (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))) ^ 2 ≤ (Δ : ℝ))
    (hRdeg : ∀ h : Fin n,
      ((r : ℝ) + Real.log ((m + n : Nat) : ℝ) /
        (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ)))) /
      (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))) ≤ (G.rightDeg h : ℝ))
    (hr_lb : ((max 64 (α ^ 2) : Nat) : ℝ) ≤
      (r : ℝ) * (Real.log (α : ℝ) / (64 * Real.log ((m + n : Nat) : ℝ))) / (160 * (α : ℝ)))
    (π : DAGResProof (pmCNF (bipartiteTseitinGraph G))) :
    Real.exp ((r : ℝ) * (Real.log (α : ℝ)) ^ 2 /
      (8000000 * (α : ℝ) * (Real.log ((m + n : Nat) : ℝ)) ^ 2)) ≤ (π.size : ℝ) := by
  obtain ⟨ρ, hρ⟩ := pmCNF_bipartiteTseitinGraph_to_bipartitePMCNF hn G π
  rw [← hρ]
  exact dRNRS25_theorem_5_4_sparse_pm_dagRes_lb hn hmn hα hα2_mn hΔ1 hexp hΔ_lb hRdeg hr_lb ρ

end PNP.SparseGraphFPHPAndPMResolutionTheorem
