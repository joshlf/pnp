/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import PNP.CDM23MultiOutputQueryCubicTheorem
import PNP.ABSRWBoundaryExpansion
import PNP.GIP21ExpanderXORAndColoringCore
import PNP.XORCommFourierSparsityCore
import PNP.AFS24ParityDecisionTreeCore

/-!
# CDM '23 Boundary-Expander `SearchCNF`/`SearchXOR` LBs & Generalized `AND`/`Parity`-DT Separations

This module formalizes Sections 4 and 6 of Arkadev Chattopadhyay, Yogesh Dahiya, and Meena
Mahajan, *"Query Complexity of Search Problems"* (*MFCS 2023*, LIPIcs Vol. 272, Art. 34,
`https://doi.org/10.4230/LIPIcs.MFCS.2023.34`; ECCC `TR23-039`,
`https://eccc.weizmann.ac.il/report/2023/039/`; *Computational Complexity* 34, 2025,
`https://doi.org/10.1007/s00037-025-00266-7`), incorporating the verified repairs `[CDM23-E3]`,
`[CDM23-E4]`, and `[CDM23-E5]`:

1. **`BalancedFind1` (`Section 1`, Proposition 4.1):**
   - Proves totality, `R_{1/4}^{dt}(BalancedFind1) ≤ 2`, exact deterministic query complexity
     `D^{dt}(BalancedFind1) = n / 2` (for even `n = 2m`, via an `(m + 1)`-point fooling set), and
     `m ≤ 54 * q ^ 3` (`psD_{1/3}^{dt}(BalancedFind1) = Ω(n^{1/3})`) via Theorem 3.2.
2. **Proof-Complexity-Free Redundant-Node Pruning & Boundary-Expander Search LBs (`Section 2`,
   `[CDM23-E3]`):**
   - Formalizes CNF clause-variable incidence (`cnfIncidenceMat`, `cnfClauseBoundary`), proves
     Proposition 2.6 (`cnf_boundary_expander_of_vertex_expander`), and proves by a direct 3-line
     induction (zero Hall's marriage theorem dependency) that every `(r, 1)`-boundary-expanding CNF
     is `r`-satisfiable (`cnf_r_sat_of_boundary_expander`).
   - Implements read-once pre-pruning (`pruneReadOnce`) followed by bottom-up redundant-node
     elimination (`pruneRedundant`), proves the explicit 2-variable `[CDM23-E3]` counterexample
     showing non-read-once redundant-node replacement breaks validity, and proves the direct
     deterministic & pseudodeterministic boundary-expansion lower bounds
     `searchCNF_detDT_ge_boundary_exp` and `searchCNF_pseudodet_cuberoot_lb`.
   - Proves the companion unique-neighbor closure-peeling lower bound
     `xorSearch_detDT_ge_boundary_exp` (`r ≤ D^{dt}(SearchXOR)` and `r ≤ 54 * q ^ 3` for every
     unsatisfiable `(r, 2)`-boundary-expanding `𝔽₂`-linear system), instantiated unconditionally on
     `ABSRWBoundaryExpansion.explicitExpanderMat` and
     `GIP21ExpanderXORAndColoringCore.exists_gip21_expander_xor`.
3. **`AND`-Decision Tree Lower Bound & `ApproxHamWt` Separation (`Section 3`, Theorems 6.1 & 6.3,
   Corollary 6.2, `[CDM23-E4]`):**
   - Defines `AndDT` (plus `andDTModel : QueryModel n`), proves `Theorem 6.1`
     (`andDT_rand_ge_bs0_div_three`: `bs₀(f) ≤ 3 · R_{1/3}^{∧-dt}(f)` via the zero-fixing adversary)
     and `Corollary 6.2`, proves `s₀(f) ≥ n - 2 ⌊n / 10⌋` for every `ApproxHamWt` solver, deduces
     the repaired `[CDM23-E4]` bound `n - 2 ⌊n / 10⌋ ≤ 3 · d` (`4 * n ≤ 15 * d`), and constructs an
     explicit `O(1)` Chebyshev sampling upper bound (`675` queries for all `n`) in `QueryDT`/`AndDT`.
4. **`Parity`-Decision Tree `SearchOR` Exponential Separation (`Section 4`, Theorem 6.6,
   `[CDM23-E5]`):**
   - Bridges directly to `XORCommFourierSparsityCore.ParityDT` and `AFS24ParityDecisionTreeCore`
     (plus `parityDTModel : QueryModel n`), proves `D^{⊕-dt}(SearchOR) = n` via `𝔽₂`-kernel
     pigeonhole, verifies the `[CDM23-E5]` small-`n` failure of `2 ⌊log₂ log₂ n⌋` at `n = 2, 4`, and
     proves the repaired `psD_{1/3}^{⊕-dt}(SearchOR) ≤ ⌈log₂ n⌉ · ⌈log₂(3 ⌈log₂ n⌉)⌉ + 1` upper
     bound for all `n ≥ 2` handling both `0^n` and `x ≠ 0^n`.
-/

set_option autoImplicit false

namespace PNP.CDM23BoundarySearchAndGeneralizedDTCore

open scoped BigOperators
open Finset

open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtLeaves dtComputeFn dtSolvesRel
  HasDTDepth HasRelDTDepth)
open PNP.RandomizedQueryAndCommCore (FinDist InputDist RandDT HasRandDTDepth HasRandRelDTDepth)
open PNP.CriticalBlockSensitivityCore (flipBlock flipBlock_of_mem flipBlock_of_not_mem
  IsTotal Solves BlocksDisjoint HasSensitiveBlocks queried card_queried_le eval_eq_of_agree)
open PNP.GGR13PseudodeterministicQueryAndClassCore (extendPartial PartialConsistent)
open PNP.GIP21PseudodetSearchAndFind1Core (hammingWt hammingWt_le PromiseSearchRel SolvesPromise
  HasRandSearchDT HasPseudodetSearchDT cnfSearchRel xorSearchRel)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.AC02FregeWRPBarrier (rowSupport)
open PNP.ABSRWGenerator (colDegIn neighbors uniqueNeighbors HasBoundedRowWeight IsVertexExpander
  IsBoundaryExpander rowSupport_nodup mem_rowSupport_iff uniqueNeighbors_nodup
  mem_uniqueNeighbors_iff vertexExpander_to_boundaryExpander uniqueNeighbor_unique_row
  explicitExpanderMat explicitExpanderMat_boundary_expander)
open PNP.GIP21ExpanderXORAndColoringCore (exists_gip21_expander_xor xor_t5_rand_ub
  falsifiedRowsCount)
open PNP.XORCommFourierSparsityCore (vecZero vecUnit vecXor ParityDT ParityDT.eval ParityDT.depth
  ParityDT.leaves ParityDT.leaves_le_two_pow_depth queryDTToParityDT queryDTToParityDT_eval
  queryDTToParityDT_depth f2Dot_zero_left f2Dot_zero_right f2Dot_xor_left f2Dot_xor_right
  f2Dot_unit_left)
open PNP.AFS24ParityDecisionTreeCore (pdtPath pdtPath_spec pdtSolvesRel)
open PNP.CDM23MultiOutputQueryCubicTheorem (polarSensAt polarSens polarBsAt polarBs
  polarSens_le_polarBs hasPolarSensBlocks_polarBsAt exists_polarBsAt_eq_polarBs
  cdm23_e1_exact_yao_margin yao_easy_on_dom yaoBlockDist totalSearch_detDT_le_54_pseudodet_cube
  QueryModel)

/-! ## Section 1: `BalancedFind1` Separation (Proposition 4.1) -/

section BalancedFind1

/-- **`BalancedFind1` Search Relation (CDM '23 Proposition 4.1):**
given `x : Assignment n` (`1 ≤ n`), find an index `i : Fin n` with `x i = true` whenever `x` is
balanced (`2 * hammingWt x = n`); any index is valid when `2 * hammingWt x ≠ n`. -/
def balancedFind1Rel (n : Nat) (_hn : 1 ≤ n) : Assignment n → Fin n → Prop :=
  fun x i => (2 * hammingWt x = n ∧ x i = true) ∨ (2 * hammingWt x ≠ n)

/-- `BalancedFind1` is a total search relation for every `n ≥ 1`. -/
theorem balancedFind1_total (n : Nat) (hn : 1 ≤ n) : IsTotal (balancedFind1Rel n hn) := by
  intro x
  by_cases hbal : 2 * hammingWt x = n
  · have hpos : 0 < hammingWt x := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, Or.inl ⟨hbal, (Finset.mem_filter.mp hi).2⟩⟩
  · exact ⟨⟨0, hn⟩, Or.inr hbal⟩

/-- **Proposition 4.1 (Randomized Upper Bound):** `R_{1/4}^{dt}(BalancedFind1) ≤ 2` (and hence
`R_{1/3}^{dt}(BalancedFind1) ≤ 2`) for every `n ≥ 1`. -/
theorem balancedFind1_rand_ub (n : Nat) (hn : 1 ≤ n) :
    HasRandRelDTDepth (balancedFind1Rel n hn) (1 / 4) 2 ∧
    HasRandRelDTDepth (balancedFind1Rel n hn) (1 / 3) 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let pairs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)
  have hpairs_len : pairs.length = n * n := by
    dsimp only [pairs]
    have haux : ∀ L : List (Fin n),
        (L.flatMap fun i => (List.finRange n).map fun j => (i, j)).length = L.length * n := by
      intro L
      induction L with
      | nil => simp
      | cons _ rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
            List.length_cons, ih, Nat.add_one_mul]
          omega
    rw [haux, List.length_finRange]
  let mkTree : Fin n × Fin n → QueryDT n (Fin n) :=
    fun p => .branch p.1 fun b => if b then .leaf p.1 else .branch p.2 fun _ => .leaf p.2
  let w : ℝ := 1 / ((n : ℝ) * (n : ℝ))
  let T : RandDT n (Fin n) :=
    { entries := pairs.map fun p => (w, mkTree p)
      nonneg := by
        intro e he
        rcases List.mem_map.mp he with ⟨_, _, rfl⟩
        exact div_nonneg zero_le_one (mul_nonneg (le_of_lt hn_pos) (le_of_lt hn_pos))
      sum_one := by
        rw [List.map_map]
        dsimp only [Function.comp_def]
        have hconst : ∀ L : List (Fin n × Fin n), (L.map fun _ => w).sum = (L.length : ℝ) * w := by
          intro L
          induction L with
          | nil => simp
          | cons _ rest ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                Nat.cast_one, ih]
              ring
        rw [hconst, hpairs_len]
        dsimp only [w]
        push_cast
        field_simp [ne_of_gt hn_pos] }
  have hdepth : T.depth ≤ 2 := by
    refine RandDT.depth_le_of_all T 2 fun e he => ?_
    rcases List.mem_map.mp he with ⟨p, _, rfl⟩
    simp [mkTree, dtDepth]
  have herr : ∀ x : Assignment n, T.relErrProb (balancedFind1Rel n hn) x ≤ 1 / 4 := by
    intro x
    by_cases hbal : 2 * hammingWt x = n
    · let z : Nat := (Finset.univ.filter fun i : Fin n => x i = false).card
      have hz_add : hammingWt x + z = n := by
        dsimp only [hammingWt, z]
        have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => x i = true)
            (Finset.univ.filter fun i : Fin n => x i = false) := by
          rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; cases h2
        rw [← Finset.card_union_of_disjoint hdisj]
        have hunion : (Finset.univ.filter fun i : Fin n => x i = true) ∪
            (Finset.univ.filter fun i : Fin n => x i = false) = Finset.univ := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases x i <;> simp
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      have h2z : 2 * z = n := by omega
      have hrel_iff : ∀ idx : Fin n, balancedFind1Rel n hn x idx ↔ x idx = true := by
        intro idx
        dsimp only [balancedFind1Rel]
        constructor
        · rintro (⟨_, ht⟩ | hne)
          · exact ht
          · exact absurd hbal hne
        · intro ht; exact Or.inl ⟨hbal, ht⟩
      have hsum : T.relErrProb (balancedFind1Rel n hn) x = ((z : ℝ) * (z : ℝ)) * w := by
        classical
        dsimp only [RandDT.relErrProb, FinDist.expect, T, pairs]
        rw [List.map_map]
        dsimp only [Function.comp_def]
        have hlist_z : ((List.finRange n).map fun j =>
            if x j = false then (1 : ℝ) else 0).sum = (z : ℝ) := by
          have hfin : (∑ j : Fin n, if x j = false then (1 : ℝ) else 0) = (z : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [← hfin, Fin.sum_univ_def]
        have hinner : ∀ i : Fin n,
            (((List.finRange n).map fun j => (i, j)).map
              (fun p => w * if balancedFind1Rel n hn x ((mkTree p).eval x)
                then (0 : ℝ) else 1)).sum =
              if x i = false then (z : ℝ) * w else 0 := by
          intro i
          rw [List.map_map]
          dsimp only [Function.comp_def]
          cases hxi : x i with
          | true =>
              have hzero : ∀ L : List (Fin n),
                  (L.map fun j => w * if balancedFind1Rel n hn x ((mkTree (i, j)).eval x)
                    then (0 : ℝ) else 1).sum = 0 := by
                intro L
                induction L with
                | nil => simp
                | cons j rest ih =>
                    rw [List.map_cons, List.sum_cons, ih]
                    have hok : balancedFind1Rel n hn x ((mkTree (i, j)).eval x) := by
                      rw [hrel_iff]; simp [mkTree, PNP.QueryTFNP.QueryDT.eval, hxi]
                    simp [hok]
              simp only [Bool.true_eq_false, ↓reduceIte]
              exact hzero (List.finRange n)
          | false =>
              have hstep : ∀ L : List (Fin n),
                  (L.map fun j => w * if balancedFind1Rel n hn x ((mkTree (i, j)).eval x)
                    then (0 : ℝ) else 1).sum =
                    (L.map fun j => if x j = false then (1 : ℝ) else 0).sum * w := by
                intro L
                induction L with
                | nil => simp
                | cons j rest ih =>
                    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
                    have hev : (mkTree (i, j)).eval x = j := by
                      simp [mkTree, PNP.QueryTFNP.QueryDT.eval, hxi]
                    rw [hev, hrel_iff]
                    cases x j
                    · simp; ring
                    · simp
              simp only [↓reduceIte]
              rw [hstep (List.finRange n), hlist_z]
        have houter : ∀ L : List (Fin n),
            ((L.flatMap fun i => (List.finRange n).map fun j => (i, j)).map
              (fun p => w * if balancedFind1Rel n hn x ((mkTree p).eval x)
                then (0 : ℝ) else 1)).sum =
              (L.map fun i => if x i = false then (1 : ℝ) else 0).sum * ((z : ℝ) * w) := by
          intro L
          induction L with
          | nil => simp
          | cons i rest ih =>
              rw [List.flatMap_cons, List.map_append, List.sum_append, hinner i, ih,
                List.map_cons, List.sum_cons]
              cases x i
              · simp; ring
              · simp
        rw [houter, hlist_z]; ring
      rw [hsum]
      dsimp only [w]
      have h2z_r : (2 : ℝ) * (z : ℝ) = (n : ℝ) := by exact_mod_cast h2z
      have hsq : 4 * ((z : ℝ) * (z : ℝ)) = (n : ℝ) * (n : ℝ) := by nlinarith
      have hnn_pos : (0 : ℝ) < (n : ℝ) * (n : ℝ) := mul_pos hn_pos hn_pos
      rw [mul_one_div, div_le_div_iff₀ hnn_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    · -- Unbalanced `x`: every output is valid, so error is `0 ≤ 1 / 4`.
      have h0 : T.relErrProb (balancedFind1Rel n hn) x = 0 := by
        dsimp only [RandDT.relErrProb]
        rw [T.expect_congr (g := fun _ => (0 : ℝ)) fun e _ => by
          have hok : balancedFind1Rel n hn x (e.2.eval x) := Or.inr hbal
          simp [hok], T.expect_const]
      rw [h0]; norm_num
  exact ⟨⟨T, hdepth, herr⟩, ⟨T, hdepth, fun x => (herr x).trans (by norm_num)⟩⟩

-- Deterministic prefix scan querying coordinates `0, ..., k - 1` and returning the first `1`-bit
-- or `fallback`.
private def scanFirstOneDT {n : Nat} (fallback : Fin n) :
    (k : Nat) → k ≤ n → QueryDT n (Fin n)
  | 0, _ => .leaf fallback
  | k + 1, hk =>
      .branch ⟨k, hk⟩ fun b => if b then .leaf ⟨k, hk⟩ else scanFirstOneDT fallback k (by omega)

private theorem scanFirstOneDT_depth_le {n : Nat} (fallback : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n), dtDepth (scanFirstOneDT fallback k hk) ≤ k
  | 0, _ => by simp [scanFirstOneDT, dtDepth]
  | k + 1, hk => by
      dsimp only [scanFirstOneDT, dtDepth]
      have ih := scanFirstOneDT_depth_le fallback k (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, dtDepth]
      omega

private theorem scanFirstOneDT_spec {n : Nat} (fallback : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n) (x : Assignment n),
      (x ((scanFirstOneDT fallback k hk).eval x) = true) ∨
      ((scanFirstOneDT fallback k hk).eval x = fallback ∧
        ∀ j : Fin n, j.val < k → x j = false)
  | 0, _, _ => Or.inr ⟨rfl, fun j hj => by omega⟩
  | k + 1, hk, x => by
      dsimp only [scanFirstOneDT, PNP.QueryTFNP.QueryDT.eval]
      cases hxk : x ⟨k, hk⟩ with
      | true =>
          simp only [↓reduceIte, PNP.QueryTFNP.QueryDT.eval]
          exact Or.inl hxk
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases scanFirstOneDT_spec fallback k (by omega) x with h1 | ⟨hfb, hall⟩
          · exact Or.inl h1
          · refine Or.inr ⟨hfb, fun j hj => ?_⟩
            by_cases hjk : j.val = k
            · have heq : j = ⟨k, hk⟩ := Fin.ext hjk
              rw [heq, hxk]
            · exact hall j (by omega)

/-- **Proposition 4.1 (Deterministic Upper Bound):** `D^{dt}(BalancedFind1) ≤ n / 2` for every
`n ≥ 1`. -/
theorem balancedFind1_det_ub (n : Nat) (hn : 1 ≤ n) :
    HasRelDTDepth (balancedFind1Rel n hn) (n / 2) := by
  by_cases heven : n % 2 = 0
  · let m := n / 2
    have h2m : 2 * m = n := by omega
    have hm_lt : m < n := by omega
    refine ⟨scanFirstOneDT ⟨m, hm_lt⟩ m (by omega), scanFirstOneDT_depth_le _ m (by omega), ?_⟩
    intro x
    by_cases hbal : 2 * hammingWt x = n
    · refine Or.inl ⟨hbal, ?_⟩
      rcases scanFirstOneDT_spec ⟨m, hm_lt⟩ m (by omega) x with h1 | ⟨hfb, hall⟩
      · exact h1
      · rw [hfb]
        by_contra hxm
        have hxm_f : x ⟨m, hm_lt⟩ = false := Bool.eq_false_iff.mpr hxm
        have hsub : (Finset.univ.filter fun j : Fin n => x j = true) ⊆
            (Finset.univ.filter fun j : Fin n => m < j.val) := by
          intro j hj
          have hjt : x j = true := (Finset.mem_filter.mp hj).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
          by_contra hle
          have hle' : j.val ≤ m := Nat.le_of_not_lt hle
          by_cases hjm : j.val = m
          · have heq : j = ⟨m, hm_lt⟩ := Fin.ext hjm
            rw [heq, hxm_f] at hjt; cases hjt
          · have hf := hall j (by omega)
            rw [hf] at hjt; cases hjt
        have hcard_hi : (Finset.univ.filter fun j : Fin n => m < j.val).card ≤ m - 1 := by
          by_cases hm1 : m ≤ 1
          · have hemp : (Finset.univ.filter fun j : Fin n => m < j.val) = ∅ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              omega
            rw [hemp, Finset.card_empty]; omega
          · have hle : (Finset.univ.filter fun j : Fin n => m < j.val).card ≤
                (Finset.univ : Finset (Fin (m - 1))).card := by
              refine Finset.card_le_card_of_injOn
                (fun j : Fin n => if h : m < j.val then ⟨j.val - (m + 1), by omega⟩ else ⟨0, by omega⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun j₁ hj₁ j₂ hj₂ heq => by
                  have h1 : m < j₁.val := (Finset.mem_filter.mp hj₁).2
                  have h2 : m < j₂.val := (Finset.mem_filter.mp hj₂).2
                  simp only [h1, h2, ↓reduceDIte] at heq
                  have hv := Fin.mk.inj heq
                  exact Fin.ext (by omega))
            simpa using hle
        have hwt_le : hammingWt x ≤ m - 1 := (Finset.card_le_card hsub).trans hcard_hi
        omega
    · exact Or.inr hbal
  · -- Odd `n`: `2 * hammingWt x = n` is impossible, so `0` queries suffice.
    exact ⟨.leaf ⟨0, hn⟩, by simp [dtDepth], fun x => Or.inr (by omega)⟩

/-- **Proposition 4.1 (Deterministic Lower Bound):** For every even `n = 2 * m` (`m ≥ 1`), every
deterministic decision tree solving `BalancedFind1` has depth at least `m = n / 2`. -/
theorem balancedFind1_det_lb {m : Nat} (hm : 1 ≤ m)
    (t : QueryDT (2 * m) (Fin (2 * m)))
    (ht : dtSolvesRel t (balancedFind1Rel (2 * m) (by omega))) :
    m ≤ dtDepth t := by
  classical
  by_contra hlt
  have hd_lt : dtDepth t < m := Nat.lt_of_not_le hlt
  let z0 : Assignment (2 * m) := fun _ => false
  let Q : Finset (Fin (2 * m)) := queried t z0
  have hQ_card : Q.card < m := lt_of_le_of_lt (card_queried_le t z0) hd_lt
  let i₀ : Fin (2 * m) := t.eval z0
  let avail : Finset (Fin (2 * m)) := (Finset.univ \ Q).erase i₀
  have havail_ge : m ≤ avail.card := by
    have h1 : (Finset.univ \ Q).card = 2 * m - Q.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ \ Q).card - 1 ≤ avail.card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq havail_ge
  let x : Assignment (2 * m) := fun j => decide (j ∈ S)
  have hx_wt : hammingWt x = m := by
    dsimp only [hammingWt, x]
    have hflt : (Finset.univ.filter fun j : Fin (2 * m) => decide (j ∈ S) = true) = S := by
      ext j; simp
    rw [hflt, hS_card]
  have hx_agree : ∀ j ∈ Q, x j = z0 j := by
    intro j hj
    have hj_not : j ∉ S := fun hjS =>
      (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hS_sub hjS)).2).2 hj
    simp [x, z0, hj_not]
  have hx_eval : t.eval x = i₀ := eval_eq_of_agree t z0 x hx_agree
  have hi₀_not : i₀ ∉ S := fun hiS => (Finset.mem_erase.mp (hS_sub hiS)).1 rfl
  have hsol := ht x
  rw [hx_eval] at hsol
  rcases hsol with ⟨_, hi₀_true⟩ | hne
  · simp [x, hi₀_not] at hi₀_true
  · exact hne (by omega)

/-- **Proposition 4.1 (Pseudodeterministic Lower Bound via Theorem 3.2):**
For every even `n = 2 * m` (`m ≥ 1`), every `q`-query `1/3`-error pseudodeterministic decision tree
solving `BalancedFind1` satisfies `m ≤ 54 * q ^ 3` (`psD_{1/3}^{dt}(BalancedFind1) = Ω(n^{1/3})`). -/
theorem balancedFind1_pseudodet_lb {m q : Nat} (hm : 1 ≤ m)
    (h : HasPseudodetSearchDT
      (PromiseSearchRel.ofTotal (balancedFind1Rel (2 * m) (by omega))
        (balancedFind1_total (2 * m) (by omega)))
      (1 / 3) q) :
    m ≤ 54 * q ^ 3 := by
  obtain ⟨t, hdep, hsol⟩ :=
    totalSearch_detDT_le_54_pseudodet_cube (balancedFind1_total (2 * m) (by omega)) h
  exact (balancedFind1_det_lb hm t hsol).trans hdep

end BalancedFind1

/-! ## Section 2: Read-Once Pruning (`[CDM23-E3]`) & Boundary-Expander Search Lower Bounds -/

section BoundarySearch

/-- Finset of variables occurring in a CNF clause `c`. -/
def clauseVars {n : Nat} (c : Clause n) : Finset (Fin n) :=
  (c.map Lit.var).toFinset

/-- Clause evaluation depends only on the variables in `clauseVars c`. -/
theorem clause_eval_eq_of_agree_vars {n : Nat} (c : Clause n) {x y : Assignment n}
    (h : ∀ v ∈ clauseVars c, x v = y v) : c.eval x = c.eval y := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [Clause.eval_cons]
      have hl : l.eval x = l.eval y := by
        dsimp only [Lit.eval]
        rw [h l.var (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, List.mem_cons_self, rfl⟩))]
      rw [hl, ih fun v hv => h v (by
        have hm := List.mem_toFinset.mp hv
        obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hm
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l', List.mem_cons_of_mem l hl', rfl⟩))]

/-- Clause-variable incidence matrix `G_F : F2Matrix F.length n` of a CNF formula `F`. -/
def cnfIncidenceMat {n : Nat} (F : CNF n) : F2Matrix F.length n :=
  fun i j => decide (j ∈ clauseVars F[i.val])

/-- Unique-neighbor boundary `∂S` of a clause subset `S ⊆ Fin F.length`. -/
def cnfClauseBoundary {n : Nat} (F : CNF n) (S : Finset (Fin F.length)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => (S.filter fun i => j ∈ clauseVars F[i.val]).card = 1

/-- Exact equivalence between `cnfClauseBoundary` and `ABSRWGenerator.uniqueNeighbors` on
`cnfIncidenceMat F`. -/
theorem cnfClauseBoundary_eq_uniqueNeighbors {n : Nat} (F : CNF n)
    (I : List (Fin F.length)) (hnd : I.Nodup) :
    cnfClauseBoundary F I.toFinset = (uniqueNeighbors (cnfIncidenceMat F) I).toFinset := by
  ext j
  simp only [cnfClauseBoundary, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    mem_uniqueNeighbors_iff]
  dsimp only [colDegIn, cnfIncidenceMat]
  have hflt_nd : (I.filter fun i => decide (j ∈ clauseVars F[i.val])).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hflt_nd]
  suffices hset : (I.toFinset.filter fun i => j ∈ clauseVars F[i.val]) =
      (I.filter fun i => decide (j ∈ clauseVars F[i.val])).toFinset by
    rw [hset]
  ext i
  simp [List.mem_toFinset]

/-- **CDM '23 Proposition 2.6 (`cnf_boundary_expander_of_vertex_expander`):**
If every clause of `F` contains at most `k` distinct variables and `cnfIncidenceMat F` is an
`(r, c_v)`-vertex expander, then `cnfIncidenceMat F` is an `(r, 2 * c_v - k)`-boundary expander. -/
theorem cnf_boundary_expander_of_vertex_expander {n r k cv : Nat} (F : CNF n)
    (hk : ∀ i : Fin F.length, (clauseVars F[i.val]).card ≤ k)
    (hv : IsVertexExpander (cnfIncidenceMat F) r cv) :
    IsBoundaryExpander (cnfIncidenceMat F) r (2 * cv - k) := by
  refine vertexExpander_to_boundaryExpander (cnfIncidenceMat F) ?_ hv
  intro i
  rw [← List.toFinset_card_of_nodup (rowSupport_nodup (cnfIncidenceMat F) i)]
  have heq : (rowSupport (cnfIncidenceMat F) i).toFinset = clauseVars F[i.val] := by
    ext j
    simp [List.mem_toFinset, mem_rowSupport_iff, cnfIncidenceMat]
  rw [heq]
  exact hk i

/-- **3-Line `(r, 1)`-Boundary-Expander `r`-Satisfiability (Zero Hall's Theorem Dependency):**
If `cnfIncidenceMat F` is an `(r, 1)`-boundary expander, then every subset `S` of at most `r`
clauses of `F` is simultaneously satisfiable. -/
theorem cnf_r_sat_of_boundary_expander {n r : Nat} (F : CNF n)
    (hexp : IsBoundaryExpander (cnfIncidenceMat F) r 1) :
    ∀ S : Finset (Fin F.length), S.card ≤ r →
      ∃ x : Assignment n, ∀ i ∈ S, F[i.val].eval x = true := by
  intro S
  induction hk : S.card generalizing S with
  | zero =>
      intro _
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hk
      subst hS0
      exact ⟨fun _ => false, fun _ h => nomatch h⟩
  | succ k ih =>
      intro hSr
      have hbd_pos : 0 < (cnfClauseBoundary F S).card := by
        have hI := hexp S.toList (Finset.nodup_toList S)
          (by rw [Finset.length_toList, hk]; exact hSr)
        have hlen_u : (uniqueNeighbors (cnfIncidenceMat F) S.toList).length =
            (cnfClauseBoundary F S).card := by
          rw [← List.toFinset_card_of_nodup (uniqueNeighbors_nodup _ _),
            ← cnfClauseBoundary_eq_uniqueNeighbors F S.toList (Finset.nodup_toList S),
            Finset.toList_toFinset]
        rw [Finset.length_toList, hlen_u, Nat.one_mul] at hI
        omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hbd_pos
      have hv_card1 : (S.filter fun i => v ∈ clauseVars F[i.val]).card = 1 :=
        (Finset.mem_filter.mp hv).2
      obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hv_card1
      have hi₀_mem : i₀ ∈ S.filter fun i => v ∈ clauseVars F[i.val] := by
        rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
      have hi₀S : i₀ ∈ S := (Finset.mem_filter.mp hi₀_mem).1
      have hv_in : v ∈ clauseVars F[i₀.val] := (Finset.mem_filter.mp hi₀_mem).2
      have hv_not_other : ∀ i ∈ S.erase i₀, v ∉ clauseVars F[i.val] := by
        intro i hi hv_i
        have hmem : i ∈ S.filter fun j => v ∈ clauseVars F[j.val] :=
          Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hi).2, hv_i⟩
        rw [hi₀_eq, Finset.mem_singleton] at hmem
        exact (Finset.mem_erase.mp hi).1 hmem
      obtain ⟨x, hx⟩ := ih (S.erase i₀)
        (by have := Finset.card_erase_add_one hi₀S; omega)
        (by have := Finset.card_erase_add_one hi₀S; omega)
      obtain ⟨l, hl_mem, hl_var⟩ := List.mem_map.mp (List.mem_toFinset.mp hv_in)
      let x' : Assignment n := fun u => if u = v then l.sign else x u
      refine ⟨x', fun i hi => ?_⟩
      by_cases hii₀ : i = i₀
      · subst hii₀
        rw [Clause.eval_eq_true_iff]
        refine ⟨l, hl_mem, ?_⟩
        simp [Lit.eval, x', hl_var]
      · have hi_er : i ∈ S.erase i₀ := Finset.mem_erase.mpr ⟨hii₀, hi⟩
        rw [← clause_eval_eq_of_agree_vars F[i.val] (x := x) (y := x') (fun u hu => by
          have huv : u ≠ v := fun h => hv_not_other i hi_er (h ▸ hu)
          simp [x', huv])]
        exact hx i hi_er

-- Partial assignment update for read-once pruning.
private def optUpd {n : Nat} (ρ : Fin n → Option Bool) (v : Fin n) (b : Bool) :
    Fin n → Option Bool :=
  fun u => if u = v then some b else ρ u

/-- Predicate asserting that `t : QueryDT n α` never queries a variable already fixed in `ρ`
nor repeats any variable along a root-to-leaf path. -/
def IsReadOnce {n : Nat} {α : Type} : (Fin n → Option Bool) → QueryDT n α → Prop
  | _, .leaf _ => True
  | ρ, .branch v k =>
      ρ v = none ∧ IsReadOnce (optUpd ρ v false) (k false) ∧ IsReadOnce (optUpd ρ v true) (k true)

/-- Read-once pre-pruning (`[CDM23-E3]` repair): eliminates repeated queries and unreachable
branches under partial assignment `ρ`. -/
def pruneReadOnce {n : Nat} {α : Type} : (Fin n → Option Bool) → QueryDT n α → QueryDT n α
  | _, .leaf a => .leaf a
  | ρ, .branch v k =>
      match ρ v with
      | some b => pruneReadOnce ρ (k b)
      | none => .branch v fun b => pruneReadOnce (optUpd ρ v b) (k b)

/-- `pruneReadOnce` never increases tree depth. -/
theorem pruneReadOnce_depth_le {n : Nat} {α : Type} :
    ∀ (t : QueryDT n α) (ρ : Fin n → Option Bool), dtDepth (pruneReadOnce ρ t) ≤ dtDepth t
  | .leaf _, _ => Nat.le_refl 0
  | .branch v k, ρ => by
      cases hρv : ρ v with
      | some b =>
          simp only [pruneReadOnce, hρv, dtDepth]
          have ih := pruneReadOnce_depth_le (k b) ρ
          cases b <;> omega
      | none =>
          simp only [pruneReadOnce, hρv, dtDepth]
          have h0 := pruneReadOnce_depth_le (k false) (optUpd ρ v false)
          have h1 := pruneReadOnce_depth_le (k true) (optUpd ρ v true)
          omega

/-- `pruneReadOnce ρ t` is always read-once with respect to `ρ`. -/
theorem pruneReadOnce_isReadOnce {n : Nat} {α : Type} :
    ∀ (t : QueryDT n α) (ρ : Fin n → Option Bool), IsReadOnce ρ (pruneReadOnce ρ t)
  | .leaf _, _ => trivial
  | .branch v k, ρ => by
      cases hρv : ρ v with
      | some b =>
          simp only [pruneReadOnce, hρv]
          exact pruneReadOnce_isReadOnce (k b) ρ
      | none =>
          simp only [pruneReadOnce, hρv]
          exact ⟨hρv, pruneReadOnce_isReadOnce (k false) (optUpd ρ v false),
            pruneReadOnce_isReadOnce (k true) (optUpd ρ v true)⟩

/-- `pruneReadOnce ρ t` agrees with `t` on every assignment consistent with `ρ`. -/
theorem pruneReadOnce_eval {n : Nat} {α : Type} :
    ∀ (t : QueryDT n α) (ρ : Fin n → Option Bool) (x : Assignment n),
      PartialConsistent ρ x → (pruneReadOnce ρ t).eval x = t.eval x
  | .leaf _, _, _, _ => rfl
  | .branch v k, ρ, x, hcon => by
      cases hρv : ρ v with
      | some b =>
          simp only [pruneReadOnce, hρv, PNP.QueryTFNP.QueryDT.eval]
          have hxb : x v = b := hcon v b hρv
          rw [hxb]
          exact pruneReadOnce_eval (k b) ρ x hcon
      | none =>
          simp only [pruneReadOnce, hρv, PNP.QueryTFNP.QueryDT.eval]
          refine pruneReadOnce_eval (k (x v)) (optUpd ρ v (x v)) x ?_
          intro u b hu
          dsimp only [optUpd] at hu
          by_cases huv : u = v
          · subst huv; simp only [↓reduceIte, Option.some.injEq] at hu; exact hu
          · simp only [huv, ↓reduceIte] at hu; exact hcon u b hu

/-- Finset of leaf labels appearing in a decision tree `t : QueryDT n α`. -/
def leafSet {n : Nat} {α : Type} [DecidableEq α] : QueryDT n α → Finset α
  | .leaf a => {a}
  | .branch _ k => leafSet (k false) ∪ leafSet (k true)

/-- Every evaluation output of `t` belongs to `leafSet t`. -/
theorem eval_mem_leafSet {n : Nat} {α : Type} [DecidableEq α] :
    ∀ (t : QueryDT n α) (x : Assignment n), t.eval x ∈ leafSet t
  | .leaf a, _ => Finset.mem_singleton_self a
  | .branch v k, x => by
      dsimp only [PNP.QueryTFNP.QueryDT.eval, leafSet]
      cases hxv : x v
      · exact Finset.mem_union_left _ (eval_mem_leafSet (k false) x)
      · exact Finset.mem_union_right _ (eval_mem_leafSet (k true) x)

/-- In a read-once tree `t` under `ρ`, every leaf label in `leafSet t` is attained by some
assignment consistent with `ρ`. -/
theorem exists_assign_of_mem_leafSet {n : Nat} {α : Type} [DecidableEq α] :
    ∀ (t : QueryDT n α) (ρ : Fin n → Option Bool), IsReadOnce ρ t →
      ∀ a ∈ leafSet t, ∃ x : Assignment n, PartialConsistent ρ x ∧ t.eval x = a
  | .leaf a₀, ρ, _, a, ha => by
      rw [Finset.mem_singleton.mp ha]
      exact ⟨extendPartial ρ, fun i b h => by simp [extendPartial, h], rfl⟩
  | .branch v k, ρ, ⟨hρv, hro0, hro1⟩, a, ha => by
      rcases Finset.mem_union.mp ha with ha0 | ha1
      · obtain ⟨x, hx_con, hx_ev⟩ := exists_assign_of_mem_leafSet (k false) (optUpd ρ v false) hro0 a ha0
        have hxv : x v = false := hx_con v false (by simp [optUpd])
        refine ⟨x, fun u b hu => ?_, by dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hxv]; exact hx_ev⟩
        have huv : u ≠ v := fun h => by rw [h, hρv] at hu; cases hu
        exact hx_con u b (by simp [optUpd, huv, hu])
      · obtain ⟨x, hx_con, hx_ev⟩ := exists_assign_of_mem_leafSet (k true) (optUpd ρ v true) hro1 a ha1
        have hxv : x v = true := hx_con v true (by simp [optUpd])
        refine ⟨x, fun u b hu => ?_, by dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hxv]; exact hx_ev⟩
        have huv : u ≠ v := fun h => by rw [h, hρv] at hu; cases hu
        exact hx_con u b (by simp [optUpd, huv, hu])

-- A read-once tree under `ρ` does not depend on any coordinate already fixed in `ρ`.
private theorem readOnce_eval_eq_of_agree_unfixed {n : Nat} {α : Type} :
    ∀ (t : QueryDT n α) (ρ : Fin n → Option Bool), IsReadOnce ρ t →
      ∀ x y : Assignment n, (∀ u : Fin n, ρ u = none → x u = y u) → t.eval x = t.eval y
  | .leaf _, _, _, _, _, _ => rfl
  | .branch v k, ρ, ⟨hρv, hro0, hro1⟩, x, y, hagree => by
      dsimp only [PNP.QueryTFNP.QueryDT.eval]
      have hv : x v = y v := hagree v hρv
      rw [hv]
      cases hyv : y v
      · refine readOnce_eval_eq_of_agree_unfixed (k false) (optUpd ρ v false) hro0 x y fun u hu => ?_
        have huv : u ≠ v := fun h => by subst h; simp [optUpd] at hu
        apply hagree u
        simpa [optUpd, huv] using hu
      · refine readOnce_eval_eq_of_agree_unfixed (k true) (optUpd ρ v true) hro1 x y fun u hu => ?_
        have huv : u ≠ v := fun h => by subst h; simp [optUpd] at hu
        apply hagree u
        simpa [optUpd, huv] using hu

-- Monotonicity of `IsReadOnce` when unfixing a coordinate `v`.
private theorem isReadOnce_unfix {n : Nat} {α : Type} :
    ∀ (t : QueryDT n α) (ρ : Fin n → Option Bool) (v : Fin n) (b : Bool),
      IsReadOnce (optUpd ρ v b) t → IsReadOnce ρ t
  | .leaf _, _, _, _, _ => trivial
  | .branch w k, ρ, v, b, ⟨hρw, h0, h1⟩ => by
      have hwv : w ≠ v := fun h => by subst h; simp [optUpd] at hρw
      have hρw' : ρ w = none := by simpa [optUpd, hwv] using hρw
      have hswap : ∀ b' : Bool, optUpd (optUpd ρ v b) w b' = optUpd (optUpd ρ w b') v b := by
        intro b'
        funext u
        by_cases huw : u = w <;> by_cases huv : u = v
        · subst huw; exact absurd huv hwv
        · subst huw; simp [optUpd, huv]
        · subst huv; simp [optUpd, huw]
        · simp [optUpd, huw, huv]
      rw [hswap false] at h0
      rw [hswap true] at h1
      exact ⟨hρw', isReadOnce_unfix (k false) (optUpd ρ w false) v b h0,
        isReadOnce_unfix (k true) (optUpd ρ w true) v b h1⟩

/-- Irredundancy predicate for a `SearchCNF` decision tree: at every internal node querying `v`,
both the `false`-subtree and the `true`-subtree contain a leaf clause mentioning variable `v`. -/
def IsIrredundant {n m : Nat} (vars : Fin m → Finset (Fin n)) : QueryDT n (Fin m) → Prop
  | .leaf _ => True
  | .branch v k =>
      (∃ i ∈ leafSet (k false), v ∈ vars i) ∧
      (∃ i ∈ leafSet (k true), v ∈ vars i) ∧
      IsIrredundant vars (k false) ∧
      IsIrredundant vars (k true)

/-- Bottom-up single-pass redundant-node elimination: replaces any node querying `v` whose left
subtree mentions no clause containing `v` by its left subtree, and symmetrically for its right
subtree. -/
def pruneRedundant {n m : Nat} (vars : Fin m → Finset (Fin n)) :
    QueryDT n (Fin m) → QueryDT n (Fin m)
  | .leaf i => .leaf i
  | .branch v k =>
      let l := pruneRedundant vars (k false)
      let r := pruneRedundant vars (k true)
      if ∀ i ∈ leafSet l, v ∉ vars i then l
      else if ∀ i ∈ leafSet r, v ∉ vars i then r
      else .branch v fun b => if b then r else l

/-- `pruneRedundant` never increases tree depth. -/
theorem pruneRedundant_depth_le {n m : Nat} (vars : Fin m → Finset (Fin n)) :
    ∀ t : QueryDT n (Fin m), dtDepth (pruneRedundant vars t) ≤ dtDepth t
  | .leaf _ => Nat.le_refl 0
  | .branch v k => by
      dsimp only [pruneRedundant, dtDepth]
      have hl := pruneRedundant_depth_le vars (k false)
      have hr := pruneRedundant_depth_le vars (k true)
      split_ifs
      · omega
      · omega
      · dsimp only [dtDepth]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- `pruneRedundant` eliminates every redundant node. -/
theorem pruneRedundant_isIrredundant {n m : Nat} (vars : Fin m → Finset (Fin n)) :
    ∀ t : QueryDT n (Fin m), IsIrredundant vars (pruneRedundant vars t)
  | .leaf _ => trivial
  | .branch v k => by
      dsimp only [pruneRedundant]
      have ihl := pruneRedundant_isIrredundant vars (k false)
      have ihr := pruneRedundant_isIrredundant vars (k true)
      split_ifs with hl hr
      · exact ihl
      · exact ihr
      · push Not at hl hr
        exact ⟨hl, hr, ihl, ihr⟩

/-- `pruneRedundant` preserves read-once structure. -/
theorem pruneRedundant_isReadOnce {n m : Nat} (vars : Fin m → Finset (Fin n)) :
    ∀ (t : QueryDT n (Fin m)) (ρ : Fin n → Option Bool),
      IsReadOnce ρ t → IsReadOnce ρ (pruneRedundant vars t)
  | .leaf _, _, _ => trivial
  | .branch v k, ρ, ⟨hρv, hro0, hro1⟩ => by
      dsimp only [pruneRedundant]
      have ihl := pruneRedundant_isReadOnce vars (k false) (optUpd ρ v false) hro0
      have ihr := pruneRedundant_isReadOnce vars (k true) (optUpd ρ v true) hro1
      split_ifs
      · exact isReadOnce_unfix _ ρ v false ihl
      · exact isReadOnce_unfix _ ρ v true ihr
      · exact ⟨hρv, ihl, ihr⟩

-- Non-dependent congruence helper for rewriting clause indices in `F[i.val].eval x`.
private theorem cnf_get_congr {n : Nat} (F : CNF n) {i j : Fin F.length} (h : i = j)
    (x : Assignment n) : F[i.val].eval x = F[j.val].eval x := by
  subst h; rfl

/-- `pruneRedundant` preserves `SearchCNF` validity on every read-once tree (`[CDM23-E3]`). -/
theorem pruneRedundant_valid_cnf {n : Nat} (F : CNF n) :
    ∀ (t : QueryDT n (Fin F.length)) (ρ : Fin n → Option Bool),
      IsReadOnce ρ t →
      (∀ x : Assignment n, PartialConsistent ρ x → F[(t.eval x).val].eval x = false) →
      ∀ x : Assignment n, PartialConsistent ρ x →
        F[((pruneRedundant (fun i => clauseVars F[i.val]) t).eval x).val].eval x = false
  | .leaf i, ρ, _, hval, x, hx => hval x hx
  | .branch v k, ρ, ⟨hρv, hro0, hro1⟩, hval, x, hx => by
      have hval0 : ∀ y : Assignment n, PartialConsistent (optUpd ρ v false) y →
          F[((k false).eval y).val].eval y = false := by
        intro y hy
        have hyv : y v = false := hy v false (by simp [optUpd])
        have hyρ : PartialConsistent ρ y := fun u b hu => by
          have huv : u ≠ v := fun h => by rw [h, hρv] at hu; cases hu
          exact hy u b (by simp [optUpd, huv, hu])
        have h := hval y hyρ
        have hev : (PNP.QueryTFNP.QueryDT.branch v k).eval y = (k false).eval y := by
          dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hyv]
        rwa [cnf_get_congr F hev y] at h
      have hval1 : ∀ y : Assignment n, PartialConsistent (optUpd ρ v true) y →
          F[((k true).eval y).val].eval y = false := by
        intro y hy
        have hyv : y v = true := hy v true (by simp [optUpd])
        have hyρ : PartialConsistent ρ y := fun u b hu => by
          have huv : u ≠ v := fun h => by rw [h, hρv] at hu; cases hu
          exact hy u b (by simp [optUpd, huv, hu])
        have h := hval y hyρ
        have hev : (PNP.QueryTFNP.QueryDT.branch v k).eval y = (k true).eval y := by
          dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hyv]
        rwa [cnf_get_congr F hev y] at h
      have ihl := pruneRedundant_valid_cnf F (k false) (optUpd ρ v false) hro0 hval0
      have ihr := pruneRedundant_valid_cnf F (k true) (optUpd ρ v true) hro1 hval1
      have hrol := pruneRedundant_isReadOnce (fun i => clauseVars F[i.val]) (k false)
        (optUpd ρ v false) hro0
      have hror := pruneRedundant_isReadOnce (fun i => clauseVars F[i.val]) (k true)
        (optUpd ρ v true) hro1
      dsimp only [pruneRedundant]
      split_ifs with hl hr
      · let x₀ : Assignment n := fun u => if u = v then false else x u
        have hx₀ : PartialConsistent (optUpd ρ v false) x₀ := fun u b hu => by
          dsimp only [optUpd] at hu
          by_cases huv : u = v
          · subst huv; simp only [↓reduceIte, Option.some.injEq] at hu; simp [x₀, hu]
          · simp only [huv, ↓reduceIte] at hu; simp [x₀, huv, hx u b hu]
        have heq_ev : (pruneRedundant (fun i => clauseVars F[i.val]) (k false)).eval x =
            (pruneRedundant (fun i => clauseVars F[i.val]) (k false)).eval x₀ := by
          refine readOnce_eval_eq_of_agree_unfixed _ (optUpd ρ v false) hrol x x₀ fun u hu => ?_
          have huv : u ≠ v := fun h => by subst h; simp [optUpd] at hu
          simp [x₀, huv]
        rw [cnf_get_congr F heq_ev x]
        have hmem := eval_mem_leafSet (pruneRedundant (fun i => clauseVars F[i.val]) (k false)) x₀
        have hv_not := hl _ hmem
        rw [clause_eval_eq_of_agree_vars _ (x := x) (y := x₀) fun u hu => by
          have huv : u ≠ v := fun h => hv_not (h ▸ hu)
          simp [x₀, huv]]
        exact ihl x₀ hx₀
      · let x₁ : Assignment n := fun u => if u = v then true else x u
        have hx₁ : PartialConsistent (optUpd ρ v true) x₁ := fun u b hu => by
          dsimp only [optUpd] at hu
          by_cases huv : u = v
          · subst huv; simp only [↓reduceIte, Option.some.injEq] at hu; simp [x₁, hu]
          · simp only [huv, ↓reduceIte] at hu; simp [x₁, huv, hx u b hu]
        have heq_ev : (pruneRedundant (fun i => clauseVars F[i.val]) (k true)).eval x =
            (pruneRedundant (fun i => clauseVars F[i.val]) (k true)).eval x₁ := by
          refine readOnce_eval_eq_of_agree_unfixed _ (optUpd ρ v true) hror x x₁ fun u hu => ?_
          have huv : u ≠ v := fun h => by subst h; simp [optUpd] at hu
          simp [x₁, huv]
        rw [cnf_get_congr F heq_ev x]
        have hmem := eval_mem_leafSet (pruneRedundant (fun i => clauseVars F[i.val]) (k true)) x₁
        have hv_not := hr _ hmem
        rw [clause_eval_eq_of_agree_vars _ (x := x) (y := x₁) fun u hu => by
          have huv : u ≠ v := fun h => hv_not (h ▸ hu)
          simp [x₁, huv]]
        exact ihr x₁ hx₁
      · cases hxv : x v
        · have hev : (PNP.QueryTFNP.QueryDT.branch v fun b =>
              if b then pruneRedundant (fun i => clauseVars F[i.val]) (k true)
              else pruneRedundant (fun i => clauseVars F[i.val]) (k false)).eval x =
              (pruneRedundant (fun i => clauseVars F[i.val]) (k false)).eval x := by
            dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hxv]; rfl
          rw [cnf_get_congr F hev x]
          exact ihl x fun u b hu => by
            dsimp only [optUpd] at hu
            by_cases huv : u = v
            · subst huv; simp only [↓reduceIte, Option.some.injEq] at hu; rw [← hu, hxv]
            · simp only [huv, ↓reduceIte] at hu; exact hx u b hu
        · have hev : (PNP.QueryTFNP.QueryDT.branch v fun b =>
              if b then pruneRedundant (fun i => clauseVars F[i.val]) (k true)
              else pruneRedundant (fun i => clauseVars F[i.val]) (k false)).eval x =
              (pruneRedundant (fun i => clauseVars F[i.val]) (k true)).eval x := by
            dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hxv]; rfl
          rw [cnf_get_congr F hev x]
          exact ihr x fun u b hu => by
            dsimp only [optUpd] at hu
            by_cases huv : u = v
            · subst huv; simp only [↓reduceIte, Option.some.injEq] at hu; rw [← hu, hxv]
            · simp only [huv, ↓reduceIte] at hu; exact hx u b hu

/-- **`[CDM23-E3]` Explicit 2-Variable Counterexample to Non-Read-Once Redundant-Node Pruning:**
On the unsatisfiable 2-variable CNF `F_ce = {x₀ ∨ x₁, ¬x₀, x₁, x₀ ∨ ¬x₁}`, the non-read-once tree
`T_bad` validly solves `SearchCNF(F_ce)`, yet direct `pruneRedundant` without `pruneReadOnce` first
outputs clause `C₂ = x₁` on `x = (false, true)` where `C₂` is **satisfied** (`eval = true`);
applying `pruneReadOnce` first restores validity on all inputs. -/
theorem cdm23_e3_non_read_once_pruning_counterexample :
    let F_ce : CNF 2 :=
      [[⟨0, true⟩, ⟨1, true⟩], [⟨0, false⟩], [⟨1, true⟩], [⟨0, true⟩, ⟨1, false⟩]]
    let T_bad : QueryDT 2 (Fin 4) :=
      .branch 0 fun b0 =>
        if b0 then .leaf 1
        else .branch 1 fun b1 =>
          if b1 then .branch 0 fun b2 => if b2 then .leaf 2 else .leaf 3
          else .leaf 0
    let x_ce : Assignment 2 := fun i => decide (i = 1)
    let vars : Fin 4 → Finset (Fin 2) := fun i => clauseVars F_ce[i.val]
    (∀ x : Assignment 2, F_ce[(T_bad.eval x).val].eval x = false) ∧
    (F_ce[((pruneRedundant vars T_bad).eval x_ce).val].eval x_ce = true) ∧
    (∀ x : Assignment 2,
      F_ce[((pruneRedundant vars (pruneReadOnce (fun _ => none) T_bad)).eval x).val].eval x =
        false) := by
  intro F_ce T_bad x_ce vars
  refine ⟨?_, ?_, ?_⟩
  · intro x
    cases h0 : x 0 <;> cases h1 : x 1 <;>
      simp [F_ce, T_bad, PNP.QueryTFNP.QueryDT.eval, Clause.eval, Lit.eval, h0, h1]
  · decide
  · intro x
    exact pruneRedundant_valid_cnf F_ce (pruneReadOnce (fun _ => none) T_bad) (fun _ => none)
      (pruneReadOnce_isReadOnce T_bad (fun _ => none))
      (fun y hy => by
        rw [cnf_get_congr F_ce (pruneReadOnce_eval T_bad (fun _ => none) y hy) y]
        cases h0 : y 0 <;> cases h1 : y 1 <;>
          simp [F_ce, T_bad, PNP.QueryTFNP.QueryDT.eval, Clause.eval, Lit.eval, h0, h1])
      x (fun _ _ h => nomatch h)

-- Key Observation 3: in a read-once irredundant valid `SearchCNF` tree `t` under `ρ`, every
-- boundary variable `v ∈ cnfClauseBoundary F (leafSet t)` is already queried in `ρ`.
private theorem irredundant_boundary_already_fixed {n : Nat} (F : CNF n)
    (v : Fin n) (i₀ : Fin F.length) (l : Lit n) (hl_mem : l ∈ F[i₀.val]) (hl_var : l.var = v) :
    ∀ (t : QueryDT n (Fin F.length)) (ρ : Fin n → Option Bool),
      IsReadOnce ρ t →
      IsIrredundant (fun i => clauseVars F[i.val]) t →
      (∀ x : Assignment n, PartialConsistent ρ x → F[(t.eval x).val].eval x = false) →
      i₀ ∈ leafSet t →
      (∀ j ∈ leafSet t, j ≠ i₀ → v ∉ clauseVars F[j.val]) →
      ρ v ≠ none
  | .leaf i, ρ, _, _, hval, hi₀, _ => by
      have hi_eq : i = i₀ := (Finset.mem_singleton.mp hi₀).symm
      subst hi_eq
      intro hnone
      let x : Assignment n := fun u => if u = v then l.sign else extendPartial ρ u
      have hx_con : PartialConsistent ρ x := fun u b hu => by
        have huv : u ≠ v := fun h => by rw [h, hnone] at hu; cases hu
        simp [x, huv, extendPartial, hu]
      have hfal := hval x hx_con
      rw [cnf_get_congr F (show (PNP.QueryTFNP.QueryDT.leaf i).eval x = i from rfl) x] at hfal
      have hsat : F[i.val].eval x = true := by
        rw [Clause.eval_eq_true_iff]
        refine ⟨l, hl_mem, ?_⟩
        simp [Lit.eval, x, hl_var]
      rw [hsat] at hfal; cases hfal
  | .branch w k, ρ, ⟨hρw, hro0, hro1⟩, ⟨hirr0, hirr1, hirrL, hirrR⟩, hval, hi₀, huniq => by
      intro hnone
      have hval_b : ∀ b : Bool, ∀ x : Assignment n, PartialConsistent (optUpd ρ w b) x →
          F[((k b).eval x).val].eval x = false := by
        intro b x hx
        have hxw : x w = b := hx w b (by simp [optUpd])
        have hxρ : PartialConsistent ρ x := fun u b' hu => by
          have huw : u ≠ w := fun h => by rw [h, hρw] at hu; cases hu
          exact hx u b' (by simp [optUpd, huw, hu])
        have h := hval x hxρ
        have hev : (PNP.QueryTFNP.QueryDT.branch w k).eval x = (k b).eval x := by
          dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hxw]
        rwa [cnf_get_congr F hev x] at h
      by_cases hwv : w = v
      · subst hwv
        -- Look at the `w = l.sign` child: irredundancy guarantees a leaf clause mentioning `w`,
        -- which by uniqueness must be `i₀`, contradicting validity on a reachable assignment!
        have hmem_i₀ : i₀ ∈ leafSet (k l.sign) := by
          have hex : ∃ j ∈ leafSet (k l.sign), w ∈ clauseVars F[j.val] := by
            cases hl : l.sign
            · exact hirr0
            · exact hirr1
          obtain ⟨j, hj_mem, hw_j⟩ := hex
          have hj_in_t : j ∈ leafSet (.branch w k : QueryDT n (Fin F.length)) := by
            cases hl : l.sign
            · exact Finset.mem_union_left _ (hl ▸ hj_mem)
            · exact Finset.mem_union_right _ (hl ▸ hj_mem)
          by_cases hji : j = i₀
          · rwa [← hji]
          · exact absurd hw_j (huniq j hj_in_t hji)
        have hro_s : IsReadOnce (optUpd ρ w l.sign) (k l.sign) := by
          cases hl : l.sign
          · exact hro0
          · exact hro1
        obtain ⟨x, hx_con, hx_ev⟩ :=
          exists_assign_of_mem_leafSet (k l.sign) (optUpd ρ w l.sign) hro_s i₀ hmem_i₀
        have hfal := hval_b l.sign x hx_con
        rw [cnf_get_congr F hx_ev x] at hfal
        have hxw : x w = l.sign := hx_con w l.sign (by simp [optUpd])
        have hsat : F[i₀.val].eval x = true := by
          rw [Clause.eval_eq_true_iff]
          refine ⟨l, hl_mem, ?_⟩
          simp [Lit.eval, hl_var, hxw]
        rw [hsat] at hfal; cases hfal
      · -- `w ≠ v`: recurse into whichever child contains `i₀`.
        have hv_ne : v ≠ w := Ne.symm hwv
        rcases Finset.mem_union.mp hi₀ with hi0 | hi1
        · exact irredundant_boundary_already_fixed F v i₀ l hl_mem hl_var (k false)
            (optUpd ρ w false) hro0 hirrL (hval_b false) hi0
            (fun j hj => huniq j (Finset.mem_union_left _ hj))
            (by simp [optUpd, hv_ne, hnone])
        · exact irredundant_boundary_already_fixed F v i₀ l hl_mem hl_var (k true)
            (optUpd ρ w true) hro1 hirrR (hval_b true) hi1
            (fun j hj => huniq j (Finset.mem_union_right _ hj))
            (by simp [optUpd, hv_ne, hnone])

-- Navigate from root down to a subtree `u` with `r_exp / 2 < (leafSet u).card ≤ r_exp`,
-- tracking the path partial assignment `ρ_u` with at most `dtDepth t - dtDepth u` fixed bits.
private theorem exists_subtree_in_band {n m : Nat} (vars : Fin m → Finset (Fin n)) (r_exp : Nat)
    (hr2 : 2 ≤ r_exp) :
    ∀ (t : QueryDT n (Fin m)) (ρ : Fin n → Option Bool),
      IsReadOnce ρ t → IsIrredundant vars t →
      (∀ x : Assignment n, PartialConsistent ρ x → True) →
      r_exp / 2 < (leafSet t).card →
      ∃ (u : QueryDT n (Fin m)) (ρu : Fin n → Option Bool),
        IsReadOnce ρu u ∧ IsIrredundant vars u ∧
        (∀ x : Assignment n, PartialConsistent ρu x →
          PartialConsistent ρ x ∧ u.eval x = t.eval x) ∧
        (Finset.univ.filter fun v : Fin n => ρu v ≠ none).card ≤
          (Finset.univ.filter fun v : Fin n => ρ v ≠ none).card + dtDepth t ∧
        r_exp / 2 < (leafSet u).card ∧ (leafSet u).card ≤ r_exp
  | .leaf i, ρ, hro, hirr, _, hgt => by
      simp only [leafSet, Finset.card_singleton] at hgt
      omega
  | .branch v k, ρ, ⟨hρv, hro0, hro1⟩, ⟨hirr0, hirr1, hirrL, hirrR⟩, _, hgt => by
      by_cases hle : (leafSet (.branch v k : QueryDT n (Fin m))).card ≤ r_exp
      · refine ⟨.branch v k, ρ, ⟨hρv, hro0, hro1⟩, ⟨hirr0, hirr1, hirrL, hirrR⟩,
          fun x hx => ⟨hx, rfl⟩, Nat.le_add_right _ _, hgt, hle⟩
      · have hgt_r : r_exp < (leafSet (k false) ∪ leafSet (k true)).card := Nat.lt_of_not_le hle
        have hunion := Finset.card_union_le (leafSet (k false)) (leafSet (k true))
        have hfix_card : ∀ b : Bool,
            (Finset.univ.filter fun w : Fin n => optUpd ρ v b w ≠ none).card ≤
            (Finset.univ.filter fun w : Fin n => ρ w ≠ none).card + 1 := by
          intro b
          have hsub : (Finset.univ.filter fun w : Fin n => optUpd ρ v b w ≠ none) ⊆
              insert v (Finset.univ.filter fun w : Fin n => ρ w ≠ none) := by
            intro w hw
            by_cases hwv : w = v
            · subst hwv; exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩)
              have hne := (Finset.mem_filter.mp hw).2
              simpa [optUpd, hwv] using hne
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        by_cases hL : r_exp / 2 < (leafSet (k false)).card
        · obtain ⟨u, ρu, hrou, hirru, hrel, hcard, hlo, hhi⟩ :=
            exists_subtree_in_band vars r_exp hr2 (k false) (optUpd ρ v false) hro0 hirrL
              (fun _ _ => trivial) hL
          refine ⟨u, ρu, hrou, hirru, fun x hx => ?_, ?_, hlo, hhi⟩
          · obtain ⟨hx0, hev0⟩ := hrel x hx
            have hxv : x v = false := hx0 v false (by simp [optUpd])
            refine ⟨fun w b hw => ?_, ?_⟩
            · have hwv : w ≠ v := fun h => by rw [h, hρv] at hw; cases hw
              exact hx0 w b (by simp [optUpd, hwv, hw])
            · dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hxv]; exact hev0
          · have hf := hfix_card false
            dsimp only [dtDepth]
            omega
        · have hR : r_exp / 2 < (leafSet (k true)).card := by omega
          obtain ⟨u, ρu, hrou, hirru, hrel, hcard, hlo, hhi⟩ :=
            exists_subtree_in_band vars r_exp hr2 (k true) (optUpd ρ v true) hro1 hirrR
              (fun _ _ => trivial) hR
          refine ⟨u, ρu, hrou, hirru, fun x hx => ?_, ?_, hlo, hhi⟩
          · obtain ⟨hx1, hev1⟩ := hrel x hx
            have hxv : x v = true := hx1 v true (by simp [optUpd])
            refine ⟨fun w b hw => ?_, ?_⟩
            · have hwv : w ≠ v := fun h => by rw [h, hρv] at hw; cases hw
              exact hx1 w b (by simp [optUpd, hwv, hw])
            · dsimp only [PNP.QueryTFNP.QueryDT.eval]; rw [hxv]; exact hev1
          · have hf := hfix_card true
            dsimp only [dtDepth]
            omega

/-- **CDM '23 Section 4 (`searchCNF_detDT_ge_boundary_exp`):**
Proof-complexity-free deterministic query lower bound for `SearchCNF(F)` via read-once
pre-pruning (`[CDM23-E3]`) and redundant-node elimination: if `F : CNF n` is unsatisfiable,
`r_sat`-satisfiable, and `(r_exp, ε_num / ε_den)`-boundary expanding on `r_exp / 2 < |S| ≤ r_exp`
(`2 ≤ r_exp ≤ r_sat`), then every deterministic decision tree `T` solving `SearchCNF(F)` satisfies
`ε_num * (r_exp / 2 + 1) ≤ ε_den * dtDepth T`. -/
theorem searchCNF_detDT_ge_boundary_exp {n r_sat r_exp ε_num ε_den : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable)
    (hr2 : 2 ≤ r_exp) (hr_le : r_exp ≤ r_sat)
    (hrsat : ∀ S : Finset (Fin F.length), S.card ≤ r_sat →
      ∃ x : Assignment n, ∀ i ∈ S, F[i.val].eval x = true)
    (hexp : ∀ S : Finset (Fin F.length), r_exp / 2 < S.card → S.card ≤ r_exp →
      ε_num * S.card ≤ ε_den * (cnfClauseBoundary F S).card)
    (T : QueryDT n (Fin F.length))
    (hT : dtSolvesRel T (cnfSearchRel F hunsat).Rel) :
    ε_num * (r_exp / 2 + 1) ≤ ε_den * dtDepth T := by
  let vars : Fin F.length → Finset (Fin n) := fun i => clauseVars F[i.val]
  let T₁ := pruneReadOnce (fun _ => none) T
  let T' := pruneRedundant vars T₁
  have hro₁ : IsReadOnce (fun _ => none) T₁ := pruneReadOnce_isReadOnce T (fun _ => none)
  have hro' : IsReadOnce (fun _ => none) T' := pruneRedundant_isReadOnce vars T₁ (fun _ => none) hro₁
  have hirr' : IsIrredundant vars T' := pruneRedundant_isIrredundant vars T₁
  have hdep' : dtDepth T' ≤ dtDepth T :=
    (pruneRedundant_depth_le vars T₁).trans (pruneReadOnce_depth_le T (fun _ => none))
  have hval₁ : ∀ x : Assignment n, PartialConsistent (fun _ => none) x →
      F[(T₁.eval x).val].eval x = false := by
    intro x hx
    rw [cnf_get_congr F (pruneReadOnce_eval T (fun _ => none) x hx) x]
    exact hT x
  have hval' : ∀ x : Assignment n, PartialConsistent (fun _ => none) x →
      F[(T'.eval x).val].eval x = false :=
    pruneRedundant_valid_cnf F T₁ (fun _ => none) hro₁ hval₁
  -- The root leaf set `leafSet T'` is unsatisfiable, so `r_sat < (leafSet T').card`.
  have hroot_gt : r_exp / 2 < (leafSet T').card := by
    have hsat_gt : r_sat < (leafSet T').card := by
      by_contra hle
      obtain ⟨x, hx⟩ := hrsat (leafSet T') (Nat.le_of_not_lt hle)
      have hfal := hval' x (fun _ _ h => nomatch h)
      have hsat := hx (T'.eval x) (eval_mem_leafSet T' x)
      rw [hsat] at hfal; cases hfal
    omega
  obtain ⟨u, ρu, hrou, hirru, hrel, hcard, hlo, hhi⟩ :=
    exists_subtree_in_band vars r_exp hr2 T' (fun _ => none) hro' hirr' (fun _ _ => trivial) hroot_gt
  have hfixed_le : (Finset.univ.filter fun v : Fin n => ρu v ≠ none).card ≤ dtDepth T := by
    have h0 : (Finset.univ.filter fun v : Fin n => (none : Option Bool) ≠ none).card = 0 := by simp
    omega
  have hbd_sub : cnfClauseBoundary F (leafSet u) ⊆
      Finset.univ.filter fun v : Fin n => ρu v ≠ none := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    have hc1 : ((leafSet u).filter fun i => v ∈ clauseVars F[i.val]).card = 1 :=
      (Finset.mem_filter.mp hv).2
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hc1
    have hi₀_mem : i₀ ∈ (leafSet u).filter fun i => v ∈ clauseVars F[i.val] := by
      rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
    have hi₀_leaf : i₀ ∈ leafSet u := (Finset.mem_filter.mp hi₀_mem).1
    have hv_in : v ∈ clauseVars F[i₀.val] := (Finset.mem_filter.mp hi₀_mem).2
    obtain ⟨l, hl_mem, hl_var⟩ := List.mem_map.mp (List.mem_toFinset.mp hv_in)
    refine irredundant_boundary_already_fixed F v i₀ l hl_mem hl_var u ρu hrou hirru
      (fun x hx => by
        obtain ⟨hx0, hev⟩ := hrel x hx
        rw [cnf_get_congr F hev x]; exact hval' x hx0)
      hi₀_leaf (fun j hj hne hvin => ?_)
    have hmem : j ∈ (leafSet u).filter fun i => v ∈ clauseVars F[i.val] :=
      Finset.mem_filter.mpr ⟨hj, hvin⟩
    rw [hi₀_eq, Finset.mem_singleton] at hmem
    exact hne hmem
  have hbd_le : (cnfClauseBoundary F (leafSet u)).card ≤ dtDepth T :=
    (Finset.card_le_card hbd_sub).trans hfixed_le
  have hexp_u := hexp (leafSet u) hlo hhi
  calc ε_num * (r_exp / 2 + 1) ≤ ε_num * (leafSet u).card := Nat.mul_le_mul_left _ (by omega)
    _ ≤ ε_den * (cnfClauseBoundary F (leafSet u)).card := hexp_u
    _ ≤ ε_den * dtDepth T := Nat.mul_le_mul_left _ hbd_le

/-- **CDM '23 Section 4 (`searchCNF_pseudodet_cuberoot_lb`):**
Combining `searchCNF_detDT_ge_boundary_exp` with Theorem 3.2 yields the direct
`Ω((ε · r_exp)^{1/3})` pseudodeterministic lower bound for `SearchCNF(F)` without Nullstellensatz
or Huang's sensitivity theorem. -/
theorem searchCNF_pseudodet_cuberoot_lb {n r_sat r_exp ε_num ε_den q : Nat}
    (F : CNF n) (hunsat : F.Unsatisfiable)
    (hr2 : 2 ≤ r_exp) (hr_le : r_exp ≤ r_sat)
    (hrsat : ∀ S : Finset (Fin F.length), S.card ≤ r_sat →
      ∃ x : Assignment n, ∀ i ∈ S, F[i.val].eval x = true)
    (hexp : ∀ S : Finset (Fin F.length), r_exp / 2 < S.card → S.card ≤ r_exp →
      ε_num * S.card ≤ ε_den * (cnfClauseBoundary F S).card)
    (h : HasPseudodetSearchDT (cnfSearchRel F hunsat) (1 / 3) q) :
    ε_num * (r_exp / 2 + 1) ≤ ε_den * (54 * q ^ 3) := by
  obtain ⟨T, hdep, hsol⟩ :=
    totalSearch_detDT_le_54_pseudodet_cube
      (fun x => (cnfSearchRel F hunsat).total x trivial) h
  exact (searchCNF_detDT_ge_boundary_exp F hunsat hr2 hr_le hrsat hexp T hsol).trans
    (Nat.mul_le_mul_left ε_den hdep)

-- Unique-neighbor boundary of a row Finset `I` in an `𝔽₂` matrix `M`.
private def matRowBoundary {m n : Nat} (M : F2Matrix m n) (I : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => (I.filter fun i => M i j = true).card = 1

private theorem matRowBoundary_card_ge {m n r c : Nat} (M : F2Matrix m n)
    (hexp : IsBoundaryExpander M r c) (I : Finset (Fin m)) (hIr : I.card ≤ r) :
    c * I.card ≤ (matRowBoundary M I).card := by
  have h1 := hexp I.toList (Finset.nodup_toList I) (by rw [Finset.length_toList]; exact hIr)
  rw [Finset.length_toList] at h1
  have heq : (uniqueNeighbors M I.toList).toFinset = matRowBoundary M I := by
    ext j
    simp only [List.mem_toFinset, mem_uniqueNeighbors_iff, matRowBoundary, Finset.mem_filter,
      Finset.mem_univ, true_and]
    dsimp only [colDegIn]
    have hnd : (I.toList.filter fun i => M i j).Nodup := (Finset.nodup_toList I).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    suffices hset : (I.toList.filter fun i => M i j).toFinset = (I.filter fun i => M i j = true) by
      rw [hset]
    ext i
    simp
  rw [← List.toFinset_card_of_nodup (uniqueNeighbors_nodup M I.toList), heq] at h1
  exact h1

-- Every unique neighbor of `I₁ ∪ I₂` is a unique neighbor of `I₁` or of `I₂`.
private theorem matRowBoundary_union_subset {m n : Nat} (M : F2Matrix m n)
    (I₁ I₂ : Finset (Fin m)) :
    matRowBoundary M (I₁ ∪ I₂) ⊆ matRowBoundary M I₁ ∪ matRowBoundary M I₂ := by
  intro j hj
  have hc1 : ((I₁ ∪ I₂).filter fun i => M i j = true).card = 1 := (Finset.mem_filter.mp hj).2
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hc1
  have hi₀_mem : i₀ ∈ (I₁ ∪ I₂).filter fun i => M i j = true := by
    rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
  have hMi₀ : M i₀ j = true := (Finset.mem_filter.mp hi₀_mem).2
  rcases Finset.mem_union.mp (Finset.mem_filter.mp hi₀_mem).1 with h1 | h2
  · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩)
    have hsing : (I₁.filter fun i => M i j = true) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hi1, hMi⟩
        have hm : i ∈ (I₁ ∪ I₂).filter fun k => M k j = true :=
          Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hi1, hMi⟩
        rw [hi₀_eq, Finset.mem_singleton] at hm
        exact hm
      · rintro rfl; exact ⟨h1, hMi₀⟩
    rw [hsing, Finset.card_singleton]
  · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩)
    have hsing : (I₂.filter fun i => M i j = true) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hi2, hMi⟩
        have hm : i ∈ (I₁ ∪ I₂).filter fun k => M k j = true :=
          Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hi2, hMi⟩
        rw [hi₀_eq, Finset.mem_singleton] at hm
        exact hm
      · rintro rfl; exact ⟨h2, hMi₀⟩
    rw [hsing, Finset.card_singleton]

-- Peeling extension lemma: if `I` is maximal with `|I| ≤ r/2` and `∂₁(I) ⊆ Q` (`|Q| < r`),
-- then any assignment `x` satisfying `I` extends (leaving `Q` fixed) to satisfy `I ∪ J₀`
-- for every `J₀` disjoint from `I` with `|I ∪ J₀| ≤ r`.
private theorem boundary_peel_extend {m n r : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hexp : IsBoundaryExpander M r 2)
    (Q : Finset (Fin n)) (hQr : Q.card < r)
    (I : Finset (Fin m)) (hI_sub : matRowBoundary M I ⊆ Q)
    (hI_max : ∀ I' : Finset (Fin m), I'.card ≤ r / 2 → matRowBoundary M I' ⊆ Q → I'.card ≤ I.card)
    (x : Assignment n) (hx : ∀ i ∈ I, f2Dot (M i) x = b i) :
    ∀ J : Finset (Fin m), Disjoint I J → (I ∪ J).card ≤ r →
      ∃ x' : Assignment n,
        (∀ u ∈ Q, x' u = x u) ∧ ∀ i ∈ I ∪ J, f2Dot (M i) x' = b i := by
  intro J
  induction hk : J.card generalizing J with
  | zero =>
      intro _ _
      have hJ0 : J = ∅ := Finset.card_eq_zero.mp hk
      subst hJ0
      exact ⟨x, fun _ _ => rfl, by simpa using hx⟩
  | succ k ih =>
      intro hdisj hcard
      have hnot_sub : ¬ (matRowBoundary M (I ∪ J) ⊆ Q) := by
        intro hsub
        have h2 := matRowBoundary_card_ge M hexp (I ∪ J) hcard
        have hleQ := Finset.card_le_card hsub
        have hhalf : (I ∪ J).card ≤ r / 2 := by omega
        have hleI := hI_max (I ∪ J) hhalf hsub
        rw [Finset.card_union_of_disjoint hdisj] at hleI
        omega
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨u, hu_bd, hu_notQ⟩ := hnot_sub
      have hc1 : ((I ∪ J).filter fun i => M i u = true).card = 1 := (Finset.mem_filter.mp hu_bd).2
      obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hc1
      have hi₀_mem : i₀ ∈ (I ∪ J).filter fun i => M i u = true := by
        rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
      have hMi₀ : M i₀ u = true := (Finset.mem_filter.mp hi₀_mem).2
      have hother : ∀ i ∈ I ∪ J, i ≠ i₀ → M i u = false := by
        intro i hi hne
        cases hM : M i u with
        | false => rfl
        | true =>
            have hm : i ∈ (I ∪ J).filter fun k => M k u = true := Finset.mem_filter.mpr ⟨hi, hM⟩
            rw [hi₀_eq, Finset.mem_singleton] at hm
            exact absurd hm hne
      have hi₀J : i₀ ∈ J := by
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hi₀_mem).1 with hiI | hiJ
        · exfalso
          have huI : u ∈ matRowBoundary M I := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
            have hsing : (I.filter fun i => M i u = true) = {i₀} := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hi, hM⟩
                by_contra hne
                rw [hother i (Finset.mem_union_left _ hi) hne] at hM; cases hM
              · rintro rfl; exact ⟨hiI, hMi₀⟩
            rw [hsing, Finset.card_singleton]
          exact hu_notQ (hI_sub huI)
        · exact hiJ
      obtain ⟨x₁, hx₁Q, hx₁_sat⟩ := ih (J.erase i₀)
        (by have := Finset.card_erase_add_one hi₀J; omega)
        (hdisj.mono_right (Finset.erase_subset i₀ J))
        ((Finset.card_le_card (Finset.union_subset_union_right (Finset.erase_subset i₀ J))).trans hcard)
      by_cases hsat₀ : f2Dot (M i₀) x₁ = b i₀
      · refine ⟨x₁, hx₁Q, fun i hi => ?_⟩
        by_cases hii₀ : i = i₀
        · rwa [hii₀]
        · refine hx₁_sat i ?_
          rcases Finset.mem_union.mp hi with hiI | hiJ
          · exact Finset.mem_union_left _ hiI
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hii₀, hiJ⟩)
      · let x₂ := flipBlock x₁ {u}
        have hx₂_eq_flip : x₂ = PNP.SpectralSensitivityAdv1EquivCore.flipBit x₁ u := by
          funext w
          dsimp only [x₂, flipBlock, PNP.SpectralSensitivityAdv1EquivCore.flipBit]
          by_cases hwu : w = u <;> simp [hwu]
        refine ⟨x₂, fun w hw => ?_, fun i hi => ?_⟩
        · have hwu : w ≠ u := fun h => hu_notQ (h ▸ hw)
          dsimp only [x₂]
          rw [flipBlock_of_not_mem (by simp [hwu])]
          exact hx₁Q w hw
        · rw [hx₂_eq_flip, PNP.GIP21ExpanderXORAndColoringCore.f2Dot_flipBit M i x₁ u]
          by_cases hii₀ : i = i₀
          · subst hii₀
            rw [hMi₀]
            cases hd : f2Dot (M i) x₁ <;> cases hb : b i <;> simp_all
          · rw [hother i hi hii₀, Bool.xor_false]
            refine hx₁_sat i ?_
            rcases Finset.mem_union.mp hi with hiI | hiJ
            · exact Finset.mem_union_left _ hiI
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hii₀, hiJ⟩)

/-- **Direct Proof-Complexity-Free Boundary-Expander `SearchXOR` Lower Bound
(`xorSearch_detDT_ge_boundary_exp`):**
For every unsatisfiable `(r, 2)`-boundary-expanding `𝔽₂`-linear system `M · x = b`, every
deterministic decision tree solving `xorSearchRel M b hunsat` has depth at least `r` (and hence
every `q`-query pseudodeterministic solver satisfies `r ≤ 54 * q ^ 3`). -/
theorem xorSearch_detDT_ge_boundary_exp {m n r : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hunsat : ∀ x : Assignment n, f2MatVec M x ≠ b)
    (hexp : IsBoundaryExpander M r 2)
    (T : QueryDT n (Fin m)) (hT : dtSolvesRel T (xorSearchRel M b hunsat).Rel) :
    r ≤ dtDepth T := by
  classical
  by_contra hlt
  have hd_lt : dtDepth T < r := Nat.lt_of_not_le hlt
  -- Maximal closed row-set closure operator `Cl(Q)` for `Q.card < r`.
  have hwalk : ∀ (t : QueryDT n (Fin m)) (Q : Finset (Fin n)) (I : Finset (Fin m))
      (x : Assignment n),
      Q.card + dtDepth t < r →
      I.card ≤ r / 2 →
      matRowBoundary M I ⊆ Q →
      (∀ I' : Finset (Fin m), I'.card ≤ r / 2 → matRowBoundary M I' ⊆ Q → I'.card ≤ I.card) →
      (∀ i ∈ I, f2Dot (M i) x = b i) →
      (∀ y : Assignment n, (∀ u ∈ Q, y u = x u) → f2Dot (M (t.eval y)) y ≠ b (t.eval y)) →
      False := by
    intro t
    induction t with
    | leaf i₀ =>
        intro Q I x hQr hIr hIsub hImax hx hvalid
        by_cases hi₀ : i₀ ∈ I
        · exact hvalid x (fun _ _ => rfl) (hx i₀ hi₀)
        · have hdisj : Disjoint I {i₀} := Finset.disjoint_singleton_right.mpr hi₀
          have hcard : (I ∪ {i₀}).card ≤ r := by
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
            omega
          obtain ⟨x', hx'Q, hx'sat⟩ :=
            boundary_peel_extend M b hexp Q (by omega) I hIsub hImax x hx {i₀} hdisj hcard
          exact hvalid x' hx'Q (hx'sat i₀ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
    | branch v k ih =>
        intro Q I x hQr hIr hIsub hImax hx hvalid
        let Q' := insert v Q
        have hQ'_card : Q'.card ≤ Q.card + 1 := Finset.card_insert_le v Q
        have hQ'_lt : Q'.card < r := by dsimp only [dtDepth] at hQr; omega
        -- Find maximal `I'` with `|I'| ≤ r / 2` and `∂₁(I') ⊆ Q'`.
        let P : Nat → Prop := fun s =>
          ∃ I' : Finset (Fin m), I'.card = s ∧ matRowBoundary M I' ⊆ Q'
        let sMax := Nat.findGreatest P (r / 2)
        have hP0 : P 0 := ⟨∅, rfl, by
          intro j hj; simp [matRowBoundary] at hj⟩
        have hsMax : P sMax := by
          by_cases h0 : sMax = 0
          · rw [h0]; exact hP0
          · exact Nat.findGreatest_of_ne_zero rfl h0
        obtain ⟨I', hI'_card, hI'_sub⟩ := hsMax
        have hI'_le : I'.card ≤ r / 2 := by rw [hI'_card]; exact Nat.findGreatest_le (r / 2)
        have hI'_max : ∀ J : Finset (Fin m), J.card ≤ r / 2 → matRowBoundary M J ⊆ Q' →
            J.card ≤ I'.card := by
          intro J hJr hJsub
          rw [hI'_card]
          exact Nat.le_findGreatest hJr ⟨J, rfl, hJsub⟩
        -- Show `I ⊆ I'` by union maximality: `|I ∪ I'| ≤ r`, `∂₁(I ∪ I') ⊆ Q'`, so `|I ∪ I'| ≤ r/2`.
        have hI_sub_I' : I ⊆ I' := by
          have hunion_r : (I ∪ I').card ≤ r := by
            have := Finset.card_union_le I I'
            omega
          have hunion_bd : matRowBoundary M (I ∪ I') ⊆ Q' :=
            (matRowBoundary_union_subset M I I').trans
              (Finset.union_subset (hIsub.trans (Finset.subset_insert v Q)) hI'_sub)
          have h2 := matRowBoundary_card_ge M hexp (I ∪ I') hunion_r
          have hleQ' := Finset.card_le_card hunion_bd
          have hunion_half : (I ∪ I').card ≤ r / 2 := by omega
          have hle_card := hI'_max (I ∪ I') hunion_half hunion_bd
          have hsub_eq : I' = I ∪ I' :=
            Finset.eq_of_subset_of_card_le Finset.subset_union_right hle_card
          rw [hsub_eq]
          exact Finset.subset_union_left
        let J := I' \ I
        have hdisj : Disjoint I J := Finset.disjoint_sdiff
        have hunion_eq : I ∪ J = I' := Finset.union_sdiff_of_subset hI_sub_I'
        obtain ⟨x', hx'Q, hx'sat⟩ :=
          boundary_peel_extend M b hexp Q (by dsimp only [dtDepth] at hQr; omega) I hIsub hImax
            x hx J hdisj (by rw [hunion_eq]; omega)
        rw [hunion_eq] at hx'sat
        refine ih (x' v) Q' I' x' ?_ hI'_le hI'_sub hI'_max hx'sat ?_
        · dsimp only [dtDepth] at hQr
          cases x' v <;> omega
        · intro y hy
          have hyv : y v = x' v := hy v (Finset.mem_insert_self v Q)
          have hyQ : ∀ u ∈ Q, y u = x u := fun u hu =>
            (hy u (Finset.mem_insert_of_mem hu)).trans (hx'Q u hu)
          have h := hvalid y hyQ
          dsimp only [PNP.QueryTFNP.QueryDT.eval] at h
          rwa [hyv] at h
  -- Initial state: `Q = ∅`, `I = ∅` (any `I'` with `|I'| ≤ r/2` and `∂₁(I') ⊆ ∅` must be `∅`).
  refine hwalk T ∅ ∅ (fun _ => false) (by simpa using hd_lt) (Nat.zero_le _)
    (by intro j hj; simp [matRowBoundary] at hj)
    (fun I' hI'r hI'sub => by
      have h2 := matRowBoundary_card_ge M hexp I' (by omega)
      have h0 : (matRowBoundary M I').card = 0 :=
        Finset.card_eq_zero.mpr (Finset.subset_empty.mp hI'sub)
      omega)
    (fun _ h => nomatch h)
    (fun y _ => hT y)

/-- **ABSRW Explicit Boundary-Expander `SearchXOR` Lower Bound:**
For every `n ≥ 604` and any right-hand side `b` making `explicitExpanderMat n · x = b`
unsatisfiable, `D^{dt}(xorSearchRel) ≥ n / 604` and every `q`-query pseudodeterministic solver
satisfies `n / 604 ≤ 54 * q ^ 3`. -/
theorem absrw_explicitExpander_xorSearch_lb {n : Nat} (hn : 604 ≤ n)
    (b : Fin (2 * n) → Bool)
    (hunsat : ∀ x : Assignment n, f2MatVec (explicitExpanderMat n) x ≠ b) :
    (∀ T : QueryDT n (Fin (2 * n)),
      dtSolvesRel T (xorSearchRel (explicitExpanderMat n) b hunsat).Rel →
        n / 604 ≤ dtDepth T) ∧
    (∀ q : Nat, HasPseudodetSearchDT (xorSearchRel (explicitExpanderMat n) b hunsat) (1 / 3) q →
      n / 604 ≤ 54 * q ^ 3) := by
  have hexp := explicitExpanderMat_boundary_expander n (by omega)
  refine ⟨fun T hT => xorSearch_detDT_ge_boundary_exp _ b hunsat hexp T hT, fun q hps => ?_⟩
  obtain ⟨T, hdep, hsol⟩ :=
    totalSearch_detDT_le_54_pseudodet_cube
      (fun x => (xorSearchRel _ b hunsat).total x trivial) hps
  exact (xorSearch_detDT_ge_boundary_exp _ b hunsat hexp T hsol).trans hdep

/-- **Unconditional `CDM '23` `O(1)` vs `Ω(n^{1/3})` `TFNP^{dt}` Separation on `GIP '21` Expander
`k`-XOR (`gip21_expander_xorSearch_cdm23_separation`):**
Plugs `GIP21ExpanderXORAndColoringCore.exists_gip21_expander_xor` directly into
`xorSearch_detDT_ge_boundary_exp` and Theorem 3.2: for every `n ≥ 23000`, there exists a
`12`-sparse unsatisfiable `𝔽₂`-XOR system `(M, b)` with `R_{1/3}^{dt}(S) ≤ 60`,
`D^{dt}(S) ≥ n / 23000`, and `n / 23000 ≤ 54 * q ^ 3` (`psD_{1/3}^{dt}(S) = Ω(n^{1/3})`), proved
entirely without Nullstellensatz or Huang's sensitivity theorem. -/
theorem gip21_expander_xorSearch_cdm23_separation {n : Nat} (hn : 23000 ≤ n) :
    ∃ (M : F2Matrix (6 * n) n) (b : Fin (6 * n) → Bool)
      (hunsat : ∀ x : Assignment n, f2MatVec M x ≠ b),
      HasBoundedRowWeight M 12 ∧
      IsBoundaryExpander M (n / 23000) 2 ∧
      HasRandSearchDT (xorSearchRel M b hunsat) (1 / 3) 60 ∧
      (∀ T : QueryDT n (Fin (6 * n)),
        dtSolvesRel T (xorSearchRel M b hunsat).Rel → n / 23000 ≤ dtDepth T) ∧
      (∀ q : Nat, HasPseudodetSearchDT (xorSearchRel M b hunsat) (1 / 3) q →
        n / 23000 ≤ 54 * q ^ 3) := by
  obtain ⟨M, b, hwt, _, _, hb2, hfrac, hunsat⟩ := exists_gip21_expander_xor (n := n) (by omega)
  have hfrac4 : ∀ x : Assignment n, 6 * n < 4 * falsifiedRowsCount M b x := by
    intro x; have := hfrac x; omega
  obtain ⟨_, _, hrand3⟩ := xor_t5_rand_ub (by omega) M b hwt hfrac4 hunsat
  refine ⟨M, b, hunsat, hwt, hb2, hrand3,
    fun T hT => xorSearch_detDT_ge_boundary_exp M b hunsat hb2 T hT, fun q hps => ?_⟩
  obtain ⟨T, hdep, hsol⟩ :=
    totalSearch_detDT_le_54_pseudodet_cube
      (fun x => (xorSearchRel M b hunsat).total x trivial) hps
  exact (xorSearch_detDT_ge_boundary_exp M b hunsat hb2 T hsol).trans hdep

end BoundarySearch

/-! ## Section 3: `AND`-Decision Trees & `ApproxHamWt` Separation (Theorems 6.1 & 6.3, `[CDM23-E4]`) -/

section AndDecisionTrees

/-- Conjunction query `⋀_{i ∈ S} x_i` over `Assignment n`. -/
def evalAnd {n : Nat} (S : Finset (Fin n)) (x : Assignment n) : Bool :=
  decide (∀ i ∈ S, x i = true)

/-- Syntactic deterministic `AND`-decision tree (`AndDT n α`): each internal node queries the
conjunction `⋀_{i ∈ S} x_i` of an arbitrary subset `S ⊆ Fin n`. -/
inductive AndDT (n : Nat) (α : Type) where
  | leaf (out : α)
  | branch (S : Finset (Fin n)) (k : Bool → AndDT n α)

/-- Evaluate an `AndDT n α` on assignment `x`. -/
def AndDT.eval {n : Nat} {α : Type} : AndDT n α → Assignment n → α
  | .leaf out, _ => out
  | .branch S k, x => (k (evalAnd S x)).eval x

/-- Worst-case query depth of `T : AndDT n α`. -/
def AndDT.depth {n : Nat} {α : Type} : AndDT n α → Nat
  | .leaf _ => 0
  | .branch _ k => max (k false).depth (k true).depth + 1

/-- Leaf count of `T : AndDT n α`. -/
def AndDT.leaves {n : Nat} {α : Type} : AndDT n α → Nat
  | .leaf _ => 1
  | .branch _ k => (k false).leaves + (k true).leaves

/-- Leaf relabelling on `AndDT`. -/
def AndDT.mapLeaf {n : Nat} {α β : Type} (g : α → β) : AndDT n α → AndDT n β
  | .leaf a => .leaf (g a)
  | .branch S k => .branch S fun b => (k b).mapLeaf g

/-- Sequential composition on `AndDT`. -/
def AndDT.bind {n : Nat} {α β : Type} : AndDT n α → (α → AndDT n β) → AndDT n β
  | .leaf a, f => f a
  | .branch S k, f => .branch S fun b => (k b).bind f

/-- `AndDT` leaf bound `T.leaves ≤ 2 ^ T.depth`. -/
theorem AndDT.leaves_le_two_pow_depth {n : Nat} {α : Type} :
    ∀ T : AndDT n α, T.leaves ≤ 2 ^ T.depth
  | .leaf _ => Nat.le_refl 1
  | .branch _ k => by
      have h0 := (k false).leaves_le_two_pow_depth
      have h1 := (k true).leaves_le_two_pow_depth
      have p0 : 2 ^ (k false).depth ≤ 2 ^ max (k false).depth (k true).depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have p1 : 2 ^ (k true).depth ≤ 2 ^ max (k false).depth (k true).depth :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      dsimp only [AndDT.leaves, AndDT.depth]
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- Concrete `QueryModel n` instance for `AND`-decision trees `AndDT n`. -/
def andDTModel (n : Nat) : QueryModel n where
  Tree := AndDT n
  eval := AndDT.eval
  depth := AndDT.depth
  leaves := AndDT.leaves
  leaf := AndDT.leaf
  mapLeaf := AndDT.mapLeaf
  bind := AndDT.bind
  eval_leaf := fun _ _ => rfl
  depth_leaf := fun _ => rfl
  leaves_leaf := fun _ => rfl
  eval_mapLeaf := fun g t x => by
    induction t with
    | leaf _ => rfl
    | branch S k ih => exact ih (evalAnd S x)
  depth_mapLeaf := fun g t => by
    induction t with
    | leaf _ => exact Nat.le_refl 0
    | branch S k ih => dsimp only [AndDT.mapLeaf, AndDT.depth]; have h0 := ih false; have h1 := ih true; omega
  leaves_mapLeaf := fun g t => by
    induction t with
    | leaf _ => exact Nat.le_refl 1
    | branch S k ih => dsimp only [AndDT.mapLeaf, AndDT.leaves]; exact Nat.add_le_add (ih false) (ih true)
  eval_bind := fun t f x => by
    induction t with
    | leaf _ => rfl
    | branch S k ih => exact ih (evalAnd S x)
  depth_bind := fun t f _ hf => by
    induction t with
    | leaf a => simp only [AndDT.bind, AndDT.depth, Nat.zero_add]; exact hf a
    | branch S k ih => dsimp only [AndDT.bind, AndDT.depth]; have h0 := ih false; have h1 := ih true; omega
  leaves_bind := fun t f _ hf => by
    induction t with
    | leaf a => simp only [AndDT.bind, AndDT.leaves, Nat.one_mul]; exact hf a
    | branch S k ih => simp only [AndDT.bind, AndDT.leaves, Nat.add_mul]; exact Nat.add_le_add (ih false) (ih true)
  leaves_le_two_pow_depth := AndDT.leaves_le_two_pow_depth
  range_card_le_leaves := fun t => by
    induction t with
    | leaf a =>
        have hsub : (Finset.univ.image fun x : Assignment n => (AndDT.leaf a).eval x) ⊆ {a} := by
          intro y hy; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy; exact Finset.mem_singleton_self a
        exact (Finset.card_le_card hsub).trans (by simp [AndDT.leaves])
    | branch S k ih =>
        have hsub : (Finset.univ.image fun x : Assignment n => (AndDT.branch S k).eval x) ⊆
            (Finset.univ.image fun x : Assignment n => (k false).eval x) ∪
            (Finset.univ.image fun x : Assignment n => (k true).eval x) := by
          intro y hy
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
          cases hb : evalAnd S x
          · exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, by dsimp only [AndDT.eval]; rw [hb]⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, by dsimp only [AndDT.eval]; rw [hb]⟩)
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (ih false) (ih true)))

/-- Embed a standard `QueryDT n α` into `AndDT n α` via singleton conjunctions `{v}`. -/
def queryDTToAndDT {n : Nat} {α : Type} : QueryDT n α → AndDT n α
  | .leaf a => .leaf a
  | .branch v k => .branch {v} fun b => queryDTToAndDT (k b)

/-- `queryDTToAndDT` preserves evaluation identically. -/
theorem queryDTToAndDT_eval {n : Nat} {α : Type} (t : QueryDT n α) (x : Assignment n) :
    (queryDTToAndDT t).eval x = t.eval x := by
  induction t with
  | leaf _ => rfl
  | branch v k ih =>
      dsimp only [queryDTToAndDT, AndDT.eval, PNP.QueryTFNP.QueryDT.eval, evalAnd]
      have h : decide (∀ i ∈ ({v} : Finset (Fin n)), x i = true) = x v := by
        cases hxv : x v <;> simp [hxv]
      rw [h]
      exact ih (x v)

/-- `queryDTToAndDT` preserves depth identically. -/
theorem queryDTToAndDT_depth {n : Nat} {α : Type} (t : QueryDT n α) :
    (queryDTToAndDT t).depth = dtDepth t := by
  induction t with
  | leaf _ => rfl
  | branch v k ih => simp [queryDTToAndDT, AndDT.depth, dtDepth, ih false, ih true]

/-- Randomized `AND`-decision tree over `n` bits outputting `α`. -/
abbrev RandAndDT (n : Nat) (α : Type) := FinDist (AndDT n α)

/-- Worst-case randomized `AND`-DT complexity predicate `R_ε^{∧-dt}(f) ≤ d`. -/
def HasRandAndDTDepth {n : Nat} {α : Type} (f : Assignment n → α) (ε : ℝ) (d : Nat) : Prop := by
  classical
  exact ∃ T : RandAndDT n α,
    (∀ e ∈ T.entries, e.2.depth ≤ d) ∧
    ∀ x : Assignment n, T.expect (fun t => if t.eval x = f x then 0 else 1) ≤ ε

/-- Worst-case randomized `AND`-DT complexity predicate `R_ε^{∧-dt}(Rel) ≤ d` for search relations. -/
def HasRandRelAndDTDepth {n : Nat} {α : Type} (Rel : Assignment n → α → Prop)
    (ε : ℝ) (d : Nat) : Prop := by
  classical
  exact ∃ T : RandAndDT n α,
    (∀ e ∈ T.entries, e.2.depth ≤ d) ∧
    ∀ x : Assignment n, T.expect (fun t => if Rel x (t.eval x) then 0 else 1) ≤ ε

/-- Pseudodeterministic `AND`-DT complexity predicate `psD_ε^{∧-dt}(Rel) ≤ d`. -/
def HasPseudodetAndDTDepth {n : Nat} {α : Type} (Rel : Assignment n → α → Prop)
    (ε : ℝ) (d : Nat) : Prop :=
  ∃ f : Assignment n → α, Solves Rel f ∧ HasRandAndDTDepth f ε d

/-- Standard randomized decision trees embed directly into randomized `AND`-decision trees. -/
theorem hasRandRelDTDepth_to_andDT {n d : Nat} {α : Type} {Rel : Assignment n → α → Prop}
    {ε : ℝ} (h : HasRandRelDTDepth Rel ε d) : HasRandRelAndDTDepth Rel ε d := by
  classical
  obtain ⟨T, hdep, herr⟩ := h
  refine ⟨T.map queryDTToAndDT, ?_, ?_⟩
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    rw [queryDTToAndDT_depth]
    exact (T.dtDepth_le_depth e₀ he₀).trans hdep
  · intro x
    rw [FinDist.expect_map]
    have heq : T.expect (fun t => if Rel x ((queryDTToAndDT t).eval x) then (0 : ℝ) else 1) =
        T.relErrProb Rel x :=
      T.expect_congr fun e _ => by rw [queryDTToAndDT_eval]
    rw [heq]
    exact herr x

-- Zero-fixing adversary for `AndDT`: given `k` disjoint `0`-blocks `B` at `a`, walking `T` fixes
-- at most `T.depth` blocks while landing on a leaf `L` shared by `a` and all unfixed `a^{B_r}`.
private theorem andDT_zero_fixing_adversary {n k : Nat} {Out : Type}
    (a : Assignment n) (B : Fin k → Finset (Fin n)) (hdisj : BlocksDisjoint B)
    (hzero : ∀ r : Fin k, ∀ u ∈ B r, a u = false) :
    ∀ (t : AndDT n Out) (Fixed : Finset (Fin k)),
      ∃ (Fixed' : Finset (Fin k)) (L : Out),
        Fixed ⊆ Fixed' ∧ Fixed'.card ≤ Fixed.card + t.depth ∧
        t.eval a = L ∧ ∀ r : Fin k, r ∉ Fixed' → t.eval (flipBlock a (B r)) = L
  | .leaf L, Fixed => ⟨Fixed, L, Finset.Subset.rfl, by simp [AndDT.depth], rfl, fun _ _ => rfl⟩
  | .branch S cont, Fixed => by
      classical
      by_cases hhit : ∃ r : Fin k, r ∉ Fixed ∧ ∃ u ∈ S, u ∈ B r
      · -- Case 1: `S` meets some unfixed `0`-block `r₀`; add `r₀` to `Fixed` and reply `false`.
        obtain ⟨r₀, hr₀_not, u₀, hu₀S, hu₀B⟩ := hhit
        obtain ⟨Fixed', L, hsub, hcard, hev_a, hev_unfix⟩ :=
          andDT_zero_fixing_adversary a B hdisj hzero (cont false) (insert r₀ Fixed)
        have ha_eval : evalAnd S a = false := by
          dsimp only [evalAnd]
          rw [decide_eq_false_iff_not]
          intro hall
          have h1 := hall u₀ hu₀S
          rw [hzero r₀ u₀ hu₀B] at h1; cases h1
        refine ⟨Fixed', L, (Finset.subset_insert r₀ Fixed).trans hsub, ?_, ?_, ?_⟩
        · have hc_ins := Finset.card_insert_le r₀ Fixed
          dsimp only [AndDT.depth]
          omega
        · dsimp only [AndDT.eval]; rw [ha_eval]; exact hev_a
        · intro r hr_not
          have hr_ne : r ≠ r₀ := fun heq => hr_not (hsub (heq ▸ Finset.mem_insert_self r₀ Fixed))
          have hu₀_notBr : u₀ ∉ B r := Finset.disjoint_left.mp (hdisj r₀ r (Ne.symm hr_ne)) hu₀B
          have hxr_eval : evalAnd S (flipBlock a (B r)) = false := by
            dsimp only [evalAnd]
            rw [decide_eq_false_iff_not]
            intro hall
            have h1 := hall u₀ hu₀S
            rw [flipBlock_of_not_mem hu₀_notBr, hzero r₀ u₀ hu₀B] at h1
            cases h1
          dsimp only [AndDT.eval]; rw [hxr_eval]
          exact hev_unfix r hr_not
      · -- Case 2: `S` meets NO unfixed block; `evalAnd S` is identical on `a` and all unfixed `a^{B_r}`.
        push Not at hhit
        set ans := evalAnd S a
        obtain ⟨Fixed', L, hsub, hcard, hev_a, hev_unfix⟩ :=
          andDT_zero_fixing_adversary a B hdisj hzero (cont ans) Fixed
        refine ⟨Fixed', L, hsub, ?_, ?_, ?_⟩
        · rcases Bool.eq_false_or_eq_true ans with hans | hans
          · rw [hans] at hcard; dsimp only [AndDT.depth]; omega
          · rw [hans] at hcard; dsimp only [AndDT.depth]; omega
        · exact hev_a
        · intro r hr_not
          have hr_not_F : r ∉ Fixed := fun hm => hr_not (hsub hm)
          have heq_and : evalAnd S (flipBlock a (B r)) = ans := by
            dsimp only [ans, evalAnd]
            refine decide_eq_decide.mpr ⟨fun h u huS => ?_, fun h u huS => ?_⟩
            · have hu_not : u ∉ B r := hhit r hr_not_F u huS
              simpa [flipBlock_of_not_mem hu_not] using h u huS
            · have hu_not : u ∉ B r := hhit r hr_not_F u huS
              rw [flipBlock_of_not_mem hu_not]
              exact h u huS
          dsimp only [AndDT.eval]; rw [heq_and]
          exact hev_unfix r hr_not

/-- **CDM '23 Theorem 6.1 (`andDT_rand_ge_bs0_div_three`):**
For every multi-output function `f : Assignment n → Out`, `HasRandAndDTDepth f (1 / 3) d` implies
`bs₀(f) ≤ 3 * d` (using the exact `[CDM23-E1]` Yao margin and zero-fixing adversary). -/
theorem andDT_rand_ge_bs0_div_three {n d : Nat} {Out : Type} {f : Assignment n → Out}
    (h : HasRandAndDTDepth f (1 / 3) d) : polarBs f false ≤ 3 * d := by
  classical
  obtain ⟨T, hdep, herr⟩ := h
  obtain ⟨a, ha⟩ := exists_polarBsAt_eq_polarBs f false
  rw [← ha]
  set k := polarBsAt f false a
  obtain ⟨B, hdisj, hpol⟩ := hasPolarSensBlocks_polarBsAt f false a
  by_contra hlt
  have h3d : 3 * d < k := Nat.lt_of_not_le hlt
  have hk1 : 1 ≤ k := by omega
  have hne : ∀ i, (B i).Nonempty := fun i => (hpol i).nonempty
  let μ := yaoBlockDist hk1 a B hdisj hne
  obtain ⟨t, ⟨e, he_mem, rfl⟩, hdist⟩ :=
    yao_easy_on_dom T (fun _ => True) μ (fun _ _ => trivial)
      (fun t x => if t.eval x = f x then (0 : ℝ) else 1) (1 / 3) (fun x _ => herr x)
  have ht_dep : e.2.depth ≤ d := hdep e he_mem
  obtain ⟨Fixed, L, _, hF_card, hev_a, hev_unfix⟩ :=
    andDT_zero_fixing_adversary a B hdisj (fun r => (hpol r).1) e.2 ∅
  simp only [Finset.card_empty, Nat.zero_add] at hF_card
  let miss : Finset (Fin k) := Finset.univ \ Fixed
  have hmiss_card : k - d ≤ miss.card := by
    have h1 : miss.card = k - Fixed.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have hpts_ne_a : ∀ i : Fin k, flipBlock a (B i) ≠ a := by
    intro i heq
    obtain ⟨u, hu⟩ := hne i
    have hu_eq := congrFun heq u
    simp only [flipBlock, hu, ↓reduceIte] at hu_eq
    cases hau : a u <;> rw [hau] at hu_eq <;> cases hu_eq
  have hpts_inj : Function.Injective (fun i : Fin k => flipBlock a (B i)) := by
    intro i j hij
    by_contra hne_ij
    obtain ⟨u, hu⟩ := hne i
    have hu_not : u ∉ B j := Finset.disjoint_left.mp (hdisj i j hne_ij) hu
    have hu_eq := congrFun hij u
    simp only [flipBlock, hu, hu_not, ↓reduceIte] at hu_eq
    cases hau : a u <;> rw [hau] at hu_eq <;> cases hu_eq
  by_cases ha_eq : L = f a
  · let imgMiss : Finset (Assignment n) := miss.image (fun i => flipBlock a (B i))
    have hge_sum : ∑ x ∈ imgMiss, μ.prob x * (if e.2.eval x = f x then (0 : ℝ) else 1) ≤
        μ.expect (fun x => if e.2.eval x = f x then (0 : ℝ) else 1) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => ?_
      refine mul_nonneg (μ.nonneg x) ?_
      split_ifs <;> norm_num
    have heval_img : ∑ x ∈ imgMiss, μ.prob x * (if e.2.eval x = f x then (0 : ℝ) else 1) =
        (miss.card : ℝ) / (2 * (k : ℝ)) := by
      have hterm : ∀ x ∈ imgMiss,
          μ.prob x * (if e.2.eval x = f x then (0 : ℝ) else 1) = 1 / (2 * (k : ℝ)) := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        have hi_not : i ∉ Fixed := (Finset.mem_sdiff.mp hi).2
        have hne_f : e.2.eval (flipBlock a (B i)) ≠ f (flipBlock a (B i)) := by
          rw [hev_unfix i hi_not, ha_eq]
          exact (hpol i).2.symm
        have hmem_all : flipBlock a (B i) ∈ Finset.univ.image (fun j => flipBlock a (B j)) :=
          Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        have hprob : μ.prob (flipBlock a (B i)) = 1 / (2 * (k : ℝ)) := by
          dsimp only [μ, yaoBlockDist]; simp [hpts_ne_a i]
        simp [hne_f, hprob]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_image_of_injective _ hpts_inj, nsmul_eq_mul, mul_one_div]
    have hmargin := (cdm23_e1_exact_yao_margin h3d).2
    have hmono : ((k - d : Nat) : ℝ) / (2 * (k : ℝ)) ≤ (miss.card : ℝ) / (2 * (k : ℝ)) := by
      have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
      exact div_le_div_of_nonneg_right (by exact_mod_cast hmiss_card) (le_of_lt hk_pos)
    linarith
  · have hge_a : μ.prob a * (if e.2.eval a = f a then (0 : ℝ) else 1) ≤
        μ.expect (fun x => if e.2.eval x = f x then (0 : ℝ) else 1) :=
      Finset.single_le_sum
        (f := fun x => μ.prob x * (if e.2.eval x = f x then (0 : ℝ) else 1))
        (fun x _ => mul_nonneg (μ.nonneg x) (by split_ifs <;> norm_num)) (Finset.mem_univ a)
    have hpa : μ.prob a = 1 / 2 := by dsimp only [μ, yaoBlockDist]; simp
    rw [hev_a] at hge_a
    simp only [ha_eq, ↓reduceIte, mul_one, hpa] at hge_a
    linarith

/-- **CDM '23 Corollary 6.2 (`andDT_pseudodet_ge_min_bs0_div_three`):**
For every total search relation `Rel`, any `d`-query `1/3`-error pseudodeterministic `AND`-DT
solving `Rel` certifies a solver `f` with `bs₀(f) ≤ 3 * d`. -/
theorem andDT_pseudodet_ge_min_bs0_div_three {n d : Nat} {Out : Type}
    {Rel : Assignment n → Out → Prop} (h : HasPseudodetAndDTDepth Rel (1 / 3) d) :
    ∃ f : Assignment n → Out, Solves Rel f ∧ polarBs f false ≤ 3 * d := by
  obtain ⟨f, hf, hrand⟩ := h
  exact ⟨f, hf, andDT_rand_ge_bs0_div_three hrand⟩

/-- **`ApproxHamWt` Total Search Relation (CDM '23 Theorem 6.3):**
given `x : Assignment n`, output `v : Fin (n + 1)` with `|wt(x) - v| ≤ ⌊n / 10⌋`. -/
def approxHamWtRel (n : Nat) : Assignment n → Fin (n + 1) → Prop :=
  fun x v => hammingWt x ≤ v.val + n / 10 ∧ v.val ≤ hammingWt x + n / 10

/-- `ApproxHamWt` is total for every `n : Nat`. -/
theorem approxHamWt_total (n : Nat) : IsTotal (approxHamWtRel n) := fun x =>
  ⟨⟨hammingWt x, Nat.lt_succ_of_le (hammingWt_le x)⟩, by dsimp only [approxHamWtRel]; omega⟩

/-- Every total function `f` solving `ApproxHamWt` on `n ≥ 1` bits has monotone (`0`-)sensitivity
at least `n - 2 * (n / 10)` (hence `4 * n ≤ 5 * s₀(f)`). -/
theorem approxHamWt_s0_ge {n : Nat} {f : Assignment n → Fin (n + 1)}
    (hf : Solves (approxHamWtRel n) f) :
    n - 2 * (n / 10) ≤ polarSens f false ∧ 4 * n ≤ 5 * polarSens f false := by
  classical
  have h1 : n - 2 * (n / 10) ≤ polarSens f false := by
    by_contra hlt
    have hs_lt : polarSens f false < n - 2 * (n / 10) := Nat.lt_of_not_le hlt
    -- Inductively build `x_i` of Hamming weight `i` with `f x_i = f 0^n` up to `l = 2*(n/10) + 1`.
    have hchain : ∀ i : Nat, i ≤ 2 * (n / 10) + 1 →
        ∃ x : Assignment n, hammingWt x = i ∧ f x = f (vecZero n) := by
      intro i
      induction i with
      | zero =>
          intro _
          refine ⟨vecZero n, ?_, rfl⟩
          dsimp only [hammingWt, vecZero]
          simp
      | succ i ih =>
          intro hi_le
          obtain ⟨x, hx_wt, hx_eq⟩ := ih (by omega)
          let Z : Finset (Fin n) := Finset.univ.filter fun j : Fin n => x j = false
          have hZ_card : Z.card = n - i := by
            have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => x j = true) Z := by
              rw [Finset.disjoint_filter]; intro j _ h1 h2; rw [h1] at h2; cases h2
            have hunion : (Finset.univ.filter fun j : Fin n => x j = true) ∪ Z = Finset.univ := by
              ext j
              simp only [Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              cases x j <;> simp
            have hsum := Finset.card_union_of_disjoint hdisj
            rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
            dsimp only [hammingWt] at hx_wt
            omega
          let SensZ : Finset (Fin n) :=
            Finset.univ.filter fun j : Fin n => x j = false ∧ f (flipBlock x {j}) ≠ f x
          have hSensZ_le : SensZ.card ≤ polarSens f false := by
            have heq : SensZ.card = polarSensAt f false x := by
              dsimp only [SensZ, polarSensAt]
              congr 1; ext j; simp
            rw [heq]
            exact Finset.le_sup (f := polarSensAt f false) (Finset.mem_univ x)
          have hsub : SensZ ⊆ Z := fun j hj =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
          have hdiff_pos : 0 < (Z \ SensZ).card := by
            have hlt_sz : SensZ.card < Z.card := by omega
            have hsd : (Z \ SensZ).card = Z.card - SensZ.card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
            rw [hsd]
            exact Nat.sub_pos_of_lt hlt_sz
          obtain ⟨j, hj⟩ := Finset.card_pos.mp hdiff_pos
          have hjZ : x j = false := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
          have hj_notSens : f (flipBlock x {j}) = f x := by
            by_contra hne
            exact (Finset.mem_sdiff.mp hj).2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjZ, hne⟩)
          refine ⟨flipBlock x {j}, ?_, hj_notSens.trans hx_eq⟩
          dsimp only [hammingWt]
          have hflt : (Finset.univ.filter fun u : Fin n => flipBlock x {j} u = true) =
              insert j (Finset.univ.filter fun u : Fin n => x u = true) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases huj : u = j
            · subst huj; simp [flipBlock, hjZ]
            · simp [flipBlock, huj]
          have hj_not_in : j ∉ Finset.univ.filter fun u : Fin n => x u = true := by
            simp [hjZ]
          rw [hflt, Finset.card_insert_of_notMem hj_not_in]
          change hammingWt x + 1 = i + 1
          omega
    obtain ⟨xl, hxl_wt, hxl_eq⟩ := hchain (2 * (n / 10) + 1) le_rfl
    have h0 := hf (vecZero n)
    have hl := hf xl
    dsimp only [approxHamWtRel] at h0 hl
    have hwt0 : hammingWt (vecZero n) = 0 := by dsimp only [hammingWt, vecZero]; simp
    rw [hwt0] at h0
    rw [hxl_wt, hxl_eq] at hl
    omega
  exact ⟨h1, by omega⟩

/-- **CDM '23 Theorem 6.3 (Repaired `AND`-DT Pseudodeterministic Lower Bound, `[CDM23-E4]`):**
For every `n ≥ 1`, any `d`-query `1/3`-error pseudodeterministic `AND`-decision tree solving
`ApproxHamWt` satisfies `n - 2 * (n / 10) ≤ 3 * d` and `4 * n ≤ 15 * d` (restoring the factor `1/3`
from Corollary 6.2 omitted in the published line `#L2012`). -/
theorem approxHamWt_andDT_pseudodet_lb {n d : Nat}
    (h : HasPseudodetAndDTDepth (approxHamWtRel n) (1 / 3) d) :
    n - 2 * (n / 10) ≤ 3 * d ∧ 4 * n ≤ 15 * d := by
  obtain ⟨f, hf, hbs⟩ := andDT_pseudodet_ge_min_bs0_div_three h
  obtain ⟨hs1, hs2⟩ := approxHamWt_s0_ge hf
  have hle : polarSens f false ≤ 3 * d := (polarSens_le_polarBs f false).trans hbs
  exact ⟨hs1.trans hle, by omega⟩

-- Uniform distribution over `Fin n` (for `1 ≤ n`).
private noncomputable def unifFinDist (n : Nat) (hn : 1 ≤ n) : FinDist (Fin n) where
  entries := (List.finRange n).map fun i => (1 / (n : ℝ), i)
  nonneg := by
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    positivity
  sum_one := by
    rw [List.map_map]
    dsimp only [Function.comp_def]
    have hconst : ∀ L : List (Fin n), (L.map fun _ => 1 / (n : ℝ)).sum = (L.length : ℝ) * (1 / (n : ℝ)) := by
      intro L
      induction L with
      | nil => simp
      | cons _ rest ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
          ring
    rw [hconst, List.length_finRange]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]

-- `K` i.i.d. uniform coordinate samples from `Fin n`.
private noncomputable def iidSamples (n : Nat) (hn : 1 ≤ n) : Nat → FinDist (List (Fin n))
  | 0 => FinDist.pure []
  | K + 1 => ((unifFinDist n hn).prod (iidSamples n hn K)).map fun p => p.1 :: p.2

-- Empirical count of `true` hits along a sample list `qs`.
private def hitCount {n : Nat} (x : Assignment n) : List (Fin n) → Nat
  | [] => 0
  | i :: rest => (if x i = true then 1 else 0) + hitCount x rest

private theorem hitCount_le_length {n : Nat} (x : Assignment n) :
    ∀ qs : List (Fin n), hitCount x qs ≤ qs.length
  | [] => Nat.le_refl 0
  | i :: rest => by
      dsimp only [hitCount, List.length_cons]
      have ih := hitCount_le_length x rest
      cases x i <;> simp <;> omega

-- Expectation of one uniform coordinate indicator equals `wt(x) / n`.
private theorem unifFinDist_expect_bit {n : Nat} (hn : 1 ≤ n) (x : Assignment n) :
    (unifFinDist n hn).expect (fun i => if x i = true then (1 : ℝ) else 0) =
      (hammingWt x : ℝ) / (n : ℝ) := by
  dsimp only [unifFinDist, FinDist.expect]
  rw [List.map_map]
  dsimp only [Function.comp_def]
  have hmul : ∀ L : List (Fin n),
      (L.map fun i => 1 / (n : ℝ) * if x i = true then (1 : ℝ) else 0).sum =
        (1 / (n : ℝ)) * (L.map fun i => if x i = true then (1 : ℝ) else 0).sum := by
    intro L
    induction L with
    | nil => simp
    | cons i rest ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  rw [hmul]
  have hsum : ((List.finRange n).map fun i => if x i = true then (1 : ℝ) else 0).sum =
      (hammingWt x : ℝ) := by
    have hfin : (∑ i : Fin n, if x i = true then (1 : ℝ) else 0) = (hammingWt x : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    rw [← hfin, Fin.sum_univ_def]
  rw [hsum, one_div_mul_eq_div]

-- Mean and variance of `hitCount x` under `iidSamples n hn K`.
private theorem iidSamples_mean_and_var {n : Nat} (hn : 1 ≤ n) (x : Assignment n) :
    let p : ℝ := (hammingWt x : ℝ) / (n : ℝ)
    ∀ K : Nat,
      (iidSamples n hn K).expect (fun qs => (hitCount x qs : ℝ)) = (K : ℝ) * p ∧
      (iidSamples n hn K).expect (fun qs => ((hitCount x qs : ℝ) - (K : ℝ) * p) ^ 2) =
        (K : ℝ) * p * (1 - p) := by
  intro p K
  have hadd : ∀ {α : Type} (D : FinDist α) (g₁ g₂ : α → ℝ),
      D.expect (fun a => g₁ a + g₂ a) = D.expect g₁ + D.expect g₂ := by
    intro α D g₁ g₂
    dsimp only [FinDist.expect]
    induction D.entries with
    | nil => simp
    | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hsub : ∀ {α : Type} (D : FinDist α) (g₁ g₂ : α → ℝ),
      D.expect (fun a => g₁ a - g₂ a) = D.expect g₁ - D.expect g₂ := by
    intro α D g₁ g₂
    dsimp only [FinDist.expect]
    induction D.entries with
    | nil => simp
    | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hbit := unifFinDist_expect_bit hn x
  have hbit_sq : (unifFinDist n hn).expect
      (fun i => ((if x i = true then (1 : ℝ) else 0) - p) ^ 2) = p * (1 - p) := by
    have hexp : ∀ i : Fin n, ((if x i = true then (1 : ℝ) else 0) - p) ^ 2 =
        (1 - 2 * p) * (if x i = true then (1 : ℝ) else 0) + p ^ 2 := by
      intro i
      cases x i
      · simp
      · simp; ring
    rw [(unifFinDist n hn).expect_congr
      (g := fun i => (1 - 2 * p) * (if x i = true then (1 : ℝ) else 0) + p ^ 2)
      (fun e _ => hexp e.2), hadd,
      (unifFinDist n hn).expect_const_mul, (unifFinDist n hn).expect_const, hbit]
    dsimp only [p]; ring
  have hbit_zero : (unifFinDist n hn).expect
      (fun i => (if x i = true then (1 : ℝ) else 0) - p) = 0 := by
    rw [hsub, hbit, (unifFinDist n hn).expect_const]
    dsimp only [p]; ring
  induction K with
  | zero => simp [iidSamples, hitCount]
  | succ K ih =>
      obtain ⟨ih_mean, ih_var⟩ := ih
      constructor
      · dsimp only [iidSamples]
        rw [FinDist.expect_map, FinDist.expect_prod]
        have hstep : ∀ i : Fin n, (iidSamples n hn K).expect
            (fun qs => (hitCount x (i :: qs) : ℝ)) =
            (if x i = true then (1 : ℝ) else 0) + (K : ℝ) * p := by
          intro i
          have hcongr : ∀ qs : List (Fin n), (hitCount x (i :: qs) : ℝ) =
              (if x i = true then (1 : ℝ) else 0) + (hitCount x qs : ℝ) := by
            intro qs; dsimp only [hitCount]; cases x i <;> simp
          rw [(iidSamples n hn K).expect_congr
            (g := fun qs => (if x i = true then (1 : ℝ) else 0) + (hitCount x qs : ℝ))
            (fun e _ => hcongr e.2), hadd,
            (iidSamples n hn K).expect_const, ih_mean]
        rw [(unifFinDist n hn).expect_congr
          (g := fun i => (if x i = true then (1 : ℝ) else 0) + (K : ℝ) * p)
          (fun e _ => hstep e.2), hadd, hbit,
          (unifFinDist n hn).expect_const]
        push_cast; dsimp only [p]; ring
      · dsimp only [iidSamples]
        rw [FinDist.expect_map, FinDist.expect_prod]
        have hstep : ∀ i : Fin n, (iidSamples n hn K).expect
            (fun qs => ((hitCount x (i :: qs) : ℝ) - ((K + 1 : Nat) : ℝ) * p) ^ 2) =
            ((if x i = true then (1 : ℝ) else 0) - p) ^ 2 + (K : ℝ) * p * (1 - p) := by
          intro i
          let a_i : ℝ := (if x i = true then (1 : ℝ) else 0) - p
          have hcongr : ∀ qs : List (Fin n),
              ((hitCount x (i :: qs) : ℝ) - ((K + 1 : Nat) : ℝ) * p) ^ 2 =
              a_i ^ 2 + (2 * a_i) * ((hitCount x qs : ℝ) - (K : ℝ) * p) +
                ((hitCount x qs : ℝ) - (K : ℝ) * p) ^ 2 := by
            intro qs
            have hhc : (hitCount x (i :: qs) : ℝ) =
                (if x i = true then (1 : ℝ) else 0) + (hitCount x qs : ℝ) := by
              dsimp only [hitCount]; cases x i <;> simp
            rw [hhc]; push_cast; dsimp only [a_i]; ring
          rw [(iidSamples n hn K).expect_congr
            (g := fun qs => a_i ^ 2 + (2 * a_i) * ((hitCount x qs : ℝ) - (K : ℝ) * p) +
              ((hitCount x qs : ℝ) - (K : ℝ) * p) ^ 2)
            (fun e _ => hcongr e.2), hadd, hadd,
            (iidSamples n hn K).expect_const, (iidSamples n hn K).expect_const_mul,
            hsub, ih_mean, (iidSamples n hn K).expect_const, ih_var]
          ring
        rw [(unifFinDist n hn).expect_congr
          (g := fun i => ((if x i = true then (1 : ℝ) else 0) - p) ^ 2 + (K : ℝ) * p * (1 - p))
          (fun e _ => hstep e.2), hadd, hbit_sq,
          (unifFinDist n hn).expect_const]
        push_cast; ring

-- Non-adaptive `QueryDT` counting how many coordinates in `qs` are `true`, then outputting `out acc`.
private def countQueriesDT {n : Nat} {α : Type} (out : Nat → α) :
    List (Fin n) → Nat → QueryDT n α
  | [], acc => .leaf (out acc)
  | i :: rest, acc =>
      .branch i fun b => countQueriesDT out rest (acc + if b then 1 else 0)

private theorem countQueriesDT_depth_le {n : Nat} {α : Type} (out : Nat → α) :
    ∀ (qs : List (Fin n)) (acc : Nat), dtDepth (countQueriesDT out qs acc) ≤ qs.length
  | [], _ => by simp [countQueriesDT, dtDepth]
  | i :: rest, acc => by
      dsimp only [countQueriesDT, dtDepth, List.length_cons]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have h0 := countQueriesDT_depth_le out rest acc
      have h1 := countQueriesDT_depth_le out rest (acc + 1)
      omega

private theorem countQueriesDT_eval {n : Nat} {α : Type} (out : Nat → α) :
    ∀ (qs : List (Fin n)) (acc : Nat) (x : Assignment n),
      (countQueriesDT out qs acc).eval x = out (acc + hitCount x qs)
  | [], acc, _ => by simp [countQueriesDT, hitCount, PNP.QueryTFNP.QueryDT.eval]
  | i :: rest, acc, x => by
      dsimp only [countQueriesDT, hitCount, PNP.QueryTFNP.QueryDT.eval]
      rw [countQueriesDT_eval out rest]
      congr 1
      cases x i
      · simp
      · simp [Nat.add_assoc]

-- Length invariant of support lists in `iidSamples n hn K`.
private theorem iidSamples_length {n : Nat} (hn : 1 ≤ n) :
    ∀ (K : Nat) (e : ℝ × List (Fin n)), e ∈ (iidSamples n hn K).entries → e.2.length = K
  | 0, e, he => by
      simp only [iidSamples, FinDist.pure, List.mem_singleton] at he
      rw [he]; rfl
  | K + 1, e, he => by
      dsimp only [iidSamples, FinDist.map, FinDist.prod] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      obtain ⟨e₁, _, hm⟩ := List.mem_flatMap.mp he₀
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hm
      simp [iidSamples_length hn K e₂ he₂]

/-- **CDM '23 Theorem 6.3 (`O(1)` Chebyshev Randomized Upper Bound for `ApproxHamWt`):**
For every `n : Nat`, `ApproxHamWt` admits a `675`-query randomized decision tree (and hence a
`675`-query randomized `AND`-decision tree) with error at most `1 / 3`. -/
theorem approxHamWt_randDT_and_andDT_const_ub (n : Nat) :
    HasRandRelDTDepth (approxHamWtRel n) (1 / 3) 675 ∧
    HasRandRelAndDTDepth (approxHamWtRel n) (1 / 3) 675 := by
  classical
  have hDT : HasRandRelDTDepth (approxHamWtRel n) (1 / 3) 675 := by
    by_cases hn20 : n < 20
    · -- For `n < 20`, query all `n ≤ 19 ≤ 675` bits deterministically with error `0`.
      let tExact : QueryDT n (Fin (n + 1)) :=
        countQueriesDT (fun s => ⟨min n s, by omega⟩) (List.finRange n) 0
      refine ⟨FinDist.pure tExact, ?_, fun x => ?_⟩
      · refine RandDT.depth_le_of_all _ 675 fun e he => ?_
        simp only [FinDist.pure, List.mem_singleton] at he
        rw [he]
        dsimp only [tExact]
        have hd := countQueriesDT_depth_le (fun s => (⟨min n s, by omega⟩ : Fin (n + 1)))
          (List.finRange n) 0
        rw [List.length_finRange] at hd
        omega
      · have hhit_eq : hitCount x (List.finRange n) = hammingWt x := by
          have haux : ∀ L : List (Fin n), L.Nodup →
              hitCount x L = (L.toFinset.filter fun i => x i = true).card := by
            intro L
            induction L with
            | nil => intro _; simp [hitCount]
            | cons i rest ih =>
                intro hnd
                obtain ⟨hi_not, hrest_nd⟩ := List.nodup_cons.mp hnd
                dsimp only [hitCount]
                rw [ih hrest_nd, List.toFinset_cons, Finset.filter_insert]
                cases hxi : x i
                · simp
                · have hnot : i ∉ rest.toFinset.filter fun j => x j = true := fun h =>
                    hi_not (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
                  simp [Finset.card_insert_of_notMem hnot, Nat.add_comm]
          rw [haux (List.finRange n) (List.nodup_finRange n)]
          dsimp only [hammingWt]
          congr 1; ext i; simp
        have hok : approxHamWtRel n x (tExact.eval x) := by
          dsimp only [tExact]
          rw [countQueriesDT_eval, Nat.zero_add, hhit_eq]
          have hle := hammingWt_le x
          dsimp only [approxHamWtRel]
          simp only [Nat.min_eq_right hle]
          omega
        dsimp only [RandDT.relErrProb]
        rw [FinDist.expect_pure]
        simp [hok]
    · -- For `n ≥ 20`: sample `K = 675` i.i.d. uniform bits and output `v̂ = (n * S_K) / 675`.
      have hn_ge : 20 ≤ n := Nat.le_of_not_lt hn20
      have hn1 : 1 ≤ n := by omega
      let K : Nat := 675
      let outFn : Nat → Fin (n + 1) := fun s => ⟨min n ((n * s) / K), by omega⟩
      let T : RandDT n (Fin (n + 1)) :=
        (iidSamples n hn1 K).map fun qs => countQueriesDT outFn qs 0
      refine ⟨T, ?_, fun x => ?_⟩
      · refine RandDT.depth_le_of_all T 675 fun e he => ?_
        dsimp only [T, FinDist.map] at he
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
        have hlen := iidSamples_length hn1 K e₀ he₀
        exact (countQueriesDT_depth_le outFn e₀.2 0).trans (by omega)
      · -- Chebyshev bound: `Var(S_K) = K * p * (1 - p) ≤ K / 4`, threshold `t = (K / 30)^2`.
        dsimp only [RandDT.relErrProb, T]
        rw [FinDist.expect_map]
        let p : ℝ := (hammingWt x : ℝ) / (n : ℝ)
        have hp0 : 0 ≤ p := by positivity
        have hp1 : p ≤ 1 := by
          dsimp only [p]
          have hle : (hammingWt x : ℝ) ≤ (n : ℝ) := by exact_mod_cast hammingWt_le x
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          exact (div_le_one hn_pos).mpr hle
        have hvar_le : (iidSamples n hn1 K).expect
            (fun qs => ((hitCount x qs : ℝ) - (K : ℝ) * p) ^ 2) ≤ (K : ℝ) / 4 := by
          rw [(iidSamples_mean_and_var hn1 x K).2]
          have hp_prod : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
          have hK_nn : (0 : ℝ) ≤ (K : ℝ) := by positivity
          nlinarith
        -- Pointwise Markov: failure implies `|S_K - K * p| ≥ K / 30`, so `(S_K - K * p)^2 ≥ (K/30)^2`.
        have hmarkov : ∀ e ∈ (iidSamples n hn1 K).entries,
            (if approxHamWtRel n x ((countQueriesDT outFn e.2 0).eval x) then (0 : ℝ) else 1) ≤
              (((hitCount x e.2 : ℝ) - (K : ℝ) * p) ^ 2) / (((K : ℝ) / 30) ^ 2) := by
          intro e he
          have hlen := iidSamples_length hn1 K e he
          have hs_le : hitCount x e.2 ≤ K := (hitCount_le_length x e.2).trans (le_of_eq hlen)
          by_cases hok : approxHamWtRel n x ((countQueriesDT outFn e.2 0).eval x)
          · simp only [hok, ↓reduceIte]; positivity
          · simp only [hok, ↓reduceIte]
            have hge : (K : ℝ) / 30 ≤ |(hitCount x e.2 : ℝ) - (K : ℝ) * p| := by
              by_contra hlt_dev
              have hdev : |(hitCount x e.2 : ℝ) - (K : ℝ) * p| < (K : ℝ) / 30 :=
                lt_of_not_ge hlt_dev
              apply hok
              rw [countQueriesDT_eval, Nat.zero_add]
              dsimp only [outFn, approxHamWtRel]
              have hdiv_le_n : (n * hitCount x e.2) / K ≤ n :=
                Nat.div_le_of_le_mul (by
                  have := Nat.mul_le_mul_left n hs_le
                  simpa [Nat.mul_comm] using this)
              simp only [Nat.min_eq_right hdiv_le_n]
              set s := hitCount x e.2
              set v := (n * s) / K
              have hKn_pos : (0 : ℝ) < (K : ℝ) := by norm_num [K]
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
              have hprod_lt : |(n : ℝ) * (s : ℝ) - (K : ℝ) * (hammingWt x : ℝ)| <
                  (n : ℝ) * (K : ℝ) / 30 := by
                have heq : (n : ℝ) * (s : ℝ) - (K : ℝ) * (hammingWt x : ℝ) =
                    (n : ℝ) * ((s : ℝ) - (K : ℝ) * p) := by
                  dsimp only [p]; field_simp [ne_of_gt hn_pos]
                rw [heq, abs_mul, abs_of_pos hn_pos]
                nlinarith
              have hv_lo : (n : ℝ) * (s : ℝ) - (K : ℝ) < (K : ℝ) * (v : ℝ) := by
                have hdm := Nat.div_add_mod (n * s) K
                have hmod : (n * s) % K < K := Nat.mod_lt _ (by decide)
                have hnat : n * s < K * v + K := by dsimp only [v]; omega
                have hr : ((n * s : Nat) : ℝ) < ((K * v + K : Nat) : ℝ) := by exact_mod_cast hnat
                push_cast at hr
                linarith
              have hv_hi : (K : ℝ) * (v : ℝ) ≤ (n : ℝ) * (s : ℝ) := by
                have hnat : K * v ≤ n * s := Nat.mul_div_le (n * s) K
                exact_mod_cast hnat
              have hmargin : (n : ℝ) + 30 ≤ 30 * ((n / 10 : Nat) : ℝ) := by
                have hnat : n + 30 ≤ 30 * (n / 10) := by omega
                exact_mod_cast hnat
              obtain ⟨hpair1, hpair2⟩ := abs_lt.mp hprod_lt
              have hK675 : (K : ℝ) = 675 := by norm_num [K]
              have hwt_le_r : (hammingWt x : ℝ) ≤ (v : ℝ) + ((n / 10 : Nat) : ℝ) := by
                rw [hK675] at hv_lo hpair1
                linarith
              have hv_le_r : (v : ℝ) ≤ (hammingWt x : ℝ) + ((n / 10 : Nat) : ℝ) := by
                rw [hK675] at hv_hi hpair2
                linarith
              constructor
              · exact_mod_cast (show (hammingWt x : ℝ) ≤ ((v + n / 10 : Nat) : ℝ) by
                  push_cast; linarith)
              · exact_mod_cast (show (v : ℝ) ≤ ((hammingWt x + n / 10 : Nat) : ℝ) by
                  push_cast; linarith)
            have hsq : ((K : ℝ) / 30) ^ 2 ≤ ((hitCount x e.2 : ℝ) - (K : ℝ) * p) ^ 2 := by
              rw [← sq_abs ((hitCount x e.2 : ℝ) - (K : ℝ) * p)]
              exact sq_le_sq' (by linarith [abs_nonneg ((hitCount x e.2 : ℝ) - (K : ℝ) * p)]) hge
            have hdenom_pos : (0 : ℝ) < ((K : ℝ) / 30) ^ 2 := by norm_num [K]
            exact (one_le_div hdenom_pos).mpr hsq
        have hstep1 := (iidSamples n hn1 K).expect_le_expect
          (f := fun qs => if approxHamWtRel n x ((countQueriesDT outFn qs 0).eval x) then (0 : ℝ) else 1)
          (g := fun qs => (((hitCount x qs : ℝ) - (K : ℝ) * p) ^ 2) / (((K : ℝ) / 30) ^ 2))
          hmarkov
        have hpull : (iidSamples n hn1 K).expect
            (fun qs => (((hitCount x qs : ℝ) - (K : ℝ) * p) ^ 2) / (((K : ℝ) / 30) ^ 2)) =
            (1 / (((K : ℝ) / 30) ^ 2)) *
              (iidSamples n hn1 K).expect (fun qs => ((hitCount x qs : ℝ) - (K : ℝ) * p) ^ 2) := by
          rw [← FinDist.expect_const_mul]
          exact (iidSamples n hn1 K).expect_congr fun e _ => by ring
        rw [hpull] at hstep1
        have hdenom_pos : (0 : ℝ) < ((K : ℝ) / 30) ^ 2 := by norm_num [K]
        have hfinal : (1 / (((K : ℝ) / 30) ^ 2)) * ((K : ℝ) / 4) = 1 / 3 := by norm_num [K]
        have hle_final : (1 / (((K : ℝ) / 30) ^ 2)) *
            (iidSamples n hn1 K).expect (fun qs => ((hitCount x qs : ℝ) - (K : ℝ) * p) ^ 2) ≤
            1 / 3 := by
          rw [← hfinal]
          exact mul_le_mul_of_nonneg_left hvar_le (by positivity)
        exact hstep1.trans hle_final
  exact ⟨hDT, hasRandRelDTDepth_to_andDT hDT⟩

end AndDecisionTrees

/-! ## Section 4: `Parity`-Decision Tree `SearchOR` Exponential Separation (Theorem 6.6, `[CDM23-E5]`) -/

section ParityDecisionTrees

/-- Leaf relabelling on `ParityDT` (from `XORCommFourierSparsityCore`). -/
def pdtMapLeaf {n : Nat} {α β : Type} (g : α → β) : ParityDT n α → ParityDT n β
  | .leaf a => .leaf (g a)
  | .branch a k => .branch a fun b => pdtMapLeaf g (k b)

/-- Sequential composition on `ParityDT`. -/
def pdtBind {n : Nat} {α β : Type} : ParityDT n α → (α → ParityDT n β) → ParityDT n β
  | .leaf a, f => f a
  | .branch a k, f => .branch a fun b => pdtBind (k b) f

/-- Concrete `QueryModel n` instance for `ParityDT n`. -/
def parityDTModel (n : Nat) : QueryModel n where
  Tree := ParityDT n
  eval := ParityDT.eval
  depth := ParityDT.depth
  leaves := ParityDT.leaves
  leaf := ParityDT.leaf
  mapLeaf := pdtMapLeaf
  bind := pdtBind
  eval_leaf := fun _ _ => rfl
  depth_leaf := fun _ => rfl
  leaves_leaf := fun _ => rfl
  eval_mapLeaf := fun g t x => by
    induction t with
    | leaf _ => rfl
    | branch a k ih => exact ih (XORCommFourierSparsityCore.f2Dot a x)
  depth_mapLeaf := fun g t => by
    induction t with
    | leaf _ => exact Nat.le_refl 0
    | branch a k ih => dsimp only [pdtMapLeaf, ParityDT.depth]; have h0 := ih false; have h1 := ih true; omega
  leaves_mapLeaf := fun g t => by
    induction t with
    | leaf _ => exact Nat.le_refl 1
    | branch a k ih => dsimp only [pdtMapLeaf, ParityDT.leaves]; exact Nat.add_le_add (ih false) (ih true)
  eval_bind := fun t f x => by
    induction t with
    | leaf _ => rfl
    | branch a k ih => exact ih (XORCommFourierSparsityCore.f2Dot a x)
  depth_bind := fun t f _ hf => by
    induction t with
    | leaf a => simp only [pdtBind, ParityDT.depth, Nat.zero_add]; exact hf a
    | branch a k ih => dsimp only [pdtBind, ParityDT.depth]; have h0 := ih false; have h1 := ih true; omega
  leaves_bind := fun t f _ hf => by
    induction t with
    | leaf a => simp only [pdtBind, ParityDT.leaves, Nat.one_mul]; exact hf a
    | branch a k ih => simp only [pdtBind, ParityDT.leaves, Nat.add_mul]; exact Nat.add_le_add (ih false) (ih true)
  leaves_le_two_pow_depth := ParityDT.leaves_le_two_pow_depth
  range_card_le_leaves := fun t => by
    induction t with
    | leaf a =>
        have hsub : (Finset.univ.image fun x : Assignment n => (ParityDT.leaf a).eval x) ⊆ {a} := by
          intro y hy; obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy; exact Finset.mem_singleton_self a
        exact (Finset.card_le_card hsub).trans (by simp [ParityDT.leaves])
    | branch a k ih =>
        have hsub : (Finset.univ.image fun x : Assignment n => (ParityDT.branch a k).eval x) ⊆
            (Finset.univ.image fun x : Assignment n => (k false).eval x) ∪
            (Finset.univ.image fun x : Assignment n => (k true).eval x) := by
          intro y hy
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
          cases hb : XORCommFourierSparsityCore.f2Dot a x
          · exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, by dsimp only [ParityDT.eval]; rw [hb]⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, by dsimp only [ParityDT.eval]; rw [hb]⟩)
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add (ih false) (ih true)))

/-- Randomized `Parity`-decision tree over `n` bits outputting `α`. -/
abbrev RandParityDT (n : Nat) (α : Type) := FinDist (ParityDT n α)

/-- Deterministic `Parity`-DT search complexity predicate `D^{⊕-dt}(Rel) ≤ d`. -/
def HasDetRelPDTDepth {n : Nat} {α : Type} (Rel : Assignment n → α → Prop) (d : Nat) : Prop :=
  ∃ T : ParityDT n α, T.depth ≤ d ∧ pdtSolvesRel T Rel

/-- Randomized `Parity`-DT function complexity predicate `R_ε^{⊕-dt}(f) ≤ d`. -/
def HasRandPDTDepth {n : Nat} {α : Type} (f : Assignment n → α) (ε : ℝ) (d : Nat) : Prop := by
  classical
  exact ∃ T : RandParityDT n α,
    (∀ e ∈ T.entries, e.2.depth ≤ d) ∧
    ∀ x : Assignment n, T.expect (fun t => if t.eval x = f x then 0 else 1) ≤ ε

/-- Pseudodeterministic `Parity`-DT complexity predicate `psD_ε^{⊕-dt}(Rel) ≤ d`. -/
def HasPseudodetPDTDepth {n : Nat} {α : Type} (Rel : Assignment n → α → Prop)
    (ε : ℝ) (d : Nat) : Prop :=
  ∃ f : Assignment n → α, Solves Rel f ∧ HasRandPDTDepth f ε d

/-- **`SearchOR` Total Search Relation (CDM '23 Theorem 6.6):**
given `x : Assignment n`, output an index `v < n` with `x v = true`, or output `n` if `x = 0^n`. -/
def searchORRel (n : Nat) : Assignment n → Fin (n + 1) → Prop :=
  fun x v => (∃ hv : v.val < n, x ⟨v.val, hv⟩ = true) ∨ (x = vecZero n ∧ v.val = n)

/-- Canonical `SearchOR` solver returning the smallest `1`-bit index, or `n` on `0^n`. -/
def firstOneSolver (n : Nat) (x : Assignment n) : Fin (n + 1) :=
  let ones := Finset.univ.filter fun i : Fin n => x i = true
  if h : ones.Nonempty then
    let m := ones.min' h
    ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩
  else ⟨n, Nat.lt_succ_self n⟩

/-- `firstOneSolver n` solves `searchORRel n` on every input `x`. -/
theorem firstOneSolver_solves (n : Nat) : Solves (searchORRel n) (firstOneSolver n) := by
  intro x
  dsimp only [firstOneSolver, searchORRel]
  split_ifs with h
  · left
    refine ⟨(Finset.min' _ h).isLt, ?_⟩
    exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  · right
    refine ⟨funext fun i => ?_, rfl⟩
    by_contra hne
    have ht : x i = true := by cases hxi : x i <;> simp_all [vecZero]
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht⟩⟩

/-- On `0^n`, `firstOneSolver n` returns `n`. -/
theorem firstOneSolver_zero (n : Nat) : (firstOneSolver n (vecZero n)).val = n := by
  dsimp only [firstOneSolver]
  have hempty : ¬ (Finset.univ.filter fun i : Fin n => vecZero n i = true).Nonempty := by
    rintro ⟨i, hi⟩; simp [vecZero] at hi
  simp [hempty]

/-- On `x ≠ 0^n`, `firstOneSolver n x` returns the unique smallest `q < n` with `x q = true`. -/
theorem firstOneSolver_nonzero {n : Nat} {x : Assignment n} (hx : x ≠ vecZero n) :
    ∃ hq : (firstOneSolver n x).val < n,
      x ⟨(firstOneSolver n x).val, hq⟩ = true ∧
      ∀ j : Fin n, j.val < (firstOneSolver n x).val → x j = false := by
  have hne : (Finset.univ.filter fun i : Fin n => x i = true).Nonempty := by
    by_contra hemp
    apply hx
    funext i
    cases hxi : x i
    · rfl
    · exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩ hemp
  dsimp only [firstOneSolver]
  simp only [hne, ↓reduceDIte]
  refine ⟨(Finset.min' _ hne).isLt, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2, fun j hj => ?_⟩
  cases hxj : x j
  · rfl
  · have hle := Finset.min'_le (Finset.univ.filter fun i : Fin n => x i = true) j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩)
    exact absurd hj (not_lt.mpr hle)

-- Deterministic prefix scan for `SearchOR` outputting the first `1`-bit or `n` on `0^n`.
private def scanSearchORDT (n : Nat) : (k : Nat) → k ≤ n → QueryDT n (Fin (n + 1))
  | 0, _ => .leaf ⟨n, Nat.lt_succ_self n⟩
  | k + 1, hk =>
      .branch ⟨k, hk⟩ fun b =>
        if b then .leaf ⟨k, Nat.lt_succ_of_lt hk⟩ else scanSearchORDT n k (by omega)

private theorem scanSearchORDT_depth_le (n : Nat) :
    ∀ (k : Nat) (hk : k ≤ n), dtDepth (scanSearchORDT n k hk) ≤ k
  | 0, _ => by simp [scanSearchORDT, dtDepth]
  | k + 1, hk => by
      dsimp only [scanSearchORDT, dtDepth]
      have h0 := scanSearchORDT_depth_le n k (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte, dtDepth]
      omega

private theorem scanSearchORDT_spec (n : Nat) :
    ∀ (k : Nat) (hk : k ≤ n) (x : Assignment n),
      (∃ hv : (scanSearchORDT n k hk |>.eval x).val < n,
        x ⟨(scanSearchORDT n k hk |>.eval x).val, hv⟩ = true) ∨
      ((scanSearchORDT n k hk |>.eval x).val = n ∧ ∀ j : Fin n, j.val < k → x j = false)
  | 0, _, _ => Or.inr ⟨rfl, fun _ h => by omega⟩
  | k + 1, hk, x => by
      dsimp only [scanSearchORDT, PNP.QueryTFNP.QueryDT.eval]
      cases hxk : x ⟨k, hk⟩ with
      | true =>
          simp only [↓reduceIte, PNP.QueryTFNP.QueryDT.eval]
          exact Or.inl ⟨hk, hxk⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases scanSearchORDT_spec n k (by omega) x with h1 | ⟨hn_eq, hall⟩
          · exact Or.inl h1
          · refine Or.inr ⟨hn_eq, fun j hj => ?_⟩
            by_cases hjk : j.val = k
            · have heq : j = ⟨k, hk⟩ := Fin.ext hjk
              rw [heq, hxk]
            · exact hall j (by omega)

/-- **CDM '23 Theorem 6.6 (Deterministic `Parity`-DT Exact Bound `D^{⊕-dt}(SearchOR) = n`):**
`SearchOR` has deterministic parity decision tree depth at most `n`, and every deterministic
`ParityDT` solving `SearchOR` has depth at least `n`. -/
theorem searchOR_detPDT_eq_n (n : Nat) :
    HasDetRelPDTDepth (searchORRel n) n ∧
    ∀ T : ParityDT n (Fin (n + 1)), pdtSolvesRel T (searchORRel n) → n ≤ T.depth := by
  constructor
  · -- Upper bound: scan coordinates `0, ..., n - 1` via standard decision tree embedded into `ParityDT`.
    refine ⟨queryDTToParityDT (scanSearchORDT n n le_rfl),
      by rw [queryDTToParityDT_depth]; exact scanSearchORDT_depth_le n n le_rfl, fun x => ?_⟩
    rw [queryDTToParityDT_eval]
    rcases scanSearchORDT_spec n n le_rfl x with h1 | ⟨hn_eq, hall⟩
    · exact Or.inl h1
    · exact Or.inr ⟨funext fun j => hall j j.isLt, hn_eq⟩
  · -- Lower bound: `𝔽₂`-kernel pigeonhole on `pdtPath T (vecZero n)`.
    intro T hT
    by_contra hlt
    have hd_lt : T.depth < n := Nat.lt_of_not_le hlt
    let S := pdtPath T (vecZero n)
    have hspec := pdtPath_spec T (vecZero n)
    have hk_lt : S.length < n := lt_of_le_of_lt hspec.1 hd_lt
    let φ : Assignment n → (Fin S.length → Bool) :=
      fun y r => XORCommFourierSparsityCore.f2Dot S[r.val].1 y
    have hcard_lt : Fintype.card (Fin S.length → Bool) < Fintype.card (Assignment n) := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) hk_lt
    obtain ⟨y₁, y₂, hne, hφeq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
    let x := vecXor y₁ y₂
    have hx_nz : x ≠ vecZero n := by
      intro h0
      exact hne ((PNP.XORCommFourierSparsityCore.vecXor_eq_zero_iff y₁ y₂).mp h0)
    have hx_sat : S.sat x := by
      intro e he
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp he
      have hb0 : S[r].2 = false := by
        have h0 := hspec.2.1 S[r] (List.getElem_mem hr)
        rw [f2Dot_zero_right] at h0
        exact h0.symm
      rw [hb0]
      dsimp only [x]
      rw [f2Dot_xor_right]
      have hsame : XORCommFourierSparsityCore.f2Dot S[r].1 y₁ =
          XORCommFourierSparsityCore.f2Dot S[r].1 y₂ := congrFun hφeq ⟨r, hr⟩
      rw [hsame, Bool.xor_self]
    have hev_eq : T.eval x = T.eval (vecZero n) := hspec.2.2 x hx_sat
    have hsol0 := hT (vecZero n)
    have hsolx := hT x
    rw [hev_eq] at hsolx
    rcases hsol0 with ⟨hv, hvt⟩ | ⟨_, hvn⟩
    · simp [vecZero] at hvt
    · rcases hsolx with ⟨hv, _⟩ | ⟨hx0, _⟩
      · omega
      · exact hx_nz hx0

/-- **`[CDM23-E5]` Small-`n` Witness:**
Demonstrates why the published parameter `k = 2 ⌊log₂ log₂ n⌋` fails at `n = 2` (`k = 0`) and
`n = 4` (`1 - 1 / log₂ 4 = 1/2 < 2/3`), motivating the repaired parameter
`k = Nat.clog 2 (3 * Nat.clog 2 n)` valid for all `n ≥ 2`. -/
theorem cdm23_e5_small_n_witness :
    2 * Nat.log 2 (Nat.log 2 2) = 0 ∧
    (1 : ℚ) - 1 / (Nat.log 2 4 : ℚ) < 2 / 3 ∧
    3 * Nat.clog 2 2 ≤ 2 ^ Nat.clog 2 (3 * Nat.clog 2 2) ∧
    3 * Nat.clog 2 4 ≤ 2 ^ Nat.clog 2 (3 * Nat.clog 2 4) := by
  have hlog2 : Nat.log 2 2 = 1 := by
    simpa only [pow_one] using Nat.log_pow (by decide : 1 < 2) 1
  have hlog4 : Nat.log 2 4 = 2 := by
    have h4 : (4 : Nat) = 2 ^ 2 := rfl
    rw [h4, Nat.log_pow (by decide : 1 < 2) 2]
  refine ⟨?_, ?_, Nat.le_pow_clog (by decide : 1 < 2) _, Nat.le_pow_clog (by decide : 1 < 2) _⟩
  · rw [hlog2, Nat.log_one_right]
  · rw [hlog4]; norm_num

-- Uniform distribution over parity masks `a : Assignment n` supported on `[lo, lo + len)`.
private noncomputable def unifIntervalMaskDist (n : Nat) :
    (lo len : Nat) → lo + len ≤ n → FinDist (Assignment n)
  | _, 0, _ => FinDist.pure (vecZero n)
  | lo, len + 1, h =>
      let prev := unifIntervalMaskDist n lo len (by omega)
      let idx : Fin n := ⟨lo + len, by omega⟩
      FinDist.mix [(1 / 2, prev), (1 / 2, prev.map fun a => vecXor a (vecUnit n idx))]
        (by
          intro e he
          rcases List.mem_cons.mp he with rfl | h2
          · norm_num
          · rcases List.mem_singleton.mp h2 with rfl; norm_num)
        (by norm_num)

-- Exact random-parity hit probability on `[lo, lo + len)`: `0` if `x` is all-zero on the interval,
-- and `1 / 2` if `x` has at least one `true` bit in the interval.
private theorem unifIntervalMask_hit_prob (n : Nat) (x : Assignment n) :
    ∀ (lo len : Nat) (h : lo + len ≤ n),
      (unifIntervalMaskDist n lo len h).expect
          (fun a => if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0) =
        if ∃ j : Fin n, lo ≤ j.val ∧ j.val < lo + len ∧ x j = true then 1 / 2 else 0
  | lo, 0, _ => by
      dsimp only [unifIntervalMaskDist]
      rw [FinDist.expect_pure, f2Dot_zero_left]
      have hnone : ¬ ∃ j : Fin n, lo ≤ j.val ∧ j.val < lo + 0 ∧ x j = true := by
        rintro ⟨j, h1, h2, _⟩; omega
      simp only [hnone, ↓reduceIte]; rfl
  | lo, len + 1, h => by
      dsimp only [unifIntervalMaskDist]
      rw [FinDist.expect_mix]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        FinDist.expect_map]
      let idx : Fin n := ⟨lo + len, by omega⟩
      have hadd : ∀ (D : FinDist (Assignment n)) (g₁ g₂ : Assignment n → ℝ),
          D.expect (fun a => g₁ a + g₂ a) = D.expect g₁ + D.expect g₂ := by
        intro D g₁ g₂
        dsimp only [FinDist.expect]
        induction D.entries with
        | nil => simp
        | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      cases hxidx : x idx with
      | true =>
          have hex : ∃ j : Fin n, lo ≤ j.val ∧ j.val < lo + (len + 1) ∧ x j = true :=
            ⟨idx, by dsimp only [idx]; omega, by dsimp only [idx]; omega, hxidx⟩
          simp only [hex, ↓reduceIte]
          have hcomp : ∀ a : Assignment n,
              (if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0) +
              (if XORCommFourierSparsityCore.f2Dot (vecXor a (vecUnit n idx)) x = true
                then (1 : ℝ) else 0) = 1 := by
            intro a
            rw [f2Dot_xor_left, f2Dot_unit_left, hxidx]
            cases XORCommFourierSparsityCore.f2Dot a x <;> norm_num
          have hsum1 : (unifIntervalMaskDist n lo len (by omega)).expect
                (fun a => if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0) +
              (unifIntervalMaskDist n lo len (by omega)).expect
                (fun a => if XORCommFourierSparsityCore.f2Dot (vecXor a (vecUnit n idx)) x = true
                  then (1 : ℝ) else 0) = 1 := by
            rw [← hadd, (unifIntervalMaskDist n lo len (by omega)).expect_congr
              (g := fun _ => (1 : ℝ)) (fun e _ => hcomp e.2), FinDist.expect_const]
          linarith
      | false =>
          have hcongr : (unifIntervalMaskDist n lo len (by omega)).expect
              (fun a => if XORCommFourierSparsityCore.f2Dot (vecXor a (vecUnit n idx)) x = true
                then (1 : ℝ) else 0) =
              (unifIntervalMaskDist n lo len (by omega)).expect
                (fun a => if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0) :=
            (unifIntervalMaskDist n lo len (by omega)).expect_congr fun e _ => by
              rw [f2Dot_xor_left, f2Dot_unit_left, hxidx, Bool.xor_false]
          rw [hcongr, unifIntervalMask_hit_prob n x lo len (by omega)]
          have hiff : (∃ j : Fin n, lo ≤ j.val ∧ j.val < lo + len ∧ x j = true) ↔
              (∃ j : Fin n, lo ≤ j.val ∧ j.val < lo + (len + 1) ∧ x j = true) := by
            constructor
            · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, h1, by omega, h3⟩
            · rintro ⟨j, h1, h2, h3⟩
              by_cases hj : j.val = lo + len
              · have heq : j = idx := Fin.ext hj
                rw [heq, hxidx] at h3; cases h3
              · exact ⟨j, h1, by omega, h3⟩
          by_cases hex : ∃ j : Fin n, lo ≤ j.val ∧ j.val < lo + len ∧ x j = true
          · have hex' := hiff.mp hex
            simp only [hex, hex', ↓reduceIte]; norm_num
          · have hex' : ¬ ∃ j : Fin n, lo ≤ j.val ∧ j.val < lo + (len + 1) ∧ x j = true :=
              fun h' => hex (hiff.mpr h')
            simp only [hex, hex', ↓reduceIte]; norm_num

-- Query `k` independent random parities on `[lo, lo + len)`, branching to `onHit` upon any `true`
-- reply and to `onMiss` if all `k` replies are `false`.
private noncomputable def kParityBranch {n : Nat} {α : Type} (lo len : Nat) (h : lo + len ≤ n)
    (onHit onMiss : RandParityDT n α) : Nat → RandParityDT n α
  | 0 => onMiss
  | k + 1 =>
      let Dmask := unifIntervalMaskDist n lo len h
      let rest := kParityBranch lo len h onHit onMiss k
      (Dmask.prod (onHit.prod rest)).map fun p =>
        .branch p.1 fun b => if b then p.2.1 else p.2.2

private theorem kParityBranch_depth_le {n : Nat} {α : Type} (lo len : Nat) (h : lo + len ≤ n)
    (onHit onMiss : RandParityDT n α) {d : Nat}
    (hHit : ∀ e ∈ onHit.entries, e.2.depth ≤ d)
    (hMiss : ∀ e ∈ onMiss.entries, e.2.depth ≤ d) :
    ∀ (k : Nat) (e : ℝ × ParityDT n α), e ∈ (kParityBranch lo len h onHit onMiss k).entries →
      e.2.depth ≤ k + d
  | 0, e, he => by simpa [kParityBranch] using hMiss e he
  | k + 1, e, he => by
      dsimp only [kParityBranch, FinDist.map, FinDist.prod] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      obtain ⟨e₁, _, hm1⟩ := List.mem_flatMap.mp he₀
      obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp hm1
      obtain ⟨e₃, he₃, hm2⟩ := List.mem_flatMap.mp he₂
      obtain ⟨e₄, he₄, rfl⟩ := List.mem_map.mp hm2
      have hd_hit := hHit e₃ he₃
      have hd_rest := kParityBranch_depth_le lo len h onHit onMiss hHit hMiss k e₄ he₄
      dsimp only [ParityDT.depth]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega

private theorem kParityBranch_expect {n : Nat} {α : Type} (lo len : Nat) (h : lo + len ≤ n)
    (onHit onMiss : RandParityDT n α) (x : Assignment n) (err : α → ℝ) :
    let p_hit := (unifIntervalMaskDist n lo len h).expect
      (fun a => if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0)
    ∀ k : Nat,
      (kParityBranch lo len h onHit onMiss k).expect (fun t => err (t.eval x)) =
        (1 - (1 - p_hit) ^ k) * onHit.expect (fun t => err (t.eval x)) +
        (1 - p_hit) ^ k * onMiss.expect (fun t => err (t.eval x)) := by
  intro p_hit k
  have hadd : ∀ (D : FinDist (Assignment n)) (g₁ g₂ : Assignment n → ℝ),
      D.expect (fun a => g₁ a + g₂ a) = D.expect g₁ + D.expect g₂ := by
    intro D g₁ g₂
    dsimp only [FinDist.expect]
    induction D.entries with
    | nil => simp
    | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  induction k with
  | zero => simp [kParityBranch]
  | succ k ih =>
      dsimp only [kParityBranch]
      rw [FinDist.expect_map, FinDist.expect_prod]
      have hinner : ∀ a : Assignment n,
          (onHit.prod (kParityBranch lo len h onHit onMiss k)).expect
            (fun q => err ((ParityDT.branch a fun b => if b then q.1 else q.2).eval x)) =
            (if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0) *
              onHit.expect (fun t => err (t.eval x)) +
            (1 - if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0) *
              (kParityBranch lo len h onHit onMiss k).expect (fun t => err (t.eval x)) := by
        intro a
        rw [FinDist.expect_prod]
        cases hax : XORCommFourierSparsityCore.f2Dot a x with
        | true =>
            have h1 : ∀ t₁ : ParityDT n α,
                (kParityBranch lo len h onHit onMiss k).expect
                  (fun t₂ => err ((ParityDT.branch a fun b => if b then t₁ else t₂).eval x)) =
                  err (t₁.eval x) := by
              intro t₁
              rw [(kParityBranch lo len h onHit onMiss k).expect_congr
                (g := fun _ => err (t₁.eval x)) (fun e _ => by
                  dsimp only [ParityDT.eval]; rw [hax]; rfl), FinDist.expect_const]
            rw [onHit.expect_congr (g := fun t₁ => err (t₁.eval x)) (fun e _ => h1 e.2)]
            simp
        | false =>
            have h0 : ∀ t₁ : ParityDT n α,
                (kParityBranch lo len h onHit onMiss k).expect
                  (fun t₂ => err ((ParityDT.branch a fun b => if b then t₁ else t₂).eval x)) =
                  (kParityBranch lo len h onHit onMiss k).expect (fun t₂ => err (t₂.eval x)) := by
              intro t₁
              exact (kParityBranch lo len h onHit onMiss k).expect_congr fun e _ => by
                dsimp only [ParityDT.eval]; rw [hax]; rfl
            rw [onHit.expect_congr
              (g := fun _ => (kParityBranch lo len h onHit onMiss k).expect
                (fun t₂ => err (t₂.eval x))) (fun e _ => h0 e.2), onHit.expect_const]
            simp
      rw [(unifIntervalMaskDist n lo len h).expect_congr
        (g := fun a =>
          (if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0) *
            onHit.expect (fun t => err (t.eval x)) +
          (1 - if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0) *
            (kParityBranch lo len h onHit onMiss k).expect (fun t => err (t.eval x)))
        (fun e _ => hinner e.2), hadd]
      have hterm1 : (unifIntervalMaskDist n lo len h).expect
          (fun a => (if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0) *
            onHit.expect (fun t => err (t.eval x))) =
          p_hit * onHit.expect (fun t => err (t.eval x)) := by
        rw [(unifIntervalMaskDist n lo len h).expect_congr
          (g := fun a => onHit.expect (fun t => err (t.eval x)) *
            (if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0))
          (fun e _ => mul_comm _ _), FinDist.expect_const_mul, mul_comm]
      have hterm2 : (unifIntervalMaskDist n lo len h).expect
          (fun a => (1 - if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0) *
            (kParityBranch lo len h onHit onMiss k).expect (fun t => err (t.eval x))) =
          (1 - p_hit) * (kParityBranch lo len h onHit onMiss k).expect (fun t => err (t.eval x)) := by
        rw [(unifIntervalMaskDist n lo len h).expect_congr
          (g := fun a => (kParityBranch lo len h onHit onMiss k).expect (fun t => err (t.eval x)) *
            (1 - if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0))
          (fun e _ => mul_comm _ _), FinDist.expect_const_mul]
        have hsub : (unifIntervalMaskDist n lo len h).expect
            (fun a => 1 - if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0) =
            1 - p_hit := by
          have hs : (unifIntervalMaskDist n lo len h).expect
              (fun a => (1 - if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0) +
                (if XORCommFourierSparsityCore.f2Dot a x = true then (1 : ℝ) else 0)) = 1 := by
            rw [(unifIntervalMaskDist n lo len h).expect_congr (g := fun _ => (1 : ℝ))
              (fun e _ => by ring), FinDist.expect_const]
          rw [hadd] at hs
          linarith
        rw [hsub, mul_comm]
      rw [hterm1, hterm2, ih, pow_succ]
      ring

-- Randomized `ParityDT` binary search for the first `1`-bit in `[lo, lo + len)`.
private noncomputable def searchORBinSearch (n k : Nat) :
    (lo len : Nat) → 1 ≤ len → lo + len ≤ n → RandParityDT n (Fin (n + 1))
  | lo, 0, h1, _ => absurd h1 (by omega)
  | lo, 1, _, hle =>
      FinDist.pure (.branch (vecUnit n ⟨lo, by omega⟩) fun b =>
        if b then .leaf ⟨lo, by omega⟩ else .leaf ⟨n, Nat.lt_succ_self n⟩)
  | lo, len + 2, _, hle =>
      let half := (len + 2) / 2
      let rem := (len + 2) - half
      let leftT := searchORBinSearch n k lo half (by omega) (by omega)
      let rightT := searchORBinSearch n k (lo + half) rem (by omega) (by omega)
      kParityBranch lo half (by omega) leftT rightT k
termination_by _ len _ _ => len

private theorem clog2_halving_le {len : Nat} (h : 2 ≤ len) :
    Nat.clog 2 (len / 2) + 1 ≤ Nat.clog 2 len ∧
    Nat.clog 2 (len - len / 2) + 1 ≤ Nat.clog 2 len := by
  have heq : Nat.clog 2 len = Nat.clog 2 ((len + 1) / 2) + 1 := by
    have h1 := Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < len)
    simpa [show len + 2 - 1 = len + 1 by omega] using h1
  rw [heq]
  constructor
  · exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1
  · exact Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1

private theorem searchORBinSearch_depth_le (n k : Nat) :
    ∀ (len lo : Nat) (h1 : 1 ≤ len) (hle : lo + len ≤ n)
      (e : ℝ × ParityDT n (Fin (n + 1))),
      e ∈ (searchORBinSearch n k lo len h1 hle).entries →
      e.2.depth ≤ Nat.clog 2 len * k + 1 := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
      intro lo h1 hle e he
      match len with
      | 0 => exact absurd h1 (by omega)
      | 1 =>
          simp only [searchORBinSearch, FinDist.pure, List.mem_singleton] at he
          rw [he]; simp [ParityDT.depth]
      | len' + 2 =>
          rw [searchORBinSearch] at he
          have hclog := clog2_halving_le (len := len' + 2) (by omega)
          have hhalf_lt : (len' + 2) / 2 < len' + 2 := by omega
          have hrem_lt : len' + 2 - (len' + 2) / 2 < len' + 2 := by omega
          have hh1 : 1 ≤ (len' + 2) / 2 := by omega
          have hhle : lo + (len' + 2) / 2 ≤ n := by omega
          have hr1 : 1 ≤ len' + 2 - (len' + 2) / 2 := by omega
          have hrle : lo + (len' + 2) / 2 + (len' + 2 - (len' + 2) / 2) ≤ n := by omega
          have hL : ∀ e' ∈ (searchORBinSearch n k lo ((len' + 2) / 2) hh1 hhle).entries,
              e'.2.depth ≤ (Nat.clog 2 (len' + 2) - 1) * k + 1 := fun e' he' =>
            (ih ((len' + 2) / 2) hhalf_lt lo hh1 hhle e' he').trans
              (Nat.add_le_add_right (Nat.mul_le_mul_right k (by omega :
                Nat.clog 2 ((len' + 2) / 2) ≤ Nat.clog 2 (len' + 2) - 1)) 1)
          have hR : ∀ e' ∈ (searchORBinSearch n k (lo + (len' + 2) / 2)
                (len' + 2 - (len' + 2) / 2) hr1 hrle).entries,
              e'.2.depth ≤ (Nat.clog 2 (len' + 2) - 1) * k + 1 := fun e' he' =>
            (ih (len' + 2 - (len' + 2) / 2) hrem_lt (lo + (len' + 2) / 2) hr1 hrle e' he').trans
              (Nat.add_le_add_right (Nat.mul_le_mul_right k (by omega :
                Nat.clog 2 (len' + 2 - (len' + 2) / 2) ≤ Nat.clog 2 (len' + 2) - 1)) 1)
          have hbr := kParityBranch_depth_le lo ((len' + 2) / 2) hhle _ _ hL hR k e he
          have hclog_pos : 1 ≤ Nat.clog 2 (len' + 2) := by omega
          have hmul : (Nat.clog 2 (len' + 2) - 1) * k + k = Nat.clog 2 (len' + 2) * k := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hclog_pos]
          omega

-- Error of `searchORBinSearch` on `0^n` is identically `0`.
private theorem searchORBinSearch_err_zero (n k : Nat) :
    ∀ (len lo : Nat) (h1 : 1 ≤ len) (hle : lo + len ≤ n),
      (searchORBinSearch n k lo len h1 hle).expect
        (fun t => if t.eval (vecZero n) = firstOneSolver n (vecZero n) then (0 : ℝ) else 1) = 0 := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
      intro lo h1 hle
      match len with
      | 0 => exact absurd h1 (by omega)
      | 1 =>
          rw [searchORBinSearch, FinDist.expect_pure]
          have hval : (firstOneSolver n (vecZero n)) = ⟨n, Nat.lt_succ_self n⟩ :=
            Fin.ext (firstOneSolver_zero n)
          simp [ParityDT.eval, hval]
      | len' + 2 =>
          rw [searchORBinSearch, kParityBranch_expect (err := fun v =>
            if v = firstOneSolver n (vecZero n) then (0 : ℝ) else 1)]
          have hp0 : (unifIntervalMaskDist n lo ((len' + 2) / 2) (by omega)).expect
              (fun a => if XORCommFourierSparsityCore.f2Dot a (vecZero n) = true
                then (1 : ℝ) else 0) = 0 := by
            rw [unifIntervalMask_hit_prob]
            have hnone : ¬ ∃ j : Fin n, lo ≤ j.val ∧ j.val < lo + (len' + 2) / 2 ∧
                vecZero n j = true := by
              rintro ⟨j, _, _, ht⟩; simp [vecZero] at ht
            simp only [hnone, ↓reduceIte]
          rw [hp0]
          have hih := ih (len' + 2 - (len' + 2) / 2) (by omega)
            (lo + (len' + 2) / 2) (by omega) (by omega)
          rw [hih]; simp

-- Error of `searchORBinSearch` on any `x ≠ 0^n` whose first `1`-bit `q` lies in `[lo, lo + len)`.
private theorem searchORBinSearch_err_nonzero (n k : Nat) {x : Assignment n} (hx : x ≠ vecZero n) :
    ∀ (len lo : Nat) (h1 : 1 ≤ len) (hle : lo + len ≤ n),
      lo ≤ (firstOneSolver n x).val → (firstOneSolver n x).val < lo + len →
      (searchORBinSearch n k lo len h1 hle).expect
        (fun t => if t.eval x = firstOneSolver n x then (0 : ℝ) else 1) ≤
        (Nat.clog 2 len : ℝ) / ((2 : ℝ) ^ k) := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
      intro lo h1 hle hlo_q hq_hi
      obtain ⟨hq_lt, hxq, hbefore⟩ := firstOneSolver_nonzero hx
      match len with
      | 0 => exact absurd h1 (by omega)
      | 1 =>
          rw [searchORBinSearch, FinDist.expect_pure]
          have hq_eq : (firstOneSolver n x).val = lo := by omega
          have hxlo : x ⟨lo, by omega⟩ = true := by
            have heq : (⟨lo, by omega⟩ : Fin n) = ⟨(firstOneSolver n x).val, hq_lt⟩ :=
              Fin.ext hq_eq.symm
            rw [heq]; exact hxq
          have hf_eq : (⟨lo, by omega⟩ : Fin (n + 1)) = firstOneSolver n x := Fin.ext hq_eq.symm
          simp [ParityDT.eval, f2Dot_unit_left, hxlo, hf_eq]
      | len' + 2 =>
          rw [searchORBinSearch, kParityBranch_expect (err := fun v =>
            if v = firstOneSolver n x then (0 : ℝ) else 1)]
          have hclog := clog2_halving_le (len := len' + 2) (by omega)
          let half := (len' + 2) / 2
          let rem := (len' + 2) - half
          by_cases hleft : (firstOneSolver n x).val < lo + half
          · -- First `1` is in the left half `[lo, lo + half)`: `p_hit = 1 / 2`.
            have hp_half : (unifIntervalMaskDist n lo half (by omega)).expect
                (fun a => if XORCommFourierSparsityCore.f2Dot a x = true
                  then (1 : ℝ) else 0) = 1 / 2 := by
              rw [unifIntervalMask_hit_prob]
              have hex : ∃ j : Fin n, lo ≤ j.val ∧ j.val < lo + half ∧ x j = true :=
                ⟨⟨(firstOneSolver n x).val, hq_lt⟩, hlo_q, hleft, hxq⟩
              simp [hex]
            rw [hp_half]
            have h1sub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
            rw [h1sub]
            have hihL := ih half (by omega) lo (by omega) (by omega) hlo_q hleft
            have herrL_nn : 0 ≤ (searchORBinSearch n k lo half (by omega) (by omega)).expect
                (fun t => if t.eval x = firstOneSolver n x then (0 : ℝ) else 1) := by
              calc (0 : ℝ) = (searchORBinSearch n k lo half (by omega) (by omega)).expect
                      (fun _ => 0) := (FinDist.expect_const _ 0).symm
                _ ≤ _ := FinDist.expect_le_expect _ fun e _ => by split_ifs <;> norm_num
            have herrR_le1 : (searchORBinSearch n k (lo + half) rem (by omega) (by omega)).expect
                (fun t => if t.eval x = firstOneSolver n x then (0 : ℝ) else 1) ≤ 1 := by
              calc _ ≤ (searchORBinSearch n k (lo + half) rem (by omega) (by omega)).expect
                      (fun _ => 1) := FinDist.expect_le_expect _ fun e _ => by split_ifs <;> norm_num
                _ = 1 := FinDist.expect_const _ 1
            have hpow_pos : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ k := by positivity
            have hpow_le1 : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            have hpow_eq : ((1 : ℝ) / 2) ^ k = 1 / ((2 : ℝ) ^ k) := by rw [one_div_pow]
            have hclog_r : (Nat.clog 2 half : ℝ) + 1 ≤ (Nat.clog 2 (len' + 2) : ℝ) := by
              exact_mod_cast hclog.1
            have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            calc (1 - ((1 : ℝ) / 2) ^ k) *
                    (searchORBinSearch n k lo half (by omega) (by omega)).expect
                      (fun t => if t.eval x = firstOneSolver n x then (0 : ℝ) else 1) +
                  ((1 : ℝ) / 2) ^ k *
                    (searchORBinSearch n k (lo + half) rem (by omega) (by omega)).expect
                      (fun t => if t.eval x = firstOneSolver n x then (0 : ℝ) else 1)
                ≤ 1 * ((Nat.clog 2 half : ℝ) / ((2 : ℝ) ^ k)) + ((1 : ℝ) / 2) ^ k * 1 := by
                  have ha := mul_le_mul (by linarith : 1 - ((1 : ℝ) / 2) ^ k ≤ 1) hihL herrL_nn
                    (by norm_num)
                  have hb := mul_le_mul_of_nonneg_left herrR_le1 hpow_pos
                  linarith
              _ = ((Nat.clog 2 half : ℝ) + 1) / ((2 : ℝ) ^ k) := by rw [hpow_eq]; ring
              _ ≤ (Nat.clog 2 (len' + 2) : ℝ) / ((2 : ℝ) ^ k) :=
                  div_le_div_of_nonneg_right hclog_r (le_of_lt h2k_pos)
          · -- First `1` is in the right half `[lo + half, lo + len)`: left half is all-zero (`p_hit = 0`).
            have hge_half : lo + half ≤ (firstOneSolver n x).val := Nat.le_of_not_lt hleft
            have hp0 : (unifIntervalMaskDist n lo half (by omega)).expect
                (fun a => if XORCommFourierSparsityCore.f2Dot a x = true
                  then (1 : ℝ) else 0) = 0 := by
              rw [unifIntervalMask_hit_prob]
              have hnone : ¬ ∃ j : Fin n, lo ≤ j.val ∧ j.val < lo + half ∧ x j = true := by
                rintro ⟨j, _, hj_lt, hjt⟩
                have hf := hbefore j (by omega)
                rw [hf] at hjt; cases hjt
              simp [hnone]
            rw [hp0]
            simp only [sub_zero, one_pow, sub_self, zero_mul, one_mul, zero_add]
            have hihR := ih rem (by omega) (lo + half) (by omega) (by omega) hge_half (by omega)
            have hclog_r : (Nat.clog 2 rem : ℝ) ≤ (Nat.clog 2 (len' + 2) : ℝ) := by
              dsimp only [rem, half]
              exact_mod_cast (by omega : Nat.clog 2 ((len' + 2) - (len' + 2) / 2) ≤
                Nat.clog 2 (len' + 2))
            have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            exact hihR.trans (div_le_div_of_nonneg_right hclog_r (le_of_lt h2k_pos))

/-- **CDM '23 Theorem 6.6 (Repaired Pseudodeterministic `Parity`-DT Upper Bound, `[CDM23-E5]`):**
For every `n ≥ 2`, `SearchOR` admits a `1/3`-error pseudodeterministic `Parity`-decision tree of
depth at most `⌈log₂ n⌉ · ⌈log₂(3 ⌈log₂ n⌉)⌉ + 1` (exponentially separating `D^{⊕-dt}(SearchOR) = n`
from `psD_{1/3}^{⊕-dt}(SearchOR) = O(log n log log n)` across all `n ≥ 2`, on both `0^n` and
`x ≠ 0^n`). -/
theorem searchOR_pseudodetPDT_ub {n : Nat} (hn : 2 ≤ n) :
    HasPseudodetPDTDepth (searchORRel n) (1 / 3)
      (Nat.clog 2 n * Nat.clog 2 (3 * Nat.clog 2 n) + 1) := by
  let r := Nat.clog 2 n
  let k := Nat.clog 2 (3 * r)
  have hr_pos : 1 ≤ r := by
    have h1 := Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < n)
    dsimp only [r]; omega
  refine ⟨firstOneSolver n, firstOneSolver_solves n,
    searchORBinSearch n k 0 n (by omega) (by omega), ?_, ?_⟩
  · intro e he
    exact searchORBinSearch_depth_le n k n 0 (by omega) (by omega) e he
  · intro x
    have hdec : (searchORBinSearch n k 0 n (by omega) (by omega)).expect
        (fun t => @ite ℝ (t.eval x = firstOneSolver n x) (Classical.propDecidable _) 0 1) =
        (searchORBinSearch n k 0 n (by omega) (by omega)).expect
          (fun t => if t.eval x = firstOneSolver n x then (0 : ℝ) else 1) :=
      FinDist.expect_congr _ fun e _ => by
        by_cases h : e.2.eval x = firstOneSolver n x <;> simp [h]
    rw [hdec]
    by_cases hx0 : x = vecZero n
    · subst hx0
      rw [searchORBinSearch_err_zero n k n 0 (by omega) (by omega)]
      norm_num
    · obtain ⟨hq_lt, _, _⟩ := firstOneSolver_nonzero hx0
      have herr := searchORBinSearch_err_nonzero n k hx0 n 0 (by omega) (by omega)
        (Nat.zero_le _) (by simpa using hq_lt)
      have h3r_le : 3 * r ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) (3 * r)
      have h3r_r : 3 * (r : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h3r_le
      have hr_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hle_third : (r : ℝ) / ((2 : ℝ) ^ k) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ h2k_pos (by norm_num : (0 : ℝ) < 3)]
        linarith
      exact herr.trans hle_third

end ParityDecisionTrees

end PNP.CDM23BoundarySearchAndGeneralizedDTCore
