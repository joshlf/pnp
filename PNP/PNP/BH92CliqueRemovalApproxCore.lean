/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BH92RamseySubgraphCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-!
# Boppana–Halldórsson `CliqueRemoval` Approximation & Subgraph-Exclusion Core

Formalizes the Boppana–Halldórsson `CliqueRemoval` algorithm (*BIT Numerical Mathematics*
32(2):180–196, 1992, `doi:10.1007/bf01994876`; *SWAT 1990*, pp. 13–25,
`doi:10.1007/3-540-52846-6_74`), its unconditional `O(n / log² n)` approximation ratio for
Maximum Independent Set, the logarithmic `O(n / log n)` baseline comparison, and the `K_t`-free
`Ω(n^{1/(t-1)})` subgraph-exclusion guarantee:

1. **The `CliqueRemoval` Algorithm & Trace (`Section 1`):**
   - `cliqueRemovalTraceAux G S` iteratively calls `ramseySplit G S'`, records `(S', C', I')`, and
     deletes the clique `C'` until `S' = ∅`.
   - `cliqueRemovalOn G S` and `cliqueRemoval G` select the largest independent set `I_t` seen.
   - Proves exact partition and clique-cover invariants: pairwise disjointness of removed cliques,
     `∑ |C_t| = |S|`, `indepNumberOn G S ≤ trace.length` (`α(G) ≤ m`), and cubic adjacency-query
     complexity `cliqueRemovalWork G ≤ n ^ 3`.
2. **Unconditional `O(n / log² n)` & `O(n / log n)` Performance Ratios (`Section 2`):**
   - Splits iterations at `|S_t| ≥ √|S|` (`|S| ≤ |S_t|^2`) versus `|S_t| < √|S|`.
   - Applies `choose_ge_two_pow_mul_ge` on heavy iterations to obtain `(log₂ |S|)² ≤ 64 · k · |C_t|`,
     summing with the `≤ √|S|` light iterations to prove
     `indepNumberOn G S / |I_out| ≤ 80 · |S| / (log₂ |S|)²` for ALL `|S| ≥ 2`.
   - Also proves the direct `O(n / log n)` weak logarithmic bound (`≤ 8 · |S| / log₂ |S|`) and the
     conditional `O(n / log n)` guarantee for a single `ramseySplit` call when `|C| ≤ |I|`.
3. **Subgraph-Exclusion Generalization (`Section 3`):**
   - Proves `choose (c + i) c ≤ (i + 1) ^ c` and deduces that whenever `G` is `K_t`-free (`t ≥ 2`,
     `n ≥ 1`), both `ramseySplit` and `cliqueRemoval` return an independent set of cardinality at
     least `(1 / 2) · n ^ (1 / (t - 1))`, specializing to `n ≤ 2 · |I|²` (`|I| ≥ √(n / 2)`) on
     triangle-free (`K_3`-free) graphs.
-/

set_option autoImplicit false

namespace PNP.BH92CliqueRemovalApproxCore

open PNP.BH92RamseySubgraphCore

/-! ## Section 1: The `CliqueRemoval` Algorithm, Partition Invariants, & Work Bound -/

/-- Iterative clique-removal trace on a vertex subset `S`: repeatedly calls `ramseySplit G S`,
records `(S, C, I)`, and removes the clique `C` until `S` is empty. -/
def cliqueRemovalTraceAux {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    List (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :=
  if h : S.Nonempty then
    let _ := h
    let res := ramseySplit G S
    (S, res.1, res.2) :: cliqueRemovalTraceAux G (S \ res.1)
  else
    []
termination_by S.card
decreasing_by
  have hsub := (ramseySplit_subset G S).1
  have hpos := (ramseySplit_nonempty_pos G h).1
  have hne : (ramseySplit G S).1.Nonempty := Finset.card_pos.mp hpos
  exact Finset.card_lt_card (Finset.sdiff_ssubset hsub hne)

/-- Full `CliqueRemoval` trace starting from `Finset.univ`. -/
def cliqueRemovalTrace {n : Nat} (G : BHGraph n) :
    List (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :=
  cliqueRemovalTraceAux G Finset.univ

/-- Select the largest independent set produced along a `CliqueRemoval` trace. -/
def bestIndepSet {n : Nat} :
    List (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) → Finset (Fin n)
  | [] => ∅
  | (_, _, I) :: rest =>
      let b := bestIndepSet rest
      if b.card ≤ I.card then I else b

/-- Subset version of Boppana–Halldórsson `CliqueRemoval` returning the largest independent set
found while iteratively removing cliques from `S`. -/
def cliqueRemovalOn {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  bestIndepSet (cliqueRemovalTraceAux G S)

/-- Boppana–Halldórsson `CliqueRemoval` algorithm on `G : BHGraph n`. -/
def cliqueRemoval {n : Nat} (G : BHGraph n) : Finset (Fin n) :=
  cliqueRemovalOn G Finset.univ

/-- Total elementary adjacency-query count of `cliqueRemovalTraceAux G S`. -/
def cliqueRemovalWorkAux {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) : Nat :=
  if h : S.Nonempty then
    let _ := h
    ramseySplitWork G S + cliqueRemovalWorkAux G (S \ (ramseySplit G S).1)
  else
    0
termination_by S.card
decreasing_by
  have hsub := (ramseySplit_subset G S).1
  have hpos := (ramseySplit_nonempty_pos G h).1
  have hne : (ramseySplit G S).1.Nonempty := Finset.card_pos.mp hpos
  exact Finset.card_lt_card (Finset.sdiff_ssubset hsub hne)

/-- Total elementary adjacency-query count of `cliqueRemoval G`. -/
def cliqueRemovalWork {n : Nat} (G : BHGraph n) : Nat :=
  cliqueRemovalWorkAux G Finset.univ

/-- Base case: `cliqueRemovalTraceAux G ∅ = []`. -/
theorem cliqueRemovalTraceAux_empty {n : Nat} (G : BHGraph n) :
    cliqueRemovalTraceAux G ∅ = [] := by
  rw [cliqueRemovalTraceAux]
  simp

/-- Structural invariants of `cliqueRemovalTraceAux G S`: length, element specifications, strictly
decreasing remaining-set sizes, exact clique-size sum `S.card`, and the clique-cover upper bound
on every independent set `I* ⊆ S`. -/
theorem cliqueRemovalTraceAux_spec {n : Nat} (G : BHGraph n) :
    ∀ (m : Nat) (S : Finset (Fin n)), S.card = m →
      let T := cliqueRemovalTraceAux G S
      T.length ≤ S.card ∧
      (∀ e ∈ T, e.1.Nonempty ∧ e.1 ⊆ S ∧ (e.2.1, e.2.2) = ramseySplit G e.1 ∧
        e.2.1 ⊆ e.1 ∧ e.2.2 ⊆ e.1 ∧ 1 ≤ e.2.1.card ∧ 1 ≤ e.2.2.card ∧
        IsClique G e.2.1 ∧ IsIndepSet G e.2.2 ∧
        e.1.card + 1 ≤ Nat.choose (e.2.1.card + e.2.2.card) e.2.1.card) ∧
      (T.map (fun e => e.1.card)).Pairwise (· > ·) ∧
      (T.map (fun e => e.2.1.card)).sum = S.card ∧
      (∀ Istar : Finset (Fin n), Istar ⊆ S → IsIndepSet G Istar → Istar.card ≤ T.length) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro S hm
      by_cases h : S.Nonempty
      · set res := ramseySplit G S
        have hsub1 : res.1 ⊆ S := (ramseySplit_subset G S).1
        have hsub2 : res.2 ⊆ S := (ramseySplit_subset G S).2
        have hcliq : IsClique G res.1 := ramseySplit_isClique G S
        have hind : IsIndepSet G res.2 := ramseySplit_isIndepSet G S
        have hpos := ramseySplit_nonempty_pos G h
        have hbin := ramseySplit_choose_bound G S
        have hneC : res.1.Nonempty := by
          dsimp only [res]
          exact Finset.card_pos.mp hpos.1
        have hlt_card : (S \ res.1).card < m := by
          rw [← hm]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hsub1 hneC)
        obtain ⟨ih_len, ih_mem, ih_dec, ih_sum, ih_cov⟩ := ih _ hlt_card (S \ res.1) rfl
        have hdiff_card : (S \ res.1).card = S.card - res.1.card := Finset.card_sdiff_of_subset hsub1
        have hC_le_S : res.1.card ≤ S.card := Finset.card_le_card hsub1
        have hT_eq : cliqueRemovalTraceAux G S =
            (S, res.1, res.2) :: cliqueRemovalTraceAux G (S \ res.1) := by
          rw [cliqueRemovalTraceAux]
          split_ifs
          rfl
        rw [hT_eq]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · refine ⟨h, Finset.Subset.refl _, ?_, hsub1, hsub2, hpos.1, hpos.2, hcliq, hind, hbin⟩
            exact Prod.ext rfl rfl
          · obtain ⟨hs1, hs_sub, hsp, hc_sub, hi_sub, hc_pos, hi_pos, hc, hi, hb⟩ := ih_mem e he'
            exact ⟨hs1, hs_sub.trans Finset.sdiff_subset, hsp, hc_sub, hi_sub, hc_pos, hi_pos,
              hc, hi, hb⟩
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun k hk => ?_, ih_dec⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
          have he_sub := (ih_mem e he).2.1
          have he_le : e.1.card ≤ (S \ res.1).card := Finset.card_le_card he_sub
          have hlt_S : (S \ res.1).card < S.card := by
            rw [← hm] at hlt_card
            exact hlt_card
          omega
        · simp only [List.map_cons, List.sum_cons, ih_sum, hdiff_card]
          omega
        · intro Istar hI_sub hI_ind
          have hI_cov : Istar ⊆ (Istar ∩ res.1) ∪ (Istar ∩ (S \ res.1)) := by
            intro v hv
            by_cases hvC : v ∈ res.1
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvC⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨hI_sub hv, hvC⟩⟩)
          have h1 : (Istar ∩ res.1).card ≤ 1 :=
            card_inter_le_one_of_isIndepSet_of_isClique hI_ind hcliq
          have h2 : (Istar ∩ (S \ res.1)).card ≤ (cliqueRemovalTraceAux G (S \ res.1)).length :=
            ih_cov (Istar ∩ (S \ res.1)) Finset.inter_subset_right
              (isIndepSet_subset Finset.inter_subset_left hI_ind)
          have hcard_un : Istar.card ≤
              (Istar ∩ res.1).card + (Istar ∩ (S \ res.1)).card :=
            (Finset.card_le_card hI_cov).trans (Finset.card_union_le _ _)
          simp only [List.length_cons]
          omega
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst hS0
        rw [cliqueRemovalTraceAux_empty]
        refine ⟨by simp, ?_, ?_, ?_, ?_⟩
        · intro _ he; cases he
        · simp
        · simp
        · intro Istar hsub _
          rw [Finset.subset_empty.mp hsub]
          simp

/-- Every trace entry of `cliqueRemovalTraceAux G S` corresponds to a valid `ramseySplit` call. -/
theorem cliqueRemovalTraceAux_mem_spec {n : Nat} (G : BHGraph n) {S : Finset (Fin n)}
    {e : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)}
    (he : e ∈ cliqueRemovalTraceAux G S) :
    e.1.Nonempty ∧ e.1 ⊆ S ∧ (e.2.1, e.2.2) = ramseySplit G e.1 ∧
      e.2.1 ⊆ e.1 ∧ e.2.2 ⊆ e.1 ∧ 1 ≤ e.2.1.card ∧ 1 ≤ e.2.2.card ∧
      IsClique G e.2.1 ∧ IsIndepSet G e.2.2 ∧
      e.1.card + 1 ≤ Nat.choose (e.2.1.card + e.2.2.card) e.2.1.card :=
  (cliqueRemovalTraceAux_spec G S.card S rfl).2.1 e he

/-- Invariants of `bestIndepSet`: every element's independent set has size at most `bestIndepSet T`,
and if all entries in `T` are valid independent sets inside `S`, so is `bestIndepSet T`. -/
theorem bestIndepSet_spec {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    ∀ T : List (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)),
      (∀ e ∈ T, e.2.2 ⊆ S ∧ 1 ≤ e.2.2.card ∧ IsIndepSet G e.2.2) →
      bestIndepSet T ⊆ S ∧ IsIndepSet G (bestIndepSet T) ∧
      (T ≠ [] → 1 ≤ (bestIndepSet T).card) ∧
      (∀ e ∈ T, e.2.2.card ≤ (bestIndepSet T).card)
  | [], _ => by
      refine ⟨Finset.empty_subset _, isIndepSet_empty G, fun h => absurd rfl h,
        fun _ he => by cases he⟩
  | (S', C', I') :: rest, hT => by
      have hfirst := hT (S', C', I') List.mem_cons_self
      have ih := bestIndepSet_spec G S rest (fun e he => hT e (List.mem_cons_of_mem _ he))
      dsimp only [bestIndepSet]
      split_ifs with hle
      · refine ⟨hfirst.1, hfirst.2.2, fun _ => hfirst.2.1, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he'
        · exact Nat.le_refl _
        · exact (ih.2.2.2 e he').trans hle
      · have hI1 : 1 ≤ I'.card := hfirst.2.1
        refine ⟨ih.1, ih.2.1, fun _ => hI1.trans (by omega), fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he'
        · dsimp only
          omega
        · exact ih.2.2.2 e he'

/-- `cliqueRemovalOn G S` produces a valid independent set inside `S`, maximal among all `I_t`
in the trace, with `1 ≤ card` whenever `S.Nonempty`. -/
theorem cliqueRemovalOn_spec {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    cliqueRemovalOn G S ⊆ S ∧
    IsIndepSet G (cliqueRemovalOn G S) ∧
    (cliqueRemovalOn G S).card ≤ indepNumberOn G S ∧
    (S.Nonempty → 1 ≤ (cliqueRemovalOn G S).card) ∧
    (∀ e ∈ cliqueRemovalTraceAux G S, e.2.2.card ≤ (cliqueRemovalOn G S).card) := by
  have hspec := cliqueRemovalTraceAux_spec G S.card S rfl
  have hbest := bestIndepSet_spec G S (cliqueRemovalTraceAux G S) (fun e he => by
    have hmem := hspec.2.1 e he
    exact ⟨hmem.2.2.2.2.1.trans hmem.2.1, hmem.2.2.2.2.2.2.1, hmem.2.2.2.2.2.2.2.2.1⟩)
  refine ⟨hbest.1, hbest.2.1, card_le_indepNumberOn hbest.1 hbest.2.1, fun hSne => ?_,
    hbest.2.2.2⟩
  refine hbest.2.2.1 ?_
  rw [cliqueRemovalTraceAux]
  split_ifs
  exact List.cons_ne_nil _ _

/-- `cliqueRemoval G` produces a valid independent set of `G` with `1 ≤ card` when `1 ≤ n`. -/
theorem cliqueRemoval_valid {n : Nat} (G : BHGraph n) :
    IsIndepSet G (cliqueRemoval G) ∧
    (cliqueRemoval G).card ≤ indepNumber G ∧
    (1 ≤ n → 1 ≤ (cliqueRemoval G).card) := by
  have h := cliqueRemovalOn_spec G Finset.univ
  refine ⟨h.2.1, h.2.2.1, fun hn => h.2.2.2.1 ⟨⟨0, hn⟩, Finset.mem_univ _⟩⟩

/-- Clique-cover upper bound: `indepNumberOn G S ≤ (cliqueRemovalTraceAux G S).length`. -/
theorem indepNumberOn_le_trace_length {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    indepNumberOn G S ≤ (cliqueRemovalTraceAux G S).length := by
  obtain ⟨Istar, hsub, hI, hcard⟩ := exists_indepSet_card_eq_indepNumberOn G S
  rw [← hcard]
  exact (cliqueRemovalTraceAux_spec G S.card S rfl).2.2.2.2 Istar hsub hI

/-- Global clique-cover upper bound: `indepNumber G ≤ (cliqueRemovalTrace G).length`. -/
theorem indepNumber_le_cliqueRemovalTrace_length {n : Nat} (G : BHGraph n) :
    indepNumber G ≤ (cliqueRemovalTrace G).length :=
  indepNumberOn_le_trace_length G Finset.univ

/-- Trace-length bound: `(cliqueRemovalTrace G).length ≤ n`. -/
theorem cliqueRemovalTrace_length_le {n : Nat} (G : BHGraph n) :
    (cliqueRemovalTrace G).length ≤ n := by
  have h := (cliqueRemovalTraceAux_spec G Finset.univ.card Finset.univ rfl).1
  simpa [cliqueRemovalTrace] using h

/-- Cubic adjacency-query bound `cliqueRemovalWorkAux G S ≤ S.card ^ 3`. -/
theorem cliqueRemovalWorkAux_le_cube {n : Nat} (G : BHGraph n) :
    ∀ (m : Nat) (S : Finset (Fin n)), S.card = m →
      cliqueRemovalWorkAux G S ≤ S.card ^ 3 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro S hm
      by_cases h : S.Nonempty
      · have hsub1 : (ramseySplit G S).1 ⊆ S := (ramseySplit_subset G S).1
        have hpos1 : 1 ≤ (ramseySplit G S).1.card := (ramseySplit_nonempty_pos G h).1
        have hneC : (ramseySplit G S).1.Nonempty := Finset.card_pos.mp (by omega)
        have hlt : (S \ (ramseySplit G S).1).card < m := by
          rw [← hm]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hsub1 hneC)
        have ih_rem := ih _ hlt (S \ (ramseySplit G S).1) rfl
        have hdiff : (S \ (ramseySplit G S).1).card ≤ S.card - 1 := by
          rw [Finset.card_sdiff_of_subset hsub1]
          omega
        have hcube : (S \ (ramseySplit G S).1).card ^ 3 ≤ (S.card - 1) ^ 3 :=
          Nat.pow_le_pow_left hdiff 3
        have hw : ramseySplitWork G S ≤ S.card ^ 2 := ramseySplitWork_le_sq G S
        have hSpos : 1 ≤ S.card := Finset.card_pos.mpr h
        have halg : S.card ^ 2 + (S.card - 1) ^ 3 ≤ S.card ^ 3 := by
          zify [hSpos]
          have : 0 ≤ (S.card : Int) - 1 := by omega
          nlinarith
        rw [cliqueRemovalWorkAux]
        split_ifs
        dsimp only
        omega
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst hS0
        rw [cliqueRemovalWorkAux]
        simp

/-- Global cubic adjacency-query bound `cliqueRemovalWork G ≤ n ^ 3`. -/
theorem cliqueRemovalWork_le_cube {n : Nat} (G : BHGraph n) :
    cliqueRemovalWork G ≤ n ^ 3 := by
  have h := cliqueRemovalWorkAux_le_cube G Finset.univ.card Finset.univ rfl
  simpa [cliqueRemovalWork] using h

/-! ## Section 2: Unconditional `O(n / log² n)` & `O(n / log n)` Performance Ratios -/

/-- Any strictly decreasing list of positive natural numbers has head at least its length. -/
theorem strict_decreasing_pos_list_head_ge_length :
    ∀ L : List Nat, L.Pairwise (· > ·) → (∀ x ∈ L, 1 ≤ x) → L.length ≤ L.headD 0
  | [], _, _ => by simp
  | x :: [], _, hpos => by
      simpa using hpos x List.mem_cons_self
  | x :: y :: rest, hp, hpos => by
      have hp_cons := List.pairwise_cons.mp hp
      have hxy : x > y := hp_cons.1 y List.mem_cons_self
      have ih := strict_decreasing_pos_list_head_ge_length (y :: rest) hp_cons.2
        (fun z hz => hpos z (List.mem_cons_of_mem _ hz))
      simp only [List.length_cons, List.headD_cons] at ih ⊢
      omega

/-- Elementary floor-based bound `(Real.logb 2 x) ^ 2 ≤ 16 * Real.sqrt x` for all `1 ≤ x`. -/
theorem real_logb2_sq_le_sixteen_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.logb 2 x) ^ 2 ≤ 16 * Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  set y := (1 / 2 : ℝ) * Real.logb 2 x
  have hy_nn : 0 ≤ y := by
    have hlog_nn : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
    dsimp only [y]; positivity
  let m := Nat.floor y
  have hym : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
  have hmy : (m : ℝ) ≤ y := Nat.floor_le hy_nn
  have hm_nat : (m + 1) ^ 2 ≤ 4 * 2 ^ m := by
    match m with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | m' + 4 =>
        have hpow := nat_succ_sq_le_two_mul_two_pow (m' + 4) (by omega)
        omega
  have hm_real : ((m : ℝ) + 1) ^ 2 ≤ 4 * (2 : ℝ) ^ m := by
    exact_mod_cast hm_nat
  have h2my : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ y := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hmy
  have hy_sq : y ^ 2 ≤ 4 * (2 : ℝ) ^ y := by
    have h1 : y ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
    linarith
  have h2y_sqrt : (2 : ℝ) ^ y = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    have hx_eq : x = (2 : ℝ) ^ (Real.logb 2 x) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hxpos).symm
    conv_rhs => rw [hx_eq]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    dsimp only [y]
    ring
  rw [h2y_sqrt] at hy_sq
  have hlog_eq : (Real.logb 2 x) ^ 2 = 4 * y ^ 2 := by
    dsimp only [y]; ring
  linarith

/-- Elementary bound `Real.logb 2 x ≤ 4 * Real.sqrt x` for all `1 ≤ x`. -/
theorem real_logb2_le_four_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ 4 * Real.sqrt x := by
  have hsq := real_logb2_sq_le_sixteen_sqrt hx
  have hnn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have h1 : 1 ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hsqrt_le : Real.sqrt x ≤ x := by
    nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ x)]
  have h2 : (Real.logb 2 x) ^ 2 ≤ (4 * Real.sqrt x) ^ 2 := by
    have : 16 * Real.sqrt x ≤ 16 * x := by linarith
    nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ x)]
  nlinarith

/-- Partitioning a list by complementary Boolean predicates preserves total length. -/
theorem list_filter_length_add_neg {α : Type} (p q : α → Bool)
    (hneg : ∀ a, q a = !(p a)) :
    ∀ L : List α, L.length = (L.filter p).length + (L.filter q).length
  | [] => rfl
  | hd :: tl => by
      have ih := list_filter_length_add_neg p q hneg tl
      cases hp : p hd with
      | true =>
          have hq : q hd = false := by rw [hneg, hp]; rfl
          simp [hp, hq]
          omega
      | false =>
          have hq : q hd = true := by rw [hneg, hp]; rfl
          simp [hp, hq]
          omega

/-- Shared bound on the number of light iterations (`|S_t| < √|S|`) in `cliqueRemovalTraceAux G S`. -/
theorem trace_light_length_sq_le {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    let T := cliqueRemovalTraceAux G S
    let pLight : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) → Bool :=
      fun e => decide (e.1.card ^ 2 < S.card)
    ((T.filter pLight).length : ℝ) ^ 2 ≤ (S.card : ℝ) := by
  dsimp only
  set T := cliqueRemovalTraceAux G S
  set pLight : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) → Bool :=
    fun e => decide (e.1.card ^ 2 < S.card)
  set light := T.filter pLight
  by_cases hl0 : light.length = 0
  · rw [hl0]; simp
  · have hspec := cliqueRemovalTraceAux_spec G S.card S rfl
    have hdec_light : (light.map fun e => e.1.card).Pairwise (· > ·) :=
      hspec.2.2.1.sublist ((List.filter_sublist (l := T) (p := pLight)).map (fun e => e.1.card))
    have hpos_light : ∀ x ∈ light.map (fun e => e.1.card), 1 ≤ x := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact Finset.card_pos.mpr (hspec.2.1 e (List.mem_of_mem_filter he)).1
    have hhead := strict_decreasing_pos_list_head_ge_length _ hdec_light hpos_light
    have hhead_mem : (light.map fun e => e.1.card).headD 0 ∈ light.map (fun e => e.1.card) := by
      cases hL : light.map (fun e => e.1.card) with
      | nil => exact absurd (by simpa using congrArg List.length hL) hl0
      | cons hd tl => simp
    obtain ⟨e₀, he₀, hcard₀⟩ := List.mem_map.mp hhead_mem
    have hlt_S : e₀.1.card ^ 2 < S.card := by
      simpa [pLight] using (List.mem_filter.mp he₀).2
    have hlen_map : (light.map fun e => e.1.card).length = light.length := List.length_map _
    rw [hlen_map, ← hcard₀] at hhead
    exact_mod_cast (lt_of_le_of_lt (Nat.pow_le_pow_left hhead 2) hlt_S).le

/-- Real sum upper bound for any filtered sublist of `cliqueRemovalTraceAux G S`. -/
theorem trace_filter_clique_sum_le {n : Nat} (G : BHGraph n) (S : Finset (Fin n))
    (p : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) → Bool) :
    (((cliqueRemovalTraceAux G S).filter p).map fun e => (e.2.1.card : ℝ)).sum ≤ (S.card : ℝ) := by
  have hnat : (((cliqueRemovalTraceAux G S).filter p).map fun e => e.2.1.card).sum ≤ S.card := by
    have hsub : ((cliqueRemovalTraceAux G S).filter p).Sublist (cliqueRemovalTraceAux G S) :=
      List.filter_sublist
    have hmap : (((cliqueRemovalTraceAux G S).filter p).map fun e => e.2.1.card).Sublist
        ((cliqueRemovalTraceAux G S).map fun e => e.2.1.card) := hsub.map _
    have hle := hmap.sum_le_sum (fun _ _ => Nat.zero_le _)
    have hsum := (cliqueRemovalTraceAux_spec G S.card S rfl).2.2.2.1
    omega
  have hcast :
      ((((cliqueRemovalTraceAux G S).filter p).map fun e => e.2.1.card : List Nat).sum : ℝ) =
      (((cliqueRemovalTraceAux G S).filter p).map fun e => (e.2.1.card : ℝ)).sum := by
    clear hnat
    induction (cliqueRemovalTraceAux G S).filter p with
    | nil => simp
    | cons hd tl ih => simp [ih]
  rw [← hcast]
  exact_mod_cast hnat

/-- Core `O(|S| / (log₂ |S|)²)` clique-cover bound on `cliqueRemovalTraceAux G S`:
for every `S` with `2 ≤ S.card`,
`(cliqueRemovalTraceAux G S).length * (Real.logb 2 S.card) ^ 2 ≤ 80 * k * S.card`. -/
theorem cliqueRemovalTraceAux_len_mul_log_sq_le {n : Nat} (G : BHGraph n) (S : Finset (Fin n))
    (hS2 : 2 ≤ S.card) :
    ((cliqueRemovalTraceAux G S).length : ℝ) * (Real.logb 2 (S.card : ℝ)) ^ 2 ≤
      80 * ((cliqueRemovalOn G S).card : ℝ) * (S.card : ℝ) := by
  set T := cliqueRemovalTraceAux G S
  set k := (cliqueRemovalOn G S).card
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hk1 : 1 ≤ k := (cliqueRemovalOn_spec G S).2.2.2.1 hSne
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hS_real : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by linarith
  have hlog1 : 1 ≤ Real.logb 2 (S.card : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hS_real
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  by_cases hS4 : S.card < 4
  · have hlen_le : T.length ≤ S.card := (cliqueRemovalTraceAux_spec G S.card S rfl).1
    have hlen_real : (T.length : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hlen_le
    have hS_lt4 : (S.card : ℝ) < 4 := by exact_mod_cast hS4
    have hlog_lt2 : Real.logb 2 (S.card : ℝ) < 2 := by
      have h2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      have h1 := (Real.logb_lt_iff_lt_rpow (b := 2) (by norm_num) hS_pos).mpr
        (by rw [← h2]; exact hS_lt4)
      exact h1
    have hlog_sq_lt4 : (Real.logb 2 (S.card : ℝ)) ^ 2 < 4 := by nlinarith
    have h1 : (T.length : ℝ) * (Real.logb 2 (S.card : ℝ)) ^ 2 ≤ (S.card : ℝ) * 4 := by
      nlinarith
    have h2 : (S.card : ℝ) * 4 ≤ 80 * (k : ℝ) * (S.card : ℝ) := by nlinarith
    exact h1.trans h2
  · have hS4' : 4 ≤ S.card := Nat.le_of_not_lt hS4
    have hS4_real : (4 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS4'
    have hlog2 : 2 ≤ Real.logb 2 (S.card : ℝ) := by
      have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hS4_real
      have h4_eq : (4 : ℝ) = (2 : ℝ) ^ ((2 : Nat) : ℝ) := by norm_num
      rw [h4_eq, Real.logb_rpow (by norm_num) (by norm_num)] at h2
      norm_num at h2
      exact h2
    let pHeavy : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) → Bool :=
      fun e => decide (S.card ≤ e.1.card ^ 2)
    let pLight : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) → Bool :=
      fun e => decide (e.1.card ^ 2 < S.card)
    let heavy := T.filter pHeavy
    let light := T.filter pLight
    have hlen_split : T.length = heavy.length + light.length :=
      list_filter_length_add_neg pHeavy pLight (fun e => by
        dsimp only [pLight, pHeavy]
        cases hdec : decide (S.card ≤ e.1.card ^ 2) with
        | true => simp [Nat.not_lt.mpr (of_decide_eq_true hdec)]
        | false => simp [Nat.lt_of_not_ge (of_decide_eq_false hdec)]) T
    have hlight_sq : (light.length : ℝ) ^ 2 ≤ (S.card : ℝ) :=
      trace_light_length_sq_le G S
    have hlight_sqrt : (light.length : ℝ) ≤ Real.sqrt (S.card : ℝ) :=
      Real.le_sqrt_of_sq_le hlight_sq
    have hlight_term : (light.length : ℝ) * (Real.logb 2 (S.card : ℝ)) ^ 2 ≤
        16 * (k : ℝ) * (S.card : ℝ) := by
      have hlog_sq := real_logb2_sq_le_sixteen_sqrt (by linarith : (1 : ℝ) ≤ (S.card : ℝ))
      have h1 : (light.length : ℝ) * (Real.logb 2 (S.card : ℝ)) ^ 2 ≤
          Real.sqrt (S.card : ℝ) * (16 * Real.sqrt (S.card : ℝ)) :=
        mul_le_mul hlight_sqrt hlog_sq (by positivity) (Real.sqrt_nonneg _)
      have hsq : Real.sqrt (S.card : ℝ) * Real.sqrt (S.card : ℝ) = (S.card : ℝ) :=
        Real.mul_self_sqrt hS_pos.le
      have h2 : Real.sqrt (S.card : ℝ) * (16 * Real.sqrt (S.card : ℝ)) = 16 * (S.card : ℝ) := by
        linarith
      have h3 : 16 * (S.card : ℝ) ≤ 16 * (k : ℝ) * (S.card : ℝ) := by nlinarith
      exact h1.trans (h2.trans_le h3)
    -- Bound heavy iterations: heavy.length * (log₂ |S|)² ≤ 64 * k * |S|
    have hheavy_elem : ∀ e ∈ heavy,
        (Real.logb 2 (S.card : ℝ)) ^ 2 ≤ 64 * (k : ℝ) * (e.2.1.card : ℝ) := by
      intro e he
      have heT := List.mem_of_mem_filter he
      have he_spec := cliqueRemovalTraceAux_mem_spec G heT
      have he_heavy : S.card ≤ e.1.card ^ 2 := by
        simpa [pHeavy] using (List.mem_filter.mp he).2
      have hk_le : e.2.2.card ≤ k := (cliqueRemovalOn_spec G S).2.2.2.2 e heT
      have hc1 : 1 ≤ e.2.1.card := he_spec.2.2.2.2.2.1
      have hchoose_le : Nat.choose (e.2.1.card + e.2.2.card) e.2.1.card ≤
          Nat.choose (e.2.1.card + k) e.2.1.card :=
        choose_add_mono (Nat.le_refl _) hk_le
      have hbin_e : e.1.card ≤ Nat.choose (e.2.1.card + k) e.2.1.card := by
        have hb := he_spec.2.2.2.2.2.2.2.2.2
        omega
      set L := (1 / 2 : ℝ) * Real.logb 2 (S.card : ℝ)
      have hL1 : 1 ≤ L := by dsimp only [L]; linarith
      have h2L : (2 : ℝ) ^ L = Real.sqrt (S.card : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have hx_eq : (S.card : ℝ) = (2 : ℝ) ^ (Real.logb 2 (S.card : ℝ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) hS_pos).symm
        conv_rhs => rw [hx_eq]
        rw [← Real.rpow_mul (by norm_num)]
        congr 1
        dsimp only [L]
        ring
      have hsqrt_le : Real.sqrt (S.card : ℝ) ≤ (e.1.card : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast he_heavy⟩
      have hbin_real : (2 : ℝ) ^ L ≤ (Nat.choose (e.2.1.card + k) e.2.1.card : ℝ) := by
        rw [h2L]
        exact hsqrt_le.trans (by exact_mod_cast hbin_e)
      have htrade := choose_ge_two_pow_mul_ge hc1 hk1 hL1 hbin_real
      have hL_sq : L ^ 2 = (1 / 4 : ℝ) * (Real.logb 2 (S.card : ℝ)) ^ 2 := by
        dsimp only [L]; ring
      linarith
    have hheavy_sum_le :
        (heavy.length : ℝ) * (Real.logb 2 (S.card : ℝ)) ^ 2 ≤
          64 * (k : ℝ) * (heavy.map fun e => (e.2.1.card : ℝ)).sum := by
      have hsum_bound : ∀ L_list : List (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)),
          (∀ e ∈ L_list, (Real.logb 2 (S.card : ℝ)) ^ 2 ≤ 64 * (k : ℝ) * (e.2.1.card : ℝ)) →
          (L_list.length : ℝ) * (Real.logb 2 (S.card : ℝ)) ^ 2 ≤
            64 * (k : ℝ) * (L_list.map fun e => (e.2.1.card : ℝ)).sum := by
        intro L_list hL_mem
        induction L_list with
        | nil => simp
        | cons hd tl ih =>
            have hhd := hL_mem hd List.mem_cons_self
            have htl := ih (fun e he => hL_mem e (List.mem_cons_of_mem _ he))
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
            linarith
      exact hsum_bound heavy hheavy_elem
    have hheavy_term : (heavy.length : ℝ) * (Real.logb 2 (S.card : ℝ)) ^ 2 ≤
        64 * (k : ℝ) * (S.card : ℝ) := by
      have hsum_S := trace_filter_clique_sum_le G S pHeavy
      have hmul : 64 * (k : ℝ) * (heavy.map fun e => (e.2.1.card : ℝ)).sum ≤
          64 * (k : ℝ) * (S.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_S (by positivity)
      exact hheavy_sum_le.trans hmul
    rw [hlen_split, Nat.cast_add, add_mul]
    linarith

/-- **Unconditional `O(|S| / (log₂ |S|)²)` Subset Approximation Guarantee:**
for any `S` with `2 ≤ S.card`, `indepNumberOn G S / |cliqueRemovalOn G S| ≤ 80 · |S| / (log₂ |S|)²`. -/
theorem cliqueRemovalOn_approx_ratio {n : Nat} (G : BHGraph n) {S : Finset (Fin n)}
    (hS2 : 2 ≤ S.card) :
    ((indepNumberOn G S : ℝ) / ((cliqueRemovalOn G S).card : ℝ)) ≤
      80 * (S.card : ℝ) / (Real.logb 2 (S.card : ℝ)) ^ 2 := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hk1 : 1 ≤ (cliqueRemovalOn G S).card := (cliqueRemovalOn_spec G S).2.2.2.1 hSne
  have hkpos : (0 : ℝ) < ((cliqueRemovalOn G S).card : ℝ) := by exact_mod_cast hk1
  have hS_real : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
  have hlog1 : 1 ≤ Real.logb 2 (S.card : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hS_real
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hlog_sq_pos : 0 < (Real.logb 2 (S.card : ℝ)) ^ 2 := by positivity
  have hcov : (indepNumberOn G S : ℝ) ≤ ((cliqueRemovalTraceAux G S).length : ℝ) := by
    exact_mod_cast indepNumberOn_le_trace_length G S
  have hmain := cliqueRemovalTraceAux_len_mul_log_sq_le G S hS2
  have h1 : (indepNumberOn G S : ℝ) * (Real.logb 2 (S.card : ℝ)) ^ 2 ≤
      80 * ((cliqueRemovalOn G S).card : ℝ) * (S.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hcov hlog_sq_pos.le).trans hmain
  rw [div_le_div_iff₀ hkpos hlog_sq_pos]
  linarith

/-- **Boppana–Halldórsson (1992) Unconditional `O(n / log² n)` Approximation Ratio (`cliqueRemoval`):**
for every graph `G : BHGraph n` with `n ≥ 2`, `α(G) / |cliqueRemoval G| ≤ 80 · n / (log₂ n)²`. -/
theorem cliqueRemoval_approx_ratio {n : Nat} (hn : 2 ≤ n) (G : BHGraph n) :
    ((indepNumber G : ℝ) / ((cliqueRemoval G).card : ℝ)) ≤
      80 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 := by
  have h := cliqueRemovalOn_approx_ratio G (S := Finset.univ) (by simpa using hn)
  simpa [cliqueRemoval, indepNumber] using h

/-- Direct `O(|S| / log₂ |S|)` logarithmic bound on `cliqueRemovalOn G S` proved purely from
`ramseySplit_sum_log_real` (`|C_t| + |I_t| > log₂ |S_t| + 1`), highlighting the quadratic
improvement from `O(n / log n)` to `O(n / log² n)` given by the binomial trade-off. -/
theorem cliqueRemovalOn_weak_log_approx {n : Nat} (G : BHGraph n) {S : Finset (Fin n)}
    (hS2 : 2 ≤ S.card) :
    ((indepNumberOn G S : ℝ) / ((cliqueRemovalOn G S).card : ℝ)) ≤
      12 * (S.card : ℝ) / Real.logb 2 (S.card : ℝ) := by
  set T := cliqueRemovalTraceAux G S
  set k := (cliqueRemovalOn G S).card
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hk1 : 1 ≤ k := (cliqueRemovalOn_spec G S).2.2.2.1 hSne
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hS_real : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by linarith
  have hlog1 : 1 ≤ Real.logb 2 (S.card : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hS_real
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hcov : (indepNumberOn G S : ℝ) ≤ (T.length : ℝ) := by
    exact_mod_cast indepNumberOn_le_trace_length G S
  have hα_le : (indepNumberOn G S : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast indepNumberOn_le_card G S
  by_cases hk_big : (1 / 4 : ℝ) * Real.logb 2 (S.card : ℝ) ≤ (k : ℝ)
  · rw [div_le_div_iff₀ hkpos (by linarith)]
    nlinarith
  · have hk_lt : (k : ℝ) < (1 / 4 : ℝ) * Real.logb 2 (S.card : ℝ) := lt_of_not_ge hk_big
    let pHeavy : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) → Bool :=
      fun e => decide (S.card ≤ e.1.card ^ 2)
    let pLight : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) → Bool :=
      fun e => decide (e.1.card ^ 2 < S.card)
    let heavy := T.filter pHeavy
    let light := T.filter pLight
    have hlen_split : T.length = heavy.length + light.length :=
      list_filter_length_add_neg pHeavy pLight (fun e => by
        dsimp only [pLight, pHeavy]
        cases hdec : decide (S.card ≤ e.1.card ^ 2) with
        | true => simp [Nat.not_lt.mpr (of_decide_eq_true hdec)]
        | false => simp [Nat.lt_of_not_ge (of_decide_eq_false hdec)]) T
    have hlight_sq : (light.length : ℝ) ^ 2 ≤ (S.card : ℝ) :=
      trace_light_length_sq_le G S
    have hlight_mul : (light.length : ℝ) * Real.logb 2 (S.card : ℝ) ≤ 4 * (S.card : ℝ) := by
      have h1 := Real.le_sqrt_of_sq_le hlight_sq
      have h2 := real_logb2_le_four_sqrt (by linarith : (1 : ℝ) ≤ (S.card : ℝ))
      have h3 : (light.length : ℝ) * Real.logb 2 (S.card : ℝ) ≤
          Real.sqrt (S.card : ℝ) * (4 * Real.sqrt (S.card : ℝ)) :=
        mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)
      have hsq : Real.sqrt (S.card : ℝ) * Real.sqrt (S.card : ℝ) = (S.card : ℝ) :=
        Real.mul_self_sqrt hS_pos.le
      linarith
    have hheavy_elem : ∀ e ∈ heavy,
        (1 / 4 : ℝ) * Real.logb 2 (S.card : ℝ) ≤ (e.2.1.card : ℝ) := by
      intro e he
      have heT := List.mem_of_mem_filter he
      have he_spec := cliqueRemovalTraceAux_mem_spec G heT
      have he_heavy : S.card ≤ e.1.card ^ 2 := by
        simpa [pHeavy] using (List.mem_filter.mp he).2
      have hsum_log := ramseySplit_sum_log_real G he_spec.1
      rw [← he_spec.2.2.1] at hsum_log
      have hsqrt_le : Real.sqrt (S.card : ℝ) ≤ (e.1.card : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast he_heavy⟩
      have hlog_sqrt : Real.logb 2 (Real.sqrt (S.card : ℝ)) ≤ Real.logb 2 (e.1.card : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (Real.sqrt_pos.mpr hS_pos) hsqrt_le
      have hlog_half : Real.logb 2 (Real.sqrt (S.card : ℝ)) = (1 / 2 : ℝ) * Real.logb 2 (S.card : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hS_pos]
      have hk_le : (e.2.2.card : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (cliqueRemovalOn_spec G S).2.2.2.2 e heT
      linarith
    have hheavy_mul :
        (heavy.length : ℝ) * Real.logb 2 (S.card : ℝ) ≤ 4 * (S.card : ℝ) := by
      have hsum_bound : ∀ L_list : List (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)),
          (∀ e ∈ L_list, (1 / 4 : ℝ) * Real.logb 2 (S.card : ℝ) ≤ (e.2.1.card : ℝ)) →
          (L_list.length : ℝ) * ((1 / 4 : ℝ) * Real.logb 2 (S.card : ℝ)) ≤
            (L_list.map fun e => (e.2.1.card : ℝ)).sum := by
        intro L_list hL_mem
        induction L_list with
        | nil => simp
        | cons hd tl ih =>
            have hhd := hL_mem hd List.mem_cons_self
            have htl := ih (fun e he => hL_mem e (List.mem_cons_of_mem _ he))
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
            linarith
      have h1 := hsum_bound heavy hheavy_elem
      have h2 := trace_filter_clique_sum_le G S pHeavy
      linarith
    have hT_mul : (T.length : ℝ) * Real.logb 2 (S.card : ℝ) ≤ 8 * (S.card : ℝ) := by
      rw [hlen_split, Nat.cast_add, add_mul]
      linarith
    have hfinal : (indepNumberOn G S : ℝ) * Real.logb 2 (S.card : ℝ) ≤ 12 * (k : ℝ) * (S.card : ℝ) := by
      have h1 : (indepNumberOn G S : ℝ) * Real.logb 2 (S.card : ℝ) ≤ (T.length : ℝ) * Real.logb 2 (S.card : ℝ) :=
        mul_le_mul_of_nonneg_right hcov (by linarith)
      have h2 : (8 : ℝ) * (S.card : ℝ) ≤ 12 * (k : ℝ) * (S.card : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith
      exact h1.trans (hT_mul.trans h2)
    rw [div_le_div_iff₀ hkpos (by linarith)]
    linarith

/-- Conditional `O(n / log n)` performance ratio for a single `ramseySplit` call whenever the
returned clique is no larger than the returned independent set (`|C| ≤ |I|`). -/
theorem ramseySplit_log_approx_of_clique_le_indep {n : Nat} (hn : 2 ≤ n) (G : BHGraph n)
    (hle : (ramseySplit G Finset.univ).1.card ≤ (ramseySplit G Finset.univ).2.card) :
    (Real.logb 2 (n : ℝ) + 1) / 2 ≤ ((ramseySplit G Finset.univ).2.card : ℝ) ∧
    ((indepNumber G : ℝ) / ((ramseySplit G Finset.univ).2.card : ℝ)) ≤
      2 * (n : ℝ) / (Real.logb 2 (n : ℝ) + 1) := by
  have hSne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.card_pos.mp (by simpa using (by omega : 0 < n))
  have hsum := ramseySplit_sum_log_real G hSne
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hle_real : ((ramseySplit G Finset.univ).1.card : ℝ) ≤
      ((ramseySplit G Finset.univ).2.card : ℝ) := by exact_mod_cast hle
  have hI_ge : (Real.logb 2 (n : ℝ) + 1) / 2 ≤ ((ramseySplit G Finset.univ).2.card : ℝ) := by
    linarith
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hn_real
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hden1 : 0 < Real.logb 2 (n : ℝ) + 1 := by linarith
  have hI_pos : 0 < ((ramseySplit G Finset.univ).2.card : ℝ) := by linarith
  have hα_le : (indepNumber G : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (indepNumber_bounds (by omega) G).2
  refine ⟨hI_ge, ?_⟩
  rw [div_le_div_iff₀ hI_pos hden1]
  nlinarith

/-! ## Section 3: Subgraph-Exclusion Generalization (`K_t`-Free & Triangle-Free Graphs) -/

/-- Exact factor identity `(c + 1) * Nat.choose (c + 1 + i) (c + 1) = (c + 1 + i) * Nat.choose (c + i) c`. -/
theorem succ_mul_choose_add_eq (c i : Nat) :
    (c + 1) * Nat.choose (c + 1 + i) (c + 1) = (c + 1 + i) * Nat.choose (c + i) c := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show c + 1 ≤ c + 1 + i by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show c ≤ c + i by omega)
  have hsub1 : c + 1 + i - (c + 1) = i := by omega
  have hsub2 : c + i - c = i := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hmul_pos : 0 < Nat.factorial c * Nat.factorial i :=
    Nat.mul_pos (Nat.factorial_pos c) (Nat.factorial_pos i)
  have hfac_c : Nat.factorial (c + 1) = (c + 1) * Nat.factorial c := Nat.factorial_succ c
  have hfac_n : Nat.factorial (c + 1 + i) = (c + 1 + i) * Nat.factorial (c + i) := by
    rw [show c + 1 + i = (c + i) + 1 by omega]
    exact Nat.factorial_succ (c + i)
  have hprod :
      ((c + 1) * Nat.choose (c + 1 + i) (c + 1)) * (Nat.factorial c * Nat.factorial i) =
      ((c + 1 + i) * Nat.choose (c + i) c) * (Nat.factorial c * Nat.factorial i) := by
    calc ((c + 1) * Nat.choose (c + 1 + i) (c + 1)) * (Nat.factorial c * Nat.factorial i)
        = Nat.choose (c + 1 + i) (c + 1) * ((c + 1) * Nat.factorial c) * Nat.factorial i := by ring
      _ = Nat.choose (c + 1 + i) (c + 1) * Nat.factorial (c + 1) * Nat.factorial i := by rw [← hfac_c]
      _ = Nat.factorial (c + 1 + i) := h1
      _ = (c + 1 + i) * Nat.factorial (c + i) := hfac_n
      _ = (c + 1 + i) * (Nat.choose (c + i) c * Nat.factorial c * Nat.factorial i) := by rw [← h2]
      _ = ((c + 1 + i) * Nat.choose (c + i) c) * (Nat.factorial c * Nat.factorial i) := by ring
  exact Nat.eq_of_mul_eq_mul_right hmul_pos hprod

/-- Elementary polynomial upper bound `Nat.choose (c + i) c ≤ (i + 1) ^ c` for all `c, i : Nat`. -/
theorem choose_add_le_succ_pow : ∀ (c i : Nat), Nat.choose (c + i) c ≤ (i + 1) ^ c
  | 0, _ => by simp
  | c + 1, i => by
      have ih := choose_add_le_succ_pow c i
      have hid : (c + 1) * Nat.choose (c + 1 + i) (c + 1) =
          (c + 1 + i) * Nat.choose (c + i) c := succ_mul_choose_add_eq c i
      have hfactor : c + 1 + i ≤ (i + 1) * (c + 1) := by nlinarith
      have hbound : (c + 1) * Nat.choose (c + 1 + i) (c + 1) ≤ (c + 1) * (i + 1) ^ (c + 1) := by
        calc (c + 1) * Nat.choose (c + 1 + i) (c + 1)
            = (c + 1 + i) * Nat.choose (c + i) c := hid
          _ ≤ ((i + 1) * (c + 1)) * (i + 1) ^ c := Nat.mul_le_mul hfactor ih
          _ = (c + 1) * (i + 1) ^ (c + 1) := by rw [Nat.pow_succ]; ring
      exact Nat.le_of_mul_le_mul_left hbound (Nat.succ_pos c)

/-- Polynomial-in-`n` independent set guarantee on `K_t`-free subsets (`t ≥ 2`, `S.Nonempty`):
if `G` excludes `K_t`, then `S.card < (2 * I.card) ^ (t - 1)` for `I = (ramseySplit G S).2`
and `I = cliqueRemovalOn G S`. -/
theorem kt_free_ramseySplit_nat_bound {n t : Nat} (ht : 2 ≤ t) {G : BHGraph n}
    (hfree : IsKtFree G t) {S : Finset (Fin n)} (hS : S.Nonempty) :
    S.card < (2 * (ramseySplit G S).2.card) ^ (t - 1) := by
  have hcl : (ramseySplit G S).1.card ≤ t - 1 := by
    have hlt : cliqueNumber G < t := (isKtFree_iff_cliqueNumber_lt G).mp hfree
    have hle := card_le_cliqueNumber (ramseySplit_isClique G S)
    omega
  have hIpos : 1 ≤ (ramseySplit G S).2.card := (ramseySplit_nonempty_pos G hS).2
  have hbin := ramseySplit_choose_bound G S
  have hpoly := choose_add_le_succ_pow (ramseySplit G S).1.card (ramseySplit G S).2.card
  have hpow1 : ((ramseySplit G S).2.card + 1) ^ (ramseySplit G S).1.card ≤
      (2 * (ramseySplit G S).2.card) ^ (ramseySplit G S).1.card :=
    Nat.pow_le_pow_left (by omega) _
  have hpow2 : (2 * (ramseySplit G S).2.card) ^ (ramseySplit G S).1.card ≤
      (2 * (ramseySplit G S).2.card) ^ (t - 1) :=
    Nat.pow_le_pow_right (by omega) hcl
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (hbin.trans (hpoly.trans (hpow1.trans hpow2)))

/-- Subgraph-exclusion `Ω(|S|^{1/(t-1)})` independent-set lower bound on `K_t`-free subsets
(`t ≥ 2`, `S.Nonempty`): `(1 / 2) * |S| ^ (1 / (t - 1)) ≤ |I|`. -/
theorem kt_free_ramseySplit_rpow_bound {n t : Nat} (ht : 2 ≤ t) {G : BHGraph n}
    (hfree : IsKtFree G t) {S : Finset (Fin n)} (hS : S.Nonempty) :
    (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 / ((t : ℝ) - 1)) ≤ ((ramseySplit G S).2.card : ℝ) := by
  have hnat := kt_free_ramseySplit_nat_bound ht hfree hS
  have hreal : (S.card : ℝ) ≤ (2 * ((ramseySplit G S).2.card : ℝ)) ^ (t - 1) := by
    exact_mod_cast hnat.le
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hreal (by positivity : 0 ≤ 1 / ((t : ℝ) - 1))
  have hcast : ((t - 1 : Nat) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  rw [← Real.rpow_natCast, hcast, ← Real.rpow_mul (by positivity)] at hrpow
  have hmul_one : ((t : ℝ) - 1) * (1 / ((t : ℝ) - 1)) = 1 := by
    field_simp
  rw [hmul_one, Real.rpow_one] at hrpow
  linarith

/-- Subgraph-exclusion `Ω(n^{1/(t-1)})` guarantee for `cliqueRemovalOn G S` on `K_t`-free
graphs (`t ≥ 2`, `S.Nonempty`). -/
theorem kt_free_cliqueRemovalOn_rpow_bound {n t : Nat} (ht : 2 ≤ t) {G : BHGraph n}
    (hfree : IsKtFree G t) {S : Finset (Fin n)} (hS : S.Nonempty) :
    (1 / 2 : ℝ) * (S.card : ℝ) ^ (1 / ((t : ℝ) - 1)) ≤ ((cliqueRemovalOn G S).card : ℝ) := by
  have h1 := kt_free_ramseySplit_rpow_bound ht hfree hS
  have hhead_mem : (S, (ramseySplit G S).1, (ramseySplit G S).2) ∈ cliqueRemovalTraceAux G S := by
    rw [cliqueRemovalTraceAux]
    split_ifs
    exact List.mem_cons_self
  have hle : (ramseySplit G S).2.card ≤ (cliqueRemovalOn G S).card :=
    (cliqueRemovalOn_spec G S).2.2.2.2 _ hhead_mem
  have hle_real : ((ramseySplit G S).2.card : ℝ) ≤ ((cliqueRemovalOn G S).card : ℝ) := by
    exact_mod_cast hle
  exact h1.trans hle_real

/-- Exact quadratic bound on triangle-free (`K_3`-free) subsets: `S.card ≤ 2 * |I| ^ 2` for both
`ramseySplit` and `cliqueRemovalOn`. -/
theorem triangle_free_ramseySplit_sq_bound {n : Nat} {G : BHGraph n}
    (hfree : IsKtFree G 3) {S : Finset (Fin n)} (hS : S.Nonempty) :
    S.card ≤ 2 * (ramseySplit G S).2.card ^ 2 ∧
    (1 / 2 : ℝ) * Real.sqrt (S.card : ℝ) ≤ ((ramseySplit G S).2.card : ℝ) := by
  have hcl : (ramseySplit G S).1.card ≤ 2 := by
    have hlt : cliqueNumber G < 3 := (isKtFree_iff_cliqueNumber_lt G).mp hfree
    have hle := card_le_cliqueNumber (ramseySplit_isClique G S)
    omega
  have hCpos : 1 ≤ (ramseySplit G S).1.card := (ramseySplit_nonempty_pos G hS).1
  have hIpos : 1 ≤ (ramseySplit G S).2.card := (ramseySplit_nonempty_pos G hS).2
  have hbin := ramseySplit_choose_bound G S
  set i := (ramseySplit G S).2.card
  have hS_le : S.card ≤ 2 * i ^ 2 := by
    have hch2 : Nat.choose (2 + i) 2 = (i + 2) * (i + 1) / 2 := by
      have hid := succ_mul_choose_add_eq 1 i
      have hid0 : 1 * Nat.choose (1 + i) 1 = (1 + i) * Nat.choose (0 + i) 0 :=
        succ_mul_choose_add_eq 0 i
      simp only [Nat.zero_add, Nat.choose_zero_right, Nat.mul_one, Nat.one_mul] at hid0
      have hid2 : 2 * Nat.choose (2 + i) 2 = (2 + i) * (1 + i) := by
        simpa [hid0] using hid
      have hdiv := congrArg (· / 2) hid2
      simp only [Nat.mul_div_right _ (by decide : 0 < 2)] at hdiv
      rw [hdiv]
      ring_nf
    have hle_c : Nat.choose ((ramseySplit G S).1.card + i) (ramseySplit G S).1.card ≤
        Nat.choose (2 + i) 2 :=
      choose_add_mono hcl (Nat.le_refl _)
    have h2 : S.card + 1 ≤ (i + 2) * (i + 1) / 2 := by
      rw [← hch2]
      exact hbin.trans hle_c
    have hmul2 : 2 * (S.card + 1) ≤ (i + 2) * (i + 1) := by
      have := Nat.mul_le_mul_left 2 h2
      have hdiv := Nat.mul_div_le ((i + 2) * (i + 1)) 2
      omega
    have hi1 : 1 ≤ i := hIpos
    nlinarith
  have hsqrt : (1 / 2 : ℝ) * Real.sqrt (S.card : ℝ) ≤ (i : ℝ) := by
    have hreal : (S.card : ℝ) ≤ (2 * (i : ℝ)) ^ 2 := by
      have : (S.card : ℝ) ≤ 2 * (i : ℝ) ^ 2 := by exact_mod_cast hS_le
      nlinarith
    have hsq := Real.sqrt_le_sqrt hreal
    rw [Real.sqrt_sq (by positivity)] at hsq
    linarith
  exact ⟨hS_le, hsqrt⟩

/-- Triangle-free (`K_3`-free) `Ω(√n)` bound for `cliqueRemoval G`. -/
theorem triangle_free_cliqueRemoval_sqrt_bound {n : Nat} (hn : 1 ≤ n) {G : BHGraph n}
    (hfree : IsKtFree G 3) :
    n ≤ 2 * (cliqueRemoval G).card ^ 2 ∧
    (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤ ((cliqueRemoval G).card : ℝ) := by
  have hSne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨h1, h2⟩ := triangle_free_ramseySplit_sq_bound hfree hSne
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
  have hhead_mem : (Finset.univ, (ramseySplit G Finset.univ).1,
      (ramseySplit G Finset.univ).2) ∈ cliqueRemovalTrace G := by
    dsimp only [cliqueRemovalTrace]
    rw [cliqueRemovalTraceAux]
    split_ifs
    exact List.mem_cons_self
  have hle : (ramseySplit G Finset.univ).2.card ≤ (cliqueRemoval G).card :=
    (cliqueRemovalOn_spec G Finset.univ).2.2.2.2 _ hhead_mem
  have hle_real : ((ramseySplit G Finset.univ).2.card : ℝ) ≤ ((cliqueRemoval G).card : ℝ) := by
    exact_mod_cast hle
  refine ⟨h1.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle 2)), h2.trans hle_real⟩

end PNP.BH92CliqueRemovalApproxCore
