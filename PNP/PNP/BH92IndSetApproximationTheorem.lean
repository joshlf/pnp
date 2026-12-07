/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BH92CliqueRemovalApproxCore
import PNP.PropositionalRamseyCore
import Mathlib.Analysis.MeanInequalities

/-!
# Boppana–Halldórsson Independent-Set & Clique Approximation Theorems and Sharpness

Establishes the flagship unconditional theorems, coloring/Turán corollaries, concrete verified
witnesses, and sharpness lower-bound contrasts of Boppana and Halldórsson (*BIT Numerical
Mathematics* 32(2):180–196, 1992, `doi:10.1007/bf01994876`; *SWAT 1990*, pp. 13–25,
`doi:10.1007/3-540-52846-6_74`):

1. **Flagship Approximation Theorems (`Section 1`):**
   - `bh92_clique_removal_indset_approx`: unconditional deterministic `O(n³)`-query `CliqueRemoval`
     algorithm guaranteeing `α(G) / |I| ≤ 80 · n / (log₂ n)²` for all `n ≥ 2`.
   - `bh92_clique_approx_via_complement`: dual `O(n / log² n)` approximation for Maximum Clique via
     `Gᶜ` (`ω(G) / |C| ≤ 80 · n / (log₂ n)²`).
   - `bh92_kt_free_indset_bound`: `K_t`-free (`Ω(n^{1/(t-1)})`) and triangle-free (`Ω(√n)`) bounds.
2. **Iterated Ramsey Coloring & Turán Greedy Contrast (`Section 2`):**
   - `bh92Coloring`: iteratively peels independent sets via `cliqueRemovalOn`, yielding a proper
     coloring using `≤ (320 · χ + 16) · n / (log₂ n)²` colors whenever `G` is `χ`-colorable
     (`O(n / log n)` when `χ ≤ log₂ n`) and `≤ 4 · n^{1 - 1/(t-1)}` colors on `K_t`-free graphs.
   - `turanGreedyIndepSet`: computable minimum-degree greedy independent set algorithm proving the
     Turán-type bound `n ≤ |I| · (Δ + 1)` on bounded-degree graphs (`bh92_ramsey_coloring_corollary`).
3. **Concrete Verified Witnesses & Sharpness Contrasts (`Section 3`):**
   - Exact verified runs on `K_5`, `C_5`, `K_{3,3}`, the `10`-vertex triangle-free Petersen graph
     (`α = 4`, `3 ≤ |cliqueRemoval petersen| ≤ 4`), and arbitrary disjoint clique unions `m · K_r`
     (`α = |cliqueRemoval| = trace.length = m` for all `m, r ≥ 1`).
   - `greedyMinDeg_fooled_by_clique_plus_sparse`: explicit `(2k + 3)`-vertex family `greedyFoolGraph k`
     where minimum-degree greedy yields only `2` while `α = k` and `cliqueRemoval` achieves `k`.
   - `erdos_ramsey_upper_ceiling_c5` & `erdos_ramsey_algorithmic_ceiling`: exact `C_5` and
     Erdős (1947) counting barriers via `PNP.PropositionalRamseyCore` showing no algorithm can
     guarantee `max(|C|, |I|) ≥ 2 log₂ n` (nor `|C| + |I| ≥ 4 log₂ n`) in general.
-/

set_option autoImplicit false

namespace PNP.BH92IndSetApproximationTheorem

open PNP.BH92RamseySubgraphCore
open PNP.BH92CliqueRemovalApproxCore

/-! ## Section 1: Flagship Approximation Theorems & Subgraph-Exclusion Bounds -/

/-- **Boppana–Halldórsson (1992) Main Independent-Set Approximation Theorem:**
deterministic polynomial-time (`O(n³)` adjacency queries) `cliqueRemoval G` returns a valid
independent set `I` of `G` satisfying `α(G) / |I| ≤ 80 · n / (log₂ n)²` for all `n ≥ 2`. -/
theorem bh92_clique_removal_indset_approx {n : Nat} (hn : 2 ≤ n) (G : BHGraph n) :
    IsIndepSet G (cliqueRemoval G) ∧
    1 ≤ (cliqueRemoval G).card ∧
    (cliqueRemoval G).card ≤ indepNumber G ∧
    (cliqueRemovalTrace G).length ≤ n ∧
    cliqueRemovalWork G ≤ n ^ 3 ∧
    ((indepNumber G : ℝ) / ((cliqueRemoval G).card : ℝ)) ≤
      80 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 := by
  have hv := cliqueRemoval_valid G
  exact ⟨hv.1, hv.2.2 (by omega), hv.2.1, cliqueRemovalTrace_length_le G,
    cliqueRemovalWork_le_cube G, cliqueRemoval_approx_ratio hn G⟩

/-- Dual Boppana–Halldórsson Maximum-Clique approximation algorithm obtained by running
`cliqueRemoval` on the complement graph `Gᶜ`. -/
def cliqueApprox {n : Nat} (G : BHGraph n) : Finset (Fin n) :=
  cliqueRemoval G.complement

/-- Elementary adjacency-query complexity of `cliqueApprox G`. -/
def cliqueApproxWork {n : Nat} (G : BHGraph n) : Nat :=
  cliqueRemovalWork G.complement

/-- **Dual `O(n / log² n)` Maximum-Clique Approximation Theorem (`bh92_clique_approx_via_complement`):**
for all `n ≥ 2`, `cliqueApprox G` returns a valid clique `C` of `G` in `≤ n ^ 3` queries
satisfying `ω(G) / |C| ≤ 80 · n / (log₂ n)²`. -/
theorem bh92_clique_approx_via_complement {n : Nat} (hn : 2 ≤ n) (G : BHGraph n) :
    IsClique G (cliqueApprox G) ∧
    1 ≤ (cliqueApprox G).card ∧
    (cliqueApprox G).card ≤ cliqueNumber G ∧
    cliqueApproxWork G ≤ n ^ 3 ∧
    ((cliqueNumber G : ℝ) / ((cliqueApprox G).card : ℝ)) ≤
      80 * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 := by
  have hv := cliqueRemoval_valid G.complement
  have hratio := cliqueRemoval_approx_ratio hn G.complement
  rw [indepNumber_complement] at hv hratio
  refine ⟨isIndepSet_complement_iff.mp hv.1, hv.2.2 (by omega), hv.2.1,
    cliqueRemovalWork_le_cube G.complement, hratio⟩

/-- **Subgraph-Exclusion (`K_t`-Free & Triangle-Free) Independent-Set Theorem:**
for any `t ≥ 2` and `n ≥ 1`, excluding `K_t` guarantees `|I| ≥ (1 / 2) · n ^ (1 / (t - 1))` for
both `ramseySplit` and `cliqueRemoval`, specializing at `t = 3` (`K_3`-free) to `n ≤ 2 · |I|²`
and `|I| ≥ (1 / 2) · √n`. -/
theorem bh92_kt_free_indset_bound {n t : Nat} (hn : 1 ≤ n) (ht : 2 ≤ t) {G : BHGraph n}
    (hfree : IsKtFree G t) :
    (1 / 2 : ℝ) * (n : ℝ) ^ (1 / ((t : ℝ) - 1)) ≤ ((ramseySplit G Finset.univ).2.card : ℝ) ∧
    (1 / 2 : ℝ) * (n : ℝ) ^ (1 / ((t : ℝ) - 1)) ≤ ((cliqueRemoval G).card : ℝ) ∧
    (t = 3 → n ≤ 2 * (cliqueRemoval G).card ^ 2 ∧
      (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤ ((cliqueRemoval G).card : ℝ)) := by
  have hSne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
  have h1 := kt_free_ramseySplit_rpow_bound ht hfree hSne
  have h2 := kt_free_cliqueRemovalOn_rpow_bound ht hfree hSne
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
  refine ⟨h1, h2, fun ht3 => ?_⟩
  subst ht3
  exact triangle_free_cliqueRemoval_sqrt_bound hn hfree

/-! ## Section 2: Iterated Ramsey Coloring & Turán Minimum-Degree Contrast -/

/-- Proper `c`-coloring predicate on `BHGraph n`: every vertex uses a color `< c` and adjacent
vertices receive distinct colors. -/
def IsProperColoring {n : Nat} (G : BHGraph n) (c : Nat) (col : Fin n → Nat) : Prop :=
  (∀ u : Fin n, col u < c) ∧ (∀ u v : Fin n, G.adj u v = true → col u ≠ col v)

/-- Colorability predicate: `G` admits a proper `c`-coloring. -/
def IsColorable {n : Nat} (G : BHGraph n) (c : Nat) : Prop :=
  ∃ col : Fin n → Nat, IsProperColoring G c col

/-- Pigeonhole bound: every `χ`-colorable subset `S` satisfies `S.card ≤ χ * indepNumberOn G S`. -/
theorem card_le_chi_mul_indepNumberOn {n χ : Nat} {G : BHGraph n}
    (hcol : IsColorable G χ) (S : Finset (Fin n)) :
    S.card ≤ χ * indepNumberOn G S := by
  obtain ⟨col, hlt, hprop⟩ := hcol
  have hcov : S ⊆ (Finset.range χ).biUnion fun c => S.filter fun v => col v = c := by
    intro v hv
    exact Finset.mem_biUnion.mpr
      ⟨col v, Finset.mem_range.mpr (hlt v), Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
  have hle_sum : S.card ≤ ∑ c ∈ Finset.range χ, (S.filter fun v => col v = c).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hclass : ∀ c ∈ Finset.range χ,
      (S.filter fun v => col v = c).card ≤ indepNumberOn G S := by
    intro c _
    refine card_le_indepNumberOn (Finset.filter_subset _ _) ?_
    intro u hu v hv
    have hu_eq := (Finset.mem_filter.mp hu).2
    have hv_eq := (Finset.mem_filter.mp hv).2
    cases hadj : G.adj u v with
    | false => rfl
    | true => exact absurd (hu_eq.trans hv_eq.symm) (hprop u v hadj)
  calc S.card ≤ ∑ c ∈ Finset.range χ, (S.filter fun v => col v = c).card := hle_sum
    _ ≤ ∑ _c ∈ Finset.range χ, indepNumberOn G S := Finset.sum_le_sum hclass
    _ = χ * indepNumberOn G S := by simp [Finset.card_range]

/-- Trace of iterated `CliqueRemoval` coloring on `S`: records `(S_t, I_t)` at each peeling step
where `I_t = cliqueRemovalOn G S_t` and `S_{t+1} = S_t \ I_t`. -/
def bh92ColorTraceAux {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) :
    List (Finset (Fin n) × Finset (Fin n)) :=
  if h : S.Nonempty then
    let _ := h
    let I := cliqueRemovalOn G S
    (S, I) :: bh92ColorTraceAux G (S \ I)
  else
    []
termination_by S.card
decreasing_by
  have hsub := (cliqueRemovalOn_spec G S).1
  have hne : (cliqueRemovalOn G S).Nonempty :=
    Finset.card_pos.mp ((cliqueRemovalOn_spec G S).2.2.2.1 h)
  exact Finset.card_lt_card (Finset.sdiff_ssubset hsub hne)

/-- Number of colors used by iterated `CliqueRemoval` coloring on `G`. -/
def bh92ColorCount {n : Nat} (G : BHGraph n) : Nat :=
  (bh92ColorTraceAux G Finset.univ).length

/-- Index of the first color class containing `v`, or `0` if absent. -/
def findColorClass {n : Nat} (v : Fin n) : List (Finset (Fin n) × Finset (Fin n)) → Nat
  | [] => 0
  | (_, I) :: rest => if v ∈ I then 0 else findColorClass v rest + 1

/-- Explicit iterated Ramsey-exclusion graph coloring function `Fin n → Nat`. -/
def bh92Coloring {n : Nat} (G : BHGraph n) (v : Fin n) : Nat :=
  findColorClass v (bh92ColorTraceAux G Finset.univ)

/-- Base case: `bh92ColorTraceAux G ∅ = []`. -/
theorem bh92ColorTraceAux_empty {n : Nat} (G : BHGraph n) :
    bh92ColorTraceAux G ∅ = [] := by
  rw [bh92ColorTraceAux]
  simp

/-- Structural invariants of `bh92ColorTraceAux G S`: element properties, strictly decreasing
remaining sets, sum of class sizes `= S.card`, and properness of `findColorClass`. -/
theorem bh92ColorTraceAux_spec {n : Nat} (G : BHGraph n) :
    ∀ (m : Nat) (S : Finset (Fin n)), S.card = m →
      let T := bh92ColorTraceAux G S
      T.length ≤ S.card ∧
      (∀ e ∈ T, e.1.Nonempty ∧ e.1 ⊆ S ∧ e.2 = cliqueRemovalOn G e.1 ∧
        e.2 ⊆ e.1 ∧ 1 ≤ e.2.card ∧ IsIndepSet G e.2) ∧
      (T.map fun e => e.1.card).Pairwise (· > ·) ∧
      (T.map fun e => e.2.card).sum = S.card ∧
      (∀ v ∈ S, findColorClass v T < T.length ∧
        ∀ u ∈ S, G.adj u v = true → findColorClass u T ≠ findColorClass v T) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro S hm
      by_cases h : S.Nonempty
      · set I := cliqueRemovalOn G S
        have hspec := cliqueRemovalOn_spec G S
        have hsub : I ⊆ S := hspec.1
        have hind : IsIndepSet G I := hspec.2.1
        have hIpos : 1 ≤ I.card := hspec.2.2.2.1 h
        have hneI : I.Nonempty := Finset.card_pos.mp hIpos
        have hlt : (S \ I).card < m := by
          rw [← hm]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hsub hneI)
        obtain ⟨ih_len, ih_mem, ih_dec, ih_sum, ih_col⟩ := ih _ hlt (S \ I) rfl
        have hdiff : (S \ I).card = S.card - I.card := Finset.card_sdiff_of_subset hsub
        have hIle : I.card ≤ S.card := Finset.card_le_card hsub
        have hT : bh92ColorTraceAux G S = (S, I) :: bh92ColorTraceAux G (S \ I) := by
          rw [bh92ColorTraceAux]
          split_ifs
          rfl
        rw [hT]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨h, Finset.Subset.refl _, rfl, hsub, hIpos, hind⟩
          · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih_mem e he'
            exact ⟨h1, h2.trans Finset.sdiff_subset, h3, h4, h5, h6⟩
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun k hk => ?_, ih_dec⟩
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
          have he_sub := (ih_mem e he).2.1
          have he_le : e.1.card ≤ (S \ I).card := Finset.card_le_card he_sub
          have hltS : (S \ I).card < S.card := by
            rw [← hm] at hlt
            exact hlt
          omega
        · simp only [List.map_cons, List.sum_cons, ih_sum, hdiff]
          omega
        · intro v hv
          by_cases hvI : v ∈ I
          · refine ⟨by simp [findColorClass, hvI], fun u hu hadj => ?_⟩
            have huI : u ∉ I := by
              intro hmem
              have hf := hind u hmem v hvI
              rw [hf] at hadj
              cases hadj
            simp [findColorClass, hvI, huI]
          · have hv_rem : v ∈ S \ I := Finset.mem_sdiff.mpr ⟨hv, hvI⟩
            obtain ⟨hv_lt, hv_ne⟩ := ih_col v hv_rem
            refine ⟨by simp [findColorClass, hvI]; omega, fun u hu hadj => ?_⟩
            by_cases huI : u ∈ I
            · simp [findColorClass, hvI, huI]
            · have hu_rem : u ∈ S \ I := Finset.mem_sdiff.mpr ⟨hu, huI⟩
              have hne := hv_ne u hu_rem hadj
              simp [findColorClass, hvI, huI, hne]
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst hS0
        rw [bh92ColorTraceAux_empty]
        refine ⟨by simp, ?_, ?_, ?_, ?_⟩
        · intro _ he; cases he
        · simp
        · simp
        · intro v hv; cases hv

/-- `bh92Coloring G` is always a valid proper coloring using `bh92ColorCount G` colors. -/
theorem bh92Coloring_isProper {n : Nat} (G : BHGraph n) :
    IsProperColoring G (bh92ColorCount G) (bh92Coloring G) := by
  have h := (bh92ColorTraceAux_spec G Finset.univ.card Finset.univ rfl).2.2.2.2
  refine ⟨fun u => (h u (Finset.mem_univ u)).1, fun u v hadj =>
    (h v (Finset.mem_univ v)).2 u (Finset.mem_univ u) hadj⟩

/-- Real sum upper bound on color-class sizes over any filtered sublist of `bh92ColorTraceAux G S`. -/
theorem colorTrace_filter_sum_le {n : Nat} (G : BHGraph n) (S : Finset (Fin n))
    (p : Finset (Fin n) × Finset (Fin n) → Bool) :
    (((bh92ColorTraceAux G S).filter p).map fun e => (e.2.card : ℝ)).sum ≤ (S.card : ℝ) := by
  have hnat : (((bh92ColorTraceAux G S).filter p).map fun e => e.2.card).sum ≤ S.card := by
    have hsub : ((bh92ColorTraceAux G S).filter p).Sublist (bh92ColorTraceAux G S) :=
      List.filter_sublist
    have hmap := hsub.map (fun e : Finset (Fin n) × Finset (Fin n) => e.2.card)
    have hle := hmap.sum_le_sum (fun _ _ => Nat.zero_le _)
    have hsum := (bh92ColorTraceAux_spec G S.card S rfl).2.2.2.1
    omega
  have hcast :
      ((((bh92ColorTraceAux G S).filter p).map fun e => e.2.card : List Nat).sum : ℝ) =
      (((bh92ColorTraceAux G S).filter p).map fun e => (e.2.card : ℝ)).sum := by
    clear hnat
    induction (bh92ColorTraceAux G S).filter p with
    | nil => simp
    | cons hd tl ih => simp [ih]
  rw [← hcast]
  exact_mod_cast hnat

/-- Whenever `G` is `χ`-colorable (`4 ≤ n`, `1 ≤ χ`), `bh92Coloring G` uses at most
`(320 * χ + 16) * n / (log₂ n)²` colors (yielding `O(n / log n)` colors when `χ ≤ log₂ n`). -/
theorem bh92Coloring_bound_of_colorable {n χ : Nat} (hn : 4 ≤ n) (hχ : 1 ≤ χ)
    {G : BHGraph n} (hcol : IsColorable G χ) :
    ((bh92ColorCount G : ℝ)) ≤
      (320 * (χ : ℝ) + 16) * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2 := by
  set T := bh92ColorTraceAux G Finset.univ
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hχ_real : (1 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hχ
  have hlog2 : 2 ≤ Real.logb 2 (n : ℝ) := by
    have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hn_real
    have h4 : (4 : ℝ) = (2 : ℝ) ^ ((2 : Nat) : ℝ) := by norm_num
    rw [h4, Real.logb_rpow (by norm_num) (by norm_num)] at h2
    norm_num at h2
    exact h2
  have hlog_sq_pos : 0 < (Real.logb 2 (n : ℝ)) ^ 2 := by positivity
  let pHeavy : Finset (Fin n) × Finset (Fin n) → Bool := fun e => decide (n ≤ e.1.card ^ 2)
  let pLight : Finset (Fin n) × Finset (Fin n) → Bool := fun e => decide (e.1.card ^ 2 < n)
  let heavy := T.filter pHeavy
  let light := T.filter pLight
  have hlen_split : T.length = heavy.length + light.length :=
    list_filter_length_add_neg pHeavy pLight (fun e => by
      dsimp only [pLight, pHeavy]
      cases hdec : decide (n ≤ e.1.card ^ 2) with
      | true => simp [Nat.not_lt.mpr (of_decide_eq_true hdec)]
      | false => simp [Nat.lt_of_not_ge (of_decide_eq_false hdec)]) T
  have hlight_sq : (light.length : ℝ) ^ 2 ≤ (n : ℝ) := by
    by_cases hl0 : light.length = 0
    · rw [hl0]; simp
    · have hspec := bh92ColorTraceAux_spec G Finset.univ.card Finset.univ rfl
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
      have hlt_n : e₀.1.card ^ 2 < n := by
        simpa [pLight] using (List.mem_filter.mp he₀).2
      have hlen_map : (light.map fun e => e.1.card).length = light.length := List.length_map _
      rw [hlen_map, ← hcard₀] at hhead
      exact_mod_cast (lt_of_le_of_lt (Nat.pow_le_pow_left hhead 2) hlt_n).le
  have hlight_term : (light.length : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 ≤ 16 * (n : ℝ) := by
    have h1 := Real.le_sqrt_of_sq_le hlight_sq
    have h2 := real_logb2_sq_le_sixteen_sqrt (by linarith : (1 : ℝ) ≤ (n : ℝ))
    have h3 : (light.length : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 ≤
        Real.sqrt (n : ℝ) * (16 * Real.sqrt (n : ℝ)) :=
      mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    linarith
  have hheavy_elem : ∀ e ∈ heavy,
      (Real.logb 2 (n : ℝ)) ^ 2 ≤ 320 * (χ : ℝ) * (e.2.card : ℝ) := by
    intro e he
    have heT := List.mem_of_mem_filter he
    have hspec := (bh92ColorTraceAux_spec G Finset.univ.card Finset.univ rfl).2.1 e heT
    have he_heavy : n ≤ e.1.card ^ 2 := by
      simpa [pHeavy] using (List.mem_filter.mp he).2
    have hS2 : 2 ≤ e.1.card := by nlinarith
    have hratio := cliqueRemovalOn_approx_ratio G hS2
    rw [← hspec.2.2.1] at hratio
    have hα : (e.1.card : ℝ) ≤ (χ : ℝ) * (indepNumberOn G e.1 : ℝ) := by
      exact_mod_cast card_le_chi_mul_indepNumberOn hcol e.1
    have hIpos : (0 : ℝ) < (e.2.card : ℝ) := by exact_mod_cast hspec.2.2.2.2.1
    have hSpos : (0 : ℝ) < (e.1.card : ℝ) := by exact_mod_cast (by omega : 0 < e.1.card)
    have hS_real : (2 : ℝ) ≤ (e.1.card : ℝ) := by exact_mod_cast hS2
    have hlogS_ge1 : 1 ≤ Real.logb 2 (e.1.card : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hS_real
      rwa [Real.logb_self_eq_one (by norm_num)] at h1
    have hlogS_sq_pos : 0 < (Real.logb 2 (e.1.card : ℝ)) ^ 2 := by positivity
    rw [div_le_div_iff₀ hIpos hlogS_sq_pos] at hratio
    have hmul_chi : (e.1.card : ℝ) * (Real.logb 2 (e.1.card : ℝ)) ^ 2 ≤
        (χ : ℝ) * (80 * (e.1.card : ℝ) * (e.2.card : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hα hlogS_sq_pos.le
      have h2 := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ (χ : ℝ))
      linarith
    have hcancel : (Real.logb 2 (e.1.card : ℝ)) ^ 2 ≤ 80 * (χ : ℝ) * (e.2.card : ℝ) := by
      nlinarith
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (e.1.card : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast he_heavy⟩
    have hlog_sqrt : Real.logb 2 (Real.sqrt (n : ℝ)) ≤ Real.logb 2 (e.1.card : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (Real.sqrt_pos.mpr hn_pos) hsqrt_le
    have hlog_half : Real.logb 2 (Real.sqrt (n : ℝ)) = (1 / 2 : ℝ) * Real.logb 2 (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hn_pos]
    have hlog_half_pos : 0 ≤ (1 / 2 : ℝ) * Real.logb 2 (n : ℝ) := by linarith
    have hsq_le : ((1 / 2 : ℝ) * Real.logb 2 (n : ℝ)) ^ 2 ≤ (Real.logb 2 (e.1.card : ℝ)) ^ 2 := by
      nlinarith
    linarith
  have hheavy_term : (heavy.length : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 ≤ 320 * (χ : ℝ) * (n : ℝ) := by
    have hsum_bound : ∀ L_list : List (Finset (Fin n) × Finset (Fin n)),
        (∀ e ∈ L_list, (Real.logb 2 (n : ℝ)) ^ 2 ≤ 320 * (χ : ℝ) * (e.2.card : ℝ)) →
        (L_list.length : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 ≤
          320 * (χ : ℝ) * (L_list.map fun e => (e.2.card : ℝ)).sum := by
      intro L_list hL_mem
      induction L_list with
      | nil => simp
      | cons hd tl ih =>
          have hhd := hL_mem hd List.mem_cons_self
          have htl := ih (fun e he => hL_mem e (List.mem_cons_of_mem _ he))
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
          linarith
    have h1 := hsum_bound heavy hheavy_elem
    have h2 := colorTrace_filter_sum_le G Finset.univ pHeavy
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    have h3 : 320 * (χ : ℝ) * (heavy.map fun e => (e.2.card : ℝ)).sum ≤
        320 * (χ : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    exact h1.trans h3
  have htot : (T.length : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 ≤
      (320 * (χ : ℝ) + 16) * (n : ℝ) := by
    rw [hlen_split, Nat.cast_add, add_mul]
    linarith
  exact (le_div_iff₀ hlog_sq_pos).mpr htot

/-- On `K_t`-free graphs (`t ≥ 3`), iterated `CliqueRemoval` coloring uses at most
`4 · n^{1 - 1/(t-1)}` colors (e.g., `O(√n)` colors on triangle-free graphs). -/
theorem bh92Coloring_kt_free_aux {n t : Nat} (ht : 3 ≤ t) {G : BHGraph n}
    (hfree : IsKtFree G t) :
    ∀ (m : Nat) (S : Finset (Fin n)), S.card = m →
      ((bh92ColorTraceAux G S).length : ℝ) ≤
        4 * (S.card : ℝ) ^ (1 - 1 / ((t : ℝ) - 1)) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro S hm
      by_cases h : S.Nonempty
      · set I := cliqueRemovalOn G S
        have hspec := cliqueRemovalOn_spec G S
        have hsub : I ⊆ S := hspec.1
        have hIpos : 1 ≤ I.card := hspec.2.2.2.1 h
        have hneI : I.Nonempty := Finset.card_pos.mp hIpos
        have hlt : (S \ I).card < m := by
          rw [← hm]
          exact Finset.card_lt_card (Finset.sdiff_ssubset hsub hneI)
        have ih_rem := ih _ hlt (S \ I) rfl
        have hT : bh92ColorTraceAux G S = (S, I) :: bh92ColorTraceAux G (S \ I) := by
          rw [bh92ColorTraceAux]
          split_ifs
          rfl
        rw [hT, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hSpos_nat : 1 ≤ S.card := Finset.card_pos.mpr h
        have hS_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSpos_nat
        have hS_pos : (0 : ℝ) < (S.card : ℝ) := by linarith
        set α : ℝ := 1 - 1 / ((t : ℝ) - 1)
        have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        have hα_lo : (1 / 2 : ℝ) ≤ α := by
          dsimp only [α]
          have hinv : 1 / ((t : ℝ) - 1) ≤ 1 / 2 := by
            exact one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        have hα_pos : 0 < α := by linarith
        have hα_lt1 : α < 1 := by
          dsimp only [α]
          have : 0 < 1 / ((t : ℝ) - 1) := div_pos one_pos (by linarith)
          linarith
        by_cases hrem0 : (S \ I).card = 0
        · rw [hrem0] at ih_rem
          have hpow0 : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα_pos.ne'
          rw [Nat.cast_zero, hpow0, mul_zero] at ih_rem
          have hpow1 : (1 : ℝ) ≤ (S.card : ℝ) ^ α :=
            Real.one_le_rpow hS_ge1 hα_pos.le
          linarith
        · have hrem_pos : (0 : ℝ) < ((S \ I).card : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero hrem0
          have hdiff_nat : (S \ I).card + I.card = S.card := by
            rw [Finset.card_sdiff_of_subset hsub]
            have hle : I.card ≤ S.card := Finset.card_le_card hsub
            omega
          have hdiff_real : ((S \ I).card : ℝ) = (S.card : ℝ) - (I.card : ℝ) := by
            have h1 : ((S \ I).card : ℝ) + (I.card : ℝ) = (S.card : ℝ) := by
              exact_mod_cast hdiff_nat
            linarith
          have hw2 : 0 ≤ 1 - α := by linarith
          have hp1 : 0 ≤ ((S \ I).card : ℝ) / (S.card : ℝ) := by positivity
          have hyoung := Real.geom_mean_le_arith_mean2_weighted hα_pos.le hw2 hp1
            (by norm_num : (0 : ℝ) ≤ 1) (by ring)
          rw [Real.one_rpow, mul_one, mul_one] at hyoung
          have hdiv_rpow :
              (((S \ I).card : ℝ) / (S.card : ℝ)) ^ α =
              ((S \ I).card : ℝ) ^ α / (S.card : ℝ) ^ α :=
            Real.div_rpow hrem_pos.le hS_pos.le α
          rw [hdiv_rpow] at hyoung
          have hSα_pos : 0 < (S.card : ℝ) ^ α := Real.rpow_pos_of_pos hS_pos α
          have hmul := mul_le_mul_of_nonneg_right hyoung hSα_pos.le
          rw [div_mul_cancel₀ _ hSα_pos.ne'] at hmul
          have hrhs_eq :
              (α * (((S \ I).card : ℝ) / (S.card : ℝ)) + (1 - α)) * (S.card : ℝ) ^ α =
              (S.card : ℝ) ^ α - α * (I.card : ℝ) * (S.card : ℝ) ^ (-(1 / ((t : ℝ) - 1))) := by
            have hexp : (S.card : ℝ) ^ (-(1 / ((t : ℝ) - 1))) * (S.card : ℝ) =
                (S.card : ℝ) ^ α := by
              have hS1 : (S.card : ℝ) = (S.card : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              conv_lhs => rhs; rw [hS1]
              rw [← Real.rpow_add hS_pos]
              congr 1
              dsimp only [α]
              ring
            rw [hdiff_real]
            calc (α * (((S.card : ℝ) - (I.card : ℝ)) / (S.card : ℝ)) + (1 - α)) *
                  (S.card : ℝ) ^ α
                = (1 - α * ((I.card : ℝ) / (S.card : ℝ))) * (S.card : ℝ) ^ α := by
                    have hnz : (S.card : ℝ) ≠ 0 := hS_pos.ne'
                    field_simp
                    ring
              _ = (S.card : ℝ) ^ α - α * (I.card : ℝ) * ((S.card : ℝ) ^ α / (S.card : ℝ)) := by
                    ring
              _ = (S.card : ℝ) ^ α - α * (I.card : ℝ) * (S.card : ℝ) ^ (-(1 / ((t : ℝ) - 1))) := by
                    have hdiv : (S.card : ℝ) ^ α / (S.card : ℝ) =
                        (S.card : ℝ) ^ (-(1 / ((t : ℝ) - 1))) := by
                      rw [div_eq_iff hS_pos.ne']
                      exact hexp.symm
                    rw [hdiv]
          rw [hrhs_eq] at hmul
          have hI_bound := kt_free_cliqueRemovalOn_rpow_bound (by omega : 2 ≤ t) hfree h
          have hprod_ge : (1 / 4 : ℝ) ≤ α * (I.card : ℝ) * (S.card : ℝ) ^ (-(1 / ((t : ℝ) - 1))) := by
            have hpow_inv :
                (S.card : ℝ) ^ (1 / ((t : ℝ) - 1)) * (S.card : ℝ) ^ (-(1 / ((t : ℝ) - 1))) = 1 := by
              rw [← Real.rpow_add hS_pos, add_neg_cancel, Real.rpow_zero]
            have hI_nonneg : 0 ≤ (S.card : ℝ) ^ (-(1 / ((t : ℝ) - 1))) := by positivity
            have h1 : (1 / 2 : ℝ) ≤ (I.card : ℝ) * (S.card : ℝ) ^ (-(1 / ((t : ℝ) - 1))) := by
              have hm1 := mul_le_mul_of_nonneg_right hI_bound hI_nonneg
              rw [mul_assoc, hpow_inv, mul_one] at hm1
              exact hm1
            nlinarith
          linarith
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst hS0
        rw [bh92ColorTraceAux_empty]
        simp only [List.length_nil, Nat.cast_zero, Finset.card_empty]
        exact mul_nonneg (by norm_num) (Real.rpow_nonneg le_rfl _)

/-- Global `K_t`-free coloring bound (`t ≥ 3`): `bh92ColorCount G ≤ 4 · n^{1 - 1/(t-1)}`. -/
theorem bh92Coloring_kt_free_bound {n t : Nat} (ht : 3 ≤ t) {G : BHGraph n}
    (hfree : IsKtFree G t) :
    ((bh92ColorCount G : ℝ)) ≤ 4 * (n : ℝ) ^ (1 - 1 / ((t : ℝ) - 1)) := by
  have h := bh92ColorTraceAux_spec G Finset.univ.card Finset.univ rfl
  have hb := bh92Coloring_kt_free_aux ht hfree Finset.univ.card Finset.univ rfl
  simpa [bh92ColorCount] using hb

/-- Maximum degree bound `HasMaxDeg G Δ` (`deg(u) ≤ Δ` for all `u`). -/
def HasMaxDeg {n : Nat} (G : BHGraph n) (Δ : Nat) : Prop :=
  ∀ u : Fin n, (nbrsIn G Finset.univ u).card ≤ Δ

/-- Select a vertex in `S` minimizing degree within `S`, scanning `subsetVertices S` so ties break
deterministically in canonical vertex order. -/
def pickMinDegVertex {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) (h : S.Nonempty) : Fin n :=
  let vs := subsetVertices S
  let v0 : Fin n := vs.head (by
    intro heq
    have hlen := congrArg List.length heq
    rw [length_subsetVertices] at hlen
    exact (Finset.card_pos.mpr h).ne' hlen)
  vs.foldl (fun best u =>
    if (nbrsIn G S u).card < (nbrsIn G S best).card then u else best) v0

/-- Specification of `pickMinDegVertex`: returns a member of `S` achieving minimum degree in `S`. -/
theorem pickMinDegVertex_spec {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) (h : S.Nonempty) :
    let v := pickMinDegVertex G S h
    v ∈ S ∧ ∀ u ∈ S, (nbrsIn G S v).card ≤ (nbrsIn G S u).card := by
  let vs := subsetVertices S
  have hne : vs ≠ [] := by
    intro heq
    have hlen := congrArg List.length heq
    rw [length_subsetVertices] at hlen
    exact (Finset.card_pos.mpr h).ne' hlen
  let v0 : Fin n := vs.head hne
  have hv0_mem : v0 ∈ S := (mem_subsetVertices S _).mp (List.head_mem hne)
  have hfold_full : ∀ (L : List (Fin n)) (acc : Fin n),
      acc ∈ S → (∀ u ∈ L, u ∈ S) →
      let r := L.foldl (fun best u =>
        if (nbrsIn G S u).card < (nbrsIn G S best).card then u else best) acc
      r ∈ S ∧ (nbrsIn G S r).card ≤ (nbrsIn G S acc).card ∧
      ∀ u ∈ L, (nbrsIn G S r).card ≤ (nbrsIn G S u).card := by
    intro L
    induction L with
    | nil =>
        intro acc hacc _
        exact ⟨hacc, Nat.le_refl _, fun _ hu => by cases hu⟩
    | cons hd tl ih =>
        intro acc hacc hsubL
        have hhd : hd ∈ S := hsubL hd List.mem_cons_self
        have htl : ∀ u ∈ tl, u ∈ S := fun u hu => hsubL u (List.mem_cons_of_mem _ hu)
        dsimp only [List.foldl]
        split_ifs with hlt
        · obtain ⟨h1, h2, h3⟩ := ih hd hhd htl
          refine ⟨h1, h2.trans (by omega), fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact h2
          · exact h3 u hu'
        · obtain ⟨h1, h2, h3⟩ := ih acc hacc htl
          refine ⟨h1, h2, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · omega
          · exact h3 u hu'
  obtain ⟨h1, _, h3⟩ := hfold_full vs v0 hv0_mem (fun u hu => (mem_subsetVertices S u).mp hu)
  exact ⟨h1, fun u hu => h3 u ((mem_subsetVertices S u).mpr hu)⟩

/-- Computable minimum-degree greedy independent set algorithm (Turán-type): repeatedly selects
a minimum-degree vertex `v ∈ S`, adds `v` to `I`, and removes `v` and its neighbors in `S`. -/
def turanGreedyIndepSetAux {n : Nat} (G : BHGraph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  if h : S.Nonempty then
    let v := pickMinDegVertex G S h
    insert v (turanGreedyIndepSetAux G (S \ insert v (nbrsIn G S v)))
  else
    ∅
termination_by S.card
decreasing_by
  have hv_mem : pickMinDegVertex G S h ∈ S := (pickMinDegVertex_spec G S h).1
  have hsub : S \ insert (pickMinDegVertex G S h) (nbrsIn G S (pickMinDegVertex G S h)) ⊂ S := by
    rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
    refine ⟨pickMinDegVertex G S h, hv_mem, ?_⟩
    simp
  exact Finset.card_lt_card hsub

/-- Full minimum-degree greedy independent set `turanGreedyIndepSet G`. -/
def turanGreedyIndepSet {n : Nat} (G : BHGraph n) : Finset (Fin n) :=
  turanGreedyIndepSetAux G Finset.univ

/-- Base case: `turanGreedyIndepSetAux G ∅ = ∅`. -/
theorem turanGreedyIndepSetAux_empty {n : Nat} (G : BHGraph n) :
    turanGreedyIndepSetAux G ∅ = ∅ := by
  rw [turanGreedyIndepSetAux]
  simp

/-- Correctness and Turán size bound for `turanGreedyIndepSetAux`: produces a valid independent
set inside `S` with `S.card ≤ I.card * (Δ + 1)` whenever `HasMaxDeg G Δ`. -/
theorem turanGreedyIndepSetAux_spec {n Δ : Nat} {G : BHGraph n} (hΔ : HasMaxDeg G Δ) :
    ∀ (m : Nat) (S : Finset (Fin n)), S.card = m →
      let I := turanGreedyIndepSetAux G S
      I ⊆ S ∧ IsIndepSet G I ∧ S.card ≤ I.card * (Δ + 1) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro S hm
      by_cases h : S.Nonempty
      · set v := pickMinDegVertex G S h
        have hv_mem : v ∈ S := (pickMinDegVertex_spec G S h).1
        set rem := S \ insert v (nbrsIn G S v)
        have hlt : rem.card < m := by
          rw [← hm]
          have hsub : rem ⊂ S := by
            rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
            exact ⟨v, hv_mem, by simp⟩
          exact Finset.card_lt_card hsub
        obtain ⟨ih_sub, ih_ind, ih_card⟩ := ih _ hlt rem rfl
        have hI_eq : turanGreedyIndepSetAux G S = insert v (turanGreedyIndepSetAux G rem) := by
          rw [turanGreedyIndepSetAux]
          split_ifs
          rfl
        rw [hI_eq]
        have hv_not_rem : v ∉ turanGreedyIndepSetAux G rem := by
          intro hmem
          have hmem_rem := ih_sub hmem
          simp [rem] at hmem_rem
        have hsub_tot : insert v (turanGreedyIndepSetAux G rem) ⊆ S :=
          Finset.insert_subset_iff.mpr ⟨hv_mem, ih_sub.trans Finset.sdiff_subset⟩
        have hind_tot : IsIndepSet G (insert v (turanGreedyIndepSetAux G rem)) := by
          refine isIndepSet_insert_nonNbrsIn (S := S) ?_ ih_ind
          intro u hu
          have hu_rem := ih_sub hu
          rw [Finset.mem_sdiff, Finset.mem_insert] at hu_rem
          rw [nonNbrsIn, Finset.mem_filter, Finset.mem_erase]
          refine ⟨⟨fun heq => hu_rem.2 (Or.inl heq), hu_rem.1⟩, ?_⟩
          cases hadj : G.adj v u with
          | false => rfl
          | true =>
              exfalso
              apply hu_rem.2
              right
              rw [nbrsIn, Finset.mem_filter, Finset.mem_erase]
              exact ⟨⟨fun heq => hu_rem.2 (Or.inl heq), hu_rem.1⟩, hadj⟩
        have hdeg_le : (nbrsIn G S v).card ≤ Δ := by
          have hsub_nbrs : nbrsIn G S v ⊆ nbrsIn G Finset.univ v := by
            intro u hu
            simp only [nbrsIn, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
              and_true] at hu ⊢
            exact ⟨hu.1.1, hu.2⟩
          exact (Finset.card_le_card hsub_nbrs).trans (hΔ v)
        have hS_cov : S ⊆ insert v (nbrsIn G S v) ∪ rem := by
          intro u hu
          by_cases hmem : u ∈ insert v (nbrsIn G S v)
          · exact Finset.mem_union_left _ hmem
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, hmem⟩)
        have hS_le : S.card ≤ (insert v (nbrsIn G S v)).card + rem.card :=
          (Finset.card_le_card hS_cov).trans (Finset.card_union_le _ _)
        have hball : (insert v (nbrsIn G S v)).card ≤ Δ + 1 := by
          have h1 := Finset.card_insert_le v (nbrsIn G S v)
          omega
        have hcard_ins : (insert v (turanGreedyIndepSetAux G rem)).card =
            (turanGreedyIndepSetAux G rem).card + 1 := Finset.card_insert_of_notMem hv_not_rem
        dsimp only
        rw [hcard_ins]
        refine ⟨hsub_tot, hind_tot, ?_⟩
        calc S.card ≤ (insert v (nbrsIn G S v)).card + rem.card := hS_le
          _ ≤ (Δ + 1) + (turanGreedyIndepSetAux G rem).card * (Δ + 1) :=
              Nat.add_le_add hball ih_card
          _ = ((turanGreedyIndepSetAux G rem).card + 1) * (Δ + 1) := by ring
      · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        subst hS0
        rw [turanGreedyIndepSetAux_empty]
        exact ⟨Finset.Subset.refl _, isIndepSet_empty G, by simp⟩

/-- **Ramsey Coloring & Turán-Type Contrast Theorem (`bh92_ramsey_coloring_corollary`):**
unites:
1. Properness and `O(χ · n / (log₂ n)²)` color count of `bh92Coloring` for `χ`-colorable graphs
   (`O(n / log₂ n)` when `χ ≤ log₂ n`),
2. `≤ 4 · n^{1 - 1/(t-1)}` color count on `K_t`-free graphs (`t ≥ 3`), and
3. Turán-type greedy independent set bound `n ≤ |turanGreedyIndepSet G| · (Δ + 1)`. -/
theorem bh92_ramsey_coloring_corollary :
    (∀ {n : Nat} (G : BHGraph n), IsProperColoring G (bh92ColorCount G) (bh92Coloring G)) ∧
    (∀ {n χ : Nat}, 4 ≤ n → 1 ≤ χ → ∀ {G : BHGraph n}, IsColorable G χ →
      ((bh92ColorCount G : ℝ)) ≤
        (320 * (χ : ℝ) + 16) * (n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) ∧
    (∀ {n t : Nat}, 3 ≤ t → ∀ {G : BHGraph n}, IsKtFree G t →
      ((bh92ColorCount G : ℝ)) ≤ 4 * (n : ℝ) ^ (1 - 1 / ((t : ℝ) - 1))) ∧
    (∀ {n Δ : Nat} {G : BHGraph n}, HasMaxDeg G Δ →
      IsIndepSet G (turanGreedyIndepSet G) ∧
      n ≤ (turanGreedyIndepSet G).card * (Δ + 1)) := by
  refine ⟨fun G => bh92Coloring_isProper G,
    fun {n χ} hn hχ {G} hcol => bh92Coloring_bound_of_colorable hn hχ hcol,
    fun {n t} ht {G} hfree => bh92Coloring_kt_free_bound ht hfree,
    fun {n Δ} {G} hΔ => ?_⟩
  have h := turanGreedyIndepSetAux_spec hΔ Finset.univ.card Finset.univ rfl
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact ⟨h.2.1, h.2.2⟩

/-! ## Section 3: Concrete Verified Witnesses, Disjoint Cliques, & Sharpness Barriers -/

/-- General lemma: on any nonempty clique `S`, `ramseySplit G S` returns `.1 = S` and `.2.card = 1`. -/
theorem ramseySplit_of_isClique {n : Nat} (G : BHGraph n) :
    ∀ (m : Nat) (S : Finset (Fin n)), S.card = m → S.Nonempty → IsClique G S →
      (ramseySplit G S).1 = S ∧ (ramseySplit G S).2.card = 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro S hm hS hC
      set v := S.min' hS
      have hv : v ∈ S := S.min'_mem hS
      have hN_eq : nbrsIn G S v = S.erase v := by
        ext u
        simp only [nbrsIn, Finset.mem_filter, Finset.mem_erase]
        constructor
        · intro hmem; exact hmem.1
        · intro hmem; exact ⟨hmem, hC v hv u hmem.2 hmem.1.symm⟩
      have hM_eq : nonNbrsIn G S v = ∅ := by
        ext u
        simp only [nonNbrsIn, Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false,
          not_and, Bool.not_eq_true']
        intro hmem
        have hadj := hC v hv u hmem.2 hmem.1.symm
        simp [hadj]
      have hsplit : ramseySplit G S = (
          let r1 := ramseySplit G (nbrsIn G S v)
          let r2 := ramseySplit G (nonNbrsIn G S v)
          let C1 := insert v r1.1
          let I2 := insert v r2.2
          (if r2.1.card ≤ C1.card then C1 else r2.1,
           if I2.card ≤ r1.2.card then r1.2 else I2)) := by
        rw [ramseySplit]
        split_ifs
        rfl
      rw [hsplit]
      dsimp only
      rw [hM_eq, ramseySplit_empty]
      by_cases hNe : (nbrsIn G S v).Nonempty
      · have hlt : (nbrsIn G S v).card < m := by
          rw [← hm]; exact nbrsIn_card_lt G hv
        have ih_N := ih _ hlt (nbrsIn G S v) rfl hNe
          (isClique_subset ((nbrsIn_subset_erase G S v).trans (Finset.erase_subset v S)) hC)
        have hC1 : insert v (ramseySplit G (nbrsIn G S v)).1 = S := by
          rw [ih_N.1, hN_eq, Finset.insert_erase hv]
        rw [hC1]
        have h1r : (ramseySplit G (nbrsIn G S v)).2.card = 1 := ih_N.2
        have hsing : (insert v (∅ : Finset (Fin n))).card = 1 := by simp
        simp only [Finset.card_empty, Nat.zero_le, ↓reduceIte, hsing, h1r, Nat.le_refl, true_and]
      · have hN0 : nbrsIn G S v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNe
        rw [hN0, ramseySplit_empty]
        have hS_sing : S = {v} := by
          rw [hN0] at hN_eq
          ext u
          by_cases huv : u = v
          · subst huv; simp [hv]
          · simp only [Finset.mem_singleton, huv, iff_false]
            intro hu
            have hu_er : u ∈ S.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
            rw [← hN_eq] at hu_er
            cases hu_er
        simp [hS_sing]

/-- General lemma: on any nonempty independent set `S`, `ramseySplit G S` returns `.2 = S` and
`.1.card = 1`. -/
theorem ramseySplit_of_isIndepSet {n : Nat} (G : BHGraph n) :
    ∀ (m : Nat) (S : Finset (Fin n)), S.card = m → S.Nonempty → IsIndepSet G S →
      (ramseySplit G S).1.card = 1 ∧ (ramseySplit G S).2 = S := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro S hm hS hI
      set v := S.min' hS
      have hv : v ∈ S := S.min'_mem hS
      have hN_eq : nbrsIn G S v = ∅ := by
        ext u
        simp only [nbrsIn, Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false,
          not_and]
        intro hmem
        have hadj := hI v hv u hmem.2
        simp [hadj]
      have hM_eq : nonNbrsIn G S v = S.erase v := by
        ext u
        simp only [nonNbrsIn, Finset.mem_filter, Finset.mem_erase, Bool.not_eq_true']
        constructor
        · intro hmem; exact hmem.1
        · intro hmem; exact ⟨hmem, hI v hv u hmem.2⟩
      have hsplit : ramseySplit G S = (
          let r1 := ramseySplit G (nbrsIn G S v)
          let r2 := ramseySplit G (nonNbrsIn G S v)
          let C1 := insert v r1.1
          let I2 := insert v r2.2
          (if r2.1.card ≤ C1.card then C1 else r2.1,
           if I2.card ≤ r1.2.card then r1.2 else I2)) := by
        rw [ramseySplit]
        split_ifs
        rfl
      rw [hsplit]
      dsimp only
      rw [hN_eq, ramseySplit_empty]
      by_cases hMe : (nonNbrsIn G S v).Nonempty
      · have hlt : (nonNbrsIn G S v).card < m := by
          rw [← hm]; exact nonNbrsIn_card_lt G hv
        have ih_M := ih _ hlt (nonNbrsIn G S v) rfl hMe
          (isIndepSet_subset ((nonNbrsIn_subset_erase G S v).trans (Finset.erase_subset v S)) hI)
        have hI2 : insert v (ramseySplit G (nonNbrsIn G S v)).2 = S := by
          rw [ih_M.2, hM_eq, Finset.insert_erase hv]
        have h1c : (ramseySplit G (nonNbrsIn G S v)).1.card = 1 := ih_M.1
        rw [hI2, h1c]
        have hS2 : 2 ≤ S.card := by
          have : (S.erase v).Nonempty := by rw [← hM_eq]; exact hMe
          obtain ⟨w, hw⟩ := this
          have hne : w ≠ v := (Finset.mem_erase.mp hw).1
          have hwS : w ∈ S := Finset.mem_of_mem_erase hw
          exact Finset.one_lt_card.mpr ⟨v, hv, w, hwS, hne.symm⟩
        have hsing : (insert v (∅ : Finset (Fin n))).card = 1 := by simp
        have hnot : ¬ S.card ≤ 0 := by omega
        simp only [Finset.card_empty, hsing, Nat.le_refl, ↓reduceIte, hnot, true_and]
      · have hM0 : nonNbrsIn G S v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hMe
        rw [hM0, ramseySplit_empty]
        have hS_sing : S = {v} := by
          rw [hM0] at hM_eq
          ext u
          by_cases huv : u = v
          · subst huv; simp [hv]
          · simp only [Finset.mem_singleton, huv, iff_false]
            intro hu
            have hu_er : u ∈ S.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
            rw [← hM_eq] at hu_er
            cases hu_er
        simp [hS_sing]

/-- Complete graph `K_n` on `Fin n`. -/
def completeGraph (n : Nat) : BHGraph n where
  adj u v := decide (u ≠ v)
  symm u v := by
    by_cases h : u = v <;> simp [h, Ne.symm]
  irrefl u := by simp

/-- On `K_n` (`n ≥ 1`), `ramseySplit` recovers all `n` vertices as a clique and `cliqueRemoval`
outputs a singleton matching `α(K_n) = 1`. -/
theorem completeGraph_witness {n : Nat} (hn : 1 ≤ n) :
    IsClique (completeGraph n) Finset.univ ∧
    indepNumber (completeGraph n) = 1 ∧
    (ramseySplit (completeGraph n) Finset.univ).1.card = n ∧
    (cliqueRemoval (completeGraph n)).card = 1 := by
  have hcliq : IsClique (completeGraph n) Finset.univ := fun u _ v _ hne => by
    simp [completeGraph, hne]
  have hSne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
  have hα : indepNumber (completeGraph n) = 1 := by
    apply Nat.le_antisymm
    · obtain ⟨I, hcard, hI⟩ := exists_indepSet_card_eq_indepNumber (completeGraph n)
      have h1 := card_inter_le_one_of_isIndepSet_of_isClique hI hcliq
      simpa [hcard] using h1
    · exact (indepNumber_bounds hn (completeGraph n)).1
  have hsplit := ramseySplit_of_isClique (completeGraph n) Finset.univ.card Finset.univ rfl hSne hcliq
  have hv := cliqueRemoval_valid (completeGraph n)
  have hcr1 : 1 ≤ (cliqueRemoval (completeGraph n)).card := hv.2.2 hn
  have hcr_le : (cliqueRemoval (completeGraph n)).card ≤ 1 := hα ▸ hv.2.1
  refine ⟨hcliq, hα, by simp [hsplit.1], by omega⟩

/-- Concrete `5`-cycle `C_5` on `Fin 5`. -/
def cycle5Graph : BHGraph 5 where
  adj u v := decide ((u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val)
  symm u v := by
    by_cases h1 : (u.val + 1) % 5 = v.val <;> by_cases h2 : (v.val + 1) % 5 = u.val <;>
      simp [h1, h2]
  irrefl u := by
    have hlt := u.isLt
    have hne : (u.val + 1) % 5 ≠ u.val := by omega
    simp [hne]

/-- Concrete complete bipartite graph `K_{3,3}` on `Fin 6`. -/
def k33Graph : BHGraph 6 where
  adj u v := decide ((u.val < 3 ∧ 3 ≤ v.val) ∨ (v.val < 3 ∧ 3 ≤ u.val))
  symm u v := by
    by_cases h1 : u.val < 3 ∧ 3 ≤ v.val <;> by_cases h2 : v.val < 3 ∧ 3 ≤ u.val <;>
      simp [h1, h2]
  irrefl u := by
    have : ¬ (u.val < 3 ∧ 3 ≤ u.val) := by omega
    simp [this]

/-- Concrete `10`-vertex Petersen graph (`0..4` outer `5`-cycle, `5..9` inner `5`-star, spokes
`i ↔ i + 5`). -/
def petersenGraph : BHGraph 10 where
  adj u v :=
    let a := u.val
    let b := v.val
    decide (
      (a < 5 ∧ b < 5 ∧ ((a + 1) % 5 = b ∨ (b + 1) % 5 = a)) ∨
      (5 ≤ a ∧ 5 ≤ b ∧ ((a - 5 + 2) % 5 = b - 5 ∨ (b - 5 + 2) % 5 = a - 5)) ∨
      (a < 5 ∧ b = a + 5) ∨
      (b < 5 ∧ a = b + 5))
  symm u v := by
    simp only [decide_eq_decide]
    tauto
  irrefl u := by
    simp only [decide_eq_false_iff_not, not_or]
    have hu := u.isLt
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Computable triangle detector for `BHGraph n`. -/
def hasTriangleBool {n : Nat} (G : BHGraph n) : Bool :=
  (List.finRange n).any fun u =>
    (List.finRange n).any fun v =>
      G.adj u v && (List.finRange n).any fun w => G.adj v w && G.adj u w

/-- Absence of a triangle (`hasTriangleBool G = false`) implies `IsKtFree G 3`. -/
theorem isKtFree_three_of_hasTriangleBool_false {n : Nat} {G : BHGraph n}
    (h : hasTriangleBool G = false) : IsKtFree G 3 := by
  rintro ⟨C, hcard, hC⟩
  have hsub : ∃ u ∈ C, ∃ v ∈ C, ∃ w ∈ C, u ≠ v ∧ v ≠ w ∧ u ≠ w := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hcard1 : (C.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu]; omega
    obtain ⟨v, hv_er⟩ := Finset.card_pos.mp (by omega : 0 < (C.erase u).card)
    have hv : v ∈ C := Finset.mem_of_mem_erase hv_er
    have huv : u ≠ v := Ne.symm (Finset.mem_erase.mp hv_er).1
    have hcard2 : ((C.erase u).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem hv_er]; omega
    obtain ⟨w, hw_er⟩ := Finset.card_pos.mp (by omega : 0 < ((C.erase u).erase v).card)
    have hvw : v ≠ w := Ne.symm (Finset.mem_erase.mp hw_er).1
    have hw_er1 : w ∈ C.erase u := Finset.mem_of_mem_erase hw_er
    have huw : u ≠ w := Ne.symm (Finset.mem_erase.mp hw_er1).1
    have hw : w ∈ C := Finset.mem_of_mem_erase hw_er1
    exact ⟨u, hu, v, hv, w, hw, huv, hvw, huw⟩
  obtain ⟨u, hu, v, hv, w, hw, huv, hvw, huw⟩ := hsub
  have huv_e : G.adj u v = true := hC u hu v hv huv
  have hvw_e : G.adj v w = true := hC v hv w hw hvw
  have huw_e : G.adj u w = true := hC u hu w hw huw
  have htrue : hasTriangleBool G = true := by
    dsimp only [hasTriangleBool]
    rw [List.any_eq_true]
    refine ⟨u, List.mem_finRange u, ?_⟩
    rw [List.any_eq_true]
    refine ⟨v, List.mem_finRange v, ?_⟩
    simp only [huv_e, Bool.true_and, List.any_eq_true]
    exact ⟨w, List.mem_finRange w, by simp [hvw_e, huw_e]⟩
  rw [h] at htrue
  cases htrue

/-- Concrete verified witnesses on `K_5`, `C_5`, `K_{3,3}`, and the triangle-free Petersen graph. -/
theorem concrete_small_graphs_verified :
    (indepNumber (completeGraph 5) = 1 ∧ (cliqueRemoval (completeGraph 5)).card = 1) ∧
    (indepNumber cycle5Graph = 2 ∧ cliqueNumber cycle5Graph = 2 ∧
      (cliqueRemoval cycle5Graph).card = 2) ∧
    (IsKtFree k33Graph 3 ∧ indepNumber k33Graph = 3 ∧
      (cliqueRemoval k33Graph).card = 3) ∧
    (IsKtFree petersenGraph 3 ∧ indepNumber petersenGraph = 4 ∧
      IsIndepSet petersenGraph (cliqueRemoval petersenGraph) ∧
      3 ≤ (cliqueRemoval petersenGraph).card ∧
      (cliqueRemoval petersenGraph).card ≤ 4) := by
  have hk5 := completeGraph_witness (n := 5) (by omega)
  have hc5_ind : indepNumber cycle5Graph = 2 := by
    apply Nat.le_antisymm
    · obtain ⟨I, hcard, hI⟩ := exists_indepSet_card_eq_indepNumber cycle5Graph
      have hsub : ∀ S ∈ (Finset.univ : Finset (Fin 5)).powerset,
          IsIndepSet cycle5Graph S → S.card ≤ 2 := by decide
      rw [← hcard]
      exact hsub I (Finset.mem_powerset.mpr (Finset.subset_univ I)) hI
    · have h2 : IsIndepSet cycle5Graph ({0, 2} : Finset (Fin 5)) := by decide
      have hc2 := card_le_indepNumber h2
      simpa using hc2
  have hc5_cliq : cliqueNumber cycle5Graph = 2 := by
    apply Nat.le_antisymm
    · obtain ⟨C, hcard, hC⟩ := exists_clique_card_eq_cliqueNumber cycle5Graph
      have hsub : ∀ S ∈ (Finset.univ : Finset (Fin 5)).powerset,
          IsClique cycle5Graph S → S.card ≤ 2 := by decide
      rw [← hcard]
      exact hsub C (Finset.mem_powerset.mpr (Finset.subset_univ C)) hC
    · have h2 : IsClique cycle5Graph ({0, 1} : Finset (Fin 5)) := by decide
      have hc2 := card_le_cliqueNumber h2
      simpa using hc2
  have hc5_cr : (cliqueRemoval cycle5Graph).card = 2 := by
    have htri : IsKtFree cycle5Graph 3 := (isKtFree_iff_cliqueNumber_lt cycle5Graph).mpr (by omega)
    have hsq := (triangle_free_cliqueRemoval_sqrt_bound (by omega) htri).1
    have hle := (cliqueRemoval_valid cycle5Graph).2.1
    have hge2 : 2 ≤ (cliqueRemoval cycle5Graph).card := by
      by_contra hlt
      have hle1 : (cliqueRemoval cycle5Graph).card ≤ 1 := by omega
      nlinarith
    omega
  have hk33_free : IsKtFree k33Graph 3 :=
    isKtFree_three_of_hasTriangleBool_false (by decide)
  have hk33_ind : indepNumber k33Graph = 3 := by
    apply Nat.le_antisymm
    · obtain ⟨I, hcard, hI⟩ := exists_indepSet_card_eq_indepNumber k33Graph
      have hsub : ∀ S ∈ (Finset.univ : Finset (Fin 6)).powerset,
          IsIndepSet k33Graph S → S.card ≤ 3 := by decide
      rw [← hcard]
      exact hsub I (Finset.mem_powerset.mpr (Finset.subset_univ I)) hI
    · have h3 : IsIndepSet k33Graph ({0, 1, 2} : Finset (Fin 6)) := by decide
      have hc3 := card_le_indepNumber h3
      simpa using hc3
  have hk33_cr : (cliqueRemoval k33Graph).card = 3 := by
    have hcl : ∀ C : Finset (Fin 6), IsClique k33Graph C → C.card ≤ 2 := by
      intro C hC
      have hlt : cliqueNumber k33Graph < 3 := (isKtFree_iff_cliqueNumber_lt k33Graph).mp hk33_free
      exact Nat.le_pred_of_lt (lt_of_le_of_lt (card_le_cliqueNumber hC) hlt)
    have hsplit_card : (ramseySplit k33Graph Finset.univ).2.card = 3 := by
      have hbin := ramseySplit_choose_bound k33Graph Finset.univ
      have hc_le := hcl _ (ramseySplit_isClique k33Graph Finset.univ)
      have hI_le := card_le_indepNumber (ramseySplit_isIndepSet k33Graph Finset.univ)
      have hch := choose_add_mono hc_le (Nat.le_refl (ramseySplit k33Graph Finset.univ).2.card)
      simp only [Finset.card_univ, Fintype.card_fin] at hbin
      have hbound : 7 ≤ Nat.choose (2 + (ramseySplit k33Graph Finset.univ).2.card) 2 :=
        hbin.trans hch
      have hge3 : 3 ≤ (ramseySplit k33Graph Finset.univ).2.card := by
        by_contra hlt
        have hle2 : (ramseySplit k33Graph Finset.univ).2.card ≤ 2 := by omega
        have hch2 := choose_add_mono (Nat.le_refl 2) hle2
        have h6 : Nat.choose (2 + 2) 2 = 6 := by decide
        omega
      omega
    have huniv6 : (Finset.univ : Finset (Fin 6)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    have hhead_mem : (Finset.univ, (ramseySplit k33Graph Finset.univ).1,
        (ramseySplit k33Graph Finset.univ).2) ∈ cliqueRemovalTrace k33Graph := by
      dsimp only [cliqueRemovalTrace]
      rw [cliqueRemovalTraceAux, dite_eq_left_of_eq_true (eq_true huniv6)]
      exact List.mem_cons_self
    have hge := (cliqueRemovalOn_spec k33Graph Finset.univ).2.2.2.2 _ hhead_mem
    have hle := (cliqueRemoval_valid k33Graph).2.1
    dsimp only [cliqueRemoval] at hle ⊢
    dsimp only at hge
    omega
  have hpet_free : IsKtFree petersenGraph 3 :=
    isKtFree_three_of_hasTriangleBool_false (by decide)
  have hpet_ind : indepNumber petersenGraph = 4 := by
    apply Nat.le_antisymm
    · obtain ⟨I, hcard, hI⟩ := exists_indepSet_card_eq_indepNumber petersenGraph
      let outer : Finset (Fin 10) := {0, 1, 2, 3, 4}
      let inner : Finset (Fin 10) := {5, 6, 7, 8, 9}
      have hcov : I ⊆ (I ∩ outer) ∪ (I ∩ inner) := by
        have hpart : (Finset.univ : Finset (Fin 10)) = outer ∪ inner := by decide
        intro v hv
        have hmem : v ∈ outer ∪ inner := hpart ▸ Finset.mem_univ v
        rcases Finset.mem_union.mp hmem with hvo | hvi
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvo⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hvi⟩)
      have htri_bound : ∀ (L : List (Fin 10)) (S : Finset (Fin 10)),
          (L.all fun a => L.all fun b => L.all fun c =>
            decide (a = b ∨ b = c ∨ a = c ∨ petersenGraph.adj a b = true ∨
              petersenGraph.adj b c = true ∨ petersenGraph.adj a c = true)) = true →
          (∀ v ∈ S, v ∈ L) → IsIndepSet petersenGraph S → S.card ≤ 2 := by
        intro L S hall hmemL hS
        by_contra hgt
        have h3 : 3 ≤ S.card := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hc1 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
        obtain ⟨b, hb_er⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
        have hb : b ∈ S := Finset.mem_of_mem_erase hb_er
        have hab : b ≠ a := (Finset.mem_erase.mp hb_er).1
        have hc2 : ((S.erase a).erase b).card = (S.erase a).card - 1 := Finset.card_erase_of_mem hb_er
        obtain ⟨c, hc_er⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase a).erase b).card)
        have hcb : c ≠ b := (Finset.mem_erase.mp hc_er).1
        have hc_er1 : c ∈ S.erase a := Finset.mem_of_mem_erase hc_er
        have hca : c ≠ a := (Finset.mem_erase.mp hc_er1).1
        have hc : c ∈ S := Finset.mem_of_mem_erase hc_er1
        have h1 := List.all_eq_true.mp hall a (hmemL a ha)
        have h2 := List.all_eq_true.mp h1 b (hmemL b hb)
        have h3d := List.all_eq_true.mp h2 c (hmemL c hc)
        rw [decide_eq_true_eq] at h3d
        rcases h3d with heq | heq | heq | hadj | hadj | hadj
        · exact hab heq.symm
        · exact hcb heq.symm
        · exact hca heq.symm
        · have hf := hS a ha b hb; rw [hf] at hadj; cases hadj
        · have hf := hS b hb c hc; rw [hf] at hadj; cases hadj
        · have hf := hS a ha c hc; rw [hf] at hadj; cases hadj
      have hout_all : ([0, 1, 2, 3, 4] : List (Fin 10)).all (fun a =>
          ([0, 1, 2, 3, 4] : List (Fin 10)).all fun b =>
            ([0, 1, 2, 3, 4] : List (Fin 10)).all fun c =>
              decide (a = b ∨ b = c ∨ a = c ∨ petersenGraph.adj a b = true ∨
                petersenGraph.adj b c = true ∨ petersenGraph.adj a c = true)) = true := by
        decide
      have hin_all : ([5, 6, 7, 8, 9] : List (Fin 10)).all (fun a =>
          ([5, 6, 7, 8, 9] : List (Fin 10)).all fun b =>
            ([5, 6, 7, 8, 9] : List (Fin 10)).all fun c =>
              decide (a = b ∨ b = c ∨ a = c ∨ petersenGraph.adj a b = true ∨
                petersenGraph.adj b c = true ∨ petersenGraph.adj a c = true)) = true := by
        decide
      have h1 := htri_bound [0, 1, 2, 3, 4] (I ∩ outer) hout_all
        (fun v hv => by
          have hvo := (Finset.mem_inter.mp hv).2
          simpa [outer] using hvo)
        (isIndepSet_subset Finset.inter_subset_left hI)
      have h2 := htri_bound [5, 6, 7, 8, 9] (I ∩ inner) hin_all
        (fun v hv => by
          have hvi := (Finset.mem_inter.mp hv).2
          simpa [inner] using hvi)
        (isIndepSet_subset Finset.inter_subset_left hI)
      have h3 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      omega
    · have h4 : IsIndepSet petersenGraph ({1, 4, 7, 8} : Finset (Fin 10)) := by decide
      have hc4 := card_le_indepNumber h4
      simpa using hc4
  have hpet_sq := (triangle_free_cliqueRemoval_sqrt_bound (by omega) hpet_free).1
  have hpet_v := cliqueRemoval_valid petersenGraph
  refine ⟨⟨hk5.2.1, hk5.2.2.2⟩, ⟨hc5_ind, hc5_cliq, hc5_cr⟩,
    ⟨hk33_free, hk33_ind, hk33_cr⟩,
    ⟨hpet_free, hpet_ind, hpet_v.1, by nlinarith, hpet_ind ▸ hpet_v.2.1⟩⟩

/-- Disjoint union `m · K_r` of `m` cliques of size `r` on `Fin (m * r)`. -/
def disjointCliqueUnion (m r : Nat) : BHGraph (m * r) where
  adj u v := decide (u.val ≠ v.val ∧ u.val / r = v.val / r)
  symm u v := by
    by_cases h1 : u.val = v.val <;> by_cases h2 : u.val / r = v.val / r <;>
      simp [h1, h2, Ne.symm]
  irrefl u := by simp

/-- Vertex subset representing the union of blocks `i ∈ J` inside `disjointCliqueUnion m r`. -/
def cliqueBlockUnion (m r : Nat) (J : Finset (Fin m)) : Finset (Fin (m * r)) :=
  Finset.univ.filter fun u => ∃ (hi : u.val / r < m), ⟨u.val / r, hi⟩ ∈ J

/-- Single clique block `i : Fin m` inside `disjointCliqueUnion m r`. -/
def cliqueBlock (m r : Nat) (i : Fin m) : Finset (Fin (m * r)) :=
  Finset.univ.filter fun u => u.val / r = i.val

/-- Every block `cliqueBlock m r i` is a clique of cardinality `r`. -/
theorem cliqueBlock_spec {m r : Nat} (i : Fin m) :
    IsClique (disjointCliqueUnion m r) (cliqueBlock m r i) ∧
    (cliqueBlock m r i).card = r := by
  refine ⟨fun u hu v hv hne => ?_, ?_⟩
  · have hu_eq : u.val / r = i.val := (Finset.mem_filter.mp hu).2
    have hv_eq : v.val / r = i.val := (Finset.mem_filter.mp hv).2
    simp [disjointCliqueUnion, Fin.val_ne_of_ne hne, hu_eq, hv_eq]
  · let mkV : Fin r → Fin (m * r) := fun j =>
      ⟨i.val * r + j.val, by
        have hi : i.val + 1 ≤ m := i.isLt
        calc i.val * r + j.val < i.val * r + r := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * r := by rw [Nat.succ_mul]
          _ ≤ m * r := Nat.mul_le_mul_right r hi⟩
    have hinj : Function.Injective mkV := by
      intro j₁ j₂ heq
      have hv := congrArg Fin.val heq
      dsimp only [mkV] at hv
      exact Fin.ext (by omega)
    have hbij : cliqueBlock m r i = (Finset.univ : Finset (Fin r)).image mkV := by
      ext u
      simp only [cliqueBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hu
        have hr : 0 < r := by
          by_contra h0
          have hr0 : r = 0 := by omega
          subst hr0
          exact Fin.elim0 u
        refine ⟨⟨u.val % r, Nat.mod_lt u.val hr⟩, Fin.ext ?_⟩
        dsimp only [mkV]
        rw [← hu, Nat.mul_comm (u.val / r) r]
        exact Nat.div_add_mod u.val r
      · rintro ⟨j, _, rfl⟩
        have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
        dsimp only [mkV]
        rw [Nat.mul_comm i.val r, Nat.mul_add_div hr, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- For `m ≥ 1` and `r ≥ 1`, `indepNumber (disjointCliqueUnion m r) = m`. -/
theorem disjointCliqueUnion_indepNumber {m r : Nat} (_hm : 1 ≤ m) (hr : 1 ≤ r) :
    indepNumber (disjointCliqueUnion m r) = m := by
  apply Nat.le_antisymm
  · obtain ⟨I, hcard, hI⟩ := exists_indepSet_card_eq_indepNumber (disjointCliqueUnion m r)
    have hcov : I ⊆ (Finset.univ : Finset (Fin m)).biUnion (cliqueBlock m r) := by
      intro u _
      have hu_lt : u.val / r < m := by
        have hu_lt' : u.val < r * m := lt_of_lt_of_eq u.isLt (Nat.mul_comm m r)
        exact Nat.div_lt_of_lt_mul hu_lt'
      exact Finset.mem_biUnion.mpr
        ⟨⟨u.val / r, hu_lt⟩, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hsum : I.card ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)), (I ∩ cliqueBlock m r i).card := by
      have hcov2 : I ⊆ (Finset.univ : Finset (Fin m)).biUnion fun i => I ∩ cliqueBlock m r i := by
        intro u hu
        obtain ⟨i, hi, hu_blk⟩ := Finset.mem_biUnion.mp (hcov hu)
        exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr ⟨hu, hu_blk⟩⟩
      exact (Finset.card_le_card hcov2).trans Finset.card_biUnion_le
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin m)), (I ∩ cliqueBlock m r i).card ≤ 1 := fun i _ =>
      card_inter_le_one_of_isIndepSet_of_isClique hI (cliqueBlock_spec i).1
    have hle : I.card ≤ m := by
      calc I.card ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)), (I ∩ cliqueBlock m r i).card := hsum
        _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin m)), 1 := Finset.sum_le_sum h1
        _ = m := by simp
    omega
  · let rep : Fin m → Fin (m * r) := fun i => ⟨i.val * r, by
      calc i.val * r < (i.val + 1) * r := by
            rw [Nat.succ_mul]; exact Nat.lt_add_of_pos_right hr
        _ ≤ m * r := Nat.mul_le_mul_right r i.isLt⟩
    have hinj : Function.Injective rep := by
      intro i₁ i₂ heq
      have hv := congrArg Fin.val heq
      dsimp only [rep] at hv
      have hdiv := congrArg (· / r) hv
      rw [Nat.mul_div_cancel _ hr, Nat.mul_div_cancel _ hr] at hdiv
      exact Fin.ext hdiv
    have hind : IsIndepSet (disjointCliqueUnion m r) ((Finset.univ : Finset (Fin m)).image rep) := by
      intro u hu v hv
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hv
      dsimp only [disjointCliqueUnion, rep]
      by_cases hij : i₁ = i₂
      · subst hij; simp
      · have hd1 : (i₁.val * r) / r = i₁.val := Nat.mul_div_cancel _ hr
        have hd2 : (i₂.val * r) / r = i₂.val := Nat.mul_div_cancel _ hr
        have hne_div : (i₁.val * r) / r ≠ (i₂.val * r) / r := by
          rw [hd1, hd2]
          exact fun h => hij (Fin.ext h)
        simp [hne_div]
    have hc := card_le_indepNumber hind
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc
    exact hc

/-- On `cliqueBlockUnion m r J` (`r ≥ 1`, `J.Nonempty`), `ramseySplit` extracts the full first
clique block `cliqueBlock m r (J.min' hJ)` and an independent set of cardinality `J.card`. -/
theorem ramseySplit_cliqueBlockUnion {m r : Nat} (hr : 1 ≤ r) :
    ∀ (k : Nat) (J : Finset (Fin m)), J.card = k → (hJ : J.Nonempty) →
      (ramseySplit (disjointCliqueUnion m r) (cliqueBlockUnion m r J)).1 =
        cliqueBlock m r (J.min' hJ) ∧
      (ramseySplit (disjointCliqueUnion m r) (cliqueBlockUnion m r J)).2.card = J.card := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro J hk hJ
      set G := disjointCliqueUnion m r
      set S := cliqueBlockUnion m r J
      set i₀ := J.min' hJ
      have hi₀ : i₀ ∈ J := J.min'_mem hJ
      let v₀ : Fin (m * r) := ⟨i₀.val * r, by
        calc i₀.val * r < (i₀.val + 1) * r := by
              rw [Nat.succ_mul]; exact Nat.lt_add_of_pos_right hr
          _ ≤ m * r := Nat.mul_le_mul_right r i₀.isLt⟩
      have hv₀_mem : v₀ ∈ S := by
        simp only [S, cliqueBlockUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdiv : v₀.val / r = i₀.val := Nat.mul_div_cancel _ hr
        refine ⟨by rw [hdiv]; exact i₀.isLt, ?_⟩
        convert hi₀ using 1
        exact Fin.ext hdiv
      have hSne : S.Nonempty := ⟨v₀, hv₀_mem⟩
      have hv₀_min : S.min' hSne = v₀ := by
        apply le_antisymm
        · exact Finset.min'_le S v₀ hv₀_mem
        · refine Finset.le_min' S hSne v₀ fun u hu => ?_
          simp only [S, cliqueBlockUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          obtain ⟨hiu, hmemu⟩ := hu
          have hle_i : i₀ ≤ ⟨u.val / r, hiu⟩ := Finset.min'_le J _ hmemu
          have hle_mul : i₀.val * r ≤ (u.val / r) * r := Nat.mul_le_mul_right r hle_i
          have hdm : (u.val / r) * r ≤ u.val := Nat.div_mul_le_self u.val r
          exact Fin.mk_le_mk.mpr (hle_mul.trans hdm)
      have hN_eq : nbrsIn G S v₀ = (cliqueBlock m r i₀).erase v₀ := by
        ext u
        simp only [nbrsIn, Finset.mem_filter, Finset.mem_erase, cliqueBlock, Finset.mem_univ,
          true_and, G, disjointCliqueUnion, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hne, _⟩, _, hdiv⟩
          have hd0 : v₀.val / r = i₀.val := Nat.mul_div_cancel _ hr
          exact ⟨hne, by rw [← hdiv, hd0]⟩
        · rintro ⟨hne, hdiv⟩
          have hd0 : v₀.val / r = i₀.val := Nat.mul_div_cancel _ hr
          refine ⟨⟨hne, ?_⟩, Fin.val_ne_of_ne hne.symm, by rw [hd0, hdiv]⟩
          simp only [S, cliqueBlockUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by rw [hdiv]; exact i₀.isLt, ?_⟩
          convert hi₀ using 1
          exact Fin.ext hdiv
      have hM_eq : nonNbrsIn G S v₀ = cliqueBlockUnion m r (J.erase i₀) := by
        ext u
        simp only [nonNbrsIn, S, Finset.mem_filter, Finset.mem_erase, cliqueBlockUnion,
          Finset.mem_univ, true_and, Bool.not_eq_true', G, disjointCliqueUnion,
          decide_eq_false_iff_not, not_and]
        have hd0 : v₀.val / r = i₀.val := Nat.mul_div_cancel _ hr
        constructor
        · rintro ⟨⟨hne, hiu, hmemu⟩, hna⟩
          have hne_i : ⟨u.val / r, hiu⟩ ≠ i₀ := by
            intro heq
            have hdiv_eq : v₀.val / r = u.val / r := by
              rw [hd0]; exact (congrArg Fin.val heq).symm
            exact hna (Fin.val_ne_of_ne hne.symm) hdiv_eq
          exact ⟨hiu, hne_i, hmemu⟩
        · rintro ⟨hiu, hne_i, hmemJ⟩
          have hne : u ≠ v₀ := fun heq => hne_i (Fin.ext (by subst heq; exact hd0))
          refine ⟨⟨hne, hiu, hmemJ⟩, fun _ hdiv => ?_⟩
          exact hne_i (Fin.ext (by dsimp only; exact (hd0.symm.trans hdiv).symm))
      have hsplit : ramseySplit G S = (
          let r1 := ramseySplit G (nbrsIn G S v₀)
          let r2 := ramseySplit G (nonNbrsIn G S v₀)
          let C1 := insert v₀ r1.1
          let I2 := insert v₀ r2.2
          (if r2.1.card ≤ C1.card then C1 else r2.1,
           if I2.card ≤ r1.2.card then r1.2 else I2)) := by
        rw [ramseySplit]
        split_ifs
        rw [hv₀_min]
      rw [hsplit]
      dsimp only
      have hv₀_blk : v₀ ∈ cliqueBlock m r i₀ := by
        simp [cliqueBlock, v₀, Nat.mul_div_cancel _ hr]
      have hC1_eq : insert v₀ (ramseySplit G (nbrsIn G S v₀)).1 = cliqueBlock m r i₀ ∧
          (ramseySplit G (nbrsIn G S v₀)).2.card ≤ 1 := by
        by_cases hNe : (nbrsIn G S v₀).Nonempty
        · have hN_cliq : IsClique G (nbrsIn G S v₀) :=
            isClique_subset (by rw [hN_eq]; exact Finset.erase_subset _ _) (cliqueBlock_spec i₀).1
          have hrc := ramseySplit_of_isClique G (nbrsIn G S v₀).card (nbrsIn G S v₀) rfl hNe hN_cliq
          rw [hrc.1, hrc.2, hN_eq, Finset.insert_erase hv₀_blk]
          exact ⟨rfl, Nat.le_refl 1⟩
        · have hN0 : nbrsIn G S v₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNe
          rw [hN0, ramseySplit_empty]
          have hblk_sing : cliqueBlock m r i₀ = {v₀} := by
            ext u
            by_cases huv : u = v₀
            · subst huv; simp [hv₀_blk]
            · simp only [Finset.mem_singleton, huv, iff_false]
              intro hu
              have hu_er : u ∈ (cliqueBlock m r i₀).erase v₀ := Finset.mem_erase.mpr ⟨huv, hu⟩
              rw [← hN_eq, hN0] at hu_er
              cases hu_er
          simp [hblk_sing]
      have hC1_card : (insert v₀ (ramseySplit G (nbrsIn G S v₀)).1).card = r := by
        rw [hC1_eq.1]
        exact (cliqueBlock_spec i₀).2
      rw [hM_eq]
      by_cases hJe : (J.erase i₀).Nonempty
      · have hlt : (J.erase i₀).card < k := by
          rw [← hk]
          exact Finset.card_lt_card (Finset.erase_ssubset hi₀)
        have ih_rem := ih _ hlt (J.erase i₀) rfl hJe
        have hr2_cliq : (ramseySplit G (cliqueBlockUnion m r (J.erase i₀))).1.card = r := by
          rw [ih_rem.1]
          exact (cliqueBlock_spec _).2
        have hv₀_not_M : v₀ ∉ (ramseySplit G (cliqueBlockUnion m r (J.erase i₀))).2 := by
          intro hmem
          have hsub := (ramseySplit_subset G (cliqueBlockUnion m r (J.erase i₀))).2 hmem
          rw [← hM_eq] at hsub
          exact (Finset.mem_erase.mp (nonNbrsIn_subset_erase G S v₀ hsub)).1 rfl
        have hI2_card :
            (insert v₀ (ramseySplit G (cliqueBlockUnion m r (J.erase i₀))).2).card = J.card := by
          rw [Finset.card_insert_of_notMem hv₀_not_M, ih_rem.2, Finset.card_erase_of_mem hi₀]
          have hJ1 : 1 ≤ J.card := Finset.card_pos.mpr hJ
          omega
        have hJ2 : 2 ≤ J.card := by
          obtain ⟨j', hj'⟩ := hJe
          have hne : j' ≠ i₀ := (Finset.mem_erase.mp hj').1
          exact Finset.one_lt_card.mpr ⟨i₀, hi₀, j', Finset.mem_of_mem_erase hj', hne.symm⟩
        split_ifs with hcond1 hcond2
        · rw [hC1_eq.1]
          have := hC1_eq.2
          omega
        · rw [hC1_eq.1, hI2_card]
          exact ⟨rfl, rfl⟩
        · exfalso
          apply hcond1
          rw [hr2_cliq, hC1_card]
        · exfalso
          apply hcond1
          rw [hr2_cliq, hC1_card]
      · have hJ0 : J.erase i₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJe
        have hU0 : cliqueBlockUnion m r (J.erase i₀) = ∅ := by
          rw [hJ0]
          ext u
          simp [cliqueBlockUnion]
        have hJ_sing : J = {i₀} := by
          ext j
          by_cases hji : j = i₀
          · subst hji; simp [hi₀]
          · simp only [Finset.mem_singleton, hji, iff_false]
            intro hj
            have hj_er : j ∈ J.erase i₀ := Finset.mem_erase.mpr ⟨hji, hj⟩
            rw [hJ0] at hj_er
            cases hj_er
        rw [hU0, ramseySplit_empty]
        have hsing_card : (insert v₀ (∅ : Finset (Fin (m * r)))).card = 1 := by simp
        have hJ_card1 : J.card = 1 := by rw [hJ_sing]; simp
        split_ifs with hcond1 hcond2
        · refine ⟨hC1_eq.1, ?_⟩
          have hle1 := hC1_eq.2
          rw [hsing_card] at hcond2
          rw [hJ_card1]
          omega
        · exact ⟨hC1_eq.1, by rw [hsing_card, hJ_card1]⟩
        · exfalso
          apply hcond1
          simp [hC1_card]
        · exfalso
          apply hcond1
          simp [hC1_card]

/-- Exact `CliqueRemoval` verification on `cliqueBlockUnion m r J`: deletes one block per step
and finds an independent set of exact cardinality `J.card`. -/
theorem cliqueRemovalTraceAux_cliqueBlockUnion {m r : Nat} (hr : 1 ≤ r) :
    ∀ (k : Nat) (J : Finset (Fin m)), J.card = k →
      (cliqueRemovalTraceAux (disjointCliqueUnion m r) (cliqueBlockUnion m r J)).length = J.card ∧
      (cliqueRemovalOn (disjointCliqueUnion m r) (cliqueBlockUnion m r J)).card = J.card := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro J hk
      set G := disjointCliqueUnion m r
      by_cases hJ : J.Nonempty
      · set i₀ := J.min' hJ
        have hi₀ : i₀ ∈ J := J.min'_mem hJ
        have hsplit := ramseySplit_cliqueBlockUnion hr k J hk hJ
        have hS_ne : (cliqueBlockUnion m r J).Nonempty := by
          have hv := (cliqueBlock_spec (m := m) (r := r) i₀).2
          obtain ⟨v, hv_blk⟩ := Finset.card_pos.mp (by omega : 0 < (cliqueBlock m r i₀).card)
          refine ⟨v, ?_⟩
          simp only [cliqueBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hv_blk
          simp only [cliqueBlockUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by rw [hv_blk]; exact i₀.isLt, ?_⟩
          convert hi₀ using 1
          exact Fin.ext hv_blk
        have hsdiff : cliqueBlockUnion m r J \
            (ramseySplit G (cliqueBlockUnion m r J)).1 =
            cliqueBlockUnion m r (J.erase i₀) := by
          rw [hsplit.1]
          ext u
          simp only [Finset.mem_sdiff, cliqueBlockUnion, cliqueBlock, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hiu, hmemu⟩, hnot⟩
            refine ⟨hiu, Finset.mem_erase.mpr ⟨fun heq => hnot ?_, hmemu⟩⟩
            exact congrArg Fin.val heq
          · rintro ⟨hiu, hmemu⟩
            have hne := (Finset.mem_erase.mp hmemu).1
            refine ⟨⟨hiu, Finset.mem_of_mem_erase hmemu⟩, fun hdiv => ?_⟩
            exact hne (Fin.ext hdiv)
        have hlt : (J.erase i₀).card < k := by
          rw [← hk]
          exact Finset.card_lt_card (Finset.erase_ssubset hi₀)
        have ih_rem := ih _ hlt (J.erase i₀) rfl
        have hT : cliqueRemovalTraceAux G (cliqueBlockUnion m r J) =
            (cliqueBlockUnion m r J,
             (ramseySplit G (cliqueBlockUnion m r J)).1,
             (ramseySplit G (cliqueBlockUnion m r J)).2) ::
              cliqueRemovalTraceAux G (cliqueBlockUnion m r (J.erase i₀)) := by
          rw [cliqueRemovalTraceAux, dite_eq_left_of_eq_true (eq_true hS_ne)]
          dsimp only
          rw [hsdiff]
        have hJ_card : J.card = (J.erase i₀).card + 1 := by
          rw [Finset.card_erase_of_mem hi₀]
          have h1 : 1 ≤ J.card := Finset.card_pos.mpr hJ
          omega
        have hlen : (cliqueRemovalTraceAux G (cliqueBlockUnion m r J)).length = J.card := by
          rw [hT, List.length_cons, ih_rem.1, hJ_card]
        have hbest : (cliqueRemovalOn G (cliqueBlockUnion m r J)).card = J.card := by
          dsimp only [cliqueRemovalOn]
          rw [hT, bestIndepSet]
          have hrem_eq : (bestIndepSet (cliqueRemovalTraceAux G
              (cliqueBlockUnion m r (J.erase i₀)))).card = (J.erase i₀).card := ih_rem.2
          rw [hsplit.2]
          split_ifs with hle
          · exact hsplit.2
          · exfalso
            omega
        exact ⟨hlen, hbest⟩
      · have hJ0 : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
        subst hJ0
        have hU0 : cliqueBlockUnion m r (∅ : Finset (Fin m)) = ∅ := by
          ext u; simp [cliqueBlockUnion]
        rw [hU0, Finset.card_empty]
        dsimp only [cliqueRemovalOn]
        rw [cliqueRemovalTraceAux_empty]
        simp [bestIndepSet]

/-- **Exact `m · K_r` Clique-Cover & `CliqueRemoval` Matching Witness:**
for all `m ≥ 1` and `r ≥ 1`, `indepNumber (m · K_r) = m`, `(cliqueRemovalTrace (m · K_r)).length = m`,
and `(cliqueRemoval (m · K_r)).card = m` (matching the clique-cover upper bound identically). -/
theorem disjointCliqueUnion_cliqueRemoval_exact {m r : Nat} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    indepNumber (disjointCliqueUnion m r) = m ∧
    (cliqueRemovalTrace (disjointCliqueUnion m r)).length = m ∧
    (cliqueRemoval (disjointCliqueUnion m r)).card = m := by
  have huniv : cliqueBlockUnion m r Finset.univ = Finset.univ := by
    ext u
    simp only [cliqueBlockUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hu_lt' : u.val < r * m := lt_of_lt_of_eq u.isLt (Nat.mul_comm m r)
    exact ⟨Nat.div_lt_of_lt_mul hu_lt', trivial⟩
  have hcr := cliqueRemovalTraceAux_cliqueBlockUnion (m := m) hr (Finset.univ : Finset (Fin m)).card
    Finset.univ rfl
  simp only [Finset.card_univ, Fintype.card_fin] at hcr
  dsimp only [cliqueRemovalTrace, cliqueRemoval, cliqueRemovalOn]
  rw [← huniv]
  exact ⟨disjointCliqueUnion_indepNumber hm hr, hcr.1, hcr.2⟩

/-- Explicit `(2k + 3)`-vertex fooling graph `greedyFoolGraph k`:
- `0 .. k + 1`: clique `K_{k + 2}`
- `k + 2 .. 2k + 1`: independent set `A` of size `k`, completely joined to `K_{k + 2}` and `b`
- `2k + 2`: vertex `b` joined exclusively to `A`. -/
def greedyFoolGraph (k : Nat) : BHGraph (2 * k + 3) where
  adj u v :=
    let a := u.val
    let b := v.val
    decide (
      a ≠ b ∧ (
        (a < k + 2 ∧ b < k + 2) ∨
        (a < k + 2 ∧ k + 2 ≤ b ∧ b < 2 * k + 2) ∨
        (b < k + 2 ∧ k + 2 ≤ a ∧ a < 2 * k + 2) ∨
        (a = 2 * k + 2 ∧ k + 2 ≤ b ∧ b < 2 * k + 2) ∨
        (b = 2 * k + 2 ∧ k + 2 ≤ a ∧ a < 2 * k + 2)))
  symm u v := by
    simp only [decide_eq_decide]
    have hhalf : ∀ x y : Nat,
        (x ≠ y ∧ ((x < k + 2 ∧ y < k + 2) ∨
          (x < k + 2 ∧ k + 2 ≤ y ∧ y < 2 * k + 2) ∨
          (y < k + 2 ∧ k + 2 ≤ x ∧ x < 2 * k + 2) ∨
          (x = 2 * k + 2 ∧ k + 2 ≤ y ∧ y < 2 * k + 2) ∨
          (y = 2 * k + 2 ∧ k + 2 ≤ x ∧ x < 2 * k + 2))) →
        (y ≠ x ∧ ((y < k + 2 ∧ x < k + 2) ∨
          (y < k + 2 ∧ k + 2 ≤ x ∧ x < 2 * k + 2) ∨
          (x < k + 2 ∧ k + 2 ≤ y ∧ y < 2 * k + 2) ∨
          (y = 2 * k + 2 ∧ k + 2 ≤ x ∧ x < 2 * k + 2) ∨
          (x = 2 * k + 2 ∧ k + 2 ≤ y ∧ y < 2 * k + 2))) := by
      rintro x y ⟨hne, h1 | h2 | h3 | h4 | h5⟩
      · exact ⟨hne.symm, Or.inl ⟨h1.2, h1.1⟩⟩
      · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl h2))⟩
      · exact ⟨hne.symm, Or.inr (Or.inl h3)⟩
      · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inr h4)))⟩
      · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inl h5)))⟩
    exact ⟨hhalf u.val v.val, hhalf v.val u.val⟩
  irrefl u := by simp

/-- Tail subset `{u : Fin (2k + 3) | j ≤ u.val ∧ u.val < 2k + 2}` inside `greedyFoolGraph k`. -/
def greedyFoolTail (k j : Nat) : Finset (Fin (2 * k + 3)) :=
  Finset.univ.filter fun u => j ≤ u.val ∧ u.val < 2 * k + 2

/-- Independent block `A = greedyFoolTail k (k + 2)` in `greedyFoolGraph k` is an independent set
of cardinality `k`. -/
theorem greedyFoolA_spec (k : Nat) :
    IsIndepSet (greedyFoolGraph k) (greedyFoolTail k (k + 2)) ∧
    (greedyFoolTail k (k + 2)).card = k := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv
    simp only [greedyFoolTail, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    simp only [greedyFoolGraph, decide_eq_false_iff_not, not_and, not_or]
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · let mkA : Fin k → Fin (2 * k + 3) := fun i => ⟨k + 2 + i.val, by omega⟩
    have hinj : Function.Injective mkA := fun i₁ i₂ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only [mkA] at this; omega)
    have hbij : greedyFoolTail k (k + 2) = (Finset.univ : Finset (Fin k)).image mkA := by
      ext u
      simp only [greedyFoolTail, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hu
        refine ⟨⟨u.val - (k + 2), by omega⟩, Fin.ext (by dsimp [mkA]; omega)⟩
      · rintro ⟨i, _, rfl⟩
        dsimp [mkA]
        omega
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Clique block `K = {u | u.val < k + 2}` in `greedyFoolGraph k` is a clique of cardinality
`k + 2`. -/
theorem greedyFoolK_spec (k : Nat) :
    let K : Finset (Fin (2 * k + 3)) := Finset.univ.filter fun u => u.val < k + 2
    IsClique (greedyFoolGraph k) K ∧ K.card = k + 2 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro u hu v hv hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    simp only [greedyFoolGraph, decide_eq_true_eq]
    exact ⟨Fin.val_ne_of_ne hne, Or.inl ⟨hu, hv⟩⟩
  · let mkK : Fin (k + 2) → Fin (2 * k + 3) := fun i => ⟨i.val, by omega⟩
    have hinj : Function.Injective mkK := fun i₁ i₂ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp only [mkK] at this; omega)
    have hbij : (Finset.univ.filter fun u : Fin (2 * k + 3) => u.val < k + 2) =
        (Finset.univ : Finset (Fin (k + 2))).image mkK := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hu
        refine ⟨⟨u.val, hu⟩, Fin.ext rfl⟩
      · rintro ⟨i, _, rfl⟩
        exact i.isLt
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Independence number of `greedyFoolGraph k` equals `k` for every `k ≥ 2`. -/
theorem greedyFoolGraph_indepNumber {k : Nat} (hk : 2 ≤ k) :
    indepNumber (greedyFoolGraph k) = k := by
  set G := greedyFoolGraph k
  let A : Finset (Fin (2 * k + 3)) := greedyFoolTail k (k + 2)
  let K : Finset (Fin (2 * k + 3)) := Finset.univ.filter fun u => u.val < k + 2
  let b : Fin (2 * k + 3) := ⟨2 * k + 2, by omega⟩
  have hA := greedyFoolA_spec k
  have hK := greedyFoolK_spec k
  apply Nat.le_antisymm
  · obtain ⟨I, hcard, hI⟩ := exists_indepSet_card_eq_indepNumber G
    rw [← hcard]
    by_cases hIA : (I ∩ A).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hIA
      rw [Finset.mem_inter] at ha₀
      have ha₀_bounds : k + 2 ≤ a₀.val ∧ a₀.val < 2 * k + 2 := by
        simpa [A, greedyFoolTail] using ha₀.2
      have hI_sub_A : I ⊆ A := by
        intro u hu
        have hno : G.adj u a₀ = false := hI u hu a₀ ha₀.1
        simp only [G, greedyFoolGraph, decide_eq_false_iff_not, not_and, not_or] at hno
        by_cases huA : u ∈ A
        · exact huA
        · exfalso
          simp only [A, greedyFoolTail, Finset.mem_filter, Finset.mem_univ, true_and,
            not_and] at huA
          have hu_lt := u.isLt
          have hno' := hno (fun heq => by omega)
          by_cases huk : u.val < k + 2
          · exact absurd ha₀_bounds.2 (hno'.2.1 huk ha₀_bounds.1)
          · have hueq : u.val = 2 * k + 2 := by omega
            exact absurd ha₀_bounds.2 (hno'.2.2.2.1 hueq ha₀_bounds.1)
      exact (Finset.card_le_card hI_sub_A).trans_eq hA.2
    · have hIA0 : I ∩ A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hIA
      have hcov : I ⊆ (I ∩ K) ∪ {b} := by
        intro u hu
        by_cases huK : u ∈ K
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, huK⟩)
        · have huA : u ∉ A := fun hmem => by
            have hmem_int : u ∈ I ∩ A := Finset.mem_inter.mpr ⟨hu, hmem⟩
            rw [hIA0] at hmem_int
            cases hmem_int
          have hu_notK : ¬ (u.val < k + 2) :=
            fun hlt => huK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          have hu_notA : ¬ (k + 2 ≤ u.val ∧ u.val < 2 * k + 2) :=
            fun hbd => huA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbd⟩)
          have hb_val : b.val = 2 * k + 2 := rfl
          have hub : u = b := Fin.ext (by have := u.isLt; rw [hb_val]; omega)
          exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hub)
      have hIK1 : (I ∩ K).card ≤ 1 :=
        card_inter_le_one_of_isIndepSet_of_isClique hI hK.1
      have h1 : I.card ≤ (I ∩ K).card + ({b} : Finset (Fin (2 * k + 3))).card :=
        (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      simp only [Finset.card_singleton] at h1
      omega
  · calc k = A.card := hA.2.symm
      _ ≤ indepNumber G := card_le_indepNumber hA.1

/-- Minimum-degree greedy (`turanGreedyIndepSet`) finds only `2` vertices on `greedyFoolGraph k`. -/
theorem greedyFoolGraph_turanGreedy_card {k : Nat} (hk : 2 ≤ k) :
    (turanGreedyIndepSet (greedyFoolGraph k)).card = 2 := by
  set G := greedyFoolGraph k
  let A : Finset (Fin (2 * k + 3)) := greedyFoolTail k (k + 2)
  let K : Finset (Fin (2 * k + 3)) := Finset.univ.filter fun u => u.val < k + 2
  let b : Fin (2 * k + 3) := ⟨2 * k + 2, by omega⟩
  have hA := greedyFoolA_spec k
  have hK := greedyFoolK_spec k
  have hnbr_b : nbrsIn G Finset.univ b = A := by
    ext u
    simp only [nbrsIn, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
      A, greedyFoolTail, G, greedyFoolGraph, decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, hdisj⟩
      rcases hdisj with h1 | h2 | h3 | h4 | h5 <;> dsimp [b] at * <;> omega
    · intro hu
      have hb_val : b.val = 2 * k + 2 := rfl
      refine ⟨Fin.ne_of_val_ne (by rw [hb_val]; omega),
        Fin.val_ne_of_ne (Fin.ne_of_val_ne (by rw [hb_val]; omega)), ?_⟩
      right; right; right; left
      exact ⟨hb_val, hu⟩
  have hdeg_b : (nbrsIn G Finset.univ b).card = k := by
    rw [hnbr_b, hA.2]
  have hdeg_ge : ∀ u : Fin (2 * k + 3), u ≠ b → k + 1 ≤ (nbrsIn G Finset.univ u).card := by
    intro u hub
    have hu_lt : u.val < 2 * k + 2 := by
      have hne_val : u.val ≠ 2 * k + 2 := fun heq => hub (Fin.ext heq)
      have := u.isLt
      omega
    by_cases huK : u.val < k + 2
    · have hu_memK : u ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huK⟩
      have hK_sub : K.erase u ⊆ nbrsIn G Finset.univ u := by
        intro v hv
        have hv_ne : v ≠ u := (Finset.mem_erase.mp hv).1
        have hvK : v ∈ K := Finset.mem_of_mem_erase hv
        rw [nbrsIn, Finset.mem_filter, Finset.mem_erase]
        exact ⟨⟨hv_ne, Finset.mem_univ _⟩, hK.1 u hu_memK v hvK hv_ne.symm⟩
      have hcard_er : (K.erase u).card = k + 1 := by
        rw [Finset.card_erase_of_mem hu_memK, hK.2]
        omega
      exact hcard_er ▸ Finset.card_le_card hK_sub
    · have hK_sub : K ⊆ nbrsIn G Finset.univ u := by
        intro v hv
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [nbrsIn, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          G, greedyFoolGraph, decide_eq_true_eq]
        refine ⟨Fin.ne_of_val_ne (by omega),
          Fin.val_ne_of_ne (Fin.ne_of_val_ne (by omega)),
          Or.inr (Or.inr (Or.inl ⟨hv, by omega, hu_lt⟩))⟩
      have hk_mem : k + 1 ≤ K.card := by rw [hK.2]; omega
      exact hk_mem.trans (Finset.card_le_card hK_sub)
  have hSne : (Finset.univ : Finset (Fin (2 * k + 3))).Nonempty := ⟨b, Finset.mem_univ b⟩
  have hpick_b : pickMinDegVertex G Finset.univ hSne = b := by
    have hspec := pickMinDegVertex_spec G Finset.univ hSne
    have hle := hspec.2 b (Finset.mem_univ b)
    by_contra hne
    have hge := hdeg_ge _ hne
    omega
  have hrem1 : (Finset.univ : Finset (Fin (2 * k + 3))) \
      insert b (nbrsIn G Finset.univ b) = K := by
    rw [hnbr_b]
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      A, greedyFoolTail, K, Finset.mem_filter]
    constructor
    · intro hnot
      have hu_lt := u.isLt
      have hne_b : u.val ≠ 2 * k + 2 := fun heq => hnot (Or.inl (Fin.ext heq))
      by_contra hge
      exact hnot (Or.inr ⟨by omega, by omega⟩)
    · rintro hu (rfl | hmemA)
      · dsimp [b] at hu; omega
      · omega
  have hK_greedy : (turanGreedyIndepSetAux G K).card = 1 := by
    have hKne : K.Nonempty := Finset.card_pos.mp (by rw [hK.2]; omega)
    set vK := pickMinDegVertex G K hKne
    have hvK_mem : vK ∈ K := (pickMinDegVertex_spec G K hKne).1
    have hK_rem0 : K \ insert vK (nbrsIn G K vK) = ∅ := by
      ext u
      simp only [Finset.notMem_empty, iff_false, Finset.mem_sdiff, Finset.mem_insert, not_and,
        not_not]
      intro huK
      by_cases huv : u = vK
      · exact Or.inl huv
      · right
        rw [nbrsIn, Finset.mem_filter, Finset.mem_erase]
        exact ⟨⟨huv, huK⟩, hK.1 vK hvK_mem u huK (Ne.symm huv)⟩
    rw [turanGreedyIndepSetAux, dite_eq_left_of_eq_true (eq_true hKne)]
    dsimp only
    change (insert vK (turanGreedyIndepSetAux G (K \ insert vK (nbrsIn G K vK)))).card = 1
    rw [hK_rem0, turanGreedyIndepSetAux_empty]
    simp
  dsimp only [turanGreedyIndepSet]
  rw [turanGreedyIndepSetAux, dite_eq_left_of_eq_true (eq_true hSne)]
  dsimp only
  change (insert (pickMinDegVertex G Finset.univ hSne)
    (turanGreedyIndepSetAux G (Finset.univ \
      insert (pickMinDegVertex G Finset.univ hSne)
        (nbrsIn G Finset.univ (pickMinDegVertex G Finset.univ hSne))))).card = 2
  rw [hpick_b, hrem1]
  have hb_not_K : b ∉ turanGreedyIndepSetAux G K := by
    intro hmem
    have hΔ : HasMaxDeg G (2 * k + 3) := fun u =>
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have hsub := (turanGreedyIndepSetAux_spec hΔ K.card K rfl).1 hmem
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, b] at hsub
    omega
  rw [Finset.card_insert_of_notMem hb_not_K, hK_greedy]

/-- Recursive `ramseySplit` invariant along the vertex tail `greedyFoolTail k (k + 2 - d)` inside
`greedyFoolGraph k`. -/
theorem greedyFoolGraph_ramseySplit_tail (k : Nat) (hk : 2 ≤ k) :
    ∀ d : Nat, d ≤ k + 1 →
      k ≤ (ramseySplit (greedyFoolGraph k) (greedyFoolTail k (k + 2 - d))).2.card := by
  set G := greedyFoolGraph k
  let A : Finset (Fin (2 * k + 3)) := greedyFoolTail k (k + 2)
  have hA := greedyFoolA_spec k
  intro d
  induction d with
  | zero =>
      intro _
      have hS0 : greedyFoolTail k (k + 2 - 0) = A := rfl
      have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hA.2]; omega)
      rw [hS0, (ramseySplit_of_isIndepSet G A.card A rfl hAne hA.1).2, hA.2]
  | succ d' ih =>
      intro hd
      have hd' : d' ≤ k + 1 := by omega
      have ih' := ih hd'
      set j := k + 2 - (d' + 1)
      have hj_lt : j < k + 2 := by dsimp only [j]; omega
      have hj_next : j + 1 = k + 2 - d' := by dsimp only [j]; omega
      let vj : Fin (2 * k + 3) := ⟨j, by omega⟩
      have hvj_mem : vj ∈ greedyFoolTail k j := by
        simp only [greedyFoolTail, Finset.mem_filter, Finset.mem_univ, true_and, vj]
        omega
      have hSne_j : (greedyFoolTail k j).Nonempty := ⟨vj, hvj_mem⟩
      have hvj_min : (greedyFoolTail k j).min' hSne_j = vj := by
        apply le_antisymm
        · exact Finset.min'_le _ vj hvj_mem
        · refine Finset.le_min' _ hSne_j vj fun u hu => ?_
          simp only [greedyFoolTail, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact Fin.mk_le_mk.mpr hu.1
      have hN_j : nbrsIn G (greedyFoolTail k j) vj = greedyFoolTail k (j + 1) := by
        ext u
        simp only [nbrsIn, greedyFoolTail, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          true_and, G, greedyFoolGraph, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hne, hu1, hu2⟩, _⟩
          have hne_v : u.val ≠ j := Fin.val_ne_of_ne hne
          exact ⟨by omega, hu2⟩
        · rintro ⟨hu1, hu2⟩
          have hne : u ≠ vj := Fin.ne_of_val_ne (by dsimp [vj]; omega)
          refine ⟨⟨hne, by omega, hu2⟩, Fin.val_ne_of_ne hne.symm, ?_⟩
          by_cases hu_k : u.val < k + 2
          · exact Or.inl ⟨hj_lt, hu_k⟩
          · exact Or.inr (Or.inl ⟨hj_lt, by omega, hu2⟩)
      have hM_j : nonNbrsIn G (greedyFoolTail k j) vj = ∅ := by
        ext u
        simp only [nonNbrsIn, greedyFoolTail, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hne, hu1, hu2⟩, hna⟩
        simp only [G, greedyFoolGraph, Bool.not_eq_true', decide_eq_false_iff_not] at hna
        apply hna
        refine ⟨Fin.val_ne_of_ne hne.symm, ?_⟩
        by_cases hu_k : u.val < k + 2
        · exact Or.inl ⟨hj_lt, hu_k⟩
        · exact Or.inr (Or.inl ⟨hj_lt, by omega, hu2⟩)
      have hsplit_j : ramseySplit G (greedyFoolTail k j) = (
          let r1 := ramseySplit G (nbrsIn G (greedyFoolTail k j) vj)
          let r2 := ramseySplit G (nonNbrsIn G (greedyFoolTail k j) vj)
          let C1 := insert vj r1.1
          let I2 := insert vj r2.2
          (if r2.1.card ≤ C1.card then C1 else r2.1,
           if I2.card ≤ r1.2.card then r1.2 else I2)) := by
        rw [ramseySplit, dite_eq_left_of_eq_true (eq_true hSne_j)]
        dsimp only
        rw [hvj_min]
      rw [hsplit_j]
      dsimp only
      rw [hN_j, hM_j, ramseySplit_empty, hj_next]
      split_ifs with hle
      · exact ih'
      · have hsing : (insert vj ((∅, ∅) : Finset (Fin (2 * k + 3)) × Finset (Fin (2 * k + 3))).2).card =
            1 := by
          simp
        rw [hsing]
        omega

/-- Full-graph `ramseySplit` on `greedyFoolGraph k` recovers at least `k` independent vertices. -/
theorem greedyFoolGraph_ramseySplit_ge {k : Nat} (hk : 2 ≤ k) :
    k ≤ (ramseySplit (greedyFoolGraph k) Finset.univ).2.card := by
  set G := greedyFoolGraph k
  let b : Fin (2 * k + 3) := ⟨2 * k + 2, by omega⟩
  let v0 : Fin (2 * k + 3) := ⟨0, by omega⟩
  have hv0_val : v0.val = 0 := rfl
  have hb_val : b.val = 2 * k + 2 := rfl
  have hSne : (Finset.univ : Finset (Fin (2 * k + 3))).Nonempty := ⟨b, Finset.mem_univ b⟩
  have htail1 : k ≤ (ramseySplit G (greedyFoolTail k 1)).2.card := by
    have h := greedyFoolGraph_ramseySplit_tail k hk (k + 1) (Nat.le_refl _)
    simpa [show k + 2 - (k + 1) = 1 by omega] using h
  have hv0_min : (Finset.univ : Finset (Fin (2 * k + 3))).min' hSne = v0 := by
    apply le_antisymm
    · exact Finset.min'_le _ v0 (Finset.mem_univ _)
    · exact Finset.le_min' _ hSne v0 fun u _ => Fin.mk_le_mk.mpr (Nat.zero_le _)
  have hN0 : nbrsIn G Finset.univ v0 = greedyFoolTail k 1 := by
    ext u
    simp only [nbrsIn, greedyFoolTail, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      true_and, and_true, G, greedyFoolGraph, decide_eq_true_eq]
    constructor
    · rintro ⟨hne, _, hdisj⟩
      have hne0 : u.val ≠ 0 := by rw [← hv0_val]; exact Fin.val_ne_of_ne hne
      rcases hdisj with h1 | h2 | h3 | h4 | h5
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, h2.2.2⟩
      · rw [hv0_val] at h3; omega
      · rw [hv0_val] at h4; omega
      · rw [hv0_val] at h5; omega
    · rintro ⟨hu1, hu2⟩
      have hne : u ≠ v0 := Fin.ne_of_val_ne (by rw [hv0_val]; omega)
      refine ⟨hne, Fin.val_ne_of_ne hne.symm, ?_⟩
      by_cases hu_k : u.val < k + 2
      · exact Or.inl ⟨by rw [hv0_val]; omega, hu_k⟩
      · exact Or.inr (Or.inl ⟨by rw [hv0_val]; omega, by omega, hu2⟩)
  have hM0 : nonNbrsIn G Finset.univ v0 = {b} := by
    ext u
    simp only [nonNbrsIn, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, Finset.mem_singleton, Bool.not_eq_true', G, greedyFoolGraph,
      decide_eq_false_iff_not, not_and, not_or]
    constructor
    · rintro ⟨hne, hdisj⟩
      have hu_lt := u.isLt
      have hne0 : u.val ≠ 0 := by rw [← hv0_val]; exact Fin.val_ne_of_ne hne
      have hdisj' := hdisj (by rw [hv0_val]; exact hne0.symm)
      rcases hdisj' with ⟨h1, h2, h3, h4, h5⟩
      apply Fin.ext
      rw [hb_val]
      by_contra hne_b
      by_cases hu_k : u.val < k + 2
      · exact h1 (by rw [hv0_val]; omega) hu_k
      · exact h2 (by rw [hv0_val]; omega) (by omega) (by omega)
    · rintro rfl
      refine ⟨Fin.ne_of_val_ne (by rw [hb_val, hv0_val]; omega), fun _ => ?_⟩
      rw [hb_val, hv0_val]
      refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
        fun h => by omega⟩
  have hsplit0 : ramseySplit G Finset.univ = (
      let r1 := ramseySplit G (nbrsIn G Finset.univ v0)
      let r2 := ramseySplit G (nonNbrsIn G Finset.univ v0)
      let C1 := insert v0 r1.1
      let I2 := insert v0 r2.2
      (if r2.1.card ≤ C1.card then C1 else r2.1,
       if I2.card ≤ r1.2.card then r1.2 else I2)) := by
    rw [ramseySplit, dite_eq_left_of_eq_true (eq_true hSne)]
    dsimp only
    rw [hv0_min]
  rw [hsplit0]
  dsimp only
  rw [hN0, hM0]
  split_ifs with hle
  · exact htail1
  · have hb_isInd : IsIndepSet G ({b} : Finset (Fin (2 * k + 3))) := isIndepSet_singleton G b
    have hsplit_b := ramseySplit_of_isIndepSet G ({b} : Finset (Fin (2 * k + 3))).card
      {b} rfl ⟨b, Finset.mem_singleton_self b⟩ hb_isInd
    have hins_b : (insert v0 (ramseySplit G {b}).2).card = 2 := by
      rw [hsplit_b.2]
      have hv0_ne_b : v0 ∉ ({b} : Finset (Fin (2 * k + 3))) := by
        intro hmem
        have heq : v0 = b := Finset.mem_singleton.mp hmem
        have hval := congrArg Fin.val heq
        rw [hv0_val, hb_val] at hval
        omega
      rw [Finset.card_insert_of_notMem hv0_ne_b, Finset.card_singleton]
    rw [hins_b] at hle
    exfalso
    have := htail1
    omega

/-- For every `k ≥ 2`, `greedyFoolGraph k` has `indepNumber = k`, whereas minimum-degree greedy
(`turanGreedyIndepSet`) finds only `2` vertices (`α / |I_greedy| = k / 2 = Ω(n)`) while
`cliqueRemoval` finds `k = α` (approximation ratio `1`). -/
theorem greedyMinDeg_fooled_by_clique_plus_sparse {k : Nat} (hk : 2 ≤ k) :
    indepNumber (greedyFoolGraph k) = k ∧
    (turanGreedyIndepSet (greedyFoolGraph k)).card = 2 ∧
    (cliqueRemoval (greedyFoolGraph k)).card = k := by
  set G := greedyFoolGraph k
  have hα : indepNumber G = k := greedyFoolGraph_indepNumber hk
  have hgreedy_card : (turanGreedyIndepSet G).card = 2 := greedyFoolGraph_turanGreedy_card hk
  have hsplit_ge : k ≤ (ramseySplit G Finset.univ).2.card := greedyFoolGraph_ramseySplit_ge hk
  have hSne : (Finset.univ : Finset (Fin (2 * k + 3))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hhead_mem : (Finset.univ, (ramseySplit G Finset.univ).1,
      (ramseySplit G Finset.univ).2) ∈ cliqueRemovalTrace G := by
    dsimp only [cliqueRemovalTrace]
    rw [cliqueRemovalTraceAux, dite_eq_left_of_eq_true (eq_true hSne)]
    dsimp only
    exact List.mem_cons_self
  have hcr_ge : k ≤ (cliqueRemoval G).card :=
    hsplit_ge.trans ((cliqueRemovalOn_spec G Finset.univ).2.2.2.2 _ hhead_mem)
  have hcr_le : (cliqueRemoval G).card ≤ k := (cliqueRemoval_valid G).2.1.trans_eq hα
  exact ⟨hα, hgreedy_card, Nat.le_antisymm hcr_le hcr_ge⟩

/-- Construct a `BHGraph N` from a propositional Ramsey edge assignment
`σ : Assignment (ramseyNumVars N)`. -/
def bhGraphOfAssignment {N : Nat}
    (σ : PNP.FiniteSearch.Assignment (PNP.PropositionalRamseyCore.ramseyNumVars N)) :
    BHGraph N where
  adj u v := PNP.PropositionalRamseyCore.graphEdge σ u v
  symm u v := PNP.PropositionalRamseyCore.graphEdge_symm σ u v
  irrefl u := PNP.PropositionalRamseyCore.graphEdge_irrefl σ u

/-- Sharpness on `C_5` and `R(3, 3) = 6`: on `cycle5Graph`, `ω(C_5) + α(C_5) = 4 < 2 · log₂ 5`,
whereas `diagRamseyCNF 3 6` is unsatisfiable (`R(3, 3) = 6`). -/
theorem erdos_ramsey_upper_ceiling_c5 :
    cliqueNumber cycle5Graph + indepNumber cycle5Graph = 4 ∧
    ((cliqueNumber cycle5Graph : ℝ) + (indepNumber cycle5Graph : ℝ) < 2 * Real.logb 2 5) ∧
    ((PNP.PropositionalRamseyCore.diagRamseyCNF 3 5).eval
      PNP.PropositionalRamseyCore.pentagonAssign = true ∧
      (PNP.PropositionalRamseyCore.diagRamseyCNF 3 6).Unsatisfiable) := by
  have hc5 := concrete_small_graphs_verified.2.1
  have hlog : (2 : ℝ) < Real.logb 2 5 := by
    have h4 : (2 : ℝ) ^ (2 : ℝ) < 5 := by norm_num
    exact (Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).mpr h4
  refine ⟨by omega, ?_, PNP.PropositionalRamseyCore.ramsey_three_three_exact⟩
  have hsum : (cliqueNumber cycle5Graph : ℝ) + (indepNumber cycle5Graph : ℝ) = 4 := by
    exact_mod_cast (by omega : cliqueNumber cycle5Graph + indepNumber cycle5Graph = 4)
  linarith

/-- **Erdős (1947) Asymptotic Algorithmic Ramsey Ceiling (`erdos_ramsey_algorithmic_ceiling`):**
for every `m ≥ 2` (`N = 2 ^ m`), there exists an `N`-vertex graph `G : BHGraph N` (extracted from
`PNP.PropositionalRamseyCore.erdos_ramsey_sat_two_pow_half`) with `ω(G) < 2 · log₂ N` and
`α(G) < 2 · log₂ N`; hence NO algorithm can guarantee `max(|C|, |I|) ≥ 2 · log₂ N` (nor
`|C| + |I| ≥ 4 · log₂ N`) across all graphs. -/
theorem erdos_ramsey_algorithmic_ceiling {m : Nat} (hm : 2 ≤ m) :
    let N := 2 ^ m
    ∃ G : BHGraph N,
      cliqueNumber G < 2 * m ∧ indepNumber G < 2 * m ∧
      ∀ C I : Finset (Fin N), IsClique G C → IsIndepSet G I →
        (max C.card I.card : ℝ) < 2 * Real.logb 2 (N : ℝ) ∧
        (C.card : ℝ) + (I.card : ℝ) < 4 * Real.logb 2 (N : ℝ) := by
  dsimp only
  obtain ⟨σ, hσ⟩ := PNP.PropositionalRamseyCore.erdos_ramsey_sat_two_pow_half (k := 2 * m)
    (N := 2 ^ m) (by omega) (by rw [Nat.mul_div_right m (by decide)])
  have hsem := (PNP.PropositionalRamseyCore.eval_ramseyCNF_eq_true_finset_iff σ).mp hσ
  refine ⟨bhGraphOfAssignment σ, ?_, ?_, ?_⟩
  · by_contra hge
    have hle : 2 * m ≤ cliqueNumber (bhGraphOfAssignment σ) := Nat.le_of_not_lt hge
    obtain ⟨C, hCcard, hC⟩ := exists_clique_card_eq_cliqueNumber (bhGraphOfAssignment σ)
    obtain ⟨C', hsub, hC'card⟩ := Finset.exists_subset_card_eq (hle.trans_eq hCcard.symm)
    have hC' := isClique_subset hsub hC
    exact hsem.1 ⟨C', hC'card, fun u hu v hv hne => hC' u hu v hv hne⟩
  · by_contra hge
    have hle : 2 * m ≤ indepNumber (bhGraphOfAssignment σ) := Nat.le_of_not_lt hge
    obtain ⟨I, hIcard, hI⟩ := exists_indepSet_card_eq_indepNumber (bhGraphOfAssignment σ)
    obtain ⟨I', hsub, hI'card⟩ := Finset.exists_subset_card_eq (hle.trans_eq hIcard.symm)
    have hI' := isIndepSet_subset hsub hI
    exact hsem.2 ⟨I', hI'card, fun u hu v hv _ => hI' u hu v hv⟩
  · intro C I hC hI
    have hnoC : ¬ (2 * m ≤ C.card) := fun hle => by
      obtain ⟨C', hsub, hC'card⟩ := Finset.exists_subset_card_eq hle
      have hC' := isClique_subset hsub hC
      exact hsem.1 ⟨C', hC'card, fun u hu v hv hne => hC' u hu v hv hne⟩
    have hnoI : ¬ (2 * m ≤ I.card) := fun hle => by
      obtain ⟨I', hsub, hI'card⟩ := Finset.exists_subset_card_eq hle
      have hI' := isIndepSet_subset hsub hI
      exact hsem.2 ⟨I', hI'card, fun u hu v hv _ => hI' u hu v hv⟩
    have hC_lt : C.card < 2 * m := Nat.lt_of_not_ge hnoC
    have hI_lt : I.card < 2 * m := Nat.lt_of_not_ge hnoI
    have hlog : Real.logb 2 ((2 ^ m : Nat) : ℝ) = (m : ℝ) := by
      push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [hlog]
    have hC_real : (C.card : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hC_lt
    have hI_real : (I.card : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hI_lt
    have hmax_real : (max C.card I.card : ℝ) < 2 * (m : ℝ) := by
      exact_mod_cast (max_lt hC_lt hI_lt)
    exact ⟨hmax_real, by linarith⟩

end PNP.BH92IndSetApproximationTheorem
