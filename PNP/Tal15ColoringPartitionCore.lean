/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Hastad98FormulaShrinkCore
import PNP.Hastad98RestrictionShrink2Core
import PNP.GKPV12XORCircuitAndChernoffCore
import PNP.IK10MomentMethodChernoffCore
import PNP.Tal15JoffeAndDecomposeCore

/-!
# Tal (2015) Heavy-Variable Stripping, Conflict Coloring, & `FindGoodPartition`

This module formalizes the combinatorial derandomization machinery from Sections 3–4 of Avishay Tal,
*`#SAT` Algorithms from Shrinkage*, ECCC Report No. 114 (2015),
`https://eccc.weizmann.ac.il/report/2015/114/`:

1. **Heavy-Variable Stripping (`[Tal15-E1]`) & Conflict Graph Greedy Coloring (`Section 1`):**
   - Implements `heavyVars Fs S` with the `[Tal15-E1]` guard (`1 ≤ varOccSum Fs v` and
     `10 * totalLeaves Fs ≤ varOccSum Fs v * S.card`), avoiding floor-to-zero collapse when
     `10 * totalLeaves Fs < S.card` (witnessed explicitly in `tal15_e1_zero_threshold_counterexample`),
     and proves `10 * (heavyVars Fs S).card ≤ S.card`.
   - Implements bounded-bucket greedy coloring `greedyColor` over the non-heavy variable conflict
     graph (`sharesNonHeavyVar`), proves edge properness, color-class size caps `≤ cap`, degree
     bounds (`nonHeavyPartnerCount_mul_le`), and the `O(L / k)` color-count bound.
2. **`Claim 3.1`: High-Probability Shrinkage of Disjoint-Outside-`H` Formulas (`Section 2`):**
   - Combines `Hastad98RestrictionShrink2Core.hastad98_quadratic_shrinkage` with the explicit integer
     upper bound `c0Nat q := 10^9 * (q + 2)^2 + 2` (proven via `Real.log 2 < 1`), an `[0, ℓ]`
     independent exponential moment inequality, and Markov conditioning over `H` (`tal15_claim31_whp`),
     together with exact `(k, p)`-wise marginal equivalence (`kwise_marginal_eq_iid`) on subsets of
     size `≤ k`.
3. **Bucketed `(k, p)`-Wise Chernoff, `FindGoodPartition` (`Lemma 4.1`), & Slack (`Section 3`):**
   - Partitions `S \ H` into buckets of size in `[k/2, k]` and applies
     `GKPV12XORCircuitAndChernoffCore.lemma35_chernoff_lower` (`tal15_kwise_free_vars_lower_tail`).
   - Implements computable `findGoodPartition` (`Algorithm 5`) and proves `tal15_lemma41_findGoodPartition`,
     plus the real-analysis parameter-slack theorem `tal15_parameter_slack` (`d = ⌈1/ε - 15/2⌉`
     for `0 < ε ≤ 1/17`) so downstream Theorem 4.2 in `PNP.Tal15FormulaSharpSATTheorem` requires
     zero Mathlib imports.
-/

set_option autoImplicit false

namespace PNP.Tal15ColoringPartitionCore

open PNP.Hastad98FormulaShrinkCore
open PNP.Hastad98RestrictionShrink2Core
open PNP.GKPV12Depth2And3CodeWireBounds
open PNP.GKPV12XORCircuitAndChernoffCore
open PNP.IK10MomentMethodChernoffCore
open PNP.Tal15JoffeAndDecomposeCore

/-! ## Section 1: Conflict Graph Bounded-Bucket Greedy Coloring (`[Tal15-E1]`) -/

section HeavyAndColoring

/-- One greedy coloring step: assigns to vertex `idx` the first natural number color `< limit`
not used by any conflicting earlier vertex and currently having strictly fewer than `cap` vertices. -/
def greedyColorStep {n : Nat} (Fs : List (DMFormula n)) (H : Finset (Fin n)) (cap : Nat)
    (acc : List Nat) (idx : Nat) : Nat :=
  let usedByNeighbor (c : Nat) : Bool :=
    acc.zipIdx.any fun (cj, j) =>
      decide (cj = c) &&
        match Fs[idx]?, Fs[j]? with
        | some Fi, some Fj => sharesNonHeavyVar H Fi Fj
        | _, _ => false
  let colorCount (c : Nat) : Nat := acc.count c
  ((List.range (acc.length + 1)).find? fun c =>
    !(usedByNeighbor c) && decide (colorCount c < cap)).getD acc.length

/-- Computable greedy bounded-bucket coloring of `Fs` over the conflict graph on non-heavy
variables `Fin n \ H`, ensuring every color class has size `≤ cap` (`1 ≤ cap`). -/
def greedyColorList {n : Nat} (Fs : List (DMFormula n)) (H : Finset (Fin n)) (cap : Nat) :
    List Nat :=
  (List.range Fs.length).foldl (fun acc idx => acc ++ [greedyColorStep Fs H cap acc idx]) []

/-- Length of `greedyColorList Fs H cap` equals `Fs.length`. -/
@[simp] theorem length_greedyColorList {n : Nat} (Fs : List (DMFormula n)) (H : Finset (Fin n))
    (cap : Nat) : (greedyColorList Fs H cap).length = Fs.length := by
  dsimp only [greedyColorList]
  have hgen : ∀ (k : Nat) (init : List Nat),
      ((List.range k).foldl (fun acc idx => acc ++ [greedyColorStep Fs H cap acc idx]) init).length =
        init.length + k := by
    intro k
    induction k with
    | zero => intro init; simp
    | succ k ih =>
        intro init
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [List.length_append, List.length_cons, List.length_nil]
        rw [ih]
        omega
  simpa using hgen Fs.length []

/-- Functional greedy color assignment `Fin Fs.length → Nat`. -/
def greedyColor {n : Nat} (Fs : List (DMFormula n)) (H : Finset (Fin n)) (cap : Nat)
    (i : Fin Fs.length) : Nat :=
  (greedyColorList Fs H cap)[i.val]'(by rw [length_greedyColorList]; exact i.isLt)

/-- Total number of colors used (`1 + max color`, or `0` if `Fs = []`) by `greedyColor`. -/
def greedyColorCount {n : Nat} (Fs : List (DMFormula n)) (H : Finset (Fin n)) (cap : Nat) : Nat :=
  ((greedyColorList Fs H cap).foldl max 0) + if Fs.isEmpty then 0 else 1

private theorem sum_count_finset_le (S : Finset Nat) (l : List Nat) :
    (∑ c ∈ S, l.count c) ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.count_cons, List.length_cons]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ c ∈ S, if x == c then 1 else 0) ≤ 1 := by
        calc ∑ c ∈ S, (if x == c then 1 else 0)
            ≤ ∑ c ∈ S, (if c = x then 1 else 0) := by
                refine Finset.sum_le_sum fun c _ => ?_
                by_cases h : c = x
                · simp [h]
                · simp [h, Ne.symm h]
          _ = if x ∈ S then 1 else 0 := by simp
          _ ≤ 1 := by split_ifs <;> omega
      omega

private theorem mem_zipIdx_spec {α : Type*} (l : List α) :
    ∀ (k : Nat) (p : α × Nat), p ∈ l.zipIdx k →
      k ≤ p.2 ∧ p.2 < k + l.length ∧
      ∃ (h : p.2 - k < l.length), p.1 = l[p.2 - k] := by
  induction l with
  | nil => intro k p hp; simp at hp
  | cons a t ih =>
      intro k p hp
      simp only [List.zipIdx_cons, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact ⟨Nat.le_refl k, by simp, by simp, by simp⟩
      · obtain ⟨h1, h2, hlt, heq⟩ := ih (k + 1) p hp'
        have hsub : p.2 - k = (p.2 - (k + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, by simp; omega, ?_⟩
        rw [heq]; simp [hsub]

private theorem getElem_mem_zipIdx_self {α : Type*} (l : List α) :
    ∀ (k i : Nat) (hi : i < l.length), (l[i], k + i) ∈ l.zipIdx k := by
  induction l with
  | nil => intro k i hi; simp at hi
  | cons a t ih =>
      intro k i hi
      cases i with
      | zero => simp
      | succ i =>
          simp only [List.zipIdx_cons, List.mem_cons, List.getElem_cons_succ]
          right
          simpa [Nat.add_assoc, Nat.add_comm 1 i] using ih (k + 1) i (by simp at hi; omega)

private theorem map_snd_zipIdx_eq {α : Type*} (l : List α) :
    ∀ k : Nat, (l.zipIdx k).map Prod.snd = List.range' k l.length := by
  induction l with
  | nil => intro k; simp
  | cons a t ih => intro k; simp [List.range'_succ, ih (k + 1)]

private theorem find?_range_le_of_exists (pred : Nat → Bool) :
    ∀ (N b : Nat), b < N → pred b = true →
      ∃ c, (List.range N).find? pred = some c ∧ pred c = true ∧ c ≤ b := by
  intro N
  induction N with
  | zero => intro b hb; omega
  | succ N ih =>
      intro b hb hpb
      rw [List.range_succ, List.find?_append]
      cases hprev : (List.range N).find? pred with
      | some c =>
          have hmem := List.mem_of_find?_eq_some hprev
          have hc_lt : c < N := List.mem_range.mp hmem
          have hc_sat := List.find?_some hprev
          by_cases hbN : b < N
          · obtain ⟨c', h1, _, h3⟩ := ih b hbN hpb
            rw [hprev] at h1
            cases h1
            exact ⟨c, rfl, hc_sat, h3⟩
          · exact ⟨c, rfl, hc_sat, Nat.le_of_lt (by omega)⟩
      | none =>
          have hbN : b = N := by
            by_contra hne
            have hlt : b < N := by omega
            have hf := List.find?_eq_none.mp hprev b (List.mem_range.mpr hlt)
            simp [hpb] at hf
          subst hbN
          simp [hpb]

private theorem greedyColorStep_spec {n : Nat} (Fs : List (DMFormula n)) (H : Finset (Fin n))
    {cap : Nat} (hcap : 1 ≤ cap) (acc : List Nat) (idx : Nat)
    (D : Nat) (hdeg : (acc.zipIdx.filter fun p =>
      match Fs[idx]?, Fs[p.2]? with
      | some Fi, some Fj => sharesNonHeavyVar H Fi Fj
      | _, _ => false).length ≤ D) :
    let c := greedyColorStep Fs H cap acc idx
    (∀ p ∈ acc.zipIdx,
      (match Fs[idx]?, Fs[p.2]? with
       | some Fi, some Fj => sharesNonHeavyVar H Fi Fj
       | _, _ => false) = true → p.1 ≠ c) ∧
    acc.count c < cap ∧
    c ≤ acc.length / cap + D := by
  let pred : Nat → Bool := fun c =>
    !(acc.zipIdx.any fun (cj, j) =>
      decide (cj = c) &&
        match Fs[idx]?, Fs[j]? with
        | some Fi, some Fj => sharesNonHeavyVar H Fi Fj
        | _, _ => false) &&
    decide (acc.count c < cap)
  have hpred_mem : ∀ c : Nat, pred c = true ↔
      (∀ p ∈ acc.zipIdx,
        (match Fs[idx]?, Fs[p.2]? with
         | some Fi, some Fj => sharesNonHeavyVar H Fi Fj
         | _, _ => false) = true → p.1 ≠ c) ∧
      acc.count c < cap := by
    intro c
    simp only [pred, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨hno, hlt⟩
      refine ⟨fun p hp hsh heq => hno (List.any_eq_true.mpr ⟨p, hp, by simp [heq, hsh]⟩), hlt⟩
    · rintro ⟨hno, hlt⟩
      refine ⟨fun h => ?_, hlt⟩
      obtain ⟨p, hp, hcand⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcand
      exact hno p hp hcand.2 hcand.1
  let B : Nat := min acc.length (acc.length / cap + D)
  have hexists_bound : ∃ b < B + 1, pred b = true := by
    by_cases hB : acc.length ≤ acc.length / cap + D
    · have hBeq : B = acc.length := min_eq_left hB
      rw [hBeq]
      by_contra hnone
      push Not at hnone
      have hge1 : ∀ c ∈ Finset.range (acc.length + 1), 1 ≤ acc.count c := by
        intro c hc
        have hbad : pred c = false := Bool.eq_false_iff.mpr (hnone c (Finset.mem_range.mp hc))
        by_contra h0
        have hc0 : acc.count c = 0 := by omega
        have hnot_mem : c ∉ acc := List.count_eq_zero.mp hc0
        have hpred_t : pred c = true := by
          rw [hpred_mem]
          refine ⟨fun p hp _ heq => ?_, by omega⟩
          apply hnot_mem
          rw [← heq]
          obtain ⟨_, _, hlt, hp1⟩ := mem_zipIdx_spec acc 0 p hp
          rw [hp1]
          exact List.getElem_mem _
        rw [hpred_t] at hbad
        cases hbad
      have hsum := sum_count_finset_le (Finset.range (acc.length + 1)) acc
      have hlow : acc.length + 1 ≤ ∑ c ∈ Finset.range (acc.length + 1), acc.count c := by
        calc acc.length + 1
            = ∑ _c ∈ Finset.range (acc.length + 1), 1 := by simp
          _ ≤ ∑ c ∈ Finset.range (acc.length + 1), acc.count c := Finset.sum_le_sum hge1
      omega
    · have hBeq : B = acc.length / cap + D := min_eq_right (Nat.le_of_not_le hB)
      rw [hBeq]
      by_contra hnone
      push Not at hnone
      let fullSet : Finset Nat := (Finset.range (acc.length / cap + D + 1)).filter fun c =>
        cap ≤ acc.count c
      let badList : List Nat := (acc.zipIdx.filter fun p =>
        match Fs[idx]?, Fs[p.2]? with
        | some Fi, some Fj => sharesNonHeavyVar H Fi Fj
        | _, _ => false).map Prod.fst
      let badSet : Finset Nat := badList.toFinset
      have hsub : Finset.range (acc.length / cap + D + 1) ⊆ fullSet ∪ badSet := by
        intro c hc
        have hbad : pred c = false := Bool.eq_false_iff.mpr (hnone c (Finset.mem_range.mp hc))
        rw [Finset.mem_union]
        by_cases hcap_c : cap ≤ acc.count c
        · left; exact Finset.mem_filter.mpr ⟨hc, hcap_c⟩
        · right
          simp only [badSet, List.mem_toFinset, badList, List.mem_map, List.mem_filter]
          by_contra hno_bad
          have hpred_t : pred c = true := by
            rw [hpred_mem]
            refine ⟨fun p hp hsh heq => hno_bad ⟨p, ⟨hp, hsh⟩, heq⟩, by omega⟩
          rw [hpred_t] at hbad
          cases hbad
      have hfull_mul : fullSet.card * cap ≤ acc.length := by
        calc fullSet.card * cap
            = ∑ _c ∈ fullSet, cap := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ c ∈ fullSet, acc.count c := Finset.sum_le_sum fun c hc =>
              (Finset.mem_filter.mp hc).2
          _ ≤ acc.length := sum_count_finset_le fullSet acc
      have hfull_le : fullSet.card ≤ acc.length / cap :=
        (Nat.le_div_iff_mul_le hcap).mpr hfull_mul
      have hbad_le : badSet.card ≤ D := by
        calc badSet.card ≤ badList.length := List.toFinset_card_le _
          _ ≤ D := by simpa [badList] using hdeg
      have hcard_lt := Finset.card_le_card hsub
      have hunion := Finset.card_union_le fullSet badSet
      rw [Finset.card_range] at hcard_lt
      omega
  obtain ⟨b, hb_lt, hpb⟩ := hexists_bound
  have hb_acc : b < acc.length + 1 := by
    have : B ≤ acc.length := min_le_left _ _
    omega
  obtain ⟨c, hfind, hsat, hcle⟩ := find?_range_le_of_exists pred (acc.length + 1) b hb_acc hpb
  have hstep_eq : greedyColorStep Fs H cap acc idx = c := by
    change (((List.range (acc.length + 1)).find? pred).getD acc.length) = c
    rw [hfind]
    rfl
  rw [hstep_eq]
  obtain ⟨h1, h2⟩ := (hpred_mem c).mp hsat
  refine ⟨h1, h2, ?_⟩
  have hB2 : B ≤ acc.length / cap + D := min_le_right _ _
  omega

/-- **Theorem (`greedyColor_spec`):**
For any `1 ≤ cap` and neighbor degree bound `D` (`∀ i, (nonHeavyPartners Fs H i).card ≤ D`):
1. Properness: conflicting vertices `i ≠ j` receive distinct colors
   (`greedyColor Fs H cap i ≠ greedyColor Fs H cap j`);
2. Bucket cap: every color class has cardinality `≤ cap`;
3. Color count bound: `greedyColorCount Fs H cap ≤ Fs.length / cap + D + 1`. -/
theorem greedyColor_spec {n : Nat} (Fs : List (DMFormula n)) (H : Finset (Fin n))
    {cap : Nat} (hcap : 1 ≤ cap) (D : Nat)
    (hdeg : ∀ i : Fin Fs.length, (nonHeavyPartners Fs H i).card ≤ D) :
    (∀ i j : Fin Fs.length, i ≠ j → sharesNonHeavyVar H Fs[i] Fs[j] = true →
      greedyColor Fs H cap i ≠ greedyColor Fs H cap j) ∧
    (∀ c : Nat, (Finset.univ.filter fun i : Fin Fs.length =>
      greedyColor Fs H cap i = c).card ≤ cap) ∧
    greedyColorCount Fs H cap ≤ Fs.length / cap + D + 1 := by
  let step : List Nat → Nat → List Nat := fun acc idx =>
    acc ++ [greedyColorStep Fs H cap acc idx]
  have hprefix_len : ∀ k : Nat, ((List.range k).foldl step []).length = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.length_append, List.length_cons, List.length_nil, ih]
  have hprefix_inv : ∀ k ≤ Fs.length,
      let acc := (List.range k).foldl step []
      (∀ (i j : Nat), i < k → j < k → i < j →
        ∀ (hi' : i < Fs.length) (hj' : j < Fs.length),
          sharesNonHeavyVar H Fs[i] Fs[j] = true →
          acc.getD i 0 ≠ acc.getD j 0) ∧
      (∀ c : Nat, acc.count c ≤ cap) ∧
      (∀ c ∈ acc, c ≤ k / cap + D) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp [step]
    | succ k ih =>
        intro hk
        obtain ⟨hprop_k, hcnt_k, hmax_k⟩ := ih (by omega)
        let acc := (List.range k).foldl step []
        have hlen_k' : acc.length = k := hprefix_len k
        have hstep_eq : (List.range (k + 1)).foldl step [] =
            acc ++ [greedyColorStep Fs H cap acc k] := by
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hdeg_k : (acc.zipIdx.filter fun p =>
            match Fs[k]?, Fs[p.2]? with
            | some Fi, some Fj => sharesNonHeavyVar H Fi Fj
            | _, _ => false).length ≤ D := by
          let ki : Fin Fs.length := ⟨k, hk⟩
          let filt := acc.zipIdx.filter fun p =>
            match Fs[k]?, Fs[p.2]? with
            | some Fi, some Fj => sharesNonHeavyVar H Fi Fj
            | _, _ => false
          have hmem_filt : ∀ p ∈ filt, p.2 < k ∧
              ∃ (hp : p.2 < Fs.length),
                (⟨p.2, hp⟩ : Fin Fs.length) ∈ nonHeavyPartners Fs H ki := by
            intro p hp
            simp only [filt, List.mem_filter] at hp
            obtain ⟨hpz, hmatch⟩ := hp
            have hp_lt : p.2 < acc.length := by
              simpa using (mem_zipIdx_spec acc 0 p hpz).2.1
            have hp_len : p.2 < k := by omega
            have hp_Fs : p.2 < Fs.length := by omega
            refine ⟨hp_len, hp_Fs, ?_⟩
            simp only [nonHeavyPartners, Finset.mem_filter, Finset.mem_univ, true_and, ki]
            refine ⟨fun heq => ?_, ?_⟩
            · have := congrArg Fin.val heq; dsimp at this; omega
            · rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hp_Fs] at hmatch
              exact hmatch
          have hnodup_idx : (filt.map Prod.snd).Nodup := by
            have hz : (acc.zipIdx.map Prod.snd).Nodup := by
              rw [map_snd_zipIdx_eq]; exact List.nodup_range'
            have hsub : List.Sublist filt acc.zipIdx := List.filter_sublist
            exact hz.sublist (hsub.map Prod.snd)
          have hcard_le : filt.length ≤ (nonHeavyPartners Fs H ki).card := by
            calc filt.length = (filt.map Prod.snd).length := (List.length_map _).symm
              _ = (filt.map Prod.snd).toFinset.card := (List.toFinset_card_of_nodup hnodup_idx).symm
              _ ≤ ((nonHeavyPartners Fs H ki).image Fin.val).card := by
                  refine Finset.card_le_card fun j hj => ?_
                  simp only [List.mem_toFinset, List.mem_map] at hj
                  obtain ⟨p, hp, rfl⟩ := hj
                  obtain ⟨_, hp_Fs, hpart⟩ := hmem_filt p hp
                  exact Finset.mem_image.mpr ⟨⟨p.2, hp_Fs⟩, hpart, rfl⟩
              _ ≤ (nonHeavyPartners Fs H ki).card := Finset.card_image_le
          exact hcard_le.trans (hdeg ki)
        obtain ⟨hc_prop, hc_cnt, hc_le⟩ :=
          greedyColorStep_spec Fs H hcap acc k D hdeg_k
        set c := greedyColorStep Fs H cap acc k
        dsimp only
        rw [hstep_eq]
        refine ⟨?_, ?_, ?_⟩
        · intro i j hi hj hij hi' hj' hsh
          have getD_app_left : ∀ (l : List Nat) (x idx : Nat),
              idx < l.length → (l ++ [x]).getD idx 0 = l.getD idx 0 := by
            intro l x idx hidx
            simp only [List.getD, List.getElem?_append_left hidx]
          by_cases hj_k : j = k
          · have hi_k : i < k := by omega
            have hi_acc : i < acc.length := by omega
            have hp_mem : (acc[i], i) ∈ acc.zipIdx := by
              simpa using getElem_mem_zipIdx_self acc 0 i hi_acc
            have hmatch : (match Fs[k]?, Fs[i]? with
                | some Fi, some Fj => sharesNonHeavyVar H Fi Fj
                | _, _ => false) = true := by
              rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hi']
              dsimp only
              rw [sharesNonHeavyVar_symm]
              simpa [hj_k] using hsh
            have hne := hc_prop (acc[i], i) hp_mem hmatch
            have hl : (acc ++ [c]).getD i 0 = acc[i] := by
              rw [getD_app_left acc c i hi_acc]
              simp [List.getD, List.getElem?_eq_getElem hi_acc]
            have hr : (acc ++ [c]).getD j 0 = c := by
              have hjk' : j = acc.length := by omega
              simp [List.getD, hjk']
            rw [hl, hr]
            exact hne
          · have hj_k' : j < k := by omega
            have hi_k' : i < k := by omega
            have hi_acc : i < acc.length := by omega
            have hj_acc : j < acc.length := by omega
            rw [getD_app_left acc c i hi_acc, getD_app_left acc c j hj_acc]
            exact hprop_k i j hi_k' hj_k' hij hi' hj' hsh
        · intro d
          rw [List.count_append, List.count_singleton]
          by_cases hdc : d = c
          · subst hdc; simp only [beq_self_eq_true, ↓reduceIte]; omega
          · have hbeq : (c == d) = false := beq_false_of_ne (Ne.symm hdc)
            simp only [hbeq]
            exact hcnt_k d
        · intro d hd
          rw [List.mem_append, List.mem_singleton] at hd
          rcases hd with hd_acc | rfl
          · exact (hmax_k d hd_acc).trans (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) D)
          · rw [hlen_k'] at hc_le
            exact hc_le.trans (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) D)
  obtain ⟨hprop, hcnt, hmax⟩ := hprefix_inv Fs.length (le_refl _)
  have hgetD_eq : ∀ i : Fin Fs.length,
      ((List.range Fs.length).foldl step []).getD i.val 0 = greedyColor Fs H cap i := by
    intro i
    have hlt : i.val < ((List.range Fs.length).foldl step []).length := by
      rw [hprefix_len]; exact i.isLt
    simp only [greedyColor, greedyColorList, List.getD, List.getElem?_eq_getElem hlt]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hsh
    rw [← hgetD_eq i, ← hgetD_eq j]
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact hprop i.val j.val i.isLt j.isLt hlt i.isLt j.isLt hsh
    · exact absurd (Fin.ext heq) hij
    · have hsh' : sharesNonHeavyVar H Fs[j] Fs[i] = true := by
        rw [sharesNonHeavyVar_symm]; exact hsh
      exact (hprop j.val i.val j.isLt i.isLt hgt j.isLt i.isLt hsh').symm
  · intro c
    let l := greedyColorList Fs H cap
    have hcard_le : (Finset.univ.filter fun i : Fin Fs.length => greedyColor Fs H cap i = c).card ≤
        l.count c := by
      have hcount_eq : l.count c = (List.finRange l.length |>.filter fun i => l[i] == c).length := by
        rw [List.count_eq_length_filter]
        have h1 : l = (List.finRange l.length).map (fun i : Fin l.length => l[i]) := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
          simp
        conv_lhs => rw [h1, List.filter_map, List.length_map]
        rfl
      rw [hcount_eq]
      let S_f : Finset (Fin Fs.length) :=
        Finset.univ.filter fun i : Fin Fs.length => greedyColor Fs H cap i = c
      let L_f : List (Fin l.length) := (List.finRange l.length).filter fun i => l[i] == c
      have hnodup : L_f.Nodup := (List.nodup_finRange l.length).filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      refine Finset.card_le_card_of_injOn (fun i : Fin Fs.length =>
          (⟨i.val, by rw [length_greedyColorList]; exact i.isLt⟩ : Fin l.length))
        (fun i hi => ?_) (fun a _ b _ hab => by have h := congrArg Fin.val hab; exact Fin.ext h)
      have hi' : greedyColor Fs H cap i = c := by
        simpa [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ] using hi
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨List.mem_finRange _, beq_iff_eq.mpr hi'⟩))
    exact hcard_le.trans (hcnt c)
  · dsimp only [greedyColorCount]
    cases hFs : Fs.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hfold_le : ∀ (l : List Nat) (init bound : Nat),
          init ≤ bound → (∀ x ∈ l, x ≤ bound) → l.foldl max init ≤ bound := by
        intro l
        induction l with
        | nil => intro init bound h0 _; exact h0
        | cons x xs ih =>
            intro init bound h0 hx
            rw [List.foldl_cons]
            exact ih (max init x) bound (max_le h0 (hx x (by simp))) fun y hy => hx y (by simp [hy])
      have hm := hfold_le (greedyColorList Fs H cap) 0 (Fs.length / cap + D) (Nat.zero_le _) hmax
      omega
    · have hnil : Fs = [] := List.isEmpty_iff.mp hFs
      simp [hnil, greedyColorList]

/-- **Color-Count Bound (`O(L / k)`):**
When `1 ≤ ell`, `ell ≤ k`, `k * ell < S.card`, `∀ F ∈ Fs, F.leafSize ≤ ell`, and every variable in
`Fs` belongs to `S`, `greedyColor Fs (heavyVars Fs S) (max 1 (k / ell))` uses at most
`2 * ell * Fs.length + 10 * totalLeaves Fs + k` divided by `k` (plus `1`) colors. -/
theorem greedyColor_colors_le {n : Nat} (Fs : List (DMFormula n)) (S : Finset (Fin n))
    {k ell : Nat} (hell : 1 ≤ ell) (hellk : ell ≤ k) (hSk : k * ell < S.card)
    (hsizes : ∀ F ∈ Fs, F.leafSize ≤ ell)
    (hsupp : ∀ F ∈ Fs, ∀ v : Fin n, 0 < F.varOcc v → v ∈ S) :
    let cap := max 1 (k / ell)
    greedyColorCount Fs (heavyVars Fs S) cap * k ≤
      2 * ell * Fs.length + 10 * totalLeaves Fs + k := by
  intro cap
  have hk_pos : 0 < k := lt_of_lt_of_le hell hellk
  have hS_pos : 0 < S.card := lt_of_le_of_lt (Nat.zero_le _) hSk
  have hdiv_pos : 1 ≤ k / ell := Nat.div_pos hellk hell
  have hcap_eq : cap = k / ell := max_eq_right hdiv_pos
  have hcap_ge1 : 1 ≤ cap := by omega
  have h2cap : k ≤ 2 * (cap * ell) := by
    rw [hcap_eq]
    have hdm : ell * (k / ell) + k % ell = k := Nat.div_add_mod k ell
    have hmod : k % ell < ell := Nat.mod_lt k hell
    have hmul_ge : ell ≤ (k / ell) * ell := by
      calc ell = 1 * ell := (one_mul ell).symm
        _ ≤ (k / ell) * ell := Nat.mul_le_mul_right ell hdiv_pos
    nlinarith
  let D := 10 * totalLeaves Fs / k
  have hdeg : ∀ i : Fin Fs.length, (nonHeavyPartners Fs (heavyVars Fs S) i).card ≤ D := by
    intro i
    have hmul := nonHeavyPartners_card_mul_le Fs S hsizes hsupp i
    have hmul' : (nonHeavyPartners Fs (heavyVars Fs S) i).card * (k * ell) ≤
        (10 * totalLeaves Fs) * ell := by
      have h1 : (nonHeavyPartners Fs (heavyVars Fs S) i).card * (k * ell) ≤
          (nonHeavyPartners Fs (heavyVars Fs S) i).card * S.card :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hSk)
      calc (nonHeavyPartners Fs (heavyVars Fs S) i).card * (k * ell)
          ≤ (nonHeavyPartners Fs (heavyVars Fs S) i).card * S.card := h1
        _ ≤ 10 * ell * totalLeaves Fs := hmul
        _ = (10 * totalLeaves Fs) * ell := by ring
    have h1 : (nonHeavyPartners Fs (heavyVars Fs S) i).card * k ≤ 10 * totalLeaves Fs := by
      have hmul'' : ((nonHeavyPartners Fs (heavyVars Fs S) i).card * k) * ell ≤
          (10 * totalLeaves Fs) * ell := by
        simpa [Nat.mul_assoc] using hmul'
      exact Nat.le_of_mul_le_mul_right hmul'' hell
    exact (Nat.le_div_iff_mul_le hk_pos).mpr h1
  have hcol := (greedyColor_spec Fs (heavyVars Fs S) hcap_ge1 D hdeg).2.2
  have h1 : (Fs.length / cap) * k ≤ 2 * ell * Fs.length := by
    calc (Fs.length / cap) * k
        ≤ (Fs.length / cap) * (2 * (cap * ell)) := Nat.mul_le_mul_left _ h2cap
      _ = 2 * ell * ((Fs.length / cap) * cap) := by ring
      _ ≤ 2 * ell * Fs.length := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have h2 : D * k ≤ 10 * totalLeaves Fs := Nat.div_mul_le_self _ _
  calc greedyColorCount Fs (heavyVars Fs S) cap * k
      ≤ (Fs.length / cap + D + 1) * k := Nat.mul_le_mul_right k hcol
    _ = (Fs.length / cap) * k + D * k + k := by ring
    _ ≤ 2 * ell * Fs.length + 10 * totalLeaves Fs + k := by omega

end HeavyAndColoring

/-! ## Section 2: `(k, p)`-Wise Marginal Equivalence & `Claim 3.1` Shrinkage -/

section Claim31Shrinkage

/-- Real-valued Håstad shrinkage factor `c₀(p) = 10⁹ * (log(1/p) + 2)² + 2`. -/
noncomputable def c0Real (p : ℝ) : ℝ :=
  (10 ^ 9 : ℝ) * (Real.log (1 / p) + 2) ^ 2 + 2

/-- Integer upper bound `c₀Nat q = 10⁹ * (q + 2)² + 2` for `c₀(2^(-q))`. -/
def c0Nat (q : Nat) : Nat :=
  10 ^ 9 * (q + 2) ^ 2 + 2

/-- `2 < Real.exp 1` and `Real.exp 1 < 3`. -/
theorem two_lt_exp_one_lt_three : (2 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 3 :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

/-- `Real.log 2 < 1`. -/
theorem log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) two_lt_exp_one_lt_three.1
  rwa [Real.log_exp] at h

/-- `(3 : ℝ) < Real.exp 2`. -/
theorem three_lt_exp_two : (3 : ℝ) < Real.exp 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := two_lt_exp_one_lt_three.1
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  linarith [mul_self_nonneg (Real.exp 1 - 2), h1, h2]

/-- `c0Real` is at least `2` for all `p`. -/
theorem two_le_c0Real (p : ℝ) : (2 : ℝ) ≤ c0Real p := by
  dsimp only [c0Real]
  have hsq : 0 ≤ (10 ^ 9 : ℝ) * (Real.log (1 / p) + 2) ^ 2 := by positivity
  linarith

/-- For `p = 2^(-q)`, `c0Real p ≤ (c0Nat q : ℝ)`. -/
theorem c0Real_le_c0Nat (q : Nat) :
    c0Real ((1 : ℝ) / 2 ^ q) ≤ (c0Nat q : ℝ) := by
  dsimp only [c0Real, c0Nat]
  push_cast
  have hlog : Real.log (1 / ((1 : ℝ) / 2 ^ q)) ≤ (q : ℝ) := by
    rw [one_div_one_div, Real.log_pow]
    have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith [log_two_lt_one]
  have hlog_nn : 0 ≤ Real.log (1 / ((1 : ℝ) / 2 ^ q)) := by
    rw [one_div_one_div]
    exact Real.log_nonneg (by
      have h1 : (1 : Nat) ≤ 2 ^ q := Nat.one_le_pow _ _ (by decide)
      exact_mod_cast h1)
  have hsq : (Real.log (1 / ((1 : ℝ) / 2 ^ q)) + 2) ^ 2 ≤ ((q : ℝ) + 2) ^ 2 := by
    nlinarith
  linarith

/-- Convexity bound `Real.exp u ≤ 1 + 2 * u` for all `u ∈ [0, 1]`. -/
theorem exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + 2 * u := by
  let f : ℝ → ℝ := fun t => Real.exp t - (1 + 2 * t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.exp t - 2) t := fun t => by
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun x : ℝ => 1 + 2 * x) 2 t := by
      have hadd : HasDerivAt (fun x : ℝ => 1 + 2 * x) (0 + 2 * 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (2 : ℝ))
      exact hadd.congr_deriv (by ring)
    exact h1.sub h2
  have hf_cont : Continuous f :=
    Real.continuous_exp.sub (continuous_const.add (continuous_const.mul continuous_id))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 1 := log_two_lt_one
  by_cases hu_split : u ≤ Real.log 2
  · have hanti : AntitoneOn f (Set.Icc 0 (Real.log 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.log 2)) hf_cont.continuousOn
        (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [(hf_deriv x).deriv]
      have hxexp : Real.exp x ≤ 2 := by
        calc Real.exp x ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hx.2.le
          _ = 2 := Real.exp_log (by norm_num)
      linarith
    have hle := hanti ⟨le_rfl, hlog2_pos.le⟩ ⟨hu0, hu_split⟩ hu0
    have hf0 : f 0 = 0 := by simp [f]
    dsimp only [f] at hle
    linarith [hf0]
  · have hlog2_le : Real.log 2 ≤ u := le_of_not_ge hu_split
    have hmono : MonotoneOn f (Set.Icc (Real.log 2) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (Real.log 2) 1) hf_cont.continuousOn
        (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [interior_Icc] at hx
      rw [(hf_deriv x).deriv]
      have hxexp : 2 ≤ Real.exp x := by
        calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp x := Real.exp_le_exp.mpr hx.1.le
      linarith
    have hle := hmono ⟨hlog2_le, hu1⟩ ⟨hlog2_lt.le, le_rfl⟩ hu1
    have hf1 : f 1 ≤ 0 := by
      dsimp only [f]
      linarith [two_lt_exp_one_lt_three.2]
    dsimp only [f] at hle hf1
    linarith

/-- Extend a partial assignment on `U : Finset (Fin n)` (`Fin U.card → Bool`) to `Fin n → Bool`
by filling coordinates outside `U` with `false`. -/
noncomputable def extendFromU {n : Nat} (U : Finset (Fin n)) (b : Fin U.card → Bool) :
    Fin n → Bool :=
  fun v => if hv : v ∈ U then b (U.equivFin ⟨v, hv⟩) else false

/-- **Marginal Equivalence (`kwise_expect_eq_iid`):**
Under any `(k, p)`-wise independent Boolean generator `G : Seed → Fin n → Bool` over a nonempty
finite seed space, for any coordinate set `U` with `U.card ≤ k` and any real-valued observable
`Φ : (Fin n → Bool) → ℝ` depending only on `U`, the uniform seed expectation of `Φ (G s)` equals
its expectation under i.i.d. `Ber(p)^|U|` (`bernoulliProdIndepDist U.card ...`). -/
theorem kwise_expect_eq_iid {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    {n k : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {G : Seed → Fin n → Bool} (hG : IsKWiseIndepBool n k p G)
    (U : Finset (Fin n)) (hUk : U.card ≤ k)
    (Φ : (Fin n → Bool) → ℝ)
    (hΦ : ∀ x y : Fin n → Bool, (∀ v ∈ U, x v = y v) → Φ x = Φ y) :
    (∑ s : Seed, Φ (G s)) / (Fintype.card Seed : ℝ) =
      (bernoulliProdIndepDist U.card (fun _ => p) (fun _ => hp0) (fun _ => hp1)).expect
        (fun b => Φ (extendFromU U b)) := by
  let eU : Fin U.card ≃ U := (Finset.equivFin U).symm
  let ιU : Fin U.card → Fin n := fun j => (eU j).val
  have hιU : Function.Injective ιU := Subtype.val_injective.comp eU.injective
  let π : Seed → (Fin U.card → Bool) := fun s j => G s (ιU j)
  have hfiber : (∑ s : Seed, Φ (G s)) =
      ∑ b : Fin U.card → Bool,
        ∑ _s ∈ Finset.univ.filter (fun s : Seed => π s = b), Φ (extendFromU U b) := by
    rw [← Finset.sum_fiberwise Finset.univ π (fun s => Φ (G s))]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    refine hΦ (G s) (extendFromU U b) fun v hv => ?_
    simp only [extendFromU, hv, ↓reduceDIte]
    have hval := congrFun hs (U.equivFin ⟨v, hv⟩)
    dsimp only [π, ιU, eU] at hval
    simpa [Equiv.symm_apply_apply] using hval
  have hcardS_pos : (0 : ℝ) < (Fintype.card Seed : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Seed)
  have hcardS_ne : (Fintype.card Seed : ℝ) ≠ 0 := ne_of_gt hcardS_pos
  rw [hfiber]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.sum_div]
  dsimp only [FinDist.expect, bernoulliProdIndepDist]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hkwise := hG U.card hUk ιU hιU b
  have hfilt_eq : (Finset.univ.filter fun s : Seed => π s = b) =
      (Finset.univ.filter fun s : Seed => ∀ j : Fin U.card, G s (ιU j) = b j) := by
    ext s; simp [π, funext_iff]
  rw [hfilt_eq]
  have hcard_eq : ((Finset.univ.filter fun s : Seed => ∀ j : Fin U.card, G s (ιU j) = b j).card : ℝ) =
      (Fintype.card Seed : ℝ) * ∏ j : Fin U.card, (if b j = true then p else 1 - p) := by
    rw [← hkwise]
    field_simp [hcardS_ne]
  rw [hcard_eq]
  field_simp [hcardS_ne]

/-- **Marginal Probability Equivalence (`kwise_prob_eq_iid`):**
Specializes `kwise_expect_eq_iid` to any decidable event `P` depending only on `U` (`|U| ≤ k`). -/
theorem kwise_prob_eq_iid {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    {n k : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {G : Seed → Fin n → Bool} (hG : IsKWiseIndepBool n k p G)
    (U : Finset (Fin n)) (hUk : U.card ≤ k)
    (P : (Fin n → Bool) → Prop) [DecidablePred P]
    (hP : ∀ x y : Fin n → Bool, (∀ v ∈ U, x v = y v) → (P x ↔ P y)) :
    ((Finset.univ.filter fun s : Seed => P (G s)).card : ℝ) / (Fintype.card Seed : ℝ) =
      (bernoulliProdIndepDist U.card (fun _ => p) (fun _ => hp0) (fun _ => hp1)).prob
        (fun b => P (extendFromU U b)) := by
  have hΦ := kwise_expect_eq_iid hp0 hp1 hG U hUk (fun x => if P x then (1 : ℝ) else 0)
    (fun x y hxy => by simp [hP x y hxy])
  have hL : (∑ s : Seed, if P (G s) then (1 : ℝ) else 0) / (Fintype.card Seed : ℝ) =
      ((Finset.univ.filter fun s : Seed => P (G s)).card : ℝ) / (Fintype.card Seed : ℝ) := by
    congr 1
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
  have hR : (bernoulliProdIndepDist U.card (fun _ => p) (fun _ => hp0) (fun _ => hp1)).expect
      (fun b => if P (extendFromU U b) then (1 : ℝ) else 0) =
      (bernoulliProdIndepDist U.card (fun _ => p) (fun _ => hp0) (fun _ => hp1)).prob
        (fun b => P (extendFromU U b)) :=
    (FinDist.prob_eq_expect_ite _ _).symm
  rw [← hL, ← hR]
  exact hΦ

/-- Build a restriction `Restriction n` from a free-variable mask `freeMask : Fin n → Bool`
(`true ↦ none`) and fixed bit values `fixBits : Fin n → Bool` (`false ↦ some (fixBits v)`). -/
def randRestr {n : Nat} (freeMask fixBits : Fin n → Bool) : Restriction n :=
  fun v => if freeMask v then none else some (fixBits v)

private theorem restrExpect_two_factor {n : Nat} {p : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (A : Finset (Fin n)) (f g : Restriction n → ℝ)
    (hf : ∀ ρ₁ ρ₂ : Restriction n, (∀ v ∈ A, ρ₁ v = ρ₂ v) → f ρ₁ = f ρ₂)
    (hg : ∀ ρ₁ ρ₂ : Restriction n, (∀ v ∉ A, ρ₁ v = ρ₂ v) → g ρ₁ = g ρ₂) :
    restrExpect p (fun ρ => f ρ * g ρ) = restrExpect p f * restrExpect p g := by
  let Ac : Finset (Fin n) := Aᶜ
  let split : Restriction n ≃ (A → Option Bool) × (Ac → Option Bool) :=
    { toFun := fun ρ => (fun v => ρ v.1, fun v => ρ v.1)
      invFun := fun p' v => if hv : v ∈ A then p'.1 ⟨v, hv⟩ else p'.2 ⟨v, Finset.mem_compl.mpr hv⟩
      left_inv := fun ρ => funext fun v => by by_cases hv : v ∈ A <;> simp [hv]
      right_inv := fun p' => Prod.ext
        (funext fun v => by simp [v.2])
        (funext fun v => by
          have hv : v.1 ∉ A := Finset.mem_compl.mp v.2
          simp [hv]) }
  have hwt : ∀ ρ : Restriction n,
      restrWeight p ρ =
        (∏ v : A, coordWeight p ((split ρ).1 v)) *
        (∏ v : Ac, coordWeight p ((split ρ).2 v)) := by
    intro ρ
    unfold restrWeight
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v => v ∈ A)
        (fun v => coordWeight p (ρ v))]
    congr 1
    · refine Finset.prod_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨v, hv⟩ _ => ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
        (fun _ _ => rfl)
    · refine Finset.prod_bij (fun v hv =>
          ⟨v, Finset.mem_compl.mpr (Finset.mem_filter.mp hv).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨v, hv⟩ _ => ⟨v, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_compl.mp hv⟩, rfl⟩)
        (fun _ _ => rfl)
  let f₀ : (A → Option Bool) → ℝ := fun r₁ => f (split.symm (r₁, fun _ => none))
  let g₀ : (Ac → Option Bool) → ℝ := fun r₂ => g (split.symm (fun _ => none, r₂))
  have hf_eq : ∀ ρ : Restriction n, f ρ = f₀ (split ρ).1 := fun ρ =>
    hf ρ _ fun v hv => by simp [split, hv]
  have hg_eq : ∀ ρ : Restriction n, g ρ = g₀ (split ρ).2 := fun ρ =>
    hg ρ _ fun v hv => by simp [split, hv]
  have hsum_A : ∑ r₁ : A → Option Bool, (∏ v : A, coordWeight p (r₁ v)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : A) (o : Option Bool) => coordWeight p o)]
    simp only [Fintype.sum_option, Fintype.sum_bool, coordWeight, Finset.prod_const]
    have h1 : p + ((1 - p) / 2 + (1 - p) / 2) = 1 := by ring
    rw [h1, one_pow]
  have hsum_Ac : ∑ r₂ : Ac → Option Bool, (∏ v : Ac, coordWeight p (r₂ v)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Ac) (o : Option Bool) => coordWeight p o)]
    simp only [Fintype.sum_option, Fintype.sum_bool, coordWeight, Finset.prod_const]
    have h1 : p + ((1 - p) / 2 + (1 - p) / 2) = 1 := by ring
    rw [h1, one_pow]
  have hL : restrExpect p (fun ρ => f ρ * g ρ) =
      (∑ r₁ : A → Option Bool, (∏ v : A, coordWeight p (r₁ v)) * f₀ r₁) *
      (∑ r₂ : Ac → Option Bool, (∏ v : Ac, coordWeight p (r₂ v)) * g₀ r₂) := by
    dsimp only [restrExpect]
    have hsum1 : (∑ ρ : Restriction n, restrWeight p ρ * (f ρ * g ρ)) =
        ∑ z : (A → Option Bool) × (Ac → Option Bool),
          ((∏ v : A, coordWeight p (z.1 v)) * f₀ z.1) *
          ((∏ v : Ac, coordWeight p (z.2 v)) * g₀ z.2) := by
      refine Fintype.sum_equiv split _ _ fun ρ => ?_
      rw [hwt ρ, hf_eq ρ, hg_eq ρ]
      ring
    rw [hsum1, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hf_exp : restrExpect p f =
      ∑ r₁ : A → Option Bool, (∏ v : A, coordWeight p (r₁ v)) * f₀ r₁ := by
    dsimp only [restrExpect]
    have hsum1 : (∑ ρ : Restriction n, restrWeight p ρ * f ρ) =
        ∑ z : (A → Option Bool) × (Ac → Option Bool),
          ((∏ v : A, coordWeight p (z.1 v)) * f₀ z.1) * (∏ v : Ac, coordWeight p (z.2 v)) := by
      refine Fintype.sum_equiv split _ _ fun ρ => ?_
      rw [hwt ρ, hf_eq ρ]; ring
    rw [hsum1, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum_Ac, mul_one]
  have hg_exp : restrExpect p g =
      ∑ r₂ : Ac → Option Bool, (∏ v : Ac, coordWeight p (r₂ v)) * g₀ r₂ := by
    dsimp only [restrExpect]
    have hsum1 : (∑ ρ : Restriction n, restrWeight p ρ * g ρ) =
        ∑ z : (A → Option Bool) × (Ac → Option Bool),
          (∏ v : A, coordWeight p (z.1 v)) * ((∏ v : Ac, coordWeight p (z.2 v)) * g₀ z.2) := by
      refine Fintype.sum_equiv split _ _ fun ρ => ?_
      rw [hwt ρ, hg_eq ρ]; ring
    rw [hsum1, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsum_A, one_mul]
  rw [hL, hf_exp, hg_exp]

private theorem restrExpect_prod_of_disjoint {n t : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X : Fin t → Finset (Fin n)) (hdisj : ∀ i j : Fin t, i ≠ j → Disjoint (X i) (X j))
    (g : Fin t → Restriction n → ℝ)
    (hg : ∀ (i : Fin t) (ρ₁ ρ₂ : Restriction n), (∀ v ∈ X i, ρ₁ v = ρ₂ v) → g i ρ₁ = g i ρ₂) :
    restrExpect p (fun ρ => ∏ i : Fin t, g i ρ) = ∏ i : Fin t, restrExpect p (g i) := by
  have hind : ∀ s : Finset (Fin t),
      restrExpect p (fun ρ => ∏ i ∈ s, g i ρ) = ∏ i ∈ s, restrExpect p (g i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [restrExpect_const]
    | insert a s has ih =>
        simp_rw [Finset.prod_insert has]
        rw [restrExpect_two_factor hp0 hp1 (X a) (g a) (fun ρ' => ∏ i ∈ s, g i ρ')
            (hg a) (fun ρ₁ ρ₂ hρ => ?_), ih]
        refine Finset.prod_congr rfl fun i hi => hg i ρ₁ ρ₂ fun v hv => ?_
        apply hρ v
        intro hv_a
        have hne : a ≠ i := fun heq => has (heq ▸ hi)
        exact Finset.disjoint_left.mp (hdisj a i hne) hv_a hv
  exact hind Finset.univ

/-- Any formula `F` evaluated under restriction `ρ` depends only on `ρ` on `varSupport F`. -/
theorem restrictEval_eq_of_eq_on_support {n : Nat} (F : DMFormula n) {ρ₁ ρ₂ : Restriction n}
    (h : ∀ v ∈ varSupport F, ρ₁ v = ρ₂ v) :
    restrictEval F.eval ρ₁ = restrictEval F.eval ρ₂ := by
  funext x
  simp only [restrictEval]
  induction F with
  | const _ => rfl
  | lit i pos =>
      have hi : i ∈ varSupport (.lit i pos) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [DMFormula.varOcc]⟩
      simp only [DMFormula.eval, fillRestr, h i hi]
  | and a b iha ihb =>
      have ha := iha fun v hv => h v (by
        have hv' : 0 < a.varOcc v := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [DMFormula.varOcc]; exact Nat.add_pos_left hv' _⟩)
      have hb := ihb fun v hv => h v (by
        have hv' : 0 < b.varOcc v := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [DMFormula.varOcc]; exact Nat.add_pos_right _ hv'⟩)
      simp only [DMFormula.eval, ha, hb]
  | or a b iha ihb =>
      have ha := iha fun v hv => h v (by
        have hv' : 0 < a.varOcc v := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [DMFormula.varOcc]; exact Nat.add_pos_left hv' _⟩)
      have hb := ihb fun v hv => h v (by
        have hv' : 0 < b.varOcc v := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [DMFormula.varOcc]; exact Nat.add_pos_right _ hv'⟩)
      simp only [DMFormula.eval, ha, hb]

/-- Product-distribution bridge: `restrExpect p Φ` over `Restriction n` equals the expectation
over independent `freeMask ~ Ber(p)^n` and uniform `fixBits ∈ {0, 1}^n` of `Φ (randRestr freeMask fixBits)`. -/
theorem restrExpect_eq_bernoulli_unif {n : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Φ : Restriction n → ℝ) :
    restrExpect p Φ =
      (bernoulliProdIndepDist n (fun _ => p) (fun _ => hp0) (fun _ => hp1)).expect fun mask =>
        (∑ bits : Fin n → Bool, Φ (randRestr mask bits)) / (2 ^ n : ℝ) := by
  have h2_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  let oneCoord : Fin n → Option Bool → ℝ := fun _ o => coordWeight p o
  have hcoord : ∀ v : Fin n, ∀ ρv : Option Bool,
      coordWeight p ρv =
        ∑ m : Bool, (if m = true then p else 1 - p) *
          ((∑ b : Bool, if (if m then none else some b) = ρv then (1 : ℝ) else 0) / 2) := by
    intro v ρv
    cases ρv with
    | none =>
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, reduceCtorEq, add_zero,
          coordWeight]
        ring
    | some bv =>
        cases bv <;>
        · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, reduceCtorEq,
            Option.some.injEq, Bool.true_eq_false, Bool.false_eq_true, zero_add, add_zero,
            coordWeight]
          ring
  dsimp only [FinDist.expect, bernoulliProdIndepDist, restrExpect]
  have hsplit : (∑ mask : Fin n → Bool,
      (∏ i : Fin n, if mask i = true then p else 1 - p) *
        ((∑ bits : Fin n → Bool, Φ (randRestr mask bits)) / (2 ^ n : ℝ))) =
      ∑ ρ : Restriction n, Φ ρ *
        ∑ p' ∈ (Finset.univ.filter fun mb : (Fin n → Bool) × (Fin n → Bool) =>
            randRestr mb.1 mb.2 = ρ),
          (∏ i : Fin n, if p'.1 i = true then p else 1 - p) / (2 ^ n : ℝ) := by
    have h1 : (∑ mask : Fin n → Bool,
        (∏ i : Fin n, if mask i = true then p else 1 - p) *
          ((∑ bits : Fin n → Bool, Φ (randRestr mask bits)) / (2 ^ n : ℝ))) =
        ∑ mb : (Fin n → Bool) × (Fin n → Bool),
          Φ (randRestr mb.1 mb.2) *
            ((∏ i : Fin n, if mb.1 i = true then p else 1 - p) / (2 ^ n : ℝ)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun mask _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun bits _ => by ring
    rw [h1, ← Finset.sum_fiberwise Finset.univ
      (fun mb : (Fin n → Bool) × (Fin n → Bool) => randRestr mb.1 mb.2)
      (fun mb : (Fin n → Bool) × (Fin n → Bool) => Φ (randRestr mb.1 mb.2) *
        ((∏ i : Fin n, if mb.1 i = true then p else 1 - p) / (2 ^ n : ℝ)))]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun mb hmb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmb
    rw [hmb]
  rw [hsplit]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hwt_eq : (∑ p' ∈ (Finset.univ.filter fun mb : (Fin n → Bool) × (Fin n → Bool) =>
        randRestr mb.1 mb.2 = ρ),
      (∏ i : Fin n, if p'.1 i = true then p else 1 - p) / (2 ^ n : ℝ)) =
      restrWeight p ρ := by
    have hprod_sum : (∑ mb : (Fin n → Bool) × (Fin n → Bool),
        (if randRestr mb.1 mb.2 = ρ then
          (∏ i : Fin n, if mb.1 i = true then p else 1 - p) else 0)) / (2 ^ n : ℝ) =
        (∏ i : Fin n, ∑ m : Bool, (if m = true then p else 1 - p) *
          (∑ b : Bool, if (if m then none else some b) = ρ i then (1 : ℝ) else 0)) / (2 ^ n : ℝ) := by
      congr 1
      have hite : (∑ mb : (Fin n → Bool) × (Fin n → Bool),
          (if randRestr mb.1 mb.2 = ρ then
            (∏ i : Fin n, if mb.1 i = true then p else 1 - p) else 0)) =
          ∑ mb : (Fin n → Bool) × (Fin n → Bool),
            ∏ i : Fin n, (if mb.1 i = true then p else 1 - p) *
              (if (if mb.1 i then none else some (mb.2 i)) = ρ i then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun mb _ => ?_
        by_cases heq : randRestr mb.1 mb.2 = ρ
        · simp only [heq, ↓reduceIte]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hi := congrFun heq i
          simp only [randRestr] at hi
          simp [hi]
        · simp only [heq, ↓reduceIte]
          have hne : ∃ i : Fin n, (if mb.1 i then none else some (mb.2 i)) ≠ ρ i := by
            by_contra hall
            push Not at hall
            exact heq (funext hall)
          obtain ⟨i₀, hi₀⟩ := hne
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
      rw [hite, Fintype.sum_prod_type]
      have hfactor : ∀ mask : Fin n → Bool,
          (∑ bits : Fin n → Bool, ∏ i : Fin n,
            (if mask i = true then p else 1 - p) *
              (if (if mask i then none else some (bits i)) = ρ i then (1 : ℝ) else 0)) =
          ∏ i : Fin n, (if mask i = true then p else 1 - p) *
            (∑ b : Bool, if (if mask i then none else some b) = ρ i then (1 : ℝ) else 0) := by
        intro mask
        rw [← Fintype.prod_sum (fun i b =>
          (if mask i = true then p else 1 - p) *
            (if (if mask i then none else some b) = ρ i then (1 : ℝ) else 0))]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
      simp_rw [hfactor]
      exact (Fintype.prod_sum (fun i m =>
        (if m = true then p else 1 - p) *
          (∑ b : Bool, if (if m then none else some b) = ρ i then (1 : ℝ) else 0))).symm
    have hfin : (∑ p' ∈ Finset.univ.filter (fun mb : (Fin n → Bool) × (Fin n → Bool) =>
        randRestr mb.1 mb.2 = ρ),
        (∏ i : Fin n, if p'.1 i = true then p else 1 - p) / (2 ^ n : ℝ)) =
        (∏ i : Fin n, ∑ m : Bool, (if m = true then p else 1 - p) *
          (∑ b : Bool, if (if m then none else some b) = ρ i then (1 : ℝ) else 0)) / (2 ^ n : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_filter]
      exact hprod_sum
    rw [hfin]
    have h2n : (2 : ℝ) ^ n = ∏ _i : Fin n, (2 : ℝ) := by simp
    rw [h2n, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    simp_rw [mul_div_assoc]
    rw [← hcoord i (ρ i)]
  rw [hwt_eq, mul_comm]

/-- **Tal (2015) `Claim 3.1` (Independent-Outside-`H` Shrinkage WHP):**
Suppose `1 ≤ ell`, `1 ≤ t`, `0 < p ≤ 1`, `p ^ 2 * ell ≤ 1`, and formulas `Fs : Fin t → DMFormula n`
each have `(Fs i).leafSize ≤ ell` and pairwise disjoint variable supports outside `H : Finset (Fin n)`.
Then over `freeMask ~ Ber(p)^n` (leaving `v` free outside `H` iff `freeMask v = true`), the
expectation over `freeMask` of the conditional bad probability
`Pr_{ρ ∈ {0,1}^n}[∑ i, minLeafSize (restrictEval (Fs i).eval`
`  (randRestr (fun v => if v ∈ H then false else freeMask v) ρ)) ≥ 16 * t * c0Real p]`
is at most `Real.exp (-14 * t * c0Real p / ell)` (hence `≤ Real.exp (-28 * t / ell)`). -/
theorem tal15_claim31_expect_le {n t ell : Nat} (hell : 1 ≤ ell) (ht : 1 ≤ t)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hpell : p ^ 2 * (ell : ℝ) ≤ 1)
    (H : Finset (Fin n)) (Fs : Fin t → DMFormula n)
    (hsizes : ∀ i : Fin t, (Fs i).leafSize ≤ ell)
    (hdisj : ∀ i j : Fin t, i ≠ j → ∀ v : Fin n, v ∉ H →
      0 < (Fs i).varOcc v → (Fs j).varOcc v = 0) :
    let hp0' : 0 ≤ p := le_of_lt hp0
    let dist := bernoulliProdIndepDist n (fun _ => p) (fun _ => hp0') (fun _ => hp1)
    dist.expect (fun mask =>
      (∑ bits : Fin n → Bool,
        if 16 * (t : ℝ) * c0Real p ≤
            ∑ i : Fin t, (minLeafSize (restrictEval (Fs i).eval
              (randRestr (fun v => if v ∈ H then false else mask v) bits)) : ℝ)
        then (1 : ℝ) else 0) / (2 ^ n : ℝ)) ≤
      Real.exp (-14 * (t : ℝ) * c0Real p / (ell : ℝ)) := by
  intro hp0' dist
  have hell_pos : (0 : ℝ) < (ell : ℝ) := by exact_mod_cast hell
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hc0_ge2 : (2 : ℝ) ≤ c0Real p := two_le_c0Real p
  -- First, for EVERY fixed `ρ₀ : Fin n → Bool` on `H`, bound `R_p`-expectation of `exp(∑ L*(φ_i|_ρ) / ell)`.
  have hper_rho0 : ∀ ρ₀ : Fin n → Bool,
      restrExpect p (fun ρ =>
        if 16 * (t : ℝ) * c0Real p ≤
            ∑ i : Fin t, (minLeafSize (restrictEval (plugSet (Fs i) H ρ₀).eval ρ) : ℝ)
        then (1 : ℝ) else 0) ≤
      Real.exp (-14 * (t : ℝ) * c0Real p / (ell : ℝ)) := by
    intro ρ₀
    let φ : Fin t → DMFormula n := fun i => plugSet (Fs i) H ρ₀
    let X : Fin t → Finset (Fin n) := fun i => varSupport (φ i)
    have hX_disj : ∀ i j : Fin t, i ≠ j → Disjoint (X i) (X j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro v hvi hvj
      simp only [X, varSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        φ, varOcc_plugSet] at hvi hvj
      by_cases hvH : v ∈ H
      · simp [hvH] at hvi
      · simp only [hvH, ↓reduceIte] at hvi hvj
        have h0 := hdisj i j hij v hvH hvi
        omega
    let g : Fin t → Restriction n → ℝ := fun i ρ =>
      Real.exp ((minLeafSize (restrictEval (φ i).eval ρ) : ℝ) / (ell : ℝ))
    have hg_ind : ∀ (i : Fin t) (ρ₁ ρ₂ : Restriction n),
        (∀ v ∈ X i, ρ₁ v = ρ₂ v) → g i ρ₁ = g i ρ₂ := by
      intro i ρ₁ ρ₂ hρ
      dsimp only [g]
      have hev := restrictEval_eq_of_eq_on_support (φ i) hρ
      rw [hev]
    have hprod_exp : restrExpect p (fun ρ => ∏ i : Fin t, g i ρ) =
        ∏ i : Fin t, restrExpect p (g i) :=
      restrExpect_prod_of_disjoint hp0' hp1 X hX_disj g hg_ind
    have hper_i : ∀ i : Fin t,
        restrExpect p (g i) ≤ Real.exp (2 * c0Real p / (ell : ℝ)) := by
      intro i
      have hle_exp : ∀ ρ : Restriction n,
          g i ρ ≤ 1 + 2 * ((minLeafSize (restrictEval (φ i).eval ρ) : ℝ) / (ell : ℝ)) := by
        intro ρ
        have hm_le : minLeafSize (restrictEval (φ i).eval ρ) ≤ ell := by
          calc minLeafSize (restrictEval (φ i).eval ρ)
              ≤ (restrictForm (φ i) ρ).leafSize :=
                minLeafSize_le_leafSize (fun x => eval_restrictForm (φ i) ρ x)
            _ ≤ (φ i).leafSize := leafSize_restrictForm_le _ _
            _ ≤ (Fs i).leafSize := leafSize_plugSet_le _ _ _
            _ ≤ ell := hsizes i
        have hu0 : 0 ≤ (minLeafSize (restrictEval (φ i).eval ρ) : ℝ) / (ell : ℝ) := by positivity
        have hu1 : (minLeafSize (restrictEval (φ i).eval ρ) : ℝ) / (ell : ℝ) ≤ 1 := by
          rw [div_le_one hell_pos]
          exact_mod_cast hm_le
        exact exp_le_one_add_two_mul hu0 hu1
      have hmono := restrExpect_mono hp0' hp1 hle_exp
      have hlin : restrExpect p (fun ρ =>
          1 + 2 * ((minLeafSize (restrictEval (φ i).eval ρ) : ℝ) / (ell : ℝ))) =
          1 + (2 / (ell : ℝ)) *
            restrExpect p (fun ρ => (minLeafSize (restrictEval (φ i).eval ρ) : ℝ)) := by
        have h1 : (fun ρ => 1 + 2 * ((minLeafSize (restrictEval (φ i).eval ρ) : ℝ) / (ell : ℝ))) =
            fun ρ => (1 : ℝ) + (2 / (ell : ℝ)) *
              (minLeafSize (restrictEval (φ i).eval ρ) : ℝ) := by
          funext ρ; ring
        rw [h1, restrExpect_add, restrExpect_const, restrExpect_const_mul]
      have hsh := hastad98_quadratic_shrinkage (φ i) hp0 hp1
      have hφ_le : ((φ i).leafSize : ℝ) ≤ (ell : ℝ) := by
        exact_mod_cast (leafSize_plugSet_le (Fs i) H ρ₀).trans (hsizes i)
      have hc0_sh : (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2 * ((φ i).leafSize : ℝ) + 2 ≤
          c0Real p := by
        dsimp only [c0Real]
        have hB2 : 0 ≤ (10 ^ 9 : ℝ) * (Real.log (1 / p) + 2) ^ 2 := by positivity
        have hB3 : 0 ≤ (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2 := by positivity
        have hstep1 : (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2 * ((φ i).leafSize : ℝ) ≤
            (10 ^ 9 : ℝ) * (Real.log (1 / p) + 2) ^ 2 * (p ^ 2 * (ell : ℝ)) := by
          calc (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2 * ((φ i).leafSize : ℝ)
              ≤ (10 ^ 9 : ℝ) * p ^ 2 * (Real.log (1 / p) + 2) ^ 2 * (ell : ℝ) :=
                mul_le_mul_of_nonneg_left hφ_le hB3
            _ = (10 ^ 9 : ℝ) * (Real.log (1 / p) + 2) ^ 2 * (p ^ 2 * (ell : ℝ)) := by ring
        have hstep2 : (10 ^ 9 : ℝ) * (Real.log (1 / p) + 2) ^ 2 * (p ^ 2 * (ell : ℝ)) ≤
            (10 ^ 9 : ℝ) * (Real.log (1 / p) + 2) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hpell hB2
        linarith
      have hexp_mean : restrExpect p (g i) ≤ 1 + 2 * c0Real p / (ell : ℝ) := by
        have h2 := le_trans hsh hc0_sh
        have h3 : (2 / (ell : ℝ)) *
            restrExpect p (fun ρ => (minLeafSize (restrictEval (φ i).eval ρ) : ℝ)) ≤
            2 * c0Real p / (ell : ℝ) := by
          calc (2 / (ell : ℝ)) *
                restrExpect p (fun ρ => (minLeafSize (restrictEval (φ i).eval ρ) : ℝ))
              ≤ (2 / (ell : ℝ)) * c0Real p := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 2 * c0Real p / (ell : ℝ) := by ring
        linarith [hmono, hlin]
      exact hexp_mean.trans (by
        have heq : 1 + 2 * c0Real p / (ell : ℝ) = 2 * c0Real p / (ell : ℝ) + 1 := by ring
        rw [heq]
        exact Real.add_one_le_exp _)
    have hmgf : restrExpect p (fun ρ =>
        Real.exp ((∑ i : Fin t, (minLeafSize (restrictEval (φ i).eval ρ) : ℝ)) / (ell : ℝ))) ≤
        Real.exp (2 * (t : ℝ) * c0Real p / (ell : ℝ)) := by
      have hprod_eq : (fun ρ => Real.exp
          ((∑ i : Fin t, (minLeafSize (restrictEval (φ i).eval ρ) : ℝ)) / (ell : ℝ))) =
          fun ρ => ∏ i : Fin t, g i ρ := by
        funext ρ
        dsimp only [g]
        rw [Finset.sum_div, Real.exp_sum]
      rw [hprod_eq, hprod_exp]
      calc ∏ i : Fin t, restrExpect p (g i)
          ≤ ∏ _i : Fin t, Real.exp (2 * c0Real p / (ell : ℝ)) :=
            prod_le_prod_real Finset.univ _ _ (fun i _ => by
              exact Finset.sum_nonneg fun ρ _ =>
                mul_nonneg (restrWeight_nonneg hp0' hp1 ρ) (le_of_lt (Real.exp_pos _)))
              (fun i _ => hper_i i)
        _ = (Real.exp (2 * c0Real p / (ell : ℝ))) ^ t := by simp
        _ = Real.exp ((t : ℝ) * (2 * c0Real p / (ell : ℝ))) :=
            (Real.exp_nat_mul _ t).symm
        _ = Real.exp (2 * (t : ℝ) * c0Real p / (ell : ℝ)) := by congr 1; ring
    let thr := Real.exp (16 * (t : ℝ) * c0Real p / (ell : ℝ))
    have hthr_pos : 0 < thr := Real.exp_pos _
    have hmark : thr * restrProb p (fun ρ =>
        16 * (t : ℝ) * c0Real p ≤
          ∑ i : Fin t, (minLeafSize (restrictEval (φ i).eval ρ) : ℝ)) ≤
        restrExpect p (fun ρ =>
          Real.exp ((∑ i : Fin t, (minLeafSize (restrictEval (φ i).eval ρ) : ℝ)) / (ell : ℝ))) := by
      refine mul_restrProb_le_restrExpect hp0' hp1 (fun _ => le_of_lt (Real.exp_pos _)) ?_
      intro ρ hρ
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hρ (le_of_lt hell_pos))
    have hprob_eq : restrProb p (fun ρ =>
        16 * (t : ℝ) * c0Real p ≤
          ∑ i : Fin t, (minLeafSize (restrictEval (φ i).eval ρ) : ℝ)) =
        restrExpect p (fun ρ =>
          if 16 * (t : ℝ) * c0Real p ≤
              ∑ i : Fin t, (minLeafSize (restrictEval (φ i).eval ρ) : ℝ)
          then (1 : ℝ) else 0) := by
      simp only [restrProb, restrExpect, mul_ite, mul_one, mul_zero]
    rw [← hprob_eq]
    have hbound := (le_div_iff₀' hthr_pos).mpr (le_trans hmark hmgf)
    have hsub : Real.exp (2 * (t : ℝ) * c0Real p / (ell : ℝ)) / thr =
        Real.exp (-14 * (t : ℝ) * c0Real p / (ell : ℝ)) := by
      dsimp only [thr]
      rw [← Real.exp_sub]
      congr 1; ring
    exact hbound.trans hsub.le
  -- Bridge `plugSet (Fs i) H ρ₀` under `randRestr mask bits` to `(Fs i)` under
  -- `randRestr (fun v => if v ∈ H then false else mask v) (combBits ρ₀ bits)`, then average over `ρ₀`.
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt h2n_pos
  have hbridge : ∀ (mask ρ₀ bits : Fin n → Bool) (i : Fin t),
      restrictEval (plugSet (Fs i) H ρ₀).eval (randRestr mask bits) =
        restrictEval (Fs i).eval
          (randRestr (fun v => if v ∈ H then false else mask v)
            (fun v => if v ∈ H then ρ₀ v else bits v)) := by
    intro mask ρ₀ bits i
    funext x
    simp only [restrictEval, plugSet, eval_restrictForm]
    congr 1
    funext v
    by_cases hvH : v ∈ H
    · simp [fillRestr, randRestr, hvH]
    · simp [fillRestr, randRestr, hvH]
  have havg_rho0 : (∑ ρ₀ : Fin n → Bool,
      dist.expect (fun mask =>
        (∑ bits : Fin n → Bool,
          if 16 * (t : ℝ) * c0Real p ≤
              ∑ i : Fin t, (minLeafSize (restrictEval (plugSet (Fs i) H ρ₀).eval
                (randRestr mask bits)) : ℝ)
          then (1 : ℝ) else 0) / (2 ^ n : ℝ))) ≤
      (2 ^ n : ℝ) * Real.exp (-14 * (t : ℝ) * c0Real p / (ell : ℝ)) := by
    calc (∑ ρ₀ : Fin n → Bool,
          dist.expect (fun mask =>
            (∑ bits : Fin n → Bool,
              if 16 * (t : ℝ) * c0Real p ≤
                  ∑ i : Fin t, (minLeafSize (restrictEval (plugSet (Fs i) H ρ₀).eval
                    (randRestr mask bits)) : ℝ)
              then (1 : ℝ) else 0) / (2 ^ n : ℝ)))
        ≤ ∑ _ρ₀ : Fin n → Bool, Real.exp (-14 * (t : ℝ) * c0Real p / (ell : ℝ)) := by
          refine Finset.sum_le_sum fun ρ₀ _ => ?_
          dsimp only [dist]
          let Φρ₀ : Restriction n → ℝ := fun ρ =>
            if 16 * (t : ℝ) * c0Real p ≤
                ∑ i : Fin t, (minLeafSize (restrictEval (plugSet (Fs i) H ρ₀).eval ρ) : ℝ)
            then (1 : ℝ) else 0
          change (bernoulliProdIndepDist n (fun _ => p) (fun _ => hp0') (fun _ => hp1)).expect
              (fun mask => (∑ bits : Fin n → Bool, Φρ₀ (randRestr mask bits)) / (2 ^ n : ℝ)) ≤
            Real.exp (-14 * (t : ℝ) * c0Real p / (ell : ℝ))
          rw [← restrExpect_eq_bernoulli_unif hp0' hp1 Φρ₀]
          exact hper_rho0 ρ₀
      _ = (2 ^ n : ℝ) * Real.exp (-14 * (t : ℝ) * c0Real p / (ell : ℝ)) := by
          simp [Fintype.card_bool]
  let swapH : (Fin n → Bool) × (Fin n → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) :=
    { toFun := fun z =>
        (fun v => if v ∈ H then z.1 v else z.2 v,
         fun v => if v ∈ H then z.2 v else z.1 v)
      invFun := fun z =>
        (fun v => if v ∈ H then z.1 v else z.2 v,
         fun v => if v ∈ H then z.2 v else z.1 v)
      left_inv := fun z => Prod.ext
        (funext fun v => by by_cases hv : v ∈ H <;> simp [hv])
        (funext fun v => by by_cases hv : v ∈ H <;> simp [hv])
      right_inv := fun z => Prod.ext
        (funext fun v => by by_cases hv : v ∈ H <;> simp [hv])
        (funext fun v => by by_cases hv : v ∈ H <;> simp [hv]) }
  have hsum_eq : (∑ ρ₀ : Fin n → Bool,
      dist.expect (fun mask =>
        (∑ bits : Fin n → Bool,
          if 16 * (t : ℝ) * c0Real p ≤
              ∑ i : Fin t, (minLeafSize (restrictEval (plugSet (Fs i) H ρ₀).eval
                (randRestr mask bits)) : ℝ)
          then (1 : ℝ) else 0) / (2 ^ n : ℝ))) =
      (2 ^ n : ℝ) * dist.expect (fun mask =>
        (∑ bits : Fin n → Bool,
          if 16 * (t : ℝ) * c0Real p ≤
              ∑ i : Fin t, (minLeafSize (restrictEval (Fs i).eval
                (randRestr (fun v => if v ∈ H then false else mask v) bits)) : ℝ)
          then (1 : ℝ) else 0) / (2 ^ n : ℝ)) := by
    dsimp only [FinDist.expect]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mask _ => ?_
    let fmask : (Fin n → Bool) → ℝ := fun a =>
      if 16 * (t : ℝ) * c0Real p ≤
          ∑ i : Fin t, (minLeafSize (restrictEval (Fs i).eval
            (randRestr (fun v => if v ∈ H then false else mask v) a)) : ℝ)
      then (1 : ℝ) else 0
    have hinner : (∑ ρ₀ : Fin n → Bool,
        dist.wt mask * ((∑ bits : Fin n → Bool,
          if 16 * (t : ℝ) * c0Real p ≤
              ∑ i : Fin t, (minLeafSize (restrictEval (plugSet (Fs i) H ρ₀).eval
                (randRestr mask bits)) : ℝ)
          then (1 : ℝ) else 0) / (2 ^ n : ℝ))) =
        (2 ^ n : ℝ) * (dist.wt mask * ((∑ a : Fin n → Bool, fmask a) / (2 ^ n : ℝ))) := by
      have hrew : (∑ ρ₀ : Fin n → Bool,
          dist.wt mask * ((∑ bits : Fin n → Bool,
            if 16 * (t : ℝ) * c0Real p ≤
                ∑ i : Fin t, (minLeafSize (restrictEval (plugSet (Fs i) H ρ₀).eval
                  (randRestr mask bits)) : ℝ)
            then (1 : ℝ) else 0) / (2 ^ n : ℝ))) =
          dist.wt mask * ((∑ ρ₀ : Fin n → Bool, ∑ bits : Fin n → Bool,
            fmask (fun v => if v ∈ H then ρ₀ v else bits v)) / (2 ^ n : ℝ)) := by
        rw [← Finset.mul_sum, ← Finset.sum_div]
        congr 2
        refine Finset.sum_congr rfl fun ρ₀ _ => Finset.sum_congr rfl fun bits _ => ?_
        dsimp only [fmask]
        simp_rw [hbridge mask ρ₀ bits]
      have heq_swap : (∑ ρ₀ : Fin n → Bool, ∑ bits : Fin n → Bool,
          fmask (fun v => if v ∈ H then ρ₀ v else bits v)) =
          (2 ^ n : ℝ) * ∑ a : Fin n → Bool, fmask a := by
        have h1 : (∑ z : (Fin n → Bool) × (Fin n → Bool), fmask (swapH z).1) =
            ∑ z : (Fin n → Bool) × (Fin n → Bool), fmask z.1 :=
          Fintype.sum_equiv swapH _ _ fun _ => rfl
        have h2 : (∑ ρ₀ : Fin n → Bool, ∑ bits : Fin n → Bool,
            fmask (fun v => if v ∈ H then ρ₀ v else bits v)) =
            ∑ z : (Fin n → Bool) × (Fin n → Bool), fmask (swapH z).1 :=
          (Fintype.sum_prod_type (fun z : (Fin n → Bool) × (Fin n → Bool) => fmask (swapH z).1)).symm
        calc (∑ ρ₀ : Fin n → Bool, ∑ bits : Fin n → Bool,
              fmask (fun v => if v ∈ H then ρ₀ v else bits v))
            = ∑ z : (Fin n → Bool) × (Fin n → Bool), fmask (swapH z).1 := h2
          _ = ∑ z : (Fin n → Bool) × (Fin n → Bool), fmask z.1 := h1
          _ = ∑ a : Fin n → Bool, ∑ _b : Fin n → Bool, fmask a := Fintype.sum_prod_type _
          _ = (2 ^ n : ℝ) * ∑ a : Fin n → Bool, fmask a := by
              simp [Fintype.card_bool, Finset.mul_sum]
      rw [hrew, heq_swap]
      ring
    exact hinner
  have hscaled : (2 ^ n : ℝ) * dist.expect (fun mask =>
      (∑ bits : Fin n → Bool,
        if 16 * (t : ℝ) * c0Real p ≤
            ∑ i : Fin t, (minLeafSize (restrictEval (Fs i).eval
              (randRestr (fun v => if v ∈ H then false else mask v) bits)) : ℝ)
        then (1 : ℝ) else 0) / (2 ^ n : ℝ)) ≤
      (2 ^ n : ℝ) * Real.exp (-14 * (t : ℝ) * c0Real p / (ell : ℝ)) := by
    rw [← hsum_eq]; exact havg_rho0
  exact le_of_mul_le_mul_left hscaled h2n_pos

/-- Fraction of fixed-variable assignments `bits : Fin n → Bool` under which `Fs : Fin t → DMFormula n`
retains total minimal leaf size at least `16 * t * c0` after leaving `mask \ H` free. -/
noncomputable def claim31BadFrac {n t : Nat} (H : Finset (Fin n)) (Fs : Fin t → DMFormula n)
    (c0 : ℝ) (mask : Fin n → Bool) : ℝ :=
  (∑ bits : Fin n → Bool,
    if 16 * (t : ℝ) * c0 ≤
        ∑ i : Fin t, (minLeafSize (restrictEval (Fs i).eval
          (randRestr (fun v => if v ∈ H then false else mask v) bits)) : ℝ)
    then (1 : ℝ) else 0) / (2 ^ n : ℝ)

/-- **Tal (2015) `Claim 3.1` WHP Form (`tal15_claim31_whp`):**
Under i.i.d. `freeMask ~ Ber(p)^n`, the probability that the bad-assignment fraction reaches or
exceeds `3 ^ (-(t / ell : Int))` (which is `≤ exp(-(t / ell))`) is at most `exp(-26 * (t / ell))`.
Also holds with any integer upper bound `c0N ≥ c0Real p` (in particular `c0Nat q` for `p = 2^(-q)`). -/
theorem tal15_claim31_whp {n t ell : Nat} (hell : 1 ≤ ell) (ht : 1 ≤ t)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hpell : p ^ 2 * (ell : ℝ) ≤ 1)
    {c0N : Nat} (hc0N : c0Real p ≤ (c0N : ℝ))
    (H : Finset (Fin n)) (Fs : Fin t → DMFormula n)
    (hsizes : ∀ i : Fin t, (Fs i).leafSize ≤ ell)
    (hdisj : ∀ i j : Fin t, i ≠ j → ∀ v : Fin n, v ∉ H →
      0 < (Fs i).varOcc v → (Fs j).varOcc v = 0) :
    let hp0' : 0 ≤ p := le_of_lt hp0
    let dist := bernoulliProdIndepDist n (fun _ => p) (fun _ => hp0') (fun _ => hp1)
    dist.prob (fun mask => ((3 : ℝ) ^ (t / ell))⁻¹ ≤ claim31BadFrac H Fs (c0N : ℝ) mask) ≤
      Real.exp (-26 * ((t / ell : Nat) : ℝ)) := by
  intro hp0' dist
  have h0 : ∀ mask, 0 ≤ claim31BadFrac H Fs (c0N : ℝ) mask := fun mask => by
    dsimp only [claim31BadFrac]
    positivity
  have hle_c0 : ∀ mask, claim31BadFrac H Fs (c0N : ℝ) mask ≤
      claim31BadFrac H Fs (c0Real p) mask := by
    intro mask
    dsimp only [claim31BadFrac]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun bits _ => ?_) (by positivity)
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      have hm : 16 * (t : ℝ) * c0Real p ≤ 16 * (t : ℝ) * (c0N : ℝ) := by nlinarith
      exact h2 (hm.trans h1)
    · exact zero_le_one
    · exact le_rfl
  have hexp_c0 := tal15_claim31_expect_le hell ht hp0 hp1 hpell H Fs hsizes hdisj
  have hexp_le : dist.expect (claim31BadFrac H Fs (c0N : ℝ)) ≤
      Real.exp (-28 * ((t / ell : Nat) : ℝ)) := by
    calc dist.expect (claim31BadFrac H Fs (c0N : ℝ))
        ≤ dist.expect (claim31BadFrac H Fs (c0Real p)) :=
          FinDist.expect_mono _ (fun mask => hle_c0 mask)
      _ ≤ Real.exp (-14 * (t : ℝ) * c0Real p / (ell : ℝ)) := hexp_c0
      _ ≤ Real.exp (-28 * ((t / ell : Nat) : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hc02 : (2 : ℝ) ≤ c0Real p := two_le_c0Real p
          have hdiv : ((t / ell : Nat) : ℝ) ≤ (t : ℝ) / (ell : ℝ) := by
            have hell_pos : (0 : ℝ) < (ell : ℝ) := by exact_mod_cast hell
            rw [le_div_iff₀ hell_pos]
            exact_mod_cast Nat.div_mul_le_self t ell
          have h28 : (28 : ℝ) * ((t / ell : Nat) : ℝ) ≤ (28 * (t : ℝ)) / (ell : ℝ) := by
            have hell_pos : (0 : ℝ) < (ell : ℝ) := by exact_mod_cast hell
            rw [le_div_iff₀ hell_pos]
            exact_mod_cast (by
              have := Nat.div_mul_le_self t ell
              nlinarith)
          have h1 : (28 * (t : ℝ)) / (ell : ℝ) ≤ 14 * (t : ℝ) * c0Real p / (ell : ℝ) := by
            have hell_pos : (0 : ℝ) < (ell : ℝ) := by exact_mod_cast hell
            rw [div_le_div_iff_of_pos_right hell_pos]
            nlinarith
          have hneg : -(14 * (t : ℝ) * c0Real p / (ell : ℝ)) = -14 * (t : ℝ) * c0Real p / (ell : ℝ) := by
            ring
          linarith
  have hthr_pos : (0 : ℝ) < ((3 : ℝ) ^ (t / ell))⁻¹ := by positivity
  have hmark := dist.markov_ineq h0 hthr_pos
  calc dist.prob (fun mask => ((3 : ℝ) ^ (t / ell))⁻¹ ≤ claim31BadFrac H Fs (c0N : ℝ) mask)
      ≤ dist.expect (claim31BadFrac H Fs (c0N : ℝ)) / ((3 : ℝ) ^ (t / ell))⁻¹ := hmark
    _ = dist.expect (claim31BadFrac H Fs (c0N : ℝ)) * (3 : ℝ) ^ (t / ell) := div_inv_eq_mul _ _
    _ ≤ Real.exp (-28 * ((t / ell : Nat) : ℝ)) * (3 : ℝ) ^ (t / ell) :=
        mul_le_mul_of_nonneg_right hexp_le (by positivity)
    _ ≤ Real.exp (-28 * ((t / ell : Nat) : ℝ)) * Real.exp (2 * ((t / ell : Nat) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        have h3e2 : (3 : ℝ) ≤ Real.exp 2 := le_of_lt three_lt_exp_two
        calc (3 : ℝ) ^ (t / ell)
            ≤ (Real.exp 2) ^ (t / ell) := pow_le_pow_left₀ (by norm_num) h3e2 _
          _ = Real.exp (((t / ell : Nat) : ℝ) * 2) := (Real.exp_nat_mul 2 (t / ell)).symm
          _ = Real.exp (2 * ((t / ell : Nat) : ℝ)) := by ring_nf
    _ = Real.exp (-26 * ((t / ell : Nat) : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Pad a list `G : List (DMFormula n)` to `Fin cap → DMFormula n` using dummy `.const false`
formulas (leaf size `0`, variable occurrences `0`). -/
def padClass {n : Nat} (G : List (DMFormula n)) (cap : Nat) (i : Fin cap) : DMFormula n :=
  if h : i.val < G.length then G[i.val] else .const false

/-- Sum of `minLeafSize` over `padClass G cap` equals the list sum over `G` when `G.length ≤ cap`. -/
theorem sum_minLeafSize_padClass {n : Nat} (G : List (DMFormula n)) (cap : Nat)
    (hlen : G.length ≤ cap) (ρ : Restriction n) :
    (∑ i : Fin cap, minLeafSize (restrictEval (padClass G cap i).eval ρ)) =
      (G.map fun F => minLeafSize (restrictEval F.eval ρ)).sum := by
  have hzero : ∀ i : Fin cap, ¬(i.val < G.length) →
      minLeafSize (restrictEval (padClass G cap i).eval ρ) = 0 := by
    intro i hi
    simp only [padClass, hi, ↓reduceDIte]
    have hev : restrictEval (DMFormula.const false : DMFormula n).eval ρ = fun _ => false := by
      funext _; simp [restrictEval, DMFormula.eval]
    rw [hev, minLeafSize_const]
  have hfilter : (∑ i : Fin cap, minLeafSize (restrictEval (padClass G cap i).eval ρ)) =
      ∑ i : Fin G.length, minLeafSize (restrictEval G[i.val].eval ρ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin cap)))
      (p := fun i : Fin cap => i.val < G.length)
      (f := fun i : Fin cap => minLeafSize (restrictEval (padClass G cap i).eval ρ))
    have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin cap => ¬(i.val < G.length)),
        minLeafSize (restrictEval (padClass G cap i).eval ρ) = 0 :=
      Finset.sum_eq_zero fun i hi => hzero i (Finset.mem_filter.mp hi).2
    rw [hz, add_zero] at hsplit
    rw [← hsplit]
    refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (@congrArg (Fin G.length) Nat _ _ Fin.val h))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hlen⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun i hi => by
        have hlt := (Finset.mem_filter.mp hi).2
        simp [padClass, hlt])
  rw [hfilter]
  have hsum : ∀ (L : List (DMFormula n)),
      (∑ i : Fin L.length, minLeafSize (restrictEval L[i.val].eval ρ)) =
        (L.map fun F => minLeafSize (restrictEval F.eval ρ)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons F L ih =>
        rw [List.map_cons, List.sum_cons]
        have hsucc : (∑ i : Fin (F :: L).length, minLeafSize (restrictEval (F :: L)[i.val].eval ρ)) =
            minLeafSize (restrictEval F.eval ρ) +
              ∑ i : Fin L.length, minLeafSize (restrictEval L[i.val].eval ρ) :=
          Fin.sum_univ_succ (fun i : Fin (L.length + 1) =>
            minLeafSize (restrictEval (F :: L)[i.val].eval ρ))
        rw [hsucc, ih]
  exact hsum G

/-- Union of variable supports across a list of formulas `G : List (DMFormula n)`. -/
def listVarSupport {n : Nat} (G : List (DMFormula n)) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => 0 < varOccSum G v

/-- `listVarSupport G` contains `varSupport F` for every `F ∈ G`. -/
theorem varSupport_subset_listVarSupport {n : Nat} {G : List (DMFormula n)} {F : DMFormula n}
    (hF : F ∈ G) : varSupport F ⊆ listVarSupport G := by
  intro v hv
  simp only [varSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have hle : F.varOcc v ≤ varOccSum G v := by
    dsimp only [varOccSum]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨F, hF, rfl⟩)
  omega

/-- Cardinality of `listVarSupport G` is at most `totalLeaves G`. -/
theorem card_listVarSupport_le {n : Nat} (G : List (DMFormula n)) :
    (listVarSupport G).card ≤ totalLeaves G := by
  calc (listVarSupport G).card
      = ∑ _v ∈ listVarSupport G, 1 := by simp
    _ ≤ ∑ v ∈ listVarSupport G, varOccSum G v := by
        refine Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v : Fin n, varOccSum G v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = totalLeaves G := sum_varOccSum_eq_totalLeaves G

/-- Non-heavy support `(listVarSupport G) \ H` of `G` has cardinality at most `totalLeaves G`. -/
theorem card_listVarSupport_sdiff_le {n : Nat} (G : List (DMFormula n)) (H : Finset (Fin n)) :
    ((listVarSupport G) \ H).card ≤ totalLeaves G :=
  (Finset.card_le_card Finset.sdiff_subset).trans (card_listVarSupport_le G)

/-- **Marginalized `(k, p)`-Wise Claim 3.1 (`tal15_claim31_kwise_whp`):**
For any `(k, p)`-wise independent generator `Ggen : Seed → Fin n → Bool` (`p = 2^(-q)`, `p^2 * ell ≤ 1`)
and any color class `G : List (DMFormula n)` of length `≤ cap` (`1 ≤ cap`), leaf sizes `≤ ell`,
non-heavy support `(listVarSupport G \ H).card ≤ k`, and pairwise disjoint supports outside `H`,
the fraction of seeds failing the pure-integer Claim 3.1 threshold `((3 : ℝ) ^ (cap / ell))⁻¹` is at most
`Real.exp (-26 * ((cap / ell : Nat) : ℝ))`. -/
theorem tal15_claim31_kwise_whp {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    {n k cap ell q : Nat} (hell : 1 ≤ ell) (hcap : 1 ≤ cap)
    (hpell : ((1 : ℝ) / 2 ^ q) ^ 2 * (ell : ℝ) ≤ 1)
    {Ggen : Seed → Fin n → Bool} (hGgen : IsKWiseIndepBool n k ((1 : ℝ) / 2 ^ q) Ggen)
    (H : Finset (Fin n)) (G : List (DMFormula n)) (_hlen : G.length ≤ cap)
    (hsizes : ∀ F ∈ G, F.leafSize ≤ ell)
    (hUk : ((listVarSupport G) \ H).card ≤ k)
    (hdisj : ∀ (i j : Fin G.length), i ≠ j → ∀ v : Fin n, v ∉ H →
      0 < G[i].varOcc v → G[j].varOcc v = 0) :
    ((Finset.univ.filter fun s : Seed =>
        ((3 : ℝ) ^ (cap / ell))⁻¹ ≤
          claim31BadFrac H (padClass G cap) (c0Nat q : ℝ) (Ggen s)).card : ℝ) /
      (Fintype.card Seed : ℝ) ≤
      Real.exp (-26 * ((cap / ell : Nat) : ℝ)) := by
  classical
  let p : ℝ := (1 : ℝ) / 2 ^ q
  let U : Finset (Fin n) := (listVarSupport G) \ H
  have hp0 : (0 : ℝ) < p := by positivity
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.one_le_pow q 2 (by decide)
  have hpad_sizes : ∀ i : Fin cap, (padClass G cap i).leafSize ≤ ell := by
    intro i
    dsimp only [padClass]
    split_ifs with hi
    · exact hsizes G[i.val] (List.getElem_mem hi)
    · simp [DMFormula.leafSize]
  have hpad_disj : ∀ i j : Fin cap, i ≠ j → ∀ v : Fin n, v ∉ H →
      0 < (padClass G cap i).varOcc v → (padClass G cap j).varOcc v = 0 := by
    intro i j hij v hvH hvi
    dsimp only [padClass] at hvi ⊢
    split_ifs at hvi with hi
    · split_ifs with hj
      · have hij' : (⟨i.val, hi⟩ : Fin G.length) ≠ ⟨j.val, hj⟩ := fun heq =>
          hij (Fin.ext (@congrArg (Fin G.length) Nat _ _ Fin.val heq))
        exact hdisj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij' v hvH hvi
      · rfl
    · simp [DMFormula.varOcc] at hvi
  have hbad_dep : ∀ x y : Fin n → Bool, (∀ v ∈ U, x v = y v) →
      claim31BadFrac H (padClass G cap) (c0Nat q : ℝ) x =
        claim31BadFrac H (padClass G cap) (c0Nat q : ℝ) y := by
    intro x y hxy
    dsimp only [claim31BadFrac]
    congr 1
    refine Finset.sum_congr rfl fun bits _ => ?_
    have hev : ∀ i : Fin cap,
        restrictEval (padClass G cap i).eval
          (randRestr (fun v => if v ∈ H then false else x v) bits) =
        restrictEval (padClass G cap i).eval
          (randRestr (fun v => if v ∈ H then false else y v) bits) := by
      intro i
      refine restrictEval_eq_of_eq_on_support (padClass G cap i) fun v hv => ?_
      dsimp only [randRestr]
      by_cases hvH : v ∈ H
      · simp [hvH]
      · have hvU : v ∈ U := by
          refine Finset.mem_sdiff.mpr ⟨?_, hvH⟩
          dsimp only [padClass] at hv
          split_ifs at hv with hi
          · exact varSupport_subset_listVarSupport (List.getElem_mem hi) hv
          · simp [varSupport, DMFormula.varOcc] at hv
        simp [hvH, hxy v hvU]
    simp_rw [hev]
  have hkwise := kwise_prob_eq_iid hp0' hp1 hGgen U hUk
    (fun mask => ((3 : ℝ) ^ (cap / ell))⁻¹ ≤ claim31BadFrac H (padClass G cap) (c0Nat q : ℝ) mask)
    (fun x y hxy => by rw [hbad_dep x y hxy])
  rw [hkwise]
  let liftMask : (Fin U.card → Bool) → (Fin n → Bool) := extendFromU U
  have hmatch_prob : (bernoulliProdIndepDist U.card (fun _ => p) (fun _ => hp0') (fun _ => hp1)).prob
      (fun b => ((3 : ℝ) ^ (cap / ell))⁻¹ ≤
        claim31BadFrac H (padClass G cap) (c0Nat q : ℝ) (extendFromU U b)) =
      (bernoulliProdIndepDist n (fun _ => p) (fun _ => hp0') (fun _ => hp1)).prob
        (fun mask => ((3 : ℝ) ^ (cap / ell))⁻¹ ≤
          claim31BadFrac H (padClass G cap) (c0Nat q : ℝ) mask) := by
    let eU : Fin U.card ≃ U := (Finset.equivFin U).symm
    let Ac : Finset (Fin n) := Uᶜ
    let split : (Fin n → Bool) ≃ (Fin U.card → Bool) × (Ac → Bool) :=
      { toFun := fun mask => (fun j => mask (eU j).1, fun v => mask v.1)
        invFun := fun z v => if hv : v ∈ U then z.1 (U.equivFin ⟨v, hv⟩) else z.2 ⟨v, Finset.mem_compl.mpr hv⟩
        left_inv := fun mask => funext fun v => by
          by_cases hv : v ∈ U
          · simp only [hv, ↓reduceDIte]
            change mask (eU (U.equivFin ⟨v, hv⟩)).1 = mask v
            dsimp only [eU]; simp [Equiv.symm_apply_apply]
          · simp [hv]
        right_inv := fun z => Prod.ext
          (funext fun j => by
            have hjU : (eU j).1 ∈ U := (eU j).2
            simp only [hjU, ↓reduceDIte]
            dsimp only [eU]; simp [Equiv.apply_symm_apply])
          (funext fun v => by
            have hv : v.1 ∉ U := Finset.mem_compl.mp v.2
            simp [hv]) }
    have hagree : ∀ z : (Fin U.card → Bool) × (Ac → Bool), ∀ v ∈ U,
        (split.symm z) v = extendFromU U z.1 v := by
      intro z v hv
      simp only [split, Equiv.coe_fn_symm_mk, extendFromU, hv, ↓reduceDIte]
    have hwt_split : ∀ z : (Fin U.card → Bool) × (Ac → Bool),
        (bernoulliProdIndepDist n (fun _ => p) (fun _ => hp0') (fun _ => hp1)).wt (split.symm z) =
          (bernoulliProdIndepDist U.card (fun _ => p) (fun _ => hp0') (fun _ => hp1)).wt z.1 *
            ∏ v : Ac, (if z.2 v = true then p else 1 - p) := by
      intro z
      dsimp only [bernoulliProdIndepDist]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin n => v ∈ U)]
      congr 1
      · refine Finset.prod_bij (fun v hv => U.equivFin ⟨v, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => congrArg Subtype.val ((U.equivFin).injective h))
          (fun j _ => ⟨(eU j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eU j).2⟩, by
            dsimp only [eU]; simp⟩)
          (fun v hv => by
            have hvU := (Finset.mem_filter.mp hv).2
            simp only [split, Equiv.coe_fn_symm_mk, hvU, ↓reduceDIte])
      · refine Finset.prod_bij (fun v hv =>
            ⟨v, Finset.mem_compl.mpr (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨v, hv⟩ _ => ⟨v, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.mem_compl.mp hv⟩, rfl⟩)
          (fun v hv => by
            have hvU : v ∉ U := (Finset.mem_filter.mp hv).2
            simp only [split, Equiv.coe_fn_symm_mk, hvU, ↓reduceDIte])
    have hsum_Ac : ∑ r₂ : Ac → Bool, (∏ v : Ac, if r₂ v = true then p else 1 - p) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Ac) (b : Bool) => if b = true then p else 1 - p)]
      simp
    dsimp only [FinDist.prob]
    rw [Finset.sum_filter, Finset.sum_filter]
    have heqR : (∑ mask : Fin n → Bool,
        if ((3 : ℝ) ^ (cap / ell))⁻¹ ≤ claim31BadFrac H (padClass G cap) (c0Nat q : ℝ) mask
        then (bernoulliProdIndepDist n (fun _ => p) (fun _ => hp0') (fun _ => hp1)).wt mask
        else 0) =
        ∑ z : (Fin U.card → Bool) × (Ac → Bool),
          (if ((3 : ℝ) ^ (cap / ell))⁻¹ ≤
              claim31BadFrac H (padClass G cap) (c0Nat q : ℝ) (extendFromU U z.1)
          then (bernoulliProdIndepDist U.card (fun _ => p) (fun _ => hp0') (fun _ => hp1)).wt z.1
          else 0) * ∏ v : Ac, (if z.2 v = true then p else 1 - p) := by
      refine (Fintype.sum_equiv split.symm _ _ fun z => ?_).symm
      have hdep := hbad_dep (split.symm z) (extendFromU U z.1) (hagree z)
      rw [hdep, hwt_split z]
      split_ifs <;> ring
    rw [heqR, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hsum_Ac, mul_one]
  rw [hmatch_prob]
  exact tal15_claim31_whp hell hcap hp0 hp1 hpell (c0Real_le_c0Nat q) H (padClass G cap)
    hpad_sizes hpad_disj

end Claim31Shrinkage

/-! ## Section 3: Bucketed `(k, p)`-Wise Chernoff, `FindGoodPartition` (`Lemma 4.1`), & Slack -/

section FindGoodPartition

/-- **Bucketed `(k, p)`-Wise Chernoff Lower Tail (`tal15_kwise_free_vars_lower_tail`):**
Partitioning `S \ H` into buckets of size in `[k/2, k]`, under any `(k, 2^(-q))`-wise independent
Boolean generator `Ggen`, the fraction of seeds where `2 * 2^q * |(S \ H) ∩ Ggen s| ≤ |S|` is at
most `|S| * exp(-k / (54 * 2^q))`. -/
theorem tal15_kwise_free_vars_lower_tail {Seed : Type*} [Fintype Seed] [Nonempty Seed]
    {n k q : Nat} (hk2 : 2 ≤ k) (H S : Finset (Fin n)) (hHS : H ⊆ S)
    (hH10 : 10 * H.card ≤ S.card) (hkT : k / 2 ≤ (S \ H).card)
    {Ggen : Seed → Fin n → Bool} (hGgen : IsKWiseIndepBool n k ((1 : ℝ) / 2 ^ q) Ggen) :
    ((Finset.univ.filter fun s : Seed =>
        2 * 2 ^ q * (S.filter fun v => v ∉ H ∧ Ggen s v = true).card ≤ S.card).card : ℝ) /
      (Fintype.card Seed : ℝ) ≤
      (S.card : ℝ) * Real.exp (-((k : ℝ) / (54 * (2 ^ q : ℝ)))) := by
  classical
  let p : ℝ := (1 : ℝ) / 2 ^ q
  have hp0' : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.one_le_pow q 2 (by decide)
  let h := k / 2
  have hh : 1 ≤ h := by omega
  have h2hk : 2 * h ≤ k := by omega
  let T : Finset (Fin n) := S \ H
  let L : List (Fin n) := T.toList
  have hL_len : L.length = T.card := Finset.length_toList T
  have hhL : h ≤ L.length := by rw [hL_len]; exact hkT
  have hL_nd : L.Nodup := Finset.nodup_toList T
  let Bs := splitBucketsAux h hh L
  obtain ⟨hBs_pos, hBs_len, hBs_nd⟩ := splitBucketsAux_nodup_and_len h hh L hhL hL_nd
  have hBs_bnds := splitBucketsAux_bounds h hh L hhL
  -- Each bucket `B ∈ Bs` has failure probability `≤ exp(-k / (54 * 2^q))`.
  have hbucket_prob : ∀ B ∈ Bs,
      ((Finset.univ.filter fun s : Seed =>
          ((B.toFinset.filter fun v => Ggen s v = true).card : ℝ) ≤
            (2 / 3 : ℝ) * p * (B.length : ℝ)).card : ℝ) /
        (Fintype.card Seed : ℝ) ≤
        Real.exp (-((k : ℝ) / (54 * (2 ^ q : ℝ)))) := by
    intro B hB
    obtain ⟨hB_lo, hB_hi⟩ := hBs_bnds B hB
    have hB_nd : B.Nodup := hBs_nd B hB
    have hB_card : B.toFinset.card = B.length := List.toFinset_card_of_nodup hB_nd
    have hBk : B.toFinset.card ≤ k := by omega
    have hP_dep : ∀ x y : Fin n → Bool, (∀ v ∈ B.toFinset, x v = y v) →
        (((B.toFinset.filter fun v => x v = true).card : ℝ) ≤ (2 / 3 : ℝ) * p * (B.length : ℝ) ↔
         ((B.toFinset.filter fun v => y v = true).card : ℝ) ≤ (2 / 3 : ℝ) * p * (B.length : ℝ)) := by
      intro x y hxy
      have hfe : B.toFinset.filter (fun v => x v = true) =
          B.toFinset.filter (fun v => y v = true) := by
        ext v; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hv, hx⟩ => ⟨hv, (hxy v hv).symm.trans hx⟩,
               fun ⟨hv, hy⟩ => ⟨hv, (hxy v hv).trans hy⟩⟩
      rw [hfe]
    have hkwise := kwise_prob_eq_iid hp0' hp1 hGgen B.toFinset hBk
      (fun x => ((B.toFinset.filter fun v => x v = true).card : ℝ) ≤
        (2 / 3 : ℝ) * p * (B.length : ℝ)) hP_dep
    rw [hkwise]
    have hsum_eq : ∀ b : Fin B.toFinset.card → Bool,
        ((B.toFinset.filter fun v => extendFromU B.toFinset b v = true).card : ℝ) =
          ∑ i : Fin B.toFinset.card, if b i = true then (1 : ℝ) else 0 := by
      intro b
      let eB := B.toFinset.equivFin
      have hcard_b : (B.toFinset.filter fun v => extendFromU B.toFinset b v = true).card =
          (Finset.univ.filter fun i : Fin B.toFinset.card => b i = true).card := by
        refine Finset.card_bij (fun v hv => eB ⟨v, (Finset.mem_filter.mp hv).1⟩)
          (fun v hv => by
            have hv1 := (Finset.mem_filter.mp hv).1
            have hv2 := (Finset.mem_filter.mp hv).2
            simp only [extendFromU, hv1, ↓reduceDIte] at hv2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2⟩)
          (fun a _ b' _ hab => congrArg Subtype.val (eB.injective hab))
          (fun j hj => by
            refine ⟨(eB.symm j).1, Finset.mem_filter.mpr ⟨(eB.symm j).2, ?_⟩, ?_⟩
            · simp only [extendFromU, (eB.symm j).2, ↓reduceDIte]
              simpa [eB, Equiv.apply_symm_apply] using (Finset.mem_filter.mp hj).2
            · simp [eB])
      rw [hcard_b, Finset.card_filter, Nat.cast_sum]
      simp
    have hmu : (∑ _i : Fin B.toFinset.card, p) = p * (B.length : ℝ) := by
      simp [hB_card]; ring
    have hch := (lemma35_chernoff_lower (M := B.toFinset.card) (p := fun _ => p)
      (fun _ => hp0') (fun _ => hp1) (ε := (1 / 3 : ℝ)) (by norm_num) (by norm_num))
    have hprob_eq : (bernoulliProdIndepDist B.toFinset.card (fun _ => p) (fun _ => hp0')
        (fun _ => hp1)).prob (fun b => ((B.toFinset.filter fun v =>
          extendFromU B.toFinset b v = true).card : ℝ) ≤ (2 / 3 : ℝ) * p * (B.length : ℝ)) =
        (bernoulliProdIndepDist B.toFinset.card (fun _ => p) (fun _ => hp0') (fun _ => hp1)).prob
          (fun b => (∑ i : Fin B.toFinset.card, if b i = true then (1 : ℝ) else 0) ≤
            (1 - 1 / 3) * (∑ _i : Fin B.toFinset.card, p)) := by
      dsimp only [FinDist.prob]
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsum_eq b, hmu]
      constructor <;> intro hh' <;> linarith
    rw [hprob_eq]
    have hch2 := hch.1.trans hch.2
    refine hch2.trans (Real.exp_le_exp.mpr ?_)
    rw [hmu]
    have hk_le_B : (k : ℝ) / 3 ≤ (B.length : ℝ) := by
      have hk3 : k ≤ 3 * h := by omega
      have h1 : (k : ℝ) ≤ 3 * (h : ℝ) := by exact_mod_cast hk3
      have h2 : (h : ℝ) ≤ (B.length : ℝ) := by exact_mod_cast hB_lo
      linarith
    have hp_eq : p = 1 / (2 ^ q : ℝ) := rfl
    have h2q_pos : (0 : ℝ) < (2 ^ q : ℝ) := by positivity
    have h18 : (1 / 3 : ℝ) ^ 2 * (p * (B.length : ℝ)) / 2 =
        (B.length : ℝ) / (18 * (2 ^ q : ℝ)) := by
      rw [hp_eq]; ring
    rw [h18]
    have hdiv : (k : ℝ) / (54 * (2 ^ q : ℝ)) ≤ (B.length : ℝ) / (18 * (2 ^ q : ℝ)) := by
      have h54 : (54 : ℝ) * (2 ^ q : ℝ) > 0 := by positivity
      have hcmp : (k : ℝ) ≤ 3 * (B.length : ℝ) := by linarith
      rw [div_le_div_iff₀ h54 (by positivity)]
      nlinarith
    linarith
  -- If every bucket `B ∈ Bs` passes `> (2/3) p |B|`, then `2 * 2^q * |SFREE| > |S|`.
  let badSeed (B : List (Fin n)) : Finset Seed :=
    Finset.univ.filter fun s : Seed =>
      ((B.toFinset.filter fun v => Ggen s v = true).card : ℝ) ≤ (2 / 3 : ℝ) * p * (B.length : ℝ)
  have hsub : (Finset.univ.filter fun s : Seed =>
      2 * 2 ^ q * (S.filter fun v => v ∉ H ∧ Ggen s v = true).card ≤ S.card) ⊆
      Bs.toFinset.biUnion badSeed := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    by_contra hnot
    simp only [Finset.mem_biUnion, List.mem_toFinset, not_exists, not_and] at hnot
    have hall : ∀ B ∈ Bs, (2 / 3 : ℝ) * p * (B.length : ℝ) <
        ((B.toFinset.filter fun v => Ggen s v = true).card : ℝ) := by
      intro B hB
      have hns := hnot B hB
      simp only [badSeed, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hns
      exact hns
    have hsum_gt : (2 / 3 : ℝ) * p * (T.card : ℝ) <
        ((S.filter fun v => v ∉ H ∧ Ggen s v = true).card : ℝ) := by
      have hcnt_eq : (S.filter fun v => v ∉ H ∧ Ggen s v = true).card =
          (L.filter fun v => Ggen s v).length := by
        have hT_eq : (S.filter fun v => v ∉ H ∧ Ggen s v = true) =
            T.filter fun v => Ggen s v = true := by
          ext v; simp [T, Finset.mem_sdiff, and_assoc]
        rw [hT_eq]
        have hfl_nd : (L.filter fun v => Ggen s v).Nodup := hL_nd.filter _
        rw [← List.toFinset_card_of_nodup hfl_nd]
        congr 1
        ext v
        simp [L]
      have hsum_Bs : (L.filter fun v => Ggen s v).length =
          (Bs.map fun B => (B.toFinset.filter fun v => Ggen s v = true).card).sum := by
        rw [← sum_count_splitBucketsAux h hh (fun v => Ggen s v) L]
        congr 1
        refine List.map_congr_left fun B hB => ?_
        have hB_nd : B.Nodup := hBs_nd B hB
        have hfl_nd : (B.filter fun v => Ggen s v).Nodup := hB_nd.filter _
        rw [← List.toFinset_card_of_nodup hfl_nd]
        congr 1; ext v; simp
      have hlen_Bs : (Bs.map List.length).sum = T.card := by
        rw [← hL_len, ← splitBucketsAux_flatten h hh L, List.length_flatten]
      have hsum_real : ∀ (l : List (List (Fin n))), l ≠ [] →
          (∀ B ∈ l, (2 / 3 : ℝ) * p * (B.length : ℝ) <
            ((B.toFinset.filter fun v => Ggen s v = true).card : ℝ)) →
          (2 / 3 : ℝ) * p * ((l.map List.length).sum : ℝ) <
            ((l.map fun B => (B.toFinset.filter fun v => Ggen s v = true).card).sum : ℝ) := by
        intro l hne hl
        induction l with
        | nil => exact absurd rfl hne
        | cons B ls ih =>
            have hB := hl B (by simp)
            cases ls with
            | nil => simpa using hB
            | cons B2 ls2 =>
                have ih' := ih (by simp) (fun B' hB' => hl B' (by simp [hB']))
                simp only [List.map_cons, List.sum_cons, Nat.cast_add] at ih' ⊢
                linarith
      have hBs_ne : Bs ≠ [] := List.ne_nil_of_length_pos hBs_pos
      have hfin := hsum_real Bs hBs_ne hall
      have hcomb_real : (Bs.map fun B => ((B.toFinset.filter fun v => Ggen s v = true).card : ℝ)).sum =
          ((S.filter fun v => v ∉ H ∧ Ggen s v = true).card : ℝ) := by
        have hcast : ∀ (l : List (List (Fin n))) (f : List (Fin n) → Nat),
            (l.map fun B => (f B : ℝ)).sum = ((l.map f).sum : ℝ) := by
          intro l f
          induction l with
          | nil => simp
          | cons _ _ ih => simp [ih]
        rw [hcast, ← hsum_Bs, hcnt_eq]
      rw [hlen_Bs, hcomb_real] at hfin
      exact hfin
    have hT_ge : (9 : ℝ) / 10 * (S.card : ℝ) ≤ (T.card : ℝ) := by
      have hsub_card : T.card = S.card - H.card := by
        dsimp only [T]
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hHS]
      have hnat : 9 * S.card ≤ 10 * T.card := by omega
      have hr : (9 : ℝ) * (S.card : ℝ) ≤ 10 * (T.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
      have hTS : T.card ≤ S.card := Finset.card_le_card Finset.sdiff_subset
      have hS0 : 0 < S.card := by omega
      exact_mod_cast hS0
    have hcontra : (1 / 2 : ℝ) * p * (S.card : ℝ) <
        ((S.filter fun v => v ∉ H ∧ Ggen s v = true).card : ℝ) := by
      have h23 : (2 / 3 : ℝ) * p * ((9 / 10 : ℝ) * (S.card : ℝ)) ≤ (2 / 3 : ℝ) * p * (T.card : ℝ) := by
        nlinarith
      have h35 : (1 / 2 : ℝ) * p * (S.card : ℝ) < (2 / 3 : ℝ) * p * ((9 / 10 : ℝ) * (S.card : ℝ)) := by
        have hp_pos : 0 < p := by dsimp only [p]; positivity
        nlinarith
      linarith
    have hs_real : ((S.filter fun v => v ∉ H ∧ Ggen s v = true).card : ℝ) ≤
        (1 / 2 : ℝ) * p * (S.card : ℝ) := by
      have hnat : (2 * 2 ^ q : ℝ) *
          ((S.filter fun v => v ∉ H ∧ Ggen s v = true).card : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast hs
      have h2q_pos : (0 : ℝ) < (2 ^ q : ℝ) := by positivity
      dsimp only [p]
      rw [show (1 / 2 : ℝ) * ((1 : ℝ) / 2 ^ q) * (S.card : ℝ) =
          (S.card : ℝ) / (2 * (2 ^ q : ℝ)) by ring, le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hcard_le : ((Finset.univ.filter fun s : Seed =>
      2 * 2 ^ q * (S.filter fun v => v ∉ H ∧ Ggen s v = true).card ≤ S.card).card : ℝ) ≤
      ∑ B ∈ Bs.toFinset, (badSeed B).card := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcardS_pos : (0 : ℝ) < (Fintype.card Seed : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Seed)
  calc ((Finset.univ.filter fun s : Seed =>
          2 * 2 ^ q * (S.filter fun v => v ∉ H ∧ Ggen s v = true).card ≤ S.card).card : ℝ) /
        (Fintype.card Seed : ℝ)
      ≤ (∑ B ∈ Bs.toFinset, ((badSeed B).card : ℝ)) / (Fintype.card Seed : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hcardS_pos)
          simpa [Nat.cast_sum] using hcard_le
    _ = ∑ B ∈ Bs.toFinset, ((badSeed B).card : ℝ) / (Fintype.card Seed : ℝ) :=
          Finset.sum_div _ _ _
    _ ≤ ∑ _B ∈ Bs.toFinset, Real.exp (-((k : ℝ) / (54 * (2 ^ q : ℝ)))) :=
          Finset.sum_le_sum fun B hB => hbucket_prob B (List.mem_toFinset.mp hB)
    _ = (Bs.toFinset.card : ℝ) * Real.exp (-((k : ℝ) / (54 * (2 ^ q : ℝ)))) := by
          simp
    _ ≤ (S.card : ℝ) * Real.exp (-((k : ℝ) / (54 * (2 ^ q : ℝ)))) := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
          have hcard_Bs : Bs.toFinset.card ≤ S.card := by
            calc Bs.toFinset.card ≤ Bs.length := List.toFinset_card_le Bs
              _ ≤ L.length := hBs_len
              _ = T.card := hL_len
              _ ≤ S.card := Finset.card_le_card Finset.sdiff_subset
          exact_mod_cast hcard_Bs

/-! ### Computable `FindGoodPartition` (`Algorithm 5`) & `Lemma 4.1` -/

/-- Partition `Fs : List (DMFormula n)` into color classes `c = 0 .. greedyColorCount Fs H cap - 1`. -/
def colorClasses {n : Nat} (Fs : List (DMFormula n)) (H : Finset (Fin n)) (cap : Nat) :
    List (List (DMFormula n)) :=
  (List.range (greedyColorCount Fs H cap)).map fun c =>
    ((List.finRange Fs.length).filter fun i => decide (greedyColor Fs H cap i = c)).map
      fun i => Fs[i]

/-- Variable-support list for a color class `G : List (DMFormula n)`. -/
def classVarList {n : Nat} (G : List (DMFormula n)) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (0 < varOccSum G v)

/-- Exact count of assignments `m < 2 ^ (classVarList G).length` on which `G` retains total
minimal leaf size at least `16 * cap * c0`. Computed deterministically via `minFormulaBounded`. -/
def badAssignCountClass {n : Nat} (H : Finset (Fin n)) (G : List (DMFormula n))
    (freeMask : Fin n → Bool) (cap c0 : Nat) : Nat :=
  let vs := classVarList G
  ((List.range (2 ^ vs.length)).filter fun m =>
    decide (16 * cap * c0 ≤
      (G.map fun F => (minFormulaBounded (restrictForm F
        (randRestr (fun v => if v ∈ H then false else freeMask v)
          (assignOnList vs m)))).leafSize).sum)).length

/-- Exact decision predicate for a `freeMask` candidate inside `Algorithm 5`. -/
def isGoodPartitionMask {n : Nat} (k ell q : Nat) (Fs : List (DMFormula n))
    (S : Finset (Fin n)) (freeMask : Fin n → Bool) : Bool :=
  let H := heavyVars Fs S
  let cap := max 1 (k / ell)
  let r := cap / ell
  let c0 := c0Nat q
  let sFree := S.filter fun v => v ∉ H ∧ freeMask v = true
  decide (S.card < 2 * 2 ^ q * sFree.card) &&
    (colorClasses Fs H cap).all fun G =>
      decide (badAssignCountClass H G freeMask cap c0 * 3 ^ r < 2 ^ (classVarList G).length)

/-- **Computable `Algorithm 5` (`findGoodPartition`):**
Enumerates seeds of the `(k, 2^(-q))`-wise independent Joffe generator and returns the first
partition `(S_FIX, S_FREE)` passing both the large-`S_FREE` check and the Claim 3.1 check for
every color class. -/
def findGoodPartition (n k ell q : Nat) (Fs : List (DMFormula n)) (S : Finset (Fin n)) :
    Option (Finset (Fin n) × Finset (Fin n)) :=
  let rJ := joffeR n q
  let H := heavyVars Fs S
  let numSeeds := (2 ^ rJ) ^ k
  let found := (List.range numSeeds).find? fun idx =>
    isGoodPartitionMask k ell q Fs S (joffeGen n k q (seedOfNat k rJ idx))
  found.map fun idx =>
    let freeMask := joffeGen n k q (seedOfNat k rJ idx)
    let sFree := S.filter fun v => v ∉ H ∧ freeMask v = true
    (S \ sFree, sFree)

/-- Generic fiber-count equivalence: if `vs : List (Fin n)` is duplicate-free and
`P : (Fin n → Bool) → Prop` depends only on coordinates in `vs`, then the count of `bits : Fin n → Bool`
satisfying `P bits` equals
`((List.range (2 ^ vs.length)).filter (fun m => decide (P (assignOnList vs m)))).length * 2 ^ (n - vs.length)`. -/
theorem card_filter_bits_eq_assignOnList_mul {n : Nat} (vs : List (Fin n)) (hnd : vs.Nodup)
    (P : (Fin n → Bool) → Prop) [DecidablePred P]
    (hP : ∀ x y : Fin n → Bool, (∀ v ∈ vs, x v = y v) → (P x ↔ P y)) :
    (Finset.univ.filter P).card =
      ((List.range (2 ^ vs.length)).filter fun m => decide (P (assignOnList vs m))).length *
        2 ^ (n - vs.length) := by
  let U := vs.toFinset
  have hU_card : U.card = vs.length := List.toFinset_card_of_nodup hnd
  let Uc : Finset (Fin n) := Uᶜ
  have hUc_card : Uc.card = n - vs.length := by
    have h1 := Finset.card_compl U
    rw [Fintype.card_fin, hU_card] at h1
    exact h1
  let toVec : (Fin n → Bool) → (Fin vs.length → Bool) := fun bits i => bits vs[i.val]
  let mToVec : Fin (2 ^ vs.length) → (Fin vs.length → Bool) := fun m i => assignOnList vs m.val vs[i.val]
  have hmToVec_inj : Function.Injective mToVec := by
    have hinj : ∀ (l : List (Fin n)) (hl : l.Nodup) (m₁ m₂ : Nat),
        m₁ < 2 ^ l.length → m₂ < 2 ^ l.length →
        (∀ i : Fin l.length, assignOnList l m₁ l[i.val] = assignOnList l m₂ l[i.val]) →
        m₁ = m₂ := by
      intro l
      induction l with
      | nil => intro _ m₁ m₂ hm₁ hm₂ _; simp at hm₁ hm₂; omega
      | cons u rest ih =>
          intro hl m₁ m₂ hm₁ hm₂ heq
          rw [List.nodup_cons] at hl
          have h0 := heq 0
          simp only [assignOnList] at h0
          have hmod : m₁ % 2 = m₂ % 2 := by
            by_cases h1 : m₁ % 2 = 1 <;> by_cases h2 : m₂ % 2 = 1
            · omega
            · exfalso; simp [h1, h2] at h0
            · exfalso; simp [h1, h2] at h0
            · omega
          have htail : ∀ i : Fin rest.length,
              assignOnList rest (m₁ / 2) rest[i.val] = assignOnList rest (m₂ / 2) rest[i.val] := by
            intro i
            have hi := heq i.succ
            have hne : rest[i.val] ≠ u := fun hmem => hl.1 (hmem ▸ List.getElem_mem i.isLt)
            simpa [List.getElem_cons_succ, assignOnList, hne] using hi
          rw [List.length_cons, pow_succ'] at hm₁ hm₂
          have hdiv := ih hl.2 (m₁ / 2) (m₂ / 2) (Nat.div_lt_of_lt_mul hm₁)
            (Nat.div_lt_of_lt_mul hm₂) htail
          omega
    intro m₁ m₂ hm
    exact Fin.ext (hinj vs hnd m₁.val m₂.val m₁.isLt m₂.isLt fun i => congrFun hm i)
  have hmToVec_bij : Function.Bijective mToVec :=
    (Fintype.bijective_iff_injective_and_card mToVec).mpr ⟨hmToVec_inj, by simp [Fintype.card_fin]⟩
  let eM : Fin (2 ^ vs.length) ≃ (Fin vs.length → Bool) := Equiv.ofBijective mToVec hmToVec_bij
  let splitBits : (Fin n → Bool) ≃ (Fin vs.length → Bool) × (Uc → Bool) :=
    { toFun := fun bits => (toVec bits, fun v => bits v.1)
      invFun := fun z v =>
        if hv : v ∈ vs then z.1 ⟨vs.idxOf v, List.idxOf_lt_length_of_mem hv⟩
        else z.2 ⟨v, Finset.mem_compl.mpr (by simpa [U, List.mem_toFinset] using hv)⟩
      left_inv := fun bits => funext fun v => by
        by_cases hv : v ∈ vs
        · simp only [hv, ↓reduceDIte, toVec, List.getElem_idxOf]
        · simp only [hv, ↓reduceDIte]
      right_inv := fun z => Prod.ext
        (funext fun i => by
          have hi_mem : vs[i.val] ∈ vs := List.getElem_mem i.isLt
          simp only [toVec, hi_mem, ↓reduceDIte]
          exact congrArg z.1 (Fin.ext (List.Nodup.idxOf_getElem hnd i.val i.isLt)))
        (funext fun v => by
          have hv : v.1 ∉ vs := fun h => (Finset.mem_compl.mp v.2) (List.mem_toFinset.mpr h)
          simp only [hv, ↓reduceDIte]) }
  have hagree : ∀ (m : Fin (2 ^ vs.length)) (rest : Uc → Bool) (v : Fin n), v ∈ vs →
      splitBits.symm (eM m, rest) v = assignOnList vs m.val v := by
    intro m rest v hv
    let i : Fin vs.length := ⟨vs.idxOf v, List.idxOf_lt_length_of_mem hv⟩
    have hiv : vs[i.val] = v := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
    have hL : splitBits.symm (eM m, rest) v = (eM m) i := by
      dsimp only [splitBits, Equiv.coe_fn_symm_mk]
      simp only [hv, ↓reduceDIte]; rfl
    rw [hL]
    change mToVec m i = assignOnList vs m.val v
    dsimp only [mToVec]
    rw [hiv]
  have hsum1 : (Finset.univ.filter P).card = ∑ bits : Fin n → Bool, if P bits then 1 else 0 := by
    rw [Finset.card_filter]
  have hsum2 : (∑ bits : Fin n → Bool, if P bits then 1 else 0) =
      ∑ mr : Fin (2 ^ vs.length) × (Uc → Bool), if P (assignOnList vs mr.1.val) then 1 else 0 := by
    let eProd : (Fin n → Bool) ≃ Fin (2 ^ vs.length) × (Uc → Bool) :=
      splitBits.trans (Equiv.prodCongr eM.symm (Equiv.refl _))
    refine (Fintype.sum_equiv eProd.symm _ _ fun mr => ?_).symm
    have hev_s : eProd.symm mr = splitBits.symm (eM mr.1, mr.2) := rfl
    rw [hev_s]
    simp only [hP (splitBits.symm (eM mr.1, mr.2)) (assignOnList vs mr.1.val) (hagree mr.1 mr.2)]
  have hsum3 : (∑ mr : Fin (2 ^ vs.length) × (Uc → Bool),
      if P (assignOnList vs mr.1.val) then 1 else 0) =
      (∑ m : Fin (2 ^ vs.length), if P (assignOnList vs m.val) then 1 else 0) * 2 ^ Uc.card := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hp : P (assignOnList vs m.val) <;> simp [hp]
  have hbad_eq : ((List.range (2 ^ vs.length)).filter fun m =>
        decide (P (assignOnList vs m))).length =
      ∑ m : Fin (2 ^ vs.length), if P (assignOnList vs m.val) then 1 else 0 := by
    have h1 : ((List.range (2 ^ vs.length)).filter fun m => decide (P (assignOnList vs m))).length =
        ∑ m ∈ Finset.range (2 ^ vs.length), if P (assignOnList vs m) then 1 else 0 := by
      clear hsum1 hsum2 hsum3 hagree splitBits eM hmToVec_bij hmToVec_inj mToVec toVec
      induction (2 ^ vs.length) with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ, ih]
          by_cases hp : P (assignOnList vs k) <;> simp [hp]
    rw [h1, ← Fin.sum_univ_eq_sum_range]
  rw [hsum1, hsum2, hsum3, ← hbad_eq, hUc_card]

/-- Equivalence between `badAssignCountClass / 2^|vs|` and `claim31BadFrac H (padClass G cap) (c0Nat q)`. -/
theorem badAssignCountClass_div_eq_claim31BadFrac {n : Nat} (H : Finset (Fin n))
    (G : List (DMFormula n)) (freeMask : Fin n → Bool) {cap : Nat} (hlen : G.length ≤ cap)
    (c0 : Nat) :
    ((badAssignCountClass H G freeMask cap c0 : ℝ) / (2 ^ (classVarList G).length : ℝ)) =
      claim31BadFrac H (padClass G cap) (c0 : ℝ) freeMask := by
  let vs := classVarList G
  have hvs_mem : ∀ v : Fin n, v ∈ listVarSupport G ↔ v ∈ vs := fun v => by
    simp [listVarSupport, vs, classVarList, List.mem_filter, List.mem_finRange]
  have hU_nd : vs.Nodup := (List.nodup_finRange n).filter _
  let predBits : (Fin n → Bool) → Prop := fun bits =>
    16 * (cap : ℝ) * (c0 : ℝ) ≤ ∑ i : Fin cap,
      (minLeafSize (restrictEval (padClass G cap i).eval
        (randRestr (fun v => if v ∈ H then false else freeMask v) bits)) : ℝ)
  have hpred_eq_sum : ∀ bits : Fin n → Bool,
      (predBits bits ↔ 16 * cap * c0 ≤ (G.map fun F => (minFormulaBounded (restrictForm F
        (randRestr (fun v => if v ∈ H then false else freeMask v) bits))).leafSize).sum) := by
    intro bits
    have hsum_eq : (∑ i : Fin cap, minLeafSize (restrictEval (padClass G cap i).eval
          (randRestr (fun v => if v ∈ H then false else freeMask v) bits))) =
        (G.map fun F => (minFormulaBounded (restrictForm F
          (randRestr (fun v => if v ∈ H then false else freeMask v) bits))).leafSize).sum := by
      rw [sum_minLeafSize_padClass G cap hlen]
      refine congrArg List.sum (List.map_congr_left fun F _ => ?_)
      have hsp := minFormulaBounded_spec (restrictForm F
        (randRestr (fun v => if v ∈ H then false else freeMask v) bits))
      rw [hsp.2]
      exact (minLeafSize_congr fun x => eval_restrictForm F _ x).symm
    dsimp only [predBits]
    rw [← Nat.cast_sum, hsum_eq]
    constructor <;> intro h <;> exact_mod_cast h
  have hP_dep : ∀ x y : Fin n → Bool, (∀ v ∈ vs, x v = y v) → (predBits x ↔ predBits y) := by
    intro x y hxy
    have hev : ∀ i : Fin cap,
        restrictEval (padClass G cap i).eval (randRestr (fun v => if v ∈ H then false else freeMask v) x) =
        restrictEval (padClass G cap i).eval (randRestr (fun v => if v ∈ H then false else freeMask v) y) := by
      intro i
      refine restrictEval_eq_of_eq_on_support (padClass G cap i) fun v hv => ?_
      dsimp only [padClass] at hv
      split_ifs at hv with hi
      · have hv_vs : v ∈ vs := (hvs_mem v).mp (varSupport_subset_listVarSupport (List.getElem_mem hi) hv)
        dsimp only [randRestr]
        by_cases hvH : v ∈ H <;> simp [hvH, hxy v hv_vs]
      · simp [varSupport, DMFormula.varOcc] at hv
    dsimp only [predBits]
    simp_rw [hev]
  have hbridge := card_filter_bits_eq_assignOnList_mul vs hU_nd predBits hP_dep
  have hcnt_eq : ((List.range (2 ^ vs.length)).filter fun m =>
        decide (predBits (assignOnList vs m))).length = badAssignCountClass H G freeMask cap c0 := by
    dsimp only [badAssignCountClass]
    congr 1
    refine List.filter_congr fun m _ => ?_
    exact decide_eq_decide.mpr (hpred_eq_sum (assignOnList vs m))
  rw [hcnt_eq] at hbridge
  have hlen_le : vs.length ≤ n :=
    (List.length_filter_le _ _).trans (by simp [List.length_finRange])
  have h2n_split : (2 : ℝ) ^ n = (2 : ℝ) ^ vs.length * (2 : ℝ) ^ (n - vs.length) := by
    exact_mod_cast (by
      rw [← pow_add, Nat.add_sub_of_le hlen_le] : 2 ^ n = 2 ^ vs.length * 2 ^ (n - vs.length))
  have hcard_claim : claim31BadFrac H (padClass G cap) (c0 : ℝ) freeMask =
      ((Finset.univ.filter predBits).card : ℝ) / (2 ^ n : ℝ) := by
    dsimp only [claim31BadFrac]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun bits _ => ?_
    split_ifs <;> simp
  rw [hcard_claim, hbridge, h2n_split]
  have h2sub_ne : (2 : ℝ) ^ (n - vs.length) ≠ 0 := by positivity
  have h2vs_ne : (2 : ℝ) ^ vs.length ≠ 0 := by positivity
  change (badAssignCountClass H G freeMask cap c0 : ℝ) / (2 ^ vs.length : ℝ) = _
  push_cast
  field_simp [h2sub_ne, h2vs_ne]

/-- Every element of `Fs` belongs to a unique class of `colorClasses Fs H cap`, and
`(colorClasses Fs H cap).length = greedyColorCount Fs H cap`. -/
theorem colorClasses_spec {n : Nat} (Fs : List (DMFormula n)) (H : Finset (Fin n))
    {cap : Nat} (hcap : 1 ≤ cap) (D : Nat)
    (hdeg : ∀ i : Fin Fs.length, (nonHeavyPartners Fs H i).card ≤ D) :
    let classes := colorClasses Fs H cap
    classes.length = greedyColorCount Fs H cap ∧
    (∀ G ∈ classes, G.length ≤ cap) ∧
    (∀ G ∈ classes, ∀ F ∈ G, F ∈ Fs) ∧
    (∀ G ∈ classes, ∀ (i j : Fin G.length), i ≠ j → ∀ v : Fin n, v ∉ H →
      0 < G[i].varOcc v → G[j].varOcc v = 0) ∧
    (∀ w : DMFormula n → Nat,
      (classes.map fun G => (G.map w).sum).sum = (Fs.map w).sum) := by
  intro classes
  have hlen_cc : classes.length = greedyColorCount Fs H cap := by
    simp [classes, colorClasses]
  obtain ⟨hprop, hbucket, hbound⟩ := greedyColor_spec Fs H hcap D hdeg
  have hmem_idx : ∀ G ∈ classes, ∃ c < greedyColorCount Fs H cap,
      G = ((List.finRange Fs.length).filter fun i => decide (greedyColor Fs H cap i = c)).map
        fun i => Fs[i] := by
    intro G hG
    simp only [classes, colorClasses, List.mem_map, List.mem_range] at hG
    rcases hG with ⟨c, hc, rfl⟩
    exact ⟨c, hc, rfl⟩
  refine ⟨hlen_cc, ?_, ?_, ?_, ?_⟩
  · intro G hG
    obtain ⟨c, _, rfl⟩ := hmem_idx G hG
    rw [List.length_map]
    let Lc := (List.finRange Fs.length).filter fun i => decide (greedyColor Fs H cap i = c)
    have hnd : Lc.Nodup := (List.nodup_finRange Fs.length).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    calc Lc.toFinset.card
        ≤ (Finset.univ.filter fun i : Fin Fs.length => greedyColor Fs H cap i = c).card := by
          refine Finset.card_le_card fun i hi => ?_
          simp only [Lc, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq] at hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      _ ≤ cap := hbucket c
  · intro G hG F hF
    obtain ⟨c, _, rfl⟩ := hmem_idx G hG
    rw [List.mem_map] at hF
    rcases hF with ⟨i, _, rfl⟩
    exact List.getElem_mem i.isLt
  · intro G hG i j hij v hvH hvi
    obtain ⟨c, _, rfl⟩ := hmem_idx G hG
    let Lc := (List.finRange Fs.length).filter fun idx => decide (greedyColor Fs H cap idx = c)
    have hnd : Lc.Nodup := (List.nodup_finRange Fs.length).filter _
    have hi_lc : i.val < Lc.length := by simpa [Lc] using i.isLt
    have hj_lc : j.val < Lc.length := by simpa [Lc] using j.isLt
    let idx_i : Fin Fs.length := Lc[i.val]
    let idx_j : Fin Fs.length := Lc[j.val]
    have hij_idx : idx_i ≠ idx_j := by
      intro heq
      have hval := (List.Nodup.getElem_inj_iff hnd).mp heq
      exact hij (Fin.ext hval)
    have hc_i : greedyColor Fs H cap idx_i = c := by
      have hm := List.mem_filter.mp (List.getElem_mem hi_lc)
      simpa using hm.2
    have hc_j : greedyColor Fs H cap idx_j = c := by
      have hm := List.mem_filter.mp (List.getElem_mem hj_lc)
      simpa using hm.2
    have hcol_eq : greedyColor Fs H cap idx_i = greedyColor Fs H cap idx_j := hc_i.trans hc_j.symm
    have hno_share : sharesNonHeavyVar H Fs[idx_i] Fs[idx_j] = false := by
      by_contra htrue
      have hsh : sharesNonHeavyVar H Fs[idx_i] Fs[idx_j] = true := by
        cases h : sharesNonHeavyVar H Fs[idx_i] Fs[idx_j] <;> simp_all
      exact hprop idx_i idx_j hij_idx hsh hcol_eq
    have hGi : (Lc.map fun k => Fs[k])[i.val] = Fs[idx_i] := List.getElem_map _
    have hGj : (Lc.map fun k => Fs[k])[j.val] = Fs[idx_j] := List.getElem_map _
    have hvi' : 0 < Fs[idx_i].varOcc v := by simpa [hGi] using hvi
    simp only [sharesNonHeavyVar, decide_eq_false_iff_not, not_exists, not_and] at hno_share
    have hnot_pos := hno_share v hvH hvi'
    have hvj0 : Fs[idx_j].varOcc v = 0 := by omega
    simpa [hGj] using hvj0
  · intro w
    have hcol_lt : ∀ i : Fin Fs.length, greedyColor Fs H cap i < greedyColorCount Fs H cap := by
      intro i
      have hne_fs : Fs ≠ [] := by
        intro hnil
        have hpos : 0 < Fs.length := Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
        rw [hnil] at hpos; simp at hpos
      dsimp only [greedyColorCount]
      cases heis : Fs.isEmpty with
      | true => exfalso; exact hne_fs (List.isEmpty_iff.mp heis)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hfold_ge : ∀ (l : List Nat) (init x : Nat), x ∈ l → x ≤ l.foldl max init := by
            intro l
            induction l with
            | nil => intro _ _ hx; cases hx
            | cons y ys ih =>
                intro init x hx
                rw [List.foldl_cons]
                rcases List.mem_cons.mp hx with rfl | hys
                · have hmono : ∀ (l' : List Nat) (a : Nat), a ≤ l'.foldl max a := by
                    intro l'
                    induction l' with
                    | nil => intro a; exact le_rfl
                    | cons z zs ihz =>
                        intro a; rw [List.foldl_cons]
                        exact (le_max_left a z).trans (ihz (max a z))
                  exact (le_max_right init x).trans (hmono ys (max init x))
                · exact ih (max init y) x hys
          have hi_l : i.val < (greedyColorList Fs H cap).length := by
            rw [length_greedyColorList]; exact i.isLt
          have hmem_l : greedyColor Fs H cap i ∈ greedyColorList Fs H cap :=
            List.getElem_mem hi_l
          exact Nat.lt_succ_of_le (hfold_ge _ 0 _ hmem_l)
    have hsum_idx : (classes.map fun G => (G.map w).sum).sum =
        ((List.finRange Fs.length).map fun i => w Fs[i]).sum := by
      have hpick : ∀ (cs : List Nat) (x v : Nat), cs.Nodup → x ∈ cs →
          (cs.map fun c => if x = c then v else 0).sum = v := by
        intro cs x v hnd hx
        induction cs with
        | nil => cases hx
        | cons c cs ihcs =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hx with rfl | htail
            · have hz : (cs.map fun c' => if x = c' then v else 0).sum = 0 := by
                rw [List.sum_eq_zero_iff]
                rintro y hy
                rcases List.mem_map.mp hy with ⟨c', hc', rfl⟩
                simp [show x ≠ c' from fun heq => hnd.1 (heq ▸ hc')]
              simp [hz]
            · simp [show x ≠ c from fun heq => hnd.1 (heq ▸ htail), ihcs hnd.2 htail]
      have hgen : ∀ (l : List (Fin Fs.length)) (cs : List Nat), cs.Nodup →
          (∀ i ∈ l, greedyColor Fs H cap i ∈ cs) →
          (cs.map fun c => ((l.filter fun i =>
            decide (greedyColor Fs H cap i = c)).map fun i => w Fs[i]).sum).sum =
          (l.map fun i => w Fs[i]).sum := by
        intro l cs hnd hmem
        induction l with
        | nil =>
            simp only [List.filter_nil, List.map_nil, List.sum_nil, List.sum_eq_zero_iff,
              List.mem_map]
            rintro y ⟨_, _, rfl⟩; rfl
        | cons i rest ih =>
            have hrest := ih fun j hj => hmem j (by simp [hj])
            rw [List.map_cons, List.sum_cons, ← hrest]
            have hsplit : (cs.map fun c =>
                (((i :: rest).filter fun j => decide (greedyColor Fs H cap j = c)).map
                  fun j => w Fs[j]).sum) =
                List.zipWith (· + ·)
                  (cs.map fun c => if greedyColor Fs H cap i = c then w Fs[i] else 0)
                  (cs.map fun c => ((rest.filter fun j =>
                    decide (greedyColor Fs H cap j = c)).map fun j => w Fs[j]).sum) := by
              clear ih hrest hmem hnd
              induction cs with
              | nil => rfl
              | cons c cs ihcs =>
                  rw [List.map_cons, List.map_cons, List.map_cons, List.zipWith_cons_cons, ihcs]
                  congr 1; simp only [List.filter_cons]
                  by_cases hci : greedyColor Fs H cap i = c <;> simp [hci]
            have hsum_zip : ∀ l₁ l₂ : List Nat, l₁.length = l₂.length →
                (List.zipWith (· + ·) l₁ l₂).sum = l₁.sum + l₂.sum := by
              intro l₁
              induction l₁ with
              | nil => intro l₂ hl; cases l₂ <;> simp_all
              | cons a l₁ ih1 =>
                  intro l₂ hl; cases l₂ with
                  | nil => simp at hl
                  | cons b l₂ =>
                      simp only [List.zipWith_cons_cons, List.sum_cons]
                      have := ih1 l₂ (by simpa using hl); omega
            rw [hsplit, hsum_zip _ _ (by simp), hpick cs _ _ hnd (hmem i (by simp))]
      have hcs := hgen (List.finRange Fs.length) (List.range (greedyColorCount Fs H cap))
        List.nodup_range fun i _ => List.mem_range.mpr (hcol_lt i)
      dsimp only [classes, colorClasses]
      have heq_l : (List.map (fun c => ((List.finRange Fs.length).filter fun i =>
            decide (greedyColor Fs H cap i = c)).map fun i => Fs[i])
            (List.range (greedyColorCount Fs H cap))).map (fun G => (G.map w).sum) =
          (List.range (greedyColorCount Fs H cap)).map fun c =>
            (((List.finRange Fs.length).filter fun i =>
              decide (greedyColor Fs H cap i = c)).map fun i => w Fs[i]).sum := by
        rw [List.map_map]
        refine List.map_congr_left fun c _ => ?_
        simp only [Function.comp_apply, List.map_map]; rfl
      exact (congrArg List.sum heq_l).trans hcs
    rw [hsum_idx]
    exact congrArg List.sum (List.ext_getElem (by simp) fun j _ _ => by simp [List.getElem_finRange])

/-- Whenever `Fs ≠ []`, `greedyColorCount Fs H cap ≥ 1`. -/
theorem one_le_greedyColorCount {n : Nat} {Fs : List (DMFormula n)} (hne : Fs ≠ [])
    (H : Finset (Fin n)) (cap : Nat) : 1 ≤ greedyColorCount Fs H cap := by
  dsimp only [greedyColorCount]
  cases heis : Fs.isEmpty with
  | true => exfalso; exact hne (List.isEmpty_iff.mp heis)
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- **Theorem (`tal15_lemma41_findGoodPartition` — Lemma 4.1):**
Under `1 ≤ q`, `1 ≤ ell ≤ k`, `p^2 * ell ≤ 1` (`ell ≤ 2^(2q)`), `Fs ≠ []`, `k * ell < S.card`,
`k / 2 ≤ (S \ H).card`, leaf-size bound `≤ ell` on `S`, and the union-bound slack condition,
`findGoodPartition` succeeds deterministically (`some (sFix, sFree)`) with:
1. `(sFix, sFree)` partitioning `S`, `heavyVars Fs S ⊆ sFix`, `S.card < 2 * 2^q * sFree.card`;
2. For ANY duplicate-free list `fixList` of `sFix`, the number of `m < 2 ^ fixList.length`
   causing `∑ F ∈ Fs, minLeafSize (F|_{sFix ← m}) ≥ C * (16 * cap * c0Nat q)` is at most
   `C * 2 ^ fixList.length / 3 ^ (cap / ell)` (expressed multiplicatively in `Nat`). -/
theorem tal15_lemma41_findGoodPartition {n k ell q : Nat} (_hq : 1 ≤ q) (hell : 1 ≤ ell)
    (hk2 : 2 ≤ k) (hellk : ell ≤ k) (hpell : ((1 : ℝ) / 2 ^ q) ^ 2 * (ell : ℝ) ≤ 1)
    {Fs : List (DMFormula n)} (hFs_ne : Fs ≠ []) (S : Finset (Fin n)) (hSk : k * ell < S.card)
    (hkT : k / 2 ≤ (S \ heavyVars Fs S).card)
    (hsizes : ∀ F ∈ Fs, F.leafSize ≤ ell)
    (hsupp : ∀ F ∈ Fs, ∀ v : Fin n, 0 < F.varOcc v → v ∈ S)
    (hslack :
      (greedyColorCount Fs (heavyVars Fs S) (max 1 (k / ell)) : ℝ) *
        Real.exp (-26 * ((max 1 (k / ell) / ell : Nat) : ℝ)) +
      (S.card : ℝ) * Real.exp (-((k : ℝ) / (54 * (2 ^ q : ℝ)))) < 1) :
    let H := heavyVars Fs S
    let cap := max 1 (k / ell)
    let C := greedyColorCount Fs H cap
    ∃ sFix sFree : Finset (Fin n),
      findGoodPartition n k ell q Fs S = some (sFix, sFree) ∧
      sFix ∪ sFree = S ∧
      Disjoint sFix sFree ∧
      H ⊆ sFix ∧
      sFree ⊆ S ∧
      S.card < 2 * 2 ^ q * sFree.card ∧
      C * k ≤ 2 * ell * Fs.length + 10 * totalLeaves Fs + k ∧
      ∀ fixList : List (Fin n), fixList.Nodup → fixList.toFinset = sFix →
        ((List.range (2 ^ fixList.length)).filter fun m =>
          decide (C * (16 * cap * c0Nat q) ≤ (Fs.map fun F => minLeafSize
            (restrictEval F.eval
              (fun v => if v ∈ sFix then some (assignOnList fixList m v) else none))).sum)).length *
          3 ^ (cap / ell) ≤
        C * 2 ^ fixList.length := by
  classical
  intro H cap C
  have hdiv_pos : 1 ≤ k / ell := Nat.div_pos hellk hell
  have hcap_eq : cap = k / ell := max_eq_right hdiv_pos
  have hcap1 : 1 ≤ cap := by omega
  have hHS : H ⊆ S := heavyVars_subset Fs S
  have hH10 : 10 * H.card ≤ S.card := heavyVars_card_le Fs S
  have hC1 : 1 ≤ C := one_le_greedyColorCount hFs_ne H cap
  let D := 10 * totalLeaves Fs / k
  have hk_pos : 0 < k := by omega
  have hdeg : ∀ i : Fin Fs.length, (nonHeavyPartners Fs H i).card ≤ D := by
    intro i
    have hmul := nonHeavyPartners_card_mul_le Fs S hsizes hsupp i
    have h1 : (nonHeavyPartners Fs H i).card * (k * ell) ≤ (10 * totalLeaves Fs) * ell := by
      calc (nonHeavyPartners Fs H i).card * (k * ell)
          ≤ (nonHeavyPartners Fs H i).card * S.card := Nat.mul_le_mul_left _ (Nat.le_of_lt hSk)
        _ ≤ 10 * ell * totalLeaves Fs := hmul
        _ = (10 * totalLeaves Fs) * ell := by ring
    exact (Nat.le_div_iff_mul_le hk_pos).mpr
      (Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_assoc] using h1) hell)
  obtain ⟨hlen_cc, hcc_len, hcc_mem, hcc_disj, hcc_sum⟩ := colorClasses_spec Fs H hcap1 D hdeg
  let rJ := joffeR n q
  let numSeeds := (2 ^ rJ) ^ k
  let Seed := Fin k → Fin (2 ^ rJ)
  have hGgen : IsKWiseIndepBool n k ((1 : ℝ) / 2 ^ q) (joffeGen n k q) :=
    joffeGen_isKWiseIndep n k q
  let badFree : Finset Seed := Finset.univ.filter fun s : Seed =>
    2 * 2 ^ q * (S.filter fun v => v ∉ H ∧ joffeGen n k q s v = true).card ≤ S.card
  let badClass (G : List (DMFormula n)) : Finset Seed := Finset.univ.filter fun s : Seed =>
    (2 ^ (classVarList G).length : Nat) ≤
      badAssignCountClass H G (joffeGen n k q s) cap (c0Nat q) * 3 ^ (cap / ell)
  have hfree_bound : (badFree.card : ℝ) / (Fintype.card Seed : ℝ) ≤
      (S.card : ℝ) * Real.exp (-((k : ℝ) / (54 * (2 ^ q : ℝ)))) :=
    tal15_kwise_free_vars_lower_tail hk2 H S hHS hH10 hkT hGgen
  have hclass_bound : ∀ G ∈ colorClasses Fs H cap,
      ((badClass G).card : ℝ) / (Fintype.card Seed : ℝ) ≤
        Real.exp (-26 * ((cap / ell : Nat) : ℝ)) := by
    intro G hG
    have hGlen : G.length ≤ cap := hcc_len G hG
    have hGsizes : ∀ F ∈ G, F.leafSize ≤ ell := fun F hF => hsizes F (hcc_mem G hG F hF)
    have hGUk : ((listVarSupport G) \ H).card ≤ k := by
      have htot_gen : ∀ L : List (DMFormula n), (∀ F ∈ L, F.leafSize ≤ ell) →
          totalLeaves L ≤ L.length * ell := by
        intro L hL
        induction L with
        | nil => simp [totalLeaves]
        | cons F G' ih =>
            simp only [totalLeaves, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
              Nat.one_mul]
            have hF := hL F (by simp)
            have ih' := ih (fun F' hF' => hL F' (by simp [hF']))
            dsimp only [totalLeaves] at ih'
            omega
      have htot : totalLeaves G ≤ G.length * ell := htot_gen G hGsizes
      calc ((listVarSupport G) \ H).card
          ≤ totalLeaves G := card_listVarSupport_sdiff_le G H
        _ ≤ G.length * ell := htot
        _ ≤ cap * ell := Nat.mul_le_mul_right ell hGlen
        _ ≤ k := by rw [hcap_eq]; exact Nat.div_mul_le_self k ell
    have hsub_G : badClass G ⊆ Finset.univ.filter fun s : Seed =>
        ((3 : ℝ) ^ (cap / ell))⁻¹ ≤ claim31BadFrac H (padClass G cap) (c0Nat q : ℝ) (joffeGen n k q s) := by
      intro s hs
      simp only [badClass, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [← badAssignCountClass_div_eq_claim31BadFrac H G (joffeGen n k q s) hGlen (c0Nat q)]
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (classVarList G).length := by positivity
      have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (cap / ell) := by positivity
      rw [inv_le_iff_one_le_mul₀ h3_pos, div_mul_eq_mul_div, le_div_iff₀ h2_pos, one_mul]
      exact_mod_cast hs
    have hkwise_G := tal15_claim31_kwise_whp hell hcap1 hpell hGgen H G hGlen hGsizes hGUk (hcc_disj G hG)
    have hcard_le : ((badClass G).card : ℝ) ≤
        ((Finset.univ.filter fun s : Seed => ((3 : ℝ) ^ (cap / ell))⁻¹ ≤
          claim31BadFrac H (padClass G cap) (c0Nat q : ℝ) (joffeGen n k q s)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_G
    exact (div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)).trans hkwise_G
  let allBad : Finset Seed := badFree ∪ (colorClasses Fs H cap).toFinset.biUnion badClass
  have hallBad_lt : (allBad.card : ℝ) < (Fintype.card Seed : ℝ) := by
    have hcardS_pos : (0 : ℝ) < (Fintype.card Seed : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Seed)
    have hfrac : (allBad.card : ℝ) / (Fintype.card Seed : ℝ) < 1 := by
      have hunion : (allBad.card : ℝ) ≤
          (badFree.card : ℝ) + ∑ G ∈ (colorClasses Fs H cap).toFinset, ((badClass G).card : ℝ) := by
        exact_mod_cast (Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _)
      calc (allBad.card : ℝ) / (Fintype.card Seed : ℝ)
          ≤ ((badFree.card : ℝ) + ∑ G ∈ (colorClasses Fs H cap).toFinset, ((badClass G).card : ℝ)) /
              (Fintype.card Seed : ℝ) :=
            div_le_div_of_nonneg_right hunion (le_of_lt hcardS_pos)
        _ = (badFree.card : ℝ) / (Fintype.card Seed : ℝ) +
              ∑ G ∈ (colorClasses Fs H cap).toFinset, ((badClass G).card : ℝ) / (Fintype.card Seed : ℝ) := by
            rw [add_div, Finset.sum_div]
        _ ≤ (S.card : ℝ) * Real.exp (-((k : ℝ) / (54 * (2 ^ q : ℝ)))) +
              ∑ _G ∈ (colorClasses Fs H cap).toFinset, Real.exp (-26 * ((cap / ell : Nat) : ℝ)) :=
            add_le_add hfree_bound (Finset.sum_le_sum fun G hG =>
              hclass_bound G (List.mem_toFinset.mp hG))
        _ ≤ (S.card : ℝ) * Real.exp (-((k : ℝ) / (54 * (2 ^ q : ℝ)))) +
              (C : ℝ) * Real.exp (-26 * ((cap / ell : Nat) : ℝ)) := by
            refine add_le_add le_rfl ?_
            simp only [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
            have hcl : (colorClasses Fs H cap).toFinset.card ≤ C := by
              calc (colorClasses Fs H cap).toFinset.card
                  ≤ (colorClasses Fs H cap).length := List.toFinset_card_le _
                _ = C := hlen_cc
            exact_mod_cast hcl
        _ < 1 := by linarith [hslack]
    exact (div_lt_one hcardS_pos).mp hfrac
  have hex_good_seed : ∃ s : Seed, s ∉ allBad := by
    by_contra hnone
    push Not at hnone
    have huniv : Finset.univ ⊆ allBad := fun s _ => hnone s
    have hle : (Fintype.card Seed : ℝ) ≤ (allBad.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card huniv : Finset.univ.card ≤ allBad.card)
    linarith
  obtain ⟨s_good, hs_good⟩ := hex_good_seed
  have hbij := seedOfNat_bijective k rJ
  obtain ⟨idx₀, hidx₀_eq⟩ := hbij.2 s_good
  have hisGood_idx0 : isGoodPartitionMask k ell q Fs S (joffeGen n k q (seedOfNat k rJ idx₀.val)) =
      true := by
    have hseed_eq : seedOfNat k rJ idx₀.val = s_good := hidx₀_eq
    rw [hseed_eq]
    have hnf : s_good ∉ badFree := fun h => hs_good (Finset.mem_union_left _ h)
    have hnc : ∀ G ∈ colorClasses Fs H cap, s_good ∉ badClass G := fun G hG h =>
      hs_good (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨G, List.mem_toFinset.mpr hG, h⟩))
    have hfree_lt : S.card < 2 * 2 ^ q * (S.filter fun v => v ∉ H ∧ joffeGen n k q s_good v = true).card := by
      simp only [badFree, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnf
      exact hnf
    dsimp only [isGoodPartitionMask]
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hfree_lt, fun G hG => ?_⟩
    have hns := hnc G hG
    simp only [badClass, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hns
    exact decide_eq_true_eq.mpr hns
  cases hfind : (List.range numSeeds).find? (fun idx =>
      isGoodPartitionMask k ell q Fs S (joffeGen n k q (seedOfNat k rJ idx))) with
  | none =>
      exfalso
      have hall := List.find?_eq_none.mp hfind
      exact absurd hisGood_idx0 (by simp [hall idx₀.val (List.mem_range.mpr idx₀.isLt)])
  | some idx_res =>
      have hisGood_res :
          isGoodPartitionMask k ell q Fs S (joffeGen n k q (seedOfNat k rJ idx_res)) = true :=
        List.find?_some (p := fun idx =>
          isGoodPartitionMask k ell q Fs S (joffeGen n k q (seedOfNat k rJ idx))) hfind
      let freeMask := joffeGen n k q (seedOfNat k rJ idx_res)
      let sFree := S.filter fun v => v ∉ H ∧ freeMask v = true
      let sFix := S \ sFree
      refine ⟨sFix, sFree, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [findGoodPartition]
        change ((List.range numSeeds).find? _).map _ = some (sFix, sFree)
        rw [hfind]
        rfl
      · exact Finset.sdiff_union_of_subset (Finset.filter_subset _ S)
      · exact Finset.sdiff_disjoint
      · intro v hvH
        refine Finset.mem_sdiff.mpr ⟨hHS hvH, ?_⟩
        simp [sFree, hvH]
      · exact Finset.filter_subset _ S
      · dsimp only [isGoodPartitionMask] at hisGood_res
        rw [Bool.and_eq_true, decide_eq_true_eq] at hisGood_res
        exact hisGood_res.1
      · exact greedyColor_colors_le Fs S hell hellk hSk hsizes hsupp
      · intro fixList hfix_nd hfix_set
        dsimp only [isGoodPartitionMask] at hisGood_res
        rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hisGood_res
        have hclasses_good := hisGood_res.2
        have hbad_class_frac : ∀ G ∈ colorClasses Fs H cap,
            claim31BadFrac H (padClass G cap) (c0Nat q : ℝ) freeMask ≤
              ((3 : ℝ) ^ (cap / ell))⁻¹ := by
          intro G hG
          have hlt_nat : badAssignCountClass H G freeMask cap (c0Nat q) * 3 ^ (cap / ell) <
              2 ^ (classVarList G).length := decide_eq_true_eq.mp (hclasses_good G hG)
          rw [← badAssignCountClass_div_eq_claim31BadFrac H G freeMask (hcc_len G hG) (c0Nat q)]
          have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (classVarList G).length := by positivity
          have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (cap / ell) := by positivity
          rw [div_le_iff₀ h2_pos]
          have hmul_r : ((badAssignCountClass H G freeMask cap (c0Nat q) : ℝ) *
              ((3 : ℝ) ^ (cap / ell))) < (2 ^ (classVarList G).length : ℝ) := by
            exact_mod_cast hlt_nat
          calc (badAssignCountClass H G freeMask cap (c0Nat q) : ℝ)
              = ((badAssignCountClass H G freeMask cap (c0Nat q) : ℝ) * (3 : ℝ) ^ (cap / ell)) *
                  ((3 : ℝ) ^ (cap / ell))⁻¹ := by
                  field_simp [ne_of_gt h3_pos]
            _ ≤ (2 ^ (classVarList G).length : ℝ) * ((3 : ℝ) ^ (cap / ell))⁻¹ :=
                  mul_le_mul_of_nonneg_right hmul_r.le (by positivity)
            _ = ((3 : ℝ) ^ (cap / ell))⁻¹ * (2 ^ (classVarList G).length : ℝ) := by ring
        let predTotalBits : (Fin n → Bool) → Prop := fun bits =>
          C * (16 * cap * c0Nat q) ≤ (Fs.map fun F => minLeafSize (restrictEval F.eval
            (fun v => if v ∈ sFix then some (bits v) else none))).sum
        have hsub_total : Finset.univ.filter predTotalBits ⊆
            (colorClasses Fs H cap).toFinset.biUnion fun G =>
              Finset.univ.filter fun bits : Fin n → Bool =>
                16 * (cap : ℝ) * (c0Nat q : ℝ) ≤ ∑ i : Fin cap,
                  (minLeafSize (restrictEval (padClass G cap i).eval
                    (randRestr (fun v => if v ∈ H then false else freeMask v) bits)) : ℝ) := by
          intro bits hbits
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, predTotalBits] at hbits
          by_contra hnot
          simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ,
            true_and, not_exists, not_and, not_le] at hnot
          have hev_restr : ∀ F ∈ Fs,
              restrictEval F.eval (fun v => if v ∈ sFix then some (bits v) else none) =
              restrictEval F.eval (randRestr (fun v => if v ∈ H then false else freeMask v) bits) := by
            intro F hF
            refine restrictEval_eq_of_eq_on_support F fun v hv => ?_
            have hvS : v ∈ S := hsupp F hF v (Finset.mem_filter.mp hv).2
            dsimp only [randRestr]
            by_cases hvH : v ∈ H
            · have hv_fix : v ∈ sFix := Finset.mem_sdiff.mpr ⟨hvS, by simp [sFree, hvH]⟩
              simp [hvH, hv_fix]
            · by_cases hfm : freeMask v = true
              · have hv_free : v ∈ sFree := Finset.mem_filter.mpr ⟨hvS, hvH, hfm⟩
                have hv_nfix : v ∉ sFix := fun h => (Finset.mem_sdiff.mp h).2 hv_free
                simp [hvH, hfm, hv_nfix]
              · have hv_fix : v ∈ sFix := Finset.mem_sdiff.mpr ⟨hvS, by simp [sFree, hfm]⟩
                simp [hvH, hfm, hv_fix]
          let wBits : DMFormula n → Nat := fun F =>
            minLeafSize (restrictEval F.eval
              (randRestr (fun v => if v ∈ H then false else freeMask v) bits))
          have hsum_Fs_eq : (Fs.map fun F => minLeafSize (restrictEval F.eval
                (fun v => if v ∈ sFix then some (bits v) else none))).sum =
              (Fs.map wBits).sum :=
            congrArg List.sum (List.map_congr_left fun F hF => by simp only [wBits, hev_restr F hF])
          have hsum_cc := hcc_sum wBits
          have hlt_real : ((Fs.map wBits).sum : ℝ) <
              (C : ℝ) * (16 * (cap : ℝ) * (c0Nat q : ℝ)) := by
            rw [← hsum_cc]
            have hcast : ∀ (l : List (List (DMFormula n))),
                (((l.map fun G => (G.map wBits).sum).sum : Nat) : ℝ) =
                (l.map fun G => ((G.map wBits).sum : ℝ)).sum := by
              intro l
              induction l with
              | nil => simp
              | cons G ls ih => simp [ih]
            rw [hcast]
            have hne_cc : colorClasses Fs H cap ≠ [] :=
              List.ne_nil_of_length_pos (by rw [hlen_cc]; omega)
            have hall_G : ∀ G ∈ colorClasses Fs H cap,
                ((G.map wBits).sum : ℝ) < 16 * (cap : ℝ) * (c0Nat q : ℝ) := by
              intro G hG
              have hnat := hnot G hG
              dsimp only [wBits]
              rw [← sum_minLeafSize_padClass G cap (hcc_len G hG)]
              simpa [Nat.cast_sum] using hnat
            have hstrict : ∀ (l : List (List (DMFormula n))), l ≠ [] →
                (∀ G ∈ l, ((G.map wBits).sum : ℝ) < 16 * (cap : ℝ) * (c0Nat q : ℝ)) →
                (l.map fun G => ((G.map wBits).sum : ℝ)).sum <
                  (l.length : ℝ) * (16 * (cap : ℝ) * (c0Nat q : ℝ)) := by
              intro l hne hl
              induction l with
              | nil => exact absurd rfl hne
              | cons G ls ih =>
                  have hG := hl G (by simp)
                  cases ls with
                  | nil => simpa using hG
                  | cons G2 ls2 =>
                      have ih' := ih (by simp) (fun G' hG' => hl G' (by simp [hG']))
                      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                        Nat.cast_one] at ih' ⊢
                      linarith
            have hres := hstrict (colorClasses Fs H cap) hne_cc hall_G
            rw [hlen_cc] at hres
            exact hres
          have hbits_r : (C : ℝ) * (16 * (cap : ℝ) * (c0Nat q : ℝ)) ≤ ((Fs.map wBits).sum : ℝ) := by
            rw [← hsum_Fs_eq]
            exact_mod_cast hbits
          linarith
        have hbits_bound : ((Finset.univ.filter predTotalBits).card : ℝ) / (2 ^ n : ℝ) ≤
            (C : ℝ) * ((3 : ℝ) ^ (cap / ell))⁻¹ := by
          have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          calc ((Finset.univ.filter predTotalBits).card : ℝ) / (2 ^ n : ℝ)
              ≤ (∑ G ∈ (colorClasses Fs H cap).toFinset,
                  ((Finset.univ.filter fun bits : Fin n → Bool =>
                    16 * (cap : ℝ) * (c0Nat q : ℝ) ≤ ∑ i : Fin cap,
                      (minLeafSize (restrictEval (padClass G cap i).eval
                        (randRestr (fun v => if v ∈ H then false else freeMask v) bits)) : ℝ)).card : ℝ)) /
                  (2 ^ n : ℝ) := by
                  refine div_le_div_of_nonneg_right ?_ (le_of_lt h2n_pos)
                  exact_mod_cast (Finset.card_le_card hsub_total).trans Finset.card_biUnion_le
            _ = ∑ G ∈ (colorClasses Fs H cap).toFinset,
                  claim31BadFrac H (padClass G cap) (c0Nat q : ℝ) freeMask := by
                  rw [Finset.sum_div]
                  refine Finset.sum_congr rfl fun G _ => ?_
                  dsimp only [claim31BadFrac]
                  congr 1
                  rw [Finset.card_filter, Nat.cast_sum]
                  refine Finset.sum_congr rfl fun bits _ => by split_ifs <;> simp
            _ ≤ ∑ _G ∈ (colorClasses Fs H cap).toFinset, ((3 : ℝ) ^ (cap / ell))⁻¹ :=
                  Finset.sum_le_sum fun G hG => hbad_class_frac G (List.mem_toFinset.mp hG)
            _ = ((colorClasses Fs H cap).toFinset.card : ℝ) * ((3 : ℝ) ^ (cap / ell))⁻¹ := by simp
            _ ≤ (C : ℝ) * ((3 : ℝ) ^ (cap / ell))⁻¹ := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast (List.toFinset_card_le _).trans (le_of_eq hlen_cc)
        have hP_dep : ∀ x y : Fin n → Bool, (∀ v ∈ fixList, x v = y v) →
            (predTotalBits x ↔ predTotalBits y) := by
          intro x y hxy
          have heq : ∀ F ∈ Fs,
              restrictEval F.eval (fun v => if v ∈ sFix then some (x v) else none) =
              restrictEval F.eval (fun v => if v ∈ sFix then some (y v) else none) := by
            intro F _
            refine restrictEval_eq_of_eq_on_support F fun v _ => ?_
            by_cases hvs : v ∈ sFix
            · have hv_mem : v ∈ fixList := List.mem_toFinset.mp (hfix_set.symm ▸ hvs)
              simp [hvs, hxy v hv_mem]
            · simp [hvs]
          have hsum_eq : (Fs.map fun F => minLeafSize (restrictEval F.eval
                (fun v => if v ∈ sFix then some (x v) else none))).sum =
              (Fs.map fun F => minLeafSize (restrictEval F.eval
                (fun v => if v ∈ sFix then some (y v) else none))).sum :=
            congrArg List.sum (List.map_congr_left fun F hF => by rw [heq F hF])
          dsimp only [predTotalBits]
          rw [hsum_eq]
        have hcard_bridge := card_filter_bits_eq_assignOnList_mul fixList hfix_nd predTotalBits hP_dep
        have hlen_fix : fixList.length ≤ n := by
          rw [← List.toFinset_card_of_nodup hfix_nd, hfix_set]
          exact (Finset.card_le_univ sFix).trans (by simp)
        have h2n_split : (2 : ℝ) ^ n = (2 : ℝ) ^ fixList.length * (2 : ℝ) ^ (n - fixList.length) := by
          exact_mod_cast (by
            rw [← pow_add, Nat.add_sub_of_le hlen_fix] :
            2 ^ n = 2 ^ fixList.length * 2 ^ (n - fixList.length))
        have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (cap / ell) := by positivity
        have h2fix_pos : (0 : ℝ) < (2 : ℝ) ^ fixList.length := by positivity
        have h2sub_ne : (2 : ℝ) ^ (n - fixList.length) ≠ 0 := by positivity
        have hbridge_real : (((List.range (2 ^ fixList.length)).filter fun m =>
              decide (predTotalBits (assignOnList fixList m))).length : ℝ) /
              (2 ^ fixList.length : ℝ) ≤ (C : ℝ) * ((3 : ℝ) ^ (cap / ell))⁻¹ := by
          have h1 : (((List.range (2 ^ fixList.length)).filter fun m =>
              decide (predTotalBits (assignOnList fixList m))).length : ℝ) /
              (2 ^ fixList.length : ℝ) = ((Finset.univ.filter predTotalBits).card : ℝ) / (2 ^ n : ℝ) := by
            rw [hcard_bridge, h2n_split]; push_cast; field_simp [ne_of_gt h2fix_pos, h2sub_ne]
          exact h1 ▸ hbits_bound
        rw [div_le_iff₀ h2fix_pos] at hbridge_real
        have hm := mul_le_mul_of_nonneg_right hbridge_real (le_of_lt h3_pos)
        have hm2 : (C : ℝ) * ((3 : ℝ) ^ (cap / ell))⁻¹ * (2 ^ fixList.length : ℝ) *
            ((3 : ℝ) ^ (cap / ell) : ℝ) = (C : ℝ) * (2 ^ fixList.length : ℝ) := by
          field_simp [ne_of_gt h3_pos]
        exact_mod_cast hm.trans_eq hm2

/-! ### Real-to-Integer Asymptotic Parameter Slack (`tal15_parameter_slack`) -/

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hexp1 : Real.exp 1 < 4 := by linarith [two_lt_exp_one_lt_three.2]
  have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hlt : Real.exp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2)]
  have hlog := Real.log_lt_log (Real.exp_pos (1 / 2)) hlt
  rwa [Real.log_exp] at hlog

private theorem nat_log_le_rpow {δ : ℝ} (hδ : 0 < δ) {n : Nat} (hn : 2 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * (n : ℝ) ^ δ / δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2pow : (2 ^ Nat.log 2 n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_pow : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) h2pow
  have hlog_2 : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
    have hnn : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
    nlinarith [half_lt_log_two]
  have hrpow : δ * Real.log n ≤ (n : ℝ) ^ δ := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos δ)
    rw [Real.log_rpow hn_pos] at h1; linarith
  have hdiv : Real.log n ≤ (n : ℝ) ^ δ / δ := (le_div_iff₀' hδ).mpr hrpow
  calc (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := hlog_2
    _ ≤ 2 * ((n : ℝ) ^ δ / δ) := by linarith
    _ = 2 * (n : ℝ) ^ δ / δ := by ring

private theorem exists_nat_le_rpow (δ B : ℝ) (hδ : 0 < δ) :
    ∃ N₁ : Nat, 2 ≤ N₁ ∧ ∀ n : Nat, N₁ ≤ n → B ≤ (n : ℝ) ^ δ := by
  let M : ℝ := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_right B 1)
  refine ⟨max 2 (Nat.ceil (M ^ (1 / δ)) + 1), le_max_left _ _, fun n hn => ?_⟩
  have hle' : (Nat.ceil (M ^ (1 / δ)) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by omega : Nat.ceil (M ^ (1 / δ)) ≤ n)
  have hn_ge : M ^ (1 / δ) ≤ (n : ℝ) := (Nat.le_ceil _).trans hle'
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hM_pos.le _) hn_ge hδ.le
  rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow
  exact (le_max_left B 1).trans hpow

private theorem exists_nat_polylog_le_rpow (α C B : ℝ) (M : Nat) (hα : 0 < α) (hC : 0 ≤ C) :
    ∃ N₁ : Nat, 2 ≤ N₁ ∧ ∀ n : Nat, N₁ ≤ n → C * (Nat.log 2 n : ℝ) ^ M + B ≤ (n : ℝ) ^ α := by
  let δ : ℝ := α / ((M : ℝ) + 1); have hδ : 0 < δ := by positivity
  let K : ℝ := C * (2 / δ) ^ M; let thr : ℝ := K + max B 0 + 1
  obtain ⟨N₁, hN2, hthr⟩ := exists_nat_le_rpow δ thr hδ
  refine ⟨N₁, hN2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans hN2 hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pow : (Nat.log 2 n : ℝ) ^ M ≤ (2 / δ) ^ M * ((n : ℝ) ^ δ) ^ M := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((nat_log_le_rpow hδ hn2).trans_eq (by ring)) M
  have hpow_mul : ((n : ℝ) ^ δ) ^ M = (n : ℝ) ^ ((M : ℝ) * δ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ δ) M, ← Real.rpow_mul hn_pos.le, mul_comm]
  have hmain : (n : ℝ) ^ α = (n : ℝ) ^ ((M : ℝ) * δ) * (n : ℝ) ^ δ := by
    rw [show α = (M : ℝ) * δ + δ by dsimp only [δ]; field_simp, Real.rpow_add hn_pos]
  have hnM1 : 1 ≤ (n : ℝ) ^ ((M : ℝ) * δ) := Real.one_le_rpow hn1 (by positivity)
  have hn_thr := hthr n hn
  calc C * (Nat.log 2 n : ℝ) ^ M + B
      ≤ C * ((2 / δ) ^ M * (n : ℝ) ^ ((M : ℝ) * δ)) + max B 0 := by
          gcongr; rw [← hpow_mul]; exact hlog_pow; exact le_max_left B 0
    _ ≤ (K + max B 0) * (n : ℝ) ^ ((M : ℝ) * δ) := by
          dsimp only [K]; nlinarith [le_max_right B 0]
    _ ≤ (n : ℝ) ^ ((M : ℝ) * δ) * thr := by
          have h1 : K + max B 0 ≤ thr := by dsimp only [thr]; linarith
          nlinarith
    _ ≤ (n : ℝ) ^ ((M : ℝ) * δ) * (n : ℝ) ^ δ :=
          mul_le_mul_of_nonneg_left hn_thr (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ α := hmain.symm

private theorem exp_ge_div_pow {y : ℝ} (hy : 0 ≤ y) (m : Nat) :
    (y / (max m 1 : Nat)) ^ m ≤ Real.exp y := by
  let m' : Nat := max m 1
  have hm' : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
  have h1 : y / (m' : ℝ) ≤ Real.exp (y / (m' : ℝ)) := by linarith [Real.add_one_le_exp (y / (m' : ℝ))]
  have hpow := pow_le_pow_left₀ (div_nonneg hy hm'.le) h1 m
  have hexp_mul : (Real.exp (y / (m' : ℝ))) ^ m = Real.exp ((m : ℝ) * (y / (m' : ℝ))) :=
    (Real.exp_nat_mul _ _).symm
  have hle_y : (m : ℝ) * (y / (m' : ℝ)) ≤ y := by
    have hmm' : (m : ℝ) ≤ (m' : ℝ) := by exact_mod_cast le_max_left m 1
    rw [mul_div_assoc', div_le_iff₀ hm']
    exact (mul_le_mul_of_nonneg_right hmm' hy).trans_eq (mul_comm _ _)
  exact hpow.trans (hexp_mul.le.trans (Real.exp_le_exp.mpr hle_y))

private theorem slack_shrink_d {d n q ell sTarget L₀ : Nat} {ε : ℝ}
    (hε0 : 0 < ε) (hε17 : ε ≤ 1 / 17) (hd1 : 1 ≤ d) (hn2 : 2 ≤ n)
    (hdε_lo : 1 - 15 / 2 * ε ≤ (d : ℝ) * ε)
    (hell_gt : (n : ℝ) ^ (2 * ε) / 16 ≤ (ell : ℝ))
    (hq_log_r : (q : ℝ) ≤ (Nat.log 2 n : ℝ))
    (hN2_r : (((1600 * 10 ^ 10 : ℝ) ^ d) * (16 : ℝ) ^ d * (2 : ℝ) ^ (2 * d)) *
        (Nat.log 2 n : ℝ) ^ (2 * d) +
        (((1600 * 10 ^ 10 : ℝ) ^ d) * (16 : ℝ) ^ d * (4 : ℝ) ^ (2 * d) + 1) ≤
          (n : ℝ) ^ (ε / 2))
    (hsTarget : sTarget = Nat.floor ((n : ℝ) ^ (1 - ε)))
    (hL₀ : L₀ = Nat.floor ((n : ℝ) ^ (3 - 17 * ε))) :
    1600 * c0Nat q ≤ ell ∧ (1600 * c0Nat q) ^ d * L₀ ≤ ell ^ d * sTarget := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hq2 : (q : ℝ) + 2 ≤ (Nat.log 2 n : ℝ) + 2 := by linarith
  have hc0_le : (1600 * c0Nat q : ℝ) ≤ (1600 * 10 ^ 10 : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hq2 2
    have h2_le : (2 : ℝ) ≤ ((q : ℝ) + 2) ^ 2 := by nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    have hc : (c0Nat q : ℝ) ≤ 10 ^ 10 * ((Nat.log 2 n : ℝ) + 2) ^ 2 := by
      dsimp only [c0Nat]; push_cast; linarith
    linarith
  have hln_p : ((Nat.log 2 n : ℝ) + 2) ^ (2 * d) ≤
      2 ^ (2 * d) * (Nat.log 2 n : ℝ) ^ (2 * d) + 4 ^ (2 * d) := by
    let a : ℝ := (Nat.log 2 n : ℝ)
    have hmax : a + 2 ≤ 2 * max a 2 := by linarith [le_max_left a 2, le_max_right a 2]
    calc (a + 2) ^ (2 * d) ≤ (2 * max a 2) ^ (2 * d) := pow_le_pow_left₀ (by positivity) hmax _
      _ = 2 ^ (2 * d) * (max a 2) ^ (2 * d) := by rw [mul_pow]
      _ ≤ 2 ^ (2 * d) * (a ^ (2 * d) + 2 ^ (2 * d)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total a 2 with ha2 | ha2
          · rw [max_eq_right ha2]; linarith [pow_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ a) (2 * d)]
          · rw [max_eq_left ha2]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * d)]
      _ = 2 ^ (2 * d) * a ^ (2 * d) + 4 ^ (2 * d) := by
          rw [mul_add]; congr 1; rw [← mul_pow]; norm_num
  have hp1 : ((1600 * c0Nat q : Nat) : ℝ) ^ d ≤
      (1600 * 10 ^ 10 : ℝ) ^ d * ((Nat.log 2 n : ℝ) + 2) ^ (2 * d) :=
    calc ((1600 * c0Nat q : Nat) : ℝ) ^ d
        = ((1600 * c0Nat q : ℝ)) ^ d := by push_cast; rfl
      _ ≤ ((1600 * 10 ^ 10 : ℝ) * ((Nat.log 2 n : ℝ) + 2) ^ 2) ^ d :=
          pow_le_pow_left₀ (by positivity) hc0_le d
      _ = (1600 * 10 ^ 10 : ℝ) ^ d * ((Nat.log 2 n : ℝ) + 2) ^ (2 * d) := by
          rw [mul_pow, ← pow_mul]
  have hc0_polylog : ((1600 * c0Nat q : Nat) : ℝ) ^ d * (16 : ℝ) ^ d ≤ (n : ℝ) ^ (ε / 2) :=
    calc ((1600 * c0Nat q : Nat) : ℝ) ^ d * (16 : ℝ) ^ d
        ≤ ((1600 * 10 ^ 10 : ℝ) ^ d * (16 : ℝ) ^ d) * ((Nat.log 2 n : ℝ) + 2) ^ (2 * d) := by
            linarith [mul_le_mul_of_nonneg_right hp1 (by positivity : (0 : ℝ) ≤ (16 : ℝ) ^ d)]
      _ ≤ ((1600 * 10 ^ 10 : ℝ) ^ d * (16 : ℝ) ^ d) *
            (2 ^ (2 * d) * (Nat.log 2 n : ℝ) ^ (2 * d) + 4 ^ (2 * d)) :=
            mul_le_mul_of_nonneg_left hln_p (by positivity)
      _ = (((1600 * 10 ^ 10 : ℝ) ^ d * (16 : ℝ) ^ d * 2 ^ (2 * d)) * (Nat.log 2 n : ℝ) ^ (2 * d) +
            ((1600 * 10 ^ 10 : ℝ) ^ d * (16 : ℝ) ^ d * 4 ^ (2 * d))) := by ring
      _ ≤ (n : ℝ) ^ (ε / 2) := by linarith
  have hc1_d : (1 : ℝ) ≤ ((1600 * c0Nat q : Nat) : ℝ) ^ d :=
    one_le_pow₀ (by exact_mod_cast (by dsimp only [c0Nat]; omega : 1 ≤ 1600 * c0Nat q))
  have hn_eps_big : (16 : ℝ) ^ d ≤ (n : ℝ) ^ (ε / 2) := by
    have := mul_le_mul_of_nonneg_right hc1_d (by positivity : (0 : ℝ) ≤ 16 ^ d); linarith
  have h1600 : 1600 * c0Nat q ≤ ell := by
    have hc1 : (1 : ℝ) ≤ ((1600 * c0Nat q : Nat) : ℝ) := by
      exact_mod_cast (by dsimp only [c0Nat]; omega : 1 ≤ 1600 * c0Nat q)
    have h16_1 : (1 : ℝ) ≤ 16 ^ d := by exact_mod_cast Nat.one_le_pow d 16 (by decide)
    have h1 : ((1600 * c0Nat q : Nat) : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by
      have hm := mul_le_mul (le_self_pow₀ hc1 (by omega : d ≠ 0)) h16_1 (by positivity) (by positivity)
      linarith
    have h16_le : (16 : ℝ) ≤ (n : ℝ) ^ (3 / 2 * ε) := by
      have h16d : (16 : ℝ) ≤ (16 : ℝ) ^ d :=
        (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 16) (by omega : d ≠ 0))
      have h32 : (n : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ (3 / 2 * ε) :=
        Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith)
      linarith
    have h2 : (n : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ (2 * ε) / 16 := by
      rw [le_div_iff₀ (by norm_num), show 2 * ε = ε / 2 + 3 / 2 * ε by ring, Real.rpow_add hn_pos]
      exact mul_le_mul_of_nonneg_left h16_le (Real.rpow_nonneg hn_pos.le _)
    exact_mod_cast h1.trans (h2.trans hell_gt)
  refine ⟨h1600, ?_⟩
  have hL₀_le : (L₀ : ℝ) ≤ (n : ℝ) ^ (3 - 17 * ε) := by
    rw [hL₀]; exact Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  have hs_gt : (n : ℝ) ^ (1 - ε) - 1 < (sTarget : ℝ) := by
    rw [hsTarget]; exact Nat.sub_one_lt_floor ((n : ℝ) ^ (1 - ε))
  have hstep1 : ((1600 * c0Nat q : Nat) : ℝ) ^ d * (L₀ : ℝ) * (16 : ℝ) ^ d ≤
      (n : ℝ) ^ (3 - 17 * ε + ε / 2) :=
    calc ((1600 * c0Nat q : Nat) : ℝ) ^ d * (L₀ : ℝ) * (16 : ℝ) ^ d
        = (((1600 * c0Nat q : Nat) : ℝ) ^ d * (16 : ℝ) ^ d) * (L₀ : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (3 - 17 * ε) :=
          mul_le_mul hc0_polylog hL₀_le (Nat.cast_nonneg _) (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (3 - 17 * ε + ε / 2) := by rw [← Real.rpow_add hn_pos]; ring_nf
  have hpow_le : (n : ℝ) ^ (3 - 17 * ε + ε / 2) ≤
      (n : ℝ) ^ (2 * (d : ℝ) * ε) * (n : ℝ) ^ (1 - 3 / 2 * ε) :=
    (Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith)).trans_eq (Real.rpow_add hn_pos _ _)
  have hell_d : (n : ℝ) ^ (2 * (d : ℝ) * ε) / (16 : ℝ) ^ d ≤ (ell : ℝ) ^ d := by
    have := pow_le_pow_left₀ (by positivity) hell_gt d
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 * ε)) d, ← Real.rpow_mul hn_pos.le] at this
    simpa [show (2 * ε) * (d : ℝ) = 2 * (d : ℝ) * ε by ring] using this
  have hn12_le_s : (n : ℝ) ^ (1 - 3 / 2 * ε) ≤ (sTarget : ℝ) := by
    have h16_2 : (2 : ℝ) ≤ (16 : ℝ) ^ d := by
      exact_mod_cast (by calc 2 ≤ 16 ^ 1 := by decide
                              _ ≤ 16 ^ d := Nat.pow_le_pow_right (by decide) hd1 : 2 ≤ 16 ^ d)
    have hm2 : 2 * (n : ℝ) ^ (1 - 3 / 2 * ε) ≤ (n : ℝ) ^ (1 - ε) := by
      have := mul_le_mul_of_nonneg_right (h16_2.trans hn_eps_big)
        (Real.rpow_nonneg hn_pos.le (1 - 3 / 2 * ε))
      rw [← Real.rpow_add hn_pos, show ε / 2 + (1 - 3 / 2 * ε) = 1 - ε by ring] at this
      exact this
    have h1_le_n12 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - 3 / 2 * ε) := Real.one_le_rpow hn1_r (by linarith)
    linarith
  have hprod : ((1600 * c0Nat q : Nat) : ℝ) ^ d * (L₀ : ℝ) ≤
      ((n : ℝ) ^ (2 * (d : ℝ) * ε) / (16 : ℝ) ^ d) * (n : ℝ) ^ (1 - 3 / 2 * ε) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (16 : ℝ) ^ d)]
    exact hstep1.trans hpow_le
  exact_mod_cast hprod.trans (mul_le_mul hell_d hn12_le_s (Real.rpow_nonneg hn_pos.le _) (by positivity))

private theorem slack_live_and_budget {d n q ell k sTarget rEps : Nat} {ε : ℝ}
    (hε0 : 0 < ε) (hε17 : ε ≤ 1 / 17) (hd1 : 1 ≤ d) (hn16 : 16 ≤ n)
    (hdε_hi : (d : ℝ) * ε < 1 - 13 / 2 * ε)
    (h2q_le_rpow : (2 ^ q : ℝ) ≤ (n : ℝ) ^ ε)
    (hrpow_lt_2q2 : (n : ℝ) ^ ε ≤ ((2 ^ (q + 2) : Nat) : ℝ))
    (hrEps_1 : 1 ≤ rEps) (hrEps_hi : rEps ≤ 2 ^ (q + 2))
    (hell : ell = 2 ^ (2 * q)) (hk : k = ell ^ 2 * 2 ^ (q + 2))
    (hell4 : 4 ≤ ell) (hsTarget : sTarget = Nat.floor ((n : ℝ) ^ (1 - ε)))
    (hell_lt_sTarget : ell < sTarget) (hk_le_sTarget : k ≤ sTarget)
    (hq_log : q ≤ Nat.log 2 n)
    (h3a : (2 : ℝ) ^ (d + 3) + 4 ≤ (n : ℝ) ^ (ε / 2))
    (h3b : (2 : ℝ) ^ (d + 4) + 4 ≤ (n : ℝ) ^ (11 / 2 * ε))
    (h4 : 64 * (Nat.log 2 n : ℝ) + 512 ≤ (n : ℝ) ^ ε)
    (h5 : 16 ≤ (n : ℝ) ^ (1 - 6 * ε))
    (h6 : 128 * (Nat.log 2 n : ℝ) + 256 ≤ (n : ℝ) ^ (1 - 2 * ε)) :
    (2 * 2 ^ q) ^ (d - 1) * (k * ell) < n ∧
    (2 * 2 ^ q) ^ d * rEps < n ∧ (2 * 2 ^ q) ^ d ≤ n ∧
    sTarget * (2 * Nat.clog 2 (n + 2) + 8) + sTarget +
      ell * (2 * Nat.clog 2 (n + 2) + 8) + ell +
      joffeSeedBits n k q + k + 128 ≤ n / 2 ∧
    2 * rEps + 64 * Nat.clog 2 (n + 2) + 64 ≤ n / 2 ∧
    joffeSeedBits n k q + rEps + 64 * Nat.clog 2 (n + 2) + 64 ≤ k * ell / 2 ∧
    64 * Nat.clog 2 (n + 2) + 64 ≤ ell ∧ rEps ≤ ell := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlive_dm1 : (2 * 2 ^ q) ^ (d - 1) * (k * ell) < n := by
    have hpow1 : (2 * (2 ^ q : ℝ)) ^ (d - 1) ≤
        (2 : ℝ) ^ (d - 1) * (n : ℝ) ^ (ε * ((d - 1 : Nat) : ℝ)) := by
      calc (2 * (2 ^ q : ℝ)) ^ (d - 1)
          ≤ (2 * (n : ℝ) ^ ε) ^ (d - 1) := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = (2 : ℝ) ^ (d - 1) * ((n : ℝ) ^ ε) ^ (d - 1) := mul_pow _ _ _
        _ = (2 : ℝ) ^ (d - 1) * (n : ℝ) ^ (ε * ((d - 1 : Nat) : ℝ)) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ ε) (d - 1), ← Real.rpow_mul hn_pos.le]
    have hkl_eq : (k * ell : ℝ) = 4 * ((2 ^ q : ℝ)) ^ 7 := by
      exact_mod_cast (by
        rw [hk, hell, show 2 ^ (q + 2) = 4 * 2 ^ q by rw [pow_add]; ring, ← pow_mul]; ring :
        k * ell = 4 * (2 ^ q) ^ 7)
    have hkl : (k * ell : ℝ) ≤ 4 * (n : ℝ) ^ (ε * 7) := by
      calc (k * ell : ℝ) = 4 * ((2 ^ q : ℝ)) ^ 7 := hkl_eq
        _ ≤ 4 * ((n : ℝ) ^ ε) ^ 7 := by gcongr
        _ = 4 * (n : ℝ) ^ (ε * 7) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ ε) 7, ← Real.rpow_mul hn_pos.le]; norm_num
    have h2d : (2 : ℝ) ^ (d - 1) * 4 = (2 : ℝ) ^ (d + 1) := by
      rw [show d + 1 = (d - 1) + 2 by omega, pow_add]; norm_num
    have h2_lt : (2 : ℝ) ^ (d + 1) < (n : ℝ) ^ (ε / 2) := by
      have hp : (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (d + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hd1_r : ((d - 1 : Nat) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1]; norm_num
    have hmul := mul_le_mul hpow1 hkl (by positivity) (by positivity)
    have hrhs : (((2 * 2 ^ q) ^ (d - 1) * (k * ell) : Nat) : ℝ) < (n : ℝ) :=
      calc (((2 * 2 ^ q) ^ (d - 1) * (k * ell) : Nat) : ℝ)
          ≤ (2 : ℝ) ^ (d + 1) * (n : ℝ) ^ (ε * ((d - 1 : Nat) : ℝ) + ε * 7) := by
            push_cast
            calc (2 * (2 ^ q : ℝ)) ^ (d - 1) * ((k : ℝ) * (ell : ℝ))
                ≤ ((2 : ℝ) ^ (d - 1) * (n : ℝ) ^ (ε * ((d - 1 : Nat) : ℝ))) *
                    (4 * (n : ℝ) ^ (ε * 7)) := hmul
              _ = ((2 : ℝ) ^ (d - 1) * 4) *
                    ((n : ℝ) ^ (ε * ((d - 1 : Nat) : ℝ)) * (n : ℝ) ^ (ε * 7)) := by ring
              _ = (2 : ℝ) ^ (d + 1) * (n : ℝ) ^ (ε * ((d - 1 : Nat) : ℝ) + ε * 7) := by
                  rw [h2d, ← Real.rpow_add hn_pos]
        _ < (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε * ((d - 1 : Nat) : ℝ) + ε * 7) :=
            mul_lt_mul_of_pos_right h2_lt (Real.rpow_pos_of_pos hn_pos _)
        _ = (n : ℝ) ^ (ε / 2 + (ε * ((d - 1 : Nat) : ℝ) + ε * 7)) := (Real.rpow_add hn_pos _ _).symm
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1_r (by rw [hd1_r]; nlinarith)
        _ = (n : ℝ) := Real.rpow_one _
    exact_mod_cast hrhs
  have hlive_d : (2 * 2 ^ q) ^ d * rEps < n := by
    have hpow1 : (2 * (2 ^ q : ℝ)) ^ d ≤ (2 : ℝ) ^ d * (n : ℝ) ^ (ε * (d : ℝ)) := by
      calc (2 * (2 ^ q : ℝ)) ^ d
          ≤ (2 * (n : ℝ) ^ ε) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
        _ = (2 : ℝ) ^ d * ((n : ℝ) ^ ε) ^ d := mul_pow _ _ _
        _ = (2 : ℝ) ^ d * (n : ℝ) ^ (ε * (d : ℝ)) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ ε) d, ← Real.rpow_mul hn_pos.le]
    have hr_le : (rEps : ℝ) ≤ 4 * (n : ℝ) ^ ε := by
      have h1 : (rEps : ℝ) ≤ (2 ^ (q + 2) : ℝ) := by exact_mod_cast hrEps_hi
      have h2q2 : (2 ^ (q + 2) : ℝ) = 4 * (2 ^ q : ℝ) := by rw [pow_add]; ring
      linarith
    have h2d : (2 : ℝ) ^ d * 4 = (2 : ℝ) ^ (d + 2) := by rw [pow_add]; norm_num
    have h2_lt : (2 : ℝ) ^ (d + 2) < (n : ℝ) ^ (11 / 2 * ε) := by
      have hp : (2 : ℝ) ^ (d + 2) ≤ (2 : ℝ) ^ (d + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hmul := mul_le_mul hpow1 hr_le (by positivity) (by positivity)
    have hrhs : (((2 * 2 ^ q) ^ d * rEps : Nat) : ℝ) < (n : ℝ) :=
      calc (((2 * 2 ^ q) ^ d * rEps : Nat) : ℝ)
          ≤ (2 : ℝ) ^ (d + 2) * (n : ℝ) ^ (ε * (d : ℝ) + ε) := by
            push_cast
            calc (2 * (2 ^ q : ℝ)) ^ d * (rEps : ℝ)
                ≤ ((2 : ℝ) ^ d * (n : ℝ) ^ (ε * (d : ℝ))) * (4 * (n : ℝ) ^ ε) := hmul
              _ = ((2 : ℝ) ^ d * 4) * ((n : ℝ) ^ (ε * (d : ℝ)) * (n : ℝ) ^ ε) := by ring
              _ = (2 : ℝ) ^ (d + 2) * (n : ℝ) ^ (ε * (d : ℝ) + ε) := by rw [h2d, ← Real.rpow_add hn_pos]
        _ < (n : ℝ) ^ (11 / 2 * ε) * (n : ℝ) ^ (ε * (d : ℝ) + ε) :=
            mul_lt_mul_of_pos_right h2_lt (Real.rpow_pos_of_pos hn_pos _)
        _ = (n : ℝ) ^ (11 / 2 * ε + (ε * (d : ℝ) + ε)) := (Real.rpow_add hn_pos _ _).symm
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1_r (by nlinarith)
        _ = (n : ℝ) := Real.rpow_one _
    exact_mod_cast hrhs
  have hclog : Nat.clog 2 (n + 2) ≤ Nat.log 2 n + 2 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have h2 : 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) := by rw [pow_succ']
    omega
  have h512 : (512 : ℝ) ≤ (n : ℝ) ^ ε := by linarith [(Nat.cast_nonneg (Nat.log 2 n) : (0 : ℝ) ≤ _)]
  have h64_2q : 16 * Nat.log 2 n + 128 ≤ 2 ^ q := by
    have hr : (64 * (Nat.log 2 n : ℝ) + 512) ≤ ((2 ^ (q + 2) : Nat) : ℝ) := h4.trans hrpow_lt_2q2
    have hn_nat : 64 * Nat.log 2 n + 512 ≤ 2 ^ (q + 2) := by exact_mod_cast hr
    have hpow : 2 ^ (q + 2) = 4 * 2 ^ q := by rw [pow_add]; ring
    omega
  have hjoffe_le : joffeSeedBits n k q ≤ k * (2 * Nat.log 2 n + 3) := by
    have hj := (joffeSeedLen_bound n k q).1
    rw [max_eq_left (by omega : 2 ≤ n)] at hj
    have hcn : Nat.clog 2 n ≤ Nat.log 2 n + 2 := by
      rw [Nat.clog_le_iff_le_pow (by decide)]
      have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have h2 : 2 ^ (Nat.log 2 n + 2) = 2 * 2 ^ (Nat.log 2 n + 1) := by rw [pow_succ']
      omega
    exact hj.trans (Nat.mul_le_mul_left k (by omega))
  have hpre_A :
      sTarget * (2 * Nat.clog 2 (n + 2) + 8) + sTarget +
        ell * (2 * Nat.clog 2 (n + 2) + 8) + ell +
        joffeSeedBits n k q + k + 128 ≤ n / 2 := by
    have hnat_sum :
        2 * (sTarget * (2 * Nat.clog 2 (n + 2) + 8) + sTarget +
          ell * (2 * Nat.clog 2 (n + 2) + 8) + ell +
          joffeSeedBits n k q + k + 128) ≤ sTarget * (12 * Nat.log 2 n + 60) + 256 := by
      have h1 := Nat.mul_le_mul hell_lt_sTarget.le
        (by omega : 2 * Nat.clog 2 (n + 2) + 8 ≤ 2 * Nat.log 2 n + 12)
      have h2 := Nat.mul_le_mul_left sTarget
        (by omega : 2 * Nat.clog 2 (n + 2) + 8 ≤ 2 * Nat.log 2 n + 12)
      have h3 := hjoffe_le.trans (Nat.mul_le_mul_right _ hk_le_sTarget)
      have hw_id : sTarget * (12 * Nat.log 2 n + 60) =
          2 * (sTarget * (2 * Nat.log 2 n + 12) + sTarget + sTarget * (2 * Nat.log 2 n + 12) +
            sTarget + sTarget * (2 * Nat.log 2 n + 3) + sTarget) := by ring
      omega
    have hs_le : (sTarget : ℝ) ≤ (n : ℝ) ^ (1 - ε) := by
      rw [hsTarget]; exact Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have hn1e : (1 : ℝ) ≤ (n : ℝ) ^ (1 - ε) := Real.one_le_rpow hn1_r (by linarith)
    have hmul_s := mul_le_mul_of_nonneg_right hs_le (by positivity : (0 : ℝ) ≤ 12 * (Nat.log 2 n : ℝ) + 60)
    have hmul_4 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hn_pos.le (1 - ε))
    have hprod : (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ ε = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, show (1 - ε) + ε = 1 by ring, Real.rpow_one]
    have hdist : (n : ℝ) ^ (1 - ε) * (12 * (Nat.log 2 n : ℝ) + 60) + 256 * (n : ℝ) ^ (1 - ε) =
        (n : ℝ) ^ (1 - ε) * (12 * (Nat.log 2 n : ℝ) + 316) := by ring
    have hstep : (n : ℝ) ^ (1 - ε) * (12 * (Nat.log 2 n : ℝ) + 316) ≤
        (n : ℝ) ^ (1 - ε) * (64 * (Nat.log 2 n : ℝ) + 512) :=
      mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg (Nat.log 2 n) : (0 : ℝ) ≤ _)])
        (Real.rpow_nonneg hn_pos.le _)
    have hnat_r : ((2 * (sTarget * (2 * Nat.clog 2 (n + 2) + 8) + sTarget +
        ell * (2 * Nat.clog 2 (n + 2) + 8) + ell + joffeSeedBits n k q + k + 128) : Nat) : ℝ) ≤ (n : ℝ) := by
      have hs := (Nat.cast_le (α := ℝ)).mpr hnat_sum
      push_cast at hs ⊢
      have h256 : (256 : ℝ) ≤ 256 * (n : ℝ) ^ (1 - ε) := by linarith
      calc 2 * ((sTarget : ℝ) * (2 * (Nat.clog 2 (n + 2) : ℝ) + 8) + (sTarget : ℝ) +
              (ell : ℝ) * (2 * (Nat.clog 2 (n + 2) : ℝ) + 8) + (ell : ℝ) +
              (joffeSeedBits n k q : ℝ) + (k : ℝ) + 128)
          ≤ (sTarget : ℝ) * (12 * (Nat.log 2 n : ℝ) + 60) + 256 := hs
        _ ≤ (n : ℝ) ^ (1 - ε) * (12 * (Nat.log 2 n : ℝ) + 60) + 256 * (n : ℝ) ^ (1 - ε) := by
            linarith
        _ = (n : ℝ) ^ (1 - ε) * (12 * (Nat.log 2 n : ℝ) + 316) := hdist
        _ ≤ (n : ℝ) ^ (1 - ε) * (64 * (Nat.log 2 n : ℝ) + 512) := hstep
        _ ≤ (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ ε := hmul_4
        _ = (n : ℝ) := hprod
    have h2le : 2 * (sTarget * (2 * Nat.clog 2 (n + 2) + 8) + sTarget +
        ell * (2 * Nat.clog 2 (n + 2) + 8) + ell + joffeSeedBits n k q + k + 128) ≤ n := by
      exact_mod_cast hnat_r
    omega
  have hpre_B : 2 * rEps + 64 * Nat.clog 2 (n + 2) + 64 ≤ n / 2 := by
    have hr1 : 8 * (rEps : ℝ) ≤ (n : ℝ) := by
      have hre : (rEps : ℝ) ≤ 4 * (n : ℝ) ^ ε := by
        have h1 : (rEps : ℝ) ≤ (2 ^ (q + 2) : ℝ) := by exact_mod_cast hrEps_hi
        have h2q2 : (2 ^ (q + 2) : ℝ) = 4 * (2 ^ q : ℝ) := by rw [pow_add]; ring
        linarith
      have h5e : (2 : ℝ) ≤ (n : ℝ) ^ (5 * ε) := by
        have := Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith : ε ≤ 5 * ε); linarith
      have hm1 := mul_le_mul h5 h5e (by positivity) (Real.rpow_nonneg hn_pos.le _)
      rw [← Real.rpow_add hn_pos, show 1 - 6 * ε + 5 * ε = 1 - ε by ring] at hm1
      have hm2 := mul_le_mul_of_nonneg_right (by linarith : (32 : ℝ) ≤ (n : ℝ) ^ (1 - ε))
        (Real.rpow_nonneg hn_pos.le ε)
      rw [← Real.rpow_add hn_pos, show (1 - ε) + ε = 1 by ring, Real.rpow_one] at hm2; linarith
    have h64 : 4 * (64 * (Nat.clog 2 (n + 2) : ℝ) + 64) ≤ (n : ℝ) := by
      have hcl : (Nat.clog 2 (n + 2) : ℝ) ≤ (Nat.log 2 n : ℝ) + 2 := by exact_mod_cast hclog
      have h2e : (4 : ℝ) ≤ (n : ℝ) ^ (2 * ε) := by
        have := Real.rpow_le_rpow_of_exponent_le hn1_r (by linarith : ε ≤ 2 * ε); linarith
      have hm := mul_le_mul h2e h6 (by positivity) (Real.rpow_nonneg hn_pos.le _)
      rw [← Real.rpow_add hn_pos, show 2 * ε + (1 - 2 * ε) = 1 by ring, Real.rpow_one] at hm
      linarith [(Nat.cast_nonneg (Nat.log 2 n) : (0 : ℝ) ≤ _)]
    have h2le : 2 * (2 * rEps + 64 * Nat.clog 2 (n + 2) + 64) ≤ n := by
      exact_mod_cast (by push_cast; linarith :
        ((2 * (2 * rEps + 64 * Nat.clog 2 (n + 2) + 64) : Nat) : ℝ) ≤ (n : ℝ))
    omega
  have hell_eq : ell = 2 ^ q * 2 ^ q := by rw [hell, two_mul, pow_add]
  have h4q_ell : 4 * 2 ^ q ≤ ell := by rw [hell_eq]; exact Nat.mul_le_mul_right _ (by omega)
  have hpow4 : 2 ^ (q + 2) = 4 * 2 ^ q := by rw [pow_add]; ring
  have hr_ell : rEps ≤ ell := hrEps_hi.trans (hpow4 ▸ h4q_ell)
  have hc_ell : 64 * Nat.clog 2 (n + 2) + 64 ≤ ell := by
    have : 64 * Nat.clog 2 (n + 2) + 64 ≤ 4 * (16 * Nat.log 2 n + 128) := by omega
    exact this.trans ((Nat.mul_le_mul_left 4 h64_2q).trans h4q_ell)
  have hnode_kl : joffeSeedBits n k q + rEps + 64 * Nat.clog 2 (n + 2) + 64 ≤ k * ell / 2 := by
    have hj_kl : 8 * joffeSeedBits n k q ≤ k * ell :=
      (Nat.mul_le_mul_left 8 hjoffe_le).trans (by
        rw [show 8 * (k * (2 * Nat.log 2 n + 3)) = k * (8 * (2 * Nat.log 2 n + 3)) by ring]
        exact Nat.mul_le_mul_left k (by omega : 8 * (2 * Nat.log 2 n + 3) ≤ ell))
    have hk16 : 16 ≤ k := by
      have hm := Nat.mul_le_mul (show 16 ≤ ell ^ 2 by rw [sq]; exact Nat.mul_le_mul hell4 hell4)
        (calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (q + 2) := Nat.pow_le_pow_right (by decide) (by omega))
      rw [← hk] at hm; omega
    have hrest_kl : 8 * (rEps + 64 * Nat.clog 2 (n + 2) + 64) ≤ k * ell :=
      (by omega : 8 * (rEps + 64 * Nat.clog 2 (n + 2) + 64) ≤ 16 * ell).trans
        (Nat.mul_le_mul_right ell hk16)
    omega
  exact ⟨hlive_dm1, hlive_d,
    le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega : 0 < rEps)) hlive_d),
    hpre_A, hpre_B, hnode_kl, hc_ell, hr_ell⟩

private theorem slack_union_bound {n q ell k L₀ sTarget m₁ : Nat} {ε : ℝ}
    (hε0 : 0 < ε) (hn16 : 16 ≤ n) (hell_pos : 0 < ell)
    (hk : k = ell ^ 2 * 2 ^ (q + 2)) (hL₀ : L₀ = Nat.floor ((n : ℝ) ^ (3 - 17 * ε)))
    (hk_le_sTarget : k ≤ sTarget) (hsTarget_lt_n : sTarget < n)
    (hrpow_lt_2q2 : (n : ℝ) ^ ε ≤ (2 ^ (q + 2) : ℝ))
    (hell_gt : (n : ℝ) ^ (2 * ε) / 16 ≤ (ell : ℝ))
    (hm₁_5 : (5 : ℝ) ≤ (m₁ : ℝ) * ε)
    (h7 : 512 * ((max m₁ 1 : Nat) : ℝ) ^ m₁ ≤ (n : ℝ) ^ (1 : ℝ))
    (h8 : (100000 : ℝ) ≤ (n : ℝ) ^ (3 * ε)) :
    ∀ C L_S : Nat, C ≤ 100 * L₀ + k + 1 → L_S ≤ n →
      (C : ℝ) * Real.exp (-26 * ((max 1 (k / ell) / ell : Nat) : ℝ)) +
        (L_S : ℝ) * Real.exp (-((k : ℝ) / (54 * (2 ^ q : ℝ)))) < 1 := by
  intro C L_S hC hLS
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hdiv_ell : k / ell = ell * 2 ^ (q + 2) := by
    rw [hk, sq, mul_assoc, Nat.mul_div_cancel_left _ hell_pos]
  have hdiv_ell2 : max 1 (k / ell) / ell = 2 ^ (q + 2) := by
    have hpos : 1 ≤ ell * 2 ^ (q + 2) := Nat.mul_pos hell_pos (Nat.two_pow_pos _)
    rw [hdiv_ell, max_eq_right hpos, Nat.mul_div_cancel_left _ hell_pos]
  have hexp1_le : -26 * ((max 1 (k / ell) / ell : Nat) : ℝ) ≤ -((n : ℝ) ^ ε) := by
    rw [hdiv_ell2]
    have h2q_nat : (n : ℝ) ^ ε ≤ ((2 ^ (q + 2) : Nat) : ℝ) := by simpa using hrpow_lt_2q2
    linarith [Real.rpow_nonneg hn_pos.le ε]
  have hexp2_le : -((k : ℝ) / (54 * (2 ^ q : ℝ))) ≤ -((n : ℝ) ^ ε) := by
    have hk_div : (k : ℝ) / (54 * (2 ^ q : ℝ)) = 4 * (ell : ℝ) ^ 2 / 54 := by
      have hkeq : (k : ℝ) = 4 * (ell : ℝ) ^ 2 * (2 ^ q : ℝ) := by
        exact_mod_cast (by
          rw [hk, show 2 ^ (q + 2) = 4 * 2 ^ q by rw [pow_add]; ring]; ring : k = 4 * ell ^ 2 * 2 ^ q)
      rw [hkeq]; field_simp [show (2 ^ q : ℝ) ≠ 0 by positivity]
    have hell_sq : (n : ℝ) ^ (4 * ε) / 256 ≤ (ell : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hell_gt 2
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 * ε)) 2, ← Real.rpow_mul hn_pos.le] at hsq
      norm_num at hsq; simpa [show (2 * ε) * 2 = 4 * ε by ring] using hsq
    have h100k : 100000 * (n : ℝ) ^ ε ≤ (n : ℝ) ^ (4 * ε) := by
      have h4e : (n : ℝ) ^ (4 * ε) = (n : ℝ) ^ (3 * ε) * (n : ℝ) ^ ε := by
        rw [← Real.rpow_add hn_pos]; ring_nf
      rw [h4e]; exact mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hn_pos.le ε)
    have hge : (n : ℝ) ^ ε ≤ 4 * (ell : ℝ) ^ 2 / 54 := by linarith [Real.rpow_nonneg hn_pos.le ε]
    linarith
  have hexp_bound : Real.exp (-((n : ℝ) ^ ε)) ≤ 1 / (512 * (n : ℝ) ^ 4) := by
    have he := exp_ge_div_pow (Real.rpow_nonneg hn_pos.le ε) m₁
    have hdiv_pow : ((n : ℝ) ^ ε / (max m₁ 1 : Nat)) ^ m₁ =
        (n : ℝ) ^ ((m₁ : ℝ) * ε) / ((max m₁ 1 : Nat) : ℝ) ^ m₁ := by
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ε) m₁, ← Real.rpow_mul hn_pos.le]; ring_nf
    have hn5_le : (n : ℝ) ^ 5 ≤ (n : ℝ) ^ ((m₁ : ℝ) * ε) := by
      rw [← Real.rpow_natCast n 5]
      exact Real.rpow_le_rpow_of_exponent_le hn1_r (by simpa using hm₁_5)
    rw [Real.rpow_one] at h7
    have hcExp_pos : (0 : ℝ) < ((max m₁ 1 : Nat) : ℝ) ^ m₁ := by positivity
    have hmul_le : 512 * (n : ℝ) ^ 4 * ((max m₁ 1 : Nat) : ℝ) ^ m₁ ≤ (n : ℝ) ^ 5 :=
      calc 512 * (n : ℝ) ^ 4 * ((max m₁ 1 : Nat) : ℝ) ^ m₁
          = (n : ℝ) ^ 4 * (512 * ((max m₁ 1 : Nat) : ℝ) ^ m₁) := by ring
        _ ≤ (n : ℝ) ^ 4 * (n : ℝ) := mul_le_mul_of_nonneg_left h7 (pow_nonneg hn_pos.le 4)
        _ = (n : ℝ) ^ 5 := by ring
    have hexp_ge : 512 * (n : ℝ) ^ 4 ≤ Real.exp ((n : ℝ) ^ ε) := by
      have hdiv : 512 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 / ((max m₁ 1 : Nat) : ℝ) ^ m₁ :=
        (le_div_iff₀ hcExp_pos).mpr hmul_le
      have hnum : (n : ℝ) ^ 5 / ((max m₁ 1 : Nat) : ℝ) ^ m₁ ≤
          (n : ℝ) ^ ((m₁ : ℝ) * ε) / ((max m₁ 1 : Nat) : ℝ) ^ m₁ :=
        div_le_div_of_nonneg_right hn5_le hcExp_pos.le
      linarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) hexp_ge
  have hL₀_n3 : (L₀ : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hL₀_r : (L₀ : ℝ) ≤ (n : ℝ) ^ (3 - 17 * ε) := by rw [hL₀]; exact Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have h3e : (n : ℝ) ^ (3 - 17 * ε) ≤ (n : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast n 3]
      exact Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num; linarith)
    exact hL₀_r.trans h3e
  have hk_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_sTarget.trans hsTarget_lt_n.le
  have hC_bound : (C : ℝ) ≤ 102 * (n : ℝ) ^ 3 := by
    have hCr : (C : ℝ) ≤ 100 * (L₀ : ℝ) + (k : ℝ) + 1 := by exact_mod_cast hC
    have := le_self_pow₀ hn1_r (by decide : 3 ≠ 0)
    have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1_r
    linarith
  have hLS_bound : (L_S : ℝ) ≤ (n : ℝ) ^ 3 :=
    (Nat.cast_le (α := ℝ)).mpr hLS |>.trans (le_self_pow₀ hn1_r (by decide : 3 ≠ 0))
  have hterm1 : (C : ℝ) * Real.exp (-26 * ((max 1 (k / ell) / ell : Nat) : ℝ)) ≤
      (102 * (n : ℝ) ^ 3) / (512 * (n : ℝ) ^ 4) :=
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp1_le) (Nat.cast_nonneg C)).trans
      (mul_le_mul hC_bound hexp_bound (Real.exp_pos _).le (by positivity))).trans_eq (by ring)
  have hterm2 : (L_S : ℝ) * Real.exp (-((k : ℝ) / (54 * (2 ^ q : ℝ)))) ≤
      ((n : ℝ) ^ 3) / (512 * (n : ℝ) ^ 4) :=
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp2_le) (Nat.cast_nonneg L_S)).trans
      (mul_le_mul hLS_bound hexp_bound (Real.exp_pos _).le (by positivity))).trans_eq (by ring)
  have hlt_one : (102 * (n : ℝ) ^ 3) / (512 * (n : ℝ) ^ 4) + ((n : ℝ) ^ 3) / (512 * (n : ℝ) ^ 4) < 1 := by
    rw [show (n : ℝ) ^ 4 = (n : ℝ) * (n : ℝ) ^ 3 by ring]
    field_simp [ne_of_gt hn_pos]; linarith
  linarith

private theorem slack_thresholds {ε : ℝ} (hε0 : 0 < ε) (hε17 : ε ≤ 1 / 17) :
    ∃ N₀ d m₁ : Nat, 16 ≤ N₀ ∧ 10 ≤ d ∧
      1 - 15 / 2 * ε ≤ (d : ℝ) * ε ∧ (d : ℝ) * ε < 1 - 13 / 2 * ε ∧ (5 : ℝ) ≤ (m₁ : ℝ) * ε ∧
      ∀ n : Nat, N₀ ≤ n →
        1 ≤ Nat.floor (ε * (Nat.log 2 n : ℝ)) ∧
        (((1600 * 10 ^ 10 : ℝ) ^ d) * (16 : ℝ) ^ d * (2 : ℝ) ^ (2 * d)) *
            (Nat.log 2 n : ℝ) ^ (2 * d) +
            (((1600 * 10 ^ 10 : ℝ) ^ d) * (16 : ℝ) ^ d * (4 : ℝ) ^ (2 * d) + 1) ≤
              (n : ℝ) ^ (ε / 2) ∧
        (2 : ℝ) ^ (d + 3) + 4 ≤ (n : ℝ) ^ (ε / 2) ∧
        (2 : ℝ) ^ (d + 4) + 4 ≤ (n : ℝ) ^ (11 / 2 * ε) ∧
        64 * (Nat.log 2 n : ℝ) + 512 ≤ (n : ℝ) ^ ε ∧
        16 ≤ (n : ℝ) ^ (1 - 6 * ε) ∧
        128 * (Nat.log 2 n : ℝ) + 256 ≤ (n : ℝ) ^ (1 - 2 * ε) ∧
        512 * ((max m₁ 1 : Nat) : ℝ) ^ m₁ ≤ (n : ℝ) ^ (1 : ℝ) ∧
        (100000 : ℝ) ≤ (n : ℝ) ^ (3 * ε) := by
  let d : Nat := Nat.ceil (1 / ε - 15 / 2)
  have hinv17 : (17 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hd_lo_r : 1 / ε - 15 / 2 ≤ (d : ℝ) := Nat.le_ceil _
  have hd_ge10 : 10 ≤ d := by
    have h95 : (9 : ℝ) < (d : ℝ) := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast h95)
  have hsub_nn : 0 ≤ 1 / ε - 15 / 2 := by linarith
  have hd_hi_r : (d : ℝ) < 1 / ε - 13 / 2 := by have := Nat.ceil_lt_add_one hsub_nn; linarith
  have hdε_lo : 1 - 15 / 2 * ε ≤ (d : ℝ) * ε := by
    have := mul_le_mul_of_nonneg_right hd_lo_r hε0.le; rwa [sub_mul, one_div_mul_cancel hε0.ne'] at this
  have hdε_hi : (d : ℝ) * ε < 1 - 13 / 2 * ε := by
    have := mul_lt_mul_of_pos_right hd_hi_r hε0; rwa [sub_mul, one_div_mul_cancel hε0.ne'] at this
  have hN1_ex : ∃ N₁ : Nat, 16 ≤ N₁ ∧ ∀ n : Nat, N₁ ≤ n → 1 ≤ Nat.floor (ε * (Nat.log 2 n : ℝ)) := by
    let t := Nat.ceil (1 / ε) + 2
    refine ⟨max 16 (2 ^ t), le_max_left _ _, fun n hn => ?_⟩
    have hlog_ge : t ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by decide) (by omega : n ≠ 0)).mpr (le_trans (le_max_right _ _) hn)
    have ht_ge : 1 / ε ≤ (t : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / ε) ≤ t))
    have hr1 : 1 ≤ ε * (t : ℝ) := by
      have := mul_le_mul_of_nonneg_left ht_ge hε0.le; rwa [mul_one_div_cancel hε0.ne'] at this
    exact Nat.le_floor (by simpa using hr1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hlog_ge) hε0.le))
  obtain ⟨N₁, hN1_16, hN1⟩ := hN1_ex
  obtain ⟨N₂, _, hN2⟩ := exists_nat_polylog_le_rpow (ε / 2)
    (((1600 * 10 ^ 10 : ℝ) ^ d) * (16 : ℝ) ^ d * (2 : ℝ) ^ (2 * d))
    (((1600 * 10 ^ 10 : ℝ) ^ d) * (16 : ℝ) ^ d * (4 : ℝ) ^ (2 * d) + 1) (2 * d)
    (by linarith) (by positivity)
  obtain ⟨N₃a, _, hN3a⟩ := exists_nat_le_rpow (ε / 2) ((2 : ℝ) ^ (d + 3) + 4) (by linarith)
  obtain ⟨N₃b, _, hN3b⟩ := exists_nat_le_rpow (11 / 2 * ε) ((2 : ℝ) ^ (d + 4) + 4) (by linarith)
  obtain ⟨N₄, _, hN4⟩ := exists_nat_polylog_le_rpow ε 64 512 1 hε0 (by norm_num)
  obtain ⟨N₅, _, hN5⟩ := exists_nat_le_rpow (1 - 6 * ε) 16 (by linarith)
  obtain ⟨N₆, _, hN6⟩ := exists_nat_polylog_le_rpow (1 - 2 * ε) 128 256 1 (by linarith) (by norm_num)
  let m₁ : Nat := Nat.ceil (5 / ε) + 1
  have hm₁_5 : (5 : ℝ) ≤ (m₁ : ℝ) * ε := by
    have h1 : 5 / ε ≤ (m₁ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 := mul_le_mul_of_nonneg_right h1 hε0.le; rwa [div_mul_cancel₀ _ hε0.ne'] at h2
  obtain ⟨N₇, _, hN7⟩ := exists_nat_le_rpow (1 : ℝ) (512 * ((max m₁ 1 : Nat) : ℝ) ^ m₁) (by norm_num)
  obtain ⟨N₈, _, hN8⟩ := exists_nat_le_rpow (3 * ε) 100000 (by linarith)
  let N₀ : Nat := max N₁ (max N₂ (max N₃a (max N₃b (max N₄ (max N₅ (max N₆ (max N₇ N₈)))))))
  refine ⟨N₀, d, m₁, le_trans hN1_16 (le_max_left _ _), hd_ge10, hdε_lo, hdε_hi, hm₁_5, fun n hn => ?_⟩
  have hmax : ∀ {a b c : Nat}, max a b ≤ c → a ≤ c ∧ b ≤ c := fun h =>
    ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩
  have ⟨hn1, hn28⟩ := hmax hn; have ⟨hn2, hn38⟩ := hmax hn28
  have ⟨hn3a, hn3b8⟩ := hmax hn38; have ⟨hn3b, hn48⟩ := hmax hn3b8
  have ⟨hn4, hn58⟩ := hmax hn48; have ⟨hn5, hn68⟩ := hmax hn58
  have ⟨hn6, hn78⟩ := hmax hn68; have ⟨hn7, hn8⟩ := hmax hn78
  exact ⟨hN1 n hn1, hN2 n hn2, hN3a n hn3a, hN3b n hn3b, by simpa using hN4 n hn4,
    hN5 n hn5, by simpa using hN6 n hn6, hN7 n hn7, hN8 n hn8⟩

private theorem slack_core_bounds {n q ell k sTarget rEps : Nat} {ε : ℝ}
    (hε0 : 0 < ε) (hε17 : ε ≤ 1 / 17) (hn16 : 16 ≤ n)
    (hq : q = Nat.floor (ε * (Nat.log 2 n : ℝ)))
    (hell : ell = 2 ^ (2 * q)) (hk : k = ell ^ 2 * 2 ^ (q + 2))
    (hsTarget : sTarget = Nat.floor ((n : ℝ) ^ (1 - ε)))
    (hrEps : rEps = Nat.ceil ((n : ℝ) ^ ε))
    (hq1 : 1 ≤ q)
    (h4 : 64 * (Nat.log 2 n : ℝ) + 512 ≤ (n : ℝ) ^ ε)
    (h5 : 16 ≤ (n : ℝ) ^ (1 - 6 * ε)) :
    4 ≤ ell ∧ 2 ≤ k ∧ ell ≤ k ∧ ((1 : ℝ) / 2 ^ q) ^ 2 * (ell : ℝ) ≤ 1 ∧
    (2 ^ q : ℝ) ≤ (n : ℝ) ^ ε ∧ (n : ℝ) ^ ε ≤ ((2 ^ (q + 2) : Nat) : ℝ) ∧
    (n : ℝ) ^ (2 * ε) / 16 ≤ (ell : ℝ) ∧ (q : ℝ) ≤ (Nat.log 2 n : ℝ) ∧
    1 ≤ rEps ∧ rEps ≤ 2 ^ (q + 2) ∧ sTarget < n ∧ ell < sTarget ∧ k ≤ sTarget := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hell4 : 4 ≤ ell := by
    rw [hell]; calc 4 = 2 ^ (2 * 1) := by decide
      _ ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by decide) (by omega)
  have hell_lt_k : ell < k := by
    have h2 : 2 ^ 1 ≤ 2 ^ (q + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hell2_le : ell ≤ ell ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left ell (by omega)
    have hm := Nat.mul_le_mul hell2_le h2
    rw [← hk] at hm
    omega
  have hk2 : 2 ≤ k := by omega
  have hpell : ((1 : ℝ) / 2 ^ q) ^ 2 * (ell : ℝ) ≤ 1 := by
    have hpow : (ell : ℝ) = (2 ^ q : ℝ) ^ 2 := by
      exact_mod_cast (by rw [hell, mul_comm 2 q, pow_mul] : ell = (2 ^ q) ^ 2)
    rw [hpow, div_pow, one_pow, div_mul_cancel₀ _ (by positivity)]
  have h2q_le_rpow : (2 ^ q : ℝ) ≤ (n : ℝ) ^ ε := by
    have hq_le : (q : ℝ) ≤ ε * (Nat.log 2 n : ℝ) := by rw [hq]; exact Nat.floor_le (by positivity)
    have h2l : (2 : ℝ) ^ (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    calc (2 ^ q : ℝ) = (2 : ℝ) ^ (q : ℝ) := (Real.rpow_natCast 2 q).symm
      _ ≤ (2 : ℝ) ^ (ε * (Nat.log 2 n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_le
      _ = ((2 : ℝ) ^ (Nat.log 2 n : ℝ)) ^ ε := by rw [← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h2l hε0.le
  have hrpow_lt_2q2 : (n : ℝ) ^ ε ≤ ((2 ^ (q + 2) : Nat) : ℝ) := by
    have hlt_pow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hq_gt : ε * (Nat.log 2 n : ℝ) < (q : ℝ) + 1 := by rw [hq]; exact Nat.lt_floor_add_one _
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ ((Nat.log 2 n : ℝ) + 1) := by
      have := (Nat.cast_le (α := ℝ)).mpr hlt_pow.le
      rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one] at this
    have h1 := Real.rpow_le_rpow hn_pos.le hn_le hε0.le
    rw [← Real.rpow_mul (by norm_num), add_mul, one_mul, mul_comm (Nat.log 2 n : ℝ) ε,
      add_comm, Real.rpow_add (by norm_num)] at h1
    have h3 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : ε ≤ 1)
    have h4p := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq_gt.le
    have h2eq : ((2 ^ (q + 2) : Nat) : ℝ) = 2 * (2 : ℝ) ^ ((q : ℝ) + 1) := by
      push_cast; rw [← Real.rpow_natCast 2 (q + 2)]; push_cast
      rw [show (q : ℝ) + 2 = 1 + ((q : ℝ) + 1) by ring,
        Real.rpow_add (by norm_num), Real.rpow_one]
    calc (n : ℝ) ^ ε ≤ (2 : ℝ) ^ ε * (2 : ℝ) ^ (ε * (Nat.log 2 n : ℝ)) := h1
      _ ≤ 2 * (2 : ℝ) ^ ((q : ℝ) + 1) := by
          simpa using mul_le_mul h3 h4p (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      _ = ((2 ^ (q + 2) : Nat) : ℝ) := h2eq.symm
  have hell_gt : (n : ℝ) ^ (2 * ε) / 16 ≤ (ell : ℝ) := by
    have h4d : (n : ℝ) ^ ε / 4 ≤ (2 ^ q : ℝ) := by
      have h2q2 : ((2 ^ (q + 2) : Nat) : ℝ) = 4 * (2 ^ q : ℝ) := by push_cast; rw [pow_add]; ring
      linarith [hrpow_lt_2q2]
    have hsq := pow_le_pow_left₀ (by positivity) h4d 2
    have h1 : ((n : ℝ) ^ ε / 4) ^ 2 = (n : ℝ) ^ (2 * ε) / 16 := by
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ε) 2, ← Real.rpow_mul hn_pos.le]; norm_num; ring_nf
    have h2 : ((2 ^ q : ℝ)) ^ 2 = (ell : ℝ) := by
      exact_mod_cast (by rw [hell, mul_comm 2 q, pow_mul] : (2 ^ q) ^ 2 = ell)
    linarith
  have hq_log_r : (q : ℝ) ≤ (Nat.log 2 n : ℝ) := by
    have : (q : ℝ) ≤ ε * (Nat.log 2 n : ℝ) := by rw [hq]; exact Nat.floor_le (by positivity)
    nlinarith [(Nat.cast_nonneg (Nat.log 2 n) : (0 : ℝ) ≤ _)]
  have hrEps_1 : 1 ≤ rEps := by rw [hrEps]; exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos ε)
  have hrEps_hi : rEps ≤ 2 ^ (q + 2) := by rw [hrEps]; exact Nat.ceil_le.mpr hrpow_lt_2q2
  have h512 : (512 : ℝ) ≤ (n : ℝ) ^ ε := by linarith [(Nat.cast_nonneg (Nat.log 2 n) : (0 : ℝ) ≤ _)]
  have hsTarget_lt_n : sTarget < n := by
    have hs_le : (sTarget : ℝ) ≤ (n : ℝ) ^ (1 - ε) := by
      rw [hsTarget]; exact Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
    have h8 := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ (n : ℝ) ^ ε)
      (Real.rpow_nonneg hn_pos.le (1 - ε))
    rw [← Real.rpow_add hn_pos, show ε + (1 - ε) = 1 by ring, Real.rpow_one] at h8
    exact_mod_cast (by linarith : (sTarget : ℝ) < (n : ℝ))
  have hk_le_sTarget : k ≤ sTarget := by
    have hkeq : (k : ℝ) = 4 * ((2 ^ q : ℝ)) ^ 5 := by
      exact_mod_cast (by
        rw [hk, hell, show 2 ^ (q + 2) = 4 * 2 ^ q by rw [pow_add]; ring, ← pow_mul]; ring :
        k = 4 * (2 ^ q) ^ 5)
    have hkr : (k : ℝ) ≤ 4 * (n : ℝ) ^ (5 * ε) := by
      calc (k : ℝ) = 4 * ((2 ^ q : ℝ)) ^ 5 := hkeq
        _ ≤ 4 * ((n : ℝ) ^ ε) ^ 5 := by gcongr
        _ = 4 * (n : ℝ) ^ (5 * ε) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ ε) 5, ← Real.rpow_mul hn_pos.le]; ring_nf
    have h1_n5 : (1 : ℝ) ≤ (n : ℝ) ^ (5 * ε) := Real.one_le_rpow hn1_r (by positivity)
    have hmul := mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hn_pos.le (5 * ε))
    rw [← Real.rpow_add hn_pos, show 1 - 6 * ε + 5 * ε = 1 - ε by ring] at hmul
    have hs_gt : (n : ℝ) ^ (1 - ε) - 1 < (sTarget : ℝ) := by
      rw [hsTarget]; exact Nat.sub_one_lt_floor ((n : ℝ) ^ (1 - ε))
    exact Nat.le_of_lt (by exact_mod_cast (by linarith : (k : ℝ) < (sTarget : ℝ)))
  exact ⟨hell4, hk2, hell_lt_k.le, hpell, h2q_le_rpow, hrpow_lt_2q2, hell_gt, hq_log_r,
    hrEps_1, hrEps_hi, hsTarget_lt_n, lt_of_lt_of_le hell_lt_k hk_le_sTarget, hk_le_sTarget⟩

/-- **Asymptotic Parameter Slack (`tal15_parameter_slack`):**
For every `0 < ε ≤ 1 / 17`, taking recursion depth `d := Nat.ceil (1 / ε - 15 / 2)` (`≥ 10`),
for all sufficiently large `n ≥ N₀`, the dyadic parameters `q = ⌊ε log₂ n⌋`, `ell = 2^(2q)`,
`k = ell^2 * 2^(q+2)`, `sTarget = ⌊n^(1-ε)⌋`, `L₀ = ⌊n^(3-17ε)⌋`, `rEps = ⌈n^ε⌉` satisfy all
pure-`Nat` depth-`d` shrinkage, live-variable, precomputation-budget, and Lemma 4.1 union-bound
inequalities needed by `Algorithm 6` (`Theorem 4.2`). -/
theorem tal15_parameter_slack {ε : ℝ} (hε0 : 0 < ε) (hε17 : ε ≤ 1 / 17) :
    ∃ N₀ d : Nat, 16 ≤ N₀ ∧ 10 ≤ d ∧ ∀ n : Nat, N₀ ≤ n →
      ∃ q ell k sTarget L₀ rEps : Nat,
        1 ≤ q ∧ 4 ≤ ell ∧ 2 ≤ k ∧ ell ≤ k ∧
        ell = 2 ^ (2 * q) ∧ k = ell ^ 2 * 2 ^ (q + 2) ∧
        ((1 : ℝ) / 2 ^ q) ^ 2 * (ell : ℝ) ≤ 1 ∧
        (∀ L_F : Nat, (L_F : ℝ) ≤ (n : ℝ) ^ (3 - 17 * ε) → L_F ≤ L₀) ∧
        (n : ℝ) ^ ε ≤ (rEps : ℝ) ∧ 1 ≤ rEps ∧ rEps ≤ 2 ^ (q + 2) ∧
        1600 * c0Nat q ≤ ell ∧
        (1600 * c0Nat q) ^ d * L₀ ≤ ell ^ d * sTarget ∧
        sTarget < n ∧ ell < sTarget ∧ k ≤ sTarget ∧
        (2 * 2 ^ q) ^ (d - 1) * (k * ell) < n ∧
        (2 * 2 ^ q) ^ d * rEps < n ∧
        (2 * 2 ^ q) ^ d ≤ n ∧
        sTarget * (2 * Nat.clog 2 (n + 2) + 8) + sTarget +
          ell * (2 * Nat.clog 2 (n + 2) + 8) + ell +
          joffeSeedBits n k q + k + 128 ≤ n / 2 ∧
        2 * rEps + 64 * Nat.clog 2 (n + 2) + 64 ≤ n / 2 ∧
        joffeSeedBits n k q + rEps + 64 * Nat.clog 2 (n + 2) + 64 ≤ k * ell / 2 ∧
        64 * Nat.clog 2 (n + 2) + 64 ≤ ell ∧ rEps ≤ ell ∧
        ∀ C L_S : Nat, C ≤ 100 * L₀ + k + 1 → L_S ≤ n →
          (C : ℝ) * Real.exp (-26 * ((max 1 (k / ell) / ell : Nat) : ℝ)) +
            (L_S : ℝ) * Real.exp (-((k : ℝ) / (54 * (2 ^ q : ℝ)))) < 1 := by
  obtain ⟨N₀, d, m₁, hN0_16, hd10, hdε_lo, hdε_hi, hm₁_5, hthresh⟩ :=
    slack_thresholds hε0 hε17
  refine ⟨N₀, d, hN0_16, hd10, fun n hn => ?_⟩
  obtain ⟨hq1, h2, h3a, h3b, h4, h5, h6, h7, h8⟩ := hthresh n hn
  have hn16 : 16 ≤ n := le_trans hN0_16 hn
  let q : Nat := Nat.floor (ε * (Nat.log 2 n : ℝ))
  let ell : Nat := 2 ^ (2 * q)
  let k : Nat := ell ^ 2 * 2 ^ (q + 2)
  let sTarget : Nat := Nat.floor ((n : ℝ) ^ (1 - ε))
  let L₀ : Nat := Nat.floor ((n : ℝ) ^ (3 - 17 * ε))
  let rEps : Nat := Nat.ceil ((n : ℝ) ^ ε)
  refine ⟨q, ell, k, sTarget, L₀, rEps, ?_⟩
  obtain ⟨hell4, hk2, hellk, hpell, h2q_le_rpow, hrpow_lt_2q2, hell_gt, hq_log_r,
    hrEps_1, hrEps_hi, hsTarget_lt_n, hell_lt_sTarget, hk_le_sTarget⟩ :=
    slack_core_bounds hε0 hε17 hn16 rfl rfl rfl rfl rfl hq1 h4 h5
  obtain ⟨h1600, hshrink_d⟩ := slack_shrink_d hε0 hε17 (by omega) (by omega)
    hdε_lo hell_gt hq_log_r h2 rfl rfl
  obtain ⟨hlive_dm1, hlive_d, hlive_d_base, hpre_A, hpre_B, hnode_kl, hc_ell, hr_ell⟩ :=
    slack_live_and_budget hε0 hε17 (by omega) hn16 hdε_hi h2q_le_rpow hrpow_lt_2q2 hrEps_1
      hrEps_hi rfl rfl hell4 rfl hell_lt_sTarget hk_le_sTarget (by exact_mod_cast hq_log_r) h3a h3b
      h4 h5 h6
  have hunion := slack_union_bound hε0 hn16 (by omega) rfl rfl hk_le_sTarget hsTarget_lt_n
    (by simpa using hrpow_lt_2q2) hell_gt hm₁_5 h7 h8
  exact ⟨hq1, hell4, hk2, hellk, rfl, rfl, hpell, fun _ hLF => Nat.le_floor hLF,
    Nat.le_ceil _, hrEps_1, hrEps_hi, h1600, hshrink_d, hsTarget_lt_n, hell_lt_sTarget,
    hk_le_sTarget, hlive_dm1, hlive_d, hlive_d_base, hpre_A, hpre_B, hnode_kl, hc_ell, hr_ell,
    hunion⟩

end FindGoodPartition

end PNP.Tal15ColoringPartitionCore
