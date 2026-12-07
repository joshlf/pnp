/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RossmanThresholdGraphPatternCore
import PNP.MonotoneKWAndRazborovBarrier
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Rossman Quasi-Sunflowers, Closure Approximators, & Monotone Circuit Gate-by-Gate Bounds

This module formalizes the core combinatorial and approximation machinery of Benjamin Rossman's
average-case monotone circuit lower bound for `k`-Clique on Erdős–Rényi random graphs
(*FOCS 2010*, `doi:10.1109/focs.2010.26`; *SIAM J. Comput.* **43**(1):256–279, 2014,
`doi:10.1137/110839059`):

1. **Rossman's Quasi-Sunflower Lemma & Quantitative Contrast with Erdős–Rado (Section 1):**
   Defines `(p, γ)`-quasi-sunflowers (`IsQuasiSunflower`), threshold weight `thresholdWeight p F`,
   and core link weight `linkWeight p F B`. Proves `rossman_quasi_sunflower_lemma`: any finite
   family `F` of edge sets of size `≤ w` with `thresholdWeight p F > (2 ^ (w + 2) * γ) ^ w`
   (`γ ≥ 1`) contains a proper core `B ⊂ A ∈ F` whose link subfamily is a `(p, γ)`-quasi-sunflower,
   proved via maximum-cardinality core extraction and Janson's extended inequality
   (`PNP.RossmanThresholdGraphPatternCore.janson_extended`). Explicitly contrasts this
   `p⁻¹`-independent `polylog(n)` threshold against classical Erdős–Rado sunflowers
   (`PNP.MonotoneKWAndRazborovBarrier.sunflowerThreshold`), whose `p`-weighted threshold blows up
   polynomially in `p⁻¹ = n^{2/(k-1)}`.

2. **Rossman's Closure Operator `cl(f)` & Minterm Cardinality Bounds (Section 2):**
   Defines monotone graph functions `IsMonoGraphFn`, minterms `IsMinterm`, and Rossman closed
   functions `IsClosedFn n k p γ f` (Section 6 of Rossman 2014). Constructs the exact finite
   iterative closure `closureFn n k p γ f`, proving the full closure-operator laws (`le_closureFn`,
   `closureFn_mono`, `closureFn_idem`, `isClosedFn_closureFn`, `isClosedFn_and`), Rossman's
   Lemma 6.6 one-sided error bound (`closureFn_error_le`: `Pr[cl(f)(G) ∧ ¬f(G)] ≤ |P_SM| e^{-γ}`)
   and small-or-medium minterm preservation (`closureFn_minterms_smallOrMedium`), and Rossman's
   Lemma 6.9 minterm-weight bound (`closed_minterm_weight_le`: every closed `B` has at most
   `(2 ^ (e + 2) * γ) ^ e * p ^ (-e)` small-or-medium minterms of edge size `e`).

3. **Small-Pattern Trimming & Monotone Circuit Gate-by-Gate Approximation (Section 3):**
   Defines small-pattern trimming `smallTrim n k B` and constructs the gate-by-gate approximator
   `(B_i, tilde_i)` for every `MonotoneCircuit (n * n)` (`approxWire`, `approxGate`,
   `evalApproxGates`, `approxCircuit`). Proves per-gate false-positive bounds over `G(n, q)`
   (`≤ |P_SM| e^{-γ}`), per-gate medium-minterm false-negative bounds over uniform `k`-cliques
   `K ~ kSubsets n k` (`≤ M₁(k, c₀) · γ^{C(k,2)} · n^{-(k+1)/4}`), the final approximator dichotomy
   (`tilde_out(∅) = true` vs. `tilde_out(∅) = false` with `Pr_K[tilde_out(K)] ≤ M₁ γ^{C(k,2)} n^{-4/3}`),
   and the master circuit approximation theorem `rossman_circuit_approx_master`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RossmanQuasiSunflowersAndBoundedApprox

open scoped BigOperators
open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation
open PNP.MonotoneKWAndRazborovBarrier
open PNP.RossmanThresholdGraphPatternCore

/-! ## Section 1: Rossman's Quasi-Sunflower Lemma & Erdős–Rado Comparison -/

/-- A family `F` of edge sets is a `(p, γ)`-quasi-sunflower with core `core` if every `A ∈ F`
contains `core` and a random graph `G ~ G(n, p)` avoids all petals `A \ core` with probability
at most `exp (-γ)`. -/
def IsQuasiSunflower {n : Nat} (p γ : ℝ) (F : Finset (Finset (UndirEdge n)))
    (core : Finset (UndirEdge n)) : Prop :=
  (∀ A ∈ F, core ⊆ A) ∧
    erProb n p (fun G => ∀ A ∈ F, ¬ containsEdges (A \ core) G) ≤ Real.exp (-γ)

/-- Threshold weight `μ_p(F) = ∑_{A ∈ F} p ^ |A|` of a family of edge sets `F`. -/
def thresholdWeight {n : Nat} (p : ℝ) (F : Finset (Finset (UndirEdge n))) : ℝ :=
  ∑ A ∈ F, p ^ A.card

/-- Core link weight `μ_p(F, B) = ∑_{A ∈ F, B ⊆ A} p ^ |A \ B|` above a core edge set `B`. -/
def linkWeight {n : Nat} (p : ℝ) (F : Finset (Finset (UndirEdge n)))
    (B : Finset (UndirEdge n)) : ℝ :=
  ∑ A ∈ F.filter (fun A => B ⊆ A), p ^ (A \ B).card

/-- Link weight above the empty core equals `thresholdWeight`. -/
theorem linkWeight_empty {n : Nat} (p : ℝ) (F : Finset (Finset (UndirEdge n))) :
    linkWeight p F ∅ = thresholdWeight p F := by
  unfold linkWeight thresholdWeight
  have hflt : F.filter (fun A => (∅ : Finset (UndirEdge n)) ⊆ A) = F := by
    ext A; simp
  rw [hflt]
  refine Finset.sum_congr rfl fun A _ => by simp

/-- **Rossman's Quasi-Sunflower Lemma (2010/2014):**
For any `0 < p ≤ 1`, `1 ≤ γ`, edge-size bound `w`, and `R = 2 ^ (w + 2) * γ`, if a finite family
`F` of edge sets each of size `≤ w` has threshold weight `∑_{A ∈ F} p ^ |A| > R ^ w`, then there
exists a core `B` strictly contained in some `A ∈ F` (`B ⊂ A`, hence `B.card < w`) such that
the link subfamily `F.filter (B ⊆ ·)` is a `(p, γ)`-quasi-sunflower with core `B`. -/
theorem rossman_quasi_sunflower_lemma {n w : Nat} {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hγ : 1 ≤ γ)
    (F : Finset (Finset (UndirEdge n)))
    (hw : ∀ A ∈ F, A.card ≤ w)
    (hheavy : (2 ^ (w + 2) * γ) ^ w < thresholdWeight p F) :
    ∃ B : Finset (UndirEdge n),
      (∃ A ∈ F, B ⊂ A) ∧ IsQuasiSunflower p γ (F.filter fun A => B ⊆ A) B := by
  classical
  let R : ℝ := 2 ^ (w + 2) * γ
  have hR_ge1 : (1 : ℝ) ≤ R := by
    dsimp only [R]
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (w + 2) := one_le_pow₀ (by norm_num)
    nlinarith
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  -- Candidate cores: subsets of members of `F` with `linkWeight p F B > R ^ (w - B.card)`.
  let allSubs : Finset (Finset (UndirEdge n)) := F.biUnion Finset.powerset
  let cands : Finset (Finset (UndirEdge n)) :=
    allSubs.filter fun B => R ^ (w - B.card) < linkWeight p F B
  have hFne : F.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    have h0 : thresholdWeight p (∅ : Finset (Finset (UndirEdge n))) = 0 := by
      simp [thresholdWeight]
    have hpos : 0 ≤ R ^ w := pow_nonneg (le_of_lt hR_pos) w
    linarith
  have hempty_mem : (∅ : Finset (UndirEdge n)) ∈ cands := by
    obtain ⟨A₀, hA₀⟩ := hFne
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨A₀, hA₀, Finset.mem_powerset.mpr (Finset.empty_subset A₀)⟩
    · simp only [Finset.card_empty, Nat.sub_zero, linkWeight_empty]
      exact hheavy
  -- Pick a maximum-cardinality candidate core `B`.
  obtain ⟨B, hBcands, hBmax⟩ := finset_exists_max_card cands ⟨∅, hempty_mem⟩
  have hBsub : B ∈ allSubs := (Finset.mem_filter.mp hBcands).1
  have hBheavy : R ^ (w - B.card) < linkWeight p F B := (Finset.mem_filter.mp hBcands).2
  have hBw_le : B.card ≤ w := by
    obtain ⟨A₀, hA₀, hBA₀⟩ := Finset.mem_biUnion.mp hBsub
    exact le_trans (Finset.card_le_card (Finset.mem_powerset.mp hBA₀)) (hw A₀ hA₀)
  let S : Finset (Finset (UndirEdge n)) := F.filter fun A => B ⊆ A
  -- Show `∃ A ∈ F, B ⊂ A` (if every `A ∈ S` equaled `B`, `linkWeight ≤ 1 ≤ R^(w - |B|)`).
  have hstrict : ∃ A ∈ F, B ⊂ A := by
    by_contra hno
    push Not at hno
    have hSsub : S ⊆ {B} := by
      intro A hA
      have hAf := Finset.mem_filter.mp hA
      have hnotss : ¬ (B ⊂ A) := hno A hAf.1
      have heq : A = B := by
        by_contra hne
        exact hnotss (Finset.ssubset_iff_subset_ne.mpr ⟨hAf.2, fun h => hne h.symm⟩)
      exact Finset.mem_singleton.mpr heq
    have hlw_le1 : linkWeight p F B ≤ 1 := by
      unfold linkWeight
      calc ∑ A ∈ S, p ^ (A \ B).card
          ≤ ∑ A ∈ ({B} : Finset (Finset (UndirEdge n))), p ^ (A \ B).card :=
            Finset.sum_le_sum_of_subset_of_nonneg hSsub
              (fun _ _ _ => pow_nonneg (le_of_lt hp0) _)
        _ = 1 := by simp
    have hRle : 1 ≤ R ^ (w - B.card) := one_le_pow₀ hR_ge1
    linarith
  have hBcard_lt : B.card < w := by
    obtain ⟨A, hAF, hBA⟩ := hstrict
    exact lt_of_lt_of_le (Finset.card_lt_card hBA) (hw A hAF)
  refine ⟨B, hstrict, fun A hA => (Finset.mem_filter.mp hA).2, ?_⟩
  -- Case split: if `B ∈ S`, then `B \ B = ∅` is always contained in `G`, so avoidance prob = 0.
  by_cases hBinS : B ∈ S
  · have hzero : erProb n p (fun G => ∀ A ∈ S, ¬ containsEdges (A \ B) G) = 0 := by
      trans erProb n p (fun _ => False)
      · unfold erProb bernoulliProb
        refine Finset.sum_congr rfl fun G _ => ?_
        have hfalse : ¬ (∀ A ∈ S, ¬ containsEdges (A \ B) G) := by
          intro h
          apply h B hBinS
          simp [containsEdges]
        split_ifs <;> simp_all
      · exact bernoulliProb_false p
    rw [hzero]
    exact le_of_lt (Real.exp_pos _)
  -- Main case: `B ∉ S`, so `A ↦ A \ B` is injective on `S` and produces nonempty petals in `L`.
  let L : Finset (Finset (UndirEdge n)) := S.image fun A => A \ B
  let w' : Nat := w - B.card
  have hw'_pos : 1 ≤ w' := by omega
  have hL_card : ∀ P ∈ L, P.card ≤ w' := by
    intro P hP
    obtain ⟨A, hAS, rfl⟩ := Finset.mem_image.mp hP
    have hAf := Finset.mem_filter.mp hAS
    rw [Finset.card_sdiff_of_subset hAf.2]
    have hAw := hw A hAf.1
    omega
  have hL_disj : ∀ P ∈ L, Disjoint B P := by
    intro P hP
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hP
    exact Finset.disjoint_sdiff
  -- `μ(L) = linkWeight p F B > R ^ w'`.
  have hμ_eq : (∑ P ∈ L, p ^ P.card) = linkWeight p F B := by
    unfold linkWeight
    refine Finset.sum_bij (fun P _ => B ∪ P) ?_ ?_ ?_ ?_
    · intro P hP
      obtain ⟨A, hAS, rfl⟩ := Finset.mem_image.mp hP
      have hBA := (Finset.mem_filter.mp hAS).2
      rwa [Finset.union_sdiff_of_subset hBA]
    · intro P₁ hP₁ P₂ hP₂ heq
      have hd1 := hL_disj P₁ hP₁
      have hd2 := hL_disj P₂ hP₂
      have h1 : (B ∪ P₁) \ B = P₁ := Finset.union_sdiff_cancel_left hd1
      have h2 : (B ∪ P₂) \ B = P₂ := Finset.union_sdiff_cancel_left hd2
      rw [← h1, ← h2, heq]
    · intro A hAS
      refine ⟨A \ B, Finset.mem_image.mpr ⟨A, hAS, rfl⟩,
        Finset.union_sdiff_of_subset (Finset.mem_filter.mp hAS).2⟩
    · intro P hP
      rw [Finset.union_sdiff_cancel_left (hL_disj P hP)]
  -- For every nonempty `C` disjoint from `B`, `∑_{Q ∈ L, C ⊆ Q} p ^ |Q \ C| ≤ R ^ (w' - 1)`.
  have hlink_ub : ∀ C : Finset (UndirEdge n), C.Nonempty → Disjoint B C →
      (∑ Q ∈ L.filter (fun Q => C ⊆ Q), p ^ (Q \ C).card) ≤ R ^ (w' - 1) := by
    intro C hCne hBCdisj
    by_cases hflne : (L.filter fun Q => C ⊆ Q).Nonempty
    · obtain ⟨Q₀, hQ₀⟩ := hflne
      have hQ₀L := (Finset.mem_filter.mp hQ₀).1
      have hCQ₀ := (Finset.mem_filter.mp hQ₀).2
      obtain ⟨A₀, hA₀S, rfl⟩ := Finset.mem_image.mp hQ₀L
      have hA₀F := (Finset.mem_filter.mp hA₀S).1
      have hBA₀ := (Finset.mem_filter.mp hA₀S).2
      have hBCsub : B ∪ C ⊆ A₀ := Finset.union_subset hBA₀ (Finset.Subset.trans hCQ₀ Finset.sdiff_subset)
      have hBCmem : B ∪ C ∈ allSubs :=
        Finset.mem_biUnion.mpr ⟨A₀, hA₀F, Finset.mem_powerset.mpr hBCsub⟩
      have hBCcard : (B ∪ C).card = B.card + C.card := Finset.card_union_of_disjoint hBCdisj
      have hBCgt : B.card < (B ∪ C).card := by
        have hCpos : 0 < C.card := Finset.card_pos.mpr hCne
        omega
      -- By maximality of `B`, `B ∪ C ∉ cands`, so `linkWeight p F (B ∪ C) ≤ R ^ (w - |B ∪ C|)`.
      have hnotcand : B ∪ C ∉ cands := by
        intro hmem
        have hle := hBmax (B ∪ C) hmem
        omega
      have hlw_le : linkWeight p F (B ∪ C) ≤ R ^ (w - (B ∪ C).card) := by
        by_contra hgt
        push Not at hgt
        exact hnotcand (Finset.mem_filter.mpr ⟨hBCmem, hgt⟩)
      have hsum_eq : (∑ Q ∈ L.filter (fun Q => C ⊆ Q), p ^ (Q \ C).card) =
          linkWeight p F (B ∪ C) := by
        unfold linkWeight
        refine Finset.sum_bij (fun Q _ => B ∪ Q) ?_ ?_ ?_ ?_
        · intro Q hQ
          have hQf := Finset.mem_filter.mp hQ
          obtain ⟨A, hAS, rfl⟩ := Finset.mem_image.mp hQf.1
          have hAf := Finset.mem_filter.mp hAS
          rw [Finset.union_sdiff_of_subset hAf.2]
          exact Finset.mem_filter.mpr ⟨hAf.1,
            Finset.union_subset hAf.2 (Finset.Subset.trans hQf.2 Finset.sdiff_subset)⟩
        · intro Q₁ hQ₁ Q₂ hQ₂ heq
          have hd1 := hL_disj Q₁ (Finset.mem_filter.mp hQ₁).1
          have hd2 := hL_disj Q₂ (Finset.mem_filter.mp hQ₂).1
          rw [← Finset.union_sdiff_cancel_left hd1, ← Finset.union_sdiff_cancel_left hd2, heq]
        · intro A hA
          have hAf := Finset.mem_filter.mp hA
          have hBA : B ⊆ A := Finset.Subset.trans Finset.subset_union_left hAf.2
          have hCA : C ⊆ A := Finset.Subset.trans Finset.subset_union_right hAf.2
          have hCsub : C ⊆ A \ B := by
            intro x hx
            exact Finset.mem_sdiff.mpr ⟨hCA hx, Finset.disjoint_right.mp hBCdisj hx⟩
          refine ⟨A \ B, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨A, Finset.mem_filter.mpr ⟨hAf.1, hBA⟩, rfl⟩, hCsub⟩,
            Finset.union_sdiff_of_subset hBA⟩
        · intro Q hQ
          have hd := hL_disj Q (Finset.mem_filter.mp hQ).1
          have hsdiff : (B ∪ Q) \ (B ∪ C) = Q \ C := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hxB | hxQ, hnot⟩
              · exact False.elim (hnot (Or.inl hxB))
              · exact ⟨hxQ, fun hxC => hnot (Or.inr hxC)⟩
            · rintro ⟨hxQ, hxC⟩
              exact ⟨Or.inr hxQ, fun h => h.elim (Finset.disjoint_right.mp hd hxQ) hxC⟩
          rw [hsdiff]
      have hexp_le : w - (B ∪ C).card ≤ w' - 1 := by
        have hCpos : 1 ≤ C.card := Finset.card_pos.mpr hCne
        omega
      calc ∑ Q ∈ L.filter (fun Q => C ⊆ Q), p ^ (Q \ C).card
          = linkWeight p F (B ∪ C) := hsum_eq
        _ ≤ R ^ (w - (B ∪ C).card) := hlw_le
        _ ≤ R ^ (w' - 1) := pow_le_pow_right₀ hR_ge1 hexp_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hflne
      rw [hflne, Finset.sum_empty]
      exact pow_nonneg (le_of_lt hR_pos) _
  -- Upper-bound `Δoff(L) ≤ 2 ^ w' * R ^ (w' - 1) * μ(L)` via `C = P ∩ Q`.
  let μL := ∑ P ∈ L, p ^ P.card
  let ΔL := ∑ P ∈ L, ∑ Q ∈ L.filter (fun Q => Q ≠ P ∧ (P ∩ Q).Nonempty), p ^ (P ∪ Q).card
  have hΔ_le : ΔL ≤ (2 : ℝ) ^ w' * R ^ (w' - 1) * μL := by
    dsimp only [ΔL, μL]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    -- Split `Q` by `C = P ∩ Q ∈ P.powerset.filter Nonempty`.
    let nonemptySubs := P.powerset.filter Finset.Nonempty
    have hinner1 : (∑ Q ∈ L.filter (fun Q => Q ≠ P ∧ (P ∩ Q).Nonempty), p ^ (P ∪ Q).card) ≤
        ∑ C ∈ nonemptySubs, ∑ Q ∈ L.filter (fun Q => C ⊆ Q), p ^ P.card * p ^ (Q \ C).card := by
      have hmaps : ∀ Q ∈ L.filter (fun Q => Q ≠ P ∧ (P ∩ Q).Nonempty),
          P ∩ Q ∈ nonemptySubs := by
        intro Q hQ
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,
          (Finset.mem_filter.mp hQ).2.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun C hC => ?_
      have hsub : ((L.filter (fun Q => Q ≠ P ∧ (P ∩ Q).Nonempty)).filter (fun Q => P ∩ Q = C)) ⊆
          L.filter (fun Q => C ⊆ Q) := by
        intro Q hQ
        have h1 := Finset.mem_filter.mp hQ
        have h2 := Finset.mem_filter.mp h1.1
        refine Finset.mem_filter.mpr ⟨h2.1, ?_⟩
        rw [← h1.2]
        exact Finset.inter_subset_right
      calc ∑ Q ∈ (L.filter (fun Q => Q ≠ P ∧ (P ∩ Q).Nonempty)).filter (fun Q => P ∩ Q = C),
              p ^ (P ∪ Q).card
          = ∑ Q ∈ (L.filter (fun Q => Q ≠ P ∧ (P ∩ Q).Nonempty)).filter (fun Q => P ∩ Q = C),
              p ^ P.card * p ^ (Q \ C).card := by
            refine Finset.sum_congr rfl fun Q hQ => ?_
            have hPQ : P ∩ Q = C := (Finset.mem_filter.mp hQ).2
            rw [← pow_add]
            congr 1
            have hcard1 := Finset.card_union_add_card_inter P Q
            have hcard2 := Finset.card_sdiff_add_card_inter Q P
            rw [Finset.inter_comm] at hcard2
            have hsdiff_eq : Q \ C = Q \ P := by
              rw [← hPQ]; ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
            rw [hsdiff_eq]; omega
        _ ≤ ∑ Q ∈ L.filter (fun Q => C ⊆ Q), p ^ P.card * p ^ (Q \ C).card :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => mul_nonneg (pow_nonneg (le_of_lt hp0) _) (pow_nonneg (le_of_lt hp0) _))
    have hinner2 : (∑ C ∈ nonemptySubs, ∑ Q ∈ L.filter (fun Q => C ⊆ Q), p ^ P.card * p ^ (Q \ C).card) ≤
        (2 : ℝ) ^ w' * R ^ (w' - 1) * p ^ P.card := by
      have hfactor : ∀ C ∈ nonemptySubs,
          (∑ Q ∈ L.filter (fun Q => C ⊆ Q), p ^ P.card * p ^ (Q \ C).card) ≤
            p ^ P.card * R ^ (w' - 1) := by
        intro C hC
        rw [← Finset.mul_sum]
        have hCf := Finset.mem_filter.mp hC
        have hCP : C ⊆ P := Finset.mem_powerset.mp hCf.1
        have hBC : Disjoint B C := Finset.disjoint_of_subset_right hCP (hL_disj P hP)
        exact mul_le_mul_of_nonneg_left (hlink_ub C hCf.2 hBC) (pow_nonneg (le_of_lt hp0) _)
      calc ∑ C ∈ nonemptySubs, ∑ Q ∈ L.filter (fun Q => C ⊆ Q), p ^ P.card * p ^ (Q \ C).card
          ≤ ∑ _C ∈ nonemptySubs, (p ^ P.card * R ^ (w' - 1)) := Finset.sum_le_sum hfactor
        _ = (nonemptySubs.card : ℝ) * (p ^ P.card * R ^ (w' - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ w') * (p ^ P.card * R ^ (w' - 1)) := by
            have hcard_le : nonemptySubs.card ≤ 2 ^ w' := by
              calc nonemptySubs.card
                  ≤ P.powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
                _ = 2 ^ P.card := Finset.card_powerset P
                _ ≤ 2 ^ w' := Nat.pow_le_pow_right (by norm_num) (hL_card P hP)
            have hcardR : (nonemptySubs.card : ℝ) ≤ (2 : ℝ) ^ w' := by exact_mod_cast hcard_le
            exact mul_le_mul_of_nonneg_right hcardR
              (mul_nonneg (pow_nonneg (le_of_lt hp0) _) (pow_nonneg (le_of_lt hR_pos) _))
        _ = (2 : ℝ) ^ w' * R ^ (w' - 1) * p ^ P.card := by ring
    exact le_trans hinner1 hinner2
  -- Apply Janson's extended inequality to `L`!
  have hprob_eq : erProb n p (fun G => ∀ A ∈ S, ¬ containsEdges (A \ B) G) =
      bernoulliProb p (fun G => ∀ P ∈ L, ¬ ∀ e ∈ P, G e = true) := by
    unfold erProb
    congr 1; funext G
    refine propext ⟨?_, ?_⟩
    · intro h P hP
      obtain ⟨A, hAS, rfl⟩ := Finset.mem_image.mp hP
      exact h A hAS
    · intro h A hAS
      exact h (A \ B) (Finset.mem_image.mpr ⟨A, hAS, rfl⟩)
  rw [hprob_eq]
  refine le_trans (janson_extended (le_of_lt hp0) hp1 L) (Real.exp_le_exp.mpr ?_)
  -- Show `γ ≤ μL ^ 2 / (2 * (μL + ΔL))`.
  have hμ_gt : R ^ w' < μL := by dsimp only [μL]; rw [hμ_eq]; exact hBheavy
  have hμ_pos : 0 < μL := lt_of_le_of_lt (pow_nonneg (le_of_lt hR_pos) _) hμ_gt
  have hΔ_nonneg : 0 ≤ ΔL :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (le_of_lt hp0) _
  have hden_pos : 0 < 2 * (μL + ΔL) := by linarith
  have hγ_le : γ ≤ μL ^ 2 / (2 * (μL + ΔL)) := by
    rw [le_div_iff₀ hden_pos]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ w' * R ^ (w' - 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (one_le_pow₀ hR_ge1)
    have hμ_add_Δ : μL + ΔL ≤ 2 * ((2 : ℝ) ^ w' * R ^ (w' - 1)) * μL := by nlinarith
    have hRpow : R ^ w' = R * R ^ (w' - 1) := by
      have heq : w' = (w' - 1) + 1 := by omega
      conv_lhs => rw [heq, pow_succ, mul_comm]
    have h2w_le : (2 : ℝ) ^ w' ≤ (2 : ℝ) ^ w :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le w B.card)
    have h4γ : 4 * (2 : ℝ) ^ w' * γ ≤ R := by
      dsimp only [R]
      have hpow2 : (2 : ℝ) ^ (w + 2) = 4 * (2 : ℝ) ^ w := by rw [pow_add]; norm_num; ring
      rw [hpow2]
      nlinarith
    have h4γ_mul : 4 * ((2 : ℝ) ^ w' * R ^ (w' - 1)) * γ ≤ R ^ w' := by
      rw [hRpow]
      have hnonneg : 0 ≤ R ^ (w' - 1) := pow_nonneg (le_of_lt hR_pos) _
      nlinarith
    nlinarith
  linarith

/-- Explicit quantitative contrast with classical Erdős–Rado sunflowers
(`PNP.MonotoneKWAndRazborovBarrier.sunflowerThreshold`):
achieving avoidance error `≤ exp (-γ)` via `r` disjoint petals of size `e` requires `p ^ e * r ≥ γ`
(i.e. `r ≥ γ * p ^ (-e)`), forcing classical Erdős–Rado threshold weight
`p ^ e * (e! * (r - 1) ^ e)` to grow polynomially in `p⁻¹` (`≥ ((r - 1) / p ^ (e - 1))`), whereas
Rossman's quasi-sunflower weight threshold `(2 ^ (e + 2) * γ) ^ e` is independent of `p⁻¹`. -/
theorem classical_sunflower_vs_quasi_sunflower_contrast {e r : Nat} {p γ : ℝ}
    (he : 2 ≤ e) (hr : 2 ≤ r) (hp0 : 0 < p) (hγ : 1 ≤ γ)
    (hr_req : γ ≤ p ^ e * (r : ℝ)) :
    (γ / 2) ^ e * (p⁻¹) ^ (e * (e - 1)) ≤
      p ^ e * (sunflowerThreshold e r : ℝ) := by
  unfold sunflowerThreshold
  have hr1 : (r : ℝ) / 2 ≤ ((r - 1 : Nat) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hγ_div : γ / 2 * (p ^ e)⁻¹ ≤ ((r - 1 : Nat) : ℝ) := by
    have hp_pos : 0 < p ^ e := pow_pos hp0 e
    have hr_lb : γ * (p ^ e)⁻¹ ≤ (r : ℝ) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hp_pos]; linarith
    linarith
  have hfact : (1 : ℝ) ≤ (e.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos e
  have hpow : (γ / 2 * (p ^ e)⁻¹) ^ e ≤ (((r - 1 : Nat) : ℝ)) ^ e :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (inv_nonneg.mpr (pow_nonneg (le_of_lt hp0) _)))
      hγ_div e
  have hrew : p ^ e * ((γ / 2 * (p ^ e)⁻¹) ^ e) = (γ / 2) ^ e * (p⁻¹) ^ (e * (e - 1)) := by
    rw [mul_pow, ← inv_pow, ← pow_mul]
    have he_eq : e * e = e + e * (e - 1) := by
      have : e = 1 + (e - 1) := by omega
      calc e * e = e * (1 + (e - 1)) := by rw [← this]
        _ = e + e * (e - 1) := by ring
    rw [he_eq, pow_add]
    have hpe_ne : p ^ e ≠ 0 := ne_of_gt (pow_pos hp0 e)
    rw [inv_pow, inv_pow, mul_comm (p ^ e), mul_assoc]
    have hcancel : (p ^ e)⁻¹ * p ^ e = 1 := inv_mul_cancel₀ hpe_ne
    have hcancel2 : (p ^ e) * ((p ^ e)⁻¹ * ((p ^ (e * (e - 1)))⁻¹)) = (p ^ (e * (e - 1)))⁻¹ := by
      rw [← mul_assoc, mul_inv_cancel₀ hpe_ne, one_mul]
    have hlhs : (γ / 2) ^ e * ((p ^ e)⁻¹ * (p ^ (e * (e - 1)))⁻¹) * p ^ e =
        (γ / 2) ^ e * (p ^ (e * (e - 1)))⁻¹ := by
      calc (γ / 2) ^ e * ((p ^ e)⁻¹ * (p ^ (e * (e - 1)))⁻¹) * p ^ e
          = (γ / 2) ^ e * ((p ^ e * (p ^ e)⁻¹) * (p ^ (e * (e - 1)))⁻¹) := by ring
        _ = (γ / 2) ^ e * (p ^ (e * (e - 1)))⁻¹ := by rw [mul_inv_cancel₀ hpe_ne, one_mul]
    simpa [inv_pow, mul_comm, mul_left_comm, mul_assoc] using hlhs
  rw [← hrew, Nat.cast_mul, Nat.cast_pow]
  have hp_nonneg : 0 ≤ p ^ e := pow_nonneg (le_of_lt hp0) e
  have hstep1 : p ^ e * ((γ / 2 * (p ^ e)⁻¹) ^ e) ≤ p ^ e * (((r - 1 : Nat) : ℝ) ^ e) :=
    mul_le_mul_of_nonneg_left hpow hp_nonneg
  have hstep2 : p ^ e * (((r - 1 : Nat) : ℝ) ^ e) ≤
      p ^ e * ((e.factorial : ℝ) * (((r - 1 : Nat) : ℝ) ^ e)) := by
    refine mul_le_mul_of_nonneg_left ?_ hp_nonneg
    nlinarith [pow_nonneg (Nat.cast_nonneg (r - 1) : (0 : ℝ) ≤ ((r - 1 : Nat) : ℝ)) e]
  exact le_trans hstep1 hstep2

/-! ## Section 2: Rossman's Closure Operator `cl(f)` & Minterm Bounds (Section 6 of Rossman 2014) -/

/-- Membership characterization for `smallOrMediumPatterns n k` without unfolding `Finset.univ`. -/
theorem mem_smallOrMediumPatterns {n k : Nat} {H : Finset (UndirEdge n)} :
    H ∈ smallOrMediumPatterns n k ↔ IsSmallOrMedium k H := by
  classical
  simp [smallOrMediumPatterns]

/-- A Boolean function on `UGraph n` is monotone if adding edges preserves `true`. -/
def IsMonoGraphFn {n : Nat} (f : UGraph n → Bool) : Prop :=
  ∀ G₁ G₂ : UGraph n, graphLe G₁ G₂ → f G₁ = true → f G₂ = true

/-- An edge set `H` is a minterm of `f` if `f(H) = true` and every strict subset `H' ⊂ H` has
`f(H') = false`. -/
def IsMinterm {n : Nat} (f : UGraph n → Bool) (H : Finset (UndirEdge n)) : Prop :=
  f (edgesToGraph H) = true ∧ ∀ H' : Finset (UndirEdge n), H' ⊂ H → f (edgesToGraph H') = false

/-- Every accepting graph `G` (`f G = true`) contains a minterm `H ⊆ graphEdges G` of `f`. -/
theorem exists_minterm_subset {n : Nat} (f : UGraph n → Bool) {G : UGraph n}
    (hG : f G = true) : ∃ H : Finset (UndirEdge n), H ⊆ graphEdges G ∧ IsMinterm f H := by
  classical
  suffices ∀ m : Nat, ∀ H : Finset (UndirEdge n), H.card ≤ m →
      f (edgesToGraph H) = true → ∃ M : Finset (UndirEdge n), M ⊆ H ∧ IsMinterm f M by
    have h0 : f (edgesToGraph (graphEdges G)) = true := by simpa using hG
    exact this (graphEdges G).card (graphEdges G) (le_refl _) h0
  intro m
  induction m with
  | zero =>
      intro H hcard hH
      have hHe : H = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hHe
      refine ⟨∅, Finset.Subset.refl _, hH, fun H' hss => ?_⟩
      exact False.elim (Finset.not_ssubset_empty H' hss)
  | succ m ih =>
      intro H hcard hH
      by_cases hmin : ∀ H' : Finset (UndirEdge n), H' ⊂ H → f (edgesToGraph H') = false
      · exact ⟨H, Finset.Subset.refl _, hH, hmin⟩
      · push Not at hmin
        obtain ⟨H', hss, hH'⟩ := hmin
        have hH't : f (edgesToGraph H') = true := Bool.eq_true_of_not_eq_false hH'
        have hcard' : H'.card ≤ m := by
          have := Finset.card_lt_card hss; omega
        obtain ⟨M, hMH', hMmin⟩ := ih H' hcard' hH't
        exact ⟨M, Finset.Subset.trans hMH' hss.1, hMmin⟩

/-- Rossman's closedness condition (Definition 6.2 of Rossman 2014):
`f` is closed if for every small-or-medium pattern `H`, `Pr[f(G ∪ H) = true] ≥ 1 - exp(-γ)`
implies `f(H) = true`. -/
def IsClosedFn (n k : Nat) (p γ : ℝ) (f : UGraph n → Bool) : Prop :=
  ∀ H : Finset (UndirEdge n), IsSmallOrMedium k H →
    1 - Real.exp (-γ) ≤ erProb n p (fun G => f (graphUnion G (edgesToGraph H)) = true) →
    f (edgesToGraph H) = true

/-- Constant `true` is closed. -/
theorem isClosedFn_true (n k : Nat) (p γ : ℝ) :
    IsClosedFn n k p γ (fun _ => true) :=
  fun _ _ _ => rfl

/-- Constant `false` is closed whenever `0 ≤ p ≤ 1` (since `0 < 1 - exp(-γ)` for `γ > 0`). -/
theorem isClosedFn_false (n k : Nat) {p γ : ℝ} (hγ : 0 < γ) :
    IsClosedFn n k p γ (fun _ => false) := by
  intro H _ hprob
  exfalso
  have hzero : erProb n p (fun _ : UGraph n => false = true) = 0 := by
    trans erProb n p (fun _ => False)
    · unfold erProb bernoulliProb; refine Finset.sum_congr rfl fun _ _ => by simp
    · exact bernoulliProb_false p
  rw [hzero] at hprob
  have hexp : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- Conjunction (pointwise `&&`) of two closed functions is closed! -/
theorem isClosedFn_and {n k : Nat} {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f₁ f₂ : UGraph n → Bool}
    (h1 : IsClosedFn n k p γ f₁) (h2 : IsClosedFn n k p γ f₂) :
    IsClosedFn n k p γ (fun G => f₁ G && f₂ G) := by
  intro H hSM hprob
  have hp1' : 1 - Real.exp (-γ) ≤
      erProb n p (fun G => f₁ (graphUnion G (edgesToGraph H)) = true) :=
    le_trans hprob (bernoulliProb_mono hp0 hp1 fun G hG => (Bool.and_eq_true _ _).mp hG |>.1)
  have hp2' : 1 - Real.exp (-γ) ≤
      erProb n p (fun G => f₂ (graphUnion G (edgesToGraph H)) = true) :=
    le_trans hprob (bernoulliProb_mono hp0 hp1 fun G hG => (Bool.and_eq_true _ _).mp hG |>.2)
  rw [Bool.and_eq_true]
  exact ⟨h1 H hSM hp1', h2 H hSM hp2'⟩

/-- Single edge indicator `fun G => G e` is closed whenever `p + exp(-γ) < 1`. -/
theorem isClosedFn_edge {n k : Nat} {p γ : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (hgap : p + Real.exp (-γ) < 1) (e : UndirEdge n) :
    IsClosedFn n k p γ (fun G => G e) := by
  intro H _ hprob
  by_cases he : e ∈ H
  · simp [edgesToGraph, he]
  · exfalso
    have hEq : erProb n p (fun G => graphUnion G (edgesToGraph H) e = true) = p := by
      have h1 : (fun G : UGraph n => graphUnion G (edgesToGraph H) e = true) =
          (fun G : UGraph n => containsEdges ({e} : Finset (UndirEdge n)) G) := by
        funext G
        simp [graphUnion, edgesToGraph, he, containsEdges]
      rw [h1, erProb_containsEdges, Finset.card_singleton, pow_one]
    rw [hEq] at hprob
    linarith

/-- One step of the finite iterative closure operator: if there exists a small-or-medium pattern
`H` with `f(H) = false` and `Pr[f(G ∪ H) = true] ≥ 1 - exp(-γ)`, add `I_H` to `f`. -/
noncomputable def closureStep (n k : Nat) (p γ : ℝ) (f : UGraph n → Bool) : UGraph n → Bool := by
  classical
  let viol := (smallOrMediumPatterns n k).filter fun H =>
    f (edgesToGraph H) = false ∧
      1 - Real.exp (-γ) ≤ erProb n p (fun G => f (graphUnion G (edgesToGraph H)) = true)
  exact if h : viol.Nonempty then
    let H := Classical.choose h
    fun G => f G || decide (containsEdges H G)
  else f

/-- Iterate `closureStep` `t` times. -/
noncomputable def closureIter (n k : Nat) (p γ : ℝ) : Nat → (UGraph n → Bool) → (UGraph n → Bool)
  | 0, f => f
  | t + 1, f => closureIter n k p γ t (closureStep n k p γ f)

/-- Rossman's closure operator `cl(f)` (Definition 6.3 of Rossman 2014), realized constructively
via `(smallOrMediumPatterns n k).card` iterations of `closureStep`. -/
noncomputable def closureFn (n k : Nat) (p γ : ℝ) (f : UGraph n → Bool) : UGraph n → Bool :=
  closureIter n k p γ (smallOrMediumPatterns n k).card f

/-- Number of small-or-medium patterns currently rejected by `f`. -/
noncomputable def unclosedCount (n k : Nat) (f : UGraph n → Bool) : Nat := by
  classical
  exact ((smallOrMediumPatterns n k).filter fun H => f (edgesToGraph H) = false).card

private theorem closureStep_increasing {n k : Nat} {p γ : ℝ} (f : UGraph n → Bool) (G : UGraph n)
    (hf : f G = true) : closureStep n k p γ f G = true := by
  classical
  unfold closureStep
  dsimp only
  split_ifs
  · simp [hf]
  · exact hf

private theorem closureStep_mono_fn {n k : Nat} {p γ : ℝ} {f : UGraph n → Bool}
    (hm : IsMonoGraphFn f) : IsMonoGraphFn (closureStep n k p γ f) := by
  classical
  intro G₁ G₂ hle h1
  unfold closureStep at h1 ⊢
  dsimp only at h1 ⊢
  split_ifs at h1 ⊢
  · rw [Bool.or_eq_true] at h1 ⊢
    rcases h1 with hf1 | hH1
    · exact Or.inl (hm G₁ G₂ hle hf1)
    · rw [decide_eq_true_eq] at hH1 ⊢
      exact Or.inr fun e he => hle e (hH1 e he)
  · exact hm G₁ G₂ hle h1

private theorem closureStep_le_of_closed {n k : Nat} {p γ : ℝ} {f g : UGraph n → Bool}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hgm : IsMonoGraphFn g) (hgc : IsClosedFn n k p γ g)
    (hfg : ∀ G, f G = true → g G = true) :
    ∀ G, closureStep n k p γ f G = true → g G = true := by
  classical
  intro G h1
  unfold closureStep at h1
  dsimp only at h1
  split_ifs at h1 with hne
  · rw [Bool.or_eq_true] at h1
    rcases h1 with hfG | hHG
    · exact hfg G hfG
    · let H := Classical.choose hne
      have hHspec := Classical.choose_spec hne
      have hHsm : IsSmallOrMedium k H := (Finset.mem_filter.mp (Finset.mem_filter.mp hHspec).1).2
      have hHprob : 1 - Real.exp (-γ) ≤
          erProb n p (fun G' => f (graphUnion G' (edgesToGraph H)) = true) :=
        (Finset.mem_filter.mp hHspec).2.2
      have hgprob : 1 - Real.exp (-γ) ≤
          erProb n p (fun G' => g (graphUnion G' (edgesToGraph H)) = true) :=
        le_trans hHprob (bernoulliProb_mono hp0 hp1 fun G' hG' => hfg _ hG')
      have hgH : g (edgesToGraph H) = true := hgc H hHsm hgprob
      have hle : graphLe (edgesToGraph H) G :=
        (graphLe_edgesToGraph_iff H G).mpr (of_decide_eq_true hHG)
      exact hgm (edgesToGraph H) G hle hgH
  · exact hfg G h1

private theorem closureStep_error_le {n k : Nat} {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : UGraph n → Bool) :
    erProb n p (fun G => closureStep n k p γ f G = true ∧ f G = false) ≤ Real.exp (-γ) := by
  classical
  unfold closureStep
  dsimp only
  split_ifs with hne
  · let H := Classical.choose hne
    have hHspec := Classical.choose_spec hne
    have hHprob : 1 - Real.exp (-γ) ≤
        erProb n p (fun G => f (graphUnion G (edgesToGraph H)) = true) :=
      (Finset.mem_filter.mp hHspec).2.2
    have hsub : ∀ G, ((f G || decide (containsEdges H G)) = true ∧ f G = false) →
        containsEdges H G ∧ f G = false := by
      intro G ⟨hor, hf⟩
      rw [hf, Bool.false_or, decide_eq_true_eq] at hor
      exact ⟨hor, hf⟩
    calc erProb n p (fun G => (f G || decide (containsEdges H G)) = true ∧ f G = false)
        ≤ erProb n p (fun G => containsEdges H G ∧ f G = false) :=
          bernoulliProb_mono hp0 hp1 hsub
      _ = p ^ H.card * erProb n p (fun G => f (graphUnion G (edgesToGraph H)) = false) :=
          erProb_cond_containsEdges n p H (fun G => f G = false)
      _ ≤ 1 * erProb n p (fun G => f (graphUnion G (edgesToGraph H)) = false) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hp0 hp1) (bernoulliProb_nonneg hp0 hp1 _)
      _ = erProb n p (fun G => ¬ (f (graphUnion G (edgesToGraph H)) = true)) := by
          rw [one_mul]; congr 1; funext G; cases f (graphUnion G (edgesToGraph H)) <;> simp
      _ = 1 - erProb n p (fun G => f (graphUnion G (edgesToGraph H)) = true) :=
          bernoulliProb_not p _
      _ ≤ Real.exp (-γ) := by linarith
  · have hz : erProb n p (fun G => f G = true ∧ f G = false) = 0 := by
      trans erProb n p (fun _ => False)
      · unfold erProb bernoulliProb
        refine Finset.sum_congr rfl fun G _ => ?_
        cases f G <;> simp
      · exact bernoulliProb_false p
    rw [hz]
    exact le_of_lt (Real.exp_pos _)

private theorem closureStep_minterms_smallOrMedium {n k : Nat} {p γ : ℝ} {f : UGraph n → Bool}
    (hmin : ∀ M, IsMinterm f M → IsSmallOrMedium k M) :
    ∀ M, IsMinterm (closureStep n k p γ f) M → IsSmallOrMedium k M := by
  classical
  intro M hM
  unfold closureStep at hM
  dsimp only at hM
  split_ifs at hM with hne
  · let H := Classical.choose hne
    have hHspec := Classical.choose_spec hne
    have hHsm : IsSmallOrMedium k H := (Finset.mem_filter.mp (Finset.mem_filter.mp hHspec).1).2
    have hMtrue := hM.1
    rw [Bool.or_eq_true] at hMtrue
    rcases hMtrue with hfM | hHM
    · -- `f M = true`, so `M` is already a minterm of `f` (since `f ≤ f ∨ I_H`).
      have hfmin : IsMinterm f M := by
        refine ⟨hfM, fun M' hss => ?_⟩
        have hstepf := hM.2 M' hss
        rw [Bool.or_eq_false_iff] at hstepf
        exact hstepf.1
      exact hmin M hfmin
    · -- `H ⊆ M`, and by minimality of `M`, `H = M`!
      have hsub : H ⊆ M := by
        have hce : containsEdges H (edgesToGraph M) := of_decide_eq_true hHM
        intro e he
        simpa [edgesToGraph] using hce e he
      have heq : H = M := by
        by_contra hneHM
        have hss : H ⊂ M := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneHM⟩
        have hfalse := hM.2 H hss
        dsimp only at hfalse
        have htr : (f (edgesToGraph H) || decide (containsEdges H (edgesToGraph H))) = true := by
          rw [Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inr fun e he => by simp [edgesToGraph, he]
        dsimp only [H] at htr
        rw [htr] at hfalse
        exact Bool.noConfusion hfalse
      rw [← heq]
      exact hHsm
  · exact hmin M hM

private theorem closureStep_progress {n k : Nat} {p γ : ℝ} (f : UGraph n → Bool) :
    IsClosedFn n k p γ f ∨ unclosedCount n k (closureStep n k p γ f) < unclosedCount n k f := by
  classical
  unfold closureStep
  dsimp only
  split_ifs with hne
  · right
    let H := Classical.choose hne
    have hHspec := Classical.choose_spec hne
    have hHmem : H ∈ smallOrMediumPatterns n k := (Finset.mem_filter.mp hHspec).1
    have hHf : f (edgesToGraph H) = false := (Finset.mem_filter.mp hHspec).2.1
    unfold unclosedCount
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro X hX
      have hXf := Finset.mem_filter.mp hX
      refine Finset.mem_filter.mpr ⟨hXf.1, ?_⟩
      exact (Bool.or_eq_false_iff.mp hXf.2).1
    · intro heq
      have hH_in_rhs : H ∈ (smallOrMediumPatterns n k).filter fun X => f (edgesToGraph X) = false :=
        Finset.mem_filter.mpr ⟨hHmem, hHf⟩
      rw [← heq] at hH_in_rhs
      have htr : (f (edgesToGraph H) || decide (containsEdges H (edgesToGraph H))) = true := by
        rw [Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inr fun e he => by simp [edgesToGraph, he]
      have hfl := (Finset.mem_filter.mp hH_in_rhs).2
      dsimp only at hfl
      dsimp only [H] at htr
      rw [htr] at hfl
      exact Bool.noConfusion hfl
  · left
    intro H hSM hprob
    by_cases hfH : f (edgesToGraph H) = true
    · exact hfH
    · exfalso
      have hfl : f (edgesToGraph H) = false := Bool.eq_false_iff.mpr hfH
      have hmem : H ∈ (smallOrMediumPatterns n k).filter fun X =>
          f (edgesToGraph X) = false ∧
            1 - Real.exp (-γ) ≤ erProb n p (fun G => f (graphUnion G (edgesToGraph X)) = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSM⟩, hfl, hprob⟩
      exact hne ⟨H, hmem⟩

private theorem closureStep_fixed_of_closed {n k : Nat} {p γ : ℝ} {f : UGraph n → Bool}
    (hc : IsClosedFn n k p γ f) : closureStep n k p γ f = f := by
  classical
  unfold closureStep
  dsimp only
  split_ifs with hne
  · exfalso
    let H := Classical.choose hne
    have hHspec := Classical.choose_spec hne
    have hHsm : IsSmallOrMedium k H := (Finset.mem_filter.mp (Finset.mem_filter.mp hHspec).1).2
    have hHf : f (edgesToGraph H) = false := (Finset.mem_filter.mp hHspec).2.1
    have hHprob := (Finset.mem_filter.mp hHspec).2.2
    have htr := hc H hHsm hHprob
    rw [htr] at hHf
    exact Bool.noConfusion hHf
  · rfl

private theorem closureIter_increasing {n k : Nat} {p γ : ℝ} (t : Nat) (f : UGraph n → Bool)
    (G : UGraph n) (hf : f G = true) : closureIter n k p γ t f G = true := by
  induction t generalizing f with
  | zero => exact hf
  | succ t ih => exact ih (closureStep n k p γ f) (closureStep_increasing f G hf)

private theorem closureIter_mono_fn {n k : Nat} {p γ : ℝ} (t : Nat) {f : UGraph n → Bool}
    (hm : IsMonoGraphFn f) : IsMonoGraphFn (closureIter n k p γ t f) := by
  induction t generalizing f with
  | zero => exact hm
  | succ t ih => exact ih (closureStep_mono_fn hm)

private theorem closureIter_le_of_closed {n k : Nat} {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t : Nat) {f g : UGraph n → Bool}
    (hgm : IsMonoGraphFn g) (hgc : IsClosedFn n k p γ g)
    (hfg : ∀ G, f G = true → g G = true) :
    ∀ G, closureIter n k p γ t f G = true → g G = true := by
  induction t generalizing f with
  | zero => exact hfg
  | succ t ih => exact ih (closureStep_le_of_closed hp0 hp1 hgm hgc hfg)

private theorem closureIter_fixed_of_closed {n k : Nat} {p γ : ℝ} (t : Nat) {f : UGraph n → Bool}
    (hc : IsClosedFn n k p γ f) : closureIter n k p γ t f = f := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [closureIter, closureStep_fixed_of_closed hc, ih]

private theorem closureIter_isClosed {n k : Nat} {p γ : ℝ} (t : Nat) (f : UGraph n → Bool)
    (ht : unclosedCount n k f ≤ t) : IsClosedFn n k p γ (closureIter n k p γ t f) := by
  induction t generalizing f with
  | zero =>
      have h0 : unclosedCount n k f = 0 := Nat.eq_zero_of_le_zero ht
      intro H hSM _
      by_contra hne
      have hfl : f (edgesToGraph H) = false := Bool.eq_false_iff.mpr hne
      have hpos : 0 < unclosedCount n k f := by
        classical
        unfold unclosedCount
        exact Finset.card_pos.mpr ⟨H, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSM⟩, hfl⟩⟩
      omega
  | succ t ih =>
      rcases closureStep_progress (n := n) (k := k) (p := p) (γ := γ) f with hc | hlt
      · simp only [closureIter, closureStep_fixed_of_closed hc, closureIter_fixed_of_closed t hc]
        exact hc
      · exact ih (closureStep n k p γ f) (by omega)

private theorem closureIter_error_le {n k : Nat} {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (t : Nat) (f : UGraph n → Bool) :
    erProb n p (fun G => closureIter n k p γ t f G = true ∧ f G = false) ≤
      (t : ℝ) * Real.exp (-γ) := by
  induction t generalizing f with
  | zero =>
      have hz : erProb n p (fun G => f G = true ∧ f G = false) = 0 := by
        trans erProb n p (fun _ => False)
        · unfold erProb bernoulliProb
          refine Finset.sum_congr rfl fun G _ => ?_
          cases f G <;> simp
        · exact bernoulliProb_false p
      dsimp only [closureIter]
      rw [hz]; norm_num
  | succ t ih =>
      let f1 := closureStep n k p γ f
      have hsub : ∀ G, (closureIter n k p γ t f1 G = true ∧ f G = false) →
          (closureIter n k p γ t f1 G = true ∧ f1 G = false) ∨ (f1 G = true ∧ f G = false) := by
        intro G ⟨ht, hf⟩
        cases hf1 : f1 G
        · exact Or.inl ⟨ht, rfl⟩
        · exact Or.inr ⟨rfl, hf⟩
      calc erProb n p (fun G => closureIter n k p γ (t + 1) f G = true ∧ f G = false)
          ≤ erProb n p (fun G => (closureIter n k p γ t f1 G = true ∧ f1 G = false) ∨
              (f1 G = true ∧ f G = false)) := bernoulliProb_mono hp0 hp1 hsub
        _ ≤ erProb n p (fun G => closureIter n k p γ t f1 G = true ∧ f1 G = false) +
              erProb n p (fun G => f1 G = true ∧ f G = false) := bernoulliProb_or_le hp0 hp1 _ _
        _ ≤ (t : ℝ) * Real.exp (-γ) + Real.exp (-γ) :=
            add_le_add (ih f1) (closureStep_error_le hp0 hp1 f)
        _ = ((t + 1 : Nat) : ℝ) * Real.exp (-γ) := by push_cast; ring

private theorem closureIter_minterms_smallOrMedium {n k : Nat} {p γ : ℝ} (t : Nat)
    {f : UGraph n → Bool} (hmin : ∀ M, IsMinterm f M → IsSmallOrMedium k M) :
    ∀ M, IsMinterm (closureIter n k p γ t f) M → IsSmallOrMedium k M := by
  induction t generalizing f with
  | zero => exact hmin
  | succ t ih => exact ih (closureStep_minterms_smallOrMedium hmin)

/-- `closureFn` is increasing: `f ≤ cl(f)`. -/
theorem le_closureFn {n k : Nat} {p γ : ℝ} (f : UGraph n → Bool) (G : UGraph n)
    (hf : f G = true) : closureFn n k p γ f G = true :=
  closureIter_increasing _ f G hf

/-- `closureFn` preserves monotonicity. -/
theorem closureFn_mono_fn {n k : Nat} {p γ : ℝ} {f : UGraph n → Bool}
    (hm : IsMonoGraphFn f) : IsMonoGraphFn (closureFn n k p γ f) :=
  closureIter_mono_fn _ hm

/-- `closureFn f` is always a Rossman closed function. -/
theorem isClosedFn_closureFn (n k : Nat) (p γ : ℝ) (f : UGraph n → Bool) :
    IsClosedFn n k p γ (closureFn n k p γ f) := by
  refine closureIter_isClosed _ f ?_
  unfold unclosedCount
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Minimality of `closureFn`: `cl(f)` lies below every monotone closed `g ≥ f`. -/
theorem closureFn_le_of_closed {n k : Nat} {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : UGraph n → Bool} (hgm : IsMonoGraphFn g) (hgc : IsClosedFn n k p γ g)
    (hfg : ∀ G, f G = true → g G = true) :
    ∀ G, closureFn n k p γ f G = true → g G = true :=
  closureIter_le_of_closed hp0 hp1 _ hgm hgc hfg

/-- Monotonicity of `closureFn` in `f`. -/
theorem closureFn_mono {n k : Nat} {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f₁ f₂ : UGraph n → Bool} (hm₂ : IsMonoGraphFn f₂)
    (hle : ∀ G, f₁ G = true → f₂ G = true) :
    ∀ G, closureFn n k p γ f₁ G = true → closureFn n k p γ f₂ G = true :=
  closureFn_le_of_closed hp0 hp1 (closureFn_mono_fn hm₂) (isClosedFn_closureFn n k p γ f₂)
    (fun G hG => le_closureFn f₂ G (hle G hG))

/-- Idempotence of `closureFn`: `cl(cl(f)) = cl(f)`. -/
theorem closureFn_idem (n k : Nat) (p γ : ℝ) (f : UGraph n → Bool) :
    closureFn n k p γ (closureFn n k p γ f) = closureFn n k p γ f :=
  closureIter_fixed_of_closed _ (isClosedFn_closureFn n k p γ f)

/-- **Rossman Lemma 6.6 (Part A — One-Sided Closure Error Bound):**
`Pr_{G ~ G(n, p)}[cl(f)(G) = true ∧ f(G) = false] ≤ |smallOrMediumPatterns n k| * exp(-γ)`. -/
theorem closureFn_error_le {n k : Nat} {p γ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : UGraph n → Bool) :
    erProb n p (fun G => closureFn n k p γ f G = true ∧ f G = false) ≤
      ((smallOrMediumPatterns n k).card : ℝ) * Real.exp (-γ) :=
  closureIter_error_le hp0 hp1 _ f

/-- **Rossman Lemma 6.6 (Part B — Small-or-Medium Minterm Preservation):**
If every minterm of `f` is small-or-medium, then every minterm of `cl(f)` is small-or-medium. -/
theorem closureFn_minterms_smallOrMedium {n k : Nat} {p γ : ℝ} {f : UGraph n → Bool}
    (hmin : ∀ M, IsMinterm f M → IsSmallOrMedium k M) :
    ∀ M, IsMinterm (closureFn n k p γ f) M → IsSmallOrMedium k M :=
  closureIter_minterms_smallOrMedium _ hmin

/-- **Rossman Lemma 6.9 (Minterm-Weight Bound for Closed Functions):**
For any monotone closed function `B` (`0 < p ≤ 1`, `1 ≤ γ`) and any finite family `F` of
small-or-medium minterms of `B` each having exact edge count `e`,
`|F| * p ^ e ≤ (2 ^ (e + 2) * γ) ^ e`. -/
theorem closed_minterm_weight_le {n k e : Nat} {p γ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hγ : 1 ≤ γ)
    {B : UGraph n → Bool} (hBm : IsMonoGraphFn B) (hBc : IsClosedFn n k p γ B)
    (F : Finset (Finset (UndirEdge n)))
    (hFsm : ∀ H ∈ F, IsSmallOrMedium k H)
    (hFmin : ∀ H ∈ F, IsMinterm B H)
    (hFcard : ∀ H ∈ F, H.card = e) :
    (F.card : ℝ) * p ^ e ≤ (2 ^ (e + 2) * γ) ^ e := by
  by_contra hgt
  push Not at hgt
  have htw : thresholdWeight p F = (F.card : ℝ) * p ^ e := by
    unfold thresholdWeight
    rw [Finset.sum_congr rfl fun H hH => by rw [hFcard H hH]]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hheavy : (2 ^ (e + 2) * γ) ^ e < thresholdWeight p F := by rw [htw]; exact hgt
  obtain ⟨H₀, ⟨H, hHF, hH₀ss⟩, hqs⟩ :=
    rossman_quasi_sunflower_lemma hp0 hp1 hγ F (fun A hA => le_of_eq (hFcard A hA)) hheavy
  -- `H₀` is small-or-medium by downward closure from `H ∈ F`.
  have hH₀sm : IsSmallOrMedium k H₀ :=
    isSmallOrMedium_subset hH₀ss.1 (hFsm H hHF)
  -- Whenever `G` contains some petal `A \ H₀` (`A ∈ S`), `A ⊆ G ∪ H₀`, hence `B(G ∪ H₀) = true`.
  let S := F.filter fun A => H₀ ⊆ A
  have hBfalse_le : erProb n p (fun G => B (graphUnion G (edgesToGraph H₀)) = false) ≤
      erProb n p (fun G => ∀ A ∈ S, ¬ containsEdges (A \ H₀) G) := by
    refine bernoulliProb_mono (le_of_lt hp0) hp1 fun G hBf A hAS hpet => ?_
    have hAf := Finset.mem_filter.mp hAS
    have hAsub : graphLe (edgesToGraph A) (graphUnion G (edgesToGraph H₀)) := by
      intro x hx
      have hxA : x ∈ A := by simpa [edgesToGraph] using hx
      by_cases hx0 : x ∈ H₀
      · simp [graphUnion, edgesToGraph, hx0]
      · have hGx := hpet x (Finset.mem_sdiff.mpr ⟨hxA, hx0⟩)
        simp [graphUnion, hGx]
    have hBA : B (edgesToGraph A) = true := (hFmin A hAf.1).1
    have hBtr := hBm _ _ hAsub hBA
    rw [hBtr] at hBf
    exact Bool.noConfusion hBf
  have hBprob : 1 - Real.exp (-γ) ≤
      erProb n p (fun G => B (graphUnion G (edgesToGraph H₀)) = true) := by
    have hcompl : erProb n p (fun G => B (graphUnion G (edgesToGraph H₀)) = false) =
        1 - erProb n p (fun G => B (graphUnion G (edgesToGraph H₀)) = true) := by
      have heq : (fun G => B (graphUnion G (edgesToGraph H₀)) = false) =
          (fun G => ¬ (B (graphUnion G (edgesToGraph H₀)) = true)) := by
        funext G; cases B (graphUnion G (edgesToGraph H₀)) <;> simp
      rw [heq]
      exact bernoulliProb_not p _
    linarith [hqs.2]
  have hBH₀ : B (edgesToGraph H₀) = true := hBc H₀ hH₀sm hBprob
  have hBH₀f : B (edgesToGraph H₀) = false := (hFmin H hHF).2 H₀ hH₀ss
  rw [hBH₀] at hBH₀f
  exact Bool.noConfusion hBH₀f

/-! ## Section 3: Small-Pattern Trimming & Monotone Circuit Gate-by-Gate Approximator -/

/-- Small-pattern trimming of a monotone graph function `B`: outputs `true` on `G` iff `G`
contains some small pattern `H` (`|V*(H)| ≤ k / 2`) accepted by `B`. -/
noncomputable def smallTrim (n k : Nat) (B : UGraph n → Bool) (G : UGraph n) : Bool := by
  classical
  exact decide (∃ H ∈ smallOrMediumPatterns n k,
    IsSmallPattern k H ∧ B (edgesToGraph H) = true ∧ containsEdges H G)

/-- `smallTrim` always produces a monotone graph function. -/
theorem smallTrim_mono_fn (n k : Nat) (B : UGraph n → Bool) :
    IsMonoGraphFn (smallTrim n k B) := by
  classical
  intro G₁ G₂ hle h1
  unfold smallTrim at h1 ⊢
  rw [decide_eq_true_eq] at h1 ⊢
  obtain ⟨H, hHsm, hHs, hBH, hHG₁⟩ := h1
  exact ⟨H, hHsm, hHs, hBH, fun e he => hle e (hHG₁ e he)⟩

/-- `smallTrim n k B ≤ B` whenever `B` is monotone. -/
theorem smallTrim_le {n k : Nat} {B : UGraph n → Bool} (hBm : IsMonoGraphFn B)
    (G : UGraph n) (h1 : smallTrim n k B G = true) : B G = true := by
  classical
  unfold smallTrim at h1
  rw [decide_eq_true_eq] at h1
  obtain ⟨H, _, _, hBH, hHG⟩ := h1
  exact hBm (edgesToGraph H) G ((graphLe_edgesToGraph_iff H G).mpr hHG) hBH

/-- Every minterm of `smallTrim n k B` is a small minterm of `B`. -/
theorem minterm_of_smallTrim {n k : Nat} {B : UGraph n → Bool} (_hBm : IsMonoGraphFn B)
    {M : Finset (UndirEdge n)} (hM : IsMinterm (smallTrim n k B) M) :
    IsSmallPattern k M ∧ IsMinterm B M := by
  classical
  have h1 := hM.1
  unfold smallTrim at h1
  rw [decide_eq_true_eq] at h1
  obtain ⟨H, hHsm, hHs, hBH, hHM⟩ := h1
  have hsub : H ⊆ M := fun e he => by simpa [edgesToGraph] using hHM e he
  have heq : H = M := by
    by_contra hne
    have hss : H ⊂ M := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hfl := hM.2 H hss
    have htr : smallTrim n k B (edgesToGraph H) = true := by
      unfold smallTrim
      rw [decide_eq_true_eq]
      exact ⟨H, hHsm, hHs, hBH, fun e he => by simp [edgesToGraph, he]⟩
    rw [htr] at hfl
    exact Bool.noConfusion hfl
  subst heq
  refine ⟨hHs, hBH, fun H' hss => ?_⟩
  by_contra hne
  have hB' : B (edgesToGraph H') = true := Bool.eq_true_of_not_eq_false hne
  have hH's : IsSmallPattern k H' :=
    le_trans (Finset.card_le_card (patternVerts_mono hss.1)) hHs
  have htr : smallTrim n k B (edgesToGraph H') = true := by
    unfold smallTrim
    rw [decide_eq_true_eq]
    exact ⟨H', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hH's⟩, hH's, hB',
      fun e he => by simp [edgesToGraph, he]⟩
  have hfl := hM.2 H' hss
  rw [htr] at hfl
  exact Bool.noConfusion hfl

/-- If `B` has only small-or-medium minterms, then any graph accepted by `B` and rejected by
`smallTrim n k B` contains a medium minterm of `B`. -/
theorem exists_medium_minterm_of_trim_diff {n k : Nat} {B : UGraph n → Bool}
    (hBmin : ∀ M, IsMinterm B M → IsSmallOrMedium k M)
    {G : UGraph n} (hBG : B G = true) (hT : smallTrim n k B G = false) :
    ∃ M : Finset (UndirEdge n), IsMediumPattern k M ∧ IsMinterm B M ∧ containsEdges M G := by
  classical
  obtain ⟨M, hMG, hMmin⟩ := exists_minterm_subset B hBG
  have hMsm : IsSmallOrMedium k M := hBmin M hMmin
  rcases hMsm with hsmall | hmed
  · exfalso
    have htr : smallTrim n k B G = true := by
      unfold smallTrim
      rw [decide_eq_true_eq]
      exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hsmall⟩, hsmall, hMmin.1,
        (containsEdges_iff_subset M G).mpr hMG⟩
    rw [htr] at hT
    exact Bool.noConfusion hT
  · exact ⟨M, hmed, hMmin, (containsEdges_iff_subset M G).mpr hMG⟩

/-- Probability that a fixed pattern `H` (`|V*(H)| = v ≤ k`) is contained in a uniformly random
`k`-clique `K ~ kSubsets n k` is at most `(k / n) ^ v` (for `k ≤ n`). -/
theorem randomCliqueProb_containsEdges_le {n k : Nat} (hkn : k ≤ n)
    (H : Finset (UndirEdge n)) (hv : (patternVerts H).card ≤ k) :
    randomCliqueProb n k (fun G => containsEdges H G) ≤
      ((k : ℝ) / (n : ℝ)) ^ (patternVerts H).card := by
  classical
  unfold randomCliqueProb
  let V := patternVerts H
  let v := V.card
  -- For `S ∈ kSubsets n k`, `containsEdges H (cliqueGraph S) ↔ V ⊆ S`.
  have hiff : ∀ S ∈ kSubsets n k, containsEdges H (cliqueGraph S) ↔ V ⊆ S := by
    intro S _
    constructor
    · intro h u hu
      obtain ⟨e, heH, rfl | rfl⟩ := mem_patternVerts.mp hu
      · have heS := h e heH
        simp only [cliqueGraph, edgesToGraph, decide_eq_true_eq, mem_cliqueEdges] at heS
        exact heS.1
      · have heS := h e heH
        simp only [cliqueGraph, edgesToGraph, decide_eq_true_eq, mem_cliqueEdges] at heS
        exact heS.2
    · intro hV e heH
      simp only [cliqueGraph, edgesToGraph, decide_eq_true_eq, mem_cliqueEdges]
      exact ⟨hV (mem_patternVerts.mpr ⟨e, heH, Or.inl rfl⟩),
        hV (mem_patternVerts.mpr ⟨e, heH, Or.inr rfl⟩)⟩
  -- Count `{S ∈ kSubsets n k | V ⊆ S} ≤ (n - v).choose (k - v)`.
  have hflt_card : ((kSubsets n k).filter fun S => containsEdges H (cliqueGraph S)).card ≤
      (n - v).choose (k - v) := by
    have hinj : ((kSubsets n k).filter fun S => containsEdges H (cliqueGraph S)).card ≤
        ((Finset.univ \ V).powersetCard (k - v)).card := by
      refine Finset.card_le_card_of_injOn (fun S => S \ V) ?_ ?_
      · intro S hS
        have hSf := Finset.mem_filter.mp hS
        have hScard : S.card = k := (Finset.mem_powersetCard.mp hSf.1).2
        have hVS : V ⊆ S := (hiff S hSf.1).mp hSf.2
        simp only [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨fun u hu => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hu).2⟩, ?_⟩
        rw [Finset.card_sdiff_of_subset hVS, hScard]
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 := Finset.mem_filter.mp hS₁
        have h2 := Finset.mem_filter.mp hS₂
        have hVS1 : V ⊆ S₁ := (hiff S₁ h1.1).mp h1.2
        have hVS2 : V ⊆ S₂ := (hiff S₂ h2.1).mp h2.2
        dsimp only at heq
        rw [← Finset.union_sdiff_of_subset hVS1, ← Finset.union_sdiff_of_subset hVS2, heq]
    have hpow : ((Finset.univ \ V).powersetCard (k - v)).card = (n - v).choose (k - v) := by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ V),
        Finset.card_univ, Fintype.card_fin]
    exact le_trans hinj (le_of_eq hpow)
  -- Combinatorial ratio: `(n - v).choose (k - v) * n ^ v ≤ k ^ v * n.choose k`.
  have hchoose_step : ∀ a b : Nat, 1 ≤ a → 1 ≤ b →
      a.choose b * b = a * (a - 1).choose (b - 1) := by
    intro a b ha hb
    cases a with
    | zero => omega
    | succ a =>
        cases b with
        | zero => omega
        | succ b =>
            simp only [Nat.succ_sub_one]
            have hdesc_succ : ∀ m r : Nat, (m + 1) * m.descFactorial r = (m + 1).descFactorial (r + 1) := by
              intro m r
              induction r with
              | zero => simp
              | succ r ih =>
                  rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
                  have hsub : m + 1 - (r + 1) = m - r := by omega
                  rw [hsub, ← ih]; ring
            have hfac : (a + 1).choose (b + 1) * (b + 1) * b.factorial =
                (a + 1) * a.choose b * b.factorial := by
              have h1 : (a + 1).choose (b + 1) * (b + 1).factorial = (a + 1).descFactorial (b + 1) := by
                rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
              have h2 : a.choose b * b.factorial = a.descFactorial b := by
                rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
              calc (a + 1).choose (b + 1) * (b + 1) * b.factorial
                  = (a + 1).choose (b + 1) * (b + 1).factorial := by rw [Nat.factorial_succ]; ring
                _ = (a + 1).descFactorial (b + 1) := h1
                _ = (a + 1) * a.descFactorial b := (hdesc_succ a b).symm
                _ = (a + 1) * (a.choose b * b.factorial) := by rw [← h2]
                _ = (a + 1) * a.choose b * b.factorial := by ring
            exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b) hfac
  have hratio_nat : (n - v).choose (k - v) * n ^ v ≤ k ^ v * n.choose k := by
    have hdirect : ∀ t : Nat, t ≤ k → k ≤ n →
        (n - t).choose (k - t) * n ^ t ≤ k ^ t * n.choose k := by
      intro t
      induction t with
      | zero => intro _ _; simp
      | succ t iht =>
          intro htk hkn'
          have hprev := iht (by omega) hkn'
          have hst := hchoose_step (n - t) (k - t) (by omega) (by omega)
          have hs1 : n - t - 1 = n - (t + 1) := by omega
          have hs2 : k - t - 1 = k - (t + 1) := by omega
          rw [hs1, hs2] at hst
          have hcross : (k - t) * n ≤ k * (n - t) := by
            have h1' : (k - t) * n + t * n = k * n := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            have h2' : k * (n - t) + k * t = k * n := by
              rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
            have h3' : k * t ≤ t * n := by
              rw [Nat.mul_comm t n]; exact Nat.mul_le_mul_right t hkn'
            omega
          have hnt_pos : 0 < n - t := by omega
          refine Nat.le_of_mul_le_mul_right ?_ hnt_pos
          calc (n - (t + 1)).choose (k - (t + 1)) * n ^ (t + 1) * (n - t)
              = ((n - (t + 1)).choose (k - (t + 1)) * (n - t)) * n ^ t * n := by
                  rw [pow_succ]; ring
            _ = ((n - t).choose (k - t) * (k - t)) * n ^ t * n := by
                  rw [Nat.mul_comm ((n - (t + 1)).choose (k - (t + 1))) (n - t), ← hst]
            _ = ((n - t).choose (k - t) * n ^ t) * ((k - t) * n) := by ring
            _ ≤ (k ^ t * n.choose k) * (k * (n - t)) := Nat.mul_le_mul hprev hcross
            _ = k ^ (t + 1) * n.choose k * (n - t) := by rw [pow_succ]; ring
    exact hdirect v hv hkn
  -- Convert `hflt_card` and `hratio_nat` into the real ratio bound!
  -- Reconcile `Classical.propDecidable` inside `randomCliqueProb` with `instDecidableContainsEdges`.
  have hflt_card_cl :
      @Finset.card _ (@Finset.filter _ (fun S => containsEdges H (cliqueGraph S))
        (fun S => Classical.propDecidable _) (kSubsets n k)) ≤ (n - v).choose (k - v) := by
    convert hflt_card using 1
    exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  by_cases hn0 : n = 0
  · subst hn0
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkn
    subst hk0
    have hv0 : v = 0 := Nat.eq_zero_of_le_zero hv
    have hv_eq0 : (patternVerts H).card = 0 := hv0
    rw [hv_eq0, pow_zero]
    simp only [Nat.choose_self, Nat.cast_one, div_one]
    have hle1 : ((Finset.filter (fun S => containsEdges H (cliqueGraph S)) (kSubsets 0 0)).card : ℝ) ≤
        ((kSubsets 0 0).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    rw [card_kSubsets] at hle1
    simpa using hle1
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    rw [div_pow, div_le_div_iff₀ hch_pos (pow_pos hn_pos v)]
    have h1 : ((@Finset.card _ (@Finset.filter _ (fun S => containsEdges H (cliqueGraph S))
          (fun S => Classical.propDecidable _) (kSubsets n k)) : Nat) : ℝ) *
        (n : ℝ) ^ v ≤ ((n - v).choose (k - v) : ℝ) * (n : ℝ) ^ v :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hflt_card_cl) (pow_nonneg (le_of_lt hn_pos) _)
    have h2 : ((n - v).choose (k - v) : ℝ) * (n : ℝ) ^ v ≤ (k : ℝ) ^ v * (n.choose k : ℝ) := by
      exact_mod_cast hratio_nat
    exact le_trans h1 h2

/-- Monotonicity of `randomCliqueProb` under pointwise implication on graphs. -/
theorem randomCliqueProb_mono {n k : Nat} {E₁ E₂ : UGraph n → Prop}
    (himp : ∀ G, E₁ G → E₂ G) :
    randomCliqueProb n k E₁ ≤ randomCliqueProb n k E₂ := by
  classical
  unfold randomCliqueProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_le_card fun S hS => by
    have hSf := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨hSf.1, himp (cliqueGraph S) hSf.2⟩)

/-- Finite union bound for `randomCliqueProb` over a `Finset` of indices. -/
theorem randomCliqueProb_exists_le {n k : Nat} {α : Type*} (S : Finset α)
    (E : α → UGraph n → Prop) :
    randomCliqueProb n k (fun G => ∃ a ∈ S, E a G) ≤ ∑ a ∈ S, randomCliqueProb n k (E a) := by
  classical
  unfold randomCliqueProb
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simp_rw [Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun T _ => ?_
  by_cases hex : ∃ a ∈ S, E a (cliqueGraph T)
  · obtain ⟨a0, ha0S, ha0T⟩ := hex
    have hlhs : ((if (fun G => ∃ a ∈ S, E a G) (cliqueGraph T) then 1 else 0 : Nat) : ℝ) = 1 := by
      have : (∃ a ∈ S, E a (cliqueGraph T)) := ⟨a0, ha0S, ha0T⟩
      split_ifs <;> simp_all
    rw [hlhs]
    have ha0 : (1 : ℝ) = ((if E a0 (cliqueGraph T) then 1 else 0 : Nat) : ℝ) := by
      split_ifs; simp_all
    rw [ha0]
    exact Finset.single_le_sum
      (f := fun a => ((if E a (cliqueGraph T) then 1 else 0 : Nat) : ℝ))
      (fun a _ => Nat.cast_nonneg _) ha0S
  · have hlhs : ((if (fun G => ∃ a ∈ S, E a G) (cliqueGraph T) then 1 else 0 : Nat) : ℝ) = 0 := by
      split_ifs <;> simp_all
    rw [hlhs]
    exact Finset.sum_nonneg fun a _ =>
      (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((if E a (cliqueGraph T) then 1 else 0 : Nat) : ℝ))

/-- Unified random-clique union bound over a family of closed-function minterms `M` satisfying
a uniform threshold-potential lower bound `α ≤ thresholdPotential k M`:
for `4 ≤ k ≤ n`, `p = c₀ * n ^ (-2/(k-1))` (`0 < c₀`, `p ≤ 1`), `1 ≤ γ`,
`Pr_K[∃ M, IsSmallOrMedium k M ∧ IsMinterm B M ∧ Pred M ∧ M ⊆ K]` is bounded by
`(k + 1) * (k.choose 2 + 1) * (2 ^ (k.choose 2 + 2) * γ) ^ (k.choose 2)` times
`(max 1 c₀⁻¹) ^ (k.choose 2) * k ^ k * n ^ (-α)`. -/
theorem randomCliqueProb_closed_minterms_le {n k : Nat} (hk : 4 ≤ k) (hkn : k ≤ n)
    {c₀ p γ α : ℝ} (hc₀ : 0 < c₀) (hp0 : 0 < p) (hp1 : p ≤ 1) (hγ : 1 ≤ γ)
    (hpeq : p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    {B : UGraph n → Bool} (hBm : IsMonoGraphFn B) (hBc : IsClosedFn n k p γ B)
    (Pred : Finset (UndirEdge n) → Prop)
    (hα : ∀ M : Finset (UndirEdge n), IsSmallOrMedium k M → IsMinterm B M → Pred M →
      α ≤ thresholdPotential k M) :
    randomCliqueProb n k (fun G =>
      ∃ M : Finset (UndirEdge n), IsSmallOrMedium k M ∧ IsMinterm B M ∧ Pred M ∧ containsEdges M G) ≤
      ((k + 1 : Nat) : ℝ) * ((k.choose 2 + 1 : Nat) : ℝ) *
        (2 ^ (k.choose 2 + 2) * γ) ^ (k.choose 2) *
        (max 1 c₀⁻¹) ^ (k.choose 2) * (k : ℝ) ^ k * (n : ℝ) ^ (-α) := by
  classical
  let E := k.choose 2
  let W := (2 ^ (E + 2) * γ) ^ E * (max 1 c₀⁻¹) ^ E * (k : ℝ) ^ k * (n : ℝ) ^ (-α)
  -- Collect all relevant minterms in a finite set `Ms ⊆ smallOrMediumPatterns n k`.
  let Ms : Finset (Finset (UndirEdge n)) :=
    (smallOrMediumPatterns n k).filter fun M => IsMinterm B M ∧ Pred M
  -- Union bound over `M ∈ Ms`.
  have hunion : randomCliqueProb n k (fun G =>
      ∃ M : Finset (UndirEdge n), IsSmallOrMedium k M ∧ IsMinterm B M ∧ Pred M ∧ containsEdges M G) ≤
      ∑ M ∈ Ms, randomCliqueProb n k (fun G => containsEdges M G) := by
    have hmono : randomCliqueProb n k (fun G =>
        ∃ M : Finset (UndirEdge n), IsSmallOrMedium k M ∧ IsMinterm B M ∧ Pred M ∧ containsEdges M G) ≤
        randomCliqueProb n k (fun G => ∃ M ∈ Ms, containsEdges M G) :=
      randomCliqueProb_mono fun G ⟨M, hMsm, hMmin, hMP, hMG⟩ =>
        ⟨M, Finset.mem_filter.mpr ⟨mem_smallOrMediumPatterns.mpr hMsm, hMmin, hMP⟩, hMG⟩
    exact le_trans hmono (randomCliqueProb_exists_le Ms fun M G => containsEdges M G)
  -- Stratify `Ms` by `(v, e) = ((patternVerts M).card, M.card) ∈ range (k + 1) ×ˢ range (E + 1)`.
  let pairs : Finset (Nat × Nat) := Finset.range (k + 1) ×ˢ Finset.range (E + 1)
  have hmaps : ∀ M ∈ Ms, ((patternVerts M).card, M.card) ∈ pairs := by
    intro M hM
    have hMsm : IsSmallOrMedium k M := mem_smallOrMediumPatterns.mp (Finset.mem_filter.mp hM).1
    simp only [pairs, Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (card_patternVerts_le_of_smallOrMedium hMsm),
      Nat.lt_succ_of_le (card_edges_le_of_smallOrMedium hMsm)⟩
  have hstrat : (∑ M ∈ Ms, randomCliqueProb n k (fun G => containsEdges M G)) ≤
      ∑ ve ∈ pairs, W := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun ⟨v, e⟩ hve => ?_
    let Fve := Ms.filter fun M => ((patternVerts M).card, M.card) = (v, e)
    by_cases hFne : Fve.Nonempty
    · obtain ⟨M₀, hM₀⟩ := hFne
      have hM₀f := Finset.mem_filter.mp hM₀
      have hM₀ms := Finset.mem_filter.mp hM₀f.1
      have hM₀sm : IsSmallOrMedium k M₀ := mem_smallOrMediumPatterns.mp hM₀ms.1
      have hM₀v : (patternVerts M₀).card = v := congrArg Prod.fst hM₀f.2
      have hM₀e : M₀.card = e := congrArg Prod.snd hM₀f.2
      have hv_le : v ≤ k := by rw [← hM₀v]; exact card_patternVerts_le_of_smallOrMedium hM₀sm
      have he_le : e ≤ E := by rw [← hM₀e]; exact card_edges_le_of_smallOrMedium hM₀sm
      -- Every `M ∈ Fve` has `randomCliqueProb ≤ (k / n) ^ v`.
      have heach : ∀ M ∈ Fve, randomCliqueProb n k (fun G => containsEdges M G) ≤
          ((k : ℝ) / (n : ℝ)) ^ v := by
        intro M hM
        have hvM : (patternVerts M).card = v := congrArg Prod.fst (Finset.mem_filter.mp hM).2
        have h := randomCliqueProb_containsEdges_le hkn M (by rw [hvM]; exact hv_le)
        rwa [hvM] at h
      -- By Lemma 6.9 (`closed_minterm_weight_le`), `Fve.card * p ^ e ≤ (2 ^ (e + 2) * γ) ^ e`.
      have h69 := closed_minterm_weight_le hp0 hp1 hγ hBm hBc Fve
        (fun M hM => mem_smallOrMediumPatterns.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).1)
        (fun M hM => (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).2.1)
        (fun M hM => congrArg Prod.snd (Finset.mem_filter.mp hM).2)
      -- Potential bound from `M₀`: `α ≤ v - (2 / (k - 1)) * e`.
      have hpot : α ≤ (v : ℝ) - (2 / ((k : ℝ) - 1)) * (e : ℝ) := by
        have h := hα M₀ hM₀sm hM₀ms.2.1 hM₀ms.2.2
        unfold thresholdPotential at h
        rwa [hM₀v, hM₀e] at h
      -- Now combine!
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hp_e_pos : 0 < p ^ e := pow_pos hp0 e
      have hFcard_ub : (Fve.card : ℝ) ≤ (2 ^ (E + 2) * γ) ^ E * (p ^ e)⁻¹ := by
        have h1 : (Fve.card : ℝ) ≤ (2 ^ (e + 2) * γ) ^ e * (p ^ e)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hp_e_pos]; exact h69
        have h2 : (2 ^ (e + 2) * γ) ^ e ≤ (2 ^ (E + 2) * γ) ^ E := by
          have hb1 : (1 : ℝ) ≤ 2 ^ (e + 2) * γ := by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (e + 2) := one_le_pow₀ (by norm_num)
            nlinarith
          have hb_le : 2 ^ (e + 2) * γ ≤ 2 ^ (E + 2) * γ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith)
          exact le_trans (pow_le_pow_left₀ (by linarith) hb_le e)
            (pow_le_pow_right₀ (le_trans hb1 hb_le) he_le)
        exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (le_of_lt hp_e_pos)))
      have hpe_inv : (p ^ e)⁻¹ * ((n : ℝ) ^ v)⁻¹ ≤ (max 1 c₀⁻¹) ^ E * (n : ℝ) ^ (-α) := by
        rw [hpeq, mul_pow, mul_inv]
        have hcinv : (c₀ ^ e)⁻¹ ≤ (max 1 c₀⁻¹) ^ E := by
          rw [← inv_pow]
          exact le_trans
            (pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hc₀)) (le_max_right 1 c₀⁻¹) e)
            (pow_le_pow_right₀ (le_max_left 1 c₀⁻¹) he_le)
        have hnpow_eq : (((n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))) ^ e)⁻¹ * ((n : ℝ) ^ v)⁻¹ =
            (n : ℝ) ^ (-((v : ℝ) - (2 / ((k : ℝ) - 1)) * (e : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast (n : ℝ) v,
            ← Real.rpow_mul (le_of_lt hn_pos), ← Real.rpow_neg (le_of_lt hn_pos),
            ← Real.rpow_neg (le_of_lt hn_pos), ← Real.rpow_add hn_pos]
          congr 1; ring
        have hnpow_le : (n : ℝ) ^ (-((v : ℝ) - (2 / ((k : ℝ) - 1)) * (e : ℝ))) ≤ (n : ℝ) ^ (-α) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        calc (c₀ ^ e)⁻¹ * (((n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))) ^ e)⁻¹ * ((n : ℝ) ^ v)⁻¹
            = (c₀ ^ e)⁻¹ * ((((n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1))) ^ e)⁻¹ * ((n : ℝ) ^ v)⁻¹) := by
              ring
          _ = (c₀ ^ e)⁻¹ * (n : ℝ) ^ (-((v : ℝ) - (2 / ((k : ℝ) - 1)) * (e : ℝ))) := by
              rw [hnpow_eq]
          _ ≤ (max 1 c₀⁻¹) ^ E * (n : ℝ) ^ (-α) :=
              mul_le_mul hcinv hnpow_le (Real.rpow_nonneg (le_of_lt hn_pos) _)
                (pow_nonneg (le_trans zero_le_one (le_max_left 1 c₀⁻¹)) _)
      have hkv_le : (k : ℝ) ^ v ≤ (k : ℝ) ^ k := pow_le_pow_right₀ hk_ge1 hv_le
      calc ∑ M ∈ Fve, randomCliqueProb n k (fun G => containsEdges M G)
          ≤ ∑ _M ∈ Fve, ((k : ℝ) / (n : ℝ)) ^ v := Finset.sum_le_sum heach
        _ = (Fve.card : ℝ) * (((k : ℝ) ^ v) * ((n : ℝ) ^ v)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul, div_pow, div_eq_mul_inv]
        _ ≤ ((2 ^ (E + 2) * γ) ^ E * (p ^ e)⁻¹) * (((k : ℝ) ^ v) * ((n : ℝ) ^ v)⁻¹) :=
            mul_le_mul_of_nonneg_right hFcard_ub
              (mul_nonneg (pow_nonneg (by linarith) _) (inv_nonneg.mpr (pow_nonneg (le_of_lt hn_pos) _)))
        _ = (2 ^ (E + 2) * γ) ^ E * ((p ^ e)⁻¹ * ((n : ℝ) ^ v)⁻¹) * (k : ℝ) ^ v := by ring
        _ ≤ (2 ^ (E + 2) * γ) ^ E * ((max 1 c₀⁻¹) ^ E * (n : ℝ) ^ (-α)) * (k : ℝ) ^ k := by
            have hA0 : 0 ≤ (2 ^ (E + 2) * γ) ^ E :=
              pow_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (by linarith)) _
            have hB0 : 0 ≤ (p ^ e)⁻¹ * ((n : ℝ) ^ v)⁻¹ :=
              mul_nonneg (inv_nonneg.mpr (le_of_lt hp_e_pos))
                (inv_nonneg.mpr (pow_nonneg (le_of_lt hn_pos) _))
            have hC0 : 0 ≤ (k : ℝ) ^ v := pow_nonneg (by linarith) _
            have hstep := mul_le_mul_of_nonneg_left hpe_inv hA0
            exact mul_le_mul hstep hkv_le hC0 (mul_nonneg hA0
              (mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left 1 c₀⁻¹)) _)
                (Real.rpow_nonneg (le_of_lt hn_pos) _)))
        _ = W := by dsimp only [W]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hFne
      change (∑ M ∈ Fve, randomCliqueProb n k fun G => containsEdges M G) ≤ W
      rw [hFne, Finset.sum_empty]
      dsimp only [W]
      have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact mul_nonneg (mul_nonneg (mul_nonneg
        (pow_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (by linarith)) _)
        (pow_nonneg (le_trans zero_le_one (le_max_left 1 c₀⁻¹)) _))
        (pow_nonneg (Nat.cast_nonneg k) _))
        (Real.rpow_nonneg hn_pos _)
  calc randomCliqueProb n k (fun G =>
        ∃ M : Finset (UndirEdge n), IsSmallOrMedium k M ∧ IsMinterm B M ∧ Pred M ∧ containsEdges M G)
      ≤ ∑ M ∈ Ms, randomCliqueProb n k (fun G => containsEdges M G) := hunion
    _ ≤ ∑ _ve ∈ pairs, W := hstrat
    _ = (pairs.card : ℝ) * W := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((k + 1 : Nat) : ℝ) * ((k.choose 2 + 1 : Nat) : ℝ) *
          (2 ^ (k.choose 2 + 2) * γ) ^ (k.choose 2) *
          (max 1 c₀⁻¹) ^ (k.choose 2) * (k : ℝ) ^ k * (n : ℝ) ^ (-α) := by
        simp only [pairs, Finset.card_product, Finset.card_range, Nat.cast_mul, W, E]; ring

/-- Closed-trimmed approximator pair `(closedFn, trimmedFn)` maintained at each wire/gate of a
monotone circuit. -/
structure GateApprox (n : Nat) where
  closed : UGraph n → Bool
  trimmed : UGraph n → Bool

/-- Validity invariant for a `GateApprox`: `closed` is monotone and Rossman-closed with only
small-or-medium minterms, and `trimmed = smallTrim n k closed`. -/
def GateApprox.Valid {n : Nat} (k : Nat) (p γ : ℝ) (A : GateApprox n) : Prop :=
  IsMonoGraphFn A.closed ∧
    IsClosedFn n k p γ A.closed ∧
    (∀ M, IsMinterm A.closed M → IsSmallOrMedium k M) ∧
    A.trimmed = smallTrim n k A.closed

/-- Approximator of a `MonoWire (n * n)` relative to previously approximated gates `approxs`. -/
noncomputable def approxWire (n k : Nat) (approxs : List (GateApprox n)) :
    MonoWire (n * n) → GateApprox n
  | .const false => ⟨fun _ => false, smallTrim n k (fun _ => false)⟩
  | .const true => ⟨fun _ => true, smallTrim n k (fun _ => true)⟩
  | .var x =>
      let u := edgeSrc x
      let v := edgeDst x
      if h : u = v then
        ⟨fun _ => false, smallTrim n k (fun _ => false)⟩
      else
        let e := mkUndirEdge u v h
        ⟨fun G => G e, smallTrim n k (fun G => G e)⟩
  | .gate idx => approxs.getD idx ⟨fun _ => false, smallTrim n k (fun _ => false)⟩

/-- Approximator of a `MonoGate (n * n)`: combine the two trimmed inputs, apply Rossman closure
`closureFn`, and trim back to small patterns via `smallTrim`. -/
noncomputable def approxGate (n k : Nat) (p γ : ℝ) (approxs : List (GateApprox n)) :
    MonoGate (n * n) → GateApprox n
  | .and l r =>
      let al := approxWire n k approxs l
      let ar := approxWire n k approxs r
      let raw := fun G => al.trimmed G && ar.trimmed G
      let cl := closureFn n k p γ raw
      ⟨cl, smallTrim n k cl⟩
  | .or l r =>
      let al := approxWire n k approxs l
      let ar := approxWire n k approxs r
      let raw := fun G => al.trimmed G || ar.trimmed G
      let cl := closureFn n k p γ raw
      ⟨cl, smallTrim n k cl⟩

/-- Sequentially approximate a list of `MonoGate (n * n)` gates. -/
noncomputable def evalApproxGates (n k : Nat) (p γ : ℝ) (gs : List (MonoGate (n * n)))
    (acc : List (GateApprox n)) : List (GateApprox n) :=
  gs.foldl (fun approxs g => approxs ++ [approxGate n k p γ approxs g]) acc

/-- Output approximator of a `MonotoneCircuit (n * n)`. -/
noncomputable def approxCircuit (n k : Nat) (p γ : ℝ) (C : MonotoneCircuit (n * n)) :
    GateApprox n :=
  approxWire n k (evalApproxGates n k p γ C.gates []) C.output

/-- Length of `evalApproxGates` equals `acc.length + gs.length`. -/
theorem evalApproxGates_length (n k : Nat) (p γ : ℝ) (gs : List (MonoGate (n * n)))
    (acc : List (GateApprox n)) :
    (evalApproxGates n k p γ gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons g gs ih =>
      simp only [evalApproxGates, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Prefix entries `i < acc.length` are preserved by `evalApproxGates`. -/
theorem evalApproxGates_getElem?_prefix (n k : Nat) (p γ : ℝ) (gs : List (MonoGate (n * n)))
    (acc : List (GateApprox n)) (i : Nat) (hi : i < acc.length) :
    let res := evalApproxGates n k p γ gs acc
    res[i]? = acc[i]? := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (acc ++ [approxGate n k p γ acc g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [evalApproxGates, List.foldl_cons] at ih ⊢
      rw [ih _ hi', List.getElem?_append_left hi]

/-- Validity of `approxWire` on constants, variables, and valid gate indices (`4 ≤ k`, `p + e^{-γ} < 1`). -/
theorem approxWire_valid {n k : Nat} {p γ : ℝ} (hk : 4 ≤ k)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 1 ≤ γ) (hgap : p + Real.exp (-γ) < 1)
    {approxs : List (GateApprox n)} (hacc : ∀ A ∈ approxs, A.Valid k p γ)
    {w : MonoWire (n * n)} (hw : w.valid approxs.length = true) :
    (approxWire n k approxs w).Valid k p γ := by
  have hfalse_valid : (⟨fun _ => false, smallTrim n k (fun _ => false)⟩ : GateApprox n).Valid k p γ :=
    ⟨fun _ _ _ h => Bool.noConfusion h, isClosedFn_false n k (by linarith),
      fun M hM => False.elim (Bool.noConfusion hM.1), rfl⟩
  cases w with
  | const b =>
      cases b
      · exact hfalse_valid
      · refine ⟨fun _ _ _ _ => rfl, isClosedFn_true n k p γ, fun M hM => ?_, rfl⟩
        by_cases hMe : M = ∅
        · rw [hMe]; exact Or.inl (isSmallPattern_empty k)
        · exfalso
          have hss : (∅ : Finset (UndirEdge n)) ⊂ M :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset M, fun h => hMe h.symm⟩
          exact Bool.noConfusion (hM.2 ∅ hss)
  | var x =>
      unfold approxWire
      dsimp only
      split_ifs with hdiag
      · exact hfalse_valid
      · let e := mkUndirEdge (edgeSrc x) (edgeDst x) hdiag
        refine ⟨fun G₁ G₂ hle h1 => hle e h1, isClosedFn_edge hp0 hp1 hgap e, fun M hM => ?_, rfl⟩
        have heM : e ∈ M := by
          have h1 := hM.1
          simp only [edgesToGraph, decide_eq_true_eq] at h1
          exact h1
        have heq : ({e} : Finset (UndirEdge n)) = M := by
          by_contra hne
          have hss : ({e} : Finset (UndirEdge n)) ⊂ M :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr heM, hne⟩
          have hfl := hM.2 {e} hss
          simp only [edgesToGraph, Finset.mem_singleton, decide_eq_false_iff_not] at hfl
          exact hfl rfl
        rw [← heq]
        exact Or.inl (isSmallPattern_singleton hk e)
  | gate idx =>
      unfold approxWire
      dsimp only
      have hidx : idx < approxs.length := of_decide_eq_true hw
      have hget : approxs.getD idx ⟨fun _ => false, smallTrim n k (fun _ => false)⟩ = approxs[idx] := by
        simp [List.getD, hidx]
      rw [hget]
      exact hacc approxs[idx] (List.getElem_mem hidx)

/-- Validity of `approxGate` given valid prefix `approxs`. -/
theorem approxGate_valid {n k : Nat} {p γ : ℝ} (hk : 4 ≤ k)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ : 1 ≤ γ) (hgap : p + Real.exp (-γ) < 1)
    {approxs : List (GateApprox n)} (hacc : ∀ A ∈ approxs, A.Valid k p γ)
    {g : MonoGate (n * n)} (hg : g.valid approxs.length = true) :
    (approxGate n k p γ approxs g).Valid k p γ := by
  cases g with
  | and l r =>
      simp only [MonoGate.valid, Bool.and_eq_true] at hg
      have hl := approxWire_valid hk hp0 hp1 hγ hgap hacc hg.1
      have hr := approxWire_valid hk hp0 hp1 hγ hgap hacc hg.2
      let al := approxWire n k approxs l
      let ar := approxWire n k approxs r
      let raw : UGraph n → Bool := fun G => al.trimmed G && ar.trimmed G
      have hraw_mono : IsMonoGraphFn raw := by
        intro G₁ G₂ hle h1
        rw [Bool.and_eq_true] at h1 ⊢
        rw [hl.2.2.2, hr.2.2.2] at h1 ⊢
        exact ⟨smallTrim_mono_fn n k _ G₁ G₂ hle h1.1, smallTrim_mono_fn n k _ G₁ G₂ hle h1.2⟩
      have hraw_min : ∀ M, IsMinterm raw M → IsSmallOrMedium k M := by
        intro M hM
        have hM1 := (Bool.and_eq_true _ _).mp hM.1
        obtain ⟨M₁, hM₁sub, hM₁min⟩ := exists_minterm_subset al.trimmed hM1.1
        obtain ⟨M₂, hM₂sub, hM₂min⟩ := exists_minterm_subset ar.trimmed hM1.2
        rw [graphEdges_edgesToGraph] at hM₁sub hM₂sub
        have h1s : IsSmallPattern k M₁ := by
          rw [hl.2.2.2] at hM₁min; exact (minterm_of_smallTrim hl.1 hM₁min).1
        have h2s : IsSmallPattern k M₂ := by
          rw [hr.2.2.2] at hM₂min; exact (minterm_of_smallTrim hr.1 hM₂min).1
        have hunion_sub : M₁ ∪ M₂ ⊆ M := Finset.union_subset hM₁sub hM₂sub
        have hunion_tr : raw (edgesToGraph (M₁ ∪ M₂)) = true := by
          rw [Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · rw [hl.2.2.2] at hM₁min ⊢
            exact smallTrim_mono_fn n k _ _ _
              ((graphLe_edgesToGraph_edgesToGraph M₁ (M₁ ∪ M₂)).mpr Finset.subset_union_left) hM₁min.1
          · rw [hr.2.2.2] at hM₂min ⊢
            exact smallTrim_mono_fn n k _ _ _
              ((graphLe_edgesToGraph_edgesToGraph M₂ (M₁ ∪ M₂)).mpr Finset.subset_union_right) hM₂min.1
        have heq : M₁ ∪ M₂ = M := by
          by_contra hne
          have hfl := hM.2 (M₁ ∪ M₂) (Finset.ssubset_iff_subset_ne.mpr ⟨hunion_sub, hne⟩)
          rw [hunion_tr] at hfl
          exact Bool.noConfusion hfl
        rw [← heq]
        exact isSmallOrMedium_union_small h1s h2s
      exact ⟨closureFn_mono_fn hraw_mono, isClosedFn_closureFn n k p γ raw,
        closureFn_minterms_smallOrMedium hraw_min, rfl⟩
  | or l r =>
      simp only [MonoGate.valid, Bool.and_eq_true] at hg
      have hl := approxWire_valid hk hp0 hp1 hγ hgap hacc hg.1
      have hr := approxWire_valid hk hp0 hp1 hγ hgap hacc hg.2
      let al := approxWire n k approxs l
      let ar := approxWire n k approxs r
      let raw : UGraph n → Bool := fun G => al.trimmed G || ar.trimmed G
      have hraw_mono : IsMonoGraphFn raw := by
        intro G₁ G₂ hle h1
        rw [Bool.or_eq_true] at h1 ⊢
        rw [hl.2.2.2, hr.2.2.2] at h1 ⊢
        exact h1.elim (fun h => Or.inl (smallTrim_mono_fn n k _ G₁ G₂ hle h))
          (fun h => Or.inr (smallTrim_mono_fn n k _ G₁ G₂ hle h))
      have hraw_min : ∀ M, IsMinterm raw M → IsSmallOrMedium k M := by
        intro M hM
        rcases (Bool.or_eq_true _ _).mp hM.1 with h1 | h2
        · have hMmin1 : IsMinterm al.trimmed M := by
            refine ⟨h1, fun M' hss => (Bool.or_eq_false_iff.mp (hM.2 M' hss)).1⟩
          rw [hl.2.2.2] at hMmin1
          exact Or.inl (minterm_of_smallTrim hl.1 hMmin1).1
        · have hMmin2 : IsMinterm ar.trimmed M := by
            refine ⟨h2, fun M' hss => (Bool.or_eq_false_iff.mp (hM.2 M' hss)).2⟩
          rw [hr.2.2.2] at hMmin2
          exact Or.inl (minterm_of_smallTrim hr.1 hMmin2).1
      exact ⟨closureFn_mono_fn hraw_mono, isClosedFn_closureFn n k p γ raw,
        closureFn_minterms_smallOrMedium hraw_min, rfl⟩

/-- Exact wire agreement for non-gate wires: constants and input edge variables are approximated
with ZERO error on every graph `G`. -/
theorem approxWire_exact_base {n k : Nat} (hk : 4 ≤ k) (approxs : List (GateApprox n))
    (G : UGraph n) (vals : List Bool) :
    ∀ w : MonoWire (n * n), (∀ idx, w ≠ .gate idx) →
      (approxWire n k approxs w).trimmed G = w.eval (graphToAssign G) vals := by
  classical
  intro w hng
  cases w with
  | const b =>
      cases b
      · unfold approxWire smallTrim MonoWire.eval
        simp
      · unfold approxWire smallTrim MonoWire.eval
        rw [decide_eq_true_eq]
        exact ⟨∅, mem_smallOrMediumPatterns.mpr (Or.inl (isSmallPattern_empty k)),
          isSmallPattern_empty k, rfl, fun e he => False.elim (Finset.notMem_empty e he)⟩
  | var x =>
      unfold approxWire MonoWire.eval graphToAssign
      dsimp only
      split_ifs with hdiag
      · unfold smallTrim; simp
      · let e := mkUndirEdge (edgeSrc x) (edgeDst x) hdiag
        unfold smallTrim
        cases hGe : G e
        · rw [decide_eq_false_iff_not]
          rintro ⟨H, _, _, hBH, hHG⟩
          have heH : e ∈ H := by
            simp only [edgesToGraph, decide_eq_true_eq] at hBH
            exact hBH
          have := hHG e heH
          rw [hGe] at this
          exact Bool.noConfusion this
        · rw [decide_eq_true_eq]
          refine ⟨{e}, mem_smallOrMediumPatterns.mpr (Or.inl (isSmallPattern_singleton hk e)),
            isSmallPattern_singleton hk e, ?_,
            fun e' he' => by rw [Finset.mem_singleton.mp he']; exact hGe⟩
          simp [edgesToGraph, e]
  | gate idx => exact False.elim (hng idx rfl)

/-- **Master Circuit Approximation Theorem (`rossman_circuit_approx_master`):**
For any well-formed `C : MonotoneCircuit (n * n)` (`4 ≤ k ≤ n`, `p = c₀ * n ^ (-2/(k-1))`,
`0 < c₀`, `0 < p ≤ 1`, `1 ≤ γ`, `p + exp(-γ) < 1`), letting `A := approxCircuit n k p γ C` and
`M_coeff := (k + 1) * (C(k,2) + 1) * (2^(C(k,2)+2) * γ)^C(k,2) * (max 1 c₀⁻¹)^C(k,2) * k^k`:
1. **Global False-Positive Bound on `G(n, p)`:**
   `erProb n p (fun G => A.trimmed G = true ∧ C.eval (graphToAssign G) = false) ≤ C.size * |P_SM| * exp(-γ)`.
2. **Global False-Negative Bound on Uniform `k`-Cliques:**
   `randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true ∧ A.trimmed K = false)`
   is at most `C.size * M_coeff * n ^ (-(k + 1) / 4)`.
3. **Final Approximator Dichotomy:**
   - Either `A.trimmed (edgesToGraph ∅) = true`, in which case `∀ G, A.trimmed G = true`
     (so `erProb n p (C(G) = false) ≤ C.size * |P_SM| * exp(-γ)`),
   - Or `A.trimmed (edgesToGraph ∅) = false`, in which case
     `randomCliqueProb n k (fun K => A.trimmed K = true) ≤ M_coeff * n ^ (-4 / 3)`. -/
theorem rossman_circuit_approx_master {n k : Nat} (hk : 4 ≤ k) (hkn : k ≤ n)
    {c₀ p γ : ℝ} (hc₀ : 0 < c₀) (hp0 : 0 < p) (hp1 : p ≤ 1) (hγ : 1 ≤ γ)
    (hgap : p + Real.exp (-γ) < 1)
    (hpeq : p = c₀ * (n : ℝ) ^ (-(2 : ℝ) / ((k : ℝ) - 1)))
    (C : MonotoneCircuit (n * n)) (hWF : C.WellFormed) :
    let A := approxCircuit n k p γ C
    let Mcoeff : ℝ :=
      ((k + 1 : Nat) : ℝ) * ((k.choose 2 + 1 : Nat) : ℝ) *
        (2 ^ (k.choose 2 + 2) * γ) ^ (k.choose 2) *
        (max 1 c₀⁻¹) ^ (k.choose 2) * (k : ℝ) ^ k
    erProb n p (fun G => A.trimmed G = true ∧ C.eval (graphToAssign G) = false) ≤
        (C.size : ℝ) * ((smallOrMediumPatterns n k).card : ℝ) * Real.exp (-γ) ∧
      randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true ∧ A.trimmed K = false) ≤
        (C.size : ℝ) * Mcoeff * (n : ℝ) ^ (-(((k : ℝ) + 1) / 4)) ∧
      ((∀ G : UGraph n, A.trimmed G = true) ∨
        randomCliqueProb n k (fun K => A.trimmed K = true) ≤ Mcoeff * (n : ℝ) ^ (-(4 : ℝ) / 3)) := by
  classical
  intro A Mcoeff
  -- Build prefix invariants along `gs = C.gates.take m` for `m ≤ C.gates.length`!
  let prefApproxs (m : Nat) : List (GateApprox n) :=
    evalApproxGates n k p γ (C.gates.take m) []
  let prefVals (G : UGraph n) (m : Nat) : List Bool :=
    evalMonoGates (graphToAssign G) (C.gates.take m) []
  have hlenA : ∀ m ≤ C.gates.length, (prefApproxs m).length = m := by
    intro m hm
    simp [prefApproxs, evalApproxGates_length, List.length_take, Nat.min_eq_left hm]
  have hlenV : ∀ G m, m ≤ C.gates.length → (prefVals G m).length = m := by
    intro G m hm
    simp [prefVals, evalMonoGates_length, List.length_take, Nat.min_eq_left hm]
  -- Gate `i < m` has exact value in `prefApproxs m` and `prefVals G m` independent of `m`.
  have hstep_take : ∀ (m : Nat) (hm : m < C.gates.length),
      C.gates.take (m + 1) = C.gates.take m ++ [C.gates[m]] := fun m hm =>
    List.take_succ_eq_append_getElem hm
  have hprefA_step : ∀ (m : Nat) (hm : m < C.gates.length),
      prefApproxs (m + 1) = prefApproxs m ++ [approxGate n k p γ (prefApproxs m) C.gates[m]] := by
    intro m hm
    simp only [prefApproxs, hstep_take m hm, evalApproxGates, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
  have hprefV_step : ∀ (G : UGraph n) (m : Nat) (hm : m < C.gates.length),
      prefVals G (m + 1) =
        prefVals G m ++ [C.gates[m].eval (graphToAssign G) (prefVals G m)] := by
    intro G m hm
    simp only [prefVals, hstep_take m hm, evalMonoGates, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
  -- Validity of all prefix approximators by induction on `m`.
  have hvalid_pref : ∀ m ≤ C.gates.length, ∀ X ∈ prefApproxs m, X.Valid k p γ := by
    intro m
    induction m with
    | zero => intro _ X hX; simp [prefApproxs, evalApproxGates] at hX
    | succ m ih =>
        intro hm X hX
        have hm' : m < C.gates.length := Nat.lt_of_succ_le hm
        rw [hprefA_step m hm', List.mem_append, List.mem_singleton] at hX
        rcases hX with hprev | rfl
        · exact ih (Nat.le_of_lt hm') X hprev
        · have hg : C.gates[m].valid (prefApproxs m).length = true := by
            rw [hlenA m (Nat.le_of_lt hm')]; exact hWF.2 m hm'
          exact approxGate_valid hk (le_of_lt hp0) hp1 hγ hgap (ih (Nat.le_of_lt hm')) hg
  -- Define per-gate local FP/FN predicates for `i < C.gates.length`.
  let localRaw (i : Nat) (hi : i < C.gates.length) (G : UGraph n) : Bool :=
    match C.gates[i] with
    | .and l r => (approxWire n k (prefApproxs i) l).trimmed G &&
        (approxWire n k (prefApproxs i) r).trimmed G
    | .or l r => (approxWire n k (prefApproxs i) l).trimmed G ||
        (approxWire n k (prefApproxs i) r).trimmed G
  let gateA (i : Nat) (hi : i < C.gates.length) : GateApprox n :=
    approxGate n k p γ (prefApproxs i) C.gates[i]
  let localFP (i : Nat) (G : UGraph n) : Prop :=
    ∃ hi : i < C.gates.length, (gateA i hi).trimmed G = true ∧ localRaw i hi G = false
  let localFN (i : Nat) (K : UGraph n) : Prop :=
    ∃ hi : i < C.gates.length, localRaw i hi K = true ∧ (gateA i hi).trimmed K = false
  -- Prefix lookup helpers.
  have hgetA : ∀ (m i : Nat) (him : i < m) (hm : m ≤ C.gates.length),
      let res := prefApproxs m
      res[i]? = some (gateA i (Nat.lt_of_lt_of_le him hm)) := by
    intro m
    induction m with
    | zero => intro i him; omega
    | succ m ih =>
        intro i him hm
        dsimp only
        have hm' : m < C.gates.length := Nat.lt_of_succ_le hm
        rw [hprefA_step m hm']
        rcases Nat.lt_succ_iff_lt_or_eq.mp him with hlt | rfl
        · rw [List.getElem?_append_left (by rw [hlenA m (Nat.le_of_lt hm')]; exact hlt)]
          exact ih i hlt (Nat.le_of_lt hm')
        · rw [List.getElem?_append_right (by rw [hlenA i (Nat.le_of_lt hm')])]
          simp [hlenA i (Nat.le_of_lt hm'), gateA]
  have hgetV : ∀ (G : UGraph n) (m i : Nat) (him : i < m) (hm : m ≤ C.gates.length),
      let res := prefVals G m
      res[i]? = some (C.gates[i].eval (graphToAssign G) (prefVals G i)) := by
    intro G m
    induction m with
    | zero => intro i him; omega
    | succ m ih =>
        intro i him hm
        dsimp only
        have hm' : m < C.gates.length := Nat.lt_of_succ_le hm
        rw [hprefV_step G m hm']
        rcases Nat.lt_succ_iff_lt_or_eq.mp him with hlt | rfl
        · rw [List.getElem?_append_left (by rw [hlenV G m (Nat.le_of_lt hm')]; exact hlt)]
          exact ih i hlt (Nat.le_of_lt hm')
        · rw [List.getElem?_append_right (by rw [hlenV G i (Nat.le_of_lt hm')])]
          simp [hlenV G i (Nat.le_of_lt hm')]
  -- Key deterministic implication: if no gate `< m` has `localFP`, then for every valid wire
  -- `w` (index `< m`), `approxWire(w).trimmed G = true → w.eval G (prefVals G m) = true`!
  have hnoFP_wire : ∀ (G : UGraph n) (m : Nat) (hm : m ≤ C.gates.length),
      (∀ i < m, ¬ localFP i G) →
      ∀ (w : MonoWire (n * n)), w.valid m = true →
        (approxWire n k (prefApproxs m) w).trimmed G = true →
        w.eval (graphToAssign G) (prefVals G m) = true := by
    intro G m
    induction m with
    | zero =>
        intro _ _ w hw htr
        cases w with
        | const _ => rw [← approxWire_exact_base hk _ G _ _ (fun _ h => by cases h)]; exact htr
        | var _ => rw [← approxWire_exact_base hk _ G _ _ (fun _ h => by cases h)]; exact htr
        | gate idx => simp [MonoWire.valid] at hw
    | succ m ih =>
        intro hm hnoFP w hw htr
        have hm' : m < C.gates.length := Nat.lt_of_succ_le hm
        cases w with
        | const _ => rw [← approxWire_exact_base hk _ G _ _ (fun _ h => by cases h)]; exact htr
        | var _ => rw [← approxWire_exact_base hk _ G _ _ (fun _ h => by cases h)]; exact htr
        | gate idx =>
            have hidx : idx < m + 1 := of_decide_eq_true hw
            have hidxL : idx < C.gates.length := Nat.lt_of_lt_of_le hidx hm
            have hAget : approxWire n k (prefApproxs (m + 1)) (.gate idx) = gateA idx hidxL := by
              unfold approxWire
              simp [List.getD, hgetA (m + 1) idx hidx hm]
            have hVget : (MonoWire.gate idx).eval (graphToAssign G) (prefVals G (m + 1)) =
                C.gates[idx].eval (graphToAssign G) (prefVals G idx) := by
              simp [MonoWire.eval, List.getD, hgetV G (m + 1) idx hidx hm]
            rw [hAget] at htr
            rw [hVget]
            -- Since `¬ localFP idx G`, `localRaw idx hidxL G = true`!
            have hraw_tr : localRaw idx hidxL G = true := by
              cases h : localRaw idx hidxL G
              · exfalso; exact hnoFP idx hidx ⟨hidxL, htr, h⟩
              · rfl
            -- Lift from `localRaw idx` to `C.gates[idx].eval` via `ih` on `idx ≤ m`!
            have hidx_le : idx ≤ m := Nat.lt_succ_iff.mp hidx
            have hih_idx : ∀ (w' : MonoWire (n * n)), w'.valid idx = true →
                (approxWire n k (prefApproxs idx) w').trimmed G = true →
                w'.eval (graphToAssign G) (prefVals G idx) = true := by
              -- Use strong induction via `hgetA`/`hgetV` on `m`!
              intro w' hw' htr'
              have hw'm : w'.valid m = true := MonoWire.valid_mono hidx_le hw'
              have hAeq : approxWire n k (prefApproxs m) w' = approxWire n k (prefApproxs idx) w' := by
                cases w' with
                | const b => cases b <;> rfl
                | var _ => rfl
                | gate j =>
                    have hj : j < idx := of_decide_eq_true hw'
                    unfold approxWire
                    simp [List.getD, hgetA m j (Nat.lt_of_lt_of_le hj hidx_le) (Nat.le_of_lt hm'),
                      hgetA idx j hj (Nat.le_of_lt hidxL)]
              have hVeq : w'.eval (graphToAssign G) (prefVals G m) =
                  w'.eval (graphToAssign G) (prefVals G idx) := by
                cases w' with
                | const _ => rfl
                | var _ => rfl
                | gate j =>
                    have hj : j < idx := of_decide_eq_true hw'
                    simp [MonoWire.eval, List.getD,
                      hgetV G m j (Nat.lt_of_lt_of_le hj hidx_le) (Nat.le_of_lt hm'),
                      hgetV G idx j hj (Nat.le_of_lt hidxL)]
              rw [← hVeq]
              exact ih (Nat.le_of_lt hm') (fun i hi => hnoFP i (Nat.lt_succ_of_lt hi)) w' hw'm
                (by rw [hAeq]; exact htr')
            have hgval := hWF.2 idx hidxL
            dsimp only [localRaw] at hraw_tr
            cases hgi : C.gates[idx] with
            | and l r =>
                rw [hgi] at hraw_tr hgval
                simp only [MonoGate.valid, Bool.and_eq_true] at hgval hraw_tr
                simp only [MonoGate.eval, Bool.and_eq_true]
                exact ⟨hih_idx l hgval.1 hraw_tr.1, hih_idx r hgval.2 hraw_tr.2⟩
            | or l r =>
                rw [hgi] at hraw_tr hgval
                simp only [MonoGate.valid, Bool.and_eq_true] at hgval
                simp only [Bool.or_eq_true] at hraw_tr
                simp only [MonoGate.eval, Bool.or_eq_true]
                exact hraw_tr.elim (fun h => Or.inl (hih_idx l hgval.1 h))
                  (fun h => Or.inr (hih_idx r hgval.2 h))
  -- Symmetrically: if no gate `< m` has `localFN`, then for every valid wire `w` (index `< m`),
  -- `w.eval K (prefVals K m) = true → approxWire(w).trimmed K = true`!
  have hnoFN_wire : ∀ (K : UGraph n) (m : Nat) (hm : m ≤ C.gates.length),
      (∀ i < m, ¬ localFN i K) →
      ∀ (w : MonoWire (n * n)), w.valid m = true →
        w.eval (graphToAssign K) (prefVals K m) = true →
        (approxWire n k (prefApproxs m) w).trimmed K = true := by
    intro K m
    induction m with
    | zero =>
        intro _ _ w hw htr
        cases w with
        | const _ => rw [approxWire_exact_base hk _ K _ _ (fun _ h => by cases h)]; exact htr
        | var _ => rw [approxWire_exact_base hk _ K _ _ (fun _ h => by cases h)]; exact htr
        | gate idx => simp [MonoWire.valid] at hw
    | succ m ih =>
        intro hm hnoFN w hw htr
        have hm' : m < C.gates.length := Nat.lt_of_succ_le hm
        cases w with
        | const _ => rw [approxWire_exact_base hk _ K _ _ (fun _ h => by cases h)]; exact htr
        | var _ => rw [approxWire_exact_base hk _ K _ _ (fun _ h => by cases h)]; exact htr
        | gate idx =>
            have hidx : idx < m + 1 := of_decide_eq_true hw
            have hidxL : idx < C.gates.length := Nat.lt_of_lt_of_le hidx hm
            have hAget : approxWire n k (prefApproxs (m + 1)) (.gate idx) = gateA idx hidxL := by
              unfold approxWire
              simp [List.getD, hgetA (m + 1) idx hidx hm]
            have hVget : (MonoWire.gate idx).eval (graphToAssign K) (prefVals K (m + 1)) =
                C.gates[idx].eval (graphToAssign K) (prefVals K idx) := by
              simp [MonoWire.eval, List.getD, hgetV K (m + 1) idx hidx hm]
            rw [hAget]
            rw [hVget] at htr
            have hidx_le : idx ≤ m := Nat.lt_succ_iff.mp hidx
            have hih_idx : ∀ (w' : MonoWire (n * n)), w'.valid idx = true →
                w'.eval (graphToAssign K) (prefVals K idx) = true →
                (approxWire n k (prefApproxs idx) w').trimmed K = true := by
              intro w' hw' htr'
              have hw'm : w'.valid m = true := MonoWire.valid_mono hidx_le hw'
              have hAeq : approxWire n k (prefApproxs m) w' = approxWire n k (prefApproxs idx) w' := by
                cases w' with
                | const b => cases b <;> rfl
                | var _ => rfl
                | gate j =>
                    have hj : j < idx := of_decide_eq_true hw'
                    unfold approxWire
                    simp [List.getD, hgetA m j (Nat.lt_of_lt_of_le hj hidx_le) (Nat.le_of_lt hm'),
                      hgetA idx j hj (Nat.le_of_lt hidxL)]
              have hVeq : w'.eval (graphToAssign K) (prefVals K m) =
                  w'.eval (graphToAssign K) (prefVals K idx) := by
                cases w' with
                | const _ => rfl
                | var _ => rfl
                | gate j =>
                    have hj : j < idx := of_decide_eq_true hw'
                    simp [MonoWire.eval, List.getD,
                      hgetV K m j (Nat.lt_of_lt_of_le hj hidx_le) (Nat.le_of_lt hm'),
                      hgetV K idx j hj (Nat.le_of_lt hidxL)]
              rw [← hAeq]
              exact ih (Nat.le_of_lt hm') (fun i hi => hnoFN i (Nat.lt_succ_of_lt hi)) w' hw'm
                (by rw [hVeq]; exact htr')
            have hraw_tr : localRaw idx hidxL K = true := by
              have hgval := hWF.2 idx hidxL
              dsimp only [localRaw]
              cases hgi : C.gates[idx] with
              | and l r =>
                  rw [hgi] at htr hgval
                  simp only [MonoGate.valid, MonoGate.eval, Bool.and_eq_true] at hgval htr ⊢
                  exact ⟨hih_idx l hgval.1 htr.1, hih_idx r hgval.2 htr.2⟩
              | or l r =>
                  rw [hgi] at htr hgval
                  simp only [MonoGate.valid, Bool.and_eq_true] at hgval
                  simp only [MonoGate.eval, Bool.or_eq_true] at htr ⊢
                  exact htr.elim (fun h => Or.inl (hih_idx l hgval.1 h))
                    (fun h => Or.inr (hih_idx r hgval.2 h))
            cases h : (gateA idx hidxL).trimmed K
            · exfalso; exact hnoFN idx hidx ⟨hidxL, hraw_tr, h⟩
            · rfl
  -- Part 1: Global False-Positive bound on `G(n, p)`.
  have hFP_global : erProb n p (fun G => A.trimmed G = true ∧ C.eval (graphToAssign G) = false) ≤
      (C.size : ℝ) * ((smallOrMediumPatterns n k).card : ℝ) * Real.exp (-γ) := by
    have hsub : ∀ G, (A.trimmed G = true ∧ C.eval (graphToAssign G) = false) →
        ∃ i ∈ Finset.range C.gates.length, localFP i G := by
      intro G ⟨hAtr, hCfl⟩
      refine Classical.byContradiction fun hno => ?_
      push Not at hno
      have hno' : ∀ i < C.gates.length, ¬ localFP i G :=
        fun i hi => hno i (Finset.mem_range.mpr hi)
      have hCtr : C.eval (graphToAssign G) = true := by
        have h := hnoFP_wire G C.gates.length (le_refl _) hno' C.output hWF.1
          (by simpa [A, approxCircuit, prefApproxs] using hAtr)
        simpa [MonotoneCircuit.eval, prefVals] using h
      rw [hCtr] at hCfl
      exact Bool.noConfusion hCfl
    have heach_FP : ∀ i ∈ Finset.range C.gates.length,
        erProb n p (localFP i) ≤ ((smallOrMediumPatterns n k).card : ℝ) * Real.exp (-γ) := by
      intro i hi
      have hiL : i < C.gates.length := Finset.mem_range.mp hi
      have hval_i : (gateA i hiL).Valid k p γ := by
        have hmem : gateA i hiL ∈ prefApproxs (i + 1) := by
          rw [hprefA_step i hiL]; simp [gateA]
        exact hvalid_pref (i + 1) hiL _ hmem
      have hcl_eq : (gateA i hiL).closed = closureFn n k p γ (localRaw i hiL) := by
        dsimp only [gateA, localRaw]
        cases C.gates[i] <;> rfl
      have hsub_i : ∀ G, localFP i G →
          closureFn n k p γ (localRaw i hiL) G = true ∧ localRaw i hiL G = false := by
        rintro G ⟨_, htr, hfl⟩
        rw [hval_i.2.2.2] at htr
        have hcl_tr : (gateA i hiL).closed G = true := smallTrim_le hval_i.1 G htr
        rw [hcl_eq] at hcl_tr
        exact ⟨hcl_tr, hfl⟩
      exact le_trans (bernoulliProb_mono (le_of_lt hp0) hp1 hsub_i)
        (closureFn_error_le (le_of_lt hp0) hp1 (localRaw i hiL))
    calc erProb n p (fun G => A.trimmed G = true ∧ C.eval (graphToAssign G) = false)
        ≤ erProb n p (fun G => ∃ i ∈ Finset.range C.gates.length, localFP i G) :=
          bernoulliProb_mono (le_of_lt hp0) hp1 hsub
      _ ≤ ∑ i ∈ Finset.range C.gates.length, erProb n p (localFP i) :=
          bernoulliProb_exists_le (le_of_lt hp0) hp1 _ _
      _ ≤ ∑ _i ∈ Finset.range C.gates.length,
            ((smallOrMediumPatterns n k).card : ℝ) * Real.exp (-γ) := Finset.sum_le_sum heach_FP
      _ = (C.size : ℝ) * ((smallOrMediumPatterns n k).card : ℝ) * Real.exp (-γ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, MonotoneCircuit.size]; ring
  -- Part 2: Global False-Negative bound on uniform `k`-cliques.
  have hFN_global : randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true ∧ A.trimmed K = false) ≤
      (C.size : ℝ) * Mcoeff * (n : ℝ) ^ (-(((k : ℝ) + 1) / 4)) := by
    have hsub : ∀ K, (C.eval (graphToAssign K) = true ∧ A.trimmed K = false) →
        ∃ i ∈ Finset.range C.gates.length, localFN i K := by
      intro K ⟨hCtr, hAfl⟩
      refine Classical.byContradiction fun hno => ?_
      push Not at hno
      have hno' : ∀ i < C.gates.length, ¬ localFN i K :=
        fun i hi => hno i (Finset.mem_range.mpr hi)
      have hAtr : A.trimmed K = true := by
        have h := hnoFN_wire K C.gates.length (le_refl _) hno' C.output hWF.1
          (by simpa [MonotoneCircuit.eval, prefVals] using hCtr)
        simpa [A, approxCircuit, prefApproxs] using h
      rw [hAtr] at hAfl
      exact Bool.noConfusion hAfl
    have hunion_FN : randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true ∧ A.trimmed K = false) ≤
        ∑ i ∈ Finset.range C.gates.length, randomCliqueProb n k (localFN i) :=
      le_trans (randomCliqueProb_mono hsub) (randomCliqueProb_exists_le _ _)
    have heach_FN : ∀ i ∈ Finset.range C.gates.length,
        randomCliqueProb n k (localFN i) ≤ Mcoeff * (n : ℝ) ^ (-(((k : ℝ) + 1) / 4)) := by
      intro i hi
      have hiL : i < C.gates.length := Finset.mem_range.mp hi
      have hval_i : (gateA i hiL).Valid k p γ := by
        have hmem : gateA i hiL ∈ prefApproxs (i + 1) := by
          rw [hprefA_step i hiL]; simp [gateA]
        exact hvalid_pref (i + 1) hiL _ hmem
      have hcl_eq : (gateA i hiL).closed = closureFn n k p γ (localRaw i hiL) := by
        dsimp only [gateA, localRaw]
        cases C.gates[i] <;> rfl
      have hsub_i : ∀ K, localFN i K →
          ∃ M : Finset (UndirEdge n), IsSmallOrMedium k M ∧ IsMinterm (gateA i hiL).closed M ∧
            IsMediumPattern k M ∧ containsEdges M K := by
        rintro K ⟨_, hraw_tr, htrim_fl⟩
        have hcl_tr : (gateA i hiL).closed K = true := by
          rw [hcl_eq]; exact le_closureFn _ K hraw_tr
        rw [hval_i.2.2.2] at htrim_fl
        obtain ⟨M, hmed, hmin, hMK⟩ :=
          exists_medium_minterm_of_trim_diff hval_i.2.2.1 hcl_tr htrim_fl
        exact ⟨M, Or.inr hmed, hmin, hmed, hMK⟩
      have hmono_k : randomCliqueProb n k (localFN i) ≤
          randomCliqueProb n k (fun K => ∃ M : Finset (UndirEdge n),
            IsSmallOrMedium k M ∧ IsMinterm (gateA i hiL).closed M ∧
              IsMediumPattern k M ∧ containsEdges M K) :=
        randomCliqueProb_mono hsub_i
      exact le_trans hmono_k (randomCliqueProb_closed_minterms_le hk hkn hc₀ hp0 hp1 hγ hpeq
        hval_i.1 hval_i.2.1 (IsMediumPattern k) (fun _ _ _ hmed => thresholdPotential_medium_ge hk hmed))
    calc randomCliqueProb n k (fun K => C.eval (graphToAssign K) = true ∧ A.trimmed K = false)
        ≤ ∑ i ∈ Finset.range C.gates.length, randomCliqueProb n k (localFN i) := hunion_FN
      _ ≤ ∑ _i ∈ Finset.range C.gates.length, Mcoeff * (n : ℝ) ^ (-(((k : ℝ) + 1) / 4)) :=
          Finset.sum_le_sum heach_FN
      _ = (C.size : ℝ) * Mcoeff * (n : ℝ) ^ (-(((k : ℝ) + 1) / 4)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, MonotoneCircuit.size]; ring
  -- Part 3: Final Approximator Dichotomy on `A = approxCircuit n k p γ C`.
  have hA_valid : A.Valid k p γ := by
    have hwf_out : C.output.valid (prefApproxs C.gates.length).length = true := by
      rw [hlenA C.gates.length (le_refl _)]; exact hWF.1
    have htake : C.gates.take C.gates.length = C.gates := List.take_length
    simpa [A, approxCircuit, prefApproxs, htake] using
      approxWire_valid hk (le_of_lt hp0) hp1 hγ hgap (hvalid_pref C.gates.length (le_refl _)) hwf_out
  have hdich : (∀ G : UGraph n, A.trimmed G = true) ∨
      randomCliqueProb n k (fun K => A.trimmed K = true) ≤ Mcoeff * (n : ℝ) ^ (-(4 : ℝ) / 3) := by
    cases hempty : A.trimmed (edgesToGraph ∅) with
    | true =>
        left
        intro G
        rw [hA_valid.2.2.2] at hempty ⊢
        refine smallTrim_mono_fn n k A.closed (edgesToGraph ∅) G ?_ hempty
        intro e he; simp [edgesToGraph] at he
    | false =>
        right
        have hsub : ∀ K, A.trimmed K = true →
            ∃ M : Finset (UndirEdge n), IsSmallOrMedium k M ∧ IsMinterm A.closed M ∧
              (M.Nonempty ∧ IsSmallPattern k M) ∧ containsEdges M K := by
          intro K hAK
          obtain ⟨M, hMK, hMmin⟩ := exists_minterm_subset A.trimmed hAK
          rw [hA_valid.2.2.2] at hMmin
          obtain ⟨hMs, hMBmin⟩ := minterm_of_smallTrim hA_valid.1 hMmin
          have hMne : M.Nonempty := by
            by_contra hme
            rw [Finset.not_nonempty_iff_eq_empty] at hme
            subst hme
            have htr : A.trimmed (edgesToGraph ∅) = true := by
              rw [hA_valid.2.2.2]; exact hMmin.1
            rw [htr] at hempty
            exact Bool.noConfusion hempty
          exact ⟨M, Or.inl hMs, hMBmin, ⟨hMne, hMs⟩, (containsEdges_iff_subset M K).mpr hMK⟩
        have hmono_k : randomCliqueProb n k (fun K => A.trimmed K = true) ≤
            randomCliqueProb n k (fun K => ∃ M : Finset (UndirEdge n),
              IsSmallOrMedium k M ∧ IsMinterm A.closed M ∧
                (M.Nonempty ∧ IsSmallPattern k M) ∧ containsEdges M K) :=
          randomCliqueProb_mono hsub
        have hneg : -(4 : ℝ) / 3 = -((4 : ℝ) / 3) := by ring
        rw [hneg]
        exact le_trans hmono_k (randomCliqueProb_closed_minterms_le hk hkn hc₀ hp0 hp1 hγ hpeq
          hA_valid.1 hA_valid.2.1 (fun M => M.Nonempty ∧ IsSmallPattern k M)
          (fun _ _ _ ⟨hne, hs⟩ => thresholdPotential_small_ge hk hne hs))
  exact ⟨hFP_global, hFN_global, hdich⟩

end PNP.RossmanQuasiSunflowersAndBoundedApprox
