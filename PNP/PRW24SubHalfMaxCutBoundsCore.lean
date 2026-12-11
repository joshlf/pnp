/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PRW24ExactMaxCutTreeDimCore
import PNP.LLSZ21LaminarUncrossingCutDimCore
import PNP.RandomizedQueryAndCommCore
import PNP.IK10MomentMethodChernoffCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PRW '24 Module 1B: `< 1/2` Phase-Transition Algorithms (`App E`) & Lower Bounds (`App C`)

This module formalizes Appendices C and E of Orestis Plevrakis, Seyoon Ragavan, and S. Matthew
Weinberg, *On the Cut-Query Complexity of Approximating Max-Cut*, *51st ICALP (2024)*, LIPIcs
Vol. 297, Art. 115, pp. 115:1–115:20 (`https://doi.org/10.4230/LIPIcs.ICALP.2024.115`;
full version `arXiv:2211.04506v3`):

1. **Algorithms for `c ≤ 1/2` (`Appendix E`, `Lemmas E.1, E.3, E.5`, `Cor E.2`, `Thm E.4`):**
   - Proves `lemE1_uniform_cut_expect`, `corE2_rand_half_minus_eps` (`O(1)` randomized
     non-adaptive `(1/2 - ε)`-approximation), `lemE3_cut_cover_exists` via `ik10_hoeffding_lower`,
     repaired `thmE4_det_nonadaptive_half_minus_eps` using unordered `i < j` edge weights together
     with the `K_3` unordered-vs-ordered witness, and `lemE5_det_adaptive_half_greedy` (`5n`-query
     adaptive greedy `(1/2)`-approximation).
2. **Lower Bounds for `c < 1/2` (`Appendix C`, `Theorem C.1`, `Lemma C.2`, `Cors C.3–C.4`):**
   - Proves `lemC2_uncrossed_edge_prob` (guarding `n ≥ 2`), `thmC1_rand_eps_approx_fail_prob` via
     `finite_yao_minimax`, `corC3_det_eps_approx_log_lb` (`≥ log_2 n`), and repaired
     `corC4_rand_eps_approx_prob_lb` separating `p > 1/2` from `0 < p ≤ 1/2`.

## References

- Orestis Plevrakis, Seyoon Ragavan, and S. Matthew Weinberg (2024), *On the Cut-Query Complexity
  of Approximating Max-Cut*, *51st ICALP*, LIPIcs Vol. 297, Art. 115, pp. 115:1–115:20,
  `https://doi.org/10.4230/LIPIcs.ICALP.2024.115`; full version `arXiv:2211.04506v3`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PRW24SubHalfMaxCutBoundsCore

open scoped BigOperators
open PNP.LLSZ21LaminarUncrossingCutDimCore
open PNP.RandomizedQueryAndCommCore
open PNP.IK10MomentMethodChernoffCore
open PNP.PRW24ExactMaxCutTreeDimCore

/-! ## Section 4: `Appendix E` Algorithms for `c ≤ 1/2` -/

section AppendixE

/-- Cut shore induced by a Boolean vector `v : Fin n → Bool`. -/
def cutOfBool {n : ℕ} (v : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => v i = true

/-- Membership in `cutOfBool v` is equivalent to `v i = true`. -/
@[simp] theorem mem_cutOfBool {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    i ∈ cutOfBool v ↔ v i = true := by
  simp [cutOfBool]

/-- Under uniform `v : Fin n → Bool`, any single edge `e` crosses `cutOfBool v` with exact
probability `1 / 2`. -/
theorem unif_edgeCrosses_prob_half {n : ℕ} (e : EdgeSlot n) :
    probEvent (unifProbDist (Fin n → Bool)) (fun v => edgeCrosses (cutOfBool v) e) = 1 / 2 := by
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun v i =>
    if i = e.1.1 then !v i else v i
  have hflip_inv : Function.Involutive flip := by
    intro v; ext i; dsimp only [flip]; split_ifs with h <;> simp
  have hflip_bij : Function.Bijective flip := hflip_inv.bijective
  have hflip_cross : ∀ v, edgeCrosses (cutOfBool (flip v)) e ↔ ¬ edgeCrosses (cutOfBool v) e := by
    intro v
    simp only [edgeCrosses, mem_cutOfBool, flip, ne_of_lt e.2, ↓reduceIte,
      (ne_of_lt e.2).symm]
    cases v e.1.1 <;> cases v e.1.2 <;> simp
  have hcard_eq : (Finset.univ.filter fun v : Fin n → Bool => edgeCrosses (cutOfBool v) e).card =
      (Finset.univ.filter fun v : Fin n → Bool => ¬ edgeCrosses (cutOfBool v) e).card := by
    refine Finset.card_bij (fun v _ => flip v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hflip_cross v]
      exact not_not.mpr hv.2
    · intro v₁ _ v₂ _ h; exact hflip_bij.1 h
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨flip w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv w⟩
      have hfl := hflip_cross (flip w)
      rw [hflip_inv w] at hfl
      by_contra hc
      exact hw.2 (hfl.mpr (show ¬ edgeCrosses (cutOfBool (flip w)) e from hc))
  have hsum_card : (Finset.univ.filter fun v : Fin n → Bool => edgeCrosses (cutOfBool v) e).card +
      (Finset.univ.filter fun v : Fin n → Bool => ¬ edgeCrosses (cutOfBool v) e).card =
      Fintype.card (Fin n → Bool) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun v : Fin n → Bool => edgeCrosses (cutOfBool v) e)
        (Finset.univ.filter fun v : Fin n → Bool => ¬ edgeCrosses (cutOfBool v) e) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext v; simp [em]
  have hcard_half : 2 * (Finset.univ.filter fun v : Fin n → Bool =>
      edgeCrosses (cutOfBool v) e).card = Fintype.card (Fin n → Bool) := by omega
  unfold probEvent unifProbDist
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_pos : (Fintype.card (Fin n → Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcast : (2 : ℝ) * ((Finset.univ.filter fun v : Fin n → Bool =>
      edgeCrosses (cutOfBool v) e).card : ℝ) = Fintype.card (Fin n → Bool) := by
    exact_mod_cast hcard_half
  field_simp [hcard_pos]
  linarith

/-- **Lemma E.1 (`lemE1_uniform_cut_expect`):** for a uniformly random cut `U ⊆ Fin n`,
`𝔼[F(U)] = (1 / 2) ∑_{i < j} w_{i,j} ≥ (1 / 2) max_S F(S)`. -/
theorem lemE1_uniform_cut_expect {n : ℕ} (G : WeightedGraph n ℝ) :
    expect (unifProbDist (Fin n → Bool)) (fun v => cutWeight G (cutOfBool v)) =
      (1 / 2 : ℝ) * totalEdgeWeight G ∧
    (1 / 2 : ℝ) * maxCutValue G ≤
      expect (unifProbDist (Fin n → Bool)) (fun v => cutWeight G (cutOfBool v)) := by
  have hex : expect (unifProbDist (Fin n → Bool)) (fun v => cutWeight G (cutOfBool v)) =
      (1 / 2 : ℝ) * totalEdgeWeight G := by
    calc expect (unifProbDist (Fin n → Bool)) (fun v => cutWeight G (cutOfBool v))
        = expect (unifProbDist (Fin n → Bool))
            (fun v => ∑ e : EdgeSlot n, if edgeCrosses (cutOfBool v) e then G.w e else 0) := rfl
      _ = ∑ e : EdgeSlot n, expect (unifProbDist (Fin n → Bool))
            (fun v => if edgeCrosses (cutOfBool v) e then G.w e else 0) := expect_sum _ _ _
      _ = ∑ e : EdgeSlot n, G.w e *
            probEvent (unifProbDist (Fin n → Bool)) (fun v => edgeCrosses (cutOfBool v) e) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          unfold expect probEvent
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hcr : edgeCrosses (cutOfBool v) e
          · simp [hcr]; ring
          · simp [hcr]
      _ = ∑ e : EdgeSlot n, G.w e * (1 / 2 : ℝ) := by
          refine Finset.sum_congr rfl fun e _ => by rw [unif_edgeCrosses_prob_half e]
      _ = (1 / 2 : ℝ) * totalEdgeWeight G := by
          rw [← Finset.sum_mul, totalEdgeWeight]; ring
  refine ⟨hex, ?_⟩
  rw [hex]
  exact mul_le_mul_of_nonneg_left (maxCutValue_bounds G).2 (by norm_num)

/-- Uniform `FinDist` sampler over any nonempty `[Fintype Ω]`. -/
noncomputable def unifFinDist (Ω : Type) [Fintype Ω] [Nonempty Ω] : FinDist Ω where
  entries := (Finset.univ : Finset Ω).toList.map fun x => ((Fintype.card Ω : ℝ)⁻¹, x)
  nonneg := by
    intro e he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    have hl : ∀ (f : Ω → ℝ), ((Finset.univ : Finset Ω).toList.map f).sum = ∑ x : Ω, f x := by
      intro f
      change (Multiset.ofList ((Finset.univ : Finset Ω).toList.map f)).sum = _
      rw [← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [List.map_map, hl]
    dsimp only [Function.comp_def]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact mul_inv_cancel₀ hpos

/-- Product probability identity for `unifFinDist` over `Fin q → α`. -/
private theorem unifFinDist_prod_prob {q : ℕ} {α : Type} [Fintype α] [Nonempty α]
    (P : α → Bool) :
    (unifFinDist (Fin q → α)).prob (fun f => decide (∀ k : Fin q, P (f k) = true)) =
      ((unifFinDist α).prob P) ^ q := by
  have hprob_card : ∀ {β : Type} [Fintype β] [Nonempty β] (Q : β → Bool),
      (unifFinDist β).prob Q =
        ((Finset.univ.filter fun b : β => Q b = true).card : ℝ) / (Fintype.card β : ℝ) := by
    intro β _ _ Q
    unfold FinDist.prob FinDist.expect unifFinDist
    rw [List.map_map]
    have hl : ∀ (f : β → ℝ),
        ((Finset.univ : Finset β).toList.map f).sum = ∑ x : β, f x := by
      intro f
      change (Multiset.ofList ((Finset.univ : Finset β).toList.map f)).sum = _
      rw [← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hl]
    have hsum : (∑ x : β, (Fintype.card β : ℝ)⁻¹ * (if Q x = true then (1 : ℝ) else 0)) =
        ((Finset.univ.filter fun b : β => Q b = true).card : ℝ) / (Fintype.card β : ℝ) := by
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        div_eq_mul_inv, mul_comm]
    exact hsum
  rw [hprob_card, hprob_card]
  have hfilt : (Finset.univ.filter fun f : Fin q → α => decide (∀ k : Fin q, P (f k) = true) = true) =
      (Fintype.piFinset fun _ : Fin q => Finset.univ.filter fun a : α => P a = true) := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [hfilt, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun]
  push_cast
  rw [div_pow]

-- Index attaining the maximum of `f : Fin q → ℝ` when `0 < q`.
private noncomputable def argmaxFin : {q : ℕ} → 0 < q → (Fin q → ℝ) → Fin q
  | 1, _, _ => ⟨0, Nat.zero_lt_one⟩
  | k + 2, _, f =>
      let best := argmaxFin (Nat.succ_pos k) (fun i => f i.castSucc)
      if f best.castSucc ≤ f (Fin.last (k + 1)) then Fin.last (k + 1) else best.castSucc

/-- `argmaxFin` attains at least `f i` for every `i : Fin q`. -/
private theorem argmaxFin_le :
    ∀ {q : ℕ} (hq : 0 < q) (f : Fin q → ℝ) (i : Fin q), f i ≤ f (argmaxFin hq f)
  | 0, hq, _, _ => absurd hq (Nat.lt_irrefl 0)
  | 1, _, f, i => by
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim i _
      rw [hi]; rfl
  | k + 2, _, f, i => by
      dsimp only [argmaxFin]
      split_ifs with hcmp
      · refine Fin.lastCases le_rfl (fun j => ?_) i
        exact (argmaxFin_le (Nat.succ_pos k) (fun j => f j.castSucc) j).trans hcmp
      · refine Fin.lastCases (not_le.mp hcmp).le (fun j => ?_) i
        exact argmaxFin_le (Nat.succ_pos k) (fun j => f j.castSucc) j

/-- **Corollary E.2 (`corE2_rand_half_minus_eps`):** for `0 ≤ c < 1/2` and `0 < p ≤ 1`,
there exists a non-adaptive randomized cut algorithm (expressed as `CutRandTree`) using
`q = Nat.ceil (Real.log (1 / p) / Real.log (2 - 2 * c))` queries that finds a `c`-approximate
max cut with probability at least `1 - p` (failure probability at most `p`). -/
theorem corE2_rand_half_minus_eps {n : ℕ} {c p : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / 2)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let q : ℕ := Nat.ceil (Real.log (1 / p) / Real.log (2 - 2 * c))
    ∃ D : CutRandTree n ℝ (Finset (Fin n)) q,
      ∀ G : WeightedGraph n ℝ,
        D.prob (fun T => decide (cutWeight G (T.eval G) < c * maxCutValue G)) ≤ p := by
  intro q
  have _ := hc0
  have hlog2_pos : 0 < Real.log (2 - 2 * c) := Real.log_pos (by linarith)
  have h1p_ge : 1 ≤ 1 / p := (one_le_div hp0).mpr hp1
  have hq_ge : Real.log (1 / p) / Real.log (2 - 2 * c) ≤ (q : ℝ) := Nat.le_ceil _
  let pickAlg : (Fin q → Fin n → Bool) → NonAdaptiveCutAlg n ℝ (Finset (Fin n)) q :=
    fun cuts =>
      { queries := fun k => cutOfBool (cuts k)
        decideFn := fun vals =>
          if hq : 0 < q then cutOfBool (cuts (argmaxFin hq vals))
          else ∅ }
  let D : CutRandTree n ℝ (Finset (Fin n)) q :=
    (unifFinDist (Fin q → Fin n → Bool)).map (fun cuts => (pickAlg cuts).toCutQueryTree)
  refine ⟨D, fun G => ?_⟩
  by_cases hopt0 : maxCutValue G = 0
  · have hprob0 : D.prob (fun T => decide (cutWeight G (T.eval G) < c * maxCutValue G)) = 0 := by
      calc D.prob (fun T => decide (cutWeight G (T.eval G) < c * maxCutValue G))
          = D.expect (fun _ => 0) := by
            unfold FinDist.prob
            refine D.expect_congr fun e _ => ?_
            have hge : 0 ≤ cutWeight G (e.2.eval G) := cutWeight_nonneg G _
            rw [hopt0, mul_zero]
            simp [not_lt.mpr hge]
        _ = 0 := D.expect_const 0
    rw [hprob0]
    exact hp0.le
  · have hopt_pos : 0 < maxCutValue G :=
      lt_of_le_of_ne (maxCutValue_bounds G).1 (Ne.symm hopt0)
    by_cases hq0 : q = 0
    · have h1p_le1 : Real.log (1 / p) ≤ 0 := by
        have hle0 : Real.log (1 / p) / Real.log (2 - 2 * c) ≤ 0 := by simpa [hq0] using hq_ge
        have hmul0 := (div_le_iff₀ hlog2_pos).mp hle0
        linarith
      have hp_ge1 : 1 ≤ p := by
        have h1p : 1 / p ≤ 1 := by
          rwa [← Real.log_le_log_iff (by positivity) (by norm_num), Real.log_one]
        rwa [div_le_one hp0] at h1p
      have hp_eq1 : p = 1 := le_antisymm hp1 hp_ge1
      rw [hp_eq1]
      exact (D.prob_bounds _).2
    · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
      have hsingle_fail :
          (unifFinDist (Fin n → Bool)).prob
            (fun v => decide (cutWeight G (cutOfBool v) < c * maxCutValue G)) ≤
            1 / (2 * (1 - c)) := by
        have hmarkov :
            probEvent (unifProbDist (Fin n → Bool))
              (fun v => 1 - c ≤ 1 - cutWeight G (cutOfBool v) / maxCutValue G) ≤
              expect (unifProbDist (Fin n → Bool))
                (fun v => 1 - cutWeight G (cutOfBool v) / maxCutValue G) / (1 - c) := by
          refine markov_ineq (unifProbDist (Fin n → Bool)) _ ?_ (by linarith)
          intro v
          have hle : cutWeight G (cutOfBool v) / maxCutValue G ≤ 1 :=
            (div_le_one hopt_pos).mpr (cutWeight_le_maxCutValue G _)
          linarith
        have hex_sub :
            expect (unifProbDist (Fin n → Bool))
              (fun v => 1 - cutWeight G (cutOfBool v) / maxCutValue G) ≤ 1 / 2 := by
          have hex1 := (lemE1_uniform_cut_expect G).2
          unfold expect
          calc ∑ v : Fin n → Bool,
                (unifProbDist (Fin n → Bool)).p v *
                  (1 - cutWeight G (cutOfBool v) / maxCutValue G)
              = ∑ v : Fin n → Bool,
                  ((unifProbDist (Fin n → Bool)).p v -
                    (unifProbDist (Fin n → Bool)).p v * cutWeight G (cutOfBool v) / maxCutValue G) := by
                refine Finset.sum_congr rfl fun v _ => by ring
            _ = (∑ v : Fin n → Bool, (unifProbDist (Fin n → Bool)).p v) -
                  (∑ v : Fin n → Bool, (unifProbDist (Fin n → Bool)).p v *
                    cutWeight G (cutOfBool v)) / maxCutValue G := by
                rw [Finset.sum_sub_distrib, ← Finset.sum_div]
            _ = 1 - expect (unifProbDist (Fin n → Bool))
                  (fun v => cutWeight G (cutOfBool v)) / maxCutValue G := by
                rw [(unifProbDist (Fin n → Bool)).sum_one]; rfl
            _ ≤ 1 - ((1 / 2 : ℝ) * maxCutValue G) / maxCutValue G := by
                linarith [div_le_div_of_nonneg_right hex1 hopt_pos.le]
            _ = 1 / 2 := by
                field_simp [hopt_pos.ne']
                ring
        have hdiv_le : expect (unifProbDist (Fin n → Bool))
              (fun v => 1 - cutWeight G (cutOfBool v) / maxCutValue G) / (1 - c) ≤
              (1 / 2) / (1 - c) :=
          div_le_div_of_nonneg_right hex_sub (by linarith)
        have hprob_eq :
            (unifFinDist (Fin n → Bool)).prob
              (fun v => decide (cutWeight G (cutOfBool v) < c * maxCutValue G)) ≤
              probEvent (unifProbDist (Fin n → Bool))
                (fun v => 1 - c ≤ 1 - cutWeight G (cutOfBool v) / maxCutValue G) := by
          unfold FinDist.prob FinDist.expect unifFinDist probEvent unifProbDist
          rw [List.map_map]
          have hl : ∀ (f : (Fin n → Bool) → ℝ),
              ((Finset.univ : Finset (Fin n → Bool)).toList.map f).sum = ∑ x, f x := by
            intro f
            change (Multiset.ofList ((Finset.univ : Finset (Fin n → Bool)).toList.map f)).sum = _
            rw [← Multiset.map_coe, Finset.coe_toList]
            rfl
          rw [hl]
          dsimp only [Function.comp_def]
          refine Finset.sum_le_sum fun v _ => ?_
          have hpnn : (0 : ℝ) ≤ (Fintype.card (Fin n → Bool) : ℝ)⁻¹ :=
            inv_nonneg.mpr (Nat.cast_nonneg _)
          by_cases hv : cutWeight G (cutOfBool v) < c * maxCutValue G
          · have hv' : 1 - c ≤ 1 - cutWeight G (cutOfBool v) / maxCutValue G := by
              have : cutWeight G (cutOfBool v) / maxCutValue G < c :=
                (div_lt_iff₀ hopt_pos).mpr hv
              linarith
            simp [hv, hv']
          · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
            split_ifs
            · exact hpnn
            · exact le_rfl
        have hrhs : (1 / 2 : ℝ) / (1 - c) = 1 / (2 * (1 - c)) := by
          rw [div_div]
        linarith
      have hprod_le :
          D.prob (fun T => decide (cutWeight G (T.eval G) < c * maxCutValue G)) ≤
            (unifFinDist (Fin q → Fin n → Bool)).prob
              (fun cuts => decide (∀ k : Fin q,
                decide (cutWeight G (cutOfBool (cuts k)) < c * maxCutValue G) = true)) := by
        dsimp only [D]
        unfold FinDist.prob
        rw [FinDist.expect_map]
        refine FinDist.expect_le_expect _ fun e _ => ?_
        have hlt_all : cutWeight G ((pickAlg e.2).toCutQueryTree.eval G) < c * maxCutValue G →
            ∀ k : Fin q, cutWeight G (cutOfBool (e.2 k)) < c * maxCutValue G := by
          intro hbad k
          have heval : (pickAlg e.2).toCutQueryTree.eval G =
              (pickAlg e.2).evalOracle (cutWeight G) :=
            (pickAlg e.2).toCutQueryTree_eval (cutWeight G)
          rw [heval] at hbad
          dsimp only [NonAdaptiveCutAlg.evalOracle, pickAlg] at hbad
          simp only [hq_pos, ↓reduceDIte] at hbad
          exact lt_of_le_of_lt (argmaxFin_le hq_pos (fun j => cutWeight G (cutOfBool (e.2 j))) k)
            hbad
        by_cases h1 : cutWeight G ((pickAlg e.2).toCutQueryTree.eval G) < c * maxCutValue G
        · have h2 := hlt_all h1
          simp [h1, h2]
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> norm_num
      have hpow : (1 / (2 * (1 - c))) ^ q ≤ p := by
        have h2c_pos : 0 < 2 - 2 * c := by linarith
        have h2c_eq : 2 * (1 - c) = 2 - 2 * c := by ring
        rw [h2c_eq, one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
        have hmul : 1 / p ≤ (2 - 2 * c) ^ q := by
          rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
          exact (div_le_iff₀ hlog2_pos).mp hq_ge
        have hstep : 1 ≤ (2 - 2 * c) ^ q * p := by
          calc 1 = (1 / p) * p := by field_simp [hp0.ne']
            _ ≤ (2 - 2 * c) ^ q * p := mul_le_mul_of_nonneg_right hmul hp0.le
        linarith
      calc D.prob (fun T => decide (cutWeight G (T.eval G) < c * maxCutValue G))
          ≤ (unifFinDist (Fin q → Fin n → Bool)).prob
              (fun cuts => decide (∀ k : Fin q,
                decide (cutWeight G (cutOfBool (cuts k)) < c * maxCutValue G) = true)) := hprod_le
        _ = ((unifFinDist (Fin n → Bool)).prob
              (fun v => decide (cutWeight G (cutOfBool v) < c * maxCutValue G))) ^ q :=
            unifFinDist_prod_prob (fun v => decide (cutWeight G (cutOfBool v) < c * maxCutValue G))
        _ ≤ (1 / (2 * (1 - c))) ^ q :=
            pow_le_pow_left₀ ((unifFinDist (Fin n → Bool)).prob_bounds _).1 hsingle_fail q
        _ ≤ p := hpow

/-- **Lemma E.3 (`lemE3_cut_cover_exists`):** for `n ≥ 2` and `0 ≤ c < 1 / 2`, setting
`q = Nat.ceil (4 * Real.log n / (1 - 2 * c) ^ 2)`, there exist `q` cuts `Q₁, ..., Q_q ⊆ Fin n`
such that every edge `e : EdgeSlot n` crosses at least `c * q` of them. -/
theorem lemE3_cut_cover_exists {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / 2) :
    let q : ℕ := Nat.ceil (4 * Real.log (n : ℝ) / (1 - 2 * c) ^ 2)
    ∃ Q : Fin q → Finset (Fin n),
      ∀ e : EdgeSlot n, c * (q : ℝ) ≤ ((Finset.univ.filter fun k => edgeCrosses (Q k) e).card : ℝ) := by
  intro q
  have _ := hc0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc_pos : 0 < 1 - 2 * c := by linarith
  have hden_pos : 0 < (1 - 2 * c) ^ 2 := sq_pos_of_pos hc_pos
  have hq_ge : 4 * Real.log (n : ℝ) / (1 - 2 * c) ^ 2 ≤ (q : ℝ) := Nat.le_ceil _
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < q := lt_of_lt_of_le (div_pos (by linarith) hden_pos) hq_ge
    exact_mod_cast this
  let Ω := Fin q → Fin n → Bool
  let D : ProbDist Ω := unifProbDist Ω
  let X : EdgeSlot n → Fin q → Ω → Bool := fun e k ω =>
    decide (edgeCrosses (cutOfBool (ω k)) e)
  have hsubset_half : ∀ (e : EdgeSlot n) (b : Bool) (S : Finset (Fin q)),
      expect D (subsetProd (fun k ω => if b then X e k ω else !X e k ω) S) = (1 / 2 : ℝ) ^ S.card := by
    intro e b S
    induction S using Finset.induction_on with
    | empty =>
        simp only [subsetProd, Finset.prod_empty, Finset.card_empty, pow_zero]
        exact expect_const D 1
    | @insert k₀ S' hk₀ ih =>
        rw [Finset.card_insert_of_notMem hk₀, pow_succ]
        let flip : Ω → Ω := fun ω k =>
          if k = k₀ then (fun i => if i = e.1.1 then !ω k i else ω k i) else ω k
        have hflip_inv : Function.Involutive flip := by
          intro ω; ext k i; dsimp only [flip]
          by_cases hk1 : k = k₀
          · simp only [hk1, ↓reduceIte]
            by_cases hi1 : i = e.1.1 <;> simp [hi1]
          · simp [hk1]
        have hflip_rest : ∀ ω (k : Fin q), k ∈ S' →
            (if b then X e k (flip ω) else !X e k (flip ω)) =
              if b then X e k ω else !X e k ω := by
          intro ω k hk
          have hkne : k ≠ k₀ := fun h => hk₀ (h ▸ hk)
          simp [X, flip, hkne]
        have hflip_k0 : ∀ ω,
            (if b then X e k₀ (flip ω) else !X e k₀ (flip ω)) =
              !(if b then X e k₀ ω else !X e k₀ ω) := by
          intro ω
          have hcr : edgeCrosses (cutOfBool (flip ω k₀)) e ↔ ¬ edgeCrosses (cutOfBool (ω k₀)) e := by
            simp only [edgeCrosses, mem_cutOfBool, flip, ↓reduceIte, ne_of_lt e.2,
              (ne_of_lt e.2).symm]
            cases ω k₀ e.1.1 <;> cases ω k₀ e.1.2 <;> simp
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, X, decide_eq_true_eq] <;>
            by_cases h : edgeCrosses (cutOfBool (ω k₀)) e <;> simp [h, hcr]
        have hsum_flip : ∀ (f : Ω → ℝ), ∑ ω : Ω, f (flip ω) = ∑ ω : Ω, f ω := fun f =>
          Fintype.sum_bijective flip hflip_inv.bijective (fun ω => f (flip ω)) f (fun _ => rfl)
        have hprod_flip : ∀ ω,
            subsetProd (fun k ω => if b then X e k ω else !X e k ω) S' (flip ω) =
              subsetProd (fun k ω => if b then X e k ω else !X e k ω) S' ω := by
          intro ω
          unfold subsetProd
          refine Finset.prod_congr rfl fun k hk => ?_
          dsimp only
          rw [hflip_rest ω k hk]
        have hsum_split :
            2 * expect D (subsetProd (fun k ω => if b then X e k ω else !X e k ω) (insert k₀ S')) =
              expect D (subsetProd (fun k ω => if b then X e k ω else !X e k ω) S') := by
          unfold expect D unifProbDist
          have h1 :
              ∑ ω : Ω, (Fintype.card Ω : ℝ)⁻¹ *
                subsetProd (fun k ω => if b then X e k ω else !X e k ω) (insert k₀ S') ω =
              ∑ ω : Ω, (Fintype.card Ω : ℝ)⁻¹ *
                subsetProd (fun k ω => if b then X e k ω else !X e k ω) (insert k₀ S') (flip ω) :=
            (hsum_flip _).symm
          have hadd : ∀ ω : Ω,
              subsetProd (fun k ω => if b then X e k ω else !X e k ω) (insert k₀ S') ω +
              subsetProd (fun k ω => if b then X e k ω else !X e k ω) (insert k₀ S') (flip ω) =
              subsetProd (fun k ω => if b then X e k ω else !X e k ω) S' ω := by
            intro ω
            have hpf := hprod_flip ω
            unfold subsetProd at hpf ⊢
            rw [Finset.prod_insert hk₀, Finset.prod_insert hk₀]
            dsimp only at hpf ⊢
            rw [hpf, hflip_k0 ω]
            cases (if b then X e k₀ ω else !X e k₀ ω) <;> simp [boolInd]
          calc 2 * ∑ ω : Ω, (Fintype.card Ω : ℝ)⁻¹ *
                subsetProd (fun k ω => if b then X e k ω else !X e k ω) (insert k₀ S') ω
              = (∑ ω : Ω, (Fintype.card Ω : ℝ)⁻¹ *
                  subsetProd (fun k ω => if b then X e k ω else !X e k ω) (insert k₀ S') ω) +
                (∑ ω : Ω, (Fintype.card Ω : ℝ)⁻¹ *
                  subsetProd (fun k ω => if b then X e k ω else !X e k ω) (insert k₀ S') (flip ω)) := by
                  conv_rhs => rw [← h1]
                  ring
            _ = ∑ ω : Ω, (Fintype.card Ω : ℝ)⁻¹ *
                  (subsetProd (fun k ω => if b then X e k ω else !X e k ω) (insert k₀ S') ω +
                   subsetProd (fun k ω => if b then X e k ω else !X e k ω) (insert k₀ S') (flip ω)) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun ω _ => by ring
            _ = ∑ ω : Ω, (Fintype.card Ω : ℝ)⁻¹ *
                  subsetProd (fun k ω => if b then X e k ω else !X e k ω) S' ω := by
                  refine Finset.sum_congr rfl fun ω _ => by rw [hadd ω]
        linarith
  have hedge_tail : ∀ e : EdgeSlot n,
      probEvent D (fun ω => (hitCount (X e) ω : ℝ) ≤ c * (q : ℝ)) ≤
        Real.exp (-2 * (1 / 2 - c) ^ 2 * (q : ℝ)) := by
    intro e
    refine ik10_hoeffding_lower D (X e) (γ := c) (δ := 1 / 2) hc0 hc.le (by norm_num) ?_
    intro S
    rw [expect_subsetProd_eq_prob]
    rw [← expect_subsetProd_eq_prob]
    have hs := hsubset_half e false S
    have hfun : (fun k ω => if false = true then X e k ω else !X e k ω) =
        (fun k ω => !X e k ω) := by funext k ω; rfl
    rw [hfun] at hs
    have hone : (1 - (1 / 2 : ℝ)) ^ S.card = (1 / 2 : ℝ) ^ S.card := by norm_num
    rw [hone, hs]
  have hexp_lt : Real.exp (-2 * (1 / 2 - c) ^ 2 * (q : ℝ)) ≤ 1 / ((n : ℝ) ^ 2) := by
    have harg : -2 * (1 / 2 - c) ^ 2 * (q : ℝ) ≤ -2 * Real.log (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hq_ge hden_pos.le
      have hden_ne : (1 - 2 * c) ^ 2 ≠ 0 := hden_pos.ne'
      have heq1 : (1 - 2 * c) ^ 2 * (4 * Real.log (n : ℝ) / (1 - 2 * c) ^ 2) =
          4 * Real.log (n : ℝ) := mul_div_cancel₀ _ hden_ne
      have heq2 : -2 * (1 / 2 - c) ^ 2 * (q : ℝ) = -((1 - 2 * c) ^ 2 * (q : ℝ)) / 2 := by ring
      rw [heq2]
      linarith
    calc Real.exp (-2 * (1 / 2 - c) ^ 2 * (q : ℝ))
        ≤ Real.exp (-2 * Real.log (n : ℝ)) := Real.exp_le_exp.mpr harg
      _ = 1 / (n : ℝ) ^ 2 := by
          rw [show (-2 : ℝ) * Real.log (n : ℝ) = -Real.log ((n : ℝ) ^ 2) by
            rw [Real.log_pow]; ring, Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hunion :
      probEvent D (fun ω => ∃ e : EdgeSlot n, (hitCount (X e) ω : ℝ) < c * (q : ℝ)) < 1 := by
    let g : Ω → EdgeSlot n → ℝ := fun ω e =>
      if (hitCount (X e) ω : ℝ) ≤ c * (q : ℝ) then D.p ω else 0
    have hmono :
        probEvent D (fun ω => ∃ e : EdgeSlot n, (hitCount (X e) ω : ℝ) < c * (q : ℝ)) ≤
          ∑ e : EdgeSlot n, probEvent D (fun ω => (hitCount (X e) ω : ℝ) ≤ c * (q : ℝ)) := by
      unfold probEvent
      calc ∑ ω : Ω, (if ∃ e : EdgeSlot n, (hitCount (X e) ω : ℝ) < c * (q : ℝ) then D.p ω else 0)
          ≤ ∑ ω : Ω, ∑ e : EdgeSlot n, g ω e := by
            refine Finset.sum_le_sum fun ω _ => ?_
            split_ifs with hex
            · obtain ⟨e₀, he₀⟩ := hex
              calc D.p ω
                  = g ω e₀ := by dsimp only [g]; simp [he₀.le]
                _ ≤ ∑ e : EdgeSlot n, g ω e :=
                    Finset.single_le_sum (fun e _ => by dsimp only [g]; split_ifs; exact D.nonneg ω; exact le_rfl)
                      (Finset.mem_univ e₀)
            · exact Finset.sum_nonneg fun e _ => by dsimp only [g]; split_ifs; exact D.nonneg ω; exact le_rfl
        _ = ∑ e : EdgeSlot n, ∑ ω : Ω, g ω e := Finset.sum_comm
    have hcard_lt : ((Nat.choose n 2 : ℕ) : ℝ) < (n : ℝ) ^ 2 / 2 := by
      have hdvd : 2 ∣ n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
        · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
      have hchoose : 2 * Nat.choose n 2 = n * (n - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' hdvd]
      have hlt : n * (n - 1) < n * n := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hlt2 : 2 * Nat.choose n 2 < n ^ 2 := by rw [Nat.pow_two]; omega
      have hr : (2 : ℝ) * (Nat.choose n 2 : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hlt2
      linarith
    have hsum_le :
        (∑ e : EdgeSlot n, probEvent D (fun ω => (hitCount (X e) ω : ℝ) ≤ c * (q : ℝ))) ≤
          (Nat.choose n 2 : ℝ) * (1 / (n : ℝ) ^ 2) := by
      calc ∑ e : EdgeSlot n, probEvent D (fun ω => (hitCount (X e) ω : ℝ) ≤ c * (q : ℝ))
          ≤ ∑ _e : EdgeSlot n, (1 / (n : ℝ) ^ 2) :=
            Finset.sum_le_sum fun e _ => (hedge_tail e).trans hexp_lt
        _ = (Fintype.card (EdgeSlot n) : ℝ) * (1 / (n : ℝ) ^ 2) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (Nat.choose n 2 : ℝ) * (1 / (n : ℝ) ^ 2) := by rw [card_edgeSlot]
    have hbound : (Nat.choose n 2 : ℝ) * (1 / (n : ℝ) ^ 2) < 1 / 2 := by
      have hmul := mul_lt_mul_of_pos_right hcard_lt (by positivity : 0 < 1 / (n : ℝ) ^ 2)
      have heq : ((n : ℝ) ^ 2 / 2) * (1 / (n : ℝ) ^ 2) = 1 / 2 := by
        field_simp [hn_pos.ne']
      linarith
    linarith
  have hex_good : ∃ ω : Ω, ¬ ∃ e : EdgeSlot n, (hitCount (X e) ω : ℝ) < c * (q : ℝ) := by
    by_contra hnone
    push Not at hnone
    have h1 : probEvent D (fun ω => ∃ e : EdgeSlot n, (hitCount (X e) ω : ℝ) < c * (q : ℝ)) = 1 := by
      unfold probEvent
      calc ∑ ω : Ω, (if ∃ e : EdgeSlot n, (hitCount (X e) ω : ℝ) < c * (q : ℝ) then D.p ω else 0)
          = ∑ ω : Ω, D.p ω := Finset.sum_congr rfl fun ω _ => by simp [hnone ω]
        _ = 1 := D.sum_one
    linarith
  obtain ⟨ω, hω⟩ := hex_good
  refine ⟨fun k => cutOfBool (ω k), fun e => ?_⟩
  have hge := not_lt.mp (not_exists.mp hω e)
  have hcard_eq : (Finset.univ.filter fun k : Fin q => edgeCrosses (cutOfBool (ω k)) e).card =
      hitCount (X e) ω := by
    unfold hitCount hitSet X
    congr 1; ext k; simp
  rw [hcard_eq]
  exact hge

/-- **Theorem E.4 (`thmE4_det_nonadaptive_half_minus_eps`):** for `n ≥ 2` and `0 ≤ c < 1 / 2`,
there is a deterministic non-adaptive algorithm using `q = Nat.ceil (4 * Real.log n / (1 - 2 * c)^2)`
queries that achieves a `c`-approximation in the cut-finding setting on every weighted graph `G`
(summing weights over unordered pairs `e : EdgeSlot n` (`i < j`)). -/
theorem thmE4_det_nonadaptive_half_minus_eps {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < 1 / 2) :
    let q : ℕ := Nat.ceil (4 * Real.log (n : ℝ) / (1 - 2 * c) ^ 2)
    ∃ A : NonAdaptiveCutAlg n ℝ (Finset (Fin n)) q,
      SolvesApproxMaxCutFind n ℝ c A.toCutQueryTree := by
  intro q
  have _ := hc0
  obtain ⟨Q, hQ⟩ := lemE3_cut_cover_exists hn hc0 hc
  have hq_pos : 0 < q := by
    have hn_pos : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hc_pos : 0 < 1 - 2 * c := by linarith
    have hden_pos : 0 < (1 - 2 * c) ^ 2 := sq_pos_of_pos hc_pos
    have : 0 < 4 * Real.log (n : ℝ) / (1 - 2 * c) ^ 2 :=
      div_pos (mul_pos (by norm_num) (Real.log_pos hn_pos)) hden_pos
    exact_mod_cast lt_of_lt_of_le this (Nat.le_ceil _)
  let A : NonAdaptiveCutAlg n ℝ (Finset (Fin n)) q :=
    { queries := Q
      decideFn := fun vals => Q (argmaxFin hq_pos vals) }
  refine ⟨A, fun G => ?_⟩
  change c * maxCutValue G ≤ cutWeight G (A.toCutQueryTree.evalOracle (cutWeight G))
  rw [A.toCutQueryTree_eval (cutWeight G)]
  dsimp only [NonAdaptiveCutAlg.evalOracle, A]
  let kbest : Fin q := argmaxFin hq_pos (fun k => cutWeight G (Q k))
  have hsum_cuts : c * (q : ℝ) * totalEdgeWeight G ≤ ∑ k : Fin q, cutWeight G (Q k) := by
    calc c * (q : ℝ) * totalEdgeWeight G
        = ∑ e : EdgeSlot n, G.w e * (c * (q : ℝ)) := by
          unfold totalEdgeWeight
          rw [← Finset.sum_mul]; ring
      _ ≤ ∑ e : EdgeSlot n, G.w e *
            ((Finset.univ.filter fun k : Fin q => edgeCrosses (Q k) e).card : ℝ) := by
          refine Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (hQ e) (G.w_nonneg e)
      _ = ∑ e : EdgeSlot n, ∑ k : Fin q, (if edgeCrosses (Q k) e then G.w e else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ k : Fin q, ∑ e : EdgeSlot n, (if edgeCrosses (Q k) e then G.w e else 0) :=
          Finset.sum_comm
      _ = ∑ k : Fin q, cutWeight G (Q k) := rfl
  have hsum_le_max : ∑ k : Fin q, cutWeight G (Q k) ≤ (q : ℝ) * cutWeight G (Q kbest) := by
    calc ∑ k : Fin q, cutWeight G (Q k)
        ≤ ∑ _k : Fin q, cutWeight G (Q kbest) :=
          Finset.sum_le_sum fun k _ => argmaxFin_le hq_pos (fun j => cutWeight G (Q j)) k
      _ = (q : ℝ) * cutWeight G (Q kbest) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have htot_le : c * totalEdgeWeight G ≤ cutWeight G (Q kbest) := by
    have : (q : ℝ) * (c * totalEdgeWeight G) ≤ (q : ℝ) * cutWeight G (Q kbest) := by linarith
    exact le_of_mul_le_mul_left this hq_r
  exact le_trans (mul_le_mul_of_nonneg_left (maxCutValue_bounds G).2 hc0) htot_le

/-- **Concrete `K_3` Unordered-vs-Ordered Cut-Sum Witness:** on unweighted `K_3`, the 3 singleton
cuts `{0}, {1}, {2}` each cross `2` edges (`avg = 2 ≥ (2/3) * 3 = 2`), whereas summing over ordered
pairs `i ≠ j` yields `(2/3) * 6 = 4 > 2`. -/
theorem prw24_p2_1_k3_unordered_vs_ordered_witness :
    let K3 := completeGraph 3 ℚ
    let cuts : Fin 3 → Finset (Fin 3) := fun k => {k}
    (totalEdgeWeight K3 = 3) ∧
    ((∑ k : Fin 3, cutWeight K3 (cuts k)) / 3 = 2) ∧
    ((2 : ℚ) / 3 * totalEdgeWeight K3 ≤ (∑ k : Fin 3, cutWeight K3 (cuts k)) / 3) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, (if i ≠ j then (1 : ℚ) else 0)) = 6 ∧
    ((∑ k : Fin 3, cutWeight K3 (cuts k)) / 3 <
      (2 : ℚ) / 3 * (∑ i : Fin 3, ∑ j : Fin 3, (if i ≠ j then (1 : ℚ) else 0))) := by
  intro K3 cuts
  have htot : totalEdgeWeight K3 = 3 := by
    unfold totalEdgeWeight K3 completeGraph
    rw [Finset.sum_const, Finset.card_univ, card_edgeSlot, nsmul_eq_mul]
    norm_num
  have hcut : ∀ k : Fin 3, cutWeight K3 (cuts k) = 2 := by
    intro k
    have hcard : (cuts k).card = 1 := Finset.card_singleton k
    rw [cutWeight_completeGraph, hcard]
    norm_num
  have havg : (∑ k : Fin 3, cutWeight K3 (cuts k)) / 3 = 2 := by
    simp only [hcut, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hord : (∑ i : Fin 3, ∑ j : Fin 3, (if i ≠ j then (1 : ℚ) else 0)) = 6 := by
    simp only [Fin.sum_univ_three]
    norm_num
  refine ⟨htot, havg, ?_, hord, ?_⟩ <;> linarith

-- Adaptive greedy `(1/2)`-approximation helper building a `CutQueryTree` of depth `5 * k`
-- maintaining two disjoint shores `S, T` covering `{v : Fin n | v.1 < i}`.
private noncomputable def greedyCutTreeAux (n : ℕ) :
    (k : ℕ) → ℕ → Finset (Fin n) → Finset (Fin n) → CutQueryTree n ℝ (Finset (Fin n)) (5 * k)
  | 0, _, S, _ => .leaf S
  | k + 1, i, S, T =>
      if h : i < n then
        let v : Fin n := ⟨i, h⟩
        .branch {v} fun f_v =>
        .branch S fun f_S =>
        .branch T fun f_T =>
        .branch (insert v S) fun f_Sv =>
        .branch (insert v T) fun f_Tv =>
          let wS := (f_S + f_v - f_Sv) / 2
          let wT := (f_T + f_v - f_Tv) / 2
          if wT ≤ wS then greedyCutTreeAux n k (i + 1) S (insert v T)
          else greedyCutTreeAux n k (i + 1) (insert v S) T
      else
        .branch ∅ fun _ =>
        .branch ∅ fun _ =>
        .branch ∅ fun _ =>
        .branch ∅ fun _ =>
        .branch ∅ fun _ =>
          greedyCutTreeAux n k (i + 1) S T

/-- Cut-weight identity for disjoint sets `A, B`:
`betweenWeight G A B = (cutWeight G A + cutWeight G B - cutWeight G (A ∪ B)) / 2`. -/
theorem betweenWeight_eq_cutWeight_combo {n : ℕ} (G : WeightedGraph n ℝ)
    {A B : Finset (Fin n)} (hdisj : Disjoint A B) :
    betweenWeight G A B = (cutWeight G A + cutWeight G B - cutWeight G (A ∪ B)) / 2 := by
  have hsum :
      cutWeight G A + cutWeight G B - cutWeight G (A ∪ B) = 2 * betweenWeight G A B := by
    unfold cutWeight betweenWeight
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold edgeCrosses edgeBetween
    by_cases h1A : e.1.1 ∈ A <;> by_cases h1B : e.1.1 ∈ B <;>
      by_cases h2A : e.1.2 ∈ A <;> by_cases h2B : e.1.2 ∈ B
    all_goals
      try (exfalso; exact Finset.disjoint_left.mp hdisj h1A h1B)
      try (exfalso; exact Finset.disjoint_left.mp hdisj h2A h2B)
    all_goals (simp [h1A, h1B, h2A, h2B]; try ring)
  linarith

-- Total weight of edges whose endpoints both have index `< i`.
private noncomputable def prefixEdgeWeight {n : ℕ} (G : WeightedGraph n ℝ) (i : ℕ) : ℝ :=
  ∑ e : EdgeSlot n, if e.1.1.1 < i ∧ e.1.2.1 < i then G.w e else 0

/-- Soundness invariant for `greedyCutTreeAux`: if `S, T` are disjoint with `S ∪ T = {v | v.1 < i}`
and `prefixEdgeWeight G i ≤ 2 * betweenWeight G S T`, then the final cut returned by
`greedyCutTreeAux n k i S T` (for `n - i = k`) has cut weight at least `(1 / 2) * totalEdgeWeight G`. -/
private theorem greedyCutTreeAux_spec (n : ℕ) (G : WeightedGraph n ℝ) :
    ∀ (k : ℕ) (i : ℕ), n - i = k → ∀ (S T : Finset (Fin n)),
      Disjoint S T → (∀ v : Fin n, (v ∈ S ∨ v ∈ T) ↔ v.1 < i) →
      prefixEdgeWeight G i ≤ 2 * betweenWeight G S T →
      (1 / 2 : ℝ) * totalEdgeWeight G ≤
        cutWeight G ((greedyCutTreeAux n k i S T).eval G) := by
  intro k
  induction k with
  | zero =>
      intro i hk S T hdisj hcov hinv
      have hi_ge : n ≤ i := by omega
      change (1 / 2 : ℝ) * totalEdgeWeight G ≤ cutWeight G S
      have hT_eq : T = Finset.univ \ S := by
        ext v
        have hv : v ∈ S ∨ v ∈ T := (hcov v).mpr (lt_of_lt_of_le v.2 hi_ge)
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · intro hvT hvS; exact Finset.disjoint_left.mp hdisj hvS hvT
        · intro hnotS; exact hv.resolve_left hnotS
      have hbet : betweenWeight G S T = cutWeight G S := by
        rw [hT_eq]
        unfold betweenWeight cutWeight edgeBetween edgeCrosses
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases h1 : e.1.1 ∈ S <;> by_cases h2 : e.1.2 ∈ S <;> simp [h1, h2]
      have hpref : prefixEdgeWeight G i = totalEdgeWeight G := by
        unfold prefixEdgeWeight totalEdgeWeight
        refine Finset.sum_congr rfl fun e _ => ?_
        simp [lt_of_lt_of_le e.1.1.2 hi_ge, lt_of_lt_of_le e.1.2.2 hi_ge]
      linarith
  | succ k ih =>
      intro i hk S T hdisj hcov hinv
      have hi_lt : i < n := by omega
      let v : Fin n := ⟨i, hi_lt⟩
      have hv_notS : v ∉ S := fun h => by have := (hcov v).mp (Or.inl h); dsimp [v] at this; omega
      have hv_notT : v ∉ T := fun h => by have := (hcov v).mp (Or.inr h); dsimp [v] at this; omega
      have hdisj_vS : Disjoint {v} S := Finset.disjoint_singleton_left.mpr hv_notS
      have hdisj_vT : Disjoint {v} T := Finset.disjoint_singleton_left.mpr hv_notT
      have hwS_eq : (cutWeight G S + cutWeight G {v} - cutWeight G (insert v S)) / 2 =
          betweenWeight G {v} S := by
        have h := betweenWeight_eq_cutWeight_combo G hdisj_vS
        rw [Finset.singleton_union] at h
        linarith
      have hwT_eq : (cutWeight G T + cutWeight G {v} - cutWeight G (insert v T)) / 2 =
          betweenWeight G {v} T := by
        have h := betweenWeight_eq_cutWeight_combo G hdisj_vT
        rw [Finset.singleton_union] at h
        linarith
      have hstep_eval :
          (greedyCutTreeAux n (k + 1) i S T).eval G =
          (if betweenWeight G {v} T ≤ betweenWeight G {v} S
           then (greedyCutTreeAux n k (i + 1) S (insert v T)).eval G
           else (greedyCutTreeAux n k (i + 1) (insert v S) T).eval G) := by
        dsimp only [greedyCutTreeAux]
        simp only [hi_lt, ↓reduceDIte, CutQueryTree.eval, CutQueryTree.evalOracle]
        rw [hwS_eq, hwT_eq]
        split_ifs <;> rfl
      rw [hstep_eval]
      have hpref_step : prefixEdgeWeight G (i + 1) =
          prefixEdgeWeight G i + betweenWeight G {v} S + betweenWeight G {v} T := by
        unfold prefixEdgeWeight betweenWeight
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        have h12 : e.1.1.1 < e.1.2.1 := e.2
        have hmem_v1 : e.1.1 ∈ ({v} : Finset (Fin n)) ↔ e.1.1.1 = i := by
          simp [v, Fin.ext_iff]
        have hmem_v2 : e.1.2 ∈ ({v} : Finset (Fin n)) ↔ e.1.2.1 = i := by
          simp [v, Fin.ext_iff]
        by_cases hlt2 : e.1.2.1 < i
        · have hlt1 : e.1.1.1 < i := lt_trans h12 hlt2
          have hne1 : e.1.1.1 ≠ i := by omega
          have hne2 : e.1.2.1 ≠ i := by omega
          simp [hlt1, hlt2, Nat.lt_succ_of_lt hlt1, Nat.lt_succ_of_lt hlt2, edgeBetween,
            hmem_v1, hmem_v2, hne1, hne2]
        · by_cases heq2 : e.1.2.1 = i
          · have hlt1 : e.1.1.1 < i := by omega
            have hlt1' : e.1.1.1 < i + 1 := by omega
            have hlt2' : e.1.2.1 < i + 1 := by omega
            have hcov1 := (hcov e.1.1).mpr hlt1
            have hne1 : e.1.1.1 ≠ i := by omega
            rcases hcov1 with h1S | h1T
            · have h1notT : e.1.1 ∉ T := Finset.disjoint_left.mp hdisj h1S
              simp [hlt2, heq2, hlt1', hlt2', edgeBetween, hmem_v1, hmem_v2, h1S, h1notT,
                hv_notS, hv_notT, hne1]
            · have h1notS : e.1.1 ∉ S := Finset.disjoint_right.mp hdisj h1T
              simp [hlt2, heq2, hlt1', hlt2', edgeBetween, hmem_v1, hmem_v2, h1T, h1notS,
                hv_notS, hv_notT, hne1]
          · have hnlt1 : ¬ (e.1.1.1 < i ∧ e.1.2.1 < i) := fun h => hlt2 h.2
            have hnlt2 : ¬ (e.1.1.1 < i + 1 ∧ e.1.2.1 < i + 1) := fun h => by omega
            have hne2 : e.1.2.1 ≠ i := heq2
            have h2notS : e.1.2 ∉ S := fun h => by
              have := (hcov e.1.2).mp (Or.inl h); omega
            have h2notT : e.1.2 ∉ T := fun h => by
              have := (hcov e.1.2).mp (Or.inr h); omega
            simp only [hnlt1, hnlt2, ↓reduceIte, edgeBetween, hmem_v1, hmem_v2, hne2, h2notS,
              h2notT, and_false, false_and, or_self, add_zero]
      by_cases hcmp : betweenWeight G {v} T ≤ betweenWeight G {v} S
      · simp only [hcmp, ↓reduceIte]
        refine ih (i + 1) (by omega) S (insert v T)
          (Finset.disjoint_insert_right.mpr ⟨hv_notS, hdisj⟩) ?_ ?_
        · intro x
          simp only [Finset.mem_insert]
          constructor
          · rintro (hxS | rfl | hxT)
            · exact Nat.lt_succ_of_lt ((hcov x).mp (Or.inl hxS))
            · dsimp [v]; omega
            · exact Nat.lt_succ_of_lt ((hcov x).mp (Or.inr hxT))
          · intro hx
            rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
            · rcases (hcov x).mpr hlt with hxS | hxT
              · exact Or.inl hxS
              · exact Or.inr (Or.inr hxT)
            · exact Or.inr (Or.inl (Fin.ext heq))
        · have hbet_add : betweenWeight G S (insert v T) =
              betweenWeight G S T + betweenWeight G {v} S := by
            unfold betweenWeight
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            unfold edgeBetween
            by_cases h1S : e.1.1 ∈ S <;> by_cases h2S : e.1.2 ∈ S <;>
              by_cases h1T : e.1.1 ∈ T <;> by_cases h2T : e.1.2 ∈ T <;>
              by_cases h1v : e.1.1 = v <;> by_cases h2v : e.1.2 = v
            all_goals
              try (exfalso; exact Finset.disjoint_left.mp hdisj h1S h1T)
              try (exfalso; exact Finset.disjoint_left.mp hdisj h2S h2T)
              try (exfalso; exact hv_notS (h1v ▸ h1S))
              try (exfalso; exact hv_notS (h2v ▸ h2S))
              try (exfalso; exact hv_notT (h1v ▸ h1T))
              try (exfalso; exact hv_notT (h2v ▸ h2T))
              try (exfalso; exact ne_of_lt e.2 (h1v.trans h2v.symm))
            all_goals (simp [h1S, h2S, h1T, h2T, h1v, h2v, hv_notS, hv_notT]; try ring)
          linarith
      · simp only [hcmp, ↓reduceIte]
        have hcmp' : betweenWeight G {v} S ≤ betweenWeight G {v} T := (not_le.mp hcmp).le
        refine ih (i + 1) (by omega) (insert v S) T
          (Finset.disjoint_insert_left.mpr ⟨hv_notT, hdisj⟩) ?_ ?_
        · intro x
          simp only [Finset.mem_insert]
          constructor
          · rintro ((rfl | hxS) | hxT)
            · dsimp [v]; omega
            · exact Nat.lt_succ_of_lt ((hcov x).mp (Or.inl hxS))
            · exact Nat.lt_succ_of_lt ((hcov x).mp (Or.inr hxT))
          · intro hx
            rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | heq
            · rcases (hcov x).mpr hlt with hxS | hxT
              · exact Or.inl (Or.inr hxS)
              · exact Or.inr hxT
            · exact Or.inl (Or.inl (Fin.ext heq))
        · have hbet_add : betweenWeight G (insert v S) T =
              betweenWeight G S T + betweenWeight G {v} T := by
            unfold betweenWeight
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => ?_
            unfold edgeBetween
            by_cases h1S : e.1.1 ∈ S <;> by_cases h2S : e.1.2 ∈ S <;>
              by_cases h1T : e.1.1 ∈ T <;> by_cases h2T : e.1.2 ∈ T <;>
              by_cases h1v : e.1.1 = v <;> by_cases h2v : e.1.2 = v
            all_goals
              try (exfalso; exact Finset.disjoint_left.mp hdisj h1S h1T)
              try (exfalso; exact Finset.disjoint_left.mp hdisj h2S h2T)
              try (exfalso; exact hv_notS (h1v ▸ h1S))
              try (exfalso; exact hv_notS (h2v ▸ h2S))
              try (exfalso; exact hv_notT (h1v ▸ h1T))
              try (exfalso; exact hv_notT (h2v ▸ h2T))
              try (exfalso; exact ne_of_lt e.2 (h1v.trans h2v.symm))
            all_goals (simp [h1S, h2S, h1T, h2T, h1v, h2v, hv_notS, hv_notT]; try ring)
          linarith

/-- **Lemma E.5 (`lemE5_det_adaptive_half_greedy`):** there exists an adaptive deterministic
`CutQueryTree` of depth `5 * n` that finds a `(1 / 2)`-approximate max cut for every weighted graph
`G : WeightedGraph n ℝ`. -/
theorem lemE5_det_adaptive_half_greedy (n : ℕ) :
    ∃ T : CutQueryTree n ℝ (Finset (Fin n)) (5 * n),
      SolvesApproxMaxCutFind n ℝ (1 / 2) T := by
  refine ⟨greedyCutTreeAux n n 0 ∅ ∅, fun G => ?_⟩
  have hspec := greedyCutTreeAux_spec n G n 0 (by omega) ∅ ∅ (Finset.disjoint_empty_left ∅)
    (fun v => by simp) (by
      have hp0 : prefixEdgeWeight G 0 = 0 := by unfold prefixEdgeWeight; simp
      have hb0 : betweenWeight G (∅ : Finset (Fin n)) ∅ = 0 := by
        unfold betweenWeight edgeBetween; simp
      linarith)
  exact le_trans (mul_le_mul_of_nonneg_left (maxCutValue_bounds G).2 (by norm_num)) hspec

end AppendixE

/-! ## Section 5: `Appendix C` Lower Bounds for `c < 1/2` -/

section AppendixC

/-- **Lemma C.2 (`lemC2_uncrossed_edge_prob`):** for `n ≥ 2` and any `q` cuts
`Q : Fin q → Finset (Fin n)`, the number of unordered edges `e : EdgeSlot n` crossing none of
`Q 0, ..., Q (q - 1)` satisfies
`((n : ℝ) - 2 ^ q) / (2 ^ q * (n - 1)) ≤ (#uncrossed : ℝ) / (Nat.choose n 2 : ℝ)`. -/
theorem lemC2_uncrossed_edge_prob {n q : ℕ} (hn : 2 ≤ n) (Q : Fin q → Finset (Fin n)) :
    let uncrossed := Finset.univ.filter fun e : EdgeSlot n => ∀ k : Fin q, ¬ edgeCrosses (Q k) e
    ((n : ℝ) - (2 ^ q : ℝ)) / ((2 ^ q : ℝ) * ((n : ℝ) - 1)) ≤
      (uncrossed.card : ℝ) / (Nat.choose n 2 : ℝ) := by
  intro uncrossed
  let sig : Fin n → (Fin q → Bool) := fun i k => decide (i ∈ Q k)
  let bucket : (Fin q → Bool) → Finset (Fin n) := fun b =>
    Finset.univ.filter fun i => sig i = b
  have hsame_bucket : ∀ e : EdgeSlot n,
      (∀ k : Fin q, ¬ edgeCrosses (Q k) e) ↔ sig e.1.1 = sig e.1.2 := by
    intro e
    simp only [edgeCrosses, not_not, funext_iff, sig]
    refine forall_congr' fun k => ?_
    by_cases h1 : e.1.1 ∈ Q k <;> by_cases h2 : e.1.2 ∈ Q k <;> simp [h1, h2]
  have hsum_nb : ∑ b : Fin q → Bool, ((bucket b).card : ℝ) = (n : ℝ) := by
    have hpart : (∑ b : Fin q → Bool, (bucket b).card) = Fintype.card (Fin n) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext i; simp [bucket]
      · intro b₁ _ b₂ _ hne
        exact Finset.disjoint_filter.mpr fun i _ h1 h2 => hne (h1.symm.trans h2)
    rw [Fintype.card_fin] at hpart
    exact_mod_cast hpart
  have huncrossed_eq : 2 * uncrossed.card =
      ∑ b : Fin q → Bool, (bucket b).card * ((bucket b).card - 1) := by
    have hdisj_b : ∀ b₁ b₂ : Fin q → Bool, b₁ ≠ b₂ →
        Disjoint (Finset.univ.filter fun e : EdgeSlot n => sig e.1.1 = b₁ ∧ sig e.1.2 = b₁)
          (Finset.univ.filter fun e : EdgeSlot n => sig e.1.1 = b₂ ∧ sig e.1.2 = b₂) := by
      intro b₁ b₂ hne
      rw [Finset.disjoint_filter]
      intro e _ h1 h2; exact hne (h1.1.symm.trans h2.1)
    have hunion : uncrossed =
        (Finset.univ : Finset (Fin q → Bool)).biUnion
          (fun b => Finset.univ.filter fun e : EdgeSlot n => sig e.1.1 = b ∧ sig e.1.2 = b) := by
      ext e
      simp only [uncrossed, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      rw [hsame_bucket]
      constructor
      · intro he; exact ⟨sig e.1.1, rfl, he.symm⟩
      · rintro ⟨b, h1, h2⟩; exact h1.trans h2.symm
    have hbucket_edges : ∀ b : Fin q → Bool,
        2 * (Finset.univ.filter fun e : EdgeSlot n => sig e.1.1 = b ∧ sig e.1.2 = b).card =
          (bucket b).card * ((bucket b).card - 1) := by
      intro b
      have hsub : (Finset.univ.filter fun e : EdgeSlot n => sig e.1.1 = b ∧ sig e.1.2 = b).card =
          Nat.choose (bucket b).card 2 := by
        let E_b := Finset.univ.filter fun e : EdgeSlot n => e.1.1 ∈ bucket b ∧ e.1.2 ∈ bucket b
        have hEq : (Finset.univ.filter fun e : EdgeSlot n => sig e.1.1 = b ∧ sig e.1.2 = b) = E_b := by
          ext e; simp [E_b, bucket]
        rw [hEq]
        rw [← Finset.card_powersetCard 2 (bucket b)]
        refine Finset.card_bij (fun e _ => {e.1.1, e.1.2}) ?_ ?_ ?_
        · intro e he
          have he' := (Finset.mem_filter.mp he).2
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.insert_subset_iff.mpr ⟨he'.1, Finset.singleton_subset_iff.mpr he'.2⟩, ?_⟩
          rw [Finset.card_pair (ne_of_lt e.2)]
        · intro e₁ _ e₂ _ heq
          have hp : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) ∧
              e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset (Fin n)) :=
            ⟨heq ▸ Finset.mem_insert_self _ _, heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp.1 with h1 | h1 <;> rcases hp.2 with h2 | h2
          · exact absurd (h1.trans h2.symm) (ne_of_lt e₁.2)
          · exact Subtype.ext (Prod.ext h1 h2)
          · have := lt_trans e₁.2 (h2 ▸ (h1 ▸ e₂.2)); exact absurd this (lt_irrefl _)
          · exact absurd (h1.trans h2.symm) (ne_of_lt e₁.2)
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs.2
          have hu : u ∈ bucket b := hs.1 (Finset.mem_insert_self _ _)
          have hv : v ∈ bucket b := hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          refine ⟨mkEdge u v huv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · unfold mkEdge; split_ifs <;> simp [hu, hv]
          · unfold mkEdge
            split_ifs
            · rfl
            · exact Finset.pair_comm v u
      rw [hsub, Nat.choose_two_right]
      have hdvd : 2 ∣ (bucket b).card * ((bucket b).card - 1) := by
        rcases Nat.even_or_odd (bucket b).card with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
        · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
      exact Nat.mul_div_cancel' hdvd
    rw [hunion, Finset.card_biUnion (fun b₁ _ b₂ _ h => hdisj_b b₁ b₂ h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => hbucket_edges b
  have hcs : (n : ℝ) ^ 2 ≤ (2 ^ q : ℝ) * ∑ b : Fin q → Bool, ((bucket b).card : ℝ) ^ 2 := by
    have hsq : (∑ b : Fin q → Bool, (1 : ℝ) * ((bucket b).card : ℝ)) ^ 2 ≤
        (∑ _b : Fin q → Bool, (1 : ℝ) ^ 2) * ∑ b : Fin q → Bool, ((bucket b).card : ℝ) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun b => ((bucket b).card : ℝ))
    have h1 : ∑ b : Fin q → Bool, (1 : ℝ) * ((bucket b).card : ℝ) = (n : ℝ) := by
      simpa using hsum_nb
    have h2 : ∑ _b : Fin q → Bool, (1 : ℝ) ^ 2 = (2 ^ q : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fun]
    rw [h1, h2] at hsq
    exact hsq
  have hsum_cast : (2 : ℝ) * (uncrossed.card : ℝ) =
      ∑ b : Fin q → Bool, (((bucket b).card : ℝ) ^ 2 - ((bucket b).card : ℝ)) := by
    have h1 : (2 : ℝ) * (uncrossed.card : ℝ) =
        ∑ b : Fin q → Bool, (((bucket b).card * ((bucket b).card - 1) : ℕ) : ℝ) := by
      exact_mod_cast huncrossed_eq
    rw [h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h0 : (bucket b).card = 0
    · simp [h0]
    · have h1le : 1 ≤ (bucket b).card := Nat.pos_of_ne_zero h0
      have hsub_cast : (((bucket b).card - 1 : ℕ) : ℝ) = ((bucket b).card : ℝ) - 1 := by
        simpa using Nat.cast_sub h1le
      rw [Nat.cast_mul, hsub_cast]
      ring
  have h2q_pos : (0 : ℝ) < (2 ^ q : ℝ) := by positivity
  have hchoose_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := by
    have : 0 < Nat.choose n 2 := Nat.choose_pos hn
    exact_mod_cast this
  have hchoose_eq : (2 : ℝ) * (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hdvd : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
    have h2 : 2 * Nat.choose n 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' hdvd]
    have h1le : 1 ≤ n := by omega
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub h1le
    calc (2 : ℝ) * (Nat.choose n 2 : ℝ) = ((2 * Nat.choose n 2 : ℕ) : ℝ) := by norm_cast
      _ = ((n * (n - 1) : ℕ) : ℝ) := by rw [h2]
      _ = (n : ℝ) * ((n : ℝ) - 1) := by rw [Nat.cast_mul, hsub]
  have hlow : (n : ℝ) ^ 2 / (2 ^ q : ℝ) - (n : ℝ) ≤ (2 : ℝ) * (uncrossed.card : ℝ) := by
    rw [hsum_cast, Finset.sum_sub_distrib, hsum_nb]
    have : (n : ℝ) ^ 2 / (2 ^ q : ℝ) ≤ ∑ b : Fin q → Bool, ((bucket b).card : ℝ) ^ 2 :=
      (div_le_iff₀ h2q_pos).mpr (by linarith)
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hdiv_step : ((n : ℝ) - (2 ^ q : ℝ)) * (n : ℝ) / (2 ^ q : ℝ) ≤
      (2 : ℝ) * (uncrossed.card : ℝ) := by
    have heq : ((n : ℝ) - (2 ^ q : ℝ)) * (n : ℝ) / (2 ^ q : ℝ) =
        (n : ℝ) ^ 2 / (2 ^ q : ℝ) - (n : ℝ) := by
      field_simp [h2q_pos.ne']
    rw [heq]; exact hlow
  rw [div_le_div_iff₀ (mul_pos h2q_pos hn1_pos) hchoose_pos]
  have hmul_lhs : ((n : ℝ) - (2 ^ q : ℝ)) * (Nat.choose n 2 : ℝ) =
      ((n : ℝ) - (2 ^ q : ℝ)) * (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hch : (Nat.choose n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith [hchoose_eq]
    rw [hch]; ring
  have hmul_rhs : (uncrossed.card : ℝ) * ((2 ^ q : ℝ) * ((n : ℝ) - 1)) =
      (2 * (uncrossed.card : ℝ)) * (2 ^ q : ℝ) * ((n : ℝ) - 1) / 2 := by ring
  rw [hmul_lhs, hmul_rhs]
  have h2q_div : ((n : ℝ) - (2 ^ q : ℝ)) * (n : ℝ) ≤ (2 * (uncrossed.card : ℝ)) * (2 ^ q : ℝ) :=
    (div_le_iff₀ h2q_pos).mp hdiv_step
  have hmul_pos : 0 < ((n : ℝ) - 1) / 2 := by linarith
  calc ((n : ℝ) - (2 ^ q : ℝ)) * (n : ℝ) * ((n : ℝ) - 1) / 2
      = (((n : ℝ) - (2 ^ q : ℝ)) * (n : ℝ)) * (((n : ℝ) - 1) / 2) := by ring
    _ ≤ ((2 * (uncrossed.card : ℝ)) * (2 ^ q : ℝ)) * (((n : ℝ) - 1) / 2) :=
        mul_le_mul_of_nonneg_right h2q_div hmul_pos.le
    _ = (2 * (uncrossed.card : ℝ)) * (2 ^ q : ℝ) * ((n : ℝ) - 1) / 2 := by ring

/-- Single-edge unweighted graph `G_e` with weight `1` on `e` and `0` elsewhere (`0` everywhere if
`none`). -/
def singleEdgeOrEmptyGraph (n : ℕ) (x : Option (EdgeSlot n)) : WeightedGraph n ℝ where
  w e := if x = some e then 1 else 0
  w_nonneg _ := by split_ifs <;> norm_num

/-- `maxCutValue` of `singleEdgeOrEmptyGraph n none` is `0` and of `some e` is `1`. -/
theorem maxCutValue_singleEdgeOrEmpty {n : ℕ} (x : Option (EdgeSlot n)) :
    maxCutValue (singleEdgeOrEmptyGraph n x) = match x with | none => 0 | some _ => 1 := by
  cases x with
  | none =>
      apply le_antisymm
      · obtain ⟨S, hS⟩ := exists_maxCut (singleEdgeOrEmptyGraph n none)
        rw [← hS]
        unfold cutWeight singleEdgeOrEmptyGraph
        simp
      · exact (maxCutValue_bounds _).1
  | some e =>
      apply le_antisymm
      · obtain ⟨S, hS⟩ := exists_maxCut (singleEdgeOrEmptyGraph n (some e))
        rw [← hS]
        unfold cutWeight singleEdgeOrEmptyGraph
        rw [Finset.sum_eq_single e]
        · split_ifs <;> norm_num
        · intro e' _ hne; simp [hne.symm]
        · intro hnot; exact absurd (Finset.mem_univ e) hnot
      · have hle := cutWeight_le_maxCutValue (singleEdgeOrEmptyGraph n (some e)) {e.1.1}
        have hwt : cutWeight (singleEdgeOrEmptyGraph n (some e)) {e.1.1} = 1 := by
          unfold cutWeight singleEdgeOrEmptyGraph
          rw [Finset.sum_eq_single e]
          · have hcr : edgeCrosses {e.1.1} e := by
              unfold edgeCrosses
              simp [(ne_of_lt e.2).symm]
            simp [hcr]
          · intro e' _ hne; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_univ e) hnot
        linarith

/-- Hard distribution for `Theorem C.1` over `(EdgeSlot n) × Bool`: `(e, false)` selects the
empty graph, `(e, true)` selects the single-edge graph on `e`. -/
noncomputable def appCHardInputDist (n : ℕ) (hn : 2 ≤ n) : InputDist (EdgeSlot n × Bool) :=
  haveI : Nonempty (EdgeSlot n) := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩⟩
  InputDist.uniform (EdgeSlot n × Bool)

open Classical in
/-- **Theorem C.1 (`thmC1_rand_eps_approx_fail_prob`):** for `n ≥ 2` and `0 < c < 1 / 2`, any
randomized `q`-query algorithm `D : CutRandTree n ℝ ℝ q` fails to achieve a `c`-approximation in
the value-estimation setting on the uniform hard distribution `appCHardInputDist n hn` with
probability at least `((n : ℝ) - 2^q) / (2^(q + 1) * (n - 1))` (and hence succeeds with
probability at most `1 - ((n : ℝ) - 2^q) / (2^(q + 1) * (n - 1))`). -/
theorem thmC1_rand_eps_approx_fail_prob {n q : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc0 : 0 < c) (hc : c < 1 / 2) (D : CutRandTree n ℝ ℝ q) :
    let graphOf : EdgeSlot n × Bool → WeightedGraph n ℝ :=
      fun x => if x.2 then singleEdgeOrEmptyGraph n (some x.1) else singleEdgeOrEmptyGraph n none
    let failProb : ℝ :=
      (appCHardInputDist n hn).expect fun x =>
        D.prob fun T => decide (¬ IsApproxCutVal c (maxCutValue (graphOf x)) (T.eval (graphOf x)))
    ((n : ℝ) - (2 ^ q : ℝ)) / ((2 ^ (q + 1) : ℝ) * ((n : ℝ) - 1)) ≤ failProb := by
  classical
  have _ := hc
  intro graphOf failProb
  let _instNE : Nonempty (EdgeSlot n) := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩⟩
  let cost : CutQueryTree n ℝ ℝ q → (EdgeSlot n × Bool) → ℝ := fun T x =>
    if IsApproxCutVal c (maxCutValue (graphOf x)) (T.eval (graphOf x)) then 0 else 1
  have hfin : (Set.range cost).Finite := by
    refine Set.Finite.subset (Set.Finite.pi fun _ => Set.toFinite ({0, 1} : Set ℝ)) ?_
    rintro f ⟨T, rfl⟩ x
    dsimp only [cost]
    split_ifs <;> simp
  have hdet_lb : ∀ T : CutQueryTree n ℝ ℝ q,
      ((n : ℝ) - (2 ^ q : ℝ)) / ((2 ^ (q + 1) : ℝ) * ((n : ℝ) - 1)) ≤
        (appCHardInputDist n hn).expect (fun x => cost T x) := by
    intro T
    let Qlist := T.traceQueries (singleEdgeOrEmptyGraph n none)
    have hlen : Qlist.length = q := T.traceQueriesOracle_length _
    let Q : Fin q → Finset (Fin n) := fun k => Qlist[k.1]'(by rw [hlen]; exact k.2)
    let uncrossed := Finset.univ.filter fun e : EdgeSlot n => ∀ k : Fin q, ¬ edgeCrosses (Q k) e
    have hagree_uncrossed : ∀ e ∈ uncrossed,
        T.eval (singleEdgeOrEmptyGraph n (some e)) = T.eval (singleEdgeOrEmptyGraph n none) := by
      intro e he
      refine T.eval_eq_of_traceQueries_agree ?_
      intro S hS
      obtain ⟨k, hk, hSk⟩ := List.mem_iff_getElem.mp hS
      have hnc : ¬ edgeCrosses (Q ⟨k, by rw [← hlen]; exact hk⟩) e :=
        (Finset.mem_filter.mp he).2 ⟨k, by rw [← hlen]; exact hk⟩
      have hnc' : ¬ edgeCrosses S e := by
        rw [← hSk]
        exact hnc
      unfold cutWeight singleEdgeOrEmptyGraph
      rw [Finset.sum_eq_single e]
      · simp [hnc']
      · intro e' _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_univ e) hnot
    have hout_fail : ∀ e ∈ uncrossed,
        ¬ (IsApproxCutVal c (maxCutValue (singleEdgeOrEmptyGraph n none))
              (T.eval (singleEdgeOrEmptyGraph n none)) ∧
           IsApproxCutVal c (maxCutValue (singleEdgeOrEmptyGraph n (some e)))
              (T.eval (singleEdgeOrEmptyGraph n (some e)))) := by
      intro e he ⟨h0, h1⟩
      rw [hagree_uncrossed e he] at h1
      rw [maxCutValue_singleEdgeOrEmpty none] at h0
      rw [maxCutValue_singleEdgeOrEmpty (some e)] at h1
      have hle0 : T.eval (singleEdgeOrEmptyGraph n none) ≤ 0 := by simpa using h0.2
      have hge1 : c * 1 ≤ T.eval (singleEdgeOrEmptyGraph n none) := h1.1
      linarith
    have hpair_ge1 : ∀ e ∈ uncrossed, 1 ≤ cost T (e, false) + cost T (e, true) := by
      intro e he
      have hnf := hout_fail e he
      dsimp only [cost, graphOf]
      simp only [↓reduceIte, Bool.false_eq_true]
      by_cases h0 : IsApproxCutVal c (maxCutValue (singleEdgeOrEmptyGraph n none))
          (T.eval (singleEdgeOrEmptyGraph n none))
      · have h1 : ¬ IsApproxCutVal c (maxCutValue (singleEdgeOrEmptyGraph n (some e)))
            (T.eval (singleEdgeOrEmptyGraph n (some e))) := fun h => hnf ⟨h0, h⟩
        simp [h0, h1]
      · simp [h0]; split_ifs <;> norm_num
    have hsum_cost : (uncrossed.card : ℝ) ≤ ∑ x : EdgeSlot n × Bool, cost T x := by
      rw [Fintype.sum_prod_type]
      calc (uncrossed.card : ℝ)
          = ∑ _e ∈ uncrossed, (1 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ uncrossed, (cost T (e, false) + cost T (e, true)) :=
            Finset.sum_le_sum hpair_ge1
        _ ≤ ∑ e : EdgeSlot n, (cost T (e, false) + cost T (e, true)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => by
              dsimp only [cost]; split_ifs <;> norm_num)
        _ = ∑ e : EdgeSlot n, (∑ b : Bool, cost T (e, b)) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Fintype.sum_bool, add_comm]
    have hcard_prod : (Fintype.card (EdgeSlot n × Bool) : ℝ) = 2 * (Nat.choose n 2 : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_bool, card_edgeSlot]
      push_cast; ring
    have hex_ge : (uncrossed.card : ℝ) / (2 * (Nat.choose n 2 : ℝ)) ≤
        (appCHardInputDist n hn).expect (fun x => cost T x) := by
      unfold InputDist.expect appCHardInputDist InputDist.uniform
      rw [← Finset.mul_sum, hcard_prod, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_left hsum_cost (by positivity)
    have hlemC2 := lemC2_uncrossed_edge_prob hn Q
    have hpow2 : (2 ^ (q + 1) : ℝ) = (2 ^ q : ℝ) * 2 := pow_succ (2 : ℝ) q
    have hhalf : ((n : ℝ) - (2 ^ q : ℝ)) / ((2 ^ (q + 1) : ℝ) * ((n : ℝ) - 1)) =
        (((n : ℝ) - (2 ^ q : ℝ)) / ((2 ^ q : ℝ) * ((n : ℝ) - 1))) / 2 := by
      rw [hpow2, mul_right_comm, ← div_div]
    rw [hhalf]
    have hdiv2 : ((uncrossed.card : ℝ) / (Nat.choose n 2 : ℝ)) / 2 =
        (uncrossed.card : ℝ) / (2 * (Nat.choose n 2 : ℝ)) := by
      rw [div_div, mul_comm]
    linarith [div_le_div_of_nonneg_right hlemC2 (by norm_num : (0 : ℝ) ≤ 2)]
  have hswap : failProb = D.expect (fun T => (appCHardInputDist n hn).expect (fun x => cost T x)) := by
    have hprob_eq : ∀ x : EdgeSlot n × Bool,
        D.prob (fun T => decide (¬ IsApproxCutVal c (maxCutValue (graphOf x)) (T.eval (graphOf x)))) =
          D.expect (fun T => cost T x) := by
      intro x
      unfold FinDist.prob
      refine D.expect_congr fun e _ => ?_
      dsimp only [cost]
      by_cases h : IsApproxCutVal c (maxCutValue (graphOf x)) (e.2.eval (graphOf x)) <;>
        simp [h]
    dsimp only [failProb, InputDist.expect]
    simp_rw [hprob_eq, D.expect_finset_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (D.expect_const_mul ((appCHardInputDist n hn).prob x) (fun T => cost T x)).symm
  rw [hswap]
  have hle_exp :
      D.expect (fun _ => ((n : ℝ) - (2 ^ q : ℝ)) / ((2 ^ (q + 1) : ℝ) * ((n : ℝ) - 1))) ≤
        D.expect (fun T => (appCHardInputDist n hn).expect (fun x => cost T x)) :=
    D.expect_le_expect fun e _ => hdet_lb e.2
  rwa [D.expect_const] at hle_exp

open Classical in
/-- **Corollary C.3 (`corC3_det_eps_approx_log_lb`):** for `n ≥ 2` and `0 < c < 1 / 2`, any
deterministic `CutQueryTree` achieving a `c`-approximation in the value-estimation setting must
satisfy `n ≤ 2 ^ q` (and hence `Real.logb 2 n ≤ q`). -/
theorem corC3_det_eps_approx_log_lb {n q : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc0 : 0 < c) (hc : c < 1 / 2)
    {T : CutQueryTree n ℝ ℝ q} (hT : SolvesApproxMaxCutValue n ℝ c T) :
    n ≤ 2 ^ q ∧ Real.logb 2 (n : ℝ) ≤ (q : ℝ) := by
  classical
  have hdet := thmC1_rand_eps_approx_fail_prob hn hc0 hc (FinDist.pure T)
  have hfail0 :
      (appCHardInputDist n hn).expect (fun x =>
        (FinDist.pure T).prob fun T' =>
          decide (¬ IsApproxCutVal c
            (maxCutValue (if x.2 then singleEdgeOrEmptyGraph n (some x.1)
              else singleEdgeOrEmptyGraph n none))
            (T'.eval (if x.2 then singleEdgeOrEmptyGraph n (some x.1)
              else singleEdgeOrEmptyGraph n none)))) = 0 := by
    unfold InputDist.expect
    refine Finset.sum_eq_zero fun x _ => ?_
    have hok : IsApproxCutVal c
        (maxCutValue (if x.2 then singleEdgeOrEmptyGraph n (some x.1)
          else singleEdgeOrEmptyGraph n none))
        (T.eval (if x.2 then singleEdgeOrEmptyGraph n (some x.1)
          else singleEdgeOrEmptyGraph n none)) := hT _
    unfold FinDist.prob
    simp [FinDist.expect_pure, hok]
  dsimp only at hdet
  rw [hfail0] at hdet
  have hden_pos : 0 < (2 ^ (q + 1) : ℝ) * ((n : ℝ) - 1) := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    positivity
  have hnum_nonpos : (n : ℝ) - (2 ^ q : ℝ) ≤ 0 := by
    have := (div_le_iff₀ hden_pos).mp hdet
    linarith
  have hn_le_r : (n : ℝ) ≤ (2 ^ q : ℝ) := by linarith
  have hn_le : n ≤ 2 ^ q := by exact_mod_cast hn_le_r
  refine ⟨hn_le, ?_⟩
  have hlog : Real.logb 2 (n : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ q) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < n)) hn_le_r
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hlog

open Classical in
/-- **Corollary C.4 (`corC4_rand_eps_approx_prob_lb`, repaired `[PRW24-P2-2]`):** for `n ≥ 2`,
`0 < c < 1 / 2`, and `0 < p`, if a randomized `q`-query algorithm `D : CutRandTree n ℝ ℝ q` fails
on `appCHardInputDist n hn` with probability at most `p`, then:
1. `(n : ℝ) ≤ (2 ^ q : ℝ) * (2 * p * n - 2 * p + 1)` and `0 < 2 * p * n - 2 * p + 1`;
2. **Case `p > 1 / 2`:** `2 * p - (2 * p - 1) / n < 2 * p`, hence
   `1 / (2 * p) < (2 ^ q : ℝ)` and `Real.logb 2 (1 / p) - 1 < q`;
3. **Case `0 < p ≤ 1 / 2`:** `2 * p ≤ 2 * p - (2 * p - 1) / n`, hence
   `1 / (2 * p + (1 - 2 * p) / n) ≤ (2 ^ q : ℝ)` and
   `Real.logb 2 (1 / p) - 1 - Real.logb 2 (1 + (1 - 2 * p) / (2 * p * n)) ≤ q`. -/
theorem corC4_rand_eps_approx_prob_lb {n q : ℕ} (hn : 2 ≤ n) {c p : ℝ}
    (hc0 : 0 < c) (hc : c < 1 / 2) (hp0 : 0 < p) (D : CutRandTree n ℝ ℝ q)
    (hfail :
      (appCHardInputDist n hn).expect (fun x =>
        D.prob fun T =>
          decide (¬ IsApproxCutVal c
            (maxCutValue (if x.2 then singleEdgeOrEmptyGraph n (some x.1)
              else singleEdgeOrEmptyGraph n none))
            (T.eval (if x.2 then singleEdgeOrEmptyGraph n (some x.1)
              else singleEdgeOrEmptyGraph n none)))) ≤ p) :
    ((n : ℝ) ≤ (2 ^ q : ℝ) * (2 * p * (n : ℝ) - 2 * p + 1) ∧
      0 < 2 * p * (n : ℝ) - 2 * p + 1) ∧
    (1 / 2 < p → Real.logb 2 (1 / p) - 1 < (q : ℝ)) ∧
    (p ≤ 1 / 2 →
      Real.logb 2 (1 / p) - 1 - Real.logb 2 (1 + (1 - 2 * p) / (2 * p * (n : ℝ))) ≤ (q : ℝ)) := by
  classical
  have hlb := thmC1_rand_eps_approx_fail_prob hn hc0 hc D
  have hle_p : ((n : ℝ) - (2 ^ q : ℝ)) / ((2 ^ (q + 1) : ℝ) * ((n : ℝ) - 1)) ≤ p :=
    hlb.trans hfail
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2q_pos : (0 : ℝ) < (2 ^ q : ℝ) := by positivity
  have hden_pos : 0 < (2 ^ (q + 1) : ℝ) * ((n : ℝ) - 1) := by positivity
  have hmul : (n : ℝ) - (2 ^ q : ℝ) ≤ p * ((2 ^ (q + 1) : ℝ) * ((n : ℝ) - 1)) :=
    (div_le_iff₀ hden_pos).mp hle_p
  have hre : (n : ℝ) ≤ (2 ^ q : ℝ) * (2 * p * (n : ℝ) - 2 * p + 1) := by
    rw [pow_succ] at hmul
    linarith
  have hpos_lin : 0 < 2 * p * (n : ℝ) - 2 * p + 1 := by
    have h1 : 2 * p * ((n : ℝ) - 1) + 1 = 2 * p * (n : ℝ) - 2 * p + 1 := by ring
    rw [← h1]
    have : 0 < 2 * p * ((n : ℝ) - 1) := by positivity
    linarith
  refine ⟨⟨hre, hpos_lin⟩, ?_, ?_⟩
  · intro hp_half
    have hlt_2p : 2 * p * (n : ℝ) - 2 * p + 1 < 2 * p * (n : ℝ) := by linarith
    have hn_lt : (n : ℝ) < (2 ^ q : ℝ) * (2 * p * (n : ℝ)) :=
      lt_of_le_of_lt hre (mul_lt_mul_of_pos_left hlt_2p h2q_pos)
    have h12p : 1 / (2 * p) < (2 ^ q : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]
      have : (n : ℝ) * 1 < (n : ℝ) * ((2 ^ q : ℝ) * (2 * p)) := by linarith
      exact lt_of_mul_lt_mul_left this hn_pos.le
    have hlog : Real.logb 2 (1 / (2 * p)) < Real.logb 2 ((2 : ℝ) ^ q) :=
      Real.logb_lt_logb (by norm_num) (by positivity) h12p
    have hlog_eq : Real.logb 2 (1 / (2 * p)) = Real.logb 2 (1 / p) - 1 := by
      rw [show (1 / (2 * p) : ℝ) = (1 / p) / 2 by ring,
        Real.logb_div (by positivity) (by norm_num), Real.logb_self_eq_one (by norm_num)]
    have hlog_q : Real.logb 2 ((2 : ℝ) ^ q) = (q : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    linarith
  · intro hp_half
    have hdiv_ge : (n : ℝ) / (2 * p * (n : ℝ) - 2 * p + 1) ≤ (2 ^ q : ℝ) :=
      (div_le_iff₀ hpos_lin).mpr hre
    have hinv_eq : (n : ℝ) / (2 * p * (n : ℝ) - 2 * p + 1) =
        (1 / (2 * p)) / (1 + (1 - 2 * p) / (2 * p * (n : ℝ))) := by
      have hden_eq : 1 + (1 - 2 * p) / (2 * p * (n : ℝ)) =
          (2 * p * (n : ℝ) - 2 * p + 1) / (2 * p * (n : ℝ)) := by
        field_simp [hp0.ne', hn_pos.ne']; ring
      rw [hden_eq]
      field_simp [hp0.ne', hn_pos.ne', hpos_lin.ne']
    rw [hinv_eq] at hdiv_ge
    have hpos_den : 0 < 1 + (1 - 2 * p) / (2 * p * (n : ℝ)) := by
      have h1 : 0 ≤ 1 - 2 * p := by linarith
      have h2 : 0 < 2 * p * (n : ℝ) := by positivity
      have h3 : 0 ≤ (1 - 2 * p) / (2 * p * (n : ℝ)) := div_nonneg h1 h2.le
      linarith
    have hlog : Real.logb 2 ((1 / (2 * p)) / (1 + (1 - 2 * p) / (2 * p * (n : ℝ)))) ≤
        Real.logb 2 ((2 : ℝ) ^ q) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hdiv_ge
    rw [Real.logb_div (by positivity) hpos_den.ne'] at hlog
    rw [show (1 / (2 * p) : ℝ) = (1 / p) / 2 by ring,
      Real.logb_div (by positivity) (by norm_num),
      Real.logb_self_eq_one (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    exact hlog

end AppendixC

end PNP.PRW24SubHalfMaxCutBoundsCore
