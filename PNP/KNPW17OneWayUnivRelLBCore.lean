/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KNPW17UniversalRelationSketchCore
import PNP.MNSW98RoundEliminationCore
import PNP.ST13DiscreteGridIsoperimetricCore
import PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# KNPW17 One-Way Universal Relation Lower Bound Core (`§3.1`, Lemmas 1–6)

This module formalizes the information-theoretic and privacy-masking compression core for one-way
public-coin randomized protocols solving `URSubsetSizeRel`, `URSubsetRel`, and `URRel` from
Michael Kapralov, Jelani Nelson, Jakub Pachocki, Zhengyu Wang, David P. Woodruff, and
Mobin Yahyazadeh, *"Optimal Lower Bounds for Universal Relation, and for Samplers and Finding
Duplicates in Streams"* (`https://arxiv.org/abs/1704.00633`, *FOCS 2017*,
`doi:10.1109/FOCS.2017.50`, `Section 3.1`):

1. **Prefix-Free Codes, Kraft Inequality, & Source-Coding `Lemma 2`:**
   - Defines prefix-free binary codes `PrefixFree`, proves `kraft_inequality` by fixed-length
     cylinder packing, Shannon's source-coding bound `prefix_free_entropy_lb`, and `Lemma 2`
     (`knpw17_lemma2_source_coding_lb`) via an explicit prefix-free encoding of `(M, |S| - |B|, B, b)`.
2. **Binomial Saving `Lemma 4`:**
   - Proves `knpw17_lemma4_bits_saving`: telescoping ratio identity showing every `W ≤ m < n` yields
     `log (C(n, m)) - log (C(n, W)) ≥ (m - W) * log ((n - m) / m)`, hence in expectation over any
     Las Vegas compression scheme.
3. **Repaired Adaptivity Lemma (`Lemma 1`, `[KNPW17-E1]`) & Exact `16`-Element Counterexample:**
   - Uses the conditional entropy chain rule (`ST13DiscreteGridIsoperimetricCore`) to prove
     `knpw17_lemma1_adaptivity`: `Pr[f(X, Y) = 1] ≤ (I(X; Y) + ln 2) / ln (1 / δ)` (or
     `(I_2(X; Y) + 1) / log_2 (1 / δ)` in base-2 bits) when `X` is uniform and every fixed `y` has
     `Pr_X[f(X, y) = 1] ≤ δ`.
   - Constructs the exact `16`-element `Fin 16 × Fin 16` counterexample
     (`knpw17_lemma1_h2_counterexample`) refuting the printed `H_2(δ)` numerator.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KNPW17OneWayUnivRelLBCore

open Finset Real
open PNP.KNPW17UniversalRelationSketchCore
open PNP.MNSW98RoundEliminationCore
open PNP.ST13DiscreteGridIsoperimetricCore
open PNP.DBIPWAdaptiveVsNonAdaptiveLBTheorem

/-! ## Section 1: Prefix-Free Codes, Kraft Inequality, & Source-Coding (`Lemma 2`) -/

/-- A variable-length binary code `c : α → List Bool` is prefix-free if no distinct pair of
inputs produces one codeword as a prefix of the other. -/
def PrefixFree {α : Type} (c : α → List Bool) : Prop :=
  ∀ a₁ a₂ : α, a₁ ≠ a₂ → ¬ (c a₁ <+: c a₂)

/-- Encode a natural number `x` into a fixed-length little-endian bit list of length `width`. -/
def natToBits : Nat → Nat → List Bool
  | 0, _ => []
  | w + 1, x => decide (x % 2 = 1) :: natToBits w (x / 2)

/-- Length of `natToBits width x` equals `width`. -/
@[simp]
theorem natToBits_length : ∀ (width x : Nat), (natToBits width x).length = width
  | 0, _ => rfl
  | w + 1, x => by simp [natToBits, natToBits_length w (x / 2)]

/-- Fixed-length binary encoding `natToBits width` is injective on `Fin (2 ^ width)`. -/
theorem natToBits_inj : ∀ (width : Nat) {x y : Nat},
    x < 2 ^ width → y < 2 ^ width → natToBits width x = natToBits width y → x = y
  | 0, x, y, hx, hy, _ => by
      simp only [pow_zero] at hx hy
      omega
  | w + 1, x, y, hx, hy, heq => by
      simp only [natToBits, List.cons.injEq, decide_eq_decide] at heq
      have hx' : x / 2 < 2 ^ w := by rw [pow_succ'] at hx; omega
      have hy' : y / 2 < 2 ^ w := by rw [pow_succ'] at hy; omega
      have hdiv := natToBits_inj w hx' hy' heq.2
      have hxmod : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have hymod : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases hxmod with h0 | h1 <;> rcases hymod with g0 | g1
      · omega
      · exfalso; have := heq.1.mpr g1; omega
      · exfalso; have := heq.1.mp h1; omega
      · omega

/-- Number of `L`-bit strings `w : Fin L → Bool` having a given prefix `l` of length `l.length ≤ L`
equals `2 ^ (L - l.length)`. -/
theorem card_prefix_cylinder (L : Nat) (l : List Bool) (hl : l.length ≤ L) :
    (Finset.univ.filter fun w : Fin L → Bool => (List.ofFn w).take l.length = l).card =
      2 ^ (L - l.length) := by
  classical
  let filt := Finset.univ.filter fun w : Fin L → Bool => (List.ofFn w).take l.length = l
  have hbij : filt.card = (Finset.univ : Finset (Fin (L - l.length) → Bool)).card := by
    refine Finset.card_bij
      (fun w _ j => w ⟨l.length + j.1, by omega⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := (Finset.mem_filter.mp hw₁).2
      have h2 := (Finset.mem_filter.mp hw₂).2
      funext i
      by_cases hi : i.1 < l.length
      · have hget1 := congrArg (fun bs : List Bool => bs.getD i.1 false) h1
        have hget2 := congrArg (fun bs : List Bool => bs.getD i.1 false) h2
        have hg : ∀ w : Fin L → Bool,
            ((List.ofFn w).take l.length).getD i.1 false = w i := fun w => by
          have hiL : i.1 < L := i.isLt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte,
            List.getElem?_ofFn, hiL, ↓reduceDIte, Option.getD_some]
        have hget1' := hget1
        have hget2' := hget2
        rw [hg w₁] at hget1'
        rw [hg w₂] at hget2'
        exact hget1'.trans hget2'.symm
      · have hiL : i.1 < L := i.isLt
        have hj_lt : i.1 - l.length < L - l.length := by omega
        have heqj := congrFun heq ⟨i.1 - l.length, hj_lt⟩
        have hidx : (⟨l.length + (i.1 - l.length), by omega⟩ : Fin L) = i :=
          Fin.ext (show l.length + (i.1 - l.length) = i.1 from by omega)
        rwa [hidx] at heqj
    · intro u _
      let w : Fin L → Bool := fun i =>
        if hi : i.1 < l.length then l[i.1]'hi
        else u ⟨i.1 - l.length, have hiL : i.1 < L := i.isLt; by omega⟩
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
        · simp [List.length_take, List.length_ofFn, Nat.min_eq_left hl]
        · have hk_len : k < l.length := by
            simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hl] at hk1
            exact hk1
          simp only [List.getElem_take, List.getElem_ofFn, w, hk_len, ↓reduceDIte]
      · funext j
        have hjL : j.1 < L - l.length := j.isLt
        have hn : ¬ (l.length + j.1 < l.length) := by omega
        simp only [w, hn, ↓reduceDIte]
        congr 1
        exact Fin.ext (show l.length + j.1 - l.length = j.1 from by omega)
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Kraft's Inequality:** Every prefix-free binary code `c : α → List Bool` on a finite type `α`
satisfies `∑ a : α, (1 / 2 : ℝ) ^ (c a).length ≤ 1`. -/
theorem kraft_inequality {α : Type} [Fintype α] {c : α → List Bool} (hpf : PrefixFree c) :
    ∑ a : α, (1 / 2 : ℝ) ^ (c a).length ≤ 1 := by
  classical
  let L : Nat := Finset.univ.sup fun a : α => (c a).length
  have hle_L : ∀ a : α, (c a).length ≤ L := fun a =>
    Finset.le_sup (f := fun x : α => (c x).length) (Finset.mem_univ a)
  let cyl : α → Finset (Fin L → Bool) := fun a =>
    Finset.univ.filter fun w : Fin L → Bool => (List.ofFn w).take (c a).length = c a
  have hdisj : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint cyl := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    by_cases hlen : (c a₁).length ≤ (c a₂).length
    · apply hpf a₁ a₂ hne
      have hsub : (List.ofFn w).take (c a₁).length =
          ((List.ofFn w).take (c a₂).length).take (c a₁).length := by
        rw [List.take_take, Nat.min_eq_left hlen]
      rw [h1, h2] at hsub
      exact hsub ▸ List.take_prefix (c a₁).length (c a₂)
    · apply hpf a₂ a₁ hne.symm
      have hlen2 : (c a₂).length ≤ (c a₁).length := by omega
      have hsub : (List.ofFn w).take (c a₂).length =
          ((List.ofFn w).take (c a₁).length).take (c a₂).length := by
        rw [List.take_take, Nat.min_eq_left hlen2]
      rw [h2, h1] at hsub
      exact hsub ▸ List.take_prefix (c a₂).length (c a₁)
  have hsum_nat : ∑ a : α, 2 ^ (L - (c a).length) ≤ 2 ^ L := by
    calc
      ∑ a : α, 2 ^ (L - (c a).length)
          = ∑ a : α, (cyl a).card :=
            Finset.sum_congr rfl fun a _ => (card_prefix_cylinder L (c a) (hle_L a)).symm
      _ = (Finset.univ.biUnion cyl).card :=
            (Finset.card_biUnion (fun a₁ ha₁ a₂ ha₂ hne => hdisj ha₁ ha₂ hne)).symm
      _ ≤ (Finset.univ : Finset (Fin L → Bool)).card :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ L := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := pow_pos (by norm_num) L
  have hcast : ∑ a : α, ((2 ^ (L - (c a).length) : Nat) : ℝ) ≤ ((2 ^ L : Nat) : ℝ) := by
    exact_mod_cast hsum_nat
  have hdiv : ∑ a : α, ((2 ^ (L - (c a).length) : Nat) : ℝ) / (2 : ℝ) ^ L ≤ 1 := by
    rw [← Finset.sum_div, div_le_one h2L_pos]
    simpa using hcast
  refine le_trans (le_of_eq ?_) hdiv
  refine Finset.sum_congr rfl fun a _ => ?_
  have haL := hle_L a
  have hpow : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - (c a).length) * (2 : ℝ) ^ (c a).length := by
    rw [← pow_add]; congr 1; omega
  push_cast
  rw [hpow, div_mul_cancel_left₀ (pow_ne_zero _ (by norm_num)), one_div, inv_pow]

/-- **Shannon Source-Coding Bound for Prefix-Free Codes:** For any distribution `p : α → ℝ` and
any prefix-free code `c : α → List Bool`,
`discreteEntropy p / Real.log 2 ≤ ∑ a : α, p a * ((c a).length : ℝ)`. -/
theorem prefix_free_entropy_lb {α : Type} [Fintype α] (p : α → ℝ)
    (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a : α, p a = 1)
    {c : α → List Bool} (hpf : PrefixFree c) :
    discreteEntropy p / Real.log 2 ≤ ∑ a : α, p a * ((c a).length : ℝ) := by
  let q : α → ℝ := fun a => (1 / 2 : ℝ) ^ (c a).length
  have hq_nn : ∀ a, 0 ≤ q a := fun a => pow_nonneg (by norm_num) _
  have hq_pos : ∀ a, 0 < q a := fun a => pow_pos (by norm_num) _
  have hq_sum : ∑ a : α, q a ≤ 1 := kraft_inequality hpf
  have hkl := discreteKL_nonneg p q hp_nn hp_sum hq_nn hq_sum (fun a _ => (hq_pos a).ne')
  have hrel : discreteKL p q =
      Real.log 2 * (∑ a : α, p a * ((c a).length : ℝ)) - discreteEntropy p := by
    unfold discreteKL discreteEntropy
    have hdiff :
        ∑ a : α, (if p a = 0 then (0 : ℝ) else p a * Real.log (p a / q a)) =
          ∑ a : α, ((if p a = 0 then (0 : ℝ) else p a * (((c a).length : ℝ) * Real.log 2)) -
            (if p a = 0 then (0 : ℝ) else -p a * Real.log (p a))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : p a = 0
      · simp [ha]
      · have hpa_pos : 0 < p a := lt_of_le_of_ne (hp_nn a) (Ne.symm ha)
        have hq_inv : p a / q a = p a * (2 : ℝ) ^ (c a).length := by
          dsimp [q]; rw [one_div, inv_pow, div_inv_eq_mul]
        simp only [ha, ↓reduceIte]
        rw [hq_inv, Real.log_mul hpa_pos.ne' (pow_ne_zero _ (by norm_num)), Real.log_pow]
        ring
    rw [hdiff, Finset.sum_sub_distrib]
    congr 1
    calc
      ∑ a : α, (if p a = 0 then (0 : ℝ) else p a * (((c a).length : ℝ) * Real.log 2))
          = ∑ a : α, (p a * ((c a).length : ℝ)) * Real.log 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : p a = 0 <;> simp [ha]; ring
      _ = (∑ a : α, p a * ((c a).length : ℝ)) * Real.log 2 := (Finset.sum_mul _ _ _).symm
      _ = Real.log 2 * ∑ a : α, p a * ((c a).length : ℝ) := by ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2_pos]
  linarith

/-- Uniform specialization of `prefix_free_entropy_lb`: any prefix-free code on nonempty
`[Fintype α]` has average codeword length at least `Real.log (Fintype.card α) / Real.log 2`. -/
theorem prefix_free_unif_len_lb {α : Type} [Fintype α] [Nonempty α]
    {c : α → List Bool} (hpf : PrefixFree c) :
    Real.log (Fintype.card α : ℝ) / Real.log 2 ≤
      (1 / (Fintype.card α : ℝ)) * ∑ a : α, ((c a).length : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hunif_ent : discreteEntropy (@unifDist α _) = Real.log (Fintype.card α : ℝ) := by
    unfold discreteEntropy
    have hne : ((Fintype.card α : ℝ))⁻¹ ≠ 0 := inv_ne_zero hcard_pos.ne'
    have hpt : ∀ a : α, (if (@unifDist α _ a) = 0 then (0 : ℝ) else
        - (@unifDist α _ a) * Real.log (@unifDist α _ a)) =
        Real.log (Fintype.card α : ℝ) / (Fintype.card α : ℝ) := by
      intro a
      simp only [unifDist, one_div, hne, ↓reduceIte, Real.log_inv]
      ring
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_pos.ne']
  have hlb := prefix_free_entropy_lb (@unifDist α _)
    (isDist_unifDist.nonneg) (isDist_unifDist.sum_eq_one) hpf
  rw [hunif_ent] at hlb
  refine hlb.trans_eq ?_
  unfold unifDist
  rw [← Finset.mul_sum]

/-- Ceiling logarithm bound: for any `k : Nat`, `(Nat.clog 2 k : ℝ) ≤ Real.log (max 1 k) / Real.log 2 + 1`. -/
theorem nat_clog_two_le_log_add_one (k : Nat) :
    (Nat.clog 2 k : ℝ) ≤ Real.log (max 1 (k : ℝ)) / Real.log 2 + 1 := by
  by_cases hc : Nat.clog 2 k = 0
  · rw [hc, Nat.cast_zero]
    have hmax1 : (1 : ℝ) ≤ max 1 (k : ℝ) := le_max_left _ _
    have hlog_nn : 0 ≤ Real.log (max 1 (k : ℝ)) := Real.log_nonneg hmax1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : 0 ≤ Real.log (max 1 (k : ℝ)) / Real.log 2 := div_nonneg hlog_nn hlog2.le
    linarith
  · have hc_pos : 1 ≤ Nat.clog 2 k := Nat.pos_of_ne_zero hc
    have hlt_k : 2 ^ (Nat.clog 2 k - 1) < k := by
      by_contra hle
      push Not at hle
      have hc_le := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
      omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hlt_k)
    have hpow_r : (2 : ℝ) ^ (Nat.clog 2 k - 1) < (k : ℝ) := by exact_mod_cast hlt_k
    have hlog_lt := Real.log_lt_log (pow_pos (by norm_num) _) hpow_r
    rw [Real.log_pow] at hlog_lt
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmax_eq : max 1 (k : ℝ) = (k : ℝ) := max_eq_right (by
      have : 1 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt_k)
      exact_mod_cast this)
    rw [hmax_eq]
    have hcast_sub : ((Nat.clog 2 k - 1 : Nat) : ℝ) = (Nat.clog 2 k : ℝ) - 1 := by
      rw [Nat.cast_sub hc_pos, Nat.cast_one]
    rw [hcast_sub] at hlog_lt
    rw [← sub_le_iff_le_add, le_div_iff₀ hlog2_pos]
    exact hlog_lt.le

/-- **KNPW17 Lemma 2 (`lemma:lb-meta`, Generalized Capacity Source-Coding Bound):**
Same prefix-free compression lower bound as `knpw17_lemma2_source_coding_lb`, allowing any
drop-count bound `m - D ≤ (B x S).card ≤ m` (costing `Nat.clog 2 (D + 1)` bits for `m - |B|`,
whereas indicator bits `b` still cost `R` bits). -/
theorem knpw17_lemma2_source_coding_gen {n m s R D seeds : Nat} (hm : m ≤ n)
    (μ : Fin seeds → ℝ) (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_sum : ∑ x, μ x = 1)
    (msg : Fin seeds → {S : Finset (Fin n) // S.card = m} → Fin (2 ^ s))
    (B : Fin seeds → {S : Finset (Fin n) // S.card = m} → Finset (Fin n))
    (b : Fin seeds → {S : Finset (Fin n) // S.card = m} → Fin (2 ^ R))
    (hB_le : ∀ x S, (B x S).card ≤ m)
    (hB_ge : ∀ x S, m - D ≤ (B x S).card)
    (dec : Fin seeds → Fin (2 ^ s) → Finset (Fin n) → Fin (2 ^ R) → Finset (Fin n))
    (hdec : ∀ x S, dec x (msg x S) (B x S) (b x S) = S.1) :
    let SubM := {S : Finset (Fin n) // S.card = m}
    Real.log (Nat.choose n m : ℝ) / Real.log 2 ≤
      (s : ℝ) + (R : ℝ) + (Nat.clog 2 (D + 1) : ℝ) + 1 +
        ∑ x : Fin seeds, μ x *
          ((1 / (Nat.choose n m : ℝ)) *
            ∑ S : SubM, Real.log (Nat.choose n (B x S).card : ℝ) / Real.log 2) := by
  classical
  intro SubM
  let wD := Nat.clog 2 (D + 1)
  have hwD_bound : D + 1 ≤ 2 ^ wD := Nat.le_pow_clog (by decide : 1 < 2) (D + 1)
  have hSubM_card : Fintype.card SubM = Nat.choose n m := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun S : Finset (Fin n) => S.card = m) =
        (Finset.univ : Finset (Fin n)).powersetCard m := by
      ext S; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hSubM_pos : 0 < Fintype.card SubM := by
    rw [hSubM_card]
    exact Nat.choose_pos hm
  let : Nonempty SubM := Fintype.card_pos_iff.mp hSubM_pos
  have hper_seed : ∀ x : Fin seeds,
      Real.log (Nat.choose n m : ℝ) / Real.log 2 ≤
        (s : ℝ) + (R : ℝ) + (wD : ℝ) + 1 +
          (1 / (Nat.choose n m : ℝ)) *
            ∑ S : SubM, Real.log (Nat.choose n (B x S).card : ℝ) / Real.log 2 := by
    intro x
    let rankB : ∀ k : Nat, Finset (Fin n) → Nat := fun k T =>
      if h : T.card = k then
        ((Fintype.equivFin ((Finset.univ : Finset (Fin n)).powersetCard k))
          ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩⟩).1
      else 0
    have hrankB_lt : ∀ k (T : Finset (Fin n)),
        rankB k T < 2 ^ Nat.clog 2 (Nat.choose n k) := by
      intro k T
      dsimp only [rankB]
      by_cases h : T.card = k
      · simp only [h, ↓reduceDIte]
        have hlt := ((Fintype.equivFin ((Finset.univ : Finset (Fin n)).powersetCard k))
          ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩⟩).isLt
        have hc : Fintype.card ((Finset.univ : Finset (Fin n)).powersetCard k) = Nat.choose n k := by
          rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact lt_of_lt_of_le (hc ▸ hlt) (Nat.le_pow_clog (by decide) _)
      · simp only [h, ↓reduceDIte]
        exact pow_pos (by decide) _
    have hrankB_inj : ∀ k (T₁ T₂ : Finset (Fin n)), T₁.card = k → T₂.card = k →
        rankB k T₁ = rankB k T₂ → T₁ = T₂ := by
      intro k T₁ T₂ h1 h2 heq
      dsimp only [rankB] at heq
      simp only [h1, h2, ↓reduceDIte] at heq
      have hfin := (Fintype.equivFin ((Finset.univ : Finset (Fin n)).powersetCard k)).injective
        (Fin.ext heq)
      exact congrArg Subtype.val hfin
    let code : SubM → List Bool := fun S =>
      let d := m - (B x S).card
      natToBits s (msg x S).1 ++ (natToBits R (b x S).1 ++ (natToBits wD d ++
        natToBits (Nat.clog 2 (Nat.choose n (B x S).card)) (rankB (B x S).card (B x S))))
    have hpf : PrefixFree code := by
      intro S₁ S₂ hne hpref
      have htake_pref : ∀ {a b c d : List Bool},
          (a ++ b <+: c ++ d) → a.length = c.length → a = c ∧ b <+: d := by
        intro a b c d hab hlen
        rcases hab with ⟨tail, hcat⟩
        rw [List.append_assoc a b tail] at hcat
        have ht := congrArg (List.take a.length) hcat
        rw [List.take_left] at ht
        rw [hlen, List.take_left] at ht
        have hdrop := congrArg (List.drop a.length) hcat
        rw [List.drop_left] at hdrop
        rw [hlen, List.drop_left] at hdrop
        exact ⟨ht, ⟨tail, hdrop⟩⟩
      have hs_eq := htake_pref hpref (by simp)
      have hmsg_eq : msg x S₁ = msg x S₂ :=
        Fin.ext (natToBits_inj s (msg x S₁).isLt (msg x S₂).isLt hs_eq.1)
      have hb_eq := htake_pref hs_eq.2 (by simp)
      have hb'_eq : b x S₁ = b x S₂ :=
        Fin.ext (natToBits_inj R (b x S₁).isLt (b x S₂).isLt hb_eq.1)
      have hd_eq := htake_pref hb_eq.2 (by simp)
      have hd_lt1 : m - (B x S₁).card < 2 ^ wD := by
        have h1 := hB_ge x S₁; omega
      have hd_lt2 : m - (B x S₂).card < 2 ^ wD := by
        have h2 := hB_ge x S₂; omega
      have hdiff_eq : m - (B x S₁).card = m - (B x S₂).card :=
        natToBits_inj wD hd_lt1 hd_lt2 hd_eq.1
      have hcard_eq : (B x S₁).card = (B x S₂).card := by
        have h1 := hB_le x S₁; have h2 := hB_le x S₂; omega
      have hB_bits_eq :
          natToBits (Nat.clog 2 (Nat.choose n (B x S₁).card)) (rankB (B x S₁).card (B x S₁)) =
          natToBits (Nat.clog 2 (Nat.choose n (B x S₂).card)) (rankB (B x S₂).card (B x S₂)) := by
        have heqlen : (natToBits (Nat.clog 2 (Nat.choose n (B x S₁).card))
              (rankB (B x S₁).card (B x S₁))).length =
            (natToBits (Nat.clog 2 (Nat.choose n (B x S₂).card))
              (rankB (B x S₂).card (B x S₂))).length := by
          simp [hcard_eq]
        exact List.IsPrefix.eq_of_length hd_eq.2 heqlen
      have hrank_eq : rankB (B x S₂).card (B x S₁) = rankB (B x S₂).card (B x S₂) := by
        have h1_lt := hrankB_lt (B x S₁).card (B x S₁)
        have h2_lt := hrankB_lt (B x S₂).card (B x S₂)
        generalize (B x S₁).card = k₁ at hcard_eq hB_bits_eq h1_lt
        subst hcard_eq
        exact natToBits_inj (Nat.clog 2 (Nat.choose n (B x S₂).card)) h1_lt h2_lt hB_bits_eq
      have hB_eq : B x S₁ = B x S₂ :=
        hrankB_inj (B x S₂).card (B x S₁) (B x S₂) hcard_eq rfl hrank_eq
      have hS_eq : S₁.1 = S₂.1 := by
        rw [← hdec x S₁, ← hdec x S₂, hmsg_eq, hB_eq, hb'_eq]
      exact hne (Subtype.ext hS_eq)
    have hunif := prefix_free_unif_len_lb hpf
    rw [hSubM_card] at hunif
    refine le_trans hunif ?_
    have hlen_bound : ∀ S : SubM, ((code S).length : ℝ) ≤
        (s : ℝ) + (R : ℝ) + (wD : ℝ) + 1 +
          Real.log (Nat.choose n (B x S).card : ℝ) / Real.log 2 := by
      intro S
      have hclen : (code S).length = s + R + wD + Nat.clog 2 (Nat.choose n (B x S).card) := by
        dsimp only [code]; simp only [List.length_append, natToBits_length]; ring
      rw [hclen]
      have hclog := nat_clog_two_le_log_add_one (Nat.choose n (B x S).card)
      have hcho_ge : 1 ≤ Nat.choose n (B x S).card := Nat.choose_pos (le_trans (hB_le x S) hm)
      have hmax_eq : max 1 ((Nat.choose n (B x S).card : Nat) : ℝ) =
          (Nat.choose n (B x S).card : ℝ) := max_eq_right (by exact_mod_cast hcho_ge)
      rw [hmax_eq] at hclog
      push_cast
      linarith
    have hinv_nn : (0 : ℝ) ≤ 1 / (Nat.choose n m : ℝ) := by positivity
    calc
      (1 / (Nat.choose n m : ℝ)) * ∑ S : SubM, ((code S).length : ℝ)
          ≤ (1 / (Nat.choose n m : ℝ)) * ∑ S : SubM,
              ((s : ℝ) + (R : ℝ) + (wD : ℝ) + 1 +
                Real.log (Nat.choose n (B x S).card : ℝ) / Real.log 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => hlen_bound S) hinv_nn
      _ = (s : ℝ) + (R : ℝ) + (wD : ℝ) + 1 +
            (1 / (Nat.choose n m : ℝ)) *
              ∑ S : SubM, Real.log (Nat.choose n (B x S).card : ℝ) / Real.log 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hSubM_card,
              nsmul_eq_mul, mul_add]
            have hcho_ne : (Nat.choose n m : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
            field_simp [hcho_ne]
  have hweighted := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hper_seed x) (hμ_nn x)
  rw [← Finset.sum_mul, hμ_sum, one_mul] at hweighted
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ_sum, one_mul] at hweighted
  exact hweighted

/-- **KNPW17 Lemma 2 (`lemma:lb-meta`, Source-Coding Compression Lower Bound):**
Specialization of `knpw17_lemma2_source_coding_gen` for single-item-per-round encodings
(`m - R ≤ (B x S).card ≤ m`). -/
theorem knpw17_lemma2_source_coding_lb {n m s R seeds : Nat} (hm : m ≤ n)
    (μ : Fin seeds → ℝ) (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_sum : ∑ x, μ x = 1)
    (msg : Fin seeds → {S : Finset (Fin n) // S.card = m} → Fin (2 ^ s))
    (B : Fin seeds → {S : Finset (Fin n) // S.card = m} → Finset (Fin n))
    (b : Fin seeds → {S : Finset (Fin n) // S.card = m} → Fin (2 ^ R))
    (hB_le : ∀ x S, (B x S).card ≤ m)
    (hB_ge : ∀ x S, m - R ≤ (B x S).card)
    (dec : Fin seeds → Fin (2 ^ s) → Finset (Fin n) → Fin (2 ^ R) → Finset (Fin n))
    (hdec : ∀ x S, dec x (msg x S) (B x S) (b x S) = S.1) :
    let SubM := {S : Finset (Fin n) // S.card = m}
    Real.log (Nat.choose n m : ℝ) / Real.log 2 ≤
      (s : ℝ) + (R : ℝ) + (Nat.clog 2 (R + 1) : ℝ) + 1 +
        ∑ x : Fin seeds, μ x *
          ((1 / (Nat.choose n m : ℝ)) *
            ∑ S : SubM, Real.log (Nat.choose n (B x S).card : ℝ) / Real.log 2) :=
  knpw17_lemma2_source_coding_gen hm μ hμ_nn hμ_sum msg B b hB_le hB_ge dec hdec

/-- Equivalence characterizing `Nat.clog 2 k ≤ c` in terms of `k ≤ 2 ^ c`. -/
theorem nat_clog_two_le_iff (k c : Nat) : Nat.clog 2 k ≤ c ↔ k ≤ 2 ^ c :=
  Nat.clog_le_iff_le_pow (by decide : 1 < 2)

/-! ## Section 2: Binomial Saving (`Lemma 4`) -/

/-- **Pointwise Binomial Saving Identity (`KNPW17 Lemma 4` core):**
For `W ≤ m < n`, `((m - W : Nat) : ℝ) * Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) ≤
Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n W : ℝ)`. -/
theorem choose_log_diff_ge {n m W : Nat} (hm_pos : 1 ≤ m) (hmn : m < n) (hWm : W ≤ m) :
    ((m - W : Nat) : ℝ) * Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) ≤
      Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n W : ℝ) := by
  have htelesc :
      ∑ k ∈ Finset.Ico W m, (Real.log (Nat.choose n (k + 1) : ℝ) - Real.log (Nat.choose n k : ℝ)) =
        Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n W : ℝ) := by
    have hsplit : ∀ f : Nat → ℝ,
        ∑ k ∈ Finset.Ico W m, (f (k + 1) - f k) = f m - f W := fun f => by
      clear hm_pos hmn
      induction m, hWm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top hk, ih]
          ring
    exact hsplit (fun k => Real.log (Nat.choose n k : ℝ))
  have hterm : ∀ k ∈ Finset.Ico W m,
      Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) ≤
        Real.log (Nat.choose n (k + 1) : ℝ) - Real.log (Nat.choose n k : ℝ) := by
    intro k hk
    have hkm : k < m := (Finset.mem_Ico.mp hk).2
    have hkn : k ≤ n := by omega
    have hk1n : k + 1 ≤ n := by omega
    have hc_k : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    have hc_k1 : (0 : ℝ) < (Nat.choose n (k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk1n)
    have hsucc := Nat.choose_succ_right_eq n k
    have hsucc_r : (Nat.choose n (k + 1) : ℝ) * ((k + 1 : Nat) : ℝ) =
        (Nat.choose n k : ℝ) * ((n - k : Nat) : ℝ) := by exact_mod_cast hsucc
    have hk1_pos : (0 : ℝ) < ((k + 1 : Nat) : ℝ) := by positivity
    have hdiv_eq : (Nat.choose n (k + 1) : ℝ) / (Nat.choose n k : ℝ) =
        ((n - k : Nat) : ℝ) / ((k + 1 : Nat) : ℝ) := by
      field_simp [hc_k.ne', hk1_pos.ne']
      linarith
    have hratio_le : ((n - m : Nat) : ℝ) / (m : ℝ) ≤
        ((n - k : Nat) : ℝ) / ((k + 1 : Nat) : ℝ) := by
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      rw [div_le_div_iff₀ hm_pos_r hk1_pos]
      have hnm_le : ((n - m : Nat) : ℝ) ≤ ((n - k : Nat) : ℝ) := by exact_mod_cast (by omega : n - m ≤ n - k)
      have hk1_le : ((k + 1 : Nat) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ m)
      have hnm_nn : (0 : ℝ) ≤ ((n - m : Nat) : ℝ) := by positivity
      exact mul_le_mul hnm_le hk1_le (by positivity) (by positivity)
    have hpos_lhs : 0 < ((n - m : Nat) : ℝ) / (m : ℝ) := by
      have hnm_pos : 0 < n - m := by omega
      positivity
    rw [← Real.log_div hc_k1.ne' hc_k.ne', hdiv_eq]
    exact Real.log_le_log hpos_lhs hratio_le
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, htelesc] at hsum
  exact hsum

/-- **KNPW17 Lemma 4 (`lemma:bits-saving`, Binomial Saving in Expectation):**
For any distribution `μ : Ω → ℝ` and integer random variable `W : Ω → Nat` with `W ω ≤ m < n`
and `∑ ω, μ ω * (W ω : ℝ) ≤ m - d`, we have
`d * (Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2) ≤
∑ ω, μ ω * ((Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n (W ω) : ℝ)) / Real.log 2)`. -/
theorem knpw17_lemma4_bits_saving {Ω : Type} [Fintype Ω] {n m : Nat}
    (hm_pos : 1 ≤ m) (hmn : m < n) (h2m : 2 * m ≤ n)
    (μ : Ω → ℝ) (hμ_nn : ∀ ω, 0 ≤ μ ω) (hμ_sum : ∑ ω, μ ω = 1)
    (W : Ω → Nat) (hW_le : ∀ ω, W ω ≤ m)
    {d : ℝ} (hd_exp : ∑ ω, μ ω * (W ω : ℝ) ≤ (m : ℝ) - d) :
    d * (Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2) ≤
      ∑ ω, μ ω * ((Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n (W ω) : ℝ)) / Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio_ge1 : (1 : ℝ) ≤ ((n - m : Nat) : ℝ) / (m : ℝ) := by
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    rw [one_le_div hm_pos_r]
    exact_mod_cast (by omega : m ≤ n - m)
  have hlog_nn : 0 ≤ Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le
  have hd_le_exp : d ≤ ∑ ω, μ ω * ((m - W ω : Nat) : ℝ) := by
    have hsub : ∑ ω, μ ω * ((m - W ω : Nat) : ℝ) = (m : ℝ) - ∑ ω, μ ω * (W ω : ℝ) := by
      calc
        ∑ ω, μ ω * ((m - W ω : Nat) : ℝ)
            = ∑ ω, (μ ω * (m : ℝ) - μ ω * (W ω : ℝ)) := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Nat.cast_sub (hW_le ω)]; ring
        _ = (∑ ω, μ ω * (m : ℝ)) - ∑ ω, μ ω * (W ω : ℝ) := by rw [Finset.sum_sub_distrib]
        _ = (m : ℝ) - ∑ ω, μ ω * (W ω : ℝ) := by rw [← Finset.sum_mul, hμ_sum, one_mul]
    linarith
  have hpt : ∀ ω, μ ω * (((m - W ω : Nat) : ℝ) *
        (Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2)) ≤
      μ ω * ((Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n (W ω) : ℝ)) / Real.log 2) := by
    intro ω
    refine mul_le_mul_of_nonneg_left ?_ (hμ_nn ω)
    have hpt0 := choose_log_diff_ge hm_pos hmn (hW_le ω)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hlog2_pos]
    exact hpt0
  calc
    d * (Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2)
        ≤ (∑ ω, μ ω * ((m - W ω : Nat) : ℝ)) *
            (Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2) :=
          mul_le_mul_of_nonneg_right hd_le_exp hlog_nn
    _ = ∑ ω, μ ω * (((m - W ω : Nat) : ℝ) *
          (Real.log (((n - m : Nat) : ℝ) / (m : ℝ)) / Real.log 2)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ω _ => by ring
    _ ≤ ∑ ω, μ ω * ((Real.log (Nat.choose n m : ℝ) - Real.log (Nat.choose n (W ω) : ℝ)) /
          Real.log 2) := Finset.sum_le_sum fun ω _ => hpt ω

/-! ## Section 3: Repaired Adaptivity Lemma (`Lemma 1`, `[KNPW17-E1]`) & Counterexample -/

/-- Auxiliary identity: entropy of a deterministic function `(x ↦ (f x, x))` on `X` equals the
entropy of `X` itself. -/
theorem entropy_graph_eq {X : Type} [Fintype X] (p : X → ℝ) (f : X → Bool) :
    entropy (fun bx : Bool × X => if f bx.2 = bx.1 then p bx.2 else 0) = entropy p := by
  unfold entropy
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **KNPW17 Lemma 1 (Repaired `[KNPW17-E1]`): Bounded-MI Adaptivity Inequality.**
Let `p : X × Y → ℝ` be a joint distribution with uniform marginal on `X` (`pairMargA p = unifDist`),
and let `f : X → Y → Bool` satisfy `∀ y, (∑ x : X, if f x y = true then unifDist x else 0) ≤ δ`
for `0 < δ < 1`. Defining `q := ∑ xy : X × Y, if f xy.1 xy.2 = true then p xy else 0` and
mutual information in nats `I_nat := entropy (pairMargB pYX) - condEntropyPair pYX` (where
`pYX (y, x) := p (x, y)`), we have:
`q ≤ (I_nat / Real.log 2 + 1) / (Real.log (1 / δ) / Real.log 2)`, equivalently
`q * Real.log (1 / δ) ≤ I_nat + Real.log 2`. -/
theorem knpw17_lemma1_adaptivity {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (p : X × Y → ℝ) (hp : IsDist p) (hp_unif : pairMargA p = @unifDist X _)
    (f : X → Y → Bool) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hf_bd : ∀ y : Y, (∑ x : X, if f x y = true then (@unifDist X _ x) else 0) ≤ δ) :
    let pYX : Y × X → ℝ := fun yx => p (yx.2, yx.1)
    let I_nat : ℝ := entropy (pairMargB pYX) - condEntropyPair pYX
    let q : ℝ := ∑ xy : X × Y, if f xy.1 xy.2 = true then p xy else 0
    q * Real.log (1 / δ) ≤ I_nat + Real.log 2 ∧
      q ≤ (I_nat / Real.log 2 + 1) / (Real.log (1 / δ) / Real.log 2) := by
  classical
  intro pYX I_nat q
  have hpYX : IsDist pYX := by
    refine ⟨fun yx => hp.nonneg (yx.2, yx.1), ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [pYX]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hp.sum_eq_one
  have hmargX : pairMargB pYX = @unifDist X _ := by
    funext x
    change ∑ y : Y, p (x, y) = unifDist x
    have := congrFun hp_unif x
    simpa [pairMargA] using this
  have hcardX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hentX : entropy (pairMargB pYX) = Real.log (Fintype.card X : ℝ) := by
    rw [hmargX]
    unfold entropy unifDist Real.negMulLog
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
    rw [Real.log_inv]
    field_simp [hcardX_pos.ne']
  have hper_y : ∀ y : Y, 0 < pairMargA pYX y →
      let cy := condPairB pYX y
      let py_true := ∑ x : X, if f x y = true then cy x else 0
      entropy cy ≤ Real.log 2 + (1 - py_true) * Real.log (Fintype.card X : ℝ) +
        py_true * (Real.log (Fintype.card X : ℝ) + Real.log δ) := by
    intro y hy_pos cy py_true
    have hcy : IsDist cy := isDist_condPairB hpYX y
    let pBX : Bool × X → ℝ := fun bx => if f bx.2 y = bx.1 then cy bx.2 else 0
    have hpBX : IsDist pBX := by
      refine ⟨fun bx => by dsimp [pBX]; split_ifs; exact hcy.nonneg _; exact le_rfl, ?_⟩
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have h1 : ∀ x : X, (∑ b : Bool, pBX (b, x)) = cy x := fun x => by
        rw [Finset.sum_eq_single (f x y)]
        · simp [pBX]
        · intro b _ hb; simp [pBX, hb.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [h1]
      exact hcy.sum_eq_one
    have hent_eq : entropy cy = entropy pBX := (entropy_graph_eq cy (fun x => f x y)).symm
    have hchain := entropy_pair_eq_add_cond hpBX
    have hmargA_pBX : pairMargA pBX = fun b => if b = true then py_true else 1 - py_true := by
      funext b
      unfold pairMargA
      dsimp only [pBX]
      cases b
      · have hsplit : (∑ x : X, if f x y = false then cy x else 0) +
            (∑ x : X, if f x y = true then cy x else 0) = ∑ x : X, cy x := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          cases f x y <;> simp
        rw [hcy.sum_eq_one] at hsplit
        simp only [Bool.false_eq_true, ↓reduceIte]
        change (∑ x : X, if f x y = false then cy x else 0) = 1 - py_true
        linarith
      · simp [py_true]
    have hmarg_B_le : entropy (pairMargA pBX) ≤ Real.log 2 := by
      have h2 := entropy_le_log_card (isDist_pairMargA hpBX)
      simpa using h2
    have hfalse_le : entropy (condPairB pBX false) ≤ Real.log (Fintype.card X : ℝ) :=
      entropy_le_log_card (isDist_condPairB hpBX false)
    have htrue_le : pairMargA pBX true * entropy (condPairB pBX true) ≤
        py_true * (Real.log (Fintype.card X : ℝ) + Real.log δ) := by
      rw [hmargA_pBX]
      simp only [↓reduceIte]
      by_cases hpt0 : py_true = 0
      · simp [hpt0]
      · have hpt_pos : 0 < py_true := by
          have hnn : 0 ≤ py_true := Finset.sum_nonneg fun x _ => by
            split_ifs; exact hcy.nonneg x; exact le_rfl
          exact lt_of_le_of_ne hnn (Ne.symm hpt0)
        refine mul_le_mul_of_nonneg_left ?_ hpt_pos.le
        let goodX := Finset.univ.filter fun x : X => f x y = true
        have hgood_nonempty : goodX.Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty] at hem
          have hz : py_true = 0 := by
            dsimp only [py_true]
            refine Finset.sum_eq_zero fun x _ => ?_
            have hnot : f x y ≠ true := fun h => by
              have hm : x ∈ goodX := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              rw [hem] at hm; exact Finset.notMem_empty _ hm
            simp [hnot]
          exact hpt0 hz
        have hgood_pos : (0 : ℝ) < (goodX.card : ℝ) := Nat.cast_pos.mpr hgood_nonempty.card_pos
        have hgood_le_δ : (goodX.card : ℝ) ≤ δ * (Fintype.card X : ℝ) := by
          have hfb := hf_bd y
          have hsum_good : (∑ x : X, if f x y = true then (@unifDist X _ x) else 0) =
              (goodX.card : ℝ) / (Fintype.card X : ℝ) := by
            rw [← Finset.sum_filter]
            change ∑ _x ∈ goodX, ((1 : ℝ) / (Fintype.card X : ℝ)) = _
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          rw [hsum_good, div_le_iff₀ hcardX_pos] at hfb
          exact hfb
        have hcond_supp : ∀ x : X, x ∉ goodX → condPairB pBX true x = 0 := by
          intro x hx
          have hnot : f x y ≠ true := fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hma : pairMargA pBX true = py_true := by rw [hmargA_pBX]; simp
          simp only [condPairB, hma, hpt0, ↓reduceIte, pBX, hnot, Bool.false_eq_true, zero_div]
        let pSub : goodX → ℝ := fun x => condPairB pBX true x.1
        have hpSub : IsDist pSub := by
          have hcd := isDist_condPairB hpBX true
          refine ⟨fun x => hcd.nonneg x.1, ?_⟩
          have htot : (∑ x : goodX, pSub x) = ∑ x : X, condPairB pBX true x := by
            rw [Finset.sum_coe_sort goodX (fun x => condPairB pBX true x)]
            exact Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hcond_supp x hx)
          rw [htot, hcd.sum_eq_one]
        let : Nonempty goodX := hgood_nonempty.coe_sort
        have hent_sub_eq : entropy (condPairB pBX true) = entropy pSub := by
          unfold entropy
          rw [← Finset.sum_subset (Finset.subset_univ goodX)
            (fun x _ hx => by simp [hcond_supp x hx, Real.negMulLog])]
          exact (Finset.sum_coe_sort goodX (fun x => Real.negMulLog (condPairB pBX true x))).symm
        have hsub_le := entropy_le_log_card hpSub
        rw [Fintype.card_coe] at hsub_le
        have hlog_bd : Real.log (goodX.card : ℝ) ≤ Real.log (Fintype.card X : ℝ) + Real.log δ := by
          rw [← Real.log_mul hcardX_pos.ne' hδ0.ne', mul_comm]
          exact Real.log_le_log hgood_pos hgood_le_δ
        linarith
    have hpair_true_nn : 0 ≤ pairMargA pBX true := (isDist_pairMargA hpBX).nonneg true
    have hpair_false_nn : 0 ≤ pairMargA pBX false := (isDist_pairMargA hpBX).nonneg false
    have hfalse_term : pairMargA pBX false * entropy (condPairB pBX false) ≤
        (1 - py_true) * Real.log (Fintype.card X : ℝ) := by
      rw [hmargA_pBX]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1py_nn : 0 ≤ 1 - py_true := by
        have hp_le1 : py_true ≤ 1 := by
          dsimp only [py_true]
          rw [← hcy.sum_eq_one]
          exact Finset.sum_le_sum fun x _ => by split_ifs; exact le_rfl; exact hcy.nonneg x
        linarith
      exact mul_le_mul_of_nonneg_left hfalse_le h1py_nn
    have hcond_sum : condEntropyPair pBX =
        pairMargA pBX true * entropy (condPairB pBX true) +
        pairMargA pBX false * entropy (condPairB pBX false) := by
      unfold condEntropyPair
      rw [Fintype.sum_bool]
    linarith
  have hcond_le : condEntropyPair pYX ≤
      Real.log 2 + Real.log (Fintype.card X : ℝ) - q * Real.log (1 / δ) := by
    have hq_eq : q = ∑ y : Y, pairMargA pYX y *
        (∑ x : X, if f x y = true then condPairB pYX y x else 0) := by
      unfold q
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hy0 : pairMargA pYX y = 0
      · have hp0 : p (x, y) = 0 := by
          have := Finset.single_le_sum (fun x' _ => hpYX.nonneg (y, x')) (Finset.mem_univ x)
          have hsum : pairMargA pYX y = ∑ x' : X, pYX (y, x') := rfl
          linarith [hpYX.nonneg (y, x)]
        split_ifs <;> simp [hy0, hp0]
      · split_ifs
        · simp only [condPairB, hy0, ↓reduceIte, pYX]
          exact (mul_div_cancel₀ _ hy0).symm
        · simp
    have hsum_y : condEntropyPair pYX ≤
        ∑ y : Y, pairMargA pYX y * (Real.log 2 + Real.log (Fintype.card X : ℝ) +
          (∑ x : X, if f x y = true then condPairB pYX y x else 0) * Real.log δ) := by
      unfold condEntropyPair
      refine Finset.sum_le_sum fun y _ => ?_
      rcases ((isDist_pairMargA hpYX).nonneg y).eq_or_lt with hz | hpos
      · simp [← hz]
      · refine mul_le_mul_of_nonneg_left ?_ hpos.le
        have hpy := hper_y y hpos
        linarith
    have hrhs_eq :
        (∑ y : Y, pairMargA pYX y * (Real.log 2 + Real.log (Fintype.card X : ℝ) +
          (∑ x : X, if f x y = true then condPairB pYX y x else 0) * Real.log δ)) =
          Real.log 2 + Real.log (Fintype.card X : ℝ) - q * Real.log (1 / δ) := by
      have hexp : ∀ y : Y,
          pairMargA pYX y * (Real.log 2 + Real.log (Fintype.card X : ℝ) +
            (∑ x : X, if f x y = true then condPairB pYX y x else 0) * Real.log δ) =
            pairMargA pYX y * (Real.log 2 + Real.log (Fintype.card X : ℝ)) +
            (pairMargA pYX y * (∑ x : X, if f x y = true then condPairB pYX y x else 0)) *
              Real.log δ := fun y => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, (isDist_pairMargA hpYX).sum_eq_one,
        one_mul, ← hq_eq, one_div, Real.log_inv]
      ring
    linarith
  have hmain : q * Real.log (1 / δ) ≤ I_nat + Real.log 2 := by
    dsimp only [I_nat]
    rw [hentX]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_inv_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hδ0 |>.mpr hδ1)
  refine ⟨hmain, ?_⟩
  rw [le_div_iff₀ (div_pos hlog_inv_pos hlog2_pos)]
  calc
    q * (Real.log (1 / δ) / Real.log 2) = (q * Real.log (1 / δ)) / Real.log 2 := by ring
    _ ≤ (I_nat + Real.log 2) / Real.log 2 := div_le_div_of_nonneg_right hmain hlog2_pos.le
    _ = I_nat / Real.log 2 + 1 := by rw [add_div, div_self hlog2_pos.ne']

/-- **Exact `16`-Element Counterexample Refuting Printed `H_2(δ)` Form (`[KNPW17-E1]`):**
For `X = Y = Fin 16`, `f x y = decide (x = y)`, `δ = 1 / 16`, and the joint distribution
`p (x, y) = if x = y then 1 / 32 else 1 / 480`, the marginal of `X` is uniform,
`∀ y, Pr_{X ~ unif}[f X y = true] ≤ 1 / 16`, `Pr[f(X, Y) = 1] = 1 / 2`, yet
`I_2(X; Y) + H_2(1 / 16) < (1 / 2) * log_2(1 / (1 / 16)) = 2` (proved via `2 ^ 31 < 15 ^ 8` and
`183 < 256`). -/
theorem knpw17_lemma1_h2_counterexample :
    let p : Fin 16 × Fin 16 → ℝ := fun xy => if xy.1 = xy.2 then 1 / 32 else 1 / 480
    let pYX : Fin 16 × Fin 16 → ℝ := fun yx => p (yx.2, yx.1)
    let f : Fin 16 → Fin 16 → Bool := fun x y => decide (x = y)
    let I_nat := entropy (pairMargB pYX) - condEntropyPair pYX
    let q := ∑ xy : Fin 16 × Fin 16, if f xy.1 xy.2 = true then p xy else 0
    IsDist p ∧
      pairMargA p = @unifDist (Fin 16) _ ∧
      (∀ y : Fin 16, (∑ x : Fin 16, if f x y = true then @unifDist (Fin 16) _ x else 0) ≤ 1 / 16) ∧
      q = 1 / 2 ∧
      I_nat / Real.log 2 + binaryEntropy (1 / 16) / Real.log 2 <
        q * (Real.log 16 / Real.log 2) := by
  intro p pYX f I_nat q
  have hp : IsDist p := by
    refine ⟨fun xy => by dsimp [p]; split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_prod_type]
    have hrow : ∀ x : Fin 16, ∑ y : Fin 16, p (x, y) = (1 / 16 : ℝ) := by
      intro x
      have hsplit : (∑ y : Fin 16, p (x, y)) =
          p (x, x) + ∑ y ∈ Finset.univ.erase x, p (x, y) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      rw [hsplit]
      have hdiag : p (x, x) = 1 / 32 := by simp [p]
      have hoff : ∑ y ∈ Finset.univ.erase x, p (x, y) = 15 * (1 / 480 : ℝ) := by
        have heq : ∑ y ∈ Finset.univ.erase x, p (x, y) =
            ∑ _y ∈ Finset.univ.erase x, (1 / 480 : ℝ) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
          simp [p, hne]
        rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      rw [hdiag, hoff]
      norm_num
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hmargA : pairMargA p = @unifDist (Fin 16) _ := by
    funext x
    unfold pairMargA unifDist
    have hsplit : (∑ y : Fin 16, p (x, y)) =
        p (x, x) + ∑ y ∈ Finset.univ.erase x, p (x, y) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
    rw [hsplit]
    have hoff : ∑ y ∈ Finset.univ.erase x, p (x, y) = 15 * (1 / 480 : ℝ) := by
      have heq : ∑ y ∈ Finset.univ.erase x, p (x, y) =
          ∑ _y ∈ Finset.univ.erase x, (1 / 480 : ℝ) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
        simp [p, hne]
      rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    simp only [p, ↓reduceIte]
    rw [hoff, Fintype.card_fin]
    norm_num
  have hf_unif : ∀ y : Fin 16,
      (∑ x : Fin 16, if f x y = true then @unifDist (Fin 16) _ x else 0) ≤ 1 / 16 := by
    intro y
    rw [Finset.sum_eq_single y]
    · simp [f, unifDist]
    · intro x _ hx; simp [f, hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hq : q = 1 / 2 := by
    dsimp only [q]
    rw [Fintype.sum_prod_type]
    have hrow : ∀ x : Fin 16, (∑ y : Fin 16, if f x y = true then p (x, y) else 0) = 1 / 32 := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp [f, p]
      · intro y _ hy; simp [f, hy.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hpYX : IsDist pYX := by
    refine ⟨fun yx => hp.nonneg (yx.2, yx.1), ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [pYX]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hp.sum_eq_one
  have hmargA_YX : ∀ y : Fin 16, pairMargA pYX y = 1 / 16 := by
    intro y
    unfold pairMargA
    have hsplit : (∑ x : Fin 16, pYX (y, x)) =
        pYX (y, y) + ∑ x ∈ Finset.univ.erase y, pYX (y, x) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
    rw [hsplit]
    have hoff : ∑ x ∈ Finset.univ.erase y, pYX (y, x) = 15 * (1 / 480 : ℝ) := by
      have heq : ∑ x ∈ Finset.univ.erase y, pYX (y, x) =
          ∑ _x ∈ Finset.univ.erase y, (1 / 480 : ℝ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ y := (Finset.mem_erase.mp hx).1
        simp [pYX, p, hne]
      rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    simp only [pYX, p, ↓reduceIte]
    rw [hoff]
    norm_num
  have hmargB_YX : pairMargB pYX = @unifDist (Fin 16) _ := by
    funext x
    dsimp only [pairMargB, pYX]
    exact congrFun hmargA x
  have hentB : entropy (pairMargB pYX) = 4 * Real.log 2 := by
    rw [hmargB_YX]
    unfold entropy unifDist Real.negMulLog
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
    rw [Real.log_inv, show ((16 : Nat) : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
    ring
  have hcond_eq : condEntropyPair pYX = Real.log 2 + (1 / 2 : ℝ) * Real.log 15 := by
    have hper_y : ∀ y : Fin 16, entropy (condPairB pYX y) = Real.log 2 + (1 / 2 : ℝ) * Real.log 15 := by
      intro y
      unfold entropy
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
      have hy_val : condPairB pYX y y = 1 / 2 := by
        unfold condPairB
        rw [hmargA_YX y]
        norm_num [pYX, p]
      have hx_val : ∀ x ∈ Finset.univ.erase y, condPairB pYX y x = 1 / 30 := by
        intro x hx
        have hne : x ≠ y := (Finset.mem_erase.mp hx).1
        unfold condPairB
        rw [hmargA_YX y]
        simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, ↓reduceIte, pYX, p, hne]
        norm_num
      have hoff_sum : ∑ x ∈ Finset.univ.erase y, Real.negMulLog (condPairB pYX y x) =
          15 * Real.negMulLog (1 / 30) := by
        have heq : ∑ x ∈ Finset.univ.erase y, Real.negMulLog (condPairB pYX y x) =
            ∑ _x ∈ Finset.univ.erase y, Real.negMulLog (1 / 30) :=
          Finset.sum_congr rfl fun x hx => by rw [hx_val x hx]
        rw [heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      rw [hy_val, hoff_sum]
      unfold Real.negMulLog
      rw [show (1 / 30 : ℝ) = (30 : ℝ)⁻¹ by norm_num, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        Real.log_inv, Real.log_inv, show (30 : ℝ) = 2 * 15 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
      ring
    unfold condEntropyPair
    simp_rw [hmargA_YX, hper_y, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hbin : binaryEntropy (1 / 16) = 4 * Real.log 2 - (15 / 16 : ℝ) * Real.log 15 := by
    unfold binaryEntropy
    have h1 : (1 / 16 : ℝ) ≠ 0 := by norm_num
    have h2 : (1 - (1 / 16 : ℝ)) ≠ 0 := by norm_num
    simp only [h1, h2, ↓reduceIte]
    have hsub : (1 - (1 / 16 : ℝ)) = 15 / 16 := by norm_num
    rw [hsub, one_div, Real.log_inv, Real.log_div (by norm_num) (by norm_num),
      show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
    ring
  have hpow_lt : ((2 : ℝ) ^ 31) < ((15 : ℝ) ^ 8) := by
    exact_mod_cast (by decide : 2 ^ 31 < 15 ^ 8)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog15_lt : 31 * Real.log 2 < 8 * Real.log 15 := by
    have hl := Real.log_lt_log (pow_pos (by norm_num) 31) hpow_lt
    rwa [Real.log_pow, Real.log_pow] at hl
  have hlog15_ratio : (31 / 8 : ℝ) < Real.log 15 / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos]
    linarith
  have h16_eq : Real.log 16 / Real.log 2 = 4 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
    field_simp [hlog2_pos.ne']
    ring
  refine ⟨hp, hmargA, hf_unif, hq, ?_⟩
  rw [hq, h16_eq]
  have hsum_exact : I_nat / Real.log 2 + binaryEntropy (1 / 16) / Real.log 2 =
      7 - (23 / 16 : ℝ) * (Real.log 15 / Real.log 2) := by
    dsimp only [I_nat]
    rw [hentB, hcond_eq, hbin]
    field_simp [hlog2_pos.ne']
    ring
  rw [hsum_exact]
  nlinarith

/-! ## Section 4: Finite Pochhammer Bounds & `[KNPW17-E2]` `K ≥ 3` Threshold (`Lemmas 5–6`) -/

/-- Convexity bound (`[KNPW17-E2]` repair of `8/(3x)` on `0 < x ≤ 2`):
`1 / (1 - (2 : ℝ) ^ (-x)) ≤ 8 / (3 * x)` for every `0 < x ≤ 2`. -/
theorem one_div_one_sub_two_neg_le {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) :
    1 / (1 - (2 : ℝ) ^ (-x)) ≤ 8 / (3 * x) := by
  have h2_eq : (2 : ℝ) ^ (-x) = Real.exp (-Real.log 2 * x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hconv : Real.exp (-Real.log 2 * x) ≤ 1 - (3 / 8 : ℝ) * x := by
    let t := x / 2
    have ht0 : 0 ≤ t := by positivity
    have ht1 : 0 ≤ 1 - t := by dsimp [t]; linarith
    have hsum : (1 - t) + t = 1 := by ring
    have hcomb : (1 - t) * (0 : ℝ) + t * (-2 * Real.log 2) = -Real.log 2 * x := by
      dsimp [t]; ring
    have hc := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-2 * Real.log 2)) ht1 ht0 hsum
    rw [smul_eq_mul, smul_eq_mul, hcomb, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hc
    have hexp_neg2 : Real.exp (-2 * Real.log 2) = 1 / 4 := by
      rw [show (-2 * Real.log 2 : ℝ) = -(((2 : Nat) : ℝ) * Real.log 2) by norm_num, Real.exp_neg,
        ← Real.log_pow, Real.exp_log (by norm_num)]
      norm_num
    rw [hexp_neg2] at hc
    dsimp [t] at hc
    linarith
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-x) := by
    rw [h2_eq]
    linarith
  have h3x_pos : 0 < 3 * x := by positivity
  rw [h2_eq, div_le_div_iff₀ (by linarith : 0 < 1 - Real.exp (-Real.log 2 * x)) h3x_pos]
  linarith

/-- Finite Weierstrass product lower bound: if `∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1`, then
`1 - ∑ i ∈ s, p i ≤ ∏ i ∈ s, (1 - p i)`. -/
theorem weierstrass_prod_ge {ι : Type} [DecidableEq ι] (s : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1) :
    1 - ∑ i ∈ s, p i ≤ ∏ i ∈ s, (1 - p i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
      have hp_a := hp a (Finset.mem_insert_self _ _)
      have hp_s' : ∀ i ∈ s', 0 ≤ p i ∧ p i ≤ 1 := fun i hi => hp i (Finset.mem_insert_of_mem hi)
      have ih' := ih hp_s'
      have h1a : 0 ≤ 1 - p a := by linarith [hp_a.2]
      have hsum_nn : 0 ≤ ∑ i ∈ s', p i := Finset.sum_nonneg fun i hi => (hp_s' i hi).1
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have hmul := mul_le_mul_of_nonneg_left ih' h1a
      nlinarith [mul_nonneg hp_a.1 hsum_nn]

/-- Elementary factorial lower bound: `(N : ℝ) ^ N ≤ (Nat.factorial N : ℝ) * (Real.exp 1) ^ N`. -/
theorem nat_pow_le_factorial_mul_exp : ∀ N : Nat,
    (N : ℝ) ^ N ≤ (Nat.factorial N : ℝ) * (Real.exp 1) ^ N
  | 0 => by simp
  | N + 1 => by
      by_cases hN0 : N = 0
      · subst hN0
        norm_num
      · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
        have hstep : (1 + 1 / (N : ℝ)) ≤ Real.exp (1 / (N : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (N : ℝ))]
        have hpow : (1 + 1 / (N : ℝ)) ^ N ≤ (Real.exp (1 / (N : ℝ))) ^ N :=
          pow_le_pow_left₀ (by positivity) hstep N
        have hexp_eq : (Real.exp (1 / (N : ℝ))) ^ N = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp [hN_pos.ne']
        have h1add : ((N + 1 : Nat) : ℝ) / (N : ℝ) = 1 + 1 / (N : ℝ) := by
          push_cast
          field_simp [hN_pos.ne']
        rw [← h1add, hexp_eq, div_pow, div_le_iff₀ (pow_pos hN_pos N)] at hpow
        have ih := nat_pow_le_factorial_mul_exp N
        have hN1_nn : (0 : ℝ) ≤ ((N + 1 : Nat) : ℝ) := by positivity
        have he1_nn : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
        have hmul1 : ((N + 1 : Nat) : ℝ) ^ (N + 1) ≤
            ((N + 1 : Nat) : ℝ) * ((N : ℝ) ^ N * Real.exp 1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (hpow.trans_eq (mul_comm _ _)) hN1_nn
        have hmul2 : ((N + 1 : Nat) : ℝ) * ((N : ℝ) ^ N * Real.exp 1) ≤
            ((N + 1 : Nat) : ℝ) * ((Nat.factorial N : ℝ) * (Real.exp 1) ^ N * Real.exp 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ih he1_nn) hN1_nn
        have hrhs : ((N + 1 : Nat) : ℝ) * ((Nat.factorial N : ℝ) * (Real.exp 1) ^ N * Real.exp 1) =
            (Nat.factorial (N + 1) : ℝ) * (Real.exp 1) ^ (N + 1) := by
          rw [Nat.factorial_succ]
          push_cast
          rw [pow_succ]
          ring
        exact le_trans hmul1 (hmul2.trans_eq hrhs)

/-- Geometric tail sum on `[2, M)`: `∑ i ∈ Finset.Ico 2 M, (1 / 2 : ℝ) ^ i ≤ 1 / 2`. -/
theorem geom_half_ico2_le : ∀ M : Nat, ∑ i ∈ Finset.Ico 2 M, ((1 : ℝ) / 2) ^ i ≤ 1 / 2
  | 0 => by simp
  | 1 => by simp
  | 2 => by simp
  | M + 3 => by
      have hexact : ∀ k : Nat, ∑ i ∈ Finset.Ico 2 (k + 2), ((1 : ℝ) / 2) ^ i =
          1 / 2 - (1 / 2 : ℝ) ^ (k + 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k + 2), ih]
            rw [pow_succ]
            ring
      rw [show M + 3 = (M + 1) + 2 by omega, hexact (M + 1)]
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 2) := by positivity
      linarith

/-- **KNPW17 Lemma 6 (Finite Truncations, `[KNPW17-E2]`):**
For any `K ≥ 1` and any finite truncation length `r : Nat`,
`∏ j ∈ Finset.range r, 1 / (1 - (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ))) ≤ (2 : ℝ) ^ (5 * K)`. -/
theorem knpw17_lemma6_pochhammer_finite {K : Nat} (hK : 1 ≤ K) (r : Nat) :
    ∏ j ∈ Finset.range r, (1 / (1 - (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ)))) ≤
      (2 : ℝ) ^ (5 * K) := by
  let f : Nat → ℝ := fun j => 1 / (1 - (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ)))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hf_ge1 : ∀ j : Nat, 1 ≤ f j := by
    intro j
    dsimp only [f]
    have hexp_neg : -((j + 1 : Nat) : ℝ) / (K : ℝ) < 0 := by
      have hj1 : (0 : ℝ) < ((j + 1 : Nat) : ℝ) := by positivity
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hj1) hK_pos
    have h2_lt1 : (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ)) < 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) hexp_neg)
    have h2_pos : 0 < (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    rw [one_le_div (by linarith)]
    linarith
  have hpart1 : ∏ j ∈ Finset.range (2 * K), f j ≤ (2 : ℝ) ^ (4 * K) := by
    have hterm_le : ∀ j ∈ Finset.range (2 * K),
        f j ≤ (8 * (K : ℝ) / 3) / ((j + 1 : Nat) : ℝ) := by
      intro j hj
      have hj_lt : j < 2 * K := Finset.mem_range.mp hj
      let x : ℝ := ((j + 1 : Nat) : ℝ) / (K : ℝ)
      have hx0 : 0 < x := by dsimp [x]; positivity
      have hx2 : x ≤ 2 := by
        dsimp [x]
        rw [div_le_iff₀ hK_pos]
        exact_mod_cast (by omega : j + 1 ≤ 2 * K)
      have hbd := one_div_one_sub_two_neg_le hx0 hx2
      have hfx : f j = 1 / (1 - (2 : ℝ) ^ (-x)) := by
        dsimp only [f, x]
        congr 3
        ring
      have hrhs : 8 / (3 * x) = (8 * (K : ℝ) / 3) / ((j + 1 : Nat) : ℝ) := by
        dsimp only [x]
        have hj1 : ((j + 1 : Nat) : ℝ) ≠ 0 := by positivity
        field_simp [hK_pos.ne', hj1]
      exact hfx ▸ hrhs ▸ hbd
    have hprod_le : ∏ j ∈ Finset.range (2 * K), f j ≤
        ∏ j ∈ Finset.range (2 * K), ((8 * (K : ℝ) / 3) / ((j + 1 : Nat) : ℝ)) :=
      Finset.prod_le_prod₀ (fun j _ => le_trans zero_le_one (hf_ge1 j)) hterm_le
    have hprod_eval :
        (∏ j ∈ Finset.range (2 * K), ((8 * (K : ℝ) / 3) / ((j + 1 : Nat) : ℝ))) =
          (8 * (K : ℝ) / 3) ^ (2 * K) / (Nat.factorial (2 * K) : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      congr 1
      have hfac : ∀ m : Nat, (∏ j ∈ Finset.range m, ((j + 1 : Nat) : ℝ)) = (Nat.factorial m : ℝ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
            push_cast
            ring
      exact hfac (2 * K)
    have hfac_lb := nat_pow_le_factorial_mul_exp (2 * K)
    have hpow_fac_pos : 0 < (Nat.factorial (2 * K) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hexp_pos : 0 < ((2 * K : Nat) : ℝ) ^ (2 * K) :=
      pow_pos (by exact_mod_cast (by omega : 0 < 2 * K)) _
    have he1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hratio_le : (8 * (K : ℝ) / 3) ^ (2 * K) / (Nat.factorial (2 * K) : ℝ) ≤ (4 : ℝ) ^ (2 * K) := by
      have h1 : (8 * (K : ℝ) / 3) ^ (2 * K) / (Nat.factorial (2 * K) : ℝ) ≤
          (8 * (K : ℝ) / 3) ^ (2 * K) * (Real.exp 1) ^ (2 * K) / ((2 * K : Nat) : ℝ) ^ (2 * K) := by
        rw [div_le_div_iff₀ hpow_fac_pos hexp_pos]
        have hfac2 : ((2 * K : Nat) : ℝ) ^ (2 * K) ≤
            (Nat.factorial (2 * K) : ℝ) * (Real.exp 1) ^ (2 * K) := hfac_lb
        have hnn : 0 ≤ (8 * (K : ℝ) / 3) ^ (2 * K) := by positivity
        nlinarith
      have h2 : (8 * (K : ℝ) / 3) ^ (2 * K) * (Real.exp 1) ^ (2 * K) /
            ((2 * K : Nat) : ℝ) ^ (2 * K) =
          (4 * Real.exp 1 / 3) ^ (2 * K) := by
        rw [← mul_pow, ← div_pow]
        congr 1
        push_cast
        field_simp [hK_pos.ne']
        ring
      have h3 : (4 * Real.exp 1 / 3) ^ (2 * K) ≤ (4 : ℝ) ^ (2 * K) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      exact h1.trans (h2 ▸ h3)
    have h4eq : (4 : ℝ) ^ (2 * K) = (2 : ℝ) ^ (4 * K) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, show 2 * (2 * K) = 4 * K by ring]
    exact hprod_le.trans ((hprod_eval ▸ hratio_le).trans_eq h4eq)
  have hpart2 : ∏ j ∈ Finset.Ico (2 * K) r, f j ≤ (2 : ℝ) ^ K := by
    let g : Nat → ℝ := fun i => 1 / (1 - (1 / 2 : ℝ) ^ i)
    have hg_ge1 : ∀ i : Nat, 1 ≤ i → 1 ≤ g i := by
      intro i hi
      dsimp only [g]
      have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ i := by positivity
      have hp_lt1 : (1 / 2 : ℝ) ^ i < 1 := by
        have h12 : (1 / 2 : ℝ) ^ i ≤ 1 / 2 := by
          calc
            (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
            _ = 1 / 2 := pow_one _
        linarith
      rw [one_le_div (by linarith)]
      linarith
    have hf_le_g : ∀ j ∈ Finset.Ico (2 * K) r, f j ≤ g ((j + 1) / K) := by
      intro j hj
      have hj_ge : 2 * K ≤ j := (Finset.mem_Ico.mp hj).1
      have hq_ge2 : 2 ≤ (j + 1) / K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
      have hq_le : (((j + 1) / K : Nat) : ℝ) ≤ ((j + 1 : Nat) : ℝ) / (K : ℝ) := by
        rw [le_div_iff₀ hK_pos]
        exact_mod_cast Nat.div_mul_le_self (j + 1) K
      have hrpow_le : (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ)) ≤
          (1 / 2 : ℝ) ^ ((j + 1) / K) := by
        have h12_eq : (1 / 2 : ℝ) ^ ((j + 1) / K) =
            (2 : ℝ) ^ (-(((j + 1) / K : Nat) : ℝ)) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
        rw [h12_eq]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [neg_div]
        linarith
      have hden1 : 0 < 1 - (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ)) := by
        have h2_lt1 : (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ)) < 1 := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hexp_neg : -((j + 1 : Nat) : ℝ) / (K : ℝ) < 0 :=
            div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hK_pos
          exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) hexp_neg)
        linarith
      have hden2 : 0 < 1 - (1 / 2 : ℝ) ^ ((j + 1) / K) := by
        have hp_lt1 : (1 / 2 : ℝ) ^ ((j + 1) / K) < 1 := by
          have : (1 / 2 : ℝ) ^ ((j + 1) / K) ≤ 1 / 2 :=
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ (j + 1) / K)).trans_eq
              (pow_one _)
          linarith
        linarith
      dsimp only [f, g]
      rw [one_div_le_one_div hden1 hden2]
      linarith
    have hprod1 : ∏ j ∈ Finset.Ico (2 * K) r, f j ≤
        ∏ j ∈ Finset.Ico (2 * K) r, g ((j + 1) / K) :=
      Finset.prod_le_prod₀ (fun j _ => le_trans zero_le_one (hf_ge1 j)) hf_le_g
    let M : Nat := (r + 1) / K + 3
    let box : Finset (Nat × Fin K) := Finset.Ico 2 M ×ˢ (Finset.univ : Finset (Fin K))
    let injMap : Nat → Nat × Fin K := fun j =>
      ((j + 1) / K, ⟨(j + 1) % K, Nat.mod_lt _ hK⟩)
    have hinj_maps : ∀ j ∈ Finset.Ico (2 * K) r, injMap j ∈ box := by
      intro j hj
      have hj1 := (Finset.mem_Ico.mp hj).1
      have hj2 := (Finset.mem_Ico.mp hj).2
      have hq_ge2 : 2 ≤ (j + 1) / K := (Nat.le_div_iff_mul_le hK).mpr (by omega)
      have hq_ltM : (j + 1) / K < M := by
        have hle : (j + 1) / K ≤ (r + 1) / K := Nat.div_le_div_right (by omega)
        dsimp only [M]; omega
      exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hq_ge2, hq_ltM⟩, Finset.mem_univ _⟩
    have hinj_eq : ∀ j₁ ∈ Finset.Ico (2 * K) r, ∀ j₂ ∈ Finset.Ico (2 * K) r,
        injMap j₁ = injMap j₂ → j₁ = j₂ := by
      intro j₁ _ j₂ _ heq
      have hq := congrArg Prod.fst heq
      have hr := congrArg (fun p => p.2.1) heq
      have hd1 := Nat.div_add_mod (j₁ + 1) K
      have hd2 := Nat.div_add_mod (j₂ + 1) K
      dsimp only [injMap] at hq hr
      rw [hq, hr] at hd1
      omega
    have himg_eq :
        ∏ j ∈ Finset.Ico (2 * K) r, g ((j + 1) / K) =
          ∏ p ∈ (Finset.Ico (2 * K) r).image injMap, g p.1 := by
      symm
      exact Finset.prod_image (fun j₁ h1 j₂ h2 heq => hinj_eq j₁ h1 j₂ h2 heq)
    have hbox_sub : (Finset.Ico (2 * K) r).image injMap ⊆ box := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      exact hinj_maps j hj
    have hprod_box :
        ∏ p ∈ (Finset.Ico (2 * K) r).image injMap, g p.1 ≤ ∏ p ∈ box, g p.1 := by
      have hsub_ge1 : 1 ≤ ∏ p ∈ box \ (Finset.Ico (2 * K) r).image injMap, g p.1 := by
        have hone := Finset.prod_le_prod₀
          (s := box \ (Finset.Ico (2 * K) r).image injMap)
          (f := fun _ => (1 : ℝ)) (g := fun p => g p.1)
          (fun _ _ => zero_le_one) fun p hp => by
            have hp_box := (Finset.mem_sdiff.mp hp).1
            have hp1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hp_box).1).1
            exact hg_ge1 p.1 (by omega)
        rwa [Finset.prod_const_one] at hone
      have himg_nn : 0 ≤ ∏ p ∈ (Finset.Ico (2 * K) r).image injMap, g p.1 :=
        Finset.prod_nonneg fun p hp => by
          have hp_box := hbox_sub hp
          have hp1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hp_box).1).1
          exact le_trans zero_le_one (hg_ge1 p.1 (by omega))
      calc
        ∏ p ∈ (Finset.Ico (2 * K) r).image injMap, g p.1
            = 1 * ∏ p ∈ (Finset.Ico (2 * K) r).image injMap, g p.1 := (one_mul _).symm
        _ ≤ (∏ p ∈ box \ (Finset.Ico (2 * K) r).image injMap, g p.1) *
              ∏ p ∈ (Finset.Ico (2 * K) r).image injMap, g p.1 :=
            mul_le_mul_of_nonneg_right hsub_ge1 himg_nn
        _ = ∏ p ∈ box, g p.1 := Finset.prod_sdiff hbox_sub
    have hbox_eval : ∏ p ∈ box, g p.1 = (∏ i ∈ Finset.Ico 2 M, g i) ^ K := by
      dsimp only [box]
      simp only [Finset.prod_product, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow]
    have hsum_half : ∑ i ∈ Finset.Ico 2 M, (1 / 2 : ℝ) ^ i ≤ 1 / 2 := geom_half_ico2_le M
    have hweier := weierstrass_prod_ge (Finset.Ico 2 M) (fun i => (1 / 2 : ℝ) ^ i) fun i _ =>
      ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    have hprod_ico_ge : (1 / 2 : ℝ) ≤ ∏ i ∈ Finset.Ico 2 M, (1 - (1 / 2 : ℝ) ^ i) := by
      linarith
    have hprod_g_le2 : ∏ i ∈ Finset.Ico 2 M, g i ≤ 2 := by
      have hinv : ∏ i ∈ Finset.Ico 2 M, g i = (∏ i ∈ Finset.Ico 2 M, (1 - (1 / 2 : ℝ) ^ i))⁻¹ := by
        dsimp only [g]
        simp_rw [one_div]
        rw [Finset.prod_inv_distrib]
      rw [hinv, ← one_div, div_le_iff₀ (by linarith)]
      linarith
    have hpow_g : (∏ i ∈ Finset.Ico 2 M, g i) ^ K ≤ (2 : ℝ) ^ K :=
      pow_le_pow_left₀ (Finset.prod_nonneg fun i hi =>
        le_trans zero_le_one (hg_ge1 i (by have := (Finset.mem_Ico.mp hi).1; omega))) hprod_g_le2 K
    exact hprod1.trans (himg_eq ▸ hprod_box.trans ((hbox_eval ▸ hpow_g)))
  by_cases hr : r ≤ 2 * K
  · have hsub : Finset.range r ⊆ Finset.range (2 * K) := Finset.range_mono hr
    have hle1 : ∏ j ∈ Finset.range r, f j ≤ ∏ j ∈ Finset.range (2 * K), f j := by
      have hsub_ge1 : 1 ≤ ∏ j ∈ Finset.range (2 * K) \ Finset.range r, f j := by
        have hone := Finset.prod_le_prod₀
          (s := Finset.range (2 * K) \ Finset.range r)
          (f := fun _ => (1 : ℝ)) (g := f)
          (fun _ _ => zero_le_one) fun j _ => hf_ge1 j
        rwa [Finset.prod_const_one] at hone
      have hr_nn : 0 ≤ ∏ j ∈ Finset.range r, f j :=
        Finset.prod_nonneg fun j _ => le_trans zero_le_one (hf_ge1 j)
      calc
        ∏ j ∈ Finset.range r, f j = 1 * ∏ j ∈ Finset.range r, f j := (one_mul _).symm
        _ ≤ (∏ j ∈ Finset.range (2 * K) \ Finset.range r, f j) * ∏ j ∈ Finset.range r, f j :=
            mul_le_mul_of_nonneg_right hsub_ge1 hr_nn
        _ = ∏ j ∈ Finset.range (2 * K), f j := Finset.prod_sdiff hsub
    have hpow_le : (2 : ℝ) ^ (4 * K) ≤ (2 : ℝ) ^ (5 * K) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact hle1.trans (hpart1.trans hpow_le)
  · have hgt : 2 * K < r := Nat.lt_of_not_le hr
    have hdisj : Disjoint (Finset.range (2 * K)) (Finset.Ico (2 * K) r) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have := Finset.mem_range.mp h1
      have := (Finset.mem_Ico.mp h2).1
      omega
    have hunion : Finset.range r = Finset.range (2 * K) ∪ Finset.Ico (2 * K) r := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [show (∏ j ∈ Finset.range r, f j) =
        (∏ j ∈ Finset.range (2 * K), f j) * (∏ j ∈ Finset.Ico (2 * K) r, f j) from by
      rw [hunion, Finset.prod_union hdisj]]
    have hnn1 : 0 ≤ ∏ j ∈ Finset.range (2 * K), f j :=
      Finset.prod_nonneg fun j _ => le_trans zero_le_one (hf_ge1 j)
    have hnn2 : 0 ≤ (2 : ℝ) ^ (4 * K) := by positivity
    calc
      (∏ j ∈ Finset.range (2 * K), f j) * (∏ j ∈ Finset.Ico (2 * K) r, f j)
          ≤ (2 : ℝ) ^ (4 * K) * (2 : ℝ) ^ K := mul_le_mul hpart1 hpart2
            (Finset.prod_nonneg fun j _ => le_trans zero_le_one (hf_ge1 j)) hnn2
      _ = (2 : ℝ) ^ (5 * K) := by rw [← pow_add]; congr 1; omega

/-- Helper bound: `(2 : ℝ) ^ (1 / 2 : ℝ) * (2 / 3 : ℝ) ≤ Real.log 2` via `Real.exp 2 < 8`
and `(2.72 : ℝ) ^ 2 < 8`. -/
theorem two_thirds_le_log_two : (2 / 3 : ℝ) ≤ Real.log 2 := by
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 < 8 := by
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hsq]
    have hlt : (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
    linarith [show (2.72 : ℝ) ^ 2 < 8 by norm_num]
  have h23 : Real.exp (2 / 3 : ℝ) ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hpow : (2 : ℝ) ^ 3 < (Real.exp (2 / 3 : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hgt (by norm_num) (by decide)
    have he2_eq : (Real.exp (2 / 3 : ℝ)) ^ 3 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) h23
  rwa [Real.log_exp] at hlog

/-- Shared exponential comparison: `1 + 1 / (4 * K) ≤ 2 ^ (1 / K)` for all `1 ≤ K`. -/
theorem one_add_quarter_le_rpow_one_div {K : Nat} (hK : 1 ≤ K) :
    1 + 1 / (4 * (K : ℝ)) ≤ (2 : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlin := Real.add_one_le_exp (Real.log 2 * (1 / (K : ℝ)))
  have hlog2 := two_thirds_le_log_two
  have hmul : 1 / (4 * (K : ℝ)) ≤ Real.log 2 * (1 / (K : ℝ)) := by
    rw [show 1 / (4 * (K : ℝ)) = (1 / 4 : ℝ) * (1 / (K : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith : (1 / 4 : ℝ) ≤ Real.log 2) (by positivity)
  linarith

/-- Key `[KNPW17-E2]` contraction inequality for `K ≥ 3`:
`(1 + 1 / (4 * K)) * 2 ^ (-1 / K) ≤ 1 - (1 / 2) ^ K`. -/
theorem knpw17_lemma5_step_one_contraction {K : Nat} (hK : 3 ≤ K) :
    (1 + 1 / (4 * (K : ℝ))) * (2 : ℝ) ^ (-(1 : ℝ) / (K : ℝ)) ≤ 1 - (1 / 2 : ℝ) ^ K := by
  have h8K_of_ge6 : ∀ M : Nat, 6 ≤ M → 8 * M ≤ 2 ^ M := by
    intro M hM6
    induction M, hM6 using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
        have h8 : 8 * (m + 1) ≤ 2 * (8 * m) := by omega
        calc
          8 * (m + 1) ≤ 2 * (8 * m) := h8
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := by rw [Nat.pow_succ']
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have h2K_ge : (1 + 1 / (4 * (K : ℝ))) ≤ (1 - (1 / 2 : ℝ) ^ K) * (2 : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
    by_cases hK6 : 6 ≤ K
    · have h8K : 8 * K ≤ 2 ^ K := h8K_of_ge6 K hK6
      have hpow_le : (1 / 2 : ℝ) ^ K ≤ 1 / (8 * (K : ℝ)) := by
        rw [one_div, inv_pow, one_div]
        exact inv_anti₀ (by positivity) (by exact_mod_cast h8K)
      have h2exp : 1 + (2 / 3 : ℝ) / (K : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlin : 1 + Real.log 2 * (1 / (K : ℝ)) ≤ Real.exp (Real.log 2 * (1 / (K : ℝ))) :=
          by linarith [Real.add_one_le_exp (Real.log 2 * (1 / (K : ℝ)))]
        have hlog2 := two_thirds_le_log_two
        have hmul : (2 / 3 : ℝ) / (K : ℝ) ≤ Real.log 2 * (1 / (K : ℝ)) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
        linarith
      have h1m_pos : 0 ≤ 1 - (1 / 2 : ℝ) ^ K := by
        have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := K)
        linarith
      have hprod : (1 - 1 / (8 * (K : ℝ))) * (1 + (2 / 3 : ℝ) / (K : ℝ)) ≤
          (1 - (1 / 2 : ℝ) ^ K) * (2 : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
        refine mul_le_mul (by linarith) h2exp (by positivity) h1m_pos
      have halg : 1 + 1 / (4 * (K : ℝ)) ≤ (1 - 1 / (8 * (K : ℝ))) * (1 + (2 / 3 : ℝ) / (K : ℝ)) := by
        have hK6_r : (6 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK6
        field_simp [hK_pos.ne']
        nlinarith
      exact le_trans halg hprod
    · have hsmall : ((4 * K + 1) * 2 ^ K) ^ K ≤ 2 * (4 * K * (2 ^ K - 1)) ^ K := by
        interval_cases K <;> decide
      have hpow_r : (((4 * (K : ℝ) + 1) * (2 : ℝ) ^ K) ^ K) ≤
          2 * ((4 * (K : ℝ) * ((2 : ℝ) ^ K - 1)) ^ K) := by
        have hpow_ge1 : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by decide)
        exact_mod_cast hsmall
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos (by norm_num) K
      have h2Km1_pos : (0 : ℝ) < (2 : ℝ) ^ K - 1 := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hrpow_K : ((2 : ℝ) ^ ((1 : ℝ) / (K : ℝ))) ^ K = 2 := by
        rw [← Real.rpow_mul_natCast (by norm_num)]
        simp [hK_pos.ne']
      have hfrac_pow :
          ((1 + 1 / (4 * (K : ℝ))) / (1 - (1 / 2 : ℝ) ^ K)) ^ K ≤
            ((2 : ℝ) ^ ((1 : ℝ) / (K : ℝ))) ^ K := by
        have heq : (1 + 1 / (4 * (K : ℝ))) / (1 - (1 / 2 : ℝ) ^ K) =
            ((4 * (K : ℝ) + 1) * (2 : ℝ) ^ K) / (4 * (K : ℝ) * ((2 : ℝ) ^ K - 1)) := by
          rw [one_div_pow]
          field_simp [hK_pos.ne', h2K_pos.ne', h2Km1_pos.ne']
        rw [heq, div_pow, hrpow_K, div_le_iff₀ (pow_pos (by positivity) K)]
        exact hpow_r
      have hle_base : (1 + 1 / (4 * (K : ℝ))) / (1 - (1 / 2 : ℝ) ^ K) ≤
          (2 : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
        by_contra hgt
        push Not at hgt
        have hlt := pow_lt_pow_left₀ hgt (by positivity) (by omega : K ≠ 0)
        linarith
      have h1m_pos : 0 < 1 - (1 / 2 : ℝ) ^ K := by
        rw [one_div, inv_pow]
        have : (1 : ℝ) < (2 : ℝ) ^ K := by linarith
        rw [sub_pos, inv_lt_one_iff₀]
        exact Or.inr this
      exact ((div_le_iff₀ h1m_pos).mp hle_base).trans_eq (by ring)
  have h2_neg_eq : (2 : ℝ) ^ (-(1 : ℝ) / (K : ℝ)) = ((2 : ℝ) ^ ((1 : ℝ) / (K : ℝ)))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by norm_num)]
  have h2r_pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  rw [h2_neg_eq, mul_inv_le_iff₀ h2r_pos]
  exact h2K_ge

/-- Key `[KNPW17-E2]` single-step bound for `K ≥ 3`:
`1 / (1 - (1 + 1 / (4 * (K : ℝ))) * (2 : ℝ) ^ (-(1 : ℝ) / (K : ℝ))) ≤ (2 : ℝ) ^ K`. -/
theorem knpw17_lemma5_step_one_bound {K : Nat} (hK : 3 ≤ K) :
    1 / (1 - (1 + 1 / (4 * (K : ℝ))) * (2 : ℝ) ^ (-(1 : ℝ) / (K : ℝ))) ≤ (2 : ℝ) ^ K := by
  have hstep_neg := knpw17_lemma5_step_one_contraction hK
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ K := by positivity
  have hden_pos : 0 < 1 - (1 + 1 / (4 * (K : ℝ))) * (2 : ℝ) ^ (-(1 : ℝ) / (K : ℝ)) := by
    linarith
  have hpowK_pos : 0 < (2 : ℝ) ^ K := pow_pos (by norm_num) K
  rw [one_div_le hden_pos hpowK_pos, ← one_div_pow]
  linarith

/-- **Explicit `K = 1, 2` Refutation Witnesses for Lemma 5 (`[KNPW17-E2]`):**
Demonstrates why `K ≥ 3` is tight in `knpw17_lemma5_step_one_bound`: both `K = 1` (`8 / 3 > 2`)
and `K = 2` (`81 / 128 > 9 / 16`) violate the printed `≤ 2 ^ K` claim. -/
theorem knpw17_lemma5_small_k_counterexamples :
    (1 / (1 - (1 + 1 / (4 * (1 : ℝ))) * (2 : ℝ) ^ (-(1 : ℝ) / 1)) > (2 : ℝ) ^ 1) ∧
      (1 / (1 - (1 + 1 / (4 * (2 : ℝ))) * (2 : ℝ) ^ (-(1 : ℝ) / 2)) > (2 : ℝ) ^ 2) := by
  refine ⟨?_, ?_⟩
  · have h2m1 : (2 : ℝ) ^ (-(1 : ℝ) / 1) = 1 / 2 := by
      rw [neg_div, div_one, Real.rpow_neg (by norm_num), Real.rpow_one]
      norm_num
    rw [h2m1]
    norm_num
  · have h2m2 : (2 : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by
      rw [neg_div, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h75 : (7 / 5 : ℝ) < Real.sqrt 2 := by
      nlinarith [sq_nonneg (Real.sqrt 2 - 7 / 5)]
    have hmul : (9 / 8 : ℝ) * (Real.sqrt 2)⁻¹ > 3 / 4 := by
      rw [gt_iff_lt, lt_mul_inv_iff₀ hsq_pos]
      have hsq_lt : (3 / 4 * Real.sqrt 2) ^ 2 < (9 / 8 : ℝ) ^ 2 := by
        rw [mul_pow, hsq2]
        norm_num
      nlinarith [sq_nonneg (9 / 8 - 3 / 4 * Real.sqrt 2)]
    have hden_pos : 0 < 1 - (1 + 1 / (4 * (2 : ℝ))) * (2 : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [h2m2]
      have hinv_lt : (Real.sqrt 2)⁻¹ < 5 / 7 := by
        rw [inv_lt_iff_one_lt_mul₀ hsq_pos]
        linarith
      linarith
    rw [gt_iff_lt, lt_div_iff₀ hden_pos]
    rw [h2m2] at hden_pos ⊢
    nlinarith

/-- Adjacent round-size gap for `nr i = ⌊m · 2 ^ (-i / K)⌋`: whenever `3 ≤ K`,
`4 * K * 2 ^ (r / K) ≤ m`, and `i < r`, we have `nr (i + 1) + 2 ≤ nr i`. -/
theorem knpw17_nr_step_gap {K r m i : Nat} (hK : 3 ≤ K) (hm_pos : 0 < m)
    (hm_bd : 4 * (K : ℝ) * (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) ≤ (m : ℝ)) (hi : i < r) :
    Nat.floor ((m : ℝ) * (2 : ℝ) ^ (-((i + 1 : Nat) : ℝ) / (K : ℝ))) + 2 ≤
      Nat.floor ((m : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have h2pow_pos : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos (by norm_num) x
  let a := Nat.floor ((m : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)))
  let b := Nat.floor ((m : ℝ) * (2 : ℝ) ^ (-((i + 1 : Nat) : ℝ) / (K : ℝ)))
  have hA_lt : (m : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)) - 1 < (a : ℝ) := by
    have := Nat.lt_floor_add_one ((m : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)))
    dsimp only [a]; linarith
  have hB_le : (b : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (-((i + 1 : Nat) : ℝ) / (K : ℝ)) :=
    Nat.floor_le (by positivity)
  have hpow_ge1 : 1 + (2 / 3 : ℝ) / (K : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlin := Real.add_one_le_exp (Real.log 2 * (1 / (K : ℝ)))
    have hmul : (2 / 3 : ℝ) / (K : ℝ) ≤ Real.log 2 * (1 / (K : ℝ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right two_thirds_le_log_two (by positivity)
    linarith
  have hrpow_mono : (2 : ℝ) ^ (-(r : ℝ) / (K : ℝ)) ≤
      (2 : ℝ) ^ (-((i + 1 : Nat) : ℝ) / (K : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hi1 : (i : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ r)
    exact div_le_div_of_nonneg_right (by push_cast; linarith) hK_pos.le
  have hsplit : (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)) =
      (2 : ℝ) ^ (-((i + 1 : Nat) : ℝ) / (K : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have hm_low : 4 * (K : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (-((i + 1 : Nat) : ℝ) / (K : ℝ)) := by
    have hm_eq : 4 * (K : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (K : ℝ)) := by
      rw [neg_div, Real.rpow_neg (by norm_num), ← div_eq_mul_inv, le_div_iff₀ (h2pow_pos _)]
      exact hm_bd
    exact le_trans hm_eq (mul_le_mul_of_nonneg_left hrpow_mono (by positivity))
  have hdiff : 8 / 3 ≤ (m : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)) -
      (m : ℝ) * (2 : ℝ) ^ (-((i + 1 : Nat) : ℝ) / (K : ℝ)) := by
    calc
      (8 / 3 : ℝ) = (4 * (K : ℝ)) * ((2 / 3 : ℝ) / (K : ℝ)) := by field_simp [hK_pos.ne']; ring
      _ ≤ ((m : ℝ) * (2 : ℝ) ^ (-((i + 1 : Nat) : ℝ) / (K : ℝ))) * ((2 / 3 : ℝ) / (K : ℝ)) :=
          mul_le_mul_of_nonneg_right hm_low (by positivity)
      _ ≤ ((m : ℝ) * (2 : ℝ) ^ (-((i + 1 : Nat) : ℝ) / (K : ℝ))) *
            ((2 : ℝ) ^ ((1 : ℝ) / (K : ℝ)) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (m : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)) -
            (m : ℝ) * (2 : ℝ) ^ (-((i + 1 : Nat) : ℝ) / (K : ℝ)) := by
          rw [hsplit]; ring
  have hba : (b : ℝ) + 5 / 3 < (a : ℝ) := by linarith
  by_contra hle
  push Not at hle
  have hcast : (a : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast (by omega : a ≤ b + 1)
  linarith

/-- **KNPW17 Lemma 5 (Telescoping Product Factor Bound, `[KNPW17-E2]`):**
Whenever `3 ≤ K`, `1 ≤ r`, and `((2 : ℝ) ^ ((r : ℝ) / (K : ℝ))) / (m : ℝ) ≤ 1 / (4 * (K : ℝ))`
(or directly when `((4 * K : ℝ) * (2 : ℝ) ^ ((r : ℝ) / (K : ℝ))) ≤ (m : ℝ)`), the finite-floor
ratio product in Eq. (7)–(10) is bounded above by `(2 : ℝ) ^ (6 * K) / (Nat.choose m nr)`. -/
theorem knpw17_lemma5_denom_prod_le {K r m : Nat} (hK : 3 ≤ K) (hr : 1 ≤ r)
    (hm_pos : 0 < m)
    (hm_bd : 4 * (K : ℝ) * (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) ≤ (m : ℝ)) :
    let nr : Nat → Nat := fun i => Nat.floor ((m : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)))
    (∀ i < r, nr r < nr i) ∧
      ∏ i ∈ Finset.range r, ((nr i : ℝ) / ((nr i : ℝ) - (nr r : ℝ))) ≤ (2 : ℝ) ^ (6 * K) := by
  intro nr
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have h2pow_pos : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos (by norm_num) x
  have h_gap : ∀ i < r, nr r + 2 ≤ nr i := by
    have hstep : ∀ j < r, nr (j + 1) + 2 ≤ nr j := fun j hj =>
      knpw17_nr_step_gap hK hm_pos hm_bd hj
    intro i hi
    suffices h : ∀ k : Nat, i < k → k ≤ r → nr k + 2 ≤ nr i from h r hi le_rfl
    intro k hik hkr
    induction k, hik using Nat.le_induction with
    | base => exact hstep i (by omega)
    | succ t ht ih => have := ih (by omega); have := hstep t (by omega); omega
  have hlt_r : ∀ i < r, nr r < nr i := fun i hi => by have := h_gap i hi; omega
  refine ⟨hlt_r, ?_⟩
  let stepF : Nat → ℝ := fun j =>
    1 / (1 - (1 + 1 / (4 * (K : ℝ))) * (2 : ℝ) ^ (-(j : ℝ) / (K : ℝ)))
  have hper_i : ∀ i ∈ Finset.range r,
      (nr i : ℝ) / ((nr i : ℝ) - (nr r : ℝ)) ≤ stepF (r - i) := by
    intro i hi
    have hir : i < r := Finset.mem_range.mp hi
    let A : ℝ := (m : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ))
    let B : ℝ := (m : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (K : ℝ))
    have hA_lt : A - 1 < (nr i : ℝ) := by
      have := Nat.lt_floor_add_one A
      dsimp only [nr, A]; linarith
    have hni_le_A : (nr i : ℝ) ≤ A := Nat.floor_le (by positivity)
    have hnr_le_B : (nr r : ℝ) ≤ B := Nat.floor_le (by positivity)
    have hB_ge_4K : 4 * (K : ℝ) ≤ B := by
      dsimp only [B]
      rw [neg_div, Real.rpow_neg (by norm_num), ← div_eq_mul_inv, le_div_iff₀ (h2pow_pos _)]
      exact hm_bd
    have hA_gt_B1 : B + 1 < A := by
      have : (nr r : ℝ) + 2 ≤ (nr i : ℝ) := by exact_mod_cast (h_gap i hir)
      have hir' : (i : ℝ) ≤ (r : ℝ) := by exact_mod_cast hir.le
      have hrpow_le : (2 : ℝ) ^ (-(r : ℝ) / (K : ℝ)) ≤ (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right (by linarith) hK_pos.le)
      have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hgap2 : B * (1 + (2 / 3 : ℝ) / (K : ℝ)) ≤ A := by
        have h1K : 1 + (2 / 3 : ℝ) / (K : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hlin := Real.add_one_le_exp (Real.log 2 * (1 / (K : ℝ)))
          have hlog2 := two_thirds_le_log_two
          have hmul : (2 / 3 : ℝ) / (K : ℝ) ≤ Real.log 2 * (1 / (K : ℝ)) := by
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
          linarith
        have hr_le : -(r : ℝ) / (K : ℝ) + 1 / (K : ℝ) ≤ -(i : ℝ) / (K : ℝ) := by
          have hi1 : (i : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ r)
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hK_pos.le
        have hpow_step : (2 : ℝ) ^ (-(r : ℝ) / (K : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / (K : ℝ)) ≤
            (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_le
        calc
          B * (1 + (2 / 3 : ℝ) / (K : ℝ))
              ≤ B * (2 : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
                mul_le_mul_of_nonneg_left h1K (by positivity)
          _ = (m : ℝ) * ((2 : ℝ) ^ (-(r : ℝ) / (K : ℝ)) * (2 : ℝ) ^ ((1 : ℝ) / (K : ℝ))) := by
              dsimp only [B]; ring
          _ ≤ (m : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow_step (by positivity)
      have hB23 : B * ((2 / 3 : ℝ) / (K : ℝ)) ≥ 8 / 3 := by
        calc
          B * ((2 / 3 : ℝ) / (K : ℝ)) ≥ (4 * (K : ℝ)) * ((2 / 3 : ℝ) / (K : ℝ)) :=
              mul_le_mul_of_nonneg_right hB_ge_4K (by positivity)
          _ = 8 / 3 := by field_simp [hK_pos.ne']; ring
      linarith
    have hA_pos : 1 < A := by
      have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hni_pos : (0 : ℝ) < (nr i : ℝ) := by linarith
    have hAm1_pos : (0 : ℝ) < A - 1 := by linarith
    have hnr_div_le : (nr r : ℝ) / (nr i : ℝ) ≤ (B + 1) / A := by
      have h1 : (nr r : ℝ) / (nr i : ℝ) ≤ B / (A - 1) := by
        rw [div_le_div_iff₀ hni_pos hAm1_pos]
        exact mul_le_mul hnr_le_B hA_lt.le (by positivity) (by positivity)
      have h2 : B / (A - 1) ≤ (B + 1) / A := by
        rw [div_le_div_iff₀ hAm1_pos (by linarith)]
        nlinarith
      exact h1.trans h2
    have hB1_eq : (B + 1) / A =
        (1 + (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) / (m : ℝ)) * (2 : ℝ) ^ (-((r - i : Nat) : ℝ) / (K : ℝ)) := by
      have hrsub : ((r - i : Nat) : ℝ) = (r : ℝ) - (i : ℝ) := Nat.cast_sub hir.le
      dsimp only [A, B]
      rw [hrsub, div_eq_iff (mul_ne_zero hm_r_pos.ne' (h2pow_pos _).ne')]
      have hp1 : (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) * (2 : ℝ) ^ (-((r : ℝ) - (i : ℝ)) / (K : ℝ)) =
          (2 : ℝ) ^ ((i : ℝ) / (K : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hp2 : (2 : ℝ) ^ (-((r : ℝ) - (i : ℝ)) / (K : ℝ)) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)) =
          (2 : ℝ) ^ (-(r : ℝ) / (K : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      have hp3 : (2 : ℝ) ^ ((i : ℝ) / (K : ℝ)) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num), show (i : ℝ) / (K : ℝ) + -(i : ℝ) / (K : ℝ) = 0 by ring,
          Real.rpow_zero]
      have hmid : (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) / (m : ℝ) *
          ((2 : ℝ) ^ (-((r : ℝ) - (i : ℝ)) / (K : ℝ)) * ((m : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)))) = 1 := by
        calc
          (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) / (m : ℝ) *
              ((2 : ℝ) ^ (-((r : ℝ) - (i : ℝ)) / (K : ℝ)) * ((m : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ))))
              = ((m : ℝ) / (m : ℝ)) *
                  (((2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) * (2 : ℝ) ^ (-((r : ℝ) - (i : ℝ)) / (K : ℝ))) *
                    (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ))) := by ring
          _ = 1 * ((2 : ℝ) ^ ((i : ℝ) / (K : ℝ)) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ))) := by
              rw [div_self hm_r_pos.ne', hp1]
          _ = 1 := by rw [one_mul, hp3]
      calc
        (m : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (K : ℝ)) + 1
            = (m : ℝ) * ((2 : ℝ) ^ (-((r : ℝ) - (i : ℝ)) / (K : ℝ)) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ))) +
                (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) / (m : ℝ) *
                  ((2 : ℝ) ^ (-((r : ℝ) - (i : ℝ)) / (K : ℝ)) * ((m : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)))) := by
              rw [hp2, hmid]
        _ = (1 + (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) / (m : ℝ)) * (2 : ℝ) ^ (-((r : ℝ) - (i : ℝ)) / (K : ℝ)) *
              ((m : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ))) := by ring
    have h4K_bd : (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) / (m : ℝ) ≤ 1 / (4 * (K : ℝ)) := by
      rw [div_le_div_iff₀ hm_r_pos (by positivity), one_mul]
      linarith
    have hbound_coeff : (nr r : ℝ) / (nr i : ℝ) ≤
        (1 + 1 / (4 * (K : ℝ))) * (2 : ℝ) ^ (-((r - i : Nat) : ℝ) / (K : ℝ)) := by
      refine hnr_div_le.trans (hB1_eq ▸ mul_le_mul_of_nonneg_right (by linarith) (h2pow_pos _).le)
    have hden_nir : 0 < (nr i : ℝ) - (nr r : ℝ) := by
      have : nr r < nr i := hlt_r i hir
      have : (nr r : ℝ) < (nr i : ℝ) := by exact_mod_cast this
      linarith
    have h1m_pos : 0 < 1 - (1 + 1 / (4 * (K : ℝ))) * (2 : ℝ) ^ (-((r - i : Nat) : ℝ) / (K : ℝ)) := by
      have hpow_le : (2 : ℝ) ^ (-((r - i : Nat) : ℝ) / (K : ℝ)) ≤
          (2 : ℝ) ^ (-(1 : ℝ) / (K : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h1le : (1 : ℝ) ≤ ((r - i : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - i)
        exact div_le_div_of_nonneg_right (by linarith) hK_pos.le
      have hmul_le : (1 + 1 / (4 * (K : ℝ))) * (2 : ℝ) ^ (-((r - i : Nat) : ℝ) / (K : ℝ)) ≤
          (1 + 1 / (4 * (K : ℝ))) * (2 : ℝ) ^ (-(1 : ℝ) / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have hcontr := knpw17_lemma5_step_one_contraction hK
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ K := by positivity
      linarith
    have heq_lhs : (nr i : ℝ) / ((nr i : ℝ) - (nr r : ℝ)) = 1 / (1 - (nr r : ℝ) / (nr i : ℝ)) := by
      field_simp [hni_pos.ne', hden_nir.ne']
    rw [heq_lhs]
    dsimp only [stepF]
    rw [one_div_le_one_div (by linarith) h1m_pos]
    linarith
  have hprod_le : ∏ i ∈ Finset.range r, ((nr i : ℝ) / ((nr i : ℝ) - (nr r : ℝ))) ≤
      ∏ i ∈ Finset.range r, stepF (r - i) := by
    refine Finset.prod_le_prod₀ (fun i hi => ?_) hper_i
    have hir : i < r := Finset.mem_range.mp hi
    have hlt := hlt_r i hir
    have : (0 : ℝ) < (nr i : ℝ) - (nr r : ℝ) := by
      have : (nr r : ℝ) < (nr i : ℝ) := by exact_mod_cast hlt
      linarith
    positivity
  have hbij : ∏ i ∈ Finset.range r, stepF (r - i) =
      stepF 1 * ∏ j ∈ Finset.range (r - 1), stepF (j + 2) := by
    have hr1 : ∏ i ∈ Finset.range r, stepF (r - i) =
        ∏ j ∈ Finset.Ico 1 (r + 1), stepF j := by
      refine Finset.prod_bij (fun i _ => r - i) ?_ ?_ ?_ ?_
      · intro i hi; have := Finset.mem_range.mp hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i₁ h1 i₂ h2 heq
        have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega
      · intro j hj
        have h1 := (Finset.mem_Ico.mp hj).1; have h2 := (Finset.mem_Ico.mp hj).2
        exact ⟨r - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have h1mem : (1 : Nat) ∈ Finset.Ico 1 (r + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    rw [hr1, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h1mem]
    congr 1
    refine Finset.prod_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_sdiff.mp hj
      have hj_ico := Finset.mem_Ico.mp hj'.1
      have hj_ne1 : j ≠ 1 := fun h => hj'.2 (Finset.mem_singleton.mpr h)
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ h1 j₂ h2 heq
      have hj1 := Finset.mem_sdiff.mp h1; have hj1' := Finset.mem_Ico.mp hj1.1
      have hne1 : j₁ ≠ 1 := fun h => hj1.2 (Finset.mem_singleton.mpr h)
      have hj2 := Finset.mem_sdiff.mp h2; have hj2' := Finset.mem_Ico.mp hj2.1
      have hne2 : j₂ ≠ 1 := fun h => hj2.2 (Finset.mem_singleton.mpr h)
      omega
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      refine ⟨k + 2, Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        fun h => by have := Finset.mem_singleton.mp h; omega⟩, by omega⟩
    · intro j hj
      have hj' := Finset.mem_sdiff.mp hj; have hj_ico := Finset.mem_Ico.mp hj'.1
      have hne1 : j ≠ 1 := fun h => hj'.2 (Finset.mem_singleton.mpr h)
      congr 1; omega
  have hstep1 : stepF 1 ≤ (2 : ℝ) ^ K := by
    simpa [stepF] using knpw17_lemma5_step_one_bound hK
  have h14_le : 1 + 1 / (4 * (K : ℝ)) ≤ (2 : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
    one_add_quarter_le_rpow_one_div (by omega : 1 ≤ K)
  have hstepF_j2_le : ∀ j : Nat,
      (1 + 1 / (4 * (K : ℝ))) * (2 : ℝ) ^ (-((j + 2 : Nat) : ℝ) / (K : ℝ)) ≤
        (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ)) := by
    intro j
    calc
      (1 + 1 / (4 * (K : ℝ))) * (2 : ℝ) ^ (-((j + 2 : Nat) : ℝ) / (K : ℝ))
          ≤ (2 : ℝ) ^ ((1 : ℝ) / (K : ℝ)) * (2 : ℝ) ^ (-((j + 2 : Nat) : ℝ) / (K : ℝ)) :=
            mul_le_mul_of_nonneg_right h14_le (h2pow_pos _).le
      _ = (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          push_cast
          ring
  have hstepF_j2_den_pos : ∀ j : Nat,
      0 < 1 - (1 + 1 / (4 * (K : ℝ))) * (2 : ℝ) ^ (-((j + 2 : Nat) : ℝ) / (K : ℝ)) := by
    intro j
    have h2_lt1 : (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ)) < 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num))
        (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hK_pos))
    linarith [hstepF_j2_le j]
  have hrest_le : ∀ j ∈ Finset.range (r - 1),
      stepF (j + 2) ≤ 1 / (1 - (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ))) := by
    intro j _
    have h2_lt1 : (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ)) < 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num))
        (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hK_pos))
    have hden2 : 0 < 1 - (2 : ℝ) ^ (-((j + 1 : Nat) : ℝ) / (K : ℝ)) := by linarith
    dsimp only [stepF]
    rw [one_div_le_one_div (hstepF_j2_den_pos j) hden2]
    linarith [hstepF_j2_le j]
  have hstepF_j2_nn : ∀ j : Nat, 0 ≤ stepF (j + 2) := fun j =>
    div_nonneg zero_le_one (hstepF_j2_den_pos j).le
  have hprod_rest : ∏ j ∈ Finset.range (r - 1), stepF (j + 2) ≤ (2 : ℝ) ^ (5 * K) := by
    have h1 := Finset.prod_le_prod₀ (fun j _ => hstepF_j2_nn j) hrest_le
    exact h1.trans (knpw17_lemma6_pochhammer_finite (by omega : 1 ≤ K) (r - 1))
  calc
    ∏ i ∈ Finset.range r, ((nr i : ℝ) / ((nr i : ℝ) - (nr r : ℝ)))
        ≤ stepF 1 * ∏ j ∈ Finset.range (r - 1), stepF (j + 2) := hprod_le.trans_eq hbij
    _ ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ (5 * K) :=
        mul_le_mul hstep1 hprod_rest
          (Finset.prod_nonneg fun j _ => hstepF_j2_nn j) (pow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (6 * K) := by rw [← pow_add]; congr 1; omega

/-! ## Section 5: Privacy-Masking `(ENC, DEC)` (`Lemma 3`) & Permutation-Fiber MI Bound (`Lemma 4`) -/

/-- The `k` elements of `V` with largest `perm`-values (equivalently removing the `|V| - k`
smallest elements under permutation `perm`). -/
def topK {n : Nat} (perm : Equiv.Perm (Fin n)) (V : Finset (Fin n)) (k : Nat) : Finset (Fin n) :=
  V.filter fun x => (V.filter fun y => (perm x).val < (perm y).val).card < k

/-- The `k` elements of `V` with smallest `perm`-values. -/
def botK {n : Nat} (perm : Equiv.Perm (Fin n)) (V : Finset (Fin n)) (k : Nat) : Finset (Fin n) :=
  V.filter fun x => (V.filter fun y => (perm y).val < (perm x).val).card < k

/-- Number of elements in `V` strictly above `x` under permutation `perm`. -/
def rankAbove {n : Nat} (perm : Equiv.Perm (Fin n)) (V : Finset (Fin n)) (x : Fin n) : Nat :=
  (V.filter fun y => (perm x).val < (perm y).val).card

/-- `topK perm V k` is a subset of `V`. -/
theorem topK_subset {n : Nat} (perm : Equiv.Perm (Fin n)) (V : Finset (Fin n)) (k : Nat) :
    topK perm V k ⊆ V :=
  Finset.filter_subset _ _

/-- `botK perm V k` is a subset of `V`. -/
theorem botK_subset {n : Nat} (perm : Equiv.Perm (Fin n)) (V : Finset (Fin n)) (k : Nat) :
    botK perm V k ⊆ V :=
  Finset.filter_subset _ _

/-- Any `x ∈ V` has `rankAbove perm V x < V.card`. -/
theorem rankAbove_lt {n : Nat} (perm : Equiv.Perm (Fin n)) {V : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ V) : rankAbove perm V x < V.card := by
  have hsub : (V.filter fun y => (perm x).val < (perm y).val) ⊆ V.erase x := by
    intro y hy
    have hy' := Finset.mem_filter.mp hy
    exact Finset.mem_erase.mpr ⟨fun h => by subst h; omega, hy'.1⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at hle
  have hpos : 0 < V.card := Finset.card_pos.mpr ⟨x, hx⟩
  dsimp only [rankAbove]
  omega

/-- `rankAbove perm V` is injective on `V`. -/
theorem rankAbove_injOn {n : Nat} (perm : Equiv.Perm (Fin n)) (V : Finset (Fin n)) :
    Set.InjOn (rankAbove perm V) (V : Set (Fin n)) := by
  intro x₁ hx₁ x₂ hx₂ heq
  by_contra hne
  have hne_val : (perm x₁).val ≠ (perm x₂).val := fun h => hne (perm.injective (Fin.ext h))
  rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
  · have hss : (V.filter fun y => (perm x₂).val < (perm y).val) ⊂
        (V.filter fun y => (perm x₁).val < (perm y).val) :=
      Finset.ssubset_iff_of_subset
        (fun y hy => let hy' := Finset.mem_filter.mp hy;
          Finset.mem_filter.mpr ⟨hy'.1, lt_trans hlt hy'.2⟩) |>.mpr
        ⟨x₂, Finset.mem_filter.mpr ⟨hx₂, hlt⟩, fun h => by have := (Finset.mem_filter.mp h).2; omega⟩
    have hlt_c := Finset.card_lt_card hss
    dsimp [rankAbove] at heq
    omega
  · have hss : (V.filter fun y => (perm x₁).val < (perm y).val) ⊂
        (V.filter fun y => (perm x₂).val < (perm y).val) :=
      Finset.ssubset_iff_of_subset
        (fun y hy => let hy' := Finset.mem_filter.mp hy;
          Finset.mem_filter.mpr ⟨hy'.1, lt_trans hgt hy'.2⟩) |>.mpr
        ⟨x₁, Finset.mem_filter.mpr ⟨hx₁, hgt⟩, fun h => by have := (Finset.mem_filter.mp h).2; omega⟩
    have hlt_c := Finset.card_lt_card hss
    dsimp [rankAbove] at heq
    omega

/-- The image of `V` under `rankAbove perm V` equals `Finset.range V.card`. -/
theorem rankAbove_image_eq_range {n : Nat} (perm : Equiv.Perm (Fin n)) (V : Finset (Fin n)) :
    V.image (rankAbove perm V) = Finset.range V.card := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    exact Finset.mem_range.mpr (rankAbove_lt perm hx)
  · rw [Finset.card_image_of_injOn (rankAbove_injOn perm V), Finset.card_range]

/-- Exact cardinality of `topK perm V k`: `min k V.card`. -/
theorem topK_card {n : Nat} (perm : Equiv.Perm (Fin n)) (V : Finset (Fin n)) (k : Nat) :
    (topK perm V k).card = min k V.card := by
  have himg : (topK perm V k).image (rankAbove perm V) =
      (Finset.range V.card).filter (· < k) := by
    ext r
    simp only [Finset.mem_image, topK, Finset.mem_filter, rankAbove]
    constructor
    · rintro ⟨x, ⟨hxV, hxr⟩, rfl⟩
      exact ⟨Finset.mem_range.mpr (rankAbove_lt perm hxV), hxr⟩
    · rintro ⟨hr, hlt⟩
      have hr' : r ∈ V.image (rankAbove perm V) := rankAbove_image_eq_range perm V ▸ hr
      rcases Finset.mem_image.mp hr' with ⟨x, hxV, hxeq⟩
      exact ⟨x, ⟨hxV, by dsimp only [rankAbove] at hxeq; rw [hxeq]; exact hlt⟩, hxeq⟩
  have hinj_sub : Set.InjOn (rankAbove perm V) ((topK perm V k : Set (Fin n))) :=
    (rankAbove_injOn perm V).mono (Finset.coe_subset.mpr (topK_subset perm V k))
  rw [← Finset.card_image_of_injOn hinj_sub, himg]
  have hfilt : (Finset.range V.card).filter (· < k) = Finset.range (min k V.card) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.card_range]

/-- Every element of `topK perm V k` beats every element of `V \ topK perm V k` under `perm`. -/
theorem topK_lt_of_mem_sdiff {n : Nat} {perm : Equiv.Perm (Fin n)} {V : Finset (Fin n)} {k : Nat}
    {x y : Fin n} (hx : x ∈ topK perm V k) (hy : y ∈ V \ topK perm V k) :
    (perm y).val < (perm x).val := by
  have hy_mem := Finset.mem_sdiff.mp hy
  have hx_mem := Finset.mem_filter.mp hx
  have hnot : ¬ (rankAbove perm V y < k) := fun h => hy_mem.2 (Finset.mem_filter.mpr ⟨hy_mem.1, h⟩)
  by_contra hle
  push Not at hle
  have hne : (perm x).val ≠ (perm y).val := fun heq => by
    have : x = y := perm.injective (Fin.ext heq); subst this; exact hy_mem.2 hx
  have hlt : (perm x).val < (perm y).val := lt_of_le_of_ne hle hne
  have hsub : (V.filter fun z => (perm y).val < (perm z).val) ⊆
      (V.filter fun z => (perm x).val < (perm z).val) :=
    fun z hz => let hz' := Finset.mem_filter.mp hz; Finset.mem_filter.mpr ⟨hz'.1, lt_trans hlt hz'.2⟩
  have hcard : rankAbove perm V y ≤ rankAbove perm V x := Finset.card_le_card hsub
  have hx_lt : rankAbove perm V x < k := hx_mem.2
  omega

/-- Uniqueness characterization of `topK perm V k`. -/
theorem topK_eq_of_partition {n : Nat} (perm : Equiv.Perm (Fin n)) {V W : Finset (Fin n)} {k : Nat}
    (hWV : W ⊆ V) (hcard : W.card = k) (hk : k ≤ V.card)
    (hsep : ∀ w ∈ W, ∀ z ∈ V \ W, (perm z).val < (perm w).val) :
    topK perm V k = W := by
  have hsub : W ⊆ topK perm V k := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨hWV hw, ?_⟩
    have hf : (V.filter fun y => (perm w).val < (perm y).val) ⊆ W.erase w := by
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      refine Finset.mem_erase.mpr ⟨fun h => by subst h; omega, ?_⟩
      by_contra hnw
      have hlt := hsep w hw y (Finset.mem_sdiff.mpr ⟨hy'.1, hnw⟩)
      omega
    have hc := Finset.card_le_card hf
    rw [Finset.card_erase_of_mem hw, hcard] at hc
    have hpos : 0 < k := by rw [← hcard]; exact Finset.card_pos.mpr ⟨w, hw⟩
    omega
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [topK_card, Nat.min_eq_left hk, hcard]

/-- Right-composition by any permutation `σ` fixing `Uᶜ` preserves `topK perm V k` whenever `U ⊆ topK perm V k`. -/
theorem topK_comp_perm_eq {n : Nat} {perm σ : Equiv.Perm (Fin n)} {V U : Finset (Fin n)} {k : Nat}
    (hk : k ≤ V.card) (hU : U ⊆ topK perm V k) (hσ : ∀ x, x ∉ U → σ x = x) :
    topK (perm * σ) V k = topK perm V k := by
  let W := topK perm V k
  have hWV : W ⊆ V := topK_subset perm V k
  have hWc : W.card = k := by rw [topK_card, Nat.min_eq_left hk]
  refine topK_eq_of_partition (perm * σ) hWV hWc hk fun w hw z hz => ?_
  have hz_nU : z ∉ U := fun hzU => (Finset.mem_sdiff.mp hz).2 (hU hzU)
  have hσz : (perm * σ) z = perm z := by simp [Equiv.Perm.mul_apply, hσ z hz_nU]
  have hσw_mem : σ w ∈ W := by
    by_cases hwU : w ∈ U
    · have : σ w ∈ U := by
        by_contra hnot
        have hsw : σ w = w := σ.injective (hσ (σ w) hnot)
        rw [hsw] at hnot
        exact hnot hwU
      exact hU this
    · rw [hσ w hwU]; exact hw
  rw [hσz]
  exact topK_lt_of_mem_sdiff hσw_mem hz

/-- Right-conjugation by a permutation `ρ` preserving `V` equivariantly maps `topK`:
`topK (perm * ρ⁻¹) V k = (topK perm V k).image ρ`. -/
theorem topK_comp_right_bij {n : Nat} (perm ρ : Equiv.Perm (Fin n)) {V : Finset (Fin n)} {k : Nat}
    (hk : k ≤ V.card) (hρV : ∀ x, ρ x ∈ V ↔ x ∈ V) :
    topK (perm * ρ⁻¹) V k = (topK perm V k).image ρ := by
  let W := (topK perm V k).image ρ
  have hWV : W ⊆ V := fun y hy => by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact (hρV x).mpr (topK_subset perm V k hx)
  have hWc : W.card = k := by
    rw [Finset.card_image_of_injective _ ρ.injective, topK_card, Nat.min_eq_left hk]
  refine topK_eq_of_partition (perm * ρ⁻¹) hWV hWc hk fun w hw z hz => ?_
  rcases Finset.mem_image.mp hw with ⟨w0, hw0, rfl⟩
  have hz_sdiff := Finset.mem_sdiff.mp hz
  have hρz_V : ρ⁻¹ z ∈ V := (hρV (ρ⁻¹ z)).mp (by simpa using hz_sdiff.1)
  have hρz_nW : ρ⁻¹ z ∉ topK perm V k := fun hmem =>
    hz_sdiff.2 (Finset.mem_image.mpr ⟨ρ⁻¹ z, hmem, by simp⟩)
  have hlt := topK_lt_of_mem_sdiff hw0 (Finset.mem_sdiff.mpr ⟨hρz_V, hρz_nW⟩)
  simpa [Equiv.Perm.mul_apply] using hlt

/-- Complementary identity between `botK` and `topK`:
for any `k ≤ V.card`, `botK perm V k = V \ topK perm V (V.card - k)`. -/
theorem botK_eq_sdiff_topK {n : Nat} (perm : Equiv.Perm (Fin n)) (V : Finset (Fin n)) {k : Nat}
    (hk : k ≤ V.card) :
    botK perm V k = V \ topK perm V (V.card - k) := by
  ext x
  simp only [botK, Finset.mem_sdiff, topK, Finset.mem_filter]
  have hsplit : x ∈ V →
      (V.filter fun y => (perm y).val < (perm x).val).card +
        (V.filter fun y => (perm x).val < (perm y).val).card = V.card - 1 := by
    intro hxV
    have hdisj : Disjoint (V.filter fun y => (perm y).val < (perm x).val)
        (V.filter fun y => (perm x).val < (perm y).val) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : (V.filter fun y => (perm y).val < (perm x).val) ∪
        (V.filter fun y => (perm x).val < (perm y).val) = V.erase x := by
      ext y
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro (⟨hyV, hlt⟩ | ⟨hyV, hgt⟩) <;> refine ⟨fun h => by subst h; omega, hyV⟩
      · rintro ⟨hne, hyV⟩
        have hne_val : (perm y).val ≠ (perm x).val := fun h => hne (perm.injective (Fin.ext h))
        rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
        · exact Or.inl ⟨hyV, hlt⟩
        · exact Or.inr ⟨hyV, hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hxV]
  constructor
  · rintro ⟨hxV, hbelow⟩
    have hsum := hsplit hxV
    refine ⟨hxV, fun ⟨_, habove⟩ => by omega⟩
  · rintro ⟨hxV, hnot⟩
    have hsum := hsplit hxV
    have hpos : 0 < V.card := Finset.card_pos.mpr ⟨x, hxV⟩
    refine ⟨hxV, ?_⟩
    by_contra hle
    exact hnot ⟨hxV, by omega⟩

/-- Exact cardinality of `botK perm V k` when `k ≤ V.card`. -/
theorem botK_card {n : Nat} (perm : Equiv.Perm (Fin n)) (V : Finset (Fin n)) {k : Nat}
    (hk : k ≤ V.card) :
    (botK perm V k).card = k := by
  rw [botK_eq_sdiff_topK perm V hk, Finset.card_sdiff_of_subset (topK_subset perm V _),
    topK_card, Nat.min_eq_left (Nat.sub_le _ _)]
  omega

/-- Subset stability of `botK`: if `V₁ ⊆ V₂` and `botK perm V₂ k ⊆ V₁` (with `k ≤ V₂.card`), then
`botK perm V₁ k = botK perm V₂ k`. -/
theorem botK_subset_stable {n : Nat} (perm : Equiv.Perm (Fin n)) {V₁ V₂ : Finset (Fin n)} {k : Nat}
    (h12 : V₁ ⊆ V₂) (hk : k ≤ V₂.card) (hbot : botK perm V₂ k ⊆ V₁) :
    botK perm V₁ k = botK perm V₂ k := by
  have hsub : botK perm V₂ k ⊆ botK perm V₁ k := by
    intro x hx
    have hx_mem := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hbot hx, ?_⟩
    have hle := Finset.card_le_card (Finset.filter_subset_filter (fun y => (perm y).val < (perm x).val) h12)
    omega
  have hk1 : k ≤ V₁.card := (botK_card perm V₂ hk).symm ▸ Finset.card_le_card hbot
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [botK_card perm V₁ hk1, botK_card perm V₂ hk]

/-- Construct a permutation on `Fin n` mapping `W₁` bijectively onto `W₂` and `U' \ W₁` bijectively
onto `U' \ W₂` while fixing `(U')ᶜ` pointwise. -/
noncomputable def permOfDisjointSplit {n : Nat} {U' W₁ W₂ : Finset (Fin n)}
    (hW1 : W₁ ⊆ U') (hW2 : W₂ ⊆ U') (hcard : W₁.card = W₂.card) : Equiv.Perm (Fin n) :=
  let hrest_card : (U' \ W₁).card = (U' \ W₂).card := by
    rw [Finset.card_sdiff_of_subset hW1, Finset.card_sdiff_of_subset hW2, hcard]
  let eW : W₁ ≃ W₂ :=
    (Fintype.equivFin W₁).trans
      ((Equiv.cast (by rw [Fintype.card_coe, Fintype.card_coe, hcard])).trans
        (Fintype.equivFin W₂).symm)
  let eR : ↥(U' \ W₁) ≃ ↥(U' \ W₂) :=
    (Fintype.equivFin ↥(U' \ W₁)).trans
      ((Equiv.cast (by rw [Fintype.card_coe, Fintype.card_coe, hrest_card])).trans
        (Fintype.equivFin ↥(U' \ W₂)).symm)
  { toFun := fun x =>
      if h1 : x ∈ W₁ then (eW ⟨x, h1⟩).1
      else if h2 : x ∈ U' \ W₁ then (eR ⟨x, h2⟩).1
      else x
    invFun := fun y =>
      if h1 : y ∈ W₂ then (eW.symm ⟨y, h1⟩).1
      else if h2 : y ∈ U' \ W₂ then (eR.symm ⟨y, h2⟩).1
      else y
    left_inv := fun x => by
      by_cases h1 : x ∈ W₁
      · have hy : (eW ⟨x, h1⟩).1 ∈ W₂ := (eW ⟨x, h1⟩).2
        simp [h1, hy]
      · by_cases h2 : x ∈ U' \ W₁
        · have hy_mem : (eR ⟨x, h2⟩).1 ∈ U' \ W₂ := (eR ⟨x, h2⟩).2
          have hy_nW2 : (eR ⟨x, h2⟩).1 ∉ W₂ := (Finset.mem_sdiff.mp hy_mem).2
          simp [h1, h2, hy_mem, hy_nW2]
        · have hxU : x ∉ U' := fun h => h2 (Finset.mem_sdiff.mpr ⟨h, h1⟩)
          have hxW2 : x ∉ W₂ := fun h => hxU (hW2 h)
          have hxR2 : x ∉ U' \ W₂ := fun h => hxU (Finset.mem_sdiff.mp h).1
          simp [h1, h2, hxW2, hxR2]
    right_inv := fun y => by
      by_cases h1 : y ∈ W₂
      · have hx : (eW.symm ⟨y, h1⟩).1 ∈ W₁ := (eW.symm ⟨y, h1⟩).2
        simp [h1, hx]
      · by_cases h2 : y ∈ U' \ W₂
        · have hx_mem : (eR.symm ⟨y, h2⟩).1 ∈ U' \ W₁ := (eR.symm ⟨y, h2⟩).2
          have hx_nW1 : (eR.symm ⟨y, h2⟩).1 ∉ W₁ := (Finset.mem_sdiff.mp hx_mem).2
          simp [h1, h2, hx_mem, hx_nW1]
        · have hyU : y ∉ U' := fun h => h2 (Finset.mem_sdiff.mpr ⟨h, h1⟩)
          have hyW1 : y ∉ W₁ := fun h => hyU (hW1 h)
          have hyR1 : y ∉ U' \ W₁ := fun h => hyU (Finset.mem_sdiff.mp h).1
          simp [h1, h2, hyW1, hyR1] }

/-- Key properties of `permOfDisjointSplit`: fixes `(U')ᶜ`, preserves `U'`, and maps `W₁` to `W₂`. -/
theorem permOfDisjointSplit_props {n : Nat} {U' W₁ W₂ : Finset (Fin n)}
    (hW1 : W₁ ⊆ U') (hW2 : W₂ ⊆ U') (hcard : W₁.card = W₂.card) :
    let ρ := permOfDisjointSplit hW1 hW2 hcard
    (∀ x, x ∉ U' → ρ x = x) ∧ (∀ x, ρ x ∈ U' ↔ x ∈ U') ∧ W₁.image ρ = W₂ := by
  intro ρ
  have hfix : ∀ x, x ∉ U' → ρ x = x := by
    intro x hxU
    have hx1 : x ∉ W₁ := fun h => hxU (hW1 h)
    have hx2 : x ∉ U' \ W₁ := fun h => hxU (Finset.mem_sdiff.mp h).1
    dsimp only [ρ, permOfDisjointSplit, Equiv.coe_fn_mk]
    split_ifs
    rfl
  have hpres : ∀ x, ρ x ∈ U' ↔ x ∈ U' := by
    intro x
    constructor
    · intro hρ
      by_contra hxU
      rw [hfix x hxU] at hρ
      exact hxU hρ
    · intro hxU
      dsimp only [ρ, permOfDisjointSplit, Equiv.coe_fn_mk]
      split_ifs with h1 h2
      · exact hW2 (Subtype.property _)
      · exact (Finset.mem_sdiff.mp (Subtype.property _)).1
      · exact absurd (Finset.mem_sdiff.mpr ⟨hxU, h1⟩) h2
  have himg : W₁.image ρ = W₂ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      dsimp only [ρ, permOfDisjointSplit, Equiv.coe_fn_mk]
      split_ifs with h1
      · exact Subtype.property _
      · exact absurd hx h1
    · rw [Finset.card_image_of_injective _ ρ.injective, hcard]
  exact ⟨hfix, hpres, himg⟩

/-- **Encoder State Evolution (`Algorithm 2` in KNPW17):**
Starting from `(S₀, ∅, fun _ => false)`, round `t + 1` queries `s := queryOn (S₀ \ S_cur)`,
records `ok := decide (s ∈ S_cur)`, erases `s` from `S_cur` if `ok`, and keeps `topK perm S' (nr (t + 1))`. -/
def encTrace {n : Nat} (queryOn : Finset (Fin n) → Fin n) (perm : Equiv.Perm (Fin n))
    (nr : Nat → Nat) (S0 : Finset (Fin n)) :
    Nat → Finset (Fin n) × Finset (Fin n) × (Nat → Bool)
  | 0 => (S0, ∅, fun _ => false)
  | t + 1 =>
      let prev := encTrace queryOn perm nr S0 t
      let Scur := prev.1
      let A := prev.2.1
      let b := prev.2.2
      let s := queryOn (S0 \ Scur)
      let ok := decide (s ∈ Scur)
      let S' := if ok then Scur.erase s else Scur
      let Snext := topK perm S' (nr (t + 1))
      let Anext := if ok then insert s A else A
      let bnext := fun j => if j = t then ok else b j
      (Snext, Anext, bnext)

/-- **Decoder State Evolution (`Algorithm 3` in KNPW17):**
Starting from `(∅, ∅)`, round `t + 1` inspects `b t`, queries `s := queryOn C_cur` when `b t = true`,
and adds the smallest `m - nr (t + 1) - |C₁|` elements of `B \ C₁` under `perm` into `C₁`. -/
def decTrace {n : Nat} (queryOn : Finset (Fin n) → Fin n) (perm : Equiv.Perm (Fin n))
    (nr : Nat → Nat) (m : Nat) (B : Finset (Fin n)) (b : Nat → Bool) :
    Nat → Finset (Fin n) × Finset (Fin n)
  | 0 => (∅, ∅)
  | t + 1 =>
      let prev := decTrace queryOn perm nr m B b t
      let C := prev.1
      let A := prev.2
      let ok := b t
      let s := queryOn C
      let C1 := if ok then insert s C else C
      let A1 := if ok then insert s A else A
      let Cnext := C1 ∪ botK perm (B \ C1) (m - nr (t + 1) - C1.card)
      (Cnext, A1)

/-- Structural invariants of `encTrace` along steps `t ≤ R`. -/
theorem encTrace_invariants {n R : Nat} (queryOn : Finset (Fin n) → Fin n)
    (perm : Equiv.Perm (Fin n)) (nr : Nat → Nat) (S0 : Finset (Fin n)) (hnr0 : nr 0 = S0.card)
    (hstep : ∀ j < R, nr (j + 1) + 2 ≤ nr j) :
    ∀ t ≤ R,
      let st := encTrace queryOn perm nr S0 t
      st.1 ⊆ S0 ∧ st.2.1 ⊆ S0 ∧ Disjoint st.1 st.2.1 ∧ st.1.card = nr t ∧
      st.2.1.card = (∑ j ∈ Finset.range t, if st.2.2 j then 1 else 0) ∧
      (∀ j, t ≤ j → st.2.2 j = false) := by
  intro t ht
  induction t with
  | zero => simp [encTrace, hnr0]
  | succ t ih =>
      obtain ⟨hS_sub, hA_sub, hdisj, hScard, hAcard, hb_after⟩ := ih (by omega)
      dsimp only [encTrace]
      set prev := encTrace queryOn perm nr S0 t
      set Scur := prev.1
      set A := prev.2.1
      set b := prev.2.2
      set s := queryOn (S0 \ Scur)
      set ok := decide (s ∈ Scur)
      set S' := if ok then Scur.erase s else Scur
      set Snext := topK perm S' (nr (t + 1))
      set Anext := if ok then insert s A else A
      set bnext := fun j => if j = t then ok else b j
      have hS'_sub : S' ⊆ Scur := by
        dsimp [S']; split_ifs; exact Finset.erase_subset _ _; exact Subset.rfl
      have hS'_card : nr (t + 1) ≤ S'.card := by
        have hgap := hstep t (by omega)
        dsimp [S']
        split_ifs with hok
        · rw [Finset.card_erase_of_mem (of_decide_eq_true hok), hScard]; omega
        · rw [hScard]; omega
      have hSnext_sub : Snext ⊆ Scur := (topK_subset perm S' (nr (t + 1))).trans hS'_sub
      have hAnext_sub : Anext ⊆ S0 := by
        dsimp [Anext]
        split_ifs with hok
        · exact Finset.insert_subset_iff.mpr ⟨hS_sub (of_decide_eq_true hok), hA_sub⟩
        · exact hA_sub
      have hdisj_next : Disjoint Snext Anext := by
        rw [Finset.disjoint_left]
        intro x hxS hxA
        have hxS' : x ∈ S' := topK_subset perm S' _ hxS
        dsimp [Anext] at hxA
        split_ifs at hxA with hok
        · have hxS'' : x ∈ Scur.erase s := by simpa [S', hok] using hxS'
          have hne_s : x ≠ s := (Finset.mem_erase.mp hxS'').1
          rcases Finset.mem_insert.mp hxA with rfl | hxA0
          · exact hne_s rfl
          · exact Finset.disjoint_left.mp hdisj (hS'_sub hxS') hxA0
        · exact Finset.disjoint_left.mp hdisj (hS'_sub hxS') hxA
      have hSnext_card : Snext.card = nr (t + 1) := by
        dsimp [Snext]; rw [topK_card, Nat.min_eq_left hS'_card]
      have hAcard_next : Anext.card = ∑ j ∈ Finset.range (t + 1), if bnext j then 1 else 0 := by
        rw [Finset.sum_range_succ]
        have hsum_prev : (∑ j ∈ Finset.range t, if bnext j then 1 else 0) =
            ∑ j ∈ Finset.range t, if b j then 1 else 0 :=
          Finset.sum_congr rfl fun j hj => by simp [bnext, (Finset.mem_range.mp hj).ne]
        rw [hsum_prev, ← hAcard]
        dsimp [Anext, bnext]
        simp only [↓reduceIte]
        split_ifs with hok
        · have hs_nA : s ∉ A := fun h => Finset.disjoint_left.mp hdisj (of_decide_eq_true hok) h
          rw [Finset.card_insert_of_notMem hs_nA]
        · simp
      have hb_next : ∀ j, t + 1 ≤ j → bnext j = false := fun j hj => by
        dsimp [bnext]; simp only [show j ≠ t by omega, ↓reduceIte]; exact hb_after j (by omega)
      exact ⟨hSnext_sub.trans hS_sub, hAnext_sub, hdisj_next, hSnext_card, hAcard_next, hb_next⟩

/-- Monotonicity of `encTrace` subsets across rounds `t₁ ≤ t₂`. -/
theorem encTrace_mono {n : Nat} (queryOn : Finset (Fin n) → Fin n) (perm : Equiv.Perm (Fin n))
    (nr : Nat → Nat) (S0 : Finset (Fin n)) :
    ∀ t₁ t₂ : Nat, t₁ ≤ t₂ →
      (encTrace queryOn perm nr S0 t₂).1 ⊆ (encTrace queryOn perm nr S0 t₁).1 ∧
      ((encTrace queryOn perm nr S0 t₂).2.1 \ (encTrace queryOn perm nr S0 t₁).2.1) ⊆
        (encTrace queryOn perm nr S0 t₁).1 := by
  intro t₁ t₂ hle
  induction t₂, hle using Nat.le_induction with
  | base => exact ⟨Subset.rfl, by simp⟩
  | succ t h1t ih =>
      dsimp only [encTrace]
      set prev := encTrace queryOn perm nr S0 t
      set S' := if decide (queryOn (S0 \ prev.1) ∈ prev.1) then prev.1.erase (queryOn (S0 \ prev.1))
        else prev.1
      have hS'_sub : S' ⊆ prev.1 := by
        dsimp [S']; split_ifs; exact Finset.erase_subset _ _; exact Subset.rfl
      have hSnext_sub : topK perm S' (nr (t + 1)) ⊆ prev.1 := (topK_subset perm S' _).trans hS'_sub
      refine ⟨hSnext_sub.trans ih.1, fun x hx => ?_⟩
      have hx' := Finset.mem_sdiff.mp hx
      by_cases hok : decide (queryOn (S0 \ prev.1) ∈ prev.1) = true
      · simp only [hok, ↓reduceIte] at hx'
        rcases Finset.mem_insert.mp hx'.1 with rfl | hxA
        · exact ih.1 (of_decide_eq_true hok)
        · exact ih.2 (Finset.mem_sdiff.mpr ⟨hxA, hx'.2⟩)
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hx'
        exact ih.2 (Finset.mem_sdiff.mpr hx')

/-- **KNPW17 Lemma 3 (`lemma:zero-fail-prob`, Zero-Failure `(ENC, DEC)` Reconstruction):**
For every seed/query function `queryOn` and permutation `perm : Equiv.Perm (Fin n)`, running
`decTrace` on `B = S0 \ A_R` and `b_R` maintains `{S_t, C_t}` as a partition of `S0` at every round
`t ≤ R` and reconstructs `B ∪ A_R = S0` with probability `1`. -/
theorem knpw17_lemma3_enc_dec_exact {n R : Nat} (queryOn : Finset (Fin n) → Fin n)
    (perm : Equiv.Perm (Fin n)) (nr : Nat → Nat) (S0 : Finset (Fin n))
    (hnr0 : nr 0 = S0.card) (hstep : ∀ j < R, nr (j + 1) + 2 ≤ nr j) :
    let enc := encTrace queryOn perm nr S0 R
    let B := S0 \ enc.2.1
    let dec := decTrace queryOn perm nr S0.card B enc.2.2 R
    (∀ t ≤ R,
      (decTrace queryOn perm nr S0.card B enc.2.2 t).1 = S0 \ (encTrace queryOn perm nr S0 t).1 ∧
      (decTrace queryOn perm nr S0.card B enc.2.2 t).2 = (encTrace queryOn perm nr S0 t).2.1) ∧
    B ∪ dec.2 = S0 := by
  intro enc B dec
  have hinv := encTrace_invariants queryOn perm nr S0 hnr0 hstep
  have hinvR := hinv R le_rfl
  have hb_eq : ∀ t < R, enc.2.2 t = (encTrace queryOn perm nr S0 (t + 1)).2.2 t := by
    intro t ht
    suffices h : ∀ k : Nat, t < k →
        (encTrace queryOn perm nr S0 k).2.2 t = (encTrace queryOn perm nr S0 (t + 1)).2.2 t from
      h R ht
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
        have hne : t ≠ m := by omega
        change (if t = m then _ else (encTrace queryOn perm nr S0 m).2.2 t) =
          (encTrace queryOn perm nr S0 (t + 1)).2.2 t
        simp only [hne, ↓reduceIte]
        exact ih
  have hpart : ∀ t ≤ R,
      (decTrace queryOn perm nr S0.card B enc.2.2 t).1 = S0 \ (encTrace queryOn perm nr S0 t).1 ∧
      (decTrace queryOn perm nr S0.card B enc.2.2 t).2 = (encTrace queryOn perm nr S0 t).2.1 := by
    intro t ht
    induction t with
    | zero => simp [decTrace, encTrace]
    | succ t ih =>
        obtain ⟨hC_prev, hA_prev⟩ := ih (by omega)
        have hinv_t := hinv t (by omega)
        dsimp only [decTrace, encTrace]
        rw [hC_prev, hA_prev]
        have hbt : enc.2.2 t = decide (queryOn (S0 \ (encTrace queryOn perm nr S0 t).1) ∈
            (encTrace queryOn perm nr S0 t).1) := by
          rw [hb_eq t (by omega)]; simp [encTrace]
        rw [hbt]
        set prev := encTrace queryOn perm nr S0 t
        set Scur := prev.1
        set A := prev.2.1
        set s := queryOn (S0 \ Scur)
        set ok := decide (s ∈ Scur)
        set S' := if ok then Scur.erase s else Scur
        set Snext := topK perm S' (nr (t + 1))
        set Anext := if ok then insert s A else A
        have hC1_eq : (if ok then insert s (S0 \ Scur) else S0 \ Scur) = S0 \ S' := by
          dsimp [S']
          split_ifs with hok
          · ext x; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
            have hs : s ∈ S0 := hinv_t.1 (of_decide_eq_true hok)
            constructor
            · rintro (rfl | ⟨hx0, hxn⟩); exact ⟨hs, fun h => h.1 rfl⟩; exact ⟨hx0, fun h => hxn h.2⟩
            · rintro ⟨hx0, hnx⟩
              by_cases hxs : x = s; exact Or.inl hxs; exact Or.inr ⟨hx0, fun h => hnx ⟨hxs, h⟩⟩
          · rfl
        rw [hC1_eq]
        refine ⟨?_, rfl⟩
        have hS'_sub_S0 : S' ⊆ S0 := Subset.trans
          (by dsimp [S']; split_ifs; exact Finset.erase_subset _ _; exact Subset.rfl) hinv_t.1
        have hS'_sub_Scur : S' ⊆ Scur := by
          dsimp [S']; split_ifs; exact Finset.erase_subset _ _; exact Subset.rfl
        have hcard_eq : S0.card - nr (t + 1) - (S0 \ S').card = S'.card - nr (t + 1) := by
          rw [Finset.card_sdiff_of_subset hS'_sub_S0]
          have hle0 : S'.card ≤ S0.card := Finset.card_le_card hS'_sub_S0
          omega
        rw [hcard_eq]
        have hk_le : S'.card - nr (t + 1) ≤ S'.card := Nat.sub_le _ _
        have hnr_le : nr (t + 1) ≤ S'.card := by
          have hg := hstep t (by omega)
          dsimp [S']
          split_ifs with hok
          · rw [Finset.card_erase_of_mem (of_decide_eq_true hok), hinv_t.2.2.2.1]; omega
          · rw [hinv_t.2.2.2.1]; omega
        have hBsub : B \ (S0 \ S') ⊆ S' := fun x hx => by
          have hx1 := (Finset.mem_sdiff.mp hx).1
          have hx2 := (Finset.mem_sdiff.mp hx).2
          by_contra hnx
          exact hx2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx1).1, hnx⟩)
        have hbot_in_B : botK perm S' (S'.card - nr (t + 1)) ⊆ B \ (S0 \ S') := by
          intro x hx
          have hx_sdiff : x ∈ S' \ Snext := by
            rw [botK_eq_sdiff_topK perm S' hk_le, Nat.sub_sub_self hnr_le] at hx; exact hx
          have hxS' := (Finset.mem_sdiff.mp hx_sdiff).1
          have hnxSnext := (Finset.mem_sdiff.mp hx_sdiff).2
          have hx_nAR : x ∉ enc.2.1 := by
            intro hxAR
            have hmono := (encTrace_mono queryOn perm nr S0 (t + 1) R ht).2
            by_cases hx_At1 : x ∈ Anext
            · dsimp [Anext] at hx_At1
              split_ifs at hx_At1 with hok
              · rcases Finset.mem_insert.mp hx_At1 with rfl | hxA
                · have hxS'' : s ∈ Scur.erase s := by
                    dsimp only [S'] at hxS'
                    simp only [hok, ↓reduceIte] at hxS'
                    exact hxS'
                  exact (Finset.mem_erase.mp hxS'').1 rfl
                · exact Finset.disjoint_left.mp hinv_t.2.2.1 (hS'_sub_Scur hxS') hxA
              · exact Finset.disjoint_left.mp hinv_t.2.2.1 (hS'_sub_Scur hxS') hx_At1
            · have hx_d : x ∈ enc.2.1 \ (encTrace queryOn perm nr S0 (t + 1)).2.1 :=
                Finset.mem_sdiff.mpr ⟨hxAR, hx_At1⟩
              have hx_top : x ∈ Snext := by
                change x ∈ (encTrace queryOn perm nr S0 (t + 1)).1
                exact hmono hx_d
              exact hnxSnext hx_top
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hS'_sub_S0 hxS', hx_nAR⟩,
            fun h => (Finset.mem_sdiff.mp h).2 hxS'⟩
        have hbot_eq : botK perm (B \ (S0 \ S')) (S'.card - nr (t + 1)) =
            botK perm S' (S'.card - nr (t + 1)) :=
          botK_subset_stable perm hBsub hk_le hbot_in_B
        rw [hbot_eq, botK_eq_sdiff_topK perm S' hk_le, Nat.sub_sub_self hnr_le]
        change (S0 \ S') ∪ (S' \ Snext) = S0 \ Snext
        have hSnext_sub_S' : Snext ⊆ S' := topK_subset perm S' _
        ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (⟨hx0, hnx⟩ | ⟨hx', hnxn⟩)
          · exact ⟨hx0, fun h => hnx (hSnext_sub_S' h)⟩
          · exact ⟨hS'_sub_S0 hx', hnxn⟩
        · rintro ⟨hx0, hnxn⟩
          by_cases hx' : x ∈ S'; exact Or.inr ⟨hx', hnxn⟩; exact Or.inl ⟨hx0, hx'⟩
  refine ⟨hpart, ?_⟩
  rw [(hpart R le_rfl).2]
  exact Finset.sdiff_union_of_subset hinvR.2.1

/-- Binomial identity: `A * Nat.choose (A - 1) (D - 1) = D * Nat.choose A D` for `1 ≤ D ≤ A`. -/
theorem choose_mul_prev_eq {A D : Nat} (h1 : 1 ≤ D) (h2 : D ≤ A) :
    A * Nat.choose (A - 1) (D - 1) = D * Nat.choose A D := by
  have h1' := Nat.choose_mul_factorial_mul_factorial h2
  have h2' := Nat.choose_mul_factorial_mul_factorial (by omega : D - 1 ≤ A - 1)
  have hsub : (A - 1) - (D - 1) = A - D := by omega
  rw [hsub] at h2'
  have hA_fac : Nat.factorial A = A * Nat.factorial (A - 1) := by
    cases A with | zero => omega | succ m => simp [Nat.factorial_succ]
  have hD_fac : Nat.factorial D = D * Nat.factorial (D - 1) := by
    cases D with | zero => omega | succ m => simp [Nat.factorial_succ]
  have hpos : 0 < Nat.factorial (D - 1) * Nat.factorial (A - D) :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  exact mul_right_cancel₀ hpos.ne' (by
    calc
      (A * Nat.choose (A - 1) (D - 1)) * (Nat.factorial (D - 1) * Nat.factorial (A - D))
          = A * (Nat.choose (A - 1) (D - 1) * Nat.factorial (D - 1) * Nat.factorial (A - D)) := by ring
      _ = A * Nat.factorial (A - 1) := by rw [h2']
      _ = Nat.factorial A := hA_fac.symm
      _ = Nat.choose A D * Nat.factorial D * Nat.factorial (A - D) := h1'.symm
      _ = (D * Nat.choose A D) * (Nat.factorial (D - 1) * Nat.factorial (A - D)) := by rw [hD_fac]; ring)

/-- Partition a filtered finset count `(s.filter P).card` along fibers of `F : α → β` into `fibs`. -/
theorem card_filter_eq_sum_fibers {α β : Type} [DecidableEq β] (s : Finset α)
    (P : α → Prop) [DecidablePred P] (F : α → β) (fibs : Finset β)
    (hmaps : ∀ a ∈ s, P a → F a ∈ fibs) :
    (s.filter P).card = ∑ b ∈ fibs, (s.filter fun a => P a ∧ F a = b).card := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hpt : ∀ a ∈ s, (if P a then (1 : Nat) else 0) =
      ∑ b ∈ fibs, if P a ∧ F a = b then 1 else 0 := by
    intro a ha
    by_cases hPa : P a
    · simp only [hPa, ↓reduceIte]
      rw [Finset.sum_eq_single (F a)]
      · simp [hPa]
      · intro b _ hne; simp [hPa, hne.symm]
      · intro hnm; exact absurd (hmaps a ha hPa) hnm
    · simp [hPa]
  calc
    ∑ a ∈ s, (if P a then (1 : Nat) else 0)
        = ∑ a ∈ s, ∑ b ∈ fibs, if P a ∧ F a = b then 1 else 0 := Finset.sum_congr rfl hpt
    _ = ∑ b ∈ fibs, ∑ a ∈ s, if P a ∧ F a = b then 1 else 0 := Finset.sum_comm
    _ = ∑ b ∈ fibs, (s.filter fun a => P a ∧ F a = b).card := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Binomial ratio monotonicity helper used by `encTrace_step_fiber_count`. -/
theorem knpw17_choose_ratio_le {N b c uc : Nat} (hb : b + 2 ≤ N) (hcb : c ≤ b)
    (huc : uc = N ∨ uc = N - 1) :
    ((Nat.choose (uc - c) (uc - b) : ℝ) / (Nat.choose uc (uc - b) : ℝ)) ≤
      ((Nat.choose (N - c - 1) (N - b - 1) : ℝ) / (Nat.choose (N - 1) (N - b - 1) : ℝ)) := by
  rcases huc with hucN | hucN1
  · rw [hucN]
    set d := N - b
    have hcho_den1 : (0 : ℝ) < (Nat.choose N d : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hcho_den2 : (0 : ℝ) < (Nat.choose (N - 1) (d - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [show N - b - 1 = d - 1 by omega, div_le_div_iff₀ hcho_den1 hcho_den2]
    have h_id1 := choose_mul_prev_eq (by omega : 1 ≤ d) (by omega : d ≤ N)
    have h_id2 := choose_mul_prev_eq (by omega : 1 ≤ d) (by omega : d ≤ N - c)
    have hle_nat : Nat.choose (N - c) d * Nat.choose (N - 1) (d - 1) ≤
        Nat.choose (N - c - 1) (d - 1) * Nat.choose N d := by
      have hprod : d * (Nat.choose (N - c) d * Nat.choose (N - 1) (d - 1)) ≤
          d * (Nat.choose (N - c - 1) (d - 1) * Nat.choose N d) := by
        calc
          d * (Nat.choose (N - c) d * Nat.choose (N - 1) (d - 1))
              = (d * Nat.choose (N - c) d) * Nat.choose (N - 1) (d - 1) := by ring
          _ = (N - c) * (Nat.choose (N - c - 1) (d - 1) *
                Nat.choose (N - 1) (d - 1)) := by rw [← h_id2]; ring
          _ ≤ N * (Nat.choose (N - c - 1) (d - 1) * Nat.choose (N - 1) (d - 1)) :=
                Nat.mul_le_mul_right _ (Nat.sub_le N c)
          _ = Nat.choose (N - c - 1) (d - 1) * (N * Nat.choose (N - 1) (d - 1)) := by ring
          _ = d * (Nat.choose (N - c - 1) (d - 1) * Nat.choose N d) := by rw [h_id1]; ring
      exact Nat.le_of_mul_le_mul_left hprod (by omega : 0 < d)
    exact_mod_cast hle_nat
  · rw [hucN1, show N - 1 - c = N - c - 1 by omega, show N - 1 - b = N - b - 1 by omega]

/-- Orbit-equidistribution ratio for `topK (perm * σ) U' ni` over the subgroup `permOnU` of
permutations fixing `Uᶜ` pointwise (`T ⊆ U' ⊆ U`). -/
theorem encTrace_orbit_topK_ratio {n ni nr_r : Nat} (perm : Equiv.Perm (Fin n))
    (U U' T : Finset (Fin n)) (permOnU : Finset (Equiv.Perm (Fin n)))
    (hpermOnU : ∀ σ : Equiv.Perm (Fin n), σ ∈ permOnU ↔ ∀ x, x ∉ U → σ x = x)
    (hU'_sub : U' ⊆ U) (hni : ni ≤ U'.card) (hTU' : T ⊆ U')
    (hT_card : T.card = nr_r) (hnr_le : nr_r ≤ ni) :
    ((permOnU.filter fun σ => T ⊆ topK (perm * σ) U' ni).card : ℝ) ≤
      ((Nat.choose (U'.card - nr_r) (U'.card - ni) : ℝ) /
        (Nat.choose U'.card (U'.card - ni) : ℝ)) * (permOnU.card : ℝ) := by
  classical
  let fibers : Finset (Finset (Fin n)) := U'.powersetCard ni
  have hcard_fiber_eq : ∀ W₁ ∈ fibers, ∀ W₂ ∈ fibers,
      (permOnU.filter fun σ => topK (perm * σ) U' ni = W₁).card =
      (permOnU.filter fun σ => topK (perm * σ) U' ni = W₂).card := by
    intro W₁ hW1 W₂ hW2
    have hW1' := Finset.mem_powersetCard.mp hW1
    have hW2' := Finset.mem_powersetCard.mp hW2
    let ρ := permOfDisjointSplit hW1'.1 hW2'.1 (hW1'.2.trans hW2'.2.symm)
    have hprops := permOfDisjointSplit_props hW1'.1 hW2'.1 (hW1'.2.trans hW2'.2.symm)
    have hρ_fix : ∀ x, x ∉ U → ρ x = x := fun x hx => hprops.1 x fun h => hx (hU'_sub h)
    have hρ_onU : ρ ∈ permOnU := (hpermOnU ρ).mpr hρ_fix
    have hρ_inv_fix : ∀ x, x ∉ U → ρ⁻¹ x = x := fun x hx =>
      ρ.injective (by simp [hρ_fix x hx])
    have hρ_inv_onU : ρ⁻¹ ∈ permOnU := (hpermOnU ρ⁻¹).mpr hρ_inv_fix
    refine Finset.card_bij (fun σ _ => σ * ρ⁻¹) ?_ ?_ ?_
    · intro σ hσ
      have hσ' := Finset.mem_filter.mp hσ
      have hσ_fix := (hpermOnU σ).mp hσ'.1
      refine Finset.mem_filter.mpr ⟨(hpermOnU (σ * ρ⁻¹)).mpr fun x hx => by
        simp [Equiv.Perm.mul_apply, hρ_inv_fix x hx, hσ_fix x hx], ?_⟩
      rw [← mul_assoc, topK_comp_right_bij (perm * σ) ρ hni hprops.2.1, hσ'.2]
      exact hprops.2.2
    · intro _ _ _ _ heq; exact mul_right_cancel heq
    · intro σ₂ hσ₂
      have hσ₂' := Finset.mem_filter.mp hσ₂
      have hσ₂_fix := (hpermOnU σ₂).mp hσ₂'.1
      refine ⟨σ₂ * ρ, Finset.mem_filter.mpr ⟨(hpermOnU (σ₂ * ρ)).mpr fun x hx => by
        simp [Equiv.Perm.mul_apply, hρ_fix x hx, hσ₂_fix x hx], ?_⟩, by simp [mul_assoc]⟩
      have htop := topK_comp_right_bij (perm * (σ₂ * ρ)) ρ hni hprops.2.1
      have heq_w : (topK (perm * (σ₂ * ρ)) U' ni).image ρ = W₂ := by
        rw [← htop]
        simp only [mul_assoc, mul_inv_cancel, mul_one]
        exact hσ₂'.2
      rw [← hprops.2.2] at heq_w
      exact Finset.image_injective ρ.injective heq_w
  have hW₀ : topK perm U' ni ∈ fibers := Finset.mem_powersetCard.mpr
    ⟨topK_subset _ _ _, by rw [topK_card, Nat.min_eq_left hni]⟩
  let W₀ := topK perm U' ni
  let c₀ := (permOnU.filter fun σ => topK (perm * σ) U' ni = W₀).card
  have htot_sum : permOnU.card = fibers.card * c₀ := by
    have hpart : permOnU.card = ∑ W ∈ fibers,
        (permOnU.filter fun σ => topK (perm * σ) U' ni = W).card := by
      have h1 := card_filter_eq_sum_fibers permOnU (fun _ => True)
        (fun σ => topK (perm * σ) U' ni) fibers fun σ _ _ => Finset.mem_powersetCard.mpr
          ⟨topK_subset _ _ _, by rw [topK_card, Nat.min_eq_left hni]⟩
      simp only [Finset.filter_true, true_and] at h1
      exact h1
    rw [hpart]
    have hconst : ∑ W ∈ fibers, (permOnU.filter fun σ => topK (perm * σ) U' ni = W).card =
        ∑ _W ∈ fibers, c₀ := Finset.sum_congr rfl fun W hW => hcard_fiber_eq W hW W₀ hW₀
    rw [hconst, Finset.sum_const, smul_eq_mul]
  let goodFibers := fibers.filter fun W => T ⊆ W
  have hgood_sum : (permOnU.filter fun σ => T ⊆ topK (perm * σ) U' ni).card =
      goodFibers.card * c₀ := by
    have hpart := card_filter_eq_sum_fibers permOnU (fun σ => T ⊆ topK (perm * σ) U' ni)
      (fun σ => topK (perm * σ) U' ni) goodFibers fun σ _ hT => Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr
          ⟨topK_subset _ _ _, by rw [topK_card, Nat.min_eq_left hni]⟩, hT⟩
    rw [hpart]
    have hconst : ∑ W ∈ goodFibers,
          (permOnU.filter fun σ => T ⊆ topK (perm * σ) U' ni ∧ topK (perm * σ) U' ni = W).card =
        ∑ _W ∈ goodFibers, c₀ := Finset.sum_congr rfl fun W hW => by
      have hW' := Finset.mem_filter.mp hW
      have heq_f : (permOnU.filter fun σ =>
            T ⊆ topK (perm * σ) U' ni ∧ topK (perm * σ) U' ni = W) =
          (permOnU.filter fun σ => topK (perm * σ) U' ni = W) := by
        ext σ; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2 ▸ hW'.2, h2⟩⟩
      rw [heq_f]
      exact hcard_fiber_eq W hW'.1 W₀ hW₀
    rw [hconst, Finset.sum_const, smul_eq_mul]
  have hfib_card : fibers.card = Nat.choose U'.card (U'.card - ni) := by
    rw [Finset.card_powersetCard, ← Nat.choose_symm hni]
  have hgood_card : goodFibers.card = Nat.choose (U'.card - nr_r) (U'.card - ni) := by
    have hbij : goodFibers.card = ((U' \ T).powersetCard (ni - nr_r)).card := by
      refine Finset.card_bij (fun W _ => W \ T) ?_ ?_ ?_
      · intro W hW
        have hW' := Finset.mem_filter.mp hW
        have hWp := Finset.mem_powersetCard.mp hW'.1
        refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hWp.1 Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hW'.2, hWp.2, hT_card]
      · intro W₁ hW1 W₂ hW2 heq
        calc
          W₁ = (W₁ \ T) ∪ T := (Finset.sdiff_union_of_subset (Finset.mem_filter.mp hW1).2).symm
          _ = (W₂ \ T) ∪ T := by rw [heq]
          _ = W₂ := Finset.sdiff_union_of_subset (Finset.mem_filter.mp hW2).2
      · intro V hV
        have hVp := Finset.mem_powersetCard.mp hV
        have hdisj : Disjoint V T := Finset.disjoint_left.mpr fun x hxV hxT =>
          (Finset.mem_sdiff.mp (hVp.1 hxV)).2 hxT
        refine ⟨V ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.union_subset (hVp.1.trans Finset.sdiff_subset) hTU',
           by rw [Finset.card_union_of_disjoint hdisj, hVp.2, hT_card]; omega⟩,
          Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hTU', hT_card]
    rw [← Nat.choose_symm (by omega : ni - nr_r ≤ U'.card - nr_r)]
    congr 1; omega
  have hfib_pos : (0 : ℝ) < (Nat.choose U'.card (U'.card - ni) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le _ _))
  have hgood_real : ((permOnU.filter fun σ => T ⊆ topK (perm * σ) U' ni).card : ℝ) =
      (goodFibers.card : ℝ) * (c₀ : ℝ) := by exact_mod_cast hgood_sum
  have htot_real : (permOnU.card : ℝ) = (fibers.card : ℝ) * (c₀ : ℝ) := by exact_mod_cast htot_sum
  rw [hgood_real, htot_real, hgood_card, hfib_card]
  have hmul : (Nat.choose (U'.card - nr_r) (U'.card - ni) : ℝ) * (c₀ : ℝ) =
      ((Nat.choose (U'.card - nr_r) (U'.card - ni) : ℝ) /
        (Nat.choose U'.card (U'.card - ni) : ℝ)) *
      ((Nat.choose U'.card (U'.card - ni) : ℝ) * (c₀ : ℝ)) := by
    field_simp [hfib_pos.ne']
  exact hmul.le

/-- Permutation-fiber step bound for `encTrace`: for `1 ≤ i ≤ r`, `T ⊆ S0` (`|T| = nr r`),
the number of permutations `perm : Equiv.Perm (Fin n)` with `T ⊆ S_i(perm)` is at most
`(C(nr (i - 1) - nr r - 1, nr (i - 1) - nr i - 1) / C(nr (i - 1) - 1, nr (i - 1) - nr i - 1))`
times the number of permutations with `T ⊆ S_{i - 1}(perm)`. -/
theorem encTrace_step_fiber_count {n r : Nat} (queryOn : Finset (Fin n) → Fin n)
    (nr : Nat → Nat) (S0 T : Finset (Fin n)) (hnr0 : nr 0 = S0.card)
    (hstep : ∀ j < r, nr (j + 1) + 2 ≤ nr j) (_hT_sub : T ⊆ S0) (hT_card : T.card = nr r) :
    ∀ i ∈ Finset.Ico 1 (r + 1),
      ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
        T ⊆ (encTrace queryOn perm nr S0 i).1).card : ℝ) ≤
        ((Nat.choose (nr (i - 1) - nr r - 1) (nr (i - 1) - nr i - 1) : ℝ) /
          (Nat.choose (nr (i - 1) - 1) (nr (i - 1) - nr i - 1) : ℝ)) *
        ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
          T ⊆ (encTrace queryOn perm nr S0 (i - 1)).1).card : ℝ) := by
  classical
  intro i hi
  have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
  have hgap : nr i + 2 ≤ nr (i - 1) := by
    have := hstep (i - 1) (by omega); simpa [Nat.sub_add_cancel hi1] using this
  have hnr_mono : nr r ≤ nr i := by
    suffices h : ∀ k : Nat, i ≤ k → k ≤ r → nr k ≤ nr i from h r hir le_rfl
    intro k hik hkr
    induction k, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => have := hstep m (by omega); have := ih (by omega); omega
  let pStep : ℝ := (Nat.choose (nr (i - 1) - nr r - 1) (nr (i - 1) - nr i - 1) : ℝ) /
      (Nat.choose (nr (i - 1) - 1) (nr (i - 1) - nr i - 1) : ℝ)
  have hpStep_nn : 0 ≤ pStep := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let cands : Finset (Finset (Fin n)) := S0.powersetCard (nr (i - 1)) |>.filter (fun U => T ⊆ U)
  have hleft_decomp :
      (Finset.univ.filter fun perm : Equiv.Perm (Fin n) => T ⊆ (encTrace queryOn perm nr S0 i).1).card =
        ∑ U ∈ cands, (Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
          T ⊆ (encTrace queryOn perm nr S0 i).1 ∧
          (encTrace queryOn perm nr S0 (i - 1)).1 = U).card :=
    card_filter_eq_sum_fibers Finset.univ (fun perm => T ⊆ (encTrace queryOn perm nr S0 i).1)
      (fun perm => (encTrace queryOn perm nr S0 (i - 1)).1) cands fun perm _ hTi => by
        have hS_inv := encTrace_invariants queryOn perm nr S0 hnr0 hstep (i - 1) (by omega)
        have hS_sub_prev := (encTrace_mono queryOn perm nr S0 (i - 1) i (by omega)).1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨hS_inv.1, hS_inv.2.2.2.1⟩, hTi.trans hS_sub_prev⟩
  have hright_decomp :
      (Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
        T ⊆ (encTrace queryOn perm nr S0 (i - 1)).1).card =
        ∑ U ∈ cands, (Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
          (encTrace queryOn perm nr S0 (i - 1)).1 = U).card := by
    rw [card_filter_eq_sum_fibers Finset.univ (fun perm => T ⊆ (encTrace queryOn perm nr S0 (i - 1)).1)
      (fun perm => (encTrace queryOn perm nr S0 (i - 1)).1) cands fun perm _ hT => by
        have hS_inv := encTrace_invariants queryOn perm nr S0 hnr0 hstep (i - 1) (by omega)
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hS_inv.1, hS_inv.2.2.2.1⟩, hT⟩]
    refine Finset.sum_congr rfl fun U hU => ?_
    congr 1; ext perm; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hTU := (Finset.mem_filter.mp hU).2
    exact ⟨fun ⟨_, heq⟩ => heq, fun heq => ⟨heq ▸ hTU, heq⟩⟩
  have hper_U : ∀ U ∈ cands,
      ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
        T ⊆ (encTrace queryOn perm nr S0 i).1 ∧
        (encTrace queryOn perm nr S0 (i - 1)).1 = U).card : ℝ) ≤
        pStep * ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
          (encTrace queryOn perm nr S0 (i - 1)).1 = U).card : ℝ) := by
    intro U hU
    have hU_mem := Finset.mem_filter.mp hU
    have hU_sub : U ⊆ S0 := (Finset.mem_powersetCard.mp hU_mem.1).1
    have hU_card : U.card = nr (i - 1) := (Finset.mem_powersetCard.mp hU_mem.1).2
    have hTU : T ⊆ U := hU_mem.2
    let permOnU : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ => ∀ x, x ∉ U → σ x = x
    have hpermOnU_spec : ∀ σ : Equiv.Perm (Fin n), σ ∈ permOnU ↔ ∀ x, x ∉ U → σ x = x := fun σ => by
      simp [permOnU]
    have hid_perm : (Equiv.refl (Fin n)) ∈ permOnU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
    have hperm_pos : 0 < permOnU.card := Finset.card_pos.mpr ⟨Equiv.refl _, hid_perm⟩
    have hcomp_pres : ∀ (perm σ : Equiv.Perm (Fin n)),
        σ ∈ permOnU → (encTrace queryOn perm nr S0 (i - 1)).1 = U →
        ∀ k ≤ i - 1,
          (encTrace queryOn (perm * σ) nr S0 k).1 = (encTrace queryOn perm nr S0 k).1 := by
      intro perm σ hσ hU_eq k hk
      have hσ_fix : ∀ x, x ∉ U → σ x = x := (hpermOnU_spec σ).mp hσ
      induction k with
      | zero => simp [encTrace]
      | succ t ih =>
          have ih' := ih (by omega)
          have hsub_U : U ⊆ (encTrace queryOn perm nr S0 (t + 1)).1 := by
            rw [← hU_eq]; exact (encTrace_mono queryOn perm nr S0 (t + 1) (i - 1) hk).1
          have hinv_t := encTrace_invariants queryOn perm nr S0 hnr0 hstep t (by omega)
          dsimp only [encTrace]; rw [ih']
          set Scur := (encTrace queryOn perm nr S0 t).1
          set S' := if decide (queryOn (S0 \ Scur) ∈ Scur) then Scur.erase (queryOn (S0 \ Scur)) else Scur
          have hk_le_S' : nr (t + 1) ≤ S'.card := by
            have hg := hstep t (by omega)
            dsimp [S']; split_ifs with hok
            · rw [Finset.card_erase_of_mem (of_decide_eq_true hok), hinv_t.2.2.2.1]; omega
            · rw [hinv_t.2.2.2.1]; omega
          exact topK_comp_perm_eq hk_le_S' hsub_U hσ_fix
    have hcomp_iff : ∀ (perm σ : Equiv.Perm (Fin n)), σ ∈ permOnU →
        ((encTrace queryOn (perm * σ) nr S0 (i - 1)).1 = U ↔
          (encTrace queryOn perm nr S0 (i - 1)).1 = U) := fun perm σ hσ => by
      constructor
      · intro heq
        have hσ_inv : σ⁻¹ ∈ permOnU := (hpermOnU_spec σ⁻¹).mpr fun x hx =>
          σ.injective (by simp [(hpermOnU_spec σ).mp hσ x hx])
        have heq2 := hcomp_pres (perm * σ) σ⁻¹ hσ_inv heq (i - 1) le_rfl
        rw [mul_assoc, mul_inv_cancel, mul_one] at heq2
        exact heq2.trans heq
      · intro heq; exact (hcomp_pres perm σ hσ heq (i - 1) le_rfl).trans heq
    let s_i := queryOn (S0 \ U)
    let U' := if decide (s_i ∈ U) then U.erase s_i else U
    have hU'_sub : U' ⊆ U := by dsimp [U']; split_ifs; exact Finset.erase_subset _ _; exact Subset.rfl
    have hni_le_U' : nr i ≤ U'.card := by
      dsimp [U']; split_ifs with hsi
      · rw [Finset.card_erase_of_mem (of_decide_eq_true hsi), hU_card]; omega
      · rw [hU_card]; omega
    have hU'_card_cases : U'.card = nr (i - 1) ∨ U'.card = nr (i - 1) - 1 := by
      by_cases hsi : s_i ∈ U
      · right; dsimp [U']; simp only [decide_eq_true hsi, ↓reduceIte]
        rw [Finset.card_erase_of_mem hsi, hU_card]
      · left; dsimp [U']; simp only [decide_eq_false hsi, Bool.false_eq_true, ↓reduceIte, hU_card]
    have hratio_U' :
        ((Nat.choose (U'.card - nr r) (U'.card - nr i) : ℝ) /
          (Nat.choose U'.card (U'.card - nr i) : ℝ)) ≤ pStep :=
      knpw17_choose_ratio_le hgap hnr_mono hU'_card_cases
    have horbit_bound : ∀ perm : Equiv.Perm (Fin n),
        (encTrace queryOn perm nr S0 (i - 1)).1 = U →
        ((permOnU.filter fun σ => T ⊆ topK (perm * σ) U' (nr i)).card : ℝ) ≤
          pStep * (permOnU.card : ℝ) := by
      intro perm _
      by_cases hTU' : T ⊆ U'
      · have horb := encTrace_orbit_topK_ratio perm U U' T permOnU hpermOnU_spec
          hU'_sub hni_le_U' hTU' hT_card hnr_mono
        exact horb.trans (mul_le_mul_of_nonneg_right hratio_U' (Nat.cast_nonneg _))
      · have h0 : (permOnU.filter fun σ => T ⊆ topK (perm * σ) U' (nr i)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun σ _ hT_top => hTU' (hT_top.trans (topK_subset _ _ _))
        rw [h0, Nat.cast_zero]
        exact mul_nonneg hpStep_nn (Nat.cast_nonneg _)
    have hdouble_lhs :
        permOnU.card * (Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
          T ⊆ (encTrace queryOn perm nr S0 i).1 ∧
          (encTrace queryOn perm nr S0 (i - 1)).1 = U).card =
          ∑ perm ∈ Finset.univ.filter (fun perm : Equiv.Perm (Fin n) =>
              (encTrace queryOn perm nr S0 (i - 1)).1 = U),
            (permOnU.filter fun σ => T ⊆ topK (perm * σ) U' (nr i)).card := by
      have hsum_eq : ∀ σ ∈ permOnU,
          (Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
            T ⊆ (encTrace queryOn perm nr S0 i).1 ∧
            (encTrace queryOn perm nr S0 (i - 1)).1 = U).card =
          (Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
            T ⊆ (encTrace queryOn (perm * σ) nr S0 i).1 ∧
            (encTrace queryOn (perm * σ) nr S0 (i - 1)).1 = U).card := by
        intro σ _
        refine Finset.card_bij (fun perm _ => perm * σ⁻¹) ?_ ?_ ?_
        · intro perm hperm
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hmem := (Finset.mem_filter.mp hperm).2
          simpa [mul_assoc] using hmem
        · intro _ _ _ _ heq; exact mul_right_cancel heq
        · intro perm₂ hperm₂
          exact ⟨perm₂ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hperm₂).2⟩,
            by simp [mul_assoc]⟩
      calc
        permOnU.card * (Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
            T ⊆ (encTrace queryOn perm nr S0 i).1 ∧
            (encTrace queryOn perm nr S0 (i - 1)).1 = U).card
            = ∑ σ ∈ permOnU, (Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
                T ⊆ (encTrace queryOn (perm * σ) nr S0 i).1 ∧
                (encTrace queryOn (perm * σ) nr S0 (i - 1)).1 = U).card := by
              rw [← Finset.sum_congr rfl hsum_eq, Finset.sum_const, smul_eq_mul]
        _ = ∑ σ ∈ permOnU, ∑ perm : Equiv.Perm (Fin n),
              if T ⊆ (encTrace queryOn (perm * σ) nr S0 i).1 ∧
                (encTrace queryOn (perm * σ) nr S0 (i - 1)).1 = U then 1 else 0 := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        _ = ∑ perm : Equiv.Perm (Fin n), ∑ σ ∈ permOnU,
              if T ⊆ (encTrace queryOn (perm * σ) nr S0 i).1 ∧
                (encTrace queryOn (perm * σ) nr S0 (i - 1)).1 = U then 1 else 0 := Finset.sum_comm
        _ = ∑ perm ∈ Finset.univ.filter (fun perm : Equiv.Perm (Fin n) =>
                (encTrace queryOn perm nr S0 (i - 1)).1 = U),
              (permOnU.filter fun σ => T ⊆ topK (perm * σ) U' (nr i)).card := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun perm _ => ?_
              by_cases hpermU : (encTrace queryOn perm nr S0 (i - 1)).1 = U
              · simp only [hpermU, ↓reduceIte, Finset.card_eq_sum_ones, Finset.sum_filter]
                refine Finset.sum_congr rfl fun σ hσ => ?_
                have heq_prev := (hcomp_iff perm σ hσ).mpr hpermU
                have heq_i : (encTrace queryOn (perm * σ) nr S0 i).1 = topK (perm * σ) U' (nr i) := by
                  have hk_sub : i - 1 + 1 = i := Nat.sub_add_cancel hi1
                  have h1 : (encTrace queryOn (perm * σ) nr S0 (i - 1 + 1)).1 =
                      topK (perm * σ) U' (nr (i - 1 + 1)) := by
                    dsimp only [encTrace, s_i, U']
                    rw [heq_prev, hk_sub]
                  simpa [hk_sub] using h1
                simp [heq_prev, heq_i]
              · simp only [hpermU, ↓reduceIte]
                refine Finset.sum_eq_zero fun σ hσ => ?_
                have hnot : (encTrace queryOn (perm * σ) nr S0 (i - 1)).1 ≠ U := fun h =>
                  hpermU ((hcomp_iff perm σ hσ).mp h)
                simp [hnot]
    have hsum_r : ((permOnU.card : ℝ) *
        ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
          T ⊆ (encTrace queryOn perm nr S0 i).1 ∧
          (encTrace queryOn perm nr S0 (i - 1)).1 = U).card : ℝ)) ≤
        (permOnU.card : ℝ) * (pStep *
          ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
            (encTrace queryOn perm nr S0 (i - 1)).1 = U).card : ℝ)) := by
      have hcast : ((permOnU.card : ℝ) *
          ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
            T ⊆ (encTrace queryOn perm nr S0 i).1 ∧
            (encTrace queryOn perm nr S0 (i - 1)).1 = U).card : ℝ)) =
          ∑ perm ∈ Finset.univ.filter (fun perm : Equiv.Perm (Fin n) =>
              (encTrace queryOn perm nr S0 (i - 1)).1 = U),
            ((permOnU.filter fun σ => T ⊆ topK (perm * σ) U' (nr i)).card : ℝ) := by
        exact_mod_cast hdouble_lhs
      rw [hcast]
      calc
        ∑ perm ∈ Finset.univ.filter (fun perm : Equiv.Perm (Fin n) =>
              (encTrace queryOn perm nr S0 (i - 1)).1 = U),
            ((permOnU.filter fun σ => T ⊆ topK (perm * σ) U' (nr i)).card : ℝ)
            ≤ ∑ _perm ∈ Finset.univ.filter (fun perm : Equiv.Perm (Fin n) =>
                  (encTrace queryOn perm nr S0 (i - 1)).1 = U), pStep * (permOnU.card : ℝ) :=
              Finset.sum_le_sum fun perm hperm => horbit_bound perm (Finset.mem_filter.mp hperm).2
        _ = (permOnU.card : ℝ) * (pStep *
              ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
                (encTrace queryOn perm nr S0 (i - 1)).1 = U).card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
    exact le_of_mul_le_mul_left hsum_r (Nat.cast_pos.mpr hperm_pos)
  rw [hleft_decomp, hright_decomp]
  push_cast
  calc
    ∑ U ∈ cands, ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
          T ⊆ (encTrace queryOn perm nr S0 i).1 ∧
          (encTrace queryOn perm nr S0 (i - 1)).1 = U).card : ℝ)
        ≤ ∑ U ∈ cands, pStep * ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
              (encTrace queryOn perm nr S0 (i - 1)).1 = U).card : ℝ) :=
          Finset.sum_le_sum fun U hU => hper_U U hU
    _ = pStep * ∑ U ∈ cands, ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
          (encTrace queryOn perm nr S0 (i - 1)).1 = U).card : ℝ) := (Finset.mul_sum _ _ _).symm

/-- **Eq. (6) Permutation Probability Bound:**
For `3 ≤ K`, `m = S0.card`, `4 * K * 2^(r / K) ≤ m`, `nr i = ⌊m · 2^(-i / K)⌋`, and any
`T ⊆ S0` with `T.card = nr r`,
`Pr_perm[S_r(perm) = T] ≤ 2 ^ (6 * K) / Nat.choose m (nr r)`. -/
theorem knpw17_eq6_fiber_prob_bound {n K r : Nat} (queryOn : Finset (Fin n) → Fin n)
    (S0 T : Finset (Fin n)) (hK : 3 ≤ K) (hS0_pos : 0 < S0.card)
    (hm_bd : 4 * (K : ℝ) * (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) ≤ (S0.card : ℝ))
    (hT_sub : T ⊆ S0)
    (hT_card : T.card = Nat.floor ((S0.card : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / (K : ℝ)))) :
    let nr : Nat → Nat := fun i => Nat.floor ((S0.card : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)))
    ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
        (encTrace queryOn perm nr S0 r).1 = T).card : ℝ) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      (2 : ℝ) ^ (6 * K) / (Nat.choose S0.card (nr r) : ℝ) := by
  classical
  intro nr
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  by_cases hr0 : r = 0
  · subst hr0
    have hnr0 : nr 0 = S0.card := by simp [nr]
    have hc1 : (Nat.choose S0.card (nr 0) : ℝ) = 1 := by rw [hnr0, Nat.choose_self]; simp
    rw [hc1, div_one]
    have hle1 : ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
        (encTrace queryOn perm nr S0 0).1 = T).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 1 := by
      rw [div_le_one hperm_pos]; exact_mod_cast Finset.card_le_univ _
    exact hle1.trans (one_le_pow₀ (by norm_num))
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hnr0 : nr 0 = S0.card := by simp [nr]
    have hstep : ∀ j < r, nr (j + 1) + 2 ≤ nr j := fun j hj =>
      knpw17_nr_step_gap hK hS0_pos hm_bd hj
    have hdenom_res := knpw17_lemma5_denom_prod_le hK hr1 hS0_pos hm_bd
    change (∀ i < r, nr r < nr i) ∧
        ∏ i ∈ Finset.range r, ((nr i : ℝ) / ((nr i : ℝ) - (nr r : ℝ))) ≤ (2 : ℝ) ^ (6 * K) at hdenom_res
    have hstep_prob := encTrace_step_fiber_count queryOn nr S0 T hnr0 hstep hT_sub hT_card
    let pStep : Nat → ℝ := fun i =>
      (Nat.choose (nr (i - 1) - nr r - 1) (nr (i - 1) - nr i - 1) : ℝ) /
        (Nat.choose (nr (i - 1) - 1) (nr (i - 1) - nr i - 1) : ℝ)
    have hcnt_ind : ∀ k ≤ r,
        ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
          T ⊆ (encTrace queryOn perm nr S0 k).1).card : ℝ) ≤
          (∏ i ∈ Finset.Ico 1 (k + 1), pStep i) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
      intro k hk
      induction k with
      | zero =>
          simp only [Nat.zero_add, Finset.Ico_self, Finset.prod_empty, one_mul, encTrace]
          exact_mod_cast Finset.card_le_univ _
      | succ t ih =>
          have ih' := ih (by omega)
          have hst := hstep_prob (t + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          have hp_nn : 0 ≤ pStep (t + 1) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hprod_split : ∏ i ∈ Finset.Ico 1 (t + 2), pStep i =
              (∏ i ∈ Finset.Ico 1 (t + 1), pStep i) * pStep (t + 1) := by
            rw [show t + 2 = (t + 1) + 1 by omega, Finset.prod_Ico_succ_top (by omega : 1 ≤ t + 1)]
          calc
            ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
                T ⊆ (encTrace queryOn perm nr S0 (t + 1)).1).card : ℝ)
                ≤ pStep (t + 1) * ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
                    T ⊆ (encTrace queryOn perm nr S0 t).1).card : ℝ) := hst
            _ ≤ pStep (t + 1) * ((∏ i ∈ Finset.Ico 1 (t + 1), pStep i) *
                  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) :=
                mul_le_mul_of_nonneg_left ih' hp_nn
            _ = (∏ i ∈ Finset.Ico 1 (t + 2), pStep i) *
                  (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by rw [hprod_split]; ring
    have hcnt_r := hcnt_ind r le_rfl
    have heq_filter : (Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
        (encTrace queryOn perm nr S0 r).1 = T) =
        Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
          T ⊆ (encTrace queryOn perm nr S0 r).1 := by
      ext perm; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hinv := encTrace_invariants queryOn perm nr S0 hnr0 hstep r le_rfl
      exact ⟨fun heq => by rw [heq], fun hsub =>
        (Finset.eq_of_subset_of_card_le hsub (by rw [hT_card, hinv.2.2.2.1])).symm⟩
    let F : Nat → ℝ := fun k => (Nat.factorial k : ℝ) / (Nat.factorial (k - nr r) : ℝ)
    have hF_pos : ∀ k : Nat, nr r ≤ k → 0 < F k := fun k _ =>
      div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hnr_mono : ∀ k ≤ r, nr r ≤ nr k := by
      intro k hk
      suffices h : ∀ m : Nat, k ≤ m → m ≤ r → nr m ≤ nr k from h r hk le_rfl
      intro m hkm hmr
      induction m, hkm using Nat.le_induction with
      | base => exact le_rfl
      | succ s hs ih => have := hstep s (by omega); have := ih (by omega); omega
    have hp_factor : ∀ j ∈ Finset.range r,
        pStep (j + 1) = (F (nr (j + 1)) / F (nr j)) * ((nr j : ℝ) / ((nr j : ℝ) - (nr r : ℝ))) := by
      intro j hj
      have hjr : j < r := Finset.mem_range.mp hj
      have hgap_j : nr (j + 1) + 2 ≤ nr j := hstep j hjr
      have hlt_nr_j : nr r < nr j := hdenom_res.1 j hjr
      have hle_nr_j1 : nr r ≤ nr (j + 1) := hnr_mono (j + 1) hjr
      dsimp only [pStep, F]; simp only [Nat.add_sub_cancel]
      set a := nr j; set b := nr (j + 1); set c := nr r; set d := a - b - 1
      have hfac1 : (Nat.choose (a - 1) d : ℝ) * ((Nat.factorial d : ℝ) * (Nat.factorial b : ℝ)) =
          (Nat.factorial (a - 1) : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : d ≤ a - 1)
        rw [show a - 1 - d = b by omega] at h
        rw [← mul_assoc]
        exact_mod_cast h
      have hfac2 : (Nat.choose (a - c - 1) d : ℝ) * ((Nat.factorial d : ℝ) * (Nat.factorial (b - c) : ℝ)) =
          (Nat.factorial (a - c - 1) : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : d ≤ a - c - 1)
        rw [show a - c - 1 - d = b - c by omega] at h
        rw [← mul_assoc]
        exact_mod_cast h
      have ha_fac : (Nat.factorial a : ℝ) = (a : ℝ) * (Nat.factorial (a - 1) : ℝ) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        have : Nat.factorial a = a * Nat.factorial (a - 1) := by rw [hm, Nat.factorial_succ]; simp
        exact_mod_cast this
      have hac_fac : (Nat.factorial (a - c) : ℝ) = ((a : ℝ) - (c : ℝ)) * (Nat.factorial (a - c - 1) : ℝ) := by
        have hc_le : c ≤ a := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a - c ≠ 0)
        have : Nat.factorial (a - c) = (a - c) * Nat.factorial (a - c - 1) := by
          rw [hm, Nat.factorial_succ]; simp
        rw [← Nat.cast_sub hc_le]; exact_mod_cast this
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hac_pos : (0 : ℝ) < (a : ℝ) - (c : ℝ) := by
        have : (c : ℝ) < (a : ℝ) := by exact_mod_cast hlt_nr_j
        linarith
      have hfd : (Nat.factorial d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      have hfb : (Nat.factorial b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      have hfbc : (Nat.factorial (b - c) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      have hfa1 : (Nat.factorial (a - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      have hfac1_ne : (Nat.factorial (a - c - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      have h1_eq : (Nat.choose (a - c - 1) d : ℝ) =
          (Nat.factorial (a - c - 1) : ℝ) / (Nat.factorial d * Nat.factorial (b - c)) :=
        eq_div_of_mul_eq (mul_ne_zero hfd hfbc) hfac2
      have h2_eq : (Nat.choose (a - 1) d : ℝ) =
          (Nat.factorial (a - 1) : ℝ) / (Nat.factorial d * Nat.factorial b) :=
        eq_div_of_mul_eq (mul_ne_zero hfd hfb) hfac1
      rw [h1_eq, h2_eq, ha_fac, hac_fac]
      field_simp [hfd, hfb, hfbc, hfa1, hfac1_ne, ha_pos.ne', hac_pos.ne']
    have hprod_telesc : ∏ j ∈ Finset.range r, (F (nr (j + 1)) / F (nr j)) =
        1 / (Nat.choose S0.card (nr r) : ℝ) := by
      have htel : ∏ j ∈ Finset.range r, (F (nr (j + 1)) / F (nr j)) = F (nr r) / F (nr 0) := by
        have hF_ne : ∀ j, j ≤ r → F (nr j) ≠ 0 := fun j hj => by
          refine (hF_pos (nr j) ?_).ne'
          by_cases hjr : j = r
          · subst hjr; exact le_rfl
          · exact (hdenom_res.1 j (by omega)).le
        suffices h : ∀ k ≤ r, ∏ j ∈ Finset.range k, (F (nr (j + 1)) / F (nr j)) = F (nr k) / F (nr 0) from
          h r le_rfl
        intro k hk
        induction k with
        | zero => simp [hF_ne 0 (by omega)]
        | succ m ih =>
            rw [Finset.prod_range_succ, ih (by omega)]
            field_simp [hF_ne m (by omega), hF_ne 0 (by omega)]
      rw [htel, hnr0]
      dsimp only [F]
      rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one]
      have hnr_le_S0 : nr r ≤ S0.card := (hdenom_res.1 0 hr1).le.trans hnr0.le
      have hfac_r : (Nat.choose S0.card (nr r) : ℝ) *
          ((Nat.factorial (nr r) : ℝ) * (Nat.factorial (S0.card - nr r) : ℝ)) =
          (Nat.factorial S0.card : ℝ) := by
        rw [← mul_assoc]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hnr_le_S0
      have hf1 : (Nat.factorial (nr r) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      have hf2 : (Nat.factorial (S0.card - nr r) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      have hc_ne : (Nat.choose S0.card (nr r) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hnr_le_S0).ne'
      have hfs_ne : (Nat.factorial S0.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      field_simp [hf1, hf2, hc_ne, hfs_ne]
      linarith
    have hshift : ∏ i ∈ Finset.Ico 1 (r + 1), pStep i = ∏ j ∈ Finset.range r, pStep (j + 1) := by
      refine Finset.prod_bij (fun i _ => i - 1)
        (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hi; omega))
        (fun i₁ h1 i₂ h2 heq => by have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)
        (fun j hj => by
          have hjr : j < r := Finset.mem_range.mp hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun i hi => by have := (Finset.mem_Ico.mp hi).1; congr 1; omega)
    have hprod_le : ∏ i ∈ Finset.Ico 1 (r + 1), pStep i ≤
        (2 : ℝ) ^ (6 * K) / (Nat.choose S0.card (nr r) : ℝ) := by
      rw [hshift, Finset.prod_congr rfl hp_factor, Finset.prod_mul_distrib, hprod_telesc]
      have hinv_nn : (0 : ℝ) ≤ 1 / (Nat.choose S0.card (nr r) : ℝ) := by positivity
      calc
        (1 / (Nat.choose S0.card (nr r) : ℝ)) *
            ∏ i ∈ Finset.range r, ((nr i : ℝ) / ((nr i : ℝ) - (nr r : ℝ)))
            ≤ (1 / (Nat.choose S0.card (nr r) : ℝ)) * (2 : ℝ) ^ (6 * K) :=
              mul_le_mul_of_nonneg_left hdenom_res.2 hinv_nn
        _ = (2 : ℝ) ^ (6 * K) / (Nat.choose S0.card (nr r) : ℝ) := by ring
    rw [heq_filter, div_le_iff₀ hperm_pos]
    exact hcnt_r.trans (mul_le_mul_of_nonneg_right hprod_le hperm_pos.le)

/-- Helper: if a probability distribution `cy : α → ℝ` has `∀ y, cy y ≤ pMax` (with `0 < pMax`),
then `entropy cy ≥ -Real.log pMax`. -/
theorem entropy_ge_neg_log_of_le {α : Type} [Fintype α] {cy : α → ℝ} (hcy : IsDist cy)
    {pMax : ℝ} (_hp : 0 < pMax) (hbd : ∀ y, cy y ≤ pMax) :
    -Real.log pMax ≤ entropy cy := by
  have hterm : ∀ y : α, cy y * (-Real.log pMax) ≤ Real.negMulLog (cy y) := by
    intro y
    rcases (hcy.nonneg y).eq_or_lt with hz | hpos
    · simp [← hz, Real.negMulLog]
    · unfold Real.negMulLog
      have hlog : Real.log (cy y) ≤ Real.log pMax := Real.log_le_log hpos (hbd y)
      nlinarith
  calc
    -Real.log pMax = (∑ y : α, cy y) * (-Real.log pMax) := by rw [hcy.sum_eq_one, one_mul]
    _ = ∑ y : α, cy y * (-Real.log pMax) := Finset.sum_mul _ _ _
    _ ≤ ∑ y : α, Real.negMulLog (cy y) := Finset.sum_le_sum fun y _ => hterm y

/-- **KNPW17 Lemma 4 (`lemma:mutual-entropy-bound`, Mutual Information Bound `I(X; S_r) ≤ 6K`):**
Let `X` be uniform over `Fin numCoins` (`0 < numCoins`), and for each seed `x`, let `S_r(x, perm)` be
generated by `encTrace (query x) perm nr S0 r` with uniform random permutation `perm`.
Whenever `3 ≤ K`, `4 * K * 2^(r / K) ≤ S0.card`, the joint distribution of `(X, S_r)` has uniform
marginal on `X` and mutual information `I_nat(X; S_r) ≤ (6 * K : ℝ) * Real.log 2`. -/
theorem knpw17_lemma4_mutual_info_le_6K {n numCoins K r : Nat}
    [hne_coins : Nonempty (Fin numCoins)] (hK : 3 ≤ K)
    (queryOn : Fin numCoins → Finset (Fin n) → Fin n)
    (S0 : Finset (Fin n)) (hS0_pos : 0 < S0.card)
    (hm_bd : 4 * (K : ℝ) * (2 : ℝ) ^ ((r : ℝ) / (K : ℝ)) ≤ (S0.card : ℝ)) :
    let nr : Nat → Nat := fun i => Nat.floor ((S0.card : ℝ) * (2 : ℝ) ^ (-(i : ℝ) / (K : ℝ)))
    let SubT := {T : Finset (Fin n) // T ⊆ S0 ∧ T.card = nr r}
    let pXS : Fin numCoins × SubT → ℝ := fun xT =>
      ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
          (encTrace (queryOn xT.1) perm nr S0 r).1 = xT.2.1).card : ℝ) /
        ((numCoins : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ))
    let pSX : SubT × Fin numCoins → ℝ := fun Tx => pXS (Tx.2, Tx.1)
    IsDist pXS ∧
      pairMargA pXS = @unifDist (Fin numCoins) _ ∧
      entropy (pairMargB pSX) - condEntropyPair pSX ≤ ((6 * K : Nat) : ℝ) * Real.log 2 := by
  classical
  have hcoins : 0 < numCoins := by simpa using Fintype.card_pos (α := Fin numCoins)
  intro nr SubT pXS pSX
  have hcoins_pos : (0 : ℝ) < (numCoins : ℝ) := Nat.cast_pos.mpr hcoins
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hSubT_card : Fintype.card SubT = Nat.choose S0.card (nr r) := by
    rw [Fintype.card_subtype]
    have heq : (Finset.univ.filter fun T : Finset (Fin n) => T ⊆ S0 ∧ T.card = nr r) =
        S0.powersetCard (nr r) := by ext T; simp [Finset.mem_powersetCard]
    rw [heq, Finset.card_powersetCard]
  have hnr0 : nr 0 = S0.card := by simp [nr]
  have hstep : ∀ j < r, nr (j + 1) + 2 ≤ nr j := fun j hj => knpw17_nr_step_gap hK hS0_pos hm_bd hj
  have hnr_le_S0 : nr r ≤ S0.card := by
    suffices h : ∀ k ≤ r, nr k ≤ S0.card from h r le_rfl
    intro k hk
    induction k with
    | zero => simp [nr]
    | succ t ih => have := hstep t (by omega); have := ih (by omega); omega
  have hSubT_pos : 0 < Fintype.card SubT := by rw [hSubT_card]; exact Nat.choose_pos hnr_le_S0
  have : Nonempty SubT := Fintype.card_pos_iff.mp hSubT_pos
  have hrow_sum : ∀ x : Fin numCoins, ∑ T : SubT, pXS (x, T) = (1 : ℝ) / (numCoins : ℝ) := by
    intro x
    have hsum_nat :
        ∑ T : SubT, (Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
          (encTrace (queryOn x) perm nr S0 r).1 = T.1).card = Fintype.card (Equiv.Perm (Fin n)) := by
      have hpart := card_filter_eq_sum_fibers (Finset.univ : Finset (Equiv.Perm (Fin n)))
        (fun _ => True) (fun perm => (⟨(encTrace (queryOn x) perm nr S0 r).1,
          (encTrace_invariants (queryOn x) perm nr S0 hnr0 hstep r le_rfl).1,
          (encTrace_invariants (queryOn x) perm nr S0 hnr0 hstep r le_rfl).2.2.2.1⟩ : SubT))
        Finset.univ (fun _ _ _ => Finset.mem_univ _)
      simp only [Finset.filter_true, Finset.card_univ, true_and] at hpart
      rw [hpart]
      refine Finset.sum_congr rfl fun T _ => ?_
      congr 1; ext perm; simp [Subtype.ext_iff]
    have hsum_r : ∑ T : SubT, ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
          (encTrace (queryOn x) perm nr S0 r).1 = T.1).card : ℝ) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by exact_mod_cast hsum_nat
    dsimp only [pXS]; rw [← Finset.sum_div, hsum_r]; field_simp [hcoins_pos.ne', hperm_pos.ne']
  have hpXS : IsDist pXS := by
    refine ⟨fun xT => by dsimp [pXS]; positivity, ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [hrow_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hcoins_pos.ne']
  have hmargA : pairMargA pXS = @unifDist (Fin numCoins) _ := by
    funext x; unfold pairMargA unifDist; rw [hrow_sum x]; simp
  have hpSX : IsDist pSX := by
    refine ⟨fun Tx => hpXS.nonneg (Tx.2, Tx.1), ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [pSX]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hpXS.sum_eq_one
  have hper_x : ∀ x : Fin numCoins,
      Real.log (Nat.choose S0.card (nr r) : ℝ) - ((6 * K : Nat) : ℝ) * Real.log 2 ≤
        entropy (condPairB pXS x) := by
    intro x
    have hcond_cy : IsDist (condPairB pXS x) := isDist_condPairB hpXS x
    have hma_pos : pairMargA pXS x = (1 : ℝ) / (numCoins : ℝ) := hrow_sum x
    have hcy_bd : ∀ T : SubT,
        condPairB pXS x T ≤ (2 : ℝ) ^ (6 * K) / (Nat.choose S0.card (nr r) : ℝ) := by
      intro T
      have heq : condPairB pXS x T =
          ((Finset.univ.filter fun perm : Equiv.Perm (Fin n) =>
              (encTrace (queryOn x) perm nr S0 r).1 = T.1).card : ℝ) /
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
        unfold condPairB; rw [hma_pos]
        simp only [show (1 : ℝ) / (numCoins : ℝ) ≠ 0 by positivity, ↓reduceIte]
        dsimp only [pXS]; field_simp [hcoins_pos.ne', hperm_pos.ne']
      rw [heq]
      exact knpw17_eq6_fiber_prob_bound (queryOn x) S0 T.1 hK hS0_pos hm_bd T.2.1 T.2.2
    have hmax_pos : (0 : ℝ) < (2 : ℝ) ^ (6 * K) / (Nat.choose S0.card (nr r) : ℝ) := by
      have hc : 0 < Nat.choose S0.card (nr r) := Nat.choose_pos hnr_le_S0; positivity
    have hge := entropy_ge_neg_log_of_le hcond_cy hmax_pos hcy_bd
    have hlog_eq : -Real.log ((2 : ℝ) ^ (6 * K) / (Nat.choose S0.card (nr r) : ℝ)) =
        Real.log (Nat.choose S0.card (nr r) : ℝ) - ((6 * K : Nat) : ℝ) * Real.log 2 := by
      have hc : (Nat.choose S0.card (nr r) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hnr_le_S0).ne'
      rw [Real.log_div (pow_ne_zero _ (by norm_num)) hc, Real.log_pow]; ring
    linarith
  have hcond_ge :
      Real.log (Nat.choose S0.card (nr r) : ℝ) - ((6 * K : Nat) : ℝ) * Real.log 2 ≤
        condEntropyPair pXS := by
    unfold condEntropyPair
    have hsum_ma : ∑ x : Fin numCoins, pairMargA pXS x = 1 := (isDist_pairMargA hpXS).sum_eq_one
    calc
      Real.log (Nat.choose S0.card (nr r) : ℝ) - ((6 * K : Nat) : ℝ) * Real.log 2
          = (∑ x : Fin numCoins, pairMargA pXS x) *
              (Real.log (Nat.choose S0.card (nr r) : ℝ) - ((6 * K : Nat) : ℝ) * Real.log 2) := by
            rw [hsum_ma, one_mul]
      _ = ∑ x : Fin numCoins, pairMargA pXS x *
            (Real.log (Nat.choose S0.card (nr r) : ℝ) - ((6 * K : Nat) : ℝ) * Real.log 2) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ x : Fin numCoins, pairMargA pXS x * entropy (condPairB pXS x) :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hper_x x) ((isDist_pairMargA hpXS).nonneg x)
  have hentS_le : entropy (pairMargB pXS) ≤ Real.log (Nat.choose S0.card (nr r) : ℝ) := by
    have h1 := entropy_le_log_card (isDist_pairMargB hpXS)
    rwa [hSubT_card] at h1
  have hchain_XS := entropy_pair_eq_add_cond hpXS
  have hchain_SX := entropy_pair_eq_add_cond hpSX
  have hent_joint : entropy pSX = entropy pXS := by
    unfold entropy
    calc
      ∑ Tx : SubT × Fin numCoins, Real.negMulLog (pSX Tx)
          = ∑ T : SubT, ∑ x : Fin numCoins, Real.negMulLog (pXS (x, T)) := by
            rw [Fintype.sum_prod_type]
      _ = ∑ x : Fin numCoins, ∑ T : SubT, Real.negMulLog (pXS (x, T)) := Finset.sum_comm
      _ = ∑ xT : Fin numCoins × SubT, Real.negMulLog (pXS xT) :=
          (Fintype.sum_prod_type fun xT : Fin numCoins × SubT => Real.negMulLog (pXS xT)).symm
  have hm1 : pairMargA pXS = pairMargB pSX := by funext x; rfl
  have hm2 : pairMargA pSX = pairMargB pXS := by funext T; rfl
  rw [hm1] at hchain_XS
  rw [hm2] at hchain_SX
  refine ⟨hpXS, hmargA, by linarith⟩

end PNP.KNPW17OneWayUnivRelLBCore
