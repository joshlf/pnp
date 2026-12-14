/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AWY18GroupRangeCellProbeLBCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Group Range Lower Bound (`Theorem 1.2`), Monoid Separation (`Theorem 1.5`), & Matrix Reductions (`Appendix A`)

Self-contained Lean 4 formalization completing the remaining main theorems of Josh Alman,
Joshua R. Wang, and Huacheng Yu, *Cell-Probe Lower Bounds from Online Communication Complexity*
(*STOC 2018*, pp. 1003-1012; ECCC `TR17-066`):

## Contents
1. **One-Way Online Lower Bound (`Lemma 5.5`), Subproblem Bound (`Lemma 5.2`), & Group Range
   Exponential-Decay Lower Bound (`Theorem 1.2` / `TR17-066 Thm 1.1`):**
   - Weighted and unweighted finite Jensen inequality for `Real.sqrt`.
   - `Lemma 5.5` (`awy18_lem55_oneway_online_lb`) combining discrete Shannon entropy eqs. `(2)-(13)`
     with the `[AWY18-E4]` prefix-pruned Hoeffding-Azuma bound.
   - `Lemma 5.2` (`awy18_lem52_group_range_subproblem_lb`) connecting bit-reversal `IA`/`IB`
     subproblems to `Lemma 5.4` + `Lemma 5.5`.
   - `Theorem 1.2` for both deterministic (`awy18_thm12_group_range_cell_probe_lb`) and randomized
     (`awy18_thm12_rand_group_range_cell_probe_lb`) dynamic cell-probe data structures.
2. **Groups vs. Monoids Separation (`Theorem 1.5` / `TR17-066 Thm 1.4`):**
   - Non-group zero-singleton-star monoid `AWYMonoid m` and explicit `B`-ary segment-tree
     `CellProbeDS` solving Monoid Range with zero error in `<= 4 * (h + 1)` cell probes per
     operation (`O(log n / log log n)` for `B = floor(log_2 n)`).
3. **Matrix Range (`Lemma A.1`), Matrix Product (`Lemma A.2`, `Corollary 1.4`), & Upper-Triangular
   Matrix Product (`Lemma A.3`, `Corollary A.4`) with `[AWY18-E5]` Repairs:**
   - LDU injectivity cardinality bound `|GL(d, ZMod p)| >= (p - 1)^d * p^(d * (d - 1))`
     (`Lemma A.1`).
   - Concrete `F_5` counterexamples to the paper's transposed `(i', j')` order in `Lemma A.2` and
     singular `det = 0` / `A_{1,1}`-contaminated gadget in `Lemma A.3` (`[AWY18-E5]`).
   - Verified nonsingular repaired reductions (`n + 2` sentinel padding, `(d + 1) x (d + 1)` in
     `GL(d + 1, ZMod p)` and `(d + 2) x (d + 2)` in `GL_up(d + 2, ZMod p)`), plus `Corollary 1.4`
     and `Corollary A.4`.
-/

open scoped BigOperators
open Finset

namespace PNP.AWY18MatrixProductAndMonoidSep

open PNP.AWY18OnlineCommProtocolCore
open PNP.AWY18GroupRangeCellProbeLBCore

/-! ## Section 1: `Lemma 5.5`, `Lemma 5.2`, & `Theorem 1.2` (Group Range Cell-Probe Lower Bound) -/

section GroupRangeLowerBound

/-- **Weighted Finite Jensen Inequality for `Real.sqrt`:**
For any weights `w : iota -> [0, infty)` summing to `1` over `s` and `f : iota -> [0, infty)`,
`sum w_i * sqrt(f_i) <= sqrt(sum w_i * f_i)`. -/
theorem weighted_sqrt_le_sqrt_weighted {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hwsum : ∑ i ∈ s, w i = 1) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, w i * Real.sqrt (f i) ≤ Real.sqrt (∑ i ∈ s, w i * f i) := by
  set μ := ∑ i ∈ s, w i * Real.sqrt (f i)
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hμ_nn]
  refine Real.sqrt_le_sqrt ?_
  have hvar : 0 ≤ ∑ i ∈ s, w i * (Real.sqrt (f i) - μ) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hexp : ∑ i ∈ s, w i * (Real.sqrt (f i) - μ) ^ 2 = (∑ i ∈ s, w i * f i) - μ ^ 2 := by
    have hpt : ∀ i ∈ s, w i * (Real.sqrt (f i) - μ) ^ 2 =
        w i * f i - 2 * μ * (w i * Real.sqrt (f i)) + μ ^ 2 * w i := fun i hi => by
      rw [sub_sq, Real.sq_sqrt (hf i hi)]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hwsum]
    dsimp only [μ]; ring
  linarith

/-- Uniform-average specialization of `weighted_sqrt_le_sqrt_weighted`. -/
theorem avg_sqrt_le_sqrt_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, Real.sqrt (f i)) / (s.card : ℝ) ≤ Real.sqrt ((∑ i ∈ s, f i) / (s.card : ℝ)) := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hw := weighted_sqrt_le_sqrt_weighted s (fun _ => 1 / (s.card : ℝ)) f
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hc.ne']) hf
  have hL : ∑ i ∈ s, (1 / (s.card : ℝ)) * Real.sqrt (f i) = (∑ i ∈ s, Real.sqrt (f i)) / (s.card : ℝ) := by
    rw [← Finset.mul_sum]; ring
  have hR : ∑ i ∈ s, (1 / (s.card : ℝ)) * f i = (∑ i ∈ s, f i) / (s.card : ℝ) := by
    rw [← Finset.mul_sum]; ring
  rwa [hL, hR] at hw

/-- For any Boolean variable `B : Omega -> Bool` on nonempty `E`,
`discEntropy E B = binEntropy (empProb E (B = true))`. -/
theorem discEntropy_bool_eq_binEntropy {Ω : Type*} [DecidableEq Ω] (E : Finset Ω) (hE : E.Nonempty)
    (B : Ω → Bool) :
    discEntropy E B = binEntropy (empProb E fun ω => B ω = true) := by
  unfold discEntropy binEntropy
  rw [Fintype.sum_bool]
  have hcomp : empProb E (fun ω => B ω = false) = 1 - empProb E (fun ω => B ω = true) := by
    unfold empProb
    have hdisj : Disjoint (E.filter fun ω => B ω = true) (E.filter fun ω => B ω = false) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
    have hunion : (E.filter fun ω => B ω = true) ∪ (E.filter fun ω => B ω = false) = E := by
      ext ω; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; cases hb : B ω
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl ⟨h, rfl⟩
    have hcard : ((E.filter fun ω => B ω = true).card : ℝ) +
        ((E.filter fun ω => B ω = false).card : ℝ) = (E.card : ℝ) := by
      exact_mod_cast (Finset.card_union_of_disjoint hdisj ▸ congrArg Finset.card hunion)
    have hEpos : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
    field_simp [hEpos.ne']; linarith
  rw [hcomp]

/-- Finite encoding of a Boolean list of length `<= budget` as a sigma type. -/
abbrev BoundedBits (budget : ℕ) := Σ l : Fin (budget + 1), Fin l.1 → Bool

/-- Encode a Boolean list of length `<= budget` into `BoundedBits budget`. -/
def toBoundedBits {budget : ℕ} (L : List Bool) (hL : L.length ≤ budget) : BoundedBits budget :=
  ⟨⟨L.length, Nat.lt_succ_of_le hL⟩, fun j => L[j.1]⟩
/-- Decode an element of `BoundedBits budget` back to a Boolean list. -/
def ofBoundedBits {budget : ℕ} (b : BoundedBits budget) : List Bool := List.ofFn b.2
/-- Decoding `toBoundedBits L hL` recovers the original Boolean list `L`. -/
theorem ofBoundedBits_toBoundedBits {budget : ℕ} (L : List Bool) (hL : L.length ≤ budget) :
    ofBoundedBits (toBoundedBits L hL) = L := by simp [ofBoundedBits, toBoundedBits]
/-- Upper bound `|BoundedBits budget| <= 2 ^ (budget + 1)`. -/
theorem card_boundedBits_le (budget : ℕ) : Fintype.card (BoundedBits budget) ≤ 2 ^ (budget + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h : ∀ n : ℕ, ∑ l : Fin n, 2 ^ l.1 ≤ 2 ^ n := fun n => by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [pow_succ]; omega
  exact h (budget + 1)

private theorem lem55_step2_entropy_avg_lb
    {G : Type} [Group G] [Fintype G] [DecidableEq G] [Nonempty G]
    {k stride offset s budget : ℕ} [NeZero k] [NeZero stride] [NeZero s]
    (hk : 2 ≤ k) (hoff : offset < stride) (hs : 1 ≤ s)
    (enc : G → (Fin s → Bool)) (henc : Function.Injective enc)
    (bg : Fin k → Fin (k * stride) → G)
    (P : OneWayOnlineProto k (Fin k → G) (Fin (k * stride) × Fin s) budget)
    {ε ε_v C_w : ℝ} (hε : 0 ≤ ε)
    (hconcise : (s : ℝ) ≤ (1 + ε) * (Real.log (Fintype.card G : ℝ) / Real.log 2))
    (hs_lb : 1 / (s : ℝ) ≤ ε) (hk_lb : 1 / (k : ℝ) ≤ ε)
    (hbud : ((budget + 1 : ℕ) : ℝ) / ((k * s : ℕ) : ℝ) ≤ C_w * ε_v + 2 * ε)
    (i : Fin k)
    (Ei : Finset ((Fin k → G) × (Fin i.1 → Fin (k * stride) × Fin s))) (hEi_ne : Ei.Nonempty)
    (hprob_lb : (2 : ℝ) ^ (-(2 * (k : ℝ))) ≤
      (Ei.card : ℝ) / ((Fintype.card (Fin k → G) : ℝ) *
        (Fintype.card (Fin i.1 → Fin (k * stride) × Fin s) : ℝ))) :
    let Y := Fin (k * stride) × Fin s
    let f : (Fin k → G) → Y → Bool := fun X q =>
      enc (prefixProd (patchSpaced offset (bg i) X) (q.1.1 + 1) q.1.isLt) q.2
    let Z : (Fin k → G) × (Fin i.1 → Y) → (Fin i.1 → Y) × BoundedBits budget := fun xy =>
      (xy.2, toBoundedBits (P.trans i xy.1 xy.2) (P.trans_len_le i xy.1 xy.2))
    1 - (∑ q : Y, condEntropy Ei (fun xy => f xy.1 q) Z) / (Fintype.card Y : ℝ) ≤
      6 * ε + C_w * ε_v := by
  classical
  dsimp only
  let Y := Fin (k * stride) × Fin s
  let f : (Fin k → G) → Y → Bool := fun X q =>
    enc (prefixProd (patchSpaced offset (bg i) X) (q.1.1 + 1) q.1.isLt) q.2
  let Z : (Fin k → G) × (Fin i.1 → Y) → (Fin i.1 → Y) × BoundedBits budget := fun xy =>
    (xy.2, toBoundedBits (P.trans i xy.1 xy.2) (P.trans_len_le i xy.1 xy.2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs_pos : (0 : ℝ) < s := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hstr_pos : 0 < stride := by omega
  have hstrR_pos : (0 : ℝ) < stride := by positivity
  have hG_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have heq6 : ∀ l : Fin (k * stride),
      condEntropy Ei (fun xy => prefixProd (patchSpaced offset (bg i) xy.1) (l.1 + 1) l.isLt) Z ≤
      ∑ b : Fin s, condEntropy Ei (fun xy => f xy.1 (l, b)) Z := fun l => by
    have hdet := condEntropy_le_of_det Ei
      (fun xy => prefixProd (patchSpaced offset (bg i) xy.1) (l.1 + 1) l.isLt)
      (fun xy b => f xy.1 (l, b)) Z fun _ _ _ _ _ heq => henc heq
    exact le_trans hdet (condEntropy_fin_tuple_le Ei Z s (fun b xy => f xy.1 (l, b)))
  have heq78 : ∀ o : Fin stride,
      condEntropy Ei Prod.fst Z - (s : ℝ) ≤
      ∑ q : Fin k, condEntropy Ei (fun xy => spacedPrefixProds offset (bg i) xy.1 o q) Z := fun o => by
    have hrec : condEntropy Ei Prod.fst Z ≤
        condEntropy Ei (fun xy => (spacedPrefixProds offset (bg i) xy.1 o, xy.1 ⟨k - 1, by omega⟩)) Z :=
      condEntropy_le_of_det Ei Prod.fst _ Z fun _ _ _ _ _ heq =>
        patchSpaced_recover_injective (by omega) hoff (bg i) o (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
    have hpair := condEntropy_pair_le Ei (fun xy => spacedPrefixProds offset (bg i) xy.1 o)
      (fun xy => xy.1 ⟨k - 1, by omega⟩) Z
    have hlast : condEntropy Ei (fun xy => xy.1 ⟨k - 1, by omega⟩) Z ≤ (s : ℝ) := by
      have h1 := condEntropy_le_log2_card Ei hEi_ne (fun xy => xy.1 ⟨k - 1, by omega⟩) Z
      have hcardG : (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ s := by
        have hle := Fintype.card_le_of_injective enc henc
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
        exact_mod_cast hle
      have hlogG : Real.log (Fintype.card G : ℝ) / Real.log 2 ≤ (s : ℝ) := by
        rw [div_le_iff₀ hlog2]
        have h2 := Real.log_le_log (by positivity) hcardG
        rw [Real.log_pow] at h2; exact h2
      linarith
    have htuple := condEntropy_fin_tuple_le Ei Z k (fun q xy => spacedPrefixProds offset (bg i) xy.1 o q)
    linarith
  have hsum_ent : ((stride : ℝ)) * (condEntropy Ei Prod.fst Z - (s : ℝ)) ≤
      ∑ q : Y, condEntropy Ei (fun xy => f xy.1 q) Z := by
    rw [Fintype.sum_prod_type]
    have h6 : ∑ l : Fin (k * stride), condEntropy Ei
          (fun xy => prefixProd (patchSpaced offset (bg i) xy.1) (l.1 + 1) l.isLt) Z ≤
        ∑ l : Fin (k * stride), ∑ b : Fin s, condEntropy Ei (fun xy => f xy.1 (l, b)) Z :=
      Finset.sum_le_sum fun l _ => heq6 l
    let eL : Fin stride × Fin k ≃ Fin (k * stride) :=
      { toFun := fun p => ⟨p.2.1 * stride + p.1.1, by
          have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith⟩
        invFun := fun l => (⟨l.1 % stride, Nat.mod_lt _ hstr_pos⟩,
          ⟨l.1 / stride, (Nat.div_lt_iff_lt_mul hstr_pos).mpr l.isLt⟩)
        left_inv := fun p => Prod.ext (Fin.ext (by
            dsimp only; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.isLt]))
          (Fin.ext (by dsimp only; rw [mul_comm, Nat.mul_add_div hstr_pos, Nat.div_eq_of_lt p.1.isLt, add_zero]))
        right_inv := fun l => Fin.ext (by dsimp only; rw [mul_comm, Nat.div_add_mod]) }
    have hreidx : ∑ l : Fin (k * stride), condEntropy Ei
          (fun xy => prefixProd (patchSpaced offset (bg i) xy.1) (l.1 + 1) l.isLt) Z =
        ∑ o : Fin stride, ∑ q : Fin k,
          condEntropy Ei (fun xy => spacedPrefixProds offset (bg i) xy.1 o q) Z := by
      rw [← Fintype.sum_prod_type (f := fun p : Fin stride × Fin k =>
        condEntropy Ei (fun xy => spacedPrefixProds offset (bg i) xy.1 p.1 p.2) Z)]
      exact (Fintype.sum_equiv eL _ _ fun _ => rfl).symm
    have h78 : (stride : ℝ) * (condEntropy Ei Prod.fst Z - (s : ℝ)) ≤
        ∑ o : Fin stride, ∑ q : Fin k,
          condEntropy Ei (fun xy => spacedPrefixProds offset (bg i) xy.1 o q) Z := by
      calc (stride : ℝ) * (condEntropy Ei Prod.fst Z - (s : ℝ))
          = ∑ _o : Fin stride, (condEntropy Ei Prod.fst Z - (s : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun o _ => heq78 o
    linarith
  have h10 : condEntropy Ei Prod.fst Prod.snd - ((budget + 1 : ℕ) : ℝ) ≤ condEntropy Ei Prod.fst Z := by
    have hsub := condEntropy_chain_sub Ei Prod.fst
      (fun xy : (Fin k → G) × (Fin i.1 → Y) =>
        toBoundedBits (P.trans i xy.1 xy.2) (P.trans_len_le i xy.1 xy.2))
      Prod.snd
    have hM_le : condEntropy Ei
        (fun xy : (Fin k → G) × (Fin i.1 → Y) =>
          toBoundedBits (P.trans i xy.1 xy.2) (P.trans_len_le i xy.1 xy.2))
        Prod.snd ≤ ((budget + 1 : ℕ) : ℝ) := by
      have h1 := condEntropy_le_log2_card Ei hEi_ne
        (fun xy : (Fin k → G) × (Fin i.1 → Y) =>
          toBoundedBits (P.trans i xy.1 xy.2) (P.trans_len_le i xy.1 xy.2))
        Prod.snd
      have hM_pos : 0 < Fintype.card (BoundedBits budget) :=
        Fintype.card_pos_iff.mpr ⟨⟨⟨0, Nat.zero_lt_succ _⟩, fun j => Fin.elim0 j⟩⟩
      have hcardM : (Fintype.card (BoundedBits budget) : ℝ) ≤ (2 : ℝ) ^ (budget + 1) := by
        exact_mod_cast card_boundedBits_le budget
      have hlogM : Real.log (Fintype.card (BoundedBits budget) : ℝ) / Real.log 2 ≤ ((budget + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hlog2]
        have h2 := Real.log_le_log (by exact_mod_cast hM_pos) hcardM
        rw [Real.log_pow] at h2; exact h2
      linarith
    linarith
  have h12 : (k : ℝ) * (Real.log (Fintype.card G : ℝ) / Real.log 2) - 2 * (k : ℝ) ≤
      condEntropy Ei Prod.fst Prod.snd := by
    have hge := condEntropy_unif_event_ge Ei hEi_ne
    have hEi_div : ((Fintype.card (Fin k → G) : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ)))) ≤
        (Ei.card : ℝ) / (Fintype.card (Fin i.1 → Y) : ℝ) := by
      have h1 : (0 : ℝ) < Fintype.card (Fin k → G) := by positivity
      have h2 : (0 : ℝ) < Fintype.card (Fin i.1 → Y) := by positivity
      rw [le_div_iff₀ h2]
      have hm := (le_div_iff₀ (mul_pos h1 h2)).mp hprob_lb
      linarith
    have hlog_lb : Real.log ((Fintype.card (Fin k → G) : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ)))) ≤
        Real.log ((Ei.card : ℝ) / (Fintype.card (Fin i.1 → Y) : ℝ)) :=
      Real.log_le_log (mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)) hEi_div
    have hlog_lhs : Real.log ((Fintype.card (Fin k → G) : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ)))) / Real.log 2 =
        (k : ℝ) * (Real.log (Fintype.card G : ℝ) / Real.log 2) - 2 * (k : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
      field_simp [hlog2.ne']; ring
    have hdiv_log := div_le_div_of_nonneg_right hlog_lb hlog2.le
    rw [hlog_lhs] at hdiv_log
    linarith
  have hYcard : (Fintype.card Y : ℝ) = (stride : ℝ) * ((k * s : ℕ) : ℝ) := by
    dsimp only [Y]; rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  have hks_pos : (0 : ℝ) < ((k * s : ℕ) : ℝ) := by positivity
  have havg_lb : (condEntropy Ei Prod.fst Z - (s : ℝ)) / ((k * s : ℕ) : ℝ) ≤
      (∑ q : Y, condEntropy Ei (fun xy => f xy.1 q) Z) / (Fintype.card Y : ℝ) := by
    rw [hYcard, ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀' hstrR_pos).mpr hsum_ent) hks_pos.le
  have hcomb : (Real.log (Fintype.card G : ℝ) / Real.log 2) / (s : ℝ) - 2 / (s : ℝ) -
      ((budget + 1 : ℕ) : ℝ) / ((k * s : ℕ) : ℝ) - 1 / (k : ℝ) ≤
      (condEntropy Ei Prod.fst Z - (s : ℝ)) / ((k * s : ℕ) : ℝ) := by
    have hnum : (k : ℝ) * (Real.log (Fintype.card G : ℝ) / Real.log 2) - 2 * (k : ℝ) -
        ((budget + 1 : ℕ) : ℝ) - (s : ℝ) ≤ condEntropy Ei Prod.fst Z - (s : ℝ) := by linarith
    have hd := div_le_div_of_nonneg_right hnum hks_pos.le
    have hrew : ((k : ℝ) * (Real.log (Fintype.card G : ℝ) / Real.log 2) - 2 * (k : ℝ) -
        ((budget + 1 : ℕ) : ℝ) - (s : ℝ)) / ((k * s : ℕ) : ℝ) =
        (Real.log (Fintype.card G : ℝ) / Real.log 2) / (s : ℝ) - 2 / (s : ℝ) -
          ((budget + 1 : ℕ) : ℝ) / ((k * s : ℕ) : ℝ) - 1 / (k : ℝ) := by
      push_cast; field_simp [hk_pos.ne', hs_pos.ne']
    linarith
  have hconc : 1 - (Real.log (Fintype.card G : ℝ) / Real.log 2) / (s : ℝ) ≤ ε := by
    have hlogG_le : Real.log (Fintype.card G : ℝ) / Real.log 2 ≤ (s : ℝ) := by
      rw [div_le_iff₀ hlog2]
      have hle := Fintype.card_le_of_injective enc henc
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
      have h2 := Real.log_le_log (by positivity) (by exact_mod_cast hle : (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ s)
      rw [Real.log_pow] at h2; exact h2
    have hdiff : (1 - ε) * (s : ℝ) ≤ Real.log (Fintype.card G : ℝ) / Real.log 2 := by
      have : (s : ℝ) - Real.log (Fintype.card G : ℝ) / Real.log 2 ≤ ε * (s : ℝ) := by nlinarith
      linarith
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hs_pos]
    exact hdiff
  have h2s : 2 / (s : ℝ) = 2 * (1 / (s : ℝ)) := by ring
  linarith

/-- **`Lemma 5.5` (One-Way Online Communication Lower Bound for Spaced Group Range, `[AWY18-E4]`):**
Let `G` be a finite group with injective `s`-bit encoding `enc : G -> (Fin s -> Bool)` (`1 <= s`),
`2 <= k`, `offset < stride`, and `n = k * stride`. Let `bg : Fin k -> Fin n -> G` be any sequence
of fixed background arrays (stage `i` queries
`f_i(X, (l, b)) = enc (prefixProd (patchSpaced offset (bg i) X) (l + 1)) b`).
For ANY deterministic `k`-stage one-way online protocol `P` with Alice transcript budget `budget` bits,
if `s <= (1 + eps) * log_2 |G|`, `1 / s <= eps`, `1 / k <= eps`, and
`(budget + 1) / (k * s) <= C_w * eps_v + 2 * eps`, then letting `mu = 1 / 2 + sqrt (6 * eps + C_w * eps_v)`,
for every `u >= 0`:
`unifProb (sum_i C_i >= (mu + u + 1 / sqrt k) * k) <= exp (-u ^ 2 * k)`. -/
theorem awy18_lem55_oneway_online_lb
    {G : Type} [Group G] [Fintype G] [DecidableEq G] [Nonempty G]
    {k stride offset s budget : ℕ} [NeZero k] [NeZero stride] [NeZero s]
    (hk : 2 ≤ k) (hoff : offset < stride) (hs : 1 ≤ s)
    (enc : G → (Fin s → Bool)) (henc : Function.Injective enc)
    (bg : Fin k → Fin (k * stride) → G)
    (P : OneWayOnlineProto k (Fin k → G) (Fin (k * stride) × Fin s) budget)
    {ε ε_v C_w u : ℝ} (hε : 0 ≤ ε) (_hεv : 0 ≤ ε_v) (_hCw : 0 ≤ C_w) (hu : 0 ≤ u)
    (hconcise : (s : ℝ) ≤ (1 + ε) * (Real.log (Fintype.card G : ℝ) / Real.log 2))
    (hs_lb : 1 / (s : ℝ) ≤ ε) (hk_lb : 1 / (k : ℝ) ≤ ε)
    (hbud : ((budget + 1 : ℕ) : ℝ) / ((k * s : ℕ) : ℝ) ≤ C_w * ε_v + 2 * ε) :
    let Y := Fin (k * stride) × Fin s
    let f : Fin k → (Fin k → G) → Y → Bool := fun i X q =>
      enc (prefixProd (patchSpaced offset (bg i) X) (q.1.1 + 1) q.1.isLt) q.2
    let C : Fin k → ((Fin k → G) × (Fin k → Y)) → Bool := fun i ω =>
      decide (P.bobOut i (fun t => ω.2 ⟨t.1, by omega⟩)
        (P.trans i ω.1 (fun t => ω.2 ⟨t.1, by omega⟩)) (ω.2 i) = f i ω.1 (ω.2 i))
    let μ : ℝ := 1 / 2 + Real.sqrt (6 * ε + C_w * ε_v)
    unifProb (fun ω : (Fin k → G) × (Fin k → Y) =>
      (μ + u + 1 / Real.sqrt (k : ℝ)) * (k : ℝ) ≤
        ((Finset.univ.filter fun i : Fin k => C i ω = true).card : ℝ)) ≤
      Real.exp (-(u ^ 2 * (k : ℝ))) := by
  classical
  dsimp only
  let Y := Fin (k * stride) × Fin s
  let f : Fin k → (Fin k → G) → Y → Bool := fun i X q =>
    enc (prefixProd (patchSpaced offset (bg i) X) (q.1.1 + 1) q.1.isLt) q.2
  let C : Fin k → ((Fin k → G) × (Fin k → Y)) → Bool := fun i ω =>
    decide (P.bobOut i (fun t => ω.2 ⟨t.1, by omega⟩)
      (P.trans i ω.1 (fun t => ω.2 ⟨t.1, by omega⟩)) (ω.2 i) = f i ω.1 (ω.2 i))
  let μ : ℝ := 1 / 2 + Real.sqrt (6 * ε + C_w * ε_v)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hs_pos : (0 : ℝ) < s := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hstr_pos : 0 < stride := by omega
  have hstrR_pos : (0 : ℝ) < stride := by positivity
  have hG_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hY_ne : Nonempty Y := ⟨(⟨0, by nlinarith⟩, ⟨0, hs⟩)⟩
  -- If `mu > 1`, then `(mu + u + 1 / sqrt k) * k > k`, so probability is `0`!
  by_cases hμ1 : 1 < μ
  · refine le_trans (le_of_eq ?_) (Real.exp_pos _).le
    unfold unifProb; rw [div_eq_zero_iff]; left
    exact_mod_cast Finset.card_eq_zero.mpr (by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_le]
      have hcard : ((Finset.univ.filter fun i : Fin k => C i ω = true).card : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_univ _) (by simp)
      dsimp only [C] at hcard
      dsimp only [μ] at hμ1
      have hsqnn : 0 ≤ 1 / Real.sqrt (k : ℝ) := by positivity
      nlinarith)
  push Not at hμ1
  have hμlo : 1 / 2 ≤ μ := by dsimp only [μ]; linarith [Real.sqrt_nonneg (6 * ε + C_w * ε_v)]
  -- Apply `prefix_pruned_azuma_exact_exp`; it remains to bound `Pr[C_i = true | W_c] <= mu` for heavy prefixes!
  refine prefix_pruned_azuma_exact_exp hk C hμlo hμ1 hu fun i c hheavy => ?_
  dsimp only at hheavy ⊢
  -- Factor `(Fin k -> Y)` into `(Fin i -> Y) x Y x (Fin (k - 1 - i) -> Y)`
  let eY : (Fin k → Y) ≃ ((Fin i.1 → Y) × Y) × (Fin (k - 1 - i.1) → Y) :=
    { toFun := fun y => ((fun t => y ⟨t.1, by omega⟩, y i), fun t => y ⟨i.1 + 1 + t.1, by omega⟩)
      invFun := fun p j =>
        if h1 : j.1 < i.1 then p.1.1 ⟨j.1, h1⟩
        else if h2 : j.1 = i.1 then p.1.2
        else p.2 ⟨j.1 - (i.1 + 1), by have := j.isLt; omega⟩
      left_inv := fun y => funext fun j => by
        by_cases h1 : j.1 < i.1
        · simp [h1]
        · by_cases h2 : j.1 = i.1
          · have hji : j = i := Fin.ext h2
            subst hji; simp
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg y (Fin.ext (by dsimp only; omega))
      right_inv := fun p => Prod.ext (Prod.ext (funext fun t => by simp [t.isLt])
        (by simp))
        (funext fun t => by
          have h1 : ¬ (i.1 + 1 + t.1 < i.1) := by omega
          have h2 : ¬ (i.1 + 1 + t.1 = i.1) := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg p.2 (Fin.ext (by dsimp only; omega))) }
  have heY_lt : ∀ (p : ((Fin i.1 → Y) × Y) × (Fin (k - 1 - i.1) → Y)) (j : Fin i.1),
      eY.symm p ⟨j.1, by have := j.isLt; have := i.isLt; omega⟩ = p.1.1 j := fun p j => by
    have hj : j.1 < i.1 := j.isLt
    simp only [eY, Equiv.coe_fn_symm_mk, hj, ↓reduceDIte]
  -- Event `E_i subset (Fin k -> G) x (Fin i -> Y)` corresponding to prefix `c`
  let Cpre (j : Fin i.1) (ω : (Fin k → G) × (Fin i.1 → Y)) : Bool :=
    decide (P.bobOut ⟨j.1, by have := j.isLt; have := i.isLt; omega⟩
      (fun t => ω.2 ⟨t.1, by have ht := t.isLt; dsimp only at ht; have := j.isLt; omega⟩)
      (P.trans ⟨j.1, by have := j.isLt; have := i.isLt; omega⟩ ω.1
        (fun t => ω.2 ⟨t.1, by have ht := t.isLt; dsimp only at ht; have := j.isLt; omega⟩)) (ω.2 j) =
      f ⟨j.1, by have := j.isLt; have := i.isLt; omega⟩ ω.1 (ω.2 j))
  let Ei : Finset ((Fin k → G) × (Fin i.1 → Y)) :=
    Finset.univ.filter fun xy => ∀ j : Fin i.1, Cpre j xy = c j
  -- Exact cardinality relations between `W_c`, `W_c and C_i`, and `Ei`
  have hcardW : (Finset.univ.filter fun ω : (Fin k → G) × (Fin k → Y) =>
        ∀ j : Fin i.1, C ⟨j.1, by omega⟩ ω = c j).card =
      Ei.card * Fintype.card Y * Fintype.card (Fin (k - 1 - i.1) → Y) := by
    let eAll := Equiv.prodCongr (Equiv.refl (Fin k → G)) eY
    have hbij : (Finset.univ.filter fun ω : (Fin k → G) × (Fin k → Y) =>
          ∀ j : Fin i.1, C ⟨j.1, by omega⟩ ω = c j).card =
        (Ei ×ˢ (Finset.univ : Finset Y) ×ˢ (Finset.univ : Finset (Fin (k - 1 - i.1) → Y))).card := by
      refine Finset.card_bij (fun ω _ => ((ω.1, (eY ω.2).1.1), ((eY ω.2).1.2, (eY ω.2).2)))
        (fun ω hω => ?_) (fun ω₁ _ ω₂ _ heq => ?_) (fun p hp => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Ei] at hω ⊢
        refine ⟨fun j => ?_, trivial⟩
        simpa [C, Cpre, eY] using hω j
      · have h1 : ω₁.1 = ω₂.1 := congrArg (fun z => z.1.1) heq
        have h2 : eY ω₁.2 = eY ω₂.2 := Prod.ext
          (Prod.ext (congrArg (fun z => z.1.2) heq) (congrArg (fun z => z.2.1) heq))
          (congrArg (fun z => z.2.2) heq)
        exact Prod.ext h1 (eY.injective h2)
      · refine ⟨(p.1.1, eY.symm ((p.1.2, p.2.1), p.2.2)), ?_, by simp [eY.apply_symm_apply]⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Ei] at hp ⊢
        intro j
        have hsub : (fun t : Fin j.1 => eY.symm ((p.1.2, p.2.1), p.2.2) ⟨t.1, by
              have ht := t.isLt; have := j.isLt; have := i.isLt; omega⟩) =
            (fun t : Fin j.1 => p.1.2 ⟨t.1, by
              have ht := t.isLt; have := j.isLt; omega⟩) :=
          funext fun t => heY_lt _ ⟨t.1, by have ht := t.isLt; have := j.isLt; omega⟩
        have hcur := heY_lt ((p.1.2, p.2.1), p.2.2) j
        have hpj := hp.1 j
        dsimp only [C, Cpre] at hpj ⊢
        simp only [hsub, hcur]; exact hpj
    rw [hbij, Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ, mul_assoc]
  have hcardW1 : (Finset.univ.filter fun ω : (Fin k → G) × (Fin k → Y) =>
        (∀ j : Fin i.1, C ⟨j.1, by omega⟩ ω = c j) ∧ C i ω = true).card =
      (∑ q : Y, (Ei.filter fun xy =>
        P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q).card) *
        Fintype.card (Fin (k - 1 - i.1) → Y) := by
    let S := (Finset.univ.biUnion fun q : Y =>
      (Ei.filter fun xy => P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q).image fun xy => (xy, q))
    have hScard : S.card = ∑ q : Y, (Ei.filter fun xy =>
        P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q).card := by
      rw [Finset.card_biUnion (fun q₁ _ q₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm)]
      refine Finset.sum_congr rfl fun q _ => Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
    rw [← hScard, ← Finset.card_univ (α := Fin (k - 1 - i.1) → Y), ← Finset.card_product]
    refine Finset.card_bij (fun ω _ => (((ω.1, (eY ω.2).1.1), (eY ω.2).1.2), (eY ω.2).2))
      (fun ω hω => ?_) (fun ω₁ _ ω₂ _ heq => ?_) (fun p hp => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      refine Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨(eY ω.2).1.2, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨(ω.1, (eY ω.2).1.1), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by simpa [C, Cpre, eY] using hω.1 j⟩,
            by simpa [C, eY] using hω.2⟩, rfl⟩⟩, Finset.mem_univ _⟩
    · have h1 : ω₁.1 = ω₂.1 := congrArg (fun z => z.1.1.1) heq
      have h2 : eY ω₁.2 = eY ω₂.2 := Prod.ext
        (Prod.ext (congrArg (fun z => z.1.1.2) heq) (congrArg (fun z => z.1.2) heq))
        (congrArg (fun z => z.2) heq)
      exact Prod.ext h1 (eY.injective h2)
    · rcases Finset.mem_product.mp hp with ⟨hpS, _⟩
      rcases Finset.mem_biUnion.mp hpS with ⟨q, _, hqim⟩
      rcases Finset.mem_image.mp hqim with ⟨xy, hxy, hxyeq⟩
      rcases Finset.mem_filter.mp hxy with ⟨hxyEi, hxyOk⟩
      have hxyEi' := (Finset.mem_filter.mp hxyEi).2
      refine ⟨(xy.1, eY.symm ((xy.2, q), p.2)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun j => ?_, ?_⟩
        · have hsub : (fun t : Fin j.1 => eY.symm ((xy.2, q), p.2) ⟨t.1, by
                have ht := t.isLt; have := j.isLt; have := i.isLt; omega⟩) =
              (fun t : Fin j.1 => xy.2 ⟨t.1, by
                have ht := t.isLt; have := j.isLt; omega⟩) :=
            funext fun t => heY_lt _ ⟨t.1, by have ht := t.isLt; have := j.isLt; omega⟩
          have hcur := heY_lt ((xy.2, q), p.2) j
          have hpj := hxyEi' j
          dsimp only [C, Cpre] at hpj ⊢
          simp only [hsub, hcur]; exact hpj
        · have hpre : (fun t : Fin i.1 => eY.symm ((xy.2, q), p.2) ⟨t.1, by omega⟩) = xy.2 :=
            funext fun t => heY_lt _ t
          have hcur : eY.symm ((xy.2, q), p.2) i = q := by simp [eY]
          simp only [C, hpre, hcur, decide_eq_true_eq]; exact hxyOk
      · simp only [eY.apply_symm_apply]; exact Prod.ext hxyeq rfl
  have hEi_ne : Ei.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : unifProb (fun ω : (Fin k → G) × (Fin k → Y) =>
        ∀ j : Fin i.1, C ⟨j.1, by omega⟩ ω = c j) = 0 := by
      unfold unifProb; rw [hcardW, hemp]; simp
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(2 * (k : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hEi_pos : (0 : ℝ) < Ei.card := by exact_mod_cast hEi_ne.card_pos
  have hProbW_eq : unifProb (fun ω : (Fin k → G) × (Fin k → Y) =>
        ∀ j : Fin i.1, C ⟨j.1, by omega⟩ ω = c j) =
      (Ei.card : ℝ) / ((Fintype.card (Fin k → G) : ℝ) * (Fintype.card (Fin i.1 → Y) : ℝ)) := by
    unfold unifProb
    rw [hcardW, Fintype.card_prod (Fin k → G) (Fin k → Y), Fintype.card_congr eY, Fintype.card_prod,
      Fintype.card_prod]
    push_cast
    have h1 : (Fintype.card Y : ℝ) ≠ 0 := by positivity
    have h2 : (Fintype.card (Fin (k - 1 - i.1) → Y) : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
    rw [Fintype.card_prod (Fin i.1 → Y) Y, Fintype.card_prod (Fin (k * stride)) (Fin s)]
    push_cast; ring
  -- Reduce goal to `avg_q empProb Ei (bobOut = f_i) <= mu`
  suffices hcond_avg : (∑ q : Y, empProb Ei fun xy =>
      P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q) / (Fintype.card Y : ℝ) ≤ μ by
    unfold unifProb at hheavy ⊢
    rw [hcardW1, hcardW]
    have htail_pos : (0 : ℝ) < Fintype.card (Fin (k - 1 - i.1) → Y) := by positivity
    have hY_pos : (0 : ℝ) < Fintype.card Y := by positivity
    have hΩ_pos : (0 : ℝ) < Fintype.card ((Fin k → G) × (Fin k → Y)) := by positivity
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hΩ_pos]
    push_cast
    have hsum_eq : (∑ q : Y, empProb Ei fun xy =>
        P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q) * (Ei.card : ℝ) =
        ∑ q : Y, ((Ei.filter fun xy =>
          P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q).card : ℝ) := by
      unfold empProb; rw [← Finset.sum_div, div_mul_cancel₀ _ hEi_pos.ne']
    rw [div_le_iff₀ hY_pos] at hcond_avg
    have hmul := mul_le_mul_of_nonneg_right hcond_avg hEi_pos.le
    rw [hsum_eq] at hmul
    have hmul2 := mul_le_mul_of_nonneg_right hmul htail_pos.le
    exact le_trans hmul2 (le_of_eq (by ring))
  -- Step 1 (Eqs. (3)-(5)): Bound `avg_q empProb Ei (bobOut = f_i)` via `condEntropy`
  let Msg := BoundedBits budget
  let Z : (Fin k → G) × (Fin i.1 → Y) → (Fin i.1 → Y) × Msg := fun xy =>
    (xy.2, toBoundedBits (P.trans i xy.1 xy.2) (P.trans_len_le i xy.1 xy.2))
  have hq_bound : ∀ q : Y, empProb Ei (fun xy => P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q) ≤
      1 / 2 + Real.sqrt (1 - condEntropy Ei (fun xy => f i xy.1 q) Z) := fun q => by
    -- Split `Ei` by fibers of `Z`
    have hfib_sum : empProb Ei (fun xy => P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q) =
        ∑ z : (Fin i.1 → Y) × Msg, empProb Ei (fun xy => Z xy = z) *
          empProb (Ei.filter fun xy => Z xy = z)
            (fun xy => P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q) := by
      unfold empProb
      have hcard_eq : ((Ei.filter fun xy => P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q).card : ℝ) =
          ∑ z : (Fin i.1 → Y) × Msg,
            (((Ei.filter fun xy => Z xy = z).filter fun xy =>
              P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q).card : ℝ) := by
        rw [← Nat.cast_sum, ← Finset.card_biUnion (fun z₁ _ z₂ _ hne => Finset.disjoint_left.mpr fun xy h1 h2 =>
          hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
            (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2))]
        congr 2; ext xy; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨Z xy, ⟨h.1, rfl⟩, h.2⟩, fun ⟨_, ⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
      rw [hcard_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : (Ei.filter fun xy => Z xy = z).card = 0
      · have h0 : ((Ei.filter fun xy => Z xy = z).filter fun xy =>
            P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q).card = 0 :=
          Nat.eq_zero_of_le_zero (hz ▸ Finset.card_filter_le _ _)
        simp [hz, h0]
      · have hzR : ((Ei.filter fun xy => Z xy = z).card : ℝ) ≠ 0 := by exact_mod_cast hz
        field_simp [hzR]
    have hfib_le : ∀ z : (Fin i.1 → Y) × Msg,
        empProb Ei (fun xy => Z xy = z) *
          empProb (Ei.filter fun xy => Z xy = z)
            (fun xy => P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q) ≤
        empProb Ei (fun xy => Z xy = z) *
          (1 / 2 + Real.sqrt (1 - discEntropy (Ei.filter fun xy => Z xy = z) (fun xy => f i xy.1 q))) := by
      intro z
      by_cases hne : (Ei.filter fun xy => Z xy = z).Nonempty
      · refine mul_le_mul_of_nonneg_left ?_ (empProb_nonneg Ei _)
        set Ez := Ei.filter fun xy => Z xy = z
        set bhat := P.bobOut i z.1 (ofBoundedBits z.2) q
        set p1 := empProb Ez (fun xy => f i xy.1 q = true)
        have hp0 : 0 ≤ p1 := empProb_nonneg Ez _
        have hp1 : p1 ≤ 1 := empProb_le_one Ez _
        have hconst_out : empProb Ez (fun xy => P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q) =
            empProb Ez (fun xy => f i xy.1 q = bhat) := by
          unfold empProb; congr 3; ext xy
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro hxy
          have hzeq : Z xy = z := (Finset.mem_filter.mp hxy).2
          have hy2 : xy.2 = z.1 := (Prod.mk.inj hzeq).1
          have hm2 : P.trans i xy.1 xy.2 = ofBoundedBits z.2 := by
            rw [← ofBoundedBits_toBoundedBits (P.trans i xy.1 xy.2) (P.trans_len_le i xy.1 xy.2),
              (Prod.mk.inj hzeq).2]
          rw [hm2, hy2]; exact eq_comm
        have hbias : empProb Ez (fun xy => f i xy.1 q = bhat) ≤ 1 / 2 + |p1 - 1 / 2| := by
          cases hb : bhat
          · have hcomp : empProb Ez (fun xy => f i xy.1 q = false) = 1 - p1 := by
              have hdisj : Disjoint (Ez.filter fun xy => f i xy.1 q = true)
                  (Ez.filter fun xy => f i xy.1 q = false) :=
                Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
              have hunion : (Ez.filter fun xy => f i xy.1 q = true) ∪
                  (Ez.filter fun xy => f i xy.1 q = false) = Ez := by
                ext xy; simp only [Finset.mem_union, Finset.mem_filter]
                constructor
                · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
                · intro h; cases hf : f i xy.1 q
                  · exact Or.inr ⟨h, rfl⟩
                  · exact Or.inl ⟨h, rfl⟩
              have hc : ((Ez.filter fun xy => f i xy.1 q = true).card : ℝ) +
                  ((Ez.filter fun xy => f i xy.1 q = false).card : ℝ) = (Ez.card : ℝ) := by
                exact_mod_cast (Finset.card_union_of_disjoint hdisj ▸ congrArg Finset.card hunion)
              have hEzp : (0 : ℝ) < Ez.card := by exact_mod_cast hne.card_pos
              dsimp only [p1]; unfold empProb; field_simp [hEzp.ne']; linarith
            rw [hcomp]; linarith [neg_le_abs (p1 - 1 / 2)]
          · linarith [le_abs_self (p1 - 1 / 2)]
        have hpinsk := binEntropy_one_sub_ge hp0 hp1
        have hlog2_le : Real.log 2 / 2 ≤ 1 := by linarith [log_two_bounds.2]
        have hsq_le : (p1 - 1 / 2) ^ 2 ≤ 1 - binEntropy p1 := by
          have h1 : (p1 - 1 / 2) ^ 2 ≤ (Real.log 2 / 2) * (1 - binEntropy p1) := by
            have h2 := mul_le_mul_of_nonneg_left hpinsk (by positivity : 0 ≤ Real.log 2 / 2)
            have hcancel : (Real.log 2 / 2) * ((2 / Real.log 2) * (p1 - 1 / 2) ^ 2) = (p1 - 1 / 2) ^ 2 := by
              field_simp [hlog2.ne']
            linarith
          have h1mb : 0 ≤ 1 - binEntropy p1 := by
            have : 0 ≤ (2 / Real.log 2) * (p1 - 1 / 2) ^ 2 := by positivity
            linarith
          nlinarith
        have habs_le : |p1 - 1 / 2| ≤ Real.sqrt (1 - discEntropy Ez (fun xy => f i xy.1 q)) := by
          rw [discEntropy_bool_eq_binEntropy Ez hne (fun xy => f i xy.1 q)]
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hp0 : empProb Ei (fun xy => Z xy = z) = 0 := by unfold empProb; simp [hne]
        simp [hp0]
    have h1m_nn : ∀ z : (Fin i.1 → Y) × Msg,
        0 ≤ 1 - discEntropy (Ei.filter fun xy => Z xy = z) (fun xy => f i xy.1 q) := fun z => by
      by_cases hne : (Ei.filter fun xy => Z xy = z).Nonempty
      · have hle := discEntropy_le_log2_card (Ei.filter fun xy => Z xy = z) hne (fun xy => f i xy.1 q)
        rw [Fintype.card_bool, Nat.cast_ofNat, div_self hlog2.ne'] at hle; linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne, discEntropy, empProb, xlog2x]
    have hjen := weighted_sqrt_le_sqrt_weighted Finset.univ
      (fun z : (Fin i.1 → Y) × Msg => empProb Ei (fun xy => Z xy = z))
      (fun z => 1 - discEntropy (Ei.filter fun xy => Z xy = z) (fun xy => f i xy.1 q))
      (fun _ _ => empProb_nonneg Ei _) (sum_empProb_eq_one Ei hEi_ne Z) (fun z _ => h1m_nn z)
    have hsum1 : ∑ z : (Fin i.1 → Y) × Msg, empProb Ei (fun xy => Z xy = z) *
        (1 - discEntropy (Ei.filter fun xy => Z xy = z) (fun xy => f i xy.1 q)) =
        1 - condEntropy Ei (fun xy => f i xy.1 q) Z := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_empProb_eq_one Ei hEi_ne Z]; rfl
    rw [hsum1] at hjen
    calc empProb Ei (fun xy => P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q)
        ≤ ∑ z : (Fin i.1 → Y) × Msg, empProb Ei (fun xy => Z xy = z) *
            (1 / 2 + Real.sqrt (1 - discEntropy (Ei.filter fun xy => Z xy = z) (fun xy => f i xy.1 q))) := by
          rw [hfib_sum]; exact Finset.sum_le_sum fun z _ => hfib_le z
      _ = 1 / 2 + ∑ z : (Fin i.1 → Y) × Msg, empProb Ei (fun xy => Z xy = z) *
            Real.sqrt (1 - discEntropy (Ei.filter fun xy => Z xy = z) (fun xy => f i xy.1 q)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_empProb_eq_one Ei hEi_ne Z, one_mul]
      _ ≤ 1 / 2 + Real.sqrt (1 - condEntropy Ei (fun xy => f i xy.1 q) Z) := by linarith
  -- Average over `q : Y` via `avg_sqrt_le_sqrt_avg` (eq. (5))
  have h1m_q : ∀ q : Y, 0 ≤ 1 - condEntropy Ei (fun xy => f i xy.1 q) Z := fun q => by
    have hle := condEntropy_le_log2_card Ei hEi_ne (fun xy => f i xy.1 q) Z
    rw [Fintype.card_bool, Nat.cast_ofNat, div_self hlog2.ne'] at hle; linarith
  have hstep5 : (∑ q : Y, empProb Ei fun xy =>
        P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q) / (Fintype.card Y : ℝ) ≤
      1 / 2 + Real.sqrt (1 - (∑ q : Y, condEntropy Ei (fun xy => f i xy.1 q) Z) / (Fintype.card Y : ℝ)) := by
    have hYpos : (0 : ℝ) < Fintype.card Y := by positivity
    have havg := avg_sqrt_le_sqrt_avg (Finset.univ : Finset Y) (Finset.univ_nonempty_iff.mpr hY_ne)
      (fun q => 1 - condEntropy Ei (fun xy => f i xy.1 q) Z) (fun q _ => h1m_q q)
    rw [Finset.card_univ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, sub_div, div_self hYpos.ne'] at havg
    have hsum_le : ∑ q : Y, empProb Ei (fun xy => P.bobOut i xy.2 (P.trans i xy.1 xy.2) q = f i xy.1 q) ≤
        ∑ q : Y, (1 / 2 + Real.sqrt (1 - condEntropy Ei (fun xy => f i xy.1 q) Z)) :=
      Finset.sum_le_sum fun q _ => hq_bound q
    have hdiv_le := div_le_div_of_nonneg_right hsum_le hYpos.le
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
      mul_div_cancel_left₀ _ hYpos.ne'] at hdiv_le
    linarith
  -- Step 2 (Eqs. (6)-(13)): Lower bound `avg_q condEntropy Ei (f_i(., q)) Z` via helper
  have h1m_avg : 1 - (∑ q : Y, condEntropy Ei (fun xy => f i xy.1 q) Z) / (Fintype.card Y : ℝ) ≤
      6 * ε + C_w * ε_v :=
    lem55_step2_entropy_avg_lb hk hoff hs enc henc bg P hε hconcise hs_lb hk_lb hbud i Ei hEi_ne
      (by rwa [← hProbW_eq])
  exact le_trans hstep5 (add_le_add le_rfl (Real.sqrt_le_sqrt h1m_avg))

/-- A single block of the bit-reversal Group Range hard distribution (`Section 5.1`):
one uniformly sampled group update value `G` and one uniformly sampled prefix query `(r, bit)`. -/
abbrev GRBlock (G : Type) (d s : ℕ) := G × (Fin (2 ^ d) × Fin s)

/-- Operation list `[update (bitRev d b) blk.1, query blk.2.1 blk.2.2]` for block `b : Fin (2 ^ d)`. -/
def grBlockOps {G : Type} (d s : ℕ) (b : Fin (2 ^ d)) (blk : GRBlock G d s) :
    List (GroupRangeOp G (2 ^ d) s) :=
  [.update (bitRev d b) blk.1, .query blk.2.1 blk.2.2]

/-- Logical group array immediately after all updates in blocks `0, ..., b` (inclusive). -/
def grArrAfterUpdate {G : Type} [Monoid G] {d s : ℕ} (ω : Fin (2 ^ d) → GRBlock G d s)
    (b : Fin (2 ^ d)) : Fin (2 ^ d) → G := fun idx =>
  if (bitRev d idx).1 ≤ b.1 then (ω (bitRev d idx)).1 else 1

/-- Ground-truth answer to block `b`'s query `(r_b, bit_b)` under encoding `enc`. -/
def grBlockAns {G : Type} [Monoid G] {d s : ℕ} (enc : G → (Fin s → Bool))
    (ω : Fin (2 ^ d) → GRBlock G d s) (b : Fin (2 ^ d)) : Bool :=
  enc (prefixProd (grArrAfterUpdate ω b) ((ω b).2.1.1 + 1) (ω b).2.1.isLt) (ω b).2.2

/-- Exact output of data structure `D` on block `b`'s query after running blocks `0, ..., b - 1`
and block `b`'s update. -/
def grBlockOut {G Addr Word : Type} [DecidableEq Addr] {d s : ℕ}
    (D : CellProbeDS (GroupRangeOp G (2 ^ d) s) Addr Word Bool)
    (ω : Fin (2 ^ d) → GRBlock G d s) (b : Fin (2 ^ d)) : Bool :=
  let blocks : Fin (2 ^ d) → List (GroupRangeOp G (2 ^ d) s) := fun i => grBlockOps d s i (ω i)
  let mPre := D.memAfterBlocks blocks b.1 (Nat.le_of_lt b.isLt)
  let mAfterU := (D.step (.update (bitRev d b) (ω b).1)).runMem mPre
  (D.step (.query (ω b).2.1 (ω b).2.2)).runOut mAfterU

/-- Per-block correctness indicator (`0` or `1`) of `D` on block `b`. -/
def grBlockCorr {G Addr Word : Type} [Monoid G] [DecidableEq Addr] {d s : ℕ}
    (D : CellProbeDS (GroupRangeOp G (2 ^ d) s) Addr Word Bool)
    (enc : G → (Fin s → Bool)) (ω : Fin (2 ^ d) → GRBlock G d s) (b : Fin (2 ^ d)) : ℕ :=
  if grBlockOut D ω b = grBlockAns enc ω b then 1 else 0

/-- Causality of `memAfterBlocks`: depends only on blocks `< t`. -/
theorem memAfterBlocks_congr {Op Addr Word Out : Type} [DecidableEq Addr]
    (D : CellProbeDS Op Addr Word Out) {n : ℕ} (b₁ b₂ : Fin n → List Op) :
    ∀ (t : ℕ) (ht : t ≤ n),
      (∀ i : Fin n, i.1 < t → b₁ i = b₂ i) →
      D.memAfterBlocks b₁ t ht = D.memAfterBlocks b₂ t ht
  | 0, _, _ => rfl
  | t + 1, ht, hag => by
    simp only [CellProbeDS.memAfterBlocks]
    rw [memAfterBlocks_congr D b₁ b₂ t (by omega) (fun i hi => hag i (by omega)),
      hag ⟨t, by omega⟩ (Nat.lt_succ_self t)]

private theorem runList_seg_mem_probes {Op Addr Word Out : Type} [DecidableEq Addr]
    (D : CellProbeDS Op Addr Word Out) {N : ℕ} (blocks : Fin N → List Op) :
    ∀ (a len : ℕ) (hlen : a + len ≤ N),
      let segOps := (List.finRange len).flatMap fun t => blocks ⟨a + t.1, by omega⟩
      D.memAfterBlocks blocks (a + len) hlen =
        D.runListMem segOps (D.memAfterBlocks blocks a (by omega)) ∧
      (Finset.univ.filter fun b : Fin N => a ≤ b.1 ∧ b.1 < a + len).biUnion (D.blockProbes blocks) =
        D.runListProbes segOps (D.memAfterBlocks blocks a (by omega)) := by
  intro a len; induction len with
  | zero =>
    intro hlen; simp only [add_zero, List.finRange_zero, List.flatMap_nil,
      CellProbeDS.runListMem, CellProbeDS.runListProbes]
    refine ⟨rfl, ?_⟩
    have hemp : (Finset.univ.filter fun b : Fin N => a ≤ b.1 ∧ b.1 < a) = ∅ := by
      ext b; simp
    simp [hemp]
  | succ len ih =>
    intro hlen
    rcases ih (by omega) with ⟨hm_ih, hp_ih⟩
    have hfr : List.finRange (len + 1) =
        (List.finRange len).map Fin.castSucc ++ [⟨len, Nat.lt_succ_self len⟩] := by
      rw [← List.take_append_drop len (List.finRange (len + 1))]
      have h1 : (List.finRange (len + 1)).take len = (List.finRange len).map Fin.castSucc := by
        refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
        simp [List.getElem_take, List.getElem_finRange]
      have h2 : (List.finRange (len + 1)).drop len = [⟨len, Nat.lt_succ_self len⟩] := by
        refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
        simp only [List.length_drop, List.length_finRange] at h1
        have hi0 : idx = 0 := by omega
        subst hi0; simp [List.getElem_drop, List.getElem_finRange]
      rw [h1, h2]
    have hrun_app : ∀ (l₁ l₂ : List Op) (m' : Addr → Word),
        D.runListMem (l₁ ++ l₂) m' = D.runListMem l₂ (D.runListMem l₁ m') ∧
        D.runListProbes (l₁ ++ l₂) m' = D.runListProbes l₁ m' ∪ D.runListProbes l₂ (D.runListMem l₁ m') := by
      intro l₁ l₂; induction l₁ with
      | nil => intro m'; simp [CellProbeDS.runListMem, CellProbeDS.runListProbes]
      | cons op rest ihr =>
        intro m'; simp only [List.cons_append, CellProbeDS.runListMem, CellProbeDS.runListProbes]
        rcases ihr ((D.step op).runMem m') with ⟨h1, h2⟩
        exact ⟨h1, by rw [h2, Finset.union_assoc]⟩
    have hseg_eq : (List.finRange (len + 1)).flatMap (fun t => blocks ⟨a + t.1, by omega⟩) =
        ((List.finRange len).flatMap fun t => blocks ⟨a + t.1, by omega⟩) ++
          blocks ⟨a + len, by omega⟩ := by
      rw [hfr, List.flatMap_append, List.flatMap_map]; simp
    dsimp only
    rw [hseg_eq, (hrun_app _ _ _).1, (hrun_app _ _ _).2, ← hm_ih, ← hp_ih]
    refine ⟨rfl, ?_⟩
    have hfilt_eq : Finset.univ.filter (fun b : Fin N => a ≤ b.1 ∧ b.1 < a + (len + 1)) =
        (Finset.univ.filter fun b : Fin N => a ≤ b.1 ∧ b.1 < a + len) ∪
          {⟨a + len, by omega⟩} := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hfilt_eq, Finset.union_biUnion, Finset.singleton_biUnion]; rfl

private def lem52MkOmega {G : Type} [Group G] {d s : ℕ} (hs : 1 ≤ s)
    (j : Fin d) (m : Fin (2 ^ j.1))
    (pre : Fin (2 * m.1 * 2 ^ (d - 1 - j.1)) → GRBlock G d s)
    (seg : Fin (2 * 2 ^ (d - 1 - j.1)) → GRBlock G d s) :
    Fin (2 ^ d) → GRBlock G d s := fun i =>
  let k := 2 ^ (d - 1 - j.1)
  let startA := 2 * m.1 * k
  let endB := (2 * m.1 + 2) * k
  if hi : i.1 < startA then pre ⟨i.1, hi⟩
  else if hseg : i.1 < endB then
    seg ⟨i.1 - startA, by
      have hstep : endB = startA + 2 * k := by dsimp only [startA, endB]; ring
      have h1 : startA ≤ i.1 := Nat.le_of_not_lt hi
      exact Nat.sub_lt_left_of_lt_add h1 (hstep ▸ hseg)⟩
  else (1, (⟨0, by positivity⟩, ⟨0, hs⟩))

private theorem lem52MkOmega_lt {G : Type} [Group G] {d s : ℕ} (hs : 1 ≤ s)
    (j : Fin d) (m : Fin (2 ^ j.1))
    (pre : Fin (2 * m.1 * 2 ^ (d - 1 - j.1)) → GRBlock G d s)
    (seg : Fin (2 * 2 ^ (d - 1 - j.1)) → GRBlock G d s)
    (i : Fin (2 ^ d)) (hi : i.1 < 2 * m.1 * 2 ^ (d - 1 - j.1)) :
    lem52MkOmega hs j m pre seg i = pre ⟨i.1, hi⟩ := by
  unfold lem52MkOmega; simp only [hi, ↓reduceDIte]

private theorem lem52MkOmega_seg {G : Type} [Group G] {d s : ℕ} (hs : 1 ≤ s)
    (j : Fin d) (m : Fin (2 ^ j.1))
    (pre : Fin (2 * m.1 * 2 ^ (d - 1 - j.1)) → GRBlock G d s)
    (seg : Fin (2 * 2 ^ (d - 1 - j.1)) → GRBlock G d s)
    (i : Fin (2 ^ d)) (hlo : 2 * m.1 * 2 ^ (d - 1 - j.1) ≤ i.1)
    (hhi : i.1 < (2 * m.1 + 2) * 2 ^ (d - 1 - j.1))
    (hsub : i.1 - 2 * m.1 * 2 ^ (d - 1 - j.1) < 2 * 2 ^ (d - 1 - j.1)) :
    lem52MkOmega hs j m pre seg i = seg ⟨i.1 - 2 * m.1 * 2 ^ (d - 1 - j.1), hsub⟩ := by
  unfold lem52MkOmega
  have h1 : ¬ (i.1 < 2 * m.1 * 2 ^ (d - 1 - j.1)) := Nat.not_lt_of_ge hlo
  simp only [h1, hhi, ↓reduceDIte]

private def lem52SegEquiv {G : Type} {d s : ℕ} (j : Fin d) :
    (Fin (2 * 2 ^ (d - 1 - j.1)) → GRBlock G d s) ≃
      ((Fin (2 ^ (d - 1 - j.1)) → Fin (2 ^ d) × Fin s) × (Fin (2 ^ (d - 1 - j.1)) → G)) ×
      ((Fin (2 ^ (d - 1 - j.1)) → G) ×
        (Fin (2 ^ (d - 1 - j.1)) → Fin (2 ^ (d - 1 - j.1) * 2 ^ (j.1 + 1)) × Fin s)) :=
  have hkstr : 2 ^ (d - 1 - j.1) * 2 ^ (j.1 + 1) = 2 ^ d := by
    rw [← pow_add]; congr 1; have := j.isLt; omega
  { toFun := fun seg =>
      ((fun t => (seg ⟨t.1, by have := t.isLt; omega⟩).2,
        fun t => (seg ⟨2 ^ (d - 1 - j.1) + t.1, by have := t.isLt; omega⟩).1),
       (fun q => (seg ⟨(bitRev (d - 1 - j.1) q).1, by have := (bitRev (d - 1 - j.1) q).isLt; omega⟩).1,
        fun t => let q := (seg ⟨2 ^ (d - 1 - j.1) + t.1, by have := t.isLt; omega⟩).2
                 (q.1.cast hkstr.symm, q.2)))
    invFun := fun z idx =>
      if h : idx.1 < 2 ^ (d - 1 - j.1) then
        (z.2.1 (bitRev (d - 1 - j.1) ⟨idx.1, h⟩), z.1.1 ⟨idx.1, h⟩)
      else
        let t : Fin (2 ^ (d - 1 - j.1)) := ⟨idx.1 - 2 ^ (d - 1 - j.1), by have := idx.isLt; omega⟩
        (z.1.2 t, ((z.2.2 t).1.cast hkstr, (z.2.2 t).2))
    left_inv := fun seg => funext fun idx => by
      by_cases h : idx.1 < 2 ^ (d - 1 - j.1)
      · simp only [h, ↓reduceDIte]
        have hinv : bitRev (d - 1 - j.1) (bitRev (d - 1 - j.1) ⟨idx.1, h⟩) = ⟨idx.1, h⟩ :=
          (bitRev (d - 1 - j.1)).symm_apply_apply _
        exact Prod.ext (congrArg (fun a : Fin (2 ^ (d - 1 - j.1)) => (seg ⟨a.1, by omega⟩).1) hinv) rfl
      · simp only [h, ↓reduceDIte]
        have heq : 2 ^ (d - 1 - j.1) + (idx.1 - 2 ^ (d - 1 - j.1)) = idx.1 := by omega
        exact Prod.ext (congrArg (fun a => (seg a).1) (Fin.ext heq))
          (Prod.ext (Fin.ext (by simp [heq])) (congrArg (fun a => (seg a).2.2) (Fin.ext heq)))
    right_inv := fun z => Prod.ext
      (Prod.ext (funext fun t => by simp)
        (funext fun t => by
          have h1 : ¬ (2 ^ (d - 1 - j.1) + t.1 < 2 ^ (d - 1 - j.1)) := by omega
          simp only [h1, ↓reduceDIte]
          exact congrArg z.1.2 (Fin.ext (by simp))))
      (Prod.ext (funext fun q => by
          have h1 : (bitRev (d - 1 - j.1) q).1 < 2 ^ (d - 1 - j.1) := (bitRev (d - 1 - j.1) q).isLt
          simp only [h1, ↓reduceDIte]
          exact congrArg z.2.1 ((bitRev (d - 1 - j.1)).apply_symm_apply q))
        (funext fun t => by
          have h1 : ¬ (2 ^ (d - 1 - j.1) + t.1 < 2 ^ (d - 1 - j.1)) := by omega
          simp only [h1, ↓reduceDIte]
          exact Prod.ext (Fin.ext (by simp)) (congrArg (fun a => (z.2.2 a).2) (Fin.ext (by simp))))) }

private theorem lem52SegEquiv_symm_lt {G : Type} {d s : ℕ} (j : Fin d)
    (QA : Fin (2 ^ (d - 1 - j.1)) → Fin (2 ^ d) × Fin s)
    (UB : Fin (2 ^ (d - 1 - j.1)) → G)
    (X : Fin (2 ^ (d - 1 - j.1)) → G)
    (YB : Fin (2 ^ (d - 1 - j.1)) → Fin (2 ^ (d - 1 - j.1) * 2 ^ (j.1 + 1)) × Fin s)
    (idx : Fin (2 * 2 ^ (d - 1 - j.1))) (h : idx.1 < 2 ^ (d - 1 - j.1)) :
    (lem52SegEquiv j).symm ((QA, UB), (X, YB)) idx =
      (X (bitRev (d - 1 - j.1) ⟨idx.1, h⟩), QA ⟨idx.1, h⟩) := by
  unfold lem52SegEquiv; simp only [Equiv.coe_fn_symm_mk, h, ↓reduceDIte]

private theorem lem52SegEquiv_symm_ge {G : Type} {d s : ℕ} (j : Fin d)
    (QA : Fin (2 ^ (d - 1 - j.1)) → Fin (2 ^ d) × Fin s)
    (UB : Fin (2 ^ (d - 1 - j.1)) → G)
    (X : Fin (2 ^ (d - 1 - j.1)) → G)
    (YB : Fin (2 ^ (d - 1 - j.1)) → Fin (2 ^ (d - 1 - j.1) * 2 ^ (j.1 + 1)) × Fin s)
    (idx : Fin (2 * 2 ^ (d - 1 - j.1))) (h : 2 ^ (d - 1 - j.1) ≤ idx.1)
    (hkstr : 2 ^ (d - 1 - j.1) * 2 ^ (j.1 + 1) = 2 ^ d)
    (hsub : idx.1 - 2 ^ (d - 1 - j.1) < 2 ^ (d - 1 - j.1)) :
    (lem52SegEquiv j).symm ((QA, UB), (X, YB)) idx =
      (UB ⟨idx.1 - 2 ^ (d - 1 - j.1), hsub⟩,
        ((YB ⟨idx.1 - 2 ^ (d - 1 - j.1), hsub⟩).1.cast hkstr,
         (YB ⟨idx.1 - 2 ^ (d - 1 - j.1), hsub⟩).2)) := by
  unfold lem52SegEquiv
  have h1 : ¬ (idx.1 < 2 ^ (d - 1 - j.1)) := Nat.not_lt_of_ge h
  simp only [Equiv.coe_fn_symm_mk, h1, ↓reduceDIte]

private theorem lem52_arr_eq {G : Type} [Group G] {d s : ℕ} (hs : 1 ≤ s)
    (j : Fin d) (m : Fin (2 ^ j.1))
    (pre : Fin (2 * m.1 * 2 ^ (d - 1 - j.1)) → GRBlock G d s)
    (QA : Fin (2 ^ (d - 1 - j.1)) → Fin (2 ^ d) × Fin s)
    (UB : Fin (2 ^ (d - 1 - j.1)) → G)
    (X : Fin (2 ^ (d - 1 - j.1)) → G)
    (YB : Fin (2 ^ (d - 1 - j.1)) → Fin (2 ^ (d - 1 - j.1) * 2 ^ (j.1 + 1)) × Fin s)
    (t : Fin (2 ^ (d - 1 - j.1)))
    (idx : Fin (2 ^ (d - 1 - j.1) * 2 ^ (j.1 + 1))) :
    let r := d - 1 - j.1
    let k := 2 ^ r
    let stride := 2 ^ (j.1 + 1)
    let offset := bitRevNat (j.1 + 1) (2 * m.1)
    let startA := 2 * m.1 * k
    have hkstr : k * stride = 2 ^ d := by
      dsimp only [k, stride, r]; rw [← pow_add]; congr 1; have := j.isLt; omega
    have hbt_lt : startA + k + t.1 < 2 ^ d := by
      have hmul : 2 ^ j.1 * (2 * k) = 2 ^ d := by
        have h1 : 2 ^ j.1 * (2 * k) = 2 * (2 ^ j.1 * 2 ^ r) := by dsimp only [k]; ring
        rw [h1, ← pow_add, ← pow_succ']; congr 1; have := j.isLt; omega
      have hm1 : m.1 + 1 ≤ 2 ^ j.1 := m.isLt
      have hstep : (2 * m.1 + 2) * k = (m.1 + 1) * (2 * k) := by ring
      have hle : (2 * m.1 + 2) * k ≤ 2 ^ d := hstep ▸ hmul ▸ Nat.mul_le_mul_right _ hm1
      have : t.1 < k := t.isLt; dsimp only [startA]; nlinarith
    let bg (t : Fin k) : Fin (k * stride) → G := fun idx =>
      let b := bitRev d (idx.cast hkstr)
      if hb : b.1 < startA then (pre ⟨b.1, hb⟩).1
      else if hB : startA + k ≤ b.1 ∧ b.1 ≤ startA + k + t.1 then
        UB ⟨b.1 - (startA + k), by have ht : t.1 < 2 ^ (d - 1 - j.1) := t.isLt; omega⟩
      else 1
    grArrAfterUpdate (lem52MkOmega hs j m pre ((lem52SegEquiv j).symm ((QA, UB), (X, YB))))
      ⟨startA + k + t.1, hbt_lt⟩ (idx.cast hkstr) =
    patchSpaced offset (bg t) X idx := by
  dsimp only
  let r := d - 1 - j.1
  let k := 2 ^ r
  let stride := 2 ^ (j.1 + 1)
  let offset := bitRevNat (j.1 + 1) (2 * m.1)
  let startA := 2 * m.1 * k
  let endB := (2 * m.1 + 2) * k
  have hoff : offset < stride := bitRevNat_lt (j.1 + 1) (2 * m.1)
  have hkstr : k * stride = 2 ^ d := by
    dsimp only [k, stride, r]; rw [← pow_add]; congr 1; have := j.isLt; omega
  have hendB_le : endB ≤ 2 ^ d := by
    have hmul : 2 ^ j.1 * (2 * k) = 2 ^ d := by
      have h1 : 2 ^ j.1 * (2 * k) = 2 * (2 ^ j.1 * 2 ^ r) := by dsimp only [k]; ring
      rw [h1, ← pow_add, ← pow_succ']; congr 1; have := j.isLt; omega
    have hm1 : m.1 + 1 ≤ 2 ^ j.1 := m.isLt
    calc endB = (m.1 + 1) * (2 * k) := by dsimp only [endB]; ring
      _ ≤ 2 ^ j.1 * (2 * k) := Nat.mul_le_mul_right _ hm1
      _ = 2 ^ d := hmul
  have hendB_eq : endB = startA + 2 * k := by dsimp only [startA, endB]; ring
  let b := bitRev d (idx.cast hkstr)
  have hidx_eq : idx.1 = (bitRev d b).1 := by
    have : bitRev d b = idx.cast hkstr := (bitRev d).apply_symm_apply _
    exact (congrArg Fin.val this).symm
  dsimp only [grArrAfterUpdate, patchSpaced, lem52MkOmega, lem52SegEquiv]
  by_cases hmod : idx.1 % 2 ^ (j.1 + 1) = bitRevNat (j.1 + 1) (2 * m.1)
  · simp only [hmod, ↓reduceIte]
    have hq_lt : idx.1 / stride < k := (Nat.div_lt_iff_lt_mul (by positivity)).mpr idx.isLt
    let q : Fin k := ⟨idx.1 / stride, hq_lt⟩
    have hbr_lt : bitRevNat (d - 1 - j.1) q.1 < 2 ^ (d - 1 - j.1) := bitRevNat_lt (d - 1 - j.1) q.1
    have hsum_lt : 2 * m.1 * 2 ^ (d - 1 - j.1) + bitRevNat (d - 1 - j.1) q.1 < 2 ^ d := by
      dsimp only [startA, endB, k, r] at hendB_le hendB_eq; omega
    have hb_val : b.1 = 2 * m.1 * 2 ^ (d - 1 - j.1) + bitRevNat (d - 1 - j.1) q.1 := by
      have hia := bitRev_ia_val d j m ⟨bitRevNat (d - 1 - j.1) q.1, hbr_lt⟩ hsum_lt
      have hinv_r : bitRevNat (d - 1 - j.1) (bitRevNat (d - 1 - j.1) q.1) = q.1 :=
        bitRevNat_invol (d - 1 - j.1) q.1 q.isLt
      rw [hinv_r] at hia
      have hidx_re : q.1 * 2 ^ (j.1 + 1) + bitRevNat (j.1 + 1) (2 * m.1) = idx.1 := by
        dsimp only [q, stride]; rw [← hmod, mul_comm, Nat.div_add_mod]
      have heq_fin : bitRev d ⟨2 * m.1 * 2 ^ (d - 1 - j.1) + bitRevNat (d - 1 - j.1) q.1, hsum_lt⟩ =
          idx.cast hkstr := Fin.ext (by rw [hia]; exact hidx_re)
      have := congrArg (bitRev d).symm heq_fin
      rw [(bitRev d).symm_apply_apply] at this
      exact (congrArg Fin.val this).symm
    have hle_b : b.1 ≤ 2 * m.1 * 2 ^ (d - 1 - j.1) + 2 ^ (d - 1 - j.1) + t.1 := by rw [hb_val]; omega
    have hnot_pre : ¬ (b.1 < 2 * m.1 * 2 ^ (d - 1 - j.1)) := by rw [hb_val]; omega
    have hlt_endB : b.1 < (2 * m.1 + 2) * 2 ^ (d - 1 - j.1) := by
      rw [hb_val]; dsimp only [startA, endB, k, r] at hendB_eq; omega
    have hsub_lt : b.1 - 2 * m.1 * 2 ^ (d - 1 - j.1) < 2 ^ (d - 1 - j.1) := by rw [hb_val]; omega
    dsimp only [b] at hle_b hnot_pre hlt_endB hsub_lt
    simp only [Equiv.coe_fn_symm_mk, hle_b, hnot_pre, hlt_endB, hsub_lt, ↓reduceIte, ↓reduceDIte]
    have hbr : bitRev (d - 1 - j.1) ⟨(bitRev d (idx.cast hkstr)).1 - 2 * m.1 * 2 ^ (d - 1 - j.1), hsub_lt⟩ = q := by
      refine Fin.ext ?_
      change bitRevNat (d - 1 - j.1) (b.1 - 2 * m.1 * 2 ^ (d - 1 - j.1)) = q.1
      rw [hb_val, Nat.add_sub_cancel_left]; exact bitRevNat_invol (d - 1 - j.1) q.1 q.isLt
    rw [hbr]
  · simp only [hmod, ↓reduceIte]
    by_cases hpre : (bitRev d (idx.cast hkstr)).1 < 2 * m.1 * 2 ^ (d - 1 - j.1)
    · have hle_b : (bitRev d (idx.cast hkstr)).1 ≤ 2 * m.1 * 2 ^ (d - 1 - j.1) + 2 ^ (d - 1 - j.1) + t.1 := by omega
      simp only [hpre, hle_b, ↓reduceIte, ↓reduceDIte]
    · have hnotIA : ¬ ((bitRev d (idx.cast hkstr)).1 < 2 * m.1 * 2 ^ (d - 1 - j.1) + 2 ^ (d - 1 - j.1)) := by
        intro hltIA
        have hsub : b.1 - 2 * m.1 * 2 ^ (d - 1 - j.1) < 2 ^ (d - 1 - j.1) := by dsimp only [b]; omega
        have hsum_lt : 2 * m.1 * 2 ^ (d - 1 - j.1) + (b.1 - 2 * m.1 * 2 ^ (d - 1 - j.1)) < 2 ^ d := by
          dsimp only [b]; omega
        have hia := bitRev_ia_val d j m ⟨b.1 - 2 * m.1 * 2 ^ (d - 1 - j.1), hsub⟩ hsum_lt
        have hbe : (⟨2 * m.1 * 2 ^ (d - 1 - j.1) + (b.1 - 2 * m.1 * 2 ^ (d - 1 - j.1)), hsum_lt⟩ : Fin (2 ^ d)) = b :=
          Fin.ext (by dsimp only [b]; omega)
        rw [hbe, ← hidx_eq] at hia
        apply hmod; rw [hia, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
      by_cases hB : 2 * m.1 * 2 ^ (d - 1 - j.1) + 2 ^ (d - 1 - j.1) ≤ (bitRev d (idx.cast hkstr)).1 ∧
          (bitRev d (idx.cast hkstr)).1 ≤ 2 * m.1 * 2 ^ (d - 1 - j.1) + 2 ^ (d - 1 - j.1) + t.1
      · have hlt_endB : (bitRev d (idx.cast hkstr)).1 < (2 * m.1 + 2) * 2 ^ (d - 1 - j.1) := by
          have ht : t.1 < 2 ^ (d - 1 - j.1) := t.isLt
          dsimp only [startA, endB, k, r] at hendB_eq; omega
        have hnot_lt_k : ¬ ((bitRev d (idx.cast hkstr)).1 - 2 * m.1 * 2 ^ (d - 1 - j.1) < 2 ^ (d - 1 - j.1)) := by
          omega
        simp only [Equiv.coe_fn_symm_mk, hB.2, hpre, hlt_endB, hnot_lt_k, hB, ↓reduceIte, ↓reduceDIte]
        exact congrArg UB (Fin.ext (by dsimp only; omega))
      · have hnot_le : ¬ ((bitRev d (idx.cast hkstr)).1 ≤
            2 * m.1 * 2 ^ (d - 1 - j.1) + 2 ^ (d - 1 - j.1) + t.1) := by omega
        simp only [hnot_le, hpre, and_false, ↓reduceIte, ↓reduceDIte]

private theorem lem52_fixed_fiber_ub
    {G Addr Word : Type} [Group G] [Fintype G] [DecidableEq G] [Nonempty G] [DecidableEq Addr]
    {d s w : ℕ} [NeZero s] (hs : 1 ≤ s)
    (enc : G → (Fin s → Bool)) (henc : Function.Injective enc)
    (encAddr : Addr → (Fin w → Bool)) (decAddr : (Fin w → Bool) → Addr)
    (hAddr : ∀ a, decAddr (encAddr a) = a)
    (encWord : Word → (Fin w → Bool)) (decWord : (Fin w → Bool) → Word)
    (hWord : ∀ v, decWord (encWord v) = v)
    (D : CellProbeDS (GroupRangeOp G (2 ^ d) s) Addr Word Bool)
    (j : Fin d) (hj_k : 1 ≤ d - 1 - j.1) (m : Fin (2 ^ j.1)) (c_v p_v : ℕ)
    {ε C_w : ℝ} (hε : 0 ≤ ε) (hCw : 0 ≤ C_w)
    (hconcise : (s : ℝ) ≤ (1 + ε) * (Real.log (Fintype.card G : ℝ) / Real.log 2))
    (hs_lb : 1 / (s : ℝ) ≤ ε) (hk_lb : 1 / ((2 ^ (d - 1 - j.1) : ℕ) : ℝ) ≤ ε)
    (hword : ((2 * w + 1 : ℕ) : ℝ) ≤ C_w * (s : ℝ))
    (pre : Fin (2 * m.1 * 2 ^ (d - 1 - j.1)) → GRBlock G d s)
    (hu_nn : 0 ≤ ((c_v : ℝ) / ((2 ^ (d - 1 - j.1) : ℕ) : ℝ) - 1 / 2) -
      (4 + Real.sqrt C_w) * Real.sqrt ((p_v : ℝ) / ((2 ^ (d - 1 - j.1) : ℕ) : ℝ)) -
      (4 + Real.sqrt C_w) * Real.sqrt ε)
    (hεv_le1 : (p_v : ℝ) / ((2 ^ (d - 1 - j.1) : ℕ) : ℝ) ≤ 1)
    (QA : Fin (2 ^ (d - 1 - j.1)) → Fin (2 ^ d) × Fin s)
    (UB : Fin (2 ^ (d - 1 - j.1)) → G) :
    let r : ℕ := d - 1 - j.1
    let k : ℕ := 2 ^ r
    let stride : ℕ := 2 ^ (j.1 + 1)
    let δ_v : ℝ := (c_v : ℝ) / (k : ℝ) - 1 / 2
    let ε_v : ℝ := (p_v : ℝ) / (k : ℝ)
    let β : ℝ := 4 + Real.sqrt C_w
    let u := δ_v - β * Real.sqrt ε_v - β * Real.sqrt ε
    unifProb (fun xy : (Fin k → G) × (Fin k → Fin (k * stride) × Fin s) =>
      let ω := lem52MkOmega hs j m pre ((lem52SegEquiv j).symm ((QA, UB), xy))
      (infoTreePA d (D.blockProbes fun i => grBlockOps d s i (ω i)) j m ∩
        infoTreePB d (D.blockProbes fun i => grBlockOps d s i (ω i)) j m).card ≤ p_v ∧
      c_v ≤ ∑ b ∈ infoTreeIB d j m, grBlockCorr D enc ω b) ≤
    Real.exp (-(u ^ 2 * (k : ℝ))) := by
  classical
  dsimp only
  let r : ℕ := d - 1 - j.1
  let k : ℕ := 2 ^ r
  let stride : ℕ := 2 ^ (j.1 + 1)
  let offset : ℕ := bitRevNat (j.1 + 1) (2 * m.1)
  let startA : ℕ := 2 * m.1 * k
  let endB : ℕ := (2 * m.1 + 2) * k
  let δ_v : ℝ := (c_v : ℝ) / (k : ℝ) - 1 / 2
  let ε_v : ℝ := (p_v : ℝ) / (k : ℝ)
  let β : ℝ := 4 + Real.sqrt C_w
  let u := δ_v - β * Real.sqrt ε_v - β * Real.sqrt ε
  let mkOmega := lem52MkOmega hs j m pre
  let eSeg := lem52SegEquiv (G := G) (s := s) j
  let Event (seg : Fin (2 * k) → GRBlock G d s) : Prop :=
    let ω := mkOmega seg
    (infoTreePA d (D.blockProbes fun i => grBlockOps d s i (ω i)) j m ∩
      infoTreePB d (D.blockProbes fun i => grBlockOps d s i (ω i)) j m).card ≤ p_v ∧
    c_v ≤ ∑ b ∈ infoTreeIB d j m, grBlockCorr D enc ω b
  have hk2 : 2 ≤ k := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hj_k
    simpa [k] using this
  have hk_pos : (0 : ℝ) < k := by positivity
  have hs_pos : (0 : ℝ) < s := by positivity
  have hoff : offset < stride := bitRevNat_lt (j.1 + 1) (2 * m.1)
  have hkstr : k * stride = 2 ^ d := by
    dsimp only [k, stride, r]; rw [← pow_add]; congr 1; have := j.isLt; omega
  have hεv_nn : 0 ≤ ε_v := by dsimp only [ε_v]; positivity
  have hstartA_le : startA ≤ 2 ^ d := by
    have hmul : 2 ^ j.1 * (2 * k) = 2 ^ d := by
      have h1 : 2 ^ j.1 * (2 * k) = 2 * (2 ^ j.1 * 2 ^ r) := by dsimp only [k]; ring
      rw [h1, ← pow_add, ← pow_succ']; congr 1; have := j.isLt; omega
    have hmle : m.1 ≤ 2 ^ j.1 := Nat.le_of_lt m.isLt
    calc startA = m.1 * (2 * k) := by dsimp only [startA]; ring
      _ ≤ 2 ^ j.1 * (2 * k) := Nat.mul_le_mul_right _ hmle
      _ = 2 ^ d := hmul
  have hendB_le : endB ≤ 2 ^ d := by
    have hmul : 2 ^ j.1 * (2 * k) = 2 ^ d := by
      have h1 : 2 ^ j.1 * (2 * k) = 2 * (2 ^ j.1 * 2 ^ r) := by dsimp only [k]; ring
      rw [h1, ← pow_add, ← pow_succ']; congr 1; have := j.isLt; omega
    have hm1 : m.1 + 1 ≤ 2 ^ j.1 := m.isLt
    calc endB = (m.1 + 1) * (2 * k) := by dsimp only [endB]; ring
      _ ≤ 2 ^ j.1 * (2 * k) := Nat.mul_le_mul_right _ hm1
      _ = 2 ^ d := hmul
  have hstep_endB : endB = startA + 2 * k := by dsimp only [startA, endB]; ring
  let m0 : Addr → Word := D.memAfterBlocks
    (fun i => grBlockOps d s i (if hi : i.1 < startA then pre ⟨i.1, hi⟩
      else (1, (⟨0, by positivity⟩, ⟨0, hs⟩)))) startA hstartA_le
  let opsA (X : Fin k → G) : List (GroupRangeOp G (2 ^ d) s) :=
    (List.finRange k).flatMap fun t =>
      grBlockOps d s ⟨startA + t.1, by have ht : t.1 < k := t.isLt; omega⟩
        (X (bitRev r t), QA t)
  let uB (t : Fin k) : GroupRangeOp G (2 ^ d) s :=
    .update (bitRev d ⟨startA + k + t.1, by have ht : t.1 < k := t.isLt; omega⟩) (UB t)
  let qOp (q : Fin (k * stride) × Fin s) : GroupRangeOp G (2 ^ d) s :=
    .query (q.1.cast hkstr) q.2
  obtain ⟨P, hP⟩ := awy18_lem54_ds_to_oneway_online D encAddr decAddr hAddr encWord decWord hWord
    m0 opsA uB qOp p_v
  let bg (t : Fin k) : Fin (k * stride) → G := fun idx =>
    let b := bitRev d (idx.cast hkstr)
    if hb : b.1 < startA then (pre ⟨b.1, hb⟩).1
    else if hB : startA + k ≤ b.1 ∧ b.1 ≤ startA + k + t.1 then
      UB ⟨b.1 - (startA + k), by have ht : t.1 < 2 ^ (d - 1 - j.1) := t.isLt; omega⟩
    else 1
  have hEvent_sub :
      Finset.univ.filter (fun xy : (Fin k → G) × (Fin k → Fin (k * stride) × Fin s) =>
        Event (eSeg.symm ((QA, UB), xy))) ⊆
      Finset.univ.filter (fun xy : (Fin k → G) × (Fin k → Fin (k * stride) × Fin s) =>
        ((1 / 2 + Real.sqrt (6 * ε + C_w * ε_v)) + u + 1 / Real.sqrt (k : ℝ)) * (k : ℝ) ≤
          ((Finset.univ.filter fun t : Fin k =>
            decide (P.bobOut t (fun i' => xy.2 ⟨i'.1, by omega⟩)
              (P.trans t xy.1 (fun i' => xy.2 ⟨i'.1, by omega⟩)) (xy.2 t) =
              enc (prefixProd (patchSpaced offset (bg t) xy.1) ((xy.2 t).1.1 + 1) (xy.2 t).1.isLt)
                (xy.2 t).2) = true).card : ℝ)) := by
    intro ⟨X, YB⟩ hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
    rcases hxy with ⟨hPA_PB_le, hcorr_ge⟩
    let ω := mkOmega (eSeg.symm ((QA, UB), (X, YB)))
    let blocks : Fin (2 ^ d) → List (GroupRangeOp G (2 ^ d) s) := fun i => grBlockOps d s i (ω i)
    have hrun_seg := runList_seg_mem_probes D blocks
    have hm0_eq : D.memAfterBlocks blocks startA hstartA_le = m0 :=
      memAfterBlocks_congr D _ _ startA hstartA_le fun i hi => by
        dsimp only [blocks, ω, mkOmega]
        rw [lem52MkOmega_lt hs j m pre _ i hi]; simp only [hi, ↓reduceDIte]
    have hω_A : ∀ t : Fin k,
        ω ⟨startA + t.1, by have ht : t.1 < k := t.isLt; omega⟩ = (X (bitRev r t), QA t) := fun t => by
      have ht : t.1 < 2 ^ (d - 1 - j.1) := t.isLt
      dsimp only [ω, mkOmega, eSeg]
      rw [lem52MkOmega_seg hs j m pre _ _
          (by dsimp only [startA, k, r]; omega)
          (by dsimp only [startA, k, r]; nlinarith)
          (by dsimp only [startA, k, r]; omega),
        lem52SegEquiv_symm_lt j QA UB X YB _ (by dsimp only [startA, k, r]; omega)]
      have hfin : (⟨startA + t.1 - 2 * m.1 * 2 ^ (d - 1 - j.1),
          by dsimp only [startA, k, r]; omega⟩ : Fin k) = t :=
        Fin.ext (by dsimp only [startA, k, r]; omega)
      rw [hfin]
    have hω_B : ∀ t : Fin k,
        ω ⟨startA + k + t.1, by have ht : t.1 < k := t.isLt; omega⟩ =
          (UB t, ((YB t).1.cast hkstr, (YB t).2)) := fun t => by
      have ht : t.1 < 2 ^ (d - 1 - j.1) := t.isLt
      dsimp only [ω, mkOmega, eSeg]
      rw [lem52MkOmega_seg hs j m pre _ _
          (by dsimp only [startA, k, r]; omega)
          (by dsimp only [startA, k, r]; nlinarith)
          (by dsimp only [startA, k, r]; omega),
        lem52SegEquiv_symm_ge j QA UB X YB _ (by dsimp only [startA, k, r]; omega) hkstr
          (by dsimp only [startA, k, r]; omega)]
      have hfin : (⟨startA + k + t.1 - 2 * m.1 * 2 ^ (d - 1 - j.1) - 2 ^ (d - 1 - j.1),
          by dsimp only [startA, k, r]; omega⟩ : Fin k) = t :=
        Fin.ext (by dsimp only [startA, k, r]; omega)
      rw [hfin]
    have hopsA_eq : (List.finRange k).flatMap (fun t => blocks ⟨startA + t.1, by
        have ht : t.1 < k := t.isLt; omega⟩) = opsA X := by
      refine List.flatMap_congr fun t _ => ?_
      dsimp only [blocks]; rw [hω_A t]
    have hopsB_eq : (List.finRange k).flatMap (fun t => blocks ⟨startA + k + t.1, by
        have ht : t.1 < k := t.isLt; omega⟩) =
        (List.finRange k).flatMap fun t => [uB t, qOp (YB t)] := by
      refine List.flatMap_congr fun t _ => ?_
      dsimp only [blocks]; rw [hω_B t]; rfl
    have hsegA := hrun_seg startA k (by omega)
    have hsegB := hrun_seg (startA + k) k (by omega)
    have hIA_eq : infoTreeIA d j m =
        Finset.univ.filter fun b : Fin (2 ^ d) => startA ≤ b.1 ∧ b.1 < startA + k := by
      ext b; simp only [infoTreeIA, Finset.mem_filter, Finset.mem_univ, true_and]
      have hstep : (2 * m.1 + 1) * k = startA + k := by dsimp only [startA]; ring
      change startA ≤ b.1 ∧ b.1 < (2 * m.1 + 1) * k ↔ _; rw [hstep]
    have hIB_eq : infoTreeIB d j m =
        Finset.univ.filter fun b : Fin (2 ^ d) => startA + k ≤ b.1 ∧ b.1 < startA + k + k := by
      ext b; simp only [infoTreeIB, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : (2 * m.1 + 1) * k = startA + k := by dsimp only [startA]; ring
      have h2 : (2 * m.1 + 2) * k = startA + k + k := by dsimp only [startA]; ring
      change (2 * m.1 + 1) * k ≤ b.1 ∧ b.1 < (2 * m.1 + 2) * k ↔ _; rw [h1, h2]
    have hPA_eq : infoTreePA d (D.blockProbes blocks) j m = D.runListProbes (opsA X) m0 := by
      unfold infoTreePA; rw [hIA_eq, hsegA.2, hm0_eq, hopsA_eq]
    have hPB_eq : infoTreePB d (D.blockProbes blocks) j m =
        D.runListProbes ((List.finRange k).flatMap fun t => [uB t, qOp (YB t)])
          (D.runListMem (opsA X) m0) := by
      unfold infoTreePB; rw [hIB_eq, hsegB.2, hsegA.1, hm0_eq, hopsA_eq, hopsB_eq]
    have hdis_le : (Finset.univ.filter fun t : Fin k =>
        P.bobOut t (fun i' => YB ⟨i'.1, by omega⟩)
          (P.trans t X (fun i' => YB ⟨i'.1, by omega⟩)) (YB t) ≠
          (D.step (qOp (YB t))).runOut ((D.step (uB t)).runMem
            (D.runListMem (((List.finRange k).take t.1).flatMap fun i' => [uB i', qOp (YB i')])
              (D.runListMem (opsA X) m0)))).card ≤ p_v := by
      have hcard_le : (D.runListProbes (opsA X) m0 ∩
          D.runListProbes ((List.finRange k).flatMap fun t => [uB t, qOp (YB t)])
            (D.runListMem (opsA X) m0)).card ≤ p_v := by
        rw [← hPA_eq, ← hPB_eq]; exact hPA_PB_le
      exact le_trans (hP X YB hcard_le) hcard_le
    have hDS_corr_eq : ∑ b ∈ infoTreeIB d j m, grBlockCorr D enc ω b =
        (Finset.univ.filter fun t : Fin k =>
          (D.step (qOp (YB t))).runOut ((D.step (uB t)).runMem
            (D.runListMem (((List.finRange k).take t.1).flatMap fun i' => [uB i', qOp (YB i')])
              (D.runListMem (opsA X) m0))) =
          enc (prefixProd (patchSpaced offset (bg t) X) ((YB t).1.1 + 1) (YB t).1.isLt)
            (YB t).2).card := by
      have hbij : ∑ b ∈ infoTreeIB d j m, grBlockCorr D enc ω b =
          ∑ t : Fin k, grBlockCorr D enc ω ⟨startA + k + t.1, by have ht : t.1 < k := t.isLt; omega⟩ := by
        refine (Finset.sum_bij (fun (t : Fin k) _ => (⟨startA + k + t.1, by
            have ht : t.1 < k := t.isLt; omega⟩ : Fin (2 ^ d)))
          (fun t _ => by rw [hIB_eq]; simp [t.isLt])
          (fun t₁ _ t₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
          (fun b hb => by
            rw [hIB_eq] at hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            exact ⟨⟨b.1 - (startA + k), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
          (fun _ _ => rfl)).symm
      rw [hbij, Finset.card_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      have ht : t.1 < k := t.isLt
      have hbt_lt : startA + k + t.1 < 2 ^ d := by omega
      have hωt := hω_B t
      have hout_eq : grBlockOut D ω ⟨startA + k + t.1, hbt_lt⟩ =
          (D.step (qOp (YB t))).runOut ((D.step (uB t)).runMem
            (D.runListMem (((List.finRange k).take t.1).flatMap fun i' => [uB i', qOp (YB i')])
              (D.runListMem (opsA X) m0))) := by
        have hmem_t := (hrun_seg (startA + k) t.1 (by omega)).1
        have htake_eq : ((List.finRange t.1).flatMap fun i' => blocks ⟨startA + k + i'.1, by omega⟩) =
            ((List.finRange k).take t.1).flatMap fun i' => [uB i', qOp (YB i')] := by
          have htk : (List.finRange k).take t.1 = (List.finRange t.1).map (fun i' => ⟨i'.1, by omega⟩) := by
            refine List.ext_getElem (by simp [Nat.le_of_lt t.isLt]) fun idx h1 h2 => ?_
            simp [List.getElem_take, List.getElem_finRange]
          rw [htk, List.flatMap_map]
          refine List.flatMap_congr fun i' _ => ?_
          have hi' : i'.1 < k := lt_trans i'.isLt ht
          dsimp only [blocks]
          rw [hω_B ⟨i'.1, hi'⟩]; rfl
        dsimp only [grBlockOut]
        rw [hmem_t, hsegA.1, hm0_eq, hopsA_eq, htake_eq, hωt]
      have hans_eq : grBlockAns enc ω ⟨startA + k + t.1, hbt_lt⟩ =
          enc (prefixProd (patchSpaced offset (bg t) X) ((YB t).1.1 + 1) (YB t).1.isLt) (YB t).2 := by
        dsimp only [grBlockAns]
        have hq1 : (ω ⟨startA + k + t.1, hbt_lt⟩).2.1.1 + 1 = (YB t).1.1 + 1 := by
          rw [hωt]; rfl
        have hq2 : (ω ⟨startA + k + t.1, hbt_lt⟩).2.2 = (YB t).2 := by rw [hωt]
        rw [hq2]; congr 1
        have hpref_congr : ∀ (m1 m2 : ℕ) (hm12 : m1 = m2) (h1 : m1 ≤ 2 ^ d) (h2 : m2 ≤ k * stride),
            prefixProd (grArrAfterUpdate ω ⟨startA + k + t.1, hbt_lt⟩) m1 h1 =
            prefixProd (patchSpaced offset (bg t) X) m2 h2 := by
          rintro m1 _ rfl; induction m1 with
          | zero => intro _ _; rfl
          | succ m' ih =>
            intro h1 h2; simp only [prefixProd]
            have hcast : (⟨m', h1⟩ : Fin (2 ^ d)) = (⟨m', h2⟩ : Fin (k * stride)).cast hkstr := Fin.ext rfl
            rw [ih (by omega) (by omega), hcast]
            exact congrArg _ (lem52_arr_eq hs j m pre QA UB X YB t ⟨m', h2⟩)
        exact hpref_congr _ _ hq1 _ (YB t).1.isLt
      unfold grBlockCorr; rw [hout_eq, hans_eq]
    have hbob_ge : c_v ≤ (Finset.univ.filter fun t : Fin k =>
        decide (P.bobOut t (fun i' => YB ⟨i'.1, by omega⟩)
          (P.trans t X (fun i' => YB ⟨i'.1, by omega⟩)) (YB t) =
          enc (prefixProd (patchSpaced offset (bg t) X) ((YB t).1.1 + 1) (YB t).1.isLt)
            (YB t).2) = true).card + p_v := by
      rw [hDS_corr_eq] at hcorr_ge
      have hsub_u : (Finset.univ.filter fun t : Fin k =>
          (D.step (qOp (YB t))).runOut ((D.step (uB t)).runMem
            (D.runListMem (((List.finRange k).take t.1).flatMap fun i' => [uB i', qOp (YB i')])
              (D.runListMem (opsA X) m0))) =
          enc (prefixProd (patchSpaced offset (bg t) X) ((YB t).1.1 + 1) (YB t).1.isLt)
            (YB t).2) ⊆
        (Finset.univ.filter fun t : Fin k =>
          decide (P.bobOut t (fun i' => YB ⟨i'.1, by omega⟩)
            (P.trans t X (fun i' => YB ⟨i'.1, by omega⟩)) (YB t) =
            enc (prefixProd (patchSpaced offset (bg t) X) ((YB t).1.1 + 1) (YB t).1.isLt)
              (YB t).2) = true) ∪
        (Finset.univ.filter fun t : Fin k =>
          P.bobOut t (fun i' => YB ⟨i'.1, by omega⟩)
            (P.trans t X (fun i' => YB ⟨i'.1, by omega⟩)) (YB t) ≠
            (D.step (qOp (YB t))).runOut ((D.step (uB t)).runMem
              (D.runListMem (((List.finRange k).take t.1).flatMap fun i' => [uB i', qOp (YB i')])
                (D.runListMem (opsA X) m0)))) := by
        intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          decide_eq_true_eq] at ht ⊢
        by_cases heq : P.bobOut t (fun i' => YB ⟨i'.1, by omega⟩)
            (P.trans t X (fun i' => YB ⟨i'.1, by omega⟩)) (YB t) =
            (D.step (qOp (YB t))).runOut ((D.step (uB t)).runMem
              (D.runListMem (((List.finRange k).take t.1).flatMap fun i' => [uB i', qOp (YB i')])
                (D.runListMem (opsA X) m0)))
        · exact Or.inl (heq.trans ht)
        · exact Or.inr heq
      have hcard := le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
      omega
    have hbob_real : (1 / 2 + δ_v - ε_v) * (k : ℝ) ≤
        ((Finset.univ.filter fun t : Fin k =>
          decide (P.bobOut t (fun i' => YB ⟨i'.1, by omega⟩)
            (P.trans t X (fun i' => YB ⟨i'.1, by omega⟩)) (YB t) =
            enc (prefixProd (patchSpaced offset (bg t) X) ((YB t).1.1 + 1) (YB t).1.isLt)
              (YB t).2) = true).card : ℝ) := by
      have hcast : (c_v : ℝ) ≤ ((Finset.univ.filter fun t : Fin k =>
          decide (P.bobOut t (fun i' => YB ⟨i'.1, by omega⟩)
            (P.trans t X (fun i' => YB ⟨i'.1, by omega⟩)) (YB t) =
            enc (prefixProd (patchSpaced offset (bg t) X) ((YB t).1.1 + 1) (YB t).1.isLt)
              (YB t).2) = true).card : ℝ) + (p_v : ℝ) := by exact_mod_cast hbob_ge
      have hrew : (1 / 2 + δ_v - ε_v) * (k : ℝ) = (c_v : ℝ) - (p_v : ℝ) := by
        dsimp only [δ_v, ε_v]; field_simp [hk_pos.ne']; ring
      linarith
    have hthresh : (1 / 2 + Real.sqrt (6 * ε + C_w * ε_v)) + u + 1 / Real.sqrt (k : ℝ) ≤
        1 / 2 + δ_v - ε_v := by
      have hsq_add : Real.sqrt (6 * ε + C_w * ε_v) ≤ Real.sqrt (6 * ε) + Real.sqrt (C_w * ε_v) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (6 * ε) + Real.sqrt (C_w * ε_v))]
        refine Real.sqrt_le_sqrt ?_
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hcross : 0 ≤ 2 * Real.sqrt (6 * ε) * Real.sqrt (C_w * ε_v) := by positivity
        linarith
      have hsq6 : Real.sqrt (6 * ε) ≤ 3 * Real.sqrt ε := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 6 ≤ 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg ε]
      have hsqCw : Real.sqrt (C_w * ε_v) = Real.sqrt C_w * Real.sqrt ε_v := Real.sqrt_mul hCw ε_v
      have h1k : 1 / Real.sqrt (k : ℝ) ≤ Real.sqrt ε := by
        rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
        exact Real.sqrt_le_sqrt hk_lb
      have hεv_sq : ε_v ≤ Real.sqrt ε_v := by
        have hεv_le1' : ε_v ≤ 1 := hεv_le1
        have h1 : ε_v ^ 2 ≤ ε_v := by nlinarith
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq hεv_nn] at h2
      have hsq_nn1 : 0 ≤ Real.sqrt C_w * Real.sqrt ε := by positivity
      have hsq_nn2 : 0 ≤ Real.sqrt ε_v := Real.sqrt_nonneg _
      dsimp only [u, β]; linarith
    have hmul := mul_le_mul_of_nonneg_right hthresh hk_pos.le
    linarith
  have hbud_ok : (((2 * w + 1) * p_v + k + 1 : ℕ) : ℝ) / ((k * s : ℕ) : ℝ) ≤ C_w * ε_v + 2 * ε := by
    have h1 : (((2 * w + 1) * p_v + k + 1 : ℕ) : ℝ) ≤
        C_w * (s : ℝ) * (p_v : ℝ) + 2 * (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hpv_nn : (0 : ℝ) ≤ p_v := Nat.cast_nonneg _
      have hm := mul_le_mul_of_nonneg_right hword hpv_nn
      push_cast at hm ⊢; linarith
    have hd := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((k * s : ℕ) : ℝ))
    have hrew : (C_w * (s : ℝ) * (p_v : ℝ) + 2 * (k : ℝ)) / ((k * s : ℕ) : ℝ) =
        C_w * ε_v + 2 * (1 / (s : ℝ)) := by
      dsimp only [ε_v]; push_cast; field_simp [hk_pos.ne', hs_pos.ne']
    linarith
  have h55 := awy18_lem55_oneway_online_lb hk2 hoff hs enc henc bg P hε hεv_nn hCw hu_nn
    hconcise hs_lb hk_lb hbud_ok
  refine le_trans ?_ h55
  unfold unifProb
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hEvent_sub) (by positivity)

/-- **`Lemma 5.2` (Bit-Reversal Group Range Subproblem Lower Bound):**
At any level `j : Fin d` (`r = d - 1 - j >= 1`, so `k = 2^r >= 2`) and node `m : Fin (2^j)`,
conditioned on any fixed prefix `pre` before `IA(j, m)`, the probability over `seg` in `IA cup IB`
that `|PA(j, m) cap PB(j, m)| <= p_v` AND `D` answers at least `c_v` of the `k` queries in `IB(j, m)`
correctly is at most `exp (-awy18ErrorFn beta eps delta_v eps_v * k)`, where
`beta = 4 + sqrt C_w` whenever `2 * w + 1 <= C_w * s`, `s <= (1 + eps) * log_2 |G|`,
`1 / s <= eps`, and `1 / k <= eps`. -/
theorem awy18_lem52_group_range_subproblem_lb
    {G Addr Word : Type} [Group G] [Fintype G] [DecidableEq G] [Nonempty G] [DecidableEq Addr]
    {d s w : ℕ} [NeZero s] (hs : 1 ≤ s)
    (enc : G → (Fin s → Bool)) (henc : Function.Injective enc)
    (encAddr : Addr → (Fin w → Bool)) (decAddr : (Fin w → Bool) → Addr)
    (hAddr : ∀ a, decAddr (encAddr a) = a)
    (encWord : Word → (Fin w → Bool)) (decWord : (Fin w → Bool) → Word)
    (hWord : ∀ v, decWord (encWord v) = v)
    (D : CellProbeDS (GroupRangeOp G (2 ^ d) s) Addr Word Bool)
    (j : Fin d) (hj_k : 1 ≤ d - 1 - j.1) (m : Fin (2 ^ j.1)) (c_v p_v : ℕ)
    {ε C_w : ℝ} (hε : 0 ≤ ε) (hCw : 0 ≤ C_w)
    (hconcise : (s : ℝ) ≤ (1 + ε) * (Real.log (Fintype.card G : ℝ) / Real.log 2))
    (hs_lb : 1 / (s : ℝ) ≤ ε) (hk_lb : 1 / ((2 ^ (d - 1 - j.1) : ℕ) : ℝ) ≤ ε)
    (hword : ((2 * w + 1 : ℕ) : ℝ) ≤ C_w * (s : ℝ))
    (pre : Fin (2 * m.1 * 2 ^ (d - 1 - j.1)) → GRBlock G d s) :
    let k := 2 ^ (d - 1 - j.1)
    let startA := 2 * m.1 * k
    let endB := (2 * m.1 + 2) * k
    let δ_v : ℝ := (c_v : ℝ) / (k : ℝ) - 1 / 2
    let ε_v : ℝ := (p_v : ℝ) / (k : ℝ)
    let β : ℝ := 4 + Real.sqrt C_w
    let blockProbes (ω : Fin (2 ^ d) → GRBlock G d s) : Fin (2 ^ d) → Finset Addr :=
      D.blockProbes (fun i => grBlockOps d s i (ω i))
    unifProb (fun seg : Fin (2 * k) → GRBlock G d s =>
      let ω : Fin (2 ^ d) → GRBlock G d s := fun i =>
        if hi : i.1 < startA then pre ⟨i.1, hi⟩
        else if hseg : i.1 < endB then
          seg ⟨i.1 - startA, by
            have hstep : endB = startA + 2 * k := by dsimp only [startA, endB]; ring
            have h1 : startA ≤ i.1 := Nat.le_of_not_lt hi
            exact Nat.sub_lt_left_of_lt_add h1 (hstep ▸ hseg)⟩
        else (1, (⟨0, by positivity⟩, ⟨0, hs⟩))
      (infoTreePA d (blockProbes ω) j m ∩ infoTreePB d (blockProbes ω) j m).card ≤ p_v ∧
      c_v ≤ ∑ b ∈ infoTreeIB d j m, grBlockCorr D enc ω b) ≤
    Real.exp (-awy18ErrorFn β ε δ_v ε_v * (k : ℝ)) := by
  classical
  dsimp only
  let r : ℕ := d - 1 - j.1
  let k : ℕ := 2 ^ r
  let stride : ℕ := 2 ^ (j.1 + 1)
  let δ_v : ℝ := (c_v : ℝ) / (k : ℝ) - 1 / 2
  let ε_v : ℝ := (p_v : ℝ) / (k : ℝ)
  let β : ℝ := 4 + Real.sqrt C_w
  let Y := Fin (2 ^ d) × Fin s
  have hk_pos : (0 : ℝ) < k := by positivity
  -- Trivial case: `delta_v - beta * sqrt eps_v - beta * sqrt eps <= 0` -> `awy18ErrorFn = 0`, RHS = `1`
  by_cases hu_pos : δ_v - β * Real.sqrt ε_v - β * Real.sqrt ε ≤ 0
  · have h0 : awy18ErrorFn β ε δ_v ε_v = 0 := by
      unfold awy18ErrorFn; rw [max_eq_left hu_pos]; ring
    rw [h0]; simp only [neg_zero, zero_mul, Real.exp_zero]
    exact (unifProb_bounds _).2
  push Not at hu_pos
  -- If `c_v > k`, the event is empty!
  by_cases hc_gt : k < c_v
  · refine le_trans (le_of_eq ?_) (Real.exp_pos _).le
    unfold unifProb; rw [div_eq_zero_iff]; left
    exact_mod_cast Finset.card_eq_zero.mpr (by
      ext seg; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨_, hcle⟩
      have hle_k : c_v ≤ k :=
        calc c_v ≤ _ := hcle
          _ ≤ ∑ _b ∈ infoTreeIB d j m, 1 := Finset.sum_le_sum fun b _ => by
                unfold grBlockCorr; split_ifs <;> omega
          _ = (infoTreeIB d j m).card := by simp
          _ = k := card_infoTreeIB d j m
      omega)
  push Not at hc_gt
  have hδv_le : δ_v ≤ 1 / 2 := by
    dsimp only [δ_v]; rw [sub_le_iff_le_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    exact (div_le_one hk_pos).mpr (by exact_mod_cast hc_gt)
  have hεv_le1 : ε_v ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hsq1 : 1 ≤ Real.sqrt ε_v := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hgt.le
    have hβ4 : 4 ≤ β := by dsimp only [β]; linarith [Real.sqrt_nonneg C_w]
    have hsqe : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
    nlinarith
  -- Decompose `seg : Fin (2 * k) -> GRBlock G d s` into `((Q_A, U_B), (X, Y_B))` via `lem52SegEquiv`!
  let eSeg := lem52SegEquiv (G := G) (s := s) j
  let u := δ_v - β * Real.sqrt ε_v - β * Real.sqrt ε
  have hu_nn : 0 ≤ u := hu_pos.le
  have hRHS_eq : Real.exp (-awy18ErrorFn β ε δ_v ε_v * (k : ℝ)) = Real.exp (-(u ^ 2 * (k : ℝ))) := by
    unfold awy18ErrorFn; rw [max_eq_right hu_nn]; ring_nf
  rw [hRHS_eq]
  let Event (seg : Fin (2 * k) → GRBlock G d s) : Prop :=
    let ω := lem52MkOmega hs j m pre seg
    (infoTreePA d (D.blockProbes fun i => grBlockOps d s i (ω i)) j m ∩
      infoTreePB d (D.blockProbes fun i => grBlockOps d s i (ω i)) j m).card ≤ p_v ∧
    c_v ≤ ∑ b ∈ infoTreeIB d j m, grBlockCorr D enc ω b
  have hprob_avg : unifProb Event =
      unifExpect (fun fix : (Fin k → Y) × (Fin k → G) =>
        unifProb (fun xy : (Fin k → G) × (Fin k → Fin (k * stride) × Fin s) =>
          Event (eSeg.symm (fix, xy)))) := by
    unfold unifProb unifExpect
    rw [Fintype.card_congr eSeg, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
      mul_comm (Fintype.card ((Fin k → G) × (Fin k → Fin (k * stride) × Fin s)) : ℝ)]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    have hsum_e : ∑ seg : Fin (2 * k) → GRBlock G d s, ((if Event seg then 1 else 0 : ℕ) : ℝ) =
        ∑ z : ((Fin k → Y) × (Fin k → G)) × ((Fin k → G) × (Fin k → Fin (k * stride) × Fin s)),
          ((if Event (eSeg.symm z) then 1 else 0 : ℕ) : ℝ) :=
      Fintype.sum_equiv eSeg _ _ fun seg => by simp [eSeg.symm_apply_apply]
    rw [hsum_e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun fix _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
  have hev_eq : unifProb (fun seg : Fin (2 * k) → GRBlock G d s =>
      let ω : Fin (2 ^ d) → GRBlock G d s := fun i =>
        if hi : i.1 < 2 * m.1 * k then pre ⟨i.1, hi⟩
        else if hseg : i.1 < (2 * m.1 + 2) * k then
          seg ⟨i.1 - 2 * m.1 * k, by
            have hstep : (2 * m.1 + 2) * k = 2 * m.1 * k + 2 * k := by ring
            have h1 : 2 * m.1 * k ≤ i.1 := Nat.le_of_not_lt hi
            exact Nat.sub_lt_left_of_lt_add h1 (hstep ▸ hseg)⟩
        else (1, (⟨0, by positivity⟩, ⟨0, hs⟩))
      (infoTreePA d (D.blockProbes fun i => grBlockOps d s i (ω i)) j m ∩
        infoTreePB d (D.blockProbes fun i => grBlockOps d s i (ω i)) j m).card ≤ p_v ∧
      c_v ≤ ∑ b ∈ infoTreeIB d j m, grBlockCorr D enc ω b) = unifProb Event := rfl
  rw [hev_eq, hprob_avg]
  refine le_trans (unifExpect_le_of_le (g := fun _ => Real.exp (-(u ^ 2 * (k : ℝ)))) ?_)
    (le_of_eq (unifExpect_const _))
  rintro ⟨QA, UB⟩
  exact lem52_fixed_fiber_ub hs enc henc encAddr decAddr hAddr encWord decWord hWord D j hj_k m
    c_v p_v hε hCw hconcise hs_lb hk_lb hword pre hu_nn hεv_le1 QA UB

private theorem thm12_filler_indep
    {G Addr Word : Type} [Group G] [Fintype G] [DecidableEq G] [Nonempty G] [DecidableEq Addr]
    {d s : ℕ} [NeZero s] (hs : 1 ≤ s) (enc : G → (Fin s → Bool))
    (D : CellProbeDS (GroupRangeOp G (2 ^ d) s) Addr Word Bool)
    (j : Fin d) (m : Fin (2 ^ j.1)) (c_v p_v : ℕ)
    (pre : Fin (2 * m.1 * 2 ^ (d - 1 - j.1)) → GRBlock G d s) :
    let k_j := 2 ^ (d - 1 - j.1)
    let fill1 : GRBlock G d s := Classical.arbitrary (GRBlock G d s)
    let fill2 : GRBlock G d s := (1, (⟨0, by positivity⟩, ⟨0, hs⟩))
    let mkOm (fill : GRBlock G d s) (seg : Fin (2 * k_j) → GRBlock G d s) :
        Fin (2 ^ d) → GRBlock G d s := fun i =>
      if hi : i.1 < 2 * m.1 * k_j then pre ⟨i.1, hi⟩
      else if hseg : i.1 < (2 * m.1 + 2) * k_j then
        seg ⟨i.1 - 2 * m.1 * k_j, by
          have hstep : (2 * m.1 + 2) * k_j = 2 * m.1 * k_j + 2 * k_j := by ring
          omega⟩
      else fill
    unifProb (fun seg : Fin (2 * k_j) → GRBlock G d s =>
      let ω := mkOm fill1 seg
      (infoTreePA d (D.blockProbes fun i => grBlockOps d s i (ω i)) j m ∩
        infoTreePB d (D.blockProbes fun i => grBlockOps d s i (ω i)) j m).card ≤ p_v ∧
      c_v ≤ ∑ b ∈ infoTreeIB d j m, grBlockCorr D enc ω b) =
    unifProb (fun seg : Fin (2 * k_j) → GRBlock G d s =>
      let ω := mkOm fill2 seg
      (infoTreePA d (D.blockProbes fun i => grBlockOps d s i (ω i)) j m ∩
        infoTreePB d (D.blockProbes fun i => grBlockOps d s i (ω i)) j m).card ≤ p_v ∧
      c_v ≤ ∑ b ∈ infoTreeIB d j m, grBlockCorr D enc ω b) := by
  dsimp only
  let k_j := 2 ^ (d - 1 - j.1)
  unfold unifProb; congr 3; ext seg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  let ω₁ : Fin (2 ^ d) → GRBlock G d s := fun i =>
    if hi : i.1 < 2 * m.1 * k_j then pre ⟨i.1, hi⟩
    else if hseg : i.1 < (2 * m.1 + 2) * k_j then
      seg ⟨i.1 - 2 * m.1 * k_j, by
        have hstep : (2 * m.1 + 2) * k_j = 2 * m.1 * k_j + 2 * k_j := by ring
        omega⟩
    else Classical.arbitrary (GRBlock G d s)
  let ω₂ : Fin (2 ^ d) → GRBlock G d s := fun i =>
    if hi : i.1 < 2 * m.1 * k_j then pre ⟨i.1, hi⟩
    else if hseg : i.1 < (2 * m.1 + 2) * k_j then
      seg ⟨i.1 - 2 * m.1 * k_j, by
        have hstep : (2 * m.1 + 2) * k_j = 2 * m.1 * k_j + 2 * k_j := by ring
        omega⟩
    else (1, (⟨0, by positivity⟩, ⟨0, hs⟩))
  have hagree : ∀ i : Fin (2 ^ d), i.1 < (2 * m.1 + 2) * k_j → ω₁ i = ω₂ i := fun i hi => by
    dsimp only [ω₁, ω₂]; by_cases h1 : i.1 < 2 * m.1 * k_j <;> simp [h1, hi]
  have hPA_eq : infoTreePA d (D.blockProbes fun i => grBlockOps d s i (ω₁ i)) j m =
      infoTreePA d (D.blockProbes fun i => grBlockOps d s i (ω₂ i)) j m :=
    Finset.biUnion_congr rfl fun b hb => by
      have hb_lt : b.1 < (2 * m.1 + 2) * k_j := by
        have := (Finset.mem_filter.mp hb).2.2; dsimp only [k_j] at *; nlinarith
      unfold CellProbeDS.blockProbes
      rw [memAfterBlocks_congr D _ _ b.1 (Nat.le_of_lt b.isLt) fun i hi => by
        rw [hagree i (by omega)]]
      dsimp only; rw [hagree b hb_lt]
  have hPB_eq : infoTreePB d (D.blockProbes fun i => grBlockOps d s i (ω₁ i)) j m =
      infoTreePB d (D.blockProbes fun i => grBlockOps d s i (ω₂ i)) j m :=
    Finset.biUnion_congr rfl fun b hb => by
      have hb_lt : b.1 < (2 * m.1 + 2) * k_j := (Finset.mem_filter.mp hb).2.2
      unfold CellProbeDS.blockProbes
      rw [memAfterBlocks_congr D _ _ b.1 (Nat.le_of_lt b.isLt) fun i hi => by
        rw [hagree i (by omega)]]
      dsimp only; rw [hagree b hb_lt]
  have hcorr_eq : ∑ b ∈ infoTreeIB d j m, grBlockCorr D enc ω₁ b =
      ∑ b ∈ infoTreeIB d j m, grBlockCorr D enc ω₂ b :=
    Finset.sum_congr rfl fun b hb => by
      have hb_lt : b.1 < (2 * m.1 + 2) * k_j := (Finset.mem_filter.mp hb).2.2
      have hout : grBlockOut D ω₁ b = grBlockOut D ω₂ b := by
        unfold grBlockOut; dsimp only
        rw [memAfterBlocks_congr D _ _ b.1 (Nat.le_of_lt b.isLt) fun i hi => by
          rw [hagree i (by omega)], hagree b hb_lt]
      have hans : grBlockAns enc ω₁ b = grBlockAns enc ω₂ b := by
        unfold grBlockAns grArrAfterUpdate
        have harr : (fun idx : Fin (2 ^ d) => if (bitRev d idx).1 ≤ b.1 then
              (ω₁ (bitRev d idx)).1 else 1) =
            (fun idx : Fin (2 ^ d) => if (bitRev d idx).1 ≤ b.1 then
              (ω₂ (bitRev d idx)).1 else 1) :=
          funext fun idx => by
            split_ifs with hle
            · exact congrArg Prod.fst (hagree _ (by omega))
            · rfl
        rw [harr]
        exact congrArg (fun x : GRBlock G d s =>
          enc (prefixProd (fun idx : Fin (2 ^ d) =>
            if (bitRev d idx).1 ≤ b.1 then (ω₂ (bitRev d idx)).1 else 1)
            (x.2.1.1 + 1) x.2.1.isLt) x.2.2) (hagree b hb_lt)
      unfold grBlockCorr; rw [hout, hans]
  exact and_congr (by rw [hPA_eq, hPB_eq]) (by rw [hcorr_eq])

/-- **`Theorem 1.2` (Deterministic Group Range Exponential-Decay Cell-Probe Lower Bound,
ECCC `Theorem 1.1`):**
Over `n = 2 ^ d` uniformly random bit-reversal Group Range blocks (`1 <= L <= d - 1`, so every
top-`L` subproblem has `k_j >= 2` blocks), for any deterministic cell-probe data structure `D` with
`w`-bit addresses/words (`2 * w + 1 <= C_w * s`, `s <= (1 + eps) * log_2 |G|`, `1 / s <= eps`,
`1 / 2^(d - L) <= eps`), letting `beta = 4 + sqrt C_w`:
`Pr[totalProbes <= eps * n * d /\ totalCorrect >= (1 / 2 + delta) * n] <=`
`L * ((n + 1) * (floor(eps * n * d) + 1)) ^ (2 ^ (L - 1)) *`
`exp (-awy18ErrorFn beta eps (delta - 1 / sqrt L) (2 * eps * d / L) * (n / 2))`. -/
theorem awy18_thm12_group_range_cell_probe_lb
    {G Addr Word : Type} [Group G] [Fintype G] [DecidableEq G] [Nonempty G] [DecidableEq Addr]
    {d L s w : ℕ} [NeZero s] (hL1 : 1 ≤ L) (hLd : L + 1 ≤ d) (hs : 1 ≤ s)
    (enc : G → (Fin s → Bool)) (henc : Function.Injective enc)
    (encAddr : Addr → (Fin w → Bool)) (decAddr : (Fin w → Bool) → Addr)
    (hAddr : ∀ a, decAddr (encAddr a) = a)
    (encWord : Word → (Fin w → Bool)) (decWord : (Fin w → Bool) → Word)
    (hWord : ∀ v, decWord (encWord v) = v)
    (D : CellProbeDS (GroupRangeOp G (2 ^ d) s) Addr Word Bool)
    {δ ε C_w : ℝ} (hε : 0 ≤ ε) (hCw : 0 ≤ C_w)
    (hconcise : (s : ℝ) ≤ (1 + ε) * (Real.log (Fintype.card G : ℝ) / Real.log 2))
    (hs_lb : 1 / (s : ℝ) ≤ ε) (hkL_lb : 1 / ((2 ^ (d - L) : ℕ) : ℝ) ≤ ε)
    (hword : ((2 * w + 1 : ℕ) : ℝ) ≤ C_w * (s : ℝ)) :
    let n : ℕ := 2 ^ d
    let B : ℕ := ⌊ε * (n : ℝ) * (d : ℝ)⌋₊
    let β : ℝ := 4 + Real.sqrt C_w
    unifProb (fun ω : Fin n → GRBlock G d s =>
      ((∑ b : Fin n, D.blockProbeCount (fun i => grBlockOps d s i (ω i)) b : ℕ) : ℝ) ≤
        ε * (n : ℝ) * (d : ℝ) ∧
      (1 / 2 + δ) * (n : ℝ) ≤ ((∑ b : Fin n, grBlockCorr D enc ω b : ℕ) : ℝ)) ≤
    (L : ℝ) * (((n + 1) * (B + 1) : ℕ) : ℝ) ^ (2 ^ (L - 1)) *
      Real.exp (-awy18ErrorFn β ε (δ - 1 / Real.sqrt (L : ℝ)) (2 * ε * (d : ℝ) / (L : ℝ)) *
        ((n : ℝ) / 2)) := by
  dsimp only
  let n : ℕ := 2 ^ d
  set β : ℝ := 4 + Real.sqrt C_w
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  -- Step 1: `blockProbes.card <= blockProbeCount`, so total-probe event implies distinct-probe event
  have hsub_ev :
      Finset.univ.filter (fun ω : Fin n → GRBlock G d s =>
        ((∑ b : Fin n, D.blockProbeCount (fun i => grBlockOps d s i (ω i)) b : ℕ) : ℝ) ≤
          ε * (n : ℝ) * (d : ℝ) ∧
        (1 / 2 + δ) * (n : ℝ) ≤ ((∑ b : Fin n, grBlockCorr D enc ω b : ℕ) : ℝ)) ⊆
      Finset.univ.filter (fun ω : Fin n → GRBlock G d s =>
        ((∑ b : Fin n, (D.blockProbes (fun i => grBlockOps d s i (ω i)) b).card : ℕ) : ℝ) ≤
          ε * (n : ℝ) * (d : ℝ) ∧
        (1 / 2 + δ) * (n : ℝ) ≤ ((∑ b : Fin n, grBlockCorr D enc ω b : ℕ) : ℝ)) := by
    intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    refine ⟨le_trans ?_ hω.1, hω.2⟩
    exact_mod_cast Finset.sum_le_sum fun b _ => D.card_blockProbes_le _ b
  have hp_le : unifProb (fun ω : Fin n → GRBlock G d s =>
        ((∑ b : Fin n, D.blockProbeCount (fun i => grBlockOps d s i (ω i)) b : ℕ) : ℝ) ≤
          ε * (n : ℝ) * (d : ℝ) ∧
        (1 / 2 + δ) * (n : ℝ) ≤ ((∑ b : Fin n, grBlockCorr D enc ω b : ℕ) : ℝ)) ≤
      unifProb (fun ω : Fin n → GRBlock G d s =>
        ((∑ b : Fin n, (D.blockProbes (fun i => grBlockOps d s i (ω i)) b).card : ℕ) : ℝ) ≤
          ε * (n : ℝ) * (d : ℝ) ∧
        (1 / 2 + δ) * (n : ℝ) ≤ ((∑ b : Fin n, grBlockCorr D enc ω b : ℕ) : ℝ)) := by
    unfold unifProb
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_ev) (by positivity)
  -- Step 2: Invoke `awy18_thm51_level_reduction` with `qb = 1` and `g = awy18ErrorFn beta eps`
  have h51 := awy18_thm51_level_reduction (Block := GRBlock G d s) (Addr := Addr)
    (d := d) (L := L) (qb := 1) (δ := δ) (ε := ε) hL1 (by omega) le_rfl
    (fun ω => D.blockProbes fun i => grBlockOps d s i (ω i))
    (fun ω => grBlockCorr D enc ω)
    (fun ω b => by unfold grBlockCorr; split_ifs <;> omega)
    (fun b ω₁ ω₂ hag => by
      unfold CellProbeDS.blockProbes
      rw [memAfterBlocks_congr D _ _ b.1 (Nat.le_of_lt b.isLt) fun i hi => by
        rw [hag i (Nat.le_of_lt hi)]]
      dsimp only; rw [hag b le_rfl])
    (fun b ω₁ ω₂ hag => by
      have hout : grBlockOut D ω₁ b = grBlockOut D ω₂ b := by
        unfold grBlockOut; dsimp only
        rw [memAfterBlocks_congr D _ _ b.1 (Nat.le_of_lt b.isLt) fun i hi => by
          rw [hag i (Nat.le_of_lt hi)], hag b le_rfl]
      have hans : grBlockAns enc ω₁ b = grBlockAns enc ω₂ b := by
        unfold grBlockAns grArrAfterUpdate
        have harr : (fun idx : Fin (2 ^ d) => if (bitRev d idx).1 ≤ b.1 then (ω₁ (bitRev d idx)).1 else 1) =
            (fun idx : Fin (2 ^ d) => if (bitRev d idx).1 ≤ b.1 then (ω₂ (bitRev d idx)).1 else 1) :=
          funext fun idx => by split_ifs with hle <;> [exact congrArg Prod.fst (hag _ hle); rfl]
        rw [harr]
        exact congrArg (fun x : GRBlock G d s =>
          enc (prefixProd (fun idx : Fin (2 ^ d) =>
            if (bitRev d idx).1 ≤ b.1 then (ω₂ (bitRev d idx)).1 else 1)
            (x.2.1.1 + 1) x.2.1.isLt) x.2.2) (hag b le_rfl)
      unfold grBlockCorr; rw [hout, hans])
    (awy18ErrorFn β ε)
    (fun hx hy _ => awy18ErrorFn_mono hβ hx hy)
    (fun s' hs' x y hy => awy18ErrorFn_jensen_avg s' hs' hβ x y hy)
    hε
    (fun j m c_v p_v pre => by
      have hj_k : 1 ≤ d - 1 - j.1 := by have := j.isLt; omega
      have hk_ge : 2 ^ (d - L) ≤ 2 ^ (d - 1 - j.1) :=
        Nat.pow_le_pow_right (by decide) (by have := j.isLt; omega)
      have hk_lb : 1 / ((2 ^ (d - 1 - j.1) : ℕ) : ℝ) ≤ ε :=
        le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk_ge)) hkL_lb
      have h52 := awy18_lem52_group_range_subproblem_lb hs enc henc encAddr decAddr hAddr
        encWord decWord hWord D ⟨j.1, by have := j.isLt; omega⟩ hj_k m c_v p_v hε hCw
        hconcise hs_lb hk_lb hword pre
      simp only [mul_one] at h52 ⊢
      exact le_trans (le_of_eq (thm12_filler_indep hs enc D ⟨j.1, by have := j.isLt; omega⟩ m c_v p_v pre)) h52)
  simp only [mul_one] at h51
  exact le_trans hp_le (by simpa only [n] using h51)

/-- **`Theorem 1.2` (Randomized Cell-Probe Lower Bound via Yao Averaging):**
The exact exponential-decay lower bound of `awy18_thm12_group_range_cell_probe_lb` holds
verbatim for any randomized cell-probe data structure `R_D : RandCellProbeDS R ...` over any
finite random seed type `R`. -/
theorem awy18_thm12_rand_group_range_cell_probe_lb
    {R G Addr Word : Type} [Fintype R] [Nonempty R]
    [Group G] [Fintype G] [DecidableEq G] [Nonempty G] [DecidableEq Addr]
    {d L s w : ℕ} [NeZero s] (hL1 : 1 ≤ L) (hLd : L + 1 ≤ d) (hs : 1 ≤ s)
    (enc : G → (Fin s → Bool)) (henc : Function.Injective enc)
    (encAddr : Addr → (Fin w → Bool)) (decAddr : (Fin w → Bool) → Addr)
    (hAddr : ∀ a, decAddr (encAddr a) = a)
    (encWord : Word → (Fin w → Bool)) (decWord : (Fin w → Bool) → Word)
    (hWord : ∀ v, decWord (encWord v) = v)
    (RD : RandCellProbeDS R (GroupRangeOp G (2 ^ d) s) Addr Word Bool)
    {δ ε C_w : ℝ} (hε : 0 ≤ ε) (hCw : 0 ≤ C_w)
    (hconcise : (s : ℝ) ≤ (1 + ε) * (Real.log (Fintype.card G : ℝ) / Real.log 2))
    (hs_lb : 1 / (s : ℝ) ≤ ε) (hkL_lb : 1 / ((2 ^ (d - L) : ℕ) : ℝ) ≤ ε)
    (hword : ((2 * w + 1 : ℕ) : ℝ) ≤ C_w * (s : ℝ)) :
    let n : ℕ := 2 ^ d
    let B : ℕ := ⌊ε * (n : ℝ) * (d : ℝ)⌋₊
    let β : ℝ := 4 + Real.sqrt C_w
    unifProb (fun rω : R × (Fin n → GRBlock G d s) =>
      ((∑ b : Fin n, (RD rω.1).blockProbeCount (fun i => grBlockOps d s i (rω.2 i)) b : ℕ) : ℝ) ≤
        ε * (n : ℝ) * (d : ℝ) ∧
      (1 / 2 + δ) * (n : ℝ) ≤ ((∑ b : Fin n, grBlockCorr (RD rω.1) enc rω.2 b : ℕ) : ℝ)) ≤
    (L : ℝ) * (((n + 1) * (B + 1) : ℕ) : ℝ) ^ (2 ^ (L - 1)) *
      Real.exp (-awy18ErrorFn β ε (δ - 1 / Real.sqrt (L : ℝ)) (2 * ε * (d : ℝ) / (L : ℝ)) *
        ((n : ℝ) / 2)) := by
  dsimp only
  have havg : unifProb (fun rω : R × (Fin (2 ^ d) → GRBlock G d s) =>
        ((∑ b : Fin (2 ^ d), (RD rω.1).blockProbeCount (fun i => grBlockOps d s i (rω.2 i)) b : ℕ) : ℝ) ≤
          ε * ((2 ^ d : ℕ) : ℝ) * (d : ℝ) ∧
        (1 / 2 + δ) * ((2 ^ d : ℕ) : ℝ) ≤ ((∑ b : Fin (2 ^ d), grBlockCorr (RD rω.1) enc rω.2 b : ℕ) : ℝ)) =
      unifExpect (fun r : R => unifProb (fun ω : Fin (2 ^ d) → GRBlock G d s =>
        ((∑ b : Fin (2 ^ d), (RD r).blockProbeCount (fun i => grBlockOps d s i (ω i)) b : ℕ) : ℝ) ≤
          ε * ((2 ^ d : ℕ) : ℝ) * (d : ℝ) ∧
        (1 / 2 + δ) * ((2 ^ d : ℕ) : ℝ) ≤ ((∑ b : Fin (2 ^ d), grBlockCorr (RD r) enc ω b : ℕ) : ℝ))) := by
    unfold unifProb unifExpect
    rw [Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
      mul_comm (Fintype.card (Fin (2 ^ d) → GRBlock G d s) : ℝ)]
    congr 1; rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => by rw [Finset.card_filter, Nat.cast_sum]
  rw [havg]
  refine le_trans (unifExpect_le_of_le fun r =>
    awy18_thm12_group_range_cell_probe_lb hL1 hLd hs enc henc encAddr decAddr hAddr
      encWord decWord hWord (RD r) hε hCw hconcise hs_lb hkL_lb hword)
    (le_of_eq (unifExpect_const _))

end GroupRangeLowerBound

/-! ## Section 2: Groups vs. Monoids Separation (`Theorem 1.5` / ECCC `Theorem 1.4`) -/

section MonoidRangeSeparation

/-- The AWY18 zero-singleton-star monoid `G_{m + 2}` (`Appendix A.1`, Table 1):
`zero` is the identity, `single x` represents singleton `x : Fin m`, and `star` is the absorbing
product of any two or more non-zero elements. -/
inductive AWYMonoid (m : ℕ) : Type where
  | zero : AWYMonoid m
  | single (x : Fin m) : AWYMonoid m
  | star : AWYMonoid m
  deriving DecidableEq

/-- Multiplication on `AWYMonoid m`. -/
def AWYMonoid.mul {m : ℕ} : AWYMonoid m → AWYMonoid m → AWYMonoid m
  | .zero, y => y
  | x, .zero => x
  | _, _ => .star

instance {m : ℕ} : Monoid (AWYMonoid m) where
  mul := AWYMonoid.mul
  one := .zero
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl

/-- `AWYMonoid m` is genuinely non-invertible (`star` has no right inverse). -/
theorem awyMonoid_not_group (m : ℕ) (x : AWYMonoid m) : AWYMonoid.star * x ≠ 1 := by
  cases x <;> intro h <;> cases h

/-- Capped non-zero count in `Fin 3` (`0` for `zero`, `1` for `single`, `2` for `star`). -/
def awyCount {m : ℕ} : AWYMonoid m → Fin 3
  | .zero => 0
  | .single _ => 1
  | .star => 2

/-- Operations of the Monoid Range problem over `M` on an array of length `n`. -/
inductive MonoidRangeOp (M : Type) (n : ℕ) : Type where
  | update (idx : Fin n) (val : M) : MonoidRangeOp M n
  | rangeQuery (l r : Fin n) (hlr : l.1 ≤ r.1) : MonoidRangeOp M n

/-- Address of a node at depth `lvl : Fin (h + 1)` and horizontal index `u : Fin (B ^ lvl)` in a
complete `B`-ary segment tree of height `h` over `B ^ h` leaves. -/
abbrev SegTreeAddr (B h : ℕ) := (lvl : Fin (h + 1)) × Fin (B ^ lvl.1)

/-- Word stored at each node of the `B`-ary segment tree:
Part (1) is the `Fin B -> Fin 3` child-count summary (`O(B)` bits);
Part (2) is the subtree monoid product in `AWYMonoid m` (`O(log m)` bits). -/
abbrev SegTreeWord (B m : ℕ) := (Fin B → Fin 3) × AWYMonoid m

/-- Sum of capped counts `(f c).1` over a range of children `c in [a, b)`. -/
def childCountSum {B : ℕ} (f : Fin B → Fin 3) (a b : ℕ) : ℕ :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin B => a ≤ c.1 ∧ c.1 < b), (f c).1

/-- Find the first child `c in [a, b)` with `f c = 1` (used when `childCountSum f a b = 1`). -/
def findUniqueChild {B : ℕ} (f : Fin B → Fin 3) (a b : ℕ) : Option (Fin B) :=
  (List.finRange B).find? fun c => decide (a ≤ c.1 ∧ c.1 < b ∧ f c = 1)

/-- Segment product splitting identity: `segProd arr a (l1 + l2) = segProd arr a l1 * segProd arr (a + l1) l2`. -/
theorem segProd_add {M : Type} [Monoid M] {n : ℕ} (arr : Fin n → M) (a l₁ : ℕ) :
    ∀ (l₂ : ℕ) (h : a + (l₁ + l₂) ≤ n),
      segProd arr a (l₁ + l₂) h =
        segProd arr a l₁ (by omega) * segProd arr (a + l₁) l₂ (by omega)
  | 0, _ => by simp [segProd]
  | l₂ + 1, h => by
    have ih := segProd_add arr a l₁ l₂ (by omega)
    have hidx : a + (l₁ + l₂) = a + l₁ + l₂ := by omega
    change segProd arr a (l₁ + l₂) (by omega) * arr ⟨a + (l₁ + l₂), by omega⟩ =
      segProd arr a l₁ (by omega) * (segProd arr (a + l₁) l₂ (by omega) * arr ⟨a + l₁ + l₂, by omega⟩)
    rw [ih, mul_assoc]; congr 2; exact congrArg arr (Fin.ext hidx)

/-- Exact product of a list of `AWYMonoid m` values is determined by their capped counts `awyCount`. -/
theorem awyMonoid_list_prod_summary {m : ℕ} :
    ∀ (L : List (AWYMonoid m)),
      ((L.map (fun x => (awyCount x).1)).sum = 0 → L.prod = .zero) ∧
      (2 ≤ (L.map (fun x => (awyCount x).1)).sum → L.prod = .star) ∧
      ((L.map (fun x => (awyCount x).1)).sum = 1 →
        ∀ x ∈ L, awyCount x = 1 → L.prod = x)
  | [] => by simp; rfl
  | a :: rest => by
    rcases awyMonoid_list_prod_summary rest with ⟨h0, h2, h1⟩
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    refine ⟨fun hs0 => ?_, fun hs2 => ?_, fun hs1 x hx hcx => ?_⟩
    · have ha0 : (awyCount a).1 = 0 := by omega
      have hr0 : (rest.map fun x => (awyCount x).1).sum = 0 := by omega
      have ha : a = .zero := by cases a <;> simp [awyCount] at ha0 ⊢
      rw [ha, h0 hr0]; rfl
    · cases a with
      | zero =>
        simp only [awyCount, Fin.val_zero, zero_add] at hs2
        rw [h2 hs2]; rfl
      | single v =>
        have h1 : (awyCount (AWYMonoid.single v)).1 = 1 := rfl
        rw [h1] at hs2
        have hpos : 1 ≤ (rest.map fun x => (awyCount x).1).sum := by omega
        have hne : rest.prod ≠ .zero := by
          intro hrz
          have hall0 : ∀ (L : List (AWYMonoid m)), L.prod = .zero → ∀ y ∈ L, y = .zero := by
            intro L; induction L with
            | nil => intro _ _ h; cases h
            | cons y ys ihy =>
              intro hprod z hz
              simp only [List.prod_cons] at hprod
              have hy0 : y = .zero ∧ ys.prod = .zero := by
                cases y <;> cases hys : ys.prod <;> simp_all [HMul.hMul, Mul.mul, AWYMonoid.mul]
              rcases List.mem_cons.mp hz with rfl | hmem
              · exact hy0.1
              · exact ihy hy0.2 z hmem
          have hsum0 : (rest.map fun x => (awyCount x).1).sum = 0 := by
            refine List.sum_eq_zero fun t ht => ?_
            rcases List.mem_map.mp ht with ⟨y, hy, rfl⟩
            rw [hall0 rest hrz y hy]; rfl
          omega
        cases hrp : rest.prod
        · exact (hne hrp).elim
        · rfl
        · rfl
      | star => cases rest.prod <;> rfl
    · cases a with
      | zero =>
        simp only [awyCount, Fin.val_zero, zero_add] at hs1
        rcases List.mem_cons.mp hx with rfl | hmem
        · cases hcx
        · rw [h1 hs1 x hmem hcx]; rfl
      | single v =>
        have h1 : (awyCount (AWYMonoid.single v)).1 = 1 := rfl
        rw [h1] at hs1
        have hr0 : (rest.map fun x => (awyCount x).1).sum = 0 := by omega
        rw [h0 hr0]
        rcases List.mem_cons.mp hx with rfl | hmem
        · rfl
        · exfalso
          have hle : (awyCount x).1 ≤ (rest.map fun y => (awyCount y).1).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨x, hmem, rfl⟩)
          rw [hcx] at hle; simp at hle; omega
      | star =>
        have h2' : (awyCount (AWYMonoid.star (m := m))).1 = 2 := rfl
        rw [h2'] at hs1; omega

/-- **Segment-Tree Memory Invariant (`SegTreeInv arr mem`):**
Every node stores the exact `AWYMonoid` product of its covered interval and the `Fin 3` count
summary of its `B` children. -/
def SegTreeInv {B h m : ℕ} (arr : Fin (B ^ h) → AWYMonoid m)
    (mem : SegTreeAddr B h → SegTreeWord B m) : Prop :=
  (∀ (lvl : Fin (h + 1)) (u : Fin (B ^ lvl.1)),
    (mem ⟨lvl, u⟩).2 = segProd arr (u.1 * B ^ (h - lvl.1)) (B ^ (h - lvl.1)) (by
      have hu := u.isLt
      have hpow : B ^ lvl.1 * B ^ (h - lvl.1) = B ^ h := by
        rw [← pow_add, Nat.add_sub_of_le (by have := lvl.isLt; omega)]
      calc u.1 * B ^ (h - lvl.1) + B ^ (h - lvl.1) = (u.1 + 1) * B ^ (h - lvl.1) := by ring
        _ ≤ B ^ lvl.1 * B ^ (h - lvl.1) := Nat.mul_le_mul_right _ hu
        _ = B ^ h := hpow)) ∧
  (∀ (lvl : Fin h) (u : Fin (B ^ lvl.1)) (c : Fin B),
    (mem ⟨⟨lvl.1, by omega⟩, u⟩).1 c =
      awyCount (mem ⟨⟨lvl.1 + 1, by omega⟩, ⟨u.1 * B + c.1, by
        have hu := u.isLt; have hc := c.isLt; rw [pow_succ]; nlinarith⟩⟩).2)

/-- Helper: evaluate the summary of children `[a, b)` of node `(lvl, u)` using `<= 2` cell probes
(`1` read of `(lvl, u)`, plus at most `1` read of the unique singleton child if count = `1`). -/
def segMidQueryTree {B h m : ℕ} (lvl : Fin h) (u : Fin (B ^ lvl.1)) (a b : ℕ) :
    CellProbeOpTree (SegTreeAddr B h) (SegTreeWord B m) (AWYMonoid m) :=
  .read ⟨⟨lvl.1, by omega⟩, u⟩ fun w =>
    let tot := childCountSum w.1 a b
    if tot = 0 then .done .zero
    else if 2 ≤ tot then .done .star
    else match findUniqueChild w.1 a b with
      | none => .done .zero
      | some c =>
        .read ⟨⟨lvl.1 + 1, by omega⟩, ⟨u.1 * B + c.1, by
          have hu := u.isLt; have hc := c.isLt; rw [pow_succ]; nlinarith⟩⟩
          fun wc => .done wc.2

/-- `segMidQueryTree` executes at most `2` cell probes on every memory state. -/
theorem segMidQueryTree_probes_le {B h m : ℕ} (lvl : Fin h) (u : Fin (B ^ lvl.1)) (a b : ℕ)
    (mem : SegTreeAddr B h → SegTreeWord B m) :
    (segMidQueryTree (m := m) lvl u a b).runProbeCount mem ≤ 2 := by
  unfold segMidQueryTree CellProbeOpTree.runProbeCount
  dsimp only
  split_ifs
  · simp [CellProbeOpTree.runProbeCount]
  · simp [CellProbeOpTree.runProbeCount]
  · cases findUniqueChild (mem ⟨⟨lvl.1, by omega⟩, u⟩).1 a b <;>
      simp [CellProbeOpTree.runProbeCount]

/-- `segMidQueryTree` is read-only and leaves memory unchanged. -/
theorem segMidQueryTree_mem {B h m : ℕ} (lvl : Fin h) (u : Fin (B ^ lvl.1)) (a b : ℕ)
    (mem : SegTreeAddr B h → SegTreeWord B m) :
    (segMidQueryTree (m := m) lvl u a b).runMem mem = mem := by
  unfold segMidQueryTree CellProbeOpTree.runMem
  dsimp only
  split_ifs
  · rfl
  · rfl
  · cases findUniqueChild (mem ⟨⟨lvl.1, by omega⟩, u⟩).1 a b <;> rfl

/-- Bind two `CellProbeOpTree` computations sequentially (`runMem` threads through, probe counts add). -/
def treeBind {Addr Word A B : Type} :
    CellProbeOpTree Addr Word A → (A → CellProbeOpTree Addr Word B) → CellProbeOpTree Addr Word B
  | .done a, f => f a
  | .read a next, f => .read a fun v => treeBind (next v) f
  | .write a v next, f => .write a v (treeBind next f)

/-- Memory composition law for `treeBind`. -/
theorem runMem_treeBind {Addr Word A B : Type} [DecidableEq Addr] :
    ∀ (t : CellProbeOpTree Addr Word A) (f : A → CellProbeOpTree Addr Word B) (m : Addr → Word),
      (treeBind t f).runMem m = (f (t.runOut m)).runMem (t.runMem m)
  | .done _, _, _ => rfl
  | .read a next, f, m => runMem_treeBind (next (m a)) f m
  | .write a v next, f, m => runMem_treeBind next f (Function.update m a v)
/-- Output composition law for `treeBind`. -/
theorem runOut_treeBind {Addr Word A B : Type} [DecidableEq Addr] :
    ∀ (t : CellProbeOpTree Addr Word A) (f : A → CellProbeOpTree Addr Word B) (m : Addr → Word),
      (treeBind t f).runOut m = (f (t.runOut m)).runOut (t.runMem m)
  | .done _, _, _ => rfl
  | .read a next, f, m => runOut_treeBind (next (m a)) f m
  | .write a v next, f, m => runOut_treeBind next f (Function.update m a v)
/-- Probe-count additivity for `treeBind`. -/
theorem runProbeCount_treeBind {Addr Word A B : Type} [DecidableEq Addr] :
    ∀ (t : CellProbeOpTree Addr Word A) (f : A → CellProbeOpTree Addr Word B) (m : Addr → Word),
      (treeBind t f).runProbeCount m = t.runProbeCount m + (f (t.runOut m)).runProbeCount (t.runMem m)
  | .done _, _, _ => by
      simp [treeBind, CellProbeOpTree.runProbeCount, CellProbeOpTree.runOut, CellProbeOpTree.runMem]
  | .read a next, f, m => by
      simp only [treeBind, CellProbeOpTree.runProbeCount, CellProbeOpTree.runOut,
        CellProbeOpTree.runMem, runProbeCount_treeBind (next (m a)) f m]; omega
  | .write a v next, f, m => by
      simp only [treeBind, CellProbeOpTree.runProbeCount, CellProbeOpTree.runOut,
        CellProbeOpTree.runMem, runProbeCount_treeBind next f (Function.update m a v)]; omega

/-- Soundness of `segMidQueryTree`: for `a <= b <= B`, returns `segProd` over children `[a, b)`. -/
theorem segMidQueryTree_sound {B h m : ℕ} (arr : Fin (B ^ h) → AWYMonoid m)
    (mem : SegTreeAddr B h → SegTreeWord B m) (hinv : SegTreeInv arr mem)
    (lvl : Fin h) (u : Fin (B ^ lvl.1)) {a b : ℕ} (hab : a ≤ b) (hbB : b ≤ B) :
    (segMidQueryTree lvl u a b).runOut mem =
      segProd arr (u.1 * B ^ (h - lvl.1) + a * B ^ (h - (lvl.1 + 1)))
        ((b - a) * B ^ (h - (lvl.1 + 1))) (by
          have hpow1 : B ^ (h - lvl.1) = B * B ^ (h - (lvl.1 + 1)) := by
            rw [← pow_succ']; congr 1; have := lvl.isLt; omega
          have hpow2 : B ^ lvl.1 * B ^ (h - lvl.1) = B ^ h := by
            rw [← pow_add, Nat.add_sub_of_le (by have := lvl.isLt; omega)]
          have hu := u.isLt
          have hadd : a * B ^ (h - (lvl.1 + 1)) + (b - a) * B ^ (h - (lvl.1 + 1)) =
              b * B ^ (h - (lvl.1 + 1)) := by rw [← add_mul, Nat.add_sub_of_le hab]
          calc u.1 * B ^ (h - lvl.1) + a * B ^ (h - (lvl.1 + 1)) + (b - a) * B ^ (h - (lvl.1 + 1))
              = u.1 * B ^ (h - lvl.1) + b * B ^ (h - (lvl.1 + 1)) := by omega
            _ ≤ u.1 * B ^ (h - lvl.1) + B * B ^ (h - (lvl.1 + 1)) :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ hbB) _
            _ = (u.1 + 1) * B ^ (h - lvl.1) := by rw [← hpow1]; ring
            _ ≤ B ^ lvl.1 * B ^ (h - lvl.1) := Nat.mul_le_mul_right _ hu
            _ = B ^ h := hpow2) := by
  set childLen := B ^ (h - (lvl.1 + 1))
  have hpow1 : B ^ (h - lvl.1) = B * childLen := by
    dsimp only [childLen]; rw [← pow_succ']; congr 1; have := lvl.isLt; omega
  -- Express `segProd` over `[a, b)` as the list product of the `(b - a)` child values in `mem`!
  let childList : List (Fin B) := (List.finRange B).filter fun c => decide (a ≤ c.1 ∧ c.1 < b)
  let vals : List (AWYMonoid m) := childList.map fun c =>
    (mem ⟨⟨lvl.1 + 1, by omega⟩, ⟨u.1 * B + c.1, by
      have hu := u.isLt; have hc := c.isLt; rw [pow_succ]; nlinarith⟩⟩).2
  have hvals_prod : vals.prod =
      segProd arr (u.1 * B ^ (h - lvl.1) + a * childLen) ((b - a) * childLen) (by
        have hpow2 : B ^ lvl.1 * B ^ (h - lvl.1) = B ^ h := by
          rw [← pow_add, Nat.add_sub_of_le (by have := lvl.isLt; omega)]
        have hu := u.isLt
        have hadd : a * childLen + (b - a) * childLen = b * childLen := by
          rw [← add_mul, Nat.add_sub_of_le hab]
        calc u.1 * B ^ (h - lvl.1) + a * childLen + (b - a) * childLen
            = u.1 * B ^ (h - lvl.1) + b * childLen := by omega
          _ ≤ u.1 * B ^ (h - lvl.1) + B * childLen := Nat.add_le_add_left (Nat.mul_le_mul_right _ hbB) _
          _ = (u.1 + 1) * B ^ (h - lvl.1) := by rw [← hpow1]; ring
          _ ≤ B ^ lvl.1 * B ^ (h - lvl.1) := Nat.mul_le_mul_right _ hu
          _ = B ^ h := hpow2) := by
    -- Induction on `b` with `a <= b <= B`
    suffices ∀ (k : ℕ) (hk : a + k ≤ B),
        (((List.finRange B).filter fun c => decide (a ≤ c.1 ∧ c.1 < a + k)).map fun c =>
          (mem ⟨⟨lvl.1 + 1, by omega⟩, ⟨u.1 * B + c.1, by
            have hu := u.isLt; have hc := c.isLt; rw [pow_succ]; nlinarith⟩⟩).2).prod =
        segProd arr (u.1 * B ^ (h - lvl.1) + a * childLen) (k * childLen) (by
          have hpow2 : B ^ lvl.1 * B ^ (h - lvl.1) = B ^ h := by
            rw [← pow_add, Nat.add_sub_of_le (by have := lvl.isLt; omega)]
          have hu := u.isLt
          calc u.1 * B ^ (h - lvl.1) + a * childLen + k * childLen
              = u.1 * B ^ (h - lvl.1) + (a + k) * childLen := by ring
            _ ≤ u.1 * B ^ (h - lvl.1) + B * childLen := Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
            _ = (u.1 + 1) * B ^ (h - lvl.1) := by rw [← hpow1]; ring
            _ ≤ B ^ lvl.1 * B ^ (h - lvl.1) := Nat.mul_le_mul_right _ hu
            _ = B ^ h := hpow2) by
      have hsub := this (b - a) (by omega)
      simpa only [Nat.add_sub_of_le hab] using hsub
    intro k; induction k with
    | zero =>
      intro _
      have hemp : (List.finRange B).filter (fun c => decide (a ≤ c.1 ∧ c.1 < a + 0)) = [] :=
        List.filter_eq_nil_iff.mpr fun c _ => by simp
      rw [hemp]; simp [segProd]
    | succ k ih =>
      intro hk
      have hsplit : (List.finRange B).filter (fun c => decide (a ≤ c.1 ∧ c.1 < a + (k + 1))) =
          (List.finRange B).filter (fun c => decide (a ≤ c.1 ∧ c.1 < a + k)) ++
            [⟨a + k, by omega⟩] := by
        have htake : ∀ (n : ℕ) (hn : n ≤ B),
            (List.finRange B).filter (fun c => decide (a ≤ c.1 ∧ c.1 < n)) =
              ((List.finRange B).take n).filter (fun c => decide (a ≤ c.1)) := by
          intro n hn
          conv_lhs => rw [← List.take_append_drop n (List.finRange B)]
          rw [List.filter_append]
          have hdrop : ((List.finRange B).drop n).filter (fun c => decide (a ≤ c.1 ∧ c.1 < n)) = [] := by
            rw [List.filter_eq_nil_iff]; intro c hc
            rw [List.mem_iff_getElem] at hc
            rcases hc with ⟨idx, hidx, rfl⟩
            simp [List.getElem_drop, List.getElem_finRange]
          rw [hdrop, List.append_nil]
          refine List.filter_congr fun c hc => ?_
          rw [List.mem_iff_getElem] at hc
          rcases hc with ⟨idx, hidx, rfl⟩
          simp only [List.length_take, List.length_finRange, Nat.min_eq_left hn] at hidx
          simp [List.getElem_take, List.getElem_finRange, hidx]
        rw [htake (a + (k + 1)) hk, htake (a + k) (by omega),
          show a + (k + 1) = (a + k) + 1 by omega, List.take_add_one,
          List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange,
          Option.toList_some, List.filter_append]
        simp [show a ≤ a + k by omega]
      rw [hsplit, List.map_append, List.prod_append, ih (by omega), List.map_singleton,
        List.prod_singleton]
      have hchild := hinv.1 ⟨lvl.1 + 1, by omega⟩ ⟨u.1 * B + (a + k), by
        have hu := u.isLt; rw [pow_succ]; nlinarith⟩
      rw [hchild]
      have hstart : (u.1 * B + (a + k)) * childLen = u.1 * B ^ (h - lvl.1) + a * childLen + k * childLen := by
        rw [hpow1]; ring
      have hbound : u.1 * B ^ (h - lvl.1) + a * childLen + (k * childLen + childLen) ≤ B ^ h := by
        have hpow2 : B ^ lvl.1 * B ^ (h - lvl.1) = B ^ h := by
          rw [← pow_add, Nat.add_sub_of_le (by have := lvl.isLt; omega)]
        have hu := u.isLt
        calc u.1 * B ^ (h - lvl.1) + a * childLen + (k * childLen + childLen)
            = u.1 * B ^ (h - lvl.1) + (a + (k + 1)) * childLen := by ring
          _ ≤ u.1 * B ^ (h - lvl.1) + B * childLen := Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _
          _ = (u.1 + 1) * B ^ (h - lvl.1) := by rw [← hpow1]; ring
          _ ≤ B ^ lvl.1 * B ^ (h - lvl.1) := Nat.mul_le_mul_right _ hu
          _ = B ^ h := hpow2
      have hstep_add := segProd_add arr (u.1 * B ^ (h - lvl.1) + a * childLen) (k * childLen) childLen hbound
      have hmul : (k + 1) * childLen = k * childLen + childLen := by ring
      have hseg_eq : ∀ {s₁ s₂ l₁ l₂ : ℕ} (hs : s₁ = s₂) (hl : l₁ = l₂) (h₁ : s₁ + l₁ ≤ B ^ h)
          (h₂ : s₂ + l₂ ≤ B ^ h), segProd arr s₁ l₁ h₁ = segProd arr s₂ l₂ h₂ := by
        intro s₁ s₂ l₁ l₂ hs hl _ _; subst hs; subst hl; rfl
      rw [hseg_eq rfl hmul _ hbound, hstep_add, hseg_eq hstart rfl _ _]
  -- Relate `childCountSum` to `(vals.map (fun x => (awyCount x).1)).sum`
  have hsum_eq : childCountSum (mem ⟨⟨lvl.1, by omega⟩, u⟩).1 a b =
      (vals.map fun x => (awyCount x).1).sum := by
    dsimp only [childCountSum, vals, childList]
    rw [List.map_map]
    have hnodup : ((List.finRange B).filter fun c => decide (a ≤ c.1 ∧ c.1 < b)).Nodup :=
      (List.nodup_finRange B).filter _
    have htoFinset : ((List.finRange B).filter fun c => decide (a ≤ c.1 ∧ c.1 < b)).toFinset =
        Finset.univ.filter (fun c : Fin B => a ≤ c.1 ∧ c.1 < b) := by
      ext c; simp
    rw [← htoFinset, List.sum_toFinset _ hnodup]
    refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    exact congrArg Fin.val (hinv.2 lvl u c)
  rw [← hvals_prod]
  rcases awyMonoid_list_prod_summary vals with ⟨h0, h2, h1⟩
  unfold segMidQueryTree CellProbeOpTree.runOut
  dsimp only
  split_ifs with hs0 hs2
  · exact (h0 (hsum_eq ▸ hs0)).symm
  · exact (h2 (hsum_eq ▸ hs2)).symm
  · have hs1 : (vals.map fun x => (awyCount x).1).sum = 1 := by rw [← hsum_eq]; omega
    cases hfind : findUniqueChild (mem ⟨⟨lvl.1, by omega⟩, u⟩).1 a b with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind
      have hall0 : ∀ x ∈ vals, (awyCount x).1 = 0 := fun x hx => by
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
        have hc' := List.mem_filter.mp hc
        have hlt2 : (awyCount (mem ⟨⟨lvl.1 + 1, by omega⟩, ⟨u.1 * B + c.1, by
            have hu := u.isLt; have hcl := c.isLt; rw [pow_succ]; nlinarith⟩⟩).2).1 ≤ 1 := by
          have hle : (awyCount (mem ⟨⟨lvl.1 + 1, by omega⟩, ⟨u.1 * B + c.1, by
              have hu := u.isLt; have hcl := c.isLt; rw [pow_succ]; nlinarith⟩⟩).2).1 ≤
              (vals.map fun y => (awyCount y).1).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨_, hx, rfl⟩)
          omega
        have hne1 : (mem ⟨⟨lvl.1, by omega⟩, u⟩).1 c ≠ 1 := fun h1c => by
          have hbad := hnone c hc'.1
          simp only [decide_eq_true_eq, not_and] at hbad
          have h12 := decide_eq_true_iff.mp hc'.2
          exact hbad h12.1 h12.2 h1c
        rw [hinv.2 lvl u c] at hne1
        have hval_ne1 : (awyCount (mem ⟨⟨lvl.1 + 1, by omega⟩, ⟨u.1 * B + c.1, by
            have hu := u.isLt; have hcl := c.isLt; rw [pow_succ]; nlinarith⟩⟩).2).1 ≠ 1 :=
          fun hv => hne1 (Fin.ext hv)
        omega
      have hzero : (vals.map fun x => (awyCount x).1).sum = 0 :=
        List.sum_eq_zero fun t ht => by rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩; exact hall0 x hx
      omega
    | some c =>
      have hsome := List.find?_some hfind
      simp only [decide_eq_true_eq] at hsome
      have hmem_c : c ∈ childList := List.mem_filter.mpr
        ⟨List.mem_finRange c, decide_eq_true ⟨hsome.1, hsome.2.1⟩⟩
      have hmem_v : (mem ⟨⟨lvl.1 + 1, by omega⟩, ⟨u.1 * B + c.1, by
          have hu := u.isLt; have hcl := c.isLt; rw [pow_succ]; nlinarith⟩⟩).2 ∈ vals :=
        List.mem_map.mpr ⟨c, hmem_c, rfl⟩
      have hcnt1 : awyCount (mem ⟨⟨lvl.1 + 1, by omega⟩, ⟨u.1 * B + c.1, by
          have hu := u.isLt; have hcl := c.isLt; rw [pow_succ]; nlinarith⟩⟩).2 = 1 :=
        (hinv.2 lvl u c).symm.trans hsome.2.2
      exact (h1 hs1 _ hmem_v hcnt1).symm

/-- Bottom-up `update` tree updating leaf `idx` to `val` and all `h` ancestors (`<= 3 * h + 1` probes). -/
def segUpdateAux {B h m : ℕ} (hB : 2 ≤ B) :
    (k : ℕ) → (hk : k ≤ h) → Fin (B ^ k) → AWYMonoid m →
      CellProbeOpTree (SegTreeAddr B h) (SegTreeWord B m) Unit
  | 0, _, _, _ => .done ()
  | k + 1, hk, childIdx, newChildProd =>
    let u : Fin (B ^ k) := ⟨childIdx.1 / B, (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by rw [← pow_succ]; exact childIdx.isLt)⟩
    let c : Fin B := ⟨childIdx.1 % B, Nat.mod_lt _ (by omega)⟩
    let lvl : Fin h := ⟨k, by omega⟩
    .read ⟨⟨k, by omega⟩, u⟩ fun w =>
      let w1' := Function.update w.1 c (awyCount newChildProd)
      let tot := childCountSum w1' 0 B
      let finish (newParentProd : AWYMonoid m) :=
        .write ⟨⟨k, by omega⟩, u⟩ (w1', newParentProd)
          (segUpdateAux hB k (by omega) u newParentProd)
      if tot = 0 then finish .zero
      else if 2 ≤ tot then finish .star
      else match findUniqueChild w1' 0 B with
        | none => finish .zero
        | some c₀ =>
          if c₀ = c then finish newChildProd
          else .read ⟨⟨k + 1, by omega⟩, ⟨u.1 * B + c₀.1, by
            have hu := u.isLt; have hc0 := c₀.isLt; rw [pow_succ]; nlinarith⟩⟩
            fun wc => finish wc.2

/-- Full `update idx val` cell-probe tree for the `B`-ary segment tree (`<= 3 * h + 1` probes). -/
def segUpdateTree {B h m : ℕ} (hB : 2 ≤ B) (idx : Fin (B ^ h)) (val : AWYMonoid m) :
    CellProbeOpTree (SegTreeAddr B h) (SegTreeWord B m) (AWYMonoid m) :=
  .write ⟨⟨h, Nat.lt_succ_self h⟩, idx⟩ (fun _ => 0, val)
    (treeBind (segUpdateAux hB h le_rfl idx val) fun _ => .done .zero)

/-- Worst-case probe bound `<= 3 * k` for `segUpdateAux` at depth `k`. -/
theorem segUpdateAux_probes_le {B h m : ℕ} (hB : 2 ≤ B) :
    ∀ (k : ℕ) (hk : k ≤ h) (u : Fin (B ^ k)) (v : AWYMonoid m)
      (mem : SegTreeAddr B h → SegTreeWord B m),
      (segUpdateAux hB k hk u v).runProbeCount mem ≤ 3 * k
  | 0, _, _, _, _ => by simp [segUpdateAux, CellProbeOpTree.runProbeCount]
  | k + 1, hk, childIdx, newChildProd, mem => by
    unfold segUpdateAux CellProbeOpTree.runProbeCount; dsimp only
    have hdiv : childIdx.1 / B < B ^ k := Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact childIdx.isLt)
    have ih := fun (v : AWYMonoid m) (mem' : SegTreeAddr B h → SegTreeWord B m) =>
      segUpdateAux_probes_le (h := h) (m := m) hB k (by omega) ⟨childIdx.1 / B, hdiv⟩ v mem'
    split_ifs
    · simp only [CellProbeOpTree.runProbeCount]
      exact le_trans (Nat.add_le_add_left (Nat.add_le_add_left (ih _ _) 1) 1) (by omega)
    · simp only [CellProbeOpTree.runProbeCount]
      exact le_trans (Nat.add_le_add_left (Nat.add_le_add_left (ih _ _) 1) 1) (by omega)
    · cases findUniqueChild _ 0 B with
      | none =>
        simp only [CellProbeOpTree.runProbeCount]
        exact le_trans (Nat.add_le_add_left (Nat.add_le_add_left (ih _ _) 1) 1) (by omega)
      | some c₀ =>
        by_cases hc : c₀ = ⟨childIdx.1 % B, Nat.mod_lt _ (by omega)⟩
        · simp only [hc, ↓reduceIte, CellProbeOpTree.runProbeCount]
          exact le_trans (Nat.add_le_add_left (Nat.add_le_add_left (ih _ _) 1) 1) (by omega)
        · simp only [hc, ↓reduceIte, CellProbeOpTree.runProbeCount]
          exact le_trans (Nat.add_le_add_left (Nat.add_le_add_left
            (Nat.add_le_add_left (ih _ _) 1) 1) 1) (by omega)

/-- Prefix query tree inside node `(lvl, u)` for `[u * len, r]` (`<= 2 * (h - lvl + 1)` probes). -/
def segPrefixTree {B h m : ℕ} (hB : 2 ≤ B) :
    (rem : ℕ) → (hrem : rem ≤ h) → (u : Fin (B ^ (h - rem))) → (lenQ : ℕ) →
      CellProbeOpTree (SegTreeAddr B h) (SegTreeWord B m) (AWYMonoid m)
  | 0, _, u, lenQ =>
    if lenQ = 0 then .done .zero
    else .read ⟨⟨h, Nat.lt_succ_self h⟩, u.cast (by simp)⟩ fun w => .done w.2
  | rem + 1, hrem, u, lenQ =>
    let lvl_n := h - (rem + 1)
    let childLen := B ^ rem
    if lenQ = 0 then .done .zero
    else if hge : B * childLen ≤ lenQ then
      .read ⟨⟨lvl_n, by omega⟩, u⟩ fun w => .done w.2
    else
      let fullC := lenQ / childLen
      let tailLen := lenQ % childLen
      let midT := segMidQueryTree (m := m) ⟨lvl_n, by omega⟩ u 0 fullC
      if htail : tailLen = 0 then midT
      else
        have hltB : lenQ < B * childLen := Nat.lt_of_not_ge hge
        have hfc : fullC < B := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [mul_comm] using hltB)
        let childU : Fin (B ^ (h - rem)) := ⟨u.1 * B + fullC, by
          have hpow : B ^ (h - rem) = B ^ lvl_n * B := by
            rw [← pow_succ]; congr 1; dsimp only [lvl_n]; omega
          rw [hpow]; have := u.isLt; nlinarith⟩
        treeBind midT fun pMid =>
          treeBind (segPrefixTree hB rem (by omega) childU tailLen) fun pTail =>
            .done (pMid * pTail)

/-- Suffix query tree inside node `(lvl, u)` for `[u * len + off, (u + 1) * len)` (`<= 2 * (h - lvl + 1)`). -/
def segSuffixTree {B h m : ℕ} (hB : 2 ≤ B) :
    (rem : ℕ) → (hrem : rem ≤ h) → (u : Fin (B ^ (h - rem))) → (off : ℕ) →
      CellProbeOpTree (SegTreeAddr B h) (SegTreeWord B m) (AWYMonoid m)
  | 0, _, u, off =>
    if 1 ≤ off then .done .zero
    else .read ⟨⟨h, Nat.lt_succ_self h⟩, u.cast (by simp)⟩ fun w => .done w.2
  | rem + 1, hrem, u, off =>
    let lvl_n := h - (rem + 1)
    let childLen := B ^ rem
    if hge : B * childLen ≤ off then .done .zero
    else if off = 0 then
      .read ⟨⟨lvl_n, by omega⟩, u⟩ fun w => .done w.2
    else
      let cL := off / childLen
      let subOff := off % childLen
      have hltB : off < B * childLen := Nat.lt_of_not_ge hge
      have hcL : cL < B := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [mul_comm] using hltB)
      let childU : Fin (B ^ (h - rem)) := ⟨u.1 * B + cL, by
        have hpow : B ^ (h - rem) = B ^ lvl_n * B := by
          rw [← pow_succ]; congr 1; dsimp only [lvl_n]; omega
        rw [hpow]; have := u.isLt; nlinarith⟩
      let midT := segMidQueryTree (m := m) ⟨lvl_n, by omega⟩ u (cL + 1) B
      treeBind (segSuffixTree hB rem (by omega) childU subOff) fun pHead =>
        treeBind midT fun pMid => .done (pHead * pMid)

/-- General range query tree inside node `(h - rem, u)` for `[offL, offR]` (`<= 4 * (rem + 1)` probes). -/
def segRangeTree {B h m : ℕ} (hB : 2 ≤ B) :
    (rem : ℕ) → (hrem : rem ≤ h) → (u : Fin (B ^ (h - rem))) → (offL offR : ℕ) →
      CellProbeOpTree (SegTreeAddr B h) (SegTreeWord B m) (AWYMonoid m)
  | 0, _, u, _, _ =>
    .read ⟨⟨h, Nat.lt_succ_self h⟩, u.cast (by simp)⟩ fun w => .done w.2
  | rem + 1, hrem, u, offL, offR =>
    let lvl_n := h - (rem + 1)
    let childLen := B ^ rem
    let cL := offL / childLen
    let cR := offR / childLen
    if hbound : B ≤ cR then .done .zero
    else if hsame : cL = cR then
      let childU : Fin (B ^ (h - rem)) := ⟨u.1 * B + cL, by
        rw [show B ^ (h - rem) = B ^ lvl_n * B by rw [← pow_succ]; congr 1; dsimp only [lvl_n]; omega]
        have := u.isLt; nlinarith⟩
      segRangeTree hB rem (by omega) childU (offL % childLen) (offR % childLen)
    else if hlt : cL < cR then
      let childL : Fin (B ^ (h - rem)) := ⟨u.1 * B + cL, by
        rw [show B ^ (h - rem) = B ^ lvl_n * B by rw [← pow_succ]; congr 1; dsimp only [lvl_n]; omega]
        have := u.isLt; nlinarith⟩
      let childR : Fin (B ^ (h - rem)) := ⟨u.1 * B + cR, by
        rw [show B ^ (h - rem) = B ^ lvl_n * B by rw [← pow_succ]; congr 1; dsimp only [lvl_n]; omega]
        have := u.isLt; nlinarith⟩
      let midT := segMidQueryTree (m := m) ⟨lvl_n, by omega⟩ u (cL + 1) cR
      treeBind (segSuffixTree hB rem (by omega) childL (offL % childLen)) fun pL =>
        treeBind midT fun pMid =>
          treeBind (segPrefixTree hB rem (by omega) childR (offR % childLen + 1)) fun pR =>
            .done (pL * pMid * pR)
    else .done .zero
/-- Worst-case probe bound `<= 2 * (rem + 1)` for `segPrefixTree`. -/
theorem segPrefixTree_probes_le {B h m : ℕ} (hB : 2 ≤ B) :
    ∀ (rem : ℕ) (hrem : rem ≤ h) (u : Fin (B ^ (h - rem))) (lenQ : ℕ)
      (mem : SegTreeAddr B h → SegTreeWord B m),
      (segPrefixTree hB rem hrem u lenQ).runProbeCount mem ≤ 2 * (rem + 1)
  | 0, _, _, lenQ, _ => by dsimp only [segPrefixTree]; split_ifs <;> simp [CellProbeOpTree.runProbeCount]
  | rem + 1, hrem, u, lenQ, mem => by
    dsimp only [segPrefixTree]; split_ifs
    · simp [CellProbeOpTree.runProbeCount]
    · simp [CellProbeOpTree.runProbeCount]; omega
    · exact le_trans (segMidQueryTree_probes_le _ _ _ _ mem) (by omega)
    · rw [runProbeCount_treeBind, runProbeCount_treeBind]; simp only [CellProbeOpTree.runProbeCount, add_zero]
      exact le_trans (Nat.add_le_add (segMidQueryTree_probes_le (m := m) _ _ _ _ mem)
        (segPrefixTree_probes_le hB rem (by omega) _ _ _)) (by omega)
/-- Worst-case probe bound `<= 2 * (rem + 1)` for `segSuffixTree`. -/
theorem segSuffixTree_probes_le {B h m : ℕ} (hB : 2 ≤ B) :
    ∀ (rem : ℕ) (hrem : rem ≤ h) (u : Fin (B ^ (h - rem))) (off : ℕ)
      (mem : SegTreeAddr B h → SegTreeWord B m),
      (segSuffixTree hB rem hrem u off).runProbeCount mem ≤ 2 * (rem + 1)
  | 0, _, _, off, _ => by dsimp only [segSuffixTree]; split_ifs <;> simp [CellProbeOpTree.runProbeCount]
  | rem + 1, hrem, u, off, mem => by
    dsimp only [segSuffixTree]; split_ifs
    · simp [CellProbeOpTree.runProbeCount]
    · simp [CellProbeOpTree.runProbeCount]; omega
    · rw [runProbeCount_treeBind, runProbeCount_treeBind]; simp only [CellProbeOpTree.runProbeCount, add_zero]
      exact le_trans (Nat.add_le_add (segSuffixTree_probes_le hB rem (by omega) _ _ mem)
        (segMidQueryTree_probes_le (m := m) _ _ _ _ _)) (by omega)
/-- Worst-case probe bound `<= 4 * (rem + 1)` for `segRangeTree`. -/
theorem segRangeTree_probes_le {B h m : ℕ} (hB : 2 ≤ B) :
    ∀ (rem : ℕ) (hrem : rem ≤ h) (u : Fin (B ^ (h - rem))) (offL offR : ℕ)
      (mem : SegTreeAddr B h → SegTreeWord B m),
      (segRangeTree hB rem hrem u offL offR).runProbeCount mem ≤ 4 * (rem + 1)
  | 0, _, _, _, _, _ => by simp [segRangeTree, CellProbeOpTree.runProbeCount]
  | rem + 1, hrem, u, offL, offR, mem => by
    dsimp only [segRangeTree]; split_ifs
    · simp [CellProbeOpTree.runProbeCount]
    · exact le_trans (segRangeTree_probes_le hB rem (by omega) _ _ _ mem) (by omega)
    · rw [runProbeCount_treeBind, runProbeCount_treeBind, runProbeCount_treeBind]
      simp only [CellProbeOpTree.runProbeCount, add_zero]
      exact le_trans (Nat.add_le_add
        (segSuffixTree_probes_le hB rem (by omega) _ _ mem)
        (Nat.add_le_add
          (segMidQueryTree_probes_le (m := m) _ _ _ _ _)
          (segPrefixTree_probes_le hB rem (by omega) _ _ _))) (by omega)
    · simp [CellProbeOpTree.runProbeCount]

/-- Explicit `B`-ary segment-tree `CellProbeDS` for `AWYMonoid m` Range over `n = B ^ h`. -/
def awyMonoidSegTreeDS {B h m : ℕ} (hB : 2 ≤ B) :
    CellProbeDS (MonoidRangeOp (AWYMonoid m) (B ^ h)) (SegTreeAddr B h) (SegTreeWord B m) (AWYMonoid m) where
  initMem := fun _ => (fun _ => 0, .zero)
  step
    | .update idx val => segUpdateTree hB idx val
    | .rangeQuery l r _ =>
      segRangeTree hB h le_rfl ⟨0, by simp⟩ l.1 r.1

/-- **`Theorem 1.5` (Groups vs. Monoids Separation - Worst-Case Probe & Height Bound, ECCC `Thm 1.4`):**
For EVERY branching factor `B >= 2` and height `h >= 1` (`n = B ^ h`), the explicit `B`-ary
segment-tree cell-probe data structure `awyMonoidSegTreeDS hB` for the non-group monoid
`AWYMonoid m` uses at most `4 * (h + 1)` cell probes per update or range query, where
`h = Real.log n / Real.log B` (yielding `O(log n / log log n)` when `B = floor(log_2 n)`),
strictly separating Monoid Range from `Theorem 1.2`'s `Omega(log n)` Group Range lower bound! -/
theorem awy18_thm15_monoid_range_ub {B h m : ℕ} (hB : 2 ≤ B) (_hh : 1 ≤ h) :
    (∀ x : AWYMonoid m, AWYMonoid.star * x ≠ 1) ∧
    (∀ (op : MonoidRangeOp (AWYMonoid m) (B ^ h)) (mem : SegTreeAddr B h → SegTreeWord B m),
      ((awyMonoidSegTreeDS hB).step op).runProbeCount mem ≤ 4 * (h + 1)) ∧
    ((h : ℝ) = Real.log ((B ^ h : ℕ) : ℝ) / Real.log (B : ℝ)) := by
  refine ⟨awyMonoid_not_group m, fun op mem => ?_, ?_⟩
  · cases op with
    | update idx val =>
      dsimp only [awyMonoidSegTreeDS, segUpdateTree, CellProbeOpTree.runProbeCount]
      rw [runProbeCount_treeBind]
      simp only [CellProbeOpTree.runProbeCount, add_zero]
      exact le_trans (Nat.add_le_add_left (segUpdateAux_probes_le hB h le_rfl idx val _) 1) (by omega)
    | rangeQuery l r _ =>
      exact segRangeTree_probes_le hB h le_rfl ⟨0, by simp⟩ l.1 r.1 mem
  · have hB1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
    have hlogB : Real.log (B : ℝ) ≠ 0 := (Real.log_pos hB1).ne'
    rw [Nat.cast_pow, Real.log_pow, mul_div_cancel_right₀ _ hlogB]

end MonoidRangeSeparation

/-! ## Section 3: Matrix Range (`Lemma A.1`), Matrix Product (`Lemma A.2`, `Cor 1.4`), &
Upper-Triangular (`Lemma A.3`, `Cor A.4`, `[AWY18-E5]`) -/

section MatrixProductReductions

/-- Strictly lower-triangular entries `{(i, j) | j < i}` of a `d x d` matrix over `ZMod p`. -/
abbrev StrictLowerIdx (d : ℕ) := { ij : Fin d × Fin d // ij.2.1 < ij.1.1 }

/-- Strictly upper-triangular entries `{(i, j) | i < j}` of a `d x d` matrix over `ZMod p`. -/
abbrev StrictUpperIdx (d : ℕ) := { ij : Fin d × Fin d // ij.1.1 < ij.2.1 }

/-- Unit lower-triangular matrix built from `L : StrictLowerIdx d -> ZMod p`. -/
def toLowerUnitMat {d p : ℕ} (L : StrictLowerIdx d → ZMod p) : Matrix (Fin d) (Fin d) (ZMod p) :=
  fun i j => if h : j.1 < i.1 then L ⟨(i, j), h⟩ else if i = j then 1 else 0

/-- Unit upper-triangular matrix built from `U : StrictUpperIdx d -> ZMod p`. -/
def toUpperUnitMat {d p : ℕ} (U : StrictUpperIdx d → ZMod p) : Matrix (Fin d) (Fin d) (ZMod p) :=
  fun i j => if h : i.1 < j.1 then U ⟨(i, j), h⟩ else if i = j then 1 else 0

/-- Exact count of strictly lower (and strictly upper) off-diagonal indices in `Fin d x Fin d`. -/
theorem card_strictLowerIdx (d : ℕ) : Fintype.card (StrictLowerIdx d) = d * (d - 1) / 2 := by
  have hsum : Fintype.card (StrictLowerIdx d) = ∑ i : Fin d, i.1 := by
    have heq : Fintype.card (StrictLowerIdx d) =
        (Finset.univ.filter fun ij : Fin d × Fin d => ij.2.1 < ij.1.1).card := by
      rw [Fintype.card_subtype]
    rw [heq]
    have hbi : Finset.univ.filter (fun ij : Fin d × Fin d => ij.2.1 < ij.1.1) =
        Finset.univ.biUnion fun i : Fin d =>
          (Finset.univ.filter fun j : Fin d => j.1 < i.1).image fun j => (i, j) := by
      ext ⟨i, j⟩; simp [Prod.mk.injEq]
    rw [hbi, Finset.card_biUnion (fun i₁ _ i₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq'⟩
      exact hne (Prod.mk.inj heq').1.symm)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2]
    conv_rhs => rw [← Fintype.card_fin i.1]
    exact Finset.card_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun t _ => ⟨⟨t.1, by have := t.isLt; have := i.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩, Fin.ext rfl⟩)
  rw [hsum]; clear hsum
  induction d with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    have hmul : 2 * (m * (m - 1) / 2 + m) = (m + 1) * m := by
      have heven : 2 ∣ m * (m - 1) := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k - 1), by ring⟩
        · have : 2 * k + 1 - 1 = 2 * k := by omega
          rw [this]; exact ⟨(2 * k + 1) * k, by ring⟩
      have hdiv := Nat.mul_div_cancel' heven
      cases m with
      | zero => simp
      | succ m' =>
        have : m' + 1 - 1 = m' := by omega
        rw [this] at hdiv ⊢; linarith
    rw [Nat.add_sub_cancel, ← hmul, Nat.mul_div_cancel_left _ (by decide)]

/-- Self-contained Leibniz determinant formula for lower-triangular matrices over any commutative ring. -/
theorem det_eq_prod_diag_of_lower {R : Type*} [CommRing R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (hlo : ∀ i j : Fin d, i.1 < j.1 → M i j = 0) :
    M.det = ∏ i : Fin d, M i i := by
  rw [Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
  · simp
  · intro σ _ hσ
    have hex : ∃ i : Fin d, (σ i).1 < i.1 := by
      by_contra hno; push Not at hno
      have hge : ∀ i : Fin d, i.1 ≤ (σ i).1 := hno
      have hsum_eq : ∑ i : Fin d, (σ i).1 = ∑ i : Fin d, i.1 :=
        Fintype.sum_equiv σ _ _ fun _ => rfl
      have hall_eq : ∀ i : Fin d, (σ i).1 = i.1 := fun i => by
        by_contra hne
        have hgt : i.1 < (σ i).1 := lt_of_le_of_ne (hge i) (Ne.symm hne)
        have hlt : ∑ k : Fin d, k.1 < ∑ k : Fin d, (σ k).1 :=
          Finset.sum_lt_sum (fun k _ => hge k) ⟨i, Finset.mem_univ _, hgt⟩
        omega
      exact hσ (Equiv.ext fun i => Fin.ext (hall_eq i))
    rcases hex with ⟨i, hi⟩
    have hprod0 : ∏ k : Fin d, M (σ k) k = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hlo (σ i) i hi)
    rw [hprod0, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Self-contained determinant formula for upper-triangular matrices via transpose. -/
theorem det_eq_prod_diag_of_upper {R : Type*} [CommRing R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (hup : ∀ i j : Fin d, j.1 < i.1 → M i j = 0) :
    M.det = ∏ i : Fin d, M i i := by
  rw [← Matrix.det_transpose]
  exact det_eq_prod_diag_of_lower M.transpose (fun i j hij => hup j i hij)

/-- Exact cardinality `|StrictUpperIdx d| = d * (d - 1) / 2`. -/
theorem card_strictUpperIdx (d : ℕ) : Fintype.card (StrictUpperIdx d) = d * (d - 1) / 2 := by
  rw [← card_strictLowerIdx d]
  exact Fintype.card_congr
    { toFun := fun ⟨(i, j), h⟩ => ⟨(j, i), h⟩
      invFun := fun ⟨(j, i), h⟩ => ⟨(i, j), h⟩
      left_inv := fun ⟨(_, _), _⟩ => rfl
      right_inv := fun ⟨(_, _), _⟩ => rfl }

/-- **LDU Injectivity & `GL(d, ZMod p)` Cardinality Lower Bound (`Lemma A.1`):**
For every prime `p` and `d : Nat`, `(p - 1) ^ d * p ^ (d * (d - 1)) <= |GL(d, ZMod p)|`. -/
theorem glCard_ge_ldu (d p : ℕ) [Fact (Nat.Prime p)] :
    (p - 1) ^ d * p ^ (d * (d - 1)) ≤ Fintype.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) := by
  classical
  have hp : p.Prime := Fact.out
  -- Map `(L, D, U) |-> L * diag(D) * U in GL(d, ZMod p)`
  let lduMat (x : StrictLowerIdx d → ZMod p) (D : Fin d → (ZMod p)ˣ) (y : StrictUpperIdx d → ZMod p) :
      Matrix (Fin d) (Fin d) (ZMod p) :=
    toLowerUnitMat x * Matrix.diagonal (fun i => (D i : ZMod p)) * toUpperUnitMat y
  have hdet_L : ∀ x : StrictLowerIdx d → ZMod p, (toLowerUnitMat x).det = 1 := fun x => by
    rw [det_eq_prod_diag_of_lower (toLowerUnitMat x) (fun i j hij => by
      dsimp only [toLowerUnitMat]
      have h1 : ¬ (j.1 < i.1) := by omega
      have h2 : i ≠ j := Fin.ne_of_lt (Fin.lt_def.mpr hij)
      simp [h1, h2])]
    refine Finset.prod_eq_one fun i _ => by simp [toLowerUnitMat]
  have hdet_U : ∀ y : StrictUpperIdx d → ZMod p, (toUpperUnitMat y).det = 1 := fun y => by
    rw [det_eq_prod_diag_of_upper (toUpperUnitMat y) (fun i j hij => by
      dsimp only [toUpperUnitMat]
      have h1 : ¬ (i.1 < j.1) := by omega
      have h2 : i ≠ j := Fin.ne_of_gt (Fin.lt_def.mpr hij)
      simp [h1, h2])]
    refine Finset.prod_eq_one fun i _ => by simp [toUpperUnitMat]
  have hdet_unit : ∀ x D y, IsUnit (lduMat x D y).det := fun x D y => by
    dsimp only [lduMat]
    rw [Matrix.det_mul, Matrix.det_mul, hdet_L x, hdet_U y, one_mul, mul_one, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (D i).ne_zero)
  let toGL : (StrictLowerIdx d → ZMod p) × (Fin d → (ZMod p)ˣ) × (StrictUpperIdx d → ZMod p) →
      Matrix.GeneralLinearGroup (Fin d) (ZMod p) := fun t =>
    Matrix.GeneralLinearGroup.mk'' (lduMat t.1 t.2.1 t.2.2) (hdet_unit t.1 t.2.1 t.2.2)
  have hentry : ∀ (x : StrictLowerIdx d → ZMod p) (D : Fin d → (ZMod p)ˣ)
      (y : StrictUpperIdx d → ZMod p) (i j : Fin d),
      lduMat x D y i j = ∑ t : Fin d, toLowerUnitMat x i t * (D t : ZMod p) * toUpperUnitMat y t j := by
    intro x D y i j
    dsimp only [lduMat]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ => by rw [Matrix.mul_diagonal]
  have hinj : Function.Injective toGL := by
    rintro ⟨L₁, D₁, U₁⟩ ⟨L₂, D₂, U₂⟩ heq
    have hM : lduMat L₁ D₁ U₁ = lduMat L₂ D₂ U₂ := congrArg Units.val heq
    -- Strong induction on `k <= d`: all columns/rows `< k` of `(D, L, U)` agree!
    have hstep : ∀ k ≤ d,
        (∀ t : Fin d, t.1 < k → D₁ t = D₂ t) ∧
        (∀ (i t : Fin d) (h : t.1 < i.1), t.1 < k → L₁ ⟨(i, t), h⟩ = L₂ ⟨(i, t), h⟩) ∧
        (∀ (t j : Fin d) (h : t.1 < j.1), t.1 < k → U₁ ⟨(t, j), h⟩ = U₂ ⟨(t, j), h⟩) := by
      intro k; induction k with
      | zero => intro _; exact ⟨fun _ h => by omega, fun _ _ _ h => by omega, fun _ _ _ h => by omega⟩
      | succ k ih =>
        intro hk
        rcases ih (by omega) with ⟨hD, hL, hU⟩
        set fk : Fin d := ⟨k, hk⟩
        have hlt_eq : ∀ (i j t : Fin d), t.1 < k →
            toLowerUnitMat L₁ i t * (D₁ t : ZMod p) * toUpperUnitMat U₁ t j =
            toLowerUnitMat L₂ i t * (D₂ t : ZMod p) * toUpperUnitMat U₂ t j := fun i j t ht => by
          rw [hD t ht]
          have h1 : toLowerUnitMat L₁ i t = toLowerUnitMat L₂ i t := by
            dsimp only [toLowerUnitMat]; split_ifs with hlt
            · exact hL i t hlt ht
            · rfl
            · rfl
          have h2 : toUpperUnitMat U₁ t j = toUpperUnitMat U₂ t j := by
            dsimp only [toUpperUnitMat]; split_ifs with hlt
            · exact hU t j hlt ht
            · rfl
            · rfl
          rw [h1, h2]
        have hvanish : ∀ (x : StrictLowerIdx d → ZMod p) (D : Fin d → (ZMod p)ˣ)
            (y : StrictUpperIdx d → ZMod p) (i j : Fin d), (k < i.1 ∨ k < j.1) →
            ∀ t : Fin d, k < t.1 → (i = fk ∨ j = fk) →
              toLowerUnitMat x i t * (D t : ZMod p) * toUpperUnitMat y t j = 0 := by
          intro x D y i j _ t ht hfk
          rcases hfk with rfl | rfl
          · have h1 : ¬ (t.1 < fk.1) := by dsimp only [fk]; omega
            have h2 : fk ≠ t := fun h => by have := congrArg Fin.val h; dsimp only [fk] at this; omega
            simp [toLowerUnitMat, h1, h2]
          · have h1 : ¬ (t.1 < fk.1) := by dsimp only [fk]; omega
            have h2 : t ≠ fk := fun h => by have := congrArg Fin.val h; dsimp only [fk] at this; omega
            simp [toUpperUnitMat, h1, h2]
        -- 1. Compare `(k, k)` entry -> `D1 fk = D2 fk`
        have hDk : D₁ fk = D₂ fk := by
          have hkk := congrFun (congrFun hM fk) fk; rw [hentry, hentry] at hkk
          have hsplit : ∀ x (D : Fin d → (ZMod p)ˣ) y,
              ∑ t : Fin d, toLowerUnitMat x fk t * (D t : ZMod p) * toUpperUnitMat y t fk =
              (D fk : ZMod p) + ∑ t ∈ Finset.univ.filter (fun t : Fin d => t.1 < k),
                toLowerUnitMat x fk t * (D t : ZMod p) * toUpperUnitMat y t fk := fun x D y => by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin d => t.1 < k), add_comm]
            congr 1; rw [Finset.sum_eq_single fk]
            · simp [toLowerUnitMat, toUpperUnitMat]
            · intro t ht hne
              have h1 : ¬ (t.1 < fk.1) := by have := (Finset.mem_filter.mp ht).2; dsimp only [fk]; omega
              simp [toLowerUnitMat, h1, hne.symm]
            · intro hnot; exact (hnot (by simp [fk])).elim
          rw [hsplit, hsplit] at hkk
          have hsum_eq := Finset.sum_congr (s₁ := Finset.univ.filter (fun t : Fin d => t.1 < k)) rfl
            fun t ht => hlt_eq fk fk t (Finset.mem_filter.mp ht).2
          rw [hsum_eq] at hkk; exact Units.ext (add_right_cancel hkk)
        -- 2. Compare `(i, k)` for `i > k` -> `L1 (i, k) = L2 (i, k)`
        have hLk : ∀ (i : Fin d) (hi : fk.1 < i.1), L₁ ⟨(i, fk), hi⟩ = L₂ ⟨(i, fk), hi⟩ := fun i hi => by
          have hik := congrFun (congrFun hM i) fk; rw [hentry, hentry] at hik
          have hsplit : ∀ x (D : Fin d → (ZMod p)ˣ) y,
              ∑ t : Fin d, toLowerUnitMat x i t * (D t : ZMod p) * toUpperUnitMat y t fk =
              x ⟨(i, fk), hi⟩ * (D fk : ZMod p) + ∑ t ∈ Finset.univ.filter (fun t : Fin d => t.1 < k),
                toLowerUnitMat x i t * (D t : ZMod p) * toUpperUnitMat y t fk := fun x D y => by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin d => t.1 < k), add_comm]
            congr 1; rw [Finset.sum_eq_single fk]
            · simp [toLowerUnitMat, toUpperUnitMat, hi]
            · intro t ht hne
              have hgt : k < t.1 := by
                have := (Finset.mem_filter.mp ht).2; have : t.1 ≠ k := fun h => hne (Fin.ext h); omega
              exact hvanish x D y i fk (Or.inl hi) t hgt (Or.inr rfl)
            · intro hnot; exact (hnot (by simp [fk])).elim
          rw [hsplit, hsplit, hDk] at hik
          have hsum_eq := Finset.sum_congr (s₁ := Finset.univ.filter (fun t : Fin d => t.1 < k)) rfl
            fun t ht => hlt_eq i fk t (Finset.mem_filter.mp ht).2
          rw [hsum_eq] at hik; exact (D₂ fk).isUnit.mul_right_cancel (add_right_cancel hik)
        -- 3. Compare `(k, j)` for `j > k` -> `U1 (k, j) = U2 (k, j)`
        have hUk : ∀ (j : Fin d) (hj : fk.1 < j.1), U₁ ⟨(fk, j), hj⟩ = U₂ ⟨(fk, j), hj⟩ := fun j hj => by
          have hkj := congrFun (congrFun hM fk) j; rw [hentry, hentry] at hkj
          have hsplit : ∀ x (D : Fin d → (ZMod p)ˣ) y,
              ∑ t : Fin d, toLowerUnitMat x fk t * (D t : ZMod p) * toUpperUnitMat y t j =
              (D fk : ZMod p) * y ⟨(fk, j), hj⟩ + ∑ t ∈ Finset.univ.filter (fun t : Fin d => t.1 < k),
                toLowerUnitMat x fk t * (D t : ZMod p) * toUpperUnitMat y t j := fun x D y => by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin d => t.1 < k), add_comm]
            congr 1; rw [Finset.sum_eq_single fk]
            · simp [toLowerUnitMat, toUpperUnitMat, hj]
            · intro t ht hne
              have hgt : k < t.1 := by
                have := (Finset.mem_filter.mp ht).2; have : t.1 ≠ k := fun h => hne (Fin.ext h); omega
              exact hvanish x D y fk j (Or.inr hj) t hgt (Or.inl rfl)
            · intro hnot; exact (hnot (by simp [fk])).elim
          rw [hsplit, hsplit, hDk] at hkj
          have hsum_eq := Finset.sum_congr (s₁ := Finset.univ.filter (fun t : Fin d => t.1 < k)) rfl
            fun t ht => hlt_eq fk j t (Finset.mem_filter.mp ht).2
          rw [hsum_eq] at hkj; exact (D₂ fk).isUnit.mul_left_cancel (add_right_cancel hkj)
        refine ⟨fun t ht => ?_, fun i t hit ht => ?_, fun t j htj ht => ?_⟩
        · by_cases hlt : t.1 < k
          · exact hD t hlt
          · have hteq : t = fk := Fin.ext (by dsimp only [fk]; omega)
            rw [hteq]; exact hDk
        · by_cases hlt : t.1 < k
          · exact hL i t hit hlt
          · have hteq : t = fk := Fin.ext (by dsimp only [fk]; omega)
            subst hteq; exact hLk i hit
        · by_cases hlt : t.1 < k
          · exact hU t j htj hlt
          · have hteq : t = fk := Fin.ext (by dsimp only [fk]; omega)
            subst hteq; exact hUk j htj
    rcases hstep d le_rfl with ⟨hD, hL, hU⟩
    refine Prod.ext (funext fun ⟨(i, j), h⟩ => hL i j h j.isLt)
      (Prod.ext (funext fun i => hD i i.isLt) (funext fun ⟨(i, j), h⟩ => hU i j h i.isLt))
  have hle := Fintype.card_le_of_injective toGL hinj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    ZMod.card p, ZMod.card_units_eq_totient, Nat.totient_prime hp, Fintype.card_fin,
    card_strictLowerIdx, card_strictUpperIdx] at hle
  have hmul_pow : p ^ (d * (d - 1) / 2) * ((p - 1) ^ d * p ^ (d * (d - 1) / 2)) =
      (p - 1) ^ d * p ^ (d * (d - 1)) := by
    have heven : 2 ∣ d * (d - 1) := by
      rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · have : 2 * k + 1 - 1 = 2 * k := by omega
        rw [this]; exact ⟨(2 * k + 1) * k, by ring⟩
    have hadd : d * (d - 1) / 2 + d * (d - 1) / 2 = d * (d - 1) := by
      have := Nat.mul_div_cancel' heven; omega
    calc p ^ (d * (d - 1) / 2) * ((p - 1) ^ d * p ^ (d * (d - 1) / 2))
        = (p - 1) ^ d * (p ^ (d * (d - 1) / 2) * p ^ (d * (d - 1) / 2)) := by ring
      _ = (p - 1) ^ d * p ^ (d * (d - 1) / 2 + d * (d - 1) / 2) := by rw [← pow_add]
      _ = (p - 1) ^ d * p ^ (d * (d - 1)) := by rw [hadd]
  rwa [hmul_pow] at hle

/-- **`Lemma A.1` (Matrix Range Entropy Lower Bound for `GL(d, ZMod p)`):**
`log_2 |GL(d, ZMod p)| >= d * (d - 1) * log_2 p`, showing the entrywise matrix representation
(`d^2 * ceil(log_2 p)` bits) satisfies the conciseness hypothesis of `Theorem 1.2`. -/
theorem awy18_lemA1_gl_entropy_lb (d p : ℕ) [Fact (Nat.Prime p)] :
    ((d * (d - 1) : ℕ) : ℝ) * (Real.log (p : ℝ) / Real.log 2) ≤
      Real.log (Fintype.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) : ℝ) / Real.log 2 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : p ^ (d * (d - 1)) ≤ Fintype.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) := by
    have h1 : 1 ≤ (p - 1) ^ d := Nat.one_le_pow d (p - 1) (by omega)
    calc p ^ (d * (d - 1)) = 1 * p ^ (d * (d - 1)) := (one_mul _).symm
      _ ≤ (p - 1) ^ d * p ^ (d * (d - 1)) := Nat.mul_le_mul_right _ h1
      _ ≤ _ := glCard_ge_ldu d p
  have hcardR : ((p : ℝ) ^ (d * (d - 1))) ≤
      (Fintype.card (Matrix.GeneralLinearGroup (Fin d) (ZMod p)) : ℝ) := by
    exact_mod_cast hcard
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (p : ℝ) ^ (d * (d - 1))) hcardR
  rw [Real.log_pow] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hlog2.le
  rwa [mul_div_assoc] at hdiv

/-- **`[AWY18-E5]` `Lemma A.2` Transpose Counterexample over `F_5`:**
The paper's `Lemma A.2` block product `[[A, 0], [e_{j'}^T, 1]] * [[B, 0], [0, 1]] * [[C, e_{i'}], [0, 1]]`
has bottom-right entry `B_{j', i'} + 1`, NOT `B_{i', j'} + 1`! Demonstrated explicitly on `GL(2, ZMod 5)`. -/
theorem awy18_lemA2_transpose_counterexample :
    let B : Matrix (Fin 2) (Fin 2) (ZMod 5) := ![![1, 2], ![3, 4]]
    let L : Matrix (Fin 3) (Fin 3) (ZMod 5) := ![![1, 0, 0], ![0, 1, 0], ![0, 1, 1]]
    let M : Matrix (Fin 3) (Fin 3) (ZMod 5) := ![![1, 2, 0], ![3, 4, 0], ![0, 0, 1]]
    let R : Matrix (Fin 3) (Fin 3) (ZMod 5) := ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]]
    (L * M * R) 2 2 = B 1 0 + 1 ∧ (L * M * R) 2 2 ≠ B 0 1 + 1 := by
  decide

/-- Nonsingular `(d + 1) x (d + 1)` block embedding `diag(M, 1) in GL(d + 1, ZMod p)`. -/
def embedGL {d p : ℕ} (M : Matrix.GeneralLinearGroup (Fin d) (ZMod p)) :
    Matrix.GeneralLinearGroup (Fin (d + 1)) (ZMod p) :=
  let toMat (A : Matrix (Fin d) (Fin d) (ZMod p)) : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p) :=
    fun r c =>
      if hr : r.1 < d then
        if hc : c.1 < d then A ⟨r.1, hr⟩ ⟨c.1, hc⟩ else 0
      else if c.1 < d then 0 else 1
  { val := toMat M.val
    inv := toMat M.inv
    val_inv := by
      ext r c; simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_castSucc]
      by_cases hr : r.1 < d
      · by_cases hc : c.1 < d
        · simp only [toMat, hr, hc, Fin.val_castSucc, Fin.isLt, Fin.val_last, lt_irrefl,
            ↓reduceDIte]
          have h := congrFun (congrFun M.val_inv ⟨r.1, hr⟩) ⟨c.1, hc⟩
          simp only [Matrix.mul_apply, Matrix.one_apply, Fin.mk.injEq] at h
          rw [zero_mul, add_zero, h]; simp [Fin.ext_iff]
        · simp [toMat, hr, hc, Fin.ext_iff]; omega
      · by_cases hc : c.1 < d
        · simp [toMat, hr, hc, Fin.ext_iff]; omega
        · have hreq : r = Fin.last d := Fin.ext (by have := r.isLt; simp; omega)
          have hceq : c = Fin.last d := Fin.ext (by have := c.isLt; simp; omega)
          subst hreq; subst hceq; simp [toMat]
    inv_val := by
      ext r c; simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_castSucc]
      by_cases hr : r.1 < d
      · by_cases hc : c.1 < d
        · simp only [toMat, hr, hc, Fin.val_castSucc, Fin.isLt, Fin.val_last, lt_irrefl,
            ↓reduceDIte]
          have h := congrFun (congrFun M.inv_val ⟨r.1, hr⟩) ⟨c.1, hc⟩
          simp only [Matrix.mul_apply, Matrix.one_apply, Fin.mk.injEq] at h
          rw [zero_mul, add_zero, h]; simp [Fin.ext_iff]
        · simp [toMat, hr, hc, Fin.ext_iff]; omega
      · by_cases hc : c.1 < d
        · simp [toMat, hr, hc, Fin.ext_iff]; omega
        · have hreq : r = Fin.last d := Fin.ext (by have := r.isLt; simp; omega)
          have hceq : c = Fin.last d := Fin.ext (by have := c.isLt; simp; omega)
          subst hreq; subst hceq; simp [toMat] }

/-- Elementary transvection `I + E_{a, b} in GL(m, ZMod p)` for any `a != b`. -/
def elemGL {m p : ℕ} (a b : Fin m) (hab : a ≠ b) : Matrix.GeneralLinearGroup (Fin m) (ZMod p) :=
  let vMat : Matrix (Fin m) (Fin m) (ZMod p) :=
    fun r c => if r = c then 1 else if r = a ∧ c = b then 1 else 0
  let iMat : Matrix (Fin m) (Fin m) (ZMod p) :=
    fun r c => if r = c then 1 else if r = a ∧ c = b then -1 else 0
  { val := vMat
    inv := iMat
    val_inv := by
      ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hra : r = a
      · subst r
        by_cases hcb : c = b
        · subst c
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, vMat a k * iMat k b = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hk1 : k ≠ b := (Finset.mem_erase.mp hk).1
              have hk2 : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [vMat, iMat, hk1, hk2.symm]
          rw [hrest, add_zero]; simp [vMat, iMat, hab]
        · rw [Finset.sum_eq_single a]
          · simp [vMat, iMat, hcb]
          · intro k _ hka
            by_cases hkb : k = b
            · subst k; simp [vMat, iMat, Ne.symm hcb, hab.symm]
            · simp [vMat, iMat, hka.symm, hkb]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single r]
        · simp [vMat, iMat, hra]
        · intro k _ hkr; simp [vMat, iMat, hkr.symm, hra]
        · intro h; exact (h (Finset.mem_univ _)).elim
    inv_val := by
      ext r c; rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases hra : r = a
      · subst r
        by_cases hcb : c = b
        · subst c
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
          have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, iMat a k * vMat k b = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hk1 : k ≠ b := (Finset.mem_erase.mp hk).1
              have hk2 : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
              simp [vMat, iMat, hk1, hk2.symm]
          rw [hrest, add_zero]; simp [vMat, iMat, hab]
        · rw [Finset.sum_eq_single a]
          · simp [vMat, iMat, hcb]
          · intro k _ hka
            by_cases hkb : k = b
            · subst k; simp [vMat, iMat, Ne.symm hcb, hab.symm]
            · simp [vMat, iMat, hka.symm, hkb]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single r]
        · simp [vMat, iMat, hra]
        · intro k _ hkr; simp [vMat, iMat, hkr.symm, hra]
        · intro h; exact (h (Finset.mem_univ _)).elim }

/-- Entrywise evaluation of `embedGL M`. -/
theorem embedGL_val_apply {d p : ℕ} (M : Matrix.GeneralLinearGroup (Fin d) (ZMod p))
    (r c : Fin (d + 1)) :
    (embedGL M).val r c =
      if hr : r.1 < d then if hc : c.1 < d then M.val ⟨r.1, hr⟩ ⟨c.1, hc⟩ else 0
      else if c.1 < d then 0 else 1 := rfl

/-- Entrywise evaluation of `elemGL a b hab`. -/
theorem elemGL_val_apply {m p : ℕ} (a b : Fin m) (hab : a ≠ b) (r c : Fin m) :
    (elemGL (p := p) a b hab).val r c =
      if r = c then 1 else if r = a ∧ c = b then 1 else 0 := rfl

/-- Repaired left row-selector `[[M, 0], [e_{i'}^T, 1]] in GL(d + 1, ZMod p)` (`[AWY18-E5]`). -/
def embedGLLeft {d p : ℕ} (M : Matrix.GeneralLinearGroup (Fin d) (ZMod p)) (i' : Fin d) :
    Matrix.GeneralLinearGroup (Fin (d + 1)) (ZMod p) :=
  embedGL M * elemGL (Fin.last d) i'.castSucc (Fin.castSucc_ne_last i').symm

/-- Repaired right column-selector `[[M, e_{j'}], [0, 1]] in GL(d + 1, ZMod p)` (`[AWY18-E5]`). -/
def embedGLRight {d p : ℕ} (M : Matrix.GeneralLinearGroup (Fin d) (ZMod p)) (j' : Fin d) :
    Matrix.GeneralLinearGroup (Fin (d + 1)) (ZMod p) :=
  elemGL j'.castSucc (Fin.last d) (Fin.castSucc_ne_last j') * embedGL M

/-- `embedGL` is a group homomorphism `GL(d, ZMod p) -> GL(d + 1, ZMod p)`. -/
theorem embedGL_mul {d p : ℕ} (A B : Matrix.GeneralLinearGroup (Fin d) (ZMod p)) :
    embedGL (A * B) = embedGL A * embedGL B := by
  apply Units.ext; ext r c
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, embedGL_val_apply]
  simp only [embedGL_val_apply, Units.val_mul, Matrix.mul_apply, Fin.val_castSucc, Fin.isLt,
    Fin.val_last, lt_irrefl, ↓reduceDIte]
  by_cases hr : r.1 < d
  · by_cases hc : c.1 < d
    · simp [hr, hc]
    · simp [hr, hc]
  · by_cases hc : c.1 < d
    · simp [hr, hc]
    · simp [hr, hc]

/-- `embedGL` preserves the group identity `1`. -/
theorem embedGL_one (d p : ℕ) : embedGL (1 : Matrix.GeneralLinearGroup (Fin d) (ZMod p)) = 1 := by
  apply Units.ext; ext r c
  rw [Units.val_one, Matrix.one_apply, embedGL_val_apply, Units.val_one]
  by_cases hr : r.1 < d
  · by_cases hc : c.1 < d
    · simp [hr, hc, Matrix.one_apply, Fin.ext_iff]
    · simp [hr, hc, Fin.ext_iff]; omega
  · by_cases hc : c.1 < d
    · simp [hr, hc, Fin.ext_iff]; omega
    · have : r.1 = d := by have := r.isLt; omega
      have : c.1 = d := by have := c.isLt; omega
      simp [Fin.ext_iff, *]

/-- **Repaired `Lemma A.2` Entry-Extraction Identity (`[AWY18-E5]`):**
For ANY `A, B, C in GL(d, ZMod p)` and `i', j' : Fin d`, the bottom-right entry of
`embedGLLeft A i' * embedGL B * embedGLRight C j'` equals `B i' j' + 1` (not transposed!). -/
theorem embedGL_range_extract {d p : ℕ} (A B C : Matrix.GeneralLinearGroup (Fin d) (ZMod p))
    (i' j' : Fin d) :
    ((embedGLLeft A i' * embedGL B * embedGLRight C j').val) (Fin.last d) (Fin.last d) =
      B.val i' j' + 1 := by
  dsimp only [embedGLLeft, embedGLRight]
  have h1 : ∀ (X : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p)),
      ((embedGL A).val * X) (Fin.last d) (Fin.last d) = X (Fin.last d) (Fin.last d) := fun X => by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [embedGL_val_apply]
  have h2 : ∀ (X : Matrix (Fin (d + 1)) (Fin (d + 1)) (ZMod p)),
      (X * (embedGL C).val) (Fin.last d) (Fin.last d) = X (Fin.last d) (Fin.last d) := fun X => by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [embedGL_val_apply]
  simp only [Units.val_mul, Matrix.mul_assoc]
  rw [h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.mul_assoc]
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hlast_term : (elemGL (p := p) (Fin.last d) i'.castSucc (Fin.castSucc_ne_last i').symm).val
      (Fin.last d) (Fin.last d) *
      ((embedGL B).val * (elemGL (p := p) j'.castSucc (Fin.last d) (Fin.castSucc_ne_last j')).val)
      (Fin.last d) (Fin.last d) = 1 := by
    rw [elemGL_val_apply]; simp only [↓reduceIte, one_mul]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [embedGL_val_apply, elemGL_val_apply]
  rw [hlast_term]
  congr 1
  rw [Finset.sum_eq_single i']
  · rw [elemGL_val_apply]
    simp only [(Fin.castSucc_ne_last i').symm, ↓reduceIte, true_and, one_mul]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    have h0 : (embedGL B).val i'.castSucc (Fin.last d) *
        (elemGL (p := p) j'.castSucc (Fin.last d) (Fin.castSucc_ne_last j')).val (Fin.last d) (Fin.last d) = 0 := by
      simp [embedGL_val_apply]
    rw [h0, add_zero, Finset.sum_eq_single j']
    · simp [embedGL_val_apply, elemGL_val_apply, Fin.castSucc_ne_last]
    · intro k _ hkj
      have hne : k.castSucc ≠ j'.castSucc := fun h => hkj (Fin.castSucc_inj.mp h)
      simp [elemGL_val_apply, Fin.castSucc_ne_last, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hki
    have hne : k.castSucc ≠ i'.castSucc := fun h => hki (Fin.castSucc_inj.mp h)
    simp [elemGL_val_apply, (Fin.castSucc_ne_last k).symm, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Operations of the Matrix Product Problem over `n` matrices in group `G`:
update a matrix, or query the bottom-right / designated entry (or a bit of it) of the WHOLE product! -/
inductive MatrixProdOp (G : Type) (n : ℕ) : Type where
  | update (idx : Fin n) (val : G) : MatrixProdOp G n
  | prodQuery : MatrixProdOp G n

/-- Generic padded-array product decomposition for `Lemma A.2` and `Lemma A.3`. -/
private theorem paddedRangeProduct_eq {G H : Type} [Monoid G] [Monoid H] {n : ℕ}
    (emb : G → H) (hemb_mul : ∀ x y, emb (x * y) = emb x * emb y) (hemb_one : emb 1 = 1)
    (gL gR : H) (M : Fin n → G) (a b : Fin n) (hab : a.1 ≤ b.1) :
    let padded : Fin (n + 2) → H := fun t =>
      if ht0 : t.1 = 0 then 1
      else if htn : t.1 ≤ n then emb (M ⟨t.1 - 1, by omega⟩) else 1
    let M_pre : G := if _ha0 : a.1 = 0 then 1 else M ⟨a.1 - 1, by omega⟩
    let M_post : G := if _hbn : b.1 + 1 = n then 1 else M ⟨b.1 + 1, by omega⟩
    let patched := Function.update
      (Function.update padded ⟨a.1, by omega⟩ (emb M_pre * gL))
      ⟨b.1 + 2, by omega⟩ (gR * emb M_post)
    ∃ A₀ C₀ : G,
      prefixProd patched (n + 2) le_rfl =
        (emb (A₀ * M_pre) * gL) *
          emb (segProd M a.1 (b.1 - a.1 + 1) (by have := b.isLt; omega)) *
          (gR * emb (M_post * C₀)) := by
  dsimp only
  set padded : Fin (n + 2) → H := fun t =>
    if ht0 : t.1 = 0 then 1
    else if htn : t.1 ≤ n then emb (M ⟨t.1 - 1, by omega⟩) else 1
  set M_pre : G := if _ha0 : a.1 = 0 then 1 else M ⟨a.1 - 1, by omega⟩
  set M_post : G := if _hbn : b.1 + 1 = n then 1 else M ⟨b.1 + 1, by omega⟩
  set patched := Function.update
    (Function.update padded ⟨a.1, by omega⟩ (emb M_pre * gL))
    ⟨b.1 + 2, by omega⟩ (gR * emb M_post)
  have hpref_embed : ∀ (s len : ℕ) (h : s + len ≤ n),
      segProd padded (s + 1) len (by omega) = emb (segProd M s len h) := by
    intro s len; induction len with
    | zero => intro _; simp [segProd, hemb_one]
    | succ len ih =>
      intro h; simp only [segProd]; rw [ih (by omega), hemb_mul]
      congr 1; dsimp only [padded]
      have h1 : ¬ (s + 1 + len = 0) := by omega
      have h2 : s + 1 + len ≤ n := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; exact congrArg M (Fin.ext (by dsimp only; omega))
  have hpre_pad : ∀ (k : ℕ) (hk : k ≤ a.1), ∃ A₀ : G, prefixProd patched k (by omega) = emb A₀ := by
    intro k; induction k with
    | zero => intro _; exact ⟨1, hemb_one.symm⟩
    | succ k ih =>
      intro hk; rcases ih (by omega) with ⟨A₀, hA₀⟩
      simp only [prefixProd]; rw [hA₀]
      have hne1 : (⟨k, by omega⟩ : Fin (n + 2)) ≠ ⟨b.1 + 2, by omega⟩ := Fin.ne_of_lt (by simp; omega)
      have hne2 : (⟨k, by omega⟩ : Fin (n + 2)) ≠ ⟨a.1, by omega⟩ := Fin.ne_of_lt (by simp; omega)
      have hpat : patched ⟨k, by omega⟩ = padded ⟨k, by omega⟩ := by
        dsimp only [patched]; rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
      rw [hpat]; dsimp only [padded]
      split_ifs with h0 hle
      · exact ⟨A₀ * 1, by rw [hemb_mul, hemb_one]⟩
      · exact ⟨A₀ * M ⟨k - 1, by omega⟩, (hemb_mul _ _).symm⟩
      · exact ⟨A₀ * 1, by rw [hemb_mul, hemb_one]⟩
  have hpost_pad : ∀ (len : ℕ) (hlen : b.1 + 3 + len ≤ n + 2),
      ∃ C₀ : G, segProd patched (b.1 + 3) len hlen = emb C₀ := by
    intro len; induction len with
    | zero => intro _; exact ⟨1, hemb_one.symm⟩
    | succ len ih =>
      intro hlen; rcases ih (by omega) with ⟨C₀, hC₀⟩
      simp only [segProd]; rw [hC₀]
      have hne1 : (⟨b.1 + 3 + len, by omega⟩ : Fin (n + 2)) ≠ ⟨b.1 + 2, by omega⟩ :=
        Fin.ne_of_gt (by simp; omega)
      have hne2 : (⟨b.1 + 3 + len, by omega⟩ : Fin (n + 2)) ≠ ⟨a.1, by omega⟩ :=
        Fin.ne_of_gt (by simp; omega)
      have hpat : patched ⟨b.1 + 3 + len, by omega⟩ = padded ⟨b.1 + 3 + len, by omega⟩ := by
        dsimp only [patched]; rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
      rw [hpat]; dsimp only [padded]
      split_ifs with h0 hle
      · exact ⟨C₀ * 1, by rw [hemb_mul, hemb_one]⟩
      · exact ⟨C₀ * M ⟨b.1 + 3 + len - 1, by omega⟩, (hemb_mul _ _).symm⟩
      · exact ⟨C₀ * 1, by rw [hemb_mul, hemb_one]⟩
  rcases hpre_pad a.1 le_rfl with ⟨A₀, hA₀⟩
  rcases hpost_pad (n + 2 - (b.1 + 3)) (by have := b.isLt; omega) with ⟨C₀, hC₀⟩
  have hB_mid : segProd patched (a.1 + 1) (b.1 - a.1 + 1) (by have := b.isLt; omega) =
      emb (segProd M a.1 (b.1 - a.1 + 1) (by have := b.isLt; omega)) := by
    rw [← hpref_embed a.1 (b.1 - a.1 + 1) (by have := b.isLt; omega)]
    refine segProd_congr _ _ _ _ _ fun t h1 h2 => ?_
    have hne1 : t ≠ ⟨b.1 + 2, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    have hne2 : t ≠ ⟨a.1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    dsimp only [patched]; rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
  have hAtA : patched ⟨a.1, by omega⟩ = emb M_pre * gL := by
    have hne : (⟨a.1, by omega⟩ : Fin (n + 2)) ≠ ⟨b.1 + 2, by omega⟩ := Fin.ne_of_lt (by simp; omega)
    dsimp only [patched]; rw [Function.update_of_ne hne, Function.update_self]
  have hAtB : patched ⟨b.1 + 2, by omega⟩ = gR * emb M_post := by
    dsimp only [patched]; rw [Function.update_self]
  refine ⟨A₀, C₀, ?_⟩
  have h1 : n + 2 = (b.1 + 3) + (n + 2 - (b.1 + 3)) := by have := b.isLt; omega
  have h2 : b.1 + 2 = (a.1 + 1) + (b.1 - a.1 + 1) := by omega
  have hfull := prefixProd_add patched (b.1 + 3) (n + 2 - (b.1 + 3)) (by omega)
  have hfull' : prefixProd patched (n + 2) le_rfl =
      prefixProd patched (b.1 + 3) (by have := b.isLt; omega) *
        segProd patched (b.1 + 3) (n + 2 - (b.1 + 3)) (by have := b.isLt; omega) := by
    convert hfull using 1; congr 1
  rw [hfull', hC₀]
  change (prefixProd patched (b.1 + 2) (by have := b.isLt; omega) * patched ⟨b.1 + 2, by omega⟩) *
      emb C₀ = _
  have hb2 := prefixProd_add patched (a.1 + 1) (b.1 - a.1 + 1) (by have := b.isLt; omega)
  have hb2' : prefixProd patched (b.1 + 2) (by have := b.isLt; omega) =
      prefixProd patched (a.1 + 1) (by have := a.isLt; omega) *
        segProd patched (a.1 + 1) (b.1 - a.1 + 1) (by have := b.isLt; omega) := by
    convert hb2 using 1; congr 1
  rw [hb2', hB_mid, hAtB]
  change ((prefixProd patched a.1 (by omega) * patched ⟨a.1, by omega⟩) *
      emb (segProd M a.1 (b.1 - a.1 + 1) _)) * (gR * emb M_post) * emb C₀ = _
  rw [hA₀, hAtA, hemb_mul A₀ M_pre, hemb_mul M_post C₀]
  simp only [mul_assoc]

/-- **`Lemma A.2` (Repaired Matrix Range -> Matrix Product Reduction, `[AWY18-E5]`):**
Using `n + 2` matrices in `GL(d + 1, ZMod p)` padded with `M_0 = M_{n+1} = I`, any sequence
`M_0, ..., M_{n-1} in GL(d, ZMod p)` embeds via `embedGL` so that EVERY range query
`(M_a ... M_b)_{i', j'}` (`0 <= a <= b < n`, including boundary cases `a = 0` and `b = n - 1`)
is extracted as `(fullProd)_{d, d} - 1` using `4` updates + `1` full-product query (`5` ops total),
and every update translates to `1` update! -/
theorem awy18_lemA2_matrix_range_to_product {n d p : ℕ}
    (M : Fin n → Matrix.GeneralLinearGroup (Fin d) (ZMod p))
    (a b : Fin n) (hab : a.1 ≤ b.1) (i' j' : Fin d) :
    let padded : Fin (n + 2) → Matrix.GeneralLinearGroup (Fin (d + 1)) (ZMod p) := fun t =>
      if ht0 : t.1 = 0 then 1
      else if htn : t.1 ≤ n then embedGL (M ⟨t.1 - 1, by omega⟩)
      else 1
    let patched := Function.update
      (Function.update padded ⟨a.1, by omega⟩
        (embedGLLeft (if _ha0 : a.1 = 0 then 1 else M ⟨a.1 - 1, by omega⟩) i'))
      ⟨b.1 + 2, by omega⟩
      (embedGLRight (if _hbn : b.1 + 1 = n then 1 else M ⟨b.1 + 1, by omega⟩) j')
    (prefixProd patched (n + 2) le_rfl).val (Fin.last d) (Fin.last d) - 1 =
      (segProd M a.1 (b.1 - a.1 + 1) (by have := b.isLt; omega)).val i' j' := by
  dsimp only [embedGLLeft, embedGLRight]
  obtain ⟨A₀, C₀, hdecomp⟩ := paddedRangeProduct_eq embedGL embedGL_mul (embedGL_one d p)
    (elemGL (Fin.last d) i'.castSucc (Fin.castSucc_ne_last i').symm)
    (elemGL j'.castSucc (Fin.last d) (Fin.castSucc_ne_last j')) M a b hab
  rw [hdecomp]
  have he := embedGL_range_extract (A₀ * (if _ha0 : a.1 = 0 then 1 else M ⟨a.1 - 1, by omega⟩))
    (segProd M a.1 (b.1 - a.1 + 1) (by have := b.isLt; omega))
    ((if _hbn : b.1 + 1 = n then 1 else M ⟨b.1 + 1, by omega⟩) * C₀) i' j'
  dsimp only [embedGLLeft, embedGLRight] at he
  rw [he]; ring

/-- Invertible upper-triangular `d x d` matrices `GL_up(d, ZMod p)`. -/
def UpperTriGL (d p : ℕ) :=
  { M : Matrix.GeneralLinearGroup (Fin d) (ZMod p) // ∀ i j : Fin d, j.1 < i.1 → M.val i j = 0 }

/-- Upper-triangularity of matrix inverse for invertible upper-triangular matrices over a field. -/
theorem upperTri_inv {d p : ℕ} [Fact (Nat.Prime p)]
    (M : Matrix.GeneralLinearGroup (Fin d) (ZMod p))
    (hup : ∀ i j : Fin d, j.1 < i.1 → M.val i j = 0) :
    ∀ i j : Fin d, j.1 < i.1 → M.inv i j = 0 := by
  have hdiag_ne : ∀ k : Fin d, M.val k k ≠ 0 := by
    intro k hk0
    have hdet0 : M.val.det = 0 := by
      rw [det_eq_prod_diag_of_upper M.val (fun i j hij => hup i j hij)]
      exact Finset.prod_eq_zero (Finset.mem_univ k) hk0
    have hu : IsUnit M.val.det := by
      have h1 : M.val.det * M.inv.det = 1 := by
        rw [← Matrix.det_mul, M.val_inv, Matrix.det_one]
      exact isUnit_iff_exists_inv.mpr ⟨M.inv.det, h1⟩
    rw [hdet0] at hu; exact not_isUnit_zero hu
  -- Induction on `gap = d - 1 - i.1` (bottom row upwards!)
  suffices ∀ (step : ℕ) (i j : Fin d), d - 1 - i.1 < step → j.1 < i.1 → M.inv i j = 0 by
    intro i j hij; exact this d i j (by have := i.isLt; omega) hij
  intro step; induction step with
  | zero => intro _ _ h; omega
  | succ step ih =>
    intro i j hstep hij
    have hmul := congrFun (congrFun M.val_inv i) j
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, show i.1 ≠ j.1 by omega, ↓reduceIte] at hmul
    rw [Finset.sum_eq_single i] at hmul
    · exact (mul_eq_zero.mp hmul).resolve_left (hdiag_ne i)
    · intro k _ hki
      by_cases hlt : k.1 < i.1
      · rw [hup i k hlt, zero_mul]
      · have hgt : i.1 < k.1 := by have : k.1 ≠ i.1 := fun h => hki (Fin.ext h); omega
        rw [ih k j (by omega) (by omega), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

instance {d p : ℕ} [Fact (Nat.Prime p)] : Group (UpperTriGL d p) where
  mul A B := ⟨A.1 * B.1, fun i j hij => by
    simp only [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k.1 < i.1
    · rw [A.2 i k hki, zero_mul]
    · rw [B.2 k j (by omega), mul_zero]⟩
  one := ⟨1, fun i j hij => by simp [Fin.ext_iff, show i.1 ≠ j.1 by omega]⟩
  inv A := ⟨A.1⁻¹, upperTri_inv A.1 A.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel a.1)

noncomputable instance {d p : ℕ} [Fact (Nat.Prime p)] : Fintype (UpperTriGL d p) := by
  letI : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  unfold UpperTriGL; exact Fintype.ofFinite _
instance {d p : ℕ} : DecidableEq (UpperTriGL d p) := by unfold UpperTriGL; infer_instance
instance {d p : ℕ} [Fact (Nat.Prime p)] : Nonempty (UpperTriGL d p) := ⟨1⟩

/-- **`[AWY18-E5]` `Lemma A.3` Counterexample #1 (Singular Gadget `det = 0` over `F_5`):**
The paper's `Lemma A.3` left gadget `diag(N_{(0, 1)}, I_2)` has determinant `0` and is NOT
invertible in `GL_up(4, ZMod 5)`. -/
theorem awy18_lemA3_singular_gadget_counterexample :
    let G_paper : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
      ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    G_paper.det = 0 := by
  decide

/-- **`[AWY18-E5]` `Lemma A.3` Counterexample #2 (`A_{0, 0}` Contamination & Transposition over `F_5`):**
Even ignoring singularity, the paper's `Lemma A.3` product yields `A_{0, 0} * B_{j, i}` instead of
`B_{i, j}`, demonstrated explicitly on invertible upper-triangular matrices over `ZMod 5`. -/
theorem awy18_lemA3_prefix_contamination_counterexample :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 5) := ![![2, 1], ![0, 3]]
    let B : Matrix (Fin 2) (Fin 2) (ZMod 5) := ![![1, 3], ![0, 4]]
    let N01 : Matrix (Fin 2) (Fin 2) (ZMod 5) := ![![0, 1], ![0, 0]]
    let N00 : Matrix (Fin 2) (Fin 2) (ZMod 5) := ![![1, 0], ![0, 0]]
    A.det ≠ 0 ∧ B.det ≠ 0 ∧
      (A * N01 * B * N00) 0 0 = A 0 0 * B 1 0 ∧ (A * N01 * B * N00) 0 0 ≠ B 0 1 := by
  decide

/-- Block matrix `diag(1, A, 1)` of size `(d + 2) x (d + 2)`. -/
def embedUpMat {d p : ℕ} (A : Matrix (Fin d) (Fin d) (ZMod p)) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) (ZMod p) :=
  fun r c =>
    if hr0 : r.1 = 0 then if c.1 = 0 then 1 else 0
    else if hr : r.1 ≤ d then
      if hc0 : c.1 = 0 then 0
      else if hc : c.1 ≤ d then A ⟨r.1 - 1, by omega⟩ ⟨c.1 - 1, by omega⟩
      else 0
    else if c.1 = d + 1 then 1 else 0

/-- `embedUpMat` is multiplicative on `d x d` matrices over `ZMod p`. -/
theorem embedUpMat_mul {d p : ℕ} (A B : Matrix (Fin d) (Fin d) (ZMod p)) :
    embedUpMat A * embedUpMat B = embedUpMat (A * B) := by
  ext r c
  by_cases hr0 : r.1 = 0
  · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, by omega⟩]
    · by_cases hc0 : c.1 = 0 <;> simp [embedUpMat, hr0, hc0]
    · intro k _ hk0; simp [embedUpMat, hr0, show k.1 ≠ 0 from fun h => hk0 (Fin.ext h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · by_cases hr : r.1 ≤ d
    · by_cases hc0 : c.1 = 0
      · rw [Matrix.mul_apply, Finset.sum_eq_zero]; · simp [embedUpMat, hr0, hr, hc0]
        intro k _; by_cases hk0 : k.1 = 0 <;> [simp [embedUpMat, hr0, hr, hk0];
          (by_cases hk : k.1 ≤ d <;> simp [embedUpMat, hr0, hr, hk0, hk, hc0])]
      · by_cases hc : c.1 ≤ d
        · rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          simp only [embedUpMat, hr0, hr, hc0, hc, ↓reduceDIte, Fin.val_zero, zero_mul, zero_add,
            Fin.val_succ, Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel,
            show ∀ k : Fin d, k.1 + 1 ≠ 0 from fun _ => Nat.succ_ne_zero _,
            show ∀ k : Fin d, k.1 + 1 ≤ d from fun k => k.isLt,
            show ¬ (d + 1 = 0) by omega, show ¬ (d + 1 ≤ d) by omega, add_zero, Matrix.mul_apply]
        · rw [Matrix.mul_apply, Finset.sum_eq_zero]; · simp [embedUpMat, hr0, hr, hc0, hc]
          intro k _; by_cases hk0 : k.1 = 0 <;> [simp [embedUpMat, hr0, hr, hk0];
            (by_cases hk : k.1 ≤ d <;> simp [embedUpMat, hr0, hr, hk0, hk, hc0, hc])]
    · have hrd : r.1 = d + 1 := by have := r.isLt; omega
      rw [Matrix.mul_apply, Finset.sum_eq_single ⟨d + 1, by omega⟩]
      · by_cases hcd : c.1 = d + 1 <;> simp [embedUpMat, hr0, hr, hcd]
      · intro k _ hkd; simp [embedUpMat, hr0, hr, show k.1 ≠ d + 1 from fun h => hkd (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- `embedUpMat` maps the `d x d` identity matrix to the `(d + 2) x (d + 2)` identity. -/
theorem embedUpMat_one (d p : ℕ) : embedUpMat (1 : Matrix (Fin d) (Fin d) (ZMod p)) = 1 := by
  ext r c; rw [Matrix.one_apply]; dsimp only [embedUpMat]
  by_cases hr0 : r.1 = 0
  · by_cases hc0 : c.1 = 0
    · simp [hr0, hc0, Fin.ext_iff]
    · simp [hr0, hc0, Fin.ext_iff]; omega
  · by_cases hr : r.1 ≤ d
    · by_cases hc0 : c.1 = 0
      · simp [hr0, hr, hc0, Fin.ext_iff]
      · by_cases hc : c.1 ≤ d
        · have heq : ((⟨r.1 - 1, by omega⟩ : Fin d) = ⟨c.1 - 1, by omega⟩) ↔ (r = c) := by
            simp [Fin.ext_iff]; omega
          simp [hr0, hr, hc0, hc, Matrix.one_apply, heq]
        · simp [hr0, hr, hc0, hc, Fin.ext_iff]; omega
    · have hrd : r.1 = d + 1 := by have := r.isLt; omega
      by_cases hcd : c.1 = d + 1
      · simp [hrd, hcd, Fin.ext_iff]
      · have hne : r ≠ c := fun h => hcd (by rw [← h]; exact hrd)
        simp [hr0, hr, hcd, hne]

/-- Repaired nonsingular `(d + 2) x (d + 2)` upper-triangular embedding `diag(1, M, 1) in GL_up(d + 2, ZMod p)`. -/
def embedUpGL {d p : ℕ} [Fact (Nat.Prime p)] (M : UpperTriGL d p) : UpperTriGL (d + 2) p :=
  ⟨{ val := embedUpMat M.1.val
     inv := embedUpMat M.1.inv
     val_inv := by rw [embedUpMat_mul, M.1.val_inv, embedUpMat_one]
     inv_val := by rw [embedUpMat_mul, M.1.inv_val, embedUpMat_one] },
   fun i j hij => by
     dsimp only [embedUpMat]
     split_ifs with h1 h2 h3 h4 h5
     · omega
     · rfl
     · rfl
     · exact M.2 ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩ (by dsimp only; omega)
     · rfl
     · omega
     · rfl⟩

/-- Entrywise evaluation of `embedUpGL M`. -/
theorem embedUpGL_val_apply {d p : ℕ} [Fact (Nat.Prime p)] (M : UpperTriGL d p)
    (r c : Fin (d + 2)) :
    (embedUpGL M).1.val r c =
      if hr0 : r.1 = 0 then if c.1 = 0 then 1 else 0
      else if hr : r.1 ≤ d then
        if hc0 : c.1 = 0 then 0
        else if hc : c.1 ≤ d then M.1.val ⟨r.1 - 1, by omega⟩ ⟨c.1 - 1, by omega⟩
        else 0
      else if c.1 = d + 1 then 1 else 0 := rfl

/-- Repaired nonsingular upper-triangular elementary gadget `I + E_{a, b} in GL_up(m, ZMod p)` for `a < b`. -/
def elemUpGL {m p : ℕ} [Fact (Nat.Prime p)] (a b : Fin m) (hab : a.1 < b.1) : UpperTriGL m p :=
  ⟨elemGL a b (Fin.ne_of_lt (Fin.lt_def.mpr hab)), fun i j hij => by
     have hne : i ≠ j := Fin.ne_of_gt (Fin.lt_def.mpr hij)
     have hnot : ¬ (i = a ∧ j = b) := fun ⟨h1, h2⟩ => by subst h1; subst h2; omega
     rw [elemGL_val_apply]; simp [hne, hnot]⟩

/-- Repaired nonsingular upper-triangular left & right query gadgets in `GL_up(d + 2, ZMod p)`. -/
def embedUpGLLeft {d p : ℕ} [Fact (Nat.Prime p)] (M : UpperTriGL d p) (i : Fin d) :
    UpperTriGL (d + 2) p :=
  embedUpGL M * elemUpGL ⟨0, by omega⟩ ⟨i.1 + 1, by omega⟩ (by simp)

/-- Repaired nonsingular upper-triangular right query gadget in `GL_up(d + 2, ZMod p)`. -/
def embedUpGLRight {d p : ℕ} [Fact (Nat.Prime p)] (M : UpperTriGL d p) (j : Fin d) :
    UpperTriGL (d + 2) p :=
  elemUpGL ⟨j.1 + 1, by omega⟩ ⟨d + 1, by omega⟩ (Nat.succ_lt_succ j.isLt) * embedUpGL M

/-- **Repaired `Lemma A.3` Exact Top-Right Extraction Identity (`[AWY18-E5]`):**
For ANY `A, B, C in GL_up(d, ZMod p)` and `i, j : Fin d`, the top-right entry `(0, d + 1)` of
`embedUpGLLeft A i * embedUpGL B * embedUpGLRight C j` equals `B i j` EXACTLY (no transpose,
no `+ 1` shift, no `A_{0, 0}` contamination, and every factor is invertible upper-triangular!). -/
theorem embedUpGL_range_extract {d p : ℕ} [Fact (Nat.Prime p)] (A B C : UpperTriGL d p) (i j : Fin d) :
    (embedUpGLLeft A i * embedUpGL B * embedUpGLRight C j).1.val ⟨0, by omega⟩ ⟨d + 1, by omega⟩ =
      B.1.val i j := by
  dsimp only [embedUpGLLeft, embedUpGLRight]
  have hL0 : ∀ X : Matrix (Fin (d + 2)) (Fin (d + 2)) (ZMod p),
      ((embedUpGL A).1.val * X) ⟨0, by omega⟩ ⟨d + 1, by omega⟩ = X ⟨0, by omega⟩ ⟨d + 1, by omega⟩ := fun X => by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [embedUpGL_val_apply]
    · intro k _ hk0
      have hne : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
      simp [embedUpGL_val_apply, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hR0 : ∀ X : Matrix (Fin (d + 2)) (Fin (d + 2)) (ZMod p),
      (X * (embedUpGL C).1.val) ⟨0, by omega⟩ ⟨d + 1, by omega⟩ = X ⟨0, by omega⟩ ⟨d + 1, by omega⟩ := fun X => by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨d + 1, by omega⟩]
    · simp [embedUpGL_val_apply]
    · intro k _ hkd
      have hlt : k.1 ≤ d := by have := k.isLt; have : k.1 ≠ d + 1 := fun h => hkd (Fin.ext h); omega
      by_cases hk0 : k.1 = 0 <;> simp [embedUpGL_val_apply, hk0, hlt]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmul_val : ∀ X Y : UpperTriGL (d + 2) p, (X * Y).1.val = X.1.val * Y.1.val := fun _ _ => rfl
  simp only [hmul_val, Matrix.mul_assoc]
  rw [hL0]
  simp only [← Matrix.mul_assoc]
  rw [hR0, Matrix.mul_assoc]
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
  · have h0ne : (⟨0, by omega⟩ : Fin (d + 2)) ≠ ⟨i.1 + 1, by omega⟩ :=
      Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.succ_pos i.1))
    simp only [elemUpGL, elemGL_val_apply, h0ne, ↓reduceIte, true_and, one_mul]
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.1 + 1, by omega⟩]
    · have hjne : (⟨j.1 + 1, by omega⟩ : Fin (d + 2)) ≠ ⟨d + 1, by omega⟩ :=
        Fin.ne_of_lt (Nat.succ_lt_succ j.isLt)
      simp [embedUpGL_val_apply, elemGL_val_apply, hjne,
        show i.1 + 1 ≤ d from i.isLt, show j.1 + 1 ≤ d from j.isLt]
    · intro k _ hkj
      by_cases hkd : k = ⟨d + 1, by omega⟩
      · subst k; simp [embedUpGL_val_apply, show i.1 + 1 ≤ d from i.isLt]
      · simp [elemGL_val_apply, hkd, hkj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hki
    by_cases hk0 : k = ⟨0, by omega⟩
    · subst k
      have hB0 : ∀ c : Fin (d + 2), c.1 ≠ 0 → (embedUpGL B).1.val ⟨0, by omega⟩ c = 0 := fun c hc => by
        simp [embedUpGL_val_apply, hc]
      have hprod0 : ((embedUpGL B).1.val *
          (elemUpGL (m := d + 2) (p := p) ⟨j.1 + 1, by omega⟩ ⟨d + 1, by omega⟩
            (Nat.succ_lt_succ j.isLt)).1.val)
          ⟨0, by omega⟩ ⟨d + 1, by omega⟩ = 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_zero]
        intro t _; by_cases ht0 : t.1 = 0
        · have ht_eq : t = ⟨0, by omega⟩ := Fin.ext ht0
          rw [ht_eq]
          simp [elemUpGL, elemGL_val_apply]
        · rw [hB0 t ht0, zero_mul]
      rw [hprod0, mul_zero]
    · have hne0k : (0 : Fin (d + 2)) ≠ k := fun h => hk0 h.symm
      dsimp only [elemUpGL]
      rw [elemGL_val_apply]
      simp only [Fin.mk_zero, hne0k, ↓reduceIte, hki, and_false, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `embedUpGL` is multiplicative on `UpperTriGL d p`. -/
theorem embedUpGL_mul {d p : ℕ} [Fact (Nat.Prime p)] (A B : UpperTriGL d p) :
    embedUpGL (A * B) = embedUpGL A * embedUpGL B := by
  apply Subtype.ext; apply Units.ext; exact (embedUpMat_mul A.1.val B.1.val).symm

/-- `embedUpGL` preserves the identity `1`. -/
theorem embedUpGL_one (d p : ℕ) [Fact (Nat.Prime p)] : embedUpGL (1 : UpperTriGL d p) = 1 := by
  apply Subtype.ext; apply Units.ext; exact embedUpMat_one d p

/-- **`Lemma A.3` (Repaired Upper-Triangular Matrix Range -> Product Reduction, `[AWY18-E5]`):**
Using `n + 2` invertible upper-triangular matrices in `GL_up(d + 2, ZMod p)` padded with `I`,
every range query `(M_a ... M_b)_{i, j}` (`0 <= a <= b < n`) is extracted EXACTLY as the
top-right entry `(0, d + 1)` of the full product using `4` updates + `1` full-product query. -/
theorem awy18_lemA3_upper_tri_range_to_product {n d p : ℕ} [Fact (Nat.Prime p)]
    (M : Fin n → UpperTriGL d p) (a b : Fin n) (hab : a.1 ≤ b.1) (i j : Fin d) :
    let padded : Fin (n + 2) → UpperTriGL (d + 2) p := fun t =>
      if ht0 : t.1 = 0 then 1
      else if htn : t.1 ≤ n then embedUpGL (M ⟨t.1 - 1, by omega⟩) else 1
    let patched := Function.update
      (Function.update padded ⟨a.1, by omega⟩
        (embedUpGLLeft (if _ha0 : a.1 = 0 then 1 else M ⟨a.1 - 1, by omega⟩) i))
      ⟨b.1 + 2, by omega⟩
      (embedUpGLRight (if _hbn : b.1 + 1 = n then 1 else M ⟨b.1 + 1, by omega⟩) j)
    (prefixProd patched (n + 2) le_rfl).1.val ⟨0, by omega⟩ ⟨d + 1, by omega⟩ =
      (segProd M a.1 (b.1 - a.1 + 1) (by have := b.isLt; omega)).1.val i j := by
  dsimp only [embedUpGLLeft, embedUpGLRight]
  obtain ⟨A₀, C₀, hdecomp⟩ := paddedRangeProduct_eq embedUpGL embedUpGL_mul (embedUpGL_one d p)
    (elemUpGL ⟨0, by omega⟩ ⟨i.1 + 1, by omega⟩ (by simp))
    (elemUpGL ⟨j.1 + 1, by omega⟩ ⟨d + 1, by omega⟩ (Nat.succ_lt_succ j.isLt)) M a b hab
  rw [hdecomp]
  exact embedUpGL_range_extract
    (A₀ * (if _ha0 : a.1 = 0 then 1 else M ⟨a.1 - 1, by omega⟩))
    (segProd M a.1 (b.1 - a.1 + 1) (by have := b.isLt; omega))
    ((if _hbn : b.1 + 1 = n then 1 else M ⟨b.1 + 1, by omega⟩) * C₀) i j

/-- Cardinality lower bound `(p - 1) ^ d * p ^ (d * (d - 1) / 2) <= |UpperTriGL d p|`. -/
theorem upperTriGLCard_ge (d p : ℕ) [Fact (Nat.Prime p)] :
    (p - 1) ^ d * p ^ (d * (d - 1) / 2) ≤ Fintype.card (UpperTriGL d p) := by
  have hp : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let mkMat : (Fin d → (ZMod p)ˣ) × (StrictUpperIdx d → ZMod p) → Matrix (Fin d) (Fin d) (ZMod p) :=
    fun ⟨D, U⟩ i j =>
      if _h1 : i = j then (D i).val else if h2 : i.1 < j.1 then U ⟨(i, j), h2⟩ else 0
  have hup : ∀ z i j, j.1 < i.1 → mkMat z i j = 0 := fun ⟨D, U⟩ i j hij => by
    have hne : i ≠ j := Fin.ne_of_gt (Fin.lt_def.mpr hij)
    have hnot : ¬ (i.1 < j.1) := by omega
    simp only [mkMat, hne, hnot, ↓reduceDIte]
  have hdet : ∀ z, IsUnit (mkMat z).det := fun z => by
    rw [det_eq_prod_diag_of_upper (mkMat z) (hup z)]
    have hdiag : ∀ i : Fin d, mkMat z i i = (z.1 i).val := fun i => by simp [mkMat]
    simp_rw [hdiag]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (z.1 i).ne_zero)
  let f : (Fin d → (ZMod p)ˣ) × (StrictUpperIdx d → ZMod p) → UpperTriGL d p := fun z =>
    ⟨Matrix.nonsingInvUnit (mkMat z) (hdet z), hup z⟩
  have hfinj : Function.Injective f := fun ⟨D1, U1⟩ ⟨D2, U2⟩ heq => by
    have hm : mkMat (D1, U1) = mkMat (D2, U2) := congrArg (fun M : UpperTriGL d p => M.1.val) heq
    refine Prod.ext (funext fun i => Units.ext ?_) (funext fun ⟨⟨i, j⟩, hij⟩ => ?_)
    · have h := congrFun (congrFun hm i) i; simpa [mkMat] using h
    · have h := congrFun (congrFun hm i) j
      have hne : i ≠ j := Fin.ne_of_lt (Fin.lt_def.mpr hij)
      simp only [mkMat, hne, hij, ↓reduceDIte] at h; exact h
  have hle := Fintype.card_le_of_injective f hfinj
  have hcard : Fintype.card ((Fin d → (ZMod p)ˣ) × (StrictUpperIdx d → ZMod p)) =
      (p - 1) ^ d * p ^ (d * (d - 1) / 2) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      card_strictUpperIdx, ZMod.card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  omega

/-- Entropy lower bound `(d * (d - 1) / 2) * log_2 p <= log_2 |UpperTriGL d p|`. -/
theorem awy18_lemA1_upper_tri_entropy_lb (d p : ℕ) [Fact (Nat.Prime p)] :
    ((d * (d - 1) / 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / Real.log 2) ≤
      Real.log (Fintype.card (UpperTriGL d p) : ℝ) / Real.log 2 := by
  have hp : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : p ^ (d * (d - 1) / 2) ≤ Fintype.card (UpperTriGL d p) := by
    have hpos : 1 ≤ (p - 1) ^ d := Nat.one_le_pow d (p - 1) (by omega)
    calc p ^ (d * (d - 1) / 2) = 1 * p ^ (d * (d - 1) / 2) := (one_mul _).symm
      _ ≤ (p - 1) ^ d * p ^ (d * (d - 1) / 2) := Nat.mul_le_mul_right _ hpos
      _ ≤ Fintype.card (UpperTriGL d p) := upperTriGLCard_ge d p
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow_pos : (0 : ℝ) < ((p ^ (d * (d - 1) / 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos (by omega : 0 < p)
  have hlog := Real.log_le_log hpow_pos (by exact_mod_cast h1 :
    ((p ^ (d * (d - 1) / 2) : ℕ) : ℝ) ≤ (Fintype.card (UpperTriGL d p) : ℝ))
  rw [Nat.cast_pow, Real.log_pow] at hlog
  rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlog hlog2.le

/-- **`Corollary 1.4` (`GL(d, ZMod p)` Exponential-Decay Matrix Range / Product Lower Bound):**
Inherits `Theorem 1.2`'s exponential-decay cell-probe lower bound for `GL(d, ZMod p)` with
`Lemma A.1` entropy bound `d * (d - 1) * log_2 p` (and `Lemma A.2` transfers to whole-product queries). -/
theorem awy18_cor14_and_corA4_matrix_product_lbs
    {R Addr Word : Type} [Fintype R] [Nonempty R] [DecidableEq Addr]
    {d_m p d L s w : ℕ} [Fact (Nat.Prime p)] [NeZero s]
    (hL1 : 1 ≤ L) (hLd : L + 1 ≤ d) (hs : 1 ≤ s)
    (enc : Matrix.GeneralLinearGroup (Fin d_m) (ZMod p) → (Fin s → Bool))
    (henc : Function.Injective enc)
    (encAddr : Addr → (Fin w → Bool)) (decAddr : (Fin w → Bool) → Addr)
    (hAddr : ∀ a, decAddr (encAddr a) = a)
    (encWord : Word → (Fin w → Bool)) (decWord : (Fin w → Bool) → Word)
    (hWord : ∀ v, decWord (encWord v) = v)
    (RD : RandCellProbeDS R (GroupRangeOp (Matrix.GeneralLinearGroup (Fin d_m) (ZMod p)) (2 ^ d) s)
      Addr Word Bool)
    {δ ε C_w : ℝ} (hε : 0 ≤ ε) (hCw : 0 ≤ C_w)
    (hconcise : (s : ℝ) ≤ (1 + ε) * (((d_m * (d_m - 1) : ℕ) : ℝ) * (Real.log (p : ℝ) / Real.log 2)))
    (hs_lb : 1 / (s : ℝ) ≤ ε) (hkL_lb : 1 / ((2 ^ (d - L) : ℕ) : ℝ) ≤ ε)
    (hword : ((2 * w + 1 : ℕ) : ℝ) ≤ C_w * (s : ℝ)) :
    let n : ℕ := 2 ^ d
    let B : ℕ := ⌊ε * (n : ℝ) * (d : ℝ)⌋₊
    let β : ℝ := 4 + Real.sqrt C_w
    unifProb (fun rω : R × (Fin n → GRBlock (Matrix.GeneralLinearGroup (Fin d_m) (ZMod p)) d s) =>
      ((∑ b : Fin n, (RD rω.1).blockProbeCount (fun i => grBlockOps d s i (rω.2 i)) b : ℕ) : ℝ) ≤
        ε * (n : ℝ) * (d : ℝ) ∧
      (1 / 2 + δ) * (n : ℝ) ≤ ((∑ b : Fin n, grBlockCorr (RD rω.1) enc rω.2 b : ℕ) : ℝ)) ≤
    (L : ℝ) * (((n + 1) * (B + 1) : ℕ) : ℝ) ^ (2 ^ (L - 1)) *
      Real.exp (-awy18ErrorFn β ε (δ - 1 / Real.sqrt (L : ℝ)) (2 * ε * (d : ℝ) / (L : ℝ)) *
        ((n : ℝ) / 2)) := by
  have hconc_gl : (s : ℝ) ≤ (1 + ε) *
      (Real.log (Fintype.card (Matrix.GeneralLinearGroup (Fin d_m) (ZMod p)) : ℝ) / Real.log 2) :=
    le_trans hconcise (mul_le_mul_of_nonneg_left (awy18_lemA1_gl_entropy_lb d_m p) (by linarith))
  exact awy18_thm12_rand_group_range_cell_probe_lb hL1 hLd hs enc henc encAddr decAddr hAddr
    encWord decWord hWord RD hε hCw hconc_gl hs_lb hkL_lb hword

/-- **`Corollary A.4` (`UpperTriGL d p` Exponential-Decay Matrix Range / Product Lower Bound):**
Inherits `Theorem 1.2` for invertible upper-triangular matrices `GL_up(d, ZMod p)` with entropy
`(d * (d - 1) / 2) * log_2 p` (and `Lemma A.3` transfers to whole-product queries). -/
theorem awy18_corA4_upper_tri_matrix_product_lb
    {R Addr Word : Type} [Fintype R] [Nonempty R] [DecidableEq Addr]
    {d_m p d L s w : ℕ} [Fact (Nat.Prime p)] [NeZero s]
    (hL1 : 1 ≤ L) (hLd : L + 1 ≤ d) (hs : 1 ≤ s)
    (enc : UpperTriGL d_m p → (Fin s → Bool)) (henc : Function.Injective enc)
    (encAddr : Addr → (Fin w → Bool)) (decAddr : (Fin w → Bool) → Addr)
    (hAddr : ∀ a, decAddr (encAddr a) = a)
    (encWord : Word → (Fin w → Bool)) (decWord : (Fin w → Bool) → Word)
    (hWord : ∀ v, decWord (encWord v) = v)
    (RD : RandCellProbeDS R (GroupRangeOp (UpperTriGL d_m p) (2 ^ d) s) Addr Word Bool)
    {δ ε C_w : ℝ} (hε : 0 ≤ ε) (hCw : 0 ≤ C_w)
    (hconcise : (s : ℝ) ≤ (1 + ε) * (((d_m * (d_m - 1) / 2 : ℕ) : ℝ) * (Real.log (p : ℝ) / Real.log 2)))
    (hs_lb : 1 / (s : ℝ) ≤ ε) (hkL_lb : 1 / ((2 ^ (d - L) : ℕ) : ℝ) ≤ ε)
    (hword : ((2 * w + 1 : ℕ) : ℝ) ≤ C_w * (s : ℝ)) :
    let n : ℕ := 2 ^ d
    let B : ℕ := ⌊ε * (n : ℝ) * (d : ℝ)⌋₊
    let β : ℝ := 4 + Real.sqrt C_w
    unifProb (fun rω : R × (Fin n → GRBlock (UpperTriGL d_m p) d s) =>
      ((∑ b : Fin n, (RD rω.1).blockProbeCount (fun i => grBlockOps d s i (rω.2 i)) b : ℕ) : ℝ) ≤
        ε * (n : ℝ) * (d : ℝ) ∧
      (1 / 2 + δ) * (n : ℝ) ≤ ((∑ b : Fin n, grBlockCorr (RD rω.1) enc rω.2 b : ℕ) : ℝ)) ≤
    (L : ℝ) * (((n + 1) * (B + 1) : ℕ) : ℝ) ^ (2 ^ (L - 1)) *
      Real.exp (-awy18ErrorFn β ε (δ - 1 / Real.sqrt (L : ℝ)) (2 * ε * (d : ℝ) / (L : ℝ)) *
        ((n : ℝ) / 2)) := by
  have hconc_up : (s : ℝ) ≤ (1 + ε) *
      (Real.log (Fintype.card (UpperTriGL d_m p) : ℝ) / Real.log 2) :=
    le_trans hconcise (mul_le_mul_of_nonneg_left (awy18_lemA1_upper_tri_entropy_lb d_m p) (by linarith))
  exact awy18_thm12_rand_group_range_cell_probe_lb hL1 hLd hs enc henc encAddr decAddr hAddr
    encWord decWord hWord RD hε hCw hconc_up hs_lb hkL_lb hword

end MatrixProductReductions

end PNP.AWY18MatrixProductAndMonoidSep
