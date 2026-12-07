/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import PNP.BPSNOFDiscrepancyAndGIPBounds
import PNP.MultipartyNOFAndLSProtocolCore
import PNP.SherstovApproxDegreeDualCore

/-!
# Sherstov '14 & '16 Directional-Derivative and Block-`μ` NOF Disjointness Lower Bounds
This module formalizes the finite-combinatorial core of multiparty Number-on-Forehead (NOF)
Set-Disjointness (`DISJ_{k, N}`) lower bounds up to `k ≤ (1/2 - ε) log₂ N`, strictly surpassing
the `O(log log N)` party barrier of Babai–Nisan–Szegedy / Beame–Pitassi–Segerlind (`BPS07`):
1. **Sherstov (*SICOMP* 2016, `doi:10.1137/120891587`)** — *The Multiplying Power of Randomness
   and the Multiparty Communication Complexity of Set Disjointness*:
   - Block-structured distribution `μ` on `(k' + 2) × α` Boolean matrices with a unique all-`1`
     prefix column (`|prefixInter x| = 1`), where `blockDisj x` equals the last player's bit in
     that unique column and is unbiased (`E_μ[blockSgn] = 0`).
   - Exact single-block coupled-pair inequalities (collision bound and inverse-difference bound)
     combined via Cauchy–Schwarz and AM–GM into the `k`-party inductive `μ`-parity discrepancy
     theorem (`mu_parity_discrepancy`):
     `|E_{x ~ μ^m}[C(x) · ∏ᵢ blockSgn(xᵢ)]| ≤ ((2^{k-1} - 1) / √ℓ)^m`.
   - Unconditional deterministic `NOF` Set-Disjointness lower bound `Ω(N / 4^k)`
     (`sherstov16_det_disj_nof_lb`) and unconditional randomized `1/3`-error lower bound
     `Ω((N / 4^k)^{1/4})` (`sherstov16_rand_disj_nof_lb`) via Yao's minimax principle and the
     approximate-degree dual of `OR_m` from `PNP.SherstovApproxDegreeDualCore`.
2. **Sherstov (*J. ACM* 2014, `doi:10.1145/2629334`)** — *Communication Lower Bounds Using
   Directional Derivatives* (with the elementary Rao–Yehudayoff dyadic-basis proof):
   - Finite directional derivative `dirDeriv` and iterated derivative `iterDirDeriv` on `{0, 1}^n`
     with exact Walsh–Fourier characterization.
   - Dyadic binomial basis low-degree approximation theorem (`low_parity_corr_implies_low_deg_approx`)
     and Markov univariate degree lower bound (`approx_or_univariate_deg_lb`), yielding the
     `Ω(√N / (k · 2^k))` randomized `NOF` Set-Disjointness framework (`sherstov14_rand_disj_nof_lb`)
     (instantiated unconditionally at `k = 2` in `PNP.SherstovThresholdDegAndBHPDischarge`).
-/

set_option autoImplicit false

namespace PNP.SherstovDirectionalDerivNOFDisjCore

open scoped BigOperators
open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.SherstovApproxDegreeDualCore
open Finset
private theorem ite_t {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) : (if p then a else b) = a := by simp [h]
private theorem ite_f {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) : (if p then a else b) = b := by simp [h]
private abbrev rSgn := SherstovApproxDegreeDualCore.sgn
private abbrev rChi {n : ℕ} := @SherstovApproxDegreeDualCore.walshChi n
private abbrev rOr {n : ℕ} := @SherstovApproxDegreeDualCore.orBool n

/-! ## Section 1: Block-Structured `μ`-Distribution & Exact Single-Block Counting -/
/-- A single block for `(k' + 2)`-party NOF Disjointness over index set `α`: player `p` holds row `x p : α → Bool`. -/
abbrev BlockMat (k' : ℕ) (α : Type) := Fin (k' + 2) → α → Bool
/-- Set of coordinates `e : α` where the first `k' + 1` players all hold `true`. -/
def prefixInter {k' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (x : BlockMat k' α) : Finset α :=
  univ.filter fun e : α => ∀ p : Fin (k' + 1), x p.castSucc e = true
/-- Support predicate of Sherstov's block distribution `μ`: the first `k' + 1` rows intersect in a unique coordinate. -/
def IsMuValid {k' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (x : BlockMat k' α) : Prop := (prefixInter x).card = 1
instance instDecidableIsMuValid {k' : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (x : BlockMat k' α) : Decidable (IsMuValid x) := inferInstanceAs (Decidable ((prefixInter x).card = 1))
/-- Finset support of `μ` on `BlockMat k' α`. -/
def muSupp (k' : ℕ) (α : Type) [Fintype α] [DecidableEq α] : Finset (BlockMat k' α) := univ.filter IsMuValid
/-- Block-level Set-Disjointness (`true` iff some coordinate is `true` for all `k' + 2` players). -/
def blockDisj {k' : ℕ} {α : Type} [Fintype α] (x : BlockMat k' α) : Bool :=
  decide (∃ e : α, ∀ p : Fin (k' + 2), x p e = true)
/-- `±1` sign of `blockDisj x` (`-1` if intersecting, `+1` if disjoint). -/
def blockSgn {k' : ℕ} {α : Type} [Fintype α] (x : BlockMat k' α) : ℝ := rSgn (blockDisj x)
/-- On any matrix with `prefixInter x = {v}`, `blockDisj x` equals the last player's bit at `v`. -/
theorem blockDisj_eq_last_of_prefixInter {k' : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    {x : BlockMat k' α} {v : α} (hv : prefixInter x = {v}) : blockDisj x = x (Fin.last (k' + 1)) v := by
  have hv_pre : ∀ p : Fin (k' + 1), x p.castSucc v = true := (mem_filter.mp (hv ▸ mem_singleton_self v)).2
  apply Bool.eq_iff_iff.mpr; simp only [blockDisj, decide_eq_true_eq]
  refine ⟨fun ⟨e, he⟩ => ?_, fun hlast => ⟨v, fun p => Fin.lastCases hlast hv_pre p⟩⟩
  have he_mem : e ∈ prefixInter x := mem_filter.mpr ⟨mem_univ _, fun p => he p.castSucc⟩
  rw [hv, mem_singleton] at he_mem; subst he_mem; exact he (Fin.last _)
/-- Counting Boolean functions `α → Bool` constrained on a subset `S : Finset α`. -/
theorem card_bool_fun_fixed {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (g : α → Bool) :
    (univ.filter (fun f : α → Bool => ∀ e ∈ S, f e = g e)).card = 2 ^ (Fintype.card α - S.card) := by
  let eEquiv : { f : α → Bool // ∀ e ∈ S, f e = g e } ≃ ({ e : α // e ∉ S } → Bool) :=
    { toFun := fun f e => f.1 e.1
      invFun := fun h => ⟨fun e => if he : e ∈ S then g e else h ⟨e, he⟩, fun e he => by simp [he]⟩
      left_inv := fun f => Subtype.ext (funext fun e => by by_cases he : e ∈ S <;> simp [he, f.2])
      right_inv := fun _ => funext fun ⟨_, he⟩ => by simp [he] }
  rw [← Fintype.card_subtype, Fintype.card_congr eEquiv, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_subtype_compl, Fintype.card_coe]
/-- All non-all-`true` Boolean columns of height `k' + 1`. -/
def muPrefixCols (k' : ℕ) : Finset (Fin (k' + 1) → Bool) :=
  univ.filter fun c : Fin (k' + 1) → Bool => ¬ ∀ p, c p = true
/-- There are exactly `2 ^ (k' + 1) - 1` non-all-`true` prefix columns. -/
theorem card_muPrefixCols (k' : ℕ) : (muPrefixCols k').card = 2 ^ (k' + 1) - 1 := by
  have hcompl : (univ.filter (fun c : Fin (k' + 1) → Bool => ∀ p, c p = true)) = {fun _ => true} := by
    ext c; simp only [mem_filter, mem_univ, true_and, mem_singleton, funext_iff]
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (Fin (k' + 1) → Bool)))
    (p := fun c => ∀ p, c p = true)
  rw [hcompl, card_singleton, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
  change 1 + (muPrefixCols k').card = 2 ^ (k' + 1) at hsum; omega
/-- Fiber equivalence for matrices with `prefixInter x = {v}` (computable, zero `Classical.choose`). -/
def muFiberEquiv (k' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (v : α) :
    { x : BlockMat k' α // prefixInter x = {v} } ≃
    ({ e : α // e ≠ v } → { c : Fin (k' + 1) → Bool // c ∈ muPrefixCols k' }) × (α → Bool) where
  toFun := fun x =>
    (fun e => ⟨fun p => x.1 p.castSucc e.1, by
      simp only [muPrefixCols, mem_filter, mem_univ, true_and]; intro hall
      have hmem : e.1 ∈ prefixInter x.1 := mem_filter.mpr ⟨mem_univ _, hall⟩; rw [x.2, mem_singleton] at hmem
      exact e.2 hmem⟩, fun e => x.1 (Fin.last _) e)
  invFun := fun fg => ⟨(fun p e => Fin.lastCases (motive := fun _ => Bool) (fg.2 e)
      (fun q => if h : e = v then true else (fg.1 ⟨e, h⟩).1 q) p : BlockMat k' α), by
    ext e; simp only [prefixInter, mem_filter, mem_univ, true_and, mem_singleton, Fin.lastCases_castSucc]
    by_cases h : e = v
    · simp [h]
    · simp only [h, ↓reduceDIte, iff_false]; exact (mem_filter.mp (fg.1 ⟨e, h⟩).2).2⟩
  left_inv := fun x => Subtype.ext (funext fun p => funext fun e =>
    Fin.lastCases (by simp) (fun q => by
      simp only [Fin.lastCases_castSucc]
      by_cases h : e = v
      · subst h; simp only [↓reduceDIte]; exact ((mem_filter.mp (x.2 ▸ mem_singleton_self e)).2 q).symm
      · simp [h]) p)
  right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun ⟨_, he⟩ => Subtype.ext (funext fun _ => by simp [he]))
    (funext fun _ => by simp)
/-- Exact fiber cardinality `|{x | prefixInter x = {v}}| = (2^(k'+1) - 1)^(|α| - 1) * 2^|α|`. -/
theorem card_muFiber (k' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (v : α) :
    (univ.filter (fun x : BlockMat k' α => prefixInter x = {v})).card =
    (2 ^ (k' + 1) - 1) ^ (Fintype.card α - 1) * 2 ^ Fintype.card α := by
  have h1 : Fintype.card { e : α // e = v } = 1 := Fintype.card_unique
  rw [← Fintype.card_subtype, Fintype.card_congr (muFiberEquiv k' α v), Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_muPrefixCols,
      Fintype.card_subtype_compl, h1]
/-- Exact cardinality of `muSupp k' α`: `|α| * (2^(k'+1) - 1)^(|α| - 1) * 2^|α|`. -/
theorem card_muSupp (k' : ℕ) (α : Type) [Fintype α] [DecidableEq α] : (muSupp k' α).card =
    Fintype.card α * (2 ^ (k' + 1) - 1) ^ (Fintype.card α - 1) * 2 ^ Fintype.card α := by
  let F (v : α) := univ.filter fun x : BlockMat k' α => prefixInter x = {v}
  have hbi : muSupp k' α = univ.biUnion F := by
    ext x; simp only [muSupp, IsMuValid, F, mem_filter, mem_univ, true_and, mem_biUnion, card_eq_one]
  have hdisj : Set.PairwiseDisjoint (univ : Finset α) F := fun _ _ _ _ hne => disjoint_left.mpr fun x h1 h2 =>
    hne (singleton_injective ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
  rw [hbi, card_biUnion hdisj]; simp_rw [F, card_muFiber, sum_const, card_univ, smul_eq_mul, mul_assoc]
/-- `muSupp k' α` is nonempty whenever `0 < Fintype.card α`. -/
theorem card_muSupp_pos (k' : ℕ) {α : Type} [Fintype α] [DecidableEq α] (hα : 0 < Fintype.card α) :
    0 < (muSupp k' α).card := by
  rw [card_muSupp]
  have h1 : 1 ≤ 2 ^ (k' + 1) - 1 := by
    have : 2 ≤ 2 ^ (k' + 1) := (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) (by omega); omega
  exact Nat.mul_pos (Nat.mul_pos hα (Nat.pow_pos h1)) (Nat.pow_pos (by decide))
/-- Probability mass of `x : BlockMat k' α` under Sherstov's uniform distribution `μ` on `muSupp`. -/
noncomputable def muProb (k' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (x : BlockMat k' α) : ℝ :=
  if IsMuValid x then ((muSupp k' α).card : ℝ)⁻¹ else 0
/-- `muProb` is always nonnegative. -/
theorem muProb_nonneg (k' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (x : BlockMat k' α) : 0 ≤ muProb k' α x := by
  dsimp only [muProb]; split_ifs <;> positivity
/-- `muProb` is a probability distribution whenever `0 < Fintype.card α`. -/
theorem sum_muProb_eq_one (k' : ℕ) {α : Type} [Fintype α] [DecidableEq α] (hα : 0 < Fintype.card α) :
    (∑ x : BlockMat k' α, muProb k' α x) = 1 := by
  have hpos : ((muSupp k' α).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_muSupp_pos k' hα))
  dsimp only [muProb]; rw [← sum_filter]; change (∑ _x ∈ muSupp k' α, _) = 1
  rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos]
/-- Under `μ`, `blockDisj` is unbiased (`E_μ[blockSgn] = 0`). -/
theorem sum_muProb_blockSgn_eq_zero (k' : ℕ) {α : Type} [Fintype α] [DecidableEq α] :
    (∑ x : BlockMat k' α, muProb k' α x * blockSgn x) = 0 := by
  let σ : BlockMat k' α ≃ BlockMat k' α :=
    { toFun := fun x p e => Fin.lastCases (!x (Fin.last _) e) (fun q => x q.castSucc e) p
      invFun := fun x p e => Fin.lastCases (!x (Fin.last _) e) (fun q => x q.castSucc e) p
      left_inv := fun _ => funext fun p => funext fun _ => Fin.lastCases (by simp) (fun _ => by simp) p
      right_inv := fun _ => funext fun p => funext fun _ => Fin.lastCases (by simp) (fun _ => by simp) p }
  have hpre (x : BlockMat k' α) : prefixInter (σ x) = prefixInter x := by ext e; simp [prefixInter, σ]
  have hneg (x : BlockMat k' α) : muProb k' α (σ x) * blockSgn (σ x) = -(muProb k' α x * blockSgn x) := by
    by_cases hv : IsMuValid x
    · have hv' : IsMuValid (σ x) := by rwa [IsMuValid, hpre]
      obtain ⟨v, hxv⟩ := card_eq_one.mp hv
      have hflip : blockSgn (σ x) = -blockSgn x := by
        rw [blockSgn, blockSgn, blockDisj_eq_last_of_prefixInter hxv,
          blockDisj_eq_last_of_prefixInter ((hpre x).trans hxv)]
        have hlast : (σ x) (Fin.last (k' + 1)) v = !x (Fin.last (k' + 1)) v := by simp [σ]
        rw [hlast]; cases x (Fin.last _) v <;> norm_num [rSgn, SherstovApproxDegreeDualCore.sgn]
      simp only [muProb, ite_t hv, ite_t hv', hflip]; ring
    · have hv' : ¬ IsMuValid (σ x) := by rwa [IsMuValid, hpre]
      simp [muProb, hv, hv']
  have heq : (∑ x : BlockMat k' α, muProb k' α x * blockSgn x) =
      -(∑ x : BlockMat k' α, muProb k' α x * blockSgn x) := by
    conv_lhs => rw [← Fintype.sum_equiv σ _ _ (fun _ => rfl)]
    simp_rw [hneg, sum_neg_distrib]
  linarith

/-! ### Single-Block Coupled-Pair Bounds for the Inductive Step (`k' + 1` parties) -/
/-- Tail rows (players `1, …, k' + 2`) of a `(k' + 3)`-party block matrix. -/
def tailRows {k' : ℕ} {α : Type} (x : BlockMat (k' + 1) α) : BlockMat k' α := fun p e => x p.succ e
/-- Prepend player `0`'s row `s₁` to tail rows `t`. -/
def consRow {k' : ℕ} {α : Type} (s₁ : α → Bool) (t : BlockMat k' α) : BlockMat (k' + 1) α :=
  fun p e => Fin.cases (s₁ e) (fun q => t q e) p
/-- Equivalence splitting `BlockMat (k' + 1) α` into `(s₁, t)`. -/
def blockMatSplitEquiv (k' : ℕ) (α : Type) : BlockMat (k' + 1) α ≃ (α → Bool) × BlockMat k' α where
  toFun := fun x => (x 0, tailRows x); invFun := fun p => consRow p.1 p.2
  left_inv := fun _ => funext fun p => funext fun _ => Fin.cases rfl (fun _ => rfl) p; right_inv := fun ⟨_, _⟩ => rfl
/-- Coordinates where the `k' + 1` tail prefix rows `t 0, …, t k'` all hold `true`. -/
def tailPrefixInter {k' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (t : BlockMat k' α) : Finset α :=
  univ.filter fun e : α => ∀ p : Fin (k' + 1), t p.castSucc e = true
/-- Exact characterization of `prefixInter (consRow s₁ t) = {v}` in terms of `w = tailPrefixInter t`. -/
theorem prefixInter_consRow_eq_singleton_iff {k' : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (s₁ : α → Bool) (t : BlockMat k' α) (v : α) : prefixInter (consRow s₁ t) = {v} ↔
    v ∈ tailPrefixInter t ∧ ∀ e ∈ tailPrefixInter t, s₁ e = decide (e = v) := by
  have hpre : prefixInter (consRow s₁ t) = (tailPrefixInter t).filter (fun e => s₁ e = true) := by
    ext e; simp only [prefixInter, tailPrefixInter, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨fun q => by simpa [consRow] using h q.succ, by simpa [consRow] using h 0⟩,
      fun ⟨ht, hs⟩ p => Fin.cases (by simpa [consRow] using hs) (fun q => by simpa [consRow] using ht q) p⟩
  rw [hpre]; constructor
  · intro heq; refine ⟨(mem_filter.mp (heq ▸ mem_singleton_self v)).1, fun e hew => ?_⟩
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    exact ⟨fun hs => mem_singleton.mp (heq ▸ mem_filter.mpr ⟨hew, hs⟩), fun hve => by
      subst hve; have hmem : e ∈ (tailPrefixInter t).filter (fun e => s₁ e = true) := heq ▸ mem_singleton_self e
      exact (mem_filter.mp hmem).2⟩
  · rintro ⟨hvw, hall⟩; ext e; simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hew, hs⟩ => of_decide_eq_true ((hall e hew).symm.trans hs),
      fun hve => hve ▸ ⟨hvw, by simpa using hall v hvw⟩⟩
/-- Number of first rows `s₁` making `consRow s₁ t` valid: `|w| * 2 ^ (|α| - |w|)`. -/
theorem card_validFirstRows {k' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (t : BlockMat k' α) :
    (univ.filter (fun s₁ : α → Bool => IsMuValid (consRow s₁ t))).card =
    (tailPrefixInter t).card * 2 ^ (Fintype.card α - (tailPrefixInter t).card) := by
  set w := tailPrefixInter t
  let F (v : α) := univ.filter fun s₁ : α → Bool => ∀ e ∈ w, s₁ e = decide (e = v)
  have hbi : univ.filter (fun s₁ : α → Bool => IsMuValid (consRow s₁ t)) = w.biUnion F := by
    ext s₁; simp only [IsMuValid, card_eq_one, mem_filter, mem_univ, true_and, mem_biUnion, F,
      prefixInter_consRow_eq_singleton_iff, w]
  have hdisj : Set.PairwiseDisjoint (w : Set α) F := fun v₁ hv₁ _ _ hne => disjoint_left.mpr fun _ h1 h2 => by
    have e1 := (mem_filter.mp h1).2 v₁ hv₁; have e2 := (mem_filter.mp h2).2 v₁ hv₁
    rw [decide_eq_true rfl] at e1; rw [decide_eq_false hne] at e2; rw [e1] at e2; cases e2
  rw [hbi, card_biUnion hdisj]; simp_rw [F, card_bool_fun_fixed, sum_const, smul_eq_mul]
/-- Number of tail matrices `t : BlockMat k' α` with `tailPrefixInter t = w`. -/
theorem card_tailRows_with_inter {k' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (w : Finset α) :
    (univ.filter (fun t : BlockMat k' α => tailPrefixInter t = w)).card =
    (2 ^ (k' + 1) - 1) ^ (Fintype.card α - w.card) * 2 ^ Fintype.card α := by
  let eEquiv : { t : BlockMat k' α // tailPrefixInter t = w } ≃
      ({ e : α // e ∉ w } → { c : Fin (k' + 1) → Bool // c ∈ muPrefixCols k' }) × (α → Bool) :=
    { toFun := fun t => (fun e => ⟨fun p => t.1 p.castSucc e.1, by
          simp only [muPrefixCols, mem_filter, mem_univ, true_and]; intro hall
          have hm : e.1 ∈ tailPrefixInter t.1 := mem_filter.mpr ⟨mem_univ _, hall⟩
          rw [t.2] at hm; exact e.2 hm⟩, fun e => t.1 (Fin.last _) e)
      invFun := fun fg => ⟨(fun p e => Fin.lastCases (motive := fun _ => Bool) (fg.2 e)
          (fun q => if h : e ∈ w then true else (fg.1 ⟨e, h⟩).1 q) p : BlockMat k' α), by
        ext e; simp only [tailPrefixInter, mem_filter, mem_univ, true_and, Fin.lastCases_castSucc]
        by_cases h : e ∈ w
        · simp [h]
        · simp only [h, ↓reduceDIte, iff_false]; exact (mem_filter.mp (fg.1 ⟨e, h⟩).2).2⟩
      left_inv := fun t => Subtype.ext (funext fun p => funext fun e => Fin.lastCases (by simp) (fun q => by
        simp only [Fin.lastCases_castSucc]
        by_cases h : e ∈ w
        · simp only [h, ↓reduceDIte]; rw [← t.2] at h; exact ((mem_filter.mp h).2 q).symm
        · simp [h]) p)
      right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun ⟨_, he⟩ => Subtype.ext (funext fun _ => by simp [he]))
        (funext fun _ => by simp) }
  rw [← Fintype.card_subtype, Fintype.card_congr eEquiv, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_muPrefixCols,
      Fintype.card_subtype_compl, Fintype.card_coe]
/-- Marginal probability of tail `t` under `μ` on `BlockMat (k' + 1) α`. -/
noncomputable def muTailProb (k' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (t : BlockMat k' α) : ℝ :=
  ∑ s₁ : α → Bool, muProb (k' + 1) α (consRow s₁ t)
/-- Exact closed form of `muTailProb`. -/
theorem muTailProb_eq (k' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (t : BlockMat k' α) : muTailProb k' α t =
    (((tailPrefixInter t).card * 2 ^ (Fintype.card α - (tailPrefixInter t).card) : ℕ) : ℝ) /
    ((muSupp (k' + 1) α).card : ℝ) := by
  dsimp only [muTailProb, muProb]; rw [← sum_filter, sum_const, nsmul_eq_mul, card_validFirstRows, div_eq_mul_inv]
/-- `muTailProb` is nonnegative. -/
theorem muTailProb_nonneg (k' : ℕ) (α : Type) [Fintype α] [DecidableEq α] (t : BlockMat k' α) :
    0 ≤ muTailProb k' α t := sum_nonneg fun _ _ => muProb_nonneg _ _ _
/-- `muTailProb k' α t > 0` iff `tailPrefixInter t` is nonempty (when `|α| > 0`). -/
theorem muTailProb_pos_iff (k' : ℕ) {α : Type} [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) (t : BlockMat k' α) : 0 < muTailProb k' α t ↔ (tailPrefixInter t).Nonempty := by
  rw [muTailProb_eq]; have hden : (0 : ℝ) < ((muSupp (k' + 1) α).card : ℝ) := Nat.cast_pos.mpr (card_muSupp_pos _ hα)
  rw [div_pos_iff_of_pos_right hden, Nat.cast_pos, Nat.mul_pos_iff_of_pos_right (Nat.pow_pos (by decide)), card_pos]
/-- Coupled distribution `Pr[T = t, S = s₁, S' = s₁']` where `(S, T) ~ μ` and `S' ~ μ(· | T = t)` independently. -/
noncomputable def coupledProb (k' : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (t : BlockMat k' α) (s₁ s₁' : α → Bool) : ℝ :=
  if muTailProb k' α t = 0 then 0
  else muProb (k' + 1) α (consRow s₁ t) * muProb (k' + 1) α (consRow s₁' t) / muTailProb k' α t
/-- `coupledProb` is always nonnegative. -/
theorem coupledProb_nonneg (k' : ℕ) (α : Type) [Fintype α] [DecidableEq α]
    (t : BlockMat k' α) (s₁ s₁' : α → Bool) : 0 ≤ coupledProb k' α t s₁ s₁' := by
  dsimp only [coupledProb]; split_ifs
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (muProb_nonneg _ _ _) (muProb_nonneg _ _ _)) (muTailProb_nonneg _ _ _)
/-- Subset-weighted binomial identity `∑_{w : Finset α} a^(|α| - |w|) * b^|w| = (a + b)^|α|`. -/
theorem sum_finset_pow_add_pow {α : Type} [Fintype α] [DecidableEq α] (a b : ℝ) :
    (∑ w : Finset α, a ^ (Fintype.card α - w.card) * b ^ w.card) = (a + b) ^ Fintype.card α := by
  let eSet : Finset α ≃ (α → Bool) :=
    { toFun := fun w e => decide (e ∈ w)
      invFun := fun f => univ.filter (fun e => f e = true)
      left_inv := fun w => by ext e; simp
      right_inv := fun f => by funext e; simp }
  rw [Fintype.sum_equiv eSet _ (fun f => ∏ e : α, if f e = true then b else a) fun w => ?_]
  · rw [← Fintype.prod_sum (fun (_ : α) (c : Bool) => if c = true then b else a)]
    have hpt : ∀ _e : α, (∑ c : Bool, if c = true then b else a) = a + b := fun _ => by
      rw [Fintype.sum_bool]; simp only [ite_true, Bool.false_eq_true, ite_false]; ring
    trans (∏ _e : α, (a + b))
    · exact prod_congr rfl fun e _ => hpt e
    · simp [prod_const]
  · have hprod : (∏ e : α, if decide (e ∈ w) = true then b else a) = (∏ _e ∈ w, b) * (∏ _e ∈ univ \ w, a) := by
      rw [← prod_filter_mul_prod_filter_not univ (fun e : α => e ∈ w)]; congr 1
      · have hfilt : univ.filter (fun e : α => e ∈ w) = w := by ext e; simp
        rw [hfilt]; exact prod_congr rfl fun e he => by simp [he]
      · have hfilt : univ.filter (fun e : α => e ∉ w) = univ \ w := by ext e; simp
        rw [hfilt]
        exact prod_congr rfl fun e he => by simp [(Finset.mem_sdiff.mp he).2]
    dsimp only [eSet, Equiv.coe_fn_mk]
    rw [hprod, prod_const, prod_const, card_sdiff_of_subset (subset_univ w), card_univ, mul_comm]
/-- Asymmetric difference set `Q(s₁, s₁') = {e : α | s₁ e = true ∧ s₁' e = false}`. -/
def diffFinset {α : Type} [Fintype α] [DecidableEq α] (s₁ s₁' : α → Bool) : Finset α :=
  univ.filter (fun e : α => s₁ e = true ∧ s₁' e = false)
/-- Collision event: `(s₁, t)` and `(s₁', t)` have the exact same unique prefix intersection. -/
def sameInter {k' : ℕ} {α : Type} [Fintype α] [DecidableEq α] (t : BlockMat k' α) (s₁ s₁' : α → Bool) : Prop :=
  prefixInter (consRow s₁ t) = prefixInter (consRow s₁' t)
instance instDecidableSameInter {k' : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (t : BlockMat k' α) (s₁ s₁' : α → Bool) : Decidable (sameInter t s₁ s₁') :=
  inferInstanceAs (Decidable (prefixInter (consRow s₁ t) = prefixInter (consRow s₁' t)))
/-- **Coupled Collision Bound (Sherstov '16, Eq. 13):**
`Pr[prefixInter (consRow S T) = prefixInter (consRow S' T)] ≤ (2^(k' + 2) - 1) / |α|`. -/
theorem coupled_collision_prob_le (k' : ℕ) {α : Type} [Fintype α] [DecidableEq α] (hα : 0 < Fintype.card α) :
    (∑ t : BlockMat k' α, ∑ s₁ : α → Bool, ∑ s₁' : α → Bool,
    if sameInter t s₁ s₁' then coupledProb k' α t s₁ s₁' else 0) ≤
    ((2 ^ (k' + 2) - 1 : ℕ) : ℝ) / (Fintype.card α : ℝ) := by
  let invM : ℝ := ((muSupp (k' + 1) α).card : ℝ)⁻¹
  have hinner (t : BlockMat k' α) : (∑ s₁ : α → Bool, ∑ s₁' : α → Bool,
        if sameInter t s₁ s₁' then coupledProb k' α t s₁ s₁' else 0) =
      if (tailPrefixInter t).Nonempty then muTailProb k' α t / ((tailPrefixInter t).card : ℝ) else 0 := by
    set w := tailPrefixInter t
    by_cases hw : w.Nonempty
    · rw [ite_t hw]
      have htne : muTailProb k' α t ≠ 0 := ne_of_gt ((muTailProb_pos_iff k' hα t).mpr hw)
      have hwpos : (0 : ℝ) < (w.card : ℝ) := Nat.cast_pos.mpr hw.card_pos
      let F (v : α) := univ.filter fun s₁ : α → Bool => ∀ e ∈ w, s₁ e = decide (e = v)
      have hconst : invM * invM / muTailProb k' α t =
          muTailProb k' α t / (((w.card : ℝ) * (2 : ℝ) ^ (Fintype.card α - w.card)) ^ 2) := by
        rw [muTailProb_eq k' α t]
        have hM : ((muSupp (k' + 1) α).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_muSupp_pos _ hα))
        have hwne : (w.card : ℝ) ≠ 0 := ne_of_gt hwpos
        have h2ne : (2 : ℝ) ^ (Fintype.card α - w.card) ≠ 0 := by positivity
        dsimp only [w, invM] at hwne h2ne ⊢; push_cast; field_simp [hM, hwne, h2ne]
      let Pairs := univ.filter fun p : (α → Bool) × (α → Bool) =>
        IsMuValid (consRow p.1 t) ∧ IsMuValid (consRow p.2 t) ∧ sameInter t p.1 p.2
      have h1' : (∑ p : (α → Bool) × (α → Bool), if sameInter t p.1 p.2 then coupledProb k' α t p.1 p.2 else 0) =
          ∑ p ∈ Pairs, invM * invM / muTailProb k' α t := by
        rw [← sum_subset (subset_univ Pairs)]
        · exact sum_congr rfl fun p hp => by
            have hp2 := (mem_filter.mp hp).2; simp [invM, coupledProb, htne, muProb, hp2.1, hp2.2.1, hp2.2.2]
        · intro p _ hp; simp only [Pairs, mem_filter, mem_univ, true_and, not_and] at hp
          by_cases hsm : sameInter t p.1 p.2
          · rw [ite_t hsm]; dsimp only [coupledProb]; rw [ite_f htne]
            by_cases hv1 : IsMuValid (consRow p.1 t)
            · simp [muProb, show ¬ IsMuValid (consRow p.2 t) from fun h => hp hv1 h hsm]
            · simp [muProb, hv1]
          · rw [ite_f hsm]
      have hbi : Pairs = w.biUnion (fun v => F v ×ˢ F v) := by
        ext ⟨s₁, s₁'⟩; simp only [Pairs, F, mem_filter, mem_univ, true_and,
          mem_biUnion, mem_product, IsMuValid, sameInter, card_eq_one]
        exact ⟨fun ⟨⟨v, hv1⟩, _, hsm⟩ => let h1 := (prefixInter_consRow_eq_singleton_iff s₁ t v).mp hv1
            let h2 := (prefixInter_consRow_eq_singleton_iff s₁' t v).mp (hsm.symm.trans hv1)
            ⟨v, h1.1, h1.2, h2.2⟩,
          fun ⟨v, hvw, h1, h2⟩ => let hv1 := (prefixInter_consRow_eq_singleton_iff s₁ t v).mpr ⟨hvw, h1⟩
            let hv2 := (prefixInter_consRow_eq_singleton_iff s₁' t v).mpr ⟨hvw, h2⟩
            ⟨⟨v, hv1⟩, ⟨v, hv2⟩, hv1.trans hv2.symm⟩⟩
      have hdisj : Set.PairwiseDisjoint (w : Set α) (fun v => F v ×ˢ F v) := fun v₁ hv₁ v₂ _ hne => by
        change Disjoint (F v₁ ×ˢ F v₁) (F v₂ ×ˢ F v₂); rw [disjoint_left]; intro ⟨s₁, _⟩ hp1 hp2
        have e1 := (mem_filter.mp (mem_product.mp hp1).1).2 v₁ hv₁
        have e2 := (mem_filter.mp (mem_product.mp hp2).1).2 v₁ hv₁
        rw [decide_eq_true rfl] at e1; rw [decide_eq_false hne] at e2; rw [e1] at e2; cases e2
      have hpair : (∑ s₁ : α → Bool, ∑ s₁' : α → Bool, if sameInter t s₁ s₁' then coupledProb k' α t s₁ s₁' else 0) =
          ∑ v ∈ w, ∑ _s₁ ∈ F v, ∑ _s₁' ∈ F v, invM * invM / muTailProb k' α t := by
        rw [← Fintype.sum_prod_type', h1', hbi, sum_biUnion hdisj]; exact sum_congr rfl fun v _ => sum_product ..
      rw [hpair, hconst]; simp_rw [sum_const, nsmul_eq_mul, F, card_bool_fun_fixed]; rw [sum_const, nsmul_eq_mul]
      have hwne : (w.card : ℝ) ≠ 0 := ne_of_gt hwpos
      have h2ne : (2 : ℝ) ^ (Fintype.card α - w.card) ≠ 0 := by positivity
      push_cast; field_simp [hwne, h2ne]
    · rw [ite_f hw]
      have ht0 : muTailProb k' α t = 0 := by
        have := mt (muTailProb_pos_iff k' hα t).mp hw; linarith [muTailProb_nonneg k' α t]
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by simp [coupledProb, ht0]
  simp_rw [hinner]
  have hgroup :
      (∑ t : BlockMat k' α, if (tailPrefixInter t).Nonempty then muTailProb k' α t / ((tailPrefixInter t).card : ℝ)
        else 0) =
      ∑ w : Finset α, if w.Nonempty then
          (((2 ^ (k' + 1) - 1) ^ (Fintype.card α - w.card) * 2 ^ Fintype.card α : ℕ) : ℝ) *
            ((2 : ℝ) ^ (Fintype.card α - w.card) / ((muSupp (k' + 1) α).card : ℝ))
        else 0 := by
    rw [← sum_fiberwise_of_maps_to (g := tailPrefixInter) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w.Nonempty
    · rw [ite_t hw]
      have hterm (t : BlockMat k' α) (ht : t ∈ univ.filter (fun t : BlockMat k' α => tailPrefixInter t = w)) :
          (if (tailPrefixInter t).Nonempty then muTailProb k' α t / ((tailPrefixInter t).card : ℝ) else 0) =
          (2 : ℝ) ^ (Fintype.card α - w.card) / ((muSupp (k' + 1) α).card : ℝ) := by
        have heq : tailPrefixInter t = w := (mem_filter.mp ht).2; rw [heq, ite_t hw, muTailProb_eq, heq]
        have hwne : (w.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hw.card_pos)
        have hM : ((muSupp (k' + 1) α).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_muSupp_pos _ hα))
        push_cast; field_simp [hwne, hM]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, card_tailRows_with_inter]
    · rw [ite_f hw]; exact sum_eq_zero fun t ht => by rw [(mem_filter.mp ht).2, ite_f hw]
  rw [hgroup]
  have hle : (∑ w : Finset α, if w.Nonempty then
        (((2 ^ (k' + 1) - 1) ^ (Fintype.card α - w.card) * 2 ^ Fintype.card α : ℕ) : ℝ) *
          ((2 : ℝ) ^ (Fintype.card α - w.card) / ((muSupp (k' + 1) α).card : ℝ)) else 0) ≤
      (∑ w : Finset α, (((2 * (2 ^ (k' + 1) - 1) : ℕ) : ℝ) ^ (Fintype.card α - w.card) * (1 : ℝ) ^ w.card)) *
      ((2 : ℝ) ^ Fintype.card α / ((muSupp (k' + 1) α).card : ℝ)) := by
    rw [sum_mul]; refine sum_le_sum fun w _ => ?_
    split_ifs
    · push_cast; rw [mul_pow]; ring_nf; exact le_rfl
    · positivity
  refine hle.trans ?_; rw [sum_finset_pow_add_pow, card_muSupp]
  have hbase : ((2 * (2 ^ (k' + 1) - 1) : ℕ) : ℝ) + 1 = ((2 ^ (k' + 2) - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by have := Nat.one_le_pow (k' + 1) 2 (by decide)
                       have : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by rw [Nat.pow_succ]; ring
                       omega : 2 * (2 ^ (k' + 1) - 1) + 1 = 2 ^ (k' + 2) - 1)
  rw [hbase, show ((2 ^ (k' + 2) - 1 : ℕ) : ℝ) ^ Fintype.card α =
      ((2 ^ (k' + 2) - 1 : ℕ) : ℝ) * ((2 ^ (k' + 2) - 1 : ℕ) : ℝ) ^ (Fintype.card α - 1) by
    conv_lhs => rw [← Nat.sub_add_cancel hα, pow_succ, mul_comm]]
  have hM : ((2 ^ (k' + 2) - 1 : ℕ) : ℝ) ^ (Fintype.card α - 1) ≠ 0 := by
    have : 2 ≤ 2 ^ (k' + 2) := (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    have : 1 ≤ 2 ^ (k' + 2) - 1 := by omega
    positivity
  have h2ne : (2 : ℝ) ^ Fintype.card α ≠ 0 := by positivity
  have hAne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hα)
  push_cast; field_simp [hM, h2ne, hAne]; exact le_rfl
/-- Number of columns in `muPrefixCols (k' + 1)` whose row `0` is `true` is `2^(k'+1) - 1`, and
whose row `0` is `false` is `2^(k'+1)`. -/
theorem card_muPrefixCols_row0 (k' : ℕ) :
    ((muPrefixCols (k' + 1)).filter (fun c => c 0 = true)).card = 2 ^ (k' + 1) - 1 ∧
    ((muPrefixCols (k' + 1)).filter (fun c => c 0 = false)).card = 2 ^ (k' + 1) := by
  constructor
  · let eT : { c : Fin (k' + 2) → Bool // c ∈ (muPrefixCols (k' + 1)).filter (fun c => c 0 = true) } ≃
        { c' : Fin (k' + 1) → Bool // c' ∈ muPrefixCols k' } :=
      { toFun := fun c => ⟨fun q => c.1 q.succ, by
          have hc := mem_filter.mp c.2; simp only [muPrefixCols, mem_filter, mem_univ, true_and]
          exact fun hall => (mem_filter.mp hc.1).2 fun p => Fin.cases hc.2 hall p⟩
        invFun := fun c' => ⟨fun p => Fin.cases true (fun q => c'.1 q) p, by
          simp only [muPrefixCols, mem_filter, mem_univ, true_and, Fin.cases_zero, and_true]
          exact fun hall => (mem_filter.mp c'.2).2 fun q => by simpa using hall q.succ⟩
        left_inv := fun c => by
          apply Subtype.ext; funext p
          refine Fin.cases ?_ (fun _ => rfl) p
          exact (mem_filter.mp c.2).2.symm
        right_inv := fun _ => Subtype.ext (funext fun _ => rfl) }
    rw [← Fintype.card_coe, Fintype.card_congr eT, Fintype.card_coe, card_muPrefixCols]
  · let eF : { c : Fin (k' + 2) → Bool // c ∈ (muPrefixCols (k' + 1)).filter (fun c => c 0 = false) } ≃
        (Fin (k' + 1) → Bool) :=
      { toFun := fun c q => c.1 q.succ
        invFun := fun c' => ⟨fun p => Fin.cases false (fun q => c' q) p, by
          simp only [muPrefixCols, mem_filter, mem_univ, true_and, Fin.cases_zero, and_true]
          exact fun hall => by have := hall 0; simp at this⟩
        left_inv := fun c => by
          apply Subtype.ext; funext p
          refine Fin.cases ?_ (fun _ => rfl) p
          exact (mem_filter.mp c.2).2.symm
        right_inv := fun _ => funext fun _ => rfl }
    rw [← Fintype.card_coe, Fintype.card_congr eF, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
private theorem coupled_inv_diff_inner (k' : ℕ) {α : Type} [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) (q : Finset α) (v : α) (t : BlockMat k' α) (s₁ : α → Bool)
    (hpre : prefixInter (consRow s₁ t) = {v}) : (∑ s₁' : α → Bool,
    if (diffFinset s₁ s₁').erase v = q.erase v then coupledProb k' α t s₁ s₁' else 0) =
    if q.erase v ⊆ (univ.erase v).filter (fun e => s₁ e = true) then muProb (k' + 1) α (consRow s₁ t) *
    ((2 : ℝ)⁻¹) ^ ((univ.erase v).filter (fun e => s₁ e = true)).card else 0 := by
  set w := tailPrefixInter t; set A := (univ.erase v).filter (fun e => s₁ e = true)
  have ⟨hvw, hs₁w⟩ := (prefixInter_consRow_eq_singleton_iff s₁ t v).mp hpre
  have htpos : 0 < muTailProb k' α t := (muTailProb_pos_iff k' hα t).mpr ⟨v, hvw⟩
  have htne : muTailProb k' α t ≠ 0 := ne_of_gt htpos
  have hdisj_wA : Disjoint w A := disjoint_left.mpr fun e hew heA => by
    have h1 := mem_filter.mp heA; have heq := hs₁w e hew; rw [h1.2] at heq
    exact (mem_erase.mp h1.1).1 (of_decide_eq_true heq.symm)
  by_cases hsub : q.erase v ⊆ A
  · rw [ite_t hsub]
    have hiff (s₁' : α → Bool) :
        (diffFinset s₁ s₁').erase v = q.erase v ↔ ∀ e ∈ A, s₁' e = !decide (e ∈ q.erase v) := by
      refine ⟨fun heq e heA => ?_, fun hforce => ?_⟩
      · have h1 := mem_filter.mp heA
        by_cases hmq : e ∈ q.erase v
        · rw [decide_eq_true hmq, ← heq] at *; exact (mem_filter.mp (mem_erase.mp hmq).2).2.2
        · rw [decide_eq_false hmq]; by_contra hne
          have hf : s₁' e = false := Bool.eq_false_iff.mpr (by simpa using hne)
          have hm : e ∈ (diffFinset s₁ s₁').erase v :=
            mem_erase.mpr ⟨(mem_erase.mp h1.1).1, mem_filter.mpr ⟨mem_univ _, h1.2, hf⟩⟩
          rw [heq] at hm; exact hmq hm
      · ext e; constructor
        · intro hm; have he1 := mem_erase.mp hm; have he2 := (mem_filter.mp he1.2).2
          have hf := hforce e (mem_filter.mpr ⟨mem_erase.mpr ⟨he1.1, mem_univ _⟩, he2.1⟩)
          rw [he2.2] at hf; by_contra hnot; rw [decide_eq_false hnot] at hf; cases hf
        · intro hm; have heA := hsub hm; have h1 := mem_filter.mp heA
          have hf := hforce e heA; rw [decide_eq_true hm] at hf
          exact mem_erase.mpr ⟨(mem_erase.mp h1.1).1, mem_filter.mpr ⟨mem_univ _, h1.2, hf⟩⟩
    let S' := univ.filter fun s₁' : α → Bool => IsMuValid (consRow s₁' t) ∧ ∀ e ∈ A, s₁' e = !decide (e ∈ q.erase v)
    have hsumS' : (∑ s₁' : α → Bool,
        if (diffFinset s₁ s₁').erase v = q.erase v then coupledProb k' α t s₁ s₁' else 0) =
        (S'.card : ℝ) * (muProb (k' + 1) α (consRow s₁ t) *
          ((muSupp (k' + 1) α).card : ℝ)⁻¹ / muTailProb k' α t) := by
      rw [← sum_subset (subset_univ S')]
      · rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun s₁' hs' => by
          have h1 := (mem_filter.mp hs').2; rw [ite_t ((hiff s₁').mpr h1.2)]; simp [coupledProb, htne, muProb, h1.1]
      · intro s₁' _ hs'; simp only [S', mem_filter, mem_univ, true_and, not_and] at hs'
        by_cases hd : (diffFinset s₁ s₁').erase v = q.erase v
        · rw [ite_t hd]; have hnv : ¬ IsMuValid (consRow s₁' t) := fun hv => hs' hv ((hiff s₁').mp hd)
          simp only [coupledProb, htne, ↓reduceIte, muProb, hnv, mul_zero, zero_div]
        · rw [ite_f hd]
    let G (v' : α) := univ.filter fun s₁' : α → Bool =>
      ∀ e ∈ w ∪ A, s₁' e = if e ∈ w then decide (e = v') else !decide (e ∈ q.erase v)
    have hbiS' : S' = w.biUnion G := by
      ext s₁'; rw [mem_biUnion, mem_filter, eq_true (mem_univ _), true_and, IsMuValid, card_eq_one]
      simp_rw [prefixInter_consRow_eq_singleton_iff]; refine ⟨?_, ?_⟩
      · rintro ⟨⟨v', hv'w, hv's⟩, hA⟩; refine ⟨v', hv'w, mem_filter.mpr ⟨mem_univ _, fun e he => ?_⟩⟩
        rcases mem_union.mp he with hew | heA
        · rw [ite_t hew]; exact hv's e hew
        · rw [ite_f (disjoint_right.mp hdisj_wA heA)]; exact hA e heA
      · rintro ⟨v', hv'w, hG⟩; have hall := (mem_filter.mp hG).2
        refine ⟨⟨v', hv'w, fun e hew => ?_⟩, fun e heA => ?_⟩
        · have h1 := hall e (mem_union_left A hew); rw [ite_t hew] at h1; exact h1
        · have h1 := hall e (mem_union_right w heA)
          rw [ite_f (disjoint_right.mp hdisj_wA heA)] at h1; exact h1
    have hdisjG : Set.PairwiseDisjoint (w : Set α) G := fun v₁ hv₁ v₂ _ hne => by
      change Disjoint (G v₁) (G v₂); rw [disjoint_left]; intro s₁' h1 h2
      have e1 := (mem_filter.mp h1).2 v₁ (mem_union_left A hv₁)
      have e2 := (mem_filter.mp h2).2 v₁ (mem_union_left A hv₁)
      rw [ite_t (mem_coe.mp hv₁), decide_eq_true rfl] at e1; rw [ite_t (mem_coe.mp hv₁), decide_eq_false hne] at e2
      rw [e1] at e2; cases e2
    have hcardS' : S'.card = w.card * 2 ^ (Fintype.card α - (w.card + A.card)) := by
      rw [hbiS', card_biUnion hdisjG]
      simp_rw [G, card_bool_fun_fixed, card_union_of_disjoint hdisj_wA, sum_const, smul_eq_mul]
    have hle_sum : w.card + A.card ≤ Fintype.card α := by rw [← card_union_of_disjoint hdisj_wA]; exact card_le_univ _
    have hpow_split : (2 : ℝ) ^ (Fintype.card α - w.card) =
        (2 : ℝ) ^ (Fintype.card α - (w.card + A.card)) * (2 : ℝ) ^ A.card := by
      rw [← pow_add]; congr 1; omega
    rw [hsumS', hcardS', muTailProb_eq]
    have hM : ((muSupp (k' + 1) α).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_muSupp_pos _ hα))
    have hwne : (w.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.Nonempty.card_pos ⟨v, hvw⟩))
    have h2a : (2 : ℝ) ^ A.card ≠ 0 := by positivity
    have h2b : (2 : ℝ) ^ (Fintype.card α - (w.card + A.card)) ≠ 0 := by positivity
    change ((w.card * 2 ^ (Fintype.card α - (w.card + A.card)) : ℕ) : ℝ) *
        (muProb (k' + 1) α (consRow s₁ t) * ((muSupp (k' + 1) α).card : ℝ)⁻¹ /
          (((w.card * 2 ^ (Fintype.card α - w.card) : ℕ) : ℝ) / ((muSupp (k' + 1) α).card : ℝ))) =
      muProb (k' + 1) α (consRow s₁ t) * ((2 : ℝ)⁻¹) ^ A.card
    push_cast; rw [hpow_split, inv_pow]; field_simp [hM, hwne, h2a, h2b]
  · rw [ite_f hsub]; refine sum_eq_zero fun s₁' _ => ite_f fun heq => hsub fun e he => by
      rw [← heq] at he; have h1 := mem_erase.mp he
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨h1.1, mem_univ _⟩, (mem_filter.mp h1.2).2.1⟩
private theorem coupled_inv_diff_part (k' : ℕ) {α : Type} [Fintype α] [DecidableEq α] :
    (∑ t : BlockMat k' α, ∑ s₁ : α → Bool, ∑ s₁' : α → Bool,
    if sameInter t s₁ s₁' then 0 else coupledProb k' α t s₁ s₁' / ((diffFinset s₁ s₁').card : ℝ)) =
    ∑ v : α, ∑ q : Finset α, if v ∈ q then (q.card : ℝ)⁻¹ * (∑ t : BlockMat k' α, ∑ s₁ : α → Bool, ∑ s₁' : α → Bool,
    if prefixInter (consRow s₁ t) = {v} ∧ diffFinset s₁ s₁' = q ∧ ¬ sameInter t s₁ s₁'
    then coupledProb k' α t s₁ s₁' else 0) else 0 := by
  let F (v : α) (q : Finset α) (t : BlockMat k' α) (s₁ s₁' : α → Bool) : ℝ :=
    if v ∈ q ∧ prefixInter (consRow s₁ t) = {v} ∧ diffFinset s₁ s₁' = q ∧ ¬ sameInter t s₁ s₁'
    then coupledProb k' α t s₁ s₁' / (q.card : ℝ) else 0
  have h1 (v : α) (q : Finset α) :
      (if v ∈ q then (q.card : ℝ)⁻¹ * (∑ t : BlockMat k' α, ∑ s₁ : α → Bool, ∑ s₁' : α → Bool,
          if prefixInter (consRow s₁ t) = {v} ∧ diffFinset s₁ s₁' = q ∧ ¬ sameInter t s₁ s₁'
          then coupledProb k' α t s₁ s₁' else 0) else 0) = ∑ t, ∑ s₁, ∑ s₁', F v q t s₁ s₁' := by
    by_cases hvq : v ∈ q
    · simp only [F, hvq, ↓reduceIte, true_and, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => by split_ifs <;> ring
    · simp only [F, hvq, ↓reduceIte, false_and]
      exact (sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => rfl).symm
  simp_rw [h1]
  have hpush (v : α) : (∑ q, ∑ t, ∑ s₁, ∑ s₁', F v q t s₁ s₁') = ∑ t, ∑ s₁, ∑ s₁', ∑ q, F v q t s₁ s₁' := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => by
      rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [hpush]
  have hpush_v : (∑ v, ∑ t, ∑ s₁, ∑ s₁', ∑ q, F v q t s₁ s₁') = ∑ t, ∑ s₁, ∑ s₁', ∑ v, ∑ q, F v q t s₁ s₁' := by
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  rw [hpush_v]; refine sum_congr rfl fun t _ => sum_congr rfl fun s₁ _ => sum_congr rfl fun s₁' _ => ?_
  by_cases hsm : sameInter t s₁ s₁'
  · rw [ite_t hsm]; symm; exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by simp [F, hsm]
  · rw [ite_f hsm]
    by_cases hval : IsMuValid (consRow s₁ t) ∧ IsMuValid (consRow s₁' t)
    · obtain ⟨v₀, hv₀⟩ := card_eq_one.mp hval.1; obtain ⟨v₁, hv₁⟩ := card_eq_one.mp hval.2
      have hne : v₀ ≠ v₁ := fun heq => hsm (by rw [sameInter, hv₀, hv₁, heq])
      have ⟨hv₀w, hs₁w⟩ := (prefixInter_consRow_eq_singleton_iff s₁ t v₀).mp hv₀
      have ⟨_, hs₁'w⟩ := (prefixInter_consRow_eq_singleton_iff s₁' t v₁).mp hv₁
      have hv₀_diff : v₀ ∈ diffFinset s₁ s₁' := mem_filter.mpr ⟨mem_univ _,
        by simpa using hs₁w v₀ hv₀w, by simpa [hne] using hs₁'w v₀ hv₀w⟩
      symm; rw [sum_eq_single v₀
        (fun v _ hvne => sum_eq_zero fun _ _ => by
          simp [F, show prefixInter (consRow s₁ t) ≠ {v} from fun h => hvne (singleton_injective (h.symm.trans hv₀))])
        (fun h => absurd (mem_univ _) h),
        sum_eq_single (diffFinset s₁ s₁') (fun q _ hqne => by simp [F, Ne.symm hqne]) (fun h => absurd (mem_univ _) h)]
      simp [F, hv₀_diff, hv₀, hsm]
    · have hcp0 : coupledProb k' α t s₁ s₁' = 0 := by
        dsimp only [coupledProb]; split_ifs
        · rfl
        · by_cases h1 : IsMuValid (consRow s₁ t)
          · simp [muProb, show ¬ IsMuValid (consRow s₁' t) from fun h => hval ⟨h1, h⟩]
          · simp [muProb, h1]
      rw [hcp0, zero_div]; symm
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by dsimp only [F]; split_ifs <;> simp [hcp0]
/-- **Coupled Inverse-Difference Bound (Sherstov '16, Eq. 14):**
`E[1_{¬ sameInter} / |diffFinset S S'|] ≤ 2 * (2^(k' + 2) - 1) / ((2^(k' + 1) - 1) * |α|)`. -/
theorem coupled_inv_diff_prob_le (k' : ℕ) {α : Type} [Fintype α] [DecidableEq α] (hα : 0 < Fintype.card α) :
    (∑ t : BlockMat k' α, ∑ s₁ : α → Bool, ∑ s₁' : α → Bool,
    if sameInter t s₁ s₁' then 0 else coupledProb k' α t s₁ s₁' / ((diffFinset s₁ s₁').card : ℝ)) ≤
    2 * ((2 ^ (k' + 2) - 1 : ℕ) : ℝ) / (((2 ^ (k' + 1) - 1 : ℕ) : ℝ) * (Fintype.card α : ℝ)) := by
  let M : ℕ := 2 ^ (k' + 1) - 1; let M2 : ℕ := 2 ^ (k' + 2) - 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have : 2 ≤ 2 ^ (k' + 1) := (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.cast_pos.mpr (by omega)
  have hM2_eq : M2 = 2 * M + 1 := by
    have := Nat.one_le_pow (k' + 1) 2 (by decide); have : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by rw [Nat.pow_succ]; ring
    dsimp only [M, M2]; omega
  have hM2pos : (0 : ℝ) < (M2 : ℝ) := Nat.cast_pos.mpr (by omega)
  let u : ℝ := (M : ℝ) / (2 * (M2 : ℝ)); have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hu_le_one : u ≤ 1 := by
    dsimp only [u]; rw [div_le_one (by positivity)]; have : (M : ℝ) ≤ (M2 : ℝ) := by exact_mod_cast (by omega : M ≤ M2)
    linarith
  let Col := { c : Fin (k' + 2) → Bool // c ∈ muPrefixCols (k' + 1) }
  have hkey_vq (v : α) (q : Finset α) (hvq : v ∈ q) : (∑ t : BlockMat k' α, ∑ s₁ : α → Bool, ∑ s₁' : α → Bool,
        if prefixInter (consRow s₁ t) = {v} ∧ diffFinset s₁ s₁' = q ∧ ¬ sameInter t s₁ s₁'
        then coupledProb k' α t s₁ s₁' else 0) ≤
      u ^ (q.card - 1) * (1 - u) ^ (Fintype.card α - q.card) / (Fintype.card α : ℝ) := by
    let Ev := { e : α // e ≠ v }
    have hdrop : (∑ t : BlockMat k' α, ∑ s₁ : α → Bool, ∑ s₁' : α → Bool,
          if prefixInter (consRow s₁ t) = {v} ∧ diffFinset s₁ s₁' = q ∧ ¬ sameInter t s₁ s₁'
          then coupledProb k' α t s₁ s₁' else 0) ≤
        ∑ t : BlockMat k' α, ∑ s₁ : α → Bool, if prefixInter (consRow s₁ t) = {v} then
        ∑ s₁' : α → Bool, if (diffFinset s₁ s₁').erase v = q.erase v then coupledProb k' α t s₁ s₁' else 0 else 0 :=
      sum_le_sum fun t _ => sum_le_sum fun s₁ _ => by
        by_cases hpre : prefixInter (consRow s₁ t) = {v}
        · rw [ite_t hpre]; exact sum_le_sum fun s₁' _ => by
            split_ifs with h1 h2 <;>
              [exact le_rfl; exact absurd (by rw [h1.2.1]) h2; exact coupledProb_nonneg ..; exact le_rfl]
        · rw [ite_f hpre]; exact le_of_eq (sum_eq_zero fun _ _ => by simp [hpre])
    refine hdrop.trans (le_of_eq ?_)
    have h1 : (∑ t : BlockMat k' α, ∑ s₁ : α → Bool, if prefixInter (consRow s₁ t) = {v} then
          ∑ s₁' : α → Bool, if (diffFinset s₁ s₁').erase v = q.erase v then coupledProb k' α t s₁ s₁' else 0 else 0) =
        ∑ x : { x : BlockMat (k' + 1) α // prefixInter x = {v} },
          ((muSupp (k' + 1) α).card : ℝ)⁻¹ * ∏ e : Ev,
            if e.1 ∈ q.erase v then (if x.1 0 e.1 = true then (2 : ℝ)⁻¹ else 0)
            else (if x.1 0 e.1 = true then (2 : ℝ)⁻¹ else 1) := by
      rw [sum_comm, ← Fintype.sum_prod_type',
        ← Fintype.sum_equiv (blockMatSplitEquiv k' α) (fun x : BlockMat (k' + 1) α =>
          if prefixInter x = {v} then
            if q.erase v ⊆ (univ.erase v).filter (fun e => x 0 e = true) then
              ((muSupp (k' + 1) α).card : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ ((univ.erase v).filter (fun e => x 0 e = true)).card
            else 0 else 0) _ fun x => by
        have hcons : consRow (x 0) (tailRows x) = x := (blockMatSplitEquiv k' α).left_inv x
        change (if prefixInter x = {v} then _ else 0) =
          (if prefixInter (consRow (x 0) (tailRows x)) = {v} then _ else 0)
        by_cases hpre : prefixInter x = {v}
        · have hpre' : prefixInter (consRow (x 0) (tailRows x)) = {v} := by rwa [hcons]
          simp only [hpre, hpre', ↓reduceIte]
          have hgoal : (∑ s₁' : α → Bool, if (diffFinset ((blockMatSplitEquiv k' α) x).1 s₁').erase v = q.erase v
              then coupledProb k' α ((blockMatSplitEquiv k' α) x).2 ((blockMatSplitEquiv k' α) x).1 s₁' else 0) =
              if q.erase v ⊆ (univ.erase v).filter (fun e => x 0 e = true) then
                muProb (k' + 1) α x * ((2 : ℝ)⁻¹) ^ ((univ.erase v).filter (fun e => x 0 e = true)).card
              else 0 := by
            have hstep := coupled_inv_diff_inner k' hα q v (tailRows x) (x 0) hpre'
            rw [hcons] at hstep; dsimp only [blockMatSplitEquiv, Equiv.coe_fn_mk]; exact hstep
          rw [hgoal]; simp [muProb, show IsMuValid x by rw [IsMuValid, hpre, card_singleton]]
        · have hpre' : ¬ prefixInter (consRow (x 0) (tailRows x)) = {v} := by rwa [hcons]
          simp only [hpre, hpre', ↓reduceIte]]
      rw [← sum_filter]
      refine sum_bij (fun x hx => (⟨x, (mem_filter.mp hx).2⟩ : _)) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2⟩, Subtype.ext rfl⟩) fun x hx => ?_
      have hprod : (∏ e : Ev, if e.1 ∈ q.erase v then (if x 0 e.1 = true then (2 : ℝ)⁻¹ else 0)
            else (if x 0 e.1 = true then (2 : ℝ)⁻¹ else 1)) =
          if q.erase v ⊆ (univ.erase v).filter (fun e => x 0 e = true) then
            ((2 : ℝ)⁻¹) ^ ((univ.erase v).filter (fun e => x 0 e = true)).card else 0 := by
        by_cases hsub : q.erase v ⊆ (univ.erase v).filter (fun e => x 0 e = true)
        · rw [ite_t hsub, show (∏ e : Ev, _) = ∏ e : Ev, if x 0 e.1 = true then (2 : ℝ)⁻¹ else 1 from
            prod_congr rfl fun e _ => by
              by_cases hmq : e.1 ∈ q.erase v <;> [simp [hmq, (mem_filter.mp (hsub hmq)).2]; simp [hmq]],
            ← prod_filter_mul_prod_filter_not univ (fun e : Ev => x 0 e.1 = true),
            show (∏ e ∈ univ.filter (fun e : Ev => x 0 e.1 = true),
              if x 0 e.1 = true then (2 : ℝ)⁻¹ else 1) = ((2 : ℝ)⁻¹) ^ _ from by
              rw [← prod_const]; exact prod_congr rfl fun e he => by simp [(mem_filter.mp he).2],
            prod_eq_one (fun e he => by simp [(mem_filter.mp he).2]), mul_one]
          congr 1; exact card_bij (fun e _ => e.1)
            (fun e he => mem_filter.mpr ⟨mem_erase.mpr ⟨e.2, mem_univ _⟩, (mem_filter.mp he).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun e he => let h := mem_filter.mp he; ⟨⟨e, (mem_erase.mp h.1).1⟩, mem_filter.mpr ⟨mem_univ _, h.2⟩, rfl⟩)
        · rw [ite_f hsub, not_subset] at *; obtain ⟨e, heq, hnot⟩ := hsub
          have hene : e ≠ v := (mem_erase.mp heq).1
          have hxf : x 0 e = false := Bool.eq_false_iff.mpr fun ht =>
            hnot (mem_filter.mpr ⟨mem_erase.mpr ⟨hene, mem_univ _⟩, ht⟩)
          exact prod_eq_zero (mem_univ ⟨e, hene⟩) (by simp [heq, hxf])
      rw [hprod]; split_ifs <;> ring
    rw [h1, ← mul_sum, Fintype.sum_equiv (muFiberEquiv (k' + 1) α v)
      (fun x : { x : BlockMat (k' + 1) α // prefixInter x = {v} } =>
        ∏ e : Ev, if e.1 ∈ q.erase v then (if x.1 0 e.1 = true then (2 : ℝ)⁻¹ else 0)
          else (if x.1 0 e.1 = true then (2 : ℝ)⁻¹ else 1))
      (fun fg => ∏ e : Ev, if e.1 ∈ q.erase v then (if (fg.1 e).1 0 = true then (2 : ℝ)⁻¹ else 0)
        else (if (fg.1 e).1 0 = true then (2 : ℝ)⁻¹ else 1))
      (fun _ => prod_congr rfl fun _ _ => by dsimp only [muFiberEquiv, Equiv.coe_fn_mk]; rfl),
      Fintype.sum_prod_type]
    dsimp only
    rw [show (∑ x : Ev → Col, ∑ _y : α → Bool, ∏ e : Ev,
          if e.1 ∈ q.erase v then (if (x e).1 0 = true then (2 : ℝ)⁻¹ else 0)
          else (if (x e).1 0 = true then (2 : ℝ)⁻¹ else 1)) =
        (2 : ℝ) ^ Fintype.card α * ∑ x : Ev → Col, ∏ e : Ev,
          if e.1 ∈ q.erase v then (if (x e).1 0 = true then (2 : ℝ)⁻¹ else 0)
          else (if (x e).1 0 = true then (2 : ℝ)⁻¹ else 1) by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]; norm_cast,
      ← Fintype.prod_sum (fun (e : Ev) (c : Col) =>
        if e.1 ∈ q.erase v then (if c.1 0 = true then (2 : ℝ)⁻¹ else 0) else (if c.1 0 = true then (2 : ℝ)⁻¹ else 1))]
    have hcol_card (b : Bool) : (univ.filter (fun c : Col => c.1 0 = b)).card =
        ((muPrefixCols (k' + 1)).filter (fun c => c 0 = b)).card :=
      card_bij (fun c _ => c.1) (fun c hc => mem_filter.mpr ⟨c.2, (mem_filter.mp hc).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun c hc => let h := mem_filter.mp hc; ⟨⟨c, h.1⟩, mem_filter.mpr ⟨mem_univ _, h.2⟩, rfl⟩)
    have hcol_true : (∑ c : Col, if c.1 0 = true then (2 : ℝ)⁻¹ else 0) = (M : ℝ) / 2 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, hcol_card true, (card_muPrefixCols_row0 k').1]; dsimp only [M]; ring
    have hcol_all : (∑ c : Col, if c.1 0 = true then (2 : ℝ)⁻¹ else 1) = (M2 : ℝ) * (1 - u) := by
      rw [show (∑ c : Col, if c.1 0 = true then (2 : ℝ)⁻¹ else 1) =
          (∑ c : Col, if c.1 0 = true then (2 : ℝ)⁻¹ else 0) + ∑ c : Col, if c.1 0 = false then (1 : ℝ) else 0 by
        rw [← sum_add_distrib]; exact sum_congr rfl fun c _ => by cases c.1 0 <;> norm_num, hcol_true,
        show (∑ c : Col, if c.1 0 = false then (1 : ℝ) else 0) = (M + 1 : ℝ) by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hcol_card false, (card_muPrefixCols_row0 k').2]
          exact_mod_cast (by
            have := Nat.one_le_pow (k' + 1) 2 (by decide); dsimp only [M]; omega : 2 ^ (k' + 1) = M + 1)]
      have hM2r : (M2 : ℝ) = 2 * (M : ℝ) + 1 := by exact_mod_cast hM2_eq
      dsimp only [u]; field_simp [ne_of_gt hM2pos]; linarith
    have hpt (e : Ev) : (∑ c : Col, if e.1 ∈ q.erase v then (if c.1 0 = true then (2 : ℝ)⁻¹ else 0)
          else (if c.1 0 = true then (2 : ℝ)⁻¹ else 1)) =
        if e.1 ∈ q.erase v then (M2 : ℝ) * u else (M2 : ℝ) * (1 - u) := by
      by_cases hmq : e.1 ∈ q.erase v
      · simp_rw [ite_t hmq, hcol_true]; dsimp only [u]; field_simp [ne_of_gt hM2pos]
      · simp_rw [ite_f hmq, hcol_all]
    have hc_erase : (univ.filter (fun e : Ev => e.1 ∈ q.erase v)).card = q.card - 1 := by
      rw [← card_erase_of_mem hvq]
      exact card_bij (fun e _ => e.1) (fun e he => (mem_filter.mp he).2) (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ⟨⟨e, (mem_erase.mp he).1⟩, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩)
    have hc_all : (univ : Finset Ev).card = Fintype.card α - 1 := by
      rw [← card_univ, ← card_erase_of_mem (mem_univ v)]
      exact card_bij (fun e _ => e.1) (fun e _ => mem_erase.mpr ⟨e.2, mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (mem_erase.mp he).1⟩, mem_univ _, rfl⟩)
    have hq_pos : 1 ≤ q.card := card_pos.mpr ⟨v, hvq⟩; have hq_le : q.card ≤ Fintype.card α := card_le_univ q
    simp_rw [hpt]
    rw [← prod_filter_mul_prod_filter_not univ (fun e : Ev => e.1 ∈ q.erase v),
      prod_congr rfl (fun e he => ite_t (mem_filter.mp he).2), prod_const, hc_erase,
      prod_congr rfl (fun e he => ite_f (mem_filter.mp he).2), prod_const,
      show (univ.filter (fun e : Ev => e.1 ∉ q.erase v)).card = Fintype.card α - q.card by
        have := card_filter_add_card_filter_not (s := (univ : Finset Ev)) (p := fun e => e.1 ∈ q.erase v); omega,
      card_muSupp,
      show ((M2 : ℝ) * u) ^ (q.card - 1) * ((M2 : ℝ) * (1 - u)) ^ (Fintype.card α - q.card) =
        (M2 : ℝ) ^ (Fintype.card α - 1) * (u ^ (q.card - 1) * (1 - u) ^ (Fintype.card α - q.card)) by
        rw [mul_pow, mul_pow, ← mul_assoc, mul_assoc ((M2 : ℝ) ^ (q.card - 1)), mul_comm (u ^ (q.card - 1)),
          ← mul_assoc, ← pow_add, show (q.card - 1) + (Fintype.card α - q.card) = Fintype.card α - 1 by omega]; ring]
    have hM2ne : (M2 : ℝ) ^ (Fintype.card α - 1) ≠ 0 := by positivity
    have h2ne : (2 : ℝ) ^ Fintype.card α ≠ 0 := by positivity
    have hAne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hα)
    change ((Fintype.card α * M2 ^ (Fintype.card α - 1) * 2 ^ Fintype.card α : ℕ) : ℝ)⁻¹ * _ = _
    push_cast; field_simp [hM2ne, h2ne, hAne]
  rw [coupled_inv_diff_part]
  let gq (q : Finset α) : ℝ :=
    (q.card : ℝ)⁻¹ * (u ^ (q.card - 1) * (1 - u) ^ (Fintype.card α - q.card) / (Fintype.card α : ℝ))
  refine (sum_le_sum (g := fun v => ∑ q : Finset α, if v ∈ q then gq q else 0) fun v _ =>
    sum_le_sum (g := fun q => if v ∈ q then gq q else 0) fun q _ => by
      split_ifs with hvq <;> [exact mul_le_mul_of_nonneg_left (hkey_vq v q hvq) (by positivity); exact le_rfl]).trans ?_
  rw [sum_comm]
  have hq_collapse : (∑ q : Finset α, ∑ v : α, if v ∈ q then gq q else 0) =
      (u * (Fintype.card α : ℝ))⁻¹ * ∑ q : Finset α,
        if q.Nonempty then u ^ q.card * (1 - u) ^ (Fintype.card α - q.card) else 0 := by
    rw [mul_sum]; refine sum_congr rfl fun q _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul,
      show (univ.filter (fun v : α => v ∈ q)).card = q.card by rw [show univ.filter (· ∈ q) = q by ext; simp]]
    dsimp only [gq]; by_cases hq : q.Nonempty
    · rw [ite_t hq, show u ^ q.card = u * u ^ (q.card - 1) by
        conv_lhs => rw [← Nat.sub_add_cancel hq.card_pos, pow_succ, mul_comm]]
      field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq.card_pos), ne_of_gt hu_pos,
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hα)]
    · rw [ite_f hq, card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hq)]; simp
  rw [hq_collapse]
  have hsum_le_one : (∑ q : Finset α,
      if q.Nonempty then u ^ q.card * (1 - u) ^ (Fintype.card α - q.card) else 0) ≤ 1 := by
    refine (sum_le_sum fun q _ => ?_).trans (by rw [sum_finset_pow_add_pow, show 1 - u + u = 1 by ring, one_pow])
    split_ifs <;> [rw [mul_comm]; exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (le_of_lt hu_pos) _)]
  exact (mul_le_mul_of_nonneg_left hsum_le_one (by positivity)).trans_eq (by
    dsimp only [u, M, M2]; field_simp [ne_of_gt hMpos, ne_of_gt hM2pos, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hα)])
/-- **Combined Single-Block Induction Step:**
`E[1_{sameInter} + (2^(k'+1) - 1)^2 * 1_{¬ sameInter} / |Q(S, S')|] ≤ (2^(k'+2) - 1)^2 / |α|`. -/
theorem coupled_single_block_step_le (k' : ℕ) {α : Type} [Fintype α] [DecidableEq α] (hα : 0 < Fintype.card α) :
    (∑ t : BlockMat k' α, ∑ s₁ : α → Bool, ∑ s₁' : α → Bool, coupledProb k' α t s₁ s₁' *
    (if sameInter t s₁ s₁' then (1 : ℝ) else ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 / ((diffFinset s₁ s₁').card : ℝ))) ≤
    ((2 ^ (k' + 2) - 1 : ℕ) : ℝ) ^ 2 / (Fintype.card α : ℝ) := by
  have hsplit : (∑ t : BlockMat k' α, ∑ s₁ : α → Bool, ∑ s₁' : α → Bool,
        coupledProb k' α t s₁ s₁' * (if sameInter t s₁ s₁' then (1 : ℝ)
          else ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 / ((diffFinset s₁ s₁').card : ℝ))) =
      (∑ t : BlockMat k' α, ∑ s₁ : α → Bool, ∑ s₁' : α → Bool,
        if sameInter t s₁ s₁' then coupledProb k' α t s₁ s₁' else 0) +
      ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 * (∑ t : BlockMat k' α, ∑ s₁ : α → Bool, ∑ s₁' : α → Bool,
          if sameInter t s₁ s₁' then 0 else coupledProb k' α t s₁ s₁' / ((diffFinset s₁ s₁').card : ℝ)) := by
    rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun _ _ => ?_; rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun _ _ => ?_; rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [hsplit]
  have h1ne : ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 2 ≤ 2 ^ (k' + 1) := (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.cast_ne_zero.mpr (by omega)
  have hAne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hα)
  have hreal : (1 : ℝ) + 2 * ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) = ((2 ^ (k' + 2) - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by
      have := Nat.one_le_pow (k' + 1) 2 (by decide)
      have : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by rw [Nat.pow_succ]; ring
      omega : 1 + 2 * (2 ^ (k' + 1) - 1) = 2 ^ (k' + 2) - 1)
  refine (add_le_add (coupled_collision_prob_le k' hα)
    (mul_le_mul_of_nonneg_left (coupled_inv_diff_prob_le k' hα)
      (sq_nonneg (((2 ^ (k' + 1) - 1 : ℕ) : ℝ))))).trans (le_of_eq ?_)
  field_simp [h1ne, hAne]; nlinarith [hreal]

/-! ## Section 2: Sherstov '16 `μ`-Parity Discrepancy (`k`-Party Induction) -/
/-- Multi-block input for `(k' + 2)`-party NOF indexed by `i : ι` with block index type `α i`. -/
abbrev MultiBlock (k' : ℕ) (ι : Type) (α : ι → Type) := (i : ι) → BlockMat k' (α i)
/-- A `(k' + 2)`-party cylinder intersection on `MultiBlock k' ι α`. -/
structure BlockCyl (k' : ℕ) (ι : Type) (α : ι → Type) where
  -- Predicate for each player `p`, depending only on the other players' rows.
  coord : Fin (k' + 2) → MultiBlock k' ι α → Bool
  -- Player `p`'s predicate ignores player `p`'s own row across all blocks.
  indep : ∀ (p : Fin (k' + 2)) (x y : MultiBlock k' ι α),
    (∀ i (q : Fin (k' + 2)), q ≠ p → x i q = y i q) → coord p x = coord p y
/-- Indicator `0/1` value of `C : BlockCyl k' ι α`. -/
def BlockCyl.eval {k' : ℕ} {ι : Type} {α : ι → Type} (C : BlockCyl k' ι α) (x : MultiBlock k' ι α) : ℝ :=
  ∏ p : Fin (k' + 2), if C.coord p x = true then (1 : ℝ) else 0
/-- Product probability `μ^ι` on `MultiBlock k' ι α`. -/
noncomputable def muProdProb (k' : ℕ) {ι : Type} [Fintype ι] (α : ι → Type)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (x : MultiBlock k' ι α) : ℝ :=
  ∏ i : ι, muProb k' (α i) (x i)
/-- Product of block signs `∏ i, blockSgn (x i)` (the `±1` parity of block disjointness). -/
def prodBlockSgn {k' : ℕ} {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, Fintype (α i)] (x : MultiBlock k' ι α) : ℝ :=
  ∏ i : ι, blockSgn (x i)
/-- Weighted Cauchy–Schwarz: `(∑ w b * f b)^2 ≤ (∑ w b) * (∑ w b * (f b)^2)` for `w ≥ 0`. -/
theorem sq_weighted_sum_le {β : Type} [Fintype β] {w f : β → ℝ} (hw : ∀ b, 0 ≤ w b) :
    (∑ b : β, w b * f b) ^ 2 ≤ (∑ b : β, w b) * (∑ b : β, w b * (f b) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset β)
    (fun b => Real.sqrt (w b)) (fun b => Real.sqrt (w b) * f b)
  have h1 : ∀ b : β, Real.sqrt (w b) * (Real.sqrt (w b) * f b) = w b * f b := fun b => by
    rw [← mul_assoc, Real.mul_self_sqrt (hw b)]
  have h2 : ∀ b : β, (Real.sqrt (w b)) ^ 2 = w b := fun b => Real.sq_sqrt (hw b)
  have h3 : ∀ b : β, (Real.sqrt (w b) * f b) ^ 2 = w b * (f b) ^ 2 := fun b => by
    rw [mul_pow, Real.sq_sqrt (hw b)]
  simpa only [h1, h2, h3] using hcs
/-- Base case `k' = 0` (`2` parties): `|E_{μ^ι}[C · ∏ blockSgn]| ≤ ∏ i, 1 / √|α i|`. -/
theorem mu_parity_discrepancy_two_party {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (hα : ∀ i, 0 < Fintype.card (α i)) (C : BlockCyl 0 ι α) :
    |∑ x : MultiBlock 0 ι α, muProdProb 0 α x * C.eval x * prodBlockSgn x| ≤
      ∏ i : ι, (1 : ℝ) / Real.sqrt (Fintype.card (α i) : ℝ) := by
  let mk (v : (i : ι) → α i) (y : (i : ι) → α i → Bool) : MultiBlock 0 ι α :=
    fun i p e => Fin.cases (decide (e = v i)) (fun _ => y i e) p
  let A (v : (i : ι) → α i) : ℝ := if C.coord 1 (mk v (fun _ _ => false)) = true then 1 else 0
  let B (y : (i : ι) → α i → Bool) : ℝ :=
    if C.coord 0 (mk (fun i => (Fintype.card_pos_iff.mp (hα i)).some) y) = true then 1 else 0
  have hC_factor (v : (i : ι) → α i) (y : (i : ι) → α i → Bool) : C.eval (mk v y) = B y * A v := by
    dsimp only [BlockCyl.eval]; rw [Fin.prod_univ_two]
    have h0 := C.indep 0 (mk v y) (mk (fun i => (Fintype.card_pos_iff.mp (hα i)).some) y) fun _ q hq => by
      fin_cases q <;> [exact absurd rfl hq; rfl]
    have h1 := C.indep 1 (mk v y) (mk v (fun _ _ => false)) fun _ q hq => by
      fin_cases q <;> [rfl; exact absurd rfl hq]
    simp [A, B, h0, h1]
  have hsgn_mk (v : (i : ι) → α i) (y : (i : ι) → α i → Bool) :
      prodBlockSgn (mk v y) = ∏ i : ι, rSgn (y i (v i)) := prod_congr rfl fun i _ => by
    rw [blockSgn, blockDisj_eq_last_of_prefixInter (v := v i) (by ext e; simp [prefixInter, mk])]; rfl
  let N_card : ℝ := ∏ i : ι, ((Fintype.card (α i) : ℝ) * (2 : ℝ) ^ Fintype.card (α i))
  have hNpos : 0 < N_card := Finset.prod_pos fun i _ => mul_pos (Nat.cast_pos.mpr (hα i)) (by positivity)
  have hN_eq : (∏ i : ι, ((muSupp 0 (α i)).card : ℝ)) = N_card :=
    prod_congr rfl fun _ _ => by rw [card_muSupp]; norm_num
  have hsum_eq : (∑ x : MultiBlock 0 ι α, muProdProb 0 α x * C.eval x * prodBlockSgn x) =
      N_card⁻¹ * ∑ y : (i : ι) → α i → Bool, B y * ∑ v : (i : ι) → α i, A v * ∏ i : ι, rSgn (y i (v i)) := by
    let Valid := univ.filter fun x : MultiBlock 0 ι α => ∀ i, IsMuValid (x i)
    have hsub : (∑ x : MultiBlock 0 ι α, muProdProb 0 α x * C.eval x * prodBlockSgn x) =
        ∑ x ∈ Valid, N_card⁻¹ * (C.eval x * prodBlockSgn x) := by
      rw [← sum_subset (subset_univ Valid)]
      · refine sum_congr rfl fun x hx => ?_
        have hv := (mem_filter.mp hx).2
        rw [show muProdProb 0 α x = N_card⁻¹ by
          rw [← hN_eq, ← Finset.prod_inv_distrib]; exact prod_congr rfl fun i _ => by simp [muProb, hv i]]; ring
      · intro x _ hx; simp only [Valid, mem_filter, mem_univ, true_and, not_forall] at hx
        obtain ⟨i, hi⟩ := hx; dsimp only [muProdProb]
        rw [prod_eq_zero (mem_univ i) (by simp [muProb, hi]), zero_mul, zero_mul]
    rw [hsub, ← mul_sum]; congr 1
    have hbij : (∑ x ∈ Valid, C.eval x * prodBlockSgn x) =
        ∑ p : ((i : ι) → α i) × ((i : ι) → α i → Bool), C.eval (mk p.1 p.2) * prodBlockSgn (mk p.1 p.2) := by
      symm
      refine sum_bij (fun p _ => mk p.1 p.2)
        (fun p _ => mem_filter.mpr ⟨mem_univ _, fun i => by
          dsimp only [IsMuValid]
          rw [show prefixInter (mk p.1 p.2 i) = {p.1 i} by ext e; simp [prefixInter, mk], card_singleton]⟩)
        (fun p₁ _ p₂ _ heq => Prod.ext (funext fun i =>
          of_decide_eq_true (by simpa [mk] using (congrFun (congrFun (congrFun heq i) 0) (p₁.1 i)).symm))
          (funext fun i => funext fun e => (congrFun (congrFun (congrFun heq i) 1) e : _)))
        (fun x hx => ?_) (fun _ _ => rfl)
      have hv := (mem_filter.mp hx).2; let v (i : ι) := (card_eq_one.mp (hv i)).choose
      have hvspec (i : ι) : prefixInter (x i) = {v i} := (card_eq_one.mp (hv i)).choose_spec
      refine ⟨(v, fun i => x i 1), mem_univ _, funext fun i => funext fun p => funext fun e => ?_⟩
      fin_cases p
      · change decide (e = v i) = x i 0 e; rw [Bool.eq_iff_iff, decide_eq_true_eq]
        refine ⟨fun h => ?_, fun hx0 => ?_⟩
        · have hm : v i ∈ prefixInter (x i) := by rw [hvspec i]; exact Finset.mem_singleton_self _
          exact h ▸ (mem_filter.mp hm).2 0
        · have hm : e ∈ prefixInter (x i) :=
            mem_filter.mpr ⟨mem_univ _, fun q => by fin_cases q; exact hx0⟩
          rw [hvspec i, mem_singleton] at hm; exact hm
      · rfl
    rw [hbij, Fintype.sum_prod_type, sum_comm]; refine sum_congr rfl fun y _ => ?_; rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_; dsimp only; rw [hC_factor, hsgn_mk]; ring
  let M_y : ℝ := ∏ i : ι, (2 : ℝ) ^ Fintype.card (α i); let M_v : ℝ := ∏ i : ι, (Fintype.card (α i) : ℝ)
  have hN_fac : N_card = M_v * M_y := by dsimp only [N_card, M_v, M_y]; rw [prod_mul_distrib]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ((i : ι) → α i → Bool))
    B (fun y => ∑ v : (i : ι) → α i, A v * ∏ i : ι, rSgn (y i (v i)))
  have hB_sq : (∑ y : (i : ι) → α i → Bool, B y ^ 2) ≤ M_y :=
    (sum_le_sum (f := fun y => B y ^ 2) (g := fun _ => (1 : ℝ)) fun y _ => by
      dsimp only [B]; split_ifs <;> norm_num).trans (le_of_eq (by simp [M_y]))
  have hortho : (∑ y : (i : ι) → α i → Bool, (∑ v : (i : ι) → α i, A v * ∏ i : ι, rSgn (y i (v i))) ^ 2) =
      M_y * ∑ v : (i : ι) → α i, A v ^ 2 := by
    simp_rw [sq, sum_mul, mul_sum]; rw [sum_comm]
    have hswap2 (v : (i : ι) → α i) : (∑ y : (i : ι) → α i → Bool, ∑ v' : (i : ι) → α i,
        A v * (∏ i : ι, rSgn (y i (v i))) * (A v' * ∏ i : ι, rSgn (y i (v' i)))) =
        ∑ v' : (i : ι) → α i, A v * A v' *
          ∑ y : (i : ι) → α i → Bool, ∏ i : ι, rSgn (y i (v i)) * rSgn (y i (v' i)) := by
      rw [sum_comm]; refine sum_congr rfl fun v' _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun y _ => by rw [prod_mul_distrib]; ring
    simp_rw [hswap2]; refine sum_congr rfl fun v _ => ?_; rw [sum_eq_single v]
    · have hsq1 (y : (i : ι) → α i → Bool) : (∏ i : ι, rSgn (y i (v i)) * rSgn (y i (v i))) = 1 :=
        prod_eq_one fun i _ => by cases y i (v i) <;> norm_num [rSgn, SherstovApproxDegreeDualCore.sgn]
      simp_rw [hsq1, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [show (Fintype.card ((i : ι) → α i → Bool) : ℝ) = M_y by simp [M_y, Fintype.card_pi, Fintype.card_bool]]; ring
    · intro v' _ hne
      have h0 : (∑ y : (i : ι) → α i → Bool, ∏ i : ι, rSgn (y i (v i)) * rSgn (y i (v' i))) = 0 := by
        rw [← Fintype.prod_sum (fun (i : ι) (f : α i → Bool) => rSgn (f (v i)) * rSgn (f (v' i)))]
        obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, v i₀ ≠ v' i₀ := by by_contra h; push Not at h; exact hne (funext h).symm
        refine prod_eq_zero (mem_univ i₀) ?_
        let flip : (α i₀ → Bool) ≃ (α i₀ → Bool) :=
          { toFun := fun f e => if e = v i₀ then !f e else f e, invFun := fun f e => if e = v i₀ then !f e else f e
            left_inv := fun f => by funext e; dsimp only; split_ifs <;> simp
            right_inv := fun f => by funext e; dsimp only; split_ifs <;> simp }
        have heq : (∑ f : α i₀ → Bool, rSgn (f (v i₀)) * rSgn (f (v' i₀))) =
            -(∑ f : α i₀ → Bool, rSgn (f (v i₀)) * rSgn (f (v' i₀))) := by
          conv_lhs => rw [← Fintype.sum_equiv flip _ _ (fun _ => rfl)]
          rw [← sum_neg_distrib]; refine sum_congr rfl fun f _ => ?_
          simp only [flip, Equiv.coe_fn_mk, ↓reduceIte, ite_f (Ne.symm hi₀)]
          cases f (v i₀) <;> cases f (v' i₀) <;> norm_num [rSgn, SherstovApproxDegreeDualCore.sgn]
        linarith
      rw [h0, mul_zero]
    · exact fun h => absurd (mem_univ v) h
  have hA_sq : (∑ v : (i : ι) → α i, A v ^ 2) ≤ M_v :=
    (sum_le_sum (f := fun v => A v ^ 2) (g := fun _ => (1 : ℝ)) fun v _ => by
      dsimp only [A]; split_ifs <;> norm_num).trans (by simp [M_v])
  have hMy_nn : 0 ≤ M_y := prod_nonneg fun _ _ => by positivity
  have hMv_pos : 0 < M_v := Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hα i)
  have hsq_bound : (∑ x : MultiBlock 0 ι α, muProdProb 0 α x * C.eval x * prodBlockSgn x) ^ 2 ≤ M_v⁻¹ := by
    rw [hsum_eq, mul_pow]
    have h1 : (∑ y : (i : ι) → α i → Bool, B y * ∑ v : (i : ι) → α i, A v * ∏ i : ι, rSgn (y i (v i))) ^ 2 ≤
        M_y * (M_y * M_v) := by
      refine hcs.trans ?_; rw [hortho]
      exact mul_le_mul hB_sq (mul_le_mul_of_nonneg_left hA_sq hMy_nn)
        (mul_nonneg hMy_nn (sum_nonneg fun _ _ => sq_nonneg _)) hMy_nn
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    rw [hN_fac]; have hMy_ne : M_y ≠ 0 := ne_of_gt (Finset.prod_pos fun _ _ => by positivity)
    field_simp [ne_of_gt hMv_pos, hMy_ne]
  have hprod_sq : (∏ i : ι, (1 : ℝ) / Real.sqrt (Fintype.card (α i) : ℝ)) ^ 2 = M_v⁻¹ := by
    rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
    exact prod_congr rfl fun i _ => by rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_div]
  have hrhs_nn : 0 ≤ ∏ i : ι, (1 : ℝ) / Real.sqrt (Fintype.card (α i) : ℝ) := prod_nonneg fun _ _ => by positivity
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn, hprod_sq]; exact Real.sqrt_le_sqrt hsq_bound
private theorem prefixInter_consRow_sub {k' : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (T_i T₀_i : BlockMat k' α) (r₁ r₂ : α → Bool) (Q₁ Q₂ R₁ : Finset α) (ySide : BlockMat k' { e : α // e ∈ R₁ })
    (hR1 : ∀ e ∈ R₁, r₁ e = true) (hr12 : ∀ e, r₁ e = true → e ∉ R₁ → r₂ e = true)
    (hOut : ∀ e, r₁ e = true → r₂ e = true → e ∉ Q₁ ∧ e ∉ Q₂)
    (hbf : ∀ e, r₁ e = true → r₂ e = true → e ∉ Q₁ ∧ e ∉ Q₂ → e ∉ tailPrefixInter T₀_i)
    (heqR : ∀ (q : Fin (k' + 1)) e (he : e ∈ R₁), T_i q.castSucc e = ySide q.castSucc ⟨e, he⟩)
    (heqOut : ∀ (q : Fin (k' + 1)) e, e ∉ Q₁ ∧ e ∉ Q₂ → T_i q.castSucc e = T₀_i q.castSucc e) :
    prefixInter (consRow r₁ T_i) = (prefixInter ySide).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext e; simp only [prefixInter, mem_map, Function.Embedding.coeFn_mk, mem_filter, mem_univ, true_and]
  refine ⟨fun hall => ?_, fun ⟨⟨e', heR1⟩, hall, he⟩ p => by
    subst he; refine Fin.cases (hR1 e' heR1) (fun q => by
      dsimp only [consRow]; rw [Fin.castSucc_succ, Fin.cases_succ, heqR q e' heR1]; exact hall q) p⟩
  have hr1e : r₁ e = true := by simpa [consRow] using hall 0
  have ht : ∀ q : Fin (k' + 1), T_i q.castSucc e = true := fun q => by simpa [consRow] using hall q.succ
  by_cases heR1 : e ∈ R₁
  · exact ⟨⟨e, heR1⟩, fun q => by rw [← heqR q e heR1]; exact ht q, rfl⟩
  · exfalso; have hr2e := hr12 e hr1e heR1; have hO := hOut e hr1e hr2e
    exact hbf e hr1e hr2e hO (mem_filter.mpr ⟨mem_univ _, fun q => by
      rw [← heqOut q e hO]; exact ht q⟩)
private theorem mu_parity_step_fixed_ss' (k' : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (hIH : ∀ {ι' : Type} [Fintype ι'] [DecidableEq ι'] {α' : ι' → Type} [∀ j, Fintype (α' j)] [∀ j, DecidableEq (α' j)],
      (∀ j, 0 < Fintype.card (α' j)) → ∀ C' : BlockCyl k' ι' α',
        |∑ y : MultiBlock k' ι' α', muProdProb k' α' y * C'.eval y * prodBlockSgn y| ≤
          ∏ j : ι', ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) / Real.sqrt (Fintype.card (α' j) : ℝ))
    (C : BlockCyl (k' + 1) ι α) (s s' : (i : ι) → α i → Bool) :
    let join (r : (i : ι) → α i → Bool) (T : MultiBlock k' ι α) : MultiBlock (k' + 1) ι α :=
      fun i => consRow (r i) (T i)
    let Ctail (r : (i : ι) → α i → Bool) (T : MultiBlock k' ι α) : ℝ :=
      ∏ p : Fin (k' + 2), if C.coord p.succ (join r T) = true then (1 : ℝ) else 0
    let wCoup (T : MultiBlock k' ι α) : ℝ := ∏ i : ι, coupledProb k' (α i) (T i) (s i) (s' i)
    (∑ T : MultiBlock k' ι α, wCoup T * (Ctail s T * Ctail s' T) *
        (prodBlockSgn (join s T) * prodBlockSgn (join s' T))) ≤
      ∑ T : MultiBlock k' ι α, wCoup T * ∏ i : ι, if sameInter (T i) (s i) (s' i) then (1 : ℝ)
        else ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 /
          Real.sqrt (((diffFinset (s i) (s' i)).card : ℝ) * ((diffFinset (s' i) (s i)).card : ℝ)) := by
  intro join Ctail wCoup; let Q (i : ι) := diffFinset (s i) (s' i); let Q' (i : ι) := diffFinset (s' i) (s i)
  let Zof (T : MultiBlock k' ι α) (i : ι) : Bool := !decide (sameInter (T i) (s i) (s' i))
  let Rof (Z : ι → Bool) (T : MultiBlock k' ι α) : MultiBlock k' ι α := fun i p e =>
    if Z i = true ∧ (e ∈ Q i ∨ e ∈ Q' i) then false else T i p e
  have hpart_ZR (f : MultiBlock k' ι α → ℝ) :
      (∑ T : MultiBlock k' ι α, f T) = ∑ Z : ι → Bool, ∑ R : MultiBlock k' ι α,
        ∑ T ∈ univ.filter (fun T => Zof T = Z ∧ Rof Z T = R), f T := by
    rw [← sum_fiberwise_of_maps_to (g := Zof) (t := univ) (fun _ _ => mem_univ _)]; refine sum_congr rfl fun Z _ => ?_
    rw [← sum_fiberwise_of_maps_to (g := Rof Z) (t := univ) (fun _ _ => mem_univ _)]
    exact sum_congr rfl fun R _ => sum_congr (by ext; simp [mem_filter]) fun _ _ => rfl
  rw [hpart_ZR, hpart_ZR]; refine sum_le_sum fun Z _ => sum_le_sum fun R _ => ?_
  let Fib := univ.filter fun T : MultiBlock k' ι α => Zof T = Z ∧ Rof Z T = R
  by_cases hpos_ex : ∃ T₀ ∈ Fib, 0 < wCoup T₀
  · obtain ⟨T₀, hT₀_mem, hT₀_pos⟩ := hpos_ex
    have hT₀_ZR := (mem_filter.mp hT₀_mem).2
    have hT_valid_of : ∀ T : MultiBlock k' ι α, 0 < wCoup T →
        ∀ i : ι, IsMuValid (consRow (s i) (T i)) ∧ IsMuValid (consRow (s' i) (T i)) := fun T hw i => by
      have hcp : 0 < coupledProb k' (α i) (T i) (s i) (s' i) := by
        by_contra hle; push Not at hle
        exact absurd (prod_eq_zero (mem_univ i) (le_antisymm hle (coupledProb_nonneg ..))) (ne_of_gt hw)
      dsimp only [coupledProb] at hcp; split_ifs at hcp
      · linarith
      · constructor <;> (by_contra hnv; simp [muProb, hnv] at hcp)
    have hT₀_valid := hT_valid_of T₀ hT₀_pos
    have hQ_disj_Q' (i : ι) : Disjoint (Q i) (Q' i) := disjoint_left.mpr fun e h1 h2 => by
      have a1 := (mem_filter.mp h1).2; have a2 := (mem_filter.mp h2).2; rw [a1.1] at a2; cases a2.2
    have hT₀_both_false (i : ι) (hZi : Z i = true) (e : α i) (hO : e ∉ Q i ∧ e ∉ Q' i)
        (hse : s i e = true) : e ∉ tailPrefixInter (T₀ i) := by
      intro het
      have hse' : s' i e = true := Bool.eq_true_of_not_eq_false fun hf => hO.1 (mem_filter.mpr ⟨mem_univ _, hse, hf⟩)
      obtain ⟨v₁, hv₁⟩ := card_eq_one.mp (hT₀_valid i).1; obtain ⟨v₂, hv₂⟩ := card_eq_one.mp (hT₀_valid i).2
      have he1 : e = v₁ := mem_singleton.mp (hv₁ ▸ mem_filter.mpr
        ⟨mem_univ _, fun p => Fin.cases hse (fun q => (mem_filter.mp het).2 q) p⟩)
      have he2 : e = v₂ := mem_singleton.mp (hv₂ ▸ mem_filter.mpr
        ⟨mem_univ _, fun p => Fin.cases hse' (fun q => (mem_filter.mp het).2 q) p⟩)
      have hZf : Zof T₀ i = false := by simp [Zof, sameInter, hv₁, hv₂, ← he1, ← he2]
      rw [hT₀_ZR.1, hZi] at hZf; cases hZf
    have hpre_side (i : ι) (hZi : Z i = true) (t : BlockMat k' (α i))
        (heqO : ∀ (q : Fin (k' + 1)) (e : α i), e ∉ Q i ∧ e ∉ Q' i → t q.castSucc e = T₀ i q.castSucc e) :
        (∀ yQ : BlockMat k' { e : α i // e ∈ Q i },
          (∀ (q : Fin (k' + 1)) (e : { e : α i // e ∈ Q i }), t q.castSucc e.1 = yQ q.castSucc e) →
          prefixInter (consRow (s i) t) = (prefixInter yQ).map ⟨Subtype.val, Subtype.val_injective⟩) ∧
        (∀ yQ' : BlockMat k' { e : α i // e ∈ Q' i },
          (∀ (q : Fin (k' + 1)) (e : { e : α i // e ∈ Q' i }), t q.castSucc e.1 = yQ' q.castSucc e) →
          prefixInter (consRow (s' i) t) = (prefixInter yQ').map ⟨Subtype.val, Subtype.val_injective⟩) :=
      ⟨fun yQ hQ => prefixInter_consRow_sub t (T₀ i) (s i) (s' i) (Q i) (Q' i) (Q i) yQ
        (fun _ h => (mem_filter.mp h).2.1)
        (fun e hse hn => Bool.eq_true_of_not_eq_false fun hf => hn (mem_filter.mpr ⟨mem_univ _, hse, hf⟩))
        (fun e hse hs'e => ⟨fun h => Bool.noConfusion (hs'e.symm.trans (mem_filter.mp h).2.2),
          fun h => Bool.noConfusion (hse.symm.trans (mem_filter.mp h).2.2)⟩)
        (fun e hse _ hO => hT₀_both_false i hZi e hO hse) (fun q e he => hQ q ⟨e, he⟩) heqO,
       fun yQ' hQ' => prefixInter_consRow_sub t (T₀ i) (s' i) (s i) (Q i) (Q' i) (Q' i) yQ'
        (fun _ h => (mem_filter.mp h).2.1)
        (fun e hs'e hn => Bool.eq_true_of_not_eq_false fun hf => hn (mem_filter.mpr ⟨mem_univ _, hs'e, hf⟩))
        (fun e hs'e hse => ⟨fun h => Bool.noConfusion (hs'e.symm.trans (mem_filter.mp h).2.2),
          fun h => Bool.noConfusion (hse.symm.trans (mem_filter.mp h).2.2)⟩)
        (fun e _ hse hO => hT₀_both_false i hZi e hO hse) (fun q e he => hQ' q ⟨e, he⟩) heqO⟩
    have hQQ'_pos (i : ι) (hZi : Z i = true) : 0 < (Q i).card ∧ 0 < (Q' i).card := by
      obtain ⟨v₁, hv₁⟩ := card_eq_one.mp (hT₀_valid i).1; obtain ⟨v₂, hv₂⟩ := card_eq_one.mp (hT₀_valid i).2
      have hne : v₁ ≠ v₂ := fun heq => by
        have hZf : Zof T₀ i = false := by simp [Zof, sameInter, hv₁, hv₂, heq]
        rw [hT₀_ZR.1, hZi] at hZf; cases hZf
      have ⟨hv₁w, hs₁w⟩ := (prefixInter_consRow_eq_singleton_iff (s i) (T₀ i) v₁).mp hv₁
      have ⟨hv₂w, hs₂w⟩ := (prefixInter_consRow_eq_singleton_iff (s' i) (T₀ i) v₂).mp hv₂
      exact ⟨card_pos.mpr ⟨v₁, mem_filter.mpr ⟨mem_univ _,
          by simpa using hs₁w v₁ hv₁w, by simpa [hne] using hs₂w v₁ hv₁w⟩⟩,
        card_pos.mpr ⟨v₂, mem_filter.mpr ⟨mem_univ _,
          by simpa using hs₂w v₂ hv₂w, by simpa [Ne.symm hne] using hs₁w v₂ hv₂w⟩⟩⟩
    let ι' := { i : ι // Z i = true } ⊕ { i : ι // Z i = true }
    let α' : ι' → Type := fun j => match j with
      | Sum.inl i => { e : α i.1 // e ∈ Q i.1 } | Sum.inr i => { e : α i.1 // e ∈ Q' i.1 }
    let _instF : ∀ j : ι', Fintype (α' j) := fun | .inl _ => inferInstance | .inr _ => inferInstance
    let _instD : ∀ j : ι', DecidableEq (α' j) := fun | .inl _ => inferInstance | .inr _ => inferInstance
    have hα' (j : ι') : 0 < Fintype.card (α' j) := by
      cases j with
      | inl i => simpa [α', Fintype.card_coe] using (hQQ'_pos i.1 i.2).1
      | inr i => simpa [α', Fintype.card_coe] using (hQQ'_pos i.1 i.2).2
    let patch (y : MultiBlock k' ι' α') : MultiBlock k' ι α := fun i p e => if hZi : Z i = true then
        if hQ : e ∈ Q i then y (Sum.inl ⟨i, hZi⟩) p ⟨e, hQ⟩
        else if hQ' : e ∈ Q' i then y (Sum.inr ⟨i, hZi⟩) p ⟨e, hQ'⟩ else T₀ i p e
      else T₀ i p e
    have hpre_i (y : MultiBlock k' ι' α') (i : ι) (hZi : Z i = true) :
        prefixInter (consRow (s i) (patch y i)) =
          (prefixInter (y (Sum.inl ⟨i, hZi⟩))).map ⟨Subtype.val, Subtype.val_injective⟩ ∧
        prefixInter (consRow (s' i) (patch y i)) =
          (prefixInter (y (Sum.inr ⟨i, hZi⟩))).map ⟨Subtype.val, Subtype.val_injective⟩ :=
      let hs := hpre_side i hZi (patch y i) (fun _ _ hO => by simp [patch, hZi, hO.1, hO.2])
      ⟨hs.1 _ (fun _ e => by simp [patch, hZi, e.2]),
       hs.2 _ (fun _ e => by simp [patch, hZi, disjoint_right.mp (hQ_disj_Q' i) e.2, e.2])⟩
    have htail_card_const (y : MultiBlock k' ι' α') (hy : ∀ j, IsMuValid (y j)) (i : ι) :
        (tailPrefixInter (patch y i)).card = (tailPrefixInter (T₀ i)).card := by
      by_cases hZi : Z i = true
      · have hpart3 (t : BlockMat k' (α i)) : (tailPrefixInter t).card =
            ((tailPrefixInter t).filter (· ∈ Q i)).card + ((tailPrefixInter t).filter (· ∈ Q' i)).card +
            ((tailPrefixInter t).filter (fun e => e ∉ Q i ∧ e ∉ Q' i)).card := by
          have h1 := card_filter_add_card_filter_not (s := tailPrefixInter t) (p := (· ∈ Q i))
          have h2 := card_filter_add_card_filter_not (s := (tailPrefixInter t).filter (· ∉ Q i)) (p := (· ∈ Q' i))
          have ha : ((tailPrefixInter t).filter (· ∉ Q i)).filter (· ∈ Q' i) =
              (tailPrefixInter t).filter (· ∈ Q' i) := by
            ext e; simp only [mem_filter]; exact ⟨fun ⟨⟨ht, _⟩, h⟩ => ⟨ht, h⟩,
              fun ⟨ht, h⟩ => ⟨⟨ht, disjoint_right.mp (hQ_disj_Q' i) h⟩, h⟩⟩
          have hb : ((tailPrefixInter t).filter (· ∉ Q i)).filter (· ∉ Q' i) =
              (tailPrefixInter t).filter (fun e => e ∉ Q i ∧ e ∉ Q' i) := by
            ext e; simp only [mem_filter]; tauto
          rw [ha, hb] at h2; omega
        have hside_card (t : BlockMat k' (α i)) (r₁ r₂ : (i : ι) → α i → Bool)
            (hbf : ∀ e, r₁ i e = true → e ∉ diffFinset (r₁ i) (r₂ i) →
              e ∉ diffFinset (r₂ i) (r₁ i) → e ∉ tailPrefixInter t) :
            (tailPrefixInter t).filter (· ∈ diffFinset (r₁ i) (r₂ i)) = prefixInter (consRow (r₁ i) t) := by
          ext e; simp only [tailPrefixInter, prefixInter, mem_filter, mem_univ, true_and]
          refine ⟨fun ⟨ht, he⟩ p => Fin.cases (mem_filter.mp he).2.1 (fun q => ht q) p, fun hall => ?_⟩
          have ht : ∀ q : Fin (k' + 1), t q.castSucc e = true := fun q => by simpa [consRow] using hall q.succ
          have hr1 : r₁ i e = true := by simpa [consRow] using hall 0
          refine ⟨ht, ?_⟩; by_contra hnot
          have hnot2 : e ∉ diffFinset (r₂ i) (r₁ i) := fun h => by
            have := (mem_filter.mp h).2.2; rw [hr1] at this; cases this
          exact hbf e hr1 hnot hnot2 (mem_filter.mpr ⟨mem_univ _, ht⟩)
        have hbf_p (e : α i) (hse : s i e = true) (hn1 : e ∉ Q i) (hn2 : e ∉ Q' i) : e ∉ tailPrefixInter (patch y i) :=
          fun ht => hT₀_both_false i hZi e ⟨hn1, hn2⟩ hse
            (mem_filter.mpr ⟨mem_univ _, fun q => by simpa [patch, hZi, hn1, hn2] using (mem_filter.mp ht).2 q⟩)
        have h1a : ((tailPrefixInter (patch y i)).filter (· ∈ Q i)).card = 1 := by
          rw [hside_card _ s s' hbf_p, (hpre_i y i hZi).1, card_map]; exact hy _
        have h2a : ((tailPrefixInter (patch y i)).filter (· ∈ Q' i)).card = 1 := by
          rw [hside_card _ s' s (fun e hs' hnQ' hnQ => hbf_p e (Bool.eq_true_of_not_eq_false fun hf =>
              hnQ' (mem_filter.mpr ⟨mem_univ _, hs', hf⟩)) hnQ hnQ'), (hpre_i y i hZi).2, card_map]
          exact hy _
        have h1b : ((tailPrefixInter (T₀ i)).filter (· ∈ Q i)).card = 1 := by
          rw [hside_card _ s s' (fun e hse hnQ hnQ' => hT₀_both_false i hZi e ⟨hnQ, hnQ'⟩ hse)]; exact (hT₀_valid i).1
        have h2b : ((tailPrefixInter (T₀ i)).filter (· ∈ Q' i)).card = 1 := by
          rw [hside_card _ s' s (fun e hs' hnQ' hnQ => hT₀_both_false i hZi e ⟨hnQ, hnQ'⟩
            (Bool.eq_true_of_not_eq_false fun hf => hnQ' (mem_filter.mpr ⟨mem_univ _, hs', hf⟩)))]
          exact (hT₀_valid i).2
        have h3 : (tailPrefixInter (patch y i)).filter (fun e => e ∉ Q i ∧ e ∉ Q' i) =
            (tailPrefixInter (T₀ i)).filter (fun e => e ∉ Q i ∧ e ∉ Q' i) := by
          ext e; simp only [tailPrefixInter, mem_filter, mem_univ, true_and]
          constructor <;> (rintro ⟨ht, h1, h2⟩; exact ⟨fun p => by simpa [patch, hZi, h1, h2] using ht p, h1, h2⟩)
        rw [hpart3 (patch y i), hpart3 (T₀ i), h1a, h1b, h2a, h2b, h3]
      · rw [show patch y i = T₀ i by funext p e; simp [patch, hZi]]
    have hpatch_props (y : MultiBlock k' ι' α') (hy : ∀ j, IsMuValid (y j)) :
        patch y ∈ Fib ∧ wCoup (patch y) = wCoup T₀ ∧
          prodBlockSgn (join s (patch y)) * prodBlockSgn (join s' (patch y)) = prodBlockSgn y := by
      have hval_patch (i : ι) : IsMuValid (consRow (s i) (patch y i)) ∧ IsMuValid (consRow (s' i) (patch y i)) := by
        by_cases hZi : Z i = true
        · have ⟨h1, h2⟩ := hpre_i y i hZi
          exact ⟨by rw [IsMuValid, h1, card_map]; exact hy _, by rw [IsMuValid, h2, card_map]; exact hy _⟩
        · rw [show patch y i = T₀ i by funext p e; simp [patch, hZi]]; exact hT₀_valid i
      have hZ_eq : Zof (patch y) = Z := funext fun i => by
        by_cases hZi : Z i = true
        · rw [hZi]; dsimp only [Zof]
          have hnsm : ¬ sameInter (patch y i) (s i) (s' i) := fun hsm => by
            have ⟨h1, h2⟩ := hpre_i y i hZi; obtain ⟨v, hv⟩ := card_eq_one.mp (hy (Sum.inl ⟨i, hZi⟩))
            have hmem : v.1 ∈ prefixInter (consRow (s i) (patch y i)) := by rw [h1, hv]; simp
            rw [hsm, h2] at hmem; simp only [mem_map, Function.Embedding.coeFn_mk] at hmem
            obtain ⟨v', _, heq⟩ := hmem; exact disjoint_left.mp (hQ_disj_Q' i) v.2 (heq ▸ v'.2)
          simp [hnsm]
        · have hZf := Bool.eq_false_iff.mpr hZi; have hT0f : Zof T₀ i = false := by rw [hT₀_ZR.1, hZf]
          rw [hZf]; dsimp only [Zof] at hT0f ⊢; rwa [show patch y i = T₀ i by funext p e; simp [patch, hZi]]
      have hR_eq : Rof Z (patch y) = R := by
        rw [← hT₀_ZR.2]; funext i p e; dsimp only [Rof]; by_cases hZi : Z i = true
        · by_cases hmem : e ∈ Q i ∨ e ∈ Q' i
          · simp [hZi, hmem]
          · push Not at hmem; simp [hZi, hmem.1, hmem.2, patch]
        · simp [hZi, patch]
      have hwCoup_eq : wCoup (patch y) = wCoup T₀ := prod_congr rfl fun i _ => by
        dsimp only [coupledProb]; rw [muTailProb_eq, muTailProb_eq, htail_card_const y hy i, ← muTailProb_eq]
        split_ifs <;> [rfl; simp [muProb, (hval_patch i).1, (hval_patch i).2, (hT₀_valid i).1, (hT₀_valid i).2]]
      have hsgn_eq : prodBlockSgn (join s (patch y)) * prodBlockSgn (join s' (patch y)) = prodBlockSgn y := by
        dsimp only [prodBlockSgn]
        rw [← prod_mul_distrib, Fintype.prod_sum_type, ← prod_mul_distrib,
          ← prod_filter_mul_prod_filter_not univ (fun i : ι => Z i = true),
          show (∏ i ∈ univ.filter (fun i : ι => ¬ Z i = true),
            blockSgn (join s (patch y) i) * blockSgn (join s' (patch y) i)) = 1 from
          prod_eq_one fun i hi => by
            have hZi := (mem_filter.mp hi).2
            have heq : patch y i = T₀ i := by funext p e; simp [patch, hZi]
            have hsm : sameInter (T₀ i) (s i) (s' i) := by
              have hZf : Zof T₀ i = false := by rw [hT₀_ZR.1]; exact Bool.eq_false_iff.mpr hZi
              simpa [Zof] using hZf
            obtain ⟨v, hv⟩ := card_eq_one.mp (hT₀_valid i).1
            simp only [join, heq, blockSgn, blockDisj_eq_last_of_prefixInter hv,
              blockDisj_eq_last_of_prefixInter (hsm.symm.trans hv),
              show ∀ r, consRow r (T₀ i) (Fin.last (k' + 2)) v = T₀ i (Fin.last (k' + 1)) v from fun _ => rfl]
            cases T₀ i (Fin.last (k' + 1)) v <;> norm_num [rSgn, SherstovApproxDegreeDualCore.sgn], mul_one]
        refine prod_bij (fun i hi => ⟨i, (mem_filter.mp hi).2⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun i _ => ⟨i.1, mem_filter.mpr ⟨mem_univ _, i.2⟩, rfl⟩) fun i hi => ?_
        have hZi := (mem_filter.mp hi).2; have ⟨h1, h2⟩ := hpre_i y i hZi
        obtain ⟨v₁, hv₁⟩ := card_eq_one.mp (hy (Sum.inl ⟨i, hZi⟩))
        obtain ⟨v₂, hv₂⟩ := card_eq_one.mp (hy (Sum.inr ⟨i, hZi⟩))
        have hp1 : prefixInter (consRow (s i) (patch y i)) = {v₁.1} := by rw [h1, hv₁]; simp
        have hp2 : prefixInter (consRow (s' i) (patch y i)) = {v₂.1} := by rw [h2, hv₂]; simp
        simp only [join, blockSgn, blockDisj_eq_last_of_prefixInter hp1, blockDisj_eq_last_of_prefixInter hp2,
            blockDisj_eq_last_of_prefixInter hv₁, blockDisj_eq_last_of_prefixInter hv₂]
        rw [show consRow (s i) (patch y i) (Fin.last (k' + 2)) v₁.1 = y (Sum.inl ⟨i, hZi⟩) (Fin.last (k' + 1)) v₁ by
              change patch y i (Fin.last (k' + 1)) v₁.1 = _; simp [patch, hZi, v₁.2],
            show consRow (s' i) (patch y i) (Fin.last (k' + 2)) v₂.1 = y (Sum.inr ⟨i, hZi⟩) (Fin.last (k' + 1)) v₂ by
              change patch y i (Fin.last (k' + 1)) v₂.1 = _
              simp [patch, hZi, disjoint_right.mp (hQ_disj_Q' i) v₂.2, v₂.2]]
      exact ⟨mem_filter.mpr ⟨mem_univ _, hZ_eq, hR_eq⟩, hwCoup_eq, hsgn_eq⟩
    let C' : BlockCyl k' ι' α' :=
      { coord := fun p y => C.coord p.succ (join s (patch y)) && C.coord p.succ (join s' (patch y))
        indep := fun p y₁ y₂ hy => by
          have hc (r : (i : ι) → α i → Bool) :
              C.coord p.succ (join r (patch y₁)) = C.coord p.succ (join r (patch y₂)) :=
            C.indep p.succ _ _ fun i q hq => Fin.cases (fun _ => rfl) (fun q' hq' => by
              have hq'' : q' ≠ p := fun heq => hq' (congrArg Fin.succ heq)
              funext e; dsimp only [join, consRow, patch]; split_ifs with hZi hQ hQ'
              · exact congrFun (hy (Sum.inl ⟨i, hZi⟩) q' hq'') ⟨e, hQ⟩
              · exact congrFun (hy (Sum.inr ⟨i, hZi⟩) q' hq'') ⟨e, hQ'⟩
              · rfl
              · rfl) q hq
          rw [hc s, hc s'] }
    have hC'_eval (y : MultiBlock k' ι' α') : C'.eval y = Ctail s (patch y) * Ctail s' (patch y) := by
      dsimp only [BlockCyl.eval, C', Ctail]; rw [← prod_mul_distrib]
      exact prod_congr rfl fun p _ => by
        by_cases h1 : C.coord p.succ (join s (patch y)) = true <;>
          by_cases h2 : C.coord p.succ (join s' (patch y)) = true <;> simp [h1, h2]
    let FibPos := Fib.filter fun T => 0 < wCoup T
    let ValidY := univ.filter fun y : MultiBlock k' ι' α' => ∀ j, IsMuValid (y j)
    have hbij_sum (F : MultiBlock k' ι α → ℝ) : (∑ T ∈ FibPos, F T) = ∑ y ∈ ValidY, F (patch y) := by
      symm
      refine sum_bij (fun y _ => patch y)
        (fun y hy => let ⟨hm, hw, _⟩ := hpatch_props y (mem_filter.mp hy).2
          mem_filter.mpr ⟨hm, by rw [hw]; exact hT₀_pos⟩)
        (fun y₁ _ y₂ _ heq => by
          funext j p e; cases j with
          | inl i => simpa [patch, i.2, e.2] using congrFun (congrFun (congrFun heq i.1) p) e.1
          | inr i => simpa [patch, i.2, disjoint_right.mp (hQ_disj_Q' i.1) e.2, e.2] using
              congrFun (congrFun (congrFun heq i.1) p) e.1)
        (fun T hT => ?_) (fun _ _ => rfl)
      have hTm := mem_filter.mp hT; have hTZR := (mem_filter.mp hTm.1).2
      let y : MultiBlock k' ι' α' := fun j p e => match j with | Sum.inl i => T i.1 p e.1 | Sum.inr i => T i.1 p e.1
      have hR_eq' (i : ι) (p : Fin (k' + 2)) (e : α i) : Rof Z T i p e = Rof Z T₀ i p e :=
        congrFun (congrFun (congrFun (hTZR.2.trans hT₀_ZR.2.symm) i) p) e
      have hT_eq : patch y = T := funext fun i => funext fun p => funext fun e => by
        dsimp only [patch]; by_cases hZi : Z i = true
        · by_cases heQ : e ∈ Q i
          · simp [hZi, heQ, y]
          · by_cases heQ' : e ∈ Q' i
            · simp [hZi, heQ, heQ', y]
            · simp only [hZi, heQ, heQ', ↓reduceDIte]
              have hR := hR_eq' i p e; dsimp only [Rof] at hR
              simp only [hZi, heQ, heQ', or_self, and_false, ↓reduceIte] at hR; exact hR.symm
        · have hR := hR_eq' i p e; dsimp only [Rof] at hR
          rw [ite_f (fun h => hZi h.1), ite_f (fun h => hZi h.1)] at hR; simpa [hZi] using hR.symm
      have hT_valid := hT_valid_of T hTm.2
      have heqOut (i : { i : ι // Z i = true }) (q : Fin (k' + 1)) e (hO : e ∉ Q i.1 ∧ e ∉ Q' i.1) :
          T i.1 q.castSucc e = T₀ i.1 q.castSucc e := by
        have hR := hR_eq' i.1 q.castSucc e; dsimp only [Rof] at hR
        simp only [i.2, hO.1, hO.2, or_self, and_false, ↓reduceIte] at hR; exact hR
      refine ⟨y, mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩, hT_eq⟩
      cases j with
      | inl i =>
          rw [IsMuValid, ← card_map ⟨Subtype.val, Subtype.val_injective⟩,
            ← (hpre_side i.1 i.2 (T i.1) (heqOut i)).1 (y (Sum.inl i)) (fun _ _ => rfl)]
          exact (hT_valid i.1).1
      | inr i =>
          rw [IsMuValid, ← card_map ⟨Subtype.val, Subtype.val_injective⟩,
            ← (hpre_side i.1 i.2 (T i.1) (heqOut i)).2 (y (Sum.inr i)) (fun _ _ => rfl)]
          exact (hT_valid i.1).2
    have hFib_restrict (G : MultiBlock k' ι α → ℝ) : (∑ T ∈ Fib, wCoup T * G T) = ∑ T ∈ FibPos, wCoup T * G T := by
      symm; refine sum_subset (filter_subset _ _) fun T hTF hnot => ?_
      have hle : wCoup T ≤ 0 := by by_contra hlt; push Not at hlt; exact hnot (mem_filter.mpr ⟨hTF, hlt⟩)
      rw [le_antisymm hle (prod_nonneg fun _ _ => coupledProb_nonneg ..), zero_mul]
    have hcardY_nat : ValidY.card = ∏ j : ι', (muSupp k' (α' j)).card := by
      rw [show ValidY = Fintype.piFinset (fun j : ι' => muSupp k' (α' j)) by
          ext y; simp [ValidY, muSupp, Fintype.mem_piFinset],
        Fintype.card_piFinset]
    have hcardY : (ValidY.card : ℝ) = ∏ j : ι', ((muSupp k' (α' j)).card : ℝ) := by exact_mod_cast hcardY_nat
    have hYpos : (ValidY.card : ℝ) ≠ 0 := by
      rw [hcardY_nat]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.prod_pos fun j _ => card_muSupp_pos k' (hα' j)))
    have hLHS_eq : (∑ T ∈ Fib, wCoup T * (Ctail s T * Ctail s' T) *
          (prodBlockSgn (join s T) * prodBlockSgn (join s' T))) =
        wCoup T₀ * (ValidY.card : ℝ) * ∑ y : MultiBlock k' ι' α', muProdProb k' α' y * C'.eval y * prodBlockSgn y := by
      rw [sum_congr rfl (fun T _ => by ring : ∀ T ∈ Fib,
          wCoup T * (Ctail s T * Ctail s' T) * (prodBlockSgn (join s T) * prodBlockSgn (join s' T)) =
          wCoup T * ((Ctail s T * Ctail s' T) * (prodBlockSgn (join s T) * prodBlockSgn (join s' T)))),
        hFib_restrict, hbij_sum]
      have hY_sum : (∑ y : MultiBlock k' ι' α', muProdProb k' α' y * C'.eval y * prodBlockSgn y) =
          (ValidY.card : ℝ)⁻¹ * ∑ y ∈ ValidY, C'.eval y * prodBlockSgn y := by
        rw [← sum_subset (subset_univ ValidY)]
        · rw [mul_sum]; refine sum_congr rfl fun y hy => ?_
          have hy' := (mem_filter.mp hy).2
          rw [show muProdProb k' α' y = (ValidY.card : ℝ)⁻¹ by
            rw [hcardY, ← Finset.prod_inv_distrib]; exact prod_congr rfl fun j _ => by simp [muProb, hy' j]]; ring
        · intro y _ hny; simp only [ValidY, mem_filter, mem_univ, true_and, not_forall] at hny
          obtain ⟨j, hj⟩ := hny; dsimp only [muProdProb]
          rw [prod_eq_zero (mem_univ j) (by dsimp only [muProb]; rw [ite_f hj]), zero_mul, zero_mul]
      rw [hY_sum, ← mul_assoc, mul_assoc (wCoup T₀), mul_inv_cancel₀ hYpos, mul_one, mul_sum]
      refine sum_congr rfl fun y hy => ?_
      have ⟨_, hw, hsgn⟩ := hpatch_props y (mem_filter.mp hy).2; rw [hw, hsgn, hC'_eval]
    have hRHS_eq : (∑ T ∈ Fib, wCoup T * ∏ i : ι, if sameInter (T i) (s i) (s' i) then (1 : ℝ)
          else ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 / Real.sqrt (((Q i).card : ℝ) * ((Q' i).card : ℝ))) =
        wCoup T₀ * (ValidY.card : ℝ) * ∏ j, ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) / Real.sqrt (Fintype.card (α' j) : ℝ) := by
      rw [hFib_restrict, hbij_sum]
      have hprod_eq : (∏ i : ι, if Z i = false then (1 : ℝ) else ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 /
            Real.sqrt (((Q i).card : ℝ) * ((Q' i).card : ℝ))) =
          ∏ j : ι', ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) / Real.sqrt (Fintype.card (α' j) : ℝ) := by
        rw [Fintype.prod_sum_type, ← prod_mul_distrib,
          ← prod_filter_mul_prod_filter_not univ (fun i : ι => Z i = true),
          show (∏ i ∈ univ.filter (fun i : ι => ¬ Z i = true), if Z i = false then (1 : ℝ) else _) = 1 from
            prod_eq_one fun i hi => by rw [ite_t (Bool.eq_false_iff.mpr (mem_filter.mp hi).2)], mul_one]
        refine prod_bij (fun i hi => ⟨i, (mem_filter.mp hi).2⟩) (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h) (fun i _ => ⟨i.1, mem_filter.mpr ⟨mem_univ _, i.2⟩, rfl⟩)
          fun i hi => by
            rw [ite_f (by simp [(mem_filter.mp hi).2])]; dsimp only [α']
            rw [Fintype.card_coe, Fintype.card_coe, Real.sqrt_mul (Nat.cast_nonneg _)]; ring
      have hterm (y : MultiBlock k' ι' α') (hy : y ∈ ValidY) :
          wCoup (patch y) * (∏ i : ι, if sameInter (patch y i) (s i) (s' i) then (1 : ℝ)
            else ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 / Real.sqrt (((Q i).card : ℝ) * ((Q' i).card : ℝ))) =
          wCoup T₀ * ∏ j : ι', ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) / Real.sqrt (Fintype.card (α' j) : ℝ) := by
        have ⟨hm, hw, _⟩ := hpatch_props y (mem_filter.mp hy).2
        rw [hw, ← hprod_eq]; congr 1; refine prod_congr rfl fun i _ => ?_
        have hiff : sameInter (patch y i) (s i) (s' i) ↔ Z i = false := by
          have := congrFun (mem_filter.mp hm).2.1 i
          dsimp only [Zof] at this; rw [← this]; simp only [Bool.not_eq_false', decide_eq_true_eq]
        by_cases hsm : sameInter (patch y i) (s i) (s' i) <;> [rw [ite_t hsm, ite_t (hiff.mp hsm)];
          rw [ite_f hsm, ite_f (fun h => hsm (hiff.mpr h))]]
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]; ring
    rw [hLHS_eq, hRHS_eq]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hIH hα' C'))
      (mul_nonneg (le_of_lt hT₀_pos) (Nat.cast_nonneg _))
  · push Not at hpos_ex
    have h0 (T : MultiBlock k' ι α) (hT : T ∈ Fib) : wCoup T = 0 :=
      le_antisymm (hpos_ex T hT) (prod_nonneg fun _ _ => coupledProb_nonneg ..)
    rw [sum_eq_zero (fun T hT => by rw [h0 T hT, zero_mul, zero_mul]),
      sum_eq_zero (fun T hT => by rw [h0 T hT, zero_mul])]
private theorem mu_parity_step_symm (k' : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (hα : ∀ i, 0 < Fintype.card (α i)) :
    (∑ s : (i : ι) → α i → Bool, ∑ s' : (i : ι) → α i → Bool, ∑ T : MultiBlock k' ι α,
    (∏ i : ι, coupledProb k' (α i) (T i) (s i) (s' i)) * ∏ i : ι, if sameInter (T i) (s i) (s' i) then (1 : ℝ)
    else ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 *
    (((diffFinset (s i) (s' i)).card : ℝ)⁻¹ + ((diffFinset (s' i) (s i)).card : ℝ)⁻¹) / 2) ≤
    ∏ i : ι, ((2 ^ (k' + 2) - 1 : ℕ) : ℝ) ^ 2 / (Fintype.card (α i) : ℝ) := by
  let S0 := (i : ι) → α i → Bool; let Tail := MultiBlock k' ι α
  let Triple (i : ι) := BlockMat k' (α i) × (α i → Bool) × (α i → Bool)
  let eAssoc : ((i : ι) → Triple i) ≃ ((S0 × S0) × Tail) :=
    { toFun := fun f => ((fun i => (f i).2.1, fun i => (f i).2.2), fun i => (f i).1)
      invFun := fun p i => (p.2 i, p.1.1 i, p.1.2 i), left_inv := fun _ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hfactor : (∑ s : (i : ι) → α i → Bool, ∑ s' : (i : ι) → α i → Bool, ∑ T : MultiBlock k' ι α,
        (∏ i : ι, coupledProb k' (α i) (T i) (s i) (s' i)) * ∏ i : ι, if sameInter (T i) (s i) (s' i) then (1 : ℝ)
          else ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 *
            (((diffFinset (s i) (s' i)).card : ℝ)⁻¹ + ((diffFinset (s' i) (s i)).card : ℝ)⁻¹) / 2) =
      ∏ i : ι, ∑ t : BlockMat k' (α i), ∑ s₁ : α i → Bool, ∑ s₁' : α i → Bool,
        coupledProb k' (α i) t s₁ s₁' * (if sameInter t s₁ s₁' then (1 : ℝ) else ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 *
          (((diffFinset s₁ s₁').card : ℝ)⁻¹ + ((diffFinset s₁' s₁).card : ℝ)⁻¹) / 2) := by
    trans (∑ f : (i : ι) → Triple i, ∏ i : ι, coupledProb k' (α i) (f i).1 (f i).2.1 (f i).2.2 *
        (if sameInter (f i).1 (f i).2.1 (f i).2.2 then (1 : ℝ) else ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 *
          (((diffFinset (f i).2.1 (f i).2.2).card : ℝ)⁻¹ + ((diffFinset (f i).2.2 (f i).2.1).card : ℝ)⁻¹) / 2))
    · rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_equiv eAssoc _ _ (fun _ => rfl)]
      exact sum_congr rfl fun _ _ => by dsimp only [eAssoc, Equiv.coe_fn_mk]; rw [← prod_mul_distrib]
    · rw [← Fintype.prod_sum (fun (i : ι) (p : Triple i) =>
          coupledProb k' (α i) p.1 p.2.1 p.2.2 * (if sameInter p.1 p.2.1 p.2.2 then (1 : ℝ) else
            ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 *
              (((diffFinset p.2.1 p.2.2).card : ℝ)⁻¹ + ((diffFinset p.2.2 p.2.1).card : ℝ)⁻¹) / 2))]
      refine prod_congr rfl fun i _ => ?_; dsimp only [Triple]
      rw [Fintype.sum_prod_type]; exact sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [hfactor]
  refine prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (coupledProb_nonneg ..) (by split_ifs <;> positivity)) fun i _ => ?_
  have hsymm : (∑ t : BlockMat k' (α i), ∑ s₁ : α i → Bool, ∑ s₁' : α i → Bool,
        coupledProb k' (α i) t s₁ s₁' * (if sameInter t s₁ s₁' then (1 : ℝ) else ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 *
          (((diffFinset s₁ s₁').card : ℝ)⁻¹ + ((diffFinset s₁' s₁).card : ℝ)⁻¹) / 2)) =
      ∑ t : BlockMat k' (α i), ∑ s₁ : α i → Bool, ∑ s₁' : α i → Bool,
      coupledProb k' (α i) t s₁ s₁' * (if sameInter t s₁ s₁' then (1 : ℝ)
        else ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 / ((diffFinset s₁ s₁').card : ℝ)) := by
    refine sum_congr rfl fun t _ => ?_
    let A : ℝ := ∑ s₁ : α i → Bool, ∑ s₁' : α i → Bool, coupledProb k' (α i) t s₁ s₁' *
      (if sameInter t s₁ s₁' then (1 : ℝ) else ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 / ((diffFinset s₁ s₁').card : ℝ))
    let B : ℝ := ∑ s₁ : α i → Bool, ∑ s₁' : α i → Bool, coupledProb k' (α i) t s₁ s₁' *
      (if sameInter t s₁ s₁' then (1 : ℝ) else ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 / ((diffFinset s₁' s₁).card : ℝ))
    have hBA : B = A := by
      dsimp only [A, B]; rw [sum_comm]; refine sum_congr rfl fun s₁ _ => sum_congr rfl fun s₁' _ => ?_
      rw [show coupledProb k' (α i) t s₁' s₁ = coupledProb k' (α i) t s₁ s₁' by
        dsimp only [coupledProb]; split_ifs <;> ring]
      by_cases h : sameInter t s₁ s₁'
      · have hsym : sameInter t s₁' s₁ := h.symm
        rw [ite_t hsym, ite_t h]
      · have hnsym : ¬ sameInter t s₁' s₁ := fun hs => h hs.symm
        rw [ite_f hnsym, ite_f h]
    have havg : (∑ s₁ : α i → Bool, ∑ s₁' : α i → Bool, coupledProb k' (α i) t s₁ s₁' *
        (if sameInter t s₁ s₁' then (1 : ℝ) else ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) ^ 2 *
          (((diffFinset s₁ s₁').card : ℝ)⁻¹ + ((diffFinset s₁' s₁).card : ℝ)⁻¹) / 2)) = (A + B) / 2 := by
      dsimp only [A, B]; rw [← sum_add_distrib, sum_div]; refine sum_congr rfl fun _ _ => ?_
      rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [havg, hBA]; ring
  rw [hsymm]; exact coupled_single_block_step_le k' (hα i)
/-- **Sherstov '16 `k`-Party `μ`-Parity Discrepancy Theorem (`mu_parity_discrepancy`):**
For every `k' : ℕ` (`k' + 2` parties), finite block index set `ι`, nonempty block domains `α i`,
and cylinder intersection `C : BlockCyl k' ι α`:
`|E_{x ~ μ^ι}[C(x) · ∏ᵢ blockSgn(xᵢ)]| ≤ ∏ᵢ (2^(k' + 1) - 1) / √|α i|`. -/
theorem mu_parity_discrepancy : ∀ (k' : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (_hα : ∀ i, 0 < Fintype.card (α i)) (C : BlockCyl k' ι α),
    |∑ x : MultiBlock k' ι α, muProdProb k' α x * C.eval x * prodBlockSgn x| ≤
      ∏ i : ι, ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) / Real.sqrt (Fintype.card (α i) : ℝ)
  | 0, _, _, _, _, _, _, hα, C => by simpa using mu_parity_discrepancy_two_party hα C
  | k' + 1, ι, _, _, α, _, _, hα, C => by
      let S0 := (i : ι) → α i → Bool; let Tail := MultiBlock k' ι α
      let join (s : S0) (T : Tail) : MultiBlock (k' + 1) ι α := fun i => consRow (s i) (T i)
      let eSplit : MultiBlock (k' + 1) ι α ≃ S0 × Tail :=
        { toFun := fun x => (fun i => x i 0, fun i => tailRows (x i)), invFun := fun p => join p.1 p.2
          left_inv := fun x => by funext i p e; exact Fin.cases rfl (fun _ => rfl) p
          right_inv := fun ⟨_, _⟩ => rfl }
      let C0 (T : Tail) : ℝ := if C.coord 0 (join (fun _ _ => false) T) = true then 1 else 0
      let Ctail (s : S0) (T : Tail) : ℝ := ∏ p : Fin (k' + 2), if C.coord p.succ (join s T) = true then (1 : ℝ) else 0
      have hC_split (s : S0) (T : Tail) : C.eval (join s T) = C0 T * Ctail s T := by
        dsimp only [BlockCyl.eval, C0, Ctail]; rw [Fin.prod_univ_succ]; congr 1
        have h0 : C.coord 0 (join s T) = C.coord 0 (join (fun _ _ => false) T) :=
          C.indep 0 _ _ fun i q hq => Fin.cases (fun h => absurd rfl h) (fun _ _ => rfl) q hq
        rw [h0]
      let wTail (T : Tail) : ℝ := ∏ i : ι, muTailProb k' (α i) (T i)
      let wCoup (T : Tail) (s s' : S0) : ℝ := ∏ i : ι, coupledProb k' (α i) (T i) (s i) (s' i)
      have hwTail_nn (T : Tail) : 0 ≤ wTail T := prod_nonneg fun i _ => muTailProb_nonneg ..
      have hwTail_sum : (∑ T : Tail, wTail T) = 1 := by
        dsimp only [wTail]; rw [← Fintype.prod_sum]; refine prod_eq_one fun i _ => ?_; dsimp only [muTailProb]
        rw [sum_comm, ← Fintype.sum_prod_type', ← Fintype.sum_equiv (blockMatSplitEquiv k' (α i)) _ _ (fun _ => rfl)]
        have hinv : ∀ x : BlockMat (k' + 1) (α i),
            consRow ((blockMatSplitEquiv k' (α i)) x).1 ((blockMatSplitEquiv k' (α i)) x).2 = x :=
          (blockMatSplitEquiv k' (α i)).left_inv
        simp_rw [hinv]; exact sum_muProb_eq_one (k' + 1) (hα i)
      let gT (T : Tail) : ℝ := if wTail T = 0 then 0 else (wTail T)⁻¹ *
        ∑ s : S0, muProdProb (k' + 1) α (join s T) * Ctail s T * prodBlockSgn (join s T)
      have hrew : (∑ x : MultiBlock (k' + 1) ι α, muProdProb (k' + 1) α x * C.eval x * prodBlockSgn x) =
          ∑ T : Tail, wTail T * (C0 T * gT T) := by
        rw [Fintype.sum_equiv eSplit _ (fun p => muProdProb (k' + 1) α (join p.1 p.2) * C.eval (join p.1 p.2) *
            prodBlockSgn (join p.1 p.2)) (fun x => by
            have h := eSplit.left_inv x; dsimp only [eSplit, Equiv.coe_fn_mk] at h ⊢; rw [h]),
          Fintype.sum_prod_type, sum_comm]
        refine sum_congr rfl fun T _ => ?_
        by_cases h0 : wTail T = 0
        · rw [h0, zero_mul]; refine sum_eq_zero fun s _ => ?_
          obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
          have hsi : muProb (k' + 1) (α i) (consRow (s i) (T i)) = 0 := by
            have hle : muProb (k' + 1) (α i) (consRow (s i) (T i)) ≤ muTailProb k' (α i) (T i) :=
              single_le_sum (f := fun r => muProb (k' + 1) (α i) (consRow r (T i)))
                (fun r _ => muProb_nonneg ..) (mem_univ (s i))
            linarith [muProb_nonneg (k' + 1) (α i) (consRow (s i) (T i))]
          dsimp only [muProdProb, join]; rw [prod_eq_zero (mem_univ i) hsi, zero_mul, zero_mul]
        · dsimp only [gT]; rw [ite_f h0]
          have h1 : wTail T * (C0 T * ((wTail T)⁻¹ * ∑ s : S0,
                muProdProb (k' + 1) α (join s T) * Ctail s T * prodBlockSgn (join s T))) =
              ∑ s : S0, muProdProb (k' + 1) α (join s T) * (C0 T * Ctail s T) * prodBlockSgn (join s T) := by
            rw [← mul_assoc, mul_comm (wTail T) (C0 T), mul_assoc (C0 T),
              ← mul_assoc (wTail T), mul_inv_cancel₀ h0, one_mul, mul_sum]
            exact sum_congr rfl fun _ _ => by ring
          rw [h1]; exact sum_congr rfl fun _ _ => by rw [hC_split]
      have hcs_step : (∑ x : MultiBlock (k' + 1) ι α, muProdProb (k' + 1) α x * C.eval x * prodBlockSgn x) ^ 2 ≤
          ∑ s : S0, ∑ s' : S0, ∑ T : Tail,
            wCoup T s s' * (Ctail s T * Ctail s' T) * (prodBlockSgn (join s T) * prodBlockSgn (join s' T)) := by
        rw [hrew]; have h1 := sq_weighted_sum_le (w := wTail) (f := fun T => C0 T * gT T) hwTail_nn
        rw [hwTail_sum, one_mul] at h1; refine h1.trans ?_
        have hC0_sq (T : Tail) : (C0 T * gT T) ^ 2 ≤ (gT T) ^ 2 := by
          rw [mul_pow]
          have hc : (C0 T) ^ 2 ≤ 1 := by dsimp only [C0]; split_ifs <;> norm_num
          nlinarith [sq_nonneg (gT T)]
        have h2 : (∑ T : Tail, wTail T * (C0 T * gT T) ^ 2) ≤ ∑ T : Tail, wTail T * (gT T) ^ 2 :=
          sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (hC0_sq T) (hwTail_nn T)
        refine h2.trans (le_of_eq ?_)
        have hT_exp (T : Tail) : wTail T * (gT T) ^ 2 = ∑ s : S0, ∑ s' : S0,
            wCoup T s s' * (Ctail s T * Ctail s' T) * (prodBlockSgn (join s T) * prodBlockSgn (join s' T)) := by
          by_cases h0 : wTail T = 0
          · rw [h0, zero_mul]; symm; obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
            exact sum_eq_zero fun s _ => sum_eq_zero fun s' _ => by
              dsimp only [wCoup]; rw [prod_eq_zero (mem_univ i) (by simp [coupledProb, hi]), zero_mul, zero_mul]
          · dsimp only [gT]
            rw [ite_f h0, mul_pow, ← mul_assoc, show wTail T * ((wTail T)⁻¹) ^ 2 = (wTail T)⁻¹ by field_simp [h0],
              sq, sum_mul, mul_sum]
            refine sum_congr rfl fun s _ => ?_; rw [mul_sum, mul_sum]; refine sum_congr rfl fun s' _ => ?_
            have hcp : wCoup T s s' =
                (wTail T)⁻¹ * (muProdProb (k' + 1) α (join s T) * muProdProb (k' + 1) α (join s' T)) := by
              have hne (i : ι) : muTailProb k' (α i) (T i) ≠ 0 := fun hi => h0 (prod_eq_zero (mem_univ i) hi)
              dsimp only [wCoup, wTail, muProdProb, join]
              rw [← Finset.prod_inv_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
              exact prod_congr rfl fun i _ => by simp only [coupledProb, ite_f (hne i)]; ring
            rw [hcp]; ring
        simp_rw [hT_exp]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
      have hsq_final : (∑ x : MultiBlock (k' + 1) ι α, muProdProb (k' + 1) α x * C.eval x * prodBlockSgn x) ^ 2 ≤
          ∏ i : ι, ((2 ^ (k' + 2) - 1 : ℕ) : ℝ) ^ 2 / (Fintype.card (α i) : ℝ) := by
        refine (hcs_step.trans (sum_le_sum fun s _ => sum_le_sum fun s' _ =>
          mu_parity_step_fixed_ss' k' (fun h => mu_parity_discrepancy k' h) C s s')).trans ?_
        refine (sum_le_sum fun s _ => sum_le_sum fun s' _ => sum_le_sum fun T _ => ?_).trans
          (mu_parity_step_symm k' hα)
        by_cases h0 : wCoup T s s' = 0
        · dsimp only [wCoup] at h0 ⊢; rw [h0, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => by split_ifs <;> positivity) fun i _ => ?_)
            (prod_nonneg fun _ _ => coupledProb_nonneg ..)
          split_ifs with hsm
          · exact le_rfl
          · have hcp_ne : coupledProb k' (α i) (T i) (s i) (s' i) ≠ 0 := fun h => h0 (prod_eq_zero (mem_univ i) h)
            have hval1 : IsMuValid (consRow (s i) (T i)) := by
              by_contra h; dsimp only [coupledProb] at hcp_ne; split_ifs at hcp_ne <;> simp [muProb, h] at hcp_ne
            have hval2 : IsMuValid (consRow (s' i) (T i)) := by
              by_contra h; dsimp only [coupledProb] at hcp_ne; split_ifs at hcp_ne <;> simp [muProb, h] at hcp_ne
            obtain ⟨v₁, hv₁⟩ := card_eq_one.mp hval1; obtain ⟨v₂, hv₂⟩ := card_eq_one.mp hval2
            have hne : v₁ ≠ v₂ := fun heq => hsm (by rw [sameInter, hv₁, hv₂, heq])
            have ⟨hv₁w, hs₁w⟩ := (prefixInter_consRow_eq_singleton_iff (s i) (T i) v₁).mp hv₁
            have ⟨hv₂w, hs₂w⟩ := (prefixInter_consRow_eq_singleton_iff (s' i) (T i) v₂).mp hv₂
            have hQpos : (0 : ℝ) < ((diffFinset (s i) (s' i)).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr
              ⟨v₁, mem_filter.mpr ⟨mem_univ _, by simpa using hs₁w v₁ hv₁w, by simpa [hne] using hs₂w v₁ hv₁w⟩⟩)
            have hQ'pos : (0 : ℝ) < ((diffFinset (s' i) (s i)).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr
              ⟨v₂, mem_filter.mpr ⟨mem_univ _, by simpa using hs₂w v₂ hv₂w, by simpa [Ne.symm hne] using hs₁w v₂ hv₂w⟩⟩)
            set a : ℝ := ((diffFinset (s i) (s' i)).card : ℝ); set b : ℝ := ((diffFinset (s' i) (s i)).card : ℝ)
            have ham : (Real.sqrt (a * b))⁻¹ ≤ (a⁻¹ + b⁻¹) / 2 := by
              have hsq : 0 ≤ (Real.sqrt a⁻¹ - Real.sqrt b⁻¹) ^ 2 := sq_nonneg _
              have h1 : (Real.sqrt a⁻¹) ^ 2 = a⁻¹ := Real.sq_sqrt (le_of_lt (inv_pos.mpr hQpos))
              have h2 : (Real.sqrt b⁻¹) ^ 2 = b⁻¹ := Real.sq_sqrt (le_of_lt (inv_pos.mpr hQ'pos))
              have h3 : Real.sqrt a⁻¹ * Real.sqrt b⁻¹ = (Real.sqrt (a * b))⁻¹ := by
                rw [← Real.sqrt_mul (le_of_lt (inv_pos.mpr hQpos)), ← mul_inv, Real.sqrt_inv]
              nlinarith
            rw [div_eq_mul_inv]; exact (mul_le_mul_of_nonneg_left ham (by positivity)).trans (le_of_eq (by ring))
      have hrhs_nn : 0 ≤ ∏ i : ι, ((2 ^ (k' + 2) - 1 : ℕ) : ℝ) / Real.sqrt (Fintype.card (α i) : ℝ) :=
        prod_nonneg fun _ _ => by positivity
      have hrhs_sq : (∏ i : ι, ((2 ^ (k' + 2) - 1 : ℕ) : ℝ) / Real.sqrt (Fintype.card (α i) : ℝ)) ^ 2 =
          ∏ i : ι, ((2 ^ (k' + 2) - 1 : ℕ) : ℝ) ^ 2 / (Fintype.card (α i) : ℝ) := by
        rw [← Finset.prod_pow]; exact prod_congr rfl fun i _ => by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn, hrhs_sq]; exact Real.sqrt_le_sqrt hsq_final
/-- **Protocol-Level `μ`-Parity Correlation Bound over General Index Type (`mu_protocol_parity_corr_gen`):**
For any deterministic `(k' + 2)`-party NOF protocol `π` on `ι`-indexed blocks of size `ℓ ≥ 1`:
`|E_{x ~ μ^ι}[sgn(π(x)) · ∏ᵢ blockSgn(xᵢ)]| ≤ 2^(π.cost) · ((2^(k'+1) - 1) / √ℓ)^|ι|`. -/
theorem mu_protocol_parity_corr_gen {k' ℓ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hℓ : 0 < ℓ) (π : NOFProtocol (k' + 2) (fun _ => ι → Fin ℓ → Bool) Bool) :
    |∑ x : MultiBlock k' ι (fun _ => Fin ℓ), muProdProb k' (fun _ => Fin ℓ) x * rSgn (π.eval (fun p i => x i p)) *
          prodBlockSgn x| ≤
      (2 : ℝ) ^ π.cost * (((2 ^ (k' + 1) - 1 : ℕ) : ℝ) / Real.sqrt (ℓ : ℝ)) ^ Fintype.card ι := by
  let Dom := NOFDomain (k' + 2) (fun _ => ι → Fin ℓ → Bool)
  let eDom : MultiBlock k' ι (fun _ => Fin ℓ) ≃ Dom :=
    { toFun := fun x p i => x i p, invFun := fun y i p => y p i,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hrew : (∑ x : MultiBlock k' ι (fun _ => Fin ℓ),
        muProdProb k' (fun _ => Fin ℓ) x * rSgn (π.eval (eDom x)) * prodBlockSgn x) =
      ∑ idx : Fin (nofLeaves π).length, rSgn ((nofLeaves π).get idx).2 *
        ∑ x : MultiBlock k' ι (fun _ => Fin ℓ), muProdProb k' (fun _ => Fin ℓ) x *
          (if cylInterEval ((nofLeaves π).get idx).1 (eDom x) = true then (1 : ℝ) else 0) * prodBlockSgn x := by
    rw [← Fintype.sum_equiv eDom.symm (fun y : Dom => muProdProb k' (fun _ => Fin ℓ) (eDom.symm y) *
          rSgn (π.eval y) * prodBlockSgn (eDom.symm y)) _ (fun _ => rfl),
      nofProtocol_partition_sum π (fun y b =>
        muProdProb k' (fun _ => Fin ℓ) (eDom.symm y) * rSgn b * prodBlockSgn (eDom.symm y))]
    refine sum_congr rfl fun _ _ => ?_; rw [mul_sum, ← Fintype.sum_equiv eDom.symm _ _ (fun _ => rfl)]
    exact sum_congr rfl fun y _ => by rw [eDom.apply_symm_apply y]; split_ifs <;> ring
  change |∑ x, muProdProb k' (fun _ => Fin ℓ) x * rSgn (π.eval (eDom x)) * prodBlockSgn x| ≤ _; rw [hrew]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm (idx : Fin (nofLeaves π).length) :
      |rSgn ((nofLeaves π).get idx).2 * ∑ x : MultiBlock k' ι (fun _ => Fin ℓ), muProdProb k' (fun _ => Fin ℓ) x *
          (if cylInterEval ((nofLeaves π).get idx).1 (eDom x) = true then (1 : ℝ) else 0) * prodBlockSgn x| ≤
      (((2 ^ (k' + 1) - 1 : ℕ) : ℝ) / Real.sqrt (ℓ : ℝ)) ^ Fintype.card ι := by
    rw [abs_mul, show |rSgn ((nofLeaves π).get idx).2| = 1 by
      cases ((nofLeaves π).get idx).2 <;> norm_num [rSgn, SherstovApproxDegreeDualCore.sgn], one_mul]
    let C : BlockCyl k' ι (fun _ => Fin ℓ) :=
      { coord := fun p x => ((nofLeaves π).get idx).1 p (nofViewOf p (eDom x))
        indep := fun p _ _ hxy => congrArg (((nofLeaves π).get idx).1 p) (funext fun q => funext fun hq =>
          funext fun i => hxy i q hq) }
    have hCeq (x : MultiBlock k' ι (fun _ => Fin ℓ)) :
        (if cylInterEval ((nofLeaves π).get idx).1 (eDom x) = true then (1 : ℝ) else 0) = C.eval x := by
      dsimp only [BlockCyl.eval, C]
      by_cases h : cylInterEval ((nofLeaves π).get idx).1 (eDom x) = true
      · rw [ite_t h]; exact (prod_eq_one fun p _ => ite_t ((cylInterEval_eq_true_iff _ _).mp h p)).symm
      · rw [ite_f h]
        have hnot : ¬ ∀ p : Fin (k' + 2), ((nofLeaves π).get idx).1 p (nofViewOf p (eDom x)) = true :=
          fun hall => h ((cylInterEval_eq_true_iff _ _).mpr hall)
        push Not at hnot; obtain ⟨p, hp⟩ := hnot; exact (prod_eq_zero (mem_univ p) (ite_f hp)).symm
    simp_rw [hCeq]
    exact (mu_parity_discrepancy k' (fun _ : ι => by simpa using hℓ) C).trans
      (le_of_eq (by simp [Fintype.card_fin, prod_const, div_pow]))
  refine (sum_le_sum fun idx _ => hterm idx).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast nofLeaves_length_le_two_pow_cost π) (by positivity)
/-- **Protocol-Level `μ`-Parity Correlation Bound (`mu_protocol_parity_corr`):**
For any deterministic `(k' + 2)`-party NOF protocol `π` on `m` blocks of size `ℓ ≥ 1`:
`|E_{x ~ μ^m}[sgn(π(x)) · ∏ᵢ blockSgn(xᵢ)]| ≤ 2^(π.cost) · ((2^(k'+1) - 1) / √ℓ)^m`. -/
theorem mu_protocol_parity_corr {k' m ℓ : ℕ} (hℓ : 0 < ℓ)
    (π : NOFProtocol (k' + 2) (fun _ => Fin m → Fin ℓ → Bool) Bool) :
    |∑ x : MultiBlock k' (Fin m) (fun _ => Fin ℓ), muProdProb k' (fun _ => Fin ℓ) x *
        rSgn (π.eval (fun p i => x i p)) * prodBlockSgn x| ≤
      (2 : ℝ) ^ π.cost * (((2 ^ (k' + 1) - 1 : ℕ) : ℝ) / Real.sqrt (ℓ : ℝ)) ^ m := by
  simpa [Fintype.card_fin] using mu_protocol_parity_corr_gen (ι := Fin m) hℓ π

/-! ## Section 3: Sherstov '16 Deterministic & Randomized `DISJ_{k, N}` Lower Bounds -/
/-- Under `μ`, `blockDisj x` equals `b` with probability exactly `1 / 2`. -/
theorem sum_muProb_blockDisj_eq_half (k' : ℕ) {α : Type} [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) (b : Bool) :
    (∑ x : BlockMat k' α, muProb k' α x * (if blockDisj x = b then (1 : ℝ) else 0)) = 1 / 2 := by
  have hind : ∀ x : BlockMat k' α, (if blockDisj x = b then (1 : ℝ) else 0) =
        (1 + rSgn b * blockSgn x) / 2 := fun x => by
    dsimp only [blockSgn]
    cases b <;> cases blockDisj x <;> norm_num [rSgn, SherstovApproxDegreeDualCore.sgn]
  simp_rw [hind]
  have hrew : (∑ x : BlockMat k' α, muProb k' α x * ((1 + rSgn b * blockSgn x) / 2)) =
      ((∑ x : BlockMat k' α, muProb k' α x) + rSgn b * (∑ x : BlockMat k' α, muProb k' α x * blockSgn x)) / 2 := by
    symm; rw [mul_sum, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun x _ => by ring
  rw [hrew, sum_muProb_eq_one k' hα, sum_muProb_blockSgn_eq_zero k']; ring
/-- Pushing any function of `(fun i => blockDisj (x i))` against `muProdProb` yields the uniform
average over `ι → Bool`. -/
theorem sum_muProdProb_mul_blockDisj_fn (k' : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    {ℓ : ℕ} (hℓ : 0 < ℓ) (g : (ι → Bool) → ℝ) : (∑ x : MultiBlock k' ι (fun _ => Fin ℓ),
    muProdProb k' (fun _ => Fin ℓ) x * g (fun i => blockDisj (x i))) =
    ((2 ^ Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ z : ι → Bool, g z := by
  have hexp : ∀ x : MultiBlock k' ι (fun _ => Fin ℓ),
      muProdProb k' (fun _ => Fin ℓ) x * g (fun i => blockDisj (x i)) =
      ∑ z : ι → Bool, g z * ∏ i : ι, muProb k' (Fin ℓ) (x i) * (if blockDisj (x i) = z i then (1 : ℝ) else 0) := by
    intro x
    have hsplit : g (fun i => blockDisj (x i)) =
        ∑ z : ι → Bool, g z * ∏ i : ι, if blockDisj (x i) = z i then (1 : ℝ) else 0 := by
      symm; rw [sum_eq_single (fun i => blockDisj (x i))]
      · simp
      · intro z _ hne
        have ⟨i₀, hi₀⟩ : ∃ i₀ : ι, blockDisj (x i₀) ≠ z i₀ := by
          by_contra h; push Not at h; exact hne (funext h).symm
        rw [prod_eq_zero (mem_univ i₀) (by simp [hi₀]), mul_zero]
      · intro h; exact absurd (mem_univ _) h
    rw [hsplit, mul_sum]; refine sum_congr rfl fun z _ => ?_
    dsimp only [muProdProb]; rw [mul_left_comm, ← prod_mul_distrib]
  simp_rw [hexp]; rw [sum_comm, mul_sum]; refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum, mul_comm ((2 ^ Fintype.card ι : ℕ) : ℝ)⁻¹ (g z)]; congr 1
  change (∑ x : (i : ι) → BlockMat k' (Fin ℓ),
    ∏ i : ι, muProb k' (Fin ℓ) (x i) * (if blockDisj (x i) = z i then (1 : ℝ) else 0)) = _
  rw [← Fintype.prod_sum (fun (i : ι) (xi : BlockMat k' (Fin ℓ)) =>
      muProb k' (Fin ℓ) xi * (if blockDisj xi = z i then (1 : ℝ) else 0))]
  have hℓc : 0 < Fintype.card (Fin ℓ) := by simpa using hℓ
  simp_rw [fun i => sum_muProb_blockDisj_eq_half k' hℓc (z i), prod_const, card_univ, one_div, inv_pow]
  push_cast; rfl
/-- Embed a single party's `m × ℓ` block row into `Fin N → Bool`. -/
def embedBlockToDisjCoord {m ℓ N : ℕ} (hℓ : 0 < ℓ) (row : Fin m → Fin ℓ → Bool) : Fin N → Bool :=
  fun idx => if h : idx.val < m * ℓ then
      row ⟨idx.val / ℓ, Nat.div_lt_of_lt_mul (Nat.mul_comm m ℓ ▸ h)⟩
        ⟨idx.val % ℓ, Nat.mod_lt _ hℓ⟩
    else false
/-- `disj (k' + 2) N` on the embedded blocks equals `orBool` of the block disjointnesses. -/
theorem disj_embedBlockToDisj {k' m ℓ N : ℕ} (hℓ : 0 < ℓ) (hmℓ : m * ℓ ≤ N)
    (x : MultiBlock k' (Fin m) (fun _ => Fin ℓ)) :
    disj (k' + 2) N (fun p => embedBlockToDisjCoord hℓ (fun i => x i p)) = rOr (fun i => blockDisj (x i)) := by
  unfold BPSNOFDiscrepancyAndGIPBounds.disj; dsimp only [rOr, SherstovApproxDegreeDualCore.orBool]
  rw [decide_eq_decide]; simp only [blockDisj, decide_eq_true_eq]; constructor
  · rintro ⟨idx, hall⟩
    have h0 := hall 0; dsimp only [embedBlockToDisjCoord] at h0
    have hlt : idx.val < m * ℓ := by by_contra hge; simp [hge] at h0
    exact ⟨⟨idx.val / ℓ, Nat.div_lt_of_lt_mul (Nat.mul_comm m ℓ ▸ hlt)⟩,
      ⟨idx.val % ℓ, Nat.mod_lt _ hℓ⟩, fun p => by simpa [embedBlockToDisjCoord, hlt] using hall p⟩
  · rintro ⟨i, e, he⟩
    have hlt : e.val + ℓ * i.val < m * ℓ := by
      calc e.val + ℓ * i.val < ℓ + ℓ * i.val := Nat.add_lt_add_right e.isLt _
        _ = ℓ * (i.val + 1) := by ring
        _ ≤ ℓ * m := Nat.mul_le_mul_left ℓ i.isLt
        _ = m * ℓ := Nat.mul_comm ℓ m
    refine ⟨⟨e.val + ℓ * i.val, lt_of_lt_of_le hlt hmℓ⟩, fun p => ?_⟩
    dsimp only [embedBlockToDisjCoord]; simp only [hlt, ↓reduceDIte]
    have hfi : (⟨(e.val + ℓ * i.val) / ℓ,
        Nat.div_lt_of_lt_mul (Nat.mul_comm m ℓ ▸ hlt)⟩ : Fin m) = i := Fin.ext (by
      dsimp only
      rw [Nat.add_mul_div_left _ _ hℓ, Nat.div_eq_of_lt e.isLt, Nat.zero_add])
    have hfe : (⟨(e.val + ℓ * i.val) % ℓ, Nat.mod_lt _ hℓ⟩ : Fin ℓ) = e := Fin.ext (by
      dsimp only
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt e.isLt])
    rw [hfi, hfe]; exact he p
/-- Subset parity correlation bound: for any `S : Finset (Fin m)`,
`|E_{μ^m}[sgn(π(x)) * ∏ i ∈ S, blockSgn (x i)]| ≤ 2^(π.cost) * ((2^(k'+1) - 1) / √ℓ)^|S|`. -/
theorem mu_protocol_subset_parity_corr {k' m ℓ : ℕ} (hℓ : 0 < ℓ)
    (π : NOFProtocol (k' + 2) (fun _ => Fin m → Fin ℓ → Bool) Bool) (S : Finset (Fin m)) :
    |∑ x : MultiBlock k' (Fin m) (fun _ => Fin ℓ), muProdProb k' (fun _ => Fin ℓ) x *
          rSgn (π.eval (fun p i => x i p)) *
          ∏ i ∈ S, blockSgn (x i)| ≤
      (2 : ℝ) ^ π.cost * (((2 ^ (k' + 1) - 1 : ℕ) : ℝ) / Real.sqrt (ℓ : ℝ)) ^ S.card := by
  let In := { i : Fin m // i ∈ S }; let Out := { i : Fin m // i ∉ S }
  let eIO : MultiBlock k' (Fin m) (fun _ => Fin ℓ) ≃
      MultiBlock k' In (fun _ => Fin ℓ) × MultiBlock k' Out (fun _ => Fin ℓ) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i => if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      left_inv := fun x => funext fun i => by by_cases h : i ∈ S <;> simp [h]
      right_inv := fun p => Prod.ext (funext fun ⟨i, hi⟩ => by simp [hi])
        (funext fun ⟨i, hi⟩ => by simp [hi]) }
  have hprob_split : ∀ xIn xOut, muProdProb k' (fun _ => Fin ℓ) (eIO.symm (xIn, xOut)) =
        muProdProb k' (fun _ => Fin ℓ) xIn * muProdProb k' (fun _ => Fin ℓ) xOut := fun xIn xOut => by
    dsimp only [muProdProb]; rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin m => i ∈ S)]; congr 1
    · refine prod_bij (fun i hi => ⟨i, (mem_filter.mp hi).2⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.1, mem_filter.mpr ⟨mem_univ _, i.2⟩, rfl⟩) fun i hi => by
          simp [eIO, (mem_filter.mp hi).2]
    · refine prod_bij (fun i hi => ⟨i, (mem_filter.mp hi).2⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun i _ => ⟨i.1, mem_filter.mpr ⟨mem_univ _, i.2⟩, rfl⟩) fun i hi => by
          simp [eIO, (mem_filter.mp hi).2]
  have hsgn_split : ∀ xIn xOut, (∏ i ∈ S, blockSgn (eIO.symm (xIn, xOut) i)) = prodBlockSgn xIn :=
    fun xIn xOut => prod_bij (fun i hi => ⟨i, hi⟩) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h) (fun i _ => ⟨i.1, i.2, rfl⟩) fun i hi => by
        simp [eIO, hi]
  rw [Fintype.sum_equiv eIO _ (fun p => muProdProb k' (fun _ => Fin ℓ) (eIO.symm p) *
      rSgn (π.eval (fun q i => eIO.symm p i q)) *
      ∏ i ∈ S, blockSgn (eIO.symm p i)) (fun x => by simp only [eIO.symm_apply_apply]),
    Fintype.sum_prod_type, sum_comm]
  have hinner : ∀ xOut : MultiBlock k' Out (fun _ => Fin ℓ),
      |∑ xIn : MultiBlock k' In (fun _ => Fin ℓ), muProdProb k' (fun _ => Fin ℓ) xIn *
          rSgn (π.eval (fun q i => eIO.symm (xIn, xOut) i q)) *
          prodBlockSgn xIn| ≤
        (2 : ℝ) ^ π.cost * (((2 ^ (k' + 1) - 1 : ℕ) : ℝ) / Real.sqrt (ℓ : ℝ)) ^ S.card := fun xOut => by
    let πRest : NOFProtocol (k' + 2) (fun _ => In → Fin ℓ → Bool) Bool :=
      nofPull (fun q row i => if h : i ∈ S then row ⟨i, h⟩ else xOut ⟨i, h⟩ q) π
    have hev : ∀ xIn, π.eval (fun q i => eIO.symm (xIn, xOut) i q) = πRest.eval (fun q i => xIn i q) := fun xIn => by
      dsimp only [πRest]; rw [nofPull_eval]; congr 1; funext q i; dsimp only [eIO, Equiv.coe_fn_symm_mk]
      split_ifs <;> rfl
    simp_rw [hev]; have hbd := mu_protocol_parity_corr_gen hℓ πRest; rwa [nofPull_cost, Fintype.card_coe S] at hbd
  have hfac : (∑ xOut : MultiBlock k' Out (fun _ => Fin ℓ), ∑ xIn : MultiBlock k' In (fun _ => Fin ℓ),
        muProdProb k' (fun _ => Fin ℓ) (eIO.symm (xIn, xOut)) * rSgn (π.eval (fun q i => eIO.symm (xIn, xOut) i q)) *
          ∏ i ∈ S, blockSgn (eIO.symm (xIn, xOut) i)) =
      ∑ xOut : MultiBlock k' Out (fun _ => Fin ℓ), muProdProb k' (fun _ => Fin ℓ) xOut *
        (∑ xIn : MultiBlock k' In (fun _ => Fin ℓ), muProdProb k' (fun _ => Fin ℓ) xIn *
          rSgn (π.eval (fun q i => eIO.symm (xIn, xOut) i q)) *
          prodBlockSgn xIn) :=
    sum_congr rfl fun xOut _ => by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by rw [hprob_split, hsgn_split]; ring
  rw [hfac]; refine (abs_sum_le_sum_abs _ _).trans ?_
  have hℓc : 0 < Fintype.card (Fin ℓ) := by simpa using hℓ
  have hnn (xOut : MultiBlock k' Out (fun _ => Fin ℓ)) : 0 ≤ muProdProb k' (fun _ => Fin ℓ) xOut :=
    prod_nonneg fun i _ => muProb_nonneg k' (Fin ℓ) (xOut i)
  have hstep : (∑ xOut : MultiBlock k' Out (fun _ => Fin ℓ),
        |muProdProb k' (fun _ => Fin ℓ) xOut *
          ∑ xIn : MultiBlock k' In (fun _ => Fin ℓ), muProdProb k' (fun _ => Fin ℓ) xIn *
            rSgn (π.eval (fun q i => eIO.symm (xIn, xOut) i q)) *
            prodBlockSgn xIn|) ≤
      ∑ xOut : MultiBlock k' Out (fun _ => Fin ℓ), muProdProb k' (fun _ => Fin ℓ) xOut *
        ((2 : ℝ) ^ π.cost * (((2 ^ (k' + 1) - 1 : ℕ) : ℝ) / Real.sqrt (ℓ : ℝ)) ^ S.card) :=
    sum_le_sum fun xOut _ => by
      rw [abs_mul, abs_of_nonneg (hnn xOut)]; exact mul_le_mul_of_nonneg_left (hinner xOut) (hnn xOut)
  refine hstep.trans ?_
  rw [← sum_mul,
    show (∑ xOut : MultiBlock k' Out (fun _ => Fin ℓ), muProdProb k' (fun _ => Fin ℓ) xOut) = 1 from by
      change (∑ xOut : (i : Out) → BlockMat k' (Fin ℓ), ∏ i : Out, muProb k' (Fin ℓ) (xOut i)) = 1
      rw [← Fintype.prod_sum (fun (_ : Out) (xi : BlockMat k' (Fin ℓ)) => muProb k' (Fin ℓ) xi)]
      exact prod_eq_one fun _ _ => sum_muProb_eq_one k' hℓc,
    one_mul]
/-- **Sherstov '16 Unconditional Deterministic `DISJ_{k, N}` Lower Bound (`sherstov16_det_disj_nof_lb`):**
If `1 ≤ m`, `16 * (2^(k'+1) - 1)^2 ≤ ℓ`, `m * ℓ ≤ N`, and `π` computes `disj (k' + 2) N`,
then `m + 1 ≤ π.cost`. -/
theorem sherstov16_det_disj_nof_lb {k' m ℓ N : ℕ} (hm : 1 ≤ m)
    (hℓ : 16 * (2 ^ (k' + 1) - 1) ^ 2 ≤ ℓ) (hmℓ : m * ℓ ≤ N) (π : NOFProtocol (k' + 2) (fun _ => Fin N → Bool) Bool)
    (hcomp : ∀ y, π.eval y = disj (k' + 2) N y) : m + 1 ≤ π.cost := by
  have hk_pos : 1 ≤ 2 ^ (k' + 1) - 1 := by
    have : 2 ≤ 2 ^ (k' + 1) := (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) (by omega); omega
  have hℓpos : 0 < ℓ := lt_of_lt_of_le (Nat.mul_pos (by decide) (pow_pos hk_pos 2)) hℓ
  let π' : NOFProtocol (k' + 2) (fun _ => Fin m → Fin ℓ → Bool) Bool :=
    nofPull (fun _ => embedBlockToDisjCoord hℓpos) π
  have hcorr_val : (∑ x : MultiBlock k' (Fin m) (fun _ => Fin ℓ),
        muProdProb k' (fun _ => Fin ℓ) x * rSgn (π'.eval (fun p i => x i p)) *
          prodBlockSgn x) = (2 : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
    have hrew (x : MultiBlock k' (Fin m) (fun _ => Fin ℓ)) :
        muProdProb k' (fun _ => Fin ℓ) x * rSgn (π'.eval (fun p i => x i p)) * prodBlockSgn x =
        muProdProb k' (fun _ => Fin ℓ) x * (rSgn (rOr (fun i => blockDisj (x i))) *
            rChi univ (fun i => blockDisj (x i))) := by
      dsimp only [π', prodBlockSgn, blockSgn, rChi, SherstovApproxDegreeDualCore.walshChi]
      rw [nofPull_eval, hcomp, disj_embedBlockToDisj hℓpos hmℓ x]; ring
    simp_rw [hrew, sum_muProdProb_mul_blockDisj_fn k' hℓpos (fun z => rSgn (rOr z) * rChi univ z), Fintype.card_fin]
    have hsum_z : (∑ z : Fin m → Bool, rSgn (rOr z) * rChi univ z) = 2 := by
      have hor_eq (z : Fin m → Bool) : rSgn (rOr z) * rChi univ z =
          -rChi univ z + if z = (fun _ => false) then (2 : ℝ) else 0 := by
        by_cases hz : z = (fun _ => false)
        · subst hz; simp [rOr, SherstovApproxDegreeDualCore.orBool, rChi, SherstovApproxDegreeDualCore.walshChi,
            rSgn, SherstovApproxDegreeDualCore.sgn]; norm_num
        · have hor : rOr z = true := by
            obtain ⟨i₀, hi₀⟩ : ∃ i₀, z i₀ = true := by
              by_contra h; push Not at h; exact hz (funext fun i => Bool.eq_false_iff.mpr (h i))
            exact decide_eq_true ⟨i₀, hi₀⟩
          rw [hor, ite_f hz]; norm_num [rSgn, SherstovApproxDegreeDualCore.sgn]
      simp_rw [hor_eq, sum_add_distrib, sum_neg_distrib, sum_walshChi]
      have hne : (univ : Finset (Fin m)) ≠ ∅ := fun h => by
        have hc := congrArg Finset.card h; simp at hc; omega
      simp [hne]
    rw [hsum_z]; ring
  have hdisc := mu_protocol_parity_corr hℓpos π'; rw [hcorr_val, abs_of_pos (by positivity)] at hdisc
  have hγ : ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) / Real.sqrt (ℓ : ℝ) ≤ 1 / 4 := by
    have hsq : (4 * ((2 ^ (k' + 1) - 1 : ℕ) : ℝ)) ^ 2 ≤ (ℓ : ℝ) := by
      exact_mod_cast (by calc (4 * (2 ^ (k' + 1) - 1)) ^ 2 = 16 * (2 ^ (k' + 1) - 1) ^ 2 := by ring
        _ ≤ ℓ := hℓ)
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hℓpos))]; linarith [Real.le_sqrt_of_sq_le hsq]
  have hpow : (2 : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤ (2 : ℝ) ^ π'.cost * (1 / 4 : ℝ) ^ m :=
    hdisc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hγ m) (by positivity))
  have hpow_nat : 2 ^ (m + 1) ≤ 2 ^ π'.cost := by
    have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hpow (sq_nonneg ((2 ^ m : ℕ) : ℝ))
    have h4m : (1 / 4 : ℝ) ^ m * ((2 ^ m : ℕ) : ℝ) ^ 2 = 1 := by
      push_cast; rw [show ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num, ← mul_pow]; norm_num
    have hL : (2 : ℝ) / ((2 ^ m : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ 2 = ((2 ^ (m + 1) : ℕ) : ℝ) := by
      field_simp [ne_of_gt h2m_pos]; push_cast [Nat.pow_succ]; ring
    exact_mod_cast (by rw [hL] at hmul; rw [mul_assoc, h4m, mul_one] at hmul; simpa using hmul :
      ((2 ^ (m + 1) : ℕ) : ℝ) ≤ ((2 ^ π'.cost : ℕ) : ℝ))
  rw [← nofPull_cost (fun _ => embedBlockToDisjCoord hℓpos) π]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_nat
/-- Clean `N / (16 * (2^(k'+1) - 1)^2)` corollary of `sherstov16_det_disj_nof_lb` (`Ω(N / 4^k)`). -/
theorem sherstov16_det_disj_nof_lb_div {k' N : ℕ} (π : NOFProtocol (k' + 2) (fun _ => Fin N → Bool) Bool)
    (hcomp : ∀ y, π.eval y = disj (k' + 2) N y) : N / (16 * (2 ^ (k' + 1) - 1) ^ 2) ≤ π.cost := by
  let L0 := 16 * (2 ^ (k' + 1) - 1) ^ 2
  by_cases hN : N < L0
  · rw [Nat.div_eq_of_lt hN]; exact Nat.zero_le _
  · have : 2 ≤ 2 ^ (k' + 1) := (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    have hm : 1 ≤ N / L0 := Nat.div_pos (not_lt.mp hN) (by dsimp only [L0]; nlinarith [Nat.sub_pos_of_lt this])
    have hlb := sherstov16_det_disj_nof_lb hm (le_refl L0) (Nat.div_mul_le_self N L0) π hcomp
    dsimp only [L0] at hm hlb; omega
/-- Public-coin randomized `k`-party NOF protocol as a finite distribution over deterministic
NOF protocols. -/
structure RandNOFProtocol (k : ℕ) (X : Fin k → Type) (β : Type) where
  -- Number of public-coin seeds.
  numSeeds : ℕ
  -- At least one seed.
  numSeeds_pos : 0 < numSeeds
  -- Probability weight of each seed.
  weight : Fin numSeeds → ℝ
  -- Weights are nonnegative.
  weight_nonneg : ∀ r, 0 ≤ weight r
  -- Total weight is 1.
  weight_sum : (∑ r : Fin numSeeds, weight r) = 1
  -- Deterministic protocol run on seed `r`.
  proto : Fin numSeeds → NOFProtocol k X β
  -- Worst-case communication cost across all seeds.
  cost : ℕ
  -- Every seed protocol has cost at most `cost`.
  cost_le : ∀ r, (proto r).cost ≤ cost
/-- Pointwise error probability of `R` against target function `f` at input `x`. -/
noncomputable def RandNOFProtocol.errProb {k : ℕ} {X : Fin k → Type} {β : Type} [DecidableEq β]
    (R : RandNOFProtocol k X β) (f : NOFDomain k X → β) (x : NOFDomain k X) : ℝ :=
  ∑ r : Fin R.numSeeds, if (R.proto r).eval x = f x then 0 else R.weight r
/-- 3-fold majority Boolean function. -/
def maj3Bool (b₁ b₂ b₃ : Bool) : Bool := if b₁ == b₂ then b₁ else b₃
private noncomputable def finCubeEquiv (s : ℕ) : Fin (s ^ 3) ≃ Fin s × Fin s × Fin s :=
  (Fin.castOrderIso (by simp only [Fintype.card_prod, Fintype.card_fin]; ring)).toEquiv.trans
    (Fintype.equivFin (Fin s × Fin s × Fin s)).symm
/-- 3-fold independent repetition of `R` via `nofBind`: reduces error `≤ 1/3` to `≤ 7/27` with cost `≤ 3 * R.cost`. -/
noncomputable def randNOF_maj3 {k : ℕ} {X : Fin k → Type} (R : RandNOFProtocol k X Bool) :
    RandNOFProtocol k X Bool where
  numSeeds := R.numSeeds ^ 3; numSeeds_pos := pow_pos R.numSeeds_pos 3
  weight := fun idx => let p := finCubeEquiv R.numSeeds idx; R.weight p.1 * R.weight p.2.1 * R.weight p.2.2
  weight_nonneg := fun _ => mul_nonneg (mul_nonneg (R.weight_nonneg _) (R.weight_nonneg _)) (R.weight_nonneg _)
  weight_sum := by
    rw [Fintype.sum_equiv (finCubeEquiv R.numSeeds) _
      (fun p => R.weight p.1 * R.weight p.2.1 * R.weight p.2.2) (fun _ => rfl), Fintype.sum_prod_type]
    have h2 (a : Fin R.numSeeds) : (∑ b : Fin R.numSeeds, R.weight a * R.weight b) = R.weight a := by
      rw [← mul_sum, R.weight_sum, mul_one]
    have h1 (a b : Fin R.numSeeds) :
        (∑ c : Fin R.numSeeds, R.weight a * R.weight b * R.weight c) = R.weight a * R.weight b := by
      rw [← mul_sum, R.weight_sum, mul_one]
    simp_rw [Fintype.sum_prod_type, h1, h2, R.weight_sum]
  proto := fun idx => let p := finCubeEquiv R.numSeeds idx
    nofBind (R.proto p.1) fun b₁ =>
      nofBind (R.proto p.2.1) fun b₂ => nofBind (R.proto p.2.2) fun b₃ => .leaf (maj3Bool b₁ b₂ b₃)
  cost := 3 * R.cost
  cost_le := fun idx => by
    dsimp only; set p := finCubeEquiv R.numSeeds idx
    have h3 (b₁ b₂ : Bool) : (nofBind (R.proto p.2.2) fun b₃ => .leaf (maj3Bool b₁ b₂ b₃)).cost ≤ R.cost := by
      have c3 := nofBind_cost (R.proto p.2.2) fun b₃ => .leaf (maj3Bool b₁ b₂ b₃)
      simp only [show ∀ b₃, (NOFProtocol.leaf (maj3Bool b₁ b₂ b₃) : NOFProtocol k X Bool).cost = 0 from fun _ => rfl,
        max_self, Nat.add_zero] at c3; exact c3.trans (R.cost_le _)
    have h2 (b₁ : Bool) : (nofBind (R.proto p.2.1) fun b₂ => nofBind (R.proto p.2.2) fun b₃ =>
        .leaf (maj3Bool b₁ b₂ b₃)).cost ≤ 2 * R.cost :=
      ((nofBind_cost (R.proto p.2.1) _).trans
        (Nat.add_le_add (R.cost_le _) (max_le (h3 b₁ false) (h3 b₁ true)))).trans (Nat.le_of_eq (by ring))
    exact ((nofBind_cost (R.proto p.1) _).trans
      (Nat.add_le_add (R.cost_le _) (max_le (h2 false) (h2 true)))).trans (Nat.le_of_eq (by ring))
/-- `randNOF_maj3` reduces pointwise error `≤ 1/3` to `≤ 7/27`. -/
theorem randNOF_maj3_errProb {k : ℕ} {X : Fin k → Type}
    (R : RandNOFProtocol k X Bool) (f : NOFDomain k X → Bool) (x : NOFDomain k X) (herr : R.errProb f x ≤ 1 / 3) :
    (randNOF_maj3 R).errProb f x ≤ 7 / 27 := by
  let ind (r : Fin R.numSeeds) : ℝ := if (R.proto r).eval x = f x then 0 else 1; let p_err := R.errProb f x
  have heq : (randNOF_maj3 R).errProb f x = 3 * p_err ^ 2 - 2 * p_err ^ 3 := by
    conv_lhs => dsimp only [RandNOFProtocol.errProb, randNOF_maj3]
    have hterm (idx : Fin (R.numSeeds ^ 3)) :
        (if (nofBind (R.proto (finCubeEquiv R.numSeeds idx).1) fun b₁ =>
              nofBind (R.proto (finCubeEquiv R.numSeeds idx).2.1) fun b₂ =>
              nofBind (R.proto (finCubeEquiv R.numSeeds idx).2.2) fun b₃ => .leaf (maj3Bool b₁ b₂ b₃)).eval x = f x
         then (0 : ℝ) else R.weight (finCubeEquiv R.numSeeds idx).1 *
            R.weight (finCubeEquiv R.numSeeds idx).2.1 * R.weight (finCubeEquiv R.numSeeds idx).2.2) =
        let p := finCubeEquiv R.numSeeds idx
        R.weight p.1 * R.weight p.2.1 * R.weight p.2.2 *
        (ind p.1 * ind p.2.1 + ind p.1 * ind p.2.2 + ind p.2.1 * ind p.2.2 - 2 * ind p.1 * ind p.2.1 * ind p.2.2) := by
      rw [nofBind_eval, nofBind_eval, nofBind_eval]; dsimp only [ind, NOFProtocol.eval]
      cases (R.proto (finCubeEquiv R.numSeeds idx).1).eval x <;>
        cases (R.proto (finCubeEquiv R.numSeeds idx).2.1).eval x <;>
        cases (R.proto (finCubeEquiv R.numSeeds idx).2.2).eval x <;> cases f x <;> simp [maj3Bool] <;> ring
    simp_rw [hterm]
    rw [Fintype.sum_equiv (finCubeEquiv R.numSeeds) _ (fun p => R.weight p.1 * R.weight p.2.1 * R.weight p.2.2 *
      (ind p.1 * ind p.2.1 + ind p.1 * ind p.2.2 + ind p.2.1 * ind p.2.2 - 2 * ind p.1 * ind p.2.1 * ind p.2.2))
      (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hp_eq : (∑ r : Fin R.numSeeds, R.weight r * ind r) = p_err :=
      sum_congr rfl fun r _ => by dsimp only [ind]; split_ifs <;> ring
    have hlin (a b : ℝ) : (∑ r : Fin R.numSeeds, (a * R.weight r + b * (R.weight r * ind r))) = a + b * p_err := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, R.weight_sum, hp_eq, mul_one]
    have h12 (r₁ r₂ : Fin R.numSeeds) : (∑ r₃ : Fin R.numSeeds, R.weight r₁ * R.weight r₂ * R.weight r₃ *
          (ind r₁ * ind r₂ + ind r₁ * ind r₃ + ind r₂ * ind r₃ - 2 * ind r₁ * ind r₂ * ind r₃)) =
        R.weight r₁ * R.weight r₂ *
          (ind r₁ * ind r₂ + ind r₁ * p_err + ind r₂ * p_err - 2 * ind r₁ * ind r₂ * p_err) := by
      rw [show (∑ r₃, _) = ∑ r₃, ((R.weight r₁ * R.weight r₂ * ind r₁ * ind r₂) * R.weight r₃ +
        (R.weight r₁ * R.weight r₂ * (ind r₁ + ind r₂ - 2 * ind r₁ * ind r₂)) * (R.weight r₃ * ind r₃)) from
        sum_congr rfl fun _ _ => by ring, hlin]; ring
    have h1 (r₁ : Fin R.numSeeds) : (∑ r₂ : Fin R.numSeeds, R.weight r₁ * R.weight r₂ *
          (ind r₁ * ind r₂ + ind r₁ * p_err + ind r₂ * p_err - 2 * ind r₁ * ind r₂ * p_err)) =
        R.weight r₁ * (2 * ind r₁ * p_err + p_err ^ 2 - 2 * ind r₁ * p_err ^ 2) := by
      rw [show (∑ r₂, _) = ∑ r₂, ((R.weight r₁ * ind r₁ * p_err) * R.weight r₂ +
        (R.weight r₁ * (ind r₁ + p_err - 2 * ind r₁ * p_err)) * (R.weight r₂ * ind r₂)) from
        sum_congr rfl fun _ _ => by ring, hlin]; ring
    simp_rw [h12, h1]
    rw [show (∑ r₁, _) = ∑ r₁, (p_err ^ 2 * R.weight r₁ + (2 * p_err - 2 * p_err ^ 2) * (R.weight r₁ * ind r₁)) from
      sum_congr rfl fun _ _ => by ring, hlin]; ring
  rw [heq]
  have hp_nn : 0 ≤ p_err := sum_nonneg fun r _ => by split_ifs <;> [exact le_rfl; exact R.weight_nonneg r]
  nlinarith [mul_nonneg (show 0 ≤ 1 / 3 - p_err by linarith)
    (show 0 ≤ 7 / 9 + p_err * (7 / 3 - 2 * p_err) by nlinarith)]
private theorem descFactorial_le_pow (n k : ℕ) : Nat.descFactorial n k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.descFactorial_succ, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le _ _) ih
private theorem two_pow_pred_le_factorial : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial
  | 0, hk => by omega
  | 1, _ => by norm_num
  | k + 2, _ => by
      have ih := two_pow_pred_le_factorial (k + 1) (by omega)
      calc 2 ^ (k + 2 - 1) = 2 * 2 ^ (k + 1 - 1) := by
            rw [show k + 2 - 1 = (k + 1 - 1) + 1 by omega, pow_succ']
        _ ≤ (k + 2) * (k + 1).factorial := Nat.mul_le_mul (by omega) ih
        _ = (k + 2).factorial := (Nat.factorial_succ _).symm
/-- Elementary Stirling bound `(j : ℝ)^j ≤ 3^j * j!` for all `j : ℕ`. -/
theorem pow_le_three_pow_mul_factorial (j : ℕ) : (j : ℝ) ^ j ≤ (3 : ℝ) ^ j * (j.factorial : ℝ) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
      cases j with
      | zero => norm_num
      | succ n =>
          have hm0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          have hbin : (1 + (((n + 1 : ℕ) : ℝ))⁻¹) ^ (n + 1) ≤ 3 := by
            rw [add_comm (1 : ℝ), add_pow]
            have hterm (k : ℕ) (_ : k ∈ range (n + 2)) :
                ((((n + 1 : ℕ) : ℝ))⁻¹) ^ k * (1 : ℝ) ^ (n + 1 - k) * ((n + 1).choose k : ℝ) ≤
                if k = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (k - 1) := by
              rw [one_pow, mul_one]; by_cases hk0 : k = 0
              · subst hk0; simp
              · rw [ite_f hk0]
                have hdesc : ((n + 1).choose k : ℝ) * (k.factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ k := by
                  have := descFactorial_le_pow (n + 1) k
                  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm] at this; exact_mod_cast this
                have hfac : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ (k.factorial : ℝ) := by
                  exact_mod_cast two_pow_pred_le_factorial k (Nat.pos_of_ne_zero hk0)
                have hfp : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
                calc ((((n + 1 : ℕ) : ℝ))⁻¹) ^ k * ((n + 1).choose k : ℝ)
                    = ((n + 1).choose k : ℝ) / ((n + 1 : ℕ) : ℝ) ^ k := by rw [inv_pow, div_eq_inv_mul, mul_comm]
                  _ ≤ (k.factorial : ℝ)⁻¹ := by
                      rw [div_le_iff₀ (pow_pos hm0 k), ← div_eq_inv_mul, le_div_iff₀ hfp]; exact hdesc
                  _ ≤ (1 / 2 : ℝ) ^ (k - 1) := ((inv_le_inv₀ hfp (by positivity)).mpr hfac).trans_eq
                      (by rw [one_div, inv_pow]; push_cast; rfl)
            refine (sum_le_sum hterm).trans ?_
            have hr0 : range (n + 2) = insert 0 (Icc 1 (n + 1)) := by
              ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
            rw [hr0, sum_insert (by simp), ite_t rfl,
              sum_congr rfl fun k hk => ite_f (by have := (mem_Icc.mp hk).1; omega)]
            have hgeom : ∀ r : ℕ, (∑ k ∈ Icc 1 r, (1 / 2 : ℝ) ^ (k - 1)) ≤ 2 - 2 * (1 / 2 : ℝ) ^ r := fun r => by
              induction r with
              | zero => norm_num
              | succ r ihr =>
                  rw [show Icc 1 (r + 1) = insert (r + 1) (Icc 1 r) by ext t; simp only [mem_Icc, mem_insert]; omega,
                    sum_insert (by simp)]; simp only [Nat.add_sub_cancel, pow_succ] at ihr ⊢; linarith
            linarith [hgeom (n + 1), show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (n + 1) by positivity]
          have h1 : (1 + (((n + 1 : ℕ) : ℝ))⁻¹) * ((n + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by
            field_simp [ne_of_gt hm0]; push_cast; ring
          have hpow_step : ((n + 2 : ℕ) : ℝ) ^ (n + 2) =
              ((n + 2 : ℕ) : ℝ) * (1 + (((n + 1 : ℕ) : ℝ))⁻¹) ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
            rw [pow_succ', ← h1, mul_pow]; ring
          rw [hpow_step]
          refine (mul_le_mul (mul_le_mul_of_nonneg_left hbin (by positivity)) ih (by positivity)
            (by positivity)).trans (le_of_eq (by rw [Nat.factorial_succ (n + 1), pow_succ']; push_cast; ring))
/-- Binomial upper bound `choose m j ≤ (3 * m / (d + 1))^j` whenever `d + 1 ≤ j`. -/
theorem choose_le_three_mul_div_pow {m d j : ℕ} (hdj : d + 1 ≤ j) :
    (m.choose j : ℝ) ≤ (3 * (m : ℝ) / ((d : ℝ) + 1)) ^ j := by
  have hd_r : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have h1 : (m.choose j : ℝ) * (j.factorial : ℝ) ≤ (m : ℝ) ^ j := by
    have := descFactorial_le_pow m j
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm] at this; exact_mod_cast this
  rw [div_pow, le_div_iff₀ (pow_pos hd_r j)]
  calc (m.choose j : ℝ) * ((d : ℝ) + 1) ^ j
      ≤ (m.choose j : ℝ) * ((3 : ℝ) ^ j * (j.factorial : ℝ)) := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (le_of_lt hd_r) (by exact_mod_cast hdj) j).trans (pow_le_three_pow_mul_factorial j))
        (Nat.cast_nonneg _)
    _ = (3 : ℝ) ^ j * ((m.choose j : ℝ) * (j.factorial : ℝ)) := by ring
    _ ≤ (3 * (m : ℝ)) ^ j := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_pow ..).symm
private theorem sum_half_pow_Icc_le (d m : ℕ) : (∑ j ∈ Icc (d + 1) m, (1 / 2 : ℝ) ^ j) ≤ (1 / 2 : ℝ) ^ d := by
  have haux : ∀ r : ℕ, (∑ j ∈ Icc (d + 1) (d + 1 + r), (1 / 2 : ℝ) ^ j) ≤
      (1 / 2 : ℝ) ^ d - (1 / 2 : ℝ) ^ (d + 1 + r) := fun r => by
    induction r with
    | zero => simp only [Nat.add_zero]; rw [Icc_self, sum_singleton, pow_succ]; linarith
    | succ r ih =>
        rw [show Icc (d + 1) (d + 1 + (r + 1)) = insert (d + 1 + (r + 1)) (Icc (d + 1) (d + 1 + r)) by
            ext t; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp only [mem_Icc]; omega)]
        rw [show d + 1 + (r + 1) = (d + 1 + r) + 1 by omega, pow_succ] at *; linarith
  by_cases hdm : m ≤ d
  · rw [Icc_eq_empty (by omega), sum_empty]; positivity
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show d + 1 ≤ m by omega)
    linarith [haux r, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (d + 1 + r) by positivity]
/-- **Sherstov '16 Unconditional Randomized `DISJ_{k, N}` Lower Bound (`sherstov16_rand_disj_nof_lb`):**
For `8 * (81 * d)^2 < m`, `36 * m^2 * (2^(k'+1) - 1)^2 ≤ (d + 1)^2 * ℓ`, and `m * ℓ ≤ N`, any
bounded-error randomized `(k' + 2)`-party NOF protocol for `disj (k' + 2) N` satisfies
`d ≤ 3 * R.cost + 2`. -/
theorem sherstov16_rand_disj_nof_lb {k' d m ℓ N : ℕ}
    (hmd : 8 * (81 * d) ^ 2 < m) (hℓ : 36 * m ^ 2 * (2 ^ (k' + 1) - 1) ^ 2 ≤ (d + 1) ^ 2 * ℓ)
    (hmℓ : m * ℓ ≤ N) (R : RandNOFProtocol (k' + 2) (fun _ => Fin N → Bool) Bool)
    (herr : ∀ y, R.errProb (disj (k' + 2) N) y ≤ 1 / 3) : d ≤ 3 * R.cost + 2 := by
  have hm_pos : 0 < m := by omega
  have hℓ_pos : 0 < ℓ := by
    have hk1 : 1 ≤ 2 ^ (k' + 1) - 1 := by
      have : 2 ≤ 2 ^ (k' + 1) := (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) (by omega); omega
    have hlhs : 0 < 36 * m ^ 2 * (2 ^ (k' + 1) - 1) ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hm_pos 2)) (pow_pos hk1 2)
    have hprod : 0 < (d + 1) ^ 2 * ℓ := lt_of_lt_of_le hlhs hℓ
    exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hprod
  have hnot : ¬ HasApproxDegLe (sgnFn (rOr (n := m))) (2 / 3) d := fun h23 =>
    or_not_hasApproxDegLe_of_eight_sq_lt hmd (approxDeg_two_thirds_le_81_mul_one_third rOr h23)
  obtain ⟨ψ, hψL1, hψorth, hψcorr⟩ := (approxDeg_gt_iff_exists_dual (sgnFn (rOr (n := m))) (by norm_num) d).mp hnot
  let R' := randNOF_maj3 R; let MB := MultiBlock k' (Fin m) (fun _ => Fin ℓ)
  let embed : Fin (k' + 2) → (Fin m → Fin ℓ → Bool) → (Fin N → Bool) := fun _ => embedBlockToDisjCoord hℓ_pos
  let embX (x : MB) : NOFDomain (k' + 2) (fun _ => Fin N → Bool) := fun p => embed p (fun i => x i p)
  let bdisj (x : MB) (i : Fin m) : Bool := blockDisj (x i)
  let A : ℝ := ∑ r : Fin R'.numSeeds, R'.weight r * (((2 ^ m : ℕ) : ℝ) *
    ∑ x : MB, muProdProb k' (fun _ => Fin ℓ) x * ψ (bdisj x) * rSgn ((R'.proto r).eval (embX x)))
  have hA_lb : (4 / 27 : ℝ) < A := by
    let avgSgn (x : MultiBlock k' (Fin m) (fun _ => Fin ℓ)) : ℝ :=
      ∑ r : Fin R'.numSeeds, R'.weight r * rSgn ((R'.proto r).eval (embX x))
    have hA_eq : A = ((2 ^ m : ℕ) : ℝ) * ∑ x, muProdProb k' (fun _ => Fin ℓ) x * ψ (bdisj x) * avgSgn x := by
      rw [show A = ∑ x, ∑ r : Fin R'.numSeeds, ((2 ^ m : ℕ) : ℝ) *
          (muProdProb k' (fun _ => Fin ℓ) x * ψ (bdisj x) * (R'.weight r * rSgn ((R'.proto r).eval (embX x)))) by
        dsimp only [A]; rw [sum_congr rfl fun _ _ => by rw [mul_sum, mul_sum], sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring, mul_sum]
      exact sum_congr rfl fun _ _ => by dsimp only [avgSgn]; rw [mul_sum, mul_sum]
    have havg_err (x : MultiBlock k' (Fin m) (fun _ => Fin ℓ)) : |avgSgn x - rSgn (rOr (bdisj x))| ≤ 14 / 27 := by
      let t := rOr (bdisj x); have ht : disj (k' + 2) N (embX x) = t := disj_embedBlockToDisj hℓ_pos hmℓ x
      have herr' := randNOF_maj3_errProb R (disj (k' + 2) N) (embX x) (herr (embX x))
      have hdiff_eq : avgSgn x - rSgn t = (-2 * rSgn t) * R'.errProb (disj (k' + 2) N) (embX x) := by
        dsimp only [avgSgn, RandNOFProtocol.errProb]; rw [mul_sum]
        conv_lhs => rhs; rw [← one_mul (rSgn t), ← R'.weight_sum, sum_mul]
        rw [← sum_sub_distrib]; refine sum_congr rfl fun r _ => ?_; rw [ht]
        by_cases hhit : (R'.proto r).eval (embX x) = t
        · rw [hhit, ite_t rfl]; ring
        · rw [ite_f hhit, show rSgn ((R'.proto r).eval (embX x)) = -rSgn t by
            cases h1 : (R'.proto r).eval (embX x) <;> cases h2 : t <;>
              simp_all [rSgn, SherstovApproxDegreeDualCore.sgn]]; ring
      rw [hdiff_eq, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_sgn, mul_one,
        abs_of_nonneg (sum_nonneg fun r _ => by split_ifs <;> [exact le_rfl; exact R'.weight_nonneg r])]
      linarith
    let target : ℝ := ((2 ^ m : ℕ) : ℝ) * ∑ x, muProdProb k' (fun _ => Fin ℓ) x * (ψ (bdisj x) * rSgn (rOr (bdisj x)))
    have htarg_eq : target = ∑ z : Fin m → Bool, ψ z * sgnFn (rOr (n := m)) z := by
      dsimp only [target]; rw [sum_muProdProb_mul_blockDisj_fn k' hℓ_pos (fun z => ψ z * rSgn (rOr z)),
          Fintype.card_fin, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]; rfl
    have hnorm_eq : ((2 ^ m : ℕ) : ℝ) * ∑ x, muProdProb k' (fun _ => Fin ℓ) x * |ψ (bdisj x)| = 1 := by
      rw [sum_muProdProb_mul_blockDisj_fn k' hℓ_pos (fun z => |ψ z|), Fintype.card_fin, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul]; exact hψL1
    have hdiff_bd : |target - A| ≤ 14 / 27 := by
      rw [show target - A = ((2 ^ m : ℕ) : ℝ) * ∑ x, muProdProb k' (fun _ => Fin ℓ) x * ψ (bdisj x) *
          (rSgn (rOr (bdisj x)) - avgSgn x) by
        dsimp only [target]; rw [hA_eq, ← mul_sub, ← sum_sub_distrib]
        exact congrArg _ (sum_congr rfl fun _ _ => by ring), abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
      have hpt : (∑ x, |muProdProb k' (fun _ => Fin ℓ) x * ψ (bdisj x) * (rSgn (rOr (bdisj x)) - avgSgn x)|) ≤
          ∑ x, muProdProb k' (fun _ => Fin ℓ) x * |ψ (bdisj x)| * (14 / 27) := sum_le_sum fun x _ => by
        have hmu : 0 ≤ muProdProb k' (fun _ => Fin ℓ) x := prod_nonneg fun _ _ => muProb_nonneg ..
        rw [abs_mul, abs_mul, abs_of_nonneg hmu, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (havg_err x) (mul_nonneg hmu (abs_nonneg _))
      exact (mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg _)).trans
        (le_of_eq (by rw [← sum_mul, ← mul_assoc, hnorm_eq, one_mul]))
    linarith [(abs_le.mp hdiff_bd).2, htarg_eq ▸ hψcorr]
  have hγ : ((2 ^ (k' + 1) - 1 : ℕ) : ℝ) / Real.sqrt (ℓ : ℝ) ≤ ((d : ℝ) + 1) / (6 * (m : ℝ)) := by
    have hsq : (6 * (m : ℝ) * ((2 ^ (k' + 1) - 1 : ℕ) : ℝ)) ^ 2 ≤ (((d : ℝ) + 1) * Real.sqrt (ℓ : ℝ)) ^ 2 := by
      have hnat : ((6 * m * (2 ^ (k' + 1) - 1) : ℕ) : ℝ) ^ 2 ≤ (((d + 1) ^ 2 * ℓ : ℕ) : ℝ) := by
        exact_mod_cast (by calc (6 * m * (2 ^ (k' + 1) - 1)) ^ 2 = 36 * m ^ 2 * (2 ^ (k' + 1) - 1) ^ 2 := by ring
          _ ≤ (d + 1) ^ 2 * ℓ := hℓ)
      push_cast at hnat; conv_rhs => rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      simpa [mul_pow] using hnat
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hℓ_pos)) (by positivity)]
    linarith [le_of_sq_le_sq hsq (by positivity)]
  have hseed (r : Fin R'.numSeeds) :
      |((2 ^ m : ℕ) : ℝ) * ∑ x, muProdProb k' (fun _ => Fin ℓ) x * ψ (bdisj x) * rSgn ((R'.proto r).eval (embX x))| ≤
      (2 : ℝ) ^ R'.cost * (1 / 2 : ℝ) ^ d := by
    let πr := nofPull embed (R'.proto r); let Big := univ.filter fun S : Finset (Fin m) => d + 1 ≤ S.card
    have hfour (x : MB) : ((2 ^ m : ℕ) : ℝ) * ψ (bdisj x) =
        ∑ S ∈ Big, (∑ z : Fin m → Bool, ψ z * rChi S z) * ∏ i ∈ S, blockSgn (x i) := by
      conv_lhs => rhs; rw [fourier_expansion ψ (bdisj x)]
      rw [mul_sum, sum_filter]; refine sum_congr rfl fun S _ => ?_
      by_cases hS : d + 1 ≤ S.card
      · rw [ite_t hS]; dsimp only [fourierCoeff]
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]; rfl
      · rw [ite_f hS]; dsimp only [fourierCoeff]; rw [hψorth S (by omega), mul_zero, zero_mul, mul_zero]
    have hsum_eq : ((2 ^ m : ℕ) : ℝ) * ∑ x, muProdProb k' (fun _ => Fin ℓ) x * ψ (bdisj x) *
          rSgn ((R'.proto r).eval (embX x)) =
        ∑ S ∈ Big, (∑ z : Fin m → Bool, ψ z * rChi S z) * ∑ x : MB,
          muProdProb k' (fun _ => Fin ℓ) x * rSgn (πr.eval (fun p i => x i p)) * ∏ i ∈ S, blockSgn (x i) := by
      rw [mul_sum]
      simp_rw [fun x => show ((2 ^ m : ℕ) : ℝ) * (muProdProb k' (fun _ => Fin ℓ) x * ψ (bdisj x) *
          rSgn ((R'.proto r).eval (embX x))) = ∑ S ∈ Big,
          (muProdProb k' (fun _ => Fin ℓ) x * rSgn (πr.eval (fun p i => x i p))) *
          ((∑ z : Fin m → Bool, ψ z * rChi S z) * ∏ i ∈ S, blockSgn (x i)) by
        rw [show (R'.proto r).eval (embX x) = πr.eval (fun p i => x i p) by dsimp only [πr, embX]; rw [nofPull_eval],
          show ((2 ^ m : ℕ) : ℝ) * (muProdProb k' (fun _ => Fin ℓ) x * ψ (bdisj x) *
            rSgn (πr.eval (fun p i => x i p))) = (muProdProb k' (fun _ => Fin ℓ) x *
            rSgn (πr.eval (fun p i => x i p))) * (((2 ^ m : ℕ) : ℝ) * ψ (bdisj x)) by ring, hfour x, mul_sum]]
      rw [sum_comm]; exact sum_congr rfl fun _ _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [hsum_eq]
    have hcoeff_bd (S : Finset (Fin m)) : |∑ z : Fin m → Bool, ψ z * rChi S z| ≤ 1 :=
      (abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul, rChi, abs_walshChi, mul_one, hψL1]; exact le_rfl)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun S => (2 : ℝ) ^ R'.cost *
        (((d : ℝ) + 1) / (6 * (m : ℝ))) ^ S.card) fun S _ => by
      rw [abs_mul]
      have h2 := (mu_protocol_subset_parity_corr hℓ_pos πr S).trans (mul_le_mul
        (pow_le_pow_right₀ (by norm_num) ((nofPull_cost embed (R'.proto r)).trans_le (R'.cost_le r)))
        (pow_le_pow_left₀ (by positivity) hγ S.card) (by positivity) (by positivity))
      exact (mul_le_mul (hcoeff_bd S) h2 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])).trans ?_)
    have hpart : Big = (Icc (d + 1) m).biUnion (fun j => (univ : Finset (Fin m)).powersetCard j) := by
      ext S; simp only [Big, mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc, Finset.mem_powersetCard, subset_univ]
      exact ⟨fun h => ⟨S.card, ⟨h, by simpa using card_le_univ S⟩, rfl⟩, fun ⟨_, hj, h⟩ => h ▸ hj.1⟩
    rw [hpart, sum_biUnion fun a _ b _ hab => disjoint_left.mpr fun S ha hb =>
        hab ((Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)]
    refine (sum_le_sum (g := fun j => (2 : ℝ) ^ R'.cost * (1 / 2 : ℝ) ^ j) fun j hj => by
      rw [sum_congr rfl (fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]),
        sum_const, Finset.card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (m.choose j : ℝ) * ((2 : ℝ) ^ R'.cost * (((d : ℝ) + 1) / (6 * (m : ℝ))) ^ j)
          = (2 : ℝ) ^ R'.cost * ((m.choose j : ℝ) * (((d : ℝ) + 1) / (6 * (m : ℝ))) ^ j) := by ring
        _ ≤ (2 : ℝ) ^ R'.cost * ((3 * (m : ℝ) / ((d : ℝ) + 1)) ^ j * (((d : ℝ) + 1) / (6 * (m : ℝ))) ^ j) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (choose_le_three_mul_div_pow (mem_Icc.mp hj).1) (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ R'.cost * (1 / 2 : ℝ) ^ j := by
            rw [← mul_pow]; have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm_pos
            have hdne : (d : ℝ) + 1 ≠ 0 := by positivity
            rw [show (3 * (m : ℝ) / ((d : ℝ) + 1)) * (((d : ℝ) + 1) / (6 * (m : ℝ))) = 1 / 2 by
              field_simp [hmne, hdne]; norm_num]).trans ?_
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_half_pow_Icc_le d m) (by positivity)
  have hA_ub : A ≤ (2 : ℝ) ^ (3 * R.cost) * (1 / 2 : ℝ) ^ d := by
    have h1 := sum_le_sum (s := (univ : Finset (Fin R'.numSeeds)))
      (g := fun r => R'.weight r * ((2 : ℝ) ^ R'.cost * (1 / 2 : ℝ) ^ d))
      fun r _ => mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hseed r)) (R'.weight_nonneg r)
    rw [← sum_mul, R'.weight_sum, one_mul] at h1; exact h1
  have hpow_nat : 2 ^ (d + 2) < 2 ^ (3 * R.cost + 5) := by
    have hmul := mul_lt_mul_of_pos_right (hA_lb.trans_le hA_ub) (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)
    rw [mul_assoc, show (1 / 2 : ℝ) ^ d * (2 : ℝ) ^ d = 1 by rw [← mul_pow]; norm_num, mul_one] at hmul
    exact_mod_cast (by push_cast [Nat.pow_add]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (3 * R.cost) by positivity] :
      ((2 ^ (d + 2) : ℕ) : ℝ) < ((2 ^ (3 * R.cost + 5) : ℕ) : ℝ))
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_nat; omega
/-- Clean `Ω((N / 4^k)^{1/4})` polynomial-parameter form of `sherstov16_rand_disj_nof_lb`. -/
theorem sherstov16_rand_disj_nof_lb_fourthRoot {k' t N : ℕ} (hN : 10 ^ 18 * t ^ 4 * (2 ^ (k' + 1) - 1) ^ 2 ≤ N)
    (R : RandNOFProtocol (k' + 2) (fun _ => Fin N → Bool) Bool) (herr : ∀ y, R.errProb (disj (k' + 2) N) y ≤ 1 / 3) :
    t ≤ R.cost := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact Nat.zero_le _
  · let d := 3 * t; let m := 8 * (81 * d) ^ 2 + 1; let ℓ := 36 * (157465 * t) ^ 2 * (2 ^ (k' + 1) - 1) ^ 2
    have hℓ : 36 * m ^ 2 * (2 ^ (k' + 1) - 1) ^ 2 ≤ (d + 1) ^ 2 * ℓ := by
      have hm_le : m ≤ (3 * t + 1) * (157465 * t) := by dsimp only [m, d]; nlinarith
      exact (by nlinarith [Nat.pow_le_pow_left hm_le 2] :
        36 * m ^ 2 * (2 ^ (k' + 1) - 1) ^ 2 ≤ 36 * ((3 * t + 1) * (157465 * t)) ^ 2 * (2 ^ (k' + 1) - 1) ^ 2).trans
        (le_of_eq (by dsimp only [ℓ, d]; ring))
    have hmℓ : m * ℓ ≤ N := by
      have hm2 : m ≤ 472395 * t ^ 2 := by dsimp only [m, d]; nlinarith
      have hc : 472395 * 36 * 157465 ^ 2 ≤ 10 ^ 18 := by norm_num
      calc m * ℓ ≤ (472395 * t ^ 2) * ℓ := Nat.mul_le_mul_right _ hm2
        _ = (472395 * 36 * 157465 ^ 2) * t ^ 4 * (2 ^ (k' + 1) - 1) ^ 2 := by dsimp only [ℓ]; ring
        _ ≤ 10 ^ 18 * t ^ 4 * (2 ^ (k' + 1) - 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
        _ ≤ N := hN
    have hd := sherstov16_rand_disj_nof_lb (Nat.lt_succ_self _) hℓ hmℓ R herr; dsimp only [d] at hd; omega

/-! ## Section 4: Finite Directional Derivatives, Dyadic Basis, & Sherstov '14 NOF Bounds -/
/-- Single-coordinate finite directional derivative `(f(x) - f(x ⊕ eᵢ)) / 2` on `{0, 1}^n`. -/
noncomputable def dirDeriv {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (f x - f (Function.update x i (!x i))) / 2
/-- Iterated finite directional derivative over a coordinate subset `I : Finset (Fin n)`. -/
noncomputable def iterDirDeriv {n : ℕ} (I : Finset (Fin n)) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  ∑ J ∈ I.powerset, (-1 : ℝ) ^ J.card * f (fun i => if i ∈ J then !x i else x i) / (2 : ℝ) ^ I.card
/-- On a singleton `{i}`, `iterDirDeriv` reduces to `dirDeriv i`. -/
theorem iterDirDeriv_singleton {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    iterDirDeriv {i} f x = dirDeriv i f x := by
  have hps : ({i} : Finset (Fin n)).powerset = {∅, {i}} := by
    ext J; simp only [mem_powerset, mem_insert, mem_singleton, subset_singleton_iff]
  have hne : (∅ : Finset (Fin n)) ∉ ({({i} : Finset (Fin n))} : Finset (Finset (Fin n))) := by simp
  dsimp only [iterDirDeriv, dirDeriv]; rw [hps, sum_insert hne, sum_singleton]
  simp only [Finset.card_empty, pow_zero, one_mul, card_singleton, pow_one, notMem_empty, ↓reduceIte]
  have h0 : (fun j => if j ∈ ({i} : Finset (Fin n)) then !x j else x j) = Function.update x i (!x i) := by
    funext j; by_cases hj : j = i <;> simp [hj]
  rw [h0]; ring
private theorem walshChi_flip_finset {n : ℕ} (J S : Finset (Fin n)) (x : Fin n → Bool) :
    rChi S (fun j => if j ∈ J then !x j else x j) = (∏ j ∈ J, if j ∈ S then (-1 : ℝ) else 1) * rChi S x := by
  have hsgn_not (b : Bool) : rSgn (!b) = -rSgn b := by
    cases b <;> norm_num [rSgn, SherstovApproxDegreeDualCore.sgn]
  have hL : rChi S (fun j => if j ∈ J then !x j else x j) =
      ∏ j : Fin n, if j ∈ S then rSgn (if j ∈ J then !x j else x j) else 1 := by
    rw [rChi, ← prod_filter]; exact prod_congr (by ext j; simp) fun _ _ => rfl
  have hR : rChi S x = ∏ j : Fin n, if j ∈ S then rSgn (x j) else 1 := by
    rw [rChi, ← prod_filter]; exact prod_congr (by ext j; simp) fun _ _ => rfl
  have hM : (∏ j ∈ J, if j ∈ S then (-1 : ℝ) else 1) =
      ∏ j : Fin n, if j ∈ J then (if j ∈ S then (-1 : ℝ) else 1) else 1 := by
    rw [← prod_filter (fun j : Fin n => j ∈ J) (fun j => if j ∈ S then (-1 : ℝ) else 1)]
    exact prod_congr (by ext j; simp) fun _ _ => rfl
  rw [hL, hR, hM, ← prod_mul_distrib]; refine prod_congr rfl fun j _ => ?_
  by_cases hjJ : j ∈ J <;> by_cases hjS : j ∈ S <;> simp [hjJ, hjS, hsgn_not]
/-- Action of `iterDirDeriv I` on Walsh characters `walshChi S`: annihilates unless `I ⊆ S`. -/
theorem iterDirDeriv_walshChi {n : ℕ} (I S : Finset (Fin n)) (x : Fin n → Bool) : iterDirDeriv I (rChi S) x =
    if I ⊆ S then rChi S x else 0 := by
  dsimp only [iterDirDeriv]; rw [← sum_div]
  have hsum : (∑ J ∈ I.powerset, (-1 : ℝ) ^ J.card * rChi S (fun j => if j ∈ J then !x j else x j)) =
      (∏ j ∈ I, (1 + (-1 : ℝ) * (if j ∈ S then (-1 : ℝ) else 1))) * rChi S x := by
    have hpt (J : Finset (Fin n)) : (-1 : ℝ) ^ J.card * rChi S (fun j => if j ∈ J then !x j else x j) =
        (∏ j ∈ J, (-1 : ℝ) * (if j ∈ S then (-1 : ℝ) else 1)) * rChi S x := by
      rw [walshChi_flip_finset, prod_mul_distrib, prod_const]; ring
    simp_rw [hpt, ← sum_mul, prod_one_add]
  rw [hsum]
  by_cases hIS : I ⊆ S
  · rw [ite_t hIS]
    have h2 : (∏ j ∈ I, (1 + (-1 : ℝ) * (if j ∈ S then (-1 : ℝ) else 1))) = (2 : ℝ) ^ I.card := by
      rw [prod_congr rfl (fun j hj =>
        show (1 + (-1 : ℝ) * (if j ∈ S then (-1 : ℝ) else 1)) = 2 by rw [ite_t (hIS hj)]; norm_num),
        prod_const]
    rw [h2]; field_simp
  · rw [ite_f hIS]
    obtain ⟨j₀, hj₀I, hj₀S⟩ := not_subset.mp hIS; rw [prod_eq_zero hj₀I (by simp [hj₀S]), zero_mul, zero_div]
/-- Exact Walsh–Fourier characterization of `iterDirDeriv I`. -/
theorem fourierCoeff_iterDirDeriv {n : ℕ} (I : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (iterDirDeriv I f) S = if I ⊆ S then fourierCoeff f S else 0 := by
  have hrew : (∑ x : Fin n → Bool, iterDirDeriv I f x * rChi S x) =
      ((2 : ℝ) ^ I.card)⁻¹ * (∏ j ∈ I, (1 + (-1 : ℝ) * (if j ∈ S then (-1 : ℝ) else 1))) *
        ∑ y : Fin n → Bool, f y * rChi S y := by
    have hpt (x : Fin n → Bool) : iterDirDeriv I f x * rChi S x = ∑ J ∈ I.powerset, ((2 : ℝ) ^ I.card)⁻¹ *
          ((-1 : ℝ) ^ J.card * (f (fun j => if j ∈ J then !x j else x j) * rChi S x)) := by
      dsimp only [iterDirDeriv]; rw [← sum_div, div_eq_inv_mul, mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    simp_rw [hpt]; rw [sum_comm]; rw [sum_congr rfl fun J _ => (mul_sum _ _ _).symm, ← mul_sum]
    have hJ (J : Finset (Fin n)) : (∑ x : Fin n → Bool, (-1 : ℝ) ^ J.card *
          (f (fun j => if j ∈ J then !x j else x j) * rChi S x)) =
        (∏ j ∈ J, (-1 : ℝ) * (if j ∈ S then (-1 : ℝ) else 1)) * ∑ y : Fin n → Bool, f y * rChi S y := by
      let flipJ : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun x j => if j ∈ J then !x j else x j
          invFun := fun x j => if j ∈ J then !x j else x j
          left_inv := fun x => funext fun j => by by_cases h : j ∈ J <;> simp [h]
          right_inv := fun x => funext fun j => by by_cases h : j ∈ J <;> simp [h] }
      have hflip (x : Fin n → Bool) : rChi S x = (∏ j ∈ J, if j ∈ S then (-1 : ℝ) else 1) * rChi S (flipJ x) := by
        have h1 := walshChi_flip_finset J S (flipJ x)
        have hfl : (fun j => if j ∈ J then !flipJ x j else flipJ x j) = x := flipJ.left_inv x
        rw [hfl] at h1; exact h1
      rw [show (∑ x : Fin n → Bool, (-1 : ℝ) ^ J.card * (f (fun j => if j ∈ J then !x j else x j) * rChi S x)) =
          (∏ j ∈ J, (-1 : ℝ) * (if j ∈ S then (-1 : ℝ) else 1)) *
            ∑ y : Fin n → Bool, f (flipJ y) * rChi S (flipJ y) by
        rw [mul_sum]; refine sum_congr rfl fun x _ => ?_; rw [hflip x, prod_mul_distrib, prod_const]
        dsimp only [flipJ, Equiv.coe_fn_mk]; ring]
      rw [Fintype.sum_equiv flipJ _ (fun y => f y * rChi S y)
        (fun _ => rfl)]
    simp_rw [hJ, ← sum_mul, prod_one_add, ← mul_assoc]
  dsimp only [fourierCoeff]; rw [hrew]
  by_cases hIS : I ⊆ S
  · rw [ite_t hIS]
    have h2 : (∏ j ∈ I, (1 + (-1 : ℝ) * (if j ∈ S then (-1 : ℝ) else 1))) = (2 : ℝ) ^ I.card := by
      rw [prod_congr rfl (fun j hj =>
        show (1 + (-1 : ℝ) * (if j ∈ S then (-1 : ℝ) else 1)) = 2 by rw [ite_t (hIS hj)]; norm_num),
        prod_const]
    rw [h2, inv_mul_cancel₀ (by positivity), one_mul]
  · rw [ite_f hIS]; obtain ⟨j₀, hj₀I, hj₀S⟩ := not_subset.mp hIS
    rw [prod_eq_zero hj₀I (by simp [hj₀S]), mul_zero, zero_mul, mul_zero]
/-- An iterated directional derivative of order `> d` annihilates every degree-`≤ d` function. -/
theorem iterDirDeriv_eq_zero_of_deg_lt {n d : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ S : Finset (Fin n), d < S.card → fourierCoeff f S = 0)
    {I : Finset (Fin n)} (hI : d < I.card) (x : Fin n → Bool) : iterDirDeriv I f x = 0 := by
  rw [fourier_expansion (iterDirDeriv I f) x]; refine sum_eq_zero fun S _ => ?_; rw [fourierCoeff_iterDirDeriv]
  by_cases hIS : I ⊆ S
  · rw [ite_t hIS, hf S (lt_of_lt_of_le hI (card_le_card hIS)), zero_mul]
  · rw [ite_f hIS, zero_mul]
/-- **Markov Univariate Degree Lower Bound (Rao–Yehudayoff Theorem 2.3):**
If `1 ≤ m`, `0 ≤ ε`, `2 * ε < 1`, `|P(j)| ≤ ε` for all `j < m`, and `|1 - P(m)| ≤ ε`, then
`m * (1 - 2 * ε) ≤ 6 * P.natDegree ^ 2`. -/
theorem approx_or_univariate_deg_lb {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (_hε0 : 0 ≤ ε) (_hε : 2 * ε < 1)
    (P : Polynomial ℝ) (h0 : ∀ j : ℕ, j < m → |P.eval (j : ℝ)| ≤ ε) (h1 : |1 - P.eval (m : ℝ)| ≤ ε) :
    (m : ℝ) * (1 - 2 * ε) ≤ 6 * (P.natDegree : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (Nat.cast_nonneg m)) P.continuous.abs.continuousOn
  let M : ℝ := |P.eval t₀|
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hP_bd : ∀ t ∈ Set.Icc (0 : ℝ) (m : ℝ), |P.eval t| ≤ M := fun t ht => ht₀_max ht
  have hmvt : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) (m : ℝ) → b ∈ Set.Icc (0 : ℝ) (m : ℝ) → a ≤ b →
      |P.eval b - P.eval a| ≤ (4 * (P.natDegree : ℝ) ^ 2 / (m : ℝ) * M) * (b - a) := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => P.eval x)
        (fun x => (Polynomial.derivative P).eval x) hlt P.continuous.continuousOn (fun x _ => P.hasDerivAt x)
      have hcm : c ∈ Set.Icc (0 : ℝ) (m : ℝ) := ⟨ha.1.trans (le_of_lt hc.1), (le_of_lt hc.2).trans hb.2⟩
      have hmk := markov_deriv_bound_Icc_zero (le_refl P.natDegree) hm_pos hM_nn hP_bd c hcm
      have hba : 0 < b - a := sub_pos.mpr hlt
      rw [eq_div_iff (ne_of_gt hba)] at hslope; rw [← hslope, abs_mul, abs_of_pos hba]
      exact mul_le_mul_of_nonneg_right hmk (le_of_lt hba)
  let f := Nat.floor t₀; let k₀ : ℕ := if t₀ - (f : ℝ) ≤ 1 / 2 then f else f + 1
  have hf_le : f ≤ m := Nat.floor_le_of_le (by exact_mod_cast ht₀_mem.2)
  have hk₀_le : k₀ ≤ m := by
    dsimp only [k₀]; split_ifs with h
    · exact hf_le
    · by_cases hfm : f = m
      · exfalso; subst hfm; linarith [le_antisymm ht₀_mem.2 (Nat.floor_le ht₀_mem.1)]
      · omega
  have hk₀_dist : (t₀ ≤ (k₀ : ℝ) ∧ (k₀ : ℝ) - t₀ ≤ 1 / 2) ∨ ((k₀ : ℝ) ≤ t₀ ∧ t₀ - (k₀ : ℝ) ≤ 1 / 2) := by
    have hfl := Nat.floor_le ht₀_mem.1; have hflt := Nat.lt_floor_add_one t₀
    dsimp only [k₀]; split_ifs with h
    · exact Or.inr ⟨hfl, h⟩
    · exact Or.inl ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hk₀_mem : (k₀ : ℝ) ∈ Set.Icc (0 : ℝ) (m : ℝ) := ⟨Nat.cast_nonneg _, by exact_mod_cast hk₀_le⟩
  have hPk₀ : |P.eval (k₀ : ℝ)| ≤ 1 + ε := by
    rcases lt_or_eq_of_le hk₀_le with hlt | hkm
    · exact (h0 k₀ hlt).trans (by linarith)
    · rw [hkm]; have := abs_le.mp h1; rw [abs_le]; constructor <;> linarith
  let q : ℝ := 4 * (P.natDegree : ℝ) ^ 2 / (m : ℝ)
  have hM_le : M ≤ 1 + ε + (q / 2) * M := by
    have hdiff : |P.eval t₀ - P.eval (k₀ : ℝ)| ≤ (q / 2) * M := by
      have hqnn : 0 ≤ q := by dsimp only [q]; positivity
      rcases hk₀_dist with ⟨hle, hd⟩ | ⟨hle, hd⟩
      · rw [abs_sub_comm]
        have hmv : |P.eval (k₀ : ℝ) - P.eval t₀| ≤ (q * M) * ((k₀ : ℝ) - t₀) := hmvt ht₀_mem hk₀_mem hle
        nlinarith [mul_nonneg hqnn hM_nn]
      · have hmv : |P.eval t₀ - P.eval (k₀ : ℝ)| ≤ (q * M) * (t₀ - (k₀ : ℝ)) := hmvt hk₀_mem ht₀_mem hle
        nlinarith [mul_nonneg hqnn hM_nn]
    have htri : M ≤ |P.eval (k₀ : ℝ)| + |P.eval t₀ - P.eval (k₀ : ℝ)| := by
      simpa [M] using abs_add_le (P.eval (k₀ : ℝ)) (P.eval t₀ - P.eval (k₀ : ℝ))
    linarith
  have hjump : 1 - 2 * ε ≤ q * M := by
    have h12 : 1 - 2 * ε ≤ |P.eval (m : ℝ) - P.eval ((m - 1 : ℕ) : ℝ)| := by
      have hm1 := h0 (m - 1) (by omega)
      linarith [(abs_le.mp h1).2, (abs_le.mp hm1).2, le_abs_self (P.eval (m : ℝ) - P.eval ((m - 1 : ℕ) : ℝ))]
    have hmv := hmvt ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.sub_le m 1⟩
      ⟨Nat.cast_nonneg _, le_rfl⟩ (by exact_mod_cast Nat.sub_le m 1)
    rw [show (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 by rw [Nat.cast_sub hm, Nat.cast_one]; ring, mul_one] at hmv
    exact h12.trans hmv
  by_contra hlt; push Not at hlt
  have hq_lt : q < (2 / 3) * (1 - 2 * ε) := by dsimp only [q]; rw [div_lt_iff₀ hm_pos]; linarith
  have hqnn : 0 ≤ q := by dsimp only [q]; positivity
  nlinarith [mul_le_mul_of_nonneg_left hjump (show 0 ≤ 1 - q / 2 by linarith), mul_le_mul_of_nonneg_left hM_le hqnn]
/-- Strict lower bound `2^(clog 2 n - 1) < n` for `1 < n`. -/
theorem pow_clog_pred_lt {n : ℕ} (hn : 1 < n) : 2 ^ (Nat.clog 2 n - 1) < n := by
  by_contra h
  have hle := (Nat.clog_le_iff_le_pow (by decide)).mpr (not_lt.mp h)
  have hpos := Nat.clog_pos (by decide : 1 < 2) hn; omega
/-- Smallest power of `2` at least `n` (equals `1` for `n ≤ 1`). -/
def ceilPow2 (n : ℕ) : ℕ := if n ≤ 1 then 1 else 2 ^ Nat.clog 2 n
private theorem ceilPow2_pos (n : ℕ) : 0 < ceilPow2 n := by dsimp only [ceilPow2]; split_ifs <;> positivity
private theorem le_ceilPow2 (n : ℕ) : n ≤ ceilPow2 n := by
  dsimp only [ceilPow2]; split_ifs with h <;> [exact h; exact Nat.le_pow_clog (by decide) n]
private theorem ceilPow2_lt_two_mul {n : ℕ} (hn : 1 ≤ n) : ceilPow2 n ≤ 2 * n := by
  dsimp only [ceilPow2]; split_ifs with h
  · omega
  · have hlt : 1 < n := by omega
    have hcl := Nat.clog_pos (by decide : 1 < 2) hlt; have h2 := pow_clog_pred_lt hlt
    rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega, pow_succ']; omega
private theorem ceilPow2_dvd_pow2 {n R : ℕ} (hn : n ≤ 2 ^ R) : ceilPow2 n ∣ 2 ^ R := by
  dsimp only [ceilPow2]
  split_ifs with h <;> [exact one_dvd _; exact Nat.pow_dvd_pow 2 ((Nat.clog_le_iff_le_pow (by decide)).mpr hn)]
/-- Rao–Yehudayoff dyadic binomial basis polynomial `b_i(x)` of degree `i`. -/
noncomputable def dyadicBinom (i m : ℕ) : Polynomial ℝ := if i = 0 then 1
  else Polynomial.C ((2 : ℝ) ^ i / ((i.factorial : ℝ) * ((m : ℝ) / (ceilPow2 i : ℝ)) ^ i)) *
    ∏ s ∈ range i, (Polynomial.X - Polynomial.C ((s : ℝ) * ((m : ℝ) / (ceilPow2 i : ℝ))))
private theorem prod_linear_monic_and_deg (s : Finset ℕ) (g : ℕ → ℝ) :
    (∏ k ∈ s, (Polynomial.X - Polynomial.C (g k))).Monic ∧
    (∏ k ∈ s, (Polynomial.X - Polynomial.C (g k))).natDegree = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [prod_insert ha, Finset.card_insert_of_notMem ha]
      have hm : (Polynomial.X - Polynomial.C (g a)).Monic := Polynomial.monic_X_sub_C _
      exact ⟨hm.mul ih.1, by rw [hm.natDegree_mul ih.1, Polynomial.natDegree_X_sub_C, ih.2, Nat.add_comm]⟩
private theorem dyadicBinom_natDegree_and_coeff {i m : ℕ} (hm : 1 ≤ m) :
    (dyadicBinom i m).natDegree = i ∧ (dyadicBinom i m).coeff i ≠ 0 := by
  by_cases hi : i = 0
  · subst hi; simp [dyadicBinom]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hI_pos : (0 : ℝ) < (ceilPow2 i : ℝ) := by exact_mod_cast ceilPow2_pos i
    let c : ℝ := (2 : ℝ) ^ i / ((i.factorial : ℝ) * ((m : ℝ) / (ceilPow2 i : ℝ)) ^ i)
    have hc_ne : c ≠ 0 := by dsimp only [c]; positivity
    let p := ∏ s ∈ range i, (Polynomial.X - Polynomial.C ((s : ℝ) * ((m : ℝ) / (ceilPow2 i : ℝ))))
    have hmp := prod_linear_monic_and_deg (range i) (fun s => (s : ℝ) * ((m : ℝ) / (ceilPow2 i : ℝ)))
    have hp_deg : p.natDegree = i := by simpa [p, card_range] using hmp.2
    refine ⟨by simpa [dyadicBinom, hi, c, p] using (Polynomial.natDegree_C_mul hc_ne (p := p)).trans hp_deg, ?_⟩
    rw [dyadicBinom, ite_f hi]; change (Polynomial.C c * p).coeff i ≠ 0
    rw [Polynomial.coeff_C_mul, ← hp_deg, hmp.1.coeff_natDegree, mul_one]; exact hc_ne
private theorem prod_range_sub_eq_descFactorial (K i : ℕ) (hiK : i ≤ K) :
    (∏ s ∈ range i, ((K - s : ℕ) : ℝ)) = (Nat.descFactorial K i : ℝ) := by
  induction i with
  | zero => simp
  | succ r ih => rw [prod_range_succ, ih (Nat.le_of_succ_le hiK), Nat.descFactorial_succ]; push_cast; ring
/-- **Rao–Yehudayoff Lemma 3.1:** `|(dyadicBinom i m).eval x| ≤ 8^i` for `i ≤ m` and `x ∈ [0, m]`. -/
theorem dyadicBinom_abs_le {i m : ℕ} (hm : 1 ≤ m) (_him : i ≤ m) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (m : ℝ)) :
    |(dyadicBinom i m).eval x| ≤ (8 : ℝ) ^ i := by
  by_cases hi : i = 0
  · subst hi; norm_num [dyadicBinom]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hI_pos : (0 : ℝ) < (ceilPow2 i : ℝ) := by exact_mod_cast ceilPow2_pos i
    have hfac_pos : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
    let u : ℝ := x * (ceilPow2 i : ℝ) / (m : ℝ)
    have hu_nn : 0 ≤ u := by dsimp only [u]; have := hx.1; positivity
    have hu_le : u ≤ (ceilPow2 i : ℝ) := by dsimp only [u]; rw [div_le_iff₀ hm_pos]; nlinarith [hx.2]
    have heval : (dyadicBinom i m).eval x = ((2 : ℝ) ^ i / (i.factorial : ℝ)) * ∏ s ∈ range i, (u - (s : ℝ)) := by
      dsimp only [dyadicBinom]; rw [ite_f hi, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hfac (s : ℕ) : (Polynomial.X - Polynomial.C ((s : ℝ) * ((m : ℝ) / (ceilPow2 i : ℝ)))).eval x =
          ((m : ℝ) / (ceilPow2 i : ℝ)) * (u - (s : ℝ)) := by
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        dsimp only [u]; field_simp [ne_of_gt hm_pos, ne_of_gt hI_pos]
      rw [prod_congr rfl fun s _ => hfac s, prod_mul_distrib, prod_const, card_range]
      field_simp [ne_of_gt hm_pos, ne_of_gt hI_pos, ne_of_gt hfac_pos]
    rw [heval, abs_mul, abs_of_pos (by positivity), abs_prod]
    by_cases hui : u ≤ (i : ℝ)
    · have hprod : (∏ s ∈ range i, |u - (s : ℝ)|) ≤ (i : ℝ) ^ i :=
        (prod_le_prod₀ (g := fun _ => (i : ℝ)) (fun _ _ => abs_nonneg _) fun s hs => by
          have hs' : (s : ℝ) ≤ (i : ℝ) := by exact_mod_cast le_of_lt (mem_range.mp hs)
          rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) s]).trans (by rw [prod_const, card_range])
      calc ((2 : ℝ) ^ i / (i.factorial : ℝ)) * (∏ s ∈ range i, |u - (s : ℝ)|)
          ≤ ((2 : ℝ) ^ i / (i.factorial : ℝ)) * ((3 : ℝ) ^ i * (i.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hprod.trans (pow_le_three_pow_mul_factorial i)) (by positivity)
        _ = (6 : ℝ) ^ i := by field_simp [ne_of_gt hfac_pos]; rw [← mul_pow]; norm_num
        _ ≤ (8 : ℝ) ^ i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
    · have hui' : (i : ℝ) < u := lt_of_not_ge hui; let K := ceilPow2 i; have hiK : i ≤ K := le_ceilPow2 i
      have hprod_desc : (∏ s ∈ range i, |u - (s : ℝ)|) ≤ (i.factorial : ℝ) * (K.choose i : ℝ) := by
        refine (prod_le_prod₀ (g := fun s => ((K - s : ℕ) : ℝ)) (fun _ _ => abs_nonneg _) fun s hs => by
          have hsi := mem_range.mp hs; have hs' : (s : ℝ) < (i : ℝ) := by exact_mod_cast hsi
          rw [abs_of_nonneg (by linarith), Nat.cast_sub (le_trans (le_of_lt hsi) hiK)]; linarith).trans (le_of_eq ?_)
        rw [prod_range_sub_eq_descFactorial K i hiK, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      have hch_le : (K.choose i : ℝ) ≤ (2 : ℝ) ^ K := by
        exact_mod_cast (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega) : i ∈ _)).trans_eq
          (Nat.sum_range_choose K)
      calc ((2 : ℝ) ^ i / (i.factorial : ℝ)) * (∏ s ∈ range i, |u - (s : ℝ)|)
          ≤ (2 : ℝ) ^ i * (K.choose i : ℝ) := (mul_le_mul_of_nonneg_left hprod_desc (by positivity)).trans_eq
            (by field_simp [ne_of_gt hfac_pos])
        _ ≤ (2 : ℝ) ^ i * (2 : ℝ) ^ (2 * i) := mul_le_mul_of_nonneg_left (hch_le.trans
            (pow_le_pow_right₀ (by norm_num) (ceilPow2_lt_two_mul (Nat.pos_of_ne_zero hi)))) (by positivity)
        _ = (8 : ℝ) ^ i := by rw [← pow_add, show i + 2 * i = 3 * i by ring, pow_mul]; norm_num
private def boolTrueCount {j : ℕ} (Y : Fin j → Bool) : ℕ := (univ.filter fun s : Fin j => Y s = true).card
private theorem sum_pow_eq_sum_pi {α : Type*} [Fintype α] (g : α → ℝ) :
    ∀ r : ℕ, (∑ s : α, g s) ^ r = ∑ f : Fin r → α, ∏ a : Fin r, g (f a)
  | 0 => by simp
  | r + 1 => by
      rw [pow_succ, sum_pow_eq_sum_pi g r, sum_mul]
      let eFin : (Fin (r + 1) → α) ≃ α × (Fin r → α) :=
        { toFun := fun f => (f 0, fun i => f i.succ), invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i, right_inv := fun ⟨_, _⟩ => rfl }
      rw [Fintype.sum_equiv eFin _ (fun p => g p.1 * ∏ a : Fin r, g (p.2 a))
        (fun f => by dsimp only [eFin, Equiv.coe_fn_mk]; exact Fin.prod_univ_succ (fun a => g (f a))),
        Fintype.sum_prod_type, sum_comm]
      exact sum_congr rfl fun _ _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
private theorem sum_pow_boolTrueCount_mul_walshChi {j r : ℕ} (hrj : r < j) :
    (∑ Y : Fin j → Bool, ((boolTrueCount Y : ℝ) ^ r) * rChi univ Y) = 0 := by
  have hind (Y : Fin j → Bool) : (boolTrueCount Y : ℝ) = ∑ s : Fin j, if Y s = true then (1 : ℝ) else 0 := by
    rw [boolTrueCount, card_filter, Nat.cast_sum]; exact sum_congr rfl fun _ _ => by split_ifs <;> simp
  simp_rw [hind, sum_pow_eq_sum_pi]; simp_rw [sum_mul]; rw [sum_comm]; refine sum_eq_zero fun f _ => ?_
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Fin j, s₀ ∉ Set.range f := by
    by_contra h; push Not at h
    have hle := Fintype.card_le_of_surjective f fun s => h s; simp only [Fintype.card_fin] at hle; omega
  let flip : (Fin j → Bool) ≃ (Fin j → Bool) :=
    { toFun := fun Y s => if s = s₀ then !Y s else Y s, invFun := fun Y s => if s = s₀ then !Y s else Y s
      left_inv := fun _ => funext fun s => by by_cases h : s = s₀ <;> simp [h]
      right_inv := fun _ => funext fun s => by by_cases h : s = s₀ <;> simp [h] }
  have heq : (∑ Y : Fin j → Bool, (∏ a : Fin r, if Y (f a) = true then (1 : ℝ) else 0) * rChi univ Y) =
      -∑ Y : Fin j → Bool, (∏ a : Fin r, if Y (f a) = true then (1 : ℝ) else 0) * rChi univ Y := by
    conv_lhs => rw [← Fintype.sum_equiv flip _ (fun Y => (∏ a : Fin r, if Y (f a) = true then (1 : ℝ) else 0) *
        rChi univ Y) (fun _ => rfl)]
    rw [← sum_neg_distrib]; refine sum_congr rfl fun Y _ => ?_
    have hfa : (∏ a : Fin r, if flip Y (f a) = true then (1 : ℝ) else 0) =
        ∏ a : Fin r, if Y (f a) = true then (1 : ℝ) else 0 :=
      prod_congr rfl fun a _ => by have hne : f a ≠ s₀ := fun h => hs₀ ⟨a, h⟩; simp [flip, hne]
    have hchi : rChi univ (flip Y) = -rChi univ Y := by
      have h1 := walshChi_flip_finset ({s₀} : Finset (Fin j)) univ Y; simpa [flip, mem_singleton] using h1
    rw [hfa, hchi]; ring
  linarith
private theorem sum_poly_boolTrueCount_mul_walshChi {j : ℕ} (P : Polynomial ℝ) (hP : P.natDegree < j) :
    (∑ Y : Fin j → Bool, P.eval (boolTrueCount Y : ℝ) * rChi univ Y) = 0 := by
  have hev (Y : Fin j → Bool) : P.eval (boolTrueCount Y : ℝ) * rChi univ Y =
      ∑ r ∈ P.support, P.coeff r * ((boolTrueCount Y : ℝ) ^ r * rChi univ Y) := by
    conv_lhs => lhs; rw [P.as_sum_support, Polynomial.eval_finsetSum]
    rw [sum_mul]
    exact sum_congr rfl fun r _ => by rw [Polynomial.eval_monomial]; ring
  simp_rw [hev]; rw [sum_comm]; refine sum_eq_zero fun r hr => ?_
  rw [← mul_sum,
      sum_pow_boolTrueCount_mul_walshChi (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp r hr) hP), mul_zero]
private theorem ceilPow2_eq_of_between {j i : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) (hiJ : i ≤ ceilPow2 j) :
    ceilPow2 i = ceilPow2 j := by
  by_cases hj1 : j ≤ 1
  · have : j = 1 := by omega
    subst this; have : i = 1 := by simp [ceilPow2] at hiJ; omega
    subst this; rfl
  · have hj_gt : 1 < j := by omega
    have hc_eq : ceilPow2 j = 2 ^ Nat.clog 2 j := by dsimp only [ceilPow2]; exact ite_f hj1
    have hpred : 2 ^ (Nat.clog 2 j - 1) < i := lt_of_lt_of_le (pow_clog_pred_lt hj_gt) hji
    have hclog_lo : Nat.clog 2 j - 1 < Nat.clog 2 i := (Nat.lt_clog_iff_pow_lt (by decide)).mpr hpred
    have hclog_hi : Nat.clog 2 i ≤ Nat.clog 2 j := (Nat.clog_le_iff_le_pow (by decide)).mpr (hc_eq ▸ hiJ)
    have hclog : Nat.clog 2 i = Nat.clog 2 j := by omega
    dsimp only [ceilPow2]; rw [ite_f (by omega : ¬ i ≤ 1), ite_f hj1, hclog]
/-- **Rao–Yehudayoff Lemma 3.2:** Exact dyadic-basis expectation behavior on `{0, 1}^j`. -/
theorem dyadicBinom_expect_eq {i j m : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) (_hjm : j ≤ m) (him : i ≤ m) : let J := ceilPow2 j
    let E := ((2 ^ j : ℕ) : ℝ)⁻¹ * ∑ Y : Fin j → Bool,
      (dyadicBinom i m).eval ((boolTrueCount Y : ℝ) * (m : ℝ) / (J : ℝ)) * rChi univ Y
    (i < j → E = 0) ∧ (j < i → i ≤ J → E = 0) ∧ (i = j → |E| = 1) ∧ (J < i → |E| ≤ (8 : ℝ) ^ i) := by
  intro J E
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast ceilPow2_pos j
  have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  refine ⟨fun hij => ?_, fun hji hiJ => ?_, fun hij => ?_, fun _ => ?_⟩
  · let Q : Polynomial ℝ := (dyadicBinom i m).comp (Polynomial.C ((m : ℝ) / (J : ℝ)) * Polynomial.X)
    have hQdeg : Q.natDegree < j := by
      have h1 : Q.natDegree ≤ (dyadicBinom i m).natDegree *
          (Polynomial.C ((m : ℝ) / (J : ℝ)) * Polynomial.X).natDegree := Polynomial.natDegree_comp_le
      have h2 : (Polynomial.C ((m : ℝ) / (J : ℝ)) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      have h3 := (dyadicBinom_natDegree_and_coeff (i := i) hm).1; nlinarith
    have hQev (Y : Fin j → Bool) : Q.eval (boolTrueCount Y : ℝ) =
        (dyadicBinom i m).eval ((boolTrueCount Y : ℝ) * (m : ℝ) / (J : ℝ)) := by
      dsimp only [Q]; rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring_nf
    dsimp only [E]; simp_rw [← hQev, sum_poly_boolTrueCount_mul_walshChi Q hQdeg, mul_zero]
  · have hIJ := ceilPow2_eq_of_between hj (le_of_lt hji) hiJ
    have h0 : ∀ Y : Fin j → Bool, (dyadicBinom i m).eval ((boolTrueCount Y : ℝ) * (m : ℝ) / (J : ℝ)) = 0 := fun Y => by
      have hlt : boolTrueCount Y < i := lt_of_le_of_lt ((card_filter_le univ _).trans_eq (Fintype.card_fin j)) hji
      obtain ⟨s₀, hs₀⟩ : ∃ s₀ ∈ range i, s₀ = boolTrueCount Y := ⟨boolTrueCount Y, mem_range.mpr hlt, rfl⟩
      dsimp only [dyadicBinom]; rw [ite_f (by omega : i ≠ 0), Polynomial.eval_mul, Polynomial.eval_prod]
      refine mul_eq_zero_of_right _ (prod_eq_zero hs₀.1 ?_)
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hIJ, ← hs₀.2]; ring
    dsimp only [E]; simp_rw [h0, zero_mul, sum_const_zero, mul_zero]
  · subst hij
    have hi0 : i ≠ 0 := Nat.ne_of_gt hj
    have hfac_pos : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
    have hterm (Y : Fin i → Bool) : (dyadicBinom i m).eval ((boolTrueCount Y : ℝ) * (m : ℝ) / (J : ℝ)) =
        if Y = fun _ => true then (2 : ℝ) ^ i else 0 := by
      by_cases hY : Y = fun _ => true
      · rw [ite_t hY]
        have hcnt : boolTrueCount Y = i := by simp [boolTrueCount, hY]
        dsimp only [dyadicBinom, J]; rw [ite_f hi0, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, hcnt]
        have hfac (s : ℕ) (hs : s ∈ range i) :
            (Polynomial.X - Polynomial.C ((s : ℝ) * ((m : ℝ) / (ceilPow2 i : ℝ)))).eval
              ((i : ℝ) * (m : ℝ) / (ceilPow2 i : ℝ)) = ((m : ℝ) / (ceilPow2 i : ℝ)) * ((i - s : ℕ) : ℝ) := by
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          rw [Nat.cast_sub (le_of_lt (mem_range.mp hs))]; ring
        have hI_pos : (0 : ℝ) < (ceilPow2 i : ℝ) := by exact_mod_cast ceilPow2_pos i
        rw [prod_congr rfl hfac, prod_mul_distrib, prod_const, card_range,
            prod_range_sub_eq_descFactorial i i (le_refl i), Nat.descFactorial_self]
        field_simp [ne_of_gt hm_pos, ne_of_gt hI_pos, ne_of_gt hfac_pos]
      · rw [ite_f hY]
        have hex : ∃ s₀ : Fin i, Y s₀ = false := by
          by_contra h; push Not at h
          exact hY (funext fun s => Bool.eq_true_of_not_eq_false (h s))
        obtain ⟨s₀, hs₀⟩ := hex
        have hsub : (univ.filter fun s : Fin i => Y s = true) ⊆ univ.erase s₀ := fun s hs =>
          mem_erase.mpr ⟨fun h => by rw [h] at hs; exact Bool.noConfusion ((mem_filter.mp hs).2.symm.trans hs₀),
            mem_univ _⟩
        have hlt : boolTrueCount Y < i := by
          have := card_le_card hsub; rw [card_erase_of_mem (mem_univ s₀), card_univ, Fintype.card_fin] at this
          dsimp only [boolTrueCount]; omega
        dsimp only [dyadicBinom, J]; rw [ite_f hi0, Polynomial.eval_mul, Polynomial.eval_prod]
        refine mul_eq_zero_of_right _ (prod_eq_zero (mem_range.mpr hlt) ?_)
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
    dsimp only [E]; simp_rw [hterm]
    rw [sum_eq_single (fun _ => true) (fun Y _ hY => by simp [hY]) (fun h => absurd (mem_univ _) h)]
    rw [ite_t rfl, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr h2j_pos), abs_of_pos (by positivity),
        abs_walshChi, mul_one]
    have hpow_eq : ((2 : ℝ) ^ i) = ((2 ^ i : ℕ) : ℝ) := by push_cast; rfl
    rw [hpow_eq, inv_mul_cancel₀ (ne_of_gt h2j_pos)]
  · dsimp only [E]; rw [abs_mul, abs_of_pos (inv_pos.mpr h2j_pos)]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    have hpt (Y : Fin j → Bool) :
        |(dyadicBinom i m).eval ((boolTrueCount Y : ℝ) * (m : ℝ) / (J : ℝ)) * rChi univ Y| ≤ (8 : ℝ) ^ i := by
      rw [abs_mul, abs_walshChi, mul_one]; refine dyadicBinom_abs_le hm him ⟨by positivity, ?_⟩
      have hcnt : (boolTrueCount Y : ℝ) ≤ (J : ℝ) := by
        exact_mod_cast le_trans ((card_filter_le univ _).trans_eq (Fintype.card_fin j)) (le_ceilPow2 j)
      rw [div_le_iff₀ hJ_pos]; nlinarith
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun Y _ => hpt Y) (by positivity)).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [ne_of_gt h2j_pos]
/-- Expansion of any degree-`≤ d` univariate polynomial in the dyadic binomial basis. -/
theorem dyadicBinom_expand {m : ℕ} (hm : 1 ≤ m) :
    ∀ (d : ℕ) (f : Polynomial ℝ), f.natDegree ≤ d →
      ∃ a : ℕ → ℝ, f = ∑ i ∈ range (d + 1), Polynomial.C (a i) * dyadicBinom i m
  | 0, f, hf => by
      refine ⟨fun _ => f.coeff 0, ?_⟩; rw [sum_range_one, dyadicBinom, ite_t rfl, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hf)
  | d + 1, f, hf => by
      have hbd := dyadicBinom_natDegree_and_coeff (i := d + 1) hm
      let c : ℝ := f.coeff (d + 1) / (dyadicBinom (d + 1) m).coeff (d + 1)
      let g : Polynomial ℝ := f - Polynomial.C c * dyadicBinom (d + 1) m
      have hg_deg : g.natDegree ≤ d := by
        have hle : g.natDegree ≤ d + 1 := (Polynomial.natDegree_sub_le _ _).trans
          (max_le hf ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [hbd.1])))
        have hcoeff : g.coeff (d + 1) = 0 := by
          dsimp only [g, c]; rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, div_mul_cancel₀ _ hbd.2, sub_self]
        by_contra hgt
        have hne : g ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgt; omega
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
        rw [Polynomial.leadingCoeff, show g.natDegree = d + 1 by omega, hcoeff] at hlc; exact hlc rfl
      obtain ⟨a', ha'⟩ := dyadicBinom_expand hm d g hg_deg
      refine ⟨fun i => if i = d + 1 then c else a' i, ?_⟩
      rw [sum_range_succ]; dsimp only; rw [ite_t rfl]
      have hrest : (∑ i ∈ range (d + 1), Polynomial.C (if i = d + 1 then c else a' i) * dyadicBinom i m) = g := by
        rw [ha']; refine sum_congr rfl fun i hi => ?_; rw [ite_f (by have := mem_range.mp hi; omega)]
      rw [hrest]; dsimp only [g]; ring
private def dyShellLo (r : ℕ) : ℕ := if r = 0 then 1 else 2 ^ (r - 1) + 1
private theorem dyShellLo_le_two_pow (r : ℕ) : dyShellLo r ≤ 2 ^ r := by
  by_cases hr : r = 0 <;> simp only [dyShellLo, hr, ↓reduceIte]
  · norm_num
  · exact Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
private theorem ceilPow2_eq_pow2_on_shell {r t : ℕ} (ht1 : dyShellLo r ≤ t) (ht2 : t ≤ 2 ^ r) :
    ceilPow2 t = 2 ^ r := by
  by_cases hr : r = 0
  · subst hr; have ht : t = 1 := by simp [dyShellLo] at ht1 ht2; omega
    subst ht; rfl
  · have hpos : 0 < r := Nat.pos_of_ne_zero hr
    have hlo : 2 ^ (r - 1) < t := by simp only [dyShellLo, hr, ↓reduceIte] at ht1; omega
    have ht_gt : 1 < t := lt_of_le_of_lt (Nat.one_le_pow _ 2 (by decide)) hlo
    have hcl_lo : r - 1 < Nat.clog 2 t := (Nat.lt_clog_iff_pow_lt (by decide)).mpr hlo
    have hcl_hi : Nat.clog 2 t ≤ r := (Nat.clog_le_iff_le_pow (by decide)).mpr ht2
    dsimp only [ceilPow2]; rw [ite_f (by omega : ¬ t ≤ 1), show Nat.clog 2 t = r by omega]
private theorem pow2_mul_two_add_sub_le (r q : ℕ) : 4 * 2 ^ r + q ≤ 2 * 2 ^ (r + 1 + q) := by
  induction q with
  | zero => rw [Nat.add_zero, Nat.add_zero, pow_succ']; ring_nf; exact le_rfl
  | succ q ih =>
      have h1 : 1 ≤ 2 ^ (r + 1 + q) := Nat.one_le_pow _ 2 (by decide)
      rw [show r + 1 + (q + 1) = r + 1 + q + 1 by omega, pow_succ (2 : ℕ) (r + 1 + q)]; omega
private theorem pow2_mul_15_div_7_le_eight_pow2 (r : ℕ) : ((2 ^ r : ℕ) : ℝ) * (15 / 7) ≤ (8 : ℝ) ^ (2 ^ r) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
      have h8 : (15 / 7 : ℝ) ≤ (8 : ℝ) ^ (2 ^ r) := by
        have h1 : (1 : ℝ) ≤ (2 ^ r : ℕ) := by exact_mod_cast Nat.one_le_pow r 2 (by decide)
        nlinarith [show (0 : ℝ) ≤ (8 : ℝ) ^ (2 ^ r) by positivity]
      calc ((2 ^ (r + 1) : ℕ) : ℝ) * (15 / 7) = 2 * (((2 ^ r : ℕ) : ℝ) * (15 / 7)) := by
            push_cast [pow_succ']; ring
        _ ≤ 2 * (8 : ℝ) ^ (2 ^ r) := by linarith
        _ ≤ (8 : ℝ) ^ (2 ^ r) * (8 : ℝ) ^ (2 ^ r) := mul_le_mul_of_nonneg_right (by linarith [h8]) (by positivity)
        _ = (8 : ℝ) ^ (2 ^ (r + 1)) := by rw [← pow_add, pow_succ']; ring_nf
private theorem sum_inv_eight_pow_range_le (n : ℕ) : (∑ q ∈ range n, (1 / 8 : ℝ) ^ q) ≤ 8 / 7 := by
  have h : (∑ q ∈ range n, (1 / 8 : ℝ) ^ q) ≤ 8 / 7 - (8 / 7) * (1 / 8 : ℝ) ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, pow_succ']; linarith
  linarith [show (0 : ℝ) ≤ (8 / 7 : ℝ) * (1 / 8 : ℝ) ^ n by positivity]
/-- **Rao–Yehudayoff Theorem 1.3 (`low_parity_corr_implies_low_deg_approx`):**
If `m = 2^R`, `1 ≤ d ≤ m`, `0 ≤ δ`, and a degree-`≤ m` polynomial `f` has correlation at most
`δ / 8^(4 * ceilPow2 j)` with parity over `{0, 1}^j` for all `d ≤ j ≤ m`, then some `g` of
degree `≤ d - 1` approximates `f` pointwise on `[0, m]` within `δ`. -/
theorem low_parity_corr_implies_low_deg_approx {R d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ 2 ^ R)
    {δ : ℝ} (hδ : 0 ≤ δ) (f : Polynomial ℝ) (hfdeg : f.natDegree ≤ 2 ^ R)
    (hcorr : ∀ j ∈ Icc d (2 ^ R),
      |((2 ^ j : ℕ) : ℝ)⁻¹ * ∑ Y : Fin j → Bool,
        f.eval ((boolTrueCount Y : ℝ) * ((2 ^ R : ℕ) : ℝ) / (ceilPow2 j : ℝ)) * rChi univ Y| ≤
        δ / (8 : ℝ) ^ (4 * ceilPow2 j)) :
    ∃ g : Polynomial ℝ, g.natDegree ≤ d - 1 ∧ ∀ x ∈ Set.Icc (0 : ℝ) ((2 ^ R : ℕ) : ℝ), |g.eval x - f.eval x| ≤ δ := by
  let m := 2 ^ R; have hm : 1 ≤ m := Nat.one_le_pow R 2 (by decide); obtain ⟨a, ha⟩ := dyadicBinom_expand hm m f hfdeg
  have hcoef (t : ℕ) (htd : d ≤ t) (htm : t ≤ m) :
      |a t| ≤ δ / (8 : ℝ) ^ (4 * ceilPow2 t) + ∑ i ∈ Icc (ceilPow2 t + 1) m, (8 : ℝ) ^ i * |a i| := by
    let J := ceilPow2 t; have ht1 : 1 ≤ t := le_trans hd htd
    have hE (i : ℕ) (him : i ≤ m) :
        let Ei := ((2 ^ t : ℕ) : ℝ)⁻¹ * ∑ Y : Fin t → Bool,
          (dyadicBinom i m).eval ((boolTrueCount Y : ℝ) * (m : ℝ) / (J : ℝ)) * rChi univ Y
        (i ≠ t → i ≤ J → Ei = 0) ∧ (i = t → |Ei| = 1) ∧ (J < i → |Ei| ≤ (8 : ℝ) ^ i) := by
      have hex := dyadicBinom_expect_eq hm ht1 htm him (i := i); refine ⟨fun hne hiJ => ?_, hex.2.2.1, hex.2.2.2⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> [exact hex.1 hlt; exact hex.2.1 hgt hiJ]
    let Efn (i : ℕ) : ℝ := ((2 ^ t : ℕ) : ℝ)⁻¹ * ∑ Y : Fin t → Bool,
      (dyadicBinom i m).eval ((boolTrueCount Y : ℝ) * (m : ℝ) / (J : ℝ)) * rChi univ Y
    let F := ((2 ^ t : ℕ) : ℝ)⁻¹ * ∑ Y : Fin t → Bool,
      f.eval ((boolTrueCount Y : ℝ) * (m : ℝ) / (J : ℝ)) * rChi univ Y
    have hF_exp : F = a t * Efn t + ∑ i ∈ (range (m + 1)).erase t, a i * Efn i := by
      have hF_sum : F = ∑ i ∈ range (m + 1), a i * Efn i := by
        dsimp only [F, Efn]; conv_lhs => rw [ha]
        simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, sum_mul]
        rw [sum_comm, mul_sum]; refine sum_congr rfl fun i _ => ?_
        have hpull (x : Fin t → Bool) : a i * (dyadicBinom i m).eval ((boolTrueCount x : ℝ) * (m : ℝ) / (J : ℝ)) *
            rChi univ x = a i * ((dyadicBinom i m).eval ((boolTrueCount x : ℝ) * (m : ℝ) / (J : ℝ)) *
            rChi univ x) := mul_assoc _ _ _
        simp_rw [hpull]; rw [← mul_sum, mul_left_comm]
      rw [hF_sum, ← add_sum_erase (range (m + 1)) (fun i => a i * Efn i) (mem_range.mpr (Nat.lt_succ_of_le htm))]
    have hEt : |Efn t| = 1 := (hE t htm).2.1 rfl
    have hrest : |∑ i ∈ (range (m + 1)).erase t, a i * Efn i| ≤ ∑ i ∈ Icc (J + 1) m, (8 : ℝ) ^ i * |a i| := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hterm (i : ℕ) (hi : i ∈ (range (m + 1)).erase t) :
          |a i * Efn i| ≤ if J + 1 ≤ i then (8 : ℝ) ^ i * |a i| else 0 := by
        have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp (mem_erase.mp hi).2)
        have hne : i ≠ t := (mem_erase.mp hi).1
        by_cases hJi : J + 1 ≤ i
        · rw [ite_t hJi, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right ((hE i him).2.2 (by omega)) (abs_nonneg _)
        · rw [ite_f hJi]; dsimp only [Efn]; rw [(hE i him).1 hne (by omega), mul_zero, abs_zero]
      refine (sum_le_sum hterm).trans ?_; rw [← sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => by
        simp only [mem_filter, mem_erase, mem_range] at hi; exact mem_Icc.mpr ⟨hi.2, by omega⟩)
        (fun _ _ _ => by positivity)
    have hF_bd : |F| ≤ δ / (8 : ℝ) ^ (4 * J) := hcorr t (mem_Icc.mpr ⟨htd, htm⟩)
    calc |a t| = |a t| * |Efn t| := by rw [hEt, mul_one]
      _ = |a t * Efn t| := (abs_mul _ _).symm
      _ = |F - ∑ i ∈ (range (m + 1)).erase t, a i * Efn i| := by rw [hF_exp, add_sub_cancel_right]
      _ ≤ |F| + |∑ i ∈ (range (m + 1)).erase t, a i * Efn i| := abs_sub _ _
      _ ≤ δ / (8 : ℝ) ^ (4 * J) + ∑ i ∈ Icc (J + 1) m, (8 : ℝ) ^ i * |a i| := add_le_add hF_bd hrest
  have hpart (s : ℕ) (hs : s ≤ R) : Icc (2 ^ s + 1) m =
      (Icc (s + 1) R).biUnion (fun u => Icc (dyShellLo u) (2 ^ u)) := by
    ext i; simp only [mem_Icc, mem_biUnion]; refine ⟨fun ⟨hi1, hi2⟩ => ?_, fun ⟨u, ⟨hu1, hu2⟩, hi1, hi2⟩ => ?_⟩
    · have hgt1 : 1 < i := lt_of_le_of_lt (Nat.one_le_pow s 2 (by decide)) (by omega)
      have hcp : 1 ≤ Nat.clog 2 i := Nat.clog_pos (by decide) hgt1
      have hlo : dyShellLo (Nat.clog 2 i) ≤ i := by
        simp only [dyShellLo, show Nat.clog 2 i ≠ 0 by omega, ↓reduceIte]; exact pow_clog_pred_lt hgt1
      exact ⟨Nat.clog 2 i, ⟨(Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega),
        (Nat.clog_le_iff_le_pow (by decide)).mpr hi2⟩,
        hlo, Nat.le_pow_clog (by decide) i⟩
    · have h1 : 2 ^ s < i := by
        simp only [dyShellLo, show u ≠ 0 by omega, ↓reduceIte] at hi1
        exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : s ≤ u - 1)) hi1
      exact ⟨by omega, le_trans hi2 (Nat.pow_le_pow_right (by decide) hu2)⟩
  have hshell : ∀ k : ℕ, k ≤ R → ∀ r : ℕ, R - k ≤ r → r ≤ R →
      ∀ j : ℕ, max d (dyShellLo r) ≤ j → j ≤ 2 ^ r → (∑ t ∈ Icc j (2 ^ r), |a t|) ≤ δ / (8 : ℝ) ^ (3 * 2 ^ r) := by
    intro k; induction k with
    | zero =>
        intro _ r hr1 hr2 j hj1 hj2
        have hrr : r = R := by omega
        rw [hrr] at hj1 hj2 ⊢
        have hpt (t : ℕ) (ht : t ∈ Icc j (2 ^ R)) : |a t| ≤ δ / (8 : ℝ) ^ (4 * 2 ^ R) := by
          have ht' := mem_Icc.mp ht; have hlo := le_trans (le_max_right _ _) (le_trans hj1 ht'.1)
          have hc := hcoef t (le_trans (le_max_left _ _) (le_trans hj1 ht'.1)) ht'.2
          rw [ceilPow2_eq_pow2_on_shell hlo ht'.2, Icc_eq_empty (by dsimp only [m]; omega), sum_empty, add_zero] at hc
          exact hc
        have hcard : ((Icc j (2 ^ R)).card : ℝ) ≤ (2 ^ R : ℕ) := by exact_mod_cast (by rw [Nat.card_Icc]; omega)
        calc ∑ t ∈ Icc j (2 ^ R), |a t| ≤ ∑ _t ∈ Icc j (2 ^ R), δ / (8 : ℝ) ^ (4 * 2 ^ R) := sum_le_sum hpt
          _ = ((Icc j (2 ^ R)).card : ℝ) * (δ / (8 : ℝ) ^ (4 * 2 ^ R)) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (2 ^ R : ℕ) * (15 / 7) * (δ / (8 : ℝ) ^ (4 * 2 ^ R)) := mul_le_mul_of_nonneg_right
              (hcard.trans (by linarith [show (0 : ℝ) ≤ (2 ^ R : ℕ) by positivity])) (by positivity)
          _ ≤ (8 : ℝ) ^ (2 ^ R) * (δ / (8 : ℝ) ^ (4 * 2 ^ R)) :=
              mul_le_mul_of_nonneg_right (pow2_mul_15_div_7_le_eight_pow2 R) (by positivity)
          _ = δ / (8 : ℝ) ^ (3 * 2 ^ R) := by
              field_simp
              rw [mul_comm ((8 : ℝ) ^ (2 ^ R)) δ, mul_assoc, ← pow_add, show 2 ^ R + 3 * 2 ^ R = 4 * 2 ^ R by ring]
    | succ k ih =>
        intro hk r hr1 hr2 j hj1 hj2; by_cases hle : R - k ≤ r
        · exact ih (by omega) r hle hr2 j hj1 hj2
        · have hrr : r = R - (k + 1) := by omega
          have htail : (∑ i ∈ Icc (2 ^ r + 1) m, (8 : ℝ) ^ i * |a i|) ≤ (8 / 7 : ℝ) * (δ / (8 : ℝ) ^ (4 * 2 ^ r)) := by
            rw [hpart r hr2, sum_biUnion fun u₁ _ u₂ _ hu => disjoint_left.mpr fun i h1 h2 => by
              have a1 := mem_Icc.mp h1; have a2 := mem_Icc.mp h2
              rcases lt_or_gt_of_ne hu with hlt | hlt
              · have := a2.1; simp only [dyShellLo, show u₂ ≠ 0 by omega, ↓reduceIte] at this
                have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : u₁ ≤ u₂ - 1); omega
              · have := a1.1; simp only [dyShellLo, show u₁ ≠ 0 by omega, ↓reduceIte] at this
                have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : u₂ ≤ u₁ - 1); omega]
            have hshell_u (u : ℕ) (hu : u ∈ Icc (r + 1) R) :
                (∑ i ∈ Icc (dyShellLo u) (2 ^ u), (8 : ℝ) ^ i * |a i|) ≤ δ / (8 : ℝ) ^ (4 * 2 ^ r + (u - (r + 1))) := by
              have hu' := mem_Icc.mp hu
              have hdu : max d (dyShellLo u) = dyShellLo u := max_eq_right (by
                have h1 : d ≤ 2 ^ r := le_trans (le_max_left _ _) (le_trans hj1 hj2)
                simp only [dyShellLo, show u ≠ 0 by omega, ↓reduceIte]
                exact le_trans h1 (le_trans (Nat.pow_le_pow_right (by decide) (by omega : r ≤ u - 1)) (Nat.le_succ _)))
              have hih := ih (by omega) u (by omega) hu'.2 (dyShellLo u) (by rw [hdu]) (by
                simp only [dyShellLo, show u ≠ 0 by omega, ↓reduceIte]
                exact Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : u - 1 < u)))
              have h1 : (∑ i ∈ Icc (dyShellLo u) (2 ^ u), (8 : ℝ) ^ i * |a i|) ≤
                  (8 : ℝ) ^ (2 ^ u) * ∑ i ∈ Icc (dyShellLo u) (2 ^ u), |a i| := by
                rw [mul_sum]; exact sum_le_sum fun i hi =>
                  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_Icc.mp hi).2) (abs_nonneg _)
              refine h1.trans ((mul_le_mul_of_nonneg_left hih (by positivity)).trans ?_)
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              have hexp : 4 * 2 ^ r + (u - (r + 1)) + 2 ^ u ≤ 3 * 2 ^ u := by
                have := pow2_mul_two_add_sub_le r (u - (r + 1))
                rw [show r + 1 + (u - (r + 1)) = u by omega] at this; omega
              rw [mul_comm ((8 : ℝ) ^ (2 ^ u)) δ, mul_assoc, ← pow_add]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hδ
            refine (sum_le_sum hshell_u).trans ?_
            have hbij : (∑ u ∈ Icc (r + 1) R, δ / (8 : ℝ) ^ (4 * 2 ^ r + (u - (r + 1)))) =
                (δ / (8 : ℝ) ^ (4 * 2 ^ r)) * ∑ q ∈ range (R - r), (1 / 8 : ℝ) ^ q := by
              rw [mul_sum]; refine sum_bij (fun u _ => u - (r + 1))
                (fun u hu => mem_range.mpr (by have := mem_Icc.mp hu; omega))
                (fun _ ha _ hb h => by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
                (fun q hq => ⟨r + 1 + q, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hq; omega⟩, by omega⟩)
                (fun _ _ => by rw [pow_add, one_div, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring)
            rw [hbij, mul_comm (8 / 7 : ℝ)]
            exact mul_le_mul_of_nonneg_left (sum_inv_eight_pow_range_le _)
              (div_nonneg hδ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 8) _))
          have hpt (t : ℕ) (ht : t ∈ Icc j (2 ^ r)) : |a t| ≤ (15 / 7 : ℝ) * (δ / (8 : ℝ) ^ (4 * 2 ^ r)) := by
            have ht' := mem_Icc.mp ht; have hlo := le_trans (le_max_right _ _) (le_trans hj1 ht'.1)
            have hc := hcoef t (le_trans (le_max_left _ _) (le_trans hj1 ht'.1))
              (le_trans ht'.2 (Nat.pow_le_pow_right (by decide) hr2))
            rw [ceilPow2_eq_pow2_on_shell hlo ht'.2] at hc; linarith
          have hcard : ((Icc j (2 ^ r)).card : ℝ) ≤ (2 ^ r : ℕ) := by exact_mod_cast (by rw [Nat.card_Icc]; omega)
          let E := δ / (8 : ℝ) ^ (4 * 2 ^ r)
          calc ∑ t ∈ Icc j (2 ^ r), |a t| ≤ ∑ _t ∈ Icc j (2 ^ r), (15 / 7 : ℝ) * E := sum_le_sum hpt
            _ = ((Icc j (2 ^ r)).card : ℝ) * (15 / 7 : ℝ) * E := by rw [sum_const, nsmul_eq_mul]; ring
            _ ≤ (2 ^ r : ℕ) * (15 / 7 : ℝ) * E :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by norm_num)) (by positivity)
            _ ≤ (8 : ℝ) ^ (2 ^ r) * E := mul_le_mul_of_nonneg_right (pow2_mul_15_div_7_le_eight_pow2 r) (by positivity)
            _ = δ / (8 : ℝ) ^ (3 * 2 ^ r) := by
                dsimp only [E]; field_simp
                rw [mul_comm ((8 : ℝ) ^ (2 ^ r)) δ, mul_assoc, ← pow_add, show 2 ^ r + 3 * 2 ^ r = 4 * 2 ^ r by ring]
  refine ⟨∑ i ∈ range d, Polynomial.C (a i) * dyadicBinom i m, ?_, fun x hx => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => (Polynomial.natDegree_C_mul_le _ _).trans (by
      rw [(dyadicBinom_natDegree_and_coeff (i := i) hm).1]; have := mem_range.mp hi; omega)
  · have hdiff : (∑ i ∈ range d, Polynomial.C (a i) * dyadicBinom i m).eval x - f.eval x =
        -∑ t ∈ Icc d m, a t * (dyadicBinom t m).eval x := by
      rw [ha, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
      have hsplit : range (m + 1) = range d ∪ Icc d m := by ext t; simp only [mem_range, mem_union, mem_Icc]; omega
      rw [hsplit, Finset.sum_union (disjoint_left.mpr fun t h1 h2 => by
        have := mem_range.mp h1; have := mem_Icc.mp h2; omega)]
      simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
    rw [hdiff, abs_neg]; refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpart_d : Icc d m = (range (R + 1)).biUnion (fun r => Icc (max d (dyShellLo r)) (2 ^ r)) := by
      ext t; simp only [mem_Icc, mem_biUnion, mem_range]
      refine ⟨fun ⟨htd, htm⟩ => ?_, fun ⟨r, hr, h1, h2⟩ =>
        ⟨le_trans (le_max_left _ _) h1, le_trans h2 (Nat.pow_le_pow_right (by decide) (by omega))⟩⟩
      have ht1 : 1 ≤ t := le_trans hd htd
      by_cases h1 : t = 1
      · subst h1; exact ⟨0, Nat.succ_pos R, max_le htd (by simp [dyShellLo]), by norm_num⟩
      · have hgt : 1 < t := by omega
        have hcl : Nat.clog 2 t ≤ R := (Nat.clog_le_iff_le_pow (by decide)).mpr htm
        have hcp : 1 ≤ Nat.clog 2 t := Nat.clog_pos (by decide) hgt
        refine ⟨Nat.clog 2 t, by omega, max_le htd ?_, Nat.le_pow_clog (by decide) t⟩
        simp only [dyShellLo, show Nat.clog 2 t ≠ 0 by omega, ↓reduceIte]; exact pow_clog_pred_lt hgt
    rw [hpart_d, sum_biUnion fun r₁ _ r₂ _ hr => disjoint_left.mpr fun t h1 h2 => by
      have a1 := mem_Icc.mp h1; have a2 := mem_Icc.mp h2
      have b1 := le_trans (le_max_right _ _) a1.1; have b2 := le_trans (le_max_right _ _) a2.1
      rcases lt_or_gt_of_ne hr with hlt | hlt
      · simp only [dyShellLo, show r₂ ≠ 0 by omega, ↓reduceIte] at b2
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : r₁ ≤ r₂ - 1); omega
      · simp only [dyShellLo, show r₁ ≠ 0 by omega, ↓reduceIte] at b1
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : r₂ ≤ r₁ - 1); omega]
    have hr_bd (r : ℕ) (hr : r ∈ range (R + 1)) :
        (∑ t ∈ Icc (max d (dyShellLo r)) (2 ^ r), |a t * (dyadicBinom t m).eval x|) ≤ δ * (1 / 8 : ℝ) ^ (r + 1) := by
      by_cases hne : (Icc (max d (dyShellLo r)) (2 ^ r)).Nonempty
      · obtain ⟨t₀, ht₀⟩ := hne; have ht₀' := mem_Icc.mp ht₀
        have hd2r := le_trans (le_max_left _ _) (le_trans ht₀'.1 ht₀'.2)
        have h1 : (∑ t ∈ Icc (max d (dyShellLo r)) (2 ^ r), |a t * (dyadicBinom t m).eval x|) ≤
            (8 : ℝ) ^ (2 ^ r) * ∑ t ∈ Icc (max d (dyShellLo r)) (2 ^ r), |a t| := by
          rw [mul_sum]; refine sum_le_sum fun t ht => ?_; have ht' := mem_Icc.mp ht
          have htm : t ≤ m := le_trans ht'.2 (Nat.pow_le_pow_right (by decide) (by have := mem_range.mp hr; omega))
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((dyadicBinom_abs_le hm htm hx).trans (pow_le_pow_right₀ (by norm_num) ht'.2)) (abs_nonneg _)
        have hsh := hshell R (le_refl R) r (Nat.sub_self R ▸ Nat.zero_le r) (by have := mem_range.mp hr; omega)
          (max d (dyShellLo r)) (le_refl _) (max_le hd2r (dyShellLo_le_two_pow r))
        refine h1.trans ((mul_le_mul_of_nonneg_left hsh (by positivity)).trans ?_)
        rw [mul_div_assoc', one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
            mul_comm ((8 : ℝ) ^ (2 ^ r)) δ, mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (by have := Nat.lt_two_pow_self (n := r); omega)) hδ
      · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]; positivity
    refine (sum_le_sum hr_bd).trans ?_
    have hpow (r : ℕ) : δ * (1 / 8 : ℝ) ^ (r + 1) = (δ * (1 / 8 : ℝ)) * (1 / 8 : ℝ) ^ r := by rw [pow_succ']; ring
    simp_rw [hpow]; rw [← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left (sum_inv_eight_pow_range_le (R + 1)) (by positivity : 0 ≤ δ * (1 / 8 : ℝ))]

/-! ### Part 4.4: Symmetric Block Distributions, `HasGammaParityDisc`, and Sherstov '14 `Ω(√N)` -/
/-- Lagrange basis polynomial at integer node `k` on `{0, ..., m}`. -/
noncomputable def lagrangeBasis (m k : ℕ) : Polynomial ℝ := ∏ j ∈ (range (m + 1)).erase k,
    Polynomial.C (((k : ℝ) - (j : ℝ))⁻¹) * (Polynomial.X - Polynomial.C (j : ℝ))
private theorem natDegree_C_mul_linear_le (c a : ℝ) :
    (Polynomial.C c * (Polynomial.X - Polynomial.C a)).natDegree ≤ 1 :=
  (Polynomial.natDegree_C_mul_le c _).trans
    ((Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp)))
private theorem lagrangeBasis_natDegree_le {m k : ℕ} (hk : k ≤ m) : (lagrangeBasis m k).natDegree ≤ m := by
  have hmem : k ∈ range (m + 1) := mem_range.mpr (Nat.lt_succ_of_le hk)
  have hprod : ∀ s : Finset ℕ, (∏ j ∈ s,
      Polynomial.C (((k : ℝ) - (j : ℝ))⁻¹) * (Polynomial.X - Polynomial.C (j : ℝ))).natDegree ≤ s.card := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [prod_insert ha, Finset.card_insert_of_notMem ha]
        exact (Polynomial.natDegree_mul_le).trans
          ((Nat.add_le_add (natDegree_C_mul_linear_le _ _) ih).trans_eq (Nat.add_comm 1 _))
  calc (lagrangeBasis m k).natDegree ≤ ((range (m + 1)).erase k).card := hprod _
    _ = m := by rw [card_erase_of_mem hmem, card_range, Nat.add_sub_cancel]
private theorem lagrangeBasis_eval {m k t : ℕ} (hk : k ≤ m) (ht : t ≤ m) :
    (lagrangeBasis m k).eval (t : ℝ) = if t = k then 1 else 0 := by
  dsimp only [lagrangeBasis]; rw [Polynomial.eval_prod]
  by_cases htk : t = k
  · subst htk; rw [ite_t rfl]
    refine prod_eq_one fun j hj => ?_
    have hne : (t : ℝ) - (j : ℝ) ≠ 0 := by
      have hjk : j ≠ t := (mem_erase.mp hj).1; exact sub_ne_zero.mpr (by exact_mod_cast hjk.symm)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    exact inv_mul_cancel₀ hne
  · rw [ite_f htk]
    refine prod_eq_zero (mem_erase.mpr ⟨htk, mem_range.mpr (Nat.lt_succ_of_le ht)⟩) ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, sub_self, mul_zero]
/-- Degree-`≤ m` univariate interpolant matching `φ : ℕ → ℝ` at `0, 1, ..., m`. -/
noncomputable def interpNat (m : ℕ) (φ : ℕ → ℝ) : Polynomial ℝ :=
  ∑ k ∈ range (m + 1), Polynomial.C (φ k) * lagrangeBasis m k
private theorem interpNat_natDegree_le (m : ℕ) (φ : ℕ → ℝ) : (interpNat m φ).natDegree ≤ m := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans (lagrangeBasis_natDegree_le (Nat.lt_succ_iff.mp (mem_range.mp hk)))
private theorem interpNat_eval {m t : ℕ} (ht : t ≤ m) (φ : ℕ → ℝ) : (interpNat m φ).eval (t : ℝ) = φ t := by
  dsimp only [interpNat]; rw [Polynomial.eval_finsetSum]
  rw [sum_eq_single t (fun k hk hkt => by
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Polynomial.eval_mul, lagrangeBasis_eval hkm ht, ite_f (Ne.symm hkt), mul_zero])
    (fun h => absurd (mem_range.mpr (Nat.lt_succ_of_le ht)) h)]
  rw [Polynomial.eval_mul, Polynomial.eval_C, lagrangeBasis_eval ht ht, ite_t rfl, mul_one]
/-- Coordinate column permutation acting player-wise on a block matrix. -/
def permBlockMat {k' ℓ : ℕ} (ρ : Equiv.Perm (Fin ℓ)) (x : BlockMat k' (Fin ℓ)) : BlockMat k' (Fin ℓ) :=
  fun p e => x p (ρ.symm e)
/-- Column permutation preserves `blockDisj`. -/
theorem blockDisj_permBlockMat {k' ℓ : ℕ} (ρ : Equiv.Perm (Fin ℓ)) (x : BlockMat k' (Fin ℓ)) :
    blockDisj (permBlockMat ρ x) = blockDisj x := by
  rw [blockDisj, blockDisj, decide_eq_decide]; constructor
  · rintro ⟨e, he⟩; exact ⟨ρ.symm e, he⟩
  · rintro ⟨e, he⟩; exact ⟨ρ e, fun p => by simp only [permBlockMat, ρ.symm_apply_apply]; exact he p⟩
/-- Permutation mapping `S₁` onto `S₂` when `S₁.card = S₂.card`. -/
noncomputable def permOfTwoWay {α : Type*} [Fintype α] [DecidableEq α]
    (S₁ S₂ : Finset α) (hc : S₁.card = S₂.card) : Equiv.Perm α :=
  let hc1 : Fintype.card {x : α // x ∈ S₁} = Fintype.card {x : α // x ∈ S₂} := by simp only [Fintype.card_coe, hc]
  let hc2 : Fintype.card {x : α // x ∉ S₁} = Fintype.card {x : α // x ∉ S₂} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hc]
  let e1 := Fintype.equivOfCardEq hc1; let e2 := Fintype.equivOfCardEq hc2
  { toFun := fun x => if hx : x ∈ S₁ then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, hx⟩).1
    invFun := fun y => if hy : y ∈ S₂ then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, hy⟩).1
    left_inv := fun x => by
      by_cases hx : x ∈ S₁ <;> [simp [hx, (e1 ⟨x, hx⟩).2]; simp [hx, (e2 ⟨x, hx⟩).2]]
    right_inv := fun y => by
      by_cases hy : y ∈ S₂
      · simp [hy, (e1.symm ⟨y, hy⟩).2]
      · simp [hy, (e2.symm ⟨y, hy⟩).2] }
/-- Membership characterization for `permOfTwoWay`. -/
theorem permOfTwoWay_mem_iff {α : Type*} [Fintype α] [DecidableEq α]
    (S₁ S₂ : Finset α) (hc : S₁.card = S₂.card) (x : α) : permOfTwoWay S₁ S₂ hc x ∈ S₂ ↔ x ∈ S₁ := by
  by_cases hx : x ∈ S₁
  · simp only [hx, iff_true]; dsimp only [permOfTwoWay, Equiv.coe_fn_mk]; simp only [hx, ↓reduceDIte]
    exact (Fintype.equivOfCardEq (show Fintype.card {y : α // y ∈ S₁} =
      Fintype.card {y : α // y ∈ S₂} by simp only [Fintype.card_coe, hc]) ⟨x, hx⟩).2
  · simp only [hx, iff_false]; dsimp only [permOfTwoWay, Equiv.coe_fn_mk]; simp only [hx, ↓reduceDIte]
    exact (Fintype.equivOfCardEq (show Fintype.card {y : α // y ∉ S₁} =
      Fintype.card {y : α // y ∉ S₂} by simp only [Fintype.card_subtype_compl, Fintype.card_coe, hc]) ⟨x, hx⟩).2
/-- Balanced block distribution symmetric under coordinate permutations `Equiv.Perm (Fin ℓ)` on each
`blockDisj` fiber. -/
structure SymBlockDist (k' ℓ : ℕ) where
  -- Support of the block distribution.
  supp : Finset (BlockMat k' (Fin ℓ))
  -- Probability mass function on `BlockMat k' (Fin ℓ)`.
  prob : BlockMat k' (Fin ℓ) → ℝ
  -- Probabilities are nonnegative.
  prob_nonneg : ∀ x, 0 ≤ prob x
  -- Total probability mass equals 1.
  prob_sum : (∑ x : BlockMat k' (Fin ℓ), prob x) = 1
  -- Probability vanishes outside `supp`.
  prob_eq_zero_of_not_mem : ∀ x, x ∉ supp → prob x = 0
  -- Coordinate permutations preserve membership in `supp`.
  perm_mem_supp : ∀ (ρ : Equiv.Perm (Fin ℓ)) (x : BlockMat k' (Fin ℓ)), x ∈ supp → permBlockMat ρ x ∈ supp
  -- Balanced block disjointness (`P[blockDisj = b] = 1/2`).
  half : ∀ b : Bool, (∑ x : BlockMat k' (Fin ℓ), prob x * (if blockDisj x = b then (1 : ℝ) else 0)) = 1 / 2
  -- Averaging over random coordinate permutations reproduces the uniform conditional distribution on `blockDisj = b`.
  orbit_uniform : ∀ (b : Bool) (x : BlockMat k' (Fin ℓ)), x ∈ supp → blockDisj x = b →
    ∀ (h : BlockMat k' (Fin ℓ) → ℝ),
      ((Fintype.card (Equiv.Perm (Fin ℓ)) : ℝ))⁻¹ * ∑ ρ : Equiv.Perm (Fin ℓ), h (permBlockMat ρ x) =
        2 * ∑ y : BlockMat k' (Fin ℓ), prob y * (if blockDisj y = b then h y else 0)
/-- `γ`-parity-discrepancy property for a `SymBlockDist` across arbitrary block counts `j`. -/
def HasGammaParityDisc {k' ℓ : ℕ} (D : SymBlockDist k' ℓ) (γ : ℝ) : Prop :=
  ∀ (j : ℕ) (π : NOFProtocol (k' + 2) (fun _ => Fin j → Fin ℓ → Bool) Bool),
    |∑ x : MultiBlock k' (Fin j) (fun _ => Fin ℓ), (∏ r : Fin j, D.prob (x r)) * rSgn (π.eval (fun p r => x r p)) *
          ∏ r : Fin j, blockSgn (x r)| ≤
      (2 : ℝ) ^ π.cost * γ ^ j
private theorem symBlockDist_exists_witness {k' ℓ : ℕ} (D : SymBlockDist k' ℓ) (b : Bool) :
    ∃ x ∈ D.supp, blockDisj x = b := by
  by_contra h; push Not at h
  have h0 : (∑ x : BlockMat k' (Fin ℓ), D.prob x * (if blockDisj x = b then (1 : ℝ) else 0)) = 0 :=
    sum_eq_zero fun x _ => by
      by_cases hx : x ∈ D.supp <;> [rw [ite_f (h x hx), mul_zero]; rw [D.prob_eq_zero_of_not_mem x hx, zero_mul]]
  linarith [D.half b]
private theorem symBlockDist_prod_fiber_mass {k' ℓ : ℕ} (D : SymBlockDist k' ℓ) :
    ∀ (m : ℕ) (z : Fin m → Bool), ((2 ^ m : ℕ) : ℝ) * ∑ y : MultiBlock k' (Fin m) (fun _ => Fin ℓ),
        (∏ i : Fin m, D.prob (y i)) * (if (fun i => blockDisj (y i)) = z then (1 : ℝ) else 0) = 1
  | 0, z => by
      have hz : ∀ y : MultiBlock k' (Fin 0) (fun _ => Fin ℓ), (fun i => blockDisj (y i)) = z := fun y =>
        funext fun i => i.elim0
      simp [hz]
  | m + 1, z => by
      let eCons : MultiBlock k' (Fin (m + 1)) (fun _ => Fin ℓ) ≃
          BlockMat k' (Fin ℓ) × MultiBlock k' (Fin m) (fun _ => Fin ℓ) :=
        { toFun := fun y => (y 0, fun i => y i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun y => funext fun i => Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Fintype.sum_equiv eCons _ (fun p => (D.prob p.1 * ∏ i : Fin m, D.prob (p.2 i)) *
          (if blockDisj p.1 = z 0 ∧ (fun i => blockDisj (p.2 i)) = (fun i => z i.succ) then (1 : ℝ) else 0))
        (fun y => by
          dsimp only [eCons, Equiv.coe_fn_mk]; rw [Fin.prod_univ_succ]
          have hiff : (fun i : Fin (m + 1) => blockDisj (y i)) = z ↔
              blockDisj (y 0) = z 0 ∧ (fun i : Fin m => blockDisj (y i.succ)) = fun i => z i.succ :=
            ⟨fun h => ⟨congrFun h 0, funext fun i => congrFun h i.succ⟩,
             fun ⟨h0, hs⟩ => funext fun i => Fin.cases h0 (fun j => congrFun hs j) i⟩
          split_ifs <;> simp_all), Fintype.sum_prod_type]
      let MB := MultiBlock k' (Fin m) (fun _ => Fin ℓ)
      have hfactor : (∑ x₀ : BlockMat k' (Fin ℓ), ∑ y : MB, (D.prob x₀ * ∏ i : Fin m, D.prob (y i)) *
          (if blockDisj x₀ = z 0 ∧ (fun i => blockDisj (y i)) = fun i => z i.succ then (1 : ℝ) else 0)) =
          (∑ x₀ : BlockMat k' (Fin ℓ), D.prob x₀ * (if blockDisj x₀ = z 0 then (1 : ℝ) else 0)) *
            ∑ y : MB, (∏ i : Fin m, D.prob (y i)) *
              (if (fun i => blockDisj (y i)) = fun i => z i.succ then (1 : ℝ) else 0) := by
        rw [sum_mul]; refine sum_congr rfl fun x₀ _ => ?_; rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
        by_cases h1 : blockDisj x₀ = z 0 <;>
          by_cases h2 : (fun i => blockDisj (y i)) = fun i => z i.succ <;> simp [h1, h2]
      rw [hfactor, show ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) by push_cast [pow_succ']; ring]
      rw [show (2 * ((2 ^ m : ℕ) : ℝ)) * ((∑ x₀ : BlockMat k' (Fin ℓ), D.prob x₀ *
            (if blockDisj x₀ = z 0 then (1 : ℝ) else 0)) * ∑ y : MB, (∏ i : Fin m, D.prob (y i)) *
            (if (fun i => blockDisj (y i)) = fun i => z i.succ then (1 : ℝ) else 0)) =
          (2 * ∑ x₀ : BlockMat k' (Fin ℓ), D.prob x₀ * (if blockDisj x₀ = z 0 then (1 : ℝ) else 0)) *
          (((2 ^ m : ℕ) : ℝ) * ∑ y : MB, (∏ i : Fin m, D.prob (y i)) *
            (if (fun i => blockDisj (y i)) = fun i => z i.succ then (1 : ℝ) else 0)) by ring,
        D.half (z 0), symBlockDist_prod_fiber_mass D m (fun i => z i.succ)]; norm_num
private theorem symBlockDist_orbit_prod_avg {k' ℓ : ℕ} (D : SymBlockDist k' ℓ) :
    ∀ (m : ℕ) (z : Fin m → Bool) (G : MultiBlock k' (Fin m) (fun _ => Fin ℓ)),
      (∀ i, G i ∈ D.supp) → (∀ i, blockDisj (G i) = z i) →
      ∀ (h : MultiBlock k' (Fin m) (fun _ => Fin ℓ) → ℝ), (((Fintype.card (Equiv.Perm (Fin ℓ)) ^ m : ℕ) : ℝ))⁻¹ *
          ∑ ρ : Fin m → Equiv.Perm (Fin ℓ), h (fun i => permBlockMat (ρ i) (G i)) =
        ((2 ^ m : ℕ) : ℝ) * ∑ y : MultiBlock k' (Fin m) (fun _ => Fin ℓ),
          (∏ i : Fin m, D.prob (y i)) * (if (fun i => blockDisj (y i)) = z then h y else 0)
  | 0, z, G, _, _, h => by
      have hz (y : MultiBlock k' (Fin 0) (fun _ => Fin ℓ)) : (fun i => blockDisj (y i)) = z := funext fun i => i.elim0
      have hu (f : MultiBlock k' (Fin 0) (fun _ => Fin ℓ)) : f = (fun i => i.elim0) := funext fun i => i.elim0
      have h0 (g : Fin 0 → Equiv.Perm (Fin ℓ)) : (fun i : Fin 0 => permBlockMat (g i) (G i)) = fun i => i.elim0 :=
        funext fun i => i.elim0
      rw [Fintype.sum_unique, sum_eq_single (fun i => i.elim0)
        (fun y _ hy => absurd (hu y) hy) (fun hm => absurd (mem_univ _) hm)]
      simp [pow_zero, hz, h0]
  | m + 1, z, G, hGs, hGz, h => by
      let Pℓ := Equiv.Perm (Fin ℓ); let MBm := MultiBlock k' (Fin m) (fun _ => Fin ℓ)
      let ePerm : (Fin (m + 1) → Pℓ) ≃ Pℓ × (Fin m → Pℓ) :=
        { toFun := fun ρ => (ρ 0, fun i => ρ i.succ), invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i, right_inv := fun ⟨_, _⟩ => rfl }
      let eDom : MultiBlock k' (Fin (m + 1)) (fun _ => Fin ℓ) ≃ BlockMat k' (Fin ℓ) × MBm :=
        { toFun := fun y => (y 0, fun i => y i.succ), invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i, right_inv := fun ⟨_, _⟩ => rfl }
      have hperm_eq : (∑ ρ : Fin (m + 1) → Pℓ, h (fun i => permBlockMat (ρ i) (G i))) =
          ∑ ρ₀ : Pℓ, ∑ ρ' : Fin m → Pℓ,
            h (Fin.cons (permBlockMat ρ₀ (G 0)) (fun i => permBlockMat (ρ' i) (G i.succ))) := by
        rw [Fintype.sum_equiv ePerm _ (fun p => h (Fin.cons (permBlockMat p.1 (G 0))
            (fun i => permBlockMat (p.2 i) (G i.succ)))) (fun ρ => by
            dsimp only [ePerm, Equiv.coe_fn_mk]; congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i),
          Fintype.sum_prod_type]
      have hpow : (((Fintype.card Pℓ ^ (m + 1) : ℕ) : ℝ))⁻¹ =
          ((Fintype.card Pℓ : ℝ))⁻¹ * (((Fintype.card Pℓ ^ m : ℕ) : ℝ))⁻¹ := by
        push_cast [pow_succ']; rw [mul_inv]
      rw [hperm_eq, hpow, mul_assoc, mul_sum]
      have hinner (ρ₀ : Equiv.Perm (Fin ℓ)) := symBlockDist_orbit_prod_avg D m (fun i => z i.succ) (fun i => G i.succ)
        (fun i => hGs i.succ) (fun i => hGz i.succ) (fun y' => h (Fin.cons (permBlockMat ρ₀ (G 0)) y'))
      dsimp only [Pℓ]; simp_rw [hinner]
      let gTail (ρ₀ : Pℓ) (y' : MBm) : ℝ :=
        if (fun i => blockDisj (y' i)) = fun i => z i.succ then h (Fin.cons (permBlockMat ρ₀ (G 0)) y') else 0
      have hswap : ((Fintype.card Pℓ : ℝ))⁻¹ * ∑ ρ₀ : Pℓ, ((2 ^ m : ℕ) : ℝ) * ∑ y' : MBm,
            (∏ i : Fin m, D.prob (y' i)) * gTail ρ₀ y' =
          ((2 ^ m : ℕ) : ℝ) * ∑ y' : MBm, (∏ i : Fin m, D.prob (y' i)) *
            (((Fintype.card Pℓ : ℝ))⁻¹ * ∑ ρ₀ : Pℓ, gTail ρ₀ y') := by
        have hsw1 : (∑ ρ₀ : Pℓ, ((2 ^ m : ℕ) : ℝ) * ∑ y' : MBm, (∏ i : Fin m, D.prob (y' i)) * gTail ρ₀ y') =
            ((2 ^ m : ℕ) : ℝ) * ∑ y' : MBm, (∏ i : Fin m, D.prob (y' i)) * ∑ ρ₀ : Pℓ, gTail ρ₀ y' := by
          rw [← mul_sum, sum_comm]; exact congrArg _ (sum_congr rfl fun _ _ => by rw [← mul_sum])
        rw [hsw1, mul_left_comm, mul_sum]; exact congrArg _ (sum_congr rfl fun _ _ => by rw [mul_left_comm])
      rw [hswap]
      have horb (y' : MBm) : (((Fintype.card Pℓ : ℝ))⁻¹ * ∑ ρ₀ : Pℓ, gTail ρ₀ y') =
          2 * ∑ x₀ : BlockMat k' (Fin ℓ), D.prob x₀ * (if blockDisj x₀ = z 0 then
            (if (fun i => blockDisj (y' i)) = fun i => z i.succ then h (Fin.cons x₀ y') else 0) else 0) :=
        D.orbit_uniform (z 0) (G 0) (hGs 0) (hGz 0)
          (fun x₀ => if (fun i => blockDisj (y' i)) = fun i => z i.succ then h (Fin.cons x₀ y') else 0)
      simp_rw [horb]
      have hdom_eq : (∑ y : MultiBlock k' (Fin (m + 1)) (fun _ => Fin ℓ),
            (∏ i : Fin (m + 1), D.prob (y i)) * (if (fun i => blockDisj (y i)) = z then h y else 0)) =
          ∑ y' : MBm, ∑ x₀ : BlockMat k' (Fin ℓ), (D.prob x₀ * ∏ i : Fin m, D.prob (y' i)) *
            (if blockDisj x₀ = z 0 ∧ (fun i => blockDisj (y' i)) = fun i => z i.succ then
              h (Fin.cons x₀ y') else 0) := by
        rw [Fintype.sum_equiv eDom _ (fun p => (D.prob p.1 * ∏ i : Fin m, D.prob (p.2 i)) *
            (if blockDisj p.1 = z 0 ∧ (fun i => blockDisj (p.2 i)) = fun i => z i.succ then
              h (Fin.cons p.1 p.2) else 0))
          (fun y => by
            dsimp only [eDom, Equiv.coe_fn_mk]; rw [Fin.prod_univ_succ]
            have hiff : (fun i : Fin (m + 1) => blockDisj (y i)) = z ↔
                blockDisj (y 0) = z 0 ∧ (fun i : Fin m => blockDisj (y i.succ)) = fun i => z i.succ :=
              ⟨fun h => ⟨congrFun h 0, funext fun i => congrFun h i.succ⟩,
               fun ⟨h0, hs⟩ => funext fun i => Fin.cases h0 (fun j => congrFun hs j) i⟩
            have hy_eq : Fin.cons (y 0) (fun i => y i.succ) = y :=
              funext fun i => Fin.cases rfl (fun _ => rfl) i
            rw [hy_eq]; split_ifs <;> simp_all), Fintype.sum_prod_type, sum_comm]
      rw [hdom_eq, show ((2 ^ (m + 1) : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) * 2 by push_cast [pow_succ']; ring, mul_assoc]
      congr 1; rw [mul_sum]; refine sum_congr rfl fun y' _ => ?_
      rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun x₀ _ => ?_
      by_cases h1 : blockDisj x₀ = z 0 <;>
        by_cases h2 : (fun i => blockDisj (y' i)) = fun i => z i.succ <;> simp [h1, h2]; ring
private def boolWeightSet (m u : ℕ) : Finset (Fin m → Bool) := univ.filter fun z : Fin m → Bool => boolTrueCount z = u
private theorem boolWeightSet_nonempty {m u : ℕ} (hu : u ≤ m) : (boolWeightSet m u).Nonempty := by
  refine ⟨fun i : Fin m => decide (i.val < u), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  dsimp only [boolTrueCount]; simp only [decide_eq_true_eq]
  exact (card_bij (fun i _ => i.val) (fun _ hi => mem_range.mpr (mem_filter.mp hi).2) (fun _ _ _ _ h => Fin.ext h)
    (fun b hb => ⟨⟨b, Nat.lt_of_lt_of_le (mem_range.mp hb) hu⟩,
      mem_filter.mpr ⟨mem_univ _, mem_range.mp hb⟩, rfl⟩)).trans (card_range u)
private theorem perm_vec_bool_avg {m u : ℕ} (z₀ : Fin m → Bool) (hz₀ : boolTrueCount z₀ = u)
    (Ψ : (Fin m → Bool) → ℝ) :
    ((Fintype.card (Equiv.Perm (Fin m)) : ℝ))⁻¹ * ∑ η : Equiv.Perm (Fin m), Ψ (fun i => z₀ (η i)) =
    (((boolWeightSet m u).card : ℝ))⁻¹ * ∑ z ∈ boolWeightSet m u, Ψ z := by
  have hP_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu : u ≤ m := hz₀ ▸ (card_filter_le univ _).trans_eq (Fintype.card_fin m)
  have hW_pos : (0 : ℝ) < ((boolWeightSet m u).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (boolWeightSet_nonempty hu))
  have hcard_eq : ∀ z₁ ∈ boolWeightSet m u,
      ∑ η : Equiv.Perm (Fin m), Ψ (fun i => z₁ (η i)) = ∑ η : Equiv.Perm (Fin m), Ψ (fun i => z₀ (η i)) := by
    intro z₁ hz₁; have h1u : boolTrueCount z₁ = u := (mem_filter.mp hz₁).2
    let S₁ := univ.filter fun i : Fin m => z₁ i = true; let S₀ := univ.filter fun i : Fin m => z₀ i = true
    let σ := permOfTwoWay S₁ S₀ (by dsimp only [S₁, S₀]; exact h1u.trans hz₀.symm)
    have hσ (i : Fin m) : z₀ (σ i) = z₁ i := by
      have hm : σ i ∈ S₀ ↔ i ∈ S₁ := permOfTwoWay_mem_iff S₁ S₀ (by dsimp only [S₁, S₀]; exact h1u.trans hz₀.symm) i
      by_cases hi : i ∈ S₁
      · rw [(mem_filter.mp (hm.mpr hi)).2, (mem_filter.mp hi).2]
      · have hn0 : σ i ∉ S₀ := fun h => hi (hm.mp h)
        rw [Bool.eq_false_iff.mpr fun h => hn0 (mem_filter.mpr ⟨mem_univ _, h⟩),
          Bool.eq_false_iff.mpr fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)]
    rw [← Fintype.sum_equiv (Equiv.mulLeft σ) (fun η => Ψ (fun i => z₁ (η i)))
      (fun η => Ψ (fun i => z₀ (η i))) (fun η => by simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, hσ])]
  have hact (η : Equiv.Perm (Fin m)) :
      ∑ z₁ ∈ boolWeightSet m u, Ψ (fun i => z₁ (η i)) = ∑ z' ∈ boolWeightSet m u, Ψ z' := by
    refine sum_bij (fun z₁ _ i => z₁ (η i)) (fun z₁ hz₁ => mem_filter.mpr ⟨mem_univ _, by
      rw [← (mem_filter.mp hz₁).2]; dsimp only [boolTrueCount]
      exact card_bij (fun i _ => η i) (fun i hi => by simpa using hi)
        (fun _ _ _ _ h => η.injective h) (fun i hi => ⟨η.symm i, by simpa using hi, by simp⟩)⟩)
      (fun _ _ _ _ h => funext fun i => by simpa using congrFun h (η.symm i))
      (fun z' hz' => ⟨fun i => z' (η.symm i), mem_filter.mpr ⟨mem_univ _, by
        rw [← (mem_filter.mp hz').2]; dsimp only [boolTrueCount]
        exact card_bij (fun i _ => η.symm i) (fun i hi => by simpa using hi)
          (fun _ _ _ _ h => η.symm.injective h) (fun i hi => ⟨η i, by simpa using hi, by simp⟩)⟩,
        funext fun i => by simp⟩) (fun _ _ => rfl)
  have hmul : ((boolWeightSet m u).card : ℝ) * ∑ η : Equiv.Perm (Fin m), Ψ (fun i => z₀ (η i)) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ z ∈ boolWeightSet m u, Ψ z := by
    rw [← nsmul_eq_mul, ← sum_const, sum_congr rfl fun z₁ hz₁ => (hcard_eq z₁ hz₁).symm,
      sum_comm, sum_congr rfl fun η _ => hact η, sum_const, nsmul_eq_mul, card_univ]
  field_simp [ne_of_gt hP_pos, ne_of_gt hW_pos]; linarith
private def padVec (m q j : ℕ) (Y : Fin j → Bool) (i : Fin m) : Bool :=
  if h : i.val / q < j then Y ⟨i.val / q, h⟩ else false
private theorem padVec_true_card {m R j q : ℕ} (hq : 0 < q) (hjq : ceilPow2 j * q = 2 ^ R)
    (hm : m = 2 ^ R) (Y : Fin j → Bool) : boolTrueCount (padVec m q j Y) = boolTrueCount Y * q := by
  subst hm; dsimp only [boolTrueCount]
  have hdiv_eq (a : ℕ) (r : Fin q) : (a * q + r.val) / q = a := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt r.isLt, Nat.zero_add]
  let fBij (p : ↥(univ.filter fun s : Fin j => Y s = true) × Fin q) :
      ↥(univ.filter fun i : Fin (2 ^ R) => padVec (2 ^ R) q j Y i = true) :=
    have hlt : p.1.1.val * q + p.2.val < 2 ^ R := by
      have h2 : p.1.1.val * q + q ≤ j * q := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q p.1.1.isLt
      have h3 : j * q ≤ 2 ^ R := hjq ▸ Nat.mul_le_mul_right q (le_ceilPow2 j)
      exact lt_of_lt_of_le (Nat.add_lt_add_left p.2.isLt _) (le_trans h2 h3)
    ⟨⟨p.1.1.val * q + p.2.val, hlt⟩, mem_filter.mpr ⟨mem_univ _, by
      dsimp only [padVec]; simp only [hdiv_eq, p.1.1.isLt, ↓reduceDIte, (mem_filter.mp p.1.2).2]⟩⟩
  rw [← Fintype.card_coe (univ.filter fun i : Fin (2 ^ R) => padVec (2 ^ R) q j Y i = true),
    ← Fintype.card_coe (univ.filter fun s : Fin j => Y s = true)]
  conv_rhs => rw [← Fintype.card_fin q, ← Fintype.card_prod]
  symm; refine Fintype.card_of_bijective (f := fBij) ⟨?_, ?_⟩
  · rintro ⟨⟨s₁, hs₁⟩, r₁⟩ ⟨⟨s₂, hs₂⟩, r₂⟩ h
    have hv := congrArg (fun x => x.1.val) h; dsimp only [fBij] at hv
    have hs_eq : s₁ = s₂ := Fin.ext (by rw [← hdiv_eq s₁.val r₁, ← hdiv_eq s₂.val r₂]; exact congrArg (· / q) hv)
    have hr_eq : r₁ = r₂ := Fin.ext (by
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt r₁.isLt, Nat.mod_eq_of_lt r₂.isLt] using congrArg (· % q) hv)
    subst hs_eq; subst hr_eq; rfl
  · rintro ⟨i, hi⟩; have hi_pad : padVec (2 ^ R) q j Y i = true := (mem_filter.mp hi).2
    by_cases hqi : i.val / q < j
    · simp only [padVec, hqi, ↓reduceDIte] at hi_pad
      exact ⟨(⟨⟨i.val / q, hqi⟩, mem_filter.mpr ⟨mem_univ _, hi_pad⟩⟩, ⟨i.val % q, Nat.mod_lt _ hq⟩),
        Subtype.ext (Fin.ext (by dsimp only [fBij]; exact Nat.div_add_mod' i.val q))⟩
    · simp only [padVec, hqi, ↓reduceDIte] at hi_pad; exact Bool.noConfusion hi_pad
private def padBlocks {k' ℓ : ℕ} (m q j : ℕ) (xFalse : BlockMat k' (Fin ℓ))
    (F : MultiBlock k' (Fin j) (fun _ => Fin ℓ)) (i : Fin m) : BlockMat k' (Fin ℓ) :=
  if h : i.val / q < j then F ⟨i.val / q, h⟩ else xFalse
private theorem tau_avg_eq {k' ℓ R j q : ℕ} (D : SymBlockDist k' ℓ) (hq : 0 < q)
    (hjq : ceilPow2 j * q = 2 ^ R) (xFalse : BlockMat k' (Fin ℓ))
    (hxFs : xFalse ∈ D.supp) (hxFv : blockDisj xFalse = false) (gY : MultiBlock k' (Fin (2 ^ R)) (fun _ => Fin ℓ) → ℝ)
    (accAvg : (Fin (2 ^ R) → Bool) → ℝ)
    (haccAvg : ∀ z, accAvg z = ((2 ^ (2 ^ R) : ℕ) : ℝ) * ∑ y : MultiBlock k' (Fin (2 ^ R)) (fun _ => Fin ℓ),
      (∏ i : Fin (2 ^ R), D.prob (y i)) * (if (fun i => blockDisj (y i)) = z then gY y else 0)) (f : Polynomial ℝ)
    (hf_eval : ∀ u : ℕ, u ≤ 2 ^ R → f.eval (u : ℝ) = (((boolWeightSet (2 ^ R) u).card : ℝ))⁻¹ *
      ∑ z ∈ boolWeightSet (2 ^ R) u, accAvg z) (F : MultiBlock k' (Fin j) (fun _ => Fin ℓ)) (hFs : ∀ r, F r ∈ D.supp) :
    (((Fintype.card (Equiv.Perm (Fin ℓ)) ^ (2 ^ R) : ℕ) : ℝ))⁻¹ * (((Fintype.card (Equiv.Perm (Fin (2 ^ R))) : ℝ))⁻¹ *
      ∑ ρ : Fin (2 ^ R) → Equiv.Perm (Fin ℓ), ∑ η : Equiv.Perm (Fin (2 ^ R)),
      gY (fun i => permBlockMat (ρ i) (padBlocks (2 ^ R) q j xFalse F (η i)))) =
    f.eval ((boolTrueCount (fun r => blockDisj (F r)) : ℝ) * ((2 ^ R : ℕ) : ℝ) / (ceilPow2 j : ℝ)) := by
  let m := 2 ^ R; let Pℓ := Equiv.Perm (Fin ℓ); let Pm := Equiv.Perm (Fin m)
  rw [sum_comm, mul_sum, mul_sum]
  have hper_η (η : Pm) : (((Fintype.card Pℓ ^ m : ℕ) : ℝ))⁻¹ * (((Fintype.card Pm : ℝ))⁻¹ * ∑ ρ : Fin m → Pℓ,
        gY (fun i => permBlockMat (ρ i) (padBlocks m q j xFalse F (η i)))) =
      ((Fintype.card Pm : ℝ))⁻¹ * accAvg (fun i => padVec m q j (fun r => blockDisj (F r)) (η i)) := by
    rw [mul_left_comm, symBlockDist_orbit_prod_avg D m (fun i => padVec m q j (fun r => blockDisj (F r)) (η i))
      (fun i => padBlocks m q j xFalse F (η i))
      (fun i => by dsimp only [padBlocks]; split_ifs <;> [exact hFs _; exact hxFs])
      (fun i => by dsimp only [padBlocks, padVec]; split_ifs <;> [rfl; exact hxFv]) gY, ← haccAvg]
  rw [sum_congr rfl fun η _ => hper_η η, ← mul_sum]
  have hcnt := padVec_true_card hq hjq rfl (fun r => blockDisj (F r))
  rw [perm_vec_bool_avg (padVec m q j (fun r => blockDisj (F r))) hcnt accAvg]
  have hu_le : boolTrueCount (fun r => blockDisj (F r)) * q ≤ m :=
    hcnt ▸ (card_filter_le univ _).trans_eq (Fintype.card_fin m)
  have harg : (boolTrueCount (fun r => blockDisj (F r)) : ℝ) * (m : ℝ) / (ceilPow2 j : ℝ) =
      ((boolTrueCount (fun r => blockDisj (F r)) * q : ℕ) : ℝ) := by
    have hJ_ne : (ceilPow2 j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (ceilPow2_pos j))
    rw [show (m : ℝ) = (ceilPow2 j : ℝ) * (q : ℝ) by exact_mod_cast hjq.symm]; push_cast; field_simp [hJ_ne]
  rw [harg, hf_eval _ hu_le]
private theorem sum_four_comm_weight {α₁ α₂ α₃ α₄ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype α₄]
    (c : ℝ) (p : α₁ → ℝ) (w : α₄ → ℝ) (g : α₁ → α₂ → α₃ → α₄ → ℝ) :
    (∑ a₁ : α₁, p a₁ * (c * ∑ a₂ : α₂, ∑ a₃ : α₃, ∑ a₄ : α₄, w a₄ * g a₁ a₂ a₃ a₄)) =
    c * ∑ a₂ : α₂, ∑ a₃ : α₃, ∑ a₄ : α₄, w a₄ * ∑ a₁ : α₁, p a₁ * g a₁ a₂ a₃ a₄ := by
  simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
private theorem randNOF_dyadic_corr_le {k' R ℓ N j q d : ℕ} (hℓ : 0 < ℓ)
    (D : SymBlockDist k' ℓ) {γ : ℝ} (hγ_nn : 0 ≤ γ) (hγ_small : (2 : ℝ) ^ 28 * γ ≤ 1)
    (hdisc : HasGammaParityDisc D γ) (RR : RandNOFProtocol (k' + 2) (fun _ => Fin N → Bool) Bool)
    (hjd : d ≤ j) (hj1 : 1 ≤ j) (hq_pos : 0 < q) (hjq : ceilPow2 j * q = 2 ^ R)
    (xFalse : BlockMat k' (Fin ℓ)) (hxF_supp : xFalse ∈ D.supp) (hxF_val : blockDisj xFalse = false)
    (h_d_le : RR.cost + 1 ≤ d) (f : Polynomial ℝ) (accAvg : (Fin (2 ^ R) → Bool) → ℝ)
    (haccAvg : ∀ z, accAvg z = ((2 ^ (2 ^ R) : ℕ) : ℝ) * ∑ y : MultiBlock k' (Fin (2 ^ R)) (fun _ => Fin ℓ),
      (∏ i : Fin (2 ^ R), D.prob (y i)) * (if (fun i => blockDisj (y i)) = z then
        ∑ r : Fin RR.numSeeds, RR.weight r *
          (if (RR.proto r).eval (fun p => embedBlockToDisjCoord hℓ (fun i => y i p)) = true then (1 : ℝ) else 0)
        else 0))
    (hf_eval : ∀ u : ℕ, u ≤ 2 ^ R → f.eval (u : ℝ) =
      (((boolWeightSet (2 ^ R) u).card : ℝ))⁻¹ * ∑ z ∈ boolWeightSet (2 ^ R) u, accAvg z) :
    |((2 ^ j : ℕ) : ℝ)⁻¹ * ∑ Y : Fin j → Bool,
      f.eval ((boolTrueCount Y : ℝ) * ((2 ^ R : ℕ) : ℝ) / (ceilPow2 j : ℝ)) * rChi univ Y| ≤
      ((1 / 2 : ℝ) ^ (3 * d)) / (8 : ℝ) ^ (4 * ceilPow2 j) := by
  let m := 2 ^ R; let J := ceilPow2 j
  let MBj := MultiBlock k' (Fin j) (fun _ => Fin ℓ); let MBm := MultiBlock k' (Fin m) (fun _ => Fin ℓ)
  let Pℓ := Equiv.Perm (Fin ℓ); let Pm := Equiv.Perm (Fin m)
  let embX (y : MBm) : NOFDomain (k' + 2) (fun _ => Fin N → Bool) := fun p => embedBlockToDisjCoord hℓ (fun i => y i p)
  let avgAccept (y : NOFDomain (k' + 2) (fun _ => Fin N → Bool)) : ℝ :=
    ∑ r : Fin RR.numSeeds, RR.weight r * (if (RR.proto r).eval y = true then (1 : ℝ) else 0)
  let cP : ℝ := ((Fintype.card Pℓ ^ m : ℕ) : ℝ)⁻¹ * ((Fintype.card Pm : ℝ))⁻¹
  let ev (ρ : Fin m → Pℓ) (η : Pm) (r_s : Fin RR.numSeeds) (F : MBj) : ℝ :=
    if (RR.proto r_s).eval (embX (fun i => permBlockMat (ρ i) (padBlocks m q j xFalse F (η i)))) = true then 1 else 0
  have h_tau_avg (F : MBj) (hFs : ∀ r, F r ∈ D.supp) :
      ((Fintype.card Pℓ ^ m : ℕ) : ℝ)⁻¹ * (((Fintype.card Pm : ℝ))⁻¹ *
        ∑ ρ : Fin m → Pℓ, ∑ η : Pm,
          avgAccept (embX (fun i => permBlockMat (ρ i) (padBlocks m q j xFalse F (η i))))) =
      f.eval ((boolTrueCount (fun r => blockDisj (F r)) : ℝ) * (m : ℝ) / (J : ℝ)) :=
    tau_avg_eq D hq_pos hjq xFalse hxF_supp hxF_val (fun y => avgAccept (embX y)) accAvg haccAvg f hf_eval F hFs
  have hexp_Y : ((2 ^ j : ℕ) : ℝ)⁻¹ * ∑ Y : Fin j → Bool,
        f.eval ((boolTrueCount Y : ℝ) * (m : ℝ) / (J : ℝ)) * rChi univ Y =
      ∑ F : MBj, (∏ r : Fin j, D.prob (F r)) *
        f.eval ((boolTrueCount (fun r => blockDisj (F r)) : ℝ) * (m : ℝ) / (J : ℝ)) * ∏ r : Fin j, blockSgn (F r) := by
    have hprob_Y (Y : Fin j → Bool) :
        ∑ F : MBj, (∏ r : Fin j, D.prob (F r)) * (if (fun r => blockDisj (F r)) = Y then (1 : ℝ) else 0) =
        ((2 ^ j : ℕ) : ℝ)⁻¹ := by
      have hs := symBlockDist_prod_fiber_mass D j Y; have hpos : ((2 ^ j : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hpos]; rw [mul_comm]; exact hs
    rw [mul_sum]; conv_lhs => arg 2; ext Y; rw [← hprob_Y Y, sum_mul]
    rw [sum_comm]; refine sum_congr rfl fun F _ => ?_
    rw [sum_eq_single (fun r => blockDisj (F r))
      (fun Y _ hY => by rw [ite_f hY.symm, mul_zero, zero_mul]) (fun h => absurd (mem_univ _) h)]
    rw [ite_t rfl, mul_one, ← mul_assoc]; rfl
  have hexp_avg : (∑ F : MBj, (∏ r : Fin j, D.prob (F r)) *
        f.eval ((boolTrueCount (fun r => blockDisj (F r)) : ℝ) * (m : ℝ) / (J : ℝ)) * ∏ r : Fin j, blockSgn (F r)) =
      cP * ∑ ρ : Fin m → Pℓ, ∑ η : Pm, ∑ r_s : Fin RR.numSeeds, RR.weight r_s *
        ∑ F : MBj, ((∏ r : Fin j, D.prob (F r)) * ∏ r : Fin j, blockSgn (F r)) * ev ρ η r_s F := by
    have hF_rw : (∑ F : MBj, (∏ r : Fin j, D.prob (F r)) *
          f.eval ((boolTrueCount (fun r => blockDisj (F r)) : ℝ) * (m : ℝ) / (J : ℝ)) * ∏ r : Fin j, blockSgn (F r)) =
        ∑ F : MBj, ((∏ r : Fin j, D.prob (F r)) * ∏ r : Fin j, blockSgn (F r)) *
          (cP * ∑ ρ : Fin m → Pℓ, ∑ η : Pm, ∑ r_s : Fin RR.numSeeds, RR.weight r_s * ev ρ η r_s F) := by
      refine sum_congr rfl fun F _ => ?_
      by_cases hFs : ∀ r, F r ∈ D.supp
      · rw [← h_tau_avg F hFs]; dsimp only [avgAccept, cP, ev]; ring
      · push Not at hFs; obtain ⟨r₀, hr₀⟩ := hFs
        have h0 : (∏ r : Fin j, D.prob (F r)) = 0 := prod_eq_zero (mem_univ r₀) (D.prob_eq_zero_of_not_mem _ hr₀)
        simp [h0]
    rw [hF_rw]
    exact @sum_four_comm_weight MBj (Fin m → Pℓ) Pm (Fin RR.numSeeds) _ _ _ _ cP
      (fun F => (∏ r : Fin j, D.prob (F r)) * ∏ r : Fin j, blockSgn (F r)) RR.weight (fun F ρ η r_s => ev ρ η r_s F)
  have hterm_bd (ρ : Fin m → Pℓ) (η : Pm) (r_s : Fin RR.numSeeds) :
      |∑ F : MBj, ((∏ r : Fin j, D.prob (F r)) * ∏ r : Fin j, blockSgn (F r)) * ev ρ η r_s F| ≤
      (2 : ℝ) ^ RR.cost * γ ^ j := by
    let π' := nofPull (fun p (v : Fin j → Fin ℓ → Bool) => embedBlockToDisjCoord hℓ (fun i e =>
      if h : (η i).val / q < j then v ⟨(η i).val / q, h⟩ ((ρ i).symm e) else xFalse p ((ρ i).symm e))) (RR.proto r_s)
    have hpull (F : MBj) :
        (RR.proto r_s).eval (embX (fun i => permBlockMat (ρ i) (padBlocks m q j xFalse F (η i)))) =
        π'.eval (fun p r => F r p) := by
      dsimp only [π']; rw [nofPull_eval]; congr 1; funext p c; dsimp only [embX]; congr 1
      funext i e; dsimp only [permBlockMat, padBlocks]; split_ifs <;> rfl
    have hzero : (∑ F : MBj, (∏ r : Fin j, D.prob (F r)) * ∏ r : Fin j, blockSgn (F r)) = 0 := by
      rw [show (∑ F : MBj, _) = ∑ F : MBj, ∏ r : Fin j, D.prob (F r) * blockSgn (F r) from
        sum_congr rfl fun _ _ => prod_mul_distrib.symm,
        ← Fintype.prod_sum (fun (_ : Fin j) (x : BlockMat k' (Fin ℓ)) => D.prob x * blockSgn x)]
      refine prod_eq_zero (mem_univ ⟨0, hj1⟩) ?_
      have h1 (x : BlockMat k' (Fin ℓ)) : D.prob x * blockSgn x =
          D.prob x * (if blockDisj x = false then (1 : ℝ) else 0) -
          D.prob x * (if blockDisj x = true then (1 : ℝ) else 0) := by
        dsimp only [blockSgn]; cases blockDisj x <;> simp [rSgn, SherstovApproxDegreeDualCore.sgn]
      simp_rw [h1, sum_sub_distrib, D.half false, D.half true, sub_self]
    have hhalf_eq : (∑ F : MBj, ((∏ r : Fin j, D.prob (F r)) * ∏ r : Fin j, blockSgn (F r)) * ev ρ η r_s F) =
        -(1 / 2 : ℝ) * ∑ F : MBj, (∏ r : Fin j, D.prob (F r)) *
          rSgn (π'.eval (fun p r => F r p)) * ∏ r : Fin j, blockSgn (F r) := by
      have hind (b : Bool) : (if b = true then (1 : ℝ) else 0) = 1 / 2 - (1 / 2 : ℝ) * rSgn b := by
        cases b <;> norm_num [rSgn, SherstovApproxDegreeDualCore.sgn]
      dsimp only [ev]; simp_rw [hpull, hind]
      have hsp : (∑ F : MBj, ((∏ r : Fin j, D.prob (F r)) * ∏ r : Fin j, blockSgn (F r)) *
            (1 / 2 - 1 / 2 * rSgn (π'.eval fun p r => F r p))) =
          (1 / 2 : ℝ) * (∑ F : MBj, (∏ r : Fin j, D.prob (F r)) * ∏ r : Fin j, blockSgn (F r)) -
          (1 / 2 : ℝ) * ∑ F : MBj, (∏ r : Fin j, D.prob (F r)) *
            rSgn (π'.eval fun p r => F r p) * ∏ r : Fin j, blockSgn (F r) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [hsp, hzero, mul_zero, zero_sub]; ring
    rw [hhalf_eq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hdisc_π := (hdisc j π').trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) ((nofPull_cost _ _).trans_le (RR.cost_le r_s))) (pow_nonneg hγ_nn j))
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans hdisc_π
  rw [hexp_Y, hexp_avg]
  have hP1_pos : (0 : ℝ) < ((Fintype.card Pℓ ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos Fintype.card_pos m)
  have hP2_pos : (0 : ℝ) < (Fintype.card Pm : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htot : |cP * ∑ ρ : Fin m → Pℓ, ∑ η : Pm, ∑ r_s : Fin RR.numSeeds, RR.weight r_s *
        ∑ F : MBj, ((∏ r : Fin j, D.prob (F r)) * ∏ r : Fin j, blockSgn (F r)) * ev ρ η r_s F| ≤
      (2 : ℝ) ^ RR.cost * γ ^ j := by
    rw [abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hP1_pos) (inv_pos.mpr hP2_pos))]
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ρ _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun η _ =>
        (abs_sum_le_sum_abs _ _).trans (by
          refine (sum_le_sum (s := (univ : Finset (Fin RR.numSeeds)))
            (g := fun r_s => RR.weight r_s * ((2 : ℝ) ^ RR.cost * γ ^ j)) fun r_s _ => by
            rw [abs_mul, abs_of_nonneg (RR.weight_nonneg r_s)]
            exact mul_le_mul_of_nonneg_left (hterm_bd ρ η r_s) (RR.weight_nonneg r_s)).trans
              (le_of_eq (by rw [← sum_mul, RR.weight_sum, one_mul]))))))
      (by positivity)).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_pi, prod_const, Fintype.card_fin, nsmul_eq_mul]
    push_cast at hP1_pos ⊢; field_simp [ne_of_gt hP1_pos, ne_of_gt hP2_pos]
  refine htot.trans ?_
  have hγ_le : γ ≤ (2 : ℝ)⁻¹ ^ 28 := by
    simpa [one_div, inv_pow] using (le_div_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ 28)).mpr hγ_small
  have hJ_le : 4 * J ≤ 8 * j := by have := ceilPow2_lt_two_mul hj1; omega
  have h1 : γ ^ j ≤ ((2 : ℝ)⁻¹ ^ 28) ^ j := pow_le_pow_left₀ hγ_nn hγ_le j
  have h2 : (8 : ℝ) ^ (4 * J) ≤ (2 : ℝ) ^ (24 * j) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [le_div_iff₀ (by positivity)]
  calc (2 : ℝ) ^ RR.cost * γ ^ j * (8 : ℝ) ^ (4 * J)
      ≤ (2 : ℝ) ^ RR.cost * ((2 : ℝ)⁻¹ ^ 28) ^ j * (2 : ℝ) ^ (24 * j) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ (RR.cost + 24 * j)) / (2 : ℝ) ^ (28 * j) := by
        rw [inv_pow, inv_pow, ← pow_mul, div_eq_mul_inv, pow_add]; ring
    _ ≤ ((2 : ℝ) ^ (3 * d))⁻¹ := by
        rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = (1 / 2 : ℝ) ^ (3 * d) := by rw [one_div, inv_pow]
/-- **Sherstov '14 Randomized `DISJ_{k, N}` Lower Bound Framework (`sherstov14_rand_disj_nof_lb_of_gamma_disc`):**
Any randomized `(k' + 2)`-party NOF protocol solving `disj (k' + 2) N` with error `≤ 1/3` over
`m = 2^R` blocks of size `ℓ` carrying a symmetric block distribution `D` of parity discrepancy
`γ ≤ 2^{-28}` satisfies `2^R ≤ 72 * RR.cost ^ 2`. -/
theorem sherstov14_rand_disj_nof_lb_of_gamma_disc {k' R ℓ N : ℕ} (hℓ : 0 < ℓ)
    (hmℓ : 2 ^ R * ℓ ≤ N) (D : SymBlockDist k' ℓ) {γ : ℝ} (hγ_nn : 0 ≤ γ)
    (hγ_small : (2 : ℝ) ^ 28 * γ ≤ 1) (hdisc : HasGammaParityDisc D γ)
    (RR : RandNOFProtocol (k' + 2) (fun _ => Fin N → Bool) Bool)
    (herr : ∀ y, RR.errProb (disj (k' + 2) N) y ≤ 1 / 3) : 2 ^ R ≤ 72 * RR.cost ^ 2 := by
  let m := 2 ^ R; have hm : 1 ≤ m := Nat.one_le_pow R 2 (by decide)
  by_cases hbig : 2 ^ R ≤ RR.cost
  · nlinarith [le_trans hm hbig]
  · have hd_le : RR.cost + 1 ≤ m := by dsimp only [m]; omega
    let MBm := MultiBlock k' (Fin m) (fun _ => Fin ℓ)
    let embX (y : MBm) : NOFDomain (k' + 2) (fun _ => Fin N → Bool) :=
      fun p => embedBlockToDisjCoord hℓ (fun i => y i p)
    let avgAccept (y : NOFDomain (k' + 2) (fun _ => Fin N → Bool)) : ℝ :=
      ∑ r : Fin RR.numSeeds, RR.weight r * (if (RR.proto r).eval y = true then (1 : ℝ) else 0)
    let accAvg (z : Fin m → Bool) : ℝ := ((2 ^ m : ℕ) : ℝ) * ∑ y : MBm,
      (∏ i : Fin m, D.prob (y i)) * (if (fun i => blockDisj (y i)) = z then avgAccept (embX y) else 0)
    let φ (u : ℕ) : ℝ := if u ≤ m then (((boolWeightSet m u).card : ℝ))⁻¹ * ∑ z ∈ boolWeightSet m u, accAvg z else 0
    let f : Polynomial ℝ := interpNat m φ; have hfdeg : f.natDegree ≤ m := interpNat_natDegree_le m φ
    have havg_err (y : MBm) : (0 ≤ avgAccept (embX y) ∧ avgAccept (embX y) ≤ 1) ∧
        (disj (k' + 2) N (embX y) = false → avgAccept (embX y) ≤ 1 / 3) ∧
        (disj (k' + 2) N (embX y) = true → |1 - avgAccept (embX y)| ≤ 1 / 3) := by
      have h0 : 0 ≤ avgAccept (embX y) :=
        sum_nonneg fun r _ => mul_nonneg (RR.weight_nonneg r) (by split_ifs <;> norm_num)
      have h1 : avgAccept (embX y) ≤ 1 :=
        (sum_le_sum (g := fun r => RR.weight r) fun r _ => by
          have := mul_le_mul_of_nonneg_left
            (by split_ifs <;> norm_num : (if (RR.proto r).eval (embX y) = true then (1 : ℝ) else 0) ≤ 1)
            (RR.weight_nonneg r)
          rwa [mul_one] at this).trans (le_of_eq RR.weight_sum)
      refine ⟨⟨h0, h1⟩, fun hf => ?_, fun ht => ?_⟩
      · have he := herr (embX y)
        have heq : avgAccept (embX y) = RR.errProb (disj (k' + 2) N) (embX y) :=
          sum_congr rfl fun r _ => by rw [hf]; cases (RR.proto r).eval (embX y) <;> simp
        linarith
      · have he := herr (embX y)
        have heq : 1 - avgAccept (embX y) = RR.errProb (disj (k' + 2) N) (embX y) := by
          dsimp only [avgAccept, RandNOFProtocol.errProb]; conv_lhs => lhs; rw [← RR.weight_sum]
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun r _ => by rw [ht]; cases (RR.proto r).eval (embX y) <;> simp
        rw [abs_of_nonneg (by linarith)]; linarith
    have hacc_zero : accAvg (fun _ => false) ≤ 1 / 3 ∧ 0 ≤ accAvg (fun _ => false) := by
      have hsub (y : MBm) :
          (∏ i : Fin m, D.prob (y i)) *
            (if (fun i => blockDisj (y i)) = fun _ => false then avgAccept (embX y) else 0) ≤
          (∏ i : Fin m, D.prob (y i)) * (if (fun i => blockDisj (y i)) = fun _ => false then (1 / 3 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left (by
          by_cases hy : (fun i => blockDisj (y i)) = fun _ => false
          · rw [ite_t hy, ite_t hy]
            have hdj : disj (k' + 2) N (embX y) = false := by
              rw [disj_embedBlockToDisj hℓ hmℓ y]; apply Bool.eq_false_iff.mpr; intro h
              simp only [rOr, SherstovApproxDegreeDualCore.orBool, decide_eq_true_eq] at h
              obtain ⟨i, hi⟩ := h; have := congrFun hy i; rw [hi] at this; cases this
            exact (havg_err y).2.1 hdj
          · rw [ite_f hy, ite_f hy]) (prod_nonneg fun i _ => D.prob_nonneg _)
      have hle : accAvg (fun _ => false) ≤ (1 / 3 : ℝ) * (((2 ^ m : ℕ) : ℝ) * ∑ y : MBm,
          (∏ i : Fin m, D.prob (y i)) * (if (fun i => blockDisj (y i)) = fun _ => false then (1 : ℝ) else 0)) := by
        dsimp only [accAvg]; rw [mul_comm (1 / 3 : ℝ), mul_assoc]
        refine mul_le_mul_of_nonneg_left ((sum_le_sum fun y _ => hsub y).trans (le_of_eq (by
          rw [sum_mul]; exact sum_congr rfl fun _ _ => by split_ifs <;> ring))) (by positivity)
      rw [symBlockDist_prod_fiber_mass D m _, mul_one] at hle
      exact ⟨hle, mul_nonneg (by positivity) (sum_nonneg fun y _ => mul_nonneg
        (prod_nonneg fun i _ => D.prob_nonneg _) (by split_ifs <;> [exact (havg_err y).1.1; exact le_rfl]))⟩
    have hacc_pos (z : Fin m → Bool) (hz : z ≠ fun _ => false) : |1 - accAvg z| ≤ 1 / 3 := by
      have hhex : ∃ i₀, z i₀ = true := by
        by_contra h; push Not at h; exact hz (funext fun i => Bool.eq_false_iff.mpr (h i))
      have hbd (y : MBm) :
          |(∏ i : Fin m, D.prob (y i)) * (if (fun i => blockDisj (y i)) = z then (1 - avgAccept (embX y)) else 0)| ≤
          (∏ i : Fin m, D.prob (y i)) * (if (fun i => blockDisj (y i)) = z then (1 / 3 : ℝ) else 0) := by
        have hnn := prod_nonneg fun i (_ : i ∈ univ) => D.prob_nonneg (y i)
        rw [abs_mul, abs_of_nonneg hnn]; refine mul_le_mul_of_nonneg_left ?_ hnn
        by_cases hy : (fun i => blockDisj (y i)) = z
        · rw [ite_t hy, ite_t hy]
          have hdj : disj (k' + 2) N (embX y) = true := by
            rw [disj_embedBlockToDisj hℓ hmℓ y]; obtain ⟨i₀, hi₀⟩ := hhex
            simp only [rOr, SherstovApproxDegreeDualCore.orBool, decide_eq_true_eq]
            exact ⟨i₀, (congrFun hy i₀).trans hi₀⟩
          exact (havg_err y).2.2 hdj
        · rw [ite_f hy, ite_f hy, abs_zero]
      have hdiff_eq : 1 - accAvg z = ((2 ^ m : ℕ) : ℝ) * ∑ y : MBm,
          (∏ i : Fin m, D.prob (y i)) * (if (fun i => blockDisj (y i)) = z then (1 - avgAccept (embX y)) else 0) := by
        conv_lhs => lhs; rw [← symBlockDist_prod_fiber_mass D m z]
        dsimp only [accAvg]; rw [← mul_sub, ← sum_sub_distrib]
        exact congrArg _ (sum_congr rfl fun _ _ => by split_ifs <;> ring)
      rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun y _ => hbd y)) (by positivity)).trans (le_of_eq ?_)
      have hfac : ((2 ^ m : ℕ) : ℝ) * ∑ y : MBm,
          (∏ i : Fin m, D.prob (y i)) * (if (fun i => blockDisj (y i)) = z then (1 / 3 : ℝ) else 0) =
          (1 / 3 : ℝ) * (((2 ^ m : ℕ) : ℝ) * ∑ y : MBm,
            (∏ i : Fin m, D.prob (y i)) * (if (fun i => blockDisj (y i)) = z then (1 : ℝ) else 0)) := by
        rw [mul_comm (1 / 3 : ℝ), mul_assoc]; congr 1; rw [sum_mul]
        exact sum_congr rfl fun _ _ => by split_ifs <;> ring
      rw [hfac, symBlockDist_prod_fiber_mass D m z, mul_one]
    obtain ⟨xFalse, hxF_supp, hxF_val⟩ := symBlockDist_exists_witness D false
    let d := RR.cost + 1; let δ : ℝ := (1 / 2 : ℝ) ^ (3 * d)
    have hcorr (j : ℕ) (hj : j ∈ Icc d m) : |((2 ^ j : ℕ) : ℝ)⁻¹ * ∑ Y : Fin j → Bool,
        f.eval ((boolTrueCount Y : ℝ) * (m : ℝ) / (ceilPow2 j : ℝ)) * rChi univ Y| ≤
        δ / (8 : ℝ) ^ (4 * ceilPow2 j) := by
      have hjd := (mem_Icc.mp hj).1; have hjm := (mem_Icc.mp hj).2
      obtain ⟨q, hqm⟩ := ceilPow2_dvd_pow2 (n := j) (R := R) hjm
      have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hqm; omega
      exact randNOF_dyadic_corr_le hℓ D hγ_nn hγ_small hdisc RR hjd
        (le_trans (by dsimp only [d]; omega) hjd) hq_pos hqm.symm xFalse hxF_supp hxF_val le_rfl
        f accAvg (fun _ => rfl) (fun u hu => by rw [interpNat_eval hu φ]; dsimp only [φ]; rw [ite_t hu])
    obtain ⟨g, hg_deg, hg_err⟩ := low_parity_corr_implies_low_deg_approx (R := R) (d := d)
      (by dsimp only [d]; omega) hd_le (by positivity) f hfdeg hcorr
    let P : Polynomial ℝ := Polynomial.C 1 - g.comp (Polynomial.C (m : ℝ) - Polynomial.X)
    have hP_deg : P.natDegree ≤ RR.cost := by
      have h1 : (g.comp (Polynomial.C (m : ℝ) - Polynomial.X)).natDegree ≤ g.natDegree * 1 :=
        Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ ((Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp) Polynomial.natDegree_X_le)))
      have h2 : P.natDegree ≤ max (Polynomial.C (1 : ℝ)).natDegree
          (g.comp (Polynomial.C (m : ℝ) - Polynomial.X)).natDegree := Polynomial.natDegree_sub_le _ _
      simp only [Polynomial.natDegree_C, Nat.zero_max] at h2; dsimp only [d] at hg_deg; omega
    have hδ_le : δ ≤ 1 / 8 := (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega :
      3 ≤ 3 * (RR.cost + 1))).trans (by norm_num)
    have hP0 (t : ℕ) (ht : t < m) : |P.eval (t : ℝ)| ≤ 11 / 24 := by
      have hmt : 1 ≤ m - t := by omega
      have hmt_le : m - t ≤ m := Nat.sub_le m t
      have hφ_err : |1 - φ (m - t)| ≤ 1 / 3 := by
        dsimp only [φ]; rw [ite_t hmt_le]
        have hW_pos : (0 : ℝ) < ((boolWeightSet m (m - t)).card : ℝ) :=
          Nat.cast_pos.mpr (card_pos.mpr (boolWeightSet_nonempty hmt_le))
        have hrew : 1 - ((boolWeightSet m (m - t)).card : ℝ)⁻¹ * ∑ z ∈ boolWeightSet m (m - t), accAvg z =
            ((boolWeightSet m (m - t)).card : ℝ)⁻¹ * ∑ z ∈ boolWeightSet m (m - t), (1 - accAvg z) := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub]; field_simp [ne_of_gt hW_pos]
        rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hW_pos)]
        have hsum_le : (∑ z ∈ boolWeightSet m (m - t), |1 - accAvg z|) ≤
            ∑ _z ∈ boolWeightSet m (m - t), (1 / 3 : ℝ) :=
          sum_le_sum fun z hz => hacc_pos z fun h0 => by
            have hc := (mem_filter.mp hz).2; rw [h0] at hc
            have hcz : boolTrueCount (fun _ : Fin m => false) = 0 := by simp [boolTrueCount]
            rw [hcz] at hc; omega
        exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans hsum_le) (by positivity)).trans
          (le_of_eq (by rw [sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (ne_of_gt hW_pos)]))
      have hgx := hg_err ((m - t : ℕ) : ℝ) ⟨Nat.cast_nonneg _, by exact_mod_cast hmt_le⟩
      rw [interpNat_eval hmt_le φ] at hgx
      have hP_eq : P.eval (t : ℝ) = 1 - g.eval ((m - t : ℕ) : ℝ) := by
        dsimp only [P]; rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Nat.cast_sub (le_of_lt ht)]
      rw [hP_eq]
      have htri := abs_add_le (1 - φ (m - t)) (φ (m - t) - g.eval ((m - t : ℕ) : ℝ))
      rw [show (1 - φ (m - t)) + (φ (m - t) - g.eval ((m - t : ℕ) : ℝ)) = 1 - g.eval ((m - t : ℕ) : ℝ) by ring] at htri
      linarith [abs_sub_comm (g.eval ((m - t : ℕ) : ℝ)) (φ (m - t)) ▸ hgx]
    have hP1 : |1 - P.eval (m : ℝ)| ≤ 11 / 24 := by
      have hφ0 : |φ 0| ≤ 1 / 3 := by
        dsimp only [φ]; rw [ite_t (Nat.zero_le m)]
        have hw0 : boolWeightSet m 0 = {fun _ => false} := by
          ext z; rw [boolWeightSet, mem_filter, mem_singleton]
          refine ⟨fun hz => funext fun i => ?_, fun hz => ⟨mem_univ _, by rw [hz]; simp [boolTrueCount]⟩⟩
          by_contra hnt
          have hi : i ∈ univ.filter fun s : Fin m => z s = true :=
            mem_filter.mpr ⟨mem_univ _, Bool.eq_true_of_not_eq_false hnt⟩
          have hpos := card_pos.mpr ⟨i, hi⟩
          have h0 : (univ.filter fun s : Fin m => z s = true).card = 0 := hz.2; omega
        rw [hw0, card_singleton, sum_singleton, Nat.cast_one, inv_one, one_mul, abs_of_nonneg hacc_zero.2]
        exact hacc_zero.1
      have hgx := hg_err 0 ⟨le_rfl, Nat.cast_nonneg m⟩
      rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, interpNat_eval (Nat.zero_le m) φ, Nat.cast_zero] at hgx
      have hP_eq : 1 - P.eval (m : ℝ) = g.eval 0 := by
        dsimp only [P]; rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_self]; ring
      rw [hP_eq]; have htri := abs_add_le (g.eval 0 - φ 0) (φ 0); rw [sub_add_cancel] at htri; linarith
    have huniv := approx_or_univariate_deg_lb hm
      (by norm_num : (0 : ℝ) ≤ 11 / 24) (by norm_num : 2 * (11 / 24 : ℝ) < 1) P hP0 hP1
    have hsq : (P.natDegree : ℝ) ^ 2 ≤ (RR.cost : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hP_deg) 2
    exact_mod_cast (by linarith : (m : ℝ) ≤ 72 * (RR.cost : ℝ) ^ 2)

end PNP.SherstovDirectionalDerivNOFDisjCore
