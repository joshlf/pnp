/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
import PNP.BHPThKStrictHierarchyAndGaps
import PNP.BunThalerAndOrDualConstruction
import PNP.MultipartyNOFAndLSProtocolCore
import PNP.SherstovDirectionalDerivNOFDisjCore

/-!
# Unconditional BHP `NOFSearchLB` Discharge, Sherstov '14 `k = 2` Instantiation, & Sherstov '18 Threshold Degree

This module discharges the open multiparty Number-on-Forehead (NOF) hypothesis of
`PNP.BHPThKStrictHierarchyAndGaps` unconditionally via `PNP.SherstovDirectionalDerivNOFDisjCore`
and formalizes the threshold-degree composition framework of Sherstov (*SICOMP* 2018):

1. **Unconditional Discharge of `BHP` `NOFSearchLB` & `Th(k - 1) ⊊ Th(k)` (`k = Θ(log n)`):**
   - Exact zero-overhead reduction (`solvesSearch_hForm_to_disj`): any `k`-party NOF protocol `π`
     solving the falsified-axiom search problem of `H_{k, n}` (`hForm k n`) decides `disj k n`
     via `nofMap (fun o => decide (o ≠ n)) π` with identical communication cost.
   - Unconditionally proves `PNP.BHPThKStrictHierarchyAndGaps.NOFSearchLB (k' + 2) n L` with
     `L = n / (16 * (2 ^ (k' + 1) - 1) ^ 2)` (`sherstov16_unconditional_bhp_nofSearchLB`),
     discharging `hForm_thK_pred_bounds_of_nof_hyp`, `treeThD_bounds_of_nof_search_lb`,
     `NoLowRankRefutation`, `rank_gap_closure_consistent`, and turning `bhp_thk_strict_hierarchy`
     into an unconditional `k = Θ(log n)` `Th(k - 1) ⊊ Th(k)` separation.
2. **Unconditional `2`-Party Sherstov '14 Instantiation (`sherstov14_rand_disj2_nof_lb`):**
   - Constructs the balanced `S_{2t}`-symmetric block distribution `twoPartySymDist` (`|x 0| = 1`,
     `|x 1| = t`), proves `HasGammaParityDisc (twoPartySymDist t ht) (1 / √(2t - 1))` via the
     centered Gram-matrix eigenvalue bound, and instantiates `sherstov14_rand_disj_nof_lb_of_gamma_disc`
     to obtain an unconditional `Ω(√N)` randomized `2`-party `DISJ` lower bound.
3. **Sherstov '18 Threshold Degree Lower Bound (`doi:10.1137/15M1015704`):**
   - Proves `sherstov18_or_comp_thresholdDeg_lb`: for any `f : Assignment m → Bool` admitting a
     one-sided dual `ψ` of pure high degree `D` and false-positive weight `λ < 1 / 8`, the
     composition `OR_t ∘ f` has threshold degree `> d` whenever `d < D` and `2 * d ≤ t`
     (proved via symmetrized expectations `R(k)`, exact falling-factorial degree-`≤ d`
     interpolation, and Lagrange interpolation on `{t - d, ..., t}`).
   - Instantiates unconditionally on `AND_m` via `explicitANDDual` (`λ = 25 / 281 < 1 / 8`),
     recovering Minsky–Papert `Ω(N^{1/3})` (`sherstov18_minsky_papert_or_and_lb`), proves the
     Minsky–Papert barrier-breaking transfer (`sherstov18_breaks_minsky_papert`: any depth-2 inner
     function with `OneSidedDual` of degree `D = Ω(M^{2/3})` lifts to `deg_± = Ω(N^{2/5}) > N^{1/3}`),
     and constructs explicit depth-`d` alternating `{AND, OR}`-formulas `AndOrFormula` /
     `sherstovDepthFormula` of size `O(m^{2d - 1})` with Bun–Thaler `PureHighDeg`
     `Ω(m^{d - 1}) = Ω(N^{(d - 1) / (2d - 1)})`.

## References

- Paul Beame, Trinh Huynh, and Toniann Pitassi (2010), *Hardness amplification in proof complexity*,
  *STOC '10*, pp. 87–96, `doi:10.1145/1806689.1806703`.
- Alexander A. Sherstov (2014), *Communication lower bounds using directional derivatives*,
  *J. ACM* 61(6):34:1–34:71, `doi:10.1145/2629334`.
- Alexander A. Sherstov (2016), *The multiplying power of randomness and the multiparty
  communication complexity of set disjointness*, *SIAM J. Comput.* 45(4):1458–1489,
  `doi:10.1137/120891587`.
- Alexander A. Sherstov (2018), *Breaking the Minsky–Papert barrier for constant-depth circuits*,
  *SIAM J. Comput.* 47(5):1809–1857, `doi:10.1137/15M1015704`.
-/

set_option autoImplicit false

namespace PNP.SherstovThresholdDegAndBHPDischarge

open scoped BigOperators
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.BHPThKStrictHierarchyAndGaps
open PNP.SherstovApproxDegreeDualCore
open PNP.SherstovDirectionalDerivNOFDisjCore
open PNP.BunThalerDualCompositionCore
open PNP.BunThalerAndOrDualConstruction

private theorem ite_t {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by
  simp only [h, ↓reduceIte]

private theorem ite_f {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by
  simp only [h, ↓reduceIte]

private abbrev rSgn := SherstovApproxDegreeDualCore.sgn

/-! ## Section 1: Unconditional Discharge of BHP `NOFSearchLB` & `Th(k - 1) ⊊ Th(k)` (`k = Θ(log n)`) -/

/-- `allOn (nofEnc x) i = true` holds iff every party `p` holds `true` at coordinate `i`. -/
theorem allOn_nofEnc_iff {k n : Nat} (x : NOFDomain k (fun _ => Fin n → Bool)) (i : Fin n) :
    allOn (nofEnc x) i = true ↔ ∀ p : Fin k, x p i = true := by
  simp [allOn, nofEnc]

/-- Exact search-to-decision reduction: any `k`-party NOF protocol solving the falsified-axiom
search problem of `hForm k n` decides `disj k n` via `o ↦ decide (o ≠ n)` at the same cost. -/
theorem solvesSearch_hForm_to_disj {k n : Nat}
    (π : NOFProtocol k (fun _ => Fin n → Bool) Nat)
    (hsol : SolvesSearch (nofModel k (fun _ => Fin n → Bool))
      ((hForm k n).map (fun ℓ x => ℓ (nofEnc x))) π)
    (x : NOFDomain k (fun _ => Fin n → Bool)) :
    (nofMap (fun o => decide (o ≠ n)) π).eval x = disj k n x := by
  rw [nofMap_eval]
  obtain ⟨hlt, hfalse⟩ := hsol x
  change π.eval x < ((hForm k n).map (fun ℓ x => ℓ (nofEnc x))).length at hlt
  change axLine ((hForm k n).map (fun ℓ x => ℓ (nofEnc x))) (π.eval x) x = false at hfalse
  have hlen : ((hForm k n).map (fun ℓ x => ℓ (nofEnc x))).length = n + 1 := by
    rw [List.length_map, hForm_length]
  have hax_eq : axLine ((hForm k n).map (fun ℓ x => ℓ (nofEnc x))) (π.eval x) x =
      axLine (hForm k n) (π.eval x) (nofEnc x) := by
    simp only [axLine, List.getElem?_map]
    have hlt' : π.eval x < (hForm k n).length := by rw [hForm_length]; omega
    rw [List.getElem?_eq_getElem hlt']; rfl
  rw [hax_eq] at hfalse
  unfold BPSNOFDiscrepancyAndGIPBounds.disj; rw [decide_eq_decide]
  constructor
  · intro hne
    have hlt_n : π.eval x < n := by omega
    rw [axLine_hForm_unit (π.eval x) hlt_n, unitPoly_line] at hfalse
    have hon : allOn (nofEnc x) ⟨π.eval x, hlt_n⟩ = true := by
      cases h : allOn (nofEnc x) ⟨π.eval x, hlt_n⟩ <;> simp [h] at hfalse ⊢
    exact ⟨⟨π.eval x, hlt_n⟩, (allOn_nofEnc_iff x _).mp hon⟩
  · rintro ⟨i, hi⟩ heq
    rw [heq, axLine_hForm_big, bigPoly_line] at hfalse
    have hbig : decide (∃ j : Fin n, allOn (nofEnc x) j = true) = true :=
      decide_eq_true ⟨i, (allOn_nofEnc_iff x i).mpr hi⟩
    rw [hbig] at hfalse; cases hfalse

/-- **Unconditional Discharge of `PNP.BHPThKStrictHierarchyAndGaps.NOFSearchLB`:**
For every `k' ≥ 0` (`k = k' + 2`) and `n : Nat`, every `(k' + 2)`-party NOF protocol solving the
falsified-axiom search problem of `H_{k'+2, n}` has communication cost at least
`n / (16 * (2^(k' + 1) - 1)^2)` (`Ω(n / 4^k)`). -/
theorem sherstov16_unconditional_bhp_nofSearchLB (k' n : Nat) :
    NOFSearchLB (k' + 2) n (n / (16 * (2 ^ (k' + 1) - 1) ^ 2)) := by
  intro π hsol
  have hcomp := solvesSearch_hForm_to_disj π hsol
  have hlb := sherstov16_det_disj_nof_lb_div (nofMap (fun o => decide (o ≠ n)) π) hcomp
  rwa [nofMap_cost] at hlb

/-- **Unconditional `Th(k - 1)` Rank & Tree-Size Lower Bounds (`sherstov16_unconditional_bhp_thK_pred_bounds`):**
Directly discharges `PNP.BHPThKStrictHierarchyAndGaps.hForm_thK_pred_bounds_of_nof_hyp` without any
NOF communication hypothesis for all `k = k' + 2` and `n`. -/
theorem sherstov16_unconditional_bhp_thK_pred_bounds (k' n : Nat) {W b : Nat}
    (hW : 2 * (k' + 2) - 1 ≤ W) (hb : 2 * W < 2 ^ b)
    {T : SemTree (HVar (k' + 2) n → Bool)} (h : ThKRefutation (k' + 1) W (hForm (k' + 2) n) T) :
    let L := n / (16 * (2 ^ (k' + 1) - 1) ^ 2)
    L ≤ ((k' + 2) * b) * T.depth ∧
      ∀ t, ((k' + 2) * b) * (t + 3) < L → 3 ^ t < 2 ^ t * T.axLeaves :=
  hForm_thK_pred_bounds_of_nof_hyp (k' + 2) n (by omega) hW hb
    (sherstov16_unconditional_bhp_nofSearchLB k' n) h

/-- **Unconditional `Tree-Th(d)` Rank & Size Bounds (`sherstov16_unconditional_treeThD_bounds`):**
Directly discharges `PNP.MultipartyNOFAndLSProtocolCore.treeThD_bounds_of_nof_search_lb` on
`hForm (k' + 2) n` for all `d = k' + 1`. -/
theorem sherstov16_unconditional_treeThD_bounds (k' n : Nat) {W b : Nat}
    (hW : 2 * (k' + 2) - 1 ≤ W) (hb : 2 * W < 2 ^ b)
    {T : SemTree (HVar (k' + 2) n → Bool)} (h : ThKRefutation (k' + 1) W (hForm (k' + 2) n) T) :
    let L := n / (16 * (2 ^ (k' + 1) - 1) ^ 2)
    L ≤ (k' + 2) * b * T.depth ∧
    (∀ t, (k' + 2) * b * (t + 3) < L → 3 ^ t < 2 ^ t * T.axLeaves) ∧
    L ≤ (k' + 2) * b * (2 * Nat.clog 2 T.axLeaves + 3) := by
  refine treeThD_bounds_of_nof_search_lb (d := k' + 1) (e := n)
    (sherstov16_unconditional_bhp_nofSearchLB k' n) hb (fun i hne hlt => ?_) h
  have hlt' : i < n := by rw [hForm_length] at hlt; omega
  rw [axLine_hForm_unit i hlt']
  exact isThLine_mono (by omega) hW (unitPoly_isThLine (by omega) ⟨i, hlt'⟩)

/-- **Unconditional `Th(k - 1)` Rank-Gap Witness (`sherstov16_unconditional_thK_rank_gap`):**
For any `ρ` with `(k' + 2) * b * ρ < n / (16 * (2^(k' + 1) - 1)^2)`, `H_{k'+2, n}` admits no
`Th(k' + 1)` refutation of weight `≤ W` and rank `≤ ρ`. -/
theorem sherstov16_unconditional_thK_rank_gap (k' n : Nat) {W b ρ : Nat}
    (hW : 2 * (k' + 2) - 1 ≤ W) (hb : 2 * W < 2 ^ b)
    (hρ : ((k' + 2) * b) * ρ < n / (16 * (2 ^ (k' + 1) - 1) ^ 2)) :
    NoLowRankRefutation (k' + 1) W ρ (hForm (k' + 2) n) := by
  intro T hT
  have hdep := (sherstov16_unconditional_bhp_thK_pred_bounds k' n hW hb hT).1
  by_contra hle
  have hmul : ((k' + 2) * b) * T.depth ≤ ((k' + 2) * b) * ρ :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- **Unconditional Rank-Closure Consistency (`sherstov16_unconditional_rank_gap_closure_consistent`):**
Every line derived from `H_{k'+2, n}` by a valid tree-like `Th(k' + 1)` derivation of weight `≤ W`
and rank `≤ ρ < L / ((k' + 2) * b)` is satisfiable. -/
theorem sherstov16_unconditional_rank_gap_closure_consistent (k' n : Nat) {W b ρ : Nat}
    (hW : 2 * (k' + 2) - 1 ≤ W) (hb : 2 * W < 2 ^ b)
    (hρ : ((k' + 2) * b) * ρ < n / (16 * (2 ^ (k' + 1) - 1) ^ 2))
    (T : SemTree (HVar (k' + 2) n → Bool)) (hv : T.Valid (hForm (k' + 2) n))
    (hh : ∀ σ, T.HypsTrue σ) (hl : T.NonAxLines (IsThLine (k' + 1) W)) (hd : T.depth ≤ ρ) :
    ∃ σ, T.line σ = true :=
  rank_gap_closure_consistent (sherstov16_unconditional_thK_rank_gap k' n hW hb hρ) T hv hh hl hd

/-- **Unconditional `Th(k - 1) ⊊ Th(k)` Hierarchy (`k = Θ(log n)`):**
Unconditionally discharges `bhp_thk_strict_hierarchy` up to `k = Θ(log n)` via Sherstov '16.
On `H_{k' + 2, 2^s}` with `2 * (k' + 2) - 1 ≤ 2^s`:
1. `Th(k' + 2)` refutes `H_{k' + 2, 2^s}` in rank `s + 1` and weight `2^s` (from `bhp_thk_strict_hierarchy`);
2. Every `Th(k' + 1)` refutation of weight `≤ 2^s` has rank `d` satisfying
   `2^s / (16 * (2^(k' + 1) - 1)^2) ≤ (k' + 2) * (s + 2) * d` and exponential axiom leaves whenever
   `(k' + 2) * (s + 2) * (t + 3) < 2^s / (16 * (2^(k' + 1) - 1)^2)`.
In particular, whenever `2 * (k' + 1) + 4 < s` (i.e., `k ≤ (1/2 - ε) log₂ n`), the `Th(k - 1)`
rank lower bound is super-logarithmic (`2^{Ω(s)} / (k s)`) while `Th(k)` rank is `s + 1`. -/
theorem sherstov16_unconditional_bhp_strict_hierarchy_logn (k' s : Nat)
    (hW : 2 * (k' + 2) - 1 ≤ 2 ^ s) :
    (∃ T : SemTree (HVar (k' + 2) (2 ^ s) → Bool),
      ThKRefutation (k' + 2) (2 ^ s) (hForm (k' + 2) (2 ^ s)) T ∧ T.depth = s + 1) ∧
    (∀ T : SemTree (HVar (k' + 2) (2 ^ s) → Bool),
      ThKRefutation (k' + 1) (2 ^ s) (hForm (k' + 2) (2 ^ s)) T →
        let L := 2 ^ s / (16 * (2 ^ (k' + 1) - 1) ^ 2)
        L ≤ ((k' + 2) * (s + 2)) * T.depth ∧
          ∀ t, ((k' + 2) * (s + 2)) * (t + 3) < L → 3 ^ t < 2 ^ t * T.axLeaves) := by
  have hclog : Nat.clog 2 (2 ^ s) = s := Nat.clog_pow 2 s (by decide)
  have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hb : 2 * 2 ^ s < 2 ^ (s + 2) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  refine ⟨?_, fun T hT => sherstov16_unconditional_bhp_thK_pred_bounds k' (2 ^ s) hW hb hT⟩
  obtain ⟨T, hT, hd⟩ := bhp_thk_strict_hierarchy.2.1 (k' + 2) (2 ^ s) (by omega) hpos
  exact ⟨T, hT, by rw [hd, hclog]⟩

/-! ## Section 2: Unconditional `2`-Party Sherstov '14 `Ω(√N)` Instantiation -/

/-- Concrete two-party matrix encoding `(v, T)` into `BlockMat 0 (Fin (2 * t))`. -/
def twoPartyMat (t : ℕ) (v : Fin (2 * t)) (T : Finset (Fin (2 * t))) : BlockMat 0 (Fin (2 * t)) :=
  fun p e => match p with | ⟨0, _⟩ => decide (e = v) | ⟨1, _⟩ => decide (e ∈ T)

private abbrev TwoPartySub (t : ℕ) := {T : Finset (Fin (2 * t)) // T.card = t}
private def twoPartySymSupp (t : ℕ) : Finset (BlockMat 0 (Fin (2 * t))) :=
  univ.filter fun x =>
    (univ.filter fun e => x 0 e = true).card = 1 ∧ (univ.filter fun e => x 1 e = true).card = t

private theorem twoPartyMat_mem_supp {t : ℕ} {v : Fin (2 * t)} {T : Finset (Fin (2 * t))}
    (hT : T.card = t) : twoPartyMat t v T ∈ twoPartySymSupp t :=
  mem_filter.mpr ⟨mem_univ _,
    by rw [show (univ.filter fun e : Fin (2 * t) => twoPartyMat t v T 0 e = true) = {v} by
        ext; simp [twoPartyMat], card_singleton],
    by rw [show (univ.filter fun e : Fin (2 * t) => twoPartyMat t v T 1 e = true) = T by
        ext; simp [twoPartyMat], hT]⟩

private noncomputable def twoPartyEquiv (t : ℕ) :
    {x : BlockMat 0 (Fin (2 * t)) // x ∈ twoPartySymSupp t} ≃ Fin (2 * t) × TwoPartySub t where
  toFun x := let hx := (mem_filter.mp x.2).2
    (Classical.choose (card_eq_one.mp hx.1), ⟨univ.filter fun e => x.1 1 e = true, hx.2⟩)
  invFun p := ⟨twoPartyMat t p.1 p.2.1, twoPartyMat_mem_supp p.2.2⟩
  left_inv x := Subtype.ext <| by
    have hx := (mem_filter.mp x.2).2
    have hv := Classical.choose_spec (card_eq_one.mp hx.1)
    funext p e; fin_cases p
    · have hiff : e = Classical.choose (card_eq_one.mp hx.1) ↔ x.1 0 e = true := by
        rw [← mem_singleton, ← hv, mem_filter]; simp
      rw [Bool.eq_iff_iff]; simp only [twoPartyMat, decide_eq_true_eq]; simpa using hiff
    · simp [twoPartyMat]
  right_inv p := Prod.ext (by
    dsimp only
    have hv := Classical.choose_spec (card_eq_one.mp
      ((mem_filter.mp (twoPartyMat_mem_supp (v := p.1) p.2.2)).2.1))
    have hmem : p.1 ∈ univ.filter (fun e : Fin (2 * t) => twoPartyMat t p.1 p.2.1 0 e = true) := by
      simp [twoPartyMat]
    rw [hv, mem_singleton] at hmem; exact hmem.symm)
    (Subtype.ext (Finset.ext fun _ => by simp [twoPartyMat]))

private theorem twoPartySymSupp_card {t : ℕ} :
    (twoPartySymSupp t).card = 2 * t * Fintype.card (TwoPartySub t) := by
  rw [← Fintype.card_coe, Fintype.card_congr (twoPartyEquiv t), Fintype.card_prod, Fintype.card_fin]

private def defaultSubsetHalf (t : ℕ) : TwoPartySub t :=
  ⟨(range t).attach.map ⟨fun i => ⟨i.1, by have := mem_range.mp i.2; omega⟩,
      fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩, by simp⟩

private theorem blockDisj_twoPartyMat {t : ℕ} (v : Fin (2 * t)) (T : Finset (Fin (2 * t))) :
    blockDisj (twoPartyMat t v T) = decide (v ∈ T) := by
  rw [blockDisj, decide_eq_decide]
  refine ⟨fun ⟨e, he⟩ => ?_, fun hv => ⟨v, fun p => by fin_cases p <;> simp [twoPartyMat, hv]⟩⟩
  have h0 : e = v := by simpa [twoPartyMat] using he 0
  subst h0; simpa [twoPartyMat] using he 1

private theorem permBlockMat_twoPartyMat {t : ℕ} (ρ : Equiv.Perm (Fin (2 * t)))
    (v : Fin (2 * t)) (T : Finset (Fin (2 * t))) :
    permBlockMat ρ (twoPartyMat t v T) = twoPartyMat t (ρ v) (T.map ρ.toEmbedding) := by
  funext p e; fin_cases p
  · simp [permBlockMat, twoPartyMat, ρ.symm_apply_eq]
  · simp only [permBlockMat, twoPartyMat, mem_map, Equiv.coe_toEmbedding]
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨ρ.symm e, h, by simp⟩, fun ⟨a, ha, hae⟩ => by rw [← hae, ρ.symm_apply_apply]; exact ha⟩

private theorem twoPartySymSupp_perm {t : ℕ} (ρ : Equiv.Perm (Fin (2 * t)))
    {x : BlockMat 0 (Fin (2 * t))} (hx : x ∈ twoPartySymSupp t) :
    permBlockMat ρ x ∈ twoPartySymSupp t := by
  let p := twoPartyEquiv t ⟨x, hx⟩
  have hpx : twoPartyMat t p.1 p.2.1 = x := congrArg Subtype.val ((twoPartyEquiv t).left_inv ⟨x, hx⟩)
  rw [← hpx, permBlockMat_twoPartyMat]; exact twoPartyMat_mem_supp (by rw [card_map]; exact p.2.2)

private theorem twoPartySymFiber_card (t : ℕ) (_ht : 1 ≤ t) (b : Bool) :
    (((twoPartySymSupp t).filter fun y => blockDisj y = b).card : ℝ) = ((twoPartySymSupp t).card : ℝ) / 2 := by
  have hfc : (((twoPartySymSupp t).filter fun y => blockDisj y = b).card : ℝ) =
      ∑ x : {x // x ∈ twoPartySymSupp t}, (if blockDisj x.1 = b then (1 : ℝ) else 0) := by
    rw [card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_coe_sort (twoPartySymSupp t) (fun x => if blockDisj x = b then (1 : ℝ) else 0)]
  rw [hfc, Fintype.sum_equiv (twoPartyEquiv t) _ (fun p => if decide (p.1 ∈ p.2.1) = b then (1 : ℝ) else 0)
    (fun x => by
      have hpx : twoPartyMat t (twoPartyEquiv t x).1 (twoPartyEquiv t x).2.1 = x.1 :=
        congrArg Subtype.val ((twoPartyEquiv t).left_inv x)
      rw [← hpx, blockDisj_twoPartyMat]),
    Fintype.sum_prod_type, sum_comm]
  have hinner (T : TwoPartySub t) : (∑ v : Fin (2 * t), if decide (v ∈ T.1) = b then (1 : ℝ) else 0) = (t : ℝ) := by
    have hc : (∑ v : Fin (2 * t), if decide (v ∈ T.1) = b then (1 : ℝ) else 0) =
        (((univ.filter fun v : Fin (2 * t) => decide (v ∈ T.1) = b).card : ℕ) : ℝ) := by
      rw [card_filter, Nat.cast_sum]; exact sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [hc]; cases b
    · rw [show (univ.filter fun v : Fin (2 * t) => decide (v ∈ T.1) = false) = univ \ T.1 by ext; simp,
        card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, T.2]
      exact_mod_cast (by omega : 2 * t - t = t)
    · rw [show (univ.filter fun v : Fin (2 * t) => decide (v ∈ T.1) = true) = T.1 by ext; simp, T.2]
  simp_rw [hinner, sum_const, card_univ, nsmul_eq_mul, twoPartySymSupp_card]; push_cast; ring

/-- Unconditional 2-party symmetric block distribution on `2 * t` coordinates (`|x 0| = 1`, `|x 1| = t`). -/
noncomputable def twoPartySymDist (t : ℕ) (ht : 1 ≤ t) : SymBlockDist 0 (2 * t) where
  supp := twoPartySymSupp t
  prob x := if x ∈ twoPartySymSupp t then ((twoPartySymSupp t).card : ℝ)⁻¹ else 0
  prob_nonneg x := by split_ifs <;> positivity
  prob_sum := by
    have hpos : (0 : ℝ) < ((twoPartySymSupp t).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr
      ⟨twoPartyMat t ⟨0, by omega⟩ (defaultSubsetHalf t).1, twoPartyMat_mem_supp (defaultSubsetHalf t).2⟩)
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hpos)]
  prob_eq_zero_of_not_mem _ hx := ite_f hx
  perm_mem_supp ρ _ hx := twoPartySymSupp_perm ρ hx
  half b := by
    have hpos : (0 : ℝ) < ((twoPartySymSupp t).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr
      ⟨twoPartyMat t ⟨0, by omega⟩ (defaultSubsetHalf t).1, twoPartyMat_mem_supp (defaultSubsetHalf t).2⟩)
    rw [← sum_subset (subset_univ (twoPartySymSupp t)) (fun _ _ hnx => by rw [ite_f hnx, zero_mul]),
      sum_congr rfl (fun _ hx => by rw [ite_t hx]), ← mul_sum,
      show (∑ x ∈ twoPartySymSupp t, if blockDisj x = b then (1 : ℝ) else 0) =
        (((twoPartySymSupp t).filter fun y => blockDisj y = b).card : ℝ) by
          rw [card_filter, Nat.cast_sum]; exact sum_congr rfl fun _ _ => by split_ifs <;> simp,
      twoPartySymFiber_card t ht b]; field_simp [ne_of_gt hpos]
  orbit_uniform b x hx hbx h := by
    let Sb := (twoPartySymSupp t).filter fun y => blockDisj y = b
    have hSb_pos : (0 : ℝ) < (Sb.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hbx⟩⟩)
    have hP_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (2 * t))) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have htrans (y : BlockMat 0 (Fin (2 * t))) (hy : y ∈ Sb) :
        ∃ τ₀ : Equiv.Perm (Fin (2 * t)), permBlockMat τ₀ x = y := by
      have hy' := mem_filter.mp hy
      let px := twoPartyEquiv t ⟨x, hx⟩; let py := twoPartyEquiv t ⟨y, hy'.1⟩
      have hpx : twoPartyMat t px.1 px.2.1 = x := congrArg Subtype.val ((twoPartyEquiv t).left_inv ⟨x, hx⟩)
      have hpy : twoPartyMat t py.1 py.2.1 = y := congrArg Subtype.val ((twoPartyEquiv t).left_inv ⟨y, hy'.1⟩)
      have hmem_iff : px.1 ∈ px.2.1 ↔ py.1 ∈ py.2.1 := by
        rw [← decide_eq_true_iff (p := px.1 ∈ px.2.1), ← decide_eq_true_iff (p := py.1 ∈ py.2.1),
          ← blockDisj_twoPartyMat, ← blockDisj_twoPartyMat, hpx, hpy, hbx, hy'.2]
      let σ₁ := permOfTwoWay px.2.1 py.2.1 (px.2.2.trans py.2.2.symm)
      have hσ₁ := permOfTwoWay_mem_iff px.2.1 py.2.1 (px.2.2.trans py.2.2.symm)
      have hsw : σ₁ px.1 ∈ py.2.1 ↔ py.1 ∈ py.2.1 := (hσ₁ px.1).trans hmem_iff
      have hsw_mem (z : Fin (2 * t)) : Equiv.swap (σ₁ px.1) py.1 z ∈ py.2.1 ↔ z ∈ py.2.1 := by
        by_cases h1 : z = σ₁ px.1
        · subst h1; rw [Equiv.swap_apply_left]; exact hsw.symm
        · by_cases h2 : z = py.1
          · subst h2; rw [Equiv.swap_apply_right]; exact hsw
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      let τ₀ : Equiv.Perm (Fin (2 * t)) := Equiv.swap (σ₁ px.1) py.1 * σ₁
      refine ⟨τ₀, ?_⟩; rw [← hpx, ← hpy, permBlockMat_twoPartyMat, show τ₀ px.1 = py.1 by simp [τ₀]]
      congr 1; ext e; simp only [mem_map, Equiv.coe_toEmbedding]
      refine ⟨fun ⟨a, ha, hae⟩ => by rw [← hae]; exact (hsw_mem (σ₁ a)).mpr ((hσ₁ a).mpr ha),
        fun he => ⟨τ₀.symm e, (hσ₁ _).mp ?_, by simp⟩⟩
      have hinv : σ₁ (τ₀.symm e) = Equiv.swap (σ₁ px.1) py.1 e := by
        have hτ : τ₀ (σ₁.symm (Equiv.swap (σ₁ px.1) py.1 e)) = e := by
          dsimp only [τ₀, Equiv.Perm.mul_apply]; simp
        conv_lhs => rw [← hτ]; rw [τ₀.symm_apply_apply, σ₁.apply_symm_apply]
      rw [hinv]; exact (hsw_mem e).mpr he
    have hconst (y : BlockMat 0 (Fin (2 * t))) (hy : y ∈ Sb) :
        ∑ ρ : Equiv.Perm (Fin (2 * t)), h (permBlockMat ρ y) =
        ∑ ρ : Equiv.Perm (Fin (2 * t)), h (permBlockMat ρ x) := by
      obtain ⟨τ₀, hτ₀⟩ := htrans y hy
      exact Fintype.sum_equiv (Equiv.mulRight τ₀) (fun ρ => h (permBlockMat ρ y))
        (fun ρ => h (permBlockMat ρ x)) (fun ρ => by
          simp only [Equiv.coe_mulRight]
          have heq : permBlockMat (ρ * τ₀) x = permBlockMat ρ (permBlockMat τ₀ x) := rfl
          rw [heq, hτ₀])
    have hact (ρ : Equiv.Perm (Fin (2 * t))) : ∑ y ∈ Sb, h (permBlockMat ρ y) = ∑ y ∈ Sb, h y :=
      sum_bij (fun y _ => permBlockMat ρ y)
        (fun y hy => let h' := mem_filter.mp hy
          mem_filter.mpr ⟨twoPartySymSupp_perm ρ h'.1, by rw [blockDisj_permBlockMat, h'.2]⟩)
        (fun _ _ _ _ heq => by funext p e; simpa [permBlockMat] using congrFun (congrFun heq p) (ρ e))
        (fun y hy => let h' := mem_filter.mp hy
          ⟨permBlockMat ρ.symm y, mem_filter.mpr ⟨twoPartySymSupp_perm ρ.symm h'.1,
            by rw [blockDisj_permBlockMat, h'.2]⟩, by funext p e; simp [permBlockMat]⟩) (fun _ _ => rfl)
    have hmul : (Sb.card : ℝ) * ∑ ρ : Equiv.Perm (Fin (2 * t)), h (permBlockMat ρ x) =
        (Fintype.card (Equiv.Perm (Fin (2 * t))) : ℝ) * ∑ y ∈ Sb, h y := by
      rw [← nsmul_eq_mul, ← sum_const, sum_congr rfl fun y hy => (hconst y hy).symm,
        sum_comm, sum_congr rfl fun ρ _ => hact ρ, sum_const, nsmul_eq_mul, card_univ]
    have hSb_card : (Sb.card : ℝ) = ((twoPartySymSupp t).card : ℝ) / 2 := twoPartySymFiber_card t ht b
    have hrhs_rew : 2 * ∑ y : BlockMat 0 (Fin (2 * t)),
          (if y ∈ twoPartySymSupp t then ((twoPartySymSupp t).card : ℝ)⁻¹ else 0) *
          (if blockDisj y = b then h y else 0) =
        ((Sb.card : ℝ))⁻¹ * ∑ y ∈ Sb, h y := by
      rw [← sum_subset (subset_univ Sb) (fun y _ hny => by
          by_cases hys : y ∈ twoPartySymSupp t
          · rw [ite_f (fun hb => hny (mem_filter.mpr ⟨hys, hb⟩)), mul_zero]
          · rw [ite_f hys, zero_mul]),
        sum_congr rfl (fun _ hy => by have h' := mem_filter.mp hy; rw [ite_t h'.1, ite_t h'.2]),
        mul_sum, mul_sum, hSb_card]
      exact sum_congr rfl fun _ _ => by field_simp [ne_of_gt (by linarith [hSb_card] : (0 : ℝ) < _)]
    rw [hrhs_rew]; field_simp [ne_of_gt hP_pos, ne_of_gt hSb_pos]; linarith

private noncomputable def k0 (m : ℕ) (a b : Fin m) : ℝ :=
  if a = b then 1 else -(((m - 1 : ℕ) : ℝ)⁻¹)

private theorem k0_single_var_id (m : ℕ) (hm : 2 ≤ m) (x y : Fin m → ℝ) :
    (∑ u : Fin m, ∑ v : Fin m, x u * y v * k0 m u v) =
      ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) *
        ∑ u : Fin m, (x u - (m : ℝ)⁻¹ * ∑ w, x w) * (y u - (m : ℝ)⁻¹ * ∑ w, y w) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - 1 ≠ 0)
  have hk (u v : Fin m) :
      k0 m u v = ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) * ((if u = v then (1 : ℝ) else 0) - (m : ℝ)⁻¹) := by
    have : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    dsimp only [k0]; split_ifs <;> (field_simp [hm0, hm1]; linarith)
  simp_rw [hk]
  have h1 : (∑ u : Fin m, ∑ v : Fin m, x u * y v * (((m : ℝ) / ((m - 1 : ℕ) : ℝ)) *
        ((if u = v then (1 : ℝ) else 0) - (m : ℝ)⁻¹))) =
      ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) * ((∑ u, x u * y u) - (m : ℝ)⁻¹ * (∑ u, x u) * (∑ v, y v)) := by
    have hd : (∑ u : Fin m, ∑ v : Fin m, x u * y v * (if u = v then (1 : ℝ) else 0)) = ∑ u, x u * y u :=
      sum_congr rfl fun _ _ => by simp
    have hr : (∑ u : Fin m, ∑ v : Fin m, x u * y v * (m : ℝ)⁻¹) = (m : ℝ)⁻¹ * (∑ u, x u) * (∑ v, y v) := by
      rw [show (∑ u : Fin m, ∑ v : Fin m, x u * y v * (m : ℝ)⁻¹) = ∑ u, x u * ((m : ℝ)⁻¹ * ∑ v, y v) from
        sum_congr rfl fun _ _ => by rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ => by ring,
        ← sum_mul]; ring
    rw [← hd, ← hr, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [h1]; congr 1; set mx := (m : ℝ)⁻¹ * ∑ w, x w; set my := (m : ℝ)⁻¹ * ∑ w, y w
  have hexp : ∑ u : Fin m, (x u - mx) * (y u - my) =
      (∑ u, x u * y u) - my * (∑ u, x u) - mx * (∑ u, y u) + (m : ℝ) * (mx * my) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hexp]; dsimp only [mx, my]; field_simp [hm0]; ring

private theorem sum_centered_sq_le (m : ℕ) (_hm : 1 ≤ m) (x : Fin m → ℝ) :
    (∑ u : Fin m, (x u - (m : ℝ)⁻¹ * ∑ w, x w) ^ 2) ≤ ∑ u : Fin m, (x u) ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  set mx := (m : ℝ)⁻¹ * ∑ w, x w
  have hexp : ∑ u : Fin m, (x u - mx) ^ 2 = (∑ u, (x u) ^ 2) - 2 * mx * (∑ u, x u) + (m : ℝ) * mx ^ 2 := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul]; ring
  rw [hexp, show ∑ u, x u = (m : ℝ) * mx by dsimp only [mx]; field_simp [hm0]]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by exact_mod_cast Nat.zero_le m) (sq_nonneg mx)]

private theorem twoPartyGramBound (m : ℕ) (hm : 2 ≤ m) :
    ∀ (j : ℕ) (b : (Fin j → Fin m) → ℝ),
      (∑ u : Fin j → Fin m, ∑ v : Fin j → Fin m, b u * b v * ∏ r : Fin j, k0 m (u r) (v r)) ≤
        ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ j * ∑ u : Fin j → Fin m, (b u) ^ 2
  | 0, b => by simp only [pow_zero, one_mul, Fintype.sum_unique, univ_eq_empty, prod_empty, mul_one, sq, le_rfl]
  | j + 1, b => by
      let c := (m : ℝ) / ((m - 1 : ℕ) : ℝ); have hc_nn : 0 ≤ c := by positivity
      let eCons : (Fin (j + 1) → Fin m) ≃ Fin m × (Fin j → Fin m) :=
        { toFun := fun u => (u 0, fun i => u i.succ), invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun _ => funext fun i => Fin.cases rfl (fun _ => rfl) i, right_inv := fun ⟨_, _⟩ => rfl }
      let Pb (u₀ : Fin m) (u' : Fin j → Fin m) : ℝ :=
        b (Fin.cons u₀ u') - (m : ℝ)⁻¹ * ∑ w : Fin m, b (Fin.cons w u')
      have hcons_id (u : Fin (j + 1) → Fin m) : Fin.cons (u 0) (fun i => u i.succ) = u :=
        funext fun i => Fin.cases rfl (fun _ => rfl) i
      have hrew : (∑ u : Fin (j + 1) → Fin m, ∑ v : Fin (j + 1) → Fin m,
            b u * b v * ∏ r : Fin (j + 1), k0 m (u r) (v r)) =
          c * ∑ u₀ : Fin m, ∑ u' : Fin j → Fin m, ∑ v' : Fin j → Fin m,
            Pb u₀ u' * Pb u₀ v' * ∏ r : Fin j, k0 m (u' r) (v' r) := by
        rw [Fintype.sum_equiv eCons _ (fun p => ∑ v : Fin (j + 1) → Fin m,
            b (Fin.cons p.1 p.2) * b v * (k0 m p.1 (v 0) * ∏ r : Fin j, k0 m (p.2 r) (v r.succ)))
          (fun u => sum_congr rfl fun v _ => by
            dsimp only [eCons, Equiv.coe_fn_mk]; rw [Fin.prod_univ_succ, hcons_id u]), Fintype.sum_prod_type]
        have hhead (u' v' : Fin j → Fin m) : (∑ u₀ : Fin m, ∑ v₀ : Fin m,
            b (Fin.cons u₀ u') * b (Fin.cons v₀ v') * (k0 m u₀ v₀ * ∏ r : Fin j, k0 m (u' r) (v' r))) =
            (c * ∑ u₀ : Fin m, Pb u₀ u' * Pb u₀ v') * ∏ r : Fin j, k0 m (u' r) (v' r) := by
          rw [show (∑ u₀ : Fin m, ∑ v₀ : Fin m, _) =
              (∑ u₀, ∑ v₀, b (Fin.cons u₀ u') * b (Fin.cons v₀ v') * k0 m u₀ v₀) *
              ∏ r, k0 m (u' r) (v' r) by
            rw [sum_mul]; exact sum_congr rfl fun _ _ => by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring,
            k0_single_var_id m hm (fun u₀ => b (Fin.cons u₀ u')) (fun v₀ => b (Fin.cons v₀ v'))]
        have hstep1 : (∑ u₀ : Fin m, ∑ u' : Fin j → Fin m, ∑ v : Fin (j + 1) → Fin m,
              b (Fin.cons u₀ u') * b v * (k0 m u₀ (v 0) * ∏ r : Fin j, k0 m (u' r) (v r.succ))) =
            ∑ u' : Fin j → Fin m, ∑ v' : Fin j → Fin m, ∑ u₀ : Fin m, ∑ v₀ : Fin m,
              b (Fin.cons u₀ u') * b (Fin.cons v₀ v') * (k0 m u₀ v₀ * ∏ r : Fin j, k0 m (u' r) (v' r)) := by
          rw [sum_comm]; refine sum_congr rfl fun u' _ => ?_
          conv_lhs => arg 2; ext u₀; rw [Fintype.sum_equiv eCons _ (fun q =>
            b (Fin.cons u₀ u') * b (Fin.cons q.1 q.2) * (k0 m u₀ q.1 * ∏ r : Fin j, k0 m (u' r) (q.2 r)))
            (fun v => by dsimp only [eCons, Equiv.coe_fn_mk]; rw [hcons_id v]), Fintype.sum_prod_type]
          have hsw0 : ∀ u₀, (∑ v₀ : Fin m, ∑ v' : Fin j → Fin m,
              b (Fin.cons u₀ u') * b (Fin.cons v₀ v') * (k0 m u₀ v₀ * ∏ r : Fin j, k0 m (u' r) (v' r))) =
              ∑ v' : Fin j → Fin m, ∑ v₀ : Fin m,
                b (Fin.cons u₀ u') * b (Fin.cons v₀ v') * (k0 m u₀ v₀ * ∏ r : Fin j, k0 m (u' r) (v' r)) :=
            fun _ => sum_comm
          simp_rw [hsw0]; exact sum_comm
        rw [hstep1]; simp_rw [hhead]
        calc ∑ u', ∑ v', (c * ∑ u₀, Pb u₀ u' * Pb u₀ v') * ∏ r, k0 m (u' r) (v' r)
            = ∑ u', ∑ v', ∑ u₀, c * (Pb u₀ u' * Pb u₀ v' * ∏ r, k0 m (u' r) (v' r)) :=
              sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
                rw [mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => by ring
          _ = ∑ u₀, ∑ u', ∑ v', c * (Pb u₀ u' * Pb u₀ v' * ∏ r, k0 m (u' r) (v' r)) := by
              have hsw : ∀ u' : Fin j → Fin m,
                  (∑ v' : Fin j → Fin m, ∑ u₀ : Fin m, c * (Pb u₀ u' * Pb u₀ v' * ∏ r, k0 m (u' r) (v' r))) =
                  ∑ u₀ : Fin m, ∑ v' : Fin j → Fin m, c * (Pb u₀ u' * Pb u₀ v' * ∏ r, k0 m (u' r) (v' r)) :=
                fun _ => sum_comm
              simp_rw [hsw]; exact sum_comm
          _ = _ := by
              rw [mul_sum]; refine sum_congr rfl fun _ _ => ?_
              rw [mul_sum]; exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
      rw [hrew]
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun u₀ _ =>
        twoPartyGramBound m hm j (fun u' => Pb u₀ u')) hc_nn).trans ?_
      rw [← mul_sum, ← mul_assoc, ← pow_succ']
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc_nn (j + 1)); rw [sum_comm]
      refine (sum_le_sum fun u' _ => sum_centered_sq_le m (by omega) (fun u₀ => b (Fin.cons u₀ u'))).trans (le_of_eq ?_)
      rw [sum_comm, ← Fintype.sum_prod_type (fun p : Fin m × (Fin j → Fin m) => b (Fin.cons p.1 p.2) ^ 2)]
      exact (Fintype.sum_equiv eCons (fun u => (b u) ^ 2) (fun p => (b (Fin.cons p.1 p.2)) ^ 2) fun u => by
        dsimp only [eCons, Equiv.coe_fn_mk]; rw [hcons_id u]).symm

private theorem twoParty_k_mat_eq (t : ℕ) (ht : 1 ≤ t) (a b : Fin (2 * t)) :
    (∑ T : TwoPartySub t, (if a ∈ T.1 then (-1 : ℝ) else 1) * (if b ∈ T.1 then (-1 : ℝ) else 1)) =
      (Fintype.card (TwoPartySub t) : ℝ) * k0 (2 * t) a b := by
  let K (x y : Fin (2 * t)) : ℝ :=
    ∑ T : TwoPartySub t, (if x ∈ T.1 then (-1 : ℝ) else 1) * (if y ∈ T.1 then (-1 : ℝ) else 1)
  have hdiag (x : Fin (2 * t)) : K x x = (Fintype.card (TwoPartySub t) : ℝ) := by
    dsimp only [K]; simp_rw [show ∀ T : TwoPartySub t, (if x ∈ T.1 then (-1 : ℝ) else 1) *
      (if x ∈ T.1 then (-1 : ℝ) else 1) = 1 from fun _ => by split_ifs <;> ring]; simp
  by_cases hab : a = b
  · subst hab; dsimp only [k0]; rw [ite_t rfl, mul_one]; exact hdiag a
  · have hsum_zero : ∑ v : Fin (2 * t), K a v = 0 := by
      dsimp only [K]; rw [sum_comm]; refine sum_eq_zero fun T _ => ?_
      rw [← mul_sum, show (∑ v : Fin (2 * t), if v ∈ T.1 then (-1 : ℝ) else 1) = 0 by
        rw [show (∑ v : Fin (2 * t), if v ∈ T.1 then (-1 : ℝ) else 1) =
            ∑ v : Fin (2 * t), ((1 : ℝ) - 2 * if v ∈ T.1 then (1 : ℝ) else 0) from
          sum_congr rfl fun _ _ => by split_ifs <;> ring,
          sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          ← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one, T.2]
        push_cast; ring, mul_zero]
    have heq (v : Fin (2 * t)) (hva : v ≠ a) : K a v = K a b := by
      let sw := Equiv.swap b v
      let eST : TwoPartySub t ≃ TwoPartySub t :=
        { toFun := fun T => ⟨T.1.map sw.toEmbedding, by rw [card_map]; exact T.2⟩
          invFun := fun T => ⟨T.1.map sw.toEmbedding, by rw [card_map]; exact T.2⟩
          left_inv := fun _ => Subtype.ext (by ext; simp [sw]),
          right_inv := fun _ => Subtype.ext (by ext; simp [sw]) }
      dsimp only [K]; symm; refine Fintype.sum_equiv eST _ _ fun T => ?_
      dsimp only [eST, Equiv.coe_fn_mk]; simp only [mem_map, Equiv.coe_toEmbedding]
      have ha_sw : (∃ x ∈ T.1, sw x = a) ↔ a ∈ T.1 :=
        ⟨fun ⟨x, hx, hxa⟩ => by
          rw [← sw.injective (hxa.trans (Equiv.swap_apply_of_ne_of_ne hab hva.symm).symm)]; exact hx,
         fun ha => ⟨a, ha, Equiv.swap_apply_of_ne_of_ne hab hva.symm⟩⟩
      have hv_sw : (∃ x ∈ T.1, sw x = v) ↔ b ∈ T.1 :=
        ⟨fun ⟨x, hx, hxv⟩ => by rw [← sw.injective (hxv.trans (Equiv.swap_apply_left b v).symm)]; exact hx,
         fun hb => ⟨b, hb, Equiv.swap_apply_left b v⟩⟩
      simp only [ha_sw, hv_sw]
    rw [← add_sum_erase univ (fun v => K a v) (mem_univ a), hdiag a,
      sum_congr rfl fun v hv => heq v (mem_erase.mp hv).1,
      sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin] at hsum_zero
    have h2t1 : ((2 * t - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * t - 1 ≠ 0)
    dsimp only [k0]; rw [ite_f hab]; field_simp [h2t1]; linarith

private theorem finset_univ_sq_sum_le {α : Type*} [Fintype α] (f : α → ℝ) :
    (∑ i : α, f i) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ i : α, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i : α, ∑ j : α, (f i - f j) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (∑ i : α, ∑ j : α, (f i - f j) ^ 2) =
      2 * ((Fintype.card α : ℝ) * ∑ i : α, f i ^ 2 - (∑ i : α, f i) ^ 2) := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, ← sum_mul]; rw [sq]; ring
  linarith

/-- Unconditional parity discrepancy bound `γ = 1 / √(2 * t - 1)` for `twoPartySymDist t ht`. -/
theorem twoPartySymDist_hasGammaParityDisc (t : ℕ) (ht : 1 ≤ t) :
    HasGammaParityDisc (twoPartySymDist t ht) (1 / Real.sqrt ((2 * t - 1 : ℕ) : ℝ)) := by
  intro j π; let D := twoPartySymDist t ht
  let sgn2 (v : Fin (2 * t)) (T : TwoPartySub t) : ℝ := if v ∈ T.1 then (-1 : ℝ) else 1
  have h2t_pos : (0 : ℝ) < (2 * t : ℝ) := by exact_mod_cast (by omega : 0 < 2 * t)
  have h2t1_pos : (0 : ℝ) < ((2 * t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * t - 1)
  have hS_pos : (0 : ℝ) < (Fintype.card (TwoPartySub t) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨defaultSubsetHalf t⟩)
  let eDom : MultiBlock 0 (Fin j) (fun _ => Fin (2 * t)) ≃ NOFDomain 2 (fun _ => Fin j → Fin (2 * t) → Bool) :=
    { toFun := fun x p r => x r p, invFun := fun y r p => y p r, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hrew : (∑ x : MultiBlock 0 (Fin j) (fun _ => Fin (2 * t)),
        (∏ r : Fin j, D.prob (x r)) * rSgn (π.eval (fun p r => x r p)) * ∏ r : Fin j, blockSgn (x r)) =
      ∑ idx : Fin (nofLeaves π).length, rSgn ((nofLeaves π).get idx).2 *
        ∑ x : MultiBlock 0 (Fin j) (fun _ => Fin (2 * t)), (∏ r : Fin j, D.prob (x r)) *
          (if cylInterEval ((nofLeaves π).get idx).1 (fun p r => x r p) = true then (1 : ℝ) else 0) *
          ∏ r : Fin j, blockSgn (x r) := by
    rw [Fintype.sum_equiv eDom
      (fun x => (∏ r, D.prob (x r)) * rSgn (π.eval (fun p r => x r p)) * ∏ r, blockSgn (x r))
      (fun y => (∏ r, D.prob (eDom.symm y r)) * rSgn (π.eval y) * ∏ r, blockSgn (eDom.symm y r)) (fun _ => rfl),
      nofProtocol_partition_sum π (fun y b => (∏ r, D.prob (eDom.symm y r)) * rSgn b * ∏ r, blockSgn (eDom.symm y r))]
    refine sum_congr rfl fun idx _ => ?_
    rw [mul_sum, ← Fintype.sum_equiv eDom
      (fun x => rSgn ((nofLeaves π).get idx).2 * ((∏ r, D.prob (x r)) *
        (if cylInterEval ((nofLeaves π).get idx).1 (fun p r => x r p) = true then (1 : ℝ) else 0) *
        ∏ r, blockSgn (x r)))
      (fun y => if cylInterEval ((nofLeaves π).get idx).1 y = true then
        (∏ r, D.prob (eDom.symm y r)) * rSgn ((nofLeaves π).get idx).2 * ∏ r, blockSgn (eDom.symm y r) else 0)
      (fun x => by dsimp only [eDom, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]; split_ifs <;> ring)]
  rw [hrew]; refine (abs_sum_le_sum_abs _ _).trans ?_
  have hleaf (idx : Fin (nofLeaves π).length) : |rSgn ((nofLeaves π).get idx).2 *
      ∑ x : MultiBlock 0 (Fin j) (fun _ => Fin (2 * t)), (∏ r : Fin j, D.prob (x r)) *
        (if cylInterEval ((nofLeaves π).get idx).1 (fun p r => x r p) = true then (1 : ℝ) else 0) *
        ∏ r : Fin j, blockSgn (x r)| ≤
      (1 / Real.sqrt ((2 * t - 1 : ℕ) : ℝ)) ^ j := by
    rw [abs_mul, show |rSgn ((nofLeaves π).get idx).2| = 1 by
      cases ((nofLeaves π).get idx).2 <;> norm_num [rSgn, SherstovApproxDegreeDualCore.sgn], one_mul]
    let S_all := univ.filter fun x : MultiBlock 0 (Fin j) (fun _ => Fin (2 * t)) => ∀ r, x r ∈ twoPartySymSupp t
    let domOf (v : Fin j → Fin (2 * t)) (T : Fin j → TwoPartySub t) :
        NOFDomain 2 (fun _ => Fin j → Fin (2 * t) → Bool) := fun p r => twoPartyMat t (v r) (T r).1 p
    let SumV := ∑ p : (Fin j → Fin (2 * t)) × (Fin j → TwoPartySub t),
      (if cylInterEval ((nofLeaves π).get idx).1 (domOf p.1 p.2) = true then (1 : ℝ) else 0) *
        ∏ r : Fin j, sgn2 (p.1 r) (p.2 r)
    have hsub : (∑ x : MultiBlock 0 (Fin j) (fun _ => Fin (2 * t)), (∏ r : Fin j, D.prob (x r)) *
          (if cylInterEval ((nofLeaves π).get idx).1 (fun p r => x r p) = true then (1 : ℝ) else 0) *
          ∏ r : Fin j, blockSgn (x r)) =
        (((twoPartySymSupp t).card ^ j : ℕ) : ℝ)⁻¹ * SumV := by
      let eAll : {x // x ∈ S_all} ≃ (Fin j → Fin (2 * t)) × (Fin j → TwoPartySub t) :=
        { toFun := fun x => (fun r => (twoPartyEquiv t ⟨x.1 r, (mem_filter.mp x.2).2 r⟩).1,
            fun r => (twoPartyEquiv t ⟨x.1 r, (mem_filter.mp x.2).2 r⟩).2)
          invFun := fun p => ⟨fun r => ((twoPartyEquiv t).symm (p.1 r, p.2 r)).1,
            mem_filter.mpr ⟨mem_univ _, fun r => ((twoPartyEquiv t).symm (p.1 r, p.2 r)).2⟩⟩
          left_inv := fun x => Subtype.ext (funext fun r =>
            congrArg Subtype.val ((twoPartyEquiv t).left_inv ⟨x.1 r, (mem_filter.mp x.2).2 r⟩))
          right_inv := fun ⟨v, T⟩ => Prod.ext
            (funext fun r => congrArg Prod.fst ((twoPartyEquiv t).right_inv (v r, T r)))
            (funext fun r => congrArg Prod.snd ((twoPartyEquiv t).right_inv (v r, T r))) }
      rw [← sum_subset (subset_univ S_all) (fun x _ hnx => by
        simp only [S_all, mem_filter, mem_univ, true_and, not_forall] at hnx; obtain ⟨r₀, hr₀⟩ := hnx
        rw [prod_eq_zero (mem_univ r₀) (D.prob_eq_zero_of_not_mem _ hr₀), zero_mul, zero_mul]),
        ← sum_coe_sort S_all, Fintype.sum_equiv eAll _ (fun p => (((twoPartySymSupp t).card ^ j : ℕ) : ℝ)⁻¹ *
          ((if cylInterEval ((nofLeaves π).get idx).1 (domOf p.1 p.2) = true then (1 : ℝ) else 0) *
            ∏ r, sgn2 (p.1 r) (p.2 r)))
          (fun x => by
            let q (r : Fin j) := twoPartyEquiv t ⟨x.1 r, (mem_filter.mp x.2).2 r⟩
            have htwo (r : Fin j) : twoPartyMat t (q r).1 (q r).2.1 = x.1 r :=
              congrArg Subtype.val ((twoPartyEquiv t).left_inv ⟨x.1 r, (mem_filter.mp x.2).2 r⟩)
            have hprob : (∏ r : Fin j, D.prob (x.1 r)) = (((twoPartySymSupp t).card ^ j : ℕ) : ℝ)⁻¹ := by
              have hr : ∀ r, D.prob (x.1 r) = ((twoPartySymSupp t).card : ℝ)⁻¹ := fun r =>
                ite_t ((mem_filter.mp x.2).2 r)
              simp_rw [hr, prod_const, card_univ, Fintype.card_fin, inv_pow]; push_cast; rfl
            have hsgn (r : Fin j) : sgn2 (q r).1 (q r).2 = blockSgn (x.1 r) := by
              rw [← htwo r, blockSgn, blockDisj_twoPartyMat]; dsimp only [sgn2]
              by_cases hm : (q r).1 ∈ (q r).2.1 <;> simp [hm, SherstovApproxDegreeDualCore.sgn]
            have hdom : domOf (fun r => (q r).1) (fun r => (q r).2) = fun p r => x.1 r p := by
              funext p r; exact congrFun (htwo r) p
            have hif : (if cylInterEval ((nofLeaves π).get idx).1 (domOf (eAll x).1 (eAll x).2) = true
                  then (1 : ℝ) else 0) =
                (if cylInterEval ((nofLeaves π).get idx).1 (fun p r => x.1 r p) = true then (1 : ℝ) else 0) := by
              change (if cylInterEval ((nofLeaves π).get idx).1
                (domOf (fun r => (q r).1) (fun r => (q r).2)) = true then (1 : ℝ) else 0) = _
              rw [hdom]
            rw [hprob, hif]; dsimp only [eAll, Equiv.coe_fn_mk]
            rw [prod_congr rfl fun r _ => (hsgn r).symm]; ring),
        ← mul_sum]
    rw [hsub]
    let v₀ : Fin j → Fin (2 * t) := fun _ => ⟨0, by omega⟩
    let T₀ : Fin j → TwoPartySub t := fun _ => defaultSubsetHalf t
    have hv0 (v T) : nofViewOf 0 (domOf v T) = nofViewOf 0 (domOf v₀ T) := by
      funext q hq; fin_cases q <;> [exact absurd rfl hq; rfl]
    have hT0 (v T) : nofViewOf 1 (domOf v T) = nofViewOf 1 (domOf v T₀) := by
      funext q hq; fin_cases q <;> [rfl; exact absurd rfl hq]
    let a_f (T : Fin j → TwoPartySub t) : ℝ :=
      if ((nofLeaves π).get idx).1 0 (nofViewOf 0 (domOf v₀ T)) = true then 1 else 0
    let b_f (v : Fin j → Fin (2 * t)) : ℝ :=
      if ((nofLeaves π).get idx).1 1 (nofViewOf 1 (domOf v T₀)) = true then 1 else 0
    have hsplit_ab (v : Fin j → Fin (2 * t)) (T : Fin j → TwoPartySub t) :
        (if cylInterEval ((nofLeaves π).get idx).1 (domOf v T) = true then (1 : ℝ) else 0) = a_f T * b_f v := by
      by_cases hc : cylInterEval ((nofLeaves π).get idx).1 (domOf v T) = true
      · rw [ite_t hc]; have hc0 := (cylInterEval_eq_true_iff _ _).mp hc 0
        have hc1 := (cylInterEval_eq_true_iff _ _).mp hc 1
        rw [hv0] at hc0; rw [hT0] at hc1; dsimp only [a_f, b_f]; rw [ite_t hc0, ite_t hc1, mul_one]
      · rw [ite_f hc]; have hnot : ¬ ∀ p : Fin 2, ((nofLeaves π).get idx).1 p (nofViewOf p (domOf v T)) = true :=
          fun hall => hc ((cylInterEval_eq_true_iff _ _).mpr hall)
        push Not at hnot; obtain ⟨p, hp⟩ := hnot; fin_cases p
        · dsimp only at hp; rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, hv0] at hp
          dsimp only [a_f]; rw [ite_f hp, zero_mul]
        · dsimp only at hp; rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hT0] at hp
          dsimp only [b_f]; rw [ite_f hp, mul_zero]
    have hSum_sq : SumV ^ 2 ≤ ((Fintype.card (TwoPartySub t) : ℝ) * (2 * t : ℝ)) ^ (2 * j) /
        ((2 * t - 1 : ℕ) : ℝ) ^ j := by
      rw [show SumV = ∑ T : Fin j → TwoPartySub t, a_f T * ∑ v : Fin j → Fin (2 * t), b_f v *
          ∏ r, sgn2 (v r) (T r) by
        dsimp only [SumV]; rw [Fintype.sum_prod_type, sum_comm]
        exact sum_congr rfl fun T _ => by rw [mul_sum]; exact sum_congr rfl fun v _ => by rw [hsplit_ab v T]; ring]
      have hcs := finset_univ_sq_sum_le fun T : Fin j → TwoPartySub t =>
        a_f T * ∑ v : Fin j → Fin (2 * t), b_f v * ∏ r, sgn2 (v r) (T r)
      have hT_bd : (∑ T : Fin j → TwoPartySub t, (a_f T * ∑ v : Fin j → Fin (2 * t), b_f v *
            ∏ r, sgn2 (v r) (T r)) ^ 2) ≤
          ∑ T : Fin j → TwoPartySub t, (∑ v : Fin j → Fin (2 * t), b_f v * ∏ r, sgn2 (v r) (T r)) ^ 2 :=
        sum_le_sum fun T _ => by
          rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by dsimp only [a_f]; split_ifs <;> norm_num)
      have hgram_eq : (∑ T : Fin j → TwoPartySub t, (∑ v : Fin j → Fin (2 * t), b_f v * ∏ r, sgn2 (v r) (T r)) ^ 2) =
          (Fintype.card (TwoPartySub t) : ℝ) ^ j * ∑ u, ∑ v, b_f u * b_f v * ∏ r : Fin j, k0 (2 * t) (u r) (v r) := by
        have hsq (T : Fin j → TwoPartySub t) : (∑ v : Fin j → Fin (2 * t), b_f v * ∏ r, sgn2 (v r) (T r)) ^ 2 =
            ∑ u, ∑ v, b_f u * b_f v * ∏ r, sgn2 (u r) (T r) * sgn2 (v r) (T r) := by
          rw [sq, sum_mul]; refine sum_congr rfl fun u _ => ?_; rw [mul_sum]
          exact sum_congr rfl fun v _ => by rw [prod_mul_distrib]; ring
        simp_rw [hsq]; rw [sum_comm]
        have hsw : (∑ u : Fin j → Fin (2 * t), ∑ T : Fin j → TwoPartySub t, ∑ v : Fin j → Fin (2 * t),
              b_f u * b_f v * ∏ r, sgn2 (u r) (T r) * sgn2 (v r) (T r)) =
            ∑ u, ∑ v, b_f u * b_f v * ∑ T : Fin j → TwoPartySub t, ∏ r, sgn2 (u r) (T r) * sgn2 (v r) (T r) :=
          sum_congr rfl fun _ _ => by rw [sum_comm]; exact sum_congr rfl fun _ _ => by rw [← mul_sum]
        rw [hsw, mul_sum]; refine sum_congr rfl fun u _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun v _ => ?_
        rw [← Fintype.prod_sum (fun r (Tr : TwoPartySub t) => sgn2 (u r) Tr * sgn2 (v r) Tr),
          prod_congr rfl (fun r _ => twoParty_k_mat_eq t ht (u r) (v r)), prod_mul_distrib,
          prod_const, card_univ, Fintype.card_fin]; ring
      have hbf_sum : (∑ u : Fin j → Fin (2 * t), (b_f u) ^ 2) ≤ ((2 * t : ℕ) : ℝ) ^ j :=
        (sum_le_sum (g := fun _ => (1 : ℝ)) fun u _ => by dsimp only [b_f]; split_ifs <;> norm_num).trans (by simp)
      refine hcs.trans ?_
      rw [show (Fintype.card (Fin j → TwoPartySub t) : ℝ) = (Fintype.card (TwoPartySub t) : ℝ) ^ j by simp]
      refine (mul_le_mul_of_nonneg_left (hT_bd.trans (le_of_eq hgram_eq)) (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (twoPartyGramBound (2 * t) (by omega) j b_f) (by positivity)) (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbf_sum (by positivity))
        (by positivity)) (by positivity)).trans (le_of_eq ?_)
      push_cast; rw [div_pow, mul_pow, show 2 * j = j + j by omega, pow_add, ← mul_pow]
      field_simp [ne_of_gt h2t1_pos]; ring
    rw [abs_mul, abs_of_nonneg (by positivity)]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, inv_pow, sq_abs]; refine (mul_le_mul_of_nonneg_left hSum_sq (by positivity)).trans (le_of_eq ?_)
    rw [twoPartySymSupp_card]; push_cast
    rw [show ((1 / Real.sqrt ((2 * t - 1 : ℕ) : ℝ)) ^ j) ^ 2 = (((2 * t - 1 : ℕ) : ℝ) ^ j)⁻¹ by
        rw [one_div, inv_pow, inv_pow, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (le_of_lt h2t1_pos)],
      show (((2 * (t : ℝ) * (Fintype.card (TwoPartySub t) : ℝ)) ^ j) ^ 2)⁻¹ =
        (((Fintype.card (TwoPartySub t) : ℝ) * (2 * (t : ℝ))) ^ (2 * j))⁻¹ by
        rw [← pow_mul, show j * 2 = 2 * j by ring, mul_comm (2 * (t : ℝ))]]
    field_simp [ne_of_gt hS_pos, ne_of_gt h2t_pos, ne_of_gt h2t1_pos]
  refine (sum_le_sum fun idx _ => hleaf idx).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast nofLeaves_length_le_two_pow_cost π) (by positivity)

/-- **Unconditional Sherstov '14 `Ω(√N)` Randomized `2`-Party NOF Disjointness Lower Bound:**
Any `1/3`-error randomized `2`-party NOF protocol computing `disj 2 N` satisfies
`N / (144 * (2 ^ 57 + 2)) ≤ RR.cost ^ 2`. -/
theorem sherstov14_rand_disj2_nof_lb {N : ℕ}
    (RR : RandNOFProtocol 2 (fun _ => Fin N → Bool) Bool)
    (herr : ∀ y, RR.errProb (disj 2 N) y ≤ 1 / 3) :
    N / (144 * (2 ^ 57 + 2)) ≤ RR.cost ^ 2 := by
  let t : ℕ := 2 ^ 56 + 1; let ℓ : ℕ := 2 * t; let L₂ : ℕ := 2 * ℓ
  have ht1 : 1 ≤ t := by omega
  have hℓ_pos : 0 < ℓ := by omega
  rw [show 144 * (2 ^ 57 + 2) = 72 * L₂ by dsimp only [L₂, ℓ, t]; ring]
  by_cases hsmall : N < L₂
  · rw [Nat.div_eq_of_lt (lt_of_lt_of_le hsmall (Nat.le_mul_of_pos_left L₂ (by decide)))]; exact Nat.zero_le _
  · have hN_ge : L₂ ≤ N := not_lt.mp hsmall
    let q := N / ℓ; have hq_ge : 2 ≤ q := (Nat.le_div_iff_mul_le hℓ_pos).mpr (by dsimp only [L₂] at hN_ge; omega)
    let R := Nat.clog 2 q - 1; have hpow_lt : 2 ^ R < q := pow_clog_pred_lt (by omega : 1 < q)
    have hmℓ : 2 ^ R * ℓ ≤ N := (Nat.mul_le_mul_right ℓ (le_of_lt hpow_lt)).trans (Nat.div_mul_le_self N ℓ)
    have hq_le : q ≤ 2 * 2 ^ R := by
      have hcp := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < q)
      have hle := Nat.le_pow_clog (by decide : 1 < 2) q
      dsimp only [R]; rw [show Nat.clog 2 q = (Nat.clog 2 q - 1) + 1 by omega, pow_succ'] at hle; exact hle
    have hN_div : N / L₂ ≤ 2 ^ R := by
      rw [show L₂ = ℓ * 2 by dsimp only [L₂]; ring, ← Nat.div_div_eq_div_mul]
      exact (Nat.div_le_div_right hq_le).trans (by rw [Nat.mul_div_right _ (by decide)])
    have hγ_small : (2 : ℝ) ^ 28 * (1 / Real.sqrt ((2 * t - 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_one (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 2 * t - 1)))]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by dsimp only [t]; norm_num))
    have hlb := sherstov14_rand_disj_nof_lb_of_gamma_disc hℓ_pos hmℓ (twoPartySymDist t ht1)
      (by positivity) hγ_small (twoPartySymDist_hasGammaParityDisc t ht1) RR herr
    rw [show 72 * L₂ = L₂ * 72 by ring, ← Nat.div_div_eq_div_mul]
    exact (Nat.div_le_div_right (hN_div.trans hlb)).trans (by rw [Nat.mul_div_right _ (by decide)])

/-! ## Section 3: Sherstov '18 Threshold Degree Lower Bound for `OR_t ∘ f` (`doi:10.1137/15M1015704`) -/

/-- `f : Assignment n → Bool` has threshold degree at most `d` if some degree-`≤ d` multilinear
real polynomial strictly agrees in sign with `boolPM ℝ (f x)` on every `x ∈ {0, 1}^n`. -/
def HasThresholdDegLe {n : ℕ} (f : Assignment n → Bool) (d : ℕ) : Prop :=
  ∃ p : Assignment n → ℝ, HasDegreeLe ℝ d p ∧ ∀ x : Assignment n, 0 < boolPM ℝ (f x) * p x

/-- Equivalence between `HasThresholdDegLe` (in `boolPM` basis) and `SherstovApproxDegreeDualCore`
Walsh sign-representation (`SherstovApproxDegreeDualCore.HasThresholdDegLe` & `sgnFn`). -/
theorem hasThresholdDegLe_iff_walsh {n d : ℕ} (f : Assignment n → Bool) :
    HasThresholdDegLe f d ↔ SherstovApproxDegreeDualCore.HasThresholdDegLe (sgnFn f) d := by
  have hchar (S : Finset (Fin n)) (x : Assignment n) :
      fourierChar ℝ S x = (-1 : ℝ) ^ S.card * SherstovApproxDegreeDualCore.walshChi S x := by
    dsimp only [fourierChar, SherstovApproxDegreeDualCore.walshChi]
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by cases x i <;> norm_num [SherstovApproxDegreeDualCore.sgn]
  have hsgn_eq (b : Bool) : boolPM ℝ b = -SherstovApproxDegreeDualCore.sgn b := by
    cases b <;> norm_num [SherstovApproxDegreeDualCore.sgn]
  constructor
  · rintro ⟨p, ⟨c, hc⟩, hpos⟩
    refine ⟨fun x => -p x, ?_, fun x => by
      have h1 := hpos x; dsimp only [sgnFn]; rw [hsgn_eq] at h1; linarith⟩
    rw [SherstovApproxDegreeDualCore.mem_polySubmodule_iff_fourier]
    intro T hT
    have hp_rew : (fun x => -p x) = fun x =>
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≤ d),
          (-c S * (-1 : ℝ) ^ S.card) * SherstovApproxDegreeDualCore.walshChi S x := by
      funext x; rw [hc x, ← sum_neg_distrib]
      exact sum_congr rfl fun S _ => by rw [hchar S x]; ring
    rw [hp_rew]; dsimp only [SherstovApproxDegreeDualCore.fourierCoeff]
    simp_rw [sum_mul]; rw [sum_comm]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun S hS => ?_)
    have hne : S ≠ T := fun h => by subst h; exact absurd (mem_filter.mp hS).2 (not_le.mpr hT)
    have hrew : (∑ x : Assignment n,
        (-c S * (-1 : ℝ) ^ S.card) * SherstovApproxDegreeDualCore.walshChi S x *
          SherstovApproxDegreeDualCore.walshChi T x) =
        (-c S * (-1 : ℝ) ^ S.card) * ∑ x : Assignment n,
          SherstovApproxDegreeDualCore.walshChi S x * SherstovApproxDegreeDualCore.walshChi T x := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [hrew, SherstovApproxDegreeDualCore.sum_walshChi_mul S T, ite_f hne, mul_zero]
  · rintro ⟨q, hqmem, hpos⟩
    have hqdeg := (SherstovApproxDegreeDualCore.mem_polySubmodule_iff_fourier q).mp hqmem
    refine ⟨fun x => -q x,
      ⟨fun S => -SherstovApproxDegreeDualCore.fourierCoeff q S * (-1 : ℝ) ^ S.card, fun x => ?_⟩,
      fun x => by
        have h1 := hpos x; dsimp only [sgnFn] at h1; rw [hsgn_eq]; linarith⟩
    dsimp only
    rw [SherstovApproxDegreeDualCore.fourier_expansion q x, ← sum_neg_distrib]
    rw [← sum_subset (filter_subset (fun S : Finset (Fin n) => S.card ≤ d) univ) (fun S _ hnot => by
      have hgt : d < S.card := by
        simp only [mem_filter, mem_univ, true_and, not_le] at hnot; exact hnot
      rw [hqdeg S hgt, zero_mul, neg_zero])]
    refine sum_congr rfl fun S _ => ?_
    rw [hchar S x]; have hsq : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card = 1 := by rw [← mul_pow]; simp
    calc -(SherstovApproxDegreeDualCore.fourierCoeff q S * SherstovApproxDegreeDualCore.walshChi S x)
        = -SherstovApproxDegreeDualCore.fourierCoeff q S * ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card) *
            SherstovApproxDegreeDualCore.walshChi S x := by rw [hsq]; ring
      _ = _ := by ring

/-- One-sided dual polynomial witness for `f : Assignment m → Bool` of pure high degree `D ≥ 1`
and false-positive error `λ`: `ψ < 0` occurs exclusively on `f⁻¹(false)` and the positive weight
on `f⁻¹(false)` satisfies `2 · ∑_{f(x) = false} max(ψ(x), 0) ≤ λ`. -/
def OneSidedDual {m : ℕ} (f : Assignment m → Bool) (ψ : Assignment m → ℝ)
    (D : ℕ) (lam : ℝ) : Prop :=
  1 ≤ D ∧ PureHighDeg ℝ ψ D ∧ l1Norm ψ = 1 ∧
  (∀ x : Assignment m, ψ x < 0 → f x = false) ∧
  2 * ∑ x : Assignment m, (if f x = false then max (ψ x) 0 else 0) ≤ lam

private theorem block_char_factor {t m : ℕ} (S : Finset (Fin (t * m)))
    (X : Fin t → Assignment m) :
    fourierChar ℝ S (blockEquiv t m X) =
      ∏ i : Fin t, fourierChar ℝ (univ.filter fun j : Fin m => finProdFinEquiv (i, j) ∈ S) (X i) := by
  dsimp only [fourierChar]
  symm
  have h1 (i : Fin t) :
      (∏ j ∈ univ.filter (fun j : Fin m => finProdFinEquiv (i, j) ∈ S), boolPM ℝ (X i j)) =
      ∏ j : Fin m, if finProdFinEquiv (i, j) ∈ S then boolPM ℝ (X i j) else 1 := by
    rw [prod_filter]
  simp_rw [h1]
  rw [← Fintype.prod_prod_type' (fun i j => if finProdFinEquiv (i, j) ∈ S then boolPM ℝ (X i j) else 1)]
  rw [Fintype.prod_equiv finProdFinEquiv _ (fun k => if k ∈ S then boolPM ℝ (blockEquiv t m X k) else 1)
    (fun ⟨i, j⟩ => by
      dsimp only [blockEquiv, Equiv.coe_fn_mk]
      simp only [Equiv.symm_apply_apply])]
  rw [← prod_filter, show (univ.filter fun k : Fin (t * m) => k ∈ S) = S by ext; simp]

private theorem block_char_slice_card_le {t m : ℕ} (S : Finset (Fin (t * m))) (i : Fin t) :
    (univ.filter fun j : Fin m => finProdFinEquiv (i, j) ∈ S).card ≤ S.card := by
  have hsub : (univ.filter fun j : Fin m => finProdFinEquiv (i, j) ∈ S).image
      (fun j => finProdFinEquiv (i, j)) ⊆ S := by
    intro k hk; obtain ⟨j, hj, rfl⟩ := mem_image.mp hk; exact (mem_filter.mp hj).2
  have hinj : Set.InjOn (fun j : Fin m => finProdFinEquiv (i, j))
      (univ.filter fun j : Fin m => finProdFinEquiv (i, j) ∈ S) := fun j₁ _ j₂ _ h =>
    congrArg Prod.snd (finProdFinEquiv.injective h)
  rw [← card_image_of_injOn hinj]; exact card_le_card hsub

private theorem block_expect_psi_eq_zero {t m d D : ℕ} {ψ : Assignment m → ℝ}
    (hψ : PureHighDeg ℝ ψ D) (hd : d < D) {q : Assignment (t * m) → ℝ} (hq : HasDegreeLe ℝ d q)
    (j₀ : Fin t) (μ : Fin t → Assignment m → ℝ) :
    (∑ X : Fin t → Assignment m,
      (∏ i : Fin t, if i = j₀ then ψ (X i) else μ i (X i)) * q (blockEquiv t m X)) = 0 := by
  obtain ⟨c, hc⟩ := hq
  simp_rw [hc, mul_sum]; rw [sum_comm]
  refine sum_eq_zero fun S hS => ?_
  have hSd : S.card ≤ d := (mem_filter.mp hS).2
  have hrew : (∑ X : Fin t → Assignment m,
      (∏ i : Fin t, if i = j₀ then ψ (X i) else μ i (X i)) * (c S * fourierChar ℝ S (blockEquiv t m X))) =
      c S * ∑ X : Fin t → Assignment m, ∏ i : Fin t,
        (if i = j₀ then ψ (X i) else μ i (X i)) *
          fourierChar ℝ (univ.filter fun j : Fin m => finProdFinEquiv (i, j) ∈ S) (X i) := by
    rw [mul_sum]; refine sum_congr rfl fun X _ => ?_
    rw [block_char_factor S X, prod_mul_distrib]; ring
  rw [hrew, ← Fintype.prod_sum (fun (i : Fin t) (xi : Assignment m) =>
    (if i = j₀ then ψ xi else μ i xi) *
      fourierChar ℝ (univ.filter fun j : Fin m => finProdFinEquiv (i, j) ∈ S) xi)]
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j₀) ?_)
  simp only [↓reduceIte]
  exact hψ _ (lt_of_le_of_lt (block_char_slice_card_le S j₀) (lt_of_le_of_lt hSd hd))

private theorem falling_subset_avg {t : ℕ} (B : Finset (Fin t)) (k : ℕ) (hk : k ≤ t) :
    ((t.choose k : ℝ))⁻¹ *
      (∑ I ∈ (univ : Finset (Fin t)).powersetCard k, if B ⊆ I then (1 : ℝ) else 0) =
    (∏ j ∈ range B.card, ((k : ℝ) - (j : ℝ))) /
      (∏ j ∈ range B.card, ((t : ℝ) - (j : ℝ))) := by
  let r := B.card
  have hrt : r ≤ t := by simpa [r] using card_le_univ B
  have hden_eq : (∏ j ∈ range r, ((t : ℝ) - (j : ℝ))) = (Nat.descFactorial t r : ℝ) := by
    have haux : ∀ s, s ≤ t → (∏ j ∈ range s, ((t : ℝ) - (j : ℝ))) = (Nat.descFactorial t s : ℝ) := by
      intro s; induction s with
      | zero => intro _; simp
      | succ s ih =>
          intro hs; rw [prod_range_succ, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
            Nat.cast_sub (by omega)]; ring
    exact haux r hrt
  have hden_pos : (0 : ℝ) < (Nat.descFactorial t r : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos r) (Nat.choose_pos hrt)
  by_cases hkr : k < r
  · have hL : (∑ I ∈ (univ : Finset (Fin t)).powersetCard k, if B ⊆ I then (1 : ℝ) else 0) = 0 :=
      sum_eq_zero fun I hI => ite_f fun hBI => by
        have := card_le_card hBI; rw [(mem_powersetCard.mp hI).2] at this; omega
    have hR : (∏ j ∈ range r, ((k : ℝ) - (j : ℝ))) = 0 :=
      prod_eq_zero (mem_range.mpr hkr) (sub_self _)
    rw [hL, mul_zero, hR, zero_div]
  · have hrk : r ≤ k := not_lt.mp hkr
    have hnum_eq : (∏ j ∈ range r, ((k : ℝ) - (j : ℝ))) = (Nat.descFactorial k r : ℝ) := by
      have haux : ∀ s, s ≤ k → (∏ j ∈ range s, ((k : ℝ) - (j : ℝ))) = (Nat.descFactorial k s : ℝ) := by
        intro s; induction s with
        | zero => intro _; simp
        | succ s ih =>
            intro hs; rw [prod_range_succ, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
              Nat.cast_sub (by omega)]; ring
      exact haux r hrk
    have hcnt : (∑ I ∈ (univ : Finset (Fin t)).powersetCard k, if B ⊆ I then (1 : ℝ) else 0) =
        ((t - r).choose (k - r) : ℝ) := by
      have hfilt : (((univ : Finset (Fin t)).powersetCard k).filter (fun I => B ⊆ I)).card =
          (t - r).choose (k - r) := by
        have hbij : (((univ : Finset (Fin t)).powersetCard k).filter (fun I => B ⊆ I)).card =
            ((univ \ B).powersetCard (k - r)).card :=
          card_bij (fun I _ => I \ B)
            (fun I hI => by
              have h1 := mem_filter.mp hI; have h2 := mem_powersetCard.mp h1.1
              refine mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩, ?_⟩
              rw [card_sdiff_of_subset h1.2, h2.2])
            (fun I₁ hI₁ I₂ hI₂ heq => by
              have h1 := (mem_filter.mp hI₁).2; have h2 := (mem_filter.mp hI₂).2
              rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, heq])
            (fun J hJ => by
              have hJ' := mem_powersetCard.mp hJ
              have hdisj : Disjoint J B := disjoint_left.mpr fun x hx => (mem_sdiff.mp (hJ'.1 hx)).2
              refine ⟨J ∪ B, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_right⟩, ?_⟩
              · rw [card_union_of_disjoint hdisj, hJ'.2]; omega
              · ext x; simp only [mem_sdiff, mem_union]
                exact ⟨fun ⟨h, hn⟩ => h.resolve_right hn, fun hx => ⟨Or.inl hx, disjoint_left.mp hdisj hx⟩⟩)
        rw [hbij, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      rw [← hfilt, card_filter, Nat.cast_sum]; exact sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [hcnt, hnum_eq, hden_eq]
    have hch_pos : (0 : ℝ) < (t.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
    rw [inv_mul_eq_div, div_eq_div_iff (ne_of_gt hch_pos) (ne_of_gt hden_pos)]
    -- Algebraic identity: (t - r).choose (k - r) * descFactorial t r = descFactorial k r * t.choose k
    have hid_nat : (t - r).choose (k - r) * Nat.descFactorial t r = Nat.descFactorial k r * t.choose k := by
      have hpos : 0 < (k - r).factorial * (t - k).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hpos
      have hsub : t - r - (k - r) = t - k := by omega
      have hA := Nat.choose_mul_factorial_mul_factorial (show k - r ≤ t - r by omega)
      rw [hsub] at hA
      have hB := Nat.choose_mul_factorial_mul_factorial (le_trans hrk hk)
      have hC := Nat.choose_mul_factorial_mul_factorial hrk
      have hD := Nat.choose_mul_factorial_mul_factorial hk
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      calc (t - r).choose (k - r) * (r.factorial * t.choose r) * ((k - r).factorial * (t - k).factorial)
          = ((t - r).choose (k - r) * (k - r).factorial * (t - k).factorial) * (t.choose r * r.factorial) := by ring
        _ = (t - r).factorial * (t.choose r * r.factorial) := by rw [hA]
        _ = t.choose r * r.factorial * (t - r).factorial := by ring
        _ = t.factorial := hB
        _ = t.choose k * k.factorial * (t - k).factorial := hD.symm
        _ = t.choose k * (k.choose r * r.factorial * (k - r).factorial) * (t - k).factorial := by rw [hC]
        _ = r.factorial * k.choose r * t.choose k * ((k - r).factorial * (t - k).factorial) := by ring
    exact_mod_cast hid_nat

private theorem lagrange_eval_zero_sum_le {t d : ℕ} (h2d : 2 * d ≤ t)
    (P : Polynomial ℝ) (hPdeg : P.natDegree ≤ d) {M : ℝ} (hM : 0 ≤ M)
    (hPbd : ∀ r ∈ range (d + 1), |P.eval ((t - d + r : ℕ) : ℝ)| ≤ M) :
    |P.eval 0| ≤ (8 : ℝ) ^ (t - d) * M := by
  let node (r : ℕ) : ℝ := ((t - d + r : ℕ) : ℝ)
  let L (r : ℕ) : Polynomial ℝ :=
    ∏ s ∈ (range (d + 1)).erase r,
      Polynomial.C ((node r - node s)⁻¹) * (Polynomial.X - Polynomial.C (node s))
  let Q : Polynomial ℝ := ∑ r ∈ range (d + 1), Polynomial.C (P.eval (node r)) * L r
  have hQ_deg : Q.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (sum_le_sum fun s _ => (Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [Polynomial.natDegree_X_sub_C])).trans ?_
    rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hr, card_range]; omega
  have hL_eval (r u : ℕ) (hr : r ∈ range (d + 1)) (hu : u ∈ range (d + 1)) :
      (L r).eval (node u) = if u = r then 1 else 0 := by
    dsimp only [L]; rw [Polynomial.eval_prod]
    by_cases hur : u = r
    · subst hur; rw [ite_t rfl]
      refine prod_eq_one fun s hs => ?_
      have hne : node u - node s ≠ 0 := by
        have hsr : s ≠ u := (mem_erase.mp hs).1
        dsimp only [node]; intro h0
        have : t - d + u = t - d + s := by exact_mod_cast sub_eq_zero.mp h0
        exact hsr (by omega)
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      exact inv_mul_cancel₀ hne
    · rw [ite_f hur]
      refine prod_eq_zero (mem_erase.mpr ⟨hur, hu⟩) ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, mul_zero]
  have hPQ : P = Q := by
    by_contra hne
    have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (P - Q).natDegree ≤ d := (Polynomial.natDegree_sub_le _ _).trans (max_le hPdeg hQ_deg)
    have hroots : ((range (d + 1)).image node) ⊆ (P - Q).roots.toFinset := by
      intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub]
      have hQu : Q.eval (node u) = P.eval (node u) := by
        dsimp only [Q]; rw [Polynomial.eval_finsetSum]
        simp_rw [Polynomial.eval_mul, Polynomial.eval_C]
        rw [sum_eq_single u (fun r hr hru => by rw [hL_eval r u hr hu, ite_f (Ne.symm hru), mul_zero])
          (fun h => absurd hu h), hL_eval u u hu hu, ite_t rfl, mul_one]
      rw [hQu, sub_self]
    have hcard_img : ((range (d + 1)).image node).card = d + 1 := by
      rw [card_image_of_injOn fun a _ b _ h => by
        dsimp only [node] at h
        have hab : t - d + a = t - d + b := Nat.cast_injective (R := ℝ) h
        omega, card_range]
    have hcard_le : (P - Q).roots.toFinset.card ≤ (P - Q).natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    have := card_le_card hroots; omega
  have hL0_le (r : ℕ) (hr : r ∈ range (d + 1)) : |(L r).eval 0| ≤ (t.choose d : ℝ) * (d.choose r : ℝ) := by
    have hrd : r ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hr)
    dsimp only [L]; rw [Polynomial.eval_prod, abs_prod]
    have hpt (s : ℕ) : |((Polynomial.C ((node r - node s)⁻¹) * (Polynomial.X - Polynomial.C (node s))).eval 0)| =
        node s / |node r - node s| := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, zero_sub,
        abs_mul, abs_inv, abs_neg]
      rw [abs_of_nonneg (show (0 : ℝ) ≤ node s from Nat.cast_nonneg _)]; ring
    rw [prod_congr rfl fun s _ => hpt s, prod_div_distrib]
    have hnum_le : (∏ s ∈ (range (d + 1)).erase r, node s) ≤ (d.factorial : ℝ) * (t.choose d : ℝ) := by
      have hdesc : (d.factorial : ℝ) * (t.choose d : ℝ) = ∏ s ∈ (range (d + 1)).erase 0, node s := by
        rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
        have haux : ∀ k, k ≤ t → (Nat.descFactorial t k : ℝ) =
            ∏ s ∈ (range (k + 1)).erase 0, ((t - k + s : ℕ) : ℝ) := by
          intro k hk
          have hbij : (∏ s ∈ (range (k + 1)).erase 0, ((t - k + s : ℕ) : ℝ)) =
              ∏ j ∈ range k, ((t - j : ℕ) : ℝ) :=
            prod_bij (fun s _ => k - s)
              (fun s hs => mem_range.mpr
                (by have := (mem_erase.mp hs).1; have := mem_range.mp (mem_erase.mp hs).2; omega))
              (fun a ha b hb h => by
                have := mem_range.mp (mem_erase.mp ha).2; have := mem_range.mp (mem_erase.mp hb).2; omega)
              (fun j hj => ⟨k - j, mem_erase.mpr ⟨by have := mem_range.mp hj; omega,
                mem_range.mpr (by have := mem_range.mp hj; omega)⟩, by have := mem_range.mp hj; omega⟩)
              (fun s hs => by
                have := (mem_erase.mp hs).1; have := mem_range.mp (mem_erase.mp hs).2
                congr 1; omega)
          rw [hbij]
          clear hbij; induction k with
          | zero => simp
          | succ k ih => rw [prod_range_succ, ← ih (by omega), Nat.descFactorial_succ, Nat.cast_mul]; ring
        exact haux d (by omega)
      rw [hdesc]
      by_cases hr0 : r = 0
      · subst hr0; exact le_rfl
      · have h0_mem : 0 ∈ (range (d + 1)).erase r := mem_erase.mpr ⟨Ne.symm hr0, mem_range.mpr (Nat.succ_pos d)⟩
        have hr_mem : r ∈ (range (d + 1)).erase 0 := mem_erase.mpr ⟨hr0, hr⟩
        have heq_er : ((range (d + 1)).erase r).erase 0 = ((range (d + 1)).erase 0).erase r := by
          ext x; simp only [mem_erase]; tauto
        rw [← mul_prod_erase _ _ h0_mem, ← mul_prod_erase _ _ hr_mem, heq_er]
        refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
        dsimp only [node]; exact_mod_cast (by omega : t - d + 0 ≤ t - d + r)
    have hden_eq : (∏ s ∈ (range (d + 1)).erase r, |node r - node s|) =
        (r.factorial : ℝ) * ((d - r).factorial : ℝ) := by
      have hsplit : (range (d + 1)).erase r = range r ∪ Icc (r + 1) d := by
        ext s; simp only [mem_erase, mem_range, mem_union, mem_Icc]; omega
      have hdisj : Disjoint (range r) (Icc (r + 1) d) := disjoint_left.mpr fun s h1 h2 => by
        have := mem_range.mp h1; have := (mem_Icc.mp h2).1; omega
      rw [hsplit, prod_union hdisj]
      have hleft : (∏ s ∈ range r, |node r - node s|) = (r.factorial : ℝ) := by
        have h1 : (∏ s ∈ range r, |node r - node s|) = ∏ s ∈ range r, ((r - s : ℕ) : ℝ) :=
          prod_congr rfl fun s hs => by
            have hsr := mem_range.mp hs; dsimp only [node]
            rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : t - d + s ≤ t - d + r))),
              ← Nat.cast_sub (by omega : t - d + s ≤ t - d + r)]
            congr 1; omega
        rw [h1]
        have haux : ∀ n, (∏ s ∈ range n, ((n - s : ℕ) : ℝ)) = (n.factorial : ℝ) := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
              rw [show range (n + 1) = insert 0 ((range n).image Nat.succ) by
                ext x; simp only [mem_range, mem_insert, mem_image]
                exact ⟨fun hx => by cases x with | zero => exact Or.inl rfl | succ y => exact Or.inr ⟨y, by omega, rfl⟩,
                  fun hx => by rcases hx with rfl | ⟨y, hy, rfl⟩ <;> omega⟩,
                prod_insert (by simp), prod_image (fun _ _ _ _ h => Nat.succ.inj h),
                Nat.sub_zero, Nat.factorial_succ, Nat.cast_mul]
              congr 1
              rw [show (∏ x ∈ range n, ((n + 1 - x.succ : ℕ) : ℝ)) = ∏ x ∈ range n, ((n - x : ℕ) : ℝ) from
                prod_congr rfl fun s _ => by congr 1; omega, ih]
        exact haux r
      have hright : (∏ s ∈ Icc (r + 1) d, |node r - node s|) = ((d - r).factorial : ℝ) := by
        have hbij : (∏ s ∈ Icc (r + 1) d, |node r - node s|) = ∏ j ∈ range (d - r), ((j + 1 : ℕ) : ℝ) :=
          prod_bij (fun s _ => s - (r + 1))
            (fun s hs => mem_range.mpr (by have := mem_Icc.mp hs; omega))
            (fun a ha b hb h => by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
            (fun j hj => ⟨r + 1 + j, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by omega⟩)
            (fun s hs => by
              have hs' := mem_Icc.mp hs; dsimp only [node]
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : t - d + r ≤ t - d + s))),
                ← Nat.cast_sub (by omega : t - d + r ≤ t - d + s)]
              congr 1; omega)
        rw [hbij]
        have haux : ∀ n, (∏ j ∈ range n, ((j + 1 : ℕ) : ℝ)) = (n.factorial : ℝ) := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul]; ring
        exact haux (d - r)
      rw [hleft, hright]
    rw [hden_eq]
    have hden_pos : (0 : ℝ) < (r.factorial : ℝ) * ((d - r).factorial : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    rw [div_le_iff₀ hden_pos]
    refine hnum_le.trans (le_of_eq ?_)
    have hch := Nat.choose_mul_factorial_mul_factorial hrd
    have hch_r : (d.choose r : ℝ) * (r.factorial : ℝ) * ((d - r).factorial : ℝ) = (d.factorial : ℝ) := by
      exact_mod_cast hch
    calc (d.factorial : ℝ) * (t.choose d : ℝ)
        = ((d.choose r : ℝ) * (r.factorial : ℝ) * ((d - r).factorial : ℝ)) * (t.choose d : ℝ) := by rw [hch_r]
      _ = (t.choose d : ℝ) * (d.choose r : ℝ) * ((r.factorial : ℝ) * ((d - r).factorial : ℝ)) := by ring
  rw [hPQ]; dsimp only [Q]; rw [Polynomial.eval_finsetSum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm (r : ℕ) (hr : r ∈ range (d + 1)) :
      |(Polynomial.C (P.eval (node r)) * L r).eval 0| ≤ ((t.choose d : ℝ) * (d.choose r : ℝ)) * M := by
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, mul_comm]
    exact mul_le_mul (hL0_le r hr) (hPbd r hr) (abs_nonneg _) (by positivity)
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_mul, ← mul_sum]
  have hsum_ch : (∑ r ∈ range (d + 1), (d.choose r : ℝ)) = (2 : ℝ) ^ d := by
    exact_mod_cast Nat.sum_range_choose d
  have htd_le : (t.choose d : ℝ) ≤ (2 : ℝ) ^ t := by
    exact_mod_cast (by
      calc t.choose d ≤ ∑ r ∈ range (t + 1), t.choose r :=
            single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
        _ = 2 ^ t := Nat.sum_range_choose t)
  rw [hsum_ch]
  refine mul_le_mul_of_nonneg_right ?_ hM
  calc (t.choose d : ℝ) * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ t * (2 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right htd_le (by positivity)
    _ = (2 : ℝ) ^ (t + d) := (pow_add 2 t d).symm
    _ ≤ (2 : ℝ) ^ (3 * (t - d)) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = (8 : ℝ) ^ (t - d) := by rw [pow_mul]; norm_num

private theorem sym_avg_step_le {t : ℕ} (E : Finset (Fin t) → ℝ) (lamA : ℝ)
    (hE_step : ∀ I (j : Fin t), j ∉ I → E I ≤ lamA * E (insert j I))
    (k : ℕ) (hk : k < t) :
    ((t.choose k : ℝ))⁻¹ * ∑ I ∈ (univ : Finset (Fin t)).powersetCard k, E I ≤
      lamA * (((t.choose (k + 1) : ℝ))⁻¹ * ∑ J ∈ (univ : Finset (Fin t)).powersetCard (k + 1), E J) := by
  have hsum_le : (∑ I ∈ (univ : Finset (Fin t)).powersetCard k, ∑ j ∈ univ \ I, E I) ≤
      ∑ I ∈ (univ : Finset (Fin t)).powersetCard k, ∑ j ∈ univ \ I, lamA * E (insert j I) :=
    sum_le_sum fun I _ => sum_le_sum fun j hj => hE_step I j (mem_sdiff.mp hj).2
  have hLHS : (∑ I ∈ (univ : Finset (Fin t)).powersetCard k, ∑ j ∈ univ \ I, E I) =
      ((t - k : ℕ) : ℝ) * ∑ I ∈ (univ : Finset (Fin t)).powersetCard k, E I := by
    rw [mul_sum]; refine sum_congr rfl fun I hI => ?_
    rw [sum_const, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      (mem_powersetCard.mp hI).2, nsmul_eq_mul]
  have hRHS : (∑ I ∈ (univ : Finset (Fin t)).powersetCard k, ∑ j ∈ univ \ I, lamA * E (insert j I)) =
      lamA * (((k + 1 : ℕ) : ℝ) * ∑ J ∈ (univ : Finset (Fin t)).powersetCard (k + 1), E J) := by
    have hrew : (∑ I ∈ (univ : Finset (Fin t)).powersetCard k, ∑ j ∈ univ \ I, lamA * E (insert j I)) =
        lamA * ∑ J ∈ (univ : Finset (Fin t)).powersetCard (k + 1), ∑ j ∈ J, E J := by
      simp_rw [← mul_sum]; congr 1
      rw [sum_sigma', sum_sigma']
      exact sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩)
        (fun p hp => by
          have h1 := mem_sigma.mp hp; have hI := mem_powersetCard.mp h1.1; have hj := (mem_sdiff.mp h1.2).2
          exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by rw [card_insert_of_notMem hj, hI.2]⟩,
            mem_insert_self _ _⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have hj₁ := (mem_sdiff.mp (mem_sigma.mp hp₁).2).2
          have hj₂ := (mem_sdiff.mp (mem_sigma.mp hp₂).2).2
          have hsnd : p₁.2 = p₂.2 := by simpa using congrArg Sigma.snd heq
          have hfst : insert p₁.2 p₁.1 = insert p₂.2 p₂.1 := by simpa using congrArg Sigma.fst heq
          have hI_eq : p₁.1 = p₂.1 := by rw [← erase_insert hj₁, ← erase_insert hj₂, hfst, hsnd]
          exact Sigma.ext hI_eq (heq_of_eq hsnd))
        (fun q hq => by
          have h1 := mem_sigma.mp hq; have hJ := mem_powersetCard.mp h1.1; have hj := h1.2
          refine ⟨⟨q.1.erase q.2, q.2⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
            by rw [card_erase_of_mem hj, hJ.2]; omega⟩, mem_sdiff.mpr ⟨mem_univ _, notMem_erase _ _⟩⟩, ?_⟩
          exact Sigma.ext (insert_erase hj) HEq.rfl)
        (fun _ _ => rfl)
    rw [hrew]; congr 1; rw [mul_sum]; refine sum_congr rfl fun J hJ => ?_
    rw [sum_const, (mem_powersetCard.mp hJ).2, nsmul_eq_mul]
  rw [hLHS, hRHS] at hsum_le
  have hch_id : ((t - k : ℕ) : ℝ) * (t.choose k : ℝ) = ((k + 1 : ℕ) : ℝ) * (t.choose (k + 1) : ℝ) := by
    exact_mod_cast (by
      have h := Nat.add_one_mul_choose_eq t k
      have h2 : (t - k) * t.choose k = (k + 1) * t.choose (k + 1) := by
        have := Nat.choose_succ_right_eq t k; linarith
      exact h2)
  have htk_pos : (0 : ℝ) < ((t - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hck_pos : (0 : ℝ) < (t.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (le_of_lt hk))
  have hck1_pos : (0 : ℝ) < (t.choose (k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (mul_nonneg (le_of_lt htk_pos) (le_of_lt hck_pos)))
  have hL2 : (((t - k : ℕ) : ℝ) * (t.choose k : ℝ))⁻¹ *
      (((t - k : ℕ) : ℝ) * ∑ I ∈ (univ : Finset (Fin t)).powersetCard k, E I) =
      (t.choose k : ℝ)⁻¹ * ∑ I ∈ (univ : Finset (Fin t)).powersetCard k, E I := by
    field_simp [ne_of_gt htk_pos, ne_of_gt hck_pos]
  have hR2 : (((t - k : ℕ) : ℝ) * (t.choose k : ℝ))⁻¹ *
      (lamA * (((k + 1 : ℕ) : ℝ) * ∑ J ∈ (univ : Finset (Fin t)).powersetCard (k + 1), E J)) =
      lamA * ((t.choose (k + 1) : ℝ)⁻¹ * ∑ J ∈ (univ : Finset (Fin t)).powersetCard (k + 1), E J) := by
    rw [hch_id]; field_simp [ne_of_gt hck1_pos, (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)]
  linarith

private theorem sym_avg_poly_exists {t m d : ℕ} (ν D₀ : Assignment m → ℝ)
    (hν_sum : (∑ x, ν x) = 1) (hD₀_sum : (∑ x, D₀ x) = 1)
    (q : Assignment (t * m) → ℝ) (hqdeg : HasDegreeLe ℝ d q) :
    ∃ Qpoly : Polynomial ℝ, Qpoly.natDegree ≤ d ∧
      ∀ k ≤ t, Qpoly.eval (k : ℝ) =
        ((t.choose k : ℝ))⁻¹ * ∑ I ∈ (univ : Finset (Fin t)).powersetCard k,
          ∑ X : Fin t → Assignment m,
            (∏ i : Fin t, if i ∈ I then ν (X i) else D₀ (X i)) * q (blockEquiv t m X) := by
  obtain ⟨c, hc⟩ := hqdeg
  let sliceS (S : Finset (Fin (t * m))) (i : Fin t) : Finset (Fin m) :=
    univ.filter fun j : Fin m => finProdFinEquiv (i, j) ∈ S
  let aS (S : Finset (Fin (t * m))) (i : Fin t) : ℝ := ∑ x, ν x * fourierChar ℝ (sliceS S i) x
  let bS (S : Finset (Fin (t * m))) (i : Fin t) : ℝ := ∑ x, D₀ x * fourierChar ℝ (sliceS S i) x
  let activeS (S : Finset (Fin (t * m))) : Finset (Fin t) := univ.filter fun i : Fin t => (sliceS S i).Nonempty
  have hactive_le (S : Finset (Fin (t * m))) : (activeS S).card ≤ S.card := by
    have hmap : ∀ i ∈ activeS S, ∃ j : Fin m, finProdFinEquiv (i, j) ∈ S := fun i hi => by
      obtain ⟨j, hj⟩ := (mem_filter.mp hi).2; exact ⟨j, (mem_filter.mp hj).2⟩
    let pick (i : { i : Fin t // i ∈ activeS S }) : Fin (t * m) :=
      finProdFinEquiv (i.1, Classical.choose (hmap i.1 i.2))
    have hpick_mem (i : { i : Fin t // i ∈ activeS S }) : pick i ∈ S := Classical.choose_spec (hmap i.1 i.2)
    have hpick_inj : Function.Injective pick :=
      fun i₁ i₂ h => Subtype.ext (congrArg Prod.fst (finProdFinEquiv.injective h))
    rw [← Fintype.card_coe (activeS S)]
    have hsub : (univ.image pick) ⊆ S := fun k hk => by obtain ⟨i, _, rfl⟩ := mem_image.mp hk; exact hpick_mem i
    calc Fintype.card { i : Fin t // i ∈ activeS S } = (univ.image pick).card := by
          rw [card_image_of_injective _ hpick_inj, card_univ]
      _ ≤ S.card := card_le_card hsub
  have hE_expand (I : Finset (Fin t)) :
      (∑ X : Fin t → Assignment m, (∏ i : Fin t, if i ∈ I then ν (X i) else D₀ (X i)) * q (blockEquiv t m X)) =
        ∑ S ∈ univ.filter (fun S : Finset (Fin (t * m)) => S.card ≤ d),
          c S * ∑ B ∈ (activeS S).powerset,
            ((∏ i ∈ activeS S \ B, bS S i) * (∏ i ∈ B, (aS S i - bS S i))) *
              if B ⊆ I then (1 : ℝ) else 0 := by
    have hstep1 : (∑ X : Fin t → Assignment m,
          (∏ i : Fin t, if i ∈ I then ν (X i) else D₀ (X i)) * q (blockEquiv t m X)) =
        ∑ S ∈ univ.filter (fun S : Finset (Fin (t * m)) => S.card ≤ d),
          ∑ X : Fin t → Assignment m,
            (∏ i : Fin t, if i ∈ I then ν (X i) else D₀ (X i)) * (c S * fourierChar ℝ S (blockEquiv t m X)) := by
      simp_rw [hc, mul_sum]; rw [sum_comm]
    rw [hstep1]
    refine sum_congr rfl fun S _ => ?_
    have hprod : (∑ X : Fin t → Assignment m,
          (∏ i : Fin t, if i ∈ I then ν (X i) else D₀ (X i)) * (c S * fourierChar ℝ S (blockEquiv t m X))) =
        c S * ∏ i : Fin t, if i ∈ I then aS S i else bS S i := by
      have hrew (X : Fin t → Assignment m) :
          (∏ i : Fin t, if i ∈ I then ν (X i) else D₀ (X i)) * (c S * fourierChar ℝ S (blockEquiv t m X)) =
          c S * ∏ i : Fin t, (if i ∈ I then ν (X i) else D₀ (X i)) * fourierChar ℝ (sliceS S i) (X i) := by
        rw [block_char_factor S X, prod_mul_distrib]; ring
      rw [sum_congr rfl fun X _ => hrew X, ← mul_sum,
        ← Fintype.prod_sum (fun (i : Fin t) (xi : Assignment m) =>
          (if i ∈ I then ν xi else D₀ xi) * fourierChar ℝ (sliceS S i) xi)]
      congr 1; refine prod_congr rfl fun i _ => ?_
      by_cases hiI : i ∈ I <;> simp [hiI, aS, bS]
    rw [hprod]; congr 1
    have hrest_one : (∏ i : Fin t, if i ∈ I then aS S i else bS S i) =
        ∏ i ∈ activeS S, ((aS S i - bS S i) * (if i ∈ I then (1 : ℝ) else 0) + bS S i) := by
      rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin t => (sliceS S i).Nonempty)]
      have h1 : (∏ i ∈ univ.filter (fun i : Fin t => ¬ (sliceS S i).Nonempty),
          if i ∈ I then aS S i else bS S i) = 1 :=
        prod_eq_one fun i hi => by
          have hemp : sliceS S i = ∅ := not_nonempty_iff_eq_empty.mp (mem_filter.mp hi).2
          by_cases hiI : i ∈ I
          · rw [ite_t hiI]; dsimp only [aS]; simp [hemp, hν_sum]
          · rw [ite_f hiI]; dsimp only [bS]; simp [hemp, hD₀_sum]
      rw [h1, mul_one]
      exact prod_congr rfl fun i _ => by by_cases hiI : i ∈ I <;> simp [hiI]
    rw [hrest_one, prod_add]
    refine sum_congr rfl fun B hB => ?_
    have hBI : (∏ i ∈ B, (aS S i - bS S i) * if i ∈ I then (1 : ℝ) else 0) =
        (∏ i ∈ B, (aS S i - bS S i)) * if B ⊆ I then (1 : ℝ) else 0 := by
      rw [prod_mul_distrib]; congr 1
      by_cases hsub : B ⊆ I
      · rw [ite_t hsub]; exact prod_eq_one fun i hi => ite_t (hsub hi)
      · rw [ite_f hsub]; obtain ⟨i₀, hi₀B, hi₀I⟩ := not_subset.mp hsub
        exact prod_eq_zero hi₀B (ite_f hi₀I)
    rw [hBI]; ring
  let fallPoly (r : ℕ) : Polynomial ℝ :=
    Polynomial.C ((∏ j ∈ range r, ((t : ℝ) - (j : ℝ)))⁻¹) *
      ∏ j ∈ range r, (Polynomial.X - Polynomial.C (j : ℝ))
  let Qpoly : Polynomial ℝ :=
    ∑ S ∈ univ.filter (fun S : Finset (Fin (t * m)) => S.card ≤ d),
      Polynomial.C (c S) * ∑ B ∈ (activeS S).powerset,
        Polynomial.C ((∏ i ∈ activeS S \ B, bS S i) * (∏ i ∈ B, (aS S i - bS S i))) * fallPoly B.card
  refine ⟨Qpoly, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S hS => ?_
    have hSd : S.card ≤ d := (mem_filter.mp hS).2
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_sum_le_of_forall_le _ _ fun B hB => ?_)
    have hBd : B.card ≤ d := le_trans (card_le_card (mem_powerset.mp hB)) (le_trans (hactive_le S) hSd)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_C_mul_le _ _).trans ?_)
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (sum_le_sum fun j _ => by rw [Polynomial.natDegree_X_sub_C]).trans ?_
    rw [sum_const, card_range, smul_eq_mul, mul_one]; exact hBd
  · intro k hk
    dsimp only [Qpoly]; rw [Polynomial.eval_finsetSum]
    conv_rhs => rw [sum_congr rfl fun I _ => hE_expand I, sum_comm, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
    conv_rhs => rw [← mul_sum, mul_left_comm]
    congr 1
    conv_rhs => rw [sum_comm, mul_sum]
    refine sum_congr rfl fun B _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    conv_rhs => rw [← mul_sum, mul_left_comm]
    congr 1
    dsimp only [fallPoly]; rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp_rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [falling_subset_avg B k hk, div_eq_inv_mul]

/-- **Sherstov '18 `OR_t ∘ f` Threshold Degree Lower Bound (`sherstov18_or_comp_thresholdDeg_lb`,
`doi:10.1137/15M1015704`):**
If `f : Assignment m → Bool` admits a one-sided dual `ψ` of pure high degree `D` and false-positive
weight `λ < 1 / 8`, then `compBlock (orBool t) f` has threshold degree strictly greater than `d`
whenever `d < D` and `2 * d ≤ t` (`1 ≤ t`). -/
theorem sherstov18_or_comp_thresholdDeg_lb {t m d D : ℕ} {f : Assignment m → Bool}
    {ψ : Assignment m → ℝ} {lam : ℝ}
    (hdual : OneSidedDual f ψ D lam) (hlam0 : 0 ≤ lam) (hlam : lam < 1 / 8)
    (ht : 1 ≤ t) (hdD : d < D) (h2d : 2 * d ≤ t) :
    ¬ HasThresholdDegLe (compBlock (orBool t) f) d := by
  obtain ⟨hD1, hψdeg, hψl1, hψneg, hψfp⟩ := hdual
  rintro ⟨p, hpdeg, hppos⟩
  let q : Assignment (t * m) → ℝ := fun X => -p X
  have hqdeg : HasDegreeLe ℝ d q := by
    obtain ⟨c, hc⟩ := hpdeg
    refine ⟨fun S => -c S, fun x => ?_⟩
    dsimp only [q]; rw [hc x, ← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
  have hq_false (X : Fin t → Assignment m) (hX : ∀ i, f (X i) = false) : 0 < q (blockEquiv t m X) := by
    have hor : compBlock (orBool t) f (blockEquiv t m X) = false := by
      dsimp only [compBlock]; rw [Equiv.symm_apply_apply]
      exact (orBool_eq_false_iff t _).mpr (funext hX)
    have h1 := hppos (blockEquiv t m X); rw [hor, boolPM_false] at h1; dsimp only [q]; linarith
  have hq_true (X : Fin t → Assignment m) (hX : ∃ i, f (X i) = true) : q (blockEquiv t m X) < 0 := by
    have hor : compBlock (orBool t) f (blockEquiv t m X) = true := by
      dsimp only [compBlock]; rw [Equiv.symm_apply_apply]
      exact (orBool_eq_true_iff t _).mpr hX
    have h1 := hppos (blockEquiv t m X); rw [hor, boolPM_true] at h1; dsimp only [q]; linarith
  let D₀ (x : Assignment m) : ℝ := 2 * max (-ψ x) 0
  let D₁ (x : Assignment m) : ℝ := 2 * max (ψ x) 0
  have hD₀_nn (x : Assignment m) : 0 ≤ D₀ x := mul_nonneg (by norm_num) (le_max_right _ _)
  have hD₁_nn (x : Assignment m) : 0 ≤ D₁ x := mul_nonneg (by norm_num) (le_max_right _ _)
  have hdiff (x : Assignment m) : D₁ x - D₀ x = 2 * ψ x := by
    dsimp only [D₁, D₀]; cases le_total (ψ x) 0 with
    | inl h => rw [max_eq_right h, max_eq_left (by linarith)]; ring
    | inr h => rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hsum_add (x : Assignment m) : D₁ x + D₀ x = 2 * |ψ x| := by
    dsimp only [D₁, D₀]; cases le_total (ψ x) 0 with
    | inl h => rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    | inr h => rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  have hsum_ψ : (∑ x : Assignment m, ψ x) = 0 := pureHighDeg_sum_eq_zero hD1 hψdeg
  have hD₀_sum : (∑ x : Assignment m, D₀ x) = 1 := by
    have h1 : (∑ x, D₁ x) - (∑ x, D₀ x) = 0 := by
      rw [← sum_sub_distrib, sum_congr rfl fun x _ => hdiff x, ← mul_sum, hsum_ψ, mul_zero]
    have h2 : (∑ x, D₁ x) + (∑ x, D₀ x) = 2 := by
      rw [← sum_add_distrib, sum_congr rfl fun x _ => hsum_add x, ← mul_sum]; dsimp only [l1Norm] at hψl1; linarith
    linarith
  have hD₁_sum : (∑ x : Assignment m, D₁ x) = 1 := by
    have h1 : (∑ x, D₁ x) - (∑ x, D₀ x) = 0 := by
      rw [← sum_sub_distrib, sum_congr rfl fun x _ => hdiff x, ← mul_sum, hsum_ψ, mul_zero]
    linarith
  have hD₀_supp (x : Assignment m) (hpos : 0 < D₀ x) : f x = false := by
    dsimp only [D₀] at hpos
    have hneg : ψ x < 0 := by by_contra hge; push Not at hge; rw [max_eq_right (by linarith)] at hpos; linarith
    exact hψneg x hneg
  let lamA : ℝ := ∑ x : Assignment m, if f x = false then D₁ x else 0
  have hlamA_nn : 0 ≤ lamA := sum_nonneg fun x _ => by split_ifs <;> [exact hD₁_nn x; exact le_rfl]
  have hlamA_le : lamA ≤ lam := by
    have heq : lamA = 2 * ∑ x : Assignment m, if f x = false then max (ψ x) 0 else 0 := by
      dsimp only [lamA, D₁]; rw [mul_sum]; exact sum_congr rfl fun _ _ => by split_ifs <;> ring
    rw [heq]; exact hψfp
  have hD₀_pos_ex : ∃ x₀ : Assignment m, 0 < D₀ x₀ := by
    by_contra hall; push Not at hall
    have h0 : (∑ x : Assignment m, D₀ x) = 0 := sum_eq_zero fun x _ => le_antisymm (hall x) (hD₀_nn x)
    linarith
  by_cases hlam0_eq : lamA = 0
  · -- Case lamA = 0: D₁ is supported purely on f⁻¹(true), yielding immediate contradiction
    have hD₁_true (x : Assignment m) (hpos : 0 < D₁ x) : f x = true := by
      by_contra hnt; have hf : f x = false := Bool.eq_false_iff.mpr hnt
      have hle : D₁ x ≤ lamA := by
        dsimp only [lamA]
        calc D₁ x = (if f x = false then D₁ x else 0) := by rw [ite_t hf]
          _ ≤ ∑ y : Assignment m, if f y = false then D₁ y else 0 :=
            single_le_sum (f := fun y => if f y = false then D₁ y else 0)
              (fun y _ => by split_ifs <;> [exact hD₁_nn y; exact le_rfl]) (mem_univ x)
      linarith
    let j₀ : Fin t := ⟨0, ht⟩
    have hE0_pos : 0 < ∑ X : Fin t → Assignment m, (∏ i, D₀ (X i)) * q (blockEquiv t m X) := by
      obtain ⟨x₀, hx₀⟩ := hD₀_pos_ex
      refine sum_pos' (fun X _ => ?_) ⟨fun _ => x₀, mem_univ _, ?_⟩
      · by_cases hp : 0 < ∏ i : Fin t, D₀ (X i)
        · have hX : ∀ i, f (X i) = false := fun i => hD₀_supp (X i) (by
            by_contra hle; push Not at hle
            exact absurd (prod_eq_zero (mem_univ i) (le_antisymm hle (hD₀_nn _))) (ne_of_gt hp))
          exact mul_nonneg (le_of_lt hp) (le_of_lt (hq_false X hX))
        · have h0 : (∏ i : Fin t, D₀ (X i)) = 0 :=
            le_antisymm (not_lt.mp hp) (prod_nonneg fun _ _ => hD₀_nn _)
          rw [h0, zero_mul]
      · exact mul_pos (prod_pos fun _ _ => hx₀) (hq_false _ fun _ => hD₀_supp x₀ hx₀)
    have hE1_neg : (∑ X : Fin t → Assignment m,
        (∏ i : Fin t, if i = j₀ then D₁ (X i) else D₀ (X i)) * q (blockEquiv t m X)) < 0 := by
      obtain ⟨x₀, hx₀⟩ := hD₀_pos_ex
      obtain ⟨x₁, hx₁⟩ : ∃ x₁ : Assignment m, 0 < D₁ x₁ := by
        by_contra hall; push Not at hall
        have h0 : (∑ x : Assignment m, D₁ x) = 0 := sum_eq_zero fun x _ => le_antisymm (hall x) (hD₁_nn x)
        linarith
      have hterm_le (X : Fin t → Assignment m) :
          (∏ i : Fin t, if i = j₀ then D₁ (X i) else D₀ (X i)) * q (blockEquiv t m X) ≤ 0 := by
        by_cases hp : 0 < ∏ i : Fin t, if i = j₀ then D₁ (X i) else D₀ (X i)
        · have h1 : 0 < D₁ (X j₀) := by
            by_contra hle; push Not at hle
            exact absurd (prod_eq_zero (mem_univ j₀)
              (by rw [ite_t rfl]; exact le_antisymm hle (hD₁_nn _))) (ne_of_gt hp)
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp) (le_of_lt (hq_true X ⟨j₀, hD₁_true _ h1⟩))
        · have h0 : (∏ i : Fin t, if i = j₀ then D₁ (X i) else D₀ (X i)) = 0 :=
            le_antisymm (not_lt.mp hp) (prod_nonneg fun i _ => by split_ifs <;> [exact hD₁_nn _; exact hD₀_nn _])
          rw [h0, zero_mul]
      let X₁ : Fin t → Assignment m := fun i => if i = j₀ then x₁ else x₀
      have hX₁_lt : (∏ i : Fin t, if i = j₀ then D₁ (X₁ i) else D₀ (X₁ i)) * q (blockEquiv t m X₁) < 0 :=
        mul_neg_of_pos_of_neg (prod_pos fun i _ => by dsimp only [X₁]; split_ifs <;> assumption)
          (hq_true X₁ ⟨j₀, by dsimp only [X₁]; rw [ite_t rfl]; exact hD₁_true x₁ hx₁⟩)
      have hsum_le : (∑ X : Fin t → Assignment m,
          (∏ i : Fin t, if i = j₀ then D₁ (X i) else D₀ (X i)) * q (blockEquiv t m X)) ≤
          (∏ i : Fin t, if i = j₀ then D₁ (X₁ i) else D₀ (X₁ i)) * q (blockEquiv t m X₁) := by
        rw [← add_sum_erase univ _ (mem_univ X₁)]
        have hrest : (∑ X ∈ univ.erase X₁,
            (∏ i : Fin t, if i = j₀ then D₁ (X i) else D₀ (X i)) * q (blockEquiv t m X)) ≤ 0 :=
          sum_nonpos fun X _ => hterm_le X
        linarith
      linarith
    have heq_E : (∑ X : Fin t → Assignment m,
          (∏ i : Fin t, if i = j₀ then D₁ (X i) else D₀ (X i)) * q (blockEquiv t m X)) -
        (∑ X : Fin t → Assignment m, (∏ i, D₀ (X i)) * q (blockEquiv t m X)) = 0 := by
      rw [← sum_sub_distrib]
      have hrew (X : Fin t → Assignment m) :
          (∏ i : Fin t, if i = j₀ then D₁ (X i) else D₀ (X i)) * q (blockEquiv t m X) -
            (∏ i : Fin t, D₀ (X i)) * q (blockEquiv t m X) =
          2 * ((∏ i : Fin t, if i = j₀ then ψ (X i) else D₀ (X i)) * q (blockEquiv t m X)) := by
        rw [← mul_prod_erase univ (fun i => if i = j₀ then D₁ (X i) else D₀ (X i)) (mem_univ j₀),
          ← mul_prod_erase univ (fun i => D₀ (X i)) (mem_univ j₀),
          ← mul_prod_erase univ (fun i => if i = j₀ then ψ (X i) else D₀ (X i)) (mem_univ j₀)]
        have hp1 : (∏ i ∈ univ.erase j₀, if i = j₀ then D₁ (X i) else D₀ (X i)) = ∏ i ∈ univ.erase j₀, D₀ (X i) :=
          prod_congr rfl fun i hi => ite_f (mem_erase.mp hi).1
        have hp2 : (∏ i ∈ univ.erase j₀, if i = j₀ then ψ (X i) else D₀ (X i)) = ∏ i ∈ univ.erase j₀, D₀ (X i) :=
          prod_congr rfl fun i hi => ite_f (mem_erase.mp hi).1
        simp only [↓reduceIte, hp1, hp2]; rw [← mul_assoc, ← sub_mul, ← sub_mul, hdiff]; ring
      rw [sum_congr rfl fun X _ => hrew X, ← mul_sum,
        block_expect_psi_eq_zero hψdeg hdD hqdeg j₀ (fun _ => D₀), mul_zero]
    linarith
  · -- Case lamA > 0: symmetrized expectation R(k) + falling-factorial polynomial + Lagrange interpolation
    have hlamA_pos : 0 < lamA := lt_of_le_of_ne hlamA_nn (Ne.symm hlam0_eq)
    have h1m_pos : 0 < 1 - lamA := by linarith
    let ν (x : Assignment m) : ℝ := (if f x = false then D₁ x else 0) / lamA
    let μ₁ (x : Assignment m) : ℝ := (if f x = true then D₁ x else 0) / (1 - lamA)
    have hν_nn (x : Assignment m) : 0 ≤ ν x :=
      div_nonneg (by split_ifs <;> [exact hD₁_nn x; exact le_rfl]) (le_of_lt hlamA_pos)
    have hμ₁_nn (x : Assignment m) : 0 ≤ μ₁ x :=
      div_nonneg (by split_ifs <;> [exact hD₁_nn x; exact le_rfl]) (le_of_lt h1m_pos)
    have hν_sum : (∑ x, ν x) = 1 := by dsimp only [ν]; rw [← sum_div]; exact div_self (ne_of_gt hlamA_pos)
    have hμ₁_sum : (∑ x, μ₁ x) = 1 := by
      dsimp only [μ₁]; rw [← sum_div]
      have htot : (∑ x, if f x = true then D₁ x else 0) = 1 - lamA := by
        have hadd : (∑ x, if f x = true then D₁ x else 0) + lamA = ∑ x, D₁ x := by
          dsimp only [lamA]; rw [← sum_add_distrib]
          exact sum_congr rfl fun x _ => by cases f x <;> simp
        linarith
      rw [htot, div_self (ne_of_gt h1m_pos)]
    have hD₁_split (x : Assignment m) : D₁ x = lamA * ν x + (1 - lamA) * μ₁ x := by
      dsimp only [ν, μ₁]; cases f x <;> simp [mul_div_cancel₀ _ (ne_of_gt hlamA_pos),
        mul_div_cancel₀ _ (ne_of_gt h1m_pos)]
    have hν_supp (x : Assignment m) (hpos : 0 < ν x) : f x = false := by
      dsimp only [ν] at hpos; by_contra hnf; rw [ite_f hnf, zero_div] at hpos; linarith
    have hμ₁_supp (x : Assignment m) (hpos : 0 < μ₁ x) : f x = true := by
      dsimp only [μ₁] at hpos; by_contra hnt; rw [ite_f hnt, zero_div] at hpos; linarith
    have hν_pos_ex : ∃ xν, 0 < ν xν := by
      by_contra hall; push Not at hall
      have h0 : (∑ x, ν x) = 0 := sum_eq_zero fun x _ => le_antisymm (hall x) (hν_nn x)
      linarith
    have hμ₁_pos_ex : ∃ xμ, 0 < μ₁ xμ := by
      by_contra hall; push Not at hall
      have h0 : (∑ x, μ₁ x) = 0 := sum_eq_zero fun x _ => le_antisymm (hall x) (hμ₁_nn x)
      linarith
    let E (I : Finset (Fin t)) : ℝ :=
      ∑ X : Fin t → Assignment m, (∏ i : Fin t, if i ∈ I then ν (X i) else D₀ (X i)) * q (blockEquiv t m X)
    have hE_pos (I : Finset (Fin t)) : 0 < E I := by
      obtain ⟨x₀, hx₀⟩ := hD₀_pos_ex; obtain ⟨xν, hxν⟩ := hν_pos_ex
      let X₀ : Fin t → Assignment m := fun i => if i ∈ I then xν else x₀
      refine sum_pos' (fun X _ => ?_) ⟨X₀, mem_univ _, ?_⟩
      · by_cases hp : 0 < ∏ i : Fin t, if i ∈ I then ν (X i) else D₀ (X i)
        · have hX : ∀ i, f (X i) = false := fun i => by
            have hi_pos : 0 < (if i ∈ I then ν (X i) else D₀ (X i)) := by
              by_contra hle; push Not at hle
              exact absurd (prod_eq_zero (mem_univ i) (le_antisymm hle
                (by split_ifs <;> [exact hν_nn _; exact hD₀_nn _]))) (ne_of_gt hp)
            by_cases hiI : i ∈ I
            · rw [ite_t hiI] at hi_pos; exact hν_supp _ hi_pos
            · rw [ite_f hiI] at hi_pos; exact hD₀_supp _ hi_pos
          exact mul_nonneg (le_of_lt hp) (le_of_lt (hq_false X hX))
        · have h0 : (∏ i : Fin t, if i ∈ I then ν (X i) else D₀ (X i)) = 0 :=
            le_antisymm (not_lt.mp hp) (prod_nonneg fun _ _ => by split_ifs <;> [exact hν_nn _; exact hD₀_nn _])
          rw [h0, zero_mul]
      · refine mul_pos (prod_pos fun i _ => by dsimp only [X₀]; split_ifs <;> assumption) (hq_false X₀ fun i => ?_)
        dsimp only [X₀]; split_ifs <;> [exact hν_supp xν hxν; exact hD₀_supp x₀ hx₀]
    have hE_step (I : Finset (Fin t)) (j₀ : Fin t) (hj₀ : j₀ ∉ I) : E I < lamA * E (insert j₀ I) := by
      let μ (i : Fin t) : Assignment m → ℝ := if i ∈ I then ν else D₀
      have hswap : (∑ X : Fin t → Assignment m,
            (∏ i : Fin t, if i = j₀ then D₁ (X i) else μ i (X i)) * q (blockEquiv t m X)) = E I := by
        have hdiff_E : (∑ X : Fin t → Assignment m,
            (∏ i : Fin t, if i = j₀ then D₁ (X i) else μ i (X i)) * q (blockEquiv t m X)) - E I = 0 := by
          dsimp only [E]; rw [← sum_sub_distrib]
          have hrew (X : Fin t → Assignment m) :
              (∏ i : Fin t, if i = j₀ then D₁ (X i) else μ i (X i)) * q (blockEquiv t m X) -
                (∏ i : Fin t, if i ∈ I then ν (X i) else D₀ (X i)) * q (blockEquiv t m X) =
              2 * ((∏ i : Fin t, if i = j₀ then ψ (X i) else μ i (X i)) * q (blockEquiv t m X)) := by
            have hμ_eq : (∏ i : Fin t, if i ∈ I then ν (X i) else D₀ (X i)) =
                D₀ (X j₀) * ∏ i ∈ univ.erase j₀, μ i (X i) := by
              rw [← mul_prod_erase univ (fun i => if i ∈ I then ν (X i) else D₀ (X i)) (mem_univ j₀), ite_f hj₀]
              congr 1; exact prod_congr rfl fun i _ => by dsimp only [μ]; split_ifs <;> rfl
            rw [hμ_eq, ← mul_prod_erase univ (fun i => if i = j₀ then D₁ (X i) else μ i (X i)) (mem_univ j₀),
              ← mul_prod_erase univ (fun i => if i = j₀ then ψ (X i) else μ i (X i)) (mem_univ j₀),
              ite_t rfl, ite_t rfl,
              prod_congr rfl (fun i hi => ite_f (mem_erase.mp hi).1),
              prod_congr rfl (fun i hi => ite_f (mem_erase.mp hi).1)]
            rw [← mul_assoc, ← sub_mul, ← sub_mul, hdiff]; ring
          rw [sum_congr rfl fun X _ => hrew X, ← mul_sum, block_expect_psi_eq_zero hψdeg hdD hqdeg j₀ μ, mul_zero]
        linarith
      let E_bad : ℝ := ∑ X : Fin t → Assignment m,
        (∏ i : Fin t, if i = j₀ then μ₁ (X i) else μ i (X i)) * q (blockEquiv t m X)
      have hdecomp : E I = lamA * E (insert j₀ I) + (1 - lamA) * E_bad := by
        rw [← hswap]; dsimp only [E, E_bad]; rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun X _ => ?_
        have hIins : (∏ i : Fin t, if i ∈ insert j₀ I then ν (X i) else D₀ (X i)) =
            ν (X j₀) * ∏ i ∈ univ.erase j₀, μ i (X i) := by
          rw [← mul_prod_erase univ (fun i => if i ∈ insert j₀ I then ν (X i) else D₀ (X i)) (mem_univ j₀),
            ite_t (mem_insert_self j₀ I)]
          congr 1; exact prod_congr rfl fun i hi => by
            have hne := (mem_erase.mp hi).1
            dsimp only [μ]; by_cases hiI : i ∈ I <;> simp [hne, hiI]
        rw [hIins, ← mul_prod_erase univ (fun i => if i = j₀ then D₁ (X i) else μ i (X i)) (mem_univ j₀),
          ← mul_prod_erase univ (fun i => if i = j₀ then μ₁ (X i) else μ i (X i)) (mem_univ j₀),
          ite_t rfl, ite_t rfl,
          prod_congr rfl (fun i hi => ite_f (mem_erase.mp hi).1),
          prod_congr rfl (fun i hi => ite_f (mem_erase.mp hi).1), hD₁_split]; ring
      have hbad_neg : E_bad < 0 := by
        obtain ⟨x₀, hx₀⟩ := hD₀_pos_ex; obtain ⟨xν, hxν⟩ := hν_pos_ex; obtain ⟨xμ, hxμ⟩ := hμ₁_pos_ex
        let X₁ : Fin t → Assignment m := fun i => if i = j₀ then xμ else if i ∈ I then xν else x₀
        have hterm_le (X : Fin t → Assignment m) :
            (∏ i : Fin t, if i = j₀ then μ₁ (X i) else μ i (X i)) * q (blockEquiv t m X) ≤ 0 := by
          by_cases hp : 0 < ∏ i : Fin t, if i = j₀ then μ₁ (X i) else μ i (X i)
          · have h1 : 0 < μ₁ (X j₀) := by
              by_contra hle; push Not at hle
              exact absurd (prod_eq_zero (mem_univ j₀)
                (by rw [ite_t rfl]; exact le_antisymm hle (hμ₁_nn _))) (ne_of_gt hp)
            exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp) (le_of_lt (hq_true X ⟨j₀, hμ₁_supp _ h1⟩))
          · have h0 : (∏ i : Fin t, if i = j₀ then μ₁ (X i) else μ i (X i)) = 0 :=
              le_antisymm (not_lt.mp hp) (prod_nonneg fun i _ => by
                dsimp only [μ]; split_ifs <;> [exact hμ₁_nn _; exact hν_nn _; exact hD₀_nn _])
            rw [h0, zero_mul]
        have hX₁_lt : (∏ i : Fin t, if i = j₀ then μ₁ (X₁ i) else μ i (X₁ i)) * q (blockEquiv t m X₁) < 0 :=
          mul_neg_of_pos_of_neg (prod_pos fun i _ => by
              dsimp only [X₁, μ]; by_cases hij : i = j₀
              · subst hij; simp [hxμ]
              · by_cases hiI : i ∈ I <;> simp [hij, hiI, hxν, hx₀])
            (hq_true X₁ ⟨j₀, by dsimp only [X₁]; rw [ite_t rfl]; exact hμ₁_supp xμ hxμ⟩)
        have hle : E_bad ≤ (∏ i : Fin t, if i = j₀ then μ₁ (X₁ i) else μ i (X₁ i)) * q (blockEquiv t m X₁) := by
          dsimp only [E_bad]; rw [← add_sum_erase univ _ (mem_univ X₁)]
          have hrest : (∑ X ∈ univ.erase X₁,
              (∏ i : Fin t, if i = j₀ then μ₁ (X i) else μ i (X i)) * q (blockEquiv t m X)) ≤ 0 :=
            sum_nonpos fun X _ => hterm_le X
          linarith
        linarith
      nlinarith
    let R (k : ℕ) : ℝ := ((t.choose k : ℝ))⁻¹ * ∑ I ∈ (univ : Finset (Fin t)).powersetCard k, E I
    have hR_pos (k : ℕ) (hk : k ≤ t) : 0 < R k := by
      dsimp only [R]; refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hk))) ?_
      have hne : ((univ : Finset (Fin t)).powersetCard k).Nonempty :=
        card_pos.mp (by rw [card_powersetCard, card_univ, Fintype.card_fin]; exact Nat.choose_pos hk)
      exact sum_pos (fun I _ => hE_pos I) hne
    have hR_step (k : ℕ) (hk : k < t) : R k ≤ lamA * R (k + 1) :=
      sym_avg_step_le E lamA (fun I j hj => le_of_lt (hE_step I j hj)) k hk
    have hR_iter : ∀ u : ℕ, u ≤ t → R (t - u) ≤ lamA ^ u * R t := by
      intro u; induction u with
      | zero => intro _; simp
      | succ u ih =>
          intro hu
          have h1 := hR_step (t - (u + 1)) (by omega)
          rw [show t - (u + 1) + 1 = t - u by omega] at h1
          exact h1.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) hlamA_nn).trans (by rw [← mul_assoc, pow_succ']))
    -- Construct univariate polynomial Qpoly of degree ≤ d matching R(k) on 0..t
    obtain ⟨Qpoly, hQpoly_deg, hQpoly_eval⟩ := sym_avg_poly_exists ν D₀ hν_sum hD₀_sum q hqdeg
    -- Apply Lagrange interpolation to P(u) = Qpoly(t - u) / R(t) on nodes t - d .. t
    let P : Polynomial ℝ := Polynomial.C ((R t)⁻¹) * Qpoly.comp (Polynomial.C (t : ℝ) - Polynomial.X)
    have hPdeg : P.natDegree ≤ d := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans ?_)
      have hlin : (Polynomial.C (t : ℝ) - Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      nlinarith
    have hP0 : P.eval 0 = 1 := by
      dsimp only [P]; rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_zero, hQpoly_eval t le_rfl,
        inv_mul_cancel₀ (ne_of_gt (hR_pos t le_rfl))]
    have hPbd (r : ℕ) (hr : r ∈ range (d + 1)) : |P.eval ((t - d + r : ℕ) : ℝ)| ≤ lam ^ (t - d) := by
      have hrd : r ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have hu_le : t - d + r ≤ t := by omega
      have harg : (t : ℝ) - ((t - d + r : ℕ) : ℝ) = ((t - (t - d + r) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hu_le]
      have hPval : P.eval ((t - d + r : ℕ) : ℝ) = (R t)⁻¹ * R (t - (t - d + r)) := by
        dsimp only [P]; rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, harg, hQpoly_eval _ (Nat.sub_le _ _)]
      rw [hPval, abs_of_pos (mul_pos (inv_pos.mpr (hR_pos t le_rfl)) (hR_pos _ (Nat.sub_le _ _)))]
      have h1 := hR_iter (t - d + r) hu_le
      have h2 : lamA ^ (t - d + r) ≤ lam ^ (t - d) := by
        calc lamA ^ (t - d + r) ≤ lam ^ (t - d + r) := pow_le_pow_left₀ hlamA_nn hlamA_le _
          _ ≤ lam ^ (t - d) := pow_le_pow_of_le_one hlam0 (by linarith) (by omega)
      have h3 : (R t)⁻¹ * R (t - (t - d + r)) ≤ lamA ^ (t - d + r) := by
        rw [inv_mul_le_iff₀ (hR_pos t le_rfl)]; linarith
      exact h3.trans h2
    have hlag := lagrange_eval_zero_sum_le h2d P hPdeg (pow_nonneg hlam0 (t - d)) hPbd
    rw [hP0, abs_one, ← mul_pow] at hlag
    have h8lam : (8 : ℝ) * lam < 1 := by linarith
    have hlt1 : ((8 : ℝ) * lam) ^ (t - d) < 1 := by
      have hpos_exp : 0 < t - d := by omega
      exact pow_lt_one₀ (by positivity) h8lam (Nat.ne_of_gt hpos_exp)
    linarith

/-! ## Section 4: Unconditional `AND_m` Instantiation, Minsky–Papert, & Depth-`d` `{AND, OR}` Formulas -/

/-- Unconditional one-sided dual witness for `andBool m` lifted from
`BunThalerAndOrDualConstruction.explicitANDDual` (`D = orDualDeg m`, `λ = 25 / 281 < 1 / 8`). -/
theorem explicitANDDual_oneSidedDual {m : ℕ} (hm : 1 ≤ m) :
    OneSidedDual (andBool m) (fun x => (explicitANDDual m x : ℝ)) (orDualDeg m) (25 / 281 : ℝ) := by
  have hD1 : 1 ≤ orDualDeg m := by dsimp only [orDualDeg]; omega
  refine ⟨hD1, ?_, ?_, ?_, ?_⟩
  · intro S hS; dsimp only [dotFun]
    have hq := explicitANDDual_pureHighDeg hm S hS; dsimp only [dotFun] at hq
    have hcast : (∑ x : Assignment m, (explicitANDDual m x : ℝ) * fourierChar ℝ S x) =
        ((∑ x : Assignment m, explicitANDDual m x * fourierChar ℚ S x : ℚ) : ℝ) := by
      rw [Rat.cast_sum]; refine sum_congr rfl fun x _ => ?_
      rw [Rat.cast_mul]; congr 1; exact (map_fourierChar (Rat.castHom ℝ) S x).symm
    rw [hcast, hq, Rat.cast_zero]
  · dsimp only [l1Norm]
    have hcast : (∑ x : Assignment m, |(explicitANDDual m x : ℝ)|) =
        ((l1Norm (explicitANDDual m) : ℚ) : ℝ) := by
      dsimp only [l1Norm]; rw [Rat.cast_sum]; exact sum_congr rfl fun _ _ => (Rat.cast_abs _).symm
    rw [hcast, explicitANDDual_l1Norm hm, Rat.cast_one]
  · intro x hneg
    by_contra hnt; have ht : andBool m x = true := Bool.eq_true_of_not_eq_false hnt
    have hor_f : orBool m (fun i => !x i) = false := by
      rw [BunThalerDualCompositionCore.orBool_eq_false_iff]; funext i
      have := (andBool_eq_true_iff m x).mp ht i; simp [this]
    have hlt_q : explicitANDDual m x < 0 := by
      rw [← Rat.cast_zero (α := ℝ)] at hneg
      exact Rat.cast_lt.mp hneg
    have hgt_q : 0 < explicitORDual m (fun i => !x i) := by dsimp only [explicitANDDual] at hlt_q; linarith
    have hsgn : sgnBool (explicitORDual m (fun i => !x i)) = true := decide_eq_true (le_of_lt hgt_q)
    have hor_t := explicitORDual_zero_fp (fun i => !x i) hsgn
    rw [hor_f] at hor_t; cases hor_t
  · have hcorr : (256 / 281 : ℝ) ≤ ∑ x : Assignment m, (explicitANDDual m x : ℝ) * boolPM ℝ (andBool m x) := by
      have hcast : (∑ x : Assignment m, (explicitANDDual m x : ℝ) * boolPM ℝ (andBool m x)) =
          ((dotPM (explicitANDDual m) (andBool m) : ℚ) : ℝ) := by
        dsimp only [dotPM, dotFun]; rw [Rat.cast_sum]; refine sum_congr rfl fun x _ => ?_
        rw [Rat.cast_mul]; congr 1; exact (map_boolPM (Rat.castHom ℝ) (andBool m x)).symm
      rw [hcast]
      have hq : ((256 / 281 : ℚ) : ℝ) ≤ ((dotPM (explicitANDDual m) (andBool m) : ℚ) : ℝ) :=
        Rat.cast_le.mpr (explicitANDDual_corr hm)
      simpa using hq
    have hl1_r : (∑ x : Assignment m, |(explicitANDDual m x : ℝ)|) = 1 := by
      have hcast : (∑ x : Assignment m, |(explicitANDDual m x : ℝ)|) = ((l1Norm (explicitANDDual m) : ℚ) : ℝ) := by
        dsimp only [l1Norm]; rw [Rat.cast_sum]; exact sum_congr rfl fun _ _ => (Rat.cast_abs _).symm
      rw [hcast, explicitANDDual_l1Norm hm, Rat.cast_one]
    have hpt (x : Assignment m) :
        2 * (if andBool m x = false then max (explicitANDDual m x : ℝ) 0 else 0) ≤
        |(explicitANDDual m x : ℝ)| - (explicitANDDual m x : ℝ) * boolPM ℝ (andBool m x) := by
      cases hfx : andBool m x
      · simp only [↓reduceIte, boolPM_false, mul_neg, mul_one, sub_neg_eq_add]
        cases le_total (explicitANDDual m x : ℝ) 0 with
        | inl h => rw [max_eq_right h, abs_of_nonpos h]; linarith
        | inr h => rw [max_eq_left h, abs_of_nonneg h]; linarith
      · simp only [Bool.true_eq_false, ↓reduceIte, mul_zero, boolPM_true, mul_one]
        linarith [le_abs_self (explicitANDDual m x : ℝ)]
    have hsum := sum_le_sum fun x (_ : x ∈ univ) => hpt x
    rw [← mul_sum, sum_sub_distrib, hl1_r] at hsum; linarith

/-- **Unconditional Minsky–Papert `Ω(N^{1/3})` Threshold-Degree Lower Bound on `OR_t ∘ AND_m`:**
For all `1 ≤ m`, `d < orDualDeg m`, and `2 * d ≤ t` (`1 ≤ t`), `OR_t ∘ AND_m` has threshold degree
strictly greater than `d` (at `t = 2 * d`, `m = 32 * d^2 + 1`, `N = t * m = O(d^3)`). -/
theorem sherstov18_minsky_papert_or_and_lb {t m d : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hd : d < orDualDeg m) (h2d : 2 * d ≤ t) :
    ¬ HasThresholdDegLe (compBlock (orBool t) (andBool m)) d :=
  sherstov18_or_comp_thresholdDeg_lb (explicitANDDual_oneSidedDual hm) (by norm_num) (by norm_num) ht hd h2d

/-- **Breaking the Minsky–Papert `N^{1/3}` Barrier (`sherstov18_breaks_minsky_papert`):**
For any inner function `f : Assignment M → Bool` admitting a one-sided dual `ψ` of pure high
degree `D ≥ 2` and false-positive weight `λ < 1 / 8`, composing with `OR_{2 * (D - 1)}` gives
`N = 2 * (D - 1) * M` variables and threshold degree `≥ D` (`¬ HasThresholdDegLe _ (D - 1)`).
Whenever `D = Ω(M^{2/3})` (e.g., Element Distinctness `ED` in Sherstov '18 Theorem 1.3),
`D^5 = Ω(N^2)` gives `deg_± = Ω(N^{2/5})`, strictly surpassing Minsky–Papert's `N^{1/3}`! -/
theorem sherstov18_breaks_minsky_papert {M D : ℕ} {f : Assignment M → Bool}
    {ψ : Assignment M → ℝ} {lam : ℝ}
    (hD : 2 ≤ D) (hdual : OneSidedDual f ψ D lam) (hlam0 : 0 ≤ lam) (hlam : lam < 1 / 8) :
    ¬ HasThresholdDegLe (compBlock (orBool (2 * (D - 1))) f) (D - 1) :=
  sherstov18_or_comp_thresholdDeg_lb hdual hlam0 hlam (by omega) (by omega) le_rfl

/-- Explicit constant-depth `{AND, OR}` Boolean formula over `N` input variables. -/
inductive AndOrFormula (N : ℕ) : Type
  -- Input literal `x_i`.
  | var (i : Fin N)
  -- Conjunction of a list of subformulas.
  | andF (cs : List (AndOrFormula N))
  -- Disjunction of a list of subformulas.
  | orF (cs : List (AndOrFormula N))

/-- Leaf-count (variable occurrences) size of an `AndOrFormula`. -/
def AndOrFormula.size {N : ℕ} : AndOrFormula N → ℕ
  | .var _ => 1
  | .andF cs => (cs.map AndOrFormula.size).sum
  | .orF cs => (cs.map AndOrFormula.size).sum

/-- Alternation depth of an `AndOrFormula`. -/
def AndOrFormula.depth {N : ℕ} : AndOrFormula N → ℕ
  | .var _ => 0
  | .andF cs => 1 + (cs.map AndOrFormula.depth).foldr max 0
  | .orF cs => 1 + (cs.map AndOrFormula.depth).foldr max 0

/-- Boolean evaluation of an `AndOrFormula`. -/
def AndOrFormula.eval {N : ℕ} : AndOrFormula N → Assignment N → Bool
  | .var i, x => x i
  | .andF cs, x => cs.attach.all (fun ⟨f, _⟩ => f.eval x)
  | .orF cs, x => cs.attach.any (fun ⟨f, _⟩ => f.eval x)

/-- Variable count `m_k(d) = M^d` for an alternating `d`-layer read-once `{AND, OR}` block tree
with uniform fan-in `M` per layer. -/
abbrev blockVars (M : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => M * blockVars M d

private def liftAndOrFormula {N₁ N₂ : ℕ} (e : Fin N₁ → Fin N₂) : AndOrFormula N₁ → AndOrFormula N₂
  | .var j => .var (e j)
  | .andF cs => .andF (cs.map (liftAndOrFormula e))
  | .orF cs => .orF (cs.map (liftAndOrFormula e))

/-- Alternating `{AND, OR}` block formula of depth `d` with fan-in `M` per layer (`polarity = true`
places `OR` at the root, `polarity = false` places `AND` at the root). -/
def altBlockFormula (M : ℕ) : Bool → (d : ℕ) → AndOrFormula (blockVars M d)
  | _, 0 => .var ⟨0, Nat.zero_lt_one⟩
  | true, d + 1 =>
      .orF ((List.finRange M).map fun i =>
        liftAndOrFormula (fun j => finProdFinEquiv (i, j)) (altBlockFormula M false d))
  | false, d + 1 =>
      .andF ((List.finRange M).map fun i =>
        liftAndOrFormula (fun j => finProdFinEquiv (i, j)) (altBlockFormula M true d))

private theorem liftAndOrFormula_size_depth {N₁ N₂ : ℕ} (e : Fin N₁ → Fin N₂)
    (φ : AndOrFormula N₁) :
    (liftAndOrFormula e φ).size = φ.size ∧ (liftAndOrFormula e φ).depth = φ.depth :=
  match φ with
  | .var _ => by simp [liftAndOrFormula, AndOrFormula.size, AndOrFormula.depth]
  | .andF cs => by
      simp only [liftAndOrFormula, AndOrFormula.size, AndOrFormula.depth, List.map_map]
      have h1 : (cs.map (AndOrFormula.size ∘ liftAndOrFormula e)) = cs.map AndOrFormula.size :=
        List.map_congr_left fun a ha => by
          have : sizeOf a < sizeOf (AndOrFormula.andF cs) := by
            have := List.sizeOf_lt_of_mem ha; simp only [AndOrFormula.andF.sizeOf_spec]; omega
          exact (liftAndOrFormula_size_depth e a).1
      have h2 : (cs.map (AndOrFormula.depth ∘ liftAndOrFormula e)) = cs.map AndOrFormula.depth :=
        List.map_congr_left fun a ha => by
          have : sizeOf a < sizeOf (AndOrFormula.andF cs) := by
            have := List.sizeOf_lt_of_mem ha; simp only [AndOrFormula.andF.sizeOf_spec]; omega
          exact (liftAndOrFormula_size_depth e a).2
      rw [h1, h2]; exact ⟨rfl, rfl⟩
  | .orF cs => by
      simp only [liftAndOrFormula, AndOrFormula.size, AndOrFormula.depth, List.map_map]
      have h1 : (cs.map (AndOrFormula.size ∘ liftAndOrFormula e)) = cs.map AndOrFormula.size :=
        List.map_congr_left fun a ha => by
          have : sizeOf a < sizeOf (AndOrFormula.orF cs) := by
            have := List.sizeOf_lt_of_mem ha; simp only [AndOrFormula.orF.sizeOf_spec]; omega
          exact (liftAndOrFormula_size_depth e a).1
      have h2 : (cs.map (AndOrFormula.depth ∘ liftAndOrFormula e)) = cs.map AndOrFormula.depth :=
        List.map_congr_left fun a ha => by
          have : sizeOf a < sizeOf (AndOrFormula.orF cs) := by
            have := List.sizeOf_lt_of_mem ha; simp only [AndOrFormula.orF.sizeOf_spec]; omega
          exact (liftAndOrFormula_size_depth e a).2
      rw [h1, h2]; exact ⟨rfl, rfl⟩
termination_by sizeOf φ

/-- Exact size (`M^d`) and depth (`d`) of `altBlockFormula M pol d` for `1 ≤ M`. -/
theorem altBlockFormula_size_depth {M : ℕ} (hM : 1 ≤ M) :
    ∀ (pol : Bool) (d : ℕ),
      (altBlockFormula M pol d).size = M ^ d ∧ (altBlockFormula M pol d).depth = d
  | _, 0 => by simp [altBlockFormula, AndOrFormula.size, AndOrFormula.depth]
  | pol, d + 1 => by
      have ih := altBlockFormula_size_depth hM (!pol) d
      have hsum_const (c : ℕ) (l : List (Fin M)) : (l.map fun _ => c).sum = l.length * c := by
        induction l with
        | nil => simp
        | cons _ t iht => rw [List.map_cons, List.sum_cons, iht, List.length_cons, Nat.succ_mul, Nat.add_comm]
      have hfold_const (c : ℕ) (l : List (Fin M)) (hl : l ≠ []) :
          (l.map fun _ => c).foldr max 0 = c := by
        induction l with
        | nil => exact absurd rfl hl
        | cons _ t iht =>
            cases t with
            | nil => simp
            | cons b t' =>
                simp only [List.map_cons, List.foldr_cons]
                have h := iht (List.cons_ne_nil b t')
                simp only [List.map_cons, List.foldr_cons] at h
                rw [h, max_self]
      have hne : List.finRange M ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      cases pol
      · simp only [altBlockFormula, AndOrFormula.size, AndOrFormula.depth, List.map_map]
        have hsz : ((List.finRange M).map (AndOrFormula.size ∘ fun i =>
              liftAndOrFormula (fun j => finProdFinEquiv (i, j)) (altBlockFormula M true d))) =
            (List.finRange M).map fun _ => M ^ d :=
          List.map_congr_left fun i _ => (liftAndOrFormula_size_depth _ _).1.trans ih.1
        have hdp : ((List.finRange M).map (AndOrFormula.depth ∘ fun i =>
              liftAndOrFormula (fun j => finProdFinEquiv (i, j)) (altBlockFormula M true d))) =
            (List.finRange M).map fun _ => d :=
          List.map_congr_left fun i _ => (liftAndOrFormula_size_depth _ _).2.trans ih.2
        rw [hsz, hdp, hsum_const, hfold_const d _ hne, List.length_finRange, pow_succ']
        exact ⟨rfl, by omega⟩
      · simp only [altBlockFormula, AndOrFormula.size, AndOrFormula.depth, List.map_map]
        have hsz : ((List.finRange M).map (AndOrFormula.size ∘ fun i =>
              liftAndOrFormula (fun j => finProdFinEquiv (i, j)) (altBlockFormula M false d))) =
            (List.finRange M).map fun _ => M ^ d :=
          List.map_congr_left fun i _ => (liftAndOrFormula_size_depth _ _).1.trans ih.1
        have hdp : ((List.finRange M).map (AndOrFormula.depth ∘ fun i =>
              liftAndOrFormula (fun j => finProdFinEquiv (i, j)) (altBlockFormula M false d))) =
            (List.finRange M).map fun _ => d :=
          List.map_congr_left fun i _ => (liftAndOrFormula_size_depth _ _).2.trans ih.2
        rw [hsz, hdp, hsum_const, hfold_const d _ hne, List.length_finRange, pow_succ']
        exact ⟨rfl, by omega⟩

/-- Iterated Bun–Thaler dual block composition for depth-`d` alternating `{AND, OR}` formulas with
fan-in `M` per layer (`sherstovDepthDual M pol d`): `L₁` norm `1` and pure high degree
`(orDualDeg M)^d = Ω(M^{d/2})`. -/
noncomputable def sherstovDepthDual (M : ℕ) : Bool → (d : ℕ) → Assignment (blockVars M d) → ℚ
  | _, 0 => fun x => boolPM ℚ (x ⟨0, Nat.zero_lt_one⟩) / 2
  | true, d + 1 => dualBlockCompose (explicitORDual M) (sherstovDepthDual M false d)
  | false, d + 1 => dualBlockCompose (explicitANDDual M) (sherstovDepthDual M true d)

/-- Exact `L₁` norm `1` and multiplicative pure high degree `(orDualDeg M)^d` of `sherstovDepthDual`
(`m`-layer depth-`(d+1)` formula with `N = t * M^d = O(m^{2d + 1})` has inner `PureHighDeg = Ω(m^d) =
Ω(N^{d / (2d + 1)})`). -/
theorem sherstovDepthDual_spec {M : ℕ} (hM : 1 ≤ M) :
    ∀ (pol : Bool) (d : ℕ),
      l1Norm (sherstovDepthDual M pol d) = 1 ∧
      PureHighDeg ℚ (sherstovDepthDual M pol d) ((orDualDeg M) ^ d)
  | _, 0 => by
      refine ⟨?_, ?_⟩
      · dsimp only [l1Norm, sherstovDepthDual]
        have hpt (x : Assignment 1) : |boolPM ℚ (x ⟨0, Nat.zero_lt_one⟩) / 2| = (1 / 2 : ℚ) := by
          cases x ⟨0, Nat.zero_lt_one⟩ <;> norm_num
        simp_rw [hpt, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        norm_num
      · intro S hS; rw [pow_zero] at hS
        have hS0 : S = ∅ := card_eq_zero.mp (by omega)
        subst hS0; dsimp only [dotFun, sherstovDepthDual]; simp only [fourierChar_empty, mul_one]
        let e1 : Assignment 1 ≃ Bool :=
          { toFun := fun x => x ⟨0, Nat.zero_lt_one⟩, invFun := fun b _ => b,
            left_inv := fun x => funext fun i => by fin_cases i; rfl, right_inv := fun _ => rfl }
        rw [Fintype.sum_equiv e1 (fun x : Assignment 1 => boolPM ℚ (x ⟨0, Nat.zero_lt_one⟩) / 2)
          (fun b => boolPM ℚ b / 2) (fun _ => rfl), Fintype.sum_bool]
        norm_num
  | pol, d + 1 => by
      obtain ⟨hl1_i, hdeg_i⟩ := sherstovDepthDual_spec hM (!pol) d
      have hD_pos : 1 ≤ (orDualDeg M) ^ d := Nat.one_le_pow d _ (by dsimp only [orDualDeg]; omega)
      have hsum_i : (∑ x : Assignment (blockVars M d), sherstovDepthDual M (!pol) d x) = 0 :=
        pureHighDeg_sum_eq_zero hD_pos hdeg_i
      cases pol
      · dsimp only [sherstovDepthDual]
        rw [pow_succ']
        exact ⟨(dualBlockCompose_l1Norm_eq hsum_i hl1_i).trans (explicitANDDual_l1Norm hM),
          dualBlockCompose_pureHighDeg (explicitANDDual_pureHighDeg hM) hdeg_i⟩
      · dsimp only [sherstovDepthDual]
        rw [pow_succ']
        exact ⟨(dualBlockCompose_l1Norm_eq hsum_i hl1_i).trans (explicitORDual_l1Norm hM),
          dualBlockCompose_pureHighDeg (explicitORDual_pureHighDeg hM) hdeg_i⟩

end PNP.SherstovThresholdDegAndBHPDischarge
