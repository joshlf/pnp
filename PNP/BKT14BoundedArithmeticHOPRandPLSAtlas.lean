/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore
import PNP.BKT14T12InjectiveWPHPAndWRAMSeparation
import PNP.BKT14PV1SurjectivePV2Lemma13Core
import PNP.BKT14PV1SurjectivePV2StudentTeacherSep
import PNP.RandomResolutionCore
import PNP.PudlakThapenRandResLowerBounds
import PNP.RelativizedAPC1VsAPC2Separation
import PNP.S12FreeCutElimination
import PNP.APC1ApproxCountingCore
import PNP.AT25HittingSetsDWPHPEquivAndAPEPPAtlas
import PNP.UniformRefutersUnconditionalIS12Atlas
import PNP.T12PLSCore

/-!
# Buss–Kołodziejczyk–Thapen (§5 & Master Atlas): Random `PLS`, Random Narrow Resolution, & Bit-Graph `iWPHP`

This zero-direct-Mathlib synthesis module completes the formalization of Samuel R. Buss, Leszek
Aleksander Kołodziejczyk, and Neil Thapen, *Fragments of Approximate Counting*, *The Journal of
Symbolic Logic*, Vol. 79, Issue 2, pp. 496–525 (2014), `doi:10.1017/jsl.2013.37`, and unifies all
five modules with the live bounded-arithmetic, random-resolution, and four-barrier infrastructure:

1. **Section 1 (§5.1 Random `PLS` — `Lemma 16`, `Lemma 17`, `Corollary 18`):**
   - `bkt14_lem16_swphp_amplification`: constructive iterated `sWPHP` amplification lifting any
     surjection `[a] ↠ [a²]` (`a ≥ 2`) to `[p⁴] ↠ [r · p⁴]` (`t := p⁴`).
   - `bkt14_lem16_t12_swphp_reduction`: `T¹₂(α)` `Σ₁ᵇ(α)` disjunction witnessing form
     `v < r · t → (∃ u < t, g(c, u) = v) ∨ ∃ x < q, θ(c, x)`.
   - `bkt14_lem17_parametrized_pls_family`: wires `t12Alpha_general_sigma1b_witnessing_relPLS`
     directly to produce a clocked parametrized `RelPV1PLSInstance 2` witnessing `∃ x < q, θ(c, x)`
     for all but at most `t(c)` choices of `v < r(c) · t(c)`.
   - `bkt14_cor18_random_pls_averaging` & `bkt14_cor18_iwphp_nonuniform_contrast`: exact
     double-counting `(1 - 1 / r)` averaging over any finite oracle distribution `R_c`, paired with
     the p. 26 contrast against deterministic all-oracle `PLS` witnessing via live
     `bkt14_thm8_pls_refutation`.
2. **Section 2 (§5.2 Narrow Resolution & Random Resolution — `Proposition 19` & `Theorem 20`):**
   - `BoolDT`, `ValueDT`, and `propositionalTrans` implementing the BKT '14 p. 26 decision-tree CNF
     translation `⟨∀ x < q, ¬θ(c, x)⟩` of width `≤ d`.
   - `bkt14_prop19_pls_to_narrow_dagRes`: direct bottom-up `PLS → DAGResProof` compiler by induction
     on cost levels `0, …, B`, outputting a live `PNP.DAGResolutionWidthSize.DAGResProof` of width
     `≤ 5 · d`, paired with `narrow_dagRes_dedup_size_le` (`≤ (2n + 1)^w` clause deduplication).
   - `bkt14_thm20_t12_swphp_to_randRes`: compiles Lemma 16's `r · t` narrow refutations `(B_v, Π_v)`
     directly into a live `PNP.RandomResolutionCore.RandResProof` with `errNum = 1, errDen = r`, and
     applies live `PudlakThapenRandResLowerBounds.randRes_yao_minimax` to obtain a `(1 / r)`-random
     narrow refutation over any finite assignment distribution `R`, plus the p. 28 fixed-assignment
     soundness caveat (`bkt14_randRes_fixed_assignment_trivial`).
3. **Section 3 (BKT '14 pp. 28–29 Bit-Graph `iWPHP^{2c}_c` Treelike Random Resolution Lower Bound):**
   - `bitGraphIWPHPCNF k : CNF ((2 * 2 ^ k) * k)` encoding the bit-graph injective weak pigeonhole
     principle (`C(2c, 2) · c` clauses of width `2k`).
   - Exact integer collision-potential martingale over live `PNP.PigeonholeTreeResolution.TreeResTree`:
     `bkt14_bitgraph_iwphp_treelike_randRes_lb` (`2 ^ (L - 1) ≤ Π.leaves ≤ Π.size` whenever
     `2 · L · (L - 1) < c`), `bkt14_bitgraph_iwphp_pigeon_aligned_lb` (`2 · m · (m - 1) < c` for
     pigeon-budgeted walks), `bkt14_bitgraph_iwphp_superpoly_exp_corollary` (`2 ^ (k · c^{1/4} - 1)`
     for all `k ≥ 18`), and the exact `k = 6, c = 64` boundary verification (`m = 5` vs. `m = 9`).
4. **Section 4 (Live Trunks Bridge, Peano-Free Master Atlas, & Isolated Peano Capstone):**
   - `bkt14_live_trunks_bridge`, `bkt14_peano_free_master_atlas` (integrating all five modules and
     `UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`), and the sole
     Peano-conditional declaration `bkt14_bounded_arith_hop_randpls_grand_capstone`.
-/

set_option autoImplicit false

namespace PNP.BKT14BoundedArithmeticHOPRandPLSAtlas

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.RelativizedBoundedArithmetic
open PNP.RelativizedT12PLSWitnessing
open PNP.BoundedArithmeticCollapseCore
open PNP.ColoredPLSAndT22Core
open PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore
open PNP.BKT14T12InjectiveWPHPAndWRAMSeparation
open PNP.BKT14PV1SurjectivePV2Lemma13Core
open PNP.BKT14PV1SurjectivePV2StudentTeacherSep
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.RandomResolutionCore
open PNP.PudlakThapenRandResLowerBounds

/-! ## Section 1: Random `PLS` (`Lemma 16`, `Lemma 17`, `Corollary 18`, BKT '14 §5.1) -/

/-- Double-counting inequality over two finite lists `U`, `V`: if for every `v ∈ V` at most `K`
elements `u ∈ U` satisfy `R u v = true`, then there exists `u* ∈ U` (when `U ≠ []`) such that the
number of `v ∈ V` with `R u* v = true` satisfies `count * U.length ≤ K * V.length`. -/
theorem bkt14_double_count_exists_min {α β : Type} (U : List α) (V : List β) (R : α → β → Bool)
    (K : Nat) (hU : U ≠ []) (hK : ∀ v ∈ V, (U.filter fun u => R u v).length ≤ K) :
    ∃ uStar ∈ U, (V.filter fun v => R uStar v).length * U.length ≤ K * V.length := by
  have hdc : (U.map fun u => (V.filter fun v => R u v).length).sum =
      (V.map fun v => (U.filter fun u => R u v).length).sum := by
    clear hU hK
    induction U with
    | nil => simp
    | cons u us ih =>
        rw [List.map_cons, List.sum_cons, ih]
        have hstep : ∀ L : List β,
            (L.filter fun v => R u v).length +
              (L.map fun v => (us.filter fun u' => R u' v).length).sum =
            (L.map fun v => ((u :: us).filter fun u' => R u' v).length).sum := by
          intro L; induction L with
          | nil => simp
          | cons v vs ihv =>
              rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
              conv_lhs => rw [List.filter_cons]
              conv_rhs => lhs; rw [List.filter_cons]
              cases R u v with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
              | true => simp only [↓reduceIte, List.length_cons]; omega
        exact hstep V
  have hsum_le : (V.map fun v => (U.filter fun u => R u v).length).sum ≤ K * V.length := by
    have hgen : ∀ L : List β, (∀ v ∈ L, (U.filter fun u => R u v).length ≤ K) →
        (L.map fun v => (U.filter fun u => R u v).length).sum ≤ K * L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons v vs ihv =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := h v List.mem_cons_self
          have h2 := ihv fun w hw => h w (List.mem_cons_of_mem _ hw)
          rw [Nat.mul_succ]; omega
    exact hgen V hK
  have hmin : ∀ (L : List α) (f : α → Nat), L ≠ [] →
      ∃ u ∈ L, f u * L.length ≤ (L.map f).sum := by
    intro L f; induction L with
    | nil => intro h; exact absurd rfl h
    | cons a as iha =>
        intro _
        cases as with
        | nil => exact ⟨a, List.mem_cons_self, by simp⟩
        | cons b bs =>
            obtain ⟨m, hm_mem, hm_le⟩ := iha (List.cons_ne_nil b bs)
            by_cases hcmp : f a ≤ f m
            · refine ⟨a, List.mem_cons_self, ?_⟩
              have h1 : f a * (b :: bs).length ≤ f m * (b :: bs).length :=
                Nat.mul_le_mul_right _ hcmp
              change f a * ((b :: bs).length + 1) ≤ f a + ((b :: bs).map f).sum
              rw [Nat.mul_succ]; omega
            · refine ⟨m, List.mem_cons_of_mem a hm_mem, ?_⟩
              change f m * ((b :: bs).length + 1) ≤ f a + ((b :: bs).map f).sum
              rw [Nat.mul_succ]; omega
  obtain ⟨uStar, huStar, hle⟩ := hmin U (fun u => (V.filter fun v => R u v).length) hU
  exact ⟨uStar, huStar, Nat.le_trans hle (hdc ▸ hsum_le)⟩

/-- Iterated base-`a` surjection amplification (`j` squaring steps): given `f : Nat → Nat` mapping
`[a]` onto `[a²]`, iteratively composes `f` with its quotient and remainder to surject `[a]` onto
`[a ^ (2 ^ j)]`. -/
def swphpIterSurj (a : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, w => w
  | j + 1, w =>
      let y := f w
      let hi := swphpIterSurj a f j (y / a)
      let lo := swphpIterSurj a f j (y % a)
      hi * a ^ (2 ^ j) + lo

/-- **Constructive `sWPHP` Amplification (`bkt14_lem16_swphp_amplification`, BKT '14 Lemma 16):**
1. If `f : [a] ↠ [a²]` (`a ≥ 1`), then for every `j`, `swphpIterSurj a f j : [a] ↠ [a ^ (2 ^ j)]`.
2. Consequently, for any `p ≥ 2`, `r ≥ 1`, and `j` with `r * p ^ 3 ≤ 2 ^ (2 ^ j)`, packing the
   triple `(a, e, w) < p⁴` (`t := p⁴`) via `g` yields a surjection from `[t]` onto `[r * t]`
   whenever some `2 ≤ a < p` and `e < p` witness a surjection `F a e : [a] ↠ [a²]`. -/
theorem bkt14_lem16_swphp_amplification :
    (∀ (a : Nat) (f : Nat → Nat), 1 ≤ a →
      (∀ y < a * a, ∃ w < a, f w = y) →
      ∀ j y, y < a ^ (2 ^ j) → ∃ w < a, swphpIterSurj a f j w = y) ∧
    (∀ (p r j : Nat) (F : Nat → Nat → Nat → Nat),
      2 ≤ p → 1 ≤ r → r * p ^ 3 ≤ 2 ^ (2 ^ j) →
      (∃ a < p, 2 ≤ a ∧ ∃ e < p, ∀ y < a * a, ∃ w < a, F a e w = y) →
      ∃ g : Nat → Nat, ∀ v < r * p ^ 4, ∃ u < p ^ 4, g u = v) := by
  have hiter : ∀ (a : Nat) (f : Nat → Nat), 1 ≤ a →
      (∀ y < a * a, ∃ w < a, f w = y) →
      ∀ j y, y < a ^ (2 ^ j) → ∃ w < a, swphpIterSurj a f j w = y := by
    intro a f ha hsurj j
    induction j with
    | zero =>
        intro y hy
        simp only [Nat.pow_zero, Nat.pow_one] at hy
        exact ⟨y, hy, rfl⟩
    | succ j' ih =>
        intro y hy
        set M := a ^ (2 ^ j')
        have hM_pos : 0 < M := Nat.pow_pos (by omega)
        have hM_sq : a ^ (2 ^ (j' + 1)) = M * M := by
          rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
        rw [hM_sq] at hy
        have hhi_lt : y / M < M := Nat.div_lt_of_lt_mul hy
        have hlo_lt : y % M < M := Nat.mod_lt y hM_pos
        obtain ⟨u₁, hu₁, hfu₁⟩ := ih (y / M) hhi_lt
        obtain ⟨u₂, hu₂, hfu₂⟩ := ih (y % M) hlo_lt
        have hpair_lt : u₁ * a + u₂ < a * a := by
          have h1 : u₁ * a + u₂ < (u₁ + 1) * a := by rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (u₁ + 1) * a ≤ a * a := Nat.mul_le_mul_right a hu₁
          omega
        obtain ⟨w, hw, hfw⟩ := hsurj (u₁ * a + u₂) hpair_lt
        refine ⟨w, hw, ?_⟩
        simp only [swphpIterSurj, hfw]
        have hdiv : (u₁ * a + u₂) / a = u₁ := by
          rw [Nat.mul_comm u₁ a, Nat.mul_add_div (by omega : 0 < a), Nat.div_eq_of_lt hu₂, Nat.add_zero]
        have hmod : (u₁ * a + u₂) % a = u₂ := by
          rw [Nat.mul_comm u₁ a, Nat.mul_add_mod, Nat.mod_eq_of_lt hu₂]
        rw [hdiv, hmod, hfu₁, hfu₂]
        have hdm := Nat.div_add_mod y M
        rw [Nat.mul_comm] at hdm
        exact hdm
  refine ⟨hiter, fun p r j F hp hr hj ⟨a, hap, ha2, e, hep, hsurj⟩ => ?_⟩
  let g : Nat → Nat := fun u =>
    let a' := u / p ^ 3
    let rem1 := u % p ^ 3
    let e' := rem1 / p ^ 2
    let rem2 := rem1 % p ^ 2
    let w' := rem2 / p
    let hi' := rem2 % p
    hi' * (r * p ^ 3) + swphpIterSurj a' (F a' e') j w'
  refine ⟨g, fun v hv => ?_⟩
  have hrp3_pos : 0 < r * p ^ 3 := Nat.mul_pos hr (Nat.pow_pos (by omega))
  set hi := v / (r * p ^ 3)
  set lo := v % (r * p ^ 3)
  have hhi_lt : hi < p := by
    have hmul : r * p ^ 4 = (r * p ^ 3) * p := by
      have hp4 : p ^ 4 = p ^ 3 * p := Nat.pow_succ p 3
      rw [hp4, ← Nat.mul_assoc]
    rw [hmul] at hv
    exact Nat.div_lt_of_lt_mul hv
  have hlo_lt : lo < a ^ (2 ^ j) := by
    have h1 : lo < r * p ^ 3 := Nat.mod_lt v hrp3_pos
    have h2 : 2 ^ (2 ^ j) ≤ a ^ (2 ^ j) := Nat.pow_le_pow_left ha2 _
    omega
  obtain ⟨w, hw, hfw⟩ := hiter a (F a e) (by omega) hsurj j lo hlo_lt
  have hw_p : w < p := Nat.lt_trans hw hap
  let u := a * p ^ 3 + (e * p ^ 2 + (w * p + hi))
  have hp_pos : 0 < p := by omega
  have hp2_pos : 0 < p ^ 2 := Nat.pow_pos hp_pos
  have hp3_pos : 0 < p ^ 3 := Nat.pow_pos hp_pos
  have hwhi_lt : w * p + hi < p ^ 2 := by
    have h1 : w * p + hi < (w + 1) * p := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (w + 1) * p ≤ p * p := Nat.mul_le_mul_right p hw_p
    have hp2 : p ^ 2 = p * p := by simp [Nat.pow_succ]
    omega
  have hewhi_lt : e * p ^ 2 + (w * p + hi) < p ^ 3 := by
    have h1 : e * p ^ 2 + (w * p + hi) < (e + 1) * p ^ 2 := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (e + 1) * p ^ 2 ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hep
    have hp3 : p ^ 3 = p * p ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hu_lt : u < p ^ 4 := by
    have h1 : u < (a + 1) * p ^ 3 := by dsimp only [u]; rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (a + 1) * p ^ 3 ≤ p * p ^ 3 := Nat.mul_le_mul_right _ hap
    have hp4 : p ^ 4 = p * p ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  refine ⟨u, hu_lt, ?_⟩
  have hda : u / p ^ 3 = a := by
    dsimp only [u]
    rw [Nat.mul_comm a (p ^ 3), Nat.mul_add_div hp3_pos, Nat.div_eq_of_lt hewhi_lt, Nat.add_zero]
  have hma : u % p ^ 3 = e * p ^ 2 + (w * p + hi) := by
    dsimp only [u]
    rw [Nat.mul_comm a (p ^ 3), Nat.mul_add_mod, Nat.mod_eq_of_lt hewhi_lt]
  have hde : (e * p ^ 2 + (w * p + hi)) / p ^ 2 = e := by
    rw [Nat.mul_comm e (p ^ 2), Nat.mul_add_div hp2_pos, Nat.div_eq_of_lt hwhi_lt, Nat.add_zero]
  have hme : (e * p ^ 2 + (w * p + hi)) % p ^ 2 = w * p + hi := by
    rw [Nat.mul_comm e (p ^ 2), Nat.mul_add_mod, Nat.mod_eq_of_lt hwhi_lt]
  have hdw : (w * p + hi) / p = w := by
    rw [Nat.mul_comm w p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hhi_lt, Nat.add_zero]
  have hmw : (w * p + hi) % p = hi := by
    rw [Nat.mul_comm w p, Nat.mul_add_mod, Nat.mod_eq_of_lt hhi_lt]
  dsimp only [g]
  rw [hda, hma, hde, hme, hdw, hmw, hfw]
  have hdm := Nat.div_add_mod v (r * p ^ 3)
  rw [Nat.mul_comm] at hdm
  exact hdm

/-- Syntactic `Σ₁ᵇ(α)` disjunction formula of BKT '14 Lemma 16 over context `(v, c)`:
`v < r(c) * t(c) → (∃ u ≤ t(c) - 1, g(c, u) = v) ∨ (∃ x ≤ q(c), θ(c, x))`. -/
def bkt14Lem16DisjForm (tTerm rTerm qTerm : RelPV1Term 1) (g : RelPV1Func 2)
    (θ : RelBussForm 2) : RelBussForm 2 :=
  let vT : RelPV1Term 2 := .var 0
  let cT : RelPV1Term 2 := .var 1
  let tT : RelPV1Term 2 := tTerm.subst (fun _ => cT)
  let rT : RelPV1Term 2 := rTerm.subst (fun _ => cT)
  let qT : RelPV1Term 2 := qTerm.subst (fun _ => cT)
  let rtT : RelPV1Term 2 := .app (relMulFn (.proj 0) (.proj 1)) (relVec2 rT tT)
  let gHit : RelBussForm 2 :=
    .exB tT (.conj (relLtForm (.var 0) (tT.subst fun i => .var i.succ))
      (.eq (.app g (relVec2 (.var 2) (.var 0))) (.var 1)))
  let thetaEx : RelBussForm 2 :=
    .exB qT (.conj (relLtForm (.var 0) (qT.subst fun i => .var i.succ))
      (θ.subst (relVec2 (.var 2) (.var 0))))
  .disj (.le rtT vT) (.disj gHit thetaEx)

/-- `bkt14Lem16DisjForm` is syntactically `Σ₁ᵇ(α)` whenever `θ` is `Σ₀ᵇ(α)`. -/
theorem bkt14Lem16DisjForm_isRelSigma1b (tTerm rTerm qTerm : RelPV1Term 1) (g : RelPV1Func 2)
    (θ : RelBussForm 2) (hθ : IsRelSigma0b θ = true) :
    IsRelSigma1b (bkt14Lem16DisjForm tTerm rTerm qTerm g θ) = true := by
  have hsub : IsRelSigma0b (θ.subst (relVec2 (.var 2 : RelPV1Term 3) (.var 0 : RelPV1Term 3))) = true :=
    (isRelSigma0b_subst _ θ).trans hθ
  have h1 : IsRelSigma1b (θ.subst (relVec2 (.var 2 : RelPV1Term 3) (.var 0 : RelPV1Term 3))) = true :=
    isRelSigma1b_of_isRelSigma0b hsub
  simp only [bkt14Lem16DisjForm, relLtForm, IsRelSigma1b, h1, Bool.and_self]

/-- **Lemma 16 (`bkt14_lem16_t12_swphp_reduction`, BKT '14 §5):**
Any syntactic `T¹₂(α)` proof of `bkt14Lem16DisjForm tTerm rTerm qTerm g θ` implies that for every
oracle `α` and `c`, at most `t(c)` values `v < r(c) * t(c)` fall into the image of `g(c, ·)` on
`[t(c)]`; for every other `v < r(c) * t(c)`, `∃ x < q(c), θ(c, x)` holds. -/
theorem bkt14_lem16_t12_swphp_reduction (tTerm rTerm qTerm : RelPV1Term 1) (g : RelPV1Func 2)
    (θ : RelBussForm 2) (hθ : IsRelSigma0b θ = true)
    (π : T12AlphaProof 2 [] [bkt14Lem16DisjForm tTerm rTerm qTerm g θ])
    (α : Oracle) (c : Nat) :
    let t := evalRelTerm α (fun _ => c) tTerm
    let r := evalRelTerm α (fun _ => c) rTerm
    let q := evalRelTerm α (fun _ => c) qTerm
    ((List.range (r * t)).filter fun v =>
      decide (∃ u < t, evalRelPV1 α g (relVec2 c u) = v)).length ≤ t ∧
    (∀ v < r * t, (∀ u < t, evalRelPV1 α g (relVec2 c u) ≠ v) →
      ∃ x < q, RelSat α (relVec2 c x) θ) := by
  dsimp only
  set t := evalRelTerm α (fun _ => c) tTerm
  set r := evalRelTerm α (fun _ => c) rTerm
  set q := evalRelTerm α (fun _ => c) qTerm
  constructor
  · classical
    let hits := (List.range (r * t)).filter fun v =>
      decide (∃ u < t, evalRelPV1 α g (relVec2 c u) = v)
    let img := (List.range t).map fun u => evalRelPV1 α g (relVec2 c u)
    have hsub : hits.Subperm img := by
      apply List.Nodup.subperm (List.nodup_range.filter _)
      intro v hv
      obtain ⟨u, hu, hgu⟩ := of_decide_eq_true (List.mem_filter.mp hv).2
      exact List.mem_map.mpr ⟨u, List.mem_range.mpr hu, hgu⟩
    have hle := hsub.length_le
    simp only [img, List.length_map, List.length_range] at hle
    exact hle
  · intro v hv hno
    let ⟨P, hP⟩ := t12Alpha_general_sigma1b_witnessing_relPLS
      (bkt14Lem16DisjForm tTerm rTerm qTerm g θ)
      (bkt14Lem16DisjForm_isRelSigma1b tTerm rTerm qTerm g θ hθ) π
    obtain ⟨s, hopt⟩ := relPls_has_local_opt P α (relVec2 v c)
    have hsat := (hP α (relVec2 v c) s hopt).2
    have htv : evalRelTerm α (relVec2 v c) (tTerm.subst fun _ => .var 1) = t := by
      rw [evalRelTerm_subst]; congr 1
    have hrv : evalRelTerm α (relVec2 v c) (rTerm.subst fun _ => .var 1) = r := by
      rw [evalRelTerm_subst]; congr 1
    have hqv : evalRelTerm α (relVec2 v c) (qTerm.subst fun _ => .var 1) = q := by
      rw [evalRelTerm_subst]; congr 1
    have hrt : evalRelTerm α (relVec2 v c)
        (.app (relMulFn (.proj 0) (.proj 1))
          (relVec2 (rTerm.subst fun _ => .var 1) (tTerm.subst fun _ => .var 1))) = r * t := by
      simp only [evalRelTerm, evalRelPV1_relMulFn, evalRelPV1_proj, relVec2_0, relVec2_1, hrv, htv]
    dsimp only [bkt14Lem16DisjForm] at hsat
    simp only [RelSat] at hsat
    rw [hrt] at hsat
    rcases hsat with hge | (⟨u, _, hult, hgu⟩ | ⟨x, _, hxlt, hxsat⟩)
    · simp only [evalRelTerm, relVec2_0] at hge; omega
    · exfalso
      have htv' : evalRelTerm α (consEnv u (relVec2 v c))
          ((tTerm.subst fun _ => .var 1).subst fun i => .var i.succ) = t := by
        rw [evalRelTerm_subst, evalRelTerm_subst]; congr 1
      have hult' : u + 1 ≤ t := by
        simp only [relLtForm, RelSat, evalRelTerm_succ, evalRelTerm, consEnv_zero] at hult
        rw [htv'] at hult; exact hult
      simp only [evalRelTerm] at hgu
      have hvec : (fun j : Fin 2 =>
          evalRelTerm α (consEnv u (relVec2 v c)) (relVec2 (.var 2) (.var 0) j)) = relVec2 c u := by
        funext j; fin_cases j <;> rfl
      rw [hvec] at hgu
      exact hno u (by omega) hgu
    · have hqv' : evalRelTerm α (consEnv x (relVec2 v c))
          ((qTerm.subst fun _ => .var 1).subst fun i => .var i.succ) = q := by
        rw [evalRelTerm_subst, evalRelTerm_subst]; congr 1
      have hxlt' : x + 1 ≤ q := by
        simp only [relLtForm, RelSat, evalRelTerm_succ, evalRelTerm, consEnv_zero] at hxlt
        rw [hqv'] at hxlt; exact hxlt
      have hsub := (relSat_subst α (relVec2 (.var 2 : RelPV1Term 3) (.var 0 : RelPV1Term 3))
        (consEnv x (relVec2 v c)) θ).mp hxsat
      have hvec : (fun j : Fin 2 =>
          evalRelTerm α (consEnv x (relVec2 v c)) (relVec2 (.var 2) (.var 0) j)) = relVec2 c x := by
        funext j; fin_cases j <;> rfl
      rw [hvec] at hsub
      exact ⟨x, by omega, hsub⟩

/-- **Lemma 17 (`bkt14_lem17_parametrized_pls_family`, BKT '14 §5.1):**
Given any `T¹₂(α)` proof `π` of `bkt14Lem16DisjForm tTerm rTerm qTerm g θ`, extracts a single
clocked parametrized `RelPV1PLSInstance 2` `P` (over `(v, c)`) and explicit projection
`F(w) = fstNat (sndNat (sndNat w))` such that for every oracle `α` and `c`, for ALL BUT AT MOST
`t(c)` choices of `v < r(c) * t(c)`, every local optimum `s` of `P` at `(α, v, c)` witnesses
`x := F(P.evalProj α (relVec2 v c) s) < q(c)` satisfying `RelSat α (relVec2 c x) θ`! -/
theorem bkt14_lem17_parametrized_pls_family (tTerm rTerm qTerm : RelPV1Term 1) (g : RelPV1Func 2)
    (θ : RelBussForm 2) (hθ : IsRelSigma0b θ = true)
    (π : T12AlphaProof 2 [] [bkt14Lem16DisjForm tTerm rTerm qTerm g θ]) :
    ∃ (P : RelPV1PLSInstance 2),
      ∀ (α : Oracle) (c : Nat),
        let t := evalRelTerm α (fun _ => c) tTerm
        let r := evalRelTerm α (fun _ => c) rTerm
        let q := evalRelTerm α (fun _ => c) qTerm
        ∃ bad : List Nat,
          bad.length ≤ t ∧
          ∀ v < r * t, v ∉ bad →
            ∀ s, P.IsLocalOpt α (relVec2 v c) s →
              let x := fstNat (sndNat (sndNat (P.evalProj α (relVec2 v c) s)))
              x < q ∧ RelSat α (relVec2 c x) θ := by
  let ⟨P, hP⟩ := t12Alpha_general_sigma1b_witnessing_relPLS
    (bkt14Lem16DisjForm tTerm rTerm qTerm g θ)
    (bkt14Lem16DisjForm_isRelSigma1b tTerm rTerm qTerm g θ hθ) π
  refine ⟨P, fun α c => ?_⟩
  dsimp only
  set t := evalRelTerm α (fun _ => c) tTerm
  set r := evalRelTerm α (fun _ => c) rTerm
  set q := evalRelTerm α (fun _ => c) qTerm
  let bad := (List.range t).map fun u => evalRelPV1 α g (relVec2 c u)
  refine ⟨bad, by simp [bad], fun v hv hnbad s hopt => ?_⟩
  have hno : ∀ u < t, evalRelPV1 α g (relVec2 c u) ≠ v := fun u hu heq =>
    hnbad (List.mem_map.mpr ⟨u, List.mem_range.mpr hu, heq⟩)
  have hwit := (hP α (relVec2 v c) s hopt).1
  set w := P.evalProj α (relVec2 v c) s
  have htv : evalRelTerm α (relVec2 v c) (tTerm.subst fun _ => .var 1) = t := by
    rw [evalRelTerm_subst]; congr 1
  have hrv : evalRelTerm α (relVec2 v c) (rTerm.subst fun _ => .var 1) = r := by
    rw [evalRelTerm_subst]; congr 1
  have hqv : evalRelTerm α (relVec2 v c) (qTerm.subst fun _ => .var 1) = q := by
    rw [evalRelTerm_subst]; congr 1
  have hrt : evalRelTerm α (relVec2 v c)
      (.app (relMulFn (.proj 0) (.proj 1))
        (relVec2 (rTerm.subst fun _ => .var 1) (tTerm.subst fun _ => .var 1))) = r * t := by
    simp only [evalRelTerm, evalRelPV1_relMulFn, evalRelPV1_proj, relVec2_0, relVec2_1, hrv, htv]
  have hsub0 : IsRelSigma0b (θ.subst (relVec2 (.var 2 : RelPV1Term 3) (.var 0 : RelPV1Term 3))) = true :=
    (isRelSigma0b_subst _ θ).trans hθ
  dsimp only [bkt14Lem16DisjForm] at hwit
  simp only [RelWitnessSat, IsRelSigma0b, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hwit
  rcases hwit with hge | (hg | hth)
  · simp only [RelSat] at hge
    rw [hrt] at hge
    simp only [evalRelTerm, relVec2_0] at hge; omega
  · exfalso
    obtain ⟨_, hconj⟩ := hg
    simp only [IsRelSigma0b, relLtForm, Bool.and_self, ↓reduceIte,
      RelSat, evalRelTerm_succ, evalRelTerm, consEnv_zero] at hconj
    have htv' : evalRelTerm α (consEnv (fstNat (fstNat (sndNat w))) (relVec2 v c))
        ((tTerm.subst fun _ => .var 1).subst fun i => .var i.succ) = t := by
      rw [evalRelTerm_subst, evalRelTerm_subst]; congr 1
    have hvec : (fun j : Fin 2 =>
        evalRelTerm α (consEnv (fstNat (fstNat (sndNat w))) (relVec2 v c))
          (relVec2 (.var 2) (.var 0) j)) = relVec2 c (fstNat (fstNat (sndNat w))) := by
      funext j; fin_cases j <;> rfl
    rw [htv'] at hconj
    rw [hvec] at hconj
    exact hno (fstNat (fstNat (sndNat w))) (by omega) hconj.2
  · obtain ⟨_, hconj⟩ := hth
    simp only [IsRelSigma0b, relLtForm, hsub0, Bool.and_self, ↓reduceIte,
      RelSat, evalRelTerm_succ, evalRelTerm, consEnv_zero] at hconj
    have hqv' : evalRelTerm α (consEnv (fstNat (sndNat (sndNat w))) (relVec2 v c))
        ((qTerm.subst fun _ => .var 1).subst fun i => .var i.succ) = q := by
      rw [evalRelTerm_subst, evalRelTerm_subst]; congr 1
    rw [hqv'] at hconj
    have hsub := (relSat_subst α (relVec2 (.var 2 : RelPV1Term 3) (.var 0 : RelPV1Term 3))
      (consEnv (fstNat (sndNat (sndNat w))) (relVec2 v c)) θ).mp hconj.2
    have hvec : (fun j : Fin 2 =>
        evalRelTerm α (consEnv (fstNat (sndNat (sndNat w))) (relVec2 v c))
          (relVec2 (.var 2) (.var 0) j)) = relVec2 c (fstNat (sndNat (sndNat w))) := by
      funext j; fin_cases j <;> rfl
    rw [hvec] at hsub
    exact ⟨by omega, hsub⟩

/-- **Corollary 18 (`bkt14_cor18_random_pls_averaging`, BKT '14 §5.1):**
For ANY `T¹₂(α)` proof `π` of `bkt14Lem16DisjForm tTerm rTerm qTerm g θ` with oracle-free terms
`tTerm, rTerm` (`1 ≤ t(c)`, `1 ≤ r(c)`) and ANY finite oracle distribution `R_c : List Oracle`,
there exists a fixed parameter `v* < r(c) * t(c)` such that the specialized `PLS` instance
`P(·, v*, c)` witnesses `∃ x < q(c), θ(c, x)` on at least a `(1 - 1 / r(c))` fraction of `R_c`! -/
theorem bkt14_cor18_random_pls_averaging (tTerm rTerm qTerm : RelPV1Term 1) (g : RelPV1Func 2)
    (θ : RelBussForm 2) (hθ : IsRelSigma0b θ = true)
    (π : T12AlphaProof 2 [] [bkt14Lem16DisjForm tTerm rTerm qTerm g θ])
    (ht_pure : ∀ α β c, evalRelTerm α (fun _ => c) tTerm = evalRelTerm β (fun _ => c) tTerm)
    (hr_pure : ∀ α β c, evalRelTerm α (fun _ => c) rTerm = evalRelTerm β (fun _ => c) rTerm)
    (c : Nat) (R_c : List Oracle)
    (ht_pos : 1 ≤ evalRelTerm (fun _ => 0) (fun _ => c) tTerm)
    (hr_pos : 1 ≤ evalRelTerm (fun _ => 0) (fun _ => c) rTerm) :
    let t := evalRelTerm (fun _ => 0) (fun _ => c) tTerm
    let r := evalRelTerm (fun _ => 0) (fun _ => c) rTerm
    ∃ (P : RelPV1PLSInstance 2) (vStar : Nat),
      vStar < r * t ∧
      (r - 1) * R_c.length ≤
        (R_c.filter fun α =>
          @decide (∀ s, P.IsLocalOpt α (relVec2 vStar c) s →
            let x := fstNat (sndNat (sndNat (P.evalProj α (relVec2 vStar c) s)))
            x < evalRelTerm α (fun _ => c) qTerm ∧ RelSat α (relVec2 c x) θ)
            (Classical.propDecidable _)).length * r := by
  classical
  obtain ⟨P, hP⟩ := bkt14_lem17_parametrized_pls_family tTerm rTerm qTerm g θ hθ π
  set t := evalRelTerm (fun _ => 0) (fun _ => c) tTerm
  set r := evalRelTerm (fun _ => 0) (fun _ => c) rTerm
  let fails (v : Nat) (α : Oracle) : Bool :=
    !@decide (∀ s, P.IsLocalOpt α (relVec2 v c) s →
      let x := fstNat (sndNat (sndNat (P.evalProj α (relVec2 v c) s)))
      x < evalRelTerm α (fun _ => c) qTerm ∧ RelSat α (relVec2 c x) θ)
      (Classical.propDecidable _)
  have hrt_pos : 0 < r * t := Nat.mul_pos hr_pos ht_pos
  have hU_ne : List.range (r * t) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hK : ∀ α ∈ R_c, ((List.range (r * t)).filter fun v => fails v α).length ≤ t := by
    intro α _
    obtain ⟨bad, hbad_len, hbad_spec⟩ := hP α c
    rw [ht_pure α (fun _ => 0) c] at hbad_len
    rw [ht_pure α (fun _ => 0) c, hr_pure α (fun _ => 0) c] at hbad_spec
    have hsub : ((List.range (r * t)).filter fun v => fails v α).Subperm bad := by
      apply List.Nodup.subperm (List.nodup_range.filter _)
      intro v hv
      have hv_lt : v < r * t := List.mem_range.mp (List.mem_filter.mp hv).1
      have hfail : fails v α = true := (List.mem_filter.mp hv).2
      by_contra hnbad
      have hgood := hbad_spec v hv_lt hnbad
      simp only [fails, decide_eq_true hgood, Bool.not_true] at hfail
      cases hfail
    exact Nat.le_trans hsub.length_le hbad_len
  obtain ⟨vStar, hvStar_mem, hle⟩ := bkt14_double_count_exists_min (List.range (r * t)) R_c fails t hU_ne hK
  have hvStar_lt : vStar < r * t := List.mem_range.mp hvStar_mem
  rw [List.length_range] at hle
  have hfail_r : (R_c.filter fun α => fails vStar α).length * r ≤ R_c.length := by
    have h1 : (R_c.filter fun α => fails vStar α).length * r * t ≤ R_c.length * t := by
      have hcomm1 : (R_c.filter fun α => fails vStar α).length * r * t =
          (R_c.filter fun α => fails vStar α).length * (r * t) := Nat.mul_assoc _ _ _
      have hcomm2 : t * R_c.length = R_c.length * t := Nat.mul_comm _ _
      rw [hcomm1, ← hcomm2]; exact hle
    exact Nat.le_of_mul_le_mul_right h1 ht_pos
  have hpart := list_weight_filter_compl (fun _ => 1) R_c (fun α => !fails vStar α)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one] at hpart
  have hcompl_eq : (R_c.filter fun α => ! !fails vStar α) = R_c.filter fun α => fails vStar α := by
    apply List.filter_congr; intro α _; simp
  rw [hcompl_eq] at hpart
  have hgood_eq : (R_c.filter fun α => !fails vStar α) =
      R_c.filter fun α =>
        @decide (∀ s, P.IsLocalOpt α (relVec2 vStar c) s →
          let x := fstNat (sndNat (sndNat (P.evalProj α (relVec2 vStar c) s)))
          x < evalRelTerm α (fun _ => c) qTerm ∧ RelSat α (relVec2 c x) θ)
          (Classical.propDecidable _) := by
    apply List.filter_congr; intro α _; simp [fails]
  rw [hgood_eq] at hpart
  refine ⟨P, vStar, hvStar_lt, ?_⟩
  have hmul : (R_c.filter fun α => !fails vStar α).length * r +
      (R_c.filter fun α => fails vStar α).length * r = R_c.length * r := by
    rw [← Nat.add_mul, hgood_eq, hpart]
  rw [hgood_eq] at hmul
  have hrm1 : (r - 1) * R_c.length + R_c.length = R_c.length * r := by
    have : (r - 1) + 1 = r := by omega
    calc (r - 1) * R_c.length + R_c.length
        = (r - 1) * R_c.length + 1 * R_c.length := by rw [Nat.one_mul]
      _ = ((r - 1) + 1) * R_c.length := by rw [← Nat.add_mul]
      _ = r * R_c.length := by rw [this]
      _ = R_c.length * r := Nat.mul_comm _ _
  omega

/-- **All-Oracle `PLS` Impossibility Contrast (`bkt14_cor18_iwphp_nonuniform_contrast`, BKT '14 p. 26):**
Contrasts Corollary 18's `(1 - 1/r)`-random `PLS` witnessing against deterministic all-oracle `PLS`
witnessing: no single clocked `RelPV1PLSInstance 1` witnesses `iWPHP(PV₁) ∨ HOP` for every oracle
(directly citing `bkt14_thm8_pls_refutation`), because fixing `ℓ` polynomial-in-`|c|` oracle bits
only forces an oracle fraction `2^{-ℓ}`, which may lie below `1 / r`. -/
theorem bkt14_cor18_iwphp_nonuniform_contrast (P : RelPV1PLSInstance 1) (f : RelPV1Func 2)
    (hf_two : UsesTwoOracleOnly f) (tPoly : PolyBound) :
    ∃ (c : Nat) (O : FourOracle) (s : Nat),
      1 ≤ c ∧ P.IsLocalOpt (encodeFourOracle O) (fun _ => c) s ∧
      ¬ IsHOPWitness c O.leq O.pred (sndNat (P.evalProj (encodeFourOracle O) (fun _ => c) s)) := by
  obtain ⟨c, O, s, hc1, hopt, _, hno⟩ := bkt14_thm8_pls_refutation P f hf_two tPoly
  exact ⟨c, O, s, hc1, hopt, hno⟩

/-! ## Section 2: Decision-Tree Translation, `Proposition 19`, & `Theorem 20` (BKT '14 §5.2) -/

/-- Value-returning Boolean decision tree over `n` propositional variables with leaf values in `α`. -/
inductive ValueDT (n : Nat) (α : Type) where
  -- Leaf returning value `val`.
  | leaf (val : α)
  -- Internal node querying propositional variable `v` (`tFalse` when `a v = false`, `tTrue` when `a v = true`).
  | branch (v : Fin n) (tFalse tTrue : ValueDT n α)

/-- Boolean decision tree (`ValueDT n Bool`). -/
abbrev BoolDT (n : Nat) := ValueDT n Bool

/-- Evaluate a `ValueDT` on truth assignment `a : Assignment n`. -/
def ValueDT.eval {n : Nat} {α : Type} : ValueDT n α → Assignment n → α
  | .leaf val, _ => val
  | .branch v tF tT, a => if a v then tT.eval a else tF.eval a

/-- Maximum root-to-leaf query depth of a `ValueDT`. -/
def ValueDT.depth {n : Nat} {α : Type} : ValueDT n α → Nat
  | .leaf _ => 0
  | .branch _ tF tT => 1 + max tF.depth tT.depth

/-- Propositional CNF translation `⟨¬T⟩` of a `BoolDT` (BKT '14 p. 26): collects the falsifying
clause `¬C_b` (`⟨v, true⟩` on `tFalse`, `⟨v, false⟩` on `tTrue`) of every accepting branch `b`. -/
def BoolDT.transCNFAcc {n : Nat} : Clause n → BoolDT n → CNF n
  | acc, .leaf true => [acc]
  | _, .leaf false => []
  | acc, .branch v tF tT =>
      BoolDT.transCNFAcc (⟨v, true⟩ :: acc) tF ++ BoolDT.transCNFAcc (⟨v, false⟩ :: acc) tT

/-- Top-level propositional translation `⟨¬T⟩` starting from empty branch `[]`. -/
def BoolDT.transCNF {n : Nat} (T : BoolDT n) : CNF n :=
  T.transCNFAcc []

/-- Propositional translation `⟨∀ x < q, ¬θ(c, x)⟩` of a list of decision trees `Ts`. -/
def propositionalTrans {n : Nat} (Ts : List (BoolDT n)) : CNF n :=
  Ts.flatMap BoolDT.transCNF

private theorem boolDT_transCNFAcc_len {n : Nat} :
    ∀ (acc : Clause n) (T : BoolDT n) (c : Clause n),
      c ∈ T.transCNFAcc acc → c.length ≤ acc.length + T.depth
  | acc, .leaf true, c, hc => by
      simp only [BoolDT.transCNFAcc, List.mem_singleton] at hc
      subst hc; simp [ValueDT.depth]
  | _, .leaf false, _, hc => by simp [BoolDT.transCNFAcc] at hc
  | acc, .branch v tF tT, c, hc => by
      simp only [BoolDT.transCNFAcc, List.mem_append] at hc
      rcases hc with hF | hT
      · have h1 := boolDT_transCNFAcc_len (⟨v, true⟩ :: acc) tF c hF
        simp only [List.length_cons, ValueDT.depth] at h1 ⊢; omega
      · have h1 := boolDT_transCNFAcc_len (⟨v, false⟩ :: acc) tT c hT
        simp only [List.length_cons, ValueDT.depth] at h1 ⊢; omega

/-- Helper: the deduplicated width of a clause never exceeds its literal-list length. -/
private theorem clauseWidth_le_length {n : Nat} : ∀ (c : Clause n), clauseWidth c ≤ c.length
  | [] => Nat.le_refl 0
  | l :: ls => by
      dsimp only [clauseWidth, dedupLits]
      have h := clauseWidth_le_length ls
      simp only [clauseWidth] at h
      cases memBool l ls <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- Every clause in `T.transCNF` has width at most `T.depth`. -/
theorem boolDT_transCNF_width_le {n : Nat} (T : BoolDT n) :
    cnfWidth T.transCNF ≤ T.depth := by
  apply cnfWidth_le_of_all
  intro c hc
  have hlen := boolDT_transCNFAcc_len [] T c hc
  simp only [List.length_nil, Nat.zero_add] at hlen
  exact Nat.le_trans (clauseWidth_le_length c) hlen

/-- Exact semantic equivalence of `BoolDT.transCNFAcc`: `CNF.eval (T.transCNFAcc acc) a = true` iff
either `Clause.eval acc a = true` or `T.eval a = false`. -/
private theorem boolDT_transCNFAcc_eval {n : Nat} (a : Assignment n) :
    ∀ (acc : Clause n) (T : BoolDT n),
      CNF.eval (T.transCNFAcc acc) a = (Clause.eval acc a || !T.eval a)
  | acc, .leaf true => by
      simp [BoolDT.transCNFAcc, CNF.eval, ValueDT.eval]
  | acc, .leaf false => by
      simp [BoolDT.transCNFAcc, CNF.eval, ValueDT.eval]
  | acc, .branch v tF tT => by
      simp only [BoolDT.transCNFAcc, cnf_eval_append, boolDT_transCNFAcc_eval a,
        Clause.eval_cons, Lit.eval, ValueDT.eval]
      cases hav : a v <;> cases Clause.eval acc a <;> cases tF.eval a <;> cases tT.eval a <;> rfl

/-- Exact semantic equivalence of `T.transCNF`: `CNF.eval T.transCNF a = true ↔ T.eval a = false`. -/
theorem boolDT_transCNF_eval_iff {n : Nat} (T : BoolDT n) (a : Assignment n) :
    CNF.eval T.transCNF a = true ↔ T.eval a = false := by
  rw [BoolDT.transCNF, boolDT_transCNFAcc_eval]
  simp only [Clause.eval_nil, Bool.false_or, Bool.not_eq_true']

/-- Exact semantic equivalence of `propositionalTrans Ts`: satisfied by `a` iff every `T ∈ Ts`
rejects `a` (`T.eval a = false`), with width at most `d` whenever every `T ∈ Ts` has depth `≤ d`. -/
theorem propositionalTrans_spec {n d : Nat} (Ts : List (BoolDT n))
    (hd : ∀ T ∈ Ts, T.depth ≤ d) :
    cnfWidth (propositionalTrans Ts) ≤ d ∧
    ∀ a : Assignment n, CNF.eval (propositionalTrans Ts) a = true ↔ ∀ T ∈ Ts, T.eval a = false := by
  constructor
  · apply cnfWidth_le_of_all
    intro c hc
    rcases List.mem_flatMap.mp hc with ⟨T, hT, hcT⟩
    exact Nat.le_trans (clauseWidth_le_cnfWidth hcT)
      (Nat.le_trans (boolDT_transCNF_width_le T) (hd T hT))
  · intro a
    rw [CNF.eval_eq_true_iff]
    constructor
    · intro hall T hT
      apply (boolDT_transCNF_eval_iff T a).mp
      rw [CNF.eval_eq_true_iff]
      intro c hc
      exact hall c (List.mem_flatMap.mpr ⟨T, hT, hc⟩)
    · intro hrej c hc
      rcases List.mem_flatMap.mp hc with ⟨T, hT, hcT⟩
      have hT_ok := (boolDT_transCNF_eval_iff T a).mpr (hrej T hT)
      exact (CNF.eval_eq_true_iff T.transCNF a).mp hT_ok c hcT

/-- Accumulator of valid `DAGResStep`s deriving clauses from `cnf` with uniform width bound `W`. -/
structure DAGResAcc {n : Nat} (cnf : CNF n) (W : Nat) where
  -- Sequence of valid DAG resolution steps accumulated so far.
  steps : List (DAGResStep n)
  -- Validity of all accumulated steps.
  valid : dagStepsValid cnf [] steps = true
  -- Every derived clause has width at most `W`.
  width_le : ∀ s ∈ steps, clauseWidth s.clause ≤ W

/-- Derived clauses stored in a `DAGResAcc`. -/
def DAGResAcc.clauses {n W : Nat} {cnf : CNF n} (acc : DAGResAcc cnf W) : List (Clause n) :=
  acc.steps.map DAGResStep.clause

private theorem dagStepsValid_append {n : Nat} (cnf : CNF n) :
    ∀ (prev : List (Clause n)) (s₁ s₂ : List (DAGResStep n)),
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂)
  | prev, [], s₂ => by simp [dagStepsValid]
  | prev, s :: ss, s₂ => by
      simp only [List.cons_append, dagStepsValid, List.map_cons, dagStepsValid_append, Bool.and_assoc]
      congr 2; simp [List.append_assoc]

/-- Append one valid step `s` of width `≤ W` to a `DAGResAcc`, returning the extended accumulator
and the index `idx = acc.steps.length` where `s.clause` now lives. -/
def DAGResAcc.push {n W : Nat} {cnf : CNF n} (acc : DAGResAcc cnf W) (s : DAGResStep n)
    (hs : s.isValid cnf acc.clauses = true) (hw : clauseWidth s.clause ≤ W) :
    DAGResAcc cnf W where
  steps := acc.steps ++ [s]
  valid := by
    rw [dagStepsValid_append, acc.valid, Bool.true_and, List.nil_append]
    simp only [dagStepsValid, DAGResAcc.clauses] at hs ⊢
    rw [hs]; rfl
  width_le := fun t ht => by
    rcases List.mem_append.mp ht with h | h
    · exact acc.width_le t h
    · rw [List.mem_singleton.mp h]; exact hw

/-- Extension relation between `DAGResAcc` states (`acc'` extends `acc` by appending steps). -/
def DAGResAcc.Extends {n W : Nat} {cnf : CNF n} (acc' acc : DAGResAcc cnf W) : Prop :=
  ∃ extra, acc'.steps = acc.steps ++ extra

private theorem dagResAcc_extends_refl {n W : Nat} {cnf : CNF n} (acc : DAGResAcc cnf W) :
    acc.Extends acc := ⟨[], by simp⟩

private theorem dagResAcc_extends_trans {n W : Nat} {cnf : CNF n}
    {a₁ a₂ a₃ : DAGResAcc cnf W} (h12 : a₁.Extends a₂) (h23 : a₂.Extends a₃) :
    a₁.Extends a₃ := by
  obtain ⟨e1, h1⟩ := h12; obtain ⟨e2, h2⟩ := h23
  exact ⟨e2 ++ e1, by rw [h1, h2, List.append_assoc]⟩

private theorem dagResAcc_push_extends {n W : Nat} {cnf : CNF n} (acc : DAGResAcc cnf W)
    (s : DAGResStep n) (hs : s.isValid cnf acc.clauses = true) (hw : clauseWidth s.clause ≤ W) :
    (acc.push s hs hw).Extends acc := ⟨[s], rfl⟩

private theorem dagResAcc_clauses_getElem_of_extends {n W : Nat} {cnf : CNF n}
    {acc' acc : DAGResAcc cnf W} (hext : acc'.Extends acc) {idx : Nat} {c : Clause n}
    (hget : acc.clauses[idx]? = some c) : acc'.clauses[idx]? = some c := by
  obtain ⟨extra, heq⟩ := hext
  have hlt : idx < acc.clauses.length := by
    cases h : acc.clauses[idx]? with
    | none => rw [h] at hget; cases hget
    | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
  simp only [DAGResAcc.clauses, heq, List.map_append] at hlt hget ⊢
  rw [List.getElem?_append_left hlt]; exact hget

private theorem dagResAcc_push_getElem_last {n W : Nat} {cnf : CNF n} (acc : DAGResAcc cnf W)
    (s : DAGResStep n) (hs : s.isValid cnf acc.clauses = true) (hw : clauseWidth s.clause ≤ W) :
    (acc.push s hs hw).clauses[acc.steps.length]? = some s.clause := by
  simp only [DAGResAcc.push, DAGResAcc.clauses, List.map_append, List.map_cons, List.map_nil]
  have hlen : (acc.steps.map DAGResStep.clause).length = acc.steps.length := by simp
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl

/-- A clause `C` is falsifiable if some truth assignment makes all of its literals `false`. -/
def ClauseFalsifiable {n : Nat} (C : Clause n) : Prop :=
  ∃ a : Assignment n, Clause.eval C a = false

private theorem clauseFalsifiable_cons {n : Nat} {C : Clause n} {v : Fin n} {s : Bool}
    (hf : ClauseFalsifiable C) (h1 : ⟨v, true⟩ ∉ C) (h2 : ⟨v, false⟩ ∉ C) :
    ClauseFalsifiable (⟨v, s⟩ :: C) := by
  obtain ⟨a, ha⟩ := hf
  let a' : Assignment n := fun w => if w = v then !s else a w
  refine ⟨a', ?_⟩
  simp only [Clause.eval_cons, Bool.or_eq_false_iff, Lit.eval, a', ↓reduceIte]
  refine ⟨by cases s <;> rfl, ?_⟩
  cases hC : Clause.eval C a' with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff C a').mp hC
      have hne : l.var ≠ v := by
        intro heq; rcases l with ⟨lv, ls⟩; dsimp only at heq; subst heq
        cases ls with
        | true => exact h1 hl
        | false => exact h2 hl
      have hsame : l.eval a' = l.eval a := by simp [Lit.eval, a', hne]
      rw [hsame] at hlev
      have htr := (Clause.eval_eq_true_iff C a).mpr ⟨l, hl, hlev⟩
      rw [ha] at htr; cases htr

/-- Generic bottom-up decision-tree resolution compiler (tautology-safe): given a `ValueDT n α`,
a falsifiable base clause `C` with `clauseWidth C + T.depth ≤ W`, if at every reachable leaf
`(C', val)` (where `C'` is falsifiable, `∀ l ∈ C', l ∈ C` up to at most `T.depth` new literals, and
every assignment falsifying `C'` evaluates `T` to `val`) we can extend `acc` to derive a subclause
of `C'`, then we can extend `acc` to derive a subclause of `C` with width `≤ W`! -/
theorem deriveSubclauseFromDT {n W : Nat} {α : Type} {cnf : CNF n} :
    ∀ (T : ValueDT n α) (C : Clause n) (acc : DAGResAcc cnf W),
      ClauseFalsifiable C →
      clauseWidth C + T.depth ≤ W →
      (∀ (C' : Clause n) (val : α),
        ClauseFalsifiable C' →
        (∀ l ∈ C, l ∈ C') →
        clauseWidth C' ≤ clauseWidth C + T.depth →
        (∀ a : Assignment n, Clause.eval C' a = false → T.eval a = val) →
        ∀ (acc' : DAGResAcc cnf W), acc'.Extends acc →
          ∃ (acc'' : DAGResAcc cnf W) (idx : Nat) (D : Clause n),
            acc''.Extends acc' ∧ acc''.clauses[idx]? = some D ∧
            ∀ l ∈ D, l ∈ C') →
      ∃ (acc' : DAGResAcc cnf W) (idx : Nat) (D : Clause n),
        acc'.Extends acc ∧ acc'.clauses[idx]? = some D ∧
        ∀ l ∈ D, l ∈ C
  | .leaf val, C, acc, hCf, _, hleaf => by
      exact hleaf C val hCf (fun _ h => h) (by simp [ValueDT.depth]) (fun _ _ => rfl)
        acc (dagResAcc_extends_refl acc)
  | .branch v tF tT, C, acc, hCf, hW, hleaf => by
      by_cases hvT : ⟨v, true⟩ ∈ C
      · have hWF : clauseWidth C + tF.depth ≤ W := by simp only [ValueDT.depth] at hW; omega
        exact deriveSubclauseFromDT tF C acc hCf hWF fun C' val hC'f hsub hC'w hev acc' hext' =>
          hleaf C' val hC'f hsub (by simp only [ValueDT.depth]; omega) (fun a ha => by
            have hvt : ⟨v, true⟩ ∈ C' := hsub _ hvT
            have hav : a v = false := by
              cases hb : a v with
              | false => rfl
              | true =>
                  exfalso
                  have htr := (Clause.eval_eq_true_iff C' a).mpr ⟨⟨v, true⟩, hvt, by simp [Lit.eval, hb]⟩
                  rw [ha] at htr; cases htr
            simp only [ValueDT.eval, hav, Bool.false_eq_true, ↓reduceIte]
            exact hev a ha) acc' hext'
      · by_cases hvF : ⟨v, false⟩ ∈ C
        · have hWT : clauseWidth C + tT.depth ≤ W := by simp only [ValueDT.depth] at hW; omega
          exact deriveSubclauseFromDT tT C acc hCf hWT fun C' val hC'f hsub hC'w hev acc' hext' =>
            hleaf C' val hC'f hsub (by simp only [ValueDT.depth]; omega) (fun a ha => by
              have hvf : ⟨v, false⟩ ∈ C' := hsub _ hvF
              have hav : a v = true := by
                cases hb : a v with
                | true => rfl
                | false =>
                    exfalso
                    have htr := (Clause.eval_eq_true_iff C' a).mpr ⟨⟨v, false⟩, hvf, by simp [Lit.eval, hb]⟩
                    rw [ha] at htr; cases htr
              simp only [ValueDT.eval, hav, ↓reduceIte]
              exact hev a ha) acc' hext'
        · have hCfF : ClauseFalsifiable (⟨v, true⟩ :: C) := clauseFalsifiable_cons hCf hvT hvF
          have hCfT : ClauseFalsifiable (⟨v, false⟩ :: C) := clauseFalsifiable_cons hCf hvT hvF
          have hwConsF : clauseWidth (⟨v, true⟩ :: C) ≤ clauseWidth C + 1 := by
            have := clauseWidth_append_le [⟨v, true⟩] C
            rw [clauseWidth_singleton] at this; simpa [Nat.add_comm] using this
          have hwConsT : clauseWidth (⟨v, false⟩ :: C) ≤ clauseWidth C + 1 := by
            have := clauseWidth_append_le [⟨v, false⟩] C
            rw [clauseWidth_singleton] at this; simpa [Nat.add_comm] using this
          have hWF : clauseWidth (⟨v, true⟩ :: C) + tF.depth ≤ W := by
            simp only [ValueDT.depth] at hW; omega
          have hWT : clauseWidth (⟨v, false⟩ :: C) + tT.depth ≤ W := by
            simp only [ValueDT.depth] at hW; omega
          obtain ⟨acc1, iL, cL, hext1, hgetL, hsubL⟩ :=
            deriveSubclauseFromDT tF (⟨v, true⟩ :: C) acc hCfF hWF
              fun C' val hC'f hsub hC'w hev acc' hext' =>
                hleaf C' val hC'f (fun l hl => hsub l (List.mem_cons_of_mem _ hl))
                  (by simp only [ValueDT.depth]; omega) (fun a ha => by
                    have hvt : ⟨v, true⟩ ∈ C' := hsub _ List.mem_cons_self
                    have hav : a v = false := by
                      cases hb : a v with
                      | false => rfl
                      | true =>
                          exfalso
                          have htr := (Clause.eval_eq_true_iff C' a).mpr
                            ⟨⟨v, true⟩, hvt, by simp [Lit.eval, hb]⟩
                          rw [ha] at htr; cases htr
                    simp only [ValueDT.eval, hav, Bool.false_eq_true, ↓reduceIte]
                    exact hev a ha) acc' hext'
          by_cases hvL : ⟨v, true⟩ ∈ cL
          · obtain ⟨acc2, iR, cR, hext2, hgetR, hsubR⟩ :=
              deriveSubclauseFromDT tT (⟨v, false⟩ :: C) acc1 hCfT hWT
                fun C' val hC'f hsub hC'w hev acc' hext' =>
                  hleaf C' val hC'f (fun l hl => hsub l (List.mem_cons_of_mem _ hl))
                    (by simp only [ValueDT.depth]; omega) (fun a ha => by
                      have hvf : ⟨v, false⟩ ∈ C' := hsub _ List.mem_cons_self
                      have hav : a v = true := by
                        cases hb : a v with
                        | true => rfl
                        | false =>
                            exfalso
                            have htr := (Clause.eval_eq_true_iff C' a).mpr
                              ⟨⟨v, false⟩, hvf, by simp [Lit.eval, hb]⟩
                            rw [ha] at htr; cases htr
                      simp only [ValueDT.eval, hav, ↓reduceIte]
                      exact hev a ha) acc' (dagResAcc_extends_trans hext' hext1)
            by_cases hvR : ⟨v, false⟩ ∈ cR
            · let resC : Clause n :=
                dedupLits (cL.filter (fun l => decide (l ≠ ⟨v, true⟩)) ++
                  cR.filter (fun l => decide (l ≠ ⟨v, false⟩)))
              have hresC_sub : ∀ l ∈ resC, l ∈ C := by
                intro l hl
                rcases List.mem_append.mp (mem_dedupLits.mp hl) with h1 | h2
                · obtain ⟨hm, hne⟩ := List.mem_filter.mp h1
                  rcases List.mem_cons.mp (hsubL l hm) with heq | hC
                  · exact absurd heq (of_decide_eq_true hne)
                  · exact hC
                · obtain ⟨hm, hne⟩ := List.mem_filter.mp h2
                  rcases List.mem_cons.mp (hsubR l hm) with heq | hC
                  · exact absurd heq (of_decide_eq_true hne)
                  · exact hC
              have hgetL2 : acc2.clauses[iL]? = some cL :=
                dagResAcc_clauses_getElem_of_extends hext2 hgetL
              have hvalid : (DAGResStep.resolve v iL iR resC).isValid cnf acc2.clauses = true := by
                simp only [DAGResStep.isValid, hgetL2, hgetR, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true, Bool.or_eq_true]
                refine ⟨⟨⟨hvL, hvR⟩, fun l hl => ?_⟩, fun l hl => ?_⟩
                · by_cases hEq : l = ⟨v, true⟩
                  · exact Or.inl hEq
                  · exact Or.inr (mem_dedupLits.mpr (List.mem_append_left _
                      (List.mem_filter.mpr ⟨hl, decide_eq_true hEq⟩)))
                · by_cases hEq : l = ⟨v, false⟩
                  · exact Or.inl hEq
                  · exact Or.inr (mem_dedupLits.mpr (List.mem_append_right _
                      (List.mem_filter.mpr ⟨hl, decide_eq_true hEq⟩)))
              have hresW : clauseWidth resC ≤ W :=
                Nat.le_trans (clauseWidth_subset_le hresC_sub) (by omega)
              let acc3 := acc2.push (.resolve v iL iR resC) hvalid hresW
              refine ⟨acc3, acc2.steps.length, resC,
                dagResAcc_extends_trans (dagResAcc_push_extends acc2 _ hvalid hresW)
                  (dagResAcc_extends_trans hext2 hext1),
                dagResAcc_push_getElem_last acc2 _ hvalid hresW, hresC_sub⟩
            · refine ⟨acc2, iR, cR, dagResAcc_extends_trans hext2 hext1, hgetR, fun l hl => ?_⟩
              rcases List.mem_cons.mp (hsubR l hl) with rfl | hC
              · exact absurd hl hvR
              · exact hC
          · refine ⟨acc1, iL, cL, hext1, hgetL, fun l hl => ?_⟩
            rcases List.mem_cons.mp (hsubL l hl) with rfl | hC
            · exact absurd hl hvL
            · exact hC

/-- Helper: given a `BoolDT n` `T` whose accepting-branch clauses all lie in `cnf`, and any
falsifiable clause `C` forcing `T.eval a = true` with `clauseWidth C + T.depth ≤ W`, we can extend
`acc` to derive a subclause of `C`! -/
private theorem deriveFromAcceptingBoolDT {n W : Nat} {cnf : CNF n} :
    ∀ (U : BoolDT n) (bPre C : Clause n) (acc : DAGResAcc cnf W),
      ClauseFalsifiable C →
      (∀ l ∈ bPre, l ∈ C) →
      (∀ c ∈ U.transCNFAcc bPre, c ∈ cnf) →
      clauseWidth C + U.depth ≤ W →
      (∀ a : Assignment n, Clause.eval C a = false → U.eval a = true) →
      ∃ (acc' : DAGResAcc cnf W) (idx : Nat) (D : Clause n),
        acc'.Extends acc ∧ acc'.clauses[idx]? = some D ∧ ∀ l ∈ D, l ∈ C
  | .leaf res, bPre, C, acc, hCf, hbSub, hmem, hW, hev => by
      cases res with
      | true =>
          have hbIn : bPre ∈ cnf := hmem bPre (by simp [BoolDT.transCNFAcc])
          have hval : (DAGResStep.axiomClause bPre).isValid cnf acc.clauses = true := by
            simp [DAGResStep.isValid, hbIn]
          have hbw : clauseWidth bPre ≤ W :=
            Nat.le_trans (clauseWidth_subset_le hbSub) (by simp [ValueDT.depth] at hW; omega)
          exact ⟨acc.push (.axiomClause bPre) hval hbw, acc.steps.length, bPre,
            dagResAcc_push_extends acc _ hval hbw,
            dagResAcc_push_getElem_last acc _ hval hbw, hbSub⟩
      | false =>
          obtain ⟨a, ha⟩ := hCf
          have hcontra := hev a ha
          simp [ValueDT.eval] at hcontra
  | .branch v tF tT, bPre, C, acc, hCf, hbSub, hmem, hW, hev => by
      have hmemF : ∀ c ∈ BoolDT.transCNFAcc (⟨v, true⟩ :: bPre) tF, c ∈ cnf := fun c hc =>
        hmem c (List.mem_append_left _ hc)
      have hmemT : ∀ c ∈ BoolDT.transCNFAcc (⟨v, false⟩ :: bPre) tT, c ∈ cnf := fun c hc =>
        hmem c (List.mem_append_right _ hc)
      by_cases hvT : ⟨v, true⟩ ∈ C
      · refine deriveFromAcceptingBoolDT tF (⟨v, true⟩ :: bPre) C acc hCf
          (fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ hvT) (hbSub l))
          hmemF (by simp only [ValueDT.depth] at hW; omega) (fun a ha => ?_)
        have hav : a v = false := by
          cases hb : a v with
          | false => rfl
          | true =>
              exfalso
              have htr := (Clause.eval_eq_true_iff C a).mpr ⟨⟨v, true⟩, hvT, by simp [Lit.eval, hb]⟩
              rw [ha] at htr; cases htr
        have h1 := hev a ha
        simp only [ValueDT.eval, hav, Bool.false_eq_true, ↓reduceIte] at h1; exact h1
      · by_cases hvF : ⟨v, false⟩ ∈ C
        · refine deriveFromAcceptingBoolDT tT (⟨v, false⟩ :: bPre) C acc hCf
            (fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ hvF) (hbSub l))
            hmemT (by simp only [ValueDT.depth] at hW; omega) (fun a ha => ?_)
          have hav : a v = true := by
            cases hb : a v with
            | true => rfl
            | false =>
                exfalso
                have htr := (Clause.eval_eq_true_iff C a).mpr ⟨⟨v, false⟩, hvF, by simp [Lit.eval, hb]⟩
                rw [ha] at htr; cases htr
          have h1 := hev a ha
          simp only [ValueDT.eval, hav, ↓reduceIte] at h1; exact h1
        · have hCfF : ClauseFalsifiable (⟨v, true⟩ :: C) := clauseFalsifiable_cons hCf hvT hvF
          have hCfT : ClauseFalsifiable (⟨v, false⟩ :: C) := clauseFalsifiable_cons hCf hvT hvF
          have hwConsF : clauseWidth (⟨v, true⟩ :: C) ≤ clauseWidth C + 1 := by
            have := clauseWidth_append_le [⟨v, true⟩] C
            rw [clauseWidth_singleton] at this; simpa [Nat.add_comm] using this
          have hwConsT : clauseWidth (⟨v, false⟩ :: C) ≤ clauseWidth C + 1 := by
            have := clauseWidth_append_le [⟨v, false⟩] C
            rw [clauseWidth_singleton] at this; simpa [Nat.add_comm] using this
          obtain ⟨acc1, iL, cL, hext1, hgetL, hsubL⟩ :=
            deriveFromAcceptingBoolDT tF (⟨v, true⟩ :: bPre) (⟨v, true⟩ :: C) acc hCfF
              (fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ List.mem_cons_self)
                (fun h => List.mem_cons_of_mem _ (hbSub l h)))
              hmemF (by simp only [ValueDT.depth] at hW; omega) (fun a ha => by
                simp only [Clause.eval_cons, Bool.or_eq_false_iff, Lit.eval] at ha
                have hav : a v = false := by cases hb : a v <;> simp [hb] at ha; rfl
                have h1 := hev a ha.2
                simp only [ValueDT.eval, hav, Bool.false_eq_true, ↓reduceIte] at h1; exact h1)
          by_cases hvL : ⟨v, true⟩ ∈ cL
          · obtain ⟨acc2, iR, cR, hext2, hgetR, hsubR⟩ :=
              deriveFromAcceptingBoolDT tT (⟨v, false⟩ :: bPre) (⟨v, false⟩ :: C) acc1 hCfT
                (fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ List.mem_cons_self)
                  (fun h => List.mem_cons_of_mem _ (hbSub l h)))
                hmemT (by simp only [ValueDT.depth] at hW; omega) (fun a ha => by
                  simp only [Clause.eval_cons, Bool.or_eq_false_iff, Lit.eval] at ha
                  have hav : a v = true := by cases hb : a v <;> simp [hb] at ha; rfl
                  have h1 := hev a ha.2
                  simp only [ValueDT.eval, hav, ↓reduceIte] at h1; exact h1)
            by_cases hvR : ⟨v, false⟩ ∈ cR
            · let resC : Clause n :=
                dedupLits (cL.filter (fun l => decide (l ≠ ⟨v, true⟩)) ++
                  cR.filter (fun l => decide (l ≠ ⟨v, false⟩)))
              have hresC_sub : ∀ l ∈ resC, l ∈ C := by
                intro l hl
                rcases List.mem_append.mp (mem_dedupLits.mp hl) with h1 | h2
                · obtain ⟨hm, hne⟩ := List.mem_filter.mp h1
                  rcases List.mem_cons.mp (hsubL l hm) with heq | hC
                  · exact absurd heq (of_decide_eq_true hne)
                  · exact hC
                · obtain ⟨hm, hne⟩ := List.mem_filter.mp h2
                  rcases List.mem_cons.mp (hsubR l hm) with heq | hC
                  · exact absurd heq (of_decide_eq_true hne)
                  · exact hC
              have hgetL2 : acc2.clauses[iL]? = some cL :=
                dagResAcc_clauses_getElem_of_extends hext2 hgetL
              have hvalid : (DAGResStep.resolve v iL iR resC).isValid cnf acc2.clauses = true := by
                simp only [DAGResStep.isValid, hgetL2, hgetR, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true, Bool.or_eq_true]
                refine ⟨⟨⟨hvL, hvR⟩, fun l hl => ?_⟩, fun l hl => ?_⟩
                · by_cases hEq : l = ⟨v, true⟩
                  · exact Or.inl hEq
                  · exact Or.inr (mem_dedupLits.mpr (List.mem_append_left _
                      (List.mem_filter.mpr ⟨hl, decide_eq_true hEq⟩)))
                · by_cases hEq : l = ⟨v, false⟩
                  · exact Or.inl hEq
                  · exact Or.inr (mem_dedupLits.mpr (List.mem_append_right _
                      (List.mem_filter.mpr ⟨hl, decide_eq_true hEq⟩)))
              have hresW : clauseWidth resC ≤ W :=
                Nat.le_trans (clauseWidth_subset_le hresC_sub) (by omega)
              let acc3 := acc2.push (.resolve v iL iR resC) hvalid hresW
              refine ⟨acc3, acc2.steps.length, resC,
                dagResAcc_extends_trans (dagResAcc_push_extends acc2 _ hvalid hresW)
                  (dagResAcc_extends_trans hext2 hext1),
                dagResAcc_push_getElem_last acc2 _ hvalid hresW, hresC_sub⟩
            · refine ⟨acc2, iR, cR, dagResAcc_extends_trans hext2 hext1, hgetR, fun l hl => ?_⟩
              rcases List.mem_cons.mp (hsubR l hl) with rfl | hC
              · exact absurd hl hvR
              · exact hC
          · refine ⟨acc1, iL, cL, hext1, hgetL, fun l hl => ?_⟩
            rcases List.mem_cons.mp (hsubL l hl) with rfl | hC
            · exact absurd hl hvL
            · exact hC

/-- Propositional decision-tree `PLS` instance over `n` Boolean variables witnessing a list of
accepting-branch decision trees `Ts : List (BoolDT n)` (`⟨∀ x < q, ¬θ(c, x)⟩`). -/
structure PropositionalPLS (n : Nat) (Ts : List (BoolDT n)) where
  -- Number of candidate solutions (`S ≥ 1`).
  numSols : Nat
  -- Nonempty solution space.
  numSols_pos : 0 < numSols
  -- Cost upper bound `B` (`cost ∈ {0, …, B}`).
  costBound : Nat
  -- Uniform query-depth bound `d` on all `cost`, `next`, `wit`, and `Ts` decision trees.
  treeDepth : Nat
  -- Initial solution `s₀`.
  initSol : Fin numSols
  -- Decision tree computing `cost(s) ∈ Fin (costBound + 1)`.
  costDT : Fin numSols → ValueDT n (Fin (costBound + 1))
  -- Decision tree computing neighbor `next(s) ∈ Fin numSols`.
  nextDT : Fin numSols → ValueDT n (Fin numSols)
  -- Decision tree computing witness index `F(s) < Ts.length` at a local optimum.
  witDT : Fin numSols → ValueDT n (Fin Ts.length)
  -- Depth bounds on all decision trees.
  costDT_depth : ∀ s, (costDT s).depth ≤ treeDepth
  nextDT_depth : ∀ s, (nextDT s).depth ≤ treeDepth
  witDT_depth : ∀ s, (witDT s).depth ≤ treeDepth
  ts_depth : ∀ T ∈ Ts, T.depth ≤ treeDepth
  -- Witnessing soundness: whenever `s` is a local optimum (`cost(s) ≤ cost(next(s))`) under
  -- assignment `a`, the projected tree `Ts[F(s)]` accepts `a` (`eval = true`).
  witness_sound : ∀ (a : Assignment n) (s : Fin numSols),
    ((costDT s).eval a).val ≤ ((costDT ((nextDT s).eval a)).eval a).val →
    (Ts[((witDT s).eval a).val]'((witDT s).eval a).isLt).eval a = true

/-- Enumerate all `(branch, value)` pairs along root-to-leaf paths of a `ValueDT n α`. -/
def ValueDT.branches {n : Nat} {α : Type} : Clause n → ValueDT n α → List (Clause n × α)
  | acc, .leaf val => [(acc, val)]
  | acc, .branch v tF tT =>
      ValueDT.branches (⟨v, true⟩ :: acc) tF ++ ValueDT.branches (⟨v, false⟩ :: acc) tT

private theorem valueDT_branches_spec {n : Nat} {α : Type} :
    ∀ (acc : Clause n) (T : ValueDT n α) (p : Clause n × α),
      p ∈ T.branches acc →
      p.1.length ≤ acc.length + T.depth ∧
      ∀ a : Assignment n, Clause.eval p.1 a = false →
        Clause.eval acc a = false ∧ T.eval a = p.2
  | acc, .leaf val, p, hp => by
      simp only [ValueDT.branches, List.mem_singleton] at hp; subst hp
      exact ⟨by simp [ValueDT.depth], fun _ ha => ⟨ha, rfl⟩⟩
  | acc, .branch v tF tT, p, hp => by
      simp only [ValueDT.branches, List.mem_append] at hp
      rcases hp with hF | hT
      · obtain ⟨hlen, hev⟩ := valueDT_branches_spec (⟨v, true⟩ :: acc) tF p hF
        refine ⟨by simp only [List.length_cons, ValueDT.depth] at hlen ⊢; omega, fun a ha => ?_⟩
        obtain ⟨hcons, htF⟩ := hev a ha
        simp only [Clause.eval_cons, Bool.or_eq_false_iff, Lit.eval] at hcons
        have hav : a v = false := by cases hb : a v <;> simp [hb] at hcons; rfl
        exact ⟨hcons.2, by simp only [ValueDT.eval, hav, Bool.false_eq_true, ↓reduceIte]; exact htF⟩
      · obtain ⟨hlen, hev⟩ := valueDT_branches_spec (⟨v, false⟩ :: acc) tT p hT
        refine ⟨by simp only [List.length_cons, ValueDT.depth] at hlen ⊢; omega, fun a ha => ?_⟩
        obtain ⟨hcons, htT⟩ := hev a ha
        simp only [Clause.eval_cons, Bool.or_eq_false_iff, Lit.eval] at hcons
        have hav : a v = true := by cases hb : a v <;> simp [hb] at hcons; rfl
        exact ⟨hcons.2, by simp only [ValueDT.eval, hav, ↓reduceIte]; exact htT⟩

/-- **Proposition 19 (`bkt14_prop19_pls_to_narrow_dagRes`, BKT '14 §5.2):**
Direct bottom-up `PLS → Narrow DAG Resolution` compiler: every `PropositionalPLS n Ts` with query
depth `d` compiles by induction on cost levels `k = 0, …, B` into a genuine live
`PNP.DAGResolutionWidthSize.DAGResProof (propositionalTrans Ts)` of width at most `5 * d`! -/
theorem bkt14_prop19_pls_to_narrow_dagRes {n : Nat} {Ts : List (BoolDT n)}
    (P : PropositionalPLS n Ts) :
    ∃ π : DAGResProof (propositionalTrans Ts), π.width ≤ 5 * P.treeDepth := by
  let A : CNF n := propositionalTrans Ts
  let d := P.treeDepth
  let W := 5 * d
  -- Main induction on cost threshold `k`: build an accumulator `acc` that already contains a
  -- subclause of every falsifiable branch `(b, val) ∈ (P.costDT s).branches []` with `val < k`.
  have hlevel : ∀ k ≤ P.costBound + 1,
      ∃ acc : DAGResAcc A W,
        ∀ (s : Fin P.numSols) (b : Clause n) (val : Fin (P.costBound + 1)),
          (b, val) ∈ (P.costDT s).branches [] →
          ClauseFalsifiable b →
          val.val < k →
          ∃ (idx : Nat) (D : Clause n), acc.clauses[idx]? = some D ∧ ∀ l ∈ D, l ∈ b := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨⟨[], rfl, fun _ h => nomatch h⟩, fun _ _ _ _ _ hlt => by omega⟩
    | succ k' ih =>
        obtain ⟨acc₀, hacc₀⟩ := ih (Nat.le_of_succ_le hk)
        have hstep_one : ∀ (s : Fin P.numSols) (b : Clause n) (val : Fin (P.costBound + 1))
            (acc : DAGResAcc A W),
            acc.Extends acc₀ →
            ClauseFalsifiable b →
            clauseWidth b ≤ d →
            (∀ a : Assignment n, Clause.eval b a = false → (P.costDT s).eval a = val) →
            val.val = k' →
            ∃ (acc' : DAGResAcc A W) (idx : Nat) (D : Clause n),
              acc'.Extends acc ∧ acc'.clauses[idx]? = some D ∧ ∀ l ∈ D, l ∈ b := by
          intro s b val acc hext0 hbf hbw hbev hvk
          have hW1 : clauseWidth b + (P.nextDT s).depth ≤ W := by
            have := P.nextDT_depth s; omega
          refine deriveSubclauseFromDT (P.nextDT s) b acc hbf hW1
            fun C1 s' hC1f hsub1 hC1w hev1 acc1 hext1 => ?_
          have hW2 : clauseWidth C1 + (P.costDT s').depth ≤ W := by
            have := P.nextDT_depth s; have := P.costDT_depth s'; omega
          refine deriveSubclauseFromDT (P.costDT s') C1 acc1 hC1f hW2
            fun C2 val' hC2f hsub2 hC2w hev2 acc2 hext2 => ?_
          by_cases hlt' : val'.val < k'
          · have hW3 : clauseWidth C2 + (P.costDT s').depth ≤ W := by
              have := P.nextDT_depth s; have := P.costDT_depth s'; omega
            have hsub_dt : ∀ (U : ValueDT n (Fin (P.costBound + 1))) (bPre Ccur : Clause n)
                (accCur : DAGResAcc A W),
                accCur.Extends acc₀ →
                ClauseFalsifiable Ccur →
                (∀ l ∈ bPre, l ∈ Ccur) →
                (∀ p ∈ U.branches bPre, p ∈ (P.costDT s').branches []) →
                clauseWidth Ccur + U.depth ≤ W →
                (∀ a : Assignment n, Clause.eval Ccur a = false → U.eval a = val') →
                ∃ (acc' : DAGResAcc A W) (idx : Nat) (D : Clause n),
                  acc'.Extends accCur ∧ acc'.clauses[idx]? = some D ∧ ∀ l ∈ D, l ∈ Ccur := by
              intro U; induction U with
              | leaf val'' =>
                  intro bPre Ccur accCur hextCur hCcurF hbSub hbrMem _ hevU
                  obtain ⟨a₀, ha₀⟩ := hCcurF
                  have hveq : val'' = val' := hevU a₀ ha₀
                  subst hveq
                  have hmem_br : (bPre, val'') ∈ (P.costDT s').branches [] :=
                    hbrMem (bPre, val'') (by simp [ValueDT.branches])
                  have hbF : ClauseFalsifiable bPre := ⟨a₀, by
                    cases hb : Clause.eval bPre a₀ with
                    | false => rfl
                    | true =>
                        exfalso
                        obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff bPre a₀).mp hb
                        have htr := (Clause.eval_eq_true_iff Ccur a₀).mpr ⟨l, hbSub l hl, hlev⟩
                        rw [ha₀] at htr; cases htr⟩
                  obtain ⟨idx, D, hget, hDsub⟩ := hacc₀ s' bPre val'' hmem_br hbF hlt'
                  exact ⟨accCur, idx, D, dagResAcc_extends_refl accCur,
                    dagResAcc_clauses_getElem_of_extends hextCur hget, fun l hl => hbSub l (hDsub l hl)⟩
              | branch v tF tT ihF ihT =>
                  intro bPre Ccur accCur hextCur hCcurF hbSub hbrMem hWU hevU
                  have hmemF : ∀ p ∈ tF.branches (⟨v, true⟩ :: bPre), p ∈ (P.costDT s').branches [] :=
                    fun p hp => hbrMem p (List.mem_append_left _ hp)
                  have hmemT : ∀ p ∈ tT.branches (⟨v, false⟩ :: bPre), p ∈ (P.costDT s').branches [] :=
                    fun p hp => hbrMem p (List.mem_append_right _ hp)
                  by_cases hvT : ⟨v, true⟩ ∈ Ccur
                  · refine ihF (⟨v, true⟩ :: bPre) Ccur accCur hextCur hCcurF
                      (fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ hvT) (hbSub l))
                      hmemF (by simp only [ValueDT.depth] at hWU; omega) (fun a ha => ?_)
                    have hav : a v = false := by
                      cases hb : a v with
                      | false => rfl
                      | true =>
                          exfalso
                          have htr := (Clause.eval_eq_true_iff Ccur a).mpr
                            ⟨⟨v, true⟩, hvT, by simp [Lit.eval, hb]⟩
                          rw [ha] at htr; cases htr
                    have h1 := hevU a ha
                    simp only [ValueDT.eval, hav, Bool.false_eq_true, ↓reduceIte] at h1; exact h1
                  · by_cases hvF : ⟨v, false⟩ ∈ Ccur
                    · refine ihT (⟨v, false⟩ :: bPre) Ccur accCur hextCur hCcurF
                        (fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ hvF) (hbSub l))
                        hmemT (by simp only [ValueDT.depth] at hWU; omega) (fun a ha => ?_)
                      have hav : a v = true := by
                        cases hb : a v with
                        | true => rfl
                        | false =>
                            exfalso
                            have htr := (Clause.eval_eq_true_iff Ccur a).mpr
                              ⟨⟨v, false⟩, hvF, by simp [Lit.eval, hb]⟩
                            rw [ha] at htr; cases htr
                      have h1 := hevU a ha
                      simp only [ValueDT.eval, hav, ↓reduceIte] at h1; exact h1
                    · have hCfF : ClauseFalsifiable (⟨v, true⟩ :: Ccur) := clauseFalsifiable_cons hCcurF hvT hvF
                      have hCfT : ClauseFalsifiable (⟨v, false⟩ :: Ccur) := clauseFalsifiable_cons hCcurF hvT hvF
                      have hwConsF : clauseWidth (⟨v, true⟩ :: Ccur) ≤ clauseWidth Ccur + 1 := by
                        have := clauseWidth_append_le [⟨v, true⟩] Ccur
                        rw [clauseWidth_singleton] at this; simpa [Nat.add_comm] using this
                      have hwConsT : clauseWidth (⟨v, false⟩ :: Ccur) ≤ clauseWidth Ccur + 1 := by
                        have := clauseWidth_append_le [⟨v, false⟩] Ccur
                        rw [clauseWidth_singleton] at this; simpa [Nat.add_comm] using this
                      obtain ⟨accL, iL, cL, hextL, hgetL, hsubL⟩ :=
                        ihF (⟨v, true⟩ :: bPre) (⟨v, true⟩ :: Ccur) accCur hextCur hCfF
                          (fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ List.mem_cons_self)
                            (fun h => List.mem_cons_of_mem _ (hbSub l h)))
                          hmemF (by simp only [ValueDT.depth] at hWU; omega) (fun a ha => by
                            simp only [Clause.eval_cons, Bool.or_eq_false_iff, Lit.eval] at ha
                            have hav : a v = false := by cases hb : a v <;> simp [hb] at ha; rfl
                            have h1 := hevU a ha.2
                            simp only [ValueDT.eval, hav, Bool.false_eq_true, ↓reduceIte] at h1; exact h1)
                      by_cases hvL : ⟨v, true⟩ ∈ cL
                      · obtain ⟨accR, iR, cR, hextR, hgetR, hsubR⟩ :=
                          ihT (⟨v, false⟩ :: bPre) (⟨v, false⟩ :: Ccur) accL
                            (dagResAcc_extends_trans hextL hextCur) hCfT
                            (fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ List.mem_cons_self)
                              (fun h => List.mem_cons_of_mem _ (hbSub l h)))
                            hmemT (by simp only [ValueDT.depth] at hWU; omega) (fun a ha => by
                              simp only [Clause.eval_cons, Bool.or_eq_false_iff, Lit.eval] at ha
                              have hav : a v = true := by cases hb : a v <;> simp [hb] at ha; rfl
                              have h1 := hevU a ha.2
                              simp only [ValueDT.eval, hav, ↓reduceIte] at h1; exact h1)
                        by_cases hvR : ⟨v, false⟩ ∈ cR
                        · let resC : Clause n :=
                            dedupLits (cL.filter (fun l => decide (l ≠ ⟨v, true⟩)) ++
                              cR.filter (fun l => decide (l ≠ ⟨v, false⟩)))
                          have hresC_sub : ∀ l ∈ resC, l ∈ Ccur := by
                            intro l hl
                            rcases List.mem_append.mp (mem_dedupLits.mp hl) with h1 | h2
                            · obtain ⟨hm, hne⟩ := List.mem_filter.mp h1
                              rcases List.mem_cons.mp (hsubL l hm) with heq | hC
                              · exact absurd heq (of_decide_eq_true hne)
                              · exact hC
                            · obtain ⟨hm, hne⟩ := List.mem_filter.mp h2
                              rcases List.mem_cons.mp (hsubR l hm) with heq | hC
                              · exact absurd heq (of_decide_eq_true hne)
                              · exact hC
                          have hgetL2 : accR.clauses[iL]? = some cL :=
                            dagResAcc_clauses_getElem_of_extends hextR hgetL
                          have hvalid : (DAGResStep.resolve v iL iR resC).isValid A accR.clauses = true := by
                            simp only [DAGResStep.isValid, hgetL2, hgetR, Bool.and_eq_true,
                              decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                            refine ⟨⟨⟨hvL, hvR⟩, fun l hl => ?_⟩, fun l hl => ?_⟩
                            · by_cases hEq : l = ⟨v, true⟩
                              · exact Or.inl hEq
                              · exact Or.inr (mem_dedupLits.mpr (List.mem_append_left _
                                  (List.mem_filter.mpr ⟨hl, decide_eq_true hEq⟩)))
                            · by_cases hEq : l = ⟨v, false⟩
                              · exact Or.inl hEq
                              · exact Or.inr (mem_dedupLits.mpr (List.mem_append_right _
                                  (List.mem_filter.mpr ⟨hl, decide_eq_true hEq⟩)))
                          have hresW : clauseWidth resC ≤ W :=
                            Nat.le_trans (clauseWidth_subset_le hresC_sub) (by omega)
                          let accF := accR.push (.resolve v iL iR resC) hvalid hresW
                          refine ⟨accF, accR.steps.length, resC,
                            dagResAcc_extends_trans (dagResAcc_push_extends accR _ hvalid hresW)
                              (dagResAcc_extends_trans hextR hextL),
                            dagResAcc_push_getElem_last accR _ hvalid hresW, hresC_sub⟩
                        · refine ⟨accR, iR, cR, dagResAcc_extends_trans hextR hextL, hgetR, fun l hl => ?_⟩
                          rcases List.mem_cons.mp (hsubR l hl) with rfl | hC
                          · exact absurd hl hvR
                          · exact hC
                      · refine ⟨accL, iL, cL, hextL, hgetL, fun l hl => ?_⟩
                        rcases List.mem_cons.mp (hsubL l hl) with rfl | hC
                        · exact absurd hl hvL
                        · exact hC
            exact hsub_dt (P.costDT s') [] C2 acc2
              (dagResAcc_extends_trans hext2 (dagResAcc_extends_trans hext1 hext0))
              hC2f (fun _ h => nomatch h) (fun _ h => h) hW3 hev2
          · have hW3 : clauseWidth C2 + (P.witDT s).depth ≤ W := by
              have := P.nextDT_depth s; have := P.costDT_depth s'; have := P.witDT_depth s; omega
            refine deriveSubclauseFromDT (P.witDT s) C2 acc2 hC2f hW3
              fun C3 wIdx hC3f hsub3 hC3w hev3 acc3 _ => ?_
            let Tw : BoolDT n := Ts[wIdx.val]'wIdx.isLt
            have hTw_mem : Tw ∈ Ts := List.getElem_mem wIdx.isLt
            have hW4 : clauseWidth C3 + Tw.depth ≤ W := by
              have := P.nextDT_depth s; have := P.costDT_depth s'
              have := P.witDT_depth s; have := P.ts_depth Tw hTw_mem; omega
            refine deriveFromAcceptingBoolDT Tw [] C3 acc3 hC3f (fun _ h => nomatch h)
              (fun c hc => List.mem_flatMap.mpr ⟨Tw, hTw_mem, hc⟩) hW4 (fun a ha => ?_)
            have hC2a : Clause.eval C2 a = false := by
              cases h : Clause.eval C2 a with
              | false => rfl
              | true =>
                  exfalso
                  obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff C2 a).mp h
                  have htr := (Clause.eval_eq_true_iff C3 a).mpr ⟨l, hsub3 l hl, hlev⟩
                  rw [ha] at htr; cases htr
            have hC1a : Clause.eval C1 a = false := by
              cases h : Clause.eval C1 a with
              | false => rfl
              | true =>
                  exfalso
                  obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff C1 a).mp h
                  have htr := (Clause.eval_eq_true_iff C2 a).mpr ⟨l, hsub2 l hl, hlev⟩
                  rw [hC2a] at htr; cases htr
            have hba : Clause.eval b a = false := by
              cases h : Clause.eval b a with
              | false => rfl
              | true =>
                  exfalso
                  obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff b a).mp h
                  have htr := (Clause.eval_eq_true_iff C1 a).mpr ⟨l, hsub1 l hl, hlev⟩
                  rw [hC1a] at htr; cases htr
            have hcost_s : (P.costDT s).eval a = val := hbev a hba
            have hnext_s : (P.nextDT s).eval a = s' := hev1 a hC1a
            have hcost_s' : (P.costDT s').eval a = val' := hev2 a hC2a
            have hwit_s : (P.witDT s).eval a = wIdx := hev3 a ha
            have hws := P.witness_sound a s (by rw [hcost_s, hnext_s, hcost_s']; omega)
            simpa only [Tw, hwit_s] using hws
        let allLevelItems : List (Fin P.numSols × Clause n × Fin (P.costBound + 1)) :=
          (List.finRange P.numSols).flatMap fun s =>
            ((P.costDT s).branches []).map fun p => (s, p.1, p.2)
        have hfold : ∀ L : List (Fin P.numSols × Clause n × Fin (P.costBound + 1)),
            (∀ item ∈ L, (item.2.1, item.2.2) ∈ (P.costDT item.1).branches []) →
            ∃ acc : DAGResAcc A W, acc.Extends acc₀ ∧
              ∀ item ∈ L, ClauseFalsifiable item.2.1 → item.2.2.val = k' →
                ∃ (idx : Nat) (D : Clause n), acc.clauses[idx]? = some D ∧ ∀ l ∈ D, l ∈ item.2.1 := by
          intro L; induction L with
          | nil => intro _; exact ⟨acc₀, dagResAcc_extends_refl acc₀, fun _ h => nomatch h⟩
          | cons it rest ihr =>
              intro hL
              obtain ⟨acc1, hext1, hrest⟩ := ihr (fun x hx => hL x (List.mem_cons_of_mem _ hx))
              classical
              by_cases hcond : ClauseFalsifiable it.2.1 ∧ it.2.2.val = k'
              · have hbr := hL it List.mem_cons_self
                obtain ⟨hblen, hbev⟩ := valueDT_branches_spec [] (P.costDT it.1) (it.2.1, it.2.2) hbr
                simp only [List.length_nil, Nat.zero_add] at hblen
                have hbw : clauseWidth it.2.1 ≤ d :=
                  Nat.le_trans (clauseWidth_le_length it.2.1) (Nat.le_trans hblen (P.costDT_depth it.1))
                obtain ⟨acc2, idx, D, hext2, hget, hsub⟩ :=
                  hstep_one it.1 it.2.1 it.2.2 acc1 hext1 hcond.1 hbw (fun a ha => (hbev a ha).2) hcond.2
                refine ⟨acc2, dagResAcc_extends_trans hext2 hext1, fun x hx hxf hxk => ?_⟩
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact ⟨idx, D, hget, hsub⟩
                · obtain ⟨idx', D', hget', hsub'⟩ := hrest x hx' hxf hxk
                  exact ⟨idx', D', dagResAcc_clauses_getElem_of_extends hext2 hget', hsub'⟩
              · refine ⟨acc1, hext1, fun x hx hxf hxk => ?_⟩
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact absurd ⟨hxf, hxk⟩ hcond
                · exact hrest x hx' hxf hxk
        obtain ⟨acc1, hext1, hall1⟩ := hfold allLevelItems fun item hitem => by
          rcases List.mem_flatMap.mp hitem with ⟨s, _, hp⟩
          rcases List.mem_map.mp hp with ⟨p, hpm, rfl⟩
          exact hpm
        refine ⟨acc1, fun s b val hmem hbf hlt => ?_⟩
        by_cases hlt' : val.val < k'
        · obtain ⟨idx, D, hget, hsub⟩ := hacc₀ s b val hmem hbf hlt'
          exact ⟨idx, D, dagResAcc_clauses_getElem_of_extends hext1 hget, hsub⟩
        · have heq : val.val = k' := by omega
          have hmem_all : (s, b, val) ∈ allLevelItems :=
            List.mem_flatMap.mpr ⟨s, List.mem_finRange s, List.mem_map.mpr ⟨(b, val), hmem, rfl⟩⟩
          exact hall1 (s, b, val) hmem_all hbf heq
  -- Top-level step: every branch of `P.costDT P.initSol` has `val.val < P.costBound + 1`, so
  -- resolving `P.costDT P.initSol` from `C = []` derives the empty clause `[]`!
  obtain ⟨accTop, haccTop⟩ := hlevel (P.costBound + 1) (Nat.le_refl _)
  have hnil_f : ClauseFalsifiable ([] : Clause n) := ⟨fun _ => false, rfl⟩
  have hW_top : clauseWidth ([] : Clause n) + (P.costDT P.initSol).depth ≤ W := by
    simp only [clauseWidth_nil, Nat.zero_add]; have := P.costDT_depth P.initSol; omega
  have hfin_dt : ∀ (U : ValueDT n (Fin (P.costBound + 1))) (bPre Ccur : Clause n)
      (accCur : DAGResAcc A W),
      accCur.Extends accTop →
      ClauseFalsifiable Ccur →
      (∀ l ∈ bPre, l ∈ Ccur) →
      (∀ p ∈ U.branches bPre, p ∈ (P.costDT P.initSol).branches []) →
      clauseWidth Ccur + U.depth ≤ W →
      ∃ (acc' : DAGResAcc A W) (idx : Nat) (D : Clause n),
        acc'.Extends accCur ∧ acc'.clauses[idx]? = some D ∧ ∀ l ∈ D, l ∈ Ccur := by
    intro U; induction U with
    | leaf val =>
        intro bPre Ccur accCur hextCur hCcurF hbSub hbrMem _
        obtain ⟨a₀, ha₀⟩ := hCcurF
        have hmem_br : (bPre, val) ∈ (P.costDT P.initSol).branches [] :=
          hbrMem (bPre, val) (by simp [ValueDT.branches])
        have hbF : ClauseFalsifiable bPre := ⟨a₀, by
          cases hb : Clause.eval bPre a₀ with
          | false => rfl
          | true =>
              exfalso
              obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff bPre a₀).mp hb
              have htr := (Clause.eval_eq_true_iff Ccur a₀).mpr ⟨l, hbSub l hl, hlev⟩
              rw [ha₀] at htr; cases htr⟩
        obtain ⟨idx, D, hget, hDsub⟩ := haccTop P.initSol bPre val hmem_br hbF val.isLt
        exact ⟨accCur, idx, D, dagResAcc_extends_refl accCur,
          dagResAcc_clauses_getElem_of_extends hextCur hget, fun l hl => hbSub l (hDsub l hl)⟩
    | branch v tF tT ihF ihT =>
        intro bPre Ccur accCur hextCur hCcurF hbSub hbrMem hWU
        have hmemF : ∀ p ∈ tF.branches (⟨v, true⟩ :: bPre), p ∈ (P.costDT P.initSol).branches [] :=
          fun p hp => hbrMem p (List.mem_append_left _ hp)
        have hmemT : ∀ p ∈ tT.branches (⟨v, false⟩ :: bPre), p ∈ (P.costDT P.initSol).branches [] :=
          fun p hp => hbrMem p (List.mem_append_right _ hp)
        by_cases hvT : ⟨v, true⟩ ∈ Ccur
        · exact ihF (⟨v, true⟩ :: bPre) Ccur accCur hextCur hCcurF
            (fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ hvT) (hbSub l))
            hmemF (by simp only [ValueDT.depth] at hWU; omega)
        · by_cases hvF : ⟨v, false⟩ ∈ Ccur
          · exact ihT (⟨v, false⟩ :: bPre) Ccur accCur hextCur hCcurF
              (fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ hvF) (hbSub l))
              hmemT (by simp only [ValueDT.depth] at hWU; omega)
          · have hCfF : ClauseFalsifiable (⟨v, true⟩ :: Ccur) := clauseFalsifiable_cons hCcurF hvT hvF
            have hCfT : ClauseFalsifiable (⟨v, false⟩ :: Ccur) := clauseFalsifiable_cons hCcurF hvT hvF
            have hwConsF : clauseWidth (⟨v, true⟩ :: Ccur) ≤ clauseWidth Ccur + 1 := by
              have := clauseWidth_append_le [⟨v, true⟩] Ccur
              rw [clauseWidth_singleton] at this; simpa [Nat.add_comm] using this
            have hwConsT : clauseWidth (⟨v, false⟩ :: Ccur) ≤ clauseWidth Ccur + 1 := by
              have := clauseWidth_append_le [⟨v, false⟩] Ccur
              rw [clauseWidth_singleton] at this; simpa [Nat.add_comm] using this
            obtain ⟨accL, iL, cL, hextL, hgetL, hsubL⟩ :=
              ihF (⟨v, true⟩ :: bPre) (⟨v, true⟩ :: Ccur) accCur hextCur hCfF
                (fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ List.mem_cons_self)
                  (fun h => List.mem_cons_of_mem _ (hbSub l h)))
                hmemF (by simp only [ValueDT.depth] at hWU; omega)
            by_cases hvL : ⟨v, true⟩ ∈ cL
            · obtain ⟨accR, iR, cR, hextR, hgetR, hsubR⟩ :=
                ihT (⟨v, false⟩ :: bPre) (⟨v, false⟩ :: Ccur) accL
                  (dagResAcc_extends_trans hextL hextCur) hCfT
                  (fun l hl => (List.mem_cons.mp hl).elim (fun h => h ▸ List.mem_cons_self)
                    (fun h => List.mem_cons_of_mem _ (hbSub l h)))
                  hmemT (by simp only [ValueDT.depth] at hWU; omega)
              by_cases hvR : ⟨v, false⟩ ∈ cR
              · let resC : Clause n :=
                  dedupLits (cL.filter (fun l => decide (l ≠ ⟨v, true⟩)) ++
                    cR.filter (fun l => decide (l ≠ ⟨v, false⟩)))
                have hresC_sub : ∀ l ∈ resC, l ∈ Ccur := by
                  intro l hl
                  rcases List.mem_append.mp (mem_dedupLits.mp hl) with h1 | h2
                  · obtain ⟨hm, hne⟩ := List.mem_filter.mp h1
                    rcases List.mem_cons.mp (hsubL l hm) with heq | hC
                    · exact absurd heq (of_decide_eq_true hne)
                    · exact hC
                  · obtain ⟨hm, hne⟩ := List.mem_filter.mp h2
                    rcases List.mem_cons.mp (hsubR l hm) with heq | hC
                    · exact absurd heq (of_decide_eq_true hne)
                    · exact hC
                have hgetL2 : accR.clauses[iL]? = some cL :=
                  dagResAcc_clauses_getElem_of_extends hextR hgetL
                have hvalid : (DAGResStep.resolve v iL iR resC).isValid A accR.clauses = true := by
                  simp only [DAGResStep.isValid, hgetL2, hgetR, Bool.and_eq_true,
                    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                  refine ⟨⟨⟨hvL, hvR⟩, fun l hl => ?_⟩, fun l hl => ?_⟩
                  · by_cases hEq : l = ⟨v, true⟩
                    · exact Or.inl hEq
                    · exact Or.inr (mem_dedupLits.mpr (List.mem_append_left _
                        (List.mem_filter.mpr ⟨hl, decide_eq_true hEq⟩)))
                  · by_cases hEq : l = ⟨v, false⟩
                    · exact Or.inl hEq
                    · exact Or.inr (mem_dedupLits.mpr (List.mem_append_right _
                        (List.mem_filter.mpr ⟨hl, decide_eq_true hEq⟩)))
                have hresW : clauseWidth resC ≤ W :=
                  Nat.le_trans (clauseWidth_subset_le hresC_sub) (by omega)
                let accF := accR.push (.resolve v iL iR resC) hvalid hresW
                refine ⟨accF, accR.steps.length, resC,
                  dagResAcc_extends_trans (dagResAcc_push_extends accR _ hvalid hresW)
                    (dagResAcc_extends_trans hextR hextL),
                  dagResAcc_push_getElem_last accR _ hvalid hresW, hresC_sub⟩
              · refine ⟨accR, iR, cR, dagResAcc_extends_trans hextR hextL, hgetR, fun l hl => ?_⟩
                rcases List.mem_cons.mp (hsubR l hl) with rfl | hC
                · exact absurd hl hvR
                · exact hC
            · refine ⟨accL, iL, cL, hextL, hgetL, fun l hl => ?_⟩
              rcases List.mem_cons.mp (hsubL l hl) with rfl | hC
              · exact absurd hl hvL
              · exact hC
  obtain ⟨accEnd, idxNil, dNil, _, hgetNil, hsubNil⟩ :=
    hfin_dt (P.costDT P.initSol) [] [] accTop (dagResAcc_extends_refl accTop)
      hnil_f (fun _ h => nomatch h) (fun _ h => h) hW_top
  have hdNil : dNil = [] := by
    cases dNil with
    | nil => rfl
    | cons l _ => exact absurd (hsubNil l List.mem_cons_self) (by simp)
  subst hdNil
  -- Append a final `.weaken idxNil []` step so the very last clause is `[]`!
  have hfin_valid : (DAGResStep.weaken idxNil []).isValid A accEnd.clauses = true := by
    simp [DAGResStep.isValid, hgetNil]
  let accFin := accEnd.push (.weaken idxNil []) hfin_valid (by simp [DAGResStep.clause, clauseWidth_nil])
  have hne : accFin.steps ≠ [] := by simp [accFin, DAGResAcc.push]
  have hlast : (accFin.steps.getLast hne).clause = [] := by
    simp [accFin, DAGResAcc.push, DAGResStep.clause]
  refine ⟨⟨accFin.steps, accFin.valid, hne, hlast⟩, ?_⟩
  exact dagStepsWidth_le_of_all accFin.width_le

/-- All lists of length at most `w` over `Fin m`, with length bounded by `(m + 1) ^ w`. -/
private def allBoundedFinLists (m : Nat) : Nat → List (List (Fin m))
  | 0 => [[]]
  | w + 1 =>
      let prev := allBoundedFinLists m w
      prev ++ (List.finRange m).flatMap fun a => prev.map fun l => a :: l

private theorem allBoundedFinLists_mem (m : Nat) :
    ∀ (w : Nat) (l : List (Fin m)), l.length ≤ w → l ∈ allBoundedFinLists m w
  | 0, [], _ => List.mem_cons_self
  | 0, _ :: _, h => by simp at h
  | w + 1, [], _ => List.mem_append_left _ (allBoundedFinLists_mem m w [] (Nat.zero_le _))
  | w + 1, a :: as, h => by
      simp only [List.length_cons] at h
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨as, allBoundedFinLists_mem m w as (by omega), rfl⟩⟩)

private theorem allBoundedFinLists_length (m : Nat) :
    ∀ w : Nat, (allBoundedFinLists m w).length ≤ (m + 1) ^ w
  | 0 => by simp [allBoundedFinLists]
  | w + 1 => by
      have ih := allBoundedFinLists_length m w
      simp only [allBoundedFinLists, List.length_append]
      have hfm : ∀ L : List (Fin m),
          (L.flatMap fun a => (allBoundedFinLists m w).map fun l => a :: l).length =
          L.length * (allBoundedFinLists m w).length := by
        intro L; induction L with
        | nil => simp
        | cons a as iha =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, iha, List.length_cons]
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hfm, List.length_finRange]
      have h1 : (allBoundedFinLists m w).length + m * (allBoundedFinLists m w).length =
          (m + 1) * (allBoundedFinLists m w).length := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [h1, Nat.pow_succ']
      exact Nat.mul_le_mul_left (m + 1) ih

/-- **Narrow Resolution Deduplication Bound (`narrow_dagRes_dedup_size_le`, BKT '14 p. 26):**
Any `DAGResProof cnf` of width `≤ w` over `n` Boolean variables compresses (by canonicalizing each
derived clause via `dedupLits` and collapsing duplicate clauses) into a valid `DAGResProof cnf` of
width `≤ w` and size at most `(2 * n + 1) ^ w` (quasipolynomial when `w = polylog(c)`!). -/
theorem narrow_dagRes_dedup_size_le {n w : Nat} {cnf : CNF n} (π : DAGResProof cnf)
    (hw : π.width ≤ w) :
    ∃ π' : DAGResProof cnf, π'.width ≤ w ∧ π'.size ≤ (2 * n + 1) ^ w := by
  -- Helper: map any `Lit n` injectively into `Fin (2 * n)`.
  let litCode (l : Lit n) : Fin (2 * n) :=
    ⟨2 * l.var.val + if l.sign then 0 else 1, by
      have := l.var.isLt; cases l.sign <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)⟩
  have hlit_inj : ∀ l₁ l₂ : Lit n, litCode l₁ = litCode l₂ → l₁ = l₂ := by
    intro ⟨v1, s1⟩ ⟨v2, s2⟩ h
    have hv := congrArg Fin.val h
    dsimp only [litCode] at hv
    cases s1 <;> cases s2 <;> simp at hv
    · have : v1 = v2 := Fin.ext (by omega); subst this; rfl
    · omega
    · omega
    · have : v1 = v2 := Fin.ext (by omega); subst this; rfl
  -- Helper: deduplicating step-by-step while preserving a `Nodup` list of canonicalized clauses
  -- `c = dedupLits c` (each of length `≤ w`).
  have hstep_all : ∀ s ∈ π.steps, clauseWidth s.clause ≤ w := by
    intro s hs
    have hgen : ∀ (ss : List (DAGResStep n)) (init : Nat),
        (∀ x ∈ ss, clauseWidth x.clause ≤ ss.foldl (fun m d => max m (clauseWidth d.clause)) init) ∧
        init ≤ ss.foldl (fun m d => max m (clauseWidth d.clause)) init := by
      intro ss; induction ss with
      | nil => intro init; exact ⟨(fun _ h => nomatch h), Nat.le_refl _⟩
      | cons d ds ih =>
          intro init
          obtain ⟨ih1, ih2⟩ := ih (max init (clauseWidth d.clause))
          refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
          rcases List.mem_cons.mp hx with rfl | h'
          · exact Nat.le_trans (Nat.le_max_right _ _) ih2
          · exact ih1 x h'
    exact Nat.le_trans ((hgen π.steps 0).1 s hs) hw
  have hdedup_id : ∀ c : Clause n, dedupLits (dedupLits c) = dedupLits c := by
    intro c
    have hnd := nodup_dedupLits c
    have hgen : ∀ l : Clause n, l.Nodup → dedupLits l = l := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a as ih =>
          intro h
          obtain ⟨ha, has⟩ := List.nodup_cons.mp h
          have hnin : memBool a (dedupLits as) = false := by
            cases hm : memBool a (dedupLits as) with
            | false => rfl
            | true =>
                exfalso
                have h1 : a ∈ dedupLits as := by
                  simp only [memBool, List.any_eq_true, decide_eq_true_eq] at hm
                  obtain ⟨y, hy, rfl⟩ := hm; exact hy
                exact ha (mem_dedupLits.mp h1)
          simp only [dedupLits, ih has]
          have hmem : memBool a as = false := by rw [← ih has]; exact hnin
          simp [hmem]
    exact hgen (dedupLits c) hnd
  -- Build deduplicated prefix storing ONE representative per distinct `dedupLits c`!
  have hbuild : ∀ (pref : List (DAGResStep n)),
      dagStepsValid cnf [] pref = true →
      (∀ s ∈ pref, clauseWidth s.clause ≤ w) →
      ∃ acc : DAGResAcc cnf w,
        (acc.clauses.map dedupLits).Nodup ∧
        (∀ c ∈ pref.map DAGResStep.clause, ∃ c' ∈ acc.clauses, dedupLits c' = dedupLits c) := by
    intro pref; induction pref using List.reverseRecOn with
    | nil =>
        intro _ _
        exact ⟨⟨[], rfl, fun _ h => nomatch h⟩, List.nodup_nil, fun _ h => nomatch h⟩
    | append_singleton ss s ih =>
        intro hval hws
        rw [dagStepsValid_append, Bool.and_eq_true] at hval
        obtain ⟨acc, hnd, hcov⟩ := ih hval.1 (fun x hx => hws x (List.mem_append_left _ hx))
        have hs_val : s.isValid cnf (ss.map DAGResStep.clause) = true := by
          simp only [List.nil_append, dagStepsValid, Bool.and_true] at hval; exact hval.2
        have hs_w : clauseWidth s.clause ≤ w := hws s (List.mem_append_right _ List.mem_cons_self)
        let cHat : Clause n := dedupLits s.clause
        have hfind : ∀ (c₀ : Clause n), c₀ ∈ ss.map DAGResStep.clause →
            ∃ (idx : Nat) (c' : Clause n), acc.clauses[idx]? = some c' ∧ ∀ l, l ∈ c' ↔ l ∈ c₀ := by
          intro c₀ hc₀
          obtain ⟨c', hc'_mem, hdeq⟩ := hcov c₀ hc₀
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hc'_mem
          refine ⟨idx, c', by rw [List.getElem?_eq_getElem hidx_lt, hidx_eq], fun l => ?_⟩
          rw [← mem_dedupLits, hdeq, mem_dedupLits]
        by_cases hmem : cHat ∈ acc.clauses.map dedupLits
        · obtain ⟨c', hc'_mem, hdeq⟩ := List.mem_map.mp hmem
          refine ⟨acc, hnd, fun c hc => ?_⟩
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hc
          rcases hc with h1 | rfl
          · exact hcov c h1
          · exact ⟨c', hc'_mem, hdeq⟩
        · have hstep_ex : ∃ st : DAGResStep n,
              dedupLits st.clause = cHat ∧ clauseWidth st.clause ≤ w ∧
              st.isValid cnf acc.clauses = true := by
            cases s with
            | axiomClause c =>
                exact ⟨.axiomClause c, rfl, hs_w, hs_val⟩
            | weaken idx c =>
                simp only [DAGResStep.isValid] at hs_val
                let cls := ss.map DAGResStep.clause
                cases hget : cls[idx]? with
                | none => rw [hget] at hs_val; cases hs_val
                | some c₀ =>
                    rw [hget] at hs_val
                    simp only [List.all_eq_true, decide_eq_true_eq] at hs_val
                    have hc₀_mem : c₀ ∈ ss.map DAGResStep.clause := List.mem_of_getElem? hget
                    obtain ⟨idx', c₀', hget', hiff⟩ := hfind c₀ hc₀_mem
                    refine ⟨.weaken idx' cHat, hdedup_id c, ?_, ?_⟩
                    · simp only [DAGResStep.clause, clauseWidth, cHat, hdedup_id]; exact hs_w
                    · simp only [DAGResStep.isValid, hget', List.all_eq_true, decide_eq_true_eq]
                      intro l hl
                      exact mem_dedupLits.mpr (hs_val l ((hiff l).mp hl))
            | resolve v iL iR c =>
                simp only [DAGResStep.isValid] at hs_val
                let cls := ss.map DAGResStep.clause
                cases hL : cls[iL]? with
                | none => rw [hL] at hs_val; cases hs_val
                | some cL =>
                    cases hR : cls[iR]? with
                    | none => rw [hL, hR] at hs_val; cases hs_val
                    | some cR =>
                        rw [hL, hR] at hs_val
                        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                          Bool.or_eq_true] at hs_val
                        obtain ⟨⟨⟨hvL, hvR⟩, hsubL⟩, hsubR⟩ := hs_val
                        obtain ⟨iL', cL', hgetL', hiffL⟩ := hfind cL (List.mem_of_getElem? hL)
                        obtain ⟨iR', cR', hgetR', hiffR⟩ := hfind cR (List.mem_of_getElem? hR)
                        refine ⟨.resolve v iL' iR' cHat, hdedup_id c, ?_, ?_⟩
                        · simp only [DAGResStep.clause, clauseWidth, cHat, hdedup_id]; exact hs_w
                        · simp only [DAGResStep.isValid, hgetL', hgetR', Bool.and_eq_true,
                            decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
                          refine ⟨⟨⟨(hiffL _).mpr hvL, (hiffR _).mpr hvR⟩, fun l hl => ?_⟩, fun l hl => ?_⟩
                          · rcases hsubL l ((hiffL l).mp hl) with h1 | h2
                            · exact Or.inl h1
                            · exact Or.inr (mem_dedupLits.mpr h2)
                          · rcases hsubR l ((hiffR l).mp hl) with h1 | h2
                            · exact Or.inl h1
                            · exact Or.inr (mem_dedupLits.mpr h2)
          obtain ⟨st, hst_d, hst_w, hst_v⟩ := hstep_ex
          let acc' := acc.push st hst_v hst_w
          have hcl' : acc'.clauses = acc.clauses ++ [st.clause] := by
            simp [acc', DAGResAcc.push, DAGResAcc.clauses]
          have hnd' : (acc'.clauses.map dedupLits).Nodup := by
            rw [hcl', List.map_append, List.map_cons, List.map_nil, hst_d]
            exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton cHat, fun x hx y hy heq => by
              rw [List.mem_singleton.mp hy] at heq; subst heq; exact hmem hx⟩
          refine ⟨acc', hnd', fun c hc => ?_⟩
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hc
          rcases hc with h1 | rfl
          · obtain ⟨c', hc', heq⟩ := hcov c h1
            exact ⟨c', by rw [hcl']; exact List.mem_append_left _ hc', heq⟩
          · exact ⟨st.clause, by rw [hcl']; exact List.mem_append_right _ List.mem_cons_self, hst_d⟩
  obtain ⟨acc, hnd, hcov⟩ := hbuild π.steps π.valid hstep_all
  have hnil_mem : ([] : Clause n) ∈ π.steps.map DAGResStep.clause := by
    rw [← π.last_nil]
    exact List.mem_map.mpr ⟨π.steps.getLast π.nonempty, List.getLast_mem π.nonempty, rfl⟩
  obtain ⟨cNil, hcNil_mem, hcNil_d⟩ := hcov [] hnil_mem
  have hcNil_eq : cNil = [] := by
    cases cNil with
    | nil => rfl
    | cons l ls =>
        have hl : l ∈ dedupLits (l :: ls) := mem_dedupLits.mpr List.mem_cons_self
        rw [hcNil_d] at hl; cases hl
  subst hcNil_eq
  -- Bound `acc.steps.length` via injection into `allBoundedFinLists (2 * n) w`!
  have hlen_le : acc.steps.length ≤ (2 * n + 1) ^ w := by
    let coded : List (List (Fin (2 * n))) := (acc.clauses.map dedupLits).map (List.map litCode)
    have hcoded_nd : coded.Nodup := by
      refine hnd.map fun c₁ c₂ hEq => ?_
      have hgen : ∀ (l₁ l₂ : List (Lit n)), l₁.map litCode = l₂.map litCode → l₁ = l₂ := by
        intro l₁; induction l₁ with
        | nil => intro l₂ h; cases l₂ <;> simp at h ⊢
        | cons a as ih =>
            intro l₂ h; cases l₂ with
            | nil => simp at h
            | cons b bs =>
                simp only [List.map_cons, List.cons.injEq] at h
                rw [hlit_inj a b h.1, ih bs h.2]
      exact hgen c₁ c₂ hEq
    have hsub : coded.Subperm (allBoundedFinLists (2 * n) w) := by
      apply List.Nodup.subperm hcoded_nd
      intro xs hxs
      rcases List.mem_map.mp hxs with ⟨c, hc, rfl⟩
      rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
      rcases List.mem_map.mp hc0 with ⟨st, hst, rfl⟩
      apply allBoundedFinLists_mem
      rw [List.length_map]
      exact acc.width_le st hst
    have h1 := hsub.length_le
    simp only [coded, List.length_map, DAGResAcc.clauses] at h1
    exact Nat.le_trans h1 (allBoundedFinLists_length (2 * n) w)
  -- Truncate `acc.steps` right at the FIRST occurrence of `[]` so the last clause is `[]` with NO extra step!
  obtain ⟨idxNil, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hcNil_mem
  have hidx_steps : idxNil < acc.steps.length := by simpa [DAGResAcc.clauses] using hidx_lt
  let steps' := acc.steps.take (idxNil + 1)
  have hval' : dagStepsValid cnf [] steps' = true := by
    have hsplit : acc.steps = steps' ++ acc.steps.drop (idxNil + 1) :=
      (List.take_append_drop (idxNil + 1) acc.steps).symm
    have hv := acc.valid
    rw [hsplit, dagStepsValid_append, Bool.and_eq_true] at hv
    exact hv.1
  have hne' : steps' ≠ [] := by
    intro h; have hlen0 := congrArg List.length h
    simp only [steps', List.length_take, List.length_nil] at hlen0
    have hmin : min (idxNil + 1) acc.steps.length = idxNil + 1 := Nat.min_eq_left (by omega)
    omega
  have hlast' : (steps'.getLast hne').clause = [] := by
    have hlen_s : steps'.length = idxNil + 1 := by
      simp only [steps', List.length_take]; exact Nat.min_eq_left (by omega)
    rw [List.getLast_eq_getElem]
    have h1 : steps'[steps'.length - 1]'(by omega) = acc.steps[idxNil]'hidx_steps := by
      simp [steps', hlen_s]
    rw [h1]
    simpa [DAGResAcc.clauses] using hidx_eq
  have hw' : dagStepsWidth steps' ≤ w :=
    dagStepsWidth_le_of_all fun s hs => acc.width_le s (List.mem_of_mem_take hs)
  have hsize' : steps'.length ≤ (2 * n + 1) ^ w := by
    have hle_s : steps'.length ≤ acc.steps.length := by
      simp only [steps', List.length_take]; exact Nat.min_le_right _ _
    omega
  exact ⟨⟨steps', hval', hne', hlast'⟩, hw', hsize'⟩

/-- **Theorem 20 (`bkt14_thm20_t12_swphp_to_randRes`, BKT '14 §5.2):**
Compiles Lemma 16 & Proposition 19 directly into a live `PNP.RandomResolutionCore.RandResProof`:
for any narrow CNF `A : CNF n`, `r ≥ 1`, `t ≥ 1`, map `g : Fin t → Assignment n → Fin (r * t)`
encoded by narrow auxiliary CNFs `B_v : CNF n` (`cnfWidth (B_v) ≤ wAux`, satisfied iff
`∀ u : Fin t, g u a ≠ v`), and width-`≤ W` size-`≤ S` `DAGResProof`s `Π_v` of `A ++ B_v`:
1. `(B_v, Π_v)_{v < r * t}` forms a live `RandResProof A S W 1 r` with `numOutcomes = r * t` and
   `AuxWidthLe wAux`;
2. Applying live `PudlakThapenRandResLowerBounds.randRes_yao_minimax` to ANY finite assignment
   distribution `R : List (Assignment n)` yields a fixed `v* < r * t` whose `(B_{v*}, Π_{v*})` is a
   `(1 / r)`-random narrow resolution refutation of `A` over `R`! -/
theorem bkt14_thm20_t12_swphp_to_randRes {n r t S W wAux : Nat} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (A : CNF n) (g : Fin t → Assignment n → Fin (r * t))
    (B : Fin (r * t) → CNF n)
    (hB_width : ∀ v, cnfWidth (B v) ≤ wAux)
    (hB_eval : ∀ v a, CNF.eval (B v) a = true ↔ ∀ u : Fin t, g u a ≠ v)
    (pi : ∀ v : Fin (r * t), DAGResProof (A ++ B v))
    (hpi_size : ∀ v, (pi v).size ≤ S)
    (hpi_width : ∀ v, (pi v).width ≤ W) :
    ∃ π : RandResProof A S W 1 r,
      π.numOutcomes = r * t ∧ π.AuxWidthLe wAux ∧
      ∀ (R : List (Assignment n)),
        ∃ ωStar : Fin π.numOutcomes,
          (π.proof ωStar).size ≤ S ∧
          (π.proof ωStar).width ≤ W ∧
          (R.filter fun a => !CNF.eval (π.aux ωStar) a).length * r ≤ R.length := by
  have hrt_pos : 0 < r * t := Nat.mul_pos hr ht
  let π : RandResProof A S W 1 r := {
    numOutcomes := r * t
    numOutcomes_pos := hrt_pos
    aux := B
    proof := pi
    size_le := hpi_size
    width_le := hpi_width
    errDen_pos := hr
    err_bound := fun a => by
      have hsub : ((List.finRange (r * t)).filter fun v => !CNF.eval (B v) a).Subperm
          ((List.finRange t).map fun u => g u a) := by
        apply List.Nodup.subperm ((List.nodup_finRange (r * t)).filter _)
        intro v hv
        have hfl : CNF.eval (B v) a = false := by
          have h2 := (List.mem_filter.mp hv).2
          cases hB : CNF.eval (B v) a <;> simp [hB] at h2 ⊢
        by_contra hno
        have hall : ∀ u : Fin t, g u a ≠ v := fun u heq =>
          hno (List.mem_map.mpr ⟨u, List.mem_finRange u, heq⟩)
        have htr := (hB_eval v a).mpr hall
        rw [hfl] at htr; cases htr
      have hle := hsub.length_le
      simp only [List.length_map, List.length_finRange] at hle
      have hmul := Nat.mul_le_mul_right r hle
      rw [Nat.mul_comm t r] at hmul
      simpa [Nat.one_mul] using hmul
  }
  refine ⟨π, rfl, hB_width, fun R => ?_⟩
  obtain ⟨ωStar, hsz, hw, herr⟩ := randRes_yao_minimax π R
  rw [Nat.one_mul] at herr
  exact ⟨ωStar, hsz, hw, herr⟩

/-- **Fixed-Assignment Triviality Caveat (`bkt14_randRes_fixed_assignment_trivial`, BKT '14 p. 28):**
Demonstrates why random resolution over a *chosen* distribution `R` is trivial without universal
validity: for ANY unsatisfiable CNF `A` and ANY point-mass assignment `a₀`, picking a clause
`C ∈ A` falsified by `a₀` and letting `B := C.map fun l => [⟨l.var, !l.sign⟩]` gives `B` true at
`a₀` (error `0` on `[a₀]`) and a direct `≤ 2 * C.length + 1`-step `DAGResProof (A ++ B)` of width
`≤ max (clauseWidth C) 1`! -/
theorem bkt14_randRes_fixed_assignment_trivial {n : Nat} (A : CNF n) (hA : A.Unsatisfiable)
    (a₀ : Assignment n) :
    ∃ (C : Clause n), C ∈ A ∧
      let B : CNF n := C.map fun l => [⟨l.var, !l.sign⟩]
      CNF.eval B a₀ = true ∧
      ∃ π : DAGResProof (A ++ B), π.size ≤ 2 * C.length + 1 ∧ π.width ≤ max (clauseWidth C) 1 := by
  have hfa : CNF.eval A a₀ = false := hA a₀
  have hexC : ∃ C ∈ A, Clause.eval C a₀ = false := by
    by_contra hall
    push Not at hall
    have htr : CNF.eval A a₀ = true := (CNF.eval_eq_true_iff A a₀).mpr fun C hC => by
      cases h : Clause.eval C a₀ with
      | true => rfl
      | false => exact absurd h (hall C hC)
    rw [hfa] at htr; cases htr
  obtain ⟨C, hCA, hCfl⟩ := hexC
  let B : CNF n := C.map fun l => [⟨l.var, !l.sign⟩]
  have hBa₀ : CNF.eval B a₀ = true := by
    apply (CNF.eval_eq_true_iff B a₀).mpr
    intro cl hcl
    rcases List.mem_map.mp hcl with ⟨l, hlC, rfl⟩
    have hlfl : l.eval a₀ = false := by
      cases h : l.eval a₀ with
      | false => rfl
      | true =>
          have htr := (Clause.eval_eq_true_iff C a₀).mpr ⟨l, hlC, h⟩
          rw [hCfl] at htr; cases htr
    simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Lit.eval] at hlfl ⊢
    cases hav : a₀ l.var <;> cases hs : l.sign <;> simp [hav, hs] at hlfl ⊢
  let W := max (clauseWidth C) 1
  have haxC : (DAGResStep.axiomClause C).isValid (A ++ B) [] = true := by
    simp [DAGResStep.isValid, List.mem_append, hCA]
  have hCw : clauseWidth C ≤ W := Nat.le_max_left _ _
  let acc0 : DAGResAcc (A ++ B) W :=
    { steps := [.axiomClause C]
      valid := by simp [dagStepsValid, haxC]
      width_le := fun s hs => by rw [List.mem_singleton.mp hs]; exact hCw }
  -- Peel literals of `C` one by one using the falsified unit clauses in `B`.
  have hpeelLast : ∀ (k : Nat) (rem : Clause n) (acc : DAGResAcc (A ++ B) W) (hne : acc.steps ≠ []),
      rem.length ≤ k →
      (∀ l ∈ rem, l ∈ C) →
      (acc.steps.getLast hne).clause = rem →
      ∃ (acc' : DAGResAcc (A ++ B) W) (hne' : acc'.steps ≠ []),
        acc'.steps.length ≤ acc.steps.length + 2 * rem.length ∧
        (acc'.steps.getLast hne').clause = [] := by
    intro k; induction k with
    | zero =>
        intro rem acc hne hlen _ hlast
        have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil; exact ⟨acc, hne, Nat.le_refl _, hlast⟩
    | succ k' ih =>
        intro rem acc hne hlen hsub hlast
        cases rem with
        | nil => exact ⟨acc, hne, Nat.le_refl _, hlast⟩
        | cons l ls =>
            have hpos : 0 < acc.steps.length := List.length_pos_of_ne_nil hne
            let idx := acc.steps.length - 1
            have hidx_lt : idx < acc.steps.length := by omega
            have hget : acc.clauses[idx]? = some (l :: ls) := by
              have hcl_len : idx < acc.clauses.length := by simpa [DAGResAcc.clauses] using hidx_lt
              rw [List.getElem?_eq_getElem hcl_len]
              simp only [DAGResAcc.clauses, List.getElem_map]
              rw [← List.getLast_eq_getElem hne]; exact congrArg some hlast
            have hlC : l ∈ C := hsub l List.mem_cons_self
            have hunit_mem : [⟨l.var, !l.sign⟩] ∈ A ++ B :=
              List.mem_append_right _ (List.mem_map.mpr ⟨l, hlC, rfl⟩)
            have hvalU : (DAGResStep.axiomClause [⟨l.var, !l.sign⟩]).isValid (A ++ B) acc.clauses = true := by
              simp [DAGResStep.isValid, hunit_mem]
            have hwU : clauseWidth [⟨l.var, !l.sign⟩] ≤ W := by
              rw [clauseWidth_singleton]; exact Nat.le_max_right _ _
            let acc1 := acc.push (.axiomClause [⟨l.var, !l.sign⟩]) hvalU hwU
            have hget_rem1 : acc1.clauses[idx]? = some (l :: ls) :=
              dagResAcc_clauses_getElem_of_extends (dagResAcc_push_extends acc _ hvalU hwU) hget
            have hget_u1 : acc1.clauses[acc.steps.length]? = some [⟨l.var, !l.sign⟩] :=
              dagResAcc_push_getElem_last acc _ hvalU hwU
            let nextC : Clause n := ls.filter fun x => decide (x ≠ l)
            have hnext_sub : ∀ x ∈ nextC, x ∈ C := fun x hx =>
              hsub x (List.mem_cons_of_mem l (List.mem_filter.mp hx).1)
            have hnext_w : clauseWidth nextC ≤ W :=
              Nat.le_trans (clauseWidth_subset_le hnext_sub) hCw
            let resStep : DAGResStep n :=
              if l.sign then .resolve l.var idx acc.steps.length nextC
              else .resolve l.var acc.steps.length idx nextC
            have hvalR : resStep.isValid (A ++ B) acc1.clauses = true := by
              rcases l with ⟨v, s⟩
              cases s with
              | true =>
                  simp only [resStep, ↓reduceIte, DAGResStep.isValid, hget_rem1, hget_u1,
                    Bool.not_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true]
                  refine ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩, fun x hx => ?_⟩, fun x hx => ?_⟩
                  · rcases List.mem_cons.mp hx with rfl | hxs
                    · exact Or.inl rfl
                    · by_cases hEq : x = ⟨v, true⟩
                      · exact Or.inl hEq
                      · exact Or.inr (List.mem_filter.mpr ⟨hxs, decide_eq_true hEq⟩)
                  · exact Or.inl (List.mem_singleton.mp hx)
              | false =>
                  simp only [resStep, Bool.false_eq_true, ↓reduceIte, DAGResStep.isValid, hget_u1,
                    hget_rem1, Bool.not_false, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    Bool.or_eq_true]
                  refine ⟨⟨⟨List.mem_cons_self, List.mem_cons_self⟩, fun x hx => ?_⟩, fun x hx => ?_⟩
                  · exact Or.inl (List.mem_singleton.mp hx)
                  · rcases List.mem_cons.mp hx with rfl | hxs
                    · exact Or.inl rfl
                    · by_cases hEq : x = ⟨v, false⟩
                      · exact Or.inl hEq
                      · exact Or.inr (List.mem_filter.mpr ⟨hxs, decide_eq_true hEq⟩)
            have hcl_res : resStep.clause = nextC := by
              simp only [resStep]; cases l.sign <;> rfl
            let acc2 := acc1.push resStep hvalR (hcl_res ▸ hnext_w)
            have hne2 : acc2.steps ≠ [] := by simp [acc2, DAGResAcc.push]
            have hlast2 : (acc2.steps.getLast hne2).clause = nextC := by
              simp [acc2, DAGResAcc.push, hcl_res]
            have hnext_len : nextC.length ≤ ls.length := List.length_filter_le _ _
            have hlen2 : acc2.steps.length = acc.steps.length + 2 := by simp [acc2, acc1, DAGResAcc.push]
            obtain ⟨acc', hne', hsz', hlast'⟩ :=
              ih nextC acc2 hne2 (by simp at hlen; omega) hnext_sub hlast2
            exact ⟨acc', hne', by simp only [List.length_cons] at *; omega, hlast'⟩
  obtain ⟨accFin, hneFin, hszFin, hlastFin⟩ :=
    hpeelLast C.length C acc0 (by simp [acc0]) (Nat.le_refl _) (fun _ h => h) (by simp [acc0, DAGResStep.clause])
  refine ⟨C, hCA, hBa₀, ⟨accFin.steps, accFin.valid, hneFin, hlastFin⟩, ?_, ?_⟩
  · simp only [DAGResProof.size, acc0, List.length_singleton] at hszFin ⊢; omega
  · exact dagStepsWidth_le_of_all accFin.width_le

/-! ## Section 3: Bit-Graph `iWPHP^{2c}_c` Treelike Random Resolution Lower Bound (BKT '14 pp. 28–29) -/

/-- Variable index `(p, b) ↦ p * k + b` for bit `b < k` of pigeon `p < 2 * 2 ^ k`. -/
def bitGraphVar (k : Nat) (p : Fin (2 * 2 ^ k)) (b : Fin k) : Fin ((2 * 2 ^ k) * k) :=
  ⟨p.val * k + b.val, by
    have hp := p.isLt; have hb := b.isLt
    have h1 : p.val * k + b.val < (p.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (p.val + 1) * k ≤ (2 * 2 ^ k) * k := Nat.mul_le_mul_right k hp
    omega⟩

/-- Recover the pigeon index `v / k < 2 * 2 ^ k` of variable `v < (2 * 2 ^ k) * k`. -/
def bitGraphPigeonOf (k : Nat) (_hk : 1 ≤ k) (v : Fin ((2 * 2 ^ k) * k)) : Fin (2 * 2 ^ k) :=
  ⟨v.val / k, Nat.div_lt_of_lt_mul (Nat.mul_comm (2 * 2 ^ k) k ▸ v.isLt)⟩

/-- All `k` bit variables belonging to pigeon `p`. -/
def pigeonVars (k : Nat) (p : Fin (2 * 2 ^ k)) : List (Fin ((2 * 2 ^ k) * k)) :=
  (List.finRange k).map fun b => bitGraphVar k p b

/-- Hole number `< 2 ^ k` encoded in binary by pigeon `p`'s `k` bits under assignment `a`. -/
def pigeonHolePrefix (k : Nat) (a : Assignment ((2 * 2 ^ k) * k)) (p : Fin (2 * 2 ^ k)) :
    ∀ j ≤ k, Nat
  | 0, _ => 0
  | j + 1, hj =>
      pigeonHolePrefix k a p j (Nat.le_of_succ_le hj) +
        (if a (bitGraphVar k p ⟨j, hj⟩) then 2 ^ j else 0)

/-- Binary hole number `hole(p) ∈ [2 ^ k]` of pigeon `p` under assignment `a`. -/
def pigeonHole (k : Nat) (a : Assignment ((2 * 2 ^ k) * k)) (p : Fin (2 * 2 ^ k)) : Nat :=
  pigeonHolePrefix k a p k (Nat.le_refl k)

private theorem pigeonHolePrefix_lt (k : Nat) (a : Assignment ((2 * 2 ^ k) * k))
    (p : Fin (2 * 2 ^ k)) : ∀ j (hj : j ≤ k), pigeonHolePrefix k a p j hj < 2 ^ j
  | 0, _ => by simp [pigeonHolePrefix]
  | j + 1, hj => by
      have ih := pigeonHolePrefix_lt k a p j (Nat.le_of_succ_le hj)
      simp only [pigeonHolePrefix, Nat.pow_succ]
      split_ifs <;> omega

private theorem pigeonHole_lt (k : Nat) (a : Assignment ((2 * 2 ^ k) * k))
    (p : Fin (2 * 2 ^ k)) : pigeonHole k a p < 2 ^ k :=
  pigeonHolePrefix_lt k a p k (Nat.le_refl k)

private theorem pigeonHolePrefix_testBit (k : Nat) (a : Assignment ((2 * 2 ^ k) * k))
    (p : Fin (2 * 2 ^ k)) :
    ∀ j (hj : j ≤ k) (b : Nat) (hb : b < j),
      (pigeonHolePrefix k a p j hj).testBit b = a (bitGraphVar k p ⟨b, Nat.lt_of_lt_of_le hb hj⟩)
  | 0, _, _, hb => by omega
  | j + 1, hj, b, hb => by
      simp only [pigeonHolePrefix]
      set prev := pigeonHolePrefix k a p j (Nat.le_of_succ_le hj)
      have hprev_lt : prev < 2 ^ j := pigeonHolePrefix_lt k a p j (Nat.le_of_succ_le hj)
      by_cases hbj : b < j
      · have ih := pigeonHolePrefix_testBit k a p j (Nat.le_of_succ_le hj) b hbj
        cases ha : a (bitGraphVar k p ⟨j, hj⟩) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih
        | true =>
            simp only [↓reduceIte]
            have hpow : 2 ^ j = 2 ^ b * 2 ^ (j - b) := by
              rw [← Nat.pow_add]; congr 1; omega
            have heven : (2 ^ (j - b)) % 2 = 0 := by
              have hge : 1 ≤ j - b := by omega
              have hsplit : 2 ^ (j - b) = 2 * 2 ^ (j - b - 1) := by
                have hjb : j - b = (j - b - 1) + 1 := by omega
                conv_lhs => rw [hjb, Nat.pow_succ, Nat.mul_comm]
              rw [hsplit]; omega
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
            rw [hpow, Nat.add_mul_div_left prev _ (Nat.pow_pos (by omega : 0 < 2))]
            have hmod : (prev / 2 ^ b + 2 ^ (j - b)) % 2 = (prev / 2 ^ b) % 2 := by omega
            have h1 : 1 &&& (prev / 2 ^ b + 2 ^ (j - b)) = 1 &&& (prev / 2 ^ b) := by
              rw [Nat.and_comm 1, Nat.and_comm 1]
              simp only [Nat.and_one_is_mod, hmod]
            simpa only [Nat.testBit, Nat.shiftRight_eq_div_pow, h1] using ih
      · have hbe : b = j := by omega
        subst hbe
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        cases ha : a (bitGraphVar k p ⟨b, hj⟩) with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
              Nat.div_eq_of_lt hprev_lt]
            rfl
        | true =>
            simp only [↓reduceIte]
            have hdiv : (prev + 2 ^ b) / 2 ^ b = 1 := by
              rw [Nat.add_div_right prev (Nat.pow_pos (by omega : 0 < 2)),
                Nat.div_eq_of_lt hprev_lt]
            rw [hdiv]; rfl

/-- Single bit-graph collision clause `C_{p₁, p₂}^h` (width `2 * k`): asserts that pigeons `p₁`
and `p₂` do NOT both map to binary hole `h < 2 ^ k`. -/
def bitGraphCollisionClause (k : Nat) (p₁ p₂ : Fin (2 * 2 ^ k)) (h : Fin (2 ^ k)) :
    Clause ((2 * 2 ^ k) * k) :=
  (List.finRange k).flatMap fun b =>
    [⟨bitGraphVar k p₁ b, !h.val.testBit b.val⟩, ⟨bitGraphVar k p₂ b, !h.val.testBit b.val⟩]

/-- Bit-graph injective weak pigeonhole CNF `iWPHP^{2c}_c` (`c = 2 ^ k`, `C(2c, 2) * c` clauses
of width `2 * k`, BKT '14 p. 28). -/
def bitGraphIWPHPCNF (k : Nat) : CNF ((2 * 2 ^ k) * k) :=
  (List.finRange (2 * 2 ^ k)).flatMap fun p₁ =>
    ((List.finRange (2 * 2 ^ k)).filter fun p₂ => decide (p₁.val < p₂.val)).flatMap fun p₂ =>
      (List.finRange (2 ^ k)).map fun h => bitGraphCollisionClause k p₁ p₂ h

/-- Width of every clause in `bitGraphIWPHPCNF k` is at most `2 * k`. -/
theorem bitGraphIWPHPCNF_width (k : Nat) : cnfWidth (bitGraphIWPHPCNF k) ≤ 2 * k := by
  apply cnfWidth_le_of_all
  intro c hc
  rcases List.mem_flatMap.mp hc with ⟨p₁, _, hc1⟩
  rcases List.mem_flatMap.mp hc1 with ⟨p₂, _, hc2⟩
  rcases List.mem_map.mp hc2 with ⟨h, _, rfl⟩
  apply Nat.le_trans (clauseWidth_le_length _)
  have hlen : ∀ L : List (Fin k),
      (L.flatMap fun b =>
        ([⟨bitGraphVar k p₁ b, !h.val.testBit b.val⟩,
          ⟨bitGraphVar k p₂ b, !h.val.testBit b.val⟩] : List (Lit ((2 * 2 ^ k) * k)))).length =
      2 * L.length := by
    intro L; induction L with
    | nil => simp
    | cons b bs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
        omega
  simpa [bitGraphCollisionClause, List.length_finRange] using Nat.le_of_eq (hlen (List.finRange k))

/-- Partial assignment over `N` propositional variables. -/
abbrev PartialAssign (N : Nat) := Fin N → Option Bool

/-- Total completion of a partial assignment (defaulting unset variables to `false`). -/
def totalOf {N : Nat} (ρ : PartialAssign N) : Assignment N :=
  fun v => (ρ v).getD false

/-- Set variable `v` to `b` in partial assignment `ρ`. -/
def setBit {N : Nat} (ρ : PartialAssign N) (v : Fin N) (b : Bool) : PartialAssign N :=
  fun w => if w = v then some b else ρ w

/-- Exact integer count of extensions of `ρ` over the unset variable list `rem` satisfying `P`. -/
def countExt {N : Nat} (P : Assignment N → Bool) : PartialAssign N → List (Fin N) → Nat
  | ρ, [] => if P (totalOf ρ) then 1 else 0
  | ρ, v :: vs => countExt P (setBit ρ v false) vs + countExt P (setBit ρ v true) vs

private theorem setBit_comm {N : Nat} (ρ : PartialAssign N) {v w : Fin N} (hne : v ≠ w)
    (b₁ b₂ : Bool) : setBit (setBit ρ v b₁) w b₂ = setBit (setBit ρ w b₂) v b₁ := by
  funext u; simp only [setBit]
  by_cases huv : u = v
  · subst huv; simp [hne]
  · simp [huv]

private theorem countExt_perm {N : Nat} (P : Assignment N → Bool) :
    ∀ {vs₁ vs₂ : List (Fin N)}, vs₁.Perm vs₂ → vs₁.Nodup →
      ∀ ρ : PartialAssign N, countExt P ρ vs₁ = countExt P ρ vs₂ := by
  intro vs₁ vs₂ hperm
  induction hperm with
  | nil => intro _ _; rfl
  | cons x _ ih =>
      intro hnd ρ
      have hnd' := (List.nodup_cons.mp hnd).2
      simp only [countExt, ih hnd']
  | swap x y l =>
      intro hnd ρ
      obtain ⟨hx, hyl⟩ := List.nodup_cons.mp hnd
      have hne : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
      simp only [countExt]
      rw [setBit_comm ρ hne false false, setBit_comm ρ hne false true,
        setBit_comm ρ hne true false, setBit_comm ρ hne true true]
      omega
  | trans h12 h23 ih12 ih23 =>
      intro hnd ρ
      rw [ih12 hnd ρ, ih23 (h12.nodup_iff.mp hnd) ρ]

private theorem countExt_split_mem {N : Nat} (P : Assignment N → Bool) (ρ : PartialAssign N)
    {vs : List (Fin N)} (hnd : vs.Nodup) {v : Fin N} (hv : v ∈ vs) :
    countExt P ρ vs = countExt P (setBit ρ v false) (vs.erase v) +
      countExt P (setBit ρ v true) (vs.erase v) := by
  have hp : vs.Perm (v :: vs.erase v) := List.perm_cons_erase hv
  rw [countExt_perm P hp hnd ρ]; rfl

private theorem countExt_const_true {N : Nat} :
    ∀ (vs : List (Fin N)) (ρ : PartialAssign N), countExt (fun _ => true) ρ vs = 2 ^ vs.length
  | [], _ => by simp [countExt]
  | v :: vs, ρ => by
      simp only [countExt, countExt_const_true vs, List.length_cons, Nat.pow_succ]; omega

private theorem countExt_mono {N : Nat} {P Q : Assignment N → Bool}
    (h : ∀ a, P a = true → Q a = true) :
    ∀ (vs : List (Fin N)) (ρ : PartialAssign N), countExt P ρ vs ≤ countExt Q ρ vs
  | [], ρ => by
      simp only [countExt]
      cases hP : P (totalOf ρ) with
      | false => simp
      | true => simp [h _ hP]
  | v :: vs, ρ => by
      simp only [countExt]
      exact Nat.add_le_add (countExt_mono h vs _) (countExt_mono h vs _)

private theorem countExt_eq_two_pow_of_all {N : Nat} {P : Assignment N → Bool} :
    ∀ (vs : List (Fin N)) (ρ : PartialAssign N),
      (∀ a : Assignment N, (∀ w, w ∉ vs → a w = (ρ w).getD false) → P a = true) →
      countExt P ρ vs = 2 ^ vs.length
  | [], ρ, hall => by
      simp only [countExt, List.length_nil, Nat.pow_zero]
      have h1 : P (totalOf ρ) = true := hall (totalOf ρ) (fun _ _ => rfl)
      simp [h1]
  | v :: vs, ρ, hall => by
      simp only [countExt, List.length_cons, Nat.pow_succ]
      have hF : countExt P (setBit ρ v false) vs = 2 ^ vs.length := by
        apply countExt_eq_two_pow_of_all vs _ fun a ha => hall a fun w hw => ?_
        have hne : w ≠ v := fun h => hw (h ▸ List.mem_cons_self)
        have hnin : w ∉ vs := fun h => hw (List.mem_cons_of_mem v h)
        simpa [setBit, hne] using ha w hnin
      have hT : countExt P (setBit ρ v true) vs = 2 ^ vs.length := by
        apply countExt_eq_two_pow_of_all vs _ fun a ha => hall a fun w hw => ?_
        have hne : w ≠ v := fun h => hw (h ▸ List.mem_cons_self)
        have hnin : w ∉ vs := fun h => hw (List.mem_cons_of_mem v h)
        simpa [setBit, hne] using ha w hnin
      rw [hF, hT]; omega

private theorem countExt_append {N : Nat} (P : Assignment N → Bool) :
    ∀ (vs₁ vs₂ : List (Fin N)) (ρ : PartialAssign N) (K : Nat),
      (∀ ρ' : PartialAssign N, countExt P ρ' vs₂ = K) →
      countExt P ρ (vs₁ ++ vs₂) = K * 2 ^ vs₁.length
  | [], vs₂, ρ, K, hK => by simp [hK ρ]
  | v :: vs₁, vs₂, ρ, K, hK => by
      simp only [List.cons_append, countExt, countExt_append P vs₁ vs₂ _ K hK,
        List.length_cons, Nat.pow_succ]
      ring

private theorem bitGraphVar_inj (k : Nat) {p₁ p₂ : Fin (2 * 2 ^ k)} {b₁ b₂ : Fin k}
    (h : bitGraphVar k p₁ b₁ = bitGraphVar k p₂ b₂) : p₁ = p₂ ∧ b₁ = b₂ := by
  have hv := congrArg Fin.val h
  simp only [bitGraphVar] at hv
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) b₁.isLt
  have hdiv1 : (p₁.val * k + b₁.val) / k = p₁.val := by
    rw [Nat.mul_comm p₁.val k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt b₁.isLt, Nat.add_zero]
  have hdiv2 : (p₂.val * k + b₂.val) / k = p₂.val := by
    rw [Nat.mul_comm p₂.val k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt b₂.isLt, Nat.add_zero]
  have hp : p₁.val = p₂.val := by rw [← hdiv1, ← hdiv2, hv]
  rw [hp] at hv
  exact ⟨Fin.ext hp, Fin.ext (by omega)⟩

private theorem countExt_pigeon_target (k : Nat) (p : Fin (2 * 2 ^ k)) :
    ∀ (j : Nat) (hj : j ≤ k) (ρ : PartialAssign ((2 * 2 ^ k) * k)) (target : Nat),
      target < 2 ^ j →
      countExt (fun a => decide (pigeonHolePrefix k a p j hj = target)) ρ
        ((List.finRange j).map fun b => bitGraphVar k p ⟨b.val, Nat.lt_of_lt_of_le b.isLt hj⟩) = 1
  | 0, _, ρ, target, ht => by
      have h0 : target = 0 := by omega
      subst h0; simp [countExt, pigeonHolePrefix]
  | j + 1, hj, ρ, target, ht => by
      have hmap_snoc :
          ((List.finRange (j + 1)).map fun b =>
              bitGraphVar k p ⟨b.val, Nat.lt_of_lt_of_le b.isLt hj⟩) =
          ((List.finRange j).map fun b =>
              bitGraphVar k p ⟨b.val, Nat.lt_of_lt_of_le b.isLt (Nat.le_of_succ_le hj)⟩) ++
            [bitGraphVar k p ⟨j, hj⟩] := by
        rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
        rfl
      have hnd_snoc :
          (((List.finRange j).map fun b =>
              bitGraphVar k p ⟨b.val, Nat.lt_of_lt_of_le b.isLt (Nat.le_of_succ_le hj)⟩) ++
            [bitGraphVar k p ⟨j, hj⟩]).Nodup := by
        refine List.nodup_append.mpr ⟨(List.nodup_finRange j).map fun b₁ b₂ h =>
            Fin.ext (by have h2 := congrArg Fin.val (bitGraphVar_inj k h).2; exact h2),
          List.nodup_singleton _, fun x hx y hy heq => ?_⟩
        rw [List.mem_singleton.mp hy] at heq; subst heq
        rcases List.mem_map.mp hx with ⟨b, _, hb⟩
        have hval : b.val = j := congrArg Fin.val (bitGraphVar_inj k hb).2
        have := b.isLt; omega
      have hperm :
          (((List.finRange j).map fun b =>
              bitGraphVar k p ⟨b.val, Nat.lt_of_lt_of_le b.isLt (Nat.le_of_succ_le hj)⟩) ++
            [bitGraphVar k p ⟨j, hj⟩]).Perm
          (bitGraphVar k p ⟨j, hj⟩ ::
            (List.finRange j).map fun b =>
              bitGraphVar k p ⟨b.val, Nat.lt_of_lt_of_le b.isLt (Nat.le_of_succ_le hj)⟩) :=
        List.perm_append_singleton _ _
      rw [hmap_snoc, countExt_perm _ hperm hnd_snoc ρ]
      simp only [countExt]
      have hbit_indep : ∀ (bval : Bool) (ρ' : PartialAssign ((2 * 2 ^ k) * k)),
          ρ' (bitGraphVar k p ⟨j, hj⟩) = some bval →
          countExt (fun a => decide (pigeonHolePrefix k a p (j + 1) hj = target)) ρ'
            ((List.finRange j).map fun b =>
              bitGraphVar k p ⟨b.val, Nat.lt_of_lt_of_le b.isLt (Nat.le_of_succ_le hj)⟩) =
          if (if bval then 2 ^ j ≤ target else target < 2 ^ j) then 1 else 0 := by
        intro bval ρ' hρ'
        have hkeep : ∀ (L : List (Fin ((2 * 2 ^ k) * k))),
            bitGraphVar k p ⟨j, hj⟩ ∉ L →
            ∀ (ρ0 : PartialAssign ((2 * 2 ^ k) * k)), ρ0 (bitGraphVar k p ⟨j, hj⟩) = some bval →
            countExt (fun a => decide (pigeonHolePrefix k a p (j + 1) hj = target)) ρ0 L =
            countExt (fun a => decide (pigeonHolePrefix k a p j (Nat.le_of_succ_le hj) +
              (if bval then 2 ^ j else 0) = target)) ρ0 L := by
          intro L; induction L with
          | nil =>
              intro _ ρ0 h0
              simp only [countExt, pigeonHolePrefix, totalOf, h0, Option.getD_some]
          | cons u us ihu =>
              intro hnin ρ0 h0
              have hne : bitGraphVar k p ⟨j, hj⟩ ≠ u := fun h => hnin (h ▸ List.mem_cons_self)
              have hnin' : bitGraphVar k p ⟨j, hj⟩ ∉ us := fun h => hnin (List.mem_cons_of_mem _ h)
              simp only [countExt]
              rw [ihu hnin' (setBit ρ0 u false) (by simp [setBit, hne, h0]),
                ihu hnin' (setBit ρ0 u true) (by simp [setBit, hne, h0])]
        have hnin_j : bitGraphVar k p ⟨j, hj⟩ ∉
            ((List.finRange j).map fun b =>
              bitGraphVar k p ⟨b.val, Nat.lt_of_lt_of_le b.isLt (Nat.le_of_succ_le hj)⟩) := by
          intro hm; rcases List.mem_map.mp hm with ⟨b, _, hb⟩
          have hval : b.val = j := congrArg Fin.val (bitGraphVar_inj k hb).2
          have := b.isLt; omega
        rw [hkeep _ hnin_j ρ' hρ']
        cases bval with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            by_cases hlt : target < 2 ^ j
            · simp only [hlt, ↓reduceIte]
              exact countExt_pigeon_target k p j (Nat.le_of_succ_le hj) ρ' target hlt
            · simp only [hlt, ↓reduceIte]
              have hzero : ∀ (L : List (Fin ((2 * 2 ^ k) * k))) (ρ0 : PartialAssign ((2 * 2 ^ k) * k)),
                  countExt (fun a => decide (pigeonHolePrefix k a p j (Nat.le_of_succ_le hj) = target)) ρ0 L = 0 := by
                intro L; induction L with
                | nil =>
                    intro ρ0; simp only [countExt]
                    have := pigeonHolePrefix_lt k (totalOf ρ0) p j (Nat.le_of_succ_le hj)
                    have : decide (pigeonHolePrefix k (totalOf ρ0) p j (Nat.le_of_succ_le hj) = target) = false :=
                      decide_eq_false (by omega)
                    simp [this]
                | cons u us ihu => intro ρ0; simp only [countExt, ihu]
              exact hzero _ ρ'
        | true =>
            simp only [↓reduceIte]
            by_cases hge : 2 ^ j ≤ target
            · simp only [hge, ↓reduceIte]
              have hsub : target - 2 ^ j < 2 ^ j := by rw [Nat.pow_succ] at ht; omega
              have hpred : (fun a => decide (pigeonHolePrefix k a p j (Nat.le_of_succ_le hj) + 2 ^ j = target)) =
                  (fun a => decide (pigeonHolePrefix k a p j (Nat.le_of_succ_le hj) = target - 2 ^ j)) := by
                funext a; apply decide_eq_decide.mpr; omega
              rw [hpred]
              exact countExt_pigeon_target k p j (Nat.le_of_succ_le hj) ρ' (target - 2 ^ j) hsub
            · simp only [hge, ↓reduceIte]
              have hzero : ∀ (L : List (Fin ((2 * 2 ^ k) * k))) (ρ0 : PartialAssign ((2 * 2 ^ k) * k)),
                  countExt (fun a =>
                    decide (pigeonHolePrefix k a p j (Nat.le_of_succ_le hj) + 2 ^ j = target)) ρ0 L = 0 := by
                intro L; induction L with
                | nil =>
                    intro ρ0; simp only [countExt]
                    have hfl : decide
                        (pigeonHolePrefix k (totalOf ρ0) p j (Nat.le_of_succ_le hj) + 2 ^ j = target) = false :=
                      decide_eq_false (by omega)
                    simp [hfl]
                | cons u us ihu => intro ρ0; simp only [countExt, ihu]
              exact hzero _ ρ'
      rw [hbit_indep false _ (by simp [setBit]), hbit_indep true _ (by simp [setBit])]
      by_cases hlt : target < 2 ^ j
      · have hnot : ¬ (2 ^ j ≤ target) := by omega
        simp [hlt, hnot]
      · have hge : 2 ^ j ≤ target := by omega
        simp [hlt, hge]

/-- Exact collision-count identity for a fresh pigeon `p` (`p ≠ q`) whose `k` variables all lie in
`rem`: `countExt (hole(p) = hole(q)) ρ rem * 2 ^ k = 2 ^ rem.length`! -/
theorem countExt_fresh_pigeon_collision (k : Nat) (p q : Fin (2 * 2 ^ k)) (hne : p ≠ q)
    (ρ : PartialAssign ((2 * 2 ^ k) * k)) (rem : List (Fin ((2 * 2 ^ k) * k)))
    (hnd : rem.Nodup) (hsub : ∀ b : Fin k, bitGraphVar k p b ∈ rem) :
    countExt (fun a => decide (pigeonHole k a p = pigeonHole k a q)) ρ rem * 2 ^ k = 2 ^ rem.length := by
  let pv := pigeonVars k p
  let other := rem.filter fun v => decide (v ∉ pv)
  have hpv_nd : pv.Nodup :=
    (List.nodup_finRange k).map fun b₁ b₂ h => (bitGraphVar_inj k h).2
  have hpv_len : pv.length = k := by simp [pv, pigeonVars]
  have hperm : rem.Perm (other ++ pv) := by
    have hnd_rhs : (other ++ pv).Nodup := List.nodup_append.mpr
      ⟨hnd.filter _, hpv_nd, fun x hx y hy heq => by
        subst heq; exact (of_decide_eq_true (List.mem_filter.mp hx).2) hy⟩
    refine (List.perm_ext_iff_of_nodup hnd hnd_rhs).mpr fun v => ⟨fun hv => ?_, fun hv => ?_⟩
    · by_cases hpv : v ∈ pv
      · exact List.mem_append_right _ hpv
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hv, decide_eq_true hpv⟩)
    · rcases List.mem_append.mp hv with h1 | h2
      · exact (List.mem_filter.mp h1).1
      · rcases List.mem_map.mp h2 with ⟨b, _, rfl⟩; exact hsub b
  have hlen_eq : rem.length = other.length + k := by
    have := hperm.length_eq; rw [List.length_append, hpv_len] at this; exact this
  rw [countExt_perm _ hperm hnd ρ]
  have hinner : ∀ ρ' : PartialAssign ((2 * 2 ^ k) * k),
      countExt (fun a => decide (pigeonHole k a p = pigeonHole k a q)) ρ' pv = 1 := by
    intro ρ'
    set target := pigeonHole k (totalOf ρ') q
    have htarget_lt : target < 2 ^ k := pigeonHole_lt k (totalOf ρ') q
    have hq_const : ∀ (L : List (Fin ((2 * 2 ^ k) * k))),
        (∀ v ∈ L, ∀ b : Fin k, v ≠ bitGraphVar k q b) →
        ∀ ρ0 : PartialAssign ((2 * 2 ^ k) * k),
          pigeonHole k (totalOf ρ0) q = target →
          countExt (fun a => decide (pigeonHole k a p = pigeonHole k a q)) ρ0 L =
          countExt (fun a => decide (pigeonHole k a p = target)) ρ0 L := by
      intro L; induction L with
      | nil => intro _ ρ0 hq; simp [countExt, hq]
      | cons u us ihu =>
          intro hdisj ρ0 hq
          have hu_ne : ∀ b : Fin k, u ≠ bitGraphVar k q b := hdisj u List.mem_cons_self
          have hq_same : ∀ bv : Bool, pigeonHole k (totalOf (setBit ρ0 u bv)) q = target := fun bv => by
            rw [← hq]
            have hgen : ∀ j (hj : j ≤ k),
                pigeonHolePrefix k (totalOf (setBit ρ0 u bv)) q j hj =
                pigeonHolePrefix k (totalOf ρ0) q j hj := by
              intro j; induction j with
              | zero => intro _; rfl
              | succ j' ihj =>
                  intro hj; simp only [pigeonHolePrefix, ihj (Nat.le_of_succ_le hj)]
                  have hne_u : bitGraphVar k q ⟨j', hj⟩ ≠ u := Ne.symm (hu_ne ⟨j', hj⟩)
                  simp only [totalOf, setBit, hne_u, ↓reduceIte]; rfl
            exact hgen k (Nat.le_refl k)
          simp only [countExt]
          rw [ihu (fun v hv => hdisj v (List.mem_cons_of_mem _ hv)) _ (hq_same false),
            ihu (fun v hv => hdisj v (List.mem_cons_of_mem _ hv)) _ (hq_same true)]
    rw [hq_const pv (fun v hv b heq => by
          rcases List.mem_map.mp hv with ⟨b', _, rfl⟩
          exact hne (bitGraphVar_inj k heq).1) ρ' rfl]
    exact countExt_pigeon_target k p k (Nat.le_refl k) ρ' target htarget_lt
  rw [countExt_append _ other pv ρ 1 hinner, Nat.one_mul, hlen_eq, Nat.pow_add]

/-- Collision-potential sum over all unordered pairs `{p₁, p₂}` in a duplicate-free touched-pigeon
list `Q : List (Fin (2 * 2 ^ k))`. -/
def collisionPot (k : Nat) (ρ : PartialAssign ((2 * 2 ^ k) * k))
    (rem : List (Fin ((2 * 2 ^ k) * k))) : List (Fin (2 * 2 ^ k)) → Nat
  | [] => 0
  | p :: ps =>
      (ps.map fun q => countExt (fun a => decide (pigeonHole k a p = pigeonHole k a q)) ρ rem).sum +
        collisionPot k ρ rem ps

private theorem collisionPot_split_mem (k : Nat) (ρ : PartialAssign ((2 * 2 ^ k) * k))
    {rem : List (Fin ((2 * 2 ^ k) * k))} (hnd : rem.Nodup) {v : Fin ((2 * 2 ^ k) * k)}
    (hv : v ∈ rem) :
    ∀ Q : List (Fin (2 * 2 ^ k)),
      collisionPot k (setBit ρ v false) (rem.erase v) Q +
        collisionPot k (setBit ρ v true) (rem.erase v) Q = collisionPot k ρ rem Q
  | [] => rfl
  | p :: ps => by
      simp only [collisionPot]
      have hih := collisionPot_split_mem k ρ hnd hv ps
      have hsum : ∀ L : List (Fin (2 * 2 ^ k)),
          (L.map fun q => countExt (fun a => decide (pigeonHole k a p = pigeonHole k a q))
            (setBit ρ v false) (rem.erase v)).sum +
          (L.map fun q => countExt (fun a => decide (pigeonHole k a p = pigeonHole k a q))
            (setBit ρ v true) (rem.erase v)).sum =
          (L.map fun q => countExt (fun a => decide (pigeonHole k a p = pigeonHole k a q)) ρ rem).sum := by
        intro L; induction L with
        | nil => simp
        | cons q qs ihq =>
            simp only [List.map_cons, List.sum_cons]
            have h1 := countExt_split_mem (fun a => decide (pigeonHole k a p = pigeonHole k a q)) ρ hnd hv
            omega
      have h1 := hsum ps; omega

private theorem collisionPot_ge_pair (k : Nat) (ρ : PartialAssign ((2 * 2 ^ k) * k))
    (rem : List (Fin ((2 * 2 ^ k) * k))) {p₁ p₂ : Fin (2 * 2 ^ k)} (hne : p₁ ≠ p₂) :
    ∀ Q : List (Fin (2 * 2 ^ k)), p₁ ∈ Q → p₂ ∈ Q →
      countExt (fun a => decide (pigeonHole k a p₁ = pigeonHole k a p₂)) ρ rem ≤
        collisionPot k ρ rem Q
  | [], h1, _ => nomatch h1
  | q :: qs, h1, h2 => by
      simp only [collisionPot]
      have hmem_le : ∀ (p : Fin (2 * 2 ^ k)) (L : List (Fin (2 * 2 ^ k))) (r : Fin (2 * 2 ^ k)),
          r ∈ L →
          countExt (fun a => decide (pigeonHole k a p = pigeonHole k a r)) ρ rem ≤
            (L.map fun x => countExt (fun a => decide (pigeonHole k a p = pigeonHole k a x)) ρ rem).sum := by
        intro p L r hr; induction L with
        | nil => cases hr
        | cons x xs ihx =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hr with rfl | hr'
            · omega
            · have := ihx hr'; omega
      rcases List.mem_cons.mp h1 with rfl | h1'
      · rcases List.mem_cons.mp h2 with heq | h2'
        · exact absurd heq.symm hne
        · have := hmem_le p₁ qs p₂ h2'; omega
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · have hsymm : (fun a => decide (pigeonHole k a p₁ = pigeonHole k a p₂)) =
              (fun a => decide (pigeonHole k a p₂ = pigeonHole k a p₁)) := by
            funext a; apply decide_eq_decide.mpr; exact eq_comm
          rw [hsymm]; have := hmem_le p₂ qs p₁ h1'; omega
        · have := collisionPot_ge_pair k ρ rem hne qs h1' h2'; omega

/-- Main martingale tree-induction inequality over live `PNP.PigeonholeTreeResolution.TreeResTree`:
tracks both the remaining variable-query budget `s` and the remaining distinct-pigeon budget `mRem`
simultaneously, yielding BOTH the general `TreeResTree` bound (`mRem = s`, `2 * L * (L - 1) < c`)
AND the pigeon-budgeted bound (`mRem = m`, `2 * m * (m - 1) < c`) from ONE single proof! -/
theorem bkt14_bitgraph_treelike_martingale (k : Nat) (hk : 1 ≤ k)
    (B : CNF ((2 * 2 ^ k) * k)) :
    ∀ (t : TreeResTree ((2 * 2 ^ k) * k)),
      t.isValid (bitGraphIWPHPCNF k ++ B) = true →
      ∀ (s : Nat) (Q : List (Fin (2 * 2 ^ k))) (ρ : PartialAssign ((2 * 2 ^ k) * k))
        (rem : List (Fin ((2 * 2 ^ k) * k))),
        Q.Nodup → rem.Nodup →
        (∀ v : Fin ((2 * 2 ^ k) * k), (ρ v = none ↔ v ∈ rem)) →
        (∀ v : Fin ((2 * 2 ^ k) * k), ρ v ≠ none → bitGraphPigeonOf k hk v ∈ Q) →
        (∀ l ∈ t.rootClause, ρ l.var = some (!l.sign)) →
        s ≤ rem.length →
        2 ^ k * 2 ^ rem.length ≤
          2 ^ k * t.leaves * 2 ^ (rem.length - s) +
          2 ^ k * countExt (fun a => !CNF.eval B a) ρ rem +
          2 ^ k * collisionPot k ρ rem Q +
          ((Q.length + s) * (Q.length + s - 1) / 2 - Q.length * (Q.length - 1) / 2) *
            2 ^ rem.length := by
  intro t
  induction t with
  | leaf cl =>
      intro hv s Q ρ rem _ _ hrem hQ hfl _
      have hcl_mem : cl ∈ bitGraphIWPHPCNF k ++ B := of_decide_eq_true hv
      rcases List.mem_append.mp hcl_mem with hA | hB
      · -- `cl ∈ bitGraphIWPHPCNF k`: both pigeons `p₁ < p₂` are fixed in `ρ` (hence in `Q`) and collide!
        rcases List.mem_flatMap.mp hA with ⟨p₁, _, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨p₂, hp₂_f, h2⟩
        have hlt : p₁.val < p₂.val := of_decide_eq_true (List.mem_filter.mp hp₂_f).2
        have hne : p₁ ≠ p₂ := fun heq => by rw [heq] at hlt; omega
        rcases List.mem_map.mp h2 with ⟨h, _, rfl⟩
        have hb0 : 0 < k := hk
        have hmem_b : ∀ (p : Fin (2 * 2 ^ k)) (b : Fin k),
            (p = p₁ ∨ p = p₂) →
            ⟨bitGraphVar k p b, !h.val.testBit b.val⟩ ∈ bitGraphCollisionClause k p₁ p₂ h := by
          intro p b hor
          refine List.mem_flatMap.mpr ⟨b, List.mem_finRange b, ?_⟩
          rcases hor with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self
        have hp₁Q : p₁ ∈ Q := by
          have hf := hfl _ (hmem_b p₁ ⟨0, hb0⟩ (Or.inl rfl))
          have hpg := hQ (bitGraphVar k p₁ ⟨0, hb0⟩) (by rw [hf]; simp)
          have hdiv : bitGraphPigeonOf k hk (bitGraphVar k p₁ ⟨0, hb0⟩) = p₁ := by
            apply Fin.ext; simp only [bitGraphPigeonOf, bitGraphVar, Nat.add_zero]
            exact Nat.mul_div_cancel p₁.val hk
          rwa [hdiv] at hpg
        have hp₂Q : p₂ ∈ Q := by
          have hf := hfl _ (hmem_b p₂ ⟨0, hb0⟩ (Or.inr rfl))
          have hpg := hQ (bitGraphVar k p₂ ⟨0, hb0⟩) (by rw [hf]; simp)
          have hdiv : bitGraphPigeonOf k hk (bitGraphVar k p₂ ⟨0, hb0⟩) = p₂ := by
            apply Fin.ext; simp only [bitGraphPigeonOf, bitGraphVar, Nat.add_zero]
            exact Nat.mul_div_cancel p₂.val hk
          rwa [hdiv] at hpg
        have hall_coll : countExt (fun a => decide (pigeonHole k a p₁ = pigeonHole k a p₂)) ρ rem =
            2 ^ rem.length := by
          apply countExt_eq_two_pow_of_all rem ρ
          intro a ha
          have hbits : ∀ (p : Fin (2 * 2 ^ k)) (b : Fin k), (p = p₁ ∨ p = p₂) →
              a (bitGraphVar k p b) = h.val.testBit b.val := by
            intro p b hor
            have hρb := hfl _ (hmem_b p b hor)
            have hnin : bitGraphVar k p b ∉ rem := fun hm => by
              have := (hrem _).mpr hm; rw [hρb] at this; cases this
            have hav := ha (bitGraphVar k p b) hnin
            rw [hρb, Option.getD_some, Bool.not_not] at hav; exact hav
          have hEqP : ∀ (p : Fin (2 * 2 ^ k)), (p = p₁ ∨ p = p₂) → pigeonHole k a p = h.val := by
            intro p hor
            apply Nat.eq_of_testBit_eq
            intro b
            by_cases hbk : b < k
            · rw [pigeonHole, pigeonHolePrefix_testBit k a p k (Nat.le_refl k) b hbk]
              exact hbits p ⟨b, hbk⟩ hor
            · have h1 : (pigeonHole k a p).testBit b = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pigeonHole_lt k a p)
                  (Nat.pow_le_pow_right (by omega) (by omega)))
              have h2 : h.val.testBit b = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.isLt
                  (Nat.pow_le_pow_right (by omega) (by omega)))
              rw [h1, h2]
          rw [hEqP p₁ (Or.inl rfl), hEqP p₂ (Or.inr rfl)]; exact decide_eq_true rfl
        have hpot := collisionPot_ge_pair k ρ rem hne Q hp₁Q hp₂Q
        rw [hall_coll] at hpot
        have hmul := Nat.mul_le_mul_left (2 ^ k) hpot
        omega
      · -- `cl ∈ B`: every extension of `ρ` falsifies `cl`, hence falsifies `B`!
        have hall_B : countExt (fun a => !CNF.eval B a) ρ rem = 2 ^ rem.length := by
          apply countExt_eq_two_pow_of_all rem ρ
          intro a ha
          have hcl_fl : Clause.eval cl a = false := by
            cases hce : Clause.eval cl a with
            | false => rfl
            | true =>
                exfalso
                obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff cl a).mp hce
                have hρl := hfl l hl
                have hnin : l.var ∉ rem := fun hm => by
                  have := (hrem l.var).mpr hm; rw [hρl] at this; cases this
                have hav := ha l.var hnin
                rw [hρl, Option.getD_some] at hav
                simp only [Lit.eval, hav] at hlev
                cases l.sign <;> simp at hlev
          have hBfl : CNF.eval B a = false := by
            cases hbe : CNF.eval B a with
            | false => rfl
            | true =>
                have := (CNF.eval_eq_true_iff B a).mp hbe cl hB
                rw [hcl_fl] at this; cases this
          simp [hBfl]
        rw [hall_B]; omega
  | resolve v cl l r ihL ihR =>
      intro hv s Q ρ rem hQnd hrem_nd hrem hQ hfl hs_le
      cases s with
      | zero =>
          simp only [Nat.sub_zero]
          have hpos : 1 ≤ (TreeResTree.resolve v cl l r).leaves := by
            simp only [TreeResTree.leaves]
            have hlp : ∀ u : TreeResTree ((2 * 2 ^ k) * k), 1 ≤ u.leaves := by
              intro u; induction u with
              | leaf _ => exact Nat.le_refl 1
              | resolve _ _ _ _ il ir => simp only [TreeResTree.leaves]; omega
            have := hlp l; omega
          have h1 : 2 ^ k * 1 ≤ 2 ^ k * (TreeResTree.resolve v cl l r).leaves :=
            Nat.mul_le_mul_left _ hpos
          have h2 := Nat.mul_le_mul_right (2 ^ rem.length) h1
          rw [Nat.mul_one] at h2; omega
      | succ s' =>
          simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true] at hv
          obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := hv
          cases hρv : ρ v with
          | some b₀ =>
              -- Variable `v` is already fixed in `ρ`: move directly to the falsified child!
              cases b₀ with
              | false =>
                  have hflL : ∀ lt ∈ l.rootClause, ρ lt.var = some (!lt.sign) := fun lt hlt => by
                    rcases hsubL lt hlt with rfl | hcl
                    · exact hρv
                    · exact hfl lt hcl
                  have h1 := ihL hlv (s' + 1) Q ρ rem hQnd hrem_nd hrem hQ hflL hs_le
                  have hlv_le : l.leaves ≤ (TreeResTree.resolve v cl l r).leaves := by
                    simp [TreeResTree.leaves]
                  have hmul := Nat.mul_le_mul_right (2 ^ (rem.length - (s' + 1)))
                    (Nat.mul_le_mul_left (2 ^ k) hlv_le)
                  omega
              | true =>
                  have hflR : ∀ lt ∈ r.rootClause, ρ lt.var = some (!lt.sign) := fun lt hlt => by
                    rcases hsubR lt hlt with rfl | hcl
                    · exact hρv
                    · exact hfl lt hcl
                  have h1 := ihR hrv (s' + 1) Q ρ rem hQnd hrem_nd hrem hQ hflR hs_le
                  have hrv_le : r.leaves ≤ (TreeResTree.resolve v cl l r).leaves := by
                    simp [TreeResTree.leaves]
                  have hmul := Nat.mul_le_mul_right (2 ^ (rem.length - (s' + 1)))
                    (Nat.mul_le_mul_left (2 ^ k) hrv_le)
                  omega
          | none =>
              -- Unfixed variable `v ∈ rem`: branch `ρ₀ := ρ[v:=false]` (left) and `ρ₁ := ρ[v:=true]` (right)!
              have hv_rem : v ∈ rem := (hrem v).mp hρv
              let rem' := rem.erase v
              have hrem'_nd : rem'.Nodup := hrem_nd.erase v
              have hrem'_len : rem'.length + 1 = rem.length := by
                have hlen : rem'.length = rem.length - 1 := List.length_erase_of_mem hv_rem
                have hpos : 0 < rem.length := List.length_pos_of_mem hv_rem
                omega
              have hsub_eq : rem'.length - s' = rem.length - (s' + 1) := by omega
              have hpow_rem : 2 ^ rem.length = 2 ^ rem'.length + 2 ^ rem'.length := by
                rw [← hrem'_len, Nat.pow_succ]; omega
              have hrem_set : ∀ bv : Bool, ∀ w : Fin ((2 * 2 ^ k) * k),
                  setBit ρ v bv w = none ↔ w ∈ rem' := fun bv w => by
                simp only [setBit]
                by_cases hwv : w = v
                · subst hwv; simp [rem', hrem_nd.not_mem_erase]
                · simp only [hwv, ↓reduceIte, hrem w]
                  exact (List.mem_erase_of_ne hwv).symm
              have hflL : ∀ lt ∈ l.rootClause, setBit ρ v false lt.var = some (!lt.sign) := fun lt hlt => by
                rcases hsubL lt hlt with rfl | hcl
                · simp [setBit]
                · have hρlt := hfl lt hcl
                  have hne : lt.var ≠ v := fun h => by rw [h, hρv] at hρlt; cases hρlt
                  simp [setBit, hne, hρlt]
              have hflR : ∀ lt ∈ r.rootClause, setBit ρ v true lt.var = some (!lt.sign) := fun lt hlt => by
                rcases hsubR lt hlt with rfl | hcl
                · simp [setBit]
                · have hρlt := hfl lt hcl
                  have hne : lt.var ≠ v := fun h => by rw [h, hρv] at hρlt; cases hρlt
                  simp [setBit, hne, hρlt]
              have hB_split := countExt_split_mem (fun a => !CNF.eval B a) ρ hrem_nd hv_rem
              set p := bitGraphPigeonOf k hk v
              by_cases hpQ : p ∈ Q
              · have hQ_set : ∀ bv : Bool, ∀ w, setBit ρ v bv w ≠ none → bitGraphPigeonOf k hk w ∈ Q := by
                  intro bv w hw; simp only [setBit] at hw
                  by_cases hwv : w = v
                  · subst hwv; exact hpQ
                  · simp only [hwv, ↓reduceIte] at hw; exact hQ w hw
                have hL := ihL hlv s' Q (setBit ρ v false) rem' hQnd hrem'_nd (hrem_set false)
                  (hQ_set false) hflL (by omega)
                have hR := ihR hrv s' Q (setBit ρ v true) rem' hQnd hrem'_nd (hrem_set true)
                  (hQ_set true) hflR (by omega)
                have hcoll := collisionPot_split_mem k ρ hrem_nd hv_rem Q
                have hbud_le : (Q.length + s') * (Q.length + s' - 1) / 2 - Q.length * (Q.length - 1) / 2 ≤
                    (Q.length + (s' + 1)) * (Q.length + (s' + 1) - 1) / 2 - Q.length * (Q.length - 1) / 2 := by
                  apply Nat.sub_le_sub_right
                  apply Nat.div_le_div_right
                  exact Nat.mul_le_mul (by omega) (by omega)
                rw [hsub_eq] at hL hR
                have hleaves_add :
                    2 ^ k * l.leaves * 2 ^ (rem.length - (s' + 1)) +
                    2 ^ k * r.leaves * 2 ^ (rem.length - (s' + 1)) =
                    2 ^ k * (TreeResTree.resolve v cl l r).leaves * 2 ^ (rem.length - (s' + 1)) := by
                  simp only [TreeResTree.leaves]; ring
                have hbud_add :
                    ((Q.length + s') * (Q.length + s' - 1) / 2 - Q.length * (Q.length - 1) / 2) *
                      2 ^ rem'.length +
                    ((Q.length + s') * (Q.length + s' - 1) / 2 - Q.length * (Q.length - 1) / 2) *
                      2 ^ rem'.length ≤
                    ((Q.length + (s' + 1)) * (Q.length + (s' + 1) - 1) / 2 - Q.length * (Q.length - 1) / 2) *
                      2 ^ rem.length := by
                  rw [← Nat.mul_add, ← hpow_rem]; exact Nat.mul_le_mul_right _ hbud_le
                have hB_add : 2 ^ k * countExt (fun a => !CNF.eval B a) (setBit ρ v false) rem' +
                    2 ^ k * countExt (fun a => !CNF.eval B a) (setBit ρ v true) rem' =
                    2 ^ k * countExt (fun a => !CNF.eval B a) ρ rem := by
                  rw [← Nat.mul_add, ← hB_split]
                have hC_add : 2 ^ k * collisionPot k (setBit ρ v false) rem' Q +
                    2 ^ k * collisionPot k (setBit ρ v true) rem' Q =
                    2 ^ k * collisionPot k ρ rem Q := by
                  rw [← Nat.mul_add, hcoll]
                have hLHS : 2 ^ k * 2 ^ rem'.length + 2 ^ k * 2 ^ rem'.length = 2 ^ k * 2 ^ rem.length := by
                  rw [← Nat.mul_add, ← hpow_rem]
                omega
              · -- Fresh pigeon `p ∉ Q`! Add `p` to `Q`: `Q' = p :: Q`, `|Q'| + s' = |Q| + (s' + 1)`!
                have hQ'nd : (p :: Q).Nodup := List.nodup_cons.mpr ⟨hpQ, hQnd⟩
                have hQ'_set : ∀ bv : Bool, ∀ w, setBit ρ v bv w ≠ none → bitGraphPigeonOf k hk w ∈ p :: Q := by
                  intro bv w hw; simp only [setBit] at hw
                  by_cases hwv : w = v
                  · subst hwv; exact List.mem_cons_self
                  · simp only [hwv, ↓reduceIte] at hw; exact List.mem_cons_of_mem p (hQ w hw)
                have hL := ihL hlv s' (p :: Q) (setBit ρ v false) rem' hQ'nd hrem'_nd (hrem_set false)
                  (hQ'_set false) hflL (by omega)
                have hR := ihR hrv s' (p :: Q) (setBit ρ v true) rem' hQ'nd hrem'_nd (hrem_set true)
                  (hQ'_set true) hflR (by omega)
                -- All `k` bits of fresh pigeon `p` lie in `rem` (since `p ∉ Q`), so adding `p` adds
                -- EXACTLY `|Q| * 2 ^ rem.length` to `2 ^ k * collisionPot`!
                have hp_rem : ∀ b : Fin k, bitGraphVar k p b ∈ rem := fun b => by
                  apply (hrem _).mp
                  cases hρb : ρ (bitGraphVar k p b) with
                  | none => rfl
                  | some _ =>
                      exfalso
                      have hpg := hQ (bitGraphVar k p b) (by rw [hρb]; simp)
                      have hdiv : bitGraphPigeonOf k hk (bitGraphVar k p b) = p := by
                        apply Fin.ext; simp only [bitGraphPigeonOf, bitGraphVar]
                        rw [Nat.mul_comm p.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
                      rw [hdiv] at hpg; exact hpQ hpg
                have hcoll' : 2 ^ k * collisionPot k (setBit ρ v false) rem' (p :: Q) +
                    2 ^ k * collisionPot k (setBit ρ v true) rem' (p :: Q) =
                    2 ^ k * collisionPot k ρ rem Q + Q.length * 2 ^ rem.length := by
                  rw [← Nat.mul_add, collisionPot_split_mem k ρ hrem_nd hv_rem (p :: Q)]
                  simp only [collisionPot, Nat.mul_add]
                  have hnew : 2 ^ k * (Q.map fun q =>
                      countExt (fun a => decide (pigeonHole k a p = pigeonHole k a q)) ρ rem).sum =
                      Q.length * 2 ^ rem.length := by
                    have hgen : ∀ L : List (Fin (2 * 2 ^ k)), p ∉ L →
                        2 ^ k * (L.map fun q =>
                          countExt (fun a => decide (pigeonHole k a p = pigeonHole k a q)) ρ rem).sum =
                        L.length * 2 ^ rem.length := by
                      intro L; induction L with
                      | nil => intro _; simp
                      | cons q qs ihq =>
                          intro hnin
                          have hne : p ≠ q := fun h => hnin (h ▸ List.mem_cons_self)
                          have h1 := countExt_fresh_pigeon_collision k p q hne ρ rem hrem_nd hp_rem
                          have h2 := ihq (fun hm => hnin (List.mem_cons_of_mem _ hm))
                          simp only [List.map_cons, List.sum_cons, Nat.mul_add, List.length_cons]
                          rw [Nat.mul_comm (2 ^ k), h1, h2, Nat.add_mul, Nat.one_mul, Nat.add_comm]
                    exact hgen Q hpQ
                  rw [hnew, Nat.add_comm]
                -- Exact triangular-number telescope: `|Q| + (T(|Q| + s' + 1) - T(|Q| + 1)) = T(|Q| + s' + 1) - T(|Q|)`!
                have htri_step : ∀ n : Nat, (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
                  intro n; cases n with
                  | zero => simp
                  | succ n' =>
                      have h1 : (n' + 2) * (n' + 1) = (n' + 1) * n' + 2 * (n' + 1) := by ring
                      rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]; simp
                have htri_le : Q.length * (Q.length - 1) / 2 + Q.length ≤
                    (Q.length + (s' + 1)) * (Q.length + (s' + 1) - 1) / 2 := by
                  rw [← htri_step Q.length]
                  apply Nat.div_le_div_right
                  exact Nat.mul_le_mul (by omega) (by omega)
                have hbud_eq :
                    Q.length +
                      (((p :: Q).length + s') * ((p :: Q).length + s' - 1) / 2 -
                        (p :: Q).length * ((p :: Q).length - 1) / 2) =
                    (Q.length + (s' + 1)) * (Q.length + (s' + 1) - 1) / 2 -
                      Q.length * (Q.length - 1) / 2 := by
                  simp only [List.length_cons, Nat.add_sub_cancel]
                  have h1 : Q.length + 1 + s' = Q.length + (s' + 1) := by omega
                  rw [h1, htri_step Q.length]; omega
                rw [hsub_eq] at hL hR
                have hleaves_add :
                    2 ^ k * l.leaves * 2 ^ (rem.length - (s' + 1)) +
                    2 ^ k * r.leaves * 2 ^ (rem.length - (s' + 1)) =
                    2 ^ k * (TreeResTree.resolve v cl l r).leaves * 2 ^ (rem.length - (s' + 1)) := by
                  simp only [TreeResTree.leaves]; ring
                have hB_add : 2 ^ k * countExt (fun a => !CNF.eval B a) (setBit ρ v false) rem' +
                    2 ^ k * countExt (fun a => !CNF.eval B a) (setBit ρ v true) rem' =
                    2 ^ k * countExt (fun a => !CNF.eval B a) ρ rem := by
                  rw [← Nat.mul_add, ← hB_split]
                have hLHS : 2 ^ k * 2 ^ rem'.length + 2 ^ k * 2 ^ rem'.length = 2 ^ k * 2 ^ rem.length := by
                  rw [← Nat.mul_add, ← hpow_rem]
                have hbud_comb :
                    Q.length * 2 ^ rem.length +
                    ((((p :: Q).length + s') * ((p :: Q).length + s' - 1) / 2 -
                        (p :: Q).length * ((p :: Q).length - 1) / 2) * 2 ^ rem'.length +
                     (((p :: Q).length + s') * ((p :: Q).length + s' - 1) / 2 -
                        (p :: Q).length * ((p :: Q).length - 1) / 2) * 2 ^ rem'.length) =
                    ((Q.length + (s' + 1)) * (Q.length + (s' + 1) - 1) / 2 -
                      Q.length * (Q.length - 1) / 2) * 2 ^ rem.length := by
                  rw [← Nat.mul_add, ← hpow_rem, ← Nat.add_mul, hbud_eq]
                omega

/-- **Bit-Graph `iWPHP^{2c}_c` Treelike Random Resolution Lower Bound
(`bkt14_bitgraph_iwphp_treelike_randRes_lb`, BKT '14 pp. 28–29):**
For EVERY `k ≥ 1`, `c = 2 ^ k`, `N = (2 * c) * k`, EVERY auxiliary CNF `B : CNF N` falsified on
fewer than `1 / 4` of `{0, 1}^N` (`4 * countExt (!CNF.eval B) (fun _ => none) (List.finRange N) < 2 ^ N`),
EVERY step budget `L` (`1 ≤ L ≤ N`) with `2 * L * (L - 1) < c`, and EVERY valid treelike resolution
refutation `Π : TreeResTree N` of `bitGraphIWPHPCNF k ++ B` with `Π.rootClause = []`:
`2 ^ (L - 1) ≤ Π.leaves ∧ Π.leaves ≤ Π.size`! -/
theorem bkt14_bitgraph_iwphp_treelike_randRes_lb (k L : Nat) (hk : 1 ≤ k) (hL1 : 1 ≤ L)
    (hLN : L ≤ (2 * 2 ^ k) * k) (hL_coll : 2 * L * (L - 1) < 2 ^ k)
    (B : CNF ((2 * 2 ^ k) * k))
    (hB_err : 4 * countExt (fun a => !CNF.eval B a) (fun _ => none)
      (List.finRange ((2 * 2 ^ k) * k)) < 2 ^ ((2 * 2 ^ k) * k))
    (pi : TreeResTree ((2 * 2 ^ k) * k))
    (hvalid : pi.isValid (bitGraphIWPHPCNF k ++ B) = true)
    (hnil : pi.rootClause = []) :
    2 ^ (L - 1) ≤ pi.leaves ∧ pi.leaves ≤ pi.size := by
  let N := (2 * 2 ^ k) * k
  let c := 2 ^ k
  have hc_pos : 0 < c := Nat.pow_pos (by omega)
  have hm := bkt14_bitgraph_treelike_martingale k hk B pi hvalid L [] (fun _ => none)
    (List.finRange N) List.nodup_nil (List.nodup_finRange N)
    (fun v => ⟨fun _ => List.mem_finRange v, fun _ => rfl⟩)
    (fun _ h => absurd rfl h) (by rw [hnil]; intro _ h; cases h) (by simpa [List.length_finRange] using hLN)
  simp only [List.length_finRange, List.length_nil, Nat.zero_add, Nat.zero_mul, Nat.zero_div,
    Nat.sub_zero, collisionPot, Nat.mul_zero, Nat.add_zero] at hm
  have hcoll_4 : 4 * (L * (L - 1) / 2) < c := by
    have h1 : 2 * (L * (L - 1) / 2) ≤ L * (L - 1) := Nat.mul_div_le _ 2
    have h2 : 2 * (L * (L - 1)) = 2 * L * (L - 1) := (Nat.mul_assoc 2 L (L - 1)).symm
    omega
  have htermB : 4 * (c * countExt (fun a => !CNF.eval B a) (fun _ => none) (List.finRange N)) <
      c * 2 ^ N := by
    have h1 := Nat.mul_lt_mul_of_pos_left hB_err hc_pos
    have hcomm : 4 * (c * countExt (fun a => !CNF.eval B a) (fun _ => none) (List.finRange N)) =
        c * (4 * countExt (fun a => !CNF.eval B a) (fun _ => none) (List.finRange N)) := by ring
    rw [hcomm]; exact h1
  have htermC : 4 * (L * (L - 1) / 2 * 2 ^ N) < c * 2 ^ N := by
    have h2N : 0 < 2 ^ N := Nat.pow_pos (by omega)
    have h1 := Nat.mul_lt_mul_of_pos_right hcoll_4 h2N
    have hcomm : 4 * (L * (L - 1) / 2 * 2 ^ N) = 4 * (L * (L - 1) / 2) * 2 ^ N := by ring
    rw [hcomm]; exact h1
  have hsurv : 2 * (c * 2 ^ N) ≤ 4 * (c * pi.leaves * 2 ^ (N - L)) := by
    change c * 2 ^ N ≤ c * pi.leaves * 2 ^ (N - L) +
      c * countExt (fun a => !CNF.eval B a) (fun _ => none) (List.finRange N) +
      L * (L - 1) / 2 * 2 ^ N at hm
    omega
  have hsplit_pow : 2 ^ N = 2 ^ L * 2 ^ (N - L) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
    have : L = (L - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
  rw [hsplit_pow, h2L] at hsurv
  have hfactor : 2 ^ (L - 1) * (4 * (c * 2 ^ (N - L))) ≤ pi.leaves * (4 * (c * 2 ^ (N - L))) := by
    have hL_eq : 2 * (c * (2 * 2 ^ (L - 1) * 2 ^ (N - L))) = 2 ^ (L - 1) * (4 * (c * 2 ^ (N - L))) := by ring
    have hR_eq : 4 * (c * pi.leaves * 2 ^ (N - L)) = pi.leaves * (4 * (c * 2 ^ (N - L))) := by ring
    rw [← hL_eq, ← hR_eq]; exact hsurv
  have hpos_f : 0 < 4 * (c * 2 ^ (N - L)) :=
    Nat.mul_pos (by omega) (Nat.mul_pos hc_pos (Nat.pow_pos (by omega)))
  exact ⟨Nat.le_of_mul_le_mul_right hfactor hpos_f, pi.leaves_le_size⟩

/-- Helper: for every `k ≥ 18`, `2 * k * k < 2 ^ (k - 2 * (k / 4))`. -/
private theorem bkt14_two_k_sq_lt_pow (k : Nat) (hk : 18 ≤ k) :
    2 * k * k < 2 ^ (k - 2 * (k / 4)) := by
  have hstep4 : ∀ q r : Nat, r < 4 →
      2 * (4 * q + r + 18) * (4 * q + r + 18) <
        2 ^ ((4 * q + r + 18) - 2 * ((4 * q + r + 18) / 4)) := by
    intro q; induction q with
    | zero =>
        intro r hr
        match r with
        | 0 => decide
        | 1 => decide
        | 2 => decide
        | 3 => decide
        | _ + 4 => omega
    | succ q' ih =>
        intro r hr
        have hih := ih r hr
        have hsub : (4 * (q' + 1) + r + 18) - 2 * ((4 * (q' + 1) + r + 18) / 4) =
            ((4 * q' + r + 18) - 2 * ((4 * q' + r + 18) / 4)) + 2 := by omega
        rw [hsub, Nat.pow_add]
        let x := 4 * q' + r + 18
        have hquad : 2 * (x + 4) * (x + 4) ≤ 2 * x * x * 4 := by
          have h1 : 16 * x + 32 ≤ 6 * x * x :=
            Nat.le_trans (show 16 * x + 32 ≤ 18 * x by omega)
              (Nat.mul_le_mul_right x (show 18 ≤ 6 * x by omega))
          have hexp : 2 * (x + 4) * (x + 4) = 2 * x * x + (16 * x + 32) := by ring
          have hrhs : 2 * x * x * 4 = 2 * x * x + 6 * x * x := by ring
          rw [hexp, hrhs]
          exact Nat.add_le_add_left h1 (2 * x * x)
        have h4 : 2 ^ 2 = 4 := rfl
        rw [h4]
        have hmul : 2 * x * x * 4 < 2 ^ ((4 * q' + r + 18) - 2 * ((4 * q' + r + 18) / 4)) * 4 :=
          Nat.mul_lt_mul_of_pos_right hih (by omega : 0 < 4)
        have heq : 4 * (q' + 1) + r + 18 = x + 4 := by omega
        rw [heq]
        exact Nat.lt_of_le_of_lt hquad hmul
  have hmain := hstep4 ((k - 18) / 4) ((k - 18) % 4) (Nat.mod_lt _ (by omega))
  have hkeq : 4 * ((k - 18) / 4) + (k - 18) % 4 + 18 = k := by omega
  rwa [hkeq] at hmain

/-- **Superpolynomial `2 ^ (k * c^{1/4} - 1)` Corollary
(`bkt14_bitgraph_iwphp_superpoly_exp_corollary`, BKT '14 p. 29):**
Instantiates `bkt14_bitgraph_iwphp_treelike_randRes_lb` with `δ = 1 / 4` (`L = k * 2 ^ (k / 4)`)
for all `k ≥ 18`, proving unconditionally that `2 * L * (L - 1) < 2 ^ k` and hence EVERY valid
treelike random resolution refutation `pi` of `bitGraphIWPHPCNF k ++ B` (with `< 1/4` error on `B`)
has `2 ^ (k * 2 ^ (k / 4) - 1) ≤ pi.leaves ≤ pi.size`! -/
theorem bkt14_bitgraph_iwphp_superpoly_exp_corollary (k : Nat) (hk : 18 ≤ k)
    (B : CNF ((2 * 2 ^ k) * k))
    (hB_err : 4 * countExt (fun a => !CNF.eval B a) (fun _ => none)
      (List.finRange ((2 * 2 ^ k) * k)) < 2 ^ ((2 * 2 ^ k) * k))
    (pi : TreeResTree ((2 * 2 ^ k) * k))
    (hvalid : pi.isValid (bitGraphIWPHPCNF k ++ B) = true)
    (hnil : pi.rootClause = []) :
    2 ^ (k * 2 ^ (k / 4) - 1) ≤ pi.leaves ∧ pi.leaves ≤ pi.size := by
  let L := k * 2 ^ (k / 4)
  have hL1 : 1 ≤ L := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hLN : L ≤ (2 * 2 ^ k) * k := by
    have h1 : 2 ^ (k / 4) ≤ 2 * 2 ^ k := by
      have : 2 ^ (k / 4) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2 := Nat.mul_le_mul_left k h1
    rw [Nat.mul_comm (2 * 2 ^ k) k]; exact h2
  have h2k2 : 2 * k * k < 2 ^ (k - 2 * (k / 4)) := bkt14_two_k_sq_lt_pow k hk
  have hL_coll : 2 * L * (L - 1) < 2 ^ k := by
    have h1 : 2 * L * (L - 1) ≤ 2 * L * L := Nat.mul_le_mul_left _ (Nat.sub_le L 1)
    have h2 : 2 * L * L = (2 * k * k) * 2 ^ (2 * (k / 4)) := by
      have hsq : 2 ^ (k / 4) * 2 ^ (k / 4) = 2 ^ (2 * (k / 4)) := by
        rw [← Nat.pow_add]; congr 1; omega
      calc
        2 * L * L = (2 * k * k) * (2 ^ (k / 4) * 2 ^ (k / 4)) := by simp only [L]; ring
        _ = (2 * k * k) * 2 ^ (2 * (k / 4)) := by rw [hsq]
    have h3 : (2 * k * k) * 2 ^ (2 * (k / 4)) <
        2 ^ (k - 2 * (k / 4)) * 2 ^ (2 * (k / 4)) :=
      Nat.mul_lt_mul_of_pos_right h2k2 (Nat.pow_pos (by omega))
    have h4 : 2 ^ (k - 2 * (k / 4)) * 2 ^ (2 * (k / 4)) = 2 ^ k := by
      rw [← Nat.pow_add]; congr 1; omega
    exact Nat.lt_of_le_of_lt (h2 ▸ h1) (h4 ▸ h3)
  exact bkt14_bitgraph_iwphp_treelike_randRes_lb k L (by omega) hL1 hLN hL_coll B hB_err pi hvalid hnil

/-- **Exact `k = 6, c = 64` Bit-Graph `iWPHP` Boundary Check
(`bkt14_bitgraph_iwphp_k6_boundary_check`, BKT '14 pp. 28–29):**
Certifies the exact arithmetic boundary at `k = 6, c = 2 ^ 6 = 64`:
- At `m = 5` pigeons (`L = k * m = 30`): collision bound `C(5, 2) / 64 = 10 / 64 = 5 / 32 < 1 / 4`,
  survival fraction `1 - 1 / 4 - 5 / 32 = 19 / 32 > 1 / 2`, yielding `2 ^ 29 = 536,870,912`;
- Negative control at `m = 9` pigeons: collision bound `C(9, 2) / 64 = 36 / 64 = 9 / 16 > 1 / 4`! -/
theorem bkt14_bitgraph_iwphp_k6_boundary_check :
    let k := 6
    let c := 2 ^ k
    (4 * (5 * 4 / 2) < c ∧ 2 * (c - 16 - (5 * 4 / 2)) > c ∧ 2 ^ (k * 5 - 1) = 536870912) ∧
    (c < 4 * (9 * 8 / 2)) := by
  decide

/-! ## Section 4: Live Trunks Bridge, Peano-Free Master Atlas, & Strictly Isolated Peano Capstone -/

/-- **Live Trunks Bridge (`bkt14_live_trunks_bridge`, Peano-Free):**
Connects the five BKT '14 formalization modules directly to all six live bounded-arithmetic and
proof-complexity trunks:
1. `T12PLSCore` (`pls_has_local_opt`, `pls_compiles_to_bm`);
2. `S12FreeCutElimination` (`s12_free_cut_elimination_synthesis`);
3. `APC1ApproxCountingCore` (`apc1_dwphp_amplification`, `approx_counting_existence_and_consistency`,
   `apc1_core_synthesis`);
4. `AT25HittingSetsDWPHPEquivAndAPEPPAtlas` (`at25_theorem52_dwphp_iff_hs_over_s12`,
   `at25_theorem54_hscc_apepp_complete`, `at25_s12_sz_hs_dwphp_apepp_peano_free_atlas`);
5. `PudlakThapenRandResLowerBounds` (`randRes_yao_minimax`,
   `randRes_strictly_between_dagRes_and_strong_systems`);
6. `RelativizedAPC1VsAPC2Separation` (`rtree_peel_asks`, `birthday_tree_bound`,
   `relAPC1_unprovable_wphp`, `apc1Alpha_strictly_below_apc2Alpha`). -/
theorem bkt14_live_trunks_bridge :
    (type_of% @PNP.KPTStudentTeacherAndT12PLS.pls_has_local_opt) ∧
    (type_of% @PNP.KPTStudentTeacherAndT12PLS.pls_compiles_to_bm) ∧
    (type_of% @PNP.S12FreeCutElimination.s12_free_cut_elimination_synthesis) ∧
    (type_of% @PNP.APC1ApproxCounting.apc1_dwphp_amplification) ∧
    (type_of% @PNP.APC1ApproxCounting.approx_counting_existence_and_consistency) ∧
    (type_of% @PNP.APC1ApproxCounting.apc1_core_synthesis) ∧
    (type_of% @PNP.AT25HittingSetsDWPHPEquivAndAPEPPAtlas.at25_theorem52_dwphp_iff_hs_over_s12) ∧
    (type_of% @PNP.AT25HittingSetsDWPHPEquivAndAPEPPAtlas.at25_theorem54_hscc_apepp_complete) ∧
    (type_of% @PNP.AT25HittingSetsDWPHPEquivAndAPEPPAtlas.at25_s12_sz_hs_dwphp_apepp_peano_free_atlas) ∧
    (type_of% @PNP.PudlakThapenRandResLowerBounds.randRes_yao_minimax) ∧
    (type_of% @PNP.PudlakThapenRandResLowerBounds.randRes_strictly_between_dagRes_and_strong_systems) ∧
    (type_of% @PNP.RelativizedAPC1VsAPC2Separation.rtree_peel_asks) ∧
    (type_of% @PNP.RelativizedAPC1VsAPC2Separation.birthday_tree_bound) ∧
    (type_of% @PNP.RelativizedAPC1VsAPC2Separation.relAPC1_unprovable_wphp) ∧
    (type_of% @PNP.RelativizedAPC1VsAPC2Separation.apc1Alpha_strictly_below_apc2Alpha) :=
  ⟨@PNP.KPTStudentTeacherAndT12PLS.pls_has_local_opt,
   @PNP.KPTStudentTeacherAndT12PLS.pls_compiles_to_bm,
   @PNP.S12FreeCutElimination.s12_free_cut_elimination_synthesis,
   @PNP.APC1ApproxCounting.apc1_dwphp_amplification,
   @PNP.APC1ApproxCounting.approx_counting_existence_and_consistency,
   @PNP.APC1ApproxCounting.apc1_core_synthesis,
   @PNP.AT25HittingSetsDWPHPEquivAndAPEPPAtlas.at25_theorem52_dwphp_iff_hs_over_s12,
   @PNP.AT25HittingSetsDWPHPEquivAndAPEPPAtlas.at25_theorem54_hscc_apepp_complete,
   @PNP.AT25HittingSetsDWPHPEquivAndAPEPPAtlas.at25_s12_sz_hs_dwphp_apepp_peano_free_atlas,
   @PNP.PudlakThapenRandResLowerBounds.randRes_yao_minimax,
   @PNP.PudlakThapenRandResLowerBounds.randRes_strictly_between_dagRes_and_strong_systems,
   @PNP.RelativizedAPC1VsAPC2Separation.rtree_peel_asks,
   @PNP.RelativizedAPC1VsAPC2Separation.birthday_tree_bound,
   @PNP.RelativizedAPC1VsAPC2Separation.relAPC1_unprovable_wphp,
   @PNP.RelativizedAPC1VsAPC2Separation.apc1Alpha_strictly_below_apc2Alpha⟩

/-- **Unified Peano-Free Master Atlas (`bkt14_peano_free_master_atlas`):**
Integrates all results of Buss–Kołodziejczyk–Thapen (*JSL* 79(2), pp. 496–525, 2014,
`doi:10.1017/jsl.2013.37`) across all five modules — §2 (`Prop 2`, `Thm 3`, `Prop 4`, `Prop 5` +
negctrl, `Thm 6`, `Cor 7`), §3 (`Thm 8`/`Cor 9`, `Thm 10` `WRAM` + guards), §4 (`Prop 11`,
`Lem 12(1)–(4)`, 3 literal `Lem 13` counterexamples + repaired `Lem 13`, `Thm 14`/`Cor 15` +
`sPHP^{t+1}_t` negctrl), §5 (`Lem 16`, `Lem 17`, `Cor 18`, `Prop 19`, `Thm 20`, bit-graph
`iWPHP^{2c}_c` treelike random resolution lower bound) — together with `bkt14_live_trunks_bridge`
and the Peano-free four-barrier fence `UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence`. -/
theorem bkt14_peano_free_master_atlas :
    -- Section 2 (`HOP`, `OP`, positive provability, Student–Teacher):
    (type_of% @bkt14_prop2_relT22_proves_op) ∧
    (type_of% @bkt14_thm3_apc2_op_via_dwphp) ∧
    (type_of% @bkt14_prop4_relT22_proves_hop) ∧
    (type_of% @bkt14_prop4_apc2_hop_via_dwphp) ∧
    (type_of% @bkt14_prop5_pv1_php_implies_hop) ∧
    (type_of% @bkt14_prop5_non_immediate_pred_negctrl) ∧
    (type_of% @bkt14_thm6_generalized_student_teacher) ∧
    (type_of% @bkt14_cor7_pv1_student_teacher) ∧
    -- Section 3 (`T¹₂ + iWPHP(PV₁) ⊬ HOP` & `T¹₂ + WRAM(PV₁) ⊬ HOP`):
    (type_of% @bkt14_thm8_t12_iwphp_unprovable_hop) ∧
    (type_of% @bkt14_cor9_t12_iwphp_vs_t22_apc2) ∧
    (type_of% @bkt14_thm10_pls_refutation) ∧
    (type_of% @bkt14_thm10_wram_logstar_2D_guard) ∧
    -- Section 4 (`PV₁ + sPHP^{2a}_a(PV₂) ⊬ HOP`):
    (type_of% @bkt14_prop11_sphp_pv2_implies_iwphp_pv1) ∧
    (type_of% @bkt14_lem12_1_compose_4a) ∧
    (type_of% @bkt14_lem12_2_disjoint_union) ∧
    (type_of% @bkt14_lem12_3_scale_c) ∧
    (type_of% @bkt14_lem12_4_monotone_2b) ∧
    (type_of% @bkt14_lem13_literal_counterexamples) ∧
    (type_of% @bkt14_lem13_repaired) ∧
    (type_of% @bkt14_thm14_claim2_wt_ws_weights) ∧
    (type_of% @bkt14_thm14_sphp_tplus1_weight_collapse_negctrl) ∧
    (type_of% @bkt14_thm14_pv1_sphp_pv2_unprovable_hop) ∧
    (type_of% @bkt14_cor15_pv1_sphp_pv2_vs_t22_apc2) ∧
    -- Section 5 (Random `PLS`, Random Narrow Resolution, & Bit-Graph `iWPHP` LB):
    (type_of% @bkt14_lem16_swphp_amplification) ∧
    (type_of% @bkt14_lem16_t12_swphp_reduction) ∧
    (type_of% @bkt14_lem17_parametrized_pls_family) ∧
    (type_of% @bkt14_cor18_random_pls_averaging) ∧
    (type_of% @bkt14_prop19_pls_to_narrow_dagRes) ∧
    (type_of% @narrow_dagRes_dedup_size_le) ∧
    (type_of% @bkt14_thm20_t12_swphp_to_randRes) ∧
    (type_of% @bkt14_bitgraph_iwphp_treelike_randRes_lb) ∧
    (type_of% @bkt14_bitgraph_iwphp_superpoly_exp_corollary) ∧
    (type_of% @bkt14_bitgraph_iwphp_k6_boundary_check) ∧
    -- Live trunks & Peano-free four-barrier fence:
    (type_of% @bkt14_live_trunks_bridge) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence) :=
  ⟨@bkt14_prop2_relT22_proves_op,
   @bkt14_thm3_apc2_op_via_dwphp,
   @bkt14_prop4_relT22_proves_hop,
   @bkt14_prop4_apc2_hop_via_dwphp,
   @bkt14_prop5_pv1_php_implies_hop,
   @bkt14_prop5_non_immediate_pred_negctrl,
   @bkt14_thm6_generalized_student_teacher,
   @bkt14_cor7_pv1_student_teacher,
   @bkt14_thm8_t12_iwphp_unprovable_hop,
   @bkt14_cor9_t12_iwphp_vs_t22_apc2,
   @bkt14_thm10_pls_refutation,
   @bkt14_thm10_wram_logstar_2D_guard,
   @bkt14_prop11_sphp_pv2_implies_iwphp_pv1,
   @bkt14_lem12_1_compose_4a,
   @bkt14_lem12_2_disjoint_union,
   @bkt14_lem12_3_scale_c,
   @bkt14_lem12_4_monotone_2b,
   @bkt14_lem13_literal_counterexamples,
   @bkt14_lem13_repaired,
   @bkt14_thm14_claim2_wt_ws_weights,
   @bkt14_thm14_sphp_tplus1_weight_collapse_negctrl,
   @bkt14_thm14_pv1_sphp_pv2_unprovable_hop,
   @bkt14_cor15_pv1_sphp_pv2_vs_t22_apc2,
   @bkt14_lem16_swphp_amplification,
   @bkt14_lem16_t12_swphp_reduction,
   @bkt14_lem17_parametrized_pls_family,
   @bkt14_cor18_random_pls_averaging,
   @bkt14_prop19_pls_to_narrow_dagRes,
   @narrow_dagRes_dedup_size_le,
   @bkt14_thm20_t12_swphp_to_randRes,
   @bkt14_bitgraph_iwphp_treelike_randRes_lb,
   @bkt14_bitgraph_iwphp_superpoly_exp_corollary,
   @bkt14_bitgraph_iwphp_k6_boundary_check,
   @bkt14_live_trunks_bridge,
   @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone
(`bkt14_bounded_arith_hop_randpls_grand_capstone`):**
The **sole** declaration across all five BKT '14 modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs
`bkt14_peano_free_master_atlas`,
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`, and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` while keeping unrelativized
`P` versus `NP` and classical `PA`/`S¹₂` circuit-lower-bound provability completely neutral. -/
theorem bkt14_bounded_arith_hop_randpls_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @bkt14_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨bkt14_peano_free_master_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.BKT14BoundedArithmeticHOPRandPLSAtlas
