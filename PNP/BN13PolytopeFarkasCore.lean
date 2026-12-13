/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NisanZuckermanExtractorCore
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.DETT09SmallBiasSandwichCore
import PNP.RZ21FarkasAmortizedDualityTheorem
import PNP.BN13KrawtchoukSymmetrizationCore

/-!
# Limited-Independence Polytope, LP Duality, & Chebyshev Minimax Existence (`BN13` §6)

Formalization of Section 6 of Louay Bazzi and Mohammad Nahas (*Small-Bias Sets Can Fool Read-Once
CNFs*, ECCC TR13-034, `https://eccc.weizmann.ac.il/report/2013/034/`, and *Theory of Computing
Systems* 60:324–345, `https://doi.org/10.1007/s00224-016-9680-6`):

1. **The Limited-Independence Polytope (`Definition 6.1`) & Farkas/LP Duality (`Lemma 6.2`):**
   - `InPolytope π d μ` (`P_d^{(m,c)}`), `WeightPolytopeNonempty m c d` (`P̄_d^{(m,c)}`), and the
     exact reduction `polytopeNonempty_iff_weightPolytopeNonempty`.
   - Exact Farkas / LP duality characterization `bn13_lemma6_2_rat` and `bn13_lemma6_2` via
     `RZ21FarkasAmortizedDualityTheorem.strong_lp_duality_rat` and Krawtchouk basis spanning.
2. **Chebyshev Discrete Alternating Minimax (`Lemmas 6.4 & 6.5`):**
   - Double-factorial and Stirling lower bound `bn13_lemma6_5` on alternating discrete polynomials
     `g*(z)` on arithmetic progressions `[a, b]` with `b - a > 2d` and `d ≥ 5`.
   - Zero-counting contradiction `bn13_lemma6_4` via Intermediate Value Theorem (`intermediate_value_Icc`)
     and `Polynomial.card_roots'`.
3. **Binomial Tail Ratio & Polytope Nonemptiness (`Lemmas 6.6 & 6.3`):**
   - `bn13_lemma6_6` (`bin_{m,c}(x) / bin_{m,c}(m) ≥ 5^ρ` on `[m - 3ρ, m - ρ]`), including the exact
     `c = 1` equality `(1 - 3 / 4)^3 = 1 / 64`.
   - `bn13_lemma6_3` with the explicit `8 ≤ c` guard (`c ≤ 7` vacuity check `c_lt_eight_vacuous`)
     showing `P_{⌊m / (4 · 2^c)⌋}^{(m,c)} ≠ ∅` whenever `200 · 2^c ≤ m ≤ 2^{2c}` and `2^{c+1} ∣ m`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BN13PolytopeFarkasCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.GMRTV12PseudorandomRestrictCore
open PNP.DETT09SmallBiasSandwichCore
open PNP.RZ21FarkasAmortizedDualityTheorem
open PNP.BN13KrawtchoukSymmetrizationCore

/-! ## Section 1: The Limited-Independence Polytope & LP Duality (`Def 6.1`, `Lem 6.2`) -/

section PolytopeAndDuality

/-- Membership in the limited-independence polytope `P_d^{(m,c)}` (`Definition 6.1`):
`μ` is `π`-symmetric, `(d, π)`-wise independent, and satisfies `μ(F_π = 1) = 0`. -/
def InPolytope {m c : Nat} (π : RegPartition m c) (d : Nat)
    (μ : QDist (Fin (m * c) → Bool)) : Prop :=
  IsPiSymmetric π μ ∧ IsDPiWiseIndep π μ d ∧ probEvent μ π.toROCNF.eval = 0

/-- Nonemptiness of the polytope `P_d^{(m,c)}`. -/
def PolytopeNonempty {m c : Nat} (π : RegPartition m c) (d : Nat) : Prop :=
  ∃ μ : QDist (Fin (m * c) → Bool), InPolytope π d μ

/-- Low-dimensional weight-polytope `P̄_d^{(m,c)}` on `Fin (m + 1)` (`§6`):
weight distributions `γ` with `γ(m) = 0` and `𝔼_γ[K_t^{(m,c)}] = 0` for `1 ≤ t ≤ d`. -/
def InWeightPolytope (m c d : Nat) (γ : QDist (Fin (m + 1))) : Prop :=
  γ.p ⟨m, Nat.lt_succ_self m⟩ = 0 ∧
    ∀ t : Nat, 1 ≤ t → t ≤ d → expect γ (fun w => krawtchouk m c t w.1) = 0

/-- Nonemptiness of the weight polytope `P̄_d^{(m,c)}`. -/
def WeightPolytopeNonempty (m c d : Nat) : Prop :=
  ∃ γ : QDist (Fin (m + 1)), InWeightPolytope m c d γ

-- Canonical nonzero `π`-weight-`t` witness vector on `Fin (m * c) → Bool`.
private noncomputable def localWeightVec {m c : Nat} (π : RegPartition m c)
    (t : Nat) : Fin (m * c) → Bool :=
  fun i =>
    let p := π.blockEquiv.symm i
    decide (p.1.1 < t ∧ p.2.1 = 0)

private theorem piWeight_localWeightVec {m c : Nat} (hc : 0 < c) (π : RegPartition m c)
    {t : Nat} (ht : t ≤ m) :
    piWeight π (localWeightVec π t) = t := by
  let _ := ht
  rw [piWeight_bitsEquiv]
  have hfilt : Finset.univ.filter
      (fun j : Fin m => π.bitsEquiv (localWeightVec π t) j ≠ fun _ => false) =
      Finset.univ.filter (fun j : Fin m => j.1 < t) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    constructor
    · intro hne
      by_contra hlt
      apply hne; funext k
      simp [RegPartition.bitsEquiv, localWeightVec, hlt]
    · intro hlt h0
      have hk := congrFun h0 ⟨0, hc⟩
      simp [RegPartition.bitsEquiv, localWeightVec, hlt] at hk
  rw [hfilt]
  conv_rhs => rw [← Finset.card_fin t]
  refine Finset.card_bij
    (fun (j : Fin m) hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin t)) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin t → Nat) h)
  · intro k _
    refine ⟨⟨k.1, Nat.lt_of_lt_of_le k.isLt ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, ?_⟩
    exact Fin.ext rfl

private theorem piWeight_eq_zero_iff {m c : Nat} (π : RegPartition m c) (z : Fin (m * c) → Bool) :
    piWeight π z = 0 ↔ z = fun _ => false := by
  constructor
  · intro hwz
    have hempty : Finset.univ.filter (fun j : Fin m => ∃ i ∈ π.clauses j, z i = true) = ∅ :=
      Finset.card_eq_zero.mp hwz
    funext i
    have hi := π.mem_clauseOf i
    by_contra hnt
    have htr : z i = true := by cases h : z i <;> simp_all
    have hmem : π.clauseOf i ∈
        Finset.univ.filter (fun j : Fin m => ∃ i' ∈ π.clauses j, z i' = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, htr⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  · intro hz
    subst hz
    simp [piWeight]

/-- Exact equivalence `PolytopeNonempty π d ↔ WeightPolytopeNonempty m c d` (`1 ≤ c`, `d ≤ m`). -/
theorem polytopeNonempty_iff_weightPolytopeNonempty {m c d : Nat} (hc : 1 ≤ c) (hd : d ≤ m)
    (π : RegPartition m c) :
    PolytopeNonempty π d ↔ WeightPolytopeNonempty m c d := by
  constructor
  · rintro ⟨μ, hSym, hInd, hZero⟩
    refine ⟨inducedWeightDist π μ, ?_, ?_⟩
    · rw [← probEvent_toROCNF_eq_inducedWeightDist_last π μ, hZero]
    · intro t ht1 htd
      let z := localWeightVec π t
      have hw : piWeight π z = t := piWeight_localWeightVec (by omega) π (htd.trans hd)
      have hzne : z ≠ fun _ => false := fun h0 => by
        have h0' := (piWeight_eq_zero_iff π z).mpr h0
        omega
      have hcor := bn13_cor4_3 hc π hSym z
      rw [hw] at hcor
      rw [← hcor, (isDPiWiseIndep_iff_biasAt_eq_zero π μ d).mp hInd z hzne (hw.le.trans htd)]
  · rintro ⟨γ, hm0, horth⟩
    let μ := liftWeightDist hc π γ
    obtain ⟨hSym, hInd_eq⟩ := liftWeightDist_spec hc π γ
    refine ⟨μ, hSym, ?_, ?_⟩
    · rw [isDPiWiseIndep_iff_biasAt_eq_zero]
      intro z hz hw
      rw [bn13_cor4_3 hc π hSym z, hInd_eq]
      have hw1 : 1 ≤ piWeight π z := by
        by_contra h0
        exact hz ((piWeight_eq_zero_iff π z).mp (Nat.eq_zero_of_not_pos (by omega)))
      exact horth (piWeight π z) hw1 hw
    · rw [probEvent_toROCNF_eq_inducedWeightDist_last π μ, hInd_eq, hm0]

private theorem krawtchouk_zero_eq_one {m c w : Nat} (hc : 1 ≤ c) (hw : w ≤ m) :
    krawtchouk m c 0 w = 1 := by
  unfold krawtchouk krawtchoukSum
  rw [Nat.sub_zero]
  have hsum : (∑ a ∈ Finset.range (w + 1),
      (-1 : ℚ) ^ a * ((Nat.choose 0 a * Nat.choose m (w - a) * (2 ^ c - 1) ^ (w - a) : Nat) : ℚ)) =
      ((Nat.choose m w * (2 ^ c - 1) ^ w : Nat) : ℚ) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro a _ ha
      have ha0 : 0 < a := Nat.pos_of_ne_zero ha
      simp [Nat.choose_eq_zero_of_lt ha0]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ w)) h
  have h2c : 1 ≤ 2 ^ c - 1 := by
    have : 2 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    omega
  have hpos : 0 < Nat.choose m w * (2 ^ c - 1) ^ w := Nat.mul_pos (Nat.choose_pos hw) (Nat.pow_pos h2c)
  have hne : ((Nat.choose m w * (2 ^ c - 1) ^ w : Nat) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [hsum, div_self hne]

/-- **`BN13` Lemma 6.2 (`ℚ`-Polynomial Farkas / LP Duality Characterization):**
Assume `1 ≤ c` and `d ≤ m`. Then `P_d^{(m,c)} ≠ ∅` iff every `f ∈ ℚ[X]` of degree `≤ d`
satisfying `f(m) = 1` and `f(w) ≤ 0` (`w < m`) satisfies `𝔼_{w ∼ bin_{m,c}}[f(w)] ≤ 0`. -/
theorem bn13_lemma6_2_rat {m c d : Nat} (hc : 1 ≤ c) (hd : d ≤ m) (π : RegPartition m c) :
    PolytopeNonempty π d ↔
      ∀ f : Polynomial ℚ, f.natDegree ≤ d →
        f.eval (m : ℚ) = 1 → (∀ w : Nat, w < m → f.eval (w : ℚ) ≤ 0) →
        expect (binDist m c) (fun w => f.eval (w.1 : ℚ)) ≤ 0 := by
  rw [polytopeNonempty_iff_weightPolytopeNonempty hc hd π]
  constructor
  · rintro ⟨γ, hm0, horth⟩ f hfdeg hfm hfw
    obtain ⟨α, hα⟩ := poly_eq_sum_krawtchoukPoly hc hd f hfdeg
    have hexp_eq : ∀ ν : QDist (Fin (m + 1)),
        expect ν (fun w => f.eval (w.1 : ℚ)) =
          ∑ t : Fin (d + 1), α t * expect ν (fun w => krawtchouk m c t.1 w.1) := by
      intro ν
      have hval : ∀ w : Fin (m + 1), f.eval (w.1 : ℚ) =
          ∑ t : Fin (d + 1), α t * krawtchouk m c t.1 w.1 := by
        intro w
        conv_lhs => rw [hα]
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Polynomial.eval_smul, smul_eq_mul,
          krawtchoukPoly_eval hc ((Nat.le_of_lt_succ t.isLt).trans hd) (Nat.le_of_lt_succ w.isLt)]
      unfold expect
      simp_rw [hval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine Finset.sum_congr rfl fun w _ => by ring
    have hbin_eq : expect (binDist m c) (fun w => f.eval (w.1 : ℚ)) =
        expect γ (fun w => f.eval (w.1 : ℚ)) := by
      rw [hexp_eq (binDist m c), hexp_eq γ]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht0 : t.1 = 0
      · have hk1 : ∀ ν : QDist (Fin (m + 1)),
            expect ν (fun w => krawtchouk m c t.1 w.1) = 1 := by
          intro ν
          have hkt : ∀ w : Fin (m + 1), krawtchouk m c t.1 w.1 = 1 := fun w => by
            rw [ht0]
            exact krawtchouk_zero_eq_one hc (Nat.le_of_lt_succ w.isLt)
          unfold expect
          simp_rw [hkt, mul_one]
          exact ν.sum_one
        rw [hk1 (binDist m c), hk1 γ]
      · have ht1 : 1 ≤ t.1 := Nat.pos_of_ne_zero ht0
        have htd : t.1 ≤ d := Nat.le_of_lt_succ t.isLt
        rw [expect_binDist_krawtchouk_eq_zero hc ht1 (htd.trans hd),
          horth t.1 ht1 htd]
    rw [hbin_eq]
    unfold expect
    refine Finset.sum_nonpos fun w _ => ?_
    by_cases hwm : w.1 = m
    · have hwfin : w = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hwm
      rw [hwfin, hm0, zero_mul]
    · have hlt : w.1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ w.isLt) hwm
      exact mul_nonpos_of_nonneg_of_nonpos (γ.nonneg w) (hfw w.1 hlt)
  · intro hdual
    let d1 := (d + 1) + (d + 1)
    let A : Fin d1 → Fin (m + 1) → ℚ := fun i w =>
      if i.1 < d + 1 then krawtchouk m c i.1 w.1
      else -krawtchouk m c (i.1 - (d + 1)) w.1
    let b : Fin d1 → ℚ := fun i =>
      if i.1 = 0 then 1 else if i.1 = d + 1 then -1 else 0
    let obj : Fin (m + 1) → ℚ := fun w => if w.1 = m then -1 else 0
    have hP : ∃ x : Fin (m + 1) → ℚ, IsPrimalFeasible A b x := by
      refine ⟨(binDist m c).p, (binDist m c).nonneg, fun i => ?_⟩
      by_cases hi : i.1 < d + 1
      · have hAi : ∀ w : Fin (m + 1), A i w = krawtchouk m c i.1 w.1 := fun w => by
          dsimp only [A]; split_ifs; rfl
        simp_rw [hAi, mul_comm (krawtchouk m c i.1 _)]
        change expect (binDist m c) (fun w => krawtchouk m c i.1 w.1) ≤ b i
        by_cases hi0 : i.1 = 0
        · have hk : ∀ w : Fin (m + 1), krawtchouk m c i.1 w.1 = 1 := fun w => by
            rw [hi0]; exact krawtchouk_zero_eq_one hc (Nat.le_of_lt_succ w.isLt)
          unfold expect
          simp_rw [hk, mul_one]
          rw [(binDist m c).sum_one]
          dsimp only [b]; simp only [hi0, ↓reduceIte, le_rfl]
        · have hi1 : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
          have him : i.1 ≤ m := (Nat.le_of_lt_succ hi).trans hd
          rw [expect_binDist_krawtchouk_eq_zero hc hi1 him]
          have hne : i.1 ≠ d + 1 := by omega
          dsimp only [b]; simp only [hi0, hne, ↓reduceIte, le_rfl]
      · have hAi : ∀ w : Fin (m + 1), A i w = -krawtchouk m c (i.1 - (d + 1)) w.1 := fun w => by
          dsimp only [A]; split_ifs; rfl
        simp_rw [hAi, neg_mul, Finset.sum_neg_distrib, mul_comm (krawtchouk m c (i.1 - (d + 1)) _)]
        change -expect (binDist m c) (fun w => krawtchouk m c (i.1 - (d + 1)) w.1) ≤ b i
        by_cases hi0 : i.1 - (d + 1) = 0
        · have hkt : ∀ w : Fin (m + 1), krawtchouk m c (i.1 - (d + 1)) w.1 = 1 := fun w => by
            rw [hi0]; exact krawtchouk_zero_eq_one hc (Nat.le_of_lt_succ w.isLt)
          unfold expect
          simp_rw [hkt, mul_one]
          rw [(binDist m c).sum_one]
          have hid : i.1 = d + 1 := by omega
          have hne0 : i.1 ≠ 0 := by omega
          dsimp only [b]; simp only [hid, hne0, ↓reduceIte]; norm_num
        · have h1 : 1 ≤ i.1 - (d + 1) := Nat.pos_of_ne_zero hi0
          have hm' : i.1 - (d + 1) ≤ m := by omega
          rw [expect_binDist_krawtchouk_eq_zero hc h1 hm', neg_zero]
          have hne0 : i.1 ≠ 0 := by omega
          have hne1 : i.1 ≠ d + 1 := by omega
          dsimp only [b]; simp only [hne0, hne1, ↓reduceIte, le_rfl]
    have hD : ∃ y : Fin d1 → ℚ, IsDualFeasible A obj y := by
      refine ⟨fun _ => 0, fun _ => le_rfl, fun w => ?_⟩
      simp only [mul_zero, Finset.sum_const_zero, obj]
      split_ifs <;> norm_num
    obtain ⟨γvec, y, hPrimal, hDual, hEq⟩ := strong_lp_duality_rat A b obj hP hD
    have hγ_mom : ∀ t : Fin (d + 1),
        (∑ w : Fin (m + 1), γvec w * krawtchouk m c t.1 w.1) =
          if t.1 = 0 then 1 else 0 := by
      intro t
      have h1 := hPrimal.2 ⟨t.1, by omega⟩
      have h2 := hPrimal.2 ⟨d + 1 + t.1, by omega⟩
      have hA1 : ∀ w : Fin (m + 1), A ⟨t.1, by omega⟩ w = krawtchouk m c t.1 w.1 := fun w => by
        dsimp only [A]; simp only [t.isLt, ↓reduceIte]
      have hA2 : ∀ w : Fin (m + 1), A ⟨d + 1 + t.1, by omega⟩ w = -krawtchouk m c t.1 w.1 :=
        fun w => by
          have hnot : ¬ (d + 1 + t.1 < d + 1) := by omega
          have hsub : (d + 1 + t.1) - (d + 1) = t.1 := by omega
          dsimp only [A]; simp only [hnot, hsub, ↓reduceIte]
      simp_rw [hA1, mul_comm (krawtchouk m c t.1 _)] at h1
      simp_rw [hA2, neg_mul, Finset.sum_neg_distrib, mul_comm (krawtchouk m c t.1 _)] at h2
      by_cases ht0 : t.1 = 0
      · have hb1 : b ⟨t.1, by omega⟩ = 1 := by
          dsimp only [b]; simp only [ht0, ↓reduceIte]
        have hb2 : b ⟨d + 1 + t.1, by omega⟩ = -1 := by
          dsimp only [b]
          have hne0 : d + 1 ≠ 0 := Nat.succ_ne_zero d
          have heq1 : d + 1 + t.1 = d + 1 := by omega
          simp only [heq1, hne0, ↓reduceIte]
        rw [hb1] at h1
        rw [hb2] at h2
        simp only [ht0, ↓reduceIte]
        rw [ht0] at h1 h2
        linarith
      · have hb1 : b ⟨t.1, by omega⟩ = 0 := by
          dsimp only [b]; split_ifs <;> first | exfalso; omega | norm_num
        have hb2 : b ⟨d + 1 + t.1, by omega⟩ = 0 := by
          dsimp only [b]; split_ifs <;> first | exfalso; omega | norm_num
        rw [hb1] at h1
        rw [hb2] at h2
        simp only [ht0, ↓reduceIte]
        linarith
    let γ : QDist (Fin (m + 1)) :=
      { p := γvec
        nonneg := hPrimal.1
        sum_one := by
          have h0 := hγ_mom ⟨0, Nat.zero_lt_succ d⟩
          simp only [↓reduceIte] at h0
          have hk0 : ∀ w : Fin (m + 1), krawtchouk m c 0 w.1 = 1 := fun w =>
            krawtchouk_zero_eq_one hc (Nat.le_of_lt_succ w.isLt)
          simp_rw [hk0, mul_one] at h0
          exact h0 }
    have hγm0 : γ.p ⟨m, Nat.lt_succ_self m⟩ = 0 := by
      by_contra hnz
      have hm_pos : 0 < γ.p ⟨m, Nat.lt_succ_self m⟩ :=
        lt_of_le_of_ne (γ.nonneg _) (Ne.symm hnz)
      let u : Fin (d + 1) → ℚ := fun t => y ⟨t.1, by omega⟩ - y ⟨d + 1 + t.1, by omega⟩
      let f : Polynomial ℚ := ∑ t : Fin (d + 1), (-u t) • krawtchoukPoly m c t.1
      have hfdeg : f.natDegree ≤ d := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ => ?_
        refine (Polynomial.natDegree_smul_le _ _).trans ?_
        rw [bn13_lemma4_4_natDegree hc ((Nat.le_of_lt_succ t.isLt).trans hd)]
        exact Nat.le_of_lt_succ t.isLt
      have hfeval : ∀ w : Fin (m + 1),
          f.eval (w.1 : ℚ) = -∑ t : Fin (d + 1), u t * krawtchouk m c t.1 w.1 := by
        intro w
        unfold f
        rw [Polynomial.eval_finsetSum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Polynomial.eval_smul, smul_eq_mul,
          krawtchoukPoly_eval hc ((Nat.le_of_lt_succ t.isLt).trans hd) (Nat.le_of_lt_succ w.isLt)]
        ring
      have hsum_A : ∀ w : Fin (m + 1),
          (∑ i : Fin d1, A i w * y i) = ∑ t : Fin (d + 1), u t * krawtchouk m c t.1 w.1 := by
        intro w
        have hsplit : (∑ i : Fin d1, A i w * y i) =
            (∑ t : Fin (d + 1), krawtchouk m c t.1 w.1 * y ⟨t.1, by omega⟩) +
            (∑ t : Fin (d + 1), (-krawtchouk m c t.1 w.1) * y ⟨d + 1 + t.1, by omega⟩) := by
          have hs := Fin.sum_univ_add (fun i : Fin ((d + 1) + (d + 1)) => A i w * y i)
          change (∑ i : Fin d1, A i w * y i) = _
          rw [hs]
          congr 1
          · refine Finset.sum_congr rfl fun t _ => ?_
            have ht' : t.1 < d + 1 := t.isLt
            have hy : y (Fin.castAdd (d + 1) t) = y ⟨t.1, by omega⟩ :=
              congrArg y (Fin.ext (Fin.val_castAdd (d + 1) t))
            dsimp only [A]; simp only [Fin.val_castAdd, ht', ↓reduceIte, hy]
          · refine Finset.sum_congr rfl fun t _ => ?_
            have hnot : ¬ ((Fin.natAdd (d + 1) t).1 < d + 1) := by
              rw [Fin.val_natAdd]; omega
            have hsub : (Fin.natAdd (d + 1) t).1 - (d + 1) = t.1 := by
              rw [Fin.val_natAdd]; omega
            have hy : y (Fin.natAdd (d + 1) t) = y ⟨d + 1 + t.1, by omega⟩ :=
              congrArg y (Fin.ext (Fin.val_natAdd (d + 1) t))
            dsimp only [A]; simp only [hnot, ↓reduceIte, hsub, hy]
        rw [hsplit, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [u]; ring
      have hfw : ∀ w : Nat, w < m → f.eval (w : ℚ) ≤ 0 := by
        intro w hwm
        let wFin : Fin (m + 1) := ⟨w, Nat.lt_succ_of_lt hwm⟩
        have hdw := hDual.2 wFin
        rw [hsum_A wFin] at hdw
        have hobj : obj wFin = 0 := by simp [obj, wFin, hwm.ne]
        rw [hobj] at hdw
        have hev := hfeval wFin
        change f.eval (w : ℚ) = -∑ t : Fin (d + 1), u t * krawtchouk m c t.1 w at hev
        linarith
      have hfm_le : f.eval (m : ℚ) ≤ 1 := by
        let wM : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
        have hdw := hDual.2 wM
        rw [hsum_A wM] at hdw
        have hobj : obj wM = -1 := by simp [obj, wM]
        rw [hobj] at hdw
        have hev := hfeval wM
        change f.eval (m : ℚ) = -∑ t : Fin (d + 1), u t * krawtchouk m c t.1 m at hev
        linarith
      have hdot_obj : lpDot obj γvec = -γ.p ⟨m, Nat.lt_succ_self m⟩ := by
        unfold lpDot obj
        rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_self m⟩]
        · simp [γ]
        · intro w _ hne
          have hwm : w.1 ≠ m := fun h => hne (Fin.ext h)
          simp [hwm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hdot_b : lpDot b y = u ⟨0, Nat.zero_lt_succ d⟩ := by
        unfold lpDot b
        have hsplit := Fin.sum_univ_add (fun i : Fin ((d + 1) + (d + 1)) =>
          (if i.1 = 0 then (1 : ℚ) else if i.1 = d + 1 then -1 else 0) * y i)
        change (∑ i : Fin d1, (if i.1 = 0 then (1 : ℚ) else if i.1 = d + 1 then -1 else 0) * y i) = _
        rw [hsplit]
        have hleft : (∑ t : Fin (d + 1),
            (if (Fin.castAdd (d + 1) t).1 = 0 then (1 : ℚ)
             else if (Fin.castAdd (d + 1) t).1 = d + 1 then -1 else 0) *
              y (Fin.castAdd (d + 1) t)) = y ⟨0, by omega⟩ := by
          rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1))]
          · have h0' : (Fin.castAdd (d + 1) (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1))).1 = 0 :=
              Fin.val_castAdd _ _
            have hy : y (Fin.castAdd (d + 1) ⟨0, Nat.zero_lt_succ d⟩) = y ⟨0, by omega⟩ :=
              congrArg y (Fin.ext (Fin.val_castAdd _ _))
            simp only [h0', ↓reduceIte, one_mul, hy]
          · intro t _ ht
            have ht0 : (Fin.castAdd (d + 1) t).1 ≠ 0 := by
              rw [Fin.val_castAdd]; exact fun h => ht (Fin.ext h)
            have ht1 : (Fin.castAdd (d + 1) t).1 ≠ d + 1 := by
              rw [Fin.val_castAdd]; omega
            simp only [ht0, ht1, ↓reduceIte, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hright : (∑ t : Fin (d + 1),
            (if (Fin.natAdd (d + 1) t).1 = 0 then (1 : ℚ)
             else if (Fin.natAdd (d + 1) t).1 = d + 1 then -1 else 0) *
              y (Fin.natAdd (d + 1) t)) = -y ⟨d + 1 + 0, by omega⟩ := by
          rw [Finset.sum_eq_single (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1))]
          · have hnat0 : (Fin.natAdd (d + 1) (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1))).1 = d + 1 := by
              rw [Fin.val_natAdd]; rfl
            have hy : y (Fin.natAdd (d + 1) ⟨0, Nat.zero_lt_succ d⟩) = y ⟨d + 1 + 0, by omega⟩ :=
              congrArg y (Fin.ext (Fin.val_natAdd _ _))
            rw [hnat0, hy]
            simp only [Nat.add_one_ne_zero, ↓reduceIte]
            ring
          · intro t _ ht
            have hnat : (Fin.natAdd (d + 1) t).1 = d + 1 + t.1 := Fin.val_natAdd (d + 1) t
            have ht0 : t.1 ≠ 0 := fun h => ht (Fin.ext h)
            have hne0 : d + 1 + t.1 ≠ 0 := by omega
            have hne1 : d + 1 + t.1 ≠ d + 1 := by omega
            rw [hnat]
            simp only [hne0, hne1, ↓reduceIte, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hleft, hright]
        dsimp only [u]
        ring
      have hbin_f : expect (binDist m c) (fun w => f.eval (w.1 : ℚ)) =
          -u ⟨0, Nat.zero_lt_succ d⟩ := by
        have hsum_w : expect (binDist m c) (fun w => f.eval (w.1 : ℚ)) =
            ∑ t : Fin (d + 1), (-u t) * expect (binDist m c) (fun w => krawtchouk m c t.1 w.1) := by
          unfold expect
          simp_rw [hfeval, neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => by ring
        rw [hsum_w, Finset.sum_eq_single ⟨0, Nat.zero_lt_succ d⟩]
        · have hk0 : ∀ w : Fin (m + 1), krawtchouk m c 0 w.1 = 1 := fun w =>
            krawtchouk_zero_eq_one hc (Nat.le_of_lt_succ w.isLt)
          unfold expect
          simp_rw [hk0, mul_one]
          rw [(binDist m c).sum_one, mul_one]
        · intro t _ ht
          have ht1 : 1 ≤ t.1 := Nat.pos_of_ne_zero fun h => ht (Fin.ext h)
          rw [expect_binDist_krawtchouk_eq_zero hc ht1 ((Nat.le_of_lt_succ t.isLt).trans hd), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hbin_pos : 0 < expect (binDist m c) (fun w => f.eval (w.1 : ℚ)) := by
        linarith [hEq, hdot_obj, hdot_b, hbin_f, hm_pos]
      have hfm_pos : 0 < f.eval (m : ℚ) := by
        by_contra hle
        push Not at hle
        have hall : expect (binDist m c) (fun w => f.eval (w.1 : ℚ)) ≤ 0 := by
          unfold expect
          refine Finset.sum_nonpos fun w _ => ?_
          refine mul_nonpos_of_nonneg_of_nonpos ((binDist m c).nonneg w) ?_
          by_cases hwm : w.1 = m
          · dsimp only; rw [hwm]; exact hle
          · exact hfw w.1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ w.isLt) hwm)
        linarith
      let f₁ : Polynomial ℚ := (f.eval (m : ℚ))⁻¹ • f
      have hf₁_deg : f₁.natDegree ≤ d := (Polynomial.natDegree_smul_le _ _).trans hfdeg
      have hf₁_m : f₁.eval (m : ℚ) = 1 := by
        simp [f₁, inv_mul_cancel₀ hfm_pos.ne']
      have hf₁_w : ∀ w : Nat, w < m → f₁.eval (w : ℚ) ≤ 0 := fun w hwm => by
        simp only [f₁, Polynomial.eval_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hfm_pos.le) (hfw w hwm)
      have hf₁_exp : expect (binDist m c) (fun w => f₁.eval (w.1 : ℚ)) =
          (f.eval (m : ℚ))⁻¹ * expect (binDist m c) (fun w => f.eval (w.1 : ℚ)) := by
        unfold expect
        simp only [f₁, Polynomial.eval_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      have hf₁_le := hdual f₁ hf₁_deg hf₁_m hf₁_w
      rw [hf₁_exp] at hf₁_le
      have hpos_prod : 0 < (f.eval (m : ℚ))⁻¹ *
          expect (binDist m c) (fun w => f.eval (w.1 : ℚ)) :=
        mul_pos (inv_pos.mpr hfm_pos) hbin_pos
      linarith
    refine ⟨γ, hγm0, fun t ht1 htd => ?_⟩
    have hm := hγ_mom ⟨t, Nat.lt_succ_of_le htd⟩
    have ht0 : t ≠ 0 := by omega
    simp only [ht0, ↓reduceIte] at hm
    unfold expect
    rw [← hm]

-- Lift `poly_eq_sum_krawtchoukPoly` from `ℚ[X]` to `ℝ[X]` cleanly.
private theorem poly_eq_sum_krawtchoukPoly_real {m c d : Nat} (hc : 1 ≤ c) (hd : d ≤ m)
    (g : Polynomial ℝ) (hg : g.natDegree ≤ d) :
    ∃ α : Fin (d + 1) → ℝ,
      g = ∑ t : Fin (d + 1), α t • (krawtchoukPoly m c t.1).map (algebraMap ℚ ℝ) := by
  induction d generalizing g with
  | zero =>
      have hdeg0 : g.natDegree = 0 := Nat.eq_zero_of_le_zero hg
      obtain ⟨r, hr⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
      have hk0 : (krawtchoukPoly m c 0).map (algebraMap ℚ ℝ) = 1 := by
        have hq : krawtchoukPoly m c 0 = 1 := by simp [krawtchoukPoly, binomPoly]
        rw [hq, Polynomial.map_one]
      refine ⟨fun _ => r, ?_⟩
      simp [hk0, ← hr, Algebra.smul_def]
  | succ d ih =>
      let Pk : Polynomial ℝ := (krawtchoukPoly m c (d + 1)).map (algebraMap ℚ ℝ)
      have hPk_deg : Pk.natDegree = d + 1 := by
        have hq := bn13_lemma4_4_natDegree (m := m) (c := c) (t := d + 1) hc hd
        rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℝ)), hq]
      have hPk_ne : Pk.coeff (d + 1) ≠ 0 := by
        rw [← hPk_deg]
        intro h0
        have hzero : Pk = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
        rw [hzero, Polynomial.natDegree_zero] at hPk_deg
        exact absurd hPk_deg.symm (Nat.succ_ne_zero d)
      let lam := g.coeff (d + 1) / Pk.coeff (d + 1)
      let g' := g - lam • Pk
      have hg'_deg : g'.natDegree ≤ d := by
        have hle : g'.natDegree ≤ d + 1 :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le hg ((Polynomial.natDegree_smul_le _ _).trans hPk_deg.le))
        have hc0 : g'.coeff (d + 1) = 0 := by
          simp only [g', lam, Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul]
          field_simp [hPk_ne]
          ring
        by_contra hgt
        have heq : g'.natDegree = d + 1 := by omega
        have hnz : g'.coeff g'.natDegree ≠ 0 := by
          intro h0
          have hg0 : g' = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
          rw [hg0, Polynomial.natDegree_zero] at heq
          exact absurd heq.symm (Nat.succ_ne_zero d)
        rw [heq] at hnz
        exact hnz hc0
      obtain ⟨α₀, hα₀⟩ := ih (Nat.le_of_succ_le hd) g' hg'_deg
      let α : Fin (d + 2) → ℝ := fun i =>
        if h : i.1 ≤ d then α₀ ⟨i.1, Nat.lt_succ_of_le h⟩ else lam
      refine ⟨α, ?_⟩
      rw [Fin.sum_univ_castSucc]
      have hfront : (∑ i : Fin d.succ, α (Fin.castSucc i) •
          (krawtchoukPoly m c (Fin.castSucc i).1).map (algebraMap ℚ ℝ)) = g' := by
        rw [hα₀]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : (Fin.castSucc i).1 ≤ d := Nat.le_of_lt_succ i.isLt
        dsimp only [α]
        split_ifs with hlt
        · simp
        · exact absurd hi hlt
      have hlast : α (Fin.last d.succ) •
          (krawtchoukPoly m c (Fin.last d.succ).1).map (algebraMap ℚ ℝ) = lam • Pk := by
        have hnot : ¬ (Fin.last d.succ).1 ≤ d := by simp
        simp [α, hnot, Pk]
      rw [hfront, hlast]
      simp [g', Pk]

/-- **`BN13` Lemma 6.2 (`ℝ`-Polynomial Farkas Characterization):**
Assume `1 ≤ c` and `d ≤ m`. Then `P_d^{(m,c)} ≠ ∅` iff every `f ∈ ℝ[X]` of degree `≤ d`
satisfying `f(m) = 1` and `f(w) ≤ 0` (`w < m`) satisfies `𝔼_{w ∼ bin_{m,c}}[f(w)] ≤ 0`. -/
theorem bn13_lemma6_2 {m c d : Nat} (hc : 1 ≤ c) (hd : d ≤ m) (π : RegPartition m c) :
    PolytopeNonempty π d ↔
      ∀ f : Polynomial ℝ, f.natDegree ≤ d →
        f.eval (m : ℝ) = 1 → (∀ w : Nat, w < m → f.eval (w : ℝ) ≤ 0) →
        ∑ w : Fin (m + 1), ((binDist m c).p w : ℝ) * f.eval (w.1 : ℝ) ≤ 0 := by
  constructor
  · intro hne f hfdeg hfm hfw
    obtain ⟨γ, hm0, horth⟩ := (polytopeNonempty_iff_weightPolytopeNonempty hc hd π).mp hne
    obtain ⟨α, hα⟩ := poly_eq_sum_krawtchoukPoly_real hc hd f hfdeg
    have hexp_eq : ∀ ν : QDist (Fin (m + 1)),
        (∑ w : Fin (m + 1), (ν.p w : ℝ) * f.eval (w.1 : ℝ)) =
          ∑ t : Fin (d + 1), α t *
            ((expect ν (fun w => krawtchouk m c t.1 w.1) : ℚ) : ℝ) := by
      intro ν
      have hval : ∀ w : Fin (m + 1), f.eval (w.1 : ℝ) =
          ∑ t : Fin (d + 1), α t * (krawtchouk m c t.1 w.1 : ℝ) := by
        intro w
        conv_lhs => rw [hα]
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Polynomial.eval_smul, smul_eq_mul]
        have hk : ((krawtchoukPoly m c t.1).map (algebraMap ℚ ℝ)).eval (w.1 : ℝ) =
            (krawtchouk m c t.1 w.1 : ℝ) := by
          have h1 : ((krawtchoukPoly m c t.1).map (algebraMap ℚ ℝ)).eval ((algebraMap ℚ ℝ) (w.1 : ℚ)) =
              (algebraMap ℚ ℝ) ((krawtchoukPoly m c t.1).eval (w.1 : ℚ)) := by
            simp [Polynomial.eval_map]
          rw [show (w.1 : ℝ) = (algebraMap ℚ ℝ) (w.1 : ℚ) from by norm_cast, h1,
            krawtchoukPoly_eval hc ((Nat.le_of_lt_succ t.isLt).trans hd) (Nat.le_of_lt_succ w.isLt)]
          rfl
        rw [hk]
      simp_rw [hval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold expect
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => by ring
    have hbin_eq : (∑ w : Fin (m + 1), ((binDist m c).p w : ℝ) * f.eval (w.1 : ℝ)) =
        ∑ w : Fin (m + 1), (γ.p w : ℝ) * f.eval (w.1 : ℝ) := by
      rw [hexp_eq (binDist m c), hexp_eq γ]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht0 : t.1 = 0
      · have hk1 : ∀ ν : QDist (Fin (m + 1)),
            expect ν (fun w => krawtchouk m c t.1 w.1) = 1 := fun ν => by
          have hkt : ∀ w : Fin (m + 1), krawtchouk m c t.1 w.1 = 1 := fun w => by
            rw [ht0]; exact krawtchouk_zero_eq_one hc (Nat.le_of_lt_succ w.isLt)
          unfold expect; simp_rw [hkt, mul_one]; exact ν.sum_one
        rw [hk1 (binDist m c), hk1 γ]
      · have ht1 : 1 ≤ t.1 := Nat.pos_of_ne_zero ht0
        have htd : t.1 ≤ d := Nat.le_of_lt_succ t.isLt
        rw [expect_binDist_krawtchouk_eq_zero hc ht1 (htd.trans hd), horth t.1 ht1 htd]
    rw [hbin_eq]
    refine Finset.sum_nonpos fun w _ => ?_
    by_cases hwm : w.1 = m
    · have hwfin : w = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hwm
      rw [hwfin, hm0, Rat.cast_zero, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast γ.nonneg w)
        (hfw w.1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ w.isLt) hwm))
  · intro hreal
    rw [bn13_lemma6_2_rat hc hd π]
    intro f hfdeg hfm hfw
    let fR : Polynomial ℝ := f.map (algebraMap ℚ ℝ)
    have hfR_deg : fR.natDegree ≤ d :=
      (Polynomial.natDegree_map_le).trans hfdeg
    have hfR_m : fR.eval (m : ℝ) = 1 := by
      have h : fR.eval ((algebraMap ℚ ℝ) (m : ℚ)) = (algebraMap ℚ ℝ) (f.eval (m : ℚ)) := by
        simp [fR, Polynomial.eval_map]
      rw [hfm] at h
      simpa using h
    have hfR_w : ∀ w : Nat, w < m → fR.eval (w : ℝ) ≤ 0 := fun w hwm => by
      have h : fR.eval ((algebraMap ℚ ℝ) (w : ℚ)) = (algebraMap ℚ ℝ) (f.eval (w : ℚ)) := by
        simp [fR, Polynomial.eval_map]
      have hq : (algebraMap ℚ ℝ) (f.eval (w : ℚ)) ≤ 0 := by
        simpa using (Rat.cast_nonpos (K := ℝ)).mpr (hfw w hwm)
      simpa using h.symm ▸ hq
    have hr := hreal fR hfR_deg hfR_m hfR_w
    have hexp_r : ((expect (binDist m c) (fun w => f.eval (w.1 : ℚ)) : ℚ) : ℝ) =
        ∑ w : Fin (m + 1), ((binDist m c).p w : ℝ) * fR.eval (w.1 : ℝ) := by
      unfold expect
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hev : ((f.eval (w.1 : ℚ) : ℚ) : ℝ) = fR.eval (w.1 : ℝ) := by
        have h1 : fR.eval ((algebraMap ℚ ℝ) (w.1 : ℚ)) = (algebraMap ℚ ℝ) (f.eval (w.1 : ℚ)) := by
          simp [fR, Polynomial.eval_map]
        rw [show (w.1 : ℝ) = (algebraMap ℚ ℝ) (w.1 : ℚ) from by norm_cast, h1]
        rfl
      rw [Rat.cast_mul, hev]
    rw [← hexp_r] at hr
    exact (Rat.cast_nonpos (K := ℝ)).mp hr

end PolytopeAndDuality

/-! ## Section 2: Discrete Chebyshev Alternating Minimax (`Lemmas 6.4 & 6.5`) -/

section ChebyshevMinimax

/-- Odd double-product `oddDoubleProd k := ∏_{u=0}^{k-1} (2u + 1)` (`1` for `k = 0`). -/
def oddDoubleProd (k : Nat) : Nat :=
  ∏ u ∈ Finset.range k, (2 * u + 1)

private theorem oddDoubleProd_mul_two_pow_mul_factorial (k : Nat) :
    oddDoubleProd k * 2 ^ k * Nat.factorial k = Nat.factorial (2 * k) := by
  induction k with
  | zero => simp [oddDoubleProd]
  | succ k ih =>
      have hstep : oddDoubleProd (k + 1) = oddDoubleProd k * (2 * k + 1) :=
        Finset.prod_range_succ (fun u => 2 * u + 1) k
      have h2k : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
      rw [hstep, pow_succ, Nat.factorial_succ k, h2k, Nat.factorial_succ, Nat.factorial_succ]
      calc oddDoubleProd k * (2 * k + 1) * (2 ^ k * 2) * ((k + 1) * Nat.factorial k)
          = (oddDoubleProd k * 2 ^ k * Nat.factorial k) * (2 * k + 1) * (2 * k + 2) := by ring
        _ = Nat.factorial (2 * k) * (2 * k + 1) * (2 * k + 2) := by rw [ih]
        _ = (2 * k + 1 + 1) * ((2 * k + 1) * Nat.factorial (2 * k)) := by ring

-- Stirling upper bound `k! ≤ e · √k · (k / e)^k` for `k ≥ 1`.
private theorem factorial_le_stirling_upper {k : Nat} (hk : 1 ≤ k) :
    (Nat.factorial k : ℝ) ≤
      Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  have hk_eq : k = (k - 1) + 1 := by omega
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le (k - 1))
  dsimp only [Function.comp_apply] at hanti
  rw [show (k - 1).succ = k from by omega, show Nat.succ 0 = 1 from rfl,
    Stirling.stirlingSeq_one] at hanti
  rw [Stirling.stirlingSeq] at hanti
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hden_pos : 0 < Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by positivity
  rw [div_le_iff₀ hden_pos] at hanti
  have hsqrt : Real.sqrt (2 * (k : ℝ)) = Real.sqrt 2 * Real.sqrt (k : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  calc (Nat.factorial k : ℝ)
      ≤ (Real.exp 1 / Real.sqrt 2) * (Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) :=
          hanti
    _ = Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
          rw [hsqrt]
          field_simp [h2ne]

-- Lower bound `oddDoubleProd k ≥ (2 √π / e) · (2k / e)^k` for `k ≥ 1`.
private theorem oddDoubleProd_stirling_ge {k : Nat} (hk : 1 ≤ k) :
    (2 * Real.sqrt Real.pi / Real.exp 1) * ((2 * (k : ℝ)) / Real.exp 1) ^ k ≤
      (oddDoubleProd k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlow := Stirling.le_factorial_stirling (2 * k)
  have hupp := factorial_le_stirling_upper hk
  have hid : (oddDoubleProd k : ℝ) * (2 : ℝ) ^ k * (Nat.factorial k : ℝ) =
      (Nat.factorial (2 * k) : ℝ) := by
    exact_mod_cast oddDoubleProd_mul_two_pow_mul_factorial k
  have hnum : (2 * Real.sqrt Real.pi * Real.sqrt (k : ℝ)) *
      ((2 * (k : ℝ)) / Real.exp 1) ^ (2 * k) ≤ (Nat.factorial (2 * k) : ℝ) := by
    refine le_trans ?_ hlow
    have hsqrt : Real.sqrt (2 * Real.pi * ↑(2 * k)) =
        2 * Real.sqrt Real.pi * Real.sqrt (k : ℝ) := by
      have hcast : (2 : ℝ) * Real.pi * ↑(2 * k) = 4 * (Real.pi * (k : ℝ)) := by
        push_cast; ring
      rw [hcast, Real.sqrt_mul (by norm_num), Real.sqrt_mul Real.pi_pos.le]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      ring
    rw [hsqrt]
    push_cast
    exact le_rfl
  have hden_pos : 0 < (2 : ℝ) ^ k * (Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
    by positivity
  have hmul_pos : 0 < (2 : ℝ) ^ k * (Nat.factorial k : ℝ) := by
    have : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  calc (2 * Real.sqrt Real.pi / Real.exp 1) * ((2 * (k : ℝ)) / Real.exp 1) ^ k
      = (2 * Real.sqrt Real.pi * Real.sqrt (k : ℝ) * ((2 * (k : ℝ)) / Real.exp 1) ^ (2 * k)) /
          ((2 : ℝ) ^ k * (Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k)) := by
          have hsne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          have hep : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          rw [two_mul k, pow_add]
          field_simp [hsne, hk_ne, hep]
          ring
    _ ≤ (Nat.factorial (2 * k) : ℝ) /
          ((2 : ℝ) ^ k * (Real.exp 1 * Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k)) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
    _ ≤ (Nat.factorial (2 * k) : ℝ) / ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmul_pos
            (mul_le_mul_of_nonneg_left hupp (by positivity))
    _ = (oddDoubleProd k : ℝ) := by
          rw [← hid]
          field_simp [hmul_pos.ne']

-- Minimization of `oddDoubleProd j * oddDoubleProd (d - j)` at `j = d / 2` (`Eq (17)`).
private theorem oddDoubleProd_min_mid {d j : Nat} (hj : j ≤ d) :
    oddDoubleProd (d / 2) * oddDoubleProd (d - d / 2) ≤
      oddDoubleProd j * oddDoubleProd (d - j) := by
  have hstep : ∀ k : Nat, k < d / 2 →
      oddDoubleProd (k + 1) * oddDoubleProd (d - (k + 1)) ≤
        oddDoubleProd k * oddDoubleProd (d - k) := by
    intro k hk
    have hdk : d - k = (d - (k + 1)) + 1 := by omega
    have hk_le : 2 * k + 1 ≤ 2 * (d - (k + 1)) + 1 := by omega
    unfold oddDoubleProd
    rw [Finset.prod_range_succ (fun u => 2 * u + 1) k, hdk,
      Finset.prod_range_succ (fun u => 2 * u + 1) (d - (k + 1))]
    change (oddDoubleProd k * (2 * k + 1)) * oddDoubleProd (d - (k + 1)) ≤
      oddDoubleProd k * (oddDoubleProd (d - (k + 1)) * (2 * (d - (k + 1)) + 1))
    calc oddDoubleProd k * (2 * k + 1) * oddDoubleProd (d - (k + 1))
        = (oddDoubleProd k * oddDoubleProd (d - (k + 1))) * (2 * k + 1) := by ring
      _ ≤ (oddDoubleProd k * oddDoubleProd (d - (k + 1))) * (2 * (d - (k + 1)) + 1) :=
          Nat.mul_le_mul_left _ hk_le
      _ = _ := by ring
  have hsymm : ∀ j' : Nat, j' ≤ d →
      oddDoubleProd (d / 2) * oddDoubleProd (d - d / 2) ≤
        oddDoubleProd j' * oddDoubleProd (d - j') := by
    have hdown : ∀ n : Nat, n ≤ d / 2 →
        oddDoubleProd (d / 2) * oddDoubleProd (d - d / 2) ≤
          oddDoubleProd (d / 2 - n) * oddDoubleProd (d - (d / 2 - n)) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
          have h1 := ih (Nat.le_of_succ_le hn)
          have h2 := hstep (d / 2 - (n + 1)) (by omega)
          have heq : d / 2 - (n + 1) + 1 = d / 2 - n := by omega
          rw [heq] at h2
          exact h1.trans h2
    intro j' hj'
    by_cases hle : j' ≤ d / 2
    · have := hdown (d / 2 - j') (by omega)
      have heq : d / 2 - (d / 2 - j') = j' := by omega
      rwa [heq] at this
    · have hgt : d - j' ≤ d / 2 := by omega
      have := hdown (d / 2 - (d - j')) (by omega)
      have heq : d / 2 - (d / 2 - (d - j')) = d - j' := by omega
      have heq2 : d - (d - j') = j' := by omega
      rw [heq, heq2] at this
      rwa [Nat.mul_comm (oddDoubleProd (d - j')) (oddDoubleProd j')] at this
  exact hsymm j hj

-- Key inequality `(18)` on odd double products: for `5 ≤ d`, `(3 / d) * (d / e)^d ≤ P_{d/2}`.
private theorem oddDoubleProd_mid_lb {d : Nat} (hd : 5 ≤ d) :
    (3 / (d : ℝ)) * ((d : ℝ) / Real.exp 1) ^ d ≤
      (oddDoubleProd (d / 2) : ℝ) * (oddDoubleProd (d - d / 2) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hconst : (3 / (d : ℝ)) ≤ 4 * Real.pi / (Real.exp 1) ^ 2 := by
    have h4pi : 12 < 4 * Real.pi := by linarith
    have he2 : (Real.exp 1) ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
    have h1 : (3 : ℝ) / (d : ℝ) ≤ 3 / 5 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hd)
    have h2 : (3 : ℝ) / 5 < 12 / 9 := by norm_num
    have h3 : (12 : ℝ) / 9 < 4 * Real.pi / (Real.exp 1) ^ 2 := by
      refine div_lt_div_of_pos_left (by norm_num) (by positivity) he2 |>.trans ?_
      exact div_lt_div_of_pos_right h4pi (by positivity)
    linarith
  have hk_ge : 2 ≤ d / 2 := by omega
  have hst := oddDoubleProd_stirling_ge (by omega : 1 ≤ d / 2)
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hhalf : d / 2 = k := by omega
    have hsub : d - d / 2 = k := by omega
    have hd_eq : (d : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (by omega : d = 2 * k)
    rw [hhalf] at hst
    rw [hsub, hhalf]
    have hsq : ((2 * Real.sqrt Real.pi / Real.exp 1) * ((2 * (k : ℝ)) / Real.exp 1) ^ k) ^ 2 ≤
        (oddDoubleProd k : ℝ) * (oddDoubleProd k : ℝ) := by
      have hn : 0 ≤ (2 * Real.sqrt Real.pi / Real.exp 1) * ((2 * (k : ℝ)) / Real.exp 1) ^ k :=
        by positivity
      nlinarith
    have hid : ((2 * Real.sqrt Real.pi / Real.exp 1) * ((2 * (k : ℝ)) / Real.exp 1) ^ k) ^ 2 =
        (4 * Real.pi / (Real.exp 1) ^ 2) * ((d : ℝ) / Real.exp 1) ^ d := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, ← pow_mul, ← hd_eq]
      have h2 : d = k * 2 := by omega
      rw [h2, pow_mul]
      ring
    rw [hid] at hsq
    exact le_trans (mul_le_mul_of_nonneg_right hconst (by positivity)) hsq
  · have hhalf : d / 2 = k := by omega
    have hsub : d - d / 2 = k + 1 := by omega
    have hodd_succ : oddDoubleProd (k + 1) = oddDoubleProd k * (2 * k + 1) :=
      Finset.prod_range_succ (fun u => 2 * u + 1) k
    have hk2 : 2 ≤ k := by omega
    have hd_eq : (d : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (by omega : d = 2 * k + 1)
    rw [hhalf] at hst
    rw [hsub, hhalf, hodd_succ, Nat.cast_mul]
    have hsq : ((2 * Real.sqrt Real.pi / Real.exp 1) * ((2 * (k : ℝ)) / Real.exp 1) ^ k) ^ 2 *
        ((2 * (k : ℝ) + 1 : ℝ)) ≤
        (oddDoubleProd k : ℝ) * ((oddDoubleProd k : ℝ) * ((2 * k + 1 : Nat) : ℝ)) := by
      have hn : 0 ≤ (2 * Real.sqrt Real.pi / Real.exp 1) * ((2 * (k : ℝ)) / Real.exp 1) ^ k :=
        by positivity
      have hsq0 : ((2 * Real.sqrt Real.pi / Real.exp 1) * ((2 * (k : ℝ)) / Real.exp 1) ^ k) ^ 2 ≤
          (oddDoubleProd k : ℝ) * (oddDoubleProd k : ℝ) := by
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hsq0 (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1)
      have hcast : ((2 * k + 1 : Nat) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      exact hmul.trans_eq (by ring)
    have he_ratio : (1 : ℝ) ≤ Real.exp 1 * ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) ^ (2 * k) := by
      have hkpos : (0 : ℝ) < 2 * (k : ℝ) := by
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        linarith
      have hadd := Real.add_one_le_exp (1 / (2 * (k : ℝ)))
      have hbase : 1 / (2 * (k : ℝ)) + 1 = (2 * (k : ℝ) + 1) / (2 * (k : ℝ)) := by
        field_simp [hkpos.ne']; ring
      rw [hbase] at hadd
      have hpow := pow_le_pow_left₀ (by positivity) hadd (2 * k)
      have hexp_eq : (Real.exp (1 / (2 * (k : ℝ)))) ^ (2 * k) = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        push_cast
        congr 1
        field_simp [hkpos.ne']
      rw [hexp_eq] at hpow
      have hprod : ((2 * (k : ℝ) + 1) / (2 * (k : ℝ))) ^ (2 * k) *
          ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) ^ (2 * k) = 1 := by
        rw [← mul_pow]
        have hdne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hkpos.ne', hdne]
        exact one_pow _
      calc (1 : ℝ) = ((2 * (k : ℝ) + 1) / (2 * (k : ℝ))) ^ (2 * k) *
              ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) ^ (2 * k) := hprod.symm
        _ ≤ Real.exp 1 * ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) ^ (2 * k) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
    have hid2 : ((2 * Real.sqrt Real.pi / Real.exp 1) * ((2 * (k : ℝ)) / Real.exp 1) ^ k) ^ 2 *
        (2 * (k : ℝ) + 1) =
        (4 * Real.pi / (Real.exp 1) ^ 2) *
          (Real.exp 1 * ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) ^ (2 * k)) *
          ((d : ℝ) / Real.exp 1) ^ d := by
      have hdne : (d : ℝ) ≠ 0 := hd_pos.ne'
      have hep : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hk_e : (d : ℝ) = 2 * (k : ℝ) + 1 := hd_eq
      have hd_odd : d = 2 * k + 1 := by omega
      have hk2 : k * 2 = 2 * k := mul_comm k 2
      have hrhs : ((d : ℝ) / Real.exp 1) ^ d =
          ((d : ℝ) / Real.exp 1) ^ (2 * k) * ((d : ℝ) / Real.exp 1) := by
        rw [hd_odd, pow_succ]
      rw [hrhs]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, ← pow_mul, hk2]
      simp_rw [div_pow, mul_pow]
      rw [← hk_e]
      field_simp [hep, hk_e]
      ring
    have hlow3 : (4 * Real.pi / (Real.exp 1) ^ 2) * ((d : ℝ) / Real.exp 1) ^ d ≤
        (4 * Real.pi / (Real.exp 1) ^ 2) *
          (Real.exp 1 * ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) ^ (2 * k)) *
          ((d : ℝ) / Real.exp 1) ^ d := by
      have h1 : (4 * Real.pi / (Real.exp 1) ^ 2) * 1 ≤
          (4 * Real.pi / (Real.exp 1) ^ 2) *
            (Real.exp 1 * ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left he_ratio (by positivity)
      rw [mul_one] at h1
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact (mul_le_mul_of_nonneg_right hconst (by positivity)).trans (hlow3.trans (hid2 ▸ hsq))

/-- **`BN13` Lemma 6.5 (`Discrete Alternating Chebyshev Polynomial`):**
For `5 ≤ d`, `0 < a < b`, and `2 * d < b - a`, there exist strictly increasing integers
`a ≤ A 0 < A 1 < ... < A d ≤ b` and a degree-`d` polynomial `gstar : Polynomial ℝ` such that
`gstar.eval 0 = 1`, `gstar` alternates signs strictly on consecutive `A j`, and
`(3 / d) * ((b - a - 2 * d) / (2 * Real.exp 1 * b)) ^ d ≤ |gstar.eval (A j)|` for all `j`. -/
theorem bn13_lemma6_5 {d a b : Nat} (hd : 5 ≤ d) (ha0 : 0 < a) (hab : a < b)
    (hgap : 2 * d < b - a) :
    ∃ (A : Fin (d + 1) → Nat) (gstar : Polynomial ℝ),
      StrictMono A ∧ a ≤ A ⟨0, Nat.zero_lt_succ d⟩ ∧
      A ⟨d, Nat.lt_succ_self d⟩ ≤ b ∧ gstar.natDegree ≤ d ∧ gstar.eval 0 = 1 ∧
      (∀ j : Fin d, gstar.eval (A j.castSucc : ℝ) * gstar.eval (A j.succ : ℝ) < 0) ∧
      (∀ j : Fin (d + 1),
        (3 / (d : ℝ)) * (((b - a - 2 * d : Nat) : ℝ) / (2 * Real.exp 1 * (b : ℝ))) ^ d ≤
          |gstar.eval (A j : ℝ)|) := by
  let _ := hab
  let r : Nat := (b - a) / (2 * d)
  have hr_pos : 1 ≤ r := Nat.div_pos hgap.le (by omega)
  have hr_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hr_ub : 2 * d * r ≤ b - a := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self (b - a) (2 * d)
  have hr_lb : b - a - 2 * d < 2 * d * r := by
    have hlt := Nat.lt_mul_div_succ (b - a) (by omega : 0 < 2 * d)
    have hm1 : 2 * d * (r + 1) = 2 * d * r + 2 * d := by ring
    dsimp only [r] at hm1 ⊢
    omega
  let A : Fin (d + 1) → Nat := fun j => a + 2 * j.1 * r
  let B : Fin d → Nat := fun i => a + (2 * i.1 + 1) * r
  have hA_mono : StrictMono A := fun j₁ j₂ hj => by
    dsimp only [A]
    have : 2 * j₁.1 * r < 2 * j₂.1 * r := Nat.mul_lt_mul_of_pos_right (by omega) hr_pos
    omega
  have hA0 : a ≤ A ⟨0, Nat.zero_lt_succ d⟩ := by simp [A]
  have hAd : A ⟨d, Nat.lt_succ_self d⟩ ≤ b := by dsimp [A]; omega
  let Gstar : Polynomial ℝ := ∏ i : Fin d, (Polynomial.X - Polynomial.C (B i : ℝ))
  have hG_deg : Gstar.natDegree ≤ d := by
    refine (Polynomial.natDegree_prod_le Finset.univ
      (fun i : Fin d => Polynomial.X - Polynomial.C (B i : ℝ))).trans ?_
    calc ∑ i : Fin d, (Polynomial.X - Polynomial.C (B i : ℝ)).natDegree
        ≤ ∑ _i : Fin d, (1 : Nat) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      _ = d := by simp
  have hG0_ne : Gstar.eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, neg_ne_zero]
    have hBpos : 0 < B i := by dsimp [B]; omega
    exact_mod_cast hBpos.ne'
  have hG0_abs : |Gstar.eval 0| ≤ (b : ℝ) ^ d := by
    have hnat : (∏ i : Fin d, B i) ≤ b ^ d := by
      calc ∏ i : Fin d, B i ≤ ∏ _i : Fin d, b :=
          Finset.prod_le_prod fun i _ => by
            dsimp [B]
            have : (2 * i.1 + 1) * r ≤ 2 * d * r := Nat.mul_le_mul_right r (by omega)
            omega
        _ = b ^ d := by simp
    rw [Polynomial.eval_prod, Finset.abs_prod]
    have hpeq : (∏ i : Fin d, |(Polynomial.X - Polynomial.C (B i : ℝ)).eval 0|) =
        ((∏ i : Fin d, B i : Nat) : ℝ) := by
      push_cast
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, abs_neg]
      exact abs_of_nonneg (Nat.cast_nonneg (B i))
    rw [hpeq]
    exact_mod_cast hnat
  let gstar : Polynomial ℝ := (Gstar.eval 0)⁻¹ • Gstar
  have hg_deg : gstar.natDegree ≤ d := (Polynomial.natDegree_smul_le _ _).trans hG_deg
  have hg0 : gstar.eval 0 = 1 := by simp [gstar, inv_mul_cancel₀ hG0_ne]
  have hGA_abs : ∀ j : Fin (d + 1),
      |Gstar.eval (A j : ℝ)| =
        (oddDoubleProd j.1 : ℝ) * (oddDoubleProd (d - j.1) : ℝ) * (r : ℝ) ^ d := by
    intro j
    rw [Polynomial.eval_prod, Finset.abs_prod]
    have hsplit : (∏ i : Fin d, |(Polynomial.X - Polynomial.C (B i : ℝ)).eval (A j : ℝ)|) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < j.1),
          |(A j : ℝ) - (B i : ℝ)|) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin d => j.1 ≤ i.1),
          |(A j : ℝ) - (B i : ℝ)|) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin d => i.1 < j.1)]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => by simp
      · refine Finset.prod_congr (by ext i; simp [not_lt]) fun i _ => by simp
    rw [hsplit]
    have hleft : (∏ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < j.1),
        |(A j : ℝ) - (B i : ℝ)|) = (oddDoubleProd j.1 : ℝ) * (r : ℝ) ^ j.1 := by
      have hfac : ∀ i ∈ Finset.univ.filter (fun i : Fin d => i.1 < j.1),
          |(A j : ℝ) - (B i : ℝ)| = ((2 * (j.1 - 1 - i.1) + 1 : Nat) : ℝ) * (r : ℝ) := by
        intro i hi
        have hij : i.1 < j.1 := (Finset.mem_filter.mp hi).2
        have hpos : B i < A j := by
          dsimp [A, B]
          have : (2 * i.1 + 1) * r < 2 * j.1 * r := Nat.mul_lt_mul_of_pos_right (by omega) hr_pos
          omega
        have hsub : (A j : ℝ) - (B i : ℝ) = ((2 * (j.1 - 1 - i.1) + 1 : Nat) : ℝ) * (r : ℝ) := by
          have hnat : A j = B i + (2 * (j.1 - 1 - i.1) + 1) * r := by
            dsimp [A, B]
            have h1 : 2 * j.1 = (2 * i.1 + 1) + (2 * (j.1 - 1 - i.1) + 1) := by omega
            calc a + 2 * j.1 * r = a + ((2 * i.1 + 1) + (2 * (j.1 - 1 - i.1) + 1)) * r := by rw [h1]
              _ = _ := by ring
          have hq : (A j : ℝ) = (B i : ℝ) + ((2 * (j.1 - 1 - i.1) + 1 : Nat) : ℝ) * (r : ℝ) := by
            exact_mod_cast hnat
          linarith
        rw [hsub, abs_of_nonneg (by positivity)]
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const]
      have hcardL : (Finset.univ.filter (fun i : Fin d => i.1 < j.1)).card = j.1 := by
        conv_rhs => rw [← Finset.card_fin j.1]
        refine Finset.card_bij
          (fun (i : Fin d) hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin j.1)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin j.1 → Nat) h)
        · intro u _
          exact ⟨⟨u.1, lt_of_lt_of_le u.isLt (Nat.le_of_lt_succ j.isLt)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, Fin.ext rfl⟩
      rw [hcardL]
      congr 1
      unfold oddDoubleProd
      push_cast
      refine Finset.prod_bij (fun i _ => j.1 - 1 - i.1) ?_ ?_ ?_ ?_
      · intro i hi
        have hij : i.1 < j.1 := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 : i₁.1 < j.1 := (Finset.mem_filter.mp hi₁).2
        have h2 : i₂.1 < j.1 := (Finset.mem_filter.mp hi₂).2
        exact Fin.ext (by omega)
      · intro u hu
        have huj : u < j.1 := Finset.mem_range.mp hu
        have hjd := j.isLt
        refine ⟨⟨j.1 - 1 - u, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by dsimp only; omega)⟩, ?_⟩
        dsimp only; omega
      · intro _ _; rfl
    have hright : (∏ i ∈ Finset.univ.filter (fun i : Fin d => j.1 ≤ i.1),
        |(A j : ℝ) - (B i : ℝ)|) = (oddDoubleProd (d - j.1) : ℝ) * (r : ℝ) ^ (d - j.1) := by
      have hfac : ∀ i ∈ Finset.univ.filter (fun i : Fin d => j.1 ≤ i.1),
          |(A j : ℝ) - (B i : ℝ)| = ((2 * (i.1 - j.1) + 1 : Nat) : ℝ) * (r : ℝ) := by
        intro i hi
        have hij : j.1 ≤ i.1 := (Finset.mem_filter.mp hi).2
        have hsub : (B i : ℝ) - (A j : ℝ) = ((2 * (i.1 - j.1) + 1 : Nat) : ℝ) * (r : ℝ) := by
          have hnat : B i = A j + (2 * (i.1 - j.1) + 1) * r := by
            dsimp [A, B]
            have h1 : 2 * i.1 + 1 = 2 * j.1 + (2 * (i.1 - j.1) + 1) := by omega
            calc a + (2 * i.1 + 1) * r = a + (2 * j.1 + (2 * (i.1 - j.1) + 1)) * r := by rw [h1]
              _ = _ := by ring
          have hq : (B i : ℝ) = (A j : ℝ) + ((2 * (i.1 - j.1) + 1 : Nat) : ℝ) * (r : ℝ) := by
            exact_mod_cast hnat
          linarith
        rw [abs_sub_comm, hsub, abs_of_nonneg (by positivity)]
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const]
      have hcardR : (Finset.univ.filter (fun i : Fin d => j.1 ≤ i.1)).card = d - j.1 := by
        conv_rhs => rw [← Finset.card_fin (d - j.1)]
        refine Finset.card_bij
          (fun (i : Fin d) hi => (⟨i.1 - j.1, by have := (Finset.mem_filter.mp hi).2; omega⟩ :
            Fin (d - j.1))) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ h
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have hv := congrArg (Fin.val : Fin (d - j.1) → Nat) h
          dsimp only at hv
          exact Fin.ext (by omega)
        · intro u _
          have hu := u.isLt
          exact ⟨⟨j.1 + u.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by dsimp only; omega)⟩,
            Fin.ext (by dsimp only; omega)⟩
      rw [hcardR]
      congr 1
      unfold oddDoubleProd
      push_cast
      refine Finset.prod_bij (fun i _ => i.1 - j.1) ?_ ?_ ?_ ?_
      · intro i hi
        have hij := (Finset.mem_filter.mp hi).2
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        exact Fin.ext (by omega)
      · intro u hu
        have hud := Finset.mem_range.mp hu
        refine ⟨⟨j.1 + u, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by dsimp only; omega)⟩, ?_⟩
        dsimp only; omega
      · intro _ _; rfl
    rw [hleft, hright]
    have hjd : j.1 + (d - j.1) = d := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
    calc (oddDoubleProd j.1 : ℝ) * (r : ℝ) ^ j.1 * ((oddDoubleProd (d - j.1) : ℝ) * (r : ℝ) ^ (d - j.1))
        = (oddDoubleProd j.1 : ℝ) * (oddDoubleProd (d - j.1) : ℝ) * ((r : ℝ) ^ j.1 * (r : ℝ) ^ (d - j.1)) :=
          by ring
      _ = _ := by rw [← pow_add, hjd]
  have hsign : ∀ j : Fin d,
      gstar.eval (A j.castSucc : ℝ) * gstar.eval (A j.succ : ℝ) < 0 := by
    intro j
    have hprod_mul : Gstar.eval (A j.castSucc : ℝ) * Gstar.eval (A j.succ : ℝ) =
        ∏ i : Fin d, ((A j.castSucc : ℝ) - (B i : ℝ)) * ((A j.succ : ℝ) - (B i : ℝ)) := by
      unfold Gstar
      rw [Polynomial.eval_prod, Polynomial.eval_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by simp
    have hG_sign : Gstar.eval (A j.castSucc : ℝ) * Gstar.eval (A j.succ : ℝ) < 0 := by
      rw [hprod_mul]
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
        (fun i => ((A j.castSucc : ℝ) - (B i : ℝ)) * ((A j.succ : ℝ) - (B i : ℝ)))
        (Finset.mem_univ j)
      rw [← hsplit]
      have hj_neg : ((A j.castSucc : ℝ) - (B j : ℝ)) * ((A j.succ : ℝ) - (B j : ℝ)) < 0 := by
        have h1 : (A j.castSucc : ℝ) - (B j : ℝ) = -(r : ℝ) := by
          have hnat : B j = A j.castSucc + r := by dsimp [A, B]; ring
          have hq : (B j : ℝ) = (A j.castSucc : ℝ) + (r : ℝ) := by exact_mod_cast hnat
          linarith
        have h2 : (A j.succ : ℝ) - (B j : ℝ) = (r : ℝ) := by
          have hnat : A j.succ = B j + r := by dsimp [A, B]; ring
          have hq : (A j.succ : ℝ) = (B j : ℝ) + (r : ℝ) := by exact_mod_cast hnat
          linarith
        rw [h1, h2]
        nlinarith
      have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase j,
          ((A j.castSucc : ℝ) - (B i : ℝ)) * ((A j.succ : ℝ) - (B i : ℝ)) := by
        refine Finset.prod_pos fun i hi => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        by_cases hlt : i.1 < j.1
        · have h1 : (B i : ℝ) < (A j.castSucc : ℝ) := by
            have hnat : B i < A j.castSucc := by
              dsimp [A, B]
              have : (2 * i.1 + 1) * r < 2 * j.1 * r := Nat.mul_lt_mul_of_pos_right (by omega) hr_pos
              omega
            exact_mod_cast hnat
          have h2 : (B i : ℝ) < (A j.succ : ℝ) := by
            exact h1.trans (by exact_mod_cast hA_mono (show j.castSucc < j.succ from Nat.lt_succ_self j.1))
          exact mul_pos (by linarith) (by linarith)
        · have hgt : j.1 < i.1 := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hij (Fin.ext h.symm))
          have h2 : (A j.succ : ℝ) < (B i : ℝ) := by
            have hnat : A j.succ < B i := by
              dsimp [A, B]
              have : 2 * (j.1 + 1) * r < (2 * i.1 + 1) * r :=
                Nat.mul_lt_mul_of_pos_right (by omega) hr_pos
              omega
            exact_mod_cast hnat
          have h1 : (A j.castSucc : ℝ) < (B i : ℝ) :=
            lt_trans (by exact_mod_cast hA_mono (show j.castSucc < j.succ from Nat.lt_succ_self j.1)) h2
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      exact mul_neg_of_neg_of_pos hj_neg hrest_pos
    have hmul_g : gstar.eval (A j.castSucc : ℝ) * gstar.eval (A j.succ : ℝ) =
        ((Gstar.eval 0)⁻¹) ^ 2 * (Gstar.eval (A j.castSucc : ℝ) * Gstar.eval (A j.succ : ℝ)) := by
      simp only [gstar, Polynomial.eval_smul, smul_eq_mul]
      ring
    rw [hmul_g]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (inv_ne_zero hG0_ne)) hG_sign
  have hmag : ∀ j : Fin (d + 1),
      (3 / (d : ℝ)) * (((b - a - 2 * d : Nat) : ℝ) / (2 * Real.exp 1 * (b : ℝ))) ^ d ≤
        |gstar.eval (A j : ℝ)| := by
    intro j
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hr_ge : ((b - a - 2 * d : Nat) : ℝ) / (2 * (d : ℝ)) ≤ (r : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have hnat : b - a - 2 * d ≤ r * (2 * d) := by linarith [hr_lb]
      exact_mod_cast hnat
    have hr_pow : (((b - a - 2 * d : Nat) : ℝ) / (2 * (d : ℝ))) ^ d ≤ (r : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity) hr_ge d
    have hmid_nat : oddDoubleProd (d / 2) * oddDoubleProd (d - d / 2) ≤
        oddDoubleProd j.1 * oddDoubleProd (d - j.1) :=
      oddDoubleProd_min_mid (Nat.le_of_lt_succ j.isLt)
    have hmid_r : (3 / (d : ℝ)) * ((d : ℝ) / Real.exp 1) ^ d ≤
        (oddDoubleProd j.1 : ℝ) * (oddDoubleProd (d - j.1) : ℝ) :=
      (oddDoubleProd_mid_lb hd).trans (by exact_mod_cast hmid_nat)
    have hGA_lb : (3 / (d : ℝ)) * (((b - a - 2 * d : Nat) : ℝ) / (2 * Real.exp 1)) ^ d ≤
        |Gstar.eval (A j : ℝ)| := by
      rw [hGA_abs j]
      calc (3 / (d : ℝ)) * (((b - a - 2 * d : Nat) : ℝ) / (2 * Real.exp 1)) ^ d
          = ((3 / (d : ℝ)) * ((d : ℝ) / Real.exp 1) ^ d) *
              (((b - a - 2 * d : Nat) : ℝ) / (2 * (d : ℝ))) ^ d := by
            symm
            rw [mul_assoc, ← mul_pow]
            congr 2
            field_simp [hd_pos.ne']
        _ ≤ ((oddDoubleProd j.1 : ℝ) * (oddDoubleProd (d - j.1) : ℝ)) * (r : ℝ) ^ d :=
            mul_le_mul hmid_r hr_pow (by positivity) (by positivity)
    have hg_eq : |gstar.eval (A j : ℝ)| = |Gstar.eval (A j : ℝ)| / |Gstar.eval 0| := by
      simp only [gstar, Polynomial.eval_smul, smul_eq_mul, abs_mul, abs_inv, inv_mul_eq_div,
        abs_div]
    have hb_pos : (0 : ℝ) < (b : ℝ) ^ d := by
      have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      exact pow_pos this d
    rw [hg_eq]
    calc (3 / (d : ℝ)) * (((b - a - 2 * d : Nat) : ℝ) / (2 * Real.exp 1 * (b : ℝ))) ^ d
        = ((3 / (d : ℝ)) * (((b - a - 2 * d : Nat) : ℝ) / (2 * Real.exp 1)) ^ d) / (b : ℝ) ^ d := by
          rw [mul_div_assoc, ← div_pow]
          congr 2
          field_simp [hb_pos.ne']
      _ ≤ |Gstar.eval (A j : ℝ)| / (b : ℝ) ^ d := div_le_div_of_nonneg_right hGA_lb hb_pos.le
      _ ≤ |Gstar.eval (A j : ℝ)| / |Gstar.eval 0| :=
          div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.mpr hG0_ne) hG0_abs
  exact ⟨A, gstar, hA_mono, hA0, hAd, hg_deg, hg0, hsign, hmag⟩

/-- **`BN13` Lemma 6.4 (`Chebyshev Discrete Polynomial Lower Bound`):**
Let `5 ≤ d`, `0 < a < b`, and `2 * d < b - a`. For any `g : Polynomial ℝ` with `g.natDegree ≤ d`
and `g.eval 0 = 1`, there exists an integer `a ≤ x₀ ≤ b` such that
`|g.eval (x₀ : ℝ)| ≥ (3 / d) · ((b - a - 2 * d) / (2 * e * b))^d`. -/
theorem bn13_lemma6_4 {d a b : Nat} (hd : 5 ≤ d) (ha0 : 0 < a) (hab : a < b)
    (hgap : 2 * d < b - a) (g : Polynomial ℝ) (hg_deg : g.natDegree ≤ d) (hg0 : g.eval 0 = 1) :
    ∃ x₀ : Nat, a ≤ x₀ ∧ x₀ ≤ b ∧
      (3 / (d : ℝ)) * (((b - a - 2 * d : Nat) : ℝ) / (2 * Real.exp 1 * (b : ℝ))) ^ d ≤
        |g.eval (x₀ : ℝ)| := by
  obtain ⟨A, gstar, hA_mono, hA0, hAd, hgstar_deg, hgstar0, hsign, hmag⟩ :=
    bn13_lemma6_5 hd ha0 hab hgap
  by_contra hnone
  push Not at hnone
  have hlt : ∀ j : Fin (d + 1), |g.eval (A j : ℝ)| < |gstar.eval (A j : ℝ)| := by
    intro j
    have hAj_ge : A ⟨0, Nat.zero_lt_succ d⟩ ≤ A j := by
      by_cases h0 : j.1 = 0
      · exact le_of_eq (congrArg A (Fin.ext h0).symm)
      · exact (hA_mono (show ⟨0, Nat.zero_lt_succ d⟩ < j from Nat.pos_of_ne_zero h0)).le
    have hAj_le : A j ≤ A ⟨d, Nat.lt_succ_self d⟩ := by
      by_cases hd' : j.1 = d
      · exact le_of_eq (congrArg A (Fin.ext hd'))
      · exact (hA_mono (show j < ⟨d, Nat.lt_succ_self d⟩ from
          Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hd')).le
    exact (hnone (A j) (hA0.trans hAj_ge) (hAj_le.trans hAd)).trans_le (hmag j)
  let err : Polynomial ℝ := gstar - g
  have herr_deg : err.natDegree ≤ d :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hgstar_deg hg_deg)
  have herr0 : err.eval 0 = 0 := by simp [err, hgstar0, hg0]
  have herr_ne : err ≠ 0 := by
    intro h0
    have h0' := hlt ⟨0, Nat.zero_lt_succ d⟩
    have hev : g.eval (A ⟨0, Nat.zero_lt_succ d⟩ : ℝ) =
        gstar.eval (A ⟨0, Nat.zero_lt_succ d⟩ : ℝ) := by
      have := congrArg (Polynomial.eval (A ⟨0, Nat.zero_lt_succ d⟩ : ℝ)) h0
      simp only [err, Polynomial.eval_sub, Polynomial.eval_zero, sub_eq_zero] at this
      exact this.symm
    rw [hev] at h0'
    exact lt_irrefl _ h0'
  have herr_sign : ∀ j : Fin d,
      err.eval (A j.castSucc : ℝ) * err.eval (A j.succ : ℝ) < 0 := by
    intro j
    have hsame : ∀ k : Fin (d + 1), 0 < err.eval (A k : ℝ) * gstar.eval (A k : ℝ) := by
      intro k
      have hk := hlt k
      have heq : err.eval (A k : ℝ) * gstar.eval (A k : ℝ) =
          (gstar.eval (A k : ℝ)) ^ 2 - g.eval (A k : ℝ) * gstar.eval (A k : ℝ) := by
        simp [err]; ring
      rw [heq, sub_pos]
      have hmul : g.eval (A k : ℝ) * gstar.eval (A k : ℝ) ≤
          |g.eval (A k : ℝ)| * |gstar.eval (A k : ℝ)| := by
        calc g.eval (A k : ℝ) * gstar.eval (A k : ℝ)
            ≤ |g.eval (A k : ℝ) * gstar.eval (A k : ℝ)| := le_abs_self _
          _ = |g.eval (A k : ℝ)| * |gstar.eval (A k : ℝ)| := abs_mul _ _
      have hsq : |g.eval (A k : ℝ)| * |gstar.eval (A k : ℝ)| < (gstar.eval (A k : ℝ)) ^ 2 := by
        have hpos : 0 < |gstar.eval (A k : ℝ)| := lt_of_le_of_lt (abs_nonneg _) hk
        calc |g.eval (A k : ℝ)| * |gstar.eval (A k : ℝ)|
            < |gstar.eval (A k : ℝ)| * |gstar.eval (A k : ℝ)| := mul_lt_mul_of_pos_right hk hpos
          _ = (gstar.eval (A k : ℝ)) ^ 2 := by rw [← sq, sq_abs]
      linarith
    have hpos_prod := mul_pos (hsame j.castSucc) (hsame j.succ)
    have hrearr : (err.eval (A j.castSucc : ℝ) * gstar.eval (A j.castSucc : ℝ)) *
        (err.eval (A j.succ : ℝ) * gstar.eval (A j.succ : ℝ)) =
        (err.eval (A j.castSucc : ℝ) * err.eval (A j.succ : ℝ)) *
        (gstar.eval (A j.castSucc : ℝ) * gstar.eval (A j.succ : ℝ)) := by ring
    rw [hrearr] at hpos_prod
    have hgn := hsign j
    by_contra hnonneg
    push Not at hnonneg
    have hnonpos : (err.eval (A j.castSucc : ℝ) * err.eval (A j.succ : ℝ)) *
        (gstar.eval (A j.castSucc : ℝ) * gstar.eval (A j.succ : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnonneg hgn.le
    linarith
  have hroots_mid : ∀ j : Fin d, ∃ z : ℝ,
      (A j.castSucc : ℝ) < z ∧ z < (A j.succ : ℝ) ∧ err.eval z = 0 := by
    intro j
    have hlt_A : (A j.castSucc : ℝ) < (A j.succ : ℝ) := by
      exact_mod_cast hA_mono (show j.castSucc < j.succ from Nat.lt_succ_self j.1)
    have hcont : ContinuousOn (fun x => err.eval x) (Set.Icc (A j.castSucc : ℝ) (A j.succ : ℝ)) :=
      err.continuous.continuousOn
    have hprod := herr_sign j
    have hcases : (err.eval (A j.castSucc : ℝ) < 0 ∧ 0 < err.eval (A j.succ : ℝ)) ∨
        (0 < err.eval (A j.castSucc : ℝ) ∧ err.eval (A j.succ : ℝ) < 0) := by
      rcases lt_trichotomy (err.eval (A j.castSucc : ℝ)) 0 with h1 | h1 | h1
      · left; exact ⟨h1, by nlinarith⟩
      · simp [h1] at hprod
      · right; exact ⟨h1, by nlinarith⟩
    rcases hcases with ⟨hL, hR⟩ | ⟨hL, hR⟩
    · have hivt := intermediate_value_Icc hlt_A.le hcont
      obtain ⟨z, hzIcc, hz0⟩ := hivt ⟨hL.le, hR.le⟩
      dsimp only at hz0
      have hneL : z ≠ (A j.castSucc : ℝ) := fun h => by rw [← h, hz0] at hL; linarith
      have hneR : z ≠ (A j.succ : ℝ) := fun h => by rw [← h, hz0] at hR; linarith
      exact ⟨z, lt_of_le_of_ne hzIcc.1 hneL.symm, lt_of_le_of_ne hzIcc.2 hneR, hz0⟩
    · have hivt := intermediate_value_Icc' hlt_A.le hcont
      obtain ⟨z, hzIcc, hz0⟩ := hivt ⟨hR.le, hL.le⟩
      dsimp only at hz0
      have hneL : z ≠ (A j.castSucc : ℝ) := fun h => by rw [← h, hz0] at hL; linarith
      have hneR : z ≠ (A j.succ : ℝ) := fun h => by rw [← h, hz0] at hR; linarith
      exact ⟨z, lt_of_le_of_ne hzIcc.1 hneL.symm, lt_of_le_of_ne hzIcc.2 hneR, hz0⟩
  let r : Fin d → ℝ := fun j => Classical.choose (hroots_mid j)
  have hr_spec : ∀ j : Fin d,
      (A j.castSucc : ℝ) < r j ∧ r j < (A j.succ : ℝ) ∧ err.eval (r j) = 0 :=
    fun j => Classical.choose_spec (hroots_mid j)
  have hr_inj : Function.Injective r := by
    intro j₁ j₂ hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have h1 : r j₁ < (A j₁.succ : ℝ) := (hr_spec j₁).2.1
      have h2 : (A j₁.succ : ℝ) ≤ (A j₂.castSucc : ℝ) := by
        have hle : j₁.succ ≤ j₂.castSucc := Nat.succ_le_of_lt hlt'
        exact_mod_cast hA_mono.monotone hle
      have h3 : (A j₂.castSucc : ℝ) < r j₂ := (hr_spec j₂).1
      linarith
    · have h1 : r j₂ < (A j₂.succ : ℝ) := (hr_spec j₂).2.1
      have h2 : (A j₂.succ : ℝ) ≤ (A j₁.castSucc : ℝ) := by
        have hle : j₂.succ ≤ j₁.castSucc := Nat.succ_le_of_lt hgt'
        exact_mod_cast hA_mono.monotone hle
      have h3 : (A j₁.castSucc : ℝ) < r j₁ := (hr_spec j₁).1
      linarith
  have hr_pos : ∀ j : Fin d, 0 < r j := fun j => by
    have hposA : (0 : ℝ) < (A j.castSucc : ℝ) := by
      have : 0 < A j.castSucc := lt_of_lt_of_le ha0 (hA0.trans (hA_mono.monotone (Nat.zero_le _)))
      exact_mod_cast this
    exact hposA.trans (hr_spec j).1
  let rootSet : Finset ℝ := insert 0 (Finset.univ.image r)
  have hcard_roots : rootSet.card = d + 1 := by
    have hnot0 : (0 : ℝ) ∉ Finset.univ.image r := by
      rintro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      linarith [hr_pos j]
    rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hr_inj,
      Finset.card_fin]
  have hsub : rootSet.val ⊆ err.roots := by
    intro x hx
    change x ∈ rootSet at hx
    rw [Polynomial.mem_roots herr_ne, Polynomial.IsRoot]
    rcases Finset.mem_insert.mp hx with rfl | himg
    · exact herr0
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp himg
      exact (hr_spec j).2.2
  have hnodup : rootSet.val.Nodup := rootSet.nodup
  have hle_m : d + 1 ≤ Multiset.card err.roots := by
    rw [← hcard_roots]
    exact Multiset.card_le_card (Multiset.le_iff_subset hnodup |>.mpr hsub)
  have hle_deg := hle_m.trans err.card_roots'
  omega

end ChebyshevMinimax

/-! ## Section 3: Binomial Tail Ratio & Polytope Nonemptiness (`Lemmas 6.6 & 6.3`) -/

section TailRatioAndExistence

/-- Exact `c = 1` equality `(1 - 3 / 4)^3 = 1 / 64` for Lemma 6.6 tightness check. -/
theorem c_eq_one_equality_check :
    (1 - (3 : ℚ) / (2 : ℚ) ^ (1 + 1)) ^ (3 * 2 ^ (1 - 1)) = 1 / 64 := by
  norm_num

/-- Uniform lower bound `(1 - 3 / 2^{c+1})^{3 · 2^{c-1}} ≥ 1 / 64` for all `c ≥ 1` (`§6.2`). -/
theorem one_sub_three_div_pow_ge_one_sixtyfourth {c : Nat} (hc : 1 ≤ c) :
    (1 / 64 : ℝ) ≤ (1 - (3 : ℝ) / (2 : ℝ) ^ (c + 1)) ^ (3 * 2 ^ (c - 1)) := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ c hc ih =>
      have hpow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (c + 1) := by
        have : 4 ≤ 2 ^ (c + 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        exact_mod_cast this
      have hstep : 1 - (3 : ℝ) / (2 : ℝ) ^ (c + 1) ≤
          (1 - (3 : ℝ) / (2 : ℝ) ^ (c + 2)) ^ 2 := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (c + 1) := by positivity
        have hsq : (1 - (3 : ℝ) / (2 : ℝ) ^ (c + 2)) ^ 2 =
            1 - (3 : ℝ) / (2 : ℝ) ^ (c + 1) + ((3 : ℝ) / (2 : ℝ) ^ (c + 2)) ^ 2 := by
          rw [pow_succ (2 : ℝ) (c + 1)]
          ring
        rw [hsq]
        linarith [sq_nonneg ((3 : ℝ) / (2 : ℝ) ^ (c + 2))]
      have hnonneg : 0 ≤ 1 - (3 : ℝ) / (2 : ℝ) ^ (c + 1) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have hpow_idx : 3 * 2 ^ (c + 1 - 1) = 2 * (3 * 2 ^ (c - 1)) := by
        have hc1 : c + 1 - 1 = (c - 1) + 1 := by omega
        rw [hc1, pow_succ]
        ring
      rw [hpow_idx, pow_mul]
      exact ih.trans (pow_le_pow_left₀ hnonneg hstep (3 * 2 ^ (c - 1)))

/-- Explicit guard verification: for `c ≤ 7`, `2^{2c} < 200 · 2^c`, so the hypothesis
`200 · 2^c ≤ m ≤ 2^{2c}` of Lemmas 6.3 and 6.6 is vacuously false below `c = 8`. -/
theorem c_lt_eight_vacuous {c : Nat} (hc : c ≤ 7) : 2 ^ (2 * c) < 200 * 2 ^ c := by
  interval_cases c <;> decide

-- Helper: `((2 * e / 5) ^ ρ : ℝ) ≥ 64 * e * √(3 * ρ)` for all `ρ ≥ 100` (`§6.2`).
private theorem exp_ratio_ge_sqrt_tail {ρ : Nat} (hρ : 100 ≤ ρ) :
    64 * Real.exp 1 * Real.sqrt (3 * (ρ : ℝ)) ≤ (2 * Real.exp 1 / 5) ^ ρ := by
  have he_lo : (2718281828 : ℝ) / 1000000000 < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (27182818286 : ℝ) / 10000000000 :=
    Real.exp_one_lt_d9.trans_le (by norm_num)
  have hbase_lo : (10873 : ℝ) / 10000 ≤ 2 * Real.exp 1 / 5 := by linarith
  have hcoef : 64 * Real.exp 1 ≤ 174 := by linarith
  have hmain : ∀ k : Nat, 100 ≤ k →
      (174 : ℝ) * Real.sqrt (3 * (k : ℝ)) ≤ ((10873 : ℝ) / 10000) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
        have hsqrt300 : Real.sqrt (3 * ((100 : Nat) : ℝ)) ≤ 18 := by
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        have hpow100 : (3134 : ℝ) ≤ ((10873 : ℝ) / 10000) ^ 100 := by norm_num
        calc (174 : ℝ) * Real.sqrt (3 * ((100 : Nat) : ℝ))
            ≤ 174 * 18 := by linarith [hsqrt300]
          _ ≤ ((10873 : ℝ) / 10000) ^ 100 := by linarith [hpow100]
    | succ k hk ih =>
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hstep_sq : ((k : ℝ) + 1) ≤ ((10873 : ℝ) / 10000) ^ 2 * (k : ℝ) := by
          have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have hstep_rt : Real.sqrt (3 * ((k + 1 : Nat) : ℝ)) ≤
            ((10873 : ℝ) / 10000) * Real.sqrt (3 * (k : ℝ)) := by
          have h1 : 3 * ((k + 1 : Nat) : ℝ) ≤ (((10873 : ℝ) / 10000) ^ 2 * (3 * (k : ℝ))) := by
            push_cast; linarith
          calc Real.sqrt (3 * ((k + 1 : Nat) : ℝ))
              ≤ Real.sqrt (((10873 : ℝ) / 10000) ^ 2 * (3 * (k : ℝ))) := Real.sqrt_le_sqrt h1
            _ = ((10873 : ℝ) / 10000) * Real.sqrt (3 * (k : ℝ)) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        calc (174 : ℝ) * Real.sqrt (3 * ((k + 1 : Nat) : ℝ))
            ≤ ((10873 : ℝ) / 10000) * ((174 : ℝ) * Real.sqrt (3 * (k : ℝ))) := by linarith
          _ ≤ ((10873 : ℝ) / 10000) * ((10873 : ℝ) / 10000) ^ k :=
              mul_le_mul_of_nonneg_left ih (by positivity)
          _ = ((10873 : ℝ) / 10000) ^ (k + 1) := by rw [pow_succ']
  have h1 := hmain ρ hρ
  have h2 : (174 : ℝ) * Real.sqrt (3 * (ρ : ℝ)) ≤ (2 * Real.exp 1 / 5) ^ ρ :=
    h1.trans (pow_le_pow_left₀ (by positivity) hbase_lo ρ)
  have h3 : 64 * Real.exp 1 * Real.sqrt (3 * (ρ : ℝ)) ≤ (174 : ℝ) * Real.sqrt (3 * (ρ : ℝ)) :=
    mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
  exact h3.trans h2

/-- **`BN13` Lemma 6.6 (`Binomial Tail Ratio on `[m - 3ρ, m - ρ]`):**
Assume `8 ≤ c`, `200 · 2^c ≤ m ≤ 2^{2c}`, and `2^{c+1} ∣ m`. Let `ρ := m / 2^{c+1}`.
Then for every integer `x` with `m - 3 * ρ ≤ x ≤ m - ρ`,
`(binDist m c).p x / (binDist m c).p m ≥ 5 ^ ρ`. -/
theorem bn13_lemma6_6 {m c : Nat} (hc : 8 ≤ c) (hm_lo : 200 * 2 ^ c ≤ m)
    (hm_hi : m ≤ 2 ^ (2 * c)) (hdiv : 2 ^ (c + 1) ∣ m) :
    let ρ := m / 2 ^ (c + 1)
    ∀ (x : Nat) (_hxlo : m - 3 * ρ ≤ x) (hxhi : x ≤ m - ρ),
      (5 : ℝ) ^ ρ ≤ ((binDist m c).p ⟨x, by omega⟩ : ℝ) /
        ((binDist m c).p ⟨m, Nat.lt_succ_self m⟩ : ℝ) := by
  intro ρ x hxlo hxhi
  have hm_eq : m = ρ * 2 ^ (c + 1) := (Nat.div_mul_cancel hdiv).symm
  have hρ_lo : 100 ≤ ρ := by
    have h1 : m = ρ * (2 * 2 ^ c) := by rw [hm_eq, pow_succ']
    have h2 : 200 * 2 ^ c ≤ ρ * (2 * 2 ^ c) := h1 ▸ hm_lo
    nlinarith [Nat.pow_pos (by decide : 0 < 2) (n := c)]
  have hρ_hi : ρ ≤ 2 ^ (c - 1) := by
    have hm_le : ρ * 2 ^ (c + 1) ≤ 2 ^ (c - 1) * 2 ^ (c + 1) := by
      calc ρ * 2 ^ (c + 1) = m := hm_eq.symm
        _ ≤ 2 ^ (2 * c) := hm_hi
        _ = 2 ^ ((c - 1) + (c + 1)) := by congr 1; omega
        _ = 2 ^ (c - 1) * 2 ^ (c + 1) := pow_add 2 (c - 1) (c + 1)
    exact Nat.le_of_mul_le_mul_right hm_le (Nat.pow_pos (by decide))
  have h2cm1_pos : 1 ≤ 2 ^ c - 1 := by
    have : 2 ^ 1 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  have hmono_up : ∀ (y : Nat) (hy : y < m - 2 * ρ),
      (binDist m c).p ⟨y, by omega⟩ ≤ (binDist m c).p ⟨y + 1, by omega⟩ := by
    intro y hy
    unfold binDist
    dsimp only
    rw [div_le_div_iff_of_pos_right (by positivity)]
    push_cast
    have hnat : Nat.choose m y * (2 ^ c - 1) ^ y ≤ Nat.choose m (y + 1) * (2 ^ c - 1) ^ (y + 1) := by
      have hid : Nat.choose m (y + 1) * (y + 1) = Nat.choose m y * (m - y) :=
        Nat.choose_succ_right_eq m y
      have hcmp : y + 1 ≤ (m - y) * (2 ^ c - 1) := by
        have h2c : (m - y) * 2 ^ c = m * 2 ^ c - y * 2 ^ c := Nat.sub_mul m y (2 ^ c)
        have hm2 : m = 2 * ρ * 2 ^ c := by rw [hm_eq, pow_succ']; ring
        have hbound : y * 2 ^ c + 1 ≤ m * (2 ^ c - 1) := by
          have hy_le : y + 1 ≤ m - 2 * ρ := hy
          have h1 : (y + 1) * 2 ^ c ≤ (m - 2 * ρ) * 2 ^ c := Nat.mul_le_mul_right _ hy_le
          have h2 : (m - 2 * ρ) * 2 ^ c = m * (2 ^ c - 1) := by
            rw [Nat.sub_mul, Nat.mul_sub]
            congr 1
            rw [hm2]
            ring
          nlinarith [Nat.pow_pos (by decide : 0 < 2) (n := c)]
        have hy_le_m : y ≤ m := by omega
        have hsub2 : (m - y) * (2 ^ c - 1) = (m - y) * 2 ^ c - (m - y) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have hsub3 : m * (2 ^ c - 1) = m * 2 ^ c - m := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have hle_my : m - y ≤ (m - y) * 2 ^ c := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        have hle_yc : y * 2 ^ c ≤ m * 2 ^ c := Nat.mul_le_mul_right _ hy_le_m
        omega
      have hstep : Nat.choose m y * (y + 1) ≤ Nat.choose m (y + 1) * (y + 1) * (2 ^ c - 1) := by
        have h1 : Nat.choose m y * (y + 1) ≤ Nat.choose m y * ((m - y) * (2 ^ c - 1)) :=
          Nat.mul_le_mul_left _ hcmp
        calc Nat.choose m y * (y + 1) ≤ Nat.choose m y * (m - y) * (2 ^ c - 1) := by
              nlinarith
          _ = Nat.choose m (y + 1) * (y + 1) * (2 ^ c - 1) := by rw [hid]
      have hdiv_y : Nat.choose m y ≤ Nat.choose m (y + 1) * (2 ^ c - 1) := by
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos y)
        calc Nat.choose m y * (y + 1) ≤ Nat.choose m (y + 1) * (y + 1) * (2 ^ c - 1) := hstep
          _ = (Nat.choose m (y + 1) * (2 ^ c - 1)) * (y + 1) := by ring
      calc Nat.choose m y * (2 ^ c - 1) ^ y
          ≤ (Nat.choose m (y + 1) * (2 ^ c - 1)) * (2 ^ c - 1) ^ y :=
            Nat.mul_le_mul_right _ hdiv_y
        _ = Nat.choose m (y + 1) * (2 ^ c - 1) ^ (y + 1) := by rw [pow_succ']; ring
    exact_mod_cast hnat
  have hmono_dn : ∀ (y : Nat) (hy : m - 2 * ρ ≤ y) (hym : y < m),
      (binDist m c).p ⟨y + 1, by omega⟩ ≤ (binDist m c).p ⟨y, by omega⟩ := by
    intro y hy hym
    unfold binDist
    dsimp only
    rw [div_le_div_iff_of_pos_right (by positivity)]
    push_cast
    have hnat : Nat.choose m (y + 1) * (2 ^ c - 1) ^ (y + 1) ≤ Nat.choose m y * (2 ^ c - 1) ^ y := by
      have hid : Nat.choose m (y + 1) * (y + 1) = Nat.choose m y * (m - y) :=
        Nat.choose_succ_right_eq m y
      have hcmp : (m - y) * (2 ^ c - 1) ≤ y + 1 := by
        have hm2 : m = 2 * ρ * 2 ^ c := by rw [hm_eq, pow_succ']; ring
        have h1 : (m - 2 * ρ) * 2 ^ c = m * (2 ^ c - 1) := by
          rw [Nat.sub_mul, Nat.mul_sub]; congr 1; rw [hm2]; ring
        have h2 : m * (2 ^ c - 1) ≤ y * 2 ^ c := by
          rw [← h1]
          exact Nat.mul_le_mul_right _ hy
        have h3 : (m - y) * 2 ^ c = m * 2 ^ c - y * 2 ^ c := Nat.sub_mul m y (2 ^ c)
        have hy_le_m : y ≤ m := by omega
        have hsub2 : (m - y) * (2 ^ c - 1) = (m - y) * 2 ^ c - (m - y) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have hsub3 : m * (2 ^ c - 1) = m * 2 ^ c - m := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have hle_my : m - y ≤ (m - y) * 2 ^ c := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        have hle_m : m ≤ m * 2 ^ c := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        omega
      have hstep : Nat.choose m (y + 1) * (y + 1) * (2 ^ c - 1) ≤ Nat.choose m y * (y + 1) := by
        calc Nat.choose m (y + 1) * (y + 1) * (2 ^ c - 1)
            = Nat.choose m y * ((m - y) * (2 ^ c - 1)) := by rw [hid]; ring
          _ ≤ Nat.choose m y * (y + 1) := Nat.mul_le_mul_left _ hcmp
      have hdiv_y : Nat.choose m (y + 1) * (2 ^ c - 1) ≤ Nat.choose m y := by
        refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos y)
        calc (Nat.choose m (y + 1) * (2 ^ c - 1)) * (y + 1)
            = Nat.choose m (y + 1) * (y + 1) * (2 ^ c - 1) := by ring
          _ ≤ Nat.choose m y * (y + 1) := hstep
      calc Nat.choose m (y + 1) * (2 ^ c - 1) ^ (y + 1)
          = (Nat.choose m (y + 1) * (2 ^ c - 1)) * (2 ^ c - 1) ^ y := by rw [pow_succ']; ring
        _ ≤ Nat.choose m y * (2 ^ c - 1) ^ y := Nat.mul_le_mul_right _ hdiv_y
    exact_mod_cast hnat
  have hmin_end : ((binDist m c).p ⟨m - 3 * ρ, by omega⟩ : ℝ) ≤ ((binDist m c).p ⟨x, by omega⟩ : ℝ) ∨
      ((binDist m c).p ⟨m - ρ, by omega⟩ : ℝ) ≤ ((binDist m c).p ⟨x, by omega⟩ : ℝ) := by
    by_cases hmid : x ≤ m - 2 * ρ
    · left
      have hind : ∀ (k : Nat) (hk : m - 3 * ρ + k ≤ m - 2 * ρ),
          (binDist m c).p ⟨m - 3 * ρ, by omega⟩ ≤ (binDist m c).p ⟨m - 3 * ρ + k, by omega⟩ := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
            exact (ih (by omega)).trans (hmono_up (m - 3 * ρ + k) (by omega))
      have heq : m - 3 * ρ + (x - (m - 3 * ρ)) = x := by omega
      have hq := hind (x - (m - 3 * ρ)) (by omega)
      simp_rw [heq] at hq
      exact_mod_cast hq
    · right
      have hgt : m - 2 * ρ ≤ x := by omega
      have hind : ∀ (k : Nat) (hk : x + k ≤ m - ρ),
          (binDist m c).p ⟨x + k, by omega⟩ ≤ (binDist m c).p ⟨x, by omega⟩ := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
            have h1 := hmono_dn (x + k) (by omega) (by omega)
            exact h1.trans (ih (by omega))
      have heq : x + ((m - ρ) - x) = m - ρ := by omega
      have hq := hind ((m - ρ) - x) (by omega)
      simp_rw [heq] at hq
      exact_mod_cast hq
  have hend_lb : ∀ (β : Nat) (hβ : β = 1 ∨ β = 3),
      (5 : ℝ) ^ ρ ≤ ((binDist m c).p ⟨m - β * ρ, by omega⟩ : ℝ) /
        ((binDist m c).p ⟨m, Nat.lt_succ_self m⟩ : ℝ) := by
    intro β hβ
    have hm_ge : 4 * ρ ≤ m := by
      have : 4 ≤ 2 ^ (c + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      calc 4 * ρ ≤ 2 ^ (c + 1) * ρ := Nat.mul_le_mul_right ρ this
        _ = m := by rw [Nat.mul_comm, ← hm_eq]
    have hβ_le3 : β ≤ 3 := by rcases hβ with rfl | rfl <;> omega
    have hβ_pos : 1 ≤ β := by rcases hβ with rfl | rfl <;> omega
    have hβρ_pos : 1 ≤ β * ρ := Nat.mul_pos hβ_pos (by omega)
    have hβρ_le : β * ρ ≤ 3 * ρ := Nat.mul_le_mul_right ρ hβ_le3
    have hden_pos : (0 : ℝ) < ((binDist m c).p ⟨m, Nat.lt_succ_self m⟩ : ℝ) := by
      unfold binDist; dsimp only
      have hnum_pos : 0 < Nat.choose m m * (2 ^ c - 1) ^ m :=
        Nat.mul_pos (Nat.choose_pos le_rfl)
          (Nat.pow_pos (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))))
      have hq : (0 : ℚ) < ((Nat.choose m m * (2 ^ c - 1) ^ m : Nat) : ℚ) / (2 : ℚ) ^ (m * c) :=
        div_pos (by exact_mod_cast hnum_pos) (by positivity)
      exact_mod_cast hq
    have hratio : ((binDist m c).p ⟨m - β * ρ, by omega⟩ : ℝ) /
        ((binDist m c).p ⟨m, Nat.lt_succ_self m⟩ : ℝ) =
        (Nat.choose m (β * ρ) : ℝ) / ((2 : ℝ) ^ c - 1) ^ (β * ρ) := by
      unfold binDist; dsimp only
      rw [Nat.choose_symm (by omega : β * ρ ≤ m)]
      rw [Nat.choose_self, one_mul]
      have h2c1 : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
      have hcast : ((2 ^ c - 1 : Nat) : ℝ) = (2 : ℝ) ^ c - 1 := by
        rw [Nat.cast_sub h2c1]; push_cast; rfl
      push_cast
      rw [hcast]
      have h2m : (2 : ℝ) ^ (m * c) ≠ 0 := by positivity
      have h2cm1 : (2 : ℝ) ^ c - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (2 : ℝ) ^ c := by
          have : 2 ^ 1 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          exact_mod_cast this
        linarith
      have hm_split : m = (m - β * ρ) + β * ρ := by omega
      conv_lhs => rhs; rw [hm_split, pow_add]
      rw [← hm_split]
      field_simp [h2m, h2cm1]
    rw [hratio]
    have hch_ge : (((m - β * ρ : Nat) : ℝ) ^ (β * ρ)) / (Nat.factorial (β * ρ) : ℝ) ≤
        (Nat.choose m (β * ρ) : ℝ) := by
      have hnat : (m - β * ρ) ^ (β * ρ) ≤ Nat.factorial (β * ρ) * Nat.choose m (β * ρ) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
        have h1 : (m - β * ρ) ^ (β * ρ) = ∏ _i ∈ Finset.range (β * ρ), (m - β * ρ) := by simp
        rw [h1]
        exact Finset.prod_le_prod fun i hi =>
          Nat.sub_le_sub_left (Nat.le_of_lt (Finset.mem_range.mp hi)) m
      have hfk : (0 : ℝ) < (Nat.factorial (β * ρ) : ℝ) := by exact_mod_cast Nat.factorial_pos (β * ρ)
      rw [div_le_iff₀ hfk]
      exact_mod_cast (hnat.trans (le_of_eq (Nat.mul_comm _ _)))
    have hfact_upp := factorial_le_stirling_upper hβρ_pos
    have h2cm1_le : (2 : ℝ) ^ c - 1 ≤ (2 : ℝ) ^ c := by linarith
    have hm_sub_eq : ((m - β * ρ : Nat) : ℝ) =
        (2 * (ρ : ℝ)) * (2 : ℝ) ^ c * (1 - (β : ℝ) / (2 : ℝ) ^ (c + 1)) := by
      have hm_r : (m : ℝ) = (ρ : ℝ) * (2 : ℝ) ^ (c + 1) := by exact_mod_cast hm_eq
      rw [Nat.cast_sub (by omega : β * ρ ≤ m), hm_r, pow_succ]
      push_cast
      have h2c_ne : (2 : ℝ) ^ c ≠ 0 := by positivity
      field_simp [h2c_ne]
    have hbase_ge : (1 - (3 : ℝ) / (2 : ℝ) ^ (c + 1)) ^ (3 * 2 ^ (c - 1)) ≤
        (1 - (β : ℝ) / (2 : ℝ) ^ (c + 1)) ^ (β * ρ) := by
      have h1 : 1 - (3 : ℝ) / (2 : ℝ) ^ (c + 1) ≤ 1 - (β : ℝ) / (2 : ℝ) ^ (c + 1) := by
        refine sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast hβ_le3) (by positivity)) _
      have hn0 : 0 ≤ 1 - (3 : ℝ) / (2 : ℝ) ^ (c + 1) := by
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (c + 1) := by
          have : 4 ≤ 2 ^ (c + 1) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          exact_mod_cast this
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have hle1 : 1 - (3 : ℝ) / (2 : ℝ) ^ (c + 1) ≤ 1 := by
        rw [sub_le_self_iff]; positivity
      have hexp_le : β * ρ ≤ 3 * 2 ^ (c - 1) := by
        calc β * ρ ≤ 3 * ρ := hβρ_le
          _ ≤ 3 * 2 ^ (c - 1) := Nat.mul_le_mul_left 3 hρ_hi
      calc (1 - (3 : ℝ) / (2 : ℝ) ^ (c + 1)) ^ (3 * 2 ^ (c - 1))
          ≤ (1 - (3 : ℝ) / (2 : ℝ) ^ (c + 1)) ^ (β * ρ) := pow_le_pow_of_le_one hn0 hle1 hexp_le
        _ ≤ (1 - (β : ℝ) / (2 : ℝ) ^ (c + 1)) ^ (β * ρ) := pow_le_pow_left₀ hn0 h1 (β * ρ)
    have h64_ge := (one_sub_three_div_pow_ge_one_sixtyfourth (by omega : 1 ≤ c)).trans hbase_ge
    have hsqrt_le : Real.sqrt ((β * ρ : Nat) : ℝ) ≤ Real.sqrt (3 * (ρ : ℝ)) := by
      refine Real.sqrt_le_sqrt ?_
      exact_mod_cast hβρ_le
    have hpow_ratio : (2 * Real.exp 1) ^ ρ ≤ ((2 * Real.exp 1) / (β : ℝ)) ^ (β * ρ) := by
      rcases hβ with rfl | rfl
      · simp
      · have he : (2718281828 : ℝ) / 1000000000 < Real.exp 1 :=
          lt_trans (by norm_num) Real.exp_one_gt_d9
        have hsq : (27 : ℝ) ≤ 4 * (Real.exp 1) ^ 2 := by nlinarith
        have h1 : (2 * Real.exp 1) ≤ ((2 * Real.exp 1) / 3) ^ 3 := by
          have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
          calc 2 * Real.exp 1 = (27 : ℝ) * (2 * Real.exp 1 / 27) := by ring
            _ ≤ (4 * (Real.exp 1) ^ 2) * (2 * Real.exp 1 / 27) :=
                mul_le_mul_of_nonneg_right hsq (by positivity)
            _ = ((2 * Real.exp 1) / 3) ^ 3 := by ring
        have h2 := pow_le_pow_left₀ (by positivity) h1 ρ
        calc (2 * Real.exp 1) ^ ρ ≤ ((2 * Real.exp 1 / 3) ^ 3) ^ ρ := h2
          _ = (2 * Real.exp 1 / ((3 : Nat) : ℝ)) ^ (3 * ρ) := by
              rw [← pow_mul]; push_cast; rfl
    have hratio_lb : ((2 * (ρ : ℝ)) * (1 - (β : ℝ) / (2 : ℝ) ^ (c + 1))) ^ (β * ρ) /
        (Real.exp 1 * Real.sqrt ((β * ρ : Nat) : ℝ) * (((β * ρ : Nat) : ℝ) / Real.exp 1) ^ (β * ρ)) ≤
        (Nat.choose m (β * ρ) : ℝ) / ((2 : ℝ) ^ c - 1) ^ (β * ρ) := by
      have h1m : 0 ≤ 1 - (β : ℝ) / (2 : ℝ) ^ (c + 1) := by
        have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (c + 1) := by
          have : 4 ≤ 2 ^ (c + 1) := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          exact_mod_cast this
        have hβr : (β : ℝ) ≤ 3 := by exact_mod_cast hβ_le3
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have h2cm1_posR : (0 : ℝ) < (2 : ℝ) ^ c - 1 := by
        have : (2 : ℝ) ≤ (2 : ℝ) ^ c := by
          have : 2 ^ 1 ≤ 2 ^ c := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          exact_mod_cast this
        linarith
      have hnum1 : ((2 * (ρ : ℝ)) * (1 - (β : ℝ) / (2 : ℝ) ^ (c + 1))) ^ (β * ρ) *
          ((2 : ℝ) ^ c - 1) ^ (β * ρ) ≤ ((m - β * ρ : Nat) : ℝ) ^ (β * ρ) := by
        rw [← mul_pow, hm_sub_eq]
        refine pow_le_pow_left₀
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) h1m)
            h2cm1_posR.le) ?_ (β * ρ)
        calc 2 * (ρ : ℝ) * (1 - (β : ℝ) / (2 : ℝ) ^ (c + 1)) * ((2 : ℝ) ^ c - 1)
            ≤ 2 * (ρ : ℝ) * (1 - (β : ℝ) / (2 : ℝ) ^ (c + 1)) * (2 : ℝ) ^ c :=
              mul_le_mul_of_nonneg_left h2cm1_le (by positivity)
          _ = 2 * (ρ : ℝ) * (2 : ℝ) ^ c * (1 - (β : ℝ) / (2 : ℝ) ^ (c + 1)) := by ring
      have hden_pos1 : (0 : ℝ) < (Nat.factorial (β * ρ) : ℝ) * ((2 : ℝ) ^ c - 1) ^ (β * ρ) :=
        mul_pos (by exact_mod_cast Nat.factorial_pos _) (pow_pos h2cm1_posR _)
      have h2p_ne : ((2 : ℝ) ^ c - 1) ^ (β * ρ) ≠ 0 := (pow_pos h2cm1_posR _).ne'
      have hnum_nn : 0 ≤ ((2 * (ρ : ℝ)) * (1 - (β : ℝ) / (2 : ℝ) ^ (c + 1))) ^ (β * ρ) :=
        pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) h1m) _
      calc ((2 * (ρ : ℝ)) * (1 - (β : ℝ) / (2 : ℝ) ^ (c + 1))) ^ (β * ρ) /
            (Real.exp 1 * Real.sqrt ((β * ρ : Nat) : ℝ) *
              (((β * ρ : Nat) : ℝ) / Real.exp 1) ^ (β * ρ))
          ≤ ((2 * (ρ : ℝ)) * (1 - (β : ℝ) / (2 : ℝ) ^ (c + 1))) ^ (β * ρ) /
              (Nat.factorial (β * ρ) : ℝ) :=
            div_le_div_of_nonneg_left hnum_nn (by exact_mod_cast Nat.factorial_pos _) hfact_upp
        _ = (((2 * (ρ : ℝ)) * (1 - (β : ℝ) / (2 : ℝ) ^ (c + 1))) ^ (β * ρ) *
              ((2 : ℝ) ^ c - 1) ^ (β * ρ)) /
              ((Nat.factorial (β * ρ) : ℝ) * ((2 : ℝ) ^ c - 1) ^ (β * ρ)) := by
            field_simp [h2p_ne]
        _ ≤ ((m - β * ρ : Nat) : ℝ) ^ (β * ρ) /
              ((Nat.factorial (β * ρ) : ℝ) * ((2 : ℝ) ^ c - 1) ^ (β * ρ)) :=
            div_le_div_of_nonneg_right hnum1 hden_pos1.le
        _ = (((m - β * ρ : Nat) : ℝ) ^ (β * ρ) / (Nat.factorial (β * ρ) : ℝ)) /
              ((2 : ℝ) ^ c - 1) ^ (β * ρ) := by rw [div_div]
        _ ≤ (Nat.choose m (β * ρ) : ℝ) / ((2 : ℝ) ^ c - 1) ^ (β * ρ) :=
            div_le_div_of_nonneg_right hch_ge (pow_nonneg h2cm1_posR.le _)
    have hsplit_lb : (2 * Real.exp 1) ^ ρ / (64 * Real.exp 1 * Real.sqrt (3 * (ρ : ℝ))) ≤
        ((2 * (ρ : ℝ)) * (1 - (β : ℝ) / (2 : ℝ) ^ (c + 1))) ^ (β * ρ) /
          (Real.exp 1 * Real.sqrt ((β * ρ : Nat) : ℝ) * (((β * ρ : Nat) : ℝ) / Real.exp 1) ^ (β * ρ)) := by
      have hρ_ne : (ρ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ρ ≠ 0)
      have hβ_ne : (β : ℝ) ≠ 0 := by exact_mod_cast (by omega : β ≠ 0)
      have hs_ne : Real.sqrt ((β * ρ : Nat) : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (by exact_mod_cast hβρ_pos)).ne'
      have hep : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hrew : ((2 * (ρ : ℝ)) * (1 - (β : ℝ) / (2 : ℝ) ^ (c + 1))) ^ (β * ρ) /
          (Real.exp 1 * Real.sqrt ((β * ρ : Nat) : ℝ) * (((β * ρ : Nat) : ℝ) / Real.exp 1) ^ (β * ρ)) =
          ((1 - (β : ℝ) / (2 : ℝ) ^ (c + 1)) ^ (β * ρ) * ((2 * Real.exp 1) / (β : ℝ)) ^ (β * ρ)) /
            (Real.exp 1 * Real.sqrt ((β * ρ : Nat) : ℝ)) := by
        push_cast
        rw [mul_pow, div_pow, div_pow, mul_pow]
        field_simp [hρ_ne, hβ_ne, hs_ne, hep]
        ring
      rw [hrew]
      have hnum : (1 / 64 : ℝ) * (2 * Real.exp 1) ^ ρ ≤
          (1 - (β : ℝ) / (2 : ℝ) ^ (c + 1)) ^ (β * ρ) * ((2 * Real.exp 1) / (β : ℝ)) ^ (β * ρ) :=
        mul_le_mul h64_ge hpow_ratio (by positivity) (by positivity)
      have hden : Real.exp 1 * Real.sqrt ((β * ρ : Nat) : ℝ) ≤ Real.exp 1 * Real.sqrt (3 * (ρ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (Real.exp_pos 1).le
      calc (2 * Real.exp 1) ^ ρ / (64 * Real.exp 1 * Real.sqrt (3 * (ρ : ℝ)))
          = ((1 / 64 : ℝ) * (2 * Real.exp 1) ^ ρ) / (Real.exp 1 * Real.sqrt (3 * (ρ : ℝ))) := by ring
        _ ≤ ((1 - (β : ℝ) / (2 : ℝ) ^ (c + 1)) ^ (β * ρ) * ((2 * Real.exp 1) / (β : ℝ)) ^ (β * ρ)) /
              (Real.exp 1 * Real.sqrt (3 * (ρ : ℝ))) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ ((1 - (β : ℝ) / (2 : ℝ) ^ (c + 1)) ^ (β * ρ) * ((2 * Real.exp 1) / (β : ℝ)) ^ (β * ρ)) /
              (Real.exp 1 * Real.sqrt ((β * ρ : Nat) : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have htail_ge := exp_ratio_ge_sqrt_tail hρ_lo
    have hfive : (5 : ℝ) ^ ρ ≤ (2 * Real.exp 1) ^ ρ / (64 * Real.exp 1 * Real.sqrt (3 * (ρ : ℝ))) := by
      rw [le_div_iff₀ (by positivity)]
      calc (5 : ℝ) ^ ρ * (64 * Real.exp 1 * Real.sqrt (3 * (ρ : ℝ)))
          ≤ (5 : ℝ) ^ ρ * (2 * Real.exp 1 / 5) ^ ρ :=
            mul_le_mul_of_nonneg_left htail_ge (by positivity)
        _ = (2 * Real.exp 1) ^ ρ := by rw [← mul_pow]; ring_nf
    exact hfive.trans (hsplit_lb.trans hratio_lb)
  have hden_pos : (0 : ℝ) < ((binDist m c).p ⟨m, Nat.lt_succ_self m⟩ : ℝ) := by
    unfold binDist; dsimp only
    have hnum_pos : 0 < Nat.choose m m * (2 ^ c - 1) ^ m :=
      Nat.mul_pos (Nat.choose_pos le_rfl)
        (Nat.pow_pos (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))))
    have hq : (0 : ℚ) < ((Nat.choose m m * (2 ^ c - 1) ^ m : Nat) : ℚ) / (2 : ℚ) ^ (m * c) :=
      div_pos (by exact_mod_cast hnum_pos) (by positivity)
    exact_mod_cast hq
  rcases hmin_end with hleft | hright
  · exact (hend_lb 3 (Or.inr rfl)).trans (div_le_div_of_nonneg_right hleft hden_pos.le)
  · have h1 := hend_lb 1 (Or.inl rfl)
    have heq_p : (binDist m c).p ⟨m - 1 * ρ, by omega⟩ = (binDist m c).p ⟨m - ρ, by omega⟩ :=
      congrArg (binDist m c).p (Fin.ext (by dsimp only; omega))
    rw [heq_p] at h1
    exact h1.trans (div_le_div_of_nonneg_right hright hden_pos.le)

-- Helper for `bn13_lemma6_3`: `(36 / ρ^2) * (25 / (6 e))^ρ ≥ 1` for `ρ ≥ 100`.
private theorem chebyshev_tail_sq_ge_one {ρ : Nat} (hρ : 100 ≤ ρ) :
    (1 : ℝ) ≤ (36 / (ρ : ℝ) ^ 2) * (25 / (6 * Real.exp 1)) ^ ρ := by
  have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hbase : (3 : ℝ) / 2 ≤ 25 / (6 * Real.exp 1) := by
    rw [le_div_iff₀ (by positivity)]
    have he2 : Real.exp 1 < (272 : ℝ) / 100 :=
      Real.exp_one_lt_d9.trans (by norm_num)
    linarith
  have hmain : ∀ k : Nat, 100 ≤ k → (k : ℝ) ^ 2 ≤ 36 * ((3 : ℝ) / 2) ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
        have hk100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hsq : ((k + 1 : Nat) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := by
          push_cast; nlinarith
        calc ((k + 1 : Nat) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (k : ℝ) ^ 2 := hsq
          _ ≤ (3 / 2 : ℝ) * (36 * ((3 : ℝ) / 2) ^ k) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 36 * ((3 : ℝ) / 2) ^ (k + 1) := by rw [pow_succ']; ring
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) ^ 2 := by
    have : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
    exact pow_pos this 2
  calc (1 : ℝ) = (ρ : ℝ) ^ 2 / (ρ : ℝ) ^ 2 := (div_self hρ_pos.ne').symm
    _ ≤ (36 * ((3 : ℝ) / 2) ^ ρ) / (ρ : ℝ) ^ 2 := div_le_div_of_nonneg_right (hmain ρ hρ) hρ_pos.le
    _ = (36 / (ρ : ℝ) ^ 2) * ((3 : ℝ) / 2) ^ ρ := by ring
    _ ≤ (36 / (ρ : ℝ) ^ 2) * (25 / (6 * Real.exp 1)) ^ ρ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbase ρ) (by positivity)

/-- **`BN13` Lemma 6.3 (`Polytope Nonemptiness at d₀ = ⌊m / (4 · 2^c)⌋`):**
Under the explicit guard `8 ≤ c`, `200 · 2^c ≤ m ≤ 2^{2c}`, and `2^{c+1} ∣ m`,
the limited-independence polytope `P_{d₀}^{(m,c)}` is nonempty for `d₀ := (m / 2^c) / 4`. -/
theorem bn13_lemma6_3 {m c : Nat} (hc : 8 ≤ c) (hm_lo : 200 * 2 ^ c ≤ m)
    (hm_hi : m ≤ 2 ^ (2 * c)) (hdiv : 2 ^ (c + 1) ∣ m) (π : RegPartition m c) :
    let d₀ := (m / 2 ^ c) / 4
    50 ≤ d₀ ∧ PolytopeNonempty π d₀ := by
  intro d₀
  let ρ := m / 2 ^ (c + 1)
  have hm_eq : m = ρ * 2 ^ (c + 1) := (Nat.div_mul_cancel hdiv).symm
  have hρ_lo : 100 ≤ ρ := by
    have h1 : m = ρ * (2 * 2 ^ c) := by rw [hm_eq, pow_succ']
    have h2 : 200 * 2 ^ c ≤ ρ * (2 * 2 ^ c) := h1 ▸ hm_lo
    nlinarith [Nat.pow_pos (by decide : 0 < 2) (n := c)]
  have hm_2c : m / 2 ^ c = 2 * ρ := by
    have h1 : m = (2 * ρ) * 2 ^ c := by rw [hm_eq, pow_succ']; ring
    rw [h1, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  have hd0_eq : d₀ = ρ / 2 := by
    dsimp only [d₀]
    rw [hm_2c]
    omega
  have hd0_lo : 50 ≤ d₀ := by omega
  have hd0_m : d₀ ≤ m := by
    have hm_ge : 4 * ρ ≤ m := by
      have : 4 ≤ 2 ^ (c + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      calc 4 * ρ ≤ 2 ^ (c + 1) * ρ := Nat.mul_le_mul_right ρ this
        _ = m := by rw [Nat.mul_comm, ← hm_eq]
    omega
  refine ⟨hd0_lo, ?_⟩
  rw [bn13_lemma6_2 (by omega : 1 ≤ c) hd0_m π]
  intro f hf_deg hfm hfw
  let q : Polynomial ℝ := f.comp (Polynomial.C (m : ℝ) - Polynomial.X)
  have hq_deg : q.natDegree ≤ d₀ := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    have hlin : (Polynomial.C (m : ℝ) - Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    exact (Nat.mul_le_mul_left _ hlin).trans (by omega)
  have hq0 : q.eval 0 = 1 := by simp [q, hfm]
  have h5_d0 : 5 ≤ d₀ := by omega
  have ha_pos : 0 < ρ := by omega
  have hab : ρ < 3 * ρ := by omega
  have hgap : 2 * d₀ < 3 * ρ - ρ := by omega
  obtain ⟨z₀, hzlo, hzhi, hz_lb⟩ := bn13_lemma6_4 h5_d0 ha_pos hab hgap q hq_deg hq0
  let x₀ := m - z₀
  have hx_lo : m - 3 * ρ ≤ x₀ := by omega
  have hx_hi : x₀ ≤ m - ρ := by omega
  have hm_ge_3ρ : 3 * ρ ≤ m := by
    have : 4 ≤ 2 ^ (c + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    calc 3 * ρ ≤ 4 * ρ := Nat.mul_le_mul_right ρ (by decide)
      _ ≤ 2 ^ (c + 1) * ρ := Nat.mul_le_mul_right ρ this
      _ = m := by rw [Nat.mul_comm, ← hm_eq]
  have hx_lt_m : x₀ < m := by omega
  have hf_x0_eq : f.eval (x₀ : ℝ) = q.eval (z₀ : ℝ) := by
    simp only [q, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    congr 1
    rw [Nat.cast_sub (by omega : z₀ ≤ m)]
  have hgap_ge : (ρ : ℝ) ≤ ((3 * ρ - ρ - 2 * d₀ : Nat) : ℝ) := by
    exact_mod_cast (by omega : ρ ≤ 3 * ρ - ρ - 2 * d₀)
  have hfx0_lb : (3 / (d₀ : ℝ)) * (1 / (6 * Real.exp 1)) ^ d₀ ≤ |f.eval (x₀ : ℝ)| := by
    rw [hf_x0_eq]
    refine le_trans ?_ hz_lb
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d₀) (by positivity)
    have hb_cast : (((3 * ρ : Nat) : ℝ)) = 3 * (ρ : ℝ) := by push_cast; rfl
    rw [hb_cast]
    have hnum_le : ((ρ : ℝ) / (6 * Real.exp 1 * (ρ : ℝ))) ≤
        (((3 * ρ - ρ - 2 * d₀ : Nat) : ℝ) / (2 * Real.exp 1 * (3 * (ρ : ℝ)))) := by
      have h1 : (ρ : ℝ) / (6 * Real.exp 1 * (ρ : ℝ)) =
          (ρ : ℝ) / (2 * Real.exp 1 * (3 * (ρ : ℝ))) := by ring
      rw [h1]
      exact div_le_div_of_nonneg_right hgap_ge (by positivity)
    refine le_trans ?_ hnum_le
    have hρne : (ρ : ℝ) ≠ 0 := by exact_mod_cast ha_pos.ne'
    field_simp [hρne, (Real.exp_pos 1).ne']
    exact le_rfl
  have htail := bn13_lemma6_6 hc hm_lo hm_hi hdiv x₀ hx_lo hx_hi
  have hprod_ge1 : 1 ≤ |f.eval (x₀ : ℝ)| *
      (((binDist m c).p ⟨x₀, by omega⟩ : ℝ) / ((binDist m c).p ⟨m, Nat.lt_succ_self m⟩ : ℝ)) := by
    have hsq_ge1 : 1 ≤ ((3 / (d₀ : ℝ)) * (1 / (6 * Real.exp 1)) ^ d₀ * (5 : ℝ) ^ ρ) ^ 2 := by
      have hd0_le_half : 2 * d₀ ≤ ρ := by omega
      have hd0_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 0 < d₀)
      have h9d : 36 / (ρ : ℝ) ^ 2 ≤ 9 / (d₀ : ℝ) ^ 2 := by
        have h1 : (4 : ℝ) * (d₀ : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2 := by
          have : (2 * (d₀ : ℝ)) ^ 2 ≤ (ρ : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd0_le_half) 2
          linarith
        have hle : (36 : ℝ) / (ρ : ℝ) ^ 2 ≤ 36 / ((4 : ℝ) * (d₀ : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
        have heq : (36 : ℝ) / ((4 : ℝ) * (d₀ : ℝ) ^ 2) = 9 / (d₀ : ℝ) ^ 2 := by ring
        linarith
      have h6e_pow : (1 / (6 * Real.exp 1)) ^ ρ ≤ (1 / (6 * Real.exp 1)) ^ (2 * d₀) := by
        have hle1 : 1 / (6 * Real.exp 1) ≤ 1 := by
          have : (1 : ℝ) < 6 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          exact (div_le_one (by positivity)).mpr this.le
        exact pow_le_pow_of_le_one (by positivity) hle1 hd0_le_half
      have heq_sq : ((3 / (d₀ : ℝ)) * (1 / (6 * Real.exp 1)) ^ d₀ * (5 : ℝ) ^ ρ) ^ 2 =
          (9 / (d₀ : ℝ) ^ 2) * (1 / (6 * Real.exp 1)) ^ (2 * d₀) * (25 : ℝ) ^ ρ := by
        rw [mul_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul]
        have h2d : d₀ * 2 = 2 * d₀ := by ring
        have h5 : (5 : ℝ) ^ (ρ * 2) = (25 : ℝ) ^ ρ := by rw [mul_comm, pow_mul]; norm_num
        rw [h2d, h5]
        ring
      rw [heq_sq]
      calc (1 : ℝ) ≤ (36 / (ρ : ℝ) ^ 2) * (25 / (6 * Real.exp 1)) ^ ρ :=
            chebyshev_tail_sq_ge_one hρ_lo
        _ = (36 / (ρ : ℝ) ^ 2) * (1 / (6 * Real.exp 1)) ^ ρ * (25 : ℝ) ^ ρ := by
            rw [div_pow, div_pow, one_pow]; ring
        _ ≤ (9 / (d₀ : ℝ) ^ 2) * (1 / (6 * Real.exp 1)) ^ (2 * d₀) * (25 : ℝ) ^ ρ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul h9d h6e_pow (by positivity) (by positivity))
              (by positivity)
    have hnn : 0 ≤ (3 / (d₀ : ℝ)) * (1 / (6 * Real.exp 1)) ^ d₀ * (5 : ℝ) ^ ρ := by positivity
    have hge1 : 1 ≤ (3 / (d₀ : ℝ)) * (1 / (6 * Real.exp 1)) ^ d₀ * (5 : ℝ) ^ ρ := by
      nlinarith
    calc (1 : ℝ) ≤ ((3 / (d₀ : ℝ)) * (1 / (6 * Real.exp 1)) ^ d₀) * (5 : ℝ) ^ ρ := hge1
      _ ≤ |f.eval (x₀ : ℝ)| *
            (((binDist m c).p ⟨x₀, by omega⟩ : ℝ) / ((binDist m c).p ⟨m, Nat.lt_succ_self m⟩ : ℝ)) :=
          mul_le_mul hfx0_lb htail (by positivity) (abs_nonneg _)
  have hden_pos : (0 : ℝ) < ((binDist m c).p ⟨m, Nat.lt_succ_self m⟩ : ℝ) := by
    unfold binDist; dsimp only
    have hnum_pos : 0 < Nat.choose m m * (2 ^ c - 1) ^ m :=
      Nat.mul_pos (Nat.choose_pos le_rfl)
        (Nat.pow_pos (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))))
    have hq : (0 : ℚ) < ((Nat.choose m m * (2 ^ c - 1) ^ m : Nat) : ℚ) / (2 : ℚ) ^ (m * c) :=
      div_pos (by exact_mod_cast hnum_pos) (by positivity)
    exact_mod_cast hq
  have hpair_le : ((binDist m c).p ⟨x₀, by omega⟩ : ℝ) * f.eval (x₀ : ℝ) +
      ((binDist m c).p ⟨m, Nat.lt_succ_self m⟩ : ℝ) * f.eval (m : ℝ) ≤ 0 := by
    have hfx_nonpos : f.eval (x₀ : ℝ) ≤ 0 := hfw x₀ hx_lt_m
    have habs_eq : |f.eval (x₀ : ℝ)| = -f.eval (x₀ : ℝ) := abs_of_nonpos hfx_nonpos
    rw [habs_eq, ← mul_div_assoc, le_div_iff₀ hden_pos] at hprod_ge1
    rw [hfm, mul_one]
    linarith
  let wx : Fin (m + 1) := ⟨x₀, by omega⟩
  let wm : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  have hwxm : wx ≠ wm := fun h => hx_lt_m.ne (congrArg Fin.val h)
  have hsum_split : (∑ w : Fin (m + 1), ((binDist m c).p w : ℝ) * f.eval (w.1 : ℝ)) =
      (((binDist m c).p wx : ℝ) * f.eval (wx.1 : ℝ) +
        ((binDist m c).p wm : ℝ) * f.eval (wm.1 : ℝ)) +
      ∑ w ∈ (Finset.univ.erase wx).erase wm, ((binDist m c).p w : ℝ) * f.eval (w.1 : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ wx)]
    rw [← Finset.add_sum_erase (Finset.univ.erase wx) _ (Finset.mem_erase.mpr ⟨hwxm.symm, Finset.mem_univ wm⟩)]
    ring
  rw [hsum_split]
  have hrest_nonpos : ∑ w ∈ (Finset.univ.erase wx).erase wm,
      ((binDist m c).p w : ℝ) * f.eval (w.1 : ℝ) ≤ 0 := by
    refine Finset.sum_nonpos fun w hw => ?_
    have hwm_ne : w ≠ wm := (Finset.mem_erase.mp hw).1
    have hlt_m : w.1 < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ w.isLt) (fun h => hwm_ne (Fin.ext h))
    exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast (binDist m c).nonneg w) (hfw w.1 hlt_m)
  linarith

end TailRatioAndExistence

end PNP.BN13PolytopeFarkasCore
