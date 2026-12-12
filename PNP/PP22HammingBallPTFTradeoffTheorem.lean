/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PP22DecisionListPTFUpperCore
import PNP.PaturiMinskyPapertSymCore
import PNP.PaturiSymmetricApproxDegreeTheorem
/-! # Decision-List PTF Degree-Weight Tradeoffs, Balanced-Winnow & Hamming-Ball Phase Transition (`PP22`)
Third module for Podolskii–Proskurin, *"Polynomial Threshold Functions for Decision Lists"*, *ISAAC* LIPIcs 248:52
(`https://doi.org/10.4230/LIPIcs.ISAAC.2022.52`, `https://doi.org/10.48550/arXiv.2207.09371`): cube tradeoffs
(`Corollaries 2–3`), Balanced-Winnow (`Theorem 1`, `Corollary 4`, `[PP22-E7..E8]`), `{0, 1}^n_{≤ k}` upper bounds
(`Theorem 7`, `Corollaries 5–6`, `[PP22-E5]`), and `ODD-MAX-BIT` lower bounds (`Theorems 8 & 6`, `[PP22-E6]`). -/
set_option autoImplicit false
namespace PNP.PP22HammingBallPTFTradeoffTheorem
open scoped BigOperators
open Finset (range)
open PNP.AlonVuAndPodolskiiPTFWeightLB (PolyExpr IsBitVec)
open PNP.PaturiSymApprox (boolVec hammingWeight orBoolFn orBoolFn_eq_any ApproxPoly HasApproxDeg approxDeg
  paturiLowerConst orBoolFn_approxDeg_theta)
open PNP.PP22RationalIntervalApproxCore PNP.PP22DecisionListPTFUpperCore
noncomputable section
/-! ## Section 1: Cube Degree-Weight Tradeoff & Cube-Root PTF (`PP22` Corollaries 2 & 3) -/
/-- Explicit universal weight exponent constant `O(1)` for `PP22` Corollary 2. -/
def pp22Cor2Const : ℕ := 10 * pp22WtConst * pp22DegConst ^ 2
/-- **`PP22` Corollary 2 (`pp22_cor_2_degree_weight_tradeoff`):** For any degree bound `d ≥ 2 * pp22DegConst`, every `L
  : LitDL n` has an integer `PolyExpr n` PTF (and `KS04.IsPTF L.eval d`) of degree `≤ d` and weight `2^{O(n / d^2 + d
  log d)}`, collapsing to `2^{O(n / d^2)}` whenever `d^3 (⌊log₂ d⌋ + 1) ≤ n`. -/
theorem pp22_cor_2_degree_weight_tradeoff {n d : ℕ} (hd : 2 * pp22DegConst ≤ d) (L : LitDL n) :
    ∃ p : PolyExpr n, PolyExpr.HasDegBound p d ∧
      (∀ b : Fin n → Bool, (L.eval b = true → 1 ≤ PolyExpr.eval p (boolToBitZ b)) ∧
        (L.eval b = false → PolyExpr.eval p (boolToBitZ b) ≤ -1)) ∧
      PNP.AlonVuAndPodolskiiPTFWeightLB.IsPTF d IsBitVec (fun x => L.eval (bitVecToBool x)) p ∧
      PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF L.eval d ∧
      PolyExpr.weight p ≤ 2 ^ (pp22Cor2Const * (n / d ^ 2 + d * (Nat.log 2 d + 1) + 1)) ∧
      (d ^ 3 * (Nat.log 2 d + 1) ≤ n → PolyExpr.weight p ≤ 2 ^ (2 * pp22Cor2Const * (n / d ^ 2 + 1))) := by
  set C_deg := pp22DegConst; have hC_pos : 0 < C_deg := (by dsimp [C_deg]; unfold pp22DegConst; omega)
  have hq2 : 2 ≤ d / C_deg := (Nat.le_div_iff_mul_le hC_pos).mpr (by omega)
  let q := d / C_deg - 1; have hq1 : 1 ≤ q := (by omega); let h := q ^ 2; have hh1 : 1 ≤ h := Nat.one_le_pow 2 q hq1
  obtain ⟨hd_le, hsign, halon, hks, hwt⟩ := pp22_thm_5_cube_dl_ptf hh1 L
  have hsqrt_h : Nat.sqrt h = q := (by rw [show h = q * q by dsimp [h]; ring]; exact Nat.sqrt_eq q)
  have hd_fit : 1 + modDLUnivarDeg (3 * h) (1 / 100) ≤ d := by
    refine hd_le.trans ?_; rw [hsqrt_h]; change C_deg * (q + 1) ≤ d
    rw [show q + 1 = d / C_deg by omega]; exact Nat.mul_div_le d C_deg
  have hd_le_3Cq : d ≤ 3 * C_deg * q := by
    have hlt := Nat.lt_mul_div_succ d hC_pos; rw [show d / C_deg = q + 1 by omega] at hlt
    exact hlt.le.trans ((Nat.mul_le_mul_left C_deg (by omega : q + 2 ≤ 3 * q)).trans_eq (by ring))
  have hnh_le : n / h ≤ 9 * C_deg ^ 2 * (n / d ^ 2 + 1) := by
    have hd_pos : 0 < d ^ 2 := Nat.pow_pos (by omega)
    have hnd : n ≤ (n / d ^ 2 + 1) * d ^ 2 := (by
      have := Nat.div_add_mod n (d ^ 2); have := Nat.mod_lt n hd_pos
      rw [Nat.add_mul, one_mul, Nat.mul_comm (n / d ^ 2)]; omega)
    have hd2_le : d ^ 2 ≤ 9 * C_deg ^ 2 * h := (Nat.pow_le_pow_left hd_le_3Cq 2).trans_eq (by dsimp [h]; ring)
    exact Nat.div_le_of_le_mul ((hnd.trans (Nat.mul_le_mul_left _ hd2_le)).trans_eq (by ring))
  have hlog_h : Nat.log 2 h + 1 ≤ 2 * (Nat.log 2 d + 1) := by
    have hqd : q ≤ d := (Nat.sub_le _ _).trans (Nat.div_le_self d _)
    have hd_pow : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by decide) d
    have hlt : h < 2 ^ (2 * (Nat.log 2 d + 1)) := (Nat.pow_le_pow_left hqd 2).trans_lt
        ((Nat.pow_lt_pow_left hd_pow (by omega)).trans_eq (by rw [← pow_mul, Nat.mul_comm]))
    exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by omega) hlt)
  have hS_le_d : Nat.sqrt h + 1 ≤ d := (by rw [hsqrt_h, show q + 1 = d / C_deg by omega]; exact Nat.div_le_self d _)
  have hwt_cor2 : PolyExpr.weight (cubeLitDLPTF h L) ≤
      2 ^ (pp22Cor2Const * (n / d ^ 2 + d * (Nat.log 2 d + 1) + 1)) := by
    refine hwt.trans (Nat.pow_le_pow_right (by omega) ?_)
    have hSLg : (Nat.sqrt h + 1) * (Nat.log 2 h + 1) ≤ 2 * (d * (Nat.log 2 d + 1)) :=
      (Nat.mul_le_mul hS_le_d hlog_h).trans_eq (by ring)
    have hC1 : 1 ≤ C_deg ^ 2 := Nat.one_le_pow 2 C_deg hC_pos
    have hsum : n / h + (Nat.sqrt h + 1) * (Nat.log 2 h + 1) + 1 ≤
        10 * C_deg ^ 2 * (n / d ^ 2 + d * (Nat.log 2 d + 1) + 1) := by
      have h1 : (Nat.sqrt h + 1) * (Nat.log 2 h + 1) ≤ 10 * C_deg ^ 2 * (d * (Nat.log 2 d + 1)) :=
        hSLg.trans ((Nat.mul_le_mul (by omega : 2 ≤ 10 * 1) (Nat.le_mul_of_pos_left _ hC1)).trans_eq (by ring))
      have h2 : n / h ≤ 9 * (C_deg ^ 2 * (n / d ^ 2)) + 9 * C_deg ^ 2 := hnh_le.trans_eq (by ring)
      rw [show 10 * C_deg ^ 2 * (n / d ^ 2 + d * (Nat.log 2 d + 1) + 1) =
        10 * (C_deg ^ 2 * (n / d ^ 2)) + 10 * C_deg ^ 2 * (d * (Nat.log 2 d + 1)) + 10 * C_deg ^ 2 by ring]; omega
    exact (Nat.mul_le_mul_left pp22WtConst hsum).trans_eq (by unfold pp22Cor2Const; dsimp [C_deg]; ring)
  refine ⟨cubeLitDLPTF h L, polyExpr_deg_mono halon.1 hd_fit, hsign, ⟨polyExpr_deg_mono halon.1 hd_fit, halon.2⟩,
    hks.mono hd_fit, hwt_cor2, fun hregime => hwt_cor2.trans (Nat.pow_le_pow_right (by omega) ?_)⟩
  have hdlog_le : d * (Nat.log 2 d + 1) ≤ n / d ^ 2 := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0 < d))).mpr
      ((le_of_eq (by ring : d * (Nat.log 2 d + 1) * d ^ 2 = d ^ 3 * (Nat.log 2 d + 1))).trans hregime)
  have hsum2 : n / d ^ 2 + d * (Nat.log 2 d + 1) + 1 ≤ 2 * (n / d ^ 2 + 1) := (by omega)
  exact (Nat.mul_le_mul_left pp22Cor2Const hsum2).trans_eq (by ring)
/-- Computable integer ceiling cube root `⌈n^{1/3}⌉`. -/
def ceilCbrt (n : ℕ) : ℕ := ((List.range (n + 1)).find? fun a => decide (n ≤ a ^ 3)).getD n
private theorem ceilCbrt_spec (n : ℕ) : n ≤ (ceilCbrt n) ^ 3 ∧ ceilCbrt n ≤ n := by
  unfold ceilCbrt; cases hfind : (List.range (n + 1)).find? (fun a => decide (n ≤ a ^ 3)) with
  | none => exact ⟨Nat.le_self_pow (by omega) n, le_refl n⟩
  | some a =>
    have hmem : a ∈ List.range (n + 1) := List.mem_of_find?_eq_some hfind
    have hpred : decide (n ≤ a ^ 3) = true := List.find?_some (p := fun x => decide (n ≤ x ^ 3)) hfind
    exact ⟨of_decide_eq_true hpred, Nat.lt_succ_iff.mp (List.mem_range.mp hmem)⟩
/-- **`PP22` Corollary 3 (`pp22_cor_3_cube_root_dl_ptf`, Repaired `[PP22-E4]` `h = ⌈n^{2/3}⌉`):** Every literal decision
  list `L : LitDL n` on `{0, 1}^n` has an integer `PolyExpr n` PTF (and `KS04.IsPTF`) of degree `O(n^{1/3})` and weight
  `2^{O(n^{1/3} log n)}`. -/
theorem pp22_cor_3_cube_root_dl_ptf {n : ℕ} (L : LitDL n) :
    ∃ (d : ℕ) (p : PolyExpr n), d ≤ pp22DegConst * (ceilCbrt n + 2) ∧ PolyExpr.HasDegBound p d ∧
      (∀ b : Fin n → Bool, (L.eval b = true → 1 ≤ PolyExpr.eval p (boolToBitZ b)) ∧
        (L.eval b = false → PolyExpr.eval p (boolToBitZ b) ≤ -1)) ∧
      PNP.AlonVuAndPodolskiiPTFWeightLB.IsPTF d IsBitVec (fun x => L.eval (bitVecToBool x)) p ∧
      PNP.KS04ChebyshevAndDecisionListPTFCore.IsPTF L.eval d ∧
      PolyExpr.weight p ≤ 2 ^ (6 * pp22WtConst * (ceilCbrt n + 2) * (Nat.log 2 n + 1)) := by
  obtain ⟨hna3, ha_le_n⟩ := ceilCbrt_spec n; set a := ceilCbrt n; let h := max 1 (a ^ 2)
  have hh1 : 1 ≤ h := Nat.le_max_left 1 _; obtain ⟨hd_le, hsign, halon, hks, hwt⟩ := pp22_thm_5_cube_dl_ptf hh1 L
  have ha_of_ne : n ≠ 0 → 1 ≤ a := fun hn0 => by
    by_contra h0; have ha0 : a = 0 := by omega
    have : n ≤ 0 := (by simpa [ha0] using hna3); omega
  have hsqrt_le : Nat.sqrt h ≤ a + 1 := by
    by_cases ha0 : a = 0; (· rw [show h = 1 by simp [h, ha0]]; simp)
    rw [show h = a * a by rw [show h = a ^ 2 from Nat.max_eq_right (Nat.one_le_pow 2 a (by omega)), sq], Nat.sqrt_eq]
    omega
  have hnh_le : n / h ≤ a := by
    by_cases hn0 : n = 0; (· subst hn0; simp)
    rw [show h = a ^ 2 from Nat.max_eq_right (Nat.one_le_pow 2 a (ha_of_ne hn0))]
    exact Nat.div_le_of_le_mul (hna3.trans_eq (by ring))
  have hlog_le : Nat.log 2 h + 1 ≤ 2 * (Nat.log 2 n + 1) := by
    by_cases hn0 : n = 0; (· have ha0 : a = 0 := (by omega); rw [show h = 1 by simp [h, ha0], hn0]; norm_num)
    have hn_pow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hlt : h < 2 ^ (2 * (Nat.log 2 n + 1)) := by
      rw [show h = a ^ 2 from Nat.max_eq_right (Nat.one_le_pow 2 a (ha_of_ne hn0))]
      exact (Nat.pow_le_pow_left ha_le_n 2).trans_lt
        ((Nat.pow_lt_pow_left hn_pow (by omega)).trans_eq (by rw [← pow_mul, Nat.mul_comm]))
    exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by omega) hlt)
  refine ⟨1 + modDLUnivarDeg (3 * h) (1 / 100), cubeLitDLPTF h L, hd_le.trans (Nat.mul_le_mul_left _ (by omega)),
    halon.1, hsign, halon, hks, hwt.trans (Nat.pow_le_pow_right (by omega) ?_)⟩
  have hSLg : (Nat.sqrt h + 1) * (Nat.log 2 h + 1) ≤ 2 * ((a + 2) * (Nat.log 2 n + 1)) :=
    (Nat.mul_le_mul (by omega : Nat.sqrt h + 1 ≤ a + 2) hlog_le).trans_eq (by ring)
  have ha_le_prod : a + 1 ≤ (a + 2) * (Nat.log 2 n + 1) :=
    (by omega : a + 1 ≤ a + 2).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hsum : n / h + (Nat.sqrt h + 1) * (Nat.log 2 h + 1) + 1 ≤ 6 * ((a + 2) * (Nat.log 2 n + 1)) := (by omega)
  exact (Nat.mul_le_mul_left pp22WtConst hsum).trans_eq (by ring)
/-! ## Section 2: Zero-Black-Box Balanced-Winnow Online Learning (`[PP22-E7..E8]`, Theorem 1 & Corollary 4) -/
/-- Multilinear monomial feature space `{T ⊆ [n] : |T| ≤ d}` of degree at most `d`. -/
def monomFeatures (n d : ℕ) : Finset (Finset (Fin n)) := Finset.univ.filter fun T : Finset (Fin n) => T.card ≤ d
/-- Cardinality bounds `1 ≤ (monomFeatures n d).card ≤ (n + 1)^d`. -/
theorem card_monomFeatures_bounds (n d : ℕ) :
    1 ≤ (monomFeatures n d).card ∧ (monomFeatures n d).card ≤ (n + 1) ^ d := by classical
  have hempty : (∅ : Finset (Fin n)) ∈ monomFeatures n d := (by simp [monomFeatures])
  refine ⟨Finset.card_pos.mpr ⟨∅, hempty⟩, ?_⟩
  have hsub : monomFeatures n d ⊆
      (range (d + 1)).biUnion fun k => Finset.powersetCard k (Finset.univ : Finset (Fin n)) := fun T hT => by
    have hcard : T.card ≤ d := (Finset.mem_filter.mp hT).2
    exact Finset.mem_biUnion.mpr ⟨T.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hcard),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hbinom : (n + 1) ^ d = ∑ k ∈ range (d + 1), d.choose k * n ^ k := by
    rw [add_pow]; exact Finset.sum_congr rfl fun k _ => by simp [one_pow, Nat.mul_comm]
  rw [hbinom]; refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcn_pow : n.choose k ≤ n ^ k := (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans
      ((Nat.descFactorial_eq_factorial_mul_choose n k).symm.le.trans (Nat.descFactorial_le_pow n k))
  exact hcn_pow.trans (Nat.le_mul_of_pos_left _ (Nat.choose_pos hk_le))
/-- Balanced-Winnow learner state holding positive and negative weights on monomial features. -/
structure WinnowState (n : ℕ) where
  wPlus : Finset (Fin n) → ℚ
  wMinus : Finset (Fin n) → ℚ
/-- Uniform unit initialization `w⁺_T = w⁻_T = 1` for Balanced-Winnow. -/
def winnowInit (n : ℕ) : WinnowState n := ⟨fun _ => 1, fun _ => 1⟩
/-- Boolean evaluation `∏_{i ∈ T} x_i` of a multilinear monomial `T : Finset (Fin n)`. -/
def monomActive {n : ℕ} (T : Finset (Fin n)) (x : Fin n → Bool) : Bool := decide (∀ i ∈ T, x i = true)
/-- Rational margin `∑_{T ∈ F : T(x)=1} (w⁺_T - w⁻_T)` of a Balanced-Winnow state. -/
def winnowMargin {n : ℕ} (F : Finset (Finset (Fin n))) (st : WinnowState n) (x : Fin n → Bool) : ℚ :=
  ∑ T ∈ F, if monomActive T x then st.wPlus T - st.wMinus T else 0
/-- Threshold prediction `decide (0 ≤ winnowMargin F st x)` of Balanced-Winnow. -/
def winnowPredict {n : ℕ} (F : Finset (Finset (Fin n))) (st : WinnowState n) (x : Fin n → Bool) : Bool :=
  decide (0 ≤ winnowMargin F st x)
/-- Single online step of Balanced-Winnow with multiplicative factor `1 + η` on active features. -/
def winnowStep {n : ℕ} (F : Finset (Finset (Fin n))) (η : ℚ) (st : WinnowState n)
    (x : Fin n → Bool) (y : Bool) : WinnowState n := if winnowPredict F st x == y then st else if y then
    ⟨fun T => if monomActive T x then (1 + η) * st.wPlus T else st.wPlus T,
     fun T => if monomActive T x then st.wMinus T / (1 + η) else st.wMinus T⟩ else
    ⟨fun T => if monomActive T x then st.wPlus T / (1 + η) else st.wPlus T,
     fun T => if monomActive T x then (1 + η) * st.wMinus T else st.wMinus T⟩
/-- Total online mistakes incurred by Balanced-Winnow from state `st` on `stream` against `f`. -/
def winnowMistakesAux {n : ℕ} (F : Finset (Finset (Fin n))) (η : ℚ)
    (f : (Fin n → Bool) → Bool) : WinnowState n → List (Fin n → Bool) → ℕ
  | _, [] => 0
  | st, x :: xs => (if winnowPredict F st x == f x then 0 else 1) +
      winnowMistakesAux F η f (winnowStep F η st x (f x)) xs
/-- Mistake count of Balanced-Winnow initialized at `winnowInit n` at rate `η = 1 / (2 W)`. -/
def winnowMistakes {n : ℕ} (d W : ℕ) (f : (Fin n → Bool) → Bool) (stream : List (Fin n → Bool)) : ℕ :=
  winnowMistakesAux (monomFeatures n d) (1 / (2 * (W : ℚ))) f (winnowInit n) stream
private theorem prod_boolToBitZ_eq_monomActive {n : ℕ} (vs : List (Fin n)) (x : Fin n → Bool) :
    (vs.map (boolToBitZ x)).prod = if monomActive vs.toFinset x then 1 else 0 := by
  induction vs with
  | nil => simp [monomActive]
  | cons v vs ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.toFinset_cons]; cases hv : x v
    · have hbit : boolToBitZ x v = 0 := (by simp [boolToBitZ, hv])
      have hact : monomActive (insert v vs.toFinset) x = false := (by unfold monomActive; simp [hv])
      rw [hbit, zero_mul, hact]; rfl
    · have hbit : boolToBitZ x v = 1 := (by simp [boolToBitZ, hv])
      have hact : monomActive (insert v vs.toFinset) x = monomActive vs.toFinset x := (by unfold monomActive; simp [hv])
      rw [hbit, one_mul, hact]
private theorem polyExpr_to_nonneg_feature_weights {n d W : ℕ} {p : PolyExpr n}
    (hp_deg : PolyExpr.HasDegBound p d) (hp_wt : PolyExpr.weight p ≤ W) : ∃ uPlus uMinus : Finset (Fin n) → ℕ,
      (∑ T ∈ monomFeatures n d, (uPlus T + uMinus T)) ≤ W ∧ ∀ x : Fin n → Bool,
        (∑ T ∈ monomFeatures n d, if monomActive T x then ((uPlus T : ℤ) - (uMinus T : ℤ)) else 0) =
          PolyExpr.eval p (boolToBitZ x) := by
  classical
  let coeffZ (q : PolyExpr n) (T : Finset (Fin n)) : ℤ :=
    ((q.filter fun t => decide (t.2.toFinset = T)).map fun t => t.1).sum
  let uP (T : Finset (Fin n)) : ℕ := (coeffZ p T).toNat; let uM (T : Finset (Fin n)) : ℕ := (-coeffZ p T).toNat
  have hu_diff : ∀ T, (uP T : ℤ) - (uM T : ℤ) = coeffZ p T := fun T => by dsimp [uP, uM]; omega
  have hu_sum : ∀ T, uP T + uM T = (coeffZ p T).natAbs := fun T => by dsimp [uP, uM]; omega
  have hcollapse : ∀ (q : PolyExpr n), PolyExpr.HasDegBound q d →
      (∑ T ∈ monomFeatures n d, (coeffZ q T).natAbs) ≤ PolyExpr.weight q ∧
      ∀ x : Fin n → Bool, (∑ T ∈ monomFeatures n d, if monomActive T x then coeffZ q T else 0) =
        PolyExpr.eval q (boolToBitZ x) := fun q => by
    induction q with
    | nil => intro _; exact ⟨by simp [coeffZ], fun _ => by simp [coeffZ]⟩
    | cons t qs ih =>
      intro hq_deg; obtain ⟨ih_wt, ih_ev⟩ := ih fun u hu => hq_deg u (List.mem_cons_of_mem t hu)
      have hT_mem : t.2.toFinset ∈ monomFeatures n d := by
        simp only [monomFeatures, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (List.toFinset_card_le t.2).trans (hq_deg t List.mem_cons_self)
      have hcoeff_cons : ∀ T, coeffZ (t :: qs) T = (if t.2.toFinset = T then t.1 else 0) + coeffZ qs T := fun T => by
        dsimp [coeffZ]; rw [List.filter_cons]; by_cases h : t.2.toFinset = T <;> simp [h]
      refine ⟨?_, fun x => ?_⟩
      · have hle1 : ∑ T ∈ monomFeatures n d, (coeffZ (t :: qs) T).natAbs ≤
            (∑ T ∈ monomFeatures n d, if t.2.toFinset = T then t.1.natAbs else 0) +
              ∑ T ∈ monomFeatures n d, (coeffZ qs T).natAbs := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun T _ => ?_
          rw [hcoeff_cons T]; refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right ?_ _); split_ifs <;> simp
        rw [Finset.sum_ite_eq, show (if t.2.toFinset ∈ monomFeatures n d then t.1.natAbs else 0) = t.1.natAbs by
          simp [hT_mem]] at hle1
        rw [PolyExpr.weight_cons]; exact hle1.trans (Nat.add_le_add_left ih_wt _)
      · have hsplit : (∑ T ∈ monomFeatures n d, if monomActive T x then coeffZ (t :: qs) T else 0) =
            (∑ T ∈ monomFeatures n d, if t.2.toFinset = T then (if monomActive T x then t.1 else 0) else 0) +
              ∑ T ∈ monomFeatures n d, if monomActive T x then coeffZ qs T else 0 := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun T _ => ?_
          rw [hcoeff_cons T]; split_ifs <;> ring
        rw [hsplit, Finset.sum_ite_eq, ih_ev x, PolyExpr.eval_cons, prod_boolToBitZ_eq_monomActive]
        simp only [hT_mem, ↓reduceIte]; split_ifs <;> ring
  obtain ⟨hwt_c, hev_c⟩ := hcollapse p hp_deg
  exact ⟨uP, uM, by simpa [hu_sum] using hwt_c.trans hp_wt, fun x => by simpa [hu_diff] using hev_c x⟩
private theorem one_add_pow_mul_one_sub_le_one {x : ℚ} (hx : 0 ≤ x) (m : ℕ) : (1 + x) ^ m * (1 - (m : ℚ) * x) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]; have h1x : 0 ≤ (1 + x) ^ m := pow_nonneg (by linarith) m
    have hmx2 : 0 ≤ ((m : ℚ) + 1) * x ^ 2 := (by positivity)
    have hstep : (1 + x) * (1 - ((m : ℚ) + 1) * x) ≤ 1 - (m : ℚ) * x := by
      linarith [show (1 + x) * (1 - ((m : ℚ) + 1) * x) = 1 - (m : ℚ) * x - ((m : ℚ) + 1) * x ^ 2 by ring]
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hstep h1x).trans ih)
private theorem bernoulli_rat {δ : ℚ} (hδ : 0 ≤ δ) (m : ℕ) : 1 + (m : ℚ) * δ ≤ (1 + δ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]; have hmδ : 0 ≤ (m : ℚ) * δ ^ 2 := by positivity
    nlinarith
/-- **`[PP22-E8]` Drift Inequality (`pp22_e8_winnow_drift_ineq`):** For every `1 ≤ W` at learning rate `η = 1 / (2 W)`,
  `1 + 1 / (8 W) ≤ (1 + η) / (1 + η^2)^W`, hence `1 + η > (1 + η^2)^W`. -/
theorem pp22_e8_winnow_drift_ineq {W : ℕ} (hW : 1 ≤ W) :
    let η : ℚ := 1 / (2 * (W : ℚ)); 1 + 1 / (8 * (W : ℚ)) ≤ (1 + η) / (1 + η ^ 2) ^ W ∧ (1 + η ^ 2) ^ W < 1 + η := by
  dsimp only; set η : ℚ := 1 / (2 * (W : ℚ)); have hWq : (1 : ℚ) ≤ (W : ℚ) := (by exact_mod_cast hW)
  have hpow_pos : 0 < (1 + η ^ 2) ^ W := (by positivity)
  have h1sub_pos : 0 < 1 - (W : ℚ) * η ^ 2 := by
    have hWη2 : (W : ℚ) * η ^ 2 = 1 / (4 * (W : ℚ)) := (by dsimp [η]; field_simp; ring)
    rw [hWη2]; linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 4) (by linarith : (4 : ℚ) ≤ 4 * W)]
  have hpow_le : (1 + η ^ 2) ^ W ≤ 1 / (1 - (W : ℚ) * η ^ 2) :=
    (le_div_iff₀ h1sub_pos).mpr (one_add_pow_mul_one_sub_le_one (sq_nonneg η) W)
  have hdrift : 1 + 1 / (8 * (W : ℚ)) ≤ (1 + η) / (1 + η ^ 2) ^ W := by
    rw [le_div_iff₀ hpow_pos]; refine (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans ?_
    rw [mul_one_div, div_le_iff₀ h1sub_pos]
    have hprod : (1 + η) * (1 - (W : ℚ) * η ^ 2) = 1 + 1 / (4 * (W : ℚ)) - 1 / (8 * (W : ℚ) ^ 2) := by
      dsimp [η]; field_simp; ring
    rw [hprod, show (1 : ℚ) / (4 * (W : ℚ)) = 2 * (1 / (8 * (W : ℚ))) by ring]
    have hW2 : 8 * (W : ℚ) ≤ 8 * (W : ℚ) ^ 2 := (by nlinarith)
    have hinv_le := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < 8 * W) hW2; linarith
  exact ⟨hdrift, (one_lt_div hpow_pos).mp
    (lt_of_lt_of_le (by linarith [show (0 : ℚ) < 1 / (8 * (W : ℚ)) by positivity]) hdrift)⟩
private theorem winnow_single_update_bounds {n : ℕ} (F : Finset (Finset (Fin n))) {η : ℚ}
    (hη_pos : 0 < η) (x : Fin n → Bool) (wUp wDn : Finset (Fin n) → ℚ) (uUp uDn : Finset (Fin n) → ℕ)
    (hpos : ∀ T ∈ F, 0 < wUp T ∧ 0 < wDn T) (hmarg : (∑ T ∈ F, if monomActive T x then wUp T - wDn T else 0) ≤ 0)
    (htarg : 1 ≤ ∑ T ∈ F, if monomActive T x then ((uUp T : ℤ) - (uDn T : ℤ)) else 0) :
    let wUp' := fun T => if monomActive T x then (1 + η) * wUp T else wUp T
    let wDn' := fun T => if monomActive T x then wDn T / (1 + η) else wDn T; (∀ T ∈ F, 0 < wUp' T ∧ 0 < wDn' T) ∧
    (∑ T ∈ F, (wUp' T + wDn' T)) ≤ (1 + η ^ 2) * (∑ T ∈ F, (wUp T + wDn T)) ∧
    (1 + η) * (∏ T ∈ F, wUp T ^ uUp T * wDn T ^ uDn T) ≤ ∏ T ∈ F, wUp' T ^ uUp T * wDn' T ^ uDn T := by
  dsimp only; have h1η : 0 < 1 + η := (by linarith)
  have hinv : 1 / (1 + η) ≤ 1 - η + η ^ 2 := (by rw [div_le_iff₀ h1η]; nlinarith [pow_pos hη_pos 3])
  refine ⟨fun T hT => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hpos T hT
    by_cases ha : monomActive T x = true <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by positivity, by positivity⟩
  · have hterm : ∀ T ∈ F, (if monomActive T x then (1 + η) * wUp T else wUp T) +
          (if monomActive T x then wDn T / (1 + η) else wDn T) ≤
        (wUp T + wDn T) + (if monomActive T x then η * (wUp T - wDn T) else 0) +
          η ^ 2 * (wUp T + wDn T) := fun T hT => by
      obtain ⟨h1, h2⟩ := hpos T hT; by_cases ha : monomActive T x = true
      · simp only [ha, ↓reduceIte]
        have hdiv : wDn T / (1 + η) ≤ (1 - η + η ^ 2) * wDn T := by
          rw [div_eq_mul_one_div, mul_comm]; exact mul_le_mul_of_nonneg_right hinv h2.le
        nlinarith
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]; nlinarith [sq_nonneg η]
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpull : (∑ T ∈ F, if monomActive T x then η * (wUp T - wDn T) else 0) =
        η * ∑ T ∈ F, if monomActive T x then wUp T - wDn T else 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
    rw [hpull]; nlinarith
  · let a : ℕ := ∑ T ∈ F, if monomActive T x then uUp T else 0
    let b : ℕ := ∑ T ∈ F, if monomActive T x then uDn T else 0
    have hab : 1 ≤ (a : ℤ) - (b : ℤ) := by
      have hcast : (∑ T ∈ F, if monomActive T x then ((uUp T : ℤ) - (uDn T : ℤ)) else 0) = (a : ℤ) - (b : ℤ) := by
        dsimp [a, b]; push_cast; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
      linarith
    have hab1 : b + 1 ≤ a := (by omega)
    have hfac : ∀ T ∈ F, (if monomActive T x then (1 + η) * wUp T else wUp T) ^ uUp T *
        (if monomActive T x then wDn T / (1 + η) else wDn T) ^ uDn T = (wUp T ^ uUp T * wDn T ^ uDn T) *
          ((1 + η) ^ (if monomActive T x then uUp T else 0) /
            (1 + η) ^ (if monomActive T x then uDn T else 0)) := fun T _ => by
      by_cases ha : monomActive T x = true
      · simp only [ha, ↓reduceIte]; rw [mul_pow, div_pow]; field_simp [pow_ne_zero _ h1η.ne']
      · simp [ha]
    have hrhs : (∏ T ∈ F, (if monomActive T x then (1 + η) * wUp T else wUp T) ^ uUp T *
        (if monomActive T x then wDn T / (1 + η) else wDn T) ^ uDn T) =
        (∏ T ∈ F, wUp T ^ uUp T * wDn T ^ uDn T) * ((1 + η) ^ a / (1 + η) ^ b) := by
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_div_distrib,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    rw [hrhs]
    have hprod_nn : 0 ≤ ∏ T ∈ F, wUp T ^ uUp T * wDn T ^ uDn T := Finset.prod_nonneg fun T hT => by
      obtain ⟨h1, h2⟩ := hpos T hT; positivity
    have hrat_ge : 1 + η ≤ (1 + η) ^ a / (1 + η) ^ b := by
      rw [le_div_iff₀ (pow_pos h1η b), ← pow_succ']; exact pow_le_pow_right₀ (by linarith) hab1
    nlinarith
/-- **`PP22` Theorem 1 (`pp22_thm_1_balanced_winnow_online_learning`, Zero-Black-Box Inlined `[PP22-E7..E8]`):** For any
  domain `S : (Fin n → Bool) → Prop` and target `f` strictly sign-represented on `S` by a degree-`≤ d`, weight-`≤ W` (`1
  ≤ W`) integer `PolyExpr n`, Balanced-Winnow makes `< 8 W^2 (d (⌊log₂(n + 1)⌋ + 1) + 2)` mistakes. -/
theorem pp22_thm_1_balanced_winnow_online_learning {n d W : ℕ} (hW : 1 ≤ W)
    (S : (Fin n → Bool) → Prop) (f : (Fin n → Bool) → Bool) (p : PolyExpr n)
    (hp_deg : PolyExpr.HasDegBound p d) (hp_wt : PolyExpr.weight p ≤ W) (hp_sign : ∀ x : Fin n → Bool, S x →
      (f x = true → 1 ≤ PolyExpr.eval p (boolToBitZ x)) ∧ (f x = false → PolyExpr.eval p (boolToBitZ x) ≤ -1)) :
    ∀ stream : List (Fin n → Bool), (∀ x ∈ stream, S x) →
      winnowMistakes d W f stream < 8 * W ^ 2 * (d * (Nat.log 2 (n + 1) + 1) + 2) := by
  obtain ⟨uPlus, uMinus, hu_sum, hu_eval⟩ := polyExpr_to_nonneg_feature_weights hp_deg hp_wt
  set F := monomFeatures n d; set η : ℚ := 1 / (2 * (W : ℚ)); have hη_pos : 0 < η := (by dsimp [η]; positivity)
  let Φ (st : WinnowState n) : ℚ := ∑ T ∈ F, (st.wPlus T + st.wMinus T)
  let Ψ (st : WinnowState n) : ℚ := ∏ T ∈ F, (st.wPlus T) ^ (uPlus T) * (st.wMinus T) ^ (uMinus T)
  let PosSt (st : WinnowState n) : Prop := ∀ T ∈ F, 0 < st.wPlus T ∧ 0 < st.wMinus T
  have hstep_inv : ∀ (st : WinnowState n) (x : Fin n → Bool), PosSt st → S x → (winnowPredict F st x == f x) = false →
      let st' := winnowStep F η st x (f x)
      PosSt st' ∧ Φ st' ≤ (1 + η ^ 2) * Φ st ∧ (1 + η) * Ψ st ≤ Ψ st' := fun st x hpos hSx hneq => by
    dsimp only; unfold winnowStep; simp only [hneq, Bool.false_eq_true, ↓reduceIte]; cases hfx : f x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpred_t : winnowPredict F st x = true := by
        rw [hfx] at hneq; revert hneq; cases winnowPredict F st x <;> simp
      have hmarg_ge0 : 0 ≤ winnowMargin F st x := of_decide_eq_true hpred_t
      have hmarg_neg : (∑ T ∈ F, if monomActive T x then st.wMinus T - st.wPlus T else 0) ≤ 0 := by
        have heq : (∑ T ∈ F, if monomActive T x then st.wMinus T - st.wPlus T else 0) = -winnowMargin F st x := by
          unfold winnowMargin; rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
        linarith
      have htarg : 1 ≤ ∑ T ∈ F, if monomActive T x then ((uMinus T : ℤ) - (uPlus T : ℤ)) else 0 := by
        have heq : (∑ T ∈ F, if monomActive T x then ((uMinus T : ℤ) - (uPlus T : ℤ)) else 0) =
            -(∑ T ∈ F, if monomActive T x then ((uPlus T : ℤ) - (uMinus T : ℤ)) else 0) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun T _ => by split_ifs <;> ring
        have hp_neg := (hp_sign x hSx).2 hfx; rw [← hu_eval x] at hp_neg; omega
      obtain ⟨hp1, hΦ1, hΨ1⟩ := winnow_single_update_bounds F hη_pos x st.wMinus st.wPlus uMinus uPlus
        (fun T hT => ⟨(hpos T hT).2, (hpos T hT).1⟩) hmarg_neg htarg
      refine ⟨fun T hT => ⟨(hp1 T hT).2, (hp1 T hT).1⟩, ?_, ?_⟩
      · dsimp only [Φ]; simpa only [add_comm] using hΦ1
      · dsimp only [Ψ]; simpa only [mul_comm] using hΨ1
    · simp only [↓reduceIte]
      have hpred_f : winnowPredict F st x = false := by
        rw [hfx] at hneq; revert hneq; cases winnowPredict F st x <;> simp
      have hmarg_le0 : (∑ T ∈ F, if monomActive T x then st.wPlus T - st.wMinus T else 0) ≤ 0 :=
        (not_le.mp (of_decide_eq_false hpred_f)).le
      have htarg : 1 ≤ ∑ T ∈ F, if monomActive T x then ((uPlus T : ℤ) - (uMinus T : ℤ)) else 0 := by
        rw [hu_eval x]; exact (hp_sign x hSx).1 hfx
      exact winnow_single_update_bounds F hη_pos x st.wPlus st.wMinus uPlus uMinus hpos hmarg_le0 htarg
  have hstream_inv : ∀ (stream : List (Fin n → Bool)) (st : WinnowState n), PosSt st → (∀ x ∈ stream, S x) →
      ∃ st_end : WinnowState n, PosSt st_end ∧ Φ st_end ≤ (1 + η ^ 2) ^ (winnowMistakesAux F η f st stream) * Φ st ∧
        (1 + η) ^ (winnowMistakesAux F η f st stream) * Ψ st ≤ Ψ st_end := fun stream => by
    induction stream with
    | nil => intro st hpos _; exact ⟨st, hpos, by simp [winnowMistakesAux], by simp [winnowMistakesAux]⟩
    | cons x xs ih =>
      intro st hpos hall; unfold winnowMistakesAux; by_cases heq : (winnowPredict F st x == f x) = true
      · simp only [heq, ↓reduceIte, zero_add]
        have hst_eq : winnowStep F η st x (f x) = st := (by unfold winnowStep; simp [heq])
        rw [hst_eq]; exact ih st hpos fun z hz => hall z (List.mem_cons_of_mem x hz)
      · have hneq : (winnowPredict F st x == f x) = false := Bool.eq_false_iff.mpr heq
        simp only [hneq, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hpos1, hΦ1, hΨ1⟩ := hstep_inv st x hpos (hall x List.mem_cons_self) hneq
        obtain ⟨st_end, hpos_end, hΦ_end, hΨ_end⟩ := ih _ hpos1 fun z hz => hall z (List.mem_cons_of_mem x hz)
        refine ⟨st_end, hpos_end, ?_, ?_⟩
        · rw [Nat.add_comm 1, pow_succ]
          exact hΦ_end.trans ((mul_le_mul_of_nonneg_left hΦ1 (by positivity)).trans_eq (by ring))
        · rw [Nat.add_comm 1, pow_succ]
          have hnn : 0 ≤ (1 + η) ^ (winnowMistakesAux F η f (winnowStep F η st x (f x)) xs) := (by positivity)
          exact ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hΨ1 hnn)).trans hΨ_end
  intro stream hall
  obtain ⟨st_end, hpos_end, hΦ_end, hΨ_end⟩ :=
    hstream_inv stream (winnowInit n) (fun _ _ => ⟨by norm_num [winnowInit], by norm_num [winnowInit]⟩) hall
  set K := winnowMistakes d W f stream
  have hΦ_init : Φ (winnowInit n) = 2 * (F.card : ℚ) := by
    dsimp [Φ, winnowInit]; simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hΨ_init : Ψ (winnowInit n) = 1 := Finset.prod_eq_one fun _ _ => by simp [winnowInit]
  rw [hΦ_init] at hΦ_end; rw [hΨ_init, mul_one] at hΨ_end; obtain ⟨hF1, hF_le⟩ := card_monomFeatures_bounds n d
  set B : ℚ := (1 + η ^ 2) ^ K * (2 * (F.card : ℚ))
  have hB_ge1 : 1 ≤ B := by
    have hpow1 : (1 : ℚ) ≤ (1 + η ^ 2) ^ K := one_le_pow₀ (by linarith [sq_nonneg η])
    have hcard1 : (2 : ℚ) ≤ 2 * (F.card : ℚ) := (by linarith [show (1 : ℚ) ≤ F.card by exact_mod_cast hF1]); nlinarith
  have hΨ_le_BW : Ψ st_end ≤ B ^ W := by
    have hT_le : ∀ T ∈ F, st_end.wPlus T ≤ B ∧ st_end.wMinus T ≤ B := fun T hT => by
      have hsingle : st_end.wPlus T + st_end.wMinus T ≤ Φ st_end :=
        Finset.single_le_sum (f := fun S' => st_end.wPlus S' + st_end.wMinus S')
          (fun S' hS' => by have := hpos_end S' hS'; linarith) hT
      have hΦB : Φ st_end ≤ B := hΦ_end; have := hpos_end T hT; exact ⟨by linarith, by linarith⟩
    have hB_nn : 0 ≤ B := (by linarith)
    have hprod_le : ∀ G : Finset (Finset (Fin n)), G ⊆ F →
        (∏ T ∈ G, st_end.wPlus T ^ uPlus T * st_end.wMinus T ^ uMinus T) ≤ ∏ T ∈ G, B ^ (uPlus T + uMinus T) := by
      intro G; refine Finset.induction_on G (by simp) fun T G hTG ih hGF => ?_
      rw [Finset.prod_insert hTG, Finset.prod_insert hTG, pow_add]; have hTF : T ∈ F := hGF (Finset.mem_insert_self T G)
      obtain ⟨h1, h2⟩ := hT_le T hTF; obtain ⟨hp1, hm1⟩ := hpos_end T hTF
      have hhead : st_end.wPlus T ^ uPlus T * st_end.wMinus T ^ uMinus T ≤ B ^ uPlus T * B ^ uMinus T :=
        mul_le_mul (pow_le_pow_left₀ hp1.le h1 _) (pow_le_pow_left₀ hm1.le h2 _)
          (pow_nonneg hm1.le _) (pow_nonneg hB_nn _)
      have htail := ih fun S' hS' => hGF (Finset.mem_insert_of_mem hS')
      exact mul_le_mul hhead htail (Finset.prod_nonneg fun S' hS' => by
        obtain ⟨hp', hm'⟩ := hpos_end S' (hGF (Finset.mem_insert_of_mem hS')); positivity)
        (mul_nonneg (pow_nonneg hB_nn _) (pow_nonneg hB_nn _))
    exact (hprod_le F (Finset.Subset.refl F)).trans
      ((le_of_eq (Finset.prod_pow_eq_pow_sum _ _ _)).trans (pow_le_pow_right₀ hB_ge1 hu_sum))
  have hratio_K : ((1 + η) / (1 + η ^ 2) ^ W) ^ K ≤ (2 * (F.card : ℚ)) ^ W := by
    rw [div_pow, div_le_iff₀ (by positivity : 0 < ((1 + η ^ 2) ^ W) ^ K)]
    have hBW : (2 * (F.card : ℚ)) ^ W * ((1 + η ^ 2) ^ W) ^ K = B ^ W := by
      calc (2 * (F.card : ℚ)) ^ W * ((1 + η ^ 2) ^ W) ^ K
          = (2 * (F.card : ℚ)) ^ W * ((1 + η ^ 2) ^ K) ^ W := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ = B ^ W := by dsimp [B]; rw [mul_pow]; ring
    rw [hBW]; exact hΨ_end.trans hΨ_le_BW
  have hdrift := (pp22_e8_winnow_drift_ineq hW).1
  have hbase_2 : (2 : ℚ) ≤ (1 + 1 / (8 * (W : ℚ))) ^ (8 * W) := by
    have hb := bernoulli_rat (δ := 1 / (8 * (W : ℚ))) (by positivity) (8 * W); push_cast at hb
    have hcancel : (8 : ℚ) * (W : ℚ) * (1 / (8 * (W : ℚ))) = 1 := by
      field_simp [show (W : ℚ) ≠ 0 by exact_mod_cast (by omega : W ≠ 0)]
    linarith
  let E : ℕ := d * (Nat.log 2 (n + 1) + 1) + 2
  have h2F_lt : 2 * F.card < 2 ^ E := by
    have hn_pow : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) (n + 1)
    calc 2 * F.card ≤ 2 * (n + 1) ^ d := Nat.mul_le_mul_left 2 hF_le
      _ ≤ 2 * (2 ^ (Nat.log 2 (n + 1) + 1)) ^ d := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn_pow.le d)
      _ = 2 ^ (d * (Nat.log 2 (n + 1) + 1) + 1) := by rw [← pow_mul, Nat.mul_comm _ d, pow_succ']
      _ < 2 ^ E := Nat.pow_lt_pow_right (by omega) (by dsimp [E]; omega)
  by_contra hge
  have hK_ge : 8 * W * (W * E) ≤ K := (le_of_eq (by ring : 8 * W * (W * E) = 8 * W ^ 2 * E)).trans (not_lt.mp hge)
  have hlow : ((2 : ℚ) ^ E) ^ W ≤ ((1 + η) / (1 + η ^ 2) ^ W) ^ K := by
    calc ((2 : ℚ) ^ E) ^ W = (2 : ℚ) ^ (W * E) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ ((1 + 1 / (8 * (W : ℚ))) ^ (8 * W)) ^ (W * E) := pow_le_pow_left₀ (by norm_num) hbase_2 _
      _ = (1 + 1 / (8 * (W : ℚ))) ^ (8 * W * (W * E)) := (pow_mul _ _ _).symm
      _ ≤ (1 + 1 / (8 * (W : ℚ))) ^ K :=
        pow_le_pow_right₀ (by linarith [show (0 : ℚ) ≤ 1 / (8 * (W : ℚ)) by positivity]) hK_ge
      _ ≤ ((1 + η) / (1 + η ^ 2) ^ W) ^ K := pow_le_pow_left₀ (by positivity) hdrift K
  have hhigh : (2 * (F.card : ℚ)) ^ W < ((2 : ℚ) ^ E) ^ W :=
    pow_lt_pow_left₀ (by exact_mod_cast h2F_lt) (by positivity) (by omega)
  linarith
/-- **`PP22` Corollary 4 (`pp22_cor_4_cube_dl_online_learning`):** Combining Corollary 3 (`[PP22-E4]`) with Theorem 1
  (`[PP22-E7..E8]`), Balanced-Winnow learns every `LitDL n` on `{0, 1}^n` in `2^{O(n^{1/3} log n)}` mistakes. -/
theorem pp22_cor_4_cube_dl_online_learning {n : ℕ} (L : LitDL n) : ∃ (d W : ℕ), d ≤ pp22DegConst * (ceilCbrt n + 2) ∧
      W ≤ 2 ^ (6 * pp22WtConst * (ceilCbrt n + 2) * (Nat.log 2 n + 1)) ∧ ∀ stream : List (Fin n → Bool),
        winnowMistakes d W L.eval stream < 8 * W ^ 2 * (d * (Nat.log 2 (n + 1) + 1) + 2) := by
  obtain ⟨d, p, hd_le, hp_deg, hp_sign, _, _, hp_wt⟩ := pp22_cor_3_cube_root_dl_ptf L
  let W := 2 ^ (6 * pp22WtConst * (ceilCbrt n + 2) * (Nat.log 2 n + 1))
  have hW1 : 1 ≤ W := Nat.one_le_pow _ _ (by omega)
  exact ⟨d, W, hd_le, le_refl W, fun stream =>
    pp22_thm_1_balanced_winnow_online_learning hW1 (fun _ => True) L.eval p hp_deg hp_wt
      (fun x _ => hp_sign x) stream (fun _ _ => trivial)⟩
/-! ## Section 3: Hamming-Ball `{0, 1}^n_{≤ k}` Upper Bound (`[PP22-E5]`, Theorem 7 & Corollaries 5–6) -/
/-- Integer Hamming ball `{0, 1}^n_{≤ k}` predicate over `Fin n → ℤ`. -/
def IsHammingBallZ {n : ℕ} (k : ℕ) (x : Fin n → ℤ) : Prop := IsBitVec x ∧ (∑ i : Fin n, x i) ≤ (k : ℤ)
/-- Sum of `boolToBitZ b` equals `(hammingWeight b : ℤ)`. -/
theorem sum_boolToBitZ {n : ℕ} (b : Fin n → Bool) : (∑ i : Fin n, boolToBitZ b i) = (hammingWeight b : ℤ) := by
  unfold boolToBitZ hammingWeight
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
/-- Exact bridge `IsHammingBallZ k (boolToBitZ b) ↔ hammingWeight b ≤ k`. -/
theorem isHammingBallZ_boolToBitZ_iff {n k : ℕ} (b : Fin n → Bool) :
    IsHammingBallZ k (boolToBitZ b) ↔ hammingWeight b ≤ k := by
  unfold IsHammingBallZ; rw [sum_boolToBitZ]
  exact ⟨fun h => by exact_mod_cast h.2, fun h => ⟨isBitVec_boolToBitZ b, by exact_mod_cast h⟩⟩
/-- Every `x` satisfying `IsHammingBallZ k x` decodes to `hammingWeight (bitVecToBool x) ≤ k`. -/
theorem hammingWeight_bitVecToBool_le {n k : ℕ} {x : Fin n → ℤ} (hx : IsHammingBallZ k x) :
    hammingWeight (bitVecToBool x) ≤ k := by
  rw [← isHammingBallZ_boolToBitZ_iff, boolToBitZ_bitVecToBool hx.1]; exact hx
/-- **`[PP22-E5]` Refutation (`pp22_e5_repeated_var_jump_refutation`):** Without variable canonicalization, repeating
  `x₀` 3 times causes `A_3` to jump from `0` at `0^2` to `9 > 6 * 1` at `e₀ ∈ {0, 1}^2_{≤ 1}`. -/
theorem pp22_e5_repeated_var_jump_refutation :
    let b0 : Fin 2 → Bool := fun _ => false; let b1 : Fin 2 → Bool := fun i => i.val == 0
    let A3 : PolyExpr 2 := PolyExpr.smul 3 (Lit.toPolyExpr ((0, true) : Lit 2) ++
        Lit.toPolyExpr ((0, true) : Lit 2) ++ Lit.toPolyExpr ((0, true) : Lit 2))
    hammingWeight b0 ≤ 1 ∧ hammingWeight b1 ≤ 1 ∧
    PolyExpr.eval A3 (boolToBitZ b0) = 0 ∧ PolyExpr.eval A3 (boolToBitZ b1) = 9 ∧ 6 * 1 < 9 := by
  refine ⟨by decide, by decide, by decide, by decide, by omega⟩
/-- Prefix length keeping rules up to the `(k + 1)`-st negative literal on a canonicalized `ModLitDL n`. -/
def pruneHammingLen {n : ℕ} (k : ℕ) : ℕ → ModLitDL n → ℕ
  | _, [] => 0
  | negSeen, ((_, true), _) :: rs => 1 + pruneHammingLen k negSeen rs
  | negSeen, ((_, false), _) :: rs => if k ≤ negSeen then 1 else 1 + pruneHammingLen k (negSeen + 1) rs
/-- Canonicalized and Hamming-ball-pruned `ModLitDL n` (`[PP22-E5]`, `PP22` Theorem 7). -/
def canonHammingModDL {n : ℕ} (k : ℕ) (L : ModLitDL n) : ModLitDL n :=
  let Lc := canonModLitDL L; Lc.take (pruneHammingLen k 0 Lc)
private theorem pruneHammingLen_evalZ {n k : ℕ} {b : Fin n → Bool} (hb : hammingWeight b ≤ k) :
    ∀ (rs : ModLitDL n) (negSeen : ℕ) (S : Finset (Fin n)), S.card = negSeen → (∀ w ∈ S, b w = true) →
      (∀ i < rs.length, (((rs.take i).map fun r => r.1.1).Nodup ∧ ∀ r ∈ rs.take i, r.1.1 ∉ S)) →
      ModLitDL.evalZ (rs.take (pruneHammingLen k negSeen rs)) b = ModLitDL.evalZ rs b
  | [], _, _, _, _, _ => rfl
  | ((v, true), c) :: tail, negSeen, S, hcard, hS_true, hpref => by
    simp only [pruneHammingLen, Nat.add_comm 1, List.take_succ_cons, ModLitDL.evalZ]
    cases hv : Lit.evalBool (v, true) b
    · refine pruneHammingLen_evalZ hb tail negSeen S hcard hS_true fun j hj => ?_
      obtain ⟨hnod, hdisj⟩ := hpref (j + 1) (by simp; omega)
      simp only [List.take_succ_cons, List.map_cons, List.nodup_cons] at hnod hdisj
      exact ⟨hnod.2, fun r hr => hdisj r (List.mem_cons_of_mem _ hr)⟩
    · rfl
  | ((v, false), c) :: tail, negSeen, S, hcard, hS_true, hpref => by
    cases hv : Lit.evalBool (v, false) b
    · have hbv : b v = true := (by unfold Lit.evalBool at hv; revert hv; cases b v <;> simp)
      rcases tail with _ | ⟨r2, tail'⟩
      · simp only [pruneHammingLen]; split_ifs <;> rfl
      · obtain ⟨_, hdisj1⟩ := hpref 1 (by simp)
        have hv_not : v ∉ S := hdisj1 ((v, false), c) (by simp)
        have hsub : insert v S ⊆ Finset.univ.filter (fun w => b w = true) := fun w hw => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Finset.mem_insert.mp hw with rfl | hmem
          · exact hbv
          · exact hS_true w hmem
        have hlt_k : ¬ k ≤ negSeen := by
          have hle := (Finset.card_le_card hsub).trans hb; rw [Finset.card_insert_of_notMem hv_not, hcard] at hle; omega
        simp only [pruneHammingLen, hlt_k, ↓reduceIte, Nat.add_comm 1, List.take_succ_cons, ModLitDL.evalZ, hv,
          Bool.false_eq_true]
        refine pruneHammingLen_evalZ hb (r2 :: tail') (negSeen + 1) (insert v S)
          (by rw [Finset.card_insert_of_notMem hv_not, hcard])
          (fun w hw => by rcases Finset.mem_insert.mp hw with rfl | hm; exact hbv; exact hS_true w hm)
          fun j hj => ?_
        obtain ⟨hnod, hdisj⟩ := hpref (j + 1) (by simp at hj ⊢; omega)
        simp only [List.take_succ_cons, List.map_cons, List.nodup_cons] at hnod hdisj
        refine ⟨hnod.2, fun r hr hmem_ins => ?_⟩
        rcases Finset.mem_insert.mp hmem_ins with heq | hmemS
        · exact hnod.1 (heq ▸ List.mem_map.mpr ⟨r, hr, rfl⟩)
        · exact hdisj r (List.mem_cons_of_mem _ hr) hmemS
    · simp only [pruneHammingLen]; split_ifs <;> simp [Nat.add_comm 1, ModLitDL.evalZ, hv]
private theorem pruneHammingLen_prefixFires {n k : ℕ} {b : Fin n → Bool} (hb : hammingWeight b ≤ k) :
    ∀ (rs : ModLitDL n) (negSeen negFired : ℕ) (P : Finset (Fin n)),
      negFired ≤ negSeen → negSeen ≤ k → (∀ w ∈ P, b w = true) →
      (∀ i < rs.length, (((rs.take i).map fun r => r.1.1).Nodup ∧ ∀ r ∈ rs.take i, r.1.1 ∉ P)) →
      PrefixFiresBound (6 * k) (negFired + P.card) (rs.take (pruneHammingLen k negSeen rs)) b
  | [], _, _, _, _, _, _, _ => trivial
  | ((v, true), c) :: tail, negSeen, negFired, P, hnf, hns, hP_true, hpref => by
    have hP_le : P.card ≤ k :=
      (Finset.card_le_card (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, hP_true w hw⟩)).trans hb
    simp only [pruneHammingLen, Nat.add_comm 1, List.take_succ_cons, PrefixFiresBound]; refine ⟨fun _ => by omega, ?_⟩
    cases hv : Lit.evalBool (v, true) b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine pruneHammingLen_prefixFires hb tail negSeen negFired P hnf hns hP_true fun j hj => ?_
      obtain ⟨hnod, hdisj⟩ := hpref (j + 1) (by simp; omega)
      simp only [List.take_succ_cons, List.map_cons, List.nodup_cons] at hnod hdisj
      exact ⟨hnod.2, fun r hr => hdisj r (List.mem_cons_of_mem _ hr)⟩
    · simp only [↓reduceIte]; have hbv : b v = true := by simpa [Lit.evalBool] using hv
      rcases tail with _ | ⟨r2, tail'⟩
      · simp [PrefixFiresBound]
      · obtain ⟨_, hdisj1⟩ := hpref 1 (by simp)
        have hv_not : v ∉ P := hdisj1 ((v, true), c) (by simp)
        rw [show negFired + P.card + 1 = negFired + (insert v P).card by
          rw [Finset.card_insert_of_notMem hv_not]; omega]
        refine pruneHammingLen_prefixFires hb (r2 :: tail') negSeen negFired (insert v P) hnf hns
          (fun w hw => by rcases Finset.mem_insert.mp hw with rfl | hm; exact hbv; exact hP_true w hm)
          fun j hj => ?_
        obtain ⟨hnod, hdisj⟩ := hpref (j + 1) (by simp at hj ⊢; omega)
        simp only [List.take_succ_cons, List.map_cons, List.nodup_cons] at hnod hdisj
        refine ⟨hnod.2, fun r hr hmem_ins => ?_⟩
        rcases Finset.mem_insert.mp hmem_ins with heq | hmemP
        · exact hnod.1 (heq ▸ List.mem_map.mpr ⟨r, hr, rfl⟩)
        · exact hdisj r (List.mem_cons_of_mem _ hr) hmemP
  | ((v, false), c) :: tail, negSeen, negFired, P, hnf, hns, hP_true, hpref => by
    have hP_le : P.card ≤ k :=
      (Finset.card_le_card (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ w, hP_true w hw⟩)).trans hb
    by_cases hkn : k ≤ negSeen
    · simp only [pruneHammingLen, hkn, ↓reduceIte, List.take_succ_cons, List.take_zero, PrefixFiresBound]
      exact ⟨fun _ => by omega, trivial⟩
    · simp only [pruneHammingLen, hkn, ↓reduceIte, Nat.add_comm 1, List.take_succ_cons, PrefixFiresBound]
      refine ⟨fun _ => by omega, ?_⟩
      have htail_pref : ∀ j < tail.length,
          (((tail.take j).map fun r => r.1.1).Nodup ∧ ∀ r ∈ tail.take j, r.1.1 ∉ P) := fun j hj => by
        obtain ⟨hnod, hdisj⟩ := hpref (j + 1) (by simp; omega)
        simp only [List.take_succ_cons, List.map_cons, List.nodup_cons] at hnod hdisj
        exact ⟨hnod.2, fun r hr => hdisj r (List.mem_cons_of_mem _ hr)⟩
      cases hv : Lit.evalBool (v, false) b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact pruneHammingLen_prefixFires hb tail (negSeen + 1) negFired P (by omega) (by omega) hP_true htail_pref
      · simp only [↓reduceIte, show negFired + P.card + 1 = (negFired + 1) + P.card by omega]
        exact pruneHammingLen_prefixFires hb tail (negSeen + 1) (negFired + 1) P
          (by omega) (by omega) hP_true htail_pref
/-- Exact semantic equivalence, validity, length `≤ n + 1`, and `6 k` firing-count bound of `canonHammingModDL`. -/
theorem canonHammingModDL_spec {n : ℕ} (k : ℕ) (L : ModLitDL n) :
    let Lp := canonHammingModDL k L
    (∀ b : Fin n → Bool, hammingWeight b ≤ k → ModLitDL.evalZ Lp b = ModLitDL.evalZ L b) ∧
    (IsValidModLitDL L → IsValidModLitDL Lp) ∧
    (∀ r ∈ Lp, r ∈ L) ∧
    Lp.length ≤ n + 1 ∧
    (∀ b : Fin n → Bool, hammingWeight b ≤ k → PrefixFiresBound (6 * k) 0 Lp b) := by
  dsimp only; unfold canonHammingModDL; obtain ⟨hev_c, hval_c, hsub_c, hnod_c, hlen_c⟩ := canonModLitDL_spec L
  set Lc := canonModLitDL L
  refine ⟨fun b hb => ?_, fun hv r hr => hval_c hv r (List.mem_of_mem_take hr),
    fun r hr => hsub_c r (List.mem_of_mem_take hr), by simp [List.length_take]; exact Or.inr hlen_c,
    fun b hb => ?_⟩
  · rw [pruneHammingLen_evalZ hb Lc 0 ∅ rfl (fun _ h => False.elim (Finset.notMem_empty _ h))
      (fun i hi => ⟨hnod_c i hi, fun _ _ h => Finset.notMem_empty _ h⟩), hev_c b]
  · simpa using pruneHammingLen_prefixFires hb Lc 0 0 ∅ (le_refl 0) (Nat.zero_le k)
      (fun _ h => False.elim (Finset.notMem_empty _ h))
      (fun i hi => ⟨hnod_c i hi, fun _ _ h => Finset.notMem_empty _ h⟩)
/-- **`PP22` Theorem 7 (`pp22_thm_7_hamming_ball_mod_dl_approx`, Repaired `[PP22-E5]`):** Any modified decision list `L
  : ModLitDL n` is `ε`-approximated (`0 < ε < 1`) on `{0, 1}^n_{≤ k}` by a `QPolyExpr n` of degree `1 + modDLUnivarDeg
  (6 * k) ε = O(log(1/ε) √k)` and weight `(n + 1)^{O(log(1/ε) √k)}`, with `p(0^n) = 0` when all literals in `L` are
  positive. -/
theorem pp22_thm_7_hamming_ball_mod_dl_approx {n k : ℕ} (L : ModLitDL n) (hvalid : IsValidModLitDL L)
    {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let Lp := canonHammingModDL k L; let p := modLitDLApproxQPoly (6 * k) ε Lp; let D_U := modDLUnivarDeg (6 * k) ε
    (∀ b : Fin n → Bool, hammingWeight b ≤ k → |QPolyExpr.eval p (boolToBitZ b) - (ModLitDL.evalZ L b : ℚ)| ≤ ε) ∧
    ((∀ r ∈ L, r.1.2 = true) → QPolyExpr.eval p (boolToBitZ (fun _ => false)) = 0) ∧
    QPolyExpr.HasDegBound p (1 + D_U) ∧
    QPolyExpr.weight p ≤ 2 * ((n + 1 : ℕ) : ℚ) * (2 : ℚ) ^ (7 * (2 + pp22TaylorDeg 2 (ε / 2)) * p1ChebDeg (6 * k) +
        120 * pp22BernsteinBlocks 2 (ε / 2) * ceilSqrt (6 * k)) * ((6 * (n + 1) : ℕ) : ℚ) ^ D_U := by
  obtain ⟨hev_p, hval_p, hsub_p, hlen_p, hpref_p⟩ := canonHammingModDL_spec k L; set Lp := canonHammingModDL k L
  obtain ⟨herr, hzero, _, _, hdeg, _, hwt⟩ := modLitDL_parametric_approx (6 * k) hε0 hε1 Lp (hval_p hvalid)
  refine ⟨fun b hb => by rw [← hev_p b hb]; exact (herr b (hpref_p b hb)).trans (by linarith),
    fun hpos => (hzero (fun _ => false) fun r hr => by simp [Lit.evalBool, hpos r (hsub_p r hr)]).2, hdeg, ?_⟩
  have hP_wt := (pp22_thm_3_rational_interval_approx (6 * k) 2 (ε := ε / 2) (half_pos hε0) (by linarith)).2.2.2.2
  have hlen_q : (Lp.length : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := (by exact_mod_cast hlen_p)
  have hmax_q : ((max 1 (6 * Lp.length) : ℕ) : ℚ) ≤ ((6 * (n + 1) : ℕ) : ℚ) := by
    exact_mod_cast (max_le (by omega) (by omega) : max 1 (6 * Lp.length) ≤ 6 * (n + 1))
  exact hwt.trans (mul_le_mul (mul_le_mul (by linarith) hP_wt (polyWeightQ_nonneg _) (by positivity))
    (pow_le_pow_left₀ (by positivity) hmax_q _) (by positivity) (by positivity))
/-- Explicit single-block Hamming-ball PTF `3 p_{6k, 1/10}(x) + C₀ · sgnZ(defaultOut)` (`[PP22-E5]`, Corollary 5). -/
def hammingBallLitDLPTF {n : ℕ} (k : ℕ) (L : LitDL n) : PolyExpr n :=
  let Lp := canonHammingModDL k (blockToModDL L.rules); let C₀ := pp22ClearConst (6 * k) 2 (1 / 20)
  (C₀ * (if L.defaultOut then 1 else -1), []) :: PolyExpr.smul 3 (modLitDLClearedPoly (6 * k) (1 / 10) Lp)
/-- **`PP22` Corollary 5 (`pp22_cor_5_hamming_ball_dl_ptf`, Repaired Single-Block `[PP22-E5]`):** Every literal decision
  list `L : LitDL n` is computed on `{0, 1}^n_{≤ k}` by `p = hammingBallLitDLPTF k L` of degree `1 + modDLUnivarDeg (6 *
  k) (1 / 10) = O(√k)` and weight `(n + 2)^{O(√k)}`. -/
theorem pp22_cor_5_hamming_ball_dl_ptf {n k : ℕ} (L : LitDL n) :
    let d := 1 + modDLUnivarDeg (6 * k) (1 / 10); let p := hammingBallLitDLPTF k L
    let C₀ := pp22ClearConst (6 * k) 2 (1 / 20); d ≤ 2 * pp22DegConst * (Nat.sqrt k + 1) ∧ PolyExpr.HasDegBound p d ∧
    (∀ b : Fin n → Bool, hammingWeight b ≤ k → (L.eval b = true → 1 ≤ PolyExpr.eval p (boolToBitZ b)) ∧
      (L.eval b = false → PolyExpr.eval p (boolToBitZ b) ≤ -1)) ∧
    PNP.AlonVuAndPodolskiiPTFWeightLB.IsPTF d (IsHammingBallZ k) (fun x => L.eval (bitVecToBool x)) p ∧
    PolyExpr.weight p ≤ C₀.natAbs + 6 * (n + 1) * polyWeightZ (pp22IntervalClearedZ (6 * k) 2 (1 / 20)) *
        (6 * (n + 1)) ^ (modDLUnivarDeg (6 * k) (1 / 10)) := by
  dsimp only
  have hrel_eval : ∀ (L' : LitDL n) (b : Fin n → Bool),
      L'.eval b = (if ModLitDL.evalZ (blockToModDL L'.rules) b = 0 then L'.defaultOut
        else decide (ModLitDL.evalZ (blockToModDL L'.rules) b = 1)) := fun L' b => by
    rcases L' with ⟨rules, defOut⟩; unfold LitDL.eval
    induction rules with
    | nil => rfl
    | cons r rs ih =>
      rcases r with ⟨l, out⟩
      simp only [LitDL.evalRules, blockToModDL, List.map_cons, ModLitDL.evalZ]; cases l.evalBool b
      · exact ih
      · cases out <;> simp
  set Lp := canonHammingModDL k (blockToModDL L.rules); set C₀ := pp22ClearConst (6 * k) 2 (1 / 20)
  have hC₀_pos : 0 < C₀ := pp22ClearConst_pos (6 * k) 2 (1 / 20)
  have hvalid_blk : IsValidModLitDL (blockToModDL L.rules) := fun r hr => by
    obtain ⟨r', _, rfl⟩ := List.mem_map.mp hr; cases r'.2 <;> simp
  obtain ⟨hev_p, hval_p, _, hlen_p, hpref_p⟩ := canonHammingModDL_spec k (blockToModDL L.rules)
  have hvalid_Lp : IsValidModLitDL Lp := hval_p hvalid_blk; have h10 : ((1 / 10 : ℚ) / 2) = 1 / 20 := (by norm_num)
  obtain ⟨herr, hzero, hrel, hpZ_deg, _, hpZ_wt, _⟩ :=
    modLitDL_parametric_approx (6 * k) (ε := 1 / 10) (by norm_num) (by norm_num) Lp hvalid_Lp
  rw [h10] at hrel hpZ_wt
  have hd_bound : 1 + modDLUnivarDeg (6 * k) (1 / 10) ≤ 2 * pp22DegConst * (Nat.sqrt k + 1) := by
    set S := Nat.sqrt k + 1; have hS_pos : 0 < S * S := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hk_le : k ≤ S * S := (Nat.lt_succ_sqrt k).le
    have h12k : 2 * (6 * k) < (4 * S) * (4 * S) := by
      calc 2 * (6 * k) = 12 * k := by ring
        _ ≤ 12 * (S * S) := Nat.mul_le_mul_left 12 hk_le
        _ < 16 * (S * S) := Nat.mul_lt_mul_of_pos_right (by omega) hS_pos
        _ = (4 * S) * (4 * S) := by ring
    have h6k : 6 * k < (3 * S) * (3 * S) := by
      calc 6 * k ≤ 6 * (S * S) := Nat.mul_le_mul_left 6 hk_le
        _ < 9 * (S * S) := Nat.mul_lt_mul_of_pos_right (by omega) hS_pos
        _ = (3 * S) * (3 * S) := by ring
    have hs12 : Nat.sqrt (2 * (6 * k)) ≤ 4 * S := (Nat.sqrt_lt.mpr h12k).le
    have hcs6 : ceilSqrt (6 * k) ≤ 4 * S := by
      have h1 := ceilSqrt_le_sqrt_succ (6 * k); have h2 : Nat.sqrt (6 * k) < 3 * S := Nat.sqrt_lt.mpr h6k
      have hS1 : 1 ≤ S := Nat.succ_pos _; omega
    have hceil : Nat.ceil (1 / (1 / 20 : ℚ)) = 20 := (by norm_num)
    have hlog : Nat.log 2 20 ≤ 5 := Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) (by norm_num))
    have hL : pp22EpsBits (1 / 20) ≤ 8 := (by unfold pp22EpsBits; rw [hceil]; omega)
    have hD : pp22TaylorDeg 2 (1 / 20) ≤ 128 := (by unfold pp22TaylorDeg; omega)
    have hr : pp22BernsteinBlocks 2 (1 / 20) ≤ 9660 := (by unfold pp22BernsteinBlocks; omega)
    have ha := Nat.mul_le_mul (by omega : 2 + pp22TaylorDeg 2 (1 / 20) ≤ 130) hs12
    have hb := Nat.mul_le_mul (by omega : 20 * pp22BernsteinBlocks 2 (1 / 20) ≤ 193200) hcs6
    unfold modDLUnivarDeg pp22DegConst; rw [h10]; omega
  have hp_deg : PolyExpr.HasDegBound (hammingBallLitDLPTF k L) (1 + modDLUnivarDeg (6 * k) (1 / 10)) := fun t ht => by
    rcases List.mem_cons.mp ht with rfl | hmem
    · simp
    · exact polyExpr_smul_deg 3 hpZ_deg t hmem
  have hsign : ∀ b : Fin n → Bool, hammingWeight b ≤ k →
      (L.eval b = true → 1 ≤ PolyExpr.eval (hammingBallLitDLPTF k L) (boolToBitZ b)) ∧
      (L.eval b = false → PolyExpr.eval (hammingBallLitDLPTF k L) (boolToBitZ b) ≤ -1) := fun b hb => by
    have hb_err := herr b (hpref_p b hb)
    set pZ := PolyExpr.eval (modLitDLClearedPoly (6 * k) (1 / 10) Lp) (boolToBitZ b)
    have hscaled : |(pZ : ℚ) - (C₀ : ℚ) * (ModLitDL.evalZ Lp b : ℚ)| ≤ (1 / 10 : ℚ) * (C₀ : ℚ) := by
      rw [hrel, ← mul_sub, abs_mul, abs_of_pos (by exact_mod_cast hC₀_pos : (0 : ℚ) < C₀), mul_comm (C₀ : ℚ)]
      exact mul_le_mul_of_nonneg_right (hb_err.trans (by norm_num)) (by exact_mod_cast hC₀_pos.le)
    obtain ⟨hlo_q, hhi_q⟩ := abs_le.mp hscaled
    have hlo_z : 10 * C₀ * ModLitDL.evalZ Lp b - C₀ ≤ 10 * pZ := by
      exact_mod_cast (by linarith : (10 : ℚ) * C₀ * (ModLitDL.evalZ Lp b : ℚ) - C₀ ≤ 10 * (pZ : ℚ))
    have hhi_z : 10 * pZ ≤ 10 * C₀ * ModLitDL.evalZ Lp b + C₀ := by
      exact_mod_cast (by linarith : 10 * (pZ : ℚ) ≤ (10 : ℚ) * C₀ * (ModLitDL.evalZ Lp b : ℚ) + C₀)
    have hev_H : PolyExpr.eval (hammingBallLitDLPTF k L) (boolToBitZ b) =
        C₀ * (if L.defaultOut then 1 else -1) + 3 * pZ := by
      unfold hammingBallLitDLPTF; simp [polyExpr_smul_eval, C₀, Lp, pZ]
    rw [hev_H, hrel_eval L b, ← hev_p b hb]
    rcases modLitDL_evalZ_trichotomy hvalid_Lp b with h1 | hm1 | h0
    · rw [h1] at hlo_z ⊢; simp only [mul_one, one_ne_zero, ↓reduceIte, decide_true] at hlo_z ⊢
      cases L.defaultOut <;> simp <;> omega
    · rw [hm1] at hhi_z ⊢
      simp only [mul_neg, mul_one, show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte,
        show ((-1 : ℤ) = 1) ↔ False by decide, decide_false] at hhi_z ⊢
      cases L.defaultOut <;> simp <;> omega
    · have hpZ0 : pZ = 0 := (hzero b ((modLitDL_evalZ_eq_zero_iff hvalid_Lp b).mp h0)).1
      rw [h0, hpZ0]; simp only [↓reduceIte, mul_zero, add_zero]; cases L.defaultOut <;> simp <;> omega
  have halon : PNP.AlonVuAndPodolskiiPTFWeightLB.IsPTF (1 + modDLUnivarDeg (6 * k) (1 / 10))
      (IsHammingBallZ k) (fun x => L.eval (bitVecToBool x)) (hammingBallLitDLPTF k L) := by
    refine ⟨hp_deg, fun x hx => ?_⟩
    dsimp only; have hx_eq := (boolToBitZ_bitVecToBool hx.1).symm; conv_lhs => rw [hx_eq]
    obtain ⟨ht, hf⟩ := hsign (bitVecToBool x) (hammingWeight_bitVecToBool_le hx); cases hval : L.eval (bitVecToBool x)
    · have := hf hval; exact ⟨fun h0 => by omega, fun h => Bool.noConfusion h⟩
    · have := ht hval; exact ⟨fun _ => rfl, fun _ => by omega⟩
  refine ⟨hd_bound, hp_deg, hsign, halon, ?_⟩
  unfold hammingBallLitDLPTF; rw [PolyExpr.weight_cons, polyExpr_smul_weight]
  have hdef_abs : (C₀ * if L.defaultOut then 1 else -1).natAbs = C₀.natAbs := (by cases L.defaultOut <;> simp)
  rw [hdef_abs]; refine Nat.add_le_add_left ?_ _
  have hmax_le : max 1 (6 * Lp.length) ≤ 6 * (n + 1) := max_le (by omega) (Nat.mul_le_mul_left 6 hlen_p)
  calc (3 : ℤ).natAbs * PolyExpr.weight (modLitDLClearedPoly (6 * k) (1 / 10) Lp)
      ≤ 3 * (2 * Lp.length * polyWeightZ (pp22IntervalClearedZ (6 * k) 2 (1 / 20)) *
          (max 1 (6 * Lp.length)) ^ (modDLUnivarDeg (6 * k) (1 / 10))) := Nat.mul_le_mul_left 3 hpZ_wt
    _ ≤ 3 * (2 * (n + 1) * polyWeightZ (pp22IntervalClearedZ (6 * k) 2 (1 / 20)) *
          (6 * (n + 1)) ^ (modDLUnivarDeg (6 * k) (1 / 10))) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hlen_p)) (Nat.pow_le_pow_left hmax_le _))
    _ = 6 * (n + 1) * polyWeightZ (pp22IntervalClearedZ (6 * k) 2 (1 / 20)) *
          (6 * (n + 1)) ^ (modDLUnivarDeg (6 * k) (1 / 10)) := by ring
/-- **`PP22` Corollary 6 (`pp22_cor_6_hamming_ball_online_learning`):** Combining Corollary 5 with Theorem 1,
  Balanced-Winnow learns every `LitDL n` on `{0, 1}^n_{≤ k}` with `(n + 2)^{O(√k)}` online mistakes. -/
theorem pp22_cor_6_hamming_ball_online_learning {n k : ℕ} (L : LitDL n) :
    let d := 1 + modDLUnivarDeg (6 * k) (1 / 10); let C₀ := pp22ClearConst (6 * k) 2 (1 / 20)
    let W := C₀.natAbs + 6 * (n + 1) * polyWeightZ (pp22IntervalClearedZ (6 * k) 2 (1 / 20)) *
      (6 * (n + 1)) ^ (modDLUnivarDeg (6 * k) (1 / 10))
    1 ≤ W ∧ d ≤ 2 * pp22DegConst * (Nat.sqrt k + 1) ∧
    ∀ stream : List (Fin n → Bool), (∀ x ∈ stream, hammingWeight x ≤ k) →
      winnowMistakes d W L.eval stream < 8 * W ^ 2 * (d * (Nat.log 2 (n + 1) + 1) + 2) := by
  dsimp only; obtain ⟨hd_le, hp_deg, hp_sign, _, hp_wt⟩ := pp22_cor_5_hamming_ball_dl_ptf (k := k) L
  have hC₀_pos : 0 < pp22ClearConst (6 * k) 2 (1 / 20) := pp22ClearConst_pos (6 * k) 2 (1 / 20)
  have hW1 : 1 ≤ (pp22ClearConst (6 * k) 2 (1 / 20)).natAbs +
      6 * (n + 1) * polyWeightZ (pp22IntervalClearedZ (6 * k) 2 (1 / 20)) *
        (6 * (n + 1)) ^ (modDLUnivarDeg (6 * k) (1 / 10)) := by
    have : 1 ≤ (pp22ClearConst (6 * k) 2 (1 / 20)).natAbs := Int.natAbs_pos.mpr hC₀_pos.ne'; omega
  exact ⟨hW1, hd_le, fun stream hstr =>
    pp22_thm_1_balanced_winnow_online_learning hW1 (fun x => hammingWeight x ≤ k)
      L.eval (hammingBallLitDLPTF k L) hp_deg hp_wt hp_sign stream hstr⟩
/-! ## Section 4: `ODD-MAX-BIT` & `2^{Ω(n / d^2)}` Weight Lower Bound (`[PP22-E6]`, Theorems 8 & 6) -/
/-- `ODD-MAX-BIT_n` (`PP22` Definition 5): `true` (`+1`) if `x = 0^n` or the 1-based position `j + 1` of the rightmost
  `1` in `x` is even; `false` (`-1`) if `j + 1` is odd. -/
def oddMaxBitBool {n : ℕ} (x : Fin n → Bool) : Bool := match ((List.finRange n).filter fun j => x j).getLast? with
  | none => true
  | some j => decide ((j.val + 1) % 2 = 0)
/-- Explicit length-`n` literal decision list computing `oddMaxBitBool` (`x_{n-1}, ..., x_0`, default `true`). -/
def oddMaxBitLitDL (n : ℕ) : LitDL n :=
  ⟨((List.finRange n).reverse.map fun j => ((j, true), decide ((j.val + 1) % 2 = 0))), true⟩
/-- `oddMaxBitLitDL n` computes `oddMaxBitBool` identically on all `x ∈ {0, 1}^n`. -/
theorem oddMaxBitLitDL_eval_eq {n : ℕ} (x : Fin n → Bool) : (oddMaxBitLitDL n).eval x = oddMaxBitBool x := by
  unfold oddMaxBitLitDL oddMaxBitBool LitDL.eval
  have hrev : ∀ l : List (Fin n),
      LitDL.evalRules (l.reverse.map fun j => ((j, true), decide ((j.val + 1) % 2 = 0))) true x =
        match (l.filter fun j => x j).getLast? with
        | none => true
        | some j => decide ((j.val + 1) % 2 = 0) := fun l => by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l j ih =>
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
        LitDL.evalRules, List.filter_append]
      unfold Lit.evalBool; dsimp only [↓reduceIte]; cases hxj : x j
      · have hfilt : List.filter (fun u => x u) [j] = [] := (by simp [hxj])
        simp only [Bool.false_eq_true, ↓reduceIte, hfilt, List.append_nil, ih]
      · have hfilt : List.filter (fun u => x u) [j] = [j] := (by simp [hxj])
        simp only [↓reduceIte, hfilt, List.getLast?_concat]
  exact hrev (List.finRange n)
private theorem oddMaxBitBool_of_max_one {n : ℕ} (x : Fin n → Bool) (j : Fin n) (hxj : x j = true)
    (hmax : ∀ u : Fin n, j.val < u.val → x u = false) : oddMaxBitBool x = decide ((j.val + 1) % 2 = 0) := by
  rw [← oddMaxBitLitDL_eval_eq]; unfold oddMaxBitLitDL LitDL.eval
  have hwalk : ∀ l : List (Fin n), l.Pairwise (· > ·) → j ∈ l → (∀ u ∈ l, j.val < u.val → x u = false) →
      LitDL.evalRules (l.map fun u => ((u, true), decide ((u.val + 1) % 2 = 0))) true x =
        decide ((j.val + 1) % 2 = 0) := fun l => by
    induction l with
    | nil => intro _ hmem _; exact False.elim (List.not_mem_nil hmem)
    | cons u us ih =>
      intro hpw hmem hall; rw [List.pairwise_cons] at hpw
      simp only [List.map_cons, LitDL.evalRules, Lit.evalBool, ↓reduceIte]
      rcases List.mem_cons.mp hmem with rfl | hmem_us
      · rw [hxj]; rfl
      · have hgt : j < u := hpw.1 j hmem_us
        rw [hall u List.mem_cons_self hgt]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hpw.2 hmem_us fun w hw => hall w (List.mem_cons_of_mem u hw)
  refine hwalk (List.finRange n).reverse ?_ ?_ fun u _ => hmax u
  · rw [List.pairwise_reverse]; exact List.pairwise_lt_finRange n
  · rw [List.mem_reverse]; exact List.mem_finRange j
/-- **`[PP22-E6]` Refutation (`pp22_e6_published_ptilde_refutation`):** The printed `P̃(z) = -(1 / (3 · 2^i)) P(z)`
  evaluates to `-1/3 ∉ [0, 1/3]` at `P(0) = 2^i` and `1/2 < 2/3` at `i = 1, P(z) = -3`, whereas repaired `Q(z) = 2/3 -
  (σ / (3 M)) P(z)` satisfies `Q(0) = 1/3` and `Q(z) ∈ (2/3, 4/3)` whenever `0 < -σ P(z) < 2 M`. -/
theorem pp22_e6_published_ptilde_refutation : (-(1 / (3 * (2 : ℚ) ^ 1)) * (2 : ℚ) ^ 1 = -1 / 3) ∧
    (-(1 / (3 * (2 : ℚ) ^ 1)) * (-3 : ℚ) = 1 / 2 ∧ (1 / 2 : ℚ) < 2 / 3) ∧
    (∀ (M σ Pz : ℝ), 0 < M → σ ^ 2 = 1 → 0 < -σ * Pz → -σ * Pz < 2 * M → (2 / 3 : ℝ) - (σ / (3 * M)) * (σ * M) = 1 / 3 ∧
      |(2 / 3 : ℝ) - (σ / (3 * M)) * Pz - 1| ≤ 1 / 3) := by
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, fun M σ Pz hM hσ2 hlo hhi => ⟨?_, ?_⟩⟩
  · have hMne : M ≠ 0 := hM.ne'
    calc (2 / 3 : ℝ) - (σ / (3 * M)) * (σ * M) = 2 / 3 - σ ^ 2 * M / (3 * M) := by ring
      _ = 2 / 3 - 1 * M / (3 * M) := by rw [hσ2]
      _ = 1 / 3 := by field_simp [hMne]; ring
  · have h3M : (0 : ℝ) < 3 * M := (by linarith)
    have hrew : (2 / 3 : ℝ) - (σ / (3 * M)) * Pz - 1 = (-σ * Pz) / (3 * M) - 1 / 3 := (by field_simp [h3M.ne']; ring)
    rw [hrew, abs_le]; have hq0 : (0 : ℝ) < (-σ * Pz) / (3 * M) := div_pos hlo h3M
    have hq2 : (-σ * Pz) / (3 * M) < 2 / 3 := (div_lt_div_iff₀ h3M (by norm_num)).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
/-- **`PP22` Theorem 8 (`pp22_thm_8_hamming_ball_oddMaxBit_weight_lb`, Repaired `[PP22-E6]`):** For any `1 ≤ m ≤ k`, `m
  + 2 m r ≤ n`, and degree `d` with `(d : ℝ) < paturiLowerConst (1/3) · √m`, every integer `PolyExpr n` PTF computing
  `oddMaxBitBool` on `{0, 1}^n_{≤ k}` satisfies `2^r ≤ 1 + 2 · PolyExpr.weight p` (`2^{Ω(n / d^2)}`). -/
theorem pp22_thm_8_hamming_ball_oddMaxBit_weight_lb {n k m r d : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hn : m + 2 * m * r ≤ n) (hd : (d : ℝ) < paturiLowerConst (1 / 3) * Real.sqrt (m : ℝ)) (p : PolyExpr n)
    (hp : PNP.AlonVuAndPodolskiiPTFWeightLB.IsPTF d (IsHammingBallZ k) (fun x => oddMaxBitBool (bitVecToBool x)) p) :
    2 ^ r ≤ 1 + 2 * PolyExpr.weight p := by classical
  let pS : PolyExpr n := (1, []) :: PolyExpr.smul 2 p
  have hpS_deg : PolyExpr.HasDegBound pS d := fun t ht => by
    rcases List.mem_cons.mp ht with rfl | hmem
    · simp
    · exact polyExpr_smul_deg 2 hp.1 t hmem
  have hpS_wt : PolyExpr.weight pS = 1 + 2 * PolyExpr.weight p := by
    simp [pS, PolyExpr.weight_cons, polyExpr_smul_weight]
  have hpS_sign : ∀ b : Fin n → Bool, hammingWeight b ≤ k →
      (oddMaxBitBool b = true → 1 ≤ PolyExpr.eval pS (boolToBitZ b)) ∧
      (oddMaxBitBool b = false → PolyExpr.eval pS (boolToBitZ b) ≤ -1) := fun b hb => by
    have hiff := hp.2 (boolToBitZ b) ((isHammingBallZ_boolToBitZ_iff b).mpr hb)
    dsimp only at hiff; rw [bitVecToBool_boolToBitZ] at hiff
    have hev : PolyExpr.eval pS (boolToBitZ b) = 1 + 2 * PolyExpr.eval p (boolToBitZ b) := by
      simp [pS, polyExpr_smul_eval]
    refine ⟨fun ht => by have := hiff.mpr ht; omega, fun hf => ?_⟩
    have hlt : PolyExpr.eval p (boolToBitZ b) < 0 := by
      by_contra hge; exact Bool.false_ne_true (hf.symm.trans (hiff.mp (not_lt.mp hge)))
    omega
  have hind : ∀ i ≤ r, ∃ y : Fin n → Bool, hammingWeight y = m ∧ (∀ j : Fin n, m + 2 * m * i ≤ j.val → y j = false) ∧
      2 ^ i ≤ (PolyExpr.eval pS (boolToBitZ y)).natAbs := fun i => by
    induction i with
    | zero =>
      intro _; let y0 : Fin n → Bool := fun j => decide (j.val < m)
      have hcard0 : hammingWeight y0 = m := by
        unfold hammingWeight y0
        have hbij : (Finset.univ.filter fun j : Fin n => decide (j.val < m) = true) =
            Finset.image (fun s : Fin m => (⟨s.val, by omega⟩ : Fin n)) Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_image]
          exact ⟨fun hlt => ⟨⟨j.val, hlt⟩, rfl⟩, fun ⟨s, hs⟩ => by rw [← hs]; exact s.isLt⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
          Finset.card_univ, Fintype.card_fin]
      have hsign0 := hpS_sign y0 (hcard0.le.trans hmk)
      have hge1 : 1 ≤ (PolyExpr.eval pS (boolToBitZ y0)).natAbs := by
        cases hb0 : oddMaxBitBool y0
        · have := hsign0.2 hb0; omega
        · have := hsign0.1 hb0; omega
      exact ⟨y0, hcard0, fun j hj => decide_eq_false (by omega), hge1⟩
    | succ i ih =>
      intro hi_succ; obtain ⟨y, hy_wt, hy_supp, hy_mag⟩ := ih (by omega); set B : ℕ := m + 2 * m * i
      have hB_end : B + 2 * m ≤ n := (by dsimp [B]; nlinarith); set Py : ℤ := PolyExpr.eval pS (boolToBitZ y)
      have hPy_ne : Py ≠ 0 := Int.natAbs_pos.mp ((Nat.one_le_pow i 2 (by omega)).trans hy_mag)
      let wantTrue : Bool := decide (Py < 0); let off : ℕ := if decide ((B + 1) % 2 = 0) == wantTrue then 0 else 1
      have hoff_le : off ≤ 1 := (by dsimp [off]; split_ifs <;> omega)
      let tgt (s : Fin m) : Fin n := ⟨B + 2 * s.val + off, by have := s.isLt; omega⟩
      have htgt_inj : Function.Injective tgt := fun s1 s2 h => by
        have hv := congrArg Fin.val h; dsimp [tgt] at hv; exact Fin.ext (by omega)
      have htgt_ge : ∀ s : Fin m, B ≤ (tgt s).val := fun s => by dsimp [tgt]; omega
      have htgt_par : ∀ s : Fin m, decide (((tgt s).val + 1) % 2 = 0) = wantTrue := fun s => by
        dsimp [tgt, off]
        by_cases hpar : ((B + 1) % 2 = 0) <;> rcases Bool.dichotomy wantTrue with hwt | hwt <;>
          simp [hpar, hwt] <;> omega
      let S_ones : Finset (Fin n) := Finset.univ.filter fun j => y j = true
      have hS_card : Fintype.card S_ones = m := (by rw [Fintype.card_coe]; exact hy_wt)
      let eOnes : Fin m ≃ S_ones := (Fintype.equivFinOfCardEq hS_card).symm
      let oneIdx (s : Fin m) : Fin n := (eOnes s).val
      have hone_inj : Function.Injective oneIdx := fun s1 s2 h => eOnes.injective (Subtype.ext h)
      have hone_lt : ∀ s : Fin m, (oneIdx s).val < B := fun s => by
        by_contra hge
        have hy_true : y (oneIdx s) = true := (Finset.mem_filter.mp (eOnes s).2).2
        have hy_false : y (oneIdx s) = false := hy_supp (oneIdx s) (not_lt.mp hge)
        exact Bool.false_ne_true (hy_false.symm.trans hy_true)
      have hdisj_idx : ∀ s1 s2 : Fin m, oneIdx s1 ≠ tgt s2 := fun s1 s2 h => by
        have h1 := hone_lt s1; have h2 := htgt_ge s2; rw [h] at h1; omega
      have hS_eq_img : S_ones = Finset.image oneIdx Finset.univ := by
        ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun hj => ⟨eOnes.symm ⟨j, hj⟩, by simp [oneIdx]⟩, fun ⟨s, hs⟩ => hs ▸ (eOnes s).2⟩
      let xOfZ (z : Fin m → Bool) (j : Fin n) : Bool :=
        if h1 : ∃ s : Fin m, oneIdx s = j then !(z (Classical.choose h1))
        else if h2 : ∃ s : Fin m, tgt s = j then z (Classical.choose h2) else false
      have hxOfZ_one : ∀ (z : Fin m → Bool) (s : Fin m), xOfZ z (oneIdx s) = !(z s) := fun z s => by
        dsimp only [xOfZ]; split_ifs with h1
        · exact congrArg Bool.not (congrArg z (hone_inj (Classical.choose_spec h1)))
        · exact False.elim (h1 ⟨s, rfl⟩)
        · exact False.elim (h1 ⟨s, rfl⟩)
      have hxOfZ_tgt : ∀ (z : Fin m → Bool) (s : Fin m), xOfZ z (tgt s) = z s := fun z s => by
        dsimp only [xOfZ]; split_ifs with h1 h2
        · obtain ⟨s', hs'⟩ := h1; exact False.elim (hdisj_idx s' s hs')
        · exact congrArg z (htgt_inj (Classical.choose_spec h2))
        · exact False.elim (h2 ⟨s, rfl⟩)
      have hxOfZ_zero : xOfZ (fun _ => false) = y := by
        funext j; dsimp only [xOfZ]; split_ifs with h1 h2
        · obtain ⟨s, hs⟩ := h1; rw [← hs]; simpa using ((Finset.mem_filter.mp (eOnes s).2).2).symm
        · symm; by_contra hyj
          have hmem : j ∈ S_ones := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Bool.eq_true_of_not_eq_false hyj⟩
          rw [hS_eq_img, Finset.mem_image] at hmem; obtain ⟨s, _, hs⟩ := hmem; exact h1 ⟨s, hs⟩
        · symm; by_contra hyj
          have hmem : j ∈ S_ones := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Bool.eq_true_of_not_eq_false hyj⟩
          rw [hS_eq_img, Finset.mem_image] at hmem; obtain ⟨s, _, hs⟩ := hmem; exact h1 ⟨s, hs⟩
      have hxOfZ_wt : ∀ z : Fin m → Bool, hammingWeight (xOfZ z) = m := fun z => by
        unfold hammingWeight
        let A : Finset (Fin n) := Finset.image oneIdx (Finset.univ.filter fun s : Fin m => z s = false)
        let C_set : Finset (Fin n) := Finset.image tgt (Finset.univ.filter fun s : Fin m => z s = true)
        have hdisj_AC : Disjoint A C_set := Finset.disjoint_left.mpr fun j hjA hjC => by
          obtain ⟨s1, _, rfl⟩ := Finset.mem_image.mp hjA; obtain ⟨s2, _, hs2⟩ := Finset.mem_image.mp hjC
          exact hdisj_idx s1 s2 hs2.symm
        have hfilt_eq : (Finset.univ.filter fun j : Fin n => xOfZ z j = true) = A ∪ C_set := by
          ext j; dsimp only [A, C_set]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]; constructor
          · intro hxj
            by_cases h1 : ∃ s : Fin m, oneIdx s = j
            · obtain ⟨s, hs⟩ := h1; rw [← hs, hxOfZ_one z s] at hxj; exact Or.inl ⟨s, by simpa using hxj, hs⟩
            · by_cases h2 : ∃ s : Fin m, tgt s = j
              · obtain ⟨s, hs⟩ := h2; rw [← hs, hxOfZ_tgt z s] at hxj; exact Or.inr ⟨s, hxj, hs⟩
              · dsimp only [xOfZ] at hxj; split_ifs at hxj
          · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
            · rw [hxOfZ_one z s, hs]; rfl
            · rw [hxOfZ_tgt z s, hs]
        rw [hfilt_eq, Finset.card_union_of_disjoint hdisj_AC,
          Finset.card_image_of_injective _ hone_inj, Finset.card_image_of_injective _ htgt_inj]
        have hdisj_z : Disjoint (Finset.univ.filter fun s : Fin m => z s = false)
            (Finset.univ.filter fun s : Fin m => z s = true) := Finset.disjoint_left.mpr fun s h1 h2 => by
            have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
            exact Bool.false_ne_true (e1.symm.trans e2)
        have hunion_z : (Finset.univ.filter fun s : Fin m => z s = false) ∪
            (Finset.univ.filter fun s : Fin m => z s = true) = Finset.univ := by
          ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; cases z s <;> simp
        rw [← Finset.card_union_of_disjoint hdisj_z, hunion_z, Finset.card_univ, Fintype.card_fin]
      have hxOfZ_supp : ∀ (z : Fin m → Bool) (j : Fin n), m + 2 * m * (i + 1) ≤ j.val → xOfZ z j = false :=
        fun z j hj => by
          have hno1 : ¬ ∃ s : Fin m, oneIdx s = j := fun ⟨s, hs⟩ => by
            have := hone_lt s; rw [hs] at this; dsimp [B] at this; nlinarith
          have hno2 : ¬ ∃ s : Fin m, tgt s = j := fun ⟨s, hs⟩ => by
            have := s.isLt; rw [← hs] at hj; dsimp [tgt, B] at hj; nlinarith
          dsimp only [xOfZ]; split_ifs; rfl
      by_cases hex : ∃ z : Fin m → Bool, 2 ^ (i + 1) ≤ (PolyExpr.eval pS (boolToBitZ (xOfZ z))).natAbs
      · obtain ⟨z, hz⟩ := hex; exact ⟨xOfZ z, hxOfZ_wt z, hxOfZ_supp z, hz⟩
      · have hex' : ∀ z : Fin m → Bool, (PolyExpr.eval pS (boolToBitZ (xOfZ z))).natAbs < 2 ^ (i + 1) :=
          fun z => Nat.lt_of_not_le fun h => hex ⟨z, h⟩
        let coordMv (j : Fin n) : MvPolynomial (Fin m) ℝ :=
          if h1 : ∃ s : Fin m, oneIdx s = j then 1 - MvPolynomial.X (Classical.choose h1)
          else if h2 : ∃ s : Fin m, tgt s = j then MvPolynomial.X (Classical.choose h2) else 0
        have hcoord_deg : ∀ j : Fin n, (coordMv j).totalDegree ≤ 1 := fun j => by
          dsimp [coordMv]; split_ifs
          · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
            · simp
            · simp [MvPolynomial.totalDegree_X]
          · simp [MvPolynomial.totalDegree_X]
          · simp
        have hcoord_ev : ∀ (z : Fin m → Bool) (j : Fin n),
            MvPolynomial.eval (boolVec z) (coordMv j) = (boolToBitZ (xOfZ z) j : ℝ) := fun z j => by
          dsimp only [coordMv]; split_ifs with h1 h2
          · set s := Classical.choose h1
            have hs : oneIdx s = j := Classical.choose_spec h1; unfold boolToBitZ boolVec
            rw [← hs, hxOfZ_one z s, map_sub, map_one, MvPolynomial.eval_X]; cases z s <;> simp
          · set s := Classical.choose h2
            have hs : tgt s = j := Classical.choose_spec h2; unfold boolToBitZ boolVec
            rw [← hs, hxOfZ_tgt z s, MvPolynomial.eval_X]; cases z s <;> simp
          · have hx0 : xOfZ z j = false := (by dsimp only [xOfZ]; split_ifs; rfl); unfold boolToBitZ; rw [hx0]; simp
        let Pmv : MvPolynomial (Fin m) ℝ := (pS.map fun t => MvPolynomial.C (t.1 : ℝ) * (t.2.map coordMv).prod).sum
        have hPmv_spec : Pmv.totalDegree ≤ d ∧ ∀ z : Fin m → Bool, MvPolynomial.eval (boolVec z) Pmv =
              (PolyExpr.eval pS (boolToBitZ (xOfZ z)) : ℝ) := by
          have hprod : ∀ vs : List (Fin n), ((vs.map coordMv).prod).totalDegree ≤ vs.length ∧
              ∀ z : Fin m → Bool, MvPolynomial.eval (boolVec z) ((vs.map coordMv).prod) =
                ((vs.map (boolToBitZ (xOfZ z))).prod : ℝ) := fun vs => by
            induction vs with
            | nil => simp
            | cons v vs ihv =>
              simp only [List.map_cons, List.prod_cons, List.length_cons]
              refine ⟨(MvPolynomial.totalDegree_mul _ _).trans ?_, fun z => ?_⟩
              · exact (Nat.add_le_add (hcoord_deg v) ihv.1).trans_eq (Nat.add_comm 1 _)
              · rw [map_mul, hcoord_ev z v, ihv.2 z]; push_cast; rfl
          have hlist : ∀ q : PolyExpr n, PolyExpr.HasDegBound q d →
              ((q.map fun t => MvPolynomial.C (t.1 : ℝ) * (t.2.map coordMv).prod).sum).totalDegree ≤ d ∧
              ∀ z : Fin m → Bool,
                MvPolynomial.eval (boolVec z) ((q.map fun t => MvPolynomial.C (t.1 : ℝ) * (t.2.map coordMv).prod).sum) =
                  (PolyExpr.eval q (boolToBitZ (xOfZ z)) : ℝ) := fun q => by
            induction q with
            | nil => intro _; exact ⟨by simp, fun _ => by simp⟩
            | cons t qs ihq =>
              intro hqd; obtain ⟨ih_d, ih_e⟩ := ihq fun u hu => hqd u (List.mem_cons_of_mem t hu)
              simp only [List.map_cons, List.sum_cons]
              refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih_d), fun z => ?_⟩
              · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                rw [MvPolynomial.totalDegree_C, zero_add]; exact (hprod t.2).1.trans (hqd t List.mem_cons_self)
              · rw [map_add, map_mul, MvPolynomial.eval_C, (hprod t.2).2 z, ih_e z, PolyExpr.eval_cons]; push_cast; rfl
          exact hlist pS hpS_deg
        let M_i : ℝ := |(Py : ℝ)|
        have hMi_ge : (2 : ℝ) ^ i ≤ M_i := by
          dsimp [M_i]; rw [← Int.cast_abs]
          have hnat : ((2 ^ i : ℕ) : ℤ) ≤ |Py| := by have := Int.natCast_natAbs Py; omega
          exact_mod_cast hnat
        have hMi_pos : 0 < M_i := lt_of_lt_of_le (by positivity) hMi_ge; let σ : ℝ := if 0 < Py then 1 else -1
        have hσ2 : σ ^ 2 = 1 := (by dsimp [σ]; split_ifs <;> norm_num)
        have hσ_Py : σ * (Py : ℝ) = M_i := by
          dsimp [σ, M_i]; split_ifs with hpos
          · rw [one_mul, abs_of_pos (by exact_mod_cast hpos)]
          · have hneg : Py < 0 := (by omega); rw [neg_one_mul, abs_of_neg (by exact_mod_cast hneg)]
        let Qmv : MvPolynomial (Fin m) ℝ := MvPolynomial.C (2 / 3 : ℝ) - MvPolynomial.C (σ / (3 * M_i)) * Pmv
        have hQ_deg : Qmv.totalDegree ≤ d := by
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
          · simp
          · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [MvPolynomial.totalDegree_C, zero_add]; exact hPmv_spec.1
        have hQ_approx : ApproxPoly Qmv (orBoolFn m) (1 / 3) := fun z => by
          rw [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, hPmv_spec.2 z]; cases hor : orBoolFn m z
          · -- `orBoolFn m z = false`, so `z = fun _ => false` and `xOfZ z = y`
            have hz0 : z = fun _ => false := by
              funext s; by_contra hzs; have hzt : z s = true := Bool.eq_true_of_not_eq_false hzs
              have hany : orBoolFn m z = true := (by rw [orBoolFn_eq_any]; exact decide_eq_true ⟨s, hzt⟩)
              exact Bool.false_ne_true (hor.symm.trans hany)
            rw [hz0, hxOfZ_zero]; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
            have hval0 : (2 / 3 : ℝ) - (σ / (3 * M_i)) * (Py : ℝ) = 1 / 3 := by
              have h3M : (3 * M_i) ≠ 0 := (by linarith)
              calc (2 / 3 : ℝ) - (σ / (3 * M_i)) * (Py : ℝ) = 2 / 3 - (σ * (Py : ℝ)) / (3 * M_i) := by ring
                _ = 2 / 3 - M_i / (3 * M_i) := by rw [hσ_Py]
                _ = 1 / 3 := by field_simp [hMi_pos.ne']; ring
            rw [hval0]; norm_num
          · -- `orBoolFn m z = true`, so some `s : Fin m` has `z s = true`
            simp only [↓reduceIte]
            have hex_s : ∃ s : Fin m, z s = true := of_decide_eq_true ((orBoolFn_eq_any z).symm.trans hor)
            let S_z : Finset (Fin m) := Finset.univ.filter fun s => z s = true
            have hSz_ne : S_z.Nonempty := by
              obtain ⟨s, hs⟩ := hex_s; exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩
            let s_max : Fin m := S_z.max' hSz_ne
            have hs_max_true : z s_max = true := (Finset.mem_filter.mp (Finset.max'_mem S_z hSz_ne)).2
            have hx_max_true : xOfZ z (tgt s_max) = true := (by rw [hxOfZ_tgt, hs_max_true])
            have hx_max_above : ∀ u : Fin n, (tgt s_max).val < u.val → xOfZ z u = false := fun u hu => by
              have hno1 : ¬ ∃ s : Fin m, oneIdx s = u := fun ⟨s, hs⟩ => by
                have h1 := hone_lt s; have h2 := htgt_ge s_max; rw [hs] at h1; omega
              by_cases h2 : ∃ s : Fin m, tgt s = u
              · obtain ⟨s, rfl⟩ := h2; rw [hxOfZ_tgt]
                by_contra hzs
                have hzt : z s = true := Bool.eq_true_of_not_eq_false hzs
                have hle : s ≤ s_max := Finset.le_max' S_z s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hzt⟩)
                have hval_le : s.val ≤ s_max.val := hle; dsimp [tgt] at hu; omega
              · dsimp only [xOfZ]; split_ifs; rfl
            have hodd_z : oddMaxBitBool (xOfZ z) = wantTrue :=
              (oddMaxBitBool_of_max_one (xOfZ z) (tgt s_max) hx_max_true hx_max_above).trans (htgt_par s_max)
            set Pz : ℤ := PolyExpr.eval pS (boolToBitZ (xOfZ z))
            have hPz_opp : 0 < -σ * (Pz : ℝ) := by
              obtain ⟨ht_z, hf_z⟩ := hpS_sign (xOfZ z) ((hxOfZ_wt z).le.trans hmk); dsimp [σ]; split_ifs with hPy_pos
              · have hwf : wantTrue = false := decide_eq_false (by omega)
                have hPz_neg : Pz ≤ -1 := hf_z (hodd_z.trans hwf)
                have hPz_r : (Pz : ℝ) < 0 := (by exact_mod_cast (by omega : Pz < 0)); linarith
              · have hwt_t : wantTrue = true := decide_eq_true (by omega)
                have hPz_pos : 1 ≤ Pz := ht_z (hodd_z.trans hwt_t)
                have hPz_r : (0 : ℝ) < (Pz : ℝ) := (by exact_mod_cast (by omega : 0 < Pz)); linarith
            have hPz_lt : -σ * (Pz : ℝ) < 2 * M_i := by
              have hlt_nat : Pz.natAbs < 2 ^ (i + 1) := hex' z
              have hlt_r : |(Pz : ℝ)| < (2 : ℝ) ^ (i + 1) := by
                rw [← Int.cast_abs]
                have h1 : |Pz| < ((2 ^ (i + 1) : ℕ) : ℤ) := by have := Int.natCast_natAbs Pz; omega
                exact_mod_cast h1
              have h2Mi : (2 : ℝ) ^ (i + 1) ≤ 2 * M_i := (by rw [pow_succ']; linarith)
              have habs_eq : |-σ * (Pz : ℝ)| = |(Pz : ℝ)| := by rw [abs_mul, abs_neg]; dsimp [σ]; split_ifs <;> norm_num
              have hle_abs : -σ * (Pz : ℝ) ≤ |-σ * (Pz : ℝ)| := le_abs_self _
              linarith
            exact (pp22_e6_published_ptilde_refutation.2.2 M_i σ (Pz : ℝ) hMi_pos hσ2 hPz_opp hPz_lt).2
        have hhas : HasApproxDeg (orBoolFn m) (1 / 3) d := ⟨Qmv, hQ_deg, hQ_approx⟩
        have had_le : approxDeg (orBoolFn m) (1 / 3) ≤ d := Nat.sInf_le hhas
        have had_ge := (orBoolFn_approxDeg_theta (ε := 1 / 3) (by norm_num) (by norm_num) hm).1
        have had_le_r : (approxDeg (orBoolFn m) (1 / 3) : ℝ) ≤ (d : ℝ) := (by exact_mod_cast had_le); linarith
  obtain ⟨y_r, _, _, hy_r_mag⟩ := hind r (le_refl r); rw [← hpS_wt]
  exact hy_r_mag.trans (abs_polyExpr_eval_le_weight pS (isBitVec_boolToBitZ y_r))
/-- **`PP22` Theorem 6 / Beigel '94 (`pp22_thm_6_beigel94_cube_weight_lb`):** Every degree-`d` integer `PolyExpr n` PTF
  computing `oddMaxBitBool` on the full Boolean cube `{0, 1}^n` (`1 ≤ m`, `m + 2 m r ≤ n`, `(d : ℝ) < paturiLowerConst
  (1/3) · √m`) satisfies `2^r ≤ 1 + 2 · PolyExpr.weight p` (`2^{Ω(n / d^2)}`). -/
theorem pp22_thm_6_beigel94_cube_weight_lb {n m r d : ℕ} (hm : 1 ≤ m) (hn : m + 2 * m * r ≤ n)
    (hd : (d : ℝ) < paturiLowerConst (1 / 3) * Real.sqrt (m : ℝ)) (p : PolyExpr n)
    (hp : PNP.AlonVuAndPodolskiiPTFWeightLB.IsPTF d IsBitVec (fun x => oddMaxBitBool (bitVecToBool x)) p) :
    2 ^ r ≤ 1 + 2 * PolyExpr.weight p := by
  have hmn : m ≤ n := (by nlinarith)
  refine pp22_thm_8_hamming_ball_oddMaxBit_weight_lb (k := n) hm hmn hn hd p ⟨hp.1, fun x hx => hp.2 x hx.1⟩
end
end PNP.PP22HammingBallPTFTradeoffTheorem
