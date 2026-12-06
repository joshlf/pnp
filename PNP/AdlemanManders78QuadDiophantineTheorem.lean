/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AdlemanManders78QuadCongruenceTheorem
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Manders–Adleman (1978) Quadratic Diophantine `NP`-Hardness (`AN8`), Pseudo-Poly Dichotomy, and Sharpness

This module completes the Manders–Adleman (1978) reduction to Quadratic Diophantine Equations
(`α x² + β y = γ`, Garey–Johnson `[AN8]`), proves constructive pseudo-polynomial decidability
and non-strong-`NP`-hardness (unless `P = NP`) for both `[AN1]` and `[AN8]`, and establishes
choice-free kernel-checked sharpness witnesses for:

1. **Quadratic Diophantine Lift (`amReduceQDESigned`, `amReduceQDE`, `amReduceQDE_correct`):**
   - Uses the empty root interval `(H, K - H)` from `SignedSubsetSumCRTCore.root_ge_K_sub_H_of_gt_H`
     together with `H² < A' ≤ H² + b < (K - H)²` and `A' ≡ a [MOD b]` to lift bounded Quadratic
     Congruences `(a, b, H + 1)` directly to `x² + b z = A'` (`α = 1, β = b, γ = A'`).
   - Proves exact equivalence with BOTH positive (`0 < x ∧ 0 < y`) and nonnegative (`x, y : Nat`)
     solutions, quadratic bit-length, and `IsNPHard M threeSATProblem qdeProblem`.
2. **Pseudo-Polynomial Deciders & Non-Strong-`NP`-Hardness (`qc_isPseudoPoly`, `qde_isPseudoPoly`,
   `qc_not_stronglyNPHard_unless_PEqNP`, `qde_not_stronglyNPHard_unless_PEqNP`):**
   - Constructive exact deciders `qcDecide` (`c ≤ maxVal` steps) and `qdeDecide`
     (`Nat.sqrt γ + 1 ≤ maxVal + 1` steps), proving neither problem is strongly `NP`-hard unless
     `P = NP` via `GJ78StrongNP.gj78_strong_np_no_pseudopoly`.
3. **Load-Bearing Smallness Ablation Witnesses (choice-free `decide`):**
   - **Large-multiplier ablation (`ablation_large_multiplier_spurious_root`):** On NO-instance
     `SSS([1], 0)` with `b = 5⁴ · 7³ · 3² = 1929375`, keeping `q_j > 8 n' M` yet dropping
     `c_j < 2 M` (`c₁ = 3556, c₂ = 1634`, `H = 2240958`, `4 H > K`) produces spurious root
     `x = 1302167` for `(a, b, c) = (1889014, 1929375, 2240958)`.
   - **Small-modulus ablation (`ablation_small_modulus_spurious_root`):** On NO-instance
     `SSS([1, 2], 0)` with `M = 27`, keeping `c_j < 2 M` (`c = [47, 2, 14]`) yet dropping
     `q_j > 8 n' M` (`q = [5, 7, 11]`, `b = 10395`, `H = 4219`, `4 H > K`) produces spurious root
     `x = 401` for `(a, b, c) = (4876, 10395, 4220)`.
4. **Death of Multiplicative Random Self-Reducibility Under the Interval Bound:**
   - Proves that `a ↦ a · r² (mod b)` preserves unbounded solvability for every unit `r` coprime
     to `b` (`unbounded_qc_mul_sq_rsr_iff`) and acts transitively on unit squares in `(ZMod b)ˣ`
     (`unbounded_qc_unit_rsr_transitive`).
   - Contrasts this with bounded `0 < x < c`: on `amReduceSigned [] 0 = (1, 75, 2)`, unbounded
     solvability survives on `40 / 40` units modulo `75` while bounded solvability survives on only
     `4 / 40` (`rsr_death_am75_witness`); on `amReduceSigned [1] 1 = (1060774, 1929375, 2219)`,
     multiplying by `r² = 4` preserves unbounded solvability (`4436`) while destroying every root in
     `(0, 2219)` (`rsr_death_am_nontrivial_witness`).

## References

- Kenneth L. Manders and Leonard Adleman, *NP-Complete decision problems for binary quadratics*,
  J. Comput. Syst. Sci. 16(2):168–184, 1978, `doi:10.1016/0022-0000(78)90044-2`.
- M. R. Garey and D. S. Johnson, *``Strong'' NP-Completeness Results: Motivation, Examples, and
  Implications*, J. ACM 25(3):499–508, 1978, `doi:10.1145/322077.322090`.
- Andrej Bogdanov and Luca Trevisan, *On Worst-Case to Average-Case Reductions for NP Problems*,
  SIAM J. Comput. 36(4):1119–1159, 2006, `doi:10.1137/S0097539705446974`.
-/

namespace PNP.AdlemanManders78QuadDiophantineTheorem

open PNP.SignedSubsetSumCRTCore
open PNP.AdlemanManders78QuadCongruenceTheorem
open PNP.GJ78StrongNP

/-! ## Section 1: Quadratic Diophantine Equations (`AN8`: `α x² + β y = γ`) -/

/-- Concrete instance of Quadratic Diophantine Equations (`[AN8]`): positive coefficients `alpha`,
`beta` and right-hand side `gamma`, asking for `α x² + β y = γ`. -/
structure QDEInst where
  -- Positive quadratic coefficient `α`.
  alpha : Nat
  -- Positive linear coefficient `β`.
  beta : Nat
  -- Target constant `γ`.
  gamma : Nat
  -- Positivity of `α`.
  halpha : 0 < alpha
  -- Positivity of `β`.
  hbeta : 0 < beta
  deriving DecidableEq

/-- Positive-integer decision predicate for `[AN8]`: `∃ x y > 0, α x² + β y = γ`. -/
def QDEYes (inst : QDEInst) : Prop :=
  ∃ x y : Nat, 0 < x ∧ 0 < y ∧ inst.alpha * x ^ 2 + inst.beta * y = inst.gamma

/-- Nonnegative-integer decision predicate for `[AN8]`: `∃ x y : Nat, α x² + β y = γ`. -/
def QDEYesNonneg (inst : QDEInst) : Prop :=
  ∃ x y : Nat, inst.alpha * x ^ 2 + inst.beta * y = inst.gamma

/-- Binary-encoded `NumberProblem` packaging for `[AN8]`. -/
def qdeProblem : NumberProblem QDEInst where
  Yes := QDEYes
  bitLen inst := Nat.log2 inst.alpha + Nat.log2 inst.beta + Nat.log2 inst.gamma + 1
  maxVal inst := max inst.alpha (max inst.beta inst.gamma)

/-! ## Section 2: `AN1 → AN8` Diophantine Lift (`amReduceQDE`) -/

/-- Canonical NO-instance `x² + 5 y = 2` (infeasible over both positive and nonnegative integers). -/
def amCanonicalNoQDE : QDEInst where
  alpha := 1
  beta := 5
  gamma := 2
  halpha := by decide
  hbeta := by decide

/-- `amCanonicalNoQDE` has no nonnegative (hence no positive) integer solution. -/
theorem not_qdeYesNonneg_amCanonicalNoQDE : ¬ QDEYesNonneg amCanonicalNoQDE := by
  rintro ⟨x, y, heq⟩
  dsimp only [amCanonicalNoQDE] at heq
  have hy0 : y = 0 := by omega
  subst hy0
  have hx2 : x * x = 2 := by nlinarith
  have hxlt : x < 2 := by nlinarith
  interval_cases x <;> omega

/-- Unique integer `A' ∈ (H², H² + b]` satisfying `A' ≡ a [MOD b]`. -/
def amLiftGamma (H b a : Nat) : Nat :=
  (H ^ 2 + 1) + ((a % b + b - (H ^ 2 + 1) % b) % b)

/-- Arithmetic specification of `amLiftGamma`: `H² < A' ≤ H² + b` and `A' ≡ a [MOD b]`. -/
theorem amLiftGamma_spec (H : Nat) {b : Nat} (hb : 0 < b) (a : Nat) :
    H ^ 2 < amLiftGamma H b a ∧
    amLiftGamma H b a ≤ H ^ 2 + b ∧
    amLiftGamma H b a ≡ a [MOD b] := by
  unfold amLiftGamma
  set r := (a % b + b - (H ^ 2 + 1) % b) % b
  have hrlt : r < b := Nat.mod_lt _ hb
  have hmod1 : (H ^ 2 + 1) % b < b := Nat.mod_lt _ hb
  refine ⟨by omega, by omega, ?_⟩
  change ((H ^ 2 + 1) + r) % b = a % b
  have hsub : (H ^ 2 + 1) % b + (a % b + b - (H ^ 2 + 1) % b) = a % b + b := by omega
  calc ((H ^ 2 + 1) + r) % b
      = ((H ^ 2 + 1) % b + r % b) % b := Nat.add_mod _ _ _
    _ = ((H ^ 2 + 1) % b + (a % b + b - (H ^ 2 + 1) % b) % b) % b := by
        rw [Nat.mod_mod_of_dvd _ (dvd_refl b)]
    _ = ((H ^ 2 + 1) % b % b + (a % b + b - (H ^ 2 + 1) % b) % b) % b := by
        rw [Nat.mod_mod_of_dvd _ (dvd_refl b)]
    _ = ((H ^ 2 + 1) % b + (a % b + b - (H ^ 2 + 1) % b)) % b :=
        (Nat.add_mod _ _ _).symm
    _ = (a % b + b) % b := by rw [hsub]
    _ = a % b := by rw [Nat.add_mod_right, Nat.mod_mod_of_dvd _ (dvd_refl b)]

/-- Gap inequality enabling the `AN1 → AN8` lift: for any padded weight list `ws'` (`n' ≥ 1`),
`H² + b < (K - H)²` where `H = amHalfBound ws'`, `K = amProdK ws'`, and `b = amModulus ws'`. -/
theorem am_gap_sq_ineq {ws' : List Nat} (hn : 1 ≤ ws'.length) :
    amHalfBound ws' ^ 2 + amModulus ws' < (amProdK ws' - amHalfBound ws') ^ 2 := by
  set H := amHalfBound ws'
  set K := amProdK ws'
  set M := amModM ws'
  have hsmall : 4 * H < K := amHalfBound_small hn
  have hK_ge_q0 : amSignMod ws' 0 ≤ K := by
    let j0 : Fin ws'.length := ⟨0, hn⟩
    have hcf := amCofactor_spec ws' j0
    have hcf_pos : 1 ≤ amCofactor ws' 0 := hcf.2.2
    have heq : amCofactor ws' 0 * amSignMod ws' 0 = K := hcf.2.1
    nlinarith
  have hq0_gt : 8 * ws'.length * M < amSignMod ws' 0 := (amSignMod_spec ws' 0).2.1
  have hMpos : 1 ≤ M := (amModM_spec ws').2.2.1
  have h8M_lt_K : 8 * M < K := by nlinarith
  set d := K - H
  have hd_eq : d + H = K := Nat.sub_add_cancel (by omega)
  have hM_lt_dsubH : M < d - H := by omega
  have hKpos : 0 < K := (amProdK_pos_and_coprime_M ws').1
  have hd_ge_H : H ≤ d := by omega
  have hdiff : d ^ 2 = H ^ 2 + (d - H) * (d + H) := by
    have h1 : (d - H) + H = d := Nat.sub_add_cancel hd_ge_H
    zify [hd_ge_H]
    ring
  unfold amModulus
  change H ^ 2 + M * K < d ^ 2
  rw [hdiff, hd_eq]
  have hmul : M * K < (d - H) * K := Nat.mul_lt_mul_of_pos_right hM_lt_dsubH hKpos
  omega

/-- **Manders–Adleman (1978) Diophantine Reduction from Signed Subset Sum (`amReduceQDESigned`):**
Emits `x² + b y = A'` (`α = 1, β = b, γ = amLiftGamma H b a`) for in-range targets and
`amCanonicalNoQDE` (`x² + 5 y = 2`) for out-of-range targets. -/
def amReduceQDESigned (ws : List Nat) (t : Int) : QDEInst :=
  if -(ws.sum : Int) ≤ t ∧ t ≤ (ws.sum : Int) then
    let ws' := amPaddedWeights ws t
    let t' := amPaddedTarget ws t
    { alpha := 1
      beta := amModulus ws'
      gamma := amLiftGamma (amHalfBound ws') (amModulus ws') (amResidue ws' t')
      halpha := Nat.one_pos
      hbeta := Nat.mul_pos (amModM_spec ws').2.2.1 (amProdK_pos_and_coprime_M ws').1 }
  else
    amCanonicalNoQDE

/-- **Manders–Adleman (1978) Diophantine Reduction from `SUBSET-SUM` (`amReduceQDE`):**
Composes `SUBSET-SUM → Signed Subset Sum` with `amReduceQDESigned`. -/
def amReduceQDE (inst : SubsetSumInst) : QDEInst :=
  amReduceQDESigned inst.weights (2 * (inst.target : Int) - (inst.weights.sum : Int))

/-- End-to-end Diophantine reduction `3-SAT → SUBSET-SUM → AN8`. -/
def reduce3SATToQDE (φ : Formula3SAT) : QDEInst :=
  amReduceQDE (reduce3SATToSubsetSum φ)

/-- Exact equivalence between bounded QC (`AN1`), positive QDE (`AN8`), and nonnegative QDE on
every Manders–Adleman instance `amReduceSigned ws t` / `amReduceQDESigned ws t`. -/
theorem amReduceQDESigned_equiv (ws : List Nat) (t : Int) :
    (QCYes (amReduceSigned ws t) ↔ QDEYes (amReduceQDESigned ws t)) ∧
    (QDEYes (amReduceQDESigned ws t) ↔ QDEYesNonneg (amReduceQDESigned ws t)) := by
  unfold amReduceSigned amReduceQDESigned
  split_ifs with hrange
  · set ws' := amPaddedWeights ws t
    set t' := amPaddedTarget ws t
    set H := amHalfBound ws'
    set K := amProdK ws'
    set b := amModulus ws'
    set a := amResidue ws' t'
    set A' := amLiftGamma H b a
    have hn : 1 ≤ ws'.length := by simp [ws', amPaddedWeights]
    have hbpos : 0 < b := Nat.mul_pos (amModM_spec ws').2.2.1 (amProdK_pos_and_coprime_M ws').1
    have hlift := amLiftGamma_spec H hbpos a
    have hgap : H ^ 2 + b < (K - H) ^ 2 := am_gap_sq_ineq hn
    have hsmall : 4 * H < K := amHalfBound_small hn
    have hres := amResidue_spec ws' t'
    have hQC_to_pos : QCYes ⟨a, b, H + 1⟩ →
        QDEYes ⟨1, b, A', Nat.one_pos, hbpos⟩ := by
      rintro ⟨x, hx0, hxlt, hsq⟩
      dsimp only at hxlt hsq
      have hx2_lt : x ^ 2 < A' := by
        have h1 : x ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have hmod : x ^ 2 ≡ A' [MOD b] := hsq.trans hlift.2.2.symm
      have hdvd : b ∣ A' - x ^ 2 := by
        have h1 : (A' - x ^ 2) % b = 0 := by
          have : A' = (A' - x ^ 2) + x ^ 2 := (Nat.sub_add_cancel (le_of_lt hx2_lt)).symm
          have hmod' : (A' - x ^ 2) + x ^ 2 ≡ x ^ 2 [MOD b] := by
            rw [← this]; exact hmod.symm
          have hsub0 : (A' - x ^ 2) + x ^ 2 ≡ 0 + x ^ 2 [MOD b] := by
            rw [Nat.zero_add]; exact hmod'
          exact Nat.ModEq.add_right_cancel' (x ^ 2) hsub0
        exact Nat.dvd_of_mod_eq_zero h1
      rcases hdvd with ⟨y, hy⟩
      have hypos : 0 < y := by
        by_contra hy0
        have : y = 0 := by omega
        subst this; simp at hy; omega
      refine ⟨x, y, hx0, hypos, ?_⟩
      change 1 * x ^ 2 + b * y = A'
      omega
    have hnonneg_to_QC : QDEYesNonneg ⟨1, b, A', Nat.one_pos, hbpos⟩ →
        QCYes ⟨a, b, H + 1⟩ := by
      rintro ⟨x, y, heq⟩
      change 1 * x ^ 2 + b * y = A' at heq
      have hsq_A : x ^ 2 ≡ A' [MOD b] := by
        rw [← heq, Nat.one_mul]
        exact (Nat.ModEq.add_left (x ^ 2) (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right b y))).symm
      have hsq_b : x ^ 2 ≡ a [MOD b] := hsq_A.trans hlift.2.2
      have hsq_K : x ^ 2 ≡ H ^ 2 [MOD K] :=
        (hsq_b.of_dvd (dvd_mul_left K (amModM ws'))).trans hres.2.1
      let j0 : Fin ws'.length := ⟨0, hn⟩
      have hq0_dvd_K : amSignMod ws' 0 ∣ K := by
        change amSignMod ws' 0 ∣ amProdK ws'
        rw [← (amCofactor_spec ws' j0).2.1]
        exact dvd_mul_left _ _
      have hxpos : 0 < x := root_pos_of_sq_mod_signMod ws' j0 (hsq_K.of_dvd hq0_dvd_K)
      have hxleH : x ≤ H := by
        by_contra hgt
        have hxgt : H < x := by omega
        obtain ⟨σ, hKdvd⟩ := exists_sign_mod_K_of_sq_mod_K ws' hsq_K
        have hsB := amSignedThetaSum_bounds ws' σ
        have hge : K - H ≤ x := root_ge_K_sub_H_of_gt_H hKdvd hsB.1 hsB.2 hsmall hxgt
        have hsq_ge : (K - H) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hge 2
        omega
      exact ⟨x, hxpos, Nat.lt_succ_of_le hxleH, hsq_b⟩
    refine ⟨⟨hQC_to_pos, fun ⟨x, y, _, _, heq⟩ => hnonneg_to_QC ⟨x, y, heq⟩⟩,
            ⟨fun ⟨x, y, _, _, heq⟩ => ⟨x, y, heq⟩, fun h => hQC_to_pos (hnonneg_to_QC h)⟩⟩
  · refine ⟨⟨fun h => absurd h not_qcYes_amCanonicalNoQC,
             fun ⟨x, y, _, _, heq⟩ => absurd ⟨x, y, heq⟩ not_qdeYesNonneg_amCanonicalNoQDE⟩,
            ⟨fun ⟨x, y, _, _, heq⟩ => ⟨x, y, heq⟩,
             fun h => absurd h not_qdeYesNonneg_amCanonicalNoQDE⟩⟩

/-- **Exact Correctness of `amReduceQDE` (`amReduceQDE_correct`):**
`SubsetSumYes inst.weights inst.target ↔ QDEYes (amReduceQDE inst)` (and equivalently
`QDEYesNonneg (amReduceQDE inst)`). -/
theorem amReduceQDE_correct (inst : SubsetSumInst) :
    (SubsetSumYes inst.weights inst.target ↔ QDEYes (amReduceQDE inst)) ∧
    (QDEYes (amReduceQDE inst) ↔ QDEYesNonneg (amReduceQDE inst)) := by
  have heq := amReduceQDESigned_equiv inst.weights
    (2 * (inst.target : Int) - (inst.weights.sum : Int))
  exact ⟨(amReduce_correct inst).trans heq.1, heq.2⟩

/-- **End-to-End Correctness (`threeSAT_iff_QDE`):**
For every `3-CNF` formula `φ`, `Satisfiable3SAT φ ↔ QDEYes (reduce3SATToQDE φ)`. -/
theorem threeSAT_iff_QDE (φ : Formula3SAT) :
    Satisfiable3SAT φ ↔ QDEYes (reduce3SATToQDE φ) :=
  (reduce3SATToSubsetSum_iff φ).trans (amReduceQDE_correct (reduce3SATToSubsetSum φ)).1

/-- **Quadratic Output Bit-Length Bound for `3-SAT → AN8` (`reduce3SATToQDE_bitLen_le`):**
`qdeProblem.bitLen (reduce3SATToQDE φ) ≤ 304 * (φ.size + 1) ^ 2`. -/
theorem reduce3SATToQDE_bitLen_le (φ : Formula3SAT) :
    qdeProblem.bitLen (reduce3SATToQDE φ) ≤
      (⟨304, 2⟩ : Poly).eval (threeSATProblem.bitLen φ) := by
  have hqc := reduce3SATToQC_bitLen_le φ
  unfold reduce3SATToQDE amReduceQDE amReduceQDESigned
  unfold reduce3SATToQC amReduce amReduceSigned at hqc
  set inst := reduce3SATToSubsetSum φ
  set t0 : Int := 2 * (inst.target : Int) - (inst.weights.sum : Int)
  split_ifs with hrange
  · simp only [hrange, and_self, ↓reduceIte] at hqc
    set ws' := amPaddedWeights inst.weights t0
    set t' := amPaddedTarget inst.weights t0
    set H := amHalfBound ws'
    set b := amModulus ws'
    set a := amResidue ws' t'
    have hn : 1 ≤ ws'.length := by simp [ws', amPaddedWeights]
    have hbpos : 0 < b := Nat.mul_pos (amModM_spec ws').2.2.1 (amProdK_pos_and_coprime_M ws').1
    have hlift := amLiftGamma_spec H hbpos a
    have hH_le_b : H ≤ b := by
      have hH := amHalfBound_small hn
      have hM : 1 ≤ amModM ws' := (amModM_spec ws').2.2.1
      have hKb : amProdK ws' ≤ b := Nat.le_mul_of_pos_left _ hM
      omega
    have hgam_le : amLiftGamma H b a < 2 ^ (2 * Nat.log2 b + 3) := by
      have hb_lt : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
      have hsq_lt : b ^ 2 < 2 ^ (2 * Nat.log2 b + 2) := by
        have h1 : b * b < 2 ^ (Nat.log2 b + 1) * 2 ^ (Nat.log2 b + 1) :=
          Nat.mul_lt_mul'' hb_lt hb_lt
        rw [← pow_two, ← Nat.pow_add] at h1
        have hexp : Nat.log2 b + 1 + (Nat.log2 b + 1) = 2 * Nat.log2 b + 2 := by omega
        rwa [hexp] at h1
      have hH2_le : H ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hH_le_b 2
      have hb_le_b2 : b ≤ b ^ 2 := by nlinarith
      have hpow3 : 2 ^ (2 * Nat.log2 b + 3) = 2 * 2 ^ (2 * Nat.log2 b + 2) := by
        rw [pow_succ, mul_comm]
      omega
    have hlog_gam : Nat.log2 (amLiftGamma H b a) ≤ 2 * Nat.log2 b + 3 :=
      log2_le_of_lt_two_pow hgam_le
    simp only [qdeProblem, qcProblem, Poly.eval, threeSATProblem] at hqc ⊢
    change Nat.log2 1 + Nat.log2 b + Nat.log2 (amLiftGamma H b a) + 1 ≤ 304 * (φ.size + 1) ^ 2
    have hlog1 : Nat.log2 1 = 0 := by decide
    have hS1 : 1 ≤ φ.size := by simp [Formula3SAT.size]
    nlinarith
  · simp only [qdeProblem, amCanonicalNoQDE, Poly.eval, threeSATProblem]
    have hconst : Nat.log2 1 + Nat.log2 5 + Nat.log2 2 + 1 = 4 := by decide
    have hS1 : 1 ≤ (φ.size + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
    nlinarith

/-- **`NP`-Hardness of Quadratic Diophantine Equations (`qde_isNPHard`, Manders–Adleman `[AN8]`):**
In any `CompModel M` in which `reduce3SATToQDE` is polynomial-time computable, `qdeProblem` is
`NP`-hard relative to `threeSATProblem`. -/
theorem qde_isNPHard {M : CompModel} {pT : Poly}
    (hComp : M.Computes reduce3SATToQDE (fun φ => pT.eval (threeSATProblem.bitLen φ))) :
    IsNPHard M threeSATProblem qdeProblem :=
  ⟨{ map := reduce3SATToQDE
     timeBound := pT
     sizeBound := ⟨304, 2⟩
     computes := hComp
     len_le := reduce3SATToQDE_bitLen_le
     iff_yes := threeSAT_iff_QDE }⟩

/-! ## Section 3: Constructive Pseudo-Polynomial Deciders and Non-Strong-`NP`-Hardness -/

/-- Constructive exact pseudo-polynomial decider for bounded Quadratic Congruences (`[AN1]`):
scans `x ∈ {1, ..., c - 1}` checking `x² ≡ a [MOD b]`. -/
def qcDecide (inst : QCInst) : Bool :=
  (List.range inst.c).any fun x => decide (0 < x ∧ x ^ 2 % inst.b = inst.a % inst.b)

/-- Exact loop-iteration step count of `qcDecide`: `inst.c ≤ qcProblem.maxVal inst`. -/
def qcDecideSteps (inst : QCInst) : Nat :=
  inst.c

/-- Exact soundness and completeness of `qcDecide`. -/
theorem qcDecide_iff (inst : QCInst) : qcDecide inst = true ↔ QCYes inst := by
  unfold qcDecide QCYes
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hxmem, hdec⟩
    rw [decide_eq_true_eq] at hdec
    exact ⟨x, hdec.1, List.mem_range.mp hxmem, hdec.2⟩
  · rintro ⟨x, hx0, hxlt, hsq⟩
    exact ⟨x, List.mem_range.mpr hxlt, decide_eq_true ⟨hx0, hsq⟩⟩

/-- Pseudo-polynomial step bound for `qcDecide`: `qcDecideSteps inst ≤ maxVal inst`. -/
theorem qcDecideSteps_le (inst : QCInst) :
    qcDecideSteps inst ≤
      (⟨1, 0, 1⟩ : BivarPoly).eval (qcProblem.bitLen inst) (qcProblem.maxVal inst) := by
  simp only [qcDecideSteps, BivarPoly.eval, qcProblem, pow_zero, pow_one, Nat.mul_one, Nat.one_mul]
  have h1 : inst.c ≤ max inst.b inst.c := Nat.le_max_right _ _
  have h2 : max inst.b inst.c ≤ max inst.a (max inst.b inst.c) := Nat.le_max_right _ _
  omega

/-- Constructive exact pseudo-polynomial decider for `[AN8]` (`α x² + β y = γ`):
scans `x ∈ {1, ..., ⌊√γ⌋}` checking `α x² < γ` and `β ∣ (γ - α x²)`. -/
def qdeDecide (inst : QDEInst) : Bool :=
  (List.range (Nat.sqrt inst.gamma + 1)).any fun x =>
    decide (0 < x ∧ inst.alpha * x ^ 2 < inst.gamma ∧
      (inst.gamma - inst.alpha * x ^ 2) % inst.beta = 0)

/-- Exact loop-iteration step count of `qdeDecide`: `Nat.sqrt γ + 1 ≤ maxVal inst + 1`. -/
def qdeDecideSteps (inst : QDEInst) : Nat :=
  Nat.sqrt inst.gamma + 1

/-- Exact soundness and completeness of `qdeDecide`. -/
theorem qdeDecide_iff (inst : QDEInst) : qdeDecide inst = true ↔ QDEYes inst := by
  unfold qdeDecide QDEYes
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, _, hdec⟩
    rw [decide_eq_true_eq] at hdec
    rcases hdec with ⟨hx0, hlt, hmod⟩
    have hdvd : inst.beta ∣ inst.gamma - inst.alpha * x ^ 2 := Nat.dvd_of_mod_eq_zero hmod
    rcases hdvd with ⟨y, hy⟩
    have hypos : 0 < y := by
      by_contra h0
      have : y = 0 := by omega
      subst this; simp at hy; omega
    exact ⟨x, y, hx0, hypos, by omega⟩
  · rintro ⟨x, y, hx0, hy0, heq⟩
    have hby : 1 ≤ inst.beta * y := Nat.mul_pos inst.hbeta hy0
    have hlt : inst.alpha * x ^ 2 < inst.gamma := by omega
    have hx2_le : x * x ≤ inst.gamma := by
      have h1 : x ^ 2 ≤ inst.alpha * x ^ 2 := Nat.le_mul_of_pos_left _ inst.halpha
      have h2 : x * x = x ^ 2 := (pow_two x).symm
      omega
    have hx_le_sqrt : x ≤ Nat.sqrt inst.gamma := Nat.le_sqrt.mpr hx2_le
    have hsub : inst.gamma - inst.alpha * x ^ 2 = inst.beta * y := by omega
    refine ⟨x, List.mem_range.mpr (Nat.lt_succ_of_le hx_le_sqrt), decide_eq_true ⟨hx0, hlt, ?_⟩⟩
    rw [hsub, Nat.mul_mod_right]

/-- Pseudo-polynomial step bound for `qdeDecide`: `qdeDecideSteps inst ≤ maxVal inst + 1`. -/
theorem qdeDecideSteps_le (inst : QDEInst) :
    qdeDecideSteps inst ≤
      (⟨1, 0, 1⟩ : BivarPoly).eval (qdeProblem.bitLen inst) (qdeProblem.maxVal inst) := by
  simp only [qdeDecideSteps, BivarPoly.eval, qdeProblem, pow_zero, pow_one, Nat.mul_one,
    Nat.one_mul]
  have hsq : Nat.sqrt inst.gamma ≤ inst.gamma := Nat.sqrt_le_self inst.gamma
  have h1 : inst.gamma ≤ max inst.beta inst.gamma := Nat.le_max_right _ _
  have h2 : max inst.beta inst.gamma ≤ max inst.alpha (max inst.beta inst.gamma) :=
    Nat.le_max_right _ _
  omega

/-- **Pseudo-Polynomial Decidability of Bounded QC (`qc_isPseudoPoly`):**
In any `CompModel M` that executes the indicator of `qcDecide` in bivariate polynomial time
`q(bitLen, maxVal)` (plus constant `1`), `qcProblem` is pseudo-polynomial-time decidable. -/
theorem qc_isPseudoPoly {M : CompModel} {q : BivarPoly}
    (hComp : M.Computes (fun inst : QCInst => if qcDecide inst then 1 else 0)
      (fun inst => q.eval (qcProblem.bitLen inst) (qcProblem.maxVal inst)))
    (hConst1 : M.Computes (fun _ : QCInst => (1 : Nat)) (fun _ => 1)) :
    IsPseudoPoly M qcProblem := by
  have hdec := M.decides_ge hComp hConst1
  have hEq : (fun inst : QCInst => (1 : Nat) ≤ if qcDecide inst then 1 else 0) = qcProblem.Yes := by
    funext inst
    apply propext
    dsimp only [qcProblem]
    rw [← qcDecide_iff inst]
    cases qcDecide inst <;> simp
  rw [hEq] at hdec
  refine ⟨q.add ⟨2, 0, 0⟩, M.decides_mono hdec fun inst => ?_⟩
  have hadd := BivarPoly.add_le_eval q ⟨2, 0, 0⟩ (qcProblem.bitLen inst) (qcProblem.maxVal inst)
  have h2 : (⟨2, 0, 0⟩ : BivarPoly).eval (qcProblem.bitLen inst) (qcProblem.maxVal inst) = 2 := by
    simp [BivarPoly.eval]
  omega

/-- **Pseudo-Polynomial Decidability of `[AN8]` (`qde_isPseudoPoly`):**
In any `CompModel M` that executes the indicator of `qdeDecide` in bivariate polynomial time
`q(bitLen, maxVal)` (plus constant `1`), `qdeProblem` is pseudo-polynomial-time decidable. -/
theorem qde_isPseudoPoly {M : CompModel} {q : BivarPoly}
    (hComp : M.Computes (fun inst : QDEInst => if qdeDecide inst then 1 else 0)
      (fun inst => q.eval (qdeProblem.bitLen inst) (qdeProblem.maxVal inst)))
    (hConst1 : M.Computes (fun _ : QDEInst => (1 : Nat)) (fun _ => 1)) :
    IsPseudoPoly M qdeProblem := by
  have hdec := M.decides_ge hComp hConst1
  have hEq : (fun inst : QDEInst => (1 : Nat) ≤ if qdeDecide inst then 1 else 0) = qdeProblem.Yes := by
    funext inst
    apply propext
    dsimp only [qdeProblem]
    rw [← qdeDecide_iff inst]
    cases qdeDecide inst <;> simp
  rw [hEq] at hdec
  refine ⟨q.add ⟨2, 0, 0⟩, M.decides_mono hdec fun inst => ?_⟩
  have hadd := BivarPoly.add_le_eval q ⟨2, 0, 0⟩ (qdeProblem.bitLen inst) (qdeProblem.maxVal inst)
  have h2 : (⟨2, 0, 0⟩ : BivarPoly).eval (qdeProblem.bitLen inst) (qdeProblem.maxVal inst) = 2 := by
    simp [BivarPoly.eval]
  omega

/-- **Non-Strong-`NP`-Hardness of `[AN1]` (`qc_not_stronglyNPHard_unless_PEqNP`):**
Since bounded Quadratic Congruences are pseudo-polynomial-time decidable, strong `NP`-hardness of
`qcProblem` would collapse `P = NP` (`PEqNP M`). -/
theorem qc_not_stronglyNPHard_unless_PEqNP {M : CompModel}
    (hPseudo : IsPseudoPoly M qcProblem)
    (hStrong : IsStronglyNPHard M threeSATProblem qcProblem) :
    PEqNP M :=
  gj78_strong_np_no_pseudopoly hStrong hPseudo

/-- **Non-Strong-`NP`-Hardness of `[AN8]` (`qde_not_stronglyNPHard_unless_PEqNP`):**
Since Quadratic Diophantine Equations `α x² + β y = γ` are pseudo-polynomial-time decidable,
strong `NP`-hardness of `qdeProblem` would collapse `P = NP` (`PEqNP M`). -/
theorem qde_not_stronglyNPHard_unless_PEqNP {M : CompModel}
    (hPseudo : IsPseudoPoly M qdeProblem)
    (hStrong : IsStronglyNPHard M threeSATProblem qdeProblem) :
    PEqNP M :=
  gj78_strong_np_no_pseudopoly hStrong hPseudo

/-! ## Section 4: Sharpness Ablation Witnesses and Multiplicative RSR Death -/

/-- `SSS([1], 0)` is a NO-instance (`±1 ≠ 0`). -/
theorem not_signedSumYes_singleton_one_zero : ¬ SignedSumYes [1] 0 := by
  rintro ⟨σ, hσ⟩
  change (∑ j : Fin 1, signInt (σ j) * (([1] : List Nat)[j.1] : Int)) = 0 at hσ
  rw [Fin.sum_univ_one] at hσ
  rcases Bool.eq_false_or_eq_true (σ 0) with h | h <;> simp [h, signInt] at hσ

/-- `SSS([1, 2], 0)` is a NO-instance (`±1 ± 2 ∈ {-3, -1, 1, 3}`). -/
theorem not_signedSumYes_one_two_zero : ¬ SignedSumYes [1, 2] 0 := by
  rintro ⟨σ, hσ⟩
  change (∑ j : Fin 2, signInt (σ j) * (([1, 2] : List Nat)[j.1] : Int)) = 0 at hσ
  rw [Fin.sum_univ_two] at hσ
  rcases Bool.eq_false_or_eq_true (σ 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (σ 1) with h1 | h1 <;>
    simp [h0, h1, signInt] at hσ

/-- **Ablation Witness 1 — Large Multipliers Break Soundness
(`ablation_large_multiplier_spurious_root`, choice-free):**
For NO-instance `SSS([1], 0)` (padded to `[1, 2]`, `t' = 2`, `M = 3² = 9`, `q₁ = 5⁴ = 625`,
`q₂ = 7³ = 343`, `K = 214375`, `b = 5⁴ · 7³ · 3² = 1929375`), keeping `q_j > 8 n' M = 144` and
every CRT congruence (`θ₁ = 343 · 3556 ≡ 1 [MOD 9]`, `θ₂ = 625 · 1634 ≡ 2 [MOD 9]`, `5 ∤ 3556`,
`7 ∤ 1634`, `H = θ₁ + θ₂ = 2240958`, `a = 1889014 ≡ H² [MOD K]`, `a ≡ 2² [MOD 9]`) while dropping
the smallness bound `c_j < 2 M` (so `4 H > K`) creates the spurious root `x = 1302167` inside
`(0, 2240958)` (and hence inside `(0, 2240959)`). -/
theorem ablation_large_multiplier_spurious_root :
    ¬ SignedSumYes [1] 0 ∧
    (5 ^ 4 * 7 ^ 3 * 3 ^ 2 = 1929375 ∧
      8 * 2 * 9 < 625 ∧ 8 * 2 * 9 < 343 ∧
      343 * 3556 ≡ 1 [MOD 9] ∧ 625 * 1634 ≡ 2 [MOD 9] ∧
      ¬ (5 ∣ 3556) ∧ ¬ (7 ∣ 1634) ∧
      343 * 3556 + 625 * 1634 = 2240958 ∧
      214375 < 4 * 2240958 ∧
      1889014 ≡ 2240958 ^ 2 [MOD 214375] ∧
      1889014 ≡ 2 ^ 2 [MOD 9]) ∧
    QCYes ⟨1889014, 1929375, 2240958⟩ ∧
    QCYes ⟨1889014, 1929375, 2240959⟩ :=
  ⟨not_signedSumYes_singleton_one_zero,
   by decide,
   ⟨1302167, by decide, by decide, by decide⟩,
   ⟨1302167, by decide, by decide, by decide⟩⟩

/-- **Ablation Witness 2 — Small Sign Moduli Break Soundness Even with `c_j < 2 M`
(`ablation_small_modulus_spurious_root`, choice-free):**
For NO-instance `SSS([1, 2], 0)` (padded to `[1, 2, 4]`, `t' = 4`, `M = 3³ = 27`), keeping small
multipliers `c = [47, 2, 14]` (`< 2 M = 54`) and every CRT congruence while dropping
`q_j > 8 n' M = 648` (using `q = [5, 7, 11]`, `K = 385`, `b = 10395`, `H = 4219`, `4 H > K`,
`a = 4876`) creates the spurious root `x = 401` inside `(0, 4220)`. -/
theorem ablation_small_modulus_spurious_root :
    ¬ SignedSumYes [1, 2] 0 ∧
    (5 * 7 * 11 * 27 = 10395 ∧
      47 < 2 * 27 ∧ 2 < 2 * 27 ∧ 14 < 2 * 27 ∧
      77 * 47 ≡ 1 [MOD 27] ∧ 55 * 2 ≡ 2 [MOD 27] ∧ 35 * 14 ≡ 4 [MOD 27] ∧
      77 * 47 + 55 * 2 + 35 * 14 = 4219 ∧
      385 < 4 * 4219 ∧
      4876 ≡ 4219 ^ 2 [MOD 385] ∧
      4876 ≡ 4 ^ 2 [MOD 27]) ∧
    QCYes ⟨4876, 10395, 4220⟩ :=
  ⟨not_signedSumYes_one_two_zero,
   by decide,
   ⟨401, by decide, by decide, by decide⟩⟩

/-- **Unbounded Multiplicative Random Self-Reducibility (`unbounded_qc_mul_sq_rsr_iff`):**
For any modulus `b > 0` and any unit `r` coprime to `b`, the multiplicative rerandomization
`a ↦ a · r² (mod b)` preserves unbounded quadratic-congruence solvability exactly. -/
theorem unbounded_qc_mul_sq_rsr_iff {a b r : Nat} (hb : 0 < b) (hcop : Nat.Coprime r b) :
    QCUnboundedYes a b ↔ QCUnboundedYes (a * r ^ 2 % b) b := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x * r, ?_⟩
    have h1 : (x * r) ^ 2 = x ^ 2 * r ^ 2 := by ring
    rw [h1]
    exact (Nat.ModEq.mul_right (r ^ 2) hx).trans (Nat.mod_modEq _ b).symm
  · rintro ⟨y, hy⟩
    have hinv := (modInv_spec hcop hb).2
    refine ⟨y * modInv r b, ?_⟩
    have h1 : (y * modInv r b) ^ 2 = y ^ 2 * (modInv r b) ^ 2 := by ring
    rw [h1]
    have h2 : y ^ 2 ≡ a * r ^ 2 [MOD b] := hy.trans (Nat.mod_modEq _ b)
    have h3 : y ^ 2 * (modInv r b) ^ 2 ≡ a * (r * modInv r b) ^ 2 [MOD b] := by
      have hmul := Nat.ModEq.mul_right ((modInv r b) ^ 2) h2
      have hring : a * r ^ 2 * (modInv r b) ^ 2 = a * (r * modInv r b) ^ 2 := by ring
      rwa [hring] at hmul
    have h4 : a * (r * modInv r b) ^ 2 ≡ a * 1 ^ 2 [MOD b] :=
      Nat.ModEq.mul_left a (Nat.ModEq.pow 2 hinv)
    simpa using h3.trans h4

/-- In `(ZMod b)ˣ`, multiplication by random unit squares `r²` acts transitively on unit squares:
any two unit quadratic residues `u₁², u₂²` are linked by `r = u₂ · u₁⁻¹`. -/
theorem unbounded_qc_unit_rsr_transitive {b : Nat} (u₁ u₂ : (ZMod b)ˣ) :
    ∃ r : (ZMod b)ˣ, (u₁ : ZMod b) ^ 2 * (r : ZMod b) ^ 2 = (u₂ : ZMod b) ^ 2 := by
  refine ⟨u₂ * u₁⁻¹, ?_⟩
  push_cast
  have h1 : (u₁ : ZMod b) * (u₁⁻¹ : (ZMod b)ˣ) = 1 := Units.mul_inv u₁
  calc (u₁ : ZMod b) ^ 2 * ((u₂ : ZMod b) * (u₁⁻¹ : (ZMod b)ˣ)) ^ 2
      = ((u₁ : ZMod b) * (u₁⁻¹ : (ZMod b)ˣ)) ^ 2 * (u₂ : ZMod b) ^ 2 := by ring
    _ = (u₂ : ZMod b) ^ 2 := by rw [h1, one_pow, one_mul]

/-- List of all canonical representatives `r < b` coprime to `b`. -/
def unitsModList (b : Nat) : List Nat :=
  (List.range b).filter fun r => Nat.gcd r b == 1

/-- **Death of Multiplicative RSR on `amReduceSigned [] 0 = (1, 75, 2)` (`rsr_death_am75_witness`,
choice-free):**
Across all `φ(75) = 40` units `r < 75` coprime to `75`:
1. Unbounded `(1 · r² mod 75, 75)` stays YES on **40 / 40** units;
2. Bounded `(1 · r² mod 75, 75, 2)` stays YES on only **4 / 40** units;
3. At `r = 2`, `(1, 75, 2)` is YES and unbounded `(4, 75)` is YES, yet bounded `(4, 75, 2)` is NO. -/
theorem rsr_death_am75_witness :
    (unitsModList 75).length = 40 ∧
    (∀ r ∈ unitsModList 75, QCUnboundedYes (1 * r ^ 2 % 75) 75) ∧
    ((unitsModList 75).filter fun r => qcDecide ⟨1 * r ^ 2 % 75, 75, 2⟩).length = 4 ∧
    (Nat.Coprime 2 75 ∧ QCYes ⟨1, 75, 2⟩ ∧ QCUnboundedYes (1 * 2 ^ 2 % 75) 75 ∧
      ¬ QCYes ⟨1 * 2 ^ 2 % 75, 75, 2⟩) := by
  refine ⟨by decide, ?_, by decide, ⟨by decide, ⟨1, by decide, by decide, by decide⟩,
    ⟨2, by decide⟩, ?_⟩⟩
  · intro r _
    exact ⟨r, by simpa [Nat.one_mul] using (Nat.mod_modEq (r ^ 2) 75).symm⟩
  · rintro ⟨x, hx0, hxlt, hsq⟩
    dsimp only at hxlt hsq
    have hx1 : x = 1 := by omega
    subst hx1
    revert hsq; decide

/-- **Death of Multiplicative RSR on Nontrivial Manders–Adleman YES-Instance
`amReduceSigned [1] 1 = (1060774, 1929375, 2219)` (`rsr_death_am_nontrivial_witness`):**
The original instance is YES (unique root `x = 2218`), `r = 2` is a unit modulo `1929375`, and
unbounded `(1060774 · 4 mod 1929375, 1929375)` stays YES (root `4436`), yet bounded
`(1060774 · 4 mod 1929375, 1929375, 2219)` is **NO**! -/
theorem rsr_death_am_nontrivial_witness :
    Nat.Coprime 2 1929375 ∧
    QCYes ⟨1060774, 1929375, 2219⟩ ∧
    QCUnboundedYes (1060774 * 2 ^ 2 % 1929375) 1929375 ∧
    ¬ QCYes ⟨1060774 * 2 ^ 2 % 1929375, 1929375, 2219⟩ := by
  refine ⟨by decide, ⟨2218, by decide, by decide, by decide⟩, ⟨4436, by decide⟩, ?_⟩
  -- Any root `0 < y < 2219` satisfies `y² ≡ (2 H)² [MOD K]` where `K = 214375`, `H = 2218`,
  -- `θ₀ = 343`, `θ₁ = 1875`. Multiplying `y` by `2⁻¹ ≡ 107188 [MOD 214375]` reduces to
  -- `x = (107188 * y) % 214375` with `x² ≡ H² [MOD K]`, so `y ≡ 2 * amSignedThetaSum [1, 3] σ [MOD K]`.
  -- Since `4 * (2 * H) = 17744 < 214375 = K`, `signed_lift_unique` forces `y = 2 * (±343 ± 1875)`,
  -- none of which lies in `(0, 2219)`!
  rintro ⟨y, hy0, hylt, hsq⟩
  dsimp only at hylt hsq
  have hModEq : amModulus [1, 3] = 1929375 := by decide
  have hKEq : amProdK [1, 3] = 214375 := by decide
  have hHEq : amHalfBound [1, 3] = 2218 := by decide
  have hResEq : amResidue [1, 3] 4 = 1060774 := by decide
  have hres := amResidue_spec [1, 3] 4
  have hsq_b : y ^ 2 ≡ 1060774 * 4 [MOD 1929375] :=
    hsq.trans (Nat.mod_modEq _ 1929375)
  have hsq_K : y ^ 2 ≡ amHalfBound [1, 3] ^ 2 * 4 [MOD amProdK [1, 3]] := by
    have h1 : y ^ 2 ≡ 1060774 * 4 [MOD amProdK [1, 3]] := by
      have hdvd : amProdK [1, 3] ∣ 1929375 := by rw [← hModEq]; exact dvd_mul_left _ _
      exact hsq_b.of_dvd hdvd
    have h2 : 1060774 ≡ amHalfBound [1, 3] ^ 2 [MOD amProdK [1, 3]] := by
      rw [← hResEq]; exact hres.2.1
    exact h1.trans (Nat.ModEq.mul_right 4 h2)
  -- Scale by `u = 107188` (`2 * 107188 ≡ 1 [MOD 214375]`).
  have hu2 : 2 * 107188 ≡ 1 [MOD amProdK [1, 3]] := by rw [hKEq]; decide
  have hx_sq : (107188 * y) ^ 2 ≡ amHalfBound [1, 3] ^ 2 [MOD amProdK [1, 3]] := by
    have h1 : (107188 * y) ^ 2 = 107188 ^ 2 * y ^ 2 := by ring
    rw [h1]
    have h2 : 107188 ^ 2 * y ^ 2 ≡ 107188 ^ 2 * (amHalfBound [1, 3] ^ 2 * 4) [MOD amProdK [1, 3]] :=
      Nat.ModEq.mul_left _ hsq_K
    have h3 : 107188 ^ 2 * (amHalfBound [1, 3] ^ 2 * 4) =
        amHalfBound [1, 3] ^ 2 * (2 * 107188) ^ 2 := by ring
    rw [h3] at h2
    have h4 : amHalfBound [1, 3] ^ 2 * (2 * 107188) ^ 2 ≡ amHalfBound [1, 3] ^ 2 * 1 ^ 2 [MOD amProdK [1, 3]] :=
      Nat.ModEq.mul_left _ (Nat.ModEq.pow 2 hu2)
    simpa using h2.trans h4
  obtain ⟨σ, hKdvd⟩ := exists_sign_mod_K_of_sq_mod_K [1, 3] hx_sq
  have hy_dvd : (amProdK [1, 3] : Int) ∣ (y : Int) - 2 * amSignedThetaSum [1, 3] σ := by
    have hmul : (amProdK [1, 3] : Int) ∣ 2 * (((107188 * y : Nat) : Int) - amSignedThetaSum [1, 3] σ) :=
      dvd_mul_of_dvd_right hKdvd 2
    have h2u : (amProdK [1, 3] : Int) ∣ ((2 * 107188 : Nat) : Int) - 1 := by
      have := Int.natCast_modEq_iff.mpr hu2
      rw [Int.modEq_iff_dvd] at this
      simpa [sub_eq_add_neg] using this.neg_right
    have hy2u : (amProdK [1, 3] : Int) ∣ (((2 * 107188 : Nat) : Int) - 1) * (y : Int) :=
      dvd_mul_of_dvd_left h2u (y : Int)
    have hsub := dvd_sub hmul hy2u
    have hring :
        2 * (((107188 * y : Nat) : Int) - amSignedThetaSum [1, 3] σ) -
          (((2 * 107188 : Nat) : Int) - 1) * (y : Int) =
        (y : Int) - 2 * amSignedThetaSum [1, 3] σ := by
      push_cast; ring
    rwa [hring] at hsub
  have hsB := amSignedThetaSum_bounds [1, 3] σ
  have hsmall2 : 4 * (2 * amHalfBound [1, 3]) < amProdK [1, 3] := by rw [hHEq, hKEq]; decide
  have hyEq : (y : Int) = 2 * amSignedThetaSum [1, 3] σ :=
    signed_lift_unique hy_dvd (Int.natCast_nonneg y) (by omega)
      (by push_cast; linarith) (by push_cast; linarith) hsmall2
  have hth0 : amTheta [1, 3] 0 = 343 := by decide
  have hth1 : amTheta [1, 3] 1 = 1875 := by decide
  have hsum_explicit : amSignedThetaSum [1, 3] σ =
      signInt (σ ⟨0, by decide⟩) * 343 + signInt (σ ⟨1, by decide⟩) * 1875 := by
    change (∑ j : Fin 2, signInt (σ j) * (amTheta [1, 3] j.1 : Int)) = _
    rw [Fin.sum_univ_two]
    change signInt (σ ⟨0, by decide⟩) * (amTheta [1, 3] 0 : Int) +
      signInt (σ ⟨1, by decide⟩) * (amTheta [1, 3] 1 : Int) = _
    rw [hth0, hth1]
    rfl
  rw [hsum_explicit] at hyEq
  cases h0 : σ ⟨0, by decide⟩ <;> cases h1 : σ ⟨1, by decide⟩ <;>
    simp only [h0, h1, signInt, Bool.false_eq_true, ↓reduceIte] at hyEq <;> omega

end PNP.AdlemanManders78QuadDiophantineTheorem
