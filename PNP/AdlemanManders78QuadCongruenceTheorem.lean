/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SignedSubsetSumCRTCore
import PNP.GJ78StrongNPAndFPTASBarrierTheorem
import PNP.GJ78ThreePartitionReductionCore
import PNP.QuadraticResiduesAndCipollaCore
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Manders–Adleman (1978) Bounded Quadratic Congruence `NP`-Hardness (`AN1` & `AN1`-Factored)

This module proves the Manders–Adleman (1978) polynomial-time Karp reduction from `3-SAT` and
`SUBSET-SUM` / Signed Subset Sum to bounded Quadratic Congruences (`x² ≡ a [MOD b]`, `0 < x < c`,
Garey–Johnson `[AN1]`) and its factored-modulus variant (`[AN1]`-Factored), where the complete
odd prime-power factorization of `b` and both square roots modulo every prime power are emitted
alongside the instance.

## Contents

1. **Bounded Quadratic Congruences (`QCInst`, `QCYes`, `qcProblem`, `FactoredQCInst`):**
   - Uses the positive strict-bound convention `0 < x ∧ x < c ∧ x ^ 2 ≡ a [MOD b]` matching
     `facebookresearch/atlas-lean` (`c = H + 1`, necessary because roots can attain `x = H` and
     never attain `x = 0`).
   - Packages `FactoredQCInst` with `JerabekModSqrtToFactoringReduction.OddFactorization` and
     explicit local square roots, proving that `QuadraticResiduesAndCipollaCore.crtAssemble`
     always constructs an unbounded square root modulo `b` (even on NO-instances).
2. **Manders–Adleman Explicit Small-Multiplier CRT Reduction (`amReduceSigned`, `amReduce`,
   `amReduceFactored`):**
   - Proves exact soundness and completeness (`amReduceSigned_correct`, `amReduce_correct`,
     `amReduceFactored_correct`).
3. **Polynomial Bit-Length Bound & `NP`-Hardness (`amReduce_bitLen_le`, `threeSAT_iff_QC`,
   `qc_isNPHard`, `factoredQC_isNPHard`):**
   - Proves quadratic binary bit-length `qcProblem.bitLen (reduce3SATToQC φ) ≤ 100 * (φ.size + 1)²`
     and `IsNPHard M threeSATProblem qcProblem` / `factoredQCProblem`.
4. **Choice-Free Kernel Witnesses (`decide`):**
   - Exact traces on `SSS([], 0)` (`(1, 75, 2)`), `SSS([1], 0)` (`(665149, 1929375, 3469)`), and
     `SSS([1], 1)` (`(1060774, 1929375, 2219)`), plus sharpness of the strict bound `c = H + 1`
     versus `c = H` (roots attain `x = H` on both `SSS([], 0)` and `SSS([1], 1)`).

## References

- Kenneth L. Manders and Leonard Adleman, *NP-Complete decision problems for binary quadratics*,
  J. Comput. Syst. Sci. 16(2):168–184, 1978, `doi:10.1016/0022-0000(78)90044-2`.
- Kenneth Manders and Leonard Adleman, *NP-complete decision problems for quadratic polynomials*,
  STOC 1976, pp. 23–29, `doi:10.1145/800113.803627`.
- M. R. Garey and D. S. Johnson, *``Strong'' NP-Completeness Results: Motivation, Examples, and
  Implications*, J. ACM 25(3):499–508, 1978, `doi:10.1145/322077.322090`.
-/

namespace PNP.AdlemanManders78QuadCongruenceTheorem

open PNP.SignedSubsetSumCRTCore
open PNP.GJ78StrongNP
open PNP.JerabekModSqrtToFactoringReduction
open PNP.QuadraticResiduesAndCipollaCore

/-! ## Section 1: Bounded Quadratic Congruences (`AN1`) and Factored Variant (`AN1`-Factored) -/

/-- Concrete instance of bounded Quadratic Congruences (`[AN1]`): triple `(a, b, c)` asking whether
there exists `x : Nat` with `0 < x < c` and `x² ≡ a [MOD b]`. -/
structure QCInst where
  -- Target quadratic residue `a`.
  a : Nat
  -- Congruence modulus `b`.
  b : Nat
  -- Strict positive upper bound `c` (`0 < x < c`).
  c : Nat
  deriving DecidableEq, Repr

/-- Decision predicate for bounded Quadratic Congruences (`0 < x < c ∧ x² ≡ a [MOD b]`). -/
def QCYes (inst : QCInst) : Prop :=
  ∃ x : Nat, 0 < x ∧ x < inst.c ∧ x ^ 2 ≡ inst.a [MOD inst.b]

/-- Unbounded Quadratic Congruence solvability predicate (`∃ x, x² ≡ a [MOD b]`). -/
def QCUnboundedYes (a b : Nat) : Prop :=
  ∃ x : Nat, x ^ 2 ≡ a [MOD b]

/-- Binary-encoded `NumberProblem` packaging for bounded Quadratic Congruences (`[AN1]`). -/
def qcProblem : NumberProblem QCInst where
  Yes := QCYes
  bitLen inst := Nat.log2 inst.a + Nat.log2 inst.b + Nat.log2 inst.c + 1
  maxVal inst := max inst.a (max inst.b inst.c)

/-- Factored bounded Quadratic Congruence instance (`[AN1]`-Factored): a `QCInst` bundled with a
verified odd prime-power factorization `fac : OddFactorization inst.b` and an explicit unit square
root `localRoot i` modulo each prime power `p_i ^ e_i` (yielding both roots `±localRoot i`). -/
structure FactoredQCInst where
  -- Underlying bounded Quadratic Congruence instance `(a, b, c)`.
  inst : QCInst
  -- Verified odd prime-power factorization of `inst.b`.
  fac : OddFactorization inst.b
  -- Explicit local square root `< p_i ^ e_i` for each prime power factor.
  localRoot : Fin fac.len → Nat
  -- Strict remainder bound `localRoot i < p_i ^ e_i`.
  localRoot_lt : ∀ i, localRoot i < fac.prime i ^ fac.exp i
  -- Local congruence `(localRoot i)² ≡ a [MOD p_i ^ e_i]`.
  localRoot_sq : ∀ i, (localRoot i) ^ 2 ≡ inst.a [MOD fac.prime i ^ fac.exp i]
  -- Unit condition `p_i ∤ localRoot i` (ensuring `±localRoot i` are two distinct roots).
  localRoot_ndvd : ∀ i, ¬ fac.prime i ∣ localRoot i

/-- Binary-encoded `NumberProblem` packaging for `[AN1]`-Factored. -/
def factoredQCProblem : NumberProblem FactoredQCInst where
  Yes f := QCYes f.inst
  bitLen f := qcProblem.bitLen f.inst
  maxVal f := qcProblem.maxVal f.inst

/-- Every prime-power factor of a `FactoredQCInst` carries two distinct explicit local square
roots `r` and `q - r` modulo `q = p_i ^ e_i`. -/
theorem factoredQC_two_local_roots (f : FactoredQCInst) (i : Fin f.fac.len) :
    let q := f.fac.prime i ^ f.fac.exp i
    let r := f.localRoot i
    0 < r ∧ r < q ∧ 0 < q - r ∧ q - r < q ∧ r ≠ q - r ∧
    r ^ 2 ≡ f.inst.a [MOD q] ∧ (q - r) ^ 2 ≡ f.inst.a [MOD q] := by
  set p := f.fac.prime i
  set e := f.fac.exp i
  set q := p ^ e
  set r := f.localRoot i
  have hp := f.fac.prime_spec i
  have he := f.fac.exp_pos i
  have hlt : r < q := f.localRoot_lt i
  have hsq : r ^ 2 ≡ f.inst.a [MOD q] := f.localRoot_sq i
  have hnd : ¬ p ∣ r := f.localRoot_ndvd i
  have hrpos : 0 < r := by
    by_contra h0
    have : r = 0 := by omega
    exact hnd (this ▸ dvd_zero p)
  have hneg_sq : (q - r) ^ 2 ≡ f.inst.a [MOD q] := by
    have hq_sq : (q - r) ^ 2 ≡ r ^ 2 [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have hcast : ((q - r : Nat) : ZMod q) = -(r : ZMod q) := by
        rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub]
      push_cast
      rw [hcast, neg_sq]
    exact hq_sq.trans hsq
  have hne : r ≠ q - r := by
    intro heq
    have h2r : 2 * r = q := by omega
    have hpq : p ∣ q := dvd_pow_self p (by omega)
    have hp2r : p ∣ 2 * r := h2r ▸ hpq
    rcases hp.1.dvd_mul.mp hp2r with hp2 | hpr
    · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
      have hge := hp.1.two_le
      exact hp.2 (by omega)
    · exact hnd hpr
  exact ⟨hrpos, hlt, by omega, by omega, hne, hsq, hneg_sq⟩

/-- Every `FactoredQCInst` admits an explicit unbounded square root modulo `f.inst.b`, assembled
directly from its local roots via `QuadraticResiduesAndCipollaCore.crtAssemble`. -/
theorem factoredQC_has_unbounded_sqrt (f : FactoredQCInst) :
    let pairs := (List.finRange f.fac.len).map fun i =>
      (f.fac.prime i ^ f.fac.exp i, f.localRoot i)
    (crtAssemble pairs) ^ 2 ≡ f.inst.a [MOD f.inst.b] ∧
    QCUnboundedYes f.inst.a f.inst.b := by
  let pairs := (List.finRange f.fac.len).map fun i =>
    (f.fac.prime i ^ f.fac.exp i, f.localRoot i)
  have hmodProd : crtModProd pairs = f.inst.b := by
    unfold crtModProd
    have hmap : pairs.map Prod.fst =
        (List.finRange f.fac.len).map fun i => f.fac.prime i ^ f.fac.exp i := by
      simp [pairs, List.map_map, Function.comp_def]
    rw [hmap, f.fac.prod_eq]
  have hpw : PairwiseCoprimeMods pairs := by
    unfold PairwiseCoprimeMods
    have hmap : pairs.map Prod.fst =
        (List.finRange f.fac.len).map fun i => f.fac.prime i ^ f.fac.exp i := by
      simp [pairs, List.map_map, Function.comp_def]
    rw [hmap, List.pairwise_map]
    refine (List.nodup_finRange f.fac.len).imp ?_
    intro i j hne
    have hpne : f.fac.prime i ≠ f.fac.prime j := fun h => hne (f.fac.prime_inj h)
    exact ((Nat.coprime_primes (f.fac.prime_spec i).1 (f.fac.prime_spec j).1).mpr hpne).pow _ _
  have hroots : ∀ p ∈ pairs, p.2 ^ 2 ≡ f.inst.a [MOD p.1] := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact f.localRoot_sq i
  have hcrt := (crt_sqrt_from_factorization pairs hpw hroots).1
  rw [hmodProd] at hcrt
  exact ⟨hcrt, crtAssemble pairs, hcrt⟩

/-! ## Section 2: Manders–Adleman Explicit Small-Multiplier CRT Reduction -/

/-- Canonical NO-instance `(a = 4, b = 5, c = 2)` for out-of-range targets: `4` is a unit square
modulo `5` (roots `2` and `3`), yet no `x` with `0 < x < 2` satisfies `x² ≡ 4 [MOD 5]`. -/
def amCanonicalNoQC : QCInst :=
  ⟨4, 5, 2⟩

/-- `amCanonicalNoQC` is a NO-instance of bounded Quadratic Congruences. -/
theorem not_qcYes_amCanonicalNoQC : ¬ QCYes amCanonicalNoQC := by
  rintro ⟨x, hx0, hx2, hsq⟩
  dsimp only [amCanonicalNoQC] at hx2 hsq
  have hx1 : x = 1 := by omega
  subst hx1
  revert hsq; decide

/-- **Manders–Adleman (1978) Reduction from Signed Subset Sum (`amReduceSigned`):**
For `-ws.sum ≤ t ≤ ws.sum`, pads `(ws, t)` to `(ws', t')` and emits
`(a, b, c) = (amResidue ws' t', amModulus ws', amHalfBound ws' + 1)` with strict positive bound
`c = H + 1`; for out-of-range `t`, emits `amCanonicalNoQC`. -/
def amReduceSigned (ws : List Nat) (t : Int) : QCInst :=
  if -(ws.sum : Int) ≤ t ∧ t ≤ (ws.sum : Int) then
    let ws' := amPaddedWeights ws t
    let t' := amPaddedTarget ws t
    ⟨amResidue ws' t', amModulus ws', amHalfBound ws' + 1⟩
  else
    amCanonicalNoQC

/-- **Manders–Adleman (1978) Reduction from `SUBSET-SUM` (`amReduce`):**
Composes `SUBSET-SUM → Signed Subset Sum` (`t = 2 * target - ws.sum`) with `amReduceSigned`. -/
def amReduce (inst : SubsetSumInst) : QCInst :=
  amReduceSigned inst.weights (2 * (inst.target : Int) - (inst.weights.sum : Int))

/-- Residue congruences for `amResidue ws' t'` modulo `K = amProdK ws'` and `M = amModM ws'`. -/
theorem amResidue_spec (ws' : List Nat) (t' : Nat) :
    amResidue ws' t' < amModulus ws' ∧
    amResidue ws' t' ≡ amHalfBound ws' ^ 2 [MOD amProdK ws'] ∧
    amResidue ws' t' ≡ t' ^ 2 [MOD amModM ws'] := by
  have hK := amProdK_pos_and_coprime_M ws'
  have hM := (amModM_spec ws').2.2.1
  have hcrt := crtPair_spec (r₁ := amHalfBound ws' ^ 2) (r₂ := t' ^ 2) hK.2 hK.1 hM
  refine ⟨?_, hcrt.2.1, hcrt.2.2⟩
  unfold amModulus amResidue
  rw [Nat.mul_comm]
  exact hcrt.1

/-- Core correctness on any valid padded instance `(ws', t')`:
`(∃ σ, signedSum ws' σ = ±t') ↔ QCYes ⟨amResidue ws' t', amModulus ws', amHalfBound ws' + 1⟩`. -/
theorem amCore_correct {ws' : List Nat} {t' : Nat}
    (hn : 1 ≤ ws'.length) (ht'pos : 1 ≤ t') (ht'le : t' ≤ ws'.sum) (hcop3 : Nat.Coprime t' 3) :
    (∃ σ : Fin ws'.length → Bool,
        signedSum ws' σ = (t' : Int) ∨ signedSum ws' σ = -(t' : Int)) ↔
    QCYes ⟨amResidue ws' t', amModulus ws', amHalfBound ws' + 1⟩ := by
  set M := amModM ws'
  set K := amProdK ws'
  set H := amHalfBound ws'
  set b := amModulus ws'
  set a := amResidue ws' t'
  have hMspec := amModM_spec ws'
  have hKspec := amProdK_pos_and_coprime_M ws'
  have hHsmall : 4 * H < K := amHalfBound_small hn
  have hres := amResidue_spec ws' t'
  constructor
  · -- Completeness: signed witness `σ` yields `s = ∑ σ_j θ_j` with `0 < |s| ≤ H` and `s² ≡ a [MOD b]`.
    rintro ⟨σ, hσ⟩
    set s : Int := amSignedThetaSum ws' σ
    have hsB := amSignedThetaSum_bounds ws' σ
    set x : Nat := s.natAbs
    have hx_le : x ≤ H := by
      have habs : (x : Int) = |s| := Int.natCast_natAbs s
      have h1 : |s| ≤ (H : Int) := abs_le.mpr hsB
      omega
    -- Show `s ≠ 0` using the first sign modulus `q_0` (since `q_0 ∤ θ_0`).
    have hs_ne : s ≠ 0 := by
      intro hs0
      let j0 : Fin ws'.length := ⟨0, hn⟩
      have hcongr : (s : ZMod (amSignMod ws' j0.1)) =
          (signInt (σ j0) : ZMod (amSignMod ws' j0.1)) *
            (amTheta ws' j0.1 : ZMod (amSignMod ws' j0.1)) :=
        (amSignedThetaSum_congr ws' σ).1 j0
      rw [hs0, Int.cast_zero] at hcongr
      have hth0 : (amTheta ws' j0.1 : ZMod (amSignMod ws' j0.1)) = 0 := by
        cases h : σ j0
        · simp [h, signInt] at hcongr; exact hcongr
        · simp [h, signInt] at hcongr; exact hcongr.symm
      have hdvd : amSignMod ws' j0.1 ∣ amTheta ws' j0.1 :=
        (ZMod.natCast_eq_zero_iff _ _).mp hth0
      have hp_dvd : amSignPrime j0.1 ∣ amSignMod ws' j0.1 :=
        dvd_pow_self _ (by have := (amSignMod_spec ws' j0.1).1; omega)
      exact (amTheta_and_H_mod_signMod ws' j0).1 (dvd_trans hp_dvd hdvd)
    have hx_pos : 0 < x := Int.natAbs_pos.mpr hs_ne
    -- Show `x² ≡ H² [MOD K]` via every prime-power sign modulus `q_j`.
    have hsq_K : x ^ 2 ≡ H ^ 2 [MOD K] := by
      have hdvd_int : (K : Int) ∣ ((x : Int) ^ 2 - (H : Int) ^ 2) := by
        refine amProdK_dvd_int_of_forall_signMod_dvd ws' fun j => ?_
        have hcongr := (amSignedThetaSum_congr ws' σ).1 j
        have hHmod := (amTheta_and_H_mod_signMod ws' j).2.2.1
        have hHcast : (H : ZMod (amSignMod ws' j.1)) =
            (amTheta ws' j.1 : ZMod (amSignMod ws' j.1)) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr hHmod
        have hx2 : (x : Int) ^ 2 = s ^ 2 := by
          rw [← Int.natAbs_sq s]
        have hz : ((((x : Int) ^ 2 - (H : Int) ^ 2 : Int)) : ZMod (amSignMod ws' j.1)) = 0 := by
          rw [hx2]
          push_cast
          rw [hcongr, hHcast, mul_pow]
          have hsign2 : (signInt (σ j) : ZMod (amSignMod ws' j.1)) ^ 2 = 1 := by
            cases σ j <;> simp [signInt]
          rw [hsign2, one_mul, sub_self]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      have hmodZ : ((x ^ 2 : Nat) : Int) ≡ ((H ^ 2 : Nat) : Int) [ZMOD (K : Int)] := by
        rw [Int.modEq_iff_dvd]
        simpa [sub_eq_add_neg] using hdvd_int.neg_right
      exact Int.natCast_modEq_iff.mp hmodZ
    -- Show `x² ≡ t'² [MOD M]` via `amSignedThetaSum_congr`.
    have hsq_M : x ^ 2 ≡ t' ^ 2 [MOD M] := by
      have hx2 : (x : Int) ^ 2 = s ^ 2 := by
        rw [← Int.natAbs_sq s]
      have hz : ((x ^ 2 : Nat) : ZMod M) = ((t' ^ 2 : Nat) : ZMod M) := by
        have h1 : ((x : Int) : ZMod M) ^ 2 = (s : ZMod M) ^ 2 := by
          have := congrArg (fun z : Int => (z : ZMod M)) hx2
          simpa using this
        have h2 : (s : ZMod M) = (signedSum ws' σ : ZMod M) :=
          (amSignedThetaSum_congr ws' σ).2
        have h3 : (signedSum ws' σ : ZMod M) ^ 2 = (t' : ZMod M) ^ 2 := by
          rcases hσ with hp | hn'
          · rw [hp]; push_cast; rfl
          · rw [hn']; push_cast; rw [neg_sq]
        have h4 : ((x ^ 2 : Nat) : ZMod M) = ((x : Int) : ZMod M) ^ 2 := by push_cast; rfl
        have h5 : ((t' ^ 2 : Nat) : ZMod M) = (t' : ZMod M) ^ 2 := by push_cast; rfl
        rw [h4, h5, h1, h2, h3]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
    have hsq_b : x ^ 2 ≡ a [MOD b] := by
      have hK_a : x ^ 2 ≡ a [MOD K] := hsq_K.trans hres.2.1.symm
      have hM_a : x ^ 2 ≡ a [MOD M] := hsq_M.trans hres.2.2.symm
      exact (Nat.modEq_and_modEq_iff_modEq_mul hKspec.2.symm).mp ⟨hM_a, hK_a⟩
    exact ⟨x, hx_pos, Nat.lt_succ_of_le hx_le, hsq_b⟩
  · -- Soundness: bounded root `0 < x < H + 1` lifts uniquely to `x = ∑ σ_j θ_j`, forcing `∑ σ_j w'_j = ±t'`.
    rintro ⟨x, _, hxlt, hsq_b⟩
    change x < H + 1 at hxlt
    have hsq_K : x ^ 2 ≡ H ^ 2 [MOD K] :=
      (hsq_b.of_dvd (dvd_mul_left K M)).trans hres.2.1
    have hsq_M : x ^ 2 ≡ t' ^ 2 [MOD M] :=
      (hsq_b.of_dvd (dvd_mul_right M K)).trans hres.2.2
    obtain ⟨σ, hKdvd⟩ := exists_sign_mod_K_of_sq_mod_K ws' hsq_K
    have hsB := amSignedThetaSum_bounds ws' σ
    have hxEq : (x : Int) = amSignedThetaSum ws' σ :=
      signed_lift_unique hKdvd (Int.natCast_nonneg x) (by omega) hsB.1 hsB.2 hHsmall
    have hpmM := (sq_eq_target_mod_M_iff ws' hcop3 x).mp hsq_M
    have hxM : (x : ZMod M) = (signedSum ws' σ : ZMod M) := by
      have h1 : (x : ZMod M) = ((x : Int) : ZMod M) := by simp
      rw [h1, hxEq]
      exact (amSignedThetaSum_congr ws' σ).2
    rw [hxM] at hpmM
    have hwb := signedSum_bounds ws' σ
    refine ⟨σ, ?_⟩
    rcases hpmM with hpos | hneg
    · left
      have hz : ((signedSum ws' σ - (t' : Int) : Int) : ZMod M) = 0 := by
        push_cast; exact sub_eq_zero.mpr hpos
      have hdvd : (M : Int) ∣ signedSum ws' σ - (t' : Int) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      rcases hdvd with ⟨m, hm⟩
      have hMgt : 2 * (ws'.sum : Int) < (M : Int) := by exact_mod_cast hMspec.2.1
      have hm0 : m = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (M : Int) * m ≤ -(M : Int) := by nlinarith
          omega
        · have : (M : Int) ≤ (M : Int) * m := by nlinarith
          omega
      rw [hm0, mul_zero] at hm
      omega
    · right
      have hz : ((signedSum ws' σ + (t' : Int) : Int) : ZMod M) = 0 := by
        push_cast; rw [hneg, neg_add_cancel]
      have hdvd : (M : Int) ∣ signedSum ws' σ + (t' : Int) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      rcases hdvd with ⟨m, hm⟩
      have hMgt : 2 * (ws'.sum : Int) < (M : Int) := by exact_mod_cast hMspec.2.1
      have hm0 : m = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (M : Int) * m ≤ -(M : Int) := by nlinarith
          omega
        · have : (M : Int) ≤ (M : Int) * m := by nlinarith
          omega
      rw [hm0, mul_zero] at hm
      omega

/-- **Exact Correctness of `amReduceSigned` (`amReduceSigned_correct`):**
For every list `ws : List Nat` and every integer target `t : Int`,
`SignedSumYes ws t ↔ QCYes (amReduceSigned ws t)`. -/
theorem amReduceSigned_correct (ws : List Nat) (t : Int) :
    SignedSumYes ws t ↔ QCYes (amReduceSigned ws t) := by
  unfold amReduceSigned
  split_ifs with hrange
  · have hinv := amPad_invariants hrange.1 hrange.2
    have hn : 1 ≤ (amPaddedWeights ws t).length := by simp [amPaddedWeights]
    exact (signedSum_iff_padded_pm hrange.1 hrange.2).trans
      (amCore_correct hn hinv.2.2.2.1 hinv.2.2.2.2.1 hinv.2.2.2.2.2)
  · have hout : t < -(ws.sum : Int) ∨ (ws.sum : Int) < t := by omega
    exact ⟨fun h => absurd h (not_signedSumYes_of_out_of_range hout),
           fun h => absurd h not_qcYes_amCanonicalNoQC⟩

/-- **Exact Correctness of `amReduce` (`amReduce_correct`):**
For every `SubsetSumInst`, `SubsetSumYes inst.weights inst.target ↔ QCYes (amReduce inst)`. -/
theorem amReduce_correct (inst : SubsetSumInst) :
    SubsetSumYes inst.weights inst.target ↔ QCYes (amReduce inst) :=
  (subsetSum_iff_signedSum inst.weights inst.target).trans
    (amReduceSigned_correct inst.weights _)

/-- Constructive odd prime-power factorization of `amModulus ws' = M * K`. -/
def amOddFactorization (ws' : List Nat) : OddFactorization (amModulus ws') where
  len := ws'.length + 1
  prime i := oddPrimeSeq i.1
  exp i := if i.1 = 0 then amModMExp ws' else amSignExp ws' (i.1 - 1)
  prime_spec i := ⟨(oddPrimeSeq_spec i.1).2.1, oddPrimeSeq_ne_two i.1⟩
  exp_pos i := by
    split_ifs
    · exact (amModM_spec ws').1
    · exact (amSignMod_spec ws' (i.1 - 1)).1
  prime_inj i j heq := Fin.ext (oddPrimeSeq_strictMono.injective heq)
  prod_eq := by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    have hhead : oddPrimeSeq (0 : Fin (ws'.length + 1)).1 ^
        (if (0 : Fin (ws'.length + 1)).1 = 0 then amModMExp ws'
         else amSignExp ws' ((0 : Fin (ws'.length + 1)).1 - 1)) =
        amModM ws' := by
      simp [oddPrimeSeq, amModM]
    have htail :
        ((List.finRange ws'.length).map
          ((fun i : Fin (ws'.length + 1) =>
            oddPrimeSeq i.1 ^ (if i.1 = 0 then amModMExp ws' else amSignExp ws' (i.1 - 1))) ∘
            Fin.succ)).prod = amProdK ws' := by
      unfold amProdK
      have hfin : ((List.finRange ws'.length).map fun j : Fin ws'.length => amSignMod ws' j.1) =
          (List.range ws'.length).map (amSignMod ws') := by
        refine List.ext_getElem (by simp) fun idx h1 h2 => by simp
      rw [← hfin]
      congr 1
    rw [hhead, htail]
    rfl

/-- Canonical `FactoredQCInst` for `amCanonicalNoQC = (4, 5, 2)` with `fac = 5^1` and root `2`. -/
def amCanonicalNoFactoredQC : FactoredQCInst where
  inst := amCanonicalNoQC
  fac :=
    { len := 1
      prime _ := 5
      exp _ := 1
      prime_spec _ := ⟨by decide, by decide⟩
      exp_pos _ := le_refl 1
      prime_inj := fun i j _ => Fin.ext (by omega)
      prod_eq := by decide }
  localRoot _ := 2
  localRoot_lt _ := by dsimp only; decide
  localRoot_sq _ := by dsimp only; decide
  localRoot_ndvd _ := by dsimp only; decide

/-- **Factored Manders–Adleman Reduction (`amReduceSignedFactored`):**
Emits the exact same `QCInst` as `amReduceSigned`, together with its full `OddFactorization` and
explicit unit local square roots modulo every prime power factor. -/
def amReduceSignedFactored (ws : List Nat) (t : Int) : FactoredQCInst :=
  if hrange : -(ws.sum : Int) ≤ t ∧ t ≤ (ws.sum : Int) then
    let ws' := amPaddedWeights ws t
    let t' := amPaddedTarget ws t
    let hinv := amPad_invariants hrange.1 hrange.2
    { inst := ⟨amResidue ws' t', amModulus ws', amHalfBound ws' + 1⟩
      fac := amOddFactorization ws'
      localRoot := fun i =>
        if i.1 = 0 then t' % amModM ws' else amHalfBound ws' % amSignMod ws' (i.1 - 1)
      localRoot_lt := fun i => by
        dsimp only [amOddFactorization]
        split_ifs with h0
        · rw [h0]; exact Nat.mod_lt _ (amModM_spec ws').2.2.1
        · have hsucc : oddPrimeSeq i.1 = amSignPrime (i.1 - 1) := by
            unfold amSignPrime; congr 1; omega
          rw [hsucc]
          exact Nat.mod_lt _ (amSignMod_spec ws' (i.1 - 1)).2.2.1
      localRoot_sq := fun i => by
        dsimp only [amOddFactorization]
        have hi : i.1 < ws'.length + 1 := i.2
        have hres := amResidue_spec ws' t'
        split_ifs with h0
        · rw [h0]
          change (t' % amModM ws') ^ 2 ≡ amResidue ws' t' [MOD amModM ws']
          exact (Nat.ModEq.pow 2 (Nat.mod_modEq t' (amModM ws'))).trans hres.2.2.symm
        · have hsucc : oddPrimeSeq i.1 = amSignPrime (i.1 - 1) := by
            unfold amSignPrime; congr 1; omega
          rw [hsucc]
          change (amHalfBound ws' % amSignMod ws' (i.1 - 1)) ^ 2 ≡
            amResidue ws' t' [MOD amSignMod ws' (i.1 - 1)]
          have hj : i.1 - 1 < ws'.length := by omega
          have hq_dvd_K : amSignMod ws' (i.1 - 1) ∣ amProdK ws' := by
            rw [← (amCofactor_spec ws' ⟨i.1 - 1, hj⟩).2.1]
            exact dvd_mul_left _ _
          exact (Nat.ModEq.pow 2 (Nat.mod_modEq _ _)).trans (hres.2.1.symm.of_dvd hq_dvd_K)
      localRoot_ndvd := fun i => by
        dsimp only [amOddFactorization]
        have hi : i.1 < ws'.length + 1 := i.2
        split_ifs with h0
        · rw [h0]
          change ¬ 3 ∣ t' % amModM ws'
          have h3dvd : 3 ∣ amModM ws' := dvd_pow_self 3 (by have := (amModM_spec ws').1; omega)
          intro hd
          have hd' : 3 ∣ t' := (Nat.dvd_mod_iff h3dvd).mp hd
          have h1 : 3 ∣ Nat.gcd t' 3 := Nat.dvd_gcd hd' (dvd_refl 3)
          rw [hinv.2.2.2.2.2.gcd_eq_one] at h1
          exact Nat.prime_three.not_dvd_one h1
        · have hsucc : oddPrimeSeq i.1 = amSignPrime (i.1 - 1) := by
            unfold amSignPrime; congr 1; omega
          rw [hsucc]
          have hj : i.1 - 1 < ws'.length := by omega
          have hp_dvd : amSignPrime (i.1 - 1) ∣ amSignMod ws' (i.1 - 1) :=
            dvd_pow_self _ (by have := (amSignMod_spec ws' (i.1 - 1)).1; omega)
          intro hd
          have hd' : amSignPrime (i.1 - 1) ∣ amHalfBound ws' := (Nat.dvd_mod_iff hp_dvd).mp hd
          have hcop := (amTheta_and_H_mod_signMod ws' ⟨i.1 - 1, hj⟩).2.2.2.2
          have hcop_p := Nat.Coprime.coprime_dvd_right hp_dvd hcop
          have h1 := Nat.dvd_gcd hd' (dvd_refl (amSignPrime (i.1 - 1)))
          rw [hcop_p.gcd_eq_one] at h1
          exact (amSignPrime_spec (i.1 - 1)).1.not_dvd_one h1 }
  else
    amCanonicalNoFactoredQC

/-- Factored reduction from `SUBSET-SUM` to `[AN1]`-Factored. -/
def amReduceFactored (inst : SubsetSumInst) : FactoredQCInst :=
  amReduceSignedFactored inst.weights (2 * (inst.target : Int) - (inst.weights.sum : Int))

/-- `amReduceSignedFactored` emits the exact same `QCInst` as `amReduceSigned`. -/
theorem amReduceSignedFactored_inst (ws : List Nat) (t : Int) :
    (amReduceSignedFactored ws t).inst = amReduceSigned ws t := by
  unfold amReduceSignedFactored amReduceSigned
  split_ifs <;> rfl

/-- `amReduceFactored` emits the exact same `QCInst` as `amReduce` and preserves YES-instances. -/
theorem amReduce_factored (inst : SubsetSumInst) :
    (amReduceFactored inst).inst = amReduce inst ∧
    (SubsetSumYes inst.weights inst.target ↔ factoredQCProblem.Yes (amReduceFactored inst)) := by
  have hEq : (amReduceFactored inst).inst = amReduce inst :=
    amReduceSignedFactored_inst inst.weights _
  refine ⟨hEq, ?_⟩
  change SubsetSumYes inst.weights inst.target ↔ QCYes (amReduceFactored inst).inst
  rw [hEq]
  exact amReduce_correct inst

/-! ## Section 3: Polynomial Bit-Length Bounds, `3-SAT ≤_p QC`, and `NP`-Hardness -/

/-- Helper: `n < 2 ^ E` implies `Nat.log2 n ≤ E`. -/
theorem log2_le_of_lt_two_pow {n E : Nat} (hlt : n < 2 ^ E) : Nat.log2 n ≤ E := by
  by_cases hn : n = 0
  · subst hn; simp
  · exact Nat.le_of_lt ((Nat.log2_lt hn).mpr hlt)

/-- Monotonicity of `Nat.log2`. -/
theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    have h1 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
    exact (Nat.le_log2 hb).mpr (Nat.le_trans h1 h)

/-- Upper bound `amModulus ws' < 2 ^ E` with `E = (2 * n' + B + 10) * n' + B + 3`, where
`n' = ws'.length` and `B = Nat.log2 (ws'.sum + 1) + 1`. -/
theorem amModulus_lt_two_pow (ws' : List Nat) :
    let n' := ws'.length
    let B := Nat.log2 (ws'.sum + 1) + 1
    amModulus ws' < 2 ^ ((2 * n' + B + 10) * n' + B + 3) := by
  set n' := ws'.length
  set B := Nat.log2 (ws'.sum + 1) + 1
  have hW_lt : ws'.sum + 1 < 2 ^ B := Nat.lt_log2_self
  have hM_spec := amModM_spec ws'
  have hM_lt : amModM ws' < 2 ^ (B + 3) := by
    have hpow : 2 ^ (B + 3) = 8 * 2 ^ B := by ring
    omega
  have hq_lt : ∀ j : Fin n', amSignMod ws' j.1 < 2 ^ (2 * n' + B + 10) := by
    intro j
    have hp := amSignPrime_spec j.1
    have hq := amSignMod_spec ws' j.1
    have hp_lt : amSignPrime j.1 < 2 ^ (j.1 + 3) := by
      have : 2 ^ (j.1 + 3) = 4 * 2 ^ (j.1 + 1) := by ring
      omega
    have hn_lt : n' < 2 ^ n' := Nat.lt_two_pow_self
    have h8nM_lt : 8 * n' * amModM ws' + 1 < 2 ^ (n' + B + 7) := by
      have h1 : n' * amModM ws' < 2 ^ n' * 2 ^ (B + 3) :=
        Nat.mul_lt_mul'' hn_lt hM_lt
      have h2 : 2 ^ (n' + B + 7) = 16 * (2 ^ n' * 2 ^ (B + 3)) := by
        rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]; ring
      have h8 : 8 * n' * amModM ws' = 8 * (n' * amModM ws') := by ring
      omega
    have hmul : amSignPrime j.1 * (8 * n' * amModM ws' + 1) <
        2 ^ (j.1 + 3) * 2 ^ (n' + B + 7) :=
      Nat.mul_lt_mul'' hp_lt h8nM_lt
    have hexp : 2 ^ (j.1 + 3) * 2 ^ (n' + B + 7) ≤ 2 ^ (2 * n' + B + 10) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_le_of_lt hq.2.2.2 (Nat.lt_of_lt_of_le hmul hexp)
  have hK_le : amProdK ws' ≤ (2 ^ (2 * n' + B + 10)) ^ n' := by
    rw [amProdK_eq_fin_prod]
    calc ∏ j : Fin n', amSignMod ws' j.1
        ≤ ∏ _j : Fin n', 2 ^ (2 * n' + B + 10) :=
          Finset.prod_le_prod fun j _ => le_of_lt (hq_lt j)
      _ = (2 ^ (2 * n' + B + 10)) ^ n' := by simp
  have hK_pow : (2 ^ (2 * n' + B + 10)) ^ n' = 2 ^ ((2 * n' + B + 10) * n') := by
    rw [← Nat.pow_mul]
  have hKpos : 0 < amProdK ws' := (amProdK_pos_and_coprime_M ws').1
  unfold amModulus
  calc amModM ws' * amProdK ws'
      < 2 ^ (B + 3) * amProdK ws' := Nat.mul_lt_mul_of_pos_right hM_lt hKpos
    _ ≤ 2 ^ (B + 3) * 2 ^ ((2 * n' + B + 10) * n') :=
        Nat.mul_le_mul_left _ (hK_pow ▸ hK_le)
    _ = 2 ^ ((2 * n' + B + 10) * n' + B + 3) := by
        rw [← Nat.pow_add]; congr 1; omega

/-- **Polynomial Bit-Length Bound for `amReduce` (`amReduce_bitLen_le`):**
For every `SubsetSumInst`, the binary encoding length `qcProblem.bitLen (amReduce inst)` is
polynomially (quadratically) bounded in `n = inst.weights.length` and `Nat.log2 (inst.weights.sum + 1)`. -/
theorem amReduce_bitLen_le (inst : SubsetSumInst) :
    let n' := inst.weights.length + 1
    let B := Nat.log2 (2 * inst.weights.sum + 3) + 1
    qcProblem.bitLen (amReduce inst) ≤ 3 * ((2 * n' + B + 10) * n' + B + 3) + 1 := by
  unfold amReduce amReduceSigned
  set t0 : Int := 2 * (inst.target : Int) - (inst.weights.sum : Int)
  split_ifs with hrange
  · set ws' := amPaddedWeights inst.weights t0
    set t' := amPaddedTarget inst.weights t0
    have hinv := amPad_invariants hrange.1 hrange.2
    have hlen' : ws'.length = inst.weights.length + 1 := by simp [ws', amPaddedWeights]
    have hsum' : ws'.sum + 1 ≤ 2 * inst.weights.sum + 3 := by
      have : ws'.sum = inst.weights.sum + amPadDelta inst.weights t0 := by simp [ws', amPaddedWeights]
      omega
    have hB_le : Nat.log2 (ws'.sum + 1) + 1 ≤ Nat.log2 (2 * inst.weights.sum + 3) + 1 :=
      Nat.add_le_add_right (log2_mono hsum') 1
    have hMod := amModulus_lt_two_pow ws'
    have hlog_b : Nat.log2 (amModulus ws') ≤
        (2 * ws'.length + (Nat.log2 (ws'.sum + 1) + 1) + 10) * ws'.length +
          (Nat.log2 (ws'.sum + 1) + 1) + 3 :=
      log2_le_of_lt_two_pow hMod
    have ha_le : amResidue ws' t' ≤ amModulus ws' := le_of_lt (amResidue_spec ws' t').1
    have hc_le : amHalfBound ws' + 1 ≤ amModulus ws' := by
      have hH := amHalfBound_small (ws' := ws') (by omega)
      have hM : 1 ≤ amModM ws' := (amModM_spec ws').2.2.1
      have hKb : amProdK ws' ≤ amModulus ws' := by
        unfold amModulus; exact Nat.le_mul_of_pos_left _ hM
      omega
    have hlog_a : Nat.log2 (amResidue ws' t') ≤ Nat.log2 (amModulus ws') :=
      log2_mono ha_le
    have hlog_c : Nat.log2 (amHalfBound ws' + 1) ≤ Nat.log2 (amModulus ws') :=
      log2_mono hc_le
    have hmono :
        (2 * ws'.length + (Nat.log2 (ws'.sum + 1) + 1) + 10) * ws'.length +
          (Nat.log2 (ws'.sum + 1) + 1) + 3 ≤
        (2 * (inst.weights.length + 1) + (Nat.log2 (2 * inst.weights.sum + 3) + 1) + 10) *
          (inst.weights.length + 1) + (Nat.log2 (2 * inst.weights.sum + 3) + 1) + 3 := by
      rw [hlen']
      nlinarith
    simp only [qcProblem]
    omega
  · simp only [qcProblem, amCanonicalNoQC]
    have hconst : Nat.log2 4 + Nat.log2 5 + Nat.log2 2 + 1 = 6 := by decide
    omega

/-- End-to-end reduction `3-SAT → SUBSET-SUM → QC` (`reduce3SATToQC`). -/
def reduce3SATToQC (φ : Formula3SAT) : QCInst :=
  amReduce (reduce3SATToSubsetSum φ)

/-- End-to-end factored reduction `3-SAT → SUBSET-SUM → AN1-Factored`. -/
def reduce3SATToFactoredQC (φ : Formula3SAT) : FactoredQCInst :=
  amReduceFactored (reduce3SATToSubsetSum φ)

/-- **End-to-End Correctness (`threeSAT_iff_QC`):**
For every `3-CNF` formula `φ`, `Satisfiable3SAT φ ↔ QCYes (reduce3SATToQC φ)`. -/
theorem threeSAT_iff_QC (φ : Formula3SAT) :
    Satisfiable3SAT φ ↔ QCYes (reduce3SATToQC φ) :=
  (reduce3SATToSubsetSum_iff φ).trans (amReduce_correct (reduce3SATToSubsetSum φ))

/-- Upper bound on the total weight sum of `reduce3SATToSubsetSum φ`:
`2 * (reduce3SATToSubsetSum φ).weights.sum + 3 < 2 ^ (6 * φ.size + 4)`. -/
theorem reduce3SATToSubsetSum_sum_lt (φ : Formula3SAT) :
    2 * (reduce3SATToSubsetSum φ).weights.sum + 3 < 2 ^ (6 * φ.size + 4) := by
  set n := φ.numVars
  set k := φ.clauses.length
  set S := φ.size
  have hS : S = n + k + 1 := rfl
  have h10 : ∀ m : Nat, 10 ^ m ≤ 2 ^ (4 * m) := fun m => by
    calc 10 ^ m ≤ 16 ^ m := Nat.pow_le_pow_left (by decide) m
      _ = (2 ^ 4) ^ m := by rfl
      _ = 2 ^ (4 * m) := by rw [← Nat.pow_mul]
  have hlit_le : ∀ (v : Fin n) (pos : Bool), satSSLitWeight φ v pos ≤ 2 * 10 ^ (k + n) := by
    intro v pos
    unfold satSSLitWeight
    have h1 : 10 ^ (k + v.1) ≤ 10 ^ (k + n) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (∑ j : Fin k, if litInClause3 v pos φ.clauses[j.1] then 10 ^ j.1 else 0) ≤
        10 ^ k := by
      have hgeom : ∀ m : Nat, (∑ j : Fin m, 10 ^ j.1) < 10 ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Fin.sum_univ_castSucc]
            have hpow : 10 ^ (m + 1) = 10 * 10 ^ m := by rw [pow_succ, mul_comm]
            have hpos : 1 ≤ 10 ^ m := Nat.one_le_pow m 10 (by decide)
            simp only [Fin.val_castSucc, Fin.val_last]
            omega
      calc (∑ j : Fin k, if litInClause3 v pos φ.clauses[j.1] then 10 ^ j.1 else 0)
          ≤ ∑ j : Fin k, 10 ^ j.1 := Finset.sum_le_sum fun j _ => by
              split_ifs
              · exact le_refl _
              · exact Nat.zero_le _
        _ ≤ 10 ^ k := le_of_lt (hgeom k)
    have h3 : 10 ^ k ≤ 10 ^ (k + n) := Nat.pow_le_pow_right (by decide) (by omega)
    change 10 ^ (k + v.1) +
        (∑ j : Fin k, if litInClause3 v pos φ.clauses[j.1] then 10 ^ j.1 else 0) ≤
      2 * 10 ^ (k + n)
    omega
  have hmem_le : ∀ w ∈ (reduce3SATToSubsetSum φ).weights, w ≤ 2 * 10 ^ (k + n) := by
    intro w hw
    simp only [reduce3SATToSubsetSum, List.mem_append, List.mem_map, List.mem_finRange,
      true_and] at hw
    rcases hw with ((⟨v, rfl⟩ | ⟨v, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact hlit_le v true
    · exact hlit_le v false
    · have := Nat.pow_le_pow_right (n := 10) (by decide) (show j.1 ≤ k + n by omega); omega
    · have := Nat.pow_le_pow_right (n := 10) (by decide) (show j.1 ≤ k + n by omega); omega
  have hsum_le : (reduce3SATToSubsetSum φ).weights.sum ≤
      (reduce3SATToSubsetSum φ).weights.length * (2 * 10 ^ (k + n)) := by
    have hlistMax_le : ∀ (l : List Nat), (∀ w ∈ l, w ≤ 2 * 10 ^ (k + n)) →
        listMax l ≤ 2 * 10 ^ (k + n) := by
      intro l hl
      induction l with
      | nil => simp [listMax]
      | cons a rest ih =>
          simp only [listMax]
          exact Nat.max_le.mpr
            ⟨hl a List.mem_cons_self, ih fun x hx => hl x (List.mem_cons_of_mem a hx)⟩
    exact Nat.le_trans (list_sum_le_length_mul_listMax _)
      (Nat.mul_le_mul_left _ (hlistMax_le _ hmem_le))
  have hlen := reduce3SATToSubsetSum_length φ
  have hlen_lt : (reduce3SATToSubsetSum φ).weights.length ≤ 2 * S := by omega
  have h2S_lt : 2 * S ≤ 2 ^ (2 * S) := le_of_lt Nat.lt_two_pow_self
  have h10_le : 10 ^ (k + n) ≤ 2 ^ (4 * S) :=
    Nat.le_trans (h10 (k + n)) (Nat.pow_le_pow_right (by decide) (by omega))
  have hprod : (reduce3SATToSubsetSum φ).weights.sum ≤ 2 ^ (6 * S + 1) := by
    calc (reduce3SATToSubsetSum φ).weights.sum
        ≤ (2 * S) * (2 * 10 ^ (k + n)) :=
          Nat.le_trans hsum_le (Nat.mul_le_mul_right _ hlen_lt)
      _ ≤ 2 ^ (2 * S) * (2 * 2 ^ (4 * S)) :=
          Nat.mul_le_mul h2S_lt (Nat.mul_le_mul_left 2 h10_le)
      _ = 2 ^ (6 * S + 1) := by
          rw [show 6 * S + 1 = 2 * S + (4 * S + 1) by omega, Nat.pow_add, Nat.pow_succ]; ring
  have hpow4 : 2 ^ (6 * S + 4) = 8 * 2 ^ (6 * S + 1) := by
    rw [show 6 * S + 4 = (6 * S + 1) + 3 by omega, Nat.pow_add]; ring
  have hpos : 1 ≤ 2 ^ (6 * S + 1) := Nat.one_le_two_pow
  omega

/-- **Quadratic Output Bit-Length Bound for `3-SAT → QC` (`reduce3SATToQC_bitLen_le`):**
`qcProblem.bitLen (reduce3SATToQC φ) ≤ 100 * (φ.size + 1) ^ 2`. -/
theorem reduce3SATToQC_bitLen_le (φ : Formula3SAT) :
    qcProblem.bitLen (reduce3SATToQC φ) ≤
      (⟨100, 2⟩ : Poly).eval (threeSATProblem.bitLen φ) := by
  have hbl := amReduce_bitLen_le (reduce3SATToSubsetSum φ)
  have hlen := reduce3SATToSubsetSum_length φ
  have hsum := reduce3SATToSubsetSum_sum_lt φ
  have hlog : Nat.log2 (2 * (reduce3SATToSubsetSum φ).weights.sum + 3) ≤ 6 * φ.size + 4 :=
    log2_le_of_lt_two_pow hsum
  have hS1 : 1 ≤ φ.size := by simp [Formula3SAT.size]
  have hn' : (reduce3SATToSubsetSum φ).weights.length + 1 ≤ 2 * φ.size + 1 := by
    simp only [Formula3SAT.size] at *; omega
  simp only [reduce3SATToQC, Poly.eval, threeSATProblem] at hbl ⊢
  nlinarith

/-- **`NP`-Hardness of Bounded Quadratic Congruences (`qc_isNPHard`, Manders–Adleman `[AN1]`):**
In any `CompModel M` in which `reduce3SATToQC` is polynomial-time computable, `qcProblem` is
`NP`-hard relative to `threeSATProblem`. -/
theorem qc_isNPHard {M : CompModel} {pT : Poly}
    (hComp : M.Computes reduce3SATToQC (fun φ => pT.eval (threeSATProblem.bitLen φ))) :
    IsNPHard M threeSATProblem qcProblem :=
  ⟨{ map := reduce3SATToQC
     timeBound := pT
     sizeBound := ⟨100, 2⟩
     computes := hComp
     len_le := reduce3SATToQC_bitLen_le
     iff_yes := threeSAT_iff_QC }⟩

/-- **`NP`-Hardness of Factored Bounded Quadratic Congruences (`factoredQC_isNPHard`,
`[AN1]`-Factored):**
Even when the complete odd prime-power factorization of `b` and explicit unit local square roots
modulo every prime power are part of the input, bounded Quadratic Congruences remain `NP`-hard. -/
theorem factoredQC_isNPHard {M : CompModel} {pT : Poly}
    (hComp : M.Computes reduce3SATToFactoredQC (fun φ => pT.eval (threeSATProblem.bitLen φ))) :
    IsNPHard M threeSATProblem factoredQCProblem :=
  ⟨{ map := reduce3SATToFactoredQC
     timeBound := pT
     sizeBound := ⟨100, 2⟩
     computes := hComp
     len_le := fun φ => by
       have hEq := (amReduce_factored (reduce3SATToSubsetSum φ)).1
       change qcProblem.bitLen (reduce3SATToFactoredQC φ).inst ≤ _
       rw [show (reduce3SATToFactoredQC φ).inst = reduce3SATToQC φ from hEq]
       exact reduce3SATToQC_bitLen_le φ
     iff_yes := fun φ =>
       (reduce3SATToSubsetSum_iff φ).trans (amReduce_factored (reduce3SATToSubsetSum φ)).2 }⟩

/-! ## Section 4: Choice-Free Kernel Witnesses and `c = H + 1` Sharpness (`decide`) -/

/-- Exact concrete values of `amReduceSigned` on `SSS([], 0)` (YES), `SSS([1], 0)` (NO), and
`SSS([1], 1)` (YES), checked purely by kernel reduction. -/
theorem amReduceSigned_concrete_eval :
    amReduceSigned [] 0 = ⟨1, 75, 2⟩ ∧
    amReduceSigned [1] 0 = ⟨665149, 1929375, 3469⟩ ∧
    amReduceSigned [1] 1 = ⟨1060774, 1929375, 2219⟩ := by
  refine ⟨by decide, by decide, by decide⟩

/-- **Sharpness of the Mandatory `c = H + 1` Bound Fix (`strict_bound_H_plus_one_sharp`):**
On both `SSS([], 0)` (`H = 1`, unique root `x = 1`) and `SSS([1], 1)` (`H = 2218`, unique root
`x = 2218`), `QCYes` holds with strict bound `c = H + 1` yet fails if `c` is tightened to `H`,
confirming that emitting `c = H + 1` is load-bearing under positive strict bounds `0 < x < c`. -/
theorem strict_bound_H_plus_one_sharp :
    (QCYes ⟨1, 75, 2⟩ ∧ ¬ QCYes ⟨1, 75, 1⟩) ∧
    (QCYes ⟨1060774, 1929375, 2219⟩ ∧ ¬ QCYes ⟨1060774, 1929375, 2218⟩) := by
  refine ⟨⟨⟨1, by decide, by decide, by decide⟩, ?_⟩,
          ⟨⟨2218, by decide, by decide, by decide⟩, ?_⟩⟩
  · rintro ⟨x, hx0, hx1, _⟩
    dsimp only at hx1
    omega
  · -- Any root `0 < x < 2218` of `x² ≡ 1060774 [MOD 1929375]` lifts to `amSignedThetaSum [1, 3] σ`,
    -- and checking the 4 sign assignments `σ : Fin 2 → Bool` shows only `x = 2218` is possible.
    rintro ⟨x, hx0, hxlt, hsq⟩
    dsimp only at hxlt hsq
    have hev : amReduceSigned [1] 1 = ⟨1060774, 1929375, 2219⟩ := amReduceSigned_concrete_eval.2.2
    have hws' : amPaddedWeights [1] 1 = [1, 3] := by decide
    have ht' : amPaddedTarget [1] 1 = 4 := by decide
    have hModEq : amModulus [1, 3] = 1929375 := by decide
    have hResEq : amResidue [1, 3] 4 = 1060774 := by decide
    have hHEq : amHalfBound [1, 3] = 2218 := by decide
    have hsq_b : x ^ 2 ≡ amResidue [1, 3] 4 [MOD amModulus [1, 3]] := by
      rwa [hResEq, hModEq]
    have hres := amResidue_spec [1, 3] 4
    have hsq_K : x ^ 2 ≡ amHalfBound [1, 3] ^ 2 [MOD amProdK [1, 3]] :=
      (hsq_b.of_dvd (dvd_mul_left _ _)).trans hres.2.1
    have hsq_M : x ^ 2 ≡ 4 ^ 2 [MOD amModM [1, 3]] :=
      (hsq_b.of_dvd (dvd_mul_right _ _)).trans hres.2.2
    obtain ⟨σ, hKdvd⟩ := exists_sign_mod_K_of_sq_mod_K [1, 3] hsq_K
    have hsB := amSignedThetaSum_bounds [1, 3] σ
    have hsmall : 4 * amHalfBound [1, 3] < amProdK [1, 3] :=
      amHalfBound_small (ws' := [1, 3]) (by decide)
    have hxEq : (x : Int) = amSignedThetaSum [1, 3] σ :=
      signed_lift_unique hKdvd (Int.natCast_nonneg x) (by omega) hsB.1 hsB.2 hsmall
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
    rw [hsum_explicit] at hxEq
    have hM9 : amModM [1, 3] = 9 := by decide
    rw [hM9] at hsq_M
    cases h0 : σ ⟨0, by decide⟩ <;> cases h1 : σ ⟨1, by decide⟩ <;>
      simp only [h0, h1, signInt, Bool.false_eq_true, ↓reduceIte] at hxEq
    · omega
    · have hxVal : x = 1532 := by omega
      subst hxVal; revert hsq_M; decide
    · omega
    · omega

end PNP.AdlemanManders78QuadCongruenceTheorem
