/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Depth3FormulaDualityCore
import PNP.Smol93AC0pLinearAlgebraLBTheorem
import PNP.Smol93ExactModAndMajDegreeCore
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal Depth-2 Approximators, Lupanov `2^{n+3}/n`, & `AC⁰[p]` `Parity_n` Correlation (`Hir17`)

Formalizes Section 5 (Lupanov's depth-3 upper bound `Lemma 16` via Hamming sphere decomposition
`Facts 17–19`, and tight universal one-sided CNF approximator `Theorem 15` + `Claim 20`) and
Section 3's `Theorem 4` (exponential `AC⁰[p]` one-sided correlation bound against `Parity_n` via
`OR ∘ AC⁰[p]` duality and Smolensky's polynomial approximation lower bound) of Shuichi Hirahara,
*A Duality Between Depth-Three Formulas and Approximation by Depth-Two*
(`https://arxiv.org/abs/1705.03588`; ECCC `TR17-092`,
`https://eccc.weizmann.ac.il/report/2017/092/`):

1. **Hamming Code Sphere Partition (`Facts 17–19`) & Lupanov `Lemma 16` (`Section 1`):**
   - Formalizes the explicit binary syndrome map on `{0, 1}^{2^d}` including the all-zero column
     (`0 .. 2^d - 1`, `[Hir17-E1]`), proving `{S_a | a ∈ A_D}` partitions `{0, 1}^D` with
     `|A_D| · D = 2^D`.
   - Constructs `sphereCNF a` (`≤ D²` clauses, `Fact 18`) and `sphereClause g a` (`1` clause,
     `Fact 19`) to prove **`Lemma 16`** (`hir17_lemma_16_lupanov_depth3`): `L_3(f) ≤ 2^{n+3}/n`
     for all `n ≥ 4`.
2. **Universal CNF Approximator `Theorem 15` & `Claim 20` (`Section 2`):**
   - Proves the elementary `r = 1/3` binomial tail bound (`binom_quarter_tail_le`) and **`Claim 20`**
     by pure finite counting over `{0, 1}^{2^n}`.
   - Derives **`Theorem 15`** (`hir17_theorem_15_universal_cnf_approx`): every `f` (`n ≥ 4`) admits
     a one-sided CNF approximator of size `≤ ε · 2^{n+3}/n`, while for every `n ≥ 11` (`[Hir17-E4]`)
     there exists a non-constant `f` requiring size `≥ ε · 2^{n-7}/n` for every `ε ∈ (0, 1]`.
3. **`AC⁰[p]` One-Sided Correlation Bound for `Parity_n` (`Theorem 4`, `Section 3`):**
   - Defines literal-input `AC0pLitCircuit` so coordinate negations preserve circuit size identically,
     compiles `OR_{v ∈ T} C_v` into a single `AC0pDagCircuit` sharing `n` bottom `.not` gates once
     (`size ≤ n + 1 + ∑ |C_j|`, `depth ≤ d + 1`, `[Hir17-E6]`), applies
     `KKNDirectSumAndIntegralityGapCore.lovasz_setCover_integrality_gap` and
     `Smol93AC0pLinearAlgebraLBTheorem.smol93_prob_poly_to_ac0p_modq_circuit_lb` (`q = 2`), and
     proves **`Theorem 4`** (`hir17_theorem_4_ac0p_one_sided_correlation` and
     `hir17_theorem_4_ac0p_exp_correlation`).
-/

set_option autoImplicit false

namespace PNP.UniversalDepth2ApproxAndAC0pCorrelationCore

open scoped BigOperators
open Classical
open PNP.IPZSparsificationCore (Lit Clause CNF clauseHolds cnfHolds)
open PNP.Smol93HilbertDimensionCore (Cube)
open PNP.Smol93ExactModAndMajDegreeCore (hammingWeight parityBool modQBool)
open PNP.Smol93AC0pLinearAlgebraLBTheorem
  (AC0pGateOp AC0pDagCircuit smol93_prob_poly_to_ac0p_modq_circuit_lb)
open PNP.KKNDirectSumAndIntegralityGapCore (lovasz_setCover_integrality_gap)
open PNP.FractionalRectangleCoverCore (IsSetCover IsFracCover fracCoverLP lp_fracCover_le_sum)
open PNP.Depth3FormulaDualityCore
  (clauseEval clauseEval_eq_true_iff cnfEval cnfEval_eq_true_iff Depth3Formula d3Eval d3Size L3
    L3_le_d3Size IsOneSidedCNF IsNonConst IsProbDist unifDist unifDist_isProbDist Support
    corrPerSize_le_maxCorrPerSizeClass hir17_theorem_6_duality hir17_corollary_9_parity_hard_dist)

/-! ## Section 1: Hamming Code Sphere Partition (`Facts 17–19`) & Lupanov `Lemma 16` -/

section LupanovDepth3

/-- Binary-to-`Fin (2 ^ d)` encoding of a `d`-bit vector `Fin d → Bool`. -/
def bitsToFin : (d : Nat) → (Fin d → Bool) → Fin (2 ^ d)
  | 0, _ => ⟨0, Nat.one_pos⟩
  | d + 1, v =>
      let head : Nat := if v ⟨d, Nat.lt_succ_self d⟩ then 2 ^ d else 0
      let tail := bitsToFin d fun j => v j.castSucc
      ⟨head + tail.val, by
        have ht := tail.isLt
        dsimp only [head]
        split_ifs <;> rw [Nat.pow_succ, Nat.mul_two] <;> omega⟩

/-- `Fin (2 ^ d)`-to-binary decoding (`d` bits, LSB-first). -/
def finToBits : (d : Nat) → Fin (2 ^ d) → (Fin d → Bool)
  | 0, _ => Fin.elim0
  | d + 1, k => fun j =>
      if hj : j.val < d then
        finToBits d ⟨k.val % 2 ^ d, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ⟨j.val, hj⟩
      else
        decide (k.val / 2 ^ d = 1)

/-- `bitsToFin d` is left-inverse to `finToBits d`. -/
theorem bitsToFin_finToBits : ∀ (d : Nat) (k : Fin (2 ^ d)), bitsToFin d (finToBits d k) = k
  | 0, k => Fin.ext (by have := k.isLt; omega)
  | d + 1, k => by
      apply Fin.ext
      dsimp only [bitsToFin]
      have hk_lt : k.val < 2 * 2 ^ d := by
        have hk := k.isLt
        exact hk.trans_eq (by rw [Nat.pow_succ, Nat.mul_comm])
      have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
      have hdiv_le : k.val / 2 ^ d ≤ 1 := by
        have h2 : k.val / 2 ^ d < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr hk_lt
        omega
      have htail_eq : (fun j : Fin d => finToBits (d + 1) k j.castSucc) =
          finToBits d ⟨k.val % 2 ^ d, Nat.mod_lt _ hpos⟩ := by
        funext j
        simp [finToBits, j.isLt]
      rw [htail_eq, bitsToFin_finToBits d]
      have htop : finToBits (d + 1) k ⟨d, Nat.lt_succ_self d⟩ = decide (k.val / 2 ^ d = 1) := by
        simp [finToBits]
      rw [htop]
      have hdm := Nat.div_add_mod k.val (2 ^ d)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdiv_le with h0 | h1
      · simp [h0] at hdm ⊢
        omega
      · simp [h1] at hdm ⊢
        omega

/-- `finToBits d` is left-inverse to `bitsToFin d`. -/
theorem finToBits_bitsToFin : ∀ (d : Nat) (v : Fin d → Bool), finToBits d (bitsToFin d v) = v
  | 0, v => funext fun j => Fin.elim0 j
  | d + 1, v => by
      funext j
      let tail := bitsToFin d fun i => v i.castSucc
      have ht_lt : tail.val < 2 ^ d := tail.isLt
      have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
      by_cases hj : j.val < d
      · dsimp only [finToBits, bitsToFin]
        simp only [hj, ↓reduceDIte]
        have hmod : ((if v ⟨d, Nat.lt_succ_self d⟩ then 2 ^ d else 0) + tail.val) % 2 ^ d =
            tail.val := by
          cases v ⟨d, Nat.lt_succ_self d⟩
          · simp [Nat.mod_eq_of_lt ht_lt]
          · simp only [↓reduceIte, Nat.add_mod_left, Nat.mod_eq_of_lt ht_lt]
        have hfin : (⟨((if v ⟨d, Nat.lt_succ_self d⟩ then 2 ^ d else 0) + tail.val) % 2 ^ d,
            Nat.mod_lt _ hpos⟩ : Fin (2 ^ d)) = tail := Fin.ext hmod
        change finToBits d ⟨((if v ⟨d, Nat.lt_succ_self d⟩ then 2 ^ d else 0) + tail.val) % 2 ^ d,
            Nat.mod_lt _ hpos⟩ ⟨j.val, hj⟩ = v j
        rw [hfin, finToBits_bitsToFin d]
        rfl
      · have hj_eq : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by have hjlt := j.isLt; dsimp; omega)
        subst hj_eq
        dsimp only [finToBits, bitsToFin]
        simp only [Nat.lt_irrefl d, ↓reduceDIte]
        have hdiv : ((if v ⟨d, Nat.lt_succ_self d⟩ then 2 ^ d else 0) + tail.val) / 2 ^ d =
            if v ⟨d, Nat.lt_succ_self d⟩ then 1 else 0 := by
          cases v ⟨d, Nat.lt_succ_self d⟩
          · simp [Nat.div_eq_of_lt ht_lt]
          · simp [Nat.add_div_left _ hpos, Nat.div_eq_of_lt ht_lt]
        change decide (((if v ⟨d, Nat.lt_succ_self d⟩ then 2 ^ d else 0) + tail.val) / 2 ^ d = 1) =
            v ⟨d, Nat.lt_succ_self d⟩
        rw [hdiv]
        cases v ⟨d, Nat.lt_succ_self d⟩ <;> rfl

/-- Bijection `Fin (2 ^ d) ≃ (Fin d → Bool)` indexing all `2^d` binary columns including `0^d`
(`[Hir17-E1]`). -/
def finEquivBits (d : Nat) : Fin (2 ^ d) ≃ (Fin d → Bool) where
  toFun := finToBits d
  invFun := bitsToFin d
  left_inv := bitsToFin_finToBits d
  right_inv := finToBits_bitsToFin d

/-- Hamming syndrome `H y ∈ 𝔽₂^d` of `y ∈ {0, 1}^{2^d}`, summing columns `k` where `y k = true`. -/
def hammingSyndrome (d : Nat) (y : Cube (2 ^ d)) : Fin d → ZMod 2 :=
  fun j => ∑ k : Fin (2 ^ d), if y k then (if finToBits d k j then 1 else 0) else 0

/-- Hamming code kernel `A_D := ker(H) ⊆ {0, 1}^{2^d}`. -/
def hammingCode (d : Nat) : Finset (Cube (2 ^ d)) :=
  Finset.univ.filter fun a => hammingSyndrome d a = 0

/-- Diameter-1 Hamming sphere `S_a ⊆ {0, 1}^D` of strings differing from `a` in exactly 1 bit. -/
def unitHammingSphere (D : Nat) (a : Cube D) : Finset (Cube D) :=
  Finset.univ.filter fun y => ∃ k : Fin D, y = Function.update a k (!(a k))

private theorem hammingSyndrome_update {d : Nat} (y : Cube (2 ^ d)) (k : Fin (2 ^ d)) :
    hammingSyndrome d (Function.update y k (!(y k))) =
      fun j => hammingSyndrome d y j + (if finToBits d k j then 1 else 0) := by
  funext j
  dsimp only [hammingSyndrome]
  have hsplit : ∀ f : Fin (2 ^ d) → ZMod 2,
      ∑ i : Fin (2 ^ d), f i = f k + ∑ i ∈ Finset.univ.erase k, f i :=
    fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ k)).symm
  rw [hsplit, hsplit]
  have hrest : ∑ i ∈ Finset.univ.erase k,
      (if Function.update y k (!(y k)) i then (if finToBits d i j then 1 else 0) else 0 : ZMod 2) =
      ∑ i ∈ Finset.univ.erase k,
        (if y i then (if finToBits d i j then 1 else 0) else 0 : ZMod 2) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ k := Finset.ne_of_mem_erase hi
    simp [Function.update_of_ne hne]
  rw [hrest, Function.update_self]
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  cases hy : y k <;> cases hb : finToBits d k j <;>
    simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, add_zero, zero_add]
  · exact add_comm _ _
  · rw [add_comm (1 : ZMod 2) _, add_assoc, h11, add_zero]

private theorem update_eq_self_cancel {D : Nat} {a y : Cube D} {k₁ k₂ : Fin D}
    (h1 : y = Function.update a k₁ (!(a k₁))) (h2 : y = Function.update a k₂ (!(a k₂))) :
    k₁ = k₂ := by
  by_contra hne
  have hval := congrFun (h1.symm.trans h2) k₁
  rw [Function.update_self, Function.update_of_ne hne] at hval
  cases ha : a k₁ <;> simp [ha] at hval

/-- **`Hir17` Fact 17 (`[Hir17-E1]` Repaired):**
With the all-zero column `0^d` included, `{S_a | a ∈ A_D}` partitions `{0, 1}^D` (`D = 2^d`),
and `|A_D| · D = 2^D`. -/
theorem hir17_fact_17_sphere_partition (d : Nat) :
    (∀ y : Cube (2 ^ d), ∃! a : Cube (2 ^ d),
      a ∈ hammingCode d ∧ y ∈ unitHammingSphere (2 ^ d) a) ∧
    (hammingCode d).card * 2 ^ d = 2 ^ (2 ^ d) := by
  let colOf (y : Cube (2 ^ d)) : Fin (2 ^ d) :=
    bitsToFin d fun j => decide (hammingSyndrome d y j = 1)
  have hcol_bits : ∀ (y : Cube (2 ^ d)) (j : Fin d),
      (if finToBits d (colOf y) j then (1 : ZMod 2) else 0) = hammingSyndrome d y j := by
    intro y j
    dsimp only [colOf]
    rw [finToBits_bitsToFin]
    have hz : (hammingSyndrome d y j).val < 2 := ZMod.val_lt (hammingSyndrome d y j)
    interval_cases hzv : (hammingSyndrome d y j).val
    · have h0' : hammingSyndrome d y j = 0 := by
        rw [← ZMod.natCast_zmod_val (hammingSyndrome d y j), hzv]; rfl
      simp [h0']
    · have h1' : hammingSyndrome d y j = 1 := by
        rw [← ZMod.natCast_zmod_val (hammingSyndrome d y j), hzv]; rfl
      simp [h1']
  have hpart : ∀ y : Cube (2 ^ d), ∃! a : Cube (2 ^ d),
      a ∈ hammingCode d ∧ y ∈ unitHammingSphere (2 ^ d) a := by
    intro y
    let k := colOf y
    let a := Function.update y k (!(y k))
    have ha_code : a ∈ hammingCode d := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      funext j
      change hammingSyndrome d (Function.update y k (!(y k))) j = 0
      rw [hammingSyndrome_update]
      change hammingSyndrome d y j + (if finToBits d (colOf y) j then 1 else 0) = 0
      rw [hcol_bits y j]
      have hz2 : ∀ z : ZMod 2, z + z = 0 := by decide
      exact hz2 _
    have hy_sph : y ∈ unitHammingSphere (2 ^ d) a := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, ?_⟩
      funext i
      by_cases hik : i = k
      · subst hik; simp [a]
      · simp [a, Function.update_of_ne hik]
    refine ⟨a, ⟨ha_code, hy_sph⟩, ?_⟩
    rintro a' ⟨ha'_code, hy'_sph⟩
    rcases (Finset.mem_filter.mp hy'_sph).2 with ⟨k', hk'⟩
    have ha'0 : hammingSyndrome d a' = 0 := (Finset.mem_filter.mp ha'_code).2
    have hupd : a' = Function.update y k' (!(y k')) := by
      funext i
      by_cases hik' : i = k'
      · subst hik'
        have hyk' := congrFun hk' i
        rw [Function.update_self] at hyk'
        rw [Function.update_self, hyk']
        cases a' i <;> rfl
      · have hyi := congrFun hk' i
        rw [Function.update_of_ne hik'] at hyi
        rw [Function.update_of_ne hik', hyi]
    have hsyn' : hammingSyndrome d a' =
        fun j => hammingSyndrome d y j + (if finToBits d k' j then 1 else 0) := by
      conv_lhs => rw [hupd]
      exact hammingSyndrome_update y k'
    have hbool_zmod : ∀ (b₁ b₂ : Bool) (z : ZMod 2),
        z + (if b₁ = true then (1 : ZMod 2) else 0) = 0 →
        (if b₂ = true then (1 : ZMod 2) else 0) = z → b₁ = b₂ := by
      decide
    have hbits_eq : finToBits d k' = finToBits d k := by
      funext j
      have hj0 := congrFun (ha'0.symm.trans hsyn') j
      exact hbool_zmod _ _ (hammingSyndrome d y j) hj0.symm (hcol_bits y j)
    have hk_eq : k' = k := (finEquivBits d).injective hbits_eq
    rw [hupd, hk_eq]
  refine ⟨hpart, ?_⟩
  have hbij : (hammingCode d).card * 2 ^ d = Fintype.card (Cube (2 ^ d)) := by
    let P := (hammingCode d) ×ˢ (Finset.univ : Finset (Fin (2 ^ d)))
    have hPcard : P.card = (hammingCode d).card * 2 ^ d := by simp [P]
    rw [← hPcard]
    refine Finset.card_bij (fun p _ => Function.update p.1 p.2 (!(p.1 p.2))) ?_ ?_ ?_
    · intro p _; exact Finset.mem_univ _
    · rintro ⟨a₁, k₁⟩ hp1 ⟨a₂, k₂⟩ hp2 heq
      have ha1 : a₁ ∈ hammingCode d := (Finset.mem_product.mp hp1).1
      have ha2 : a₂ ∈ hammingCode d := (Finset.mem_product.mp hp2).1
      let y := Function.update a₁ k₁ (!(a₁ k₁))
      have hy1 : y ∈ unitHammingSphere (2 ^ d) a₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k₁, rfl⟩
      have hy2 : y ∈ unitHammingSphere (2 ^ d) a₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k₂, heq⟩
      obtain ⟨a0, _, huniq⟩ := hpart y
      have ha12 : a₁ = a₂ := (huniq a₁ ⟨ha1, hy1⟩).trans (huniq a₂ ⟨ha2, hy2⟩).symm
      subst ha12
      have hk12 : k₁ = k₂ := update_eq_self_cancel rfl heq
      rw [hk12]
    · intro y _
      obtain ⟨a, ⟨ha_code, hy_sph⟩, _⟩ := hpart y
      rcases (Finset.mem_filter.mp hy_sph).2 with ⟨k, hk⟩
      exact ⟨(a, k), Finset.mem_product.mpr ⟨ha_code, Finset.mem_univ k⟩, hk.symm⟩
  simpa [Fintype.card_bool, Fintype.card_fin] using hbij

/-- Explicit CNF formula `ϕ_a` computing membership in `unitHammingSphere D a`. -/
def sphereCNF {D : Nat} (a : Cube D) : CNF D :=
  let atLeastOne : Clause D := (Finset.univ : Finset (Fin D)).image fun i => ⟨i, !(a i)⟩
  let pairs : Finset (Fin D × Fin D) :=
    Finset.univ.filter fun p : Fin D × Fin D => p.1.val < p.2.val
  let atMostOne : CNF D := pairs.image fun p => ({⟨p.1, a p.1⟩, ⟨p.2, a p.2⟩} : Clause D)
  insert atLeastOne atMostOne

/-- **`Hir17` Fact 18:** `ϕ_a` computes `y ∈ S_a` and has size at most `D²` for `D ≥ 1`. -/
theorem hir17_fact_18_sphere_cnf {D : Nat} (hD : 1 ≤ D) (a : Cube D) :
    (sphereCNF a).card ≤ D ^ 2 ∧
    ∀ y : Cube D, cnfEval (sphereCNF a) y = true ↔ y ∈ unitHammingSphere D a := by
  let pairs : Finset (Fin D × Fin D) :=
    Finset.univ.filter fun p : Fin D × Fin D => p.1.val < p.2.val
  have hcard_pairs : pairs.card * 2 ≤ D * (D - 1) := by
    let offDiag := Finset.univ.filter fun p : Fin D × Fin D => p.1 ≠ p.2
    let swapPairs := pairs.image fun p => (p.2, p.1)
    have hdisj : Disjoint pairs swapPairs := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp2 with ⟨q, hq, hqp⟩
      have h1 : p.1.val < p.2.val := (Finset.mem_filter.mp hp1).2
      have h2 : q.1.val < q.2.val := (Finset.mem_filter.mp hq).2
      have h1q : p.1 = q.2 := (Prod.mk.inj hqp.symm).1
      have h2q : p.2 = q.1 := (Prod.mk.inj hqp.symm).2
      rw [h1q, h2q] at h1
      omega
    have hsub : pairs ∪ swapPairs ⊆ offDiag := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · have hlt := (Finset.mem_filter.mp hp1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt⟩
      · rcases Finset.mem_image.mp hp2 with ⟨q, hq, rfl⟩
        have hlt : q.1.val < q.2.val := (Finset.mem_filter.mp hq).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by
          dsimp only at h; rw [h] at hlt; exact Nat.lt_irrefl _ hlt⟩
    have hswap_card : swapPairs.card = pairs.card :=
      Finset.card_image_of_injective pairs fun a b h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Prod.ext h2 h1
    have hoff_card : offDiag.card = D * (D - 1) := by
      let diag := Finset.univ.filter fun p : Fin D × Fin D => p.1 = p.2
      have hdiag : diag.card = D := by
        have hbij : diag.card = (Finset.univ : Finset (Fin D)).card := by
          refine Finset.card_bij (s := diag) (t := (Finset.univ : Finset (Fin D)))
            (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb h => by
              have ha' : a.1 = a.2 := (Finset.mem_filter.mp ha).2
              have hb' : b.1 = b.2 := (Finset.mem_filter.mp hb).2
              exact Prod.ext h (ha'.symm.trans (h ▸ hb')))
            (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        exact hbij.trans (Fintype.card_fin D)
      have hpart : diag.card + offDiag.card =
          (Finset.univ : Finset (Fin D × Fin D)).card :=
        Finset.card_filter_add_card_filter_not (fun p : Fin D × Fin D => p.1 = p.2)
      have htot : (Finset.univ : Finset (Fin D × Fin D)).card = D * D := by
        simp [Fintype.card_prod]
      rw [hdiag, htot] at hpart
      have hmul : D * D - D = D * (D - 1) := by
        cases D with | zero => omega | succ m => simp [Nat.mul_succ]
      omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hswap_card, hoff_card] at hle
    omega
  have hcard_cnf : (sphereCNF a).card ≤ D ^ 2 := by
    have hpairs_eq : (Finset.univ.filter fun p : Fin D × Fin D => p.1.val < p.2.val) = pairs := rfl
    have h1 : (sphereCNF a).card ≤ 1 + pairs.card := by
      dsimp only [sphereCNF]
      rw [hpairs_eq]
      have h2 := Finset.card_image_le
        (f := fun p : Fin D × Fin D => ({⟨p.1, a p.1⟩, ⟨p.2, a p.2⟩} : Clause D)) (s := pairs)
      exact (Finset.card_insert_le _ _).trans (by omega)
    have hD2 : 2 + D * (D - 1) ≤ 2 * (D ^ 2) := by
      cases D with
      | zero => omega
      | succ m =>
          have hpow : (m + 1) ^ 2 = (m + 1) * (m + 1) := Nat.pow_two _
          rw [hpow, Nat.add_sub_cancel]
          nlinarith
    omega
  refine ⟨hcard_cnf, fun y => ?_⟩
  rw [cnfEval_eq_true_iff]
  constructor
  · intro h
    have h1 : clauseHolds y ((Finset.univ : Finset (Fin D)).image fun i => ⟨i, !(a i)⟩) := by
      dsimp only [sphereCNF] at h
      exact h _ (Finset.mem_insert_self _ _)
    obtain ⟨l, hl, hly⟩ := h1
    rcases Finset.mem_image.mp hl with ⟨k, _, rfl⟩
    have hyk : y k ≠ a k := by
      change y k = !(a k) at hly
      rw [hly]; cases a k <;> decide
    have huniq : ∀ j : Fin D, j ≠ k → y j = a j := by
      intro j hjk
      by_contra hne
      have hpair : ∀ (i₁ i₂ : Fin D), i₁.val < i₂.val → y i₁ ≠ a i₁ → y i₂ ≠ a i₂ → False := by
        intro i₁ i₂ hlt hn1 hn2
        have hmem_pair : ({⟨i₁, a i₁⟩, ⟨i₂, a i₂⟩} : Clause D) ∈ sphereCNF a := by
          dsimp only [sphereCNF]
          exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
        obtain ⟨l', hl', hl'y⟩ := h _ hmem_pair
        rcases Finset.mem_insert.mp hl' with rfl | hl'2
        · exact hn1 hl'y
        · rcases Finset.mem_singleton.mp hl'2 with rfl
          exact hn2 hl'y
      rcases lt_or_gt_of_ne (fun he => hjk (Fin.ext he)) with hlt | hgt
      · exact hpair j k hlt hne hyk
      · exact hpair k j hgt hyk hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, funext fun j => ?_⟩
    by_cases hjk : j = k
    · subst hjk; simp [Function.update_self]
      cases hya : y j <;> cases ha : a j <;> simp_all
    · rw [Function.update_of_ne hjk, huniq j hjk]
  · intro hy C hC
    rcases (Finset.mem_filter.mp hy).2 with ⟨k, rfl⟩
    rcases Finset.mem_insert.mp hC with rfl | hC'
    · refine ⟨⟨k, !(a k)⟩, Finset.mem_image_of_mem _ (Finset.mem_univ k), ?_⟩
      simp [Function.update_self]
    · rcases Finset.mem_image.mp hC' with ⟨⟨i₁, i₂⟩, hp, rfl⟩
      have hne : i₁ ≠ i₂ := fun h => by
        have hlt := (Finset.mem_filter.mp hp).2
        rw [h] at hlt
        exact Nat.lt_irrefl _ hlt
      by_cases hi1 : i₁ = k
      · have hi2 : i₂ ≠ k := fun h => hne (hi1.trans h.symm)
        refine ⟨⟨i₂, a i₂⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        simp [Function.update_of_ne hi2]
      · refine ⟨⟨i₁, a i₁⟩, Finset.mem_insert_self _ _, ?_⟩
        simp [Function.update_of_ne hi1]

/-- Single clause `C_a^g` agreeing with `g : Cube D → Bool` on `unitHammingSphere D a`. -/
def sphereClause {D : Nat} (g : Cube D → Bool) (a : Cube D) : Clause D :=
  ((Finset.univ : Finset (Fin D)).filter fun i =>
    g (Function.update a i (!(a i))) = true).image fun i => ⟨i, !(a i)⟩

/-- **`Hir17` Fact 19:** `C_a^g` agrees identically with `g` on every `y ∈ S_a`. -/
theorem hir17_fact_19_sphere_clause {D : Nat} (g : Cube D → Bool) (a : Cube D)
    {y : Cube D} (hy : y ∈ unitHammingSphere D a) :
    clauseEval (sphereClause g a) y = g y := by
  rcases (Finset.mem_filter.mp hy).2 with ⟨k, rfl⟩
  rw [Bool.eq_iff_iff, clauseEval_eq_true_iff]
  constructor
  · intro h
    obtain ⟨l, hl, hly⟩ := h
    rcases Finset.mem_image.mp hl with ⟨i, hi, rfl⟩
    have hik : i = k := by
      by_contra hne
      rw [Function.update_of_ne hne] at hly
      cases ha : a i <;> simp [ha] at hly
    subst hik
    exact (Finset.mem_filter.mp hi).2
  · intro hg
    refine ⟨⟨k, !(a k)⟩, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩), ?_⟩
    simp [Function.update_self]

private def liftLit {D n : Nat} (e : Fin D ⊕ Fin (n - D) ≃ Fin n) :
    Lit D ⊕ Lit (n - D) → Lit n
  | .inl l => ⟨e (.inl l.var), l.val⟩
  | .inr l => ⟨e (.inr l.var), l.val⟩

private def liftClauseLeft {D n : Nat} (e : Fin D ⊕ Fin (n - D) ≃ Fin n) (C : Clause D) : Clause n :=
  C.image fun l => ⟨e (.inl l.var), l.val⟩

private def liftCNFLeft {D n : Nat} (e : Fin D ⊕ Fin (n - D) ≃ Fin n) (F : CNF D) : CNF n :=
  F.image (liftClauseLeft e)

private theorem cnfEval_liftCNFLeft {D n : Nat} (e : Fin D ⊕ Fin (n - D) ≃ Fin n)
    (F : CNF D) (x : Cube n) :
    cnfEval (liftCNFLeft e F) x = cnfEval F (fun i => x (e (.inl i))) := by
  simp only [cnfEval, decide_eq_decide]
  constructor
  · intro h C hC
    obtain ⟨l', hl', hl'x⟩ := h (liftClauseLeft e C) (Finset.mem_image_of_mem _ hC)
    rcases Finset.mem_image.mp hl' with ⟨l, hlC, rfl⟩
    exact ⟨l, hlC, hl'x⟩
  · intro h C' hC'
    rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
    obtain ⟨l, hlC, hlx⟩ := h C hC
    exact ⟨⟨e (.inl l.var), l.val⟩, Finset.mem_image_of_mem _ hlC, hlx⟩

private theorem lupanov_arith_aux : ∀ n : Nat, 4 ≤ n → n ^ 2 ≤ 8 * 2 ^ ((n + 1) / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro hn
      by_cases h6 : n < 6
      · interval_cases n <;> decide
      by_cases h8 : n < 8
      · interval_cases n <;> decide
      · have ih' := ih (n - 2) (by omega) (by omega)
        have hsub : (n - 2 + 1) / 2 + 1 = (n + 1) / 2 := by omega
        have hpow : 2 ^ ((n + 1) / 2) = 2 * 2 ^ ((n - 2 + 1) / 2) := by
          rw [← hsub, Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        have hsq : n ^ 2 = (n - 2) ^ 2 + 4 * n - 4 := by
          have : n = (n - 2) + 2 := by omega
          conv_lhs => rw [this]
          ring_nf
          omega
        have h2p : 8 * (n - 2) ^ 2 ≥ 8 * 4 := by
          have hn2 : 4 ≤ n - 2 := by omega
          nlinarith
        have hlin : 4 * n ≤ 8 * 2 ^ ((n - 2 + 1) / 2) + 4 := by
          have hn2 : 6 ≤ n - 2 := by omega
          have hsub_n : n = (n - 2) + 2 := by omega
          have h1 : 4 * n ≤ (n - 2) ^ 2 + 4 := by
            conv_lhs => rw [hsub_n]
            nlinarith
          omega
        omega

/-- **`Hir17` Lemma 16 (Lupanov Depth-3 Formula Upper Bound, `[Hir17-E1]` Repaired):**
For every `n ≥ 4` and every Boolean function `f : Cube n → Bool`,
`L_3(f) · n ≤ 2^{n + 3}`, hence `L_3(f) ≤ 2^{n + 3} / n`. -/
theorem hir17_lemma_16_lupanov_depth3 {n : Nat} (hn : 4 ≤ n) (f : Cube n → Bool) :
    L3 f * n ≤ 2 ^ (n + 3) ∧ (L3 f : ℝ) ≤ (2 ^ (n + 3) : ℝ) / (n : ℝ) := by
  let d := Nat.log 2 (n / 2)
  let D := 2 ^ d
  have hn2 : 2 ≤ n / 2 := by omega
  have hD_le : D ≤ n / 2 := Nat.pow_log_le_self 2 (by omega)
  have hD_lt : n / 2 < 2 * D := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n / 2)
    simpa [d, D, Nat.pow_succ, Nat.mul_comm] using this
  have hD_pos : 1 ≤ D := Nat.pow_pos (by decide)
  have hDn : D ≤ n := by omega
  have h4D : n < 4 * D := by omega
  let e : Fin D ⊕ Fin (n - D) ≃ Fin n :=
    { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun j => ⟨D + j.val, by omega⟩)
      invFun := fun k => if hk : k.val < D then .inl ⟨k.val, hk⟩ else .inr ⟨k.val - D, by omega⟩
      left_inv := fun s => by
        rcases s with i | j
        · simp [i.isLt]
        · have hj : ¬ D + j.val < D := by omega
          simp [hj]
      right_inv := fun k => by
        by_cases hk : k.val < D
        · simp [hk]
        · simp only [hk, ↓reduceDIte, Sum.elim_inr]
          ext; dsimp; omega }
  let splitY (x : Cube n) : Cube D := fun i => x (e (.inl i))
  let splitZ (x : Cube n) : Cube (n - D) := fun j => x (e (.inr j))
  let joinYZ (y : Cube D) (z : Cube (n - D)) : Cube n :=
    fun k => match e.symm k with | .inl i => y i | .inr j => z j
  have hjoin_split : ∀ x : Cube n, joinYZ (splitY x) (splitZ x) = x := by
    intro x
    funext k
    dsimp only [joinYZ, splitY, splitZ]
    cases h : e.symm k with
    | inl i =>
        have hk : k = e (.inl i) := by rw [← h, Equiv.apply_symm_apply]
        rw [hk]
    | inr j =>
        have hk : k = e (.inr j) := by rw [← h, Equiv.apply_symm_apply]
        rw [hk]
  let mkCNF (a : Cube D) : CNF n :=
    let base := liftCNFLeft e (sphereCNF a)
    let rest := (Finset.univ : Finset (Cube (n - D))).image fun w =>
      liftClauseLeft e (sphereClause (fun y => f (joinYZ y w)) a) ∪
        ((Finset.univ : Finset (Fin (n - D))).image fun j => ⟨e (.inr j), !(w j)⟩)
    base ∪ rest
  let Ψ : Depth3Formula n := (hammingCode d).toList.map mkCNF
  have hev : ∀ x : Cube n, d3Eval Ψ x = f x := by
    intro x
    obtain ⟨a₀, ⟨ha₀_code, ha₀_sph⟩, _⟩ := (hir17_fact_17_sphere_partition d).1 (splitY x)
    have hrest_iff : ∀ a ∈ hammingCode d,
        cnfEval (mkCNF a) x = true ↔ splitY x ∈ unitHammingSphere D a ∧ f x = true := by
      intro a _
      dsimp only [mkCNF]
      rw [cnfEval_eq_true_iff]
      simp only [cnfHolds, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hbase : cnfEval (liftCNFLeft e (sphereCNF a)) x = true := by
          rw [cnfEval_eq_true_iff]
          intro C hC
          exact h C (Or.inl hC)
        rw [cnfEval_liftCNFLeft, (hir17_fact_18_sphere_cnf hD_pos a).2] at hbase
        refine ⟨hbase, ?_⟩
        let w := splitZ x
        have hcw := h _ (Or.inr ⟨w, rfl⟩)
        rcases hcw with ⟨l, hl, hlx⟩
        rcases Finset.mem_union.mp hl with hlL | hlR
        · rcases Finset.mem_image.mp hlL with ⟨l', hl'C, rfl⟩
          have hcl : clauseEval (sphereClause (fun y => f (joinYZ y w)) a) (splitY x) = true := by
            rw [clauseEval_eq_true_iff]
            exact ⟨l', hl'C, hlx⟩
          rw [hir17_fact_19_sphere_clause _ a hbase] at hcl
          simpa [w, splitY, hjoin_split x] using hcl
        · rcases Finset.mem_image.mp hlR with ⟨j, _, rfl⟩
          change splitZ x j = !(w j) at hlx
          dsimp only [w] at hlx
          cases hzj : splitZ x j <;> simp [hzj] at hlx
      · rintro ⟨hsph, hfx⟩ C (hCbase | ⟨w, rfl⟩)
        · have hbase : cnfEval (liftCNFLeft e (sphereCNF a)) x = true := by
            rw [cnfEval_liftCNFLeft, (hir17_fact_18_sphere_cnf hD_pos a).2]
            exact hsph
          exact (cnfEval_eq_true_iff _ _).mp hbase C hCbase
        · by_cases hw : splitZ x = w
          · subst hw
            have hcl : clauseEval (sphereClause (fun y => f (joinYZ y (splitZ x))) a)
                (splitY x) = true := by
              rw [hir17_fact_19_sphere_clause _ a hsph, hjoin_split x]
              exact hfx
            obtain ⟨l', hl'C, hl'x⟩ := (clauseEval_eq_true_iff _ _).mp hcl
            exact ⟨⟨e (.inl l'.var), l'.val⟩,
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl'C), hl'x⟩
          · have hex_j : ∃ j : Fin (n - D), splitZ x j ≠ w j := by
              by_contra hnone
              push Not at hnone
              exact hw (funext hnone)
            obtain ⟨j, hj⟩ := hex_j
            refine ⟨⟨e (.inr j), !(w j)⟩,
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), ?_⟩
            change splitZ x j = !(w j)
            cases hzx : splitZ x j <;> cases hwx : w j <;> simp_all
    cases hfx : f x
    · rw [← Bool.not_eq_true]
      intro h
      rcases List.any_eq_true.mp h with ⟨F, hF, hFx⟩
      rcases List.mem_map.mp hF with ⟨a, ha, rfl⟩
      have hfx' := ((hrest_iff a (Finset.mem_toList.mp ha)).mp hFx).2
      rw [hfx] at hfx'
      cases hfx'
    · refine List.any_eq_true.mpr ⟨mkCNF a₀, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨a₀, Finset.mem_toList.mpr ha₀_code, rfl⟩
      · exact (hrest_iff a₀ ha₀_code).mpr ⟨ha₀_sph, hfx⟩
  have hmk_card : ∀ a : Cube D, (mkCNF a).card ≤ D ^ 2 + 2 ^ (n - D) := by
    intro a
    dsimp only [mkCNF]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (Finset.card_image_le).trans (hir17_fact_18_sphere_cnf hD_pos a).1
    · refine (Finset.card_image_le).trans ?_
      simp [Fintype.card_bool, Fintype.card_fin]
  have hΨ_size : d3Size Ψ ≤ (hammingCode d).card * (D ^ 2 + 2 ^ (n - D)) := by
    dsimp only [d3Size, Ψ]
    rw [List.map_map]
    calc
      ((hammingCode d).toList.map fun a => (mkCNF a).card).sum
          ≤ ((hammingCode d).toList.map fun _ => D ^ 2 + 2 ^ (n - D)).sum := by
            refine List.Forall₂.sum_le_sum ?_
            rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
            intro a _
            exact hmk_card a
      _ = (hammingCode d).toList.length * (D ^ 2 + 2 ^ (n - D)) := by
            simp
      _ = (hammingCode d).card * (D ^ 2 + 2 ^ (n - D)) := by
            rw [Finset.length_toList]
  have hcode_mul := (hir17_fact_17_sphere_partition d).2
  have hbound_D : L3 f * n * D ≤ 2 ^ (n + 3) * D := by
    have h1 : L3 f ≤ (hammingCode d).card * (D ^ 2 + 2 ^ (n - D)) :=
      (L3_le_d3Size hev).trans hΨ_size
    have h2 : L3 f * n * D ≤ (hammingCode d).card * D * (D ^ 2 + 2 ^ (n - D)) * n := by
      have hm := Nat.mul_le_mul_right (D * n) h1
      nlinarith
    rw [hcode_mul] at h2
    have hterm1 : 2 ^ D * D ^ 2 * n ≤ 2 ^ (n + 2) * D := by
      have hpow_le : 2 ^ D * D ≤ 2 ^ (n / 2) * (n / 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hD_le) hD_le
      have hsq_aux : 2 ^ (n / 2) * n ^ 2 ≤ 8 * 2 ^ n := by
        have h := lupanov_arith_aux n hn
        have hmul := Nat.mul_le_mul_left (2 ^ (n / 2)) h
        have hexp : 2 ^ (n / 2) * 2 ^ ((n + 1) / 2) = 2 ^ n := by
          rw [← Nat.pow_add]; congr 1; omega
        nlinarith
      have hD_prod : 2 ^ D * D ^ 2 * n ≤ 4 * 2 ^ n * D := by
        have hstep : 2 ^ D * D * n ≤ 2 ^ (n / 2) * (n / 2) * n := by nlinarith
        have hn2_le : (n / 2) * n ≤ n ^ 2 / 2 := by
          have hdiv := Nat.div_mul_le_self n 2
          exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [Nat.pow_two]; nlinarith)
        have hstep2 : 2 ^ (n / 2) * (n / 2) * n ≤ 4 * 2 ^ n := by
          have h2le : 2 * ((n / 2) * n) ≤ n ^ 2 := by
            have hdiv := Nat.div_mul_le_self n 2
            nlinarith [Nat.pow_two n]
          have hmul := Nat.mul_le_mul_left (2 ^ (n / 2)) h2le
          have hpow2n : 2 * (2 ^ (n / 2) * (n / 2) * n) ≤ 8 * 2 ^ n := by
            calc
              2 * (2 ^ (n / 2) * (n / 2) * n) = 2 ^ (n / 2) * (2 * ((n / 2) * n)) := by ring
              _ ≤ 2 ^ (n / 2) * n ^ 2 := hmul
              _ ≤ 8 * 2 ^ n := hsq_aux
          omega
        nlinarith
      have hpow2 : 2 ^ (n + 2) = 4 * 2 ^ n := by
        rw [Nat.pow_add]; ring
      nlinarith
    have hterm2 : 2 ^ D * 2 ^ (n - D) * n ≤ 2 ^ (n + 2) * D := by
      have hexp : 2 ^ D * 2 ^ (n - D) = 2 ^ n := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hDn]
      rw [hexp]
      have hpow2 : 2 ^ (n + 2) = 4 * 2 ^ n := by
        rw [Nat.pow_add]; ring
      have h4D' : 2 ^ n * n ≤ 2 ^ n * (4 * D) := Nat.mul_le_mul_left (2 ^ n) h4D.le
      calc
        2 ^ n * n ≤ 2 ^ n * (4 * D) := h4D'
        _ = 2 ^ (n + 2) * D := by rw [hpow2]; ring
    have hsum : 2 ^ D * (D ^ 2 + 2 ^ (n - D)) * n =
        2 ^ D * D ^ 2 * n + 2 ^ D * 2 ^ (n - D) * n := by ring
    have htot : 2 ^ (n + 3) * D = 2 ^ (n + 2) * D + 2 ^ (n + 2) * D := by
      rw [Nat.pow_succ]; ring
    nlinarith
  have hnat : L3 f * n ≤ 2 ^ (n + 3) := Nat.le_of_mul_le_mul_right hbound_D hD_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hreal : (L3 f : ℝ) * (n : ℝ) ≤ (2 ^ (n + 3) : ℝ) := by exact_mod_cast hnat
  exact ⟨hnat, (le_div_iff₀ hn_pos).mpr hreal⟩

end LupanovDepth3

/-! ## Section 2: Universal CNF Approximator `Theorem 15` & `Claim 20` (`[Hir17-E4]`) -/

section UniversalCNFApprox

/-- Uniform support probability `Pr_{x ∼ f⁻¹(1)}[ϕ(x) = 1]`. -/
noncomputable def uniformSupportProb {n : Nat} (f : Cube n → Bool) (ϕ : CNF n) : ℝ :=
  if (Finset.univ.filter fun x : Cube n => f x = true).card = 0 then 0
  else ((Finset.univ.filter fun x : Cube n => cnfEval ϕ x = true ∧ f x = true).card : ℝ) /
    ((Finset.univ.filter fun x : Cube n => f x = true).card : ℝ)

/-- Elementary `r = 1/3` binomial quarter-tail bound:
for `n ≥ 4`, `∑_{j ≤ 2^{n-2}} C(2^n, j) ≤ 2^{2^n - 2^{n-4}}`. -/
theorem binom_quarter_tail_le {n : Nat} (hn : 4 ≤ n) :
    (∑ j ∈ Finset.range (2 ^ (n - 2) + 1), Nat.choose (2 ^ n) j : ℝ) ≤
      (2 : ℝ) ^ (2 ^ n - 2 ^ (n - 4)) := by
  let N := 2 ^ n
  let M := 2 ^ (n - 4)
  have hN16 : N = 16 * M := by
    have hexp : n = (n - 4) + 4 := by omega
    dsimp only [N, M]
    calc
      2 ^ n = 2 ^ ((n - 4) + 4) := by rw [← hexp]
      _ = 16 * 2 ^ (n - 4) := by rw [Nat.pow_add]; ring
  have hq : 2 ^ (n - 2) = 4 * M := by
    have hexp : n - 2 = (n - 4) + 2 := by omega
    dsimp only [M]
    calc
      2 ^ (n - 2) = 2 ^ ((n - 4) + 2) := by rw [← hexp]
      _ = 4 * 2 ^ (n - 4) := by rw [Nat.pow_add]; ring
  have hN_ge : M ≤ N := by omega
  have hsum_bin : ∑ j ∈ Finset.range (2 ^ (n - 2) + 1),
      ((Nat.choose N j : ℝ) * (1 / 3 : ℝ) ^ (4 * M)) ≤
      ∑ j ∈ Finset.range (N + 1), ((Nat.choose N j : ℝ) * (1 / 3 : ℝ) ^ j * (1 : ℝ) ^ (N - j)) := by
    calc
      ∑ j ∈ Finset.range (2 ^ (n - 2) + 1), ((Nat.choose N j : ℝ) * (1 / 3 : ℝ) ^ (4 * M))
          ≤ ∑ j ∈ Finset.range (2 ^ (n - 2) + 1),
              ((Nat.choose N j : ℝ) * (1 / 3 : ℝ) ^ j * (1 : ℝ) ^ (N - j)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_le : j ≤ 4 * M := by
              have := Finset.mem_range.mp hj
              omega
            have hpow : (1 / 3 : ℝ) ^ (4 * M) ≤ (1 / 3 : ℝ) ^ j :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hj_le
            simpa using mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (N + 1),
            ((Nat.choose N j : ℝ) * (1 / 3 : ℝ) ^ j * (1 : ℝ) ^ (N - j)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro j hj
            rw [Finset.mem_range] at hj ⊢
            omega
  have hadd : ∑ j ∈ Finset.range (N + 1),
      ((Nat.choose N j : ℝ) * (1 / 3 : ℝ) ^ j * (1 : ℝ) ^ (N - j)) = (4 / 3 : ℝ) ^ N := by
    have h := add_pow (1 / 3 : ℝ) (1 : ℝ) N
    norm_num at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hadd, ← Finset.sum_mul] at hsum_bin
  have hpow_pos : (0 : ℝ) < (1 / 3 : ℝ) ^ (4 * M) := by positivity
  have hbound1 : (∑ j ∈ Finset.range (2 ^ (n - 2) + 1), (Nat.choose N j : ℝ)) ≤
      (4 / 3 : ℝ) ^ N / (1 / 3 : ℝ) ^ (4 * M) :=
    (le_div_iff₀ hpow_pos).mpr hsum_bin
  have hsimp : (4 / 3 : ℝ) ^ N / (1 / 3 : ℝ) ^ (4 * M) =
      (2 : ℝ) ^ (N - M) * ((256 / 729 : ℝ) ^ (2 * M) * (2 : ℝ) ^ M) := by
    rw [hN16]
    have hsub : 16 * M - M = 15 * M := by omega
    rw [hsub]
    have h1 : (4 / 3 : ℝ) ^ (16 * M) / (1 / 3 : ℝ) ^ (4 * M) =
        ((4 / 3 : ℝ) ^ 16 / (1 / 3 : ℝ) ^ 4) ^ M := by
      rw [pow_mul, pow_mul, ← div_pow]
    have h2 : (4 / 3 : ℝ) ^ 16 / (1 / 3 : ℝ) ^ 4 = 2 ^ 15 * ((256 / 729 : ℝ) ^ 2 * 2) := by
      norm_num
    rw [h1, h2]
    simp only [mul_pow, ← pow_mul]
  have htail_le1 : (256 / 729 : ℝ) ^ (2 * M) * (2 : ℝ) ^ M ≤ 1 := by
    have hbase : (256 / 729 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) := by norm_num
    calc
      (256 / 729 : ℝ) ^ (2 * M) * (2 : ℝ) ^ M
          = ((256 / 729 : ℝ) ^ 2) ^ M * (2 : ℝ) ^ M := by rw [pow_mul]
      _ ≤ (1 / 2 : ℝ) ^ M * (2 : ℝ) ^ M :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hbase M) (by positivity)
      _ = ((1 / 2 : ℝ) * 2) ^ M := by rw [← mul_pow]
      _ = 1 := by norm_num
  have hfinal : (∑ j ∈ Finset.range (2 ^ (n - 2) + 1), (Nat.choose N j : ℝ)) ≤ (2 : ℝ) ^ (N - M) := by
    calc
      (∑ j ∈ Finset.range (2 ^ (n - 2) + 1), (Nat.choose N j : ℝ))
          ≤ (4 / 3 : ℝ) ^ N / (1 / 3 : ℝ) ^ (4 * M) := hbound1
      _ = (2 : ℝ) ^ (N - M) * ((256 / 729 : ℝ) ^ (2 * M) * (2 : ℝ) ^ M) := hsimp
      _ ≤ (2 : ℝ) ^ (N - M) * 1 := mul_le_mul_of_nonneg_left htail_le1 (by positivity)
      _ = (2 : ℝ) ^ (N - M) := mul_one _
  simpa [N, M] using hfinal

/-- **`Hir17` Claim 20:** For any `n ≥ 4`, any CNF `ϕ : CNF n`, and any `ε ∈ (0, 1]`, at most a
`2^{-ε · 2^{n-4}}` fraction of all `2^{2^n}` Boolean functions `f : Cube n → Bool` are
approximated by `ϕ` with one-sided error and advantage `≥ ε`. -/
theorem hir17_claim_20 {n : Nat} (hn : 4 ≤ n) (ϕ : CNF n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((Finset.univ.filter fun f : Cube n → Bool =>
      IsOneSidedCNF f ϕ ∧ (∃ x1, f x1 = true) ∧ ε ≤ uniformSupportProb f ϕ).card : ℝ) ≤
      (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (-(ε * (2 : ℝ) ^ (n - 4))) := by
  let bad := Finset.univ.filter fun f : Cube n → Bool =>
    IsOneSidedCNF f ϕ ∧ (∃ x1, f x1 = true) ∧ ε ≤ uniformSupportProb f ϕ
  let A := Finset.univ.filter fun x : Cube n => cnfEval ϕ x = true
  by_cases hA_gt : ε * (2 : ℝ) ^ (n - 2) < (A.card : ℝ)
  · have hsub_count : bad.card ≤ 2 ^ (2 ^ n - A.card) := by
      have hsub : bad ⊆ Finset.univ.filter fun f : Cube n → Bool => ∀ x ∈ A, f x = true := by
        intro f hf
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx =>
          (Finset.mem_filter.mp hf).2.1 x (Finset.mem_filter.mp hx).2⟩
      refine (Finset.card_le_card hsub).trans ?_
      let F := Finset.univ.filter fun f : Cube n → Bool => ∀ x ∈ A, f x = true
      have hbij : F.card = Fintype.card (↥(Aᶜ) → Bool) := by
        refine Finset.card_bij (fun f _ (x : ↥(Aᶜ)) => f x.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro f₁ hf₁ f₂ hf₂ heq
          funext x
          by_cases hx : x ∈ A
          · exact ((Finset.mem_filter.mp hf₁).2 x hx).trans
              ((Finset.mem_filter.mp hf₂).2 x hx).symm
          · exact congrFun heq ⟨x, Finset.mem_compl.mpr hx⟩
        · intro g _
          refine ⟨fun x => if hx : x ∈ A then true else g ⟨x, Finset.mem_compl.mpr hx⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by simp [hx]⟩, ?_⟩
          funext ⟨x, hx⟩
          have hnot : x ∉ A := Finset.mem_compl.mp hx
          simp [hnot]
      rw [hbij, Fintype.card_fun, Fintype.card_coe, Finset.card_compl,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hA_le : A.card ≤ 2 ^ n := by
      simpa [Fintype.card_bool, Fintype.card_fin] using Finset.card_le_univ A
    have hcast : (bad.card : ℝ) ≤ (2 : ℝ) ^ (2 ^ n - A.card) := by exact_mod_cast hsub_count
    have hexp_eq : (2 : ℝ) ^ (2 ^ n - A.card) =
        (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (-(A.card : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ), Nat.cast_sub hA_le, sub_eq_add_neg,
        Real.rpow_add (by norm_num), Real.rpow_natCast]
    have hexp_le : -(A.card : ℝ) ≤ -(ε * (2 : ℝ) ^ (n - 4)) := by
      have h24 : (2 : ℝ) ^ (n - 4) ≤ (2 : ℝ) ^ (n - 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    calc
      (bad.card : ℝ) ≤ (2 : ℝ) ^ (2 ^ n - A.card) := hcast
      _ = (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (-(A.card : ℝ)) := hexp_eq
      _ ≤ (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (-(ε * (2 : ℝ) ^ (n - 4))) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) (by positivity)
  · have hA_le : (A.card : ℝ) ≤ ε * (2 : ℝ) ^ (n - 2) := le_of_not_gt hA_gt
    have hsub : bad ⊆ Finset.univ.filter fun f : Cube n → Bool =>
        (Finset.univ.filter fun x : Cube n => f x = true).card ≤ 2 ^ (n - 2) := by
      intro f hf
      obtain ⟨h1, ⟨x1, hx1⟩, hprob⟩ := (Finset.mem_filter.mp hf).2
      let S := Finset.univ.filter fun x : Cube n => f x = true
      have hSne : 0 < S.card := Finset.card_pos.mpr ⟨x1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩⟩
      have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSne
      have hfilt_eq : Finset.univ.filter (fun x : Cube n => cnfEval ϕ x = true ∧ f x = true) = A := by
        ext x
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        exact h1 x
      have hprob' : ε ≤ (A.card : ℝ) / (S.card : ℝ) := by
        simpa only [uniformSupportProb, S, hSne.ne', ↓reduceIte, hfilt_eq] using hprob
      have hS_leR : (S.card : ℝ) ≤ (2 : ℝ) ^ (n - 2) := by
        have hmul : ε * (S.card : ℝ) ≤ (A.card : ℝ) := (le_div_iff₀ hSpos).mp hprob'
        exact le_of_mul_le_mul_left (hmul.trans hA_le) hε0
      have hS_le : S.card ≤ 2 ^ (n - 2) := by exact_mod_cast hS_leR
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_le⟩
    have hcount_eq : (Finset.univ.filter fun f : Cube n → Bool =>
        (Finset.univ.filter fun x : Cube n => f x = true).card ≤ 2 ^ (n - 2)).card =
        ∑ j ∈ Finset.range (2 ^ (n - 2) + 1), Nat.choose (2 ^ n) j := by
      let part (j : Nat) : Finset (Cube n → Bool) :=
        Finset.univ.filter fun f : Cube n → Bool =>
          (Finset.univ.filter fun x : Cube n => f x = true).card = j
      have hbi : Finset.univ.filter (fun f : Cube n → Bool =>
          (Finset.univ.filter fun x : Cube n => f x = true).card ≤ 2 ^ (n - 2)) =
          (Finset.range (2 ^ (n - 2) + 1)).biUnion part := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, part]
        exact ⟨fun h => ⟨_, by omega, rfl⟩, fun ⟨j, hj, hfeq⟩ => by omega⟩
      have hdisj : Set.PairwiseDisjoint (Finset.range (2 ^ (n - 2) + 1) : Set Nat) part := by
        intro a _ b _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro f ha hb
        exact hne ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
      rw [hbi, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hbij : (part j).card = (Finset.powersetCard j (Finset.univ : Finset (Cube n))).card := by
        refine Finset.card_bij (fun f _ => Finset.univ.filter fun x : Cube n => f x = true) ?_ ?_ ?_
        · intro f hf
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
        · intro f₁ _ f₂ _ heq
          funext x
          have hmem : x ∈ Finset.univ.filter (fun y => f₁ y = true) ↔
              x ∈ Finset.univ.filter (fun y => f₂ y = true) := by rw [heq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          cases h1' : f₁ x <;> cases h2' : f₂ x <;> rw [h1', h2'] at hmem <;> simp_all
        · intro S hS
          refine ⟨fun x => decide (x ∈ S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have heq : Finset.univ.filter (fun x : Cube n => decide (x ∈ S) = true) = S := by
              ext x; simp
            rw [heq]
            exact (Finset.mem_powersetCard.mp hS).2
          · ext x; simp
      rw [hbij, Finset.card_powersetCard, Finset.card_univ]
      simp [Cube, Fintype.card_bool, Fintype.card_fin]
    have hcast : (bad.card : ℝ) ≤ (2 : ℝ) ^ (2 ^ n - 2 ^ (n - 4)) := by
      have h1 : (bad.card : ℝ) ≤
          (∑ j ∈ Finset.range (2 ^ (n - 2) + 1), Nat.choose (2 ^ n) j : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans_eq hcount_eq
      exact h1.trans (binom_quarter_tail_le hn)
    have hexp_eq : (2 : ℝ) ^ (2 ^ n - 2 ^ (n - 4)) =
        (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (-((2 ^ (n - 4) : Nat) : ℝ)) := by
      have hle : 2 ^ (n - 4) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      rw [← Real.rpow_natCast (2 : ℝ), Nat.cast_sub hle, sub_eq_add_neg,
        Real.rpow_add (by norm_num), Real.rpow_natCast]
    have hexp_le : -((2 ^ (n - 4) : Nat) : ℝ) ≤ -(ε * (2 : ℝ) ^ (n - 4)) := by
      have hle : ε * (2 : ℝ) ^ (n - 4) ≤ 1 * (2 : ℝ) ^ (n - 4) :=
        mul_le_mul_of_nonneg_right hε1 (by positivity)
      push_cast
      linarith
    calc
      (bad.card : ℝ) ≤ (2 : ℝ) ^ (2 ^ n - 2 ^ (n - 4)) := hcast
      _ = (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (-((2 ^ (n - 4) : Nat) : ℝ)) := hexp_eq
      _ ≤ (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (-(ε * (2 : ℝ) ^ (n - 4))) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) (by positivity)

/-- Non-tautological clause predicate: no variable appears both positively and negatively. -/
def IsNonTautClause {n : Nat} (C : Clause n) : Prop :=
  ∀ i : Fin n, ¬ (⟨i, true⟩ ∈ C ∧ ⟨i, false⟩ ∈ C)

/-- Strip all tautological clauses from a CNF formula `ϕ`. -/
noncomputable def stripTautCNF {n : Nat} (ϕ : CNF n) : CNF n :=
  ϕ.filter fun C => IsNonTautClause C

/-- `stripTautCNF ϕ` has the exact same evaluation as `ϕ` and `card ≤ ϕ.card`. -/
theorem stripTautCNF_spec {n : Nat} (ϕ : CNF n) :
    (stripTautCNF ϕ).card ≤ ϕ.card ∧
    (∀ C ∈ stripTautCNF ϕ, IsNonTautClause C) ∧
    (∀ x : Cube n, cnfEval (stripTautCNF ϕ) x = cnfEval ϕ x) := by
  refine ⟨Finset.card_filter_le _ _, fun C hC => (Finset.mem_filter.mp hC).2, fun x => ?_⟩
  simp only [cnfEval, decide_eq_decide]
  constructor
  · intro h C hC
    by_cases hnt : IsNonTautClause C
    · exact h C (Finset.mem_filter.mpr ⟨hC, hnt⟩)
    · dsimp only [IsNonTautClause] at hnt
      push Not at hnt
      obtain ⟨i, hiT, hiF⟩ := hnt
      cases hxi : x i
      · exact ⟨⟨i, false⟩, hiF, hxi⟩
      · exact ⟨⟨i, true⟩, hiT, hxi⟩
  · intro h C hC
    exact h C (Finset.mem_filter.mp hC).1

private def decodeNonTautClause {n : Nat} (v : Fin n → Fin 3) : Clause n :=
  (Finset.univ.filter fun i : Fin n => v i ≠ 0).image fun i =>
    ⟨i, decide (v i = 1)⟩

private theorem decodeNonTautClause_surj {n : Nat} {C : Clause n} (hnt : IsNonTautClause C) :
    ∃ v : Fin n → Fin 3, decodeNonTautClause v = C := by
  let v : Fin n → Fin 3 := fun i =>
    if ⟨i, true⟩ ∈ C then 1 else if ⟨i, false⟩ ∈ C then 2 else 0
  refine ⟨v, ?_⟩
  ext ⟨i, b⟩
  simp only [decodeNonTautClause, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hjb⟩
    simp only [Lit.mk.injEq] at hjb
    obtain ⟨rfl, rfl⟩ := hjb
    dsimp only [v] at hj ⊢
    by_cases hT : (⟨j, true⟩ : Lit n) ∈ C
    · simp [hT]
    · by_cases hF : (⟨j, false⟩ : Lit n) ∈ C
      · simp [hT, hF]
      · simp [hT, hF] at hj
  · intro hmem
    refine ⟨i, ?_, ?_⟩
    · dsimp only [v]
      cases b
      · by_cases hT : (⟨i, true⟩ : Lit n) ∈ C
        · exact False.elim (hnt i ⟨hT, hmem⟩)
        · simp [hT, hmem]
      · simp [hmem]
    · dsimp only [v]
      cases b
      · by_cases hT : (⟨i, true⟩ : Lit n) ∈ C
        · exact False.elim (hnt i ⟨hT, hmem⟩)
        · simp [hT, hmem]
      · simp [hmem]

/-- Counting non-tautological CNFs of size `1 ≤ |ϕ| ≤ s`: at most `3^{n s}` distinct CNFs. -/
private theorem card_nonempty_nonTautCNF_le {n s : Nat} (_hs : 1 ≤ s) :
    (Finset.univ.filter fun ϕ : CNF n =>
      1 ≤ ϕ.card ∧ ϕ.card ≤ s ∧ ∀ C ∈ ϕ, IsNonTautClause C).card ≤ 3 ^ (n * s) := by
  let Fset := Finset.univ.filter fun ϕ : CNF n =>
    1 ≤ ϕ.card ∧ ϕ.card ≤ s ∧ ∀ C ∈ ϕ, IsNonTautClause C
  let T := Fin s → (Fin n → Fin 3)
  have hTcard : Fintype.card T = 3 ^ (n * s) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]
  have hsurj : ∀ ϕ ∈ Fset, ∃ t : T, (Finset.univ.image fun j : Fin s =>
      decodeNonTautClause (t j)) = ϕ := by
    intro ϕ hϕ
    obtain ⟨h1, hle, hnt⟩ := (Finset.mem_filter.mp hϕ).2
    let L := ϕ.toList
    have hLlen : 1 ≤ L.length := by simpa [L] using h1
    have hLle : L.length ≤ s := by simpa [L] using hle
    have hL0 : 0 < L.length := by omega
    let pickClause (j : Fin s) : Clause n :=
      if hj : j.val < L.length then L[j.val]'hj else L[0]'hL0
    have hpick_mem : ∀ j : Fin s, pickClause j ∈ ϕ := fun j => by
      dsimp only [pickClause]
      split_ifs with hj
      · exact Finset.mem_toList.mp (List.getElem_mem hj)
      · exact Finset.mem_toList.mp (List.getElem_mem hL0)
    choose t ht using fun j : Fin s => decodeNonTautClause_surj (hnt (pickClause j) (hpick_mem j))
    refine ⟨t, ?_⟩
    ext C
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      rw [ht j]
      exact hpick_mem j
    · intro hC
      obtain ⟨j, hj, hCeq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hC)
      have hj_lt : j < s := lt_of_lt_of_le hj hLle
      refine ⟨⟨j, hj_lt⟩, ?_⟩
      rw [ht ⟨j, hj_lt⟩]
      dsimp only [pickClause]
      split_ifs with hj'
      · exact hCeq
      · exact False.elim (hj' hj)
  choose g hg using fun ϕ : Fset => hsurj ϕ.1 ϕ.2
  have hinj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    have ha := (hg a).symm
    have hb := (hg b).symm
    rw [hab] at ha
    exact ha.trans hb.symm
  calc
    Fset.card = Fintype.card Fset := (Fintype.card_coe Fset).symm
    _ ≤ Fintype.card T := Fintype.card_le_of_injective g hinj
    _ = 3 ^ (n * s) := hTcard

/-- **`Hir17` Theorem 15 (Tight Universal One-Sided CNF Approximator, `[Hir17-E4]` Repaired):**
1. For every `n ≥ 4` and every `f : Cube n → Bool` with `∃ x1, f x1 = true`, there exists `ε ∈ (0, 1]`
   and a CNF `ϕ` of size `≤ ε · 2^{n + 3} / n` approximating `f` with one-sided error and
   advantage `≥ ε`.
2. For every `n ≥ 11` (`[Hir17-E4]`), there exists a non-constant `f : Cube n → Bool` such that
   `(2^{n - 7} : ℝ) / n ≥ 1` and for EVERY `ε ∈ (0, 1]` and EVERY CNF `ϕ` approximating `f` with
   one-sided error and advantage `≥ ε`, `|ϕ| ≥ ε · 2^{n - 7} / n`. -/
theorem hir17_theorem_15_universal_cnf_approx :
    (∀ {n : Nat}, 4 ≤ n → ∀ f : Cube n → Bool, (∃ x1 : Cube n, f x1 = true) →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ ϕ : CNF n,
        IsOneSidedCNF f ϕ ∧ ε ≤ uniformSupportProb f ϕ ∧
        (ϕ.card : ℝ) ≤ ε * (2 ^ (n + 3) : ℝ) / (n : ℝ)) ∧
    (∀ {n : Nat}, 11 ≤ n →
      1 ≤ (2 ^ (n - 7) : ℝ) / (n : ℝ) ∧
      ∃ f : Cube n → Bool, IsNonConst f ∧
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ ϕ : CNF n,
          IsOneSidedCNF f ϕ → ε ≤ uniformSupportProb f ϕ →
          ε * (2 ^ (n - 7) : ℝ) / (n : ℝ) ≤ (ϕ.card : ℝ)) := by
  constructor
  · intro n hn f ⟨x1, hx1⟩
    by_cases hconst : ∀ x : Cube n, f x = true
    · refine ⟨1, zero_lt_one, le_rfl, ∅, fun _ _ => hconst _, ?_, ?_⟩
      · have hne : (Finset.univ.filter fun x : Cube n => f x = true).card ≠ 0 := by
          exact (Finset.card_pos.mpr ⟨x1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩⟩).ne'
        have heq : (Finset.univ.filter fun x : Cube n =>
            cnfEval (∅ : CNF n) x = true ∧ f x = true) =
            Finset.univ.filter fun x : Cube n => f x = true := by
          ext x; simp [cnfEval, cnfHolds]
        have hdiv : ((Finset.univ.filter fun x : Cube n => f x = true).card : ℝ) /
            ((Finset.univ.filter fun x : Cube n => f x = true).card : ℝ) = 1 :=
          div_self (Nat.cast_ne_zero.mpr hne)
        simp only [uniformSupportProb, hne, ↓reduceIte, heq, hdiv, le_rfl]
      · simp; positivity
    · push Not at hconst
      obtain ⟨x0, hx0⟩ := hconst
      have hx0f : f x0 = false := Bool.eq_false_iff.mpr hx0
      have hnc : IsNonConst f := ⟨⟨x0, hx0f⟩, ⟨x1, hx1⟩⟩
      let μ := unifDist (Support f)
      have : Nonempty (Support f) := ⟨⟨x1, hx1⟩⟩
      have hμProb := unifDist_isProbDist (Support f)
      obtain ⟨ϕ, _, h1ϕ, hmax_eq⟩ :=
        Depth3FormulaDualityCore.maxCorrPerSizeClass_attained
          (Depth3FormulaDualityCore.allCNF_classCovers f) hnc.2 μ
      have hD_pos : 0 < Depth3FormulaDualityCore.minMaxCorrPerSize f :=
        Depth3FormulaDualityCore.minMaxCorrPerSizeClass_pos
          (Depth3FormulaDualityCore.allCNF_classCovers f) hnc
      have hmax_pos : 0 < Depth3FormulaDualityCore.maxCorrPerSize f μ :=
        Depth3FormulaDualityCore.maxCorrPerSizeClass_pos
          (Depth3FormulaDualityCore.allCNF_classCovers f) hnc hμProb
      have hϕcard : 1 ≤ ϕ.card :=
        Depth3FormulaDualityCore.oneSidedCNF_nonempty_of_exists_false hnc.1 h1ϕ
      have hϕne : ϕ.card ≠ 0 := by omega
      have hthm6 := (hir17_theorem_6_duality hnc).1
      have hlup := (hir17_lemma_16_lupanov_depth3 hn f).2
      have hinv_le : (Depth3FormulaDualityCore.maxCorrPerSize f μ)⁻¹ ≤
          (2 ^ (n + 3) : ℝ) / (n : ℝ) := by
        have hD_le : Depth3FormulaDualityCore.minMaxCorrPerSize f ≤
            Depth3FormulaDualityCore.maxCorrPerSize f μ :=
          Depth3FormulaDualityCore.minMaxCorrPerSizeClass_le
            (Depth3FormulaDualityCore.allCNF_classCovers f) hnc hμProb
        have h1 : (Depth3FormulaDualityCore.maxCorrPerSize f μ)⁻¹ ≤
            (Depth3FormulaDualityCore.minMaxCorrPerSize f)⁻¹ :=
          (inv_le_inv₀ hmax_pos hD_pos).mpr hD_le
        exact h1.trans (hthm6.trans hlup)
      have hprob_eq : uniformSupportProb f ϕ =
          ∑ x : Support f, if cnfEval ϕ x.1 then μ x else 0 := by
        have hSpos : 0 < (Finset.univ.filter fun x : Cube n => f x = true).card :=
          Finset.card_pos.mpr ⟨x1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩⟩
        have hcard_sup : Fintype.card (Support f) =
            (Finset.univ.filter fun x : Cube n => f x = true).card := by
          dsimp only [Support]
          exact Fintype.card_subtype (fun x : Cube n => f x = true)
        have hnum : (Finset.univ.filter fun u : Support f => cnfEval ϕ u.1 = true).card =
            (Finset.univ.filter fun x : Cube n => cnfEval ϕ x = true ∧ f x = true).card := by
          refine Finset.card_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
          · intro u hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2, u.2⟩
          · intro x hx
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
            exact ⟨⟨x, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
        have hU0 : Fintype.card (Support f) ≠ 0 := by omega
        have hprob_rw : uniformSupportProb f ϕ =
            ((Finset.univ.filter fun x : Cube n => cnfEval ϕ x = true ∧ f x = true).card : ℝ) /
              ((Finset.univ.filter fun x : Cube n => f x = true).card : ℝ) := by
          dsimp only [uniformSupportProb]
          simp only [hSpos.ne', ↓reduceIte]
        rw [hprob_rw, ← hnum, ← hcard_sup, div_eq_mul_inv]
        dsimp only [μ, unifDist]
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      let ε : ℝ := uniformSupportProb f ϕ
      have hcorr_eq : Depth3FormulaDualityCore.maxCorrPerSize f μ = ε / (ϕ.card : ℝ) := by
        change Depth3FormulaDualityCore.maxCorrPerSizeClass (fun _ => True) f μ = _
        rw [hmax_eq]
        dsimp only [Depth3FormulaDualityCore.corrPerSize]
        simp only [hϕne, ↓reduceIte, ← hprob_eq]
        rfl
      have hε_pos : 0 < ε := by
        have hmul : 0 < Depth3FormulaDualityCore.maxCorrPerSize f μ * (ϕ.card : ℝ) :=
          mul_pos hmax_pos (by exact_mod_cast hϕcard)
        rw [hcorr_eq, div_mul_cancel₀ _ (by exact_mod_cast hϕne)] at hmul
        exact hmul
      have hε_le1 : ε ≤ 1 := by
        dsimp only [ε]
        rw [hprob_eq]
        calc
          ∑ x : Support f, (if cnfEval ϕ x.1 then μ x else 0)
              ≤ ∑ x : Support f, μ x := Finset.sum_le_sum fun x _ => by
                split_ifs <;> [exact le_rfl; exact hμProb.1 x]
          _ = 1 := hμProb.2
      have hsz_le : (ϕ.card : ℝ) ≤ ε * (2 ^ (n + 3) : ℝ) / (n : ℝ) := by
        have h1 : (ϕ.card : ℝ) / ε = (Depth3FormulaDualityCore.maxCorrPerSize f μ)⁻¹ := by
          rw [hcorr_eq, inv_div]
        have h2 := h1 ▸ hinv_le
        calc
          (ϕ.card : ℝ) = ε * ((ϕ.card : ℝ) / ε) := by field_simp [hε_pos.ne']
          _ ≤ ε * ((2 ^ (n + 3) : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left h2 hε_pos.le
          _ = ε * (2 ^ (n + 3) : ℝ) / (n : ℝ) := by ring
      exact ⟨ε, hε_pos, hε_le1, ϕ, h1ϕ, le_rfl, hsz_le⟩
  · intro n hn
    have hnon_triv : 1 ≤ (2 ^ (n - 7) : ℝ) / (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [le_div_iff₀ hn_pos, one_mul]
      have hnat : n ≤ 2 ^ (n - 7) := by
        clear hn_pos
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
            have h1 : k + 1 ≤ 2 * k := by omega
            have h2 : 2 * k ≤ 2 * 2 ^ (k - 7) := Nat.mul_le_mul_left 2 ih
            have hsub : k + 1 - 7 = (k - 7) + 1 := by omega
            rw [hsub, Nat.pow_succ, Nat.mul_comm]
            exact h1.trans h2
      exact_mod_cast hnat
    refine ⟨hnon_triv, ?_⟩
    have hn4 : 4 ≤ n := by omega
    let allF : Finset (Cube n → Bool) := Finset.univ
    let badConst : Finset (Cube n → Bool) := {fun _ => true, fun _ => false}
    let badAt (i : Nat) : Finset (Cube n → Bool) :=
      let εi : ℝ := (2 : ℝ) ^ ((i : Int) - (n : Int) + 5)
      let si : Nat := Nat.floor (εi * (2 : ℝ) ^ (n - 6) / (n : ℝ))
      allF.filter fun f =>
        ∃ ϕ : CNF n, 1 ≤ ϕ.card ∧ ϕ.card ≤ si ∧ (∀ C ∈ ϕ, IsNonTautClause C) ∧
          IsOneSidedCNF f ϕ ∧ (∃ x1, f x1 = true) ∧ εi ≤ uniformSupportProb f ϕ
    let totalBad : Finset (Cube n → Bool) :=
      badConst ∪ (Finset.range (n - 4)).biUnion badAt
    have hbadAt_card : ∀ i ∈ Finset.range (n - 4),
        (badAt i).card * (2 ^ (2 ^ i)) < 2 ^ (2 ^ n) := by
      intro i hi
      have hi_lt : i < n - 4 := Finset.mem_range.mp hi
      let εi : ℝ := (2 : ℝ) ^ ((i : Int) - (n : Int) + 5)
      let si : Nat := Nat.floor (εi * (2 : ℝ) ^ (n - 6) / (n : ℝ))
      have hεi_pos : 0 < εi := by
        dsimp only [εi]
        rw [← Real.rpow_intCast (2 : ℝ) ((i : Int) - (n : Int) + 5)]
        exact Real.rpow_pos_of_pos (by norm_num) _
      have hεi_le1 : εi ≤ 1 := by
        have hexp : (((i : Int) - (n : Int) + 5 : Int) : ℝ) ≤ 0 := by
          exact_mod_cast (by omega : (i : Int) - (n : Int) + 5 ≤ 0)
        dsimp only [εi]
        rw [← Real.rpow_intCast (2 : ℝ) ((i : Int) - (n : Int) + 5)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp
      have hεi_mul4 : εi * (2 : ℝ) ^ (n - 4) = (2 : ℝ) ^ (i + 1) := by
        have h1 : (2 : ℝ) ^ (n - 4) = (2 : ℝ) ^ ((n : Int) - 4) := by
          rw [← Real.rpow_natCast (2 : ℝ) (n - 4), ← Real.rpow_intCast (2 : ℝ) ((n : Int) - 4)]
          congr 1; rw [Nat.cast_sub (by omega : 4 ≤ n)]; push_cast; ring
        rw [h1]
        dsimp only [εi]
        rw [← Real.rpow_intCast (2 : ℝ) ((i : Int) - (n : Int) + 5),
          ← Real.rpow_intCast (2 : ℝ) ((n : Int) - 4),
          ← Real.rpow_add (by norm_num), ← Real.rpow_natCast (2 : ℝ) (i + 1)]
        congr 1; push_cast; ring
      by_cases hsi0 : si = 0
      · have h0 : badAt i = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro f hf
          rcases (Finset.mem_filter.mp hf).2 with ⟨ϕ, h1, hle, _⟩
          have hle0 : ϕ.card ≤ 0 := hle.trans (by dsimp only [si] at hsi0; exact hsi0.le)
          omega
        rw [h0, Finset.card_empty, zero_mul]
        exact Nat.pow_pos (by decide)
      · have hsi1 : 1 ≤ si := by omega
        let Cset := Finset.univ.filter fun ϕ : CNF n =>
          1 ≤ ϕ.card ∧ ϕ.card ≤ si ∧ ∀ C ∈ ϕ, IsNonTautClause C
        have hsub : badAt i ⊆ Cset.biUnion fun ϕ =>
            Finset.univ.filter fun f : Cube n → Bool =>
              IsOneSidedCNF f ϕ ∧ (∃ x1, f x1 = true) ∧ εi ≤ uniformSupportProb f ϕ := by
          intro f hf
          rcases (Finset.mem_filter.mp hf).2 with ⟨ϕ, h1, hle, hnt, h1f, hex, hpr⟩
          exact Finset.mem_biUnion.mpr ⟨ϕ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hle, hnt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1f, hex, hpr⟩⟩
        have hcardR : ((badAt i).card : ℝ) ≤
            (3 : ℝ) ^ (n * si) * ((2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (-(εi * (2 : ℝ) ^ (n - 4)))) := by
          calc
            ((badAt i).card : ℝ)
                ≤ (∑ ϕ ∈ Cset, ((Finset.univ.filter fun f : Cube n → Bool =>
                      IsOneSidedCNF f ϕ ∧ (∃ x1, f x1 = true) ∧
                        εi ≤ uniformSupportProb f ϕ).card : ℝ)) := by
                  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
            _ ≤ ∑ _ϕ ∈ Cset, ((2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (-(εi * (2 : ℝ) ^ (n - 4)))) :=
                  Finset.sum_le_sum fun ϕ _ => hir17_claim_20 hn4 ϕ hεi_pos hεi_le1
            _ = (Cset.card : ℝ) * ((2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (-(εi * (2 : ℝ) ^ (n - 4)))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (3 : ℝ) ^ (n * si) * ((2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (-(εi * (2 : ℝ) ^ (n - 4)))) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast card_nonempty_nonTautCNF_le hsi1
        have hsi_real : (n * si : ℝ) ≤ εi * (2 : ℝ) ^ (n - 6) := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hfl : (si : ℝ) ≤ εi * (2 : ℝ) ^ (n - 6) / (n : ℝ) :=
            Nat.floor_le (by positivity)
          have := (le_div_iff₀ hn_pos).mp hfl
          linarith
        have h3_lt : (3 : ℝ) ^ (n * si) < (2 : ℝ) ^ (2 * n * si) := by
          have hns_pos : 0 < n * si := Nat.mul_pos (by omega) hsi1
          calc
            (3 : ℝ) ^ (n * si) < (4 : ℝ) ^ (n * si) :=
                pow_lt_pow_left₀ (by norm_num) (by positivity) hns_pos.ne'
            _ = ((2 : ℝ) ^ 2) ^ (n * si) := by norm_num
            _ = (2 : ℝ) ^ (2 * n * si) := by rw [← pow_mul]; ring
        have h2ns_le : (2 : ℝ) ^ (2 * n * si) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ i) := by
          rw [← Real.rpow_natCast (2 : ℝ) (2 * n * si)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hεi_mul5 : 2 * (εi * (2 : ℝ) ^ (n - 6)) = (2 : ℝ) ^ i := by
            have h1 : 2 * (2 : ℝ) ^ (n - 6) = (2 : ℝ) ^ ((n : Int) - 5) := by
              calc
                (2 : ℝ) * (2 : ℝ) ^ (n - 6)
                    = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((n - 6 : Nat) : ℝ) := by
                      rw [Real.rpow_one, Real.rpow_natCast]
                _ = (2 : ℝ) ^ ((1 : ℝ) + ((n - 6 : Nat) : ℝ)) := by
                      rw [← Real.rpow_add (by norm_num)]
                _ = (2 : ℝ) ^ (((n : Int) - 5 : Int) : ℝ) := by
                      congr 1; rw [Nat.cast_sub (by omega : 6 ≤ n)]; push_cast; ring
                _ = (2 : ℝ) ^ ((n : Int) - 5) := Real.rpow_intCast (2 : ℝ) ((n : Int) - 5)
            have h2 : εi * (2 * (2 : ℝ) ^ (n - 6)) = (2 : ℝ) ^ i := by
              rw [h1]
              dsimp only [εi]
              rw [← Real.rpow_intCast (2 : ℝ) ((i : Int) - (n : Int) + 5),
                ← Real.rpow_intCast (2 : ℝ) ((n : Int) - 5),
                ← Real.rpow_add (by norm_num), ← Real.rpow_natCast (2 : ℝ) i]
              congr 1; push_cast; ring
            linarith
          have : ((2 * n * si : Nat) : ℝ) = 2 * ((n * si : Nat) : ℝ) := by push_cast; ring
          rw [this]
          push_cast at hsi_real ⊢
          linarith
        have hlt_real : ((badAt i).card : ℝ) * (2 : ℝ) ^ (2 ^ i) < (2 : ℝ) ^ (2 ^ n) := by
          have hmul : (3 : ℝ) ^ (n * si) * (2 : ℝ) ^ (-(εi * (2 : ℝ) ^ (n - 4))) * (2 : ℝ) ^ (2 ^ i) <
              (2 : ℝ) ^ ((2 : ℝ) ^ i) * (2 : ℝ) ^ (-((2 : ℝ) ^ (i + 1))) * (2 : ℝ) ^ (2 ^ i) := by
            have hlt1 : (3 : ℝ) ^ (n * si) < (2 : ℝ) ^ ((2 : ℝ) ^ i) := lt_of_lt_of_le h3_lt h2ns_le
            rw [hεi_mul4]
            exact mul_lt_mul_of_pos_right
              (mul_lt_mul_of_pos_right hlt1 (by positivity)) (by positivity)
          have hpow_simp : (2 : ℝ) ^ ((2 : ℝ) ^ i) * (2 : ℝ) ^ (-((2 : ℝ) ^ (i + 1))) *
              (2 : ℝ) ^ (2 ^ i) = 1 := by
            have h22 : (2 : ℝ) ^ (2 ^ i) = (2 : ℝ) ^ ((2 : ℝ) ^ i) := by
              rw [← Real.rpow_natCast (2 : ℝ) (2 ^ i)]
              congr 1; simp
            rw [h22, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            have hexp : (2 : ℝ) ^ i + -((2 : ℝ) ^ (i + 1)) + (2 : ℝ) ^ i = 0 := by
              rw [pow_succ]; ring
            rw [hexp, Real.rpow_zero]
          rw [hpow_simp] at hmul
          have hcard_mul : ((badAt i).card : ℝ) * (2 : ℝ) ^ (2 ^ i) ≤
              (2 : ℝ) ^ (2 ^ n) * ((3 : ℝ) ^ (n * si) *
                (2 : ℝ) ^ (-(εi * (2 : ℝ) ^ (n - 4))) * (2 : ℝ) ^ (2 ^ i)) := by
            calc
              ((badAt i).card : ℝ) * (2 : ℝ) ^ (2 ^ i)
                  ≤ ((3 : ℝ) ^ (n * si) * ((2 : ℝ) ^ (2 ^ n) *
                      (2 : ℝ) ^ (-(εi * (2 : ℝ) ^ (n - 4))))) * (2 : ℝ) ^ (2 ^ i) :=
                    mul_le_mul_of_nonneg_right hcardR (by positivity)
              _ = (2 : ℝ) ^ (2 ^ n) * ((3 : ℝ) ^ (n * si) *
                    (2 : ℝ) ^ (-(εi * (2 : ℝ) ^ (n - 4))) * (2 : ℝ) ^ (2 ^ i)) := by ring
          exact lt_of_le_of_lt hcard_mul
            (by simpa using mul_lt_mul_of_pos_left hmul (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n)))
        exact_mod_cast hlt_real
    have htotal_lt : totalBad.card < 2 ^ (2 ^ n) := by
      have hsum_geo : ∑ i ∈ Finset.range (n - 4), (1 / 2 : ℝ) ^ (2 ^ i) ≤
          1 - (1 / 2 : ℝ) ^ (n - 4) := by
        have hle_i : ∀ i : Nat, i + 1 ≤ 2 ^ i := fun i => by
          induction i with
          | zero => simp
          | succ k ih => rw [Nat.pow_succ]; omega
        have hstep : ∑ i ∈ Finset.range (n - 4), (1 / 2 : ℝ) ^ (2 ^ i) ≤
            ∑ i ∈ Finset.range (n - 4), (1 / 2 : ℝ) ^ (i + 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hle_i i)
        have hgeo : ∑ i ∈ Finset.range (n - 4), (1 / 2 : ℝ) ^ (i + 1) =
            1 - (1 / 2 : ℝ) ^ (n - 4) := by
          clear hstep hle_i hbadAt_card
          induction (n - 4) with
          | zero => simp
          | succ k ih =>
              rw [Finset.sum_range_succ, ih, pow_succ]
              ring
        exact hstep.trans_eq hgeo
      have hbadConst_le : (badConst.card : ℝ) ≤ 2 := by
        have : badConst.card ≤ 2 := Finset.card_le_two
        exact_mod_cast this
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
      have hbadAt_real : ∀ i ∈ Finset.range (n - 4),
          ((badAt i).card : ℝ) < (2 : ℝ) ^ (2 ^ n) * (1 / 2 : ℝ) ^ (2 ^ i) := by
        intro i hi
        have hnat : ((badAt i).card : ℝ) * (2 : ℝ) ^ (2 ^ i) < (2 : ℝ) ^ (2 ^ n) := by
          exact_mod_cast hbadAt_card i hi
        have hdiv : ((badAt i).card : ℝ) < (2 : ℝ) ^ (2 ^ n) / (2 : ℝ) ^ (2 ^ i) :=
          (lt_div_iff₀ (by positivity)).mpr hnat
        simpa [div_eq_mul_inv, one_div, inv_pow] using hdiv
      have hsmall : (2 : ℝ) < (2 : ℝ) ^ (2 ^ n) * (1 / 2 : ℝ) ^ (n - 4) := by
        have h1 : (2 : ℝ) ^ (n - 4 + 2) ≤ (2 : ℝ) ^ (2 ^ n) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          have hpow : ∀ m : Nat, m + 1 ≤ 2 ^ m := fun m => by
            induction m with
            | zero => simp
            | succ k ih =>
                have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
                rw [Nat.pow_succ]; omega
          have := hpow n
          omega
        have h2 : (2 : ℝ) ^ (n - 4 + 2) = 4 * (2 : ℝ) ^ (n - 4) := by
          rw [pow_add]; ring
        have hdiv : (2 : ℝ) ^ (n - 4 + 2) / (2 : ℝ) ^ (n - 4) ≤
            (2 : ℝ) ^ (2 ^ n) / (2 : ℝ) ^ (n - 4) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        have heq : (2 : ℝ) ^ (n - 4 + 2) / (2 : ℝ) ^ (n - 4) = 4 := by
          rw [h2]; field_simp
        rw [heq] at hdiv
        simpa [div_eq_mul_inv, one_div, inv_pow] using lt_of_lt_of_le (by norm_num : (2 : ℝ) < 4) hdiv
      have htot_sum : (totalBad.card : ℝ) < (2 : ℝ) ^ (2 ^ n) := by
        have hle1 : totalBad.card ≤ badConst.card +
            ∑ i ∈ Finset.range (n - 4), (badAt i).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
        have hleR : (totalBad.card : ℝ) ≤ (badConst.card : ℝ) +
            ∑ i ∈ Finset.range (n - 4), ((badAt i).card : ℝ) := by exact_mod_cast hle1
        have hne_range : (Finset.range (n - 4)).Nonempty :=
          ⟨0, Finset.mem_range.mpr (by omega)⟩
        have hlt_sum : ∑ i ∈ Finset.range (n - 4), ((badAt i).card : ℝ) <
            ∑ i ∈ Finset.range (n - 4), (2 : ℝ) ^ (2 ^ n) * (1 / 2 : ℝ) ^ (2 ^ i) :=
          Finset.sum_lt_sum_of_nonempty hne_range hbadAt_real
        rw [← Finset.mul_sum] at hlt_sum
        calc
          (totalBad.card : ℝ)
              ≤ 2 + ∑ i ∈ Finset.range (n - 4), ((badAt i).card : ℝ) := by linarith
          _ < 2 + (2 : ℝ) ^ (2 ^ n) * ∑ i ∈ Finset.range (n - 4), (1 / 2 : ℝ) ^ (2 ^ i) := by
                linarith
          _ ≤ 2 + (2 : ℝ) ^ (2 ^ n) * (1 - (1 / 2 : ℝ) ^ (n - 4)) := by
                have := mul_le_mul_of_nonneg_left hsum_geo h2n_pos.le
                linarith
          _ = (2 : ℝ) ^ (2 ^ n) + (2 - (2 : ℝ) ^ (2 ^ n) * (1 / 2 : ℝ) ^ (n - 4)) := by ring
          _ < (2 : ℝ) ^ (2 ^ n) := by linarith
      exact_mod_cast htot_sum
    have hgood_exists : ∃ f : Cube n → Bool, f ∉ totalBad := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ ⊆ totalBad := fun f _ => hall f
      have hcard := Finset.card_le_card hsub
      have huniv : (Finset.univ : Finset (Cube n → Bool)).card = 2 ^ (2 ^ n) := by
        simp [Fintype.card_bool, Fintype.card_fin]
      omega
    obtain ⟨f, hf_good⟩ := hgood_exists
    have hf_notConst : f ∉ badConst := fun h => hf_good (Finset.mem_union_left _ h)
    have hf_nc : IsNonConst f := by
      have hnt : f ≠ (fun _ => true) := fun h => hf_notConst (by simp [badConst, h])
      have hnf : f ≠ (fun _ => false) := fun h => hf_notConst (by simp [badConst, h])
      have hx0 : ∃ x0, f x0 = false := by
        by_contra hnone; push Not at hnone
        exact hnt (funext fun x => Bool.eq_true_of_not_eq_false (hnone x))
      have hx1 : ∃ x1, f x1 = true := by
        by_contra hnone; push Not at hnone
        exact hnf (funext fun x => Bool.eq_false_iff.mpr (hnone x))
      exact ⟨hx0, hx1⟩
    refine ⟨f, hf_nc, fun {ε} hε0 hε1 ϕ h1ϕ hprob => ?_⟩
    have hϕcard_ge1 : 1 ≤ ϕ.card :=
      Depth3FormulaDualityCore.oneSidedCNF_nonempty_of_exists_false hf_nc.1 h1ϕ
    by_cases hsmall : ε < (2 : ℝ) ^ (5 - (n : Int))
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hbound1 : ε * (2 ^ (n - 7) : ℝ) / (n : ℝ) < 1 := by
        have h1 : (2 : ℝ) ^ (5 - (n : Int)) * (2 ^ (n - 7) : ℝ) = (1 / 4 : ℝ) := by
          have hpow : (2 ^ (n - 7) : ℝ) = (2 : ℝ) ^ ((n : Int) - 7) := by
            rw [← Real.rpow_natCast (2 : ℝ) (n - 7), ← Real.rpow_intCast (2 : ℝ) ((n : Int) - 7)]
            congr 1; rw [Nat.cast_sub (by omega : 7 ≤ n)]; push_cast; ring
          rw [hpow, ← Real.rpow_intCast (2 : ℝ) (5 - (n : Int)),
            ← Real.rpow_intCast (2 : ℝ) ((n : Int) - 7), ← Real.rpow_add (by norm_num)]
          have : ((5 - (n : Int) : Int) : ℝ) + ((n : Int) - 7 : Int) = -2 := by push_cast; ring
          rw [this]
          norm_num
        have h2 : ε * (2 ^ (n - 7) : ℝ) < (1 / 4 : ℝ) := by
          calc
            ε * (2 ^ (n - 7) : ℝ) < (2 : ℝ) ^ (5 - (n : Int)) * (2 ^ (n - 7) : ℝ) :=
                mul_lt_mul_of_pos_right hsmall (by positivity)
            _ = (1 / 4 : ℝ) := h1
        rw [div_lt_one hn_pos]
        have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        linarith
      have h1_le : (1 : ℝ) ≤ (ϕ.card : ℝ) := by exact_mod_cast hϕcard_ge1
      linarith
    · have hge : (2 : ℝ) ^ (5 - (n : Int)) ≤ ε := le_of_not_gt hsmall
      -- Pick largest `i ∈ [0, n - 5]` with `2^{i - n + 5} ≤ ε`
      let S_idx := (Finset.range (n - 4)).filter fun i : Nat =>
        (2 : ℝ) ^ ((i : Int) - (n : Int) + 5) ≤ ε
      have h0mem : 0 ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        rw [show ((0 : Nat) : Int) - (n : Int) + 5 = 5 - (n : Int) by ring]; exact hge⟩
      obtain ⟨i, hiS, himax⟩ := S_idx.exists_max_image id ⟨0, h0mem⟩
      have hi_range : i ∈ Finset.range (n - 4) := (Finset.mem_filter.mp hiS).1
      have hi_le : (2 : ℝ) ^ ((i : Int) - (n : Int) + 5) ≤ ε := (Finset.mem_filter.mp hiS).2
      have hlt_next : ε < 2 * (2 : ℝ) ^ ((i : Int) - (n : Int) + 5) := by
        by_cases hi_top : i = n - 5
        · have heq : (2 : ℝ) ^ ((i : Int) - (n : Int) + 5) = 1 := by
            subst hi_top
            have hexp : ((n - 5 : Nat) : Int) - (n : Int) + 5 = 0 := by omega
            rw [hexp, zpow_zero]
          linarith
        · have hi_lt : i + 1 < n - 4 := by
            have := Finset.mem_range.mp hi_range
            omega
          by_contra hge_next
          push Not at hge_next
          have h2eq : 2 * (2 : ℝ) ^ ((i : Int) - (n : Int) + 5) =
              (2 : ℝ) ^ (((i + 1 : Nat) : Int) - (n : Int) + 5) := by
            calc
              (2 : ℝ) * (2 : ℝ) ^ ((i : Int) - (n : Int) + 5)
                  = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (((i : Int) - (n : Int) + 5 : Int) : ℝ) := by
                    rw [Real.rpow_one, Real.rpow_intCast]
              _ = (2 : ℝ) ^ ((1 : ℝ) + (((i : Int) - (n : Int) + 5 : Int) : ℝ)) := by
                    rw [← Real.rpow_add (by norm_num)]
              _ = (2 : ℝ) ^ ((((i + 1 : Nat) : Int) - (n : Int) + 5 : Int) : ℝ) := by
                    congr 1; push_cast; ring
              _ = (2 : ℝ) ^ (((i + 1 : Nat) : Int) - (n : Int) + 5) :=
                    Real.rpow_intCast (2 : ℝ) (((i + 1 : Nat) : Int) - (n : Int) + 5)
          rw [h2eq] at hge_next
          have hmem' : i + 1 ∈ S_idx :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, hge_next⟩
          have := himax (i + 1) hmem'
          dsimp only [id] at this
          omega
      have hf_notBad : f ∉ badAt i := fun h =>
        hf_good (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi_range, h⟩))
      let ϕ' := stripTautCNF ϕ
      obtain ⟨hcard_le, hnt', heval'⟩ := stripTautCNF_spec ϕ
      have h1ϕ' : IsOneSidedCNF f ϕ' := fun x hx => h1ϕ x ((heval' x).symm.trans hx)
      have hϕ'_ge1 : 1 ≤ ϕ'.card :=
        Depth3FormulaDualityCore.oneSidedCNF_nonempty_of_exists_false hf_nc.1 h1ϕ'
      have hprob' : (2 : ℝ) ^ ((i : Int) - (n : Int) + 5) ≤ uniformSupportProb f ϕ' := by
        have hsame : uniformSupportProb f ϕ' = uniformSupportProb f ϕ := by
          have hnum : (Finset.univ.filter fun x : Cube n => cnfEval ϕ' x = true ∧ f x = true) =
              Finset.univ.filter fun x : Cube n => cnfEval ϕ x = true ∧ f x = true := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [heval' x]
          dsimp only [uniformSupportProb]
          rw [hnum]
        rw [hsame]
        exact hi_le.trans hprob
      have hgt_si : Nat.floor ((2 : ℝ) ^ ((i : Int) - (n : Int) + 5) * (2 : ℝ) ^ (n - 6) / (n : ℝ)) <
          ϕ'.card := by
        by_contra hle_si
        push Not at hle_si
        exact hf_notBad (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ϕ', hϕ'_ge1, hle_si, hnt', h1ϕ', hf_nc.2, hprob'⟩)
      have hreal_gt : (2 : ℝ) ^ ((i : Int) - (n : Int) + 5) * (2 : ℝ) ^ (n - 6) / (n : ℝ) <
          (ϕ'.card : ℝ) := by
        have h1 : Nat.floor ((2 : ℝ) ^ ((i : Int) - (n : Int) + 5) * (2 : ℝ) ^ (n - 6) / (n : ℝ)) + 1 ≤
            ϕ'.card := hgt_si
        have h2 : (2 : ℝ) ^ ((i : Int) - (n : Int) + 5) * (2 : ℝ) ^ (n - 6) / (n : ℝ) <
            (Nat.floor ((2 : ℝ) ^ ((i : Int) - (n : Int) + 5) * (2 : ℝ) ^ (n - 6) / (n : ℝ)) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h3 : ((Nat.floor ((2 : ℝ) ^ ((i : Int) - (n : Int) + 5) * (2 : ℝ) ^ (n - 6) / (n : ℝ)) +
            1 : Nat) : ℝ) ≤ (ϕ'.card : ℝ) := by exact_mod_cast h1
        push_cast at h3
        linarith
      have hhalf : ε * (2 ^ (n - 7) : ℝ) / (n : ℝ) <
          (2 : ℝ) ^ ((i : Int) - (n : Int) + 5) * (2 : ℝ) ^ (n - 6) / (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        refine div_lt_div_of_pos_right ?_ hn_pos
        have h2pow : (2 : ℝ) ^ (n - 6) = 2 * (2 ^ (n - 7) : ℝ) := by
          have : n - 6 = (n - 7) + 1 := by omega
          rw [this, pow_succ]
          ring
        rw [h2pow]
        have hmul := mul_lt_mul_of_pos_right hlt_next (by positivity : (0 : ℝ) < (2 ^ (n - 7) : ℝ))
        linarith
      have hcast_le : (ϕ'.card : ℝ) ≤ (ϕ.card : ℝ) := by exact_mod_cast hcard_le
      linarith

end UniversalCNFApprox

/-! ## Section 3: `AC⁰[p]` One-Sided Correlation Bound for `Parity_n` (`Theorem 4`, `[Hir17-E6]`) -/

section AC0pCorrelation

/-- Literal-input unbounded-fan-in `AC⁰[p]` DAG circuit on `2n` input literals (`x_0..x_{n-1}` at
wires `0..n-1` and `¬x_0..¬x_{n-1}` at wires `n..2n-1`). Negating input variables preserves
`.size` and `.depth` identically (`[Hir17-E6]`). -/
structure AC0pLitCircuit (n p : Nat) where
  -- Number of internal gates (`size`).
  numGates : Nat
  -- Gate operations reading wires `< 2 * n + i.val`.
  gates : (i : Fin numGates) → AC0pGateOp (2 * n + i.val)
  -- Output wire index (`< 2 * n + numGates`).
  output : Fin (2 * n + numGates)

/-- Gate count (`size`) of an `AC0pLitCircuit`. -/
def AC0pLitCircuit.size {n p : Nat} (C : AC0pLitCircuit n p) : Nat :=
  C.numGates

/-- Evaluate wire `w` of an `AC0pLitCircuit` on input `x : Cube n`. -/
def AC0pLitCircuit.evalWire {n p : Nat} (C : AC0pLitCircuit n p) (x : Cube n)
    (w : Fin (2 * n + C.numGates)) : Bool :=
  if h : w.val < n then
    x ⟨w.val, h⟩
  else if h2 : w.val < 2 * n then
    !(x ⟨w.val - n, by omega⟩)
  else
    let i : Fin C.numGates := ⟨w.val - 2 * n, by omega⟩
    match C.gates i with
    | .const b => b
    | .not u => !(C.evalWire x ⟨u.val, by omega⟩)
    | .bigOr ws => decide (∃ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true)
    | .bigAnd ws => decide (∀ u ∈ ws, C.evalWire x ⟨u.val, by omega⟩ = true)
    | .modP ws => decide ((ws.filter (fun u => C.evalWire x ⟨u.val, by omega⟩ = true)).card % p ≠ 0)
termination_by w.val

/-- Evaluate the output wire of an `AC0pLitCircuit` on `x : Cube n`. -/
def AC0pLitCircuit.eval {n p : Nat} (C : AC0pLitCircuit n p) (x : Cube n) : Bool :=
  C.evalWire x C.output

/-- Depth of wire `w` in an `AC0pLitCircuit` (`const`, input literals, and `not` add `0` depth). -/
def AC0pLitCircuit.wireDepth {n p : Nat} (C : AC0pLitCircuit n p)
    (w : Fin (2 * n + C.numGates)) : Nat :=
  if _ : w.val < 2 * n then
    0
  else
    let i : Fin C.numGates := ⟨w.val - 2 * n, by omega⟩
    match C.gates i with
    | .const _ => 0
    | .not u => C.wireDepth ⟨u.val, by omega⟩
    | .bigOr ws => 1 + ws.sup (fun u => C.wireDepth ⟨u.val, by omega⟩)
    | .bigAnd ws => 1 + ws.sup (fun u => C.wireDepth ⟨u.val, by omega⟩)
    | .modP ws => 1 + ws.sup (fun u => C.wireDepth ⟨u.val, by omega⟩)
termination_by w.val

/-- Depth of an `AC0pLitCircuit`. -/
def AC0pLitCircuit.depth {n p : Nat} (C : AC0pLitCircuit n p) : Nat :=
  C.wireDepth C.output

private def flipWireIdx {n m : Nat} (v : Cube n) (w : Fin (2 * n + m)) : Fin (2 * n + m) :=
  if h1 : w.val < n then
    if v ⟨w.val, h1⟩ then ⟨w.val + n, by omega⟩ else w
  else if h2 : w.val < 2 * n then
    if v ⟨w.val - n, by omega⟩ then ⟨w.val - n, by omega⟩ else w
  else
    w

private def flipGateOp {n m : Nat} (v : Cube n) : AC0pGateOp (2 * n + m) → AC0pGateOp (2 * n + m)
  | .const b => .const b
  | .not u => .not (flipWireIdx v u)
  | .bigOr ws => .bigOr (ws.image (flipWireIdx v))
  | .bigAnd ws => .bigAnd (ws.image (flipWireIdx v))
  | .modP ws => .modP (ws.image (flipWireIdx v))

/-- Negate input coordinates selected by `v : Cube n` inside `C : AC0pLitCircuit n p` by swapping
input literal wires `x_i ↔ ¬x_i` (`size` and `depth` are preserved identically!). -/
def AC0pLitCircuit.flipInputs {n p : Nat} (C : AC0pLitCircuit n p) (v : Cube n) :
    AC0pLitCircuit n p where
  numGates := C.numGates
  gates i := flipGateOp v (C.gates i)
  output := flipWireIdx v C.output

private theorem flipWireIdx_val_lt {n m : Nat} (v : Cube n) (w : Fin (2 * n + m)) :
    ((flipWireIdx v w).val < 2 * n ↔ w.val < 2 * n) ∧
    (¬ w.val < 2 * n → flipWireIdx v w = w) := by
  by_cases h1 : w.val < n
  · have hw2 : w.val < 2 * n := by omega
    by_cases hv : v ⟨w.val, h1⟩ = true
    · have hdef : flipWireIdx v w = ⟨w.val + n, by omega⟩ := by
        dsimp only [flipWireIdx]
        simp only [h1, ↓reduceDIte, hv, ↓reduceIte]
      rw [hdef]
      exact ⟨⟨fun _ => hw2, fun _ => by dsimp; omega⟩, fun h => False.elim (h hw2)⟩
    · have hvf : v ⟨w.val, h1⟩ = false := Bool.eq_false_iff.mpr hv
      have hdef : flipWireIdx v w = w := by
        dsimp only [flipWireIdx]
        simp only [h1, ↓reduceDIte, hvf, Bool.false_eq_true, ↓reduceIte]
      rw [hdef]
      exact ⟨Iff.rfl, fun _ => rfl⟩
  · by_cases h2 : w.val < 2 * n
    · by_cases hv : v ⟨w.val - n, by omega⟩ = true
      · have hdef : flipWireIdx v w = ⟨w.val - n, by omega⟩ := by
          dsimp only [flipWireIdx]
          simp only [h1, ↓reduceDIte, h2, hv, ↓reduceIte]
        rw [hdef]
        exact ⟨⟨fun _ => h2, fun _ => by dsimp; omega⟩, fun h => False.elim (h h2)⟩
      · have hvf : v ⟨w.val - n, by omega⟩ = false := Bool.eq_false_iff.mpr hv
        have hdef : flipWireIdx v w = w := by
          dsimp only [flipWireIdx]
          simp only [h1, ↓reduceDIte, h2, hvf, Bool.false_eq_true, ↓reduceIte]
        rw [hdef]
        exact ⟨Iff.rfl, fun _ => rfl⟩
    · have hdef : flipWireIdx v w = w := by
        dsimp only [flipWireIdx]
        simp only [h1, ↓reduceDIte, h2]
      rw [hdef]
      exact ⟨Iff.rfl, fun _ => rfl⟩

private theorem flipWireIdx_involutive {n m : Nat} (v : Cube n) :
    Function.Involutive (flipWireIdx v (n := n) (m := m)) := by
  intro w
  by_cases h1 : w.val < n
  · by_cases hv : v ⟨w.val, h1⟩ = true
    · have hdef : flipWireIdx v w = ⟨w.val + n, by omega⟩ := by
        dsimp only [flipWireIdx]
        simp only [h1, ↓reduceDIte, hv, ↓reduceIte]
      rw [hdef]
      dsimp only [flipWireIdx]
      have hn1 : ¬ (w.val + n < n) := by omega
      have hn2 : w.val + n < 2 * n := by omega
      have hidx : (⟨w.val + n - n, by omega⟩ : Fin n) = ⟨w.val, h1⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [hn1, ↓reduceDIte, hn2, hidx, hv, ↓reduceIte]
      exact Fin.ext (by dsimp; omega)
    · have hvf : v ⟨w.val, h1⟩ = false := Bool.eq_false_iff.mpr hv
      have hdef : flipWireIdx v w = w := by
        dsimp only [flipWireIdx]
        simp only [h1, ↓reduceDIte, hvf, Bool.false_eq_true, ↓reduceIte]
      rw [hdef, hdef]
  · by_cases h2 : w.val < 2 * n
    · by_cases hv : v ⟨w.val - n, by omega⟩ = true
      · have hdef : flipWireIdx v w = ⟨w.val - n, by omega⟩ := by
          dsimp only [flipWireIdx]
          simp only [h1, ↓reduceDIte, h2, hv, ↓reduceIte]
        rw [hdef]
        dsimp only [flipWireIdx]
        have hn1 : w.val - n < n := by omega
        have hidx : (⟨w.val - n, hn1⟩ : Fin n) = ⟨w.val - n, by omega⟩ := rfl
        simp only [hn1, ↓reduceDIte, hidx, hv, ↓reduceIte]
        exact Fin.ext (by dsimp; omega)
      · have hvf : v ⟨w.val - n, by omega⟩ = false := Bool.eq_false_iff.mpr hv
        have hdef : flipWireIdx v w = w := by
          dsimp only [flipWireIdx]
          simp only [h1, ↓reduceDIte, h2, hvf, Bool.false_eq_true, ↓reduceIte]
        rw [hdef, hdef]
    · have hdef : flipWireIdx v w = w := by
        dsimp only [flipWireIdx]
        simp only [h1, ↓reduceDIte, h2]
      rw [hdef, hdef]

private theorem flipWireIdx_inj {n m : Nat} (v : Cube n) :
    Function.Injective (flipWireIdx v (n := n) (m := m)) :=
  (flipWireIdx_involutive v).injective

private theorem flipWireIdx_cast {n m₁ m₂ : Nat} (hle : m₁ ≤ m₂) (v : Cube n)
    (u : Fin (2 * n + m₁)) :
    (⟨(flipWireIdx v u).val, by have := (flipWireIdx v u).isLt; omega⟩ : Fin (2 * n + m₂)) =
      flipWireIdx v ⟨u.val, by omega⟩ := by
  apply Fin.ext
  by_cases h1 : u.val < n
  · dsimp only [flipWireIdx]
    simp only [h1, ↓reduceDIte]
    by_cases hv : v ⟨u.val, h1⟩ = true
    · simp only [hv, ↓reduceIte]
    · have hvf : v ⟨u.val, h1⟩ = false := Bool.eq_false_iff.mpr hv
      simp only [hvf, Bool.false_eq_true, ↓reduceIte]
  · by_cases h2 : u.val < 2 * n
    · dsimp only [flipWireIdx]
      simp only [h1, ↓reduceDIte, h2]
      by_cases hv : v ⟨u.val - n, by omega⟩ = true
      · simp only [hv, ↓reduceIte]
      · have hvf : v ⟨u.val - n, by omega⟩ = false := Bool.eq_false_iff.mpr hv
        simp only [hvf, Bool.false_eq_true, ↓reduceIte]
    · dsimp only [flipWireIdx]
      simp only [h1, ↓reduceDIte, h2]

/-- `flipInputs C v` preserves `size` identically. -/
theorem AC0pLitCircuit.flipInputs_size {n p : Nat} (C : AC0pLitCircuit n p) (v : Cube n) :
    (C.flipInputs v).size = C.size := rfl

private theorem lit_wireDepth_step {n p : Nat} (C : AC0pLitCircuit n p)
    (w : Fin (2 * n + C.numGates)) (hw : ¬ w.val < 2 * n) :
    C.wireDepth w =
      let i : Fin C.numGates := ⟨w.val - 2 * n, by omega⟩
      match C.gates i with
      | .const _ => 0
      | .not u => C.wireDepth ⟨u.val, by have := u.isLt; dsimp only [i] at this; omega⟩
      | .bigOr ws => 1 + ws.sup (fun u =>
          C.wireDepth ⟨u.val, by have := u.isLt; dsimp only [i] at this; omega⟩)
      | .bigAnd ws => 1 + ws.sup (fun u =>
          C.wireDepth ⟨u.val, by have := u.isLt; dsimp only [i] at this; omega⟩)
      | .modP ws => 1 + ws.sup (fun u =>
          C.wireDepth ⟨u.val, by have := u.isLt; dsimp only [i] at this; omega⟩) := by
  conv_lhs => unfold AC0pLitCircuit.wireDepth
  simp only [hw, ↓reduceDIte]

private theorem lit_evalWire_step {n p : Nat} (C : AC0pLitCircuit n p) (x : Cube n)
    (w : Fin (2 * n + C.numGates)) (h1 : ¬ w.val < n) (h2 : ¬ w.val < 2 * n) :
    C.evalWire x w =
      let i : Fin C.numGates := ⟨w.val - 2 * n, by omega⟩
      match C.gates i with
      | .const b => b
      | .not u => !(C.evalWire x ⟨u.val, by have := u.isLt; dsimp only [i] at this; omega⟩)
      | .bigOr ws => decide (∃ u ∈ ws,
          C.evalWire x ⟨u.val, by have := u.isLt; dsimp only [i] at this; omega⟩ = true)
      | .bigAnd ws => decide (∀ u ∈ ws,
          C.evalWire x ⟨u.val, by have := u.isLt; dsimp only [i] at this; omega⟩ = true)
      | .modP ws => decide ((Finset.filter (fun u : Fin (2 * n + i.val) =>
          C.evalWire x ⟨u.val, by have := u.isLt; dsimp only [i] at this; omega⟩ = true)
          ws).card % p ≠ 0) := by
  conv_lhs => unfold AC0pLitCircuit.evalWire
  simp only [h1, h2, ↓reduceDIte]

private theorem AC0pLitCircuit.flipInputs_wireDepth {n p : Nat} (C : AC0pLitCircuit n p)
    (v : Cube n) (w : Fin (2 * n + C.numGates)) :
    (C.flipInputs v).wireDepth (flipWireIdx v w) = C.wireDepth w := by
  suffices hgen : ∀ m : Nat, ∀ w : Fin (2 * n + C.numGates), w.val = m →
      (C.flipInputs v).wireDepth (flipWireIdx v w) = C.wireDepth w from
    hgen w.val w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro w hw
      by_cases hlt : w.val < 2 * n
      · have hlt' : (flipWireIdx v w).val < 2 * n := (flipWireIdx_val_lt v w).1.mpr hlt
        have hw1 : (C.flipInputs v).wireDepth (flipWireIdx v w) = 0 := by
          unfold AC0pLitCircuit.wireDepth
          have hlt'' : (flipWireIdx (n := n) (m := (C.flipInputs v).numGates) v w).val < 2 * n :=
            hlt'
          simp only [hlt'', ↓reduceDIte]
        have hw2 : C.wireDepth w = 0 := by
          unfold AC0pLitCircuit.wireDepth
          simp only [hlt, ↓reduceDIte]
        rw [hw1, hw2]
      · have heq := (flipWireIdx_val_lt v w).2 hlt
        have hcongr : (C.flipInputs v).wireDepth (flipWireIdx v w) =
            (C.flipInputs v).wireDepth ⟨w.val, by dsimp only [AC0pLitCircuit.flipInputs]; omega⟩ :=
          congrArg (C.flipInputs v).wireDepth (Fin.ext (congrArg Fin.val heq))
        rw [lit_wireDepth_step C w hlt]
        rw [hcongr, lit_wireDepth_step (C.flipInputs v)
          ⟨w.val, by dsimp only [AC0pLitCircuit.flipInputs]; omega⟩ hlt]
        dsimp only
        let i : Fin C.numGates := ⟨w.val - 2 * n, by omega⟩
        have hgf : (C.flipInputs v).gates ⟨w.val - 2 * n, by
              dsimp only [AC0pLitCircuit.flipInputs]; omega⟩ = flipGateOp v (C.gates i) := rfl
        have hstep : ∀ (u : Fin (2 * n + i.val))
            (h1 : (flipWireIdx v u).val < 2 * n + (C.flipInputs v).numGates)
            (h2 : u.val < 2 * n + C.numGates),
            (C.flipInputs v).wireDepth ⟨(flipWireIdx v u).val, h1⟩ = C.wireDepth ⟨u.val, h2⟩ := by
          intro u h1 h2
          have hu_lt : u.val < m := by
            have := u.isLt; dsimp only [i] at this; omega
          have hfeq : (⟨(flipWireIdx v u).val, h1⟩ : Fin (2 * n + (C.flipInputs v).numGates)) =
              flipWireIdx (m := C.numGates) v ⟨u.val, h2⟩ :=
            flipWireIdx_cast (le_of_lt i.isLt) v u
          exact (congrArg (C.flipInputs v).wireDepth hfeq).trans (ih u.val hu_lt ⟨u.val, h2⟩ rfl)
        rw [hgf]
        cases C.gates i with
        | const _ => rfl
        | not u =>
            dsimp only [flipGateOp]
            exact hstep u _ _
        | bigOr ws =>
            dsimp only [flipGateOp]
            congr 1; rw [Finset.sup_image]
            refine Finset.sup_congr rfl fun u _ => hstep u _ _
        | bigAnd ws =>
            dsimp only [flipGateOp]
            congr 1; rw [Finset.sup_image]
            refine Finset.sup_congr rfl fun u _ => hstep u _ _
        | modP ws =>
            dsimp only [flipGateOp]
            congr 1; rw [Finset.sup_image]
            refine Finset.sup_congr rfl fun u _ => hstep u _ _

/-- `flipInputs C v` preserves `depth` identically. -/
theorem AC0pLitCircuit.flipInputs_depth {n p : Nat} (C : AC0pLitCircuit n p) (v : Cube n) :
    (C.flipInputs v).depth = C.depth :=
  C.flipInputs_wireDepth v C.output

private theorem AC0pLitCircuit.flipInputs_evalWire {n p : Nat} (C : AC0pLitCircuit n p)
    (v x : Cube n) (w : Fin (2 * n + C.numGates)) :
    (C.flipInputs v).evalWire x (flipWireIdx v w) =
      C.evalWire (fun j => xor (x j) (v j)) w := by
  suffices hgen : ∀ m : Nat, ∀ w : Fin (2 * n + C.numGates), w.val = m →
      (C.flipInputs v).evalWire x (flipWireIdx v w) =
        C.evalWire (fun j => xor (x j) (v j)) w from
    hgen w.val w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro w hw
      by_cases h1 : w.val < n
      · by_cases hv : v ⟨w.val, h1⟩ = true
        · have hflip : flipWireIdx v w = ⟨w.val + n, by omega⟩ := by
            dsimp only [flipWireIdx]; simp only [h1, ↓reduceDIte, hv, ↓reduceIte]
          have hcongr : (C.flipInputs v).evalWire x (flipWireIdx v w) =
              (C.flipInputs v).evalWire x
                ⟨w.val + n, by dsimp only [AC0pLitCircuit.flipInputs]; omega⟩ :=
            congrArg ((C.flipInputs v).evalWire x) (Fin.ext (congrArg Fin.val hflip))
          rw [hcongr]
          conv_lhs => unfold AC0pLitCircuit.evalWire
          conv_rhs => unfold AC0pLitCircuit.evalWire
          have hn1 : ¬ (w.val + n < n) := by omega
          have hn2 : w.val + n < 2 * n := by omega
          have hidx : (⟨w.val + n - n, by omega⟩ : Fin n) = ⟨w.val, h1⟩ :=
            Fin.ext (by dsimp; omega)
          simp only [hn1, ↓reduceDIte, hn2, h1, hidx, hv]
          cases x ⟨w.val, h1⟩ <;> rfl
        · have hvf : v ⟨w.val, h1⟩ = false := Bool.eq_false_iff.mpr hv
          have hflip : flipWireIdx v w = w := by
            dsimp only [flipWireIdx]; simp only [h1, ↓reduceDIte, hvf, Bool.false_eq_true, ↓reduceIte]
          have hcongr : (C.flipInputs v).evalWire x (flipWireIdx v w) =
              (C.flipInputs v).evalWire x ⟨w.val, by dsimp only [AC0pLitCircuit.flipInputs]; omega⟩ :=
            congrArg ((C.flipInputs v).evalWire x) (Fin.ext (congrArg Fin.val hflip))
          rw [hcongr]
          conv_lhs => unfold AC0pLitCircuit.evalWire
          conv_rhs => unfold AC0pLitCircuit.evalWire
          simp only [h1, ↓reduceDIte, hvf, Bool.xor_false]
      · by_cases h2 : w.val < 2 * n
        · by_cases hv : v ⟨w.val - n, by omega⟩ = true
          · have hflip : flipWireIdx v w = ⟨w.val - n, by omega⟩ := by
              dsimp only [flipWireIdx]; simp only [h1, ↓reduceDIte, h2, hv, ↓reduceIte]
            have hcongr : (C.flipInputs v).evalWire x (flipWireIdx v w) =
                (C.flipInputs v).evalWire x
                  ⟨w.val - n, by dsimp only [AC0pLitCircuit.flipInputs]; omega⟩ :=
              congrArg ((C.flipInputs v).evalWire x) (Fin.ext (congrArg Fin.val hflip))
            rw [hcongr]
            conv_lhs => unfold AC0pLitCircuit.evalWire
            conv_rhs => unfold AC0pLitCircuit.evalWire
            have hn1 : w.val - n < n := by omega
            have hidx : (⟨w.val - n, hn1⟩ : Fin n) = ⟨w.val - n, by omega⟩ := rfl
            simp only [hn1, ↓reduceDIte, h1, h2, hidx, hv]
            cases x ⟨w.val - n, by omega⟩ <;> rfl
          · have hvf : v ⟨w.val - n, by omega⟩ = false := Bool.eq_false_iff.mpr hv
            have hflip : flipWireIdx v w = w := by
              dsimp only [flipWireIdx]
              simp only [h1, ↓reduceDIte, h2, hvf, Bool.false_eq_true, ↓reduceIte]
            have hcongr : (C.flipInputs v).evalWire x (flipWireIdx v w) =
                (C.flipInputs v).evalWire x
                  ⟨w.val, by dsimp only [AC0pLitCircuit.flipInputs]; omega⟩ :=
              congrArg ((C.flipInputs v).evalWire x) (Fin.ext (congrArg Fin.val hflip))
            rw [hcongr]
            conv_lhs => unfold AC0pLitCircuit.evalWire
            conv_rhs => unfold AC0pLitCircuit.evalWire
            simp only [h1, ↓reduceDIte, h2, hvf, Bool.xor_false]
        · have heq := (flipWireIdx_val_lt v w).2 h2
          have hcongr : (C.flipInputs v).evalWire x (flipWireIdx v w) =
              (C.flipInputs v).evalWire x ⟨w.val, by dsimp only [AC0pLitCircuit.flipInputs]; omega⟩ :=
            congrArg ((C.flipInputs v).evalWire x) (Fin.ext (congrArg Fin.val heq))
          rw [lit_evalWire_step C _ w h1 h2]
          rw [hcongr, lit_evalWire_step (C.flipInputs v) x
            ⟨w.val, by dsimp only [AC0pLitCircuit.flipInputs]; omega⟩ h1 h2]
          dsimp only
          let i : Fin C.numGates := ⟨w.val - 2 * n, by omega⟩
          have hgf : (C.flipInputs v).gates ⟨w.val - 2 * n, by
                dsimp only [AC0pLitCircuit.flipInputs]; omega⟩ = flipGateOp v (C.gates i) := rfl
          have hstep : ∀ (u : Fin (2 * n + i.val))
              (h1 : (flipWireIdx v u).val < 2 * n + (C.flipInputs v).numGates)
              (h2 : u.val < 2 * n + C.numGates),
              (C.flipInputs v).evalWire x ⟨(flipWireIdx v u).val, h1⟩ =
                C.evalWire (fun j => xor (x j) (v j)) ⟨u.val, h2⟩ := by
            intro u h1u h2u
            have hu_lt : u.val < m := by
              have := u.isLt; dsimp only [i] at this; omega
            have hfeq : (⟨(flipWireIdx v u).val, h1u⟩ : Fin (2 * n + (C.flipInputs v).numGates)) =
                flipWireIdx (m := C.numGates) v ⟨u.val, h2u⟩ :=
              flipWireIdx_cast (le_of_lt i.isLt) v u
            exact (congrArg ((C.flipInputs v).evalWire x) hfeq).trans
              (ih u.val hu_lt ⟨u.val, h2u⟩ rfl)
          rw [hgf]
          cases C.gates i with
          | const b => rfl
          | not u =>
              dsimp only [flipGateOp]
              exact congrArg Bool.not (hstep u _ _)
          | bigOr ws =>
              dsimp only [flipGateOp]
              simp only [decide_eq_decide, Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨u, hu, rfl⟩, hev⟩
                exact ⟨u, hu, (hstep u _ _).symm.trans hev⟩
              · rintro ⟨u, hu, hev⟩
                exact ⟨flipWireIdx v u, ⟨u, hu, rfl⟩, (hstep u _ _).trans hev⟩
          | bigAnd ws =>
              dsimp only [flipGateOp]
              simp only [decide_eq_decide, Finset.mem_image]
              constructor
              · intro hall u hu
                exact (hstep u _ _).symm.trans (hall (flipWireIdx v u) ⟨u, hu, rfl⟩)
              · rintro hall _ ⟨u, hu, rfl⟩
                exact (hstep u _ _).trans (hall u hu)
          | modP ws =>
              dsimp only [flipGateOp]
              refine congrArg (fun k : Nat => decide (k % p ≠ 0)) ?_
              symm
              refine Finset.card_bij (fun u _ => flipWireIdx v u) ?_ ?_ ?_
              · intro u hu
                obtain ⟨huw, huev⟩ := Finset.mem_filter.mp hu
                exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ huw, (hstep u _ _).trans huev⟩
              · intro a _ b _ hab
                exact flipWireIdx_inj v hab
              · intro y hy
                obtain ⟨hyw, hyev⟩ := Finset.mem_filter.mp hy
                rcases Finset.mem_image.mp hyw with ⟨u, hu, rfl⟩
                exact ⟨u, Finset.mem_filter.mpr ⟨hu, (hstep u _ _).symm.trans hyev⟩, rfl⟩

/-- `flipInputs C v` evaluates `C` at `x ⊕ v`. -/
theorem AC0pLitCircuit.flipInputs_eval {n p : Nat} (C : AC0pLitCircuit n p) (v x : Cube n) :
    (C.flipInputs v).eval x = C.eval (fun j => xor (x j) (v j)) :=
  C.flipInputs_evalWire v x C.output

/-- Internal DAG gate bank sharing bottom `.not` gates `0..n-1` once (`[Hir17-E6]`). -/
private structure AC0pDagBundle (n p : Nat) where
  numGates : Nat
  notFloor : n ≤ numGates
  gates : (i : Fin numGates) → AC0pGateOp (n + i.val)

private def AC0pDagBundle.base (n p : Nat) : AC0pDagBundle n p where
  numGates := n
  notFloor := le_rfl
  gates i := .not ⟨i.val, by omega⟩

private def AC0pDagBundle.evalWire {n p : Nat} (B : AC0pDagBundle n p) (x : Cube n)
    (w : Fin (n + B.numGates)) : Bool :=
  let D : AC0pDagCircuit n p := ⟨B.numGates, B.gates, w⟩
  D.evalWire x w

private def AC0pDagBundle.wireDepth {n p : Nat} (B : AC0pDagBundle n p)
    (w : Fin (n + B.numGates)) : Nat :=
  let D : AC0pDagCircuit n p := ⟨B.numGates, B.gates, w⟩
  D.wireDepth w

private theorem AC0pDagBundle.base_spec {n p : Nat} (x : Cube n) :
    (∀ i : Fin n, (AC0pDagBundle.base n p).evalWire x
        ⟨i.val, by dsimp only [AC0pDagBundle.base]; omega⟩ = x i ∧
      (AC0pDagBundle.base n p).wireDepth
        ⟨i.val, by dsimp only [AC0pDagBundle.base]; omega⟩ = 0) ∧
    (∀ i : Fin n, (AC0pDagBundle.base n p).evalWire x
        ⟨n + i.val, by dsimp only [AC0pDagBundle.base]; omega⟩ = !(x i) ∧
      (AC0pDagBundle.base n p).wireDepth
        ⟨n + i.val, by dsimp only [AC0pDagBundle.base]; omega⟩ = 0) := by
  constructor
  · intro i
    constructor
    · dsimp only [AC0pDagBundle.evalWire]
      unfold AC0pDagCircuit.evalWire
      simp only [i.isLt, ↓reduceDIte]
    · dsimp only [AC0pDagBundle.wireDepth]
      unfold AC0pDagCircuit.wireDepth
      simp only [i.isLt, ↓reduceDIte]
  · intro i
    constructor
    · dsimp only [AC0pDagBundle.evalWire]
      conv_lhs => unfold AC0pDagCircuit.evalWire
      simp only [show ¬ n + i.val < n by omega, ↓reduceDIte, AC0pDagBundle.base,
        show n + i.val - n = i.val by omega]
      unfold AC0pDagCircuit.evalWire
      simp only [i.isLt, ↓reduceDIte]
    · dsimp only [AC0pDagBundle.wireDepth]
      conv_lhs => unfold AC0pDagCircuit.wireDepth
      simp only [show ¬ n + i.val < n by omega, ↓reduceDIte, AC0pDagBundle.base,
        show n + i.val - n = i.val by omega]
      unfold AC0pDagCircuit.wireDepth
      simp only [i.isLt, ↓reduceDIte]

private def liftLitWire {n D m : Nat} (hD : n ≤ D) (u : Fin (2 * n + m)) : Fin (n + (D + m)) :=
  if h : u.val < 2 * n then ⟨u.val, by omega⟩
  else ⟨n + D + (u.val - 2 * n), by omega⟩

private def liftLitWireTo {n D j k : Nat} (hD : n ≤ D) (hle : D + j ≤ k)
    (u : Fin (2 * n + j)) : Fin (n + k) :=
  if h : u.val < 2 * n then ⟨u.val, by omega⟩
  else ⟨n + D + (u.val - 2 * n), by omega⟩

private theorem liftLitWireTo_inj {n D j k : Nat} (hD : n ≤ D) (hle : D + j ≤ k) :
    Function.Injective (liftLitWireTo hD hle) := by
  intro a b h
  apply Fin.ext
  dsimp only [liftLitWireTo] at h
  split_ifs at h with ha hb <;> simp only [Fin.ext_iff] at h <;> omega

private theorem liftLitWireTo_val {n D j k m : Nat} (hD : n ≤ D) (hle : D + j ≤ k) (hjm : j ≤ m)
    (u : Fin (2 * n + j)) :
    (liftLitWireTo hD hle u).val = (liftLitWire hD ⟨u.val, by omega⟩ : Fin (n + (D + m))).val := by
  dsimp only [liftLitWireTo, liftLitWire]
  split_ifs <;> rfl

private def liftLitGateOpTo {n D j k : Nat} (hD : n ≤ D) (hle : D + j ≤ k) :
    AC0pGateOp (2 * n + j) → AC0pGateOp (n + k)
  | .const b => .const b
  | .not u => .not (liftLitWireTo hD hle u)
  | .bigOr ws => .bigOr (ws.image (liftLitWireTo hD hle))
  | .bigAnd ws => .bigAnd (ws.image (liftLitWireTo hD hle))
  | .modP ws => .modP (ws.image (liftLitWireTo hD hle))

private def AC0pDagBundle.snocLit {n p : Nat} (B : AC0pDagBundle n p) (C : AC0pLitCircuit n p) :
    AC0pDagBundle n p where
  numGates := B.numGates + C.numGates
  notFloor := le_trans B.notFloor (Nat.le_add_right _ _)
  gates i :=
    if hi : i.val < B.numGates then
      B.gates ⟨i.val, hi⟩
    else
      liftLitGateOpTo B.notFloor (by omega : B.numGates + (i.val - B.numGates) ≤ i.val)
        (C.gates ⟨i.val - B.numGates, by omega⟩)

private def evalDagOp {p k : Nat} (f : Fin k → Bool) : AC0pGateOp k → Bool
  | .const b => b
  | .not u => !(f u)
  | .bigOr ws => decide (∃ u ∈ ws, f u = true)
  | .bigAnd ws => decide (∀ u ∈ ws, f u = true)
  | .modP ws => decide ((Finset.filter (fun u => f u = true) ws).card % p ≠ 0)

private def depthDagOp {k : Nat} (f : Fin k → Nat) : AC0pGateOp k → Nat
  | .const _ => 0
  | .not u => f u
  | .bigOr ws => 1 + ws.sup f
  | .bigAnd ws => 1 + ws.sup f
  | .modP ws => 1 + ws.sup f

private theorem evalDagOp_congr {p k : Nat} {f₁ f₂ : Fin k → Bool}
    (hf : ∀ u : Fin k, f₁ u = f₂ u) {g₁ g₂ : AC0pGateOp k} (hg : g₁ = g₂) :
    evalDagOp (p := p) f₁ g₁ = evalDagOp (p := p) f₂ g₂ := by
  subst hg
  cases g₁ with
  | const _ => rfl
  | not u => exact congrArg Bool.not (hf u)
  | bigOr ws =>
      simp only [evalDagOp, decide_eq_decide]
      exact exists_congr fun u => and_congr_right fun _ => by rw [hf u]
  | bigAnd ws =>
      simp only [evalDagOp, decide_eq_decide]
      exact forall₂_congr fun u _ => by rw [hf u]
  | modP ws =>
      dsimp only [evalDagOp]
      exact congrArg (fun m : Nat => decide (m % p ≠ 0))
        (congrArg Finset.card (Finset.filter_congr fun u _ => by rw [hf u]))

private theorem evalDagOp_heq {p k₁ k₂ : Nat} (hk : k₁ = k₂)
    {f₁ : Fin k₁ → Bool} {f₂ : Fin k₂ → Bool}
    (hf : ∀ u : Fin k₁, f₁ u = f₂ ⟨u.val, hk ▸ u.isLt⟩)
    {g₁ : AC0pGateOp k₁} {g₂ : AC0pGateOp k₂} (hg : HEq g₁ g₂) :
    evalDagOp (p := p) f₁ g₁ = evalDagOp (p := p) f₂ g₂ := by
  subst hk; cases hg
  exact evalDagOp_congr (fun u => hf u) rfl

private theorem depthDagOp_congr {k : Nat} {f₁ f₂ : Fin k → Nat}
    (hf : ∀ u : Fin k, f₁ u = f₂ u) {g₁ g₂ : AC0pGateOp k} (hg : g₁ = g₂) :
    depthDagOp f₁ g₁ = depthDagOp f₂ g₂ := by
  subst hg
  cases g₁ with
  | const _ => rfl
  | not u => exact hf u
  | bigOr ws =>
      dsimp only [depthDagOp]; congr 1
      exact Finset.sup_congr rfl fun u _ => hf u
  | bigAnd ws =>
      dsimp only [depthDagOp]; congr 1
      exact Finset.sup_congr rfl fun u _ => hf u
  | modP ws =>
      dsimp only [depthDagOp]; congr 1
      exact Finset.sup_congr rfl fun u _ => hf u

private theorem depthDagOp_heq {k₁ k₂ : Nat} (hk : k₁ = k₂)
    {f₁ : Fin k₁ → Nat} {f₂ : Fin k₂ → Nat}
    (hf : ∀ u : Fin k₁, f₁ u = f₂ ⟨u.val, hk ▸ u.isLt⟩)
    {g₁ : AC0pGateOp k₁} {g₂ : AC0pGateOp k₂} (hg : HEq g₁ g₂) :
    depthDagOp f₁ g₁ = depthDagOp f₂ g₂ := by
  subst hk; cases hg
  exact depthDagOp_congr hf rfl

private theorem dag_evalWire_step {n p : Nat} (D : AC0pDagCircuit n p) (x : Cube n)
    (w : Fin (n + D.numGates)) (hw : ¬ w.val < n) :
    D.evalWire x w = evalDagOp (p := p)
      (fun u : Fin (n + (⟨w.val - n, by omega⟩ : Fin D.numGates).val) =>
        D.evalWire x ⟨u.val, by have := u.isLt; omega⟩)
      (D.gates ⟨w.val - n, by omega⟩) := by
  conv_lhs => unfold AC0pDagCircuit.evalWire
  simp only [hw, ↓reduceDIte]
  cases D.gates ⟨w.val - n, by omega⟩ <;> rfl

private theorem dag_wireDepth_step {n p : Nat} (D : AC0pDagCircuit n p)
    (w : Fin (n + D.numGates)) (hw : ¬ w.val < n) :
    D.wireDepth w = depthDagOp
      (fun u : Fin (n + (⟨w.val - n, by omega⟩ : Fin D.numGates).val) =>
        D.wireDepth ⟨u.val, by have := u.isLt; omega⟩)
      (D.gates ⟨w.val - n, by omega⟩) := by
  conv_lhs => unfold AC0pDagCircuit.wireDepth
  simp only [hw, ↓reduceDIte]
  cases D.gates ⟨w.val - n, by omega⟩ <;> rfl

private theorem dep_congr_heq {α : Nat → Type*} {m : Nat} (f : (i : Fin m) → α i.val)
    {i₁ i₂ : Fin m} (h : i₁ = i₂) : HEq (f i₁) (f i₂) := by
  subst h; exact HEq.rfl

private theorem liftLitGateOpTo_eq_of_val {n D j₁ j₂ k : Nat} (hD : n ≤ D)
    (hle₁ : D + j₁ ≤ k) (hle₂ : D + j₂ ≤ k) (hj : j₁ = j₂)
    (g₁ : AC0pGateOp (2 * n + j₁)) (g₂ : AC0pGateOp (2 * n + j₂)) (hg : HEq g₁ g₂) :
    liftLitGateOpTo hD hle₁ g₁ = liftLitGateOpTo hD hle₂ g₂ := by
  subst hj; cases hg; rfl

private theorem dag_prefix_agree {n p : Nat} (D₁ D₂ : AC0pDagCircuit n p)
    (hlen : D₁.numGates ≤ D₂.numGates)
    (hgates : ∀ i : Fin D₁.numGates,
      D₂.gates ⟨i.val, lt_of_lt_of_le i.isLt hlen⟩ = D₁.gates i)
    (x : Cube n) (w : Fin (n + D₁.numGates)) :
    D₂.evalWire x ⟨w.val, by omega⟩ = D₁.evalWire x w ∧
    D₂.wireDepth ⟨w.val, by omega⟩ = D₁.wireDepth w := by
  suffices hgen : ∀ m : Nat, ∀ w : Fin (n + D₁.numGates), w.val = m →
      D₂.evalWire x ⟨w.val, by omega⟩ = D₁.evalWire x w ∧
      D₂.wireDepth ⟨w.val, by omega⟩ = D₁.wireDepth w from
    hgen w.val w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro w hw
      by_cases hlt : w.val < n
      · constructor
        · unfold AC0pDagCircuit.evalWire; simp only [hlt, ↓reduceDIte]
        · unfold AC0pDagCircuit.wireDepth; simp only [hlt, ↓reduceDIte]
      · have heq_g := hgates ⟨w.val - n, by omega⟩
        constructor
        · rw [dag_evalWire_step D₂ x ⟨w.val, by omega⟩ hlt, dag_evalWire_step D₁ x w hlt]
          refine evalDagOp_congr (fun u => ?_) heq_g
          have h1 := (ih u.val (by have := u.isLt; dsimp at this; omega)
            ⟨u.val, by have := u.isLt; dsimp at this; omega⟩ rfl).1
          exact h1
        · rw [dag_wireDepth_step D₂ ⟨w.val, by omega⟩ hlt, dag_wireDepth_step D₁ w hlt]
          refine depthDagOp_congr (fun u => ?_) heq_g
          have h2 := (ih u.val (by have := u.isLt; dsimp at this; omega)
            ⟨u.val, by have := u.isLt; dsimp at this; omega⟩ rfl).2
          exact h2

private theorem AC0pDagBundle.snocLit_prefix {n p : Nat} (B : AC0pDagBundle n p)
    (C : AC0pLitCircuit n p) (x : Cube n) (w : Fin (n + B.numGates)) :
    (B.snocLit C).evalWire x ⟨w.val, by dsimp only [AC0pDagBundle.snocLit]; omega⟩ =
      B.evalWire x w ∧
    (B.snocLit C).wireDepth ⟨w.val, by dsimp only [AC0pDagBundle.snocLit]; omega⟩ =
      B.wireDepth w := by
  let D₁ : AC0pDagCircuit n p := ⟨B.numGates, B.gates, w⟩
  let D₂ : AC0pDagCircuit n p :=
    ⟨(B.snocLit C).numGates, (B.snocLit C).gates,
      ⟨w.val, by dsimp only [AC0pDagBundle.snocLit]; omega⟩⟩
  exact dag_prefix_agree D₁ D₂ (by dsimp only [D₁, D₂, AC0pDagBundle.snocLit]; omega)
    (fun i => by
      change (B.snocLit C).gates ⟨i.val, _⟩ = B.gates i
      dsimp only [AC0pDagBundle.snocLit]
      split_ifs with hi
      · rfl
      · exact False.elim (hi i.isLt))
    x w

private theorem liftLitWireTo_snoc_cast {n p : Nat} (B : AC0pDagBundle n p)
    (C : AC0pLitCircuit n p) {j : Nat} (hle : B.numGates + j ≤ n + B.numGates + j - n)
    (hj : j ≤ C.numGates) (u : Fin (2 * n + j)) :
    (⟨(liftLitWireTo B.notFloor hle u).val, by
      have := (liftLitWireTo B.notFloor hle u).isLt
      dsimp only [AC0pDagBundle.snocLit]; omega⟩ : Fin (n + (B.snocLit C).numGates)) =
      liftLitWire B.notFloor ⟨u.val, by omega⟩ :=
  Fin.ext (liftLitWireTo_val B.notFloor hle hj u)

private theorem AC0pDagBundle.snocLit_lit {n p : Nat} (B : AC0pDagBundle n p)
    (C : AC0pLitCircuit n p) (x : Cube n)
    (hnot : ∀ i : Fin n, B.evalWire x ⟨n + i.val, by have := B.notFloor; omega⟩ = !(x i) ∧
      B.wireDepth ⟨n + i.val, by have := B.notFloor; omega⟩ = 0)
    (w : Fin (2 * n + C.numGates)) :
    (B.snocLit C).evalWire x (liftLitWire B.notFloor w) = C.evalWire x w ∧
    (B.snocLit C).wireDepth (liftLitWire B.notFloor w) = C.wireDepth w := by
  suffices hgen : ∀ m : Nat, ∀ w : Fin (2 * n + C.numGates), w.val = m →
      (B.snocLit C).evalWire x (liftLitWire B.notFloor w) = C.evalWire x w ∧
      (B.snocLit C).wireDepth (liftLitWire B.notFloor w) = C.wireDepth w from
    hgen w.val w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
      intro w hw
      by_cases h1 : w.val < n
      · have hlw : liftLitWire B.notFloor w = ⟨w.val, by omega⟩ := by
          dsimp only [liftLitWire]; simp only [show w.val < 2 * n by omega, ↓reduceDIte]
        have hcongr_ev : (B.snocLit C).evalWire x (liftLitWire B.notFloor w) =
            (B.snocLit C).evalWire x ⟨w.val, by dsimp only [AC0pDagBundle.snocLit]; omega⟩ :=
          congrArg ((B.snocLit C).evalWire x) (Fin.ext (congrArg Fin.val hlw))
        have hcongr_dp : (B.snocLit C).wireDepth (liftLitWire B.notFloor w) =
            (B.snocLit C).wireDepth ⟨w.val, by dsimp only [AC0pDagBundle.snocLit]; omega⟩ :=
          congrArg (B.snocLit C).wireDepth (Fin.ext (congrArg Fin.val hlw))
        rw [hcongr_ev, hcongr_dp]
        constructor
        · dsimp only [AC0pDagBundle.evalWire]
          unfold AC0pDagCircuit.evalWire AC0pLitCircuit.evalWire
          simp only [h1, ↓reduceDIte]
        · dsimp only [AC0pDagBundle.wireDepth]
          unfold AC0pDagCircuit.wireDepth AC0pLitCircuit.wireDepth
          simp only [h1, show w.val < 2 * n by omega, ↓reduceDIte]
      · by_cases h2 : w.val < 2 * n
        · have hlw : liftLitWire B.notFloor w = ⟨w.val, by have := B.notFloor; omega⟩ := by
            dsimp only [liftLitWire]; simp only [h2, ↓reduceDIte]
          have hcongr_ev : (B.snocLit C).evalWire x (liftLitWire B.notFloor w) =
              (B.snocLit C).evalWire x ⟨w.val, by
                have := B.notFloor; dsimp only [AC0pDagBundle.snocLit]; omega⟩ :=
            congrArg ((B.snocLit C).evalWire x) (Fin.ext (congrArg Fin.val hlw))
          have hcongr_dp : (B.snocLit C).wireDepth (liftLitWire B.notFloor w) =
              (B.snocLit C).wireDepth ⟨w.val, by
                have := B.notFloor; dsimp only [AC0pDagBundle.snocLit]; omega⟩ :=
            congrArg (B.snocLit C).wireDepth (Fin.ext (congrArg Fin.val hlw))
          rw [hcongr_ev, hcongr_dp]
          let i : Fin n := ⟨w.val - n, by omega⟩
          have heq_w : (⟨w.val, by have := B.notFloor; dsimp only [AC0pDagBundle.snocLit]; omega⟩ :
                Fin (n + (B.snocLit C).numGates)) =
              ⟨(⟨n + i.val, by have := B.notFloor; omega⟩ : Fin (n + B.numGates)).val, by
                have := B.notFloor; dsimp only [AC0pDagBundle.snocLit]; omega⟩ :=
            Fin.ext (by dsimp only [i]; omega)
          obtain ⟨he, hd⟩ := B.snocLit_prefix C x ⟨n + i.val, by have := B.notFloor; omega⟩
          obtain ⟨he0, hd0⟩ := hnot i
          rw [heq_w, he, hd, he0, hd0]
          constructor
          · unfold AC0pLitCircuit.evalWire
            simp only [h1, h2, ↓reduceDIte]
            rfl
          · unfold AC0pLitCircuit.wireDepth
            simp only [h2, ↓reduceDIte]
        · have hlw : liftLitWire B.notFloor w = ⟨n + B.numGates + (w.val - 2 * n), by omega⟩ := by
            dsimp only [liftLitWire]; simp only [h2, ↓reduceDIte]
          let D : AC0pDagCircuit n p :=
            ⟨(B.snocLit C).numGates, (B.snocLit C).gates,
              ⟨n + B.numGates + (w.val - 2 * n), by dsimp only [AC0pDagBundle.snocLit]; omega⟩⟩
          have hcongr_ev : (B.snocLit C).evalWire x (liftLitWire B.notFloor w) =
              D.evalWire x D.output :=
            congrArg ((B.snocLit C).evalWire x) (Fin.ext (congrArg Fin.val hlw))
          have hcongr_dp : (B.snocLit C).wireDepth (liftLitWire B.notFloor w) =
              D.wireDepth D.output :=
            congrArg (B.snocLit C).wireDepth (Fin.ext (congrArg Fin.val hlw))
          rw [hcongr_ev, hcongr_dp]
          let j : Fin C.numGates := ⟨w.val - 2 * n, by omega⟩
          have hnot_n : ¬ D.output.val < n := by dsimp only [D]; omega
          have hidx_eq : (⟨(n + B.numGates + j.val - n) - B.numGates, by omega⟩ : Fin C.numGates) =
              j := Fin.ext (by dsimp only [j]; omega)
          have hle_j : B.numGates + j.val ≤ n + B.numGates + j.val - n := by omega
          have heq_gate : D.gates ⟨D.output.val - n, by
                dsimp only [D, AC0pDagBundle.snocLit]; omega⟩ =
              liftLitGateOpTo B.notFloor hle_j (C.gates j) := by
            dsimp only [D, AC0pDagBundle.snocLit]
            simp only [show ¬ n + B.numGates + (w.val - 2 * n) - n < B.numGates by omega, ↓reduceDIte]
            exact liftLitGateOpTo_eq_of_val B.notFloor _ _ (by dsimp only [j]; omega) _ _
              (dep_congr_heq (α := fun k => AC0pGateOp (2 * n + k)) C.gates hidx_eq)
          have hstep_ev : ∀ (u : Fin (2 * n + j.val))
              (h1u : (liftLitWireTo B.notFloor hle_j u).val < n + D.numGates)
              (h2u : u.val < 2 * n + C.numGates),
              D.evalWire x ⟨(liftLitWireTo B.notFloor hle_j u).val, h1u⟩ =
                C.evalWire x ⟨u.val, h2u⟩ := by
            intro u h1u h2u
            have hu_lt : u.val < m := by have := u.isLt; dsimp only [j] at this; omega
            have hu_cast : (⟨(liftLitWireTo B.notFloor hle_j u).val, h1u⟩ :
                  Fin (n + (B.snocLit C).numGates)) =
                liftLitWire B.notFloor ⟨u.val, h2u⟩ :=
              Fin.ext (liftLitWireTo_val B.notFloor hle_j (le_of_lt j.isLt) u)
            let D_u : AC0pDagCircuit n p :=
              ⟨(B.snocLit C).numGates, (B.snocLit C).gates, liftLitWire B.notFloor ⟨u.val, h2u⟩⟩
            have hO := (dag_prefix_agree D_u D le_rfl (fun _ => rfl) x
              ⟨(liftLitWireTo B.notFloor hle_j u).val, h1u⟩).1
            exact hO.trans ((congrArg (D_u.evalWire x) hu_cast).trans
              (ih u.val hu_lt ⟨u.val, h2u⟩ rfl).1)
          have hstep_dp : ∀ (u : Fin (2 * n + j.val))
              (h1u : (liftLitWireTo B.notFloor hle_j u).val < n + D.numGates)
              (h2u : u.val < 2 * n + C.numGates),
              D.wireDepth ⟨(liftLitWireTo B.notFloor hle_j u).val, h1u⟩ =
                C.wireDepth ⟨u.val, h2u⟩ := by
            intro u h1u h2u
            have hu_lt : u.val < m := by have := u.isLt; dsimp only [j] at this; omega
            have hu_cast : (⟨(liftLitWireTo B.notFloor hle_j u).val, h1u⟩ :
                  Fin (n + (B.snocLit C).numGates)) =
                liftLitWire B.notFloor ⟨u.val, h2u⟩ :=
              Fin.ext (liftLitWireTo_val B.notFloor hle_j (le_of_lt j.isLt) u)
            let D_u : AC0pDagCircuit n p :=
              ⟨(B.snocLit C).numGates, (B.snocLit C).gates, liftLitWire B.notFloor ⟨u.val, h2u⟩⟩
            have hO := (dag_prefix_agree D_u D le_rfl (fun _ => rfl) x
              ⟨(liftLitWireTo B.notFloor hle_j u).val, h1u⟩).2
            exact hO.trans ((congrArg D_u.wireDepth hu_cast).trans
              (ih u.val hu_lt ⟨u.val, h2u⟩ rfl).2)
          constructor
          · rw [dag_evalWire_step D x D.output hnot_n, lit_evalWire_step C x w h1 h2]
            refine (evalDagOp_congr (fun _ => rfl) heq_gate).trans ?_
            dsimp only [evalDagOp]
            cases C.gates j with
            | const b => rfl
            | not u =>
                dsimp only [liftLitGateOpTo, evalDagOp]
                exact congrArg Bool.not (hstep_ev u _ _)
            | bigOr ws =>
                dsimp only [liftLitGateOpTo, evalDagOp]
                simp only [decide_eq_decide, Finset.mem_image]
                constructor
                · rintro ⟨_, ⟨u, hu, rfl⟩, hev⟩
                  exact ⟨u, hu, (hstep_ev u _ _).symm.trans hev⟩
                · rintro ⟨u, hu, hev⟩
                  exact ⟨liftLitWireTo B.notFloor hle_j u, ⟨u, hu, rfl⟩, (hstep_ev u _ _).trans hev⟩
            | bigAnd ws =>
                dsimp only [liftLitGateOpTo, evalDagOp]
                simp only [decide_eq_decide, Finset.mem_image]
                constructor
                · intro hall u hu
                  exact (hstep_ev u _ _).symm.trans (hall _ ⟨u, hu, rfl⟩)
                · rintro hall _ ⟨u, hu, rfl⟩
                  exact (hstep_ev u _ _).trans (hall u hu)
            | modP ws =>
                dsimp only [liftLitGateOpTo, evalDagOp]
                refine congrArg (fun k : Nat => decide (k % p ≠ 0)) ?_
                symm
                refine Finset.card_bij (fun u _ => liftLitWireTo B.notFloor hle_j u) ?_ ?_ ?_
                · intro u hu
                  obtain ⟨huw, huev⟩ := Finset.mem_filter.mp hu
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_image_of_mem _ huw, (hstep_ev u _ _).trans huev⟩
                · intro a _ b _ hab
                  exact liftLitWireTo_inj B.notFloor _ hab
                · intro y hy
                  obtain ⟨hyw, hyev⟩ := Finset.mem_filter.mp hy
                  rcases Finset.mem_image.mp hyw with ⟨u, hu, rfl⟩
                  exact ⟨u, Finset.mem_filter.mpr ⟨hu, (hstep_ev u _ _).symm.trans hyev⟩, rfl⟩
          · rw [dag_wireDepth_step D D.output hnot_n, lit_wireDepth_step C w h2]
            refine (depthDagOp_congr (fun _ => rfl) heq_gate).trans ?_
            dsimp only [depthDagOp]
            cases C.gates j with
            | const _ => rfl
            | not u =>
                dsimp only [liftLitGateOpTo, depthDagOp]
                exact hstep_dp u _ _
            | bigOr ws =>
                dsimp only [liftLitGateOpTo, depthDagOp]
                congr 1; rw [Finset.sup_image]
                refine Finset.sup_congr rfl fun u _ => hstep_dp u _ _
            | bigAnd ws =>
                dsimp only [liftLitGateOpTo, depthDagOp]
                congr 1; rw [Finset.sup_image]
                refine Finset.sup_congr rfl fun u _ => hstep_dp u _ _
            | modP ws =>
                dsimp only [liftLitGateOpTo, depthDagOp]
                congr 1; rw [Finset.sup_image]
                refine Finset.sup_congr rfl fun u _ => hstep_dp u _ _

private def compileBundle {n p : Nat} :
    List (AC0pLitCircuit n p) → (B : AC0pDagBundle n p) × List (Fin (n + B.numGates))
  | [] => ⟨AC0pDagBundle.base n p, []⟩
  | C :: Cs =>
      let ⟨B, outs⟩ := compileBundle Cs
      let B' := B.snocLit C
      let outs' := outs.map fun w => ⟨w.val, by dsimp only [B', AC0pDagBundle.snocLit]; omega⟩
      let outC : Fin (n + B'.numGates) :=
        ⟨(liftLitWire B.notFloor C.output).val, by
          have := (liftLitWire B.notFloor C.output).isLt
          dsimp only [B', AC0pDagBundle.snocLit]; omega⟩
      ⟨B', outC :: outs'⟩

private theorem compileBundle_spec {n p : Nat} (L : List (AC0pLitCircuit n p)) :
    let ⟨B, outs⟩ := compileBundle L
    B.numGates = n + (L.map AC0pLitCircuit.size).sum ∧
    (∀ x (i : Fin n), B.evalWire x ⟨n + i.val, by have := B.notFloor; omega⟩ = !(x i) ∧
      B.wireDepth ⟨n + i.val, by have := B.notFloor; omega⟩ = 0) ∧
    (∀ x, (∃ w ∈ outs, B.evalWire x w = true) ↔ (∃ C ∈ L, C.eval x = true)) ∧
    (∀ w ∈ outs, B.wireDepth w ≤ L.foldr (fun C acc => max C.depth acc) 0) := by
  induction L with
  | nil =>
      refine ⟨rfl, fun x => (AC0pDagBundle.base_spec x).2, fun _ => by simp, fun _ h => nomatch h⟩
  | cons C Cs ih =>
      rcases hcb : compileBundle Cs with ⟨B, outs⟩
      rw [hcb] at ih
      rcases ih with ⟨hsz, hnot, heval, hdep⟩
      have hB_le : n ≤ B.numGates := B.notFloor
      dsimp only [compileBundle]
      rw [hcb]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [AC0pDagBundle.snocLit]
        rw [hsz]
        simp only [List.map_cons, List.sum_cons, AC0pLitCircuit.size]
        ring
      · intro x i
        have hi_lt : n + i.val < n + B.numGates := by omega
        obtain ⟨he, hd⟩ := B.snocLit_prefix C x ⟨n + i.val, hi_lt⟩
        obtain ⟨he0, hd0⟩ := hnot x i
        exact ⟨he.trans he0, hd.trans hd0⟩
      · intro x
        have hC_raw := (B.snocLit_lit C x (hnot x) C.output).1
        have hC : (B.snocLit C).evalWire x ⟨(liftLitWire B.notFloor C.output).val, by
            have := (liftLitWire B.notFloor C.output).isLt
            dsimp only [AC0pDagBundle.snocLit]; omega⟩ = C.evalWire x C.output :=
          (congrArg ((B.snocLit C).evalWire x) (Fin.ext rfl)).trans hC_raw
        constructor
        · rintro ⟨w, hw, hew⟩
          rw [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact ⟨C, List.mem_cons_self, hC.symm.trans hew⟩
          · rcases List.mem_map.mp hw with ⟨w', hw', rfl⟩
            have hw'' := (B.snocLit_prefix C x w').1
            obtain ⟨C', hC'mem, hC'ev⟩ := (heval x).mp ⟨w', hw', hw''.symm.trans hew⟩
            exact ⟨C', List.mem_cons_of_mem _ hC'mem, hC'ev⟩
        · rintro ⟨C', hC'mem, hC'ev⟩
          rw [List.mem_cons] at hC'mem
          rcases hC'mem with rfl | hC'mem
          · exact ⟨_, List.mem_cons_self, hC.trans hC'ev⟩
          · obtain ⟨w', hw', hew'⟩ := (heval x).mpr ⟨C', hC'mem, hC'ev⟩
            refine ⟨⟨w'.val, by dsimp only [AC0pDagBundle.snocLit]; omega⟩,
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w', hw', rfl⟩), ?_⟩
            exact (B.snocLit_prefix C x w').1.trans hew'
      · rintro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hw
        · have hC_raw := (B.snocLit_lit C (fun _ => false) (hnot _) C.output).2
          have hCd : (B.snocLit C).wireDepth ⟨(liftLitWire B.notFloor C.output).val, by
              have := (liftLitWire B.notFloor C.output).isLt
              dsimp only [AC0pDagBundle.snocLit]; omega⟩ = C.wireDepth C.output :=
            (congrArg (B.snocLit C).wireDepth (Fin.ext rfl)).trans hC_raw
          rw [hCd]
          exact le_max_left _ _
        · rcases List.mem_map.mp hw with ⟨w', hw', rfl⟩
          rw [(B.snocLit_prefix C (fun _ => false) w').2]
          exact (hdep w' hw').trans (le_max_right _ _)

private def compileOrAC0pLitAux {n p : Nat} (B : AC0pDagBundle n p)
    (outs : List (Fin (n + B.numGates))) : AC0pDagCircuit n p where
  numGates := B.numGates + 1
  gates i :=
    if hi : i.val < B.numGates then
      B.gates ⟨i.val, hi⟩
    else
      .bigOr (outs.toFinset.image fun w => ⟨w.val, by have := w.isLt; omega⟩)
  output := ⟨n + B.numGates, by omega⟩

private theorem wireDepth_le_foldr {n p : Nat} (B : AC0pDagBundle n p)
    (outs : List (Fin (n + B.numGates))) :
    ∀ w ∈ outs, B.wireDepth w ≤ outs.foldr (fun w acc => max (B.wireDepth w) acc) 0 := by
  intro w hw_mem
  induction outs with
  | nil => nomatch hw_mem
  | cons a as ih =>
      rw [List.mem_cons] at hw_mem
      rcases hw_mem with rfl | hw_mem
      · exact le_max_left _ _
      · exact (ih hw_mem).trans (le_max_right _ _)

private theorem compileOrAC0pLitAux_spec {n p : Nat} (B : AC0pDagBundle n p)
    (outs : List (Fin (n + B.numGates))) :
    (compileOrAC0pLitAux B outs).size = B.numGates + 1 ∧
    (compileOrAC0pLitAux B outs).depth ≤ 1 + outs.foldr (fun w acc => max (B.wireDepth w) acc) 0 ∧
    ∀ x : Cube n, (compileOrAC0pLitAux B outs).eval x = outs.any fun w => B.evalWire x w := by
  let D := compileOrAC0pLitAux B outs
  have hDnum : D.numGates = B.numGates + 1 := rfl
  have hDle : B.numGates + 1 ≤ D.numGates := le_rfl
  have hpref : ∀ (x : Cube n) (w : Fin (n + B.numGates)),
      D.evalWire x ⟨w.val, by rw [hDnum]; omega⟩ = B.evalWire x w ∧
      D.wireDepth ⟨w.val, by rw [hDnum]; omega⟩ = B.wireDepth w := by
    intro x w
    exact dag_prefix_agree ⟨B.numGates, B.gates, w⟩ D
      (by dsimp only [D, compileOrAC0pLitAux]; omega)
      (fun i => by
        dsimp only [D, compileOrAC0pLitAux]
        simp only [i.isLt, ↓reduceDIte])
      x w
  have hnot_n : ¬ (n + B.numGates) < n := by omega
  have hidx : (⟨n + B.numGates - n, by dsimp only [D, compileOrAC0pLitAux]; omega⟩ :
      Fin D.numGates) =
      ⟨B.numGates, by rw [hDnum]; omega⟩ :=
    Fin.ext (by dsimp only [D, compileOrAC0pLitAux]; omega)
  have heq_out : HEq (D.gates ⟨n + B.numGates - n, by
        dsimp only [D, compileOrAC0pLitAux]; omega⟩)
      (.bigOr (outs.toFinset.image fun w => ⟨w.val, w.isLt⟩) :
        AC0pGateOp (n + B.numGates)) := by
    have hg1 : HEq (D.gates ⟨n + B.numGates - n, by dsimp only [D, compileOrAC0pLitAux]; omega⟩)
        (D.gates ⟨B.numGates, by rw [hDnum]; omega⟩) :=
      dep_congr_heq (α := fun k => AC0pGateOp (n + k)) D.gates hidx
    have hg2 : D.gates ⟨B.numGates, by rw [hDnum]; omega⟩ =
        .bigOr (outs.toFinset.image fun w => ⟨w.val, w.isLt⟩) := by
      dsimp only [D, compileOrAC0pLitAux]
      simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact hg1.trans (heq_of_eq hg2)
  have hout : D.output = ⟨n + B.numGates, by rw [hDnum]; omega⟩ := rfl
  have hdepth : D.depth ≤ 1 + outs.foldr (fun w acc => max (B.wireDepth w) acc) 0 := by
    dsimp only [AC0pDagCircuit.depth]
    rw [hout, dag_wireDepth_step _ _ hnot_n]
    have hsub : n + (⟨n + B.numGates - n, by dsimp only [D, compileOrAC0pLitAux]; omega⟩ :
        Fin D.numGates).val = n + B.numGates := by
      dsimp only; omega
    have hdp_eq := depthDagOp_heq hsub
      (f₁ := fun u : Fin (n + (⟨n + B.numGates - n,
            by dsimp only [D, compileOrAC0pLitAux]; omega⟩ : Fin D.numGates).val) =>
        D.wireDepth ⟨u.val, by have := u.isLt; dsimp at this; omega⟩)
      (f₂ := fun u : Fin (n + B.numGates) => D.wireDepth ⟨u.val, by have := u.isLt; omega⟩)
      (fun _ => rfl) heq_out
    rw [hdp_eq]
    dsimp only [depthDagOp]
    refine Nat.add_le_add_left (Finset.sup_le fun u hu => ?_) 1
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    rw [(hpref (fun _ => false) w).2]
    exact wireDepth_le_foldr B outs w (List.mem_toFinset.mp hw)
  have heval' : ∀ x : Cube n, D.eval x = outs.any fun w => B.evalWire x w := by
    intro x
    dsimp only [AC0pDagCircuit.eval]
    rw [hout, dag_evalWire_step _ x _ hnot_n]
    have hsub : n + (⟨n + B.numGates - n, by dsimp only [D, compileOrAC0pLitAux]; omega⟩ :
        Fin D.numGates).val = n + B.numGates := by
      dsimp only; omega
    have hev_eq := evalDagOp_heq (p := p) hsub
      (f₁ := fun u : Fin (n + (⟨n + B.numGates - n,
            by dsimp only [D, compileOrAC0pLitAux]; omega⟩ : Fin D.numGates).val) =>
        D.evalWire x ⟨u.val, by have := u.isLt; dsimp at this; omega⟩)
      (f₂ := fun u : Fin (n + B.numGates) => D.evalWire x ⟨u.val, by have := u.isLt; omega⟩)
      (fun _ => rfl) heq_out
    rw [hev_eq]
    dsimp only [evalDagOp]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, hew⟩
      rw [(hpref x w).1] at hew
      exact ⟨w, List.mem_toFinset.mp hw, hew⟩
    · rintro ⟨w, hw, hew⟩
      refine ⟨⟨w.val, w.isLt⟩, ⟨w, List.mem_toFinset.mpr hw, rfl⟩, ?_⟩
      rwa [(hpref x w).1]
  exact ⟨rfl, hdepth, heval'⟩

/-- Compile a disjunction `OR_{C ∈ L} C` of literal-input `AC⁰[p]` circuits into a single
`AC0pDagCircuit n p` sharing the `n` bottom `.not` gates ONCE (`[Hir17-E6]`):
`size ≤ n + 1 + ∑_{C ∈ L} C.size` and `depth ≤ 1 + max_{C ∈ L} C.depth`. -/
def compileOrAC0pLit {n p : Nat} (L : List (AC0pLitCircuit n p)) : AC0pDagCircuit n p :=
  let res := compileBundle L
  compileOrAC0pLitAux res.1 res.2

/-- **`[Hir17-E6]` Compilation Theorem:** `compileOrAC0pLit L` computes `⋁_{C ∈ L} C`, has size
`n + 1 + ∑_{C ∈ L} C.size`, and has depth `≤ 1 + max_{C ∈ L} C.depth`. -/
theorem compileOrAC0pLit_spec {n p : Nat} (L : List (AC0pLitCircuit n p)) :
    (compileOrAC0pLit L).size = n + 1 + (L.map AC0pLitCircuit.size).sum ∧
    (compileOrAC0pLit L).depth ≤ 1 + L.foldr (fun C acc => max C.depth acc) 0 ∧
    ∀ x : Cube n, (compileOrAC0pLit L).eval x = L.any fun C => C.eval x := by
  dsimp only [compileOrAC0pLit]
  obtain ⟨hsz, _, heval, hdep⟩ := compileBundle_spec L
  obtain ⟨hszA, hdepA, hevalA⟩ :=
    compileOrAC0pLitAux_spec (compileBundle L).1 (compileBundle L).2
  refine ⟨by rw [hszA, hsz]; omega, ?_, fun x => by
    rw [hevalA, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    exact heval x⟩
  refine hdepA.trans (Nat.add_le_add_left ?_ 1)
  have hrec : ∀ ws : List (Fin (n + (compileBundle L).1.numGates)),
      (∀ w ∈ ws, (compileBundle L).1.wireDepth w ≤ L.foldr (fun C acc => max C.depth acc) 0) →
      ws.foldr (fun w acc => max ((compileBundle L).1.wireDepth w) acc) 0 ≤
        L.foldr (fun C acc => max C.depth acc) 0 := by
    intro ws hws
    induction ws with
    | nil => exact Nat.zero_le _
    | cons a as ih =>
        exact max_le (hws a List.mem_cons_self)
          (ih fun w hw => hws w (List.mem_cons_of_mem _ hw))
  exact hrec _ hdep

private theorem decide_filter_cons_true {α : Type*} (p : α → Bool) (a : α) (as : List α)
    (ha : p a = true) :
    decide (((a :: as).filter p).length % 2 = 1) =
      !(decide ((as.filter p).length % 2 = 1)) := by
  have hf : (a :: as).filter p = a :: as.filter p := List.filter_cons_of_pos ha
  rw [hf, List.length_cons]
  rcases Nat.mod_two_eq_zero_or_one (as.filter p).length with hm | hm
  · rw [Nat.add_mod, hm]; rfl
  · rw [Nat.add_mod, hm]; rfl

private theorem decide_filter_cons_false {α : Type*} (p : α → Bool) (a : α) (as : List α)
    (ha : p a = false) :
    decide (((a :: as).filter p).length % 2 = 1) =
      decide ((as.filter p).length % 2 = 1) := by
  have hf : (a :: as).filter p = as.filter p := List.filter_cons_of_neg (by simp [ha])
  rw [hf]

private theorem parityBool_xor {n : Nat} (u v : Cube n) :
    parityBool n (fun i => xor (u i) (v i)) = xor (parityBool n u) (parityBool n v) := by
  let xuv : Cube n := fun i => xor (u i) (v i)
  have hfold : ∀ (xs : List (Fin n)),
      decide ((xs.filter xuv).length % 2 = 1) =
        xor (decide ((xs.filter u).length % 2 = 1))
            (decide ((xs.filter v).length % 2 = 1)) := by
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
        cases hu : u a <;> cases hv : v a
        · have huv : xuv a = false := by simp [xuv, hu, hv]
          rw [decide_filter_cons_false xuv a as huv, decide_filter_cons_false u a as hu,
            decide_filter_cons_false v a as hv, ih]
        · have huv : xuv a = true := by simp [xuv, hu, hv]
          rw [decide_filter_cons_true xuv a as huv, decide_filter_cons_false u a as hu,
            decide_filter_cons_true v a as hv, ih]
          cases decide ((as.filter u).length % 2 = 1) <;>
          cases decide ((as.filter v).length % 2 = 1) <;> rfl
        · have huv : xuv a = true := by simp [xuv, hu, hv]
          rw [decide_filter_cons_true xuv a as huv, decide_filter_cons_true u a as hu,
            decide_filter_cons_false v a as hv, ih]
          cases decide ((as.filter u).length % 2 = 1) <;>
          cases decide ((as.filter v).length % 2 = 1) <;> rfl
        · have huv : xuv a = false := by simp [xuv, hu, hv]
          rw [decide_filter_cons_false xuv a as huv, decide_filter_cons_true u a as hu,
            decide_filter_cons_true v a as hv, ih]
          cases decide ((as.filter u).length % 2 = 1) <;>
          cases decide ((as.filter v).length % 2 = 1) <;> rfl
  dsimp only [parityBool]
  have hnd : ∀ q : Fin n → Bool,
      decide (hammingWeight q % 2 = 1) =
        decide (((List.finRange n).filter q).length % 2 = 1) := fun q => by
    have hcard : hammingWeight q = ((List.finRange n).filter q).length := by
      dsimp only [hammingWeight]
      have hset : (Finset.univ.filter fun i : Fin n => q i = true) =
          ((List.finRange n).filter q).toFinset := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
          List.mem_filter, List.mem_finRange]
      rw [hset, List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange n))]
    exact congrArg (fun k => decide (k % 2 = 1)) hcard
  simp only [hnd]
  exact hfold (List.finRange n)

/-- **`Hir17` Theorem 4 (Exponential `AC⁰[p]` One-Sided Correlation Bound with `Parity_n`, `[Hir17-E6]`):**
For any odd prime `p`, `n ≥ 1`, depth bound `d`, and parameter `ℓ ≥ 1` satisfying
`4 * ((ℓ * (p - 1))^(d + 1) + 2)^2 ≤ n + 1` and `4 * (n + 1) < p ^ ℓ`, any `AC0pLitCircuit n p`
of depth `≤ d` with `C⁻¹(1) ⊆ Parity_n⁻¹(1)` satisfies:
`Pr_{x ∼ {0,1}^n}[C(x) = Parity_n(x)] ≤ 1 / 2 + 2 * (1 + n * ln 2) * |C| / (p^ℓ - 4 * (n + 1))`. -/
theorem hir17_theorem_4_ac0p_one_sided_correlation {p n d ℓ : Nat} [Fact p.Prime]
    (hp2 : p ≠ 2) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ)
    (hsmol : 4 * ((ℓ * (p - 1)) ^ (d + 1) + 2) ^ 2 ≤ n + 1)
    (hguard : 4 * (n + 1) < p ^ ℓ)
    (C : AC0pLitCircuit n p) (hdepth : C.depth ≤ d)
    (h1 : ∀ x : Cube n, C.eval x = true → parityBool n x = true) :
    ((Finset.univ.filter fun x : Cube n => C.eval x = parityBool n x).card : ℝ) /
        ((2 ^ n : Nat) : ℝ) ≤
      1 / 2 + 2 * (1 + (n : ℝ) * Real.log 2) * (C.size : ℝ) /
        ((p : ℝ) ^ ℓ - 4 * ((n : ℝ) + 1)) := by
  let U := Support (parityBool n)
  let Q := { v : Cube n // parityBool n v = false }
  have hpar_eq : ∀ x : Cube n, modQBool 2 n x = parityBool n x := fun x => by
    dsimp only [modQBool, parityBool]
    have hmod : hammingWeight x % 2 ≠ 0 ↔ hammingWeight x % 2 = 1 := by omega
    simp [hmod]
  have hQ_eq_U : Fintype.card Q = Fintype.card U := by
    let i0 : Fin n := ⟨0, by omega⟩
    refine Fintype.card_congr ?_
    exact
      { toFun := fun v => ⟨Function.update v.1 i0 (!(v.1 i0)), by
          have h1 := PNP.MonotoneKWAndRazborovBarrier.parityFn_update_not v.1 i0
          rw [Depth3FormulaDualityCore.parityFn_eq_parityBool,
            Depth3FormulaDualityCore.parityFn_eq_parityBool] at h1
          rw [h1, v.2]; rfl⟩
        invFun := fun u => ⟨Function.update u.1 i0 (!(u.1 i0)), by
          have h1 := PNP.MonotoneKWAndRazborovBarrier.parityFn_update_not u.1 i0
          rw [Depth3FormulaDualityCore.parityFn_eq_parityBool,
            Depth3FormulaDualityCore.parityFn_eq_parityBool] at h1
          rw [h1, u.2]; rfl⟩
        left_inv := fun v => Subtype.ext (funext fun j => by
          by_cases hj : j = i0
          · subst hj; simp
          · simp [Function.update_of_ne hj])
        right_inv := fun u => Subtype.ext (funext fun j => by
          by_cases hj : j = i0
          · subst hj; simp
          · simp [Function.update_of_ne hj]) }
  have hUQ_sum : Fintype.card U + Fintype.card Q = 2 ^ n := by
    have h1' : Fintype.card U = (Finset.univ.filter fun x : Cube n => parityBool n x = true).card :=
      Fintype.card_subtype _
    have h2' : Fintype.card Q = (Finset.univ.filter fun x : Cube n => parityBool n x = false).card :=
      Fintype.card_subtype _
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Cube n))) (fun x : Cube n => parityBool n x = true)
    have hnot_eq : (Finset.univ.filter fun x : Cube n => ¬ parityBool n x = true) =
        Finset.univ.filter (fun x : Cube n => parityBool n x = false) := by
      ext x; simp [Bool.not_eq_true]
    rw [← h1', hnot_eq, ← h2', Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hpart
    exact hpart
  have h2n_split : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ]
    ring
  have hQcard : Fintype.card Q = 2 ^ (n - 1) := by omega
  have hUcard : Fintype.card U = 2 ^ (n - 1) := by omega
  let accSet := Finset.univ.filter fun u : U => C.eval u.1 = true
  have hagree_split :
      (Finset.univ.filter fun x : Cube n => C.eval x = parityBool n x).card =
        2 ^ (n - 1) + accSet.card := by
    let Fset := Finset.univ.filter fun x : Cube n => parityBool n x = false
    let Tset := Finset.univ.filter fun x : Cube n => C.eval x = true
    have hpart : Finset.univ.filter (fun x : Cube n => C.eval x = parityBool n x) =
        Fset ∪ Tset := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fset, Tset]
      constructor
      · intro h
        cases hp : parityBool n x
        · left; rfl
        · right; exact h.trans hp
      · rintro (hp | hC)
        · rw [hp]
          cases hCe : C.eval x
          · rfl
          · exact False.elim (by have := h1 x hCe; rw [hp] at this; cases this)
        · rw [hC, h1 x hC]
    have hdisj : Disjoint Fset Tset := by
      rw [Finset.disjoint_left]
      intro x hF hT
      have h1' := (Finset.mem_filter.mp hF).2
      have h2' := h1 x (Finset.mem_filter.mp hT).2
      rw [h1'] at h2'; cases h2'
    have hFcard : Fset.card = 2 ^ (n - 1) := by
      have h1' : Fset.card = Fintype.card Q := (Fintype.card_subtype _).symm
      omega
    have hTcard : Tset.card = accSet.card := by
      refine Finset.card_bij (fun x hx => ⟨x, h1 x (Finset.mem_filter.mp hx).2⟩) ?_
        (fun _ _ _ _ h => congrArg Subtype.val h) ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro u hu; exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩
    rw [hpart, Finset.card_union_of_disjoint hdisj, hFcard, hTcard]
  have hden_pos : (0 : ℝ) < (p : ℝ) ^ ℓ - 4 * ((n : ℝ) + 1) := by
    have : (4 * (n + 1) : ℝ) < (p : ℝ) ^ ℓ := by exact_mod_cast hguard
    linarith
  have hrhs_nn : 0 ≤ 2 * (1 + (n : ℝ) * Real.log 2) * (C.size : ℝ) /
      ((p : ℝ) ^ ℓ - 4 * ((n : ℝ) + 1)) := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (Nat.cast_nonneg _))
      hden_pos.le
  by_cases hacc0 : accSet.card = 0
  · have heq : ((Finset.univ.filter fun x : Cube n => C.eval x = parityBool n x).card : ℝ) /
        ((2 ^ n : Nat) : ℝ) = 1 / 2 := by
      rw [hagree_split, hacc0, add_zero]
      have h2n : (2 ^ n : Nat) = 2 * 2 ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
      rw [h2n]
      push_cast
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
      field_simp [hpos.ne']
    rw [heq]
    linarith
  · have hacc_pos : 0 < accSet.card := Nat.pos_of_ne_zero hacc0
    let mem : U → Q → Prop := fun u v => C.eval (fun i => xor (u.1 i) (v.1 i)) = true
    have hcol_count : ∀ u : U,
        (Finset.univ.filter fun v : Q => mem u v).card = accSet.card := by
      intro u
      refine Finset.card_bij (fun v _ => ⟨fun i => xor (u.1 i) (v.1 i), by
          have hp := parityBool_xor u.1 v.1
          rw [u.2, v.2] at hp
          exact hp⟩) ?_ ?_ ?_
      · intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
      · intro v₁ _ v₂ _ heq
        apply Subtype.ext; funext i
        have h := congrFun (congrArg Subtype.val heq) i
        cases h0 : u.1 i <;> cases h1 : v₁.1 i <;> cases h2 : v₂.1 i <;>
          simp [h0, h1, h2] at h <;> rfl
      · intro w hw
        have hwC : C.eval w.1 = true := (Finset.mem_filter.mp hw).2
        let v_raw : Cube n := fun i => xor (u.1 i) (w.1 i)
        have hv_par : parityBool n v_raw = false := by
          have hp := parityBool_xor u.1 w.1
          rw [u.2, w.2] at hp
          exact hp
        have hback : (fun i => xor (u.1 i) (v_raw i)) = w.1 := funext fun i => by
          dsimp only [v_raw]; cases u.1 i <;> cases w.1 i <;> rfl
        refine ⟨⟨v_raw, hv_par⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext hback⟩
        dsimp only [mem]; rw [hback]; exact hwC
    have hcov : ∀ u : U, ∃ v : Q, mem u v := fun u => by
      have hpos : 0 < (Finset.univ.filter fun v : Q => mem u v).card := by
        rw [hcol_count u]; exact hacc_pos
      exact Finset.card_pos.mp hpos |> fun ⟨v, hv⟩ => ⟨v, (Finset.mem_filter.mp hv).2⟩
    let w : Q → ℝ := fun _ => (accSet.card : ℝ)⁻¹
    have hw : IsFracCover mem w := by
      refine ⟨fun _ => by positivity, fun u => ?_⟩
      have hfu : (@Finset.filter Q (mem u) (fun a => Classical.propDecidable (mem u a))
          Finset.univ).card = accSet.card := by
        convert hcol_count u
      rw [Finset.sum_const, hfu, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hacc_pos.ne')]
    have hfc_le : fracCoverLP mem ≤ (2 ^ (n - 1) : ℝ) / (accSet.card : ℝ) := by
      calc
        fracCoverLP mem ≤ ∑ _v : Q, w _v := lp_fracCover_le_sum hw
        _ = (Fintype.card Q : ℝ) * (accSet.card : ℝ)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (2 ^ (n - 1) : ℝ) / (accSet.card : ℝ) := by
            rw [hQcard, div_eq_mul_inv]; push_cast; rfl
    obtain ⟨T, hTcov, hTcard⟩ :=
      FractionalRectangleCoverCore.coverNumLP_achievable hcov
    have hgap := (lovasz_setCover_integrality_gap hcov).1
    rw [← hTcard] at hgap
    have hT_le : (T.card : ℝ) ≤ (2 ^ (n - 1) : ℝ) / (accSet.card : ℝ) *
        (1 + (n : ℝ) * Real.log 2) := by
      have hlog_le : Real.log (Fintype.card U) ≤ (n : ℝ) * Real.log 2 := by
        have hU_le : Fintype.card U ≤ 2 ^ n := by
          rw [hUcard]; exact Nat.pow_le_pow_right (by decide) (by omega)
        have hU_pos : (0 : ℝ) < (Fintype.card U : ℝ) := by
          rw [hUcard]; positivity
        have := Real.log_le_log hU_pos (by exact_mod_cast hU_le : (Fintype.card U : ℝ) ≤ (2 ^ n : Nat))
        simpa [Real.log_pow] using this
      have hfc_nn : 0 ≤ fracCoverLP mem := FractionalRectangleCoverCore.lp_fracCover_nonneg mem
      calc
        (T.card : ℝ) ≤ fracCoverLP mem * (1 + Real.log (Fintype.card U)) := hgap
        _ ≤ fracCoverLP mem * (1 + (n : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hfc_nn
        _ ≤ ((2 ^ (n - 1) : ℝ) / (accSet.card : ℝ)) * (1 + (n : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_right hfc_le (by
              have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); positivity)
    let L : List (AC0pLitCircuit n p) := T.toList.map fun v => C.flipInputs v.1
    let D_dag := compileOrAC0pLit L
    obtain ⟨hD_sz, hD_dep, hD_ev⟩ := compileOrAC0pLit_spec L
    have hD_depth_le : D_dag.depth ≤ d + 1 := by
      refine hD_dep.trans ?_
      have hfold : L.foldr (fun C' acc => max C'.depth acc) 0 ≤ d := by
        dsimp only [L]
        have hgen : ∀ (vs : List Q),
            (vs.map fun v => C.flipInputs v.1).foldr (fun C' acc => max C'.depth acc) 0 ≤ d := by
          intro vs
          induction vs with
          | nil => simp
          | cons v vs ih =>
              simp only [List.map_cons, List.foldr_cons]
              rw [AC0pLitCircuit.flipInputs_depth]
              exact max_le hdepth ih
        exact hgen T.toList
      omega
    have hD_comp : ∀ x : Cube n, D_dag.eval x = modQBool 2 n x := by
      intro x
      rw [hD_ev, hpar_eq x]
      cases hp : parityBool n x
      · rw [← Bool.not_eq_true]
        intro h
        rcases List.any_eq_true.mp h with ⟨C', hC', hC'x⟩
        rcases List.mem_map.mp hC' with ⟨v, _, rfl⟩
        rw [AC0pLitCircuit.flipInputs_eval] at hC'x
        have hpar_xor := h1 _ hC'x
        have hpar_rel := parityBool_xor x v.1
        rw [hpar_rel, hp, v.2] at hpar_xor
        cases hpar_xor
      · obtain ⟨v, hvT, hmem⟩ := hTcov ⟨x, hp⟩
        refine List.any_eq_true.mpr ⟨C.flipInputs v.1, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hvT, rfl⟩
        · rw [AC0pLitCircuit.flipInputs_eval]
          exact hmem
    have hsmol_lb := smol93_prob_poly_to_ac0p_modq_circuit_lb (p := p) (q := 2) (n := n)
      (h := d + 1) (S := D_dag.size) (ℓ := ℓ) Nat.prime_two hp2 (by omega) hℓ
      (by simpa using hsmol) D_dag hD_depth_le le_rfl hD_comp
    simp only [Nat.reduceSub, pow_zero, mul_one] at hsmol_lb
    have hL_sz : (L.map AC0pLitCircuit.size).sum = T.card * C.size := by
      dsimp only [L]
      rw [List.map_map]
      simp only [Function.comp_def]
      have hconst : (T.toList.map fun v : Q => (C.flipInputs v.1).size) =
          T.toList.map fun _ => C.size := by
        refine List.map_congr_left fun v _ => C.flipInputs_size v.1
      have hsum_c : ∀ xs : List Q, (xs.map fun _ : Q => C.size).sum = xs.length * C.size := by
        intro xs
        induction xs with
        | nil => simp
        | cons _ _ ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
      rw [hconst, hsum_c, Finset.length_toList]
    rw [hL_sz] at hD_sz
    have hsmolR : (p : ℝ) ^ ℓ ≤ 4 * ((n : ℝ) + 1 + (T.card : ℝ) * (C.size : ℝ)) := by
      have : p ^ ℓ ≤ 4 * (n + 1 + T.card * C.size) := hD_sz ▸ hsmol_lb
      exact_mod_cast this
    have hT_C : (p : ℝ) ^ ℓ - 4 * ((n : ℝ) + 1) ≤
        4 * (2 ^ (n - 1) : ℝ) / (accSet.card : ℝ) * (1 + (n : ℝ) * Real.log 2) * (C.size : ℝ) := by
      have h1 : (p : ℝ) ^ ℓ - 4 * ((n : ℝ) + 1) ≤ 4 * (T.card : ℝ) * (C.size : ℝ) := by linarith
      have h2 : 4 * (T.card : ℝ) * (C.size : ℝ) ≤
          4 * ((2 ^ (n - 1) : ℝ) / (accSet.card : ℝ) * (1 + (n : ℝ) * Real.log 2)) *
            (C.size : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hT_le (by norm_num)) (Nat.cast_nonneg _)
      have h3 : 4 * ((2 ^ (n - 1) : ℝ) / (accSet.card : ℝ) * (1 + (n : ℝ) * Real.log 2)) *
          (C.size : ℝ) =
          4 * (2 ^ (n - 1) : ℝ) / (accSet.card : ℝ) * (1 + (n : ℝ) * Real.log 2) * (C.size : ℝ) := by
        ring
      exact h1.trans (h2.trans_eq h3)
    have haccR : (accSet.card : ℝ) / (2 ^ (n - 1) : ℝ) ≤
        4 * (1 + (n : ℝ) * Real.log 2) * (C.size : ℝ) / ((p : ℝ) ^ ℓ - 4 * ((n : ℝ) + 1)) := by
      have hacc_posR : (0 : ℝ) < (accSet.card : ℝ) := by exact_mod_cast hacc_pos
      have h2nm1_pos : (0 : ℝ) < (2 ^ (n - 1) : ℝ) := by positivity
      rw [div_le_div_iff₀ h2nm1_pos hden_pos]
      have hmul := mul_le_mul_of_nonneg_left hT_C hacc_posR.le
      have heq1 : (accSet.card : ℝ) * (4 * (2 ^ (n - 1) : ℝ) / (accSet.card : ℝ) *
          (1 + (n : ℝ) * Real.log 2) * (C.size : ℝ)) =
          4 * (1 + (n : ℝ) * Real.log 2) * (C.size : ℝ) * (2 ^ (n - 1) : ℝ) := by
        field_simp [hacc_posR.ne']
      linarith [hmul, heq1]
    have h2n_eq : ((2 ^ n : Nat) : ℝ) = 2 * (2 ^ (n - 1) : ℝ) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ]
      push_cast; ring
    rw [hagree_split, h2n_eq]
    push_cast
    have h2nm1_pos : (0 : ℝ) < (2 ^ (n - 1) : ℝ) := by positivity
    calc
      ((2 ^ (n - 1) : ℝ) + (accSet.card : ℝ)) / (2 * (2 ^ (n - 1) : ℝ))
          = 1 / 2 + (1 / 2) * ((accSet.card : ℝ) / (2 ^ (n - 1) : ℝ)) := by
            field_simp [h2nm1_pos.ne']
      _ ≤ 1 / 2 + (1 / 2) * (4 * (1 + (n : ℝ) * Real.log 2) * (C.size : ℝ) /
            ((p : ℝ) ^ ℓ - 4 * ((n : ℝ) + 1))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left haccR (by norm_num))
      _ = 1 / 2 + 2 * (1 + (n : ℝ) * Real.log 2) * (C.size : ℝ) /
            ((p : ℝ) ^ ℓ - 4 * ((n : ℝ) + 1)) := by ring

/-- **Asymptotic `AC⁰[p]` One-Sided Correlation Bound (`Theorem 4` explicit `2^{-n^{Ω(1/d)}}` form):**
For every odd prime `p` and depth `d`, there exist explicit threshold `N₀` and exponent `c > 0`
(specifically `2^{n^{1 / (3 * (d + 1))}}`) such that for all `n ≥ N₀` and every `AC0pLitCircuit n p`
of depth `≤ d` with `C⁻¹(1) ⊆ Parity_n⁻¹(1)`,
`Pr_{x ∼ {0,1}^n}[C(x) = Parity_n(x)] ≤ 1 / 2 + |C| · 2^{-n^{1 / (3 * (d + 1))}}`. -/
theorem hir17_theorem_4_ac0p_exp_correlation {p d : Nat} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ N₀ : Nat, ∀ {n : Nat}, N₀ ≤ n →
      ∀ C : AC0pLitCircuit n p, C.depth ≤ d →
        (∀ x : Cube n, C.eval x = true → parityBool n x = true) →
        ((Finset.univ.filter fun x : Cube n => C.eval x = parityBool n x).card : ℝ) /
            ((2 ^ n : Nat) : ℝ) ≤
          1 / 2 + (C.size : ℝ) * (2 : ℝ) ^ (-((n : ℝ) ^ ((1 : ℝ) / (3 * ((d : ℝ) + 1))))) := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  -- Choose `ℓ(n) = Nat.floor ((n : ℝ)^(1 / (3 * (d + 1)))) + 1`; since `1/(3(d+1)) < 1/(2(d+1))`,
  -- both `4 * ((ℓ * (p - 1))^(d+1) + 2)^2 ≤ n + 1` and `8 * (n + 1) ≤ 3^ℓ ≤ p^ℓ` hold for large `n`.
  let e : Nat := 3 * (d + 1)
  have he_pos : 1 ≤ e := by dsimp only [e]; omega
  let A : Nat := 4 * (2 * p) ^ (2 * (d + 1)) + 10
  obtain ⟨r₀, hr₀1, hr₀_poly⟩ :=
    Smol93AC0pLinearAlgebraLBTheorem.exists_pow_two_gt_poly (16 * 2 ^ (3 * e)) e
  have hr₀_ge_2e : 2 * e ≤ r₀ := by
    have hpow_lt : 2 ^ (2 * e) < 2 ^ r₀ := by
      have h1 : 1 ≤ 16 * 2 ^ e * (r₀ + 1) ^ e :=
        Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (Nat.succ_pos _))
      have h2 : 2 ^ (2 * e) ≤ 16 * 2 ^ (3 * e) * (r₀ + 1) ^ e := by
        have hexp : 16 * 2 ^ (3 * e) = (16 * 2 ^ e) * 2 ^ (2 * e) := by
          rw [show 3 * e = e + 2 * e by omega, Nat.pow_add, mul_assoc]
        rw [hexp, mul_assoc]
        calc
          2 ^ (2 * e) = 1 * 2 ^ (2 * e) := (one_mul _).symm
          _ ≤ 16 * 2 ^ e * (r₀ + 1) ^ e * 2 ^ (2 * e) :=
              Nat.mul_le_mul_right _ h1
          _ = 16 * 2 ^ e * (2 ^ (2 * e) * (r₀ + 1) ^ e) := by ring
      exact lt_of_le_of_lt h2 hr₀_poly
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt).le
  have hr₀_base : 16 * 2 ^ e * (r₀ + 1) ^ e < 2 ^ r₀ := by
    have h16 : 16 * 2 ^ e ≤ 16 * 2 ^ (3 * e) :=
      Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide) (by omega))
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ h16) hr₀_poly
  let rMin := max (max A (2 * r₀)) 10
  let N₀ := rMin ^ e + 1
  refine ⟨N₀, fun {n} hnN C hdepth h1 => ?_⟩
  let r : Nat := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / (e : ℝ)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hnN
    exact_mod_cast this
  have hrMin_le_r : rMin ≤ r := by
    rw [Nat.le_floor_iff (by positivity)]
    have hrMin_pow : (rMin : ℝ) ^ e ≤ (n : ℝ) := by
      have : rMin ^ e ≤ n := le_trans (Nat.le_succ _) hnN
      exact_mod_cast this
    have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
    calc
      (rMin : ℝ) = ((rMin : ℝ) ^ e) ^ ((1 : ℝ) / (e : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          simp [heR.ne']
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / (e : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hrMin_pow (by positivity)
  have hr_ge1 : 1 ≤ r := le_trans (le_trans (by decide : 1 ≤ 10) (le_max_right _ _)) hrMin_le_r
  have hr_pow_le_n : r ^ e ≤ n := by
    have hr_le : (r : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (e : ℝ)) := Nat.floor_le (by positivity)
    have hpow := Real.rpow_le_rpow (by positivity) hr_le (by positivity : (0 : ℝ) ≤ (e : ℝ))
    have heR : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.rpow_mul hn_pos.le, one_div_mul_cancel heR, Real.rpow_one, Real.rpow_natCast] at hpow
    exact_mod_cast hpow
  have hn_lt_r1_pow : n < (r + 1) ^ e := by
    have hlt : (n : ℝ) ^ ((1 : ℝ) / (e : ℝ)) < ((r + 1 : Nat) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      simpa [r] using Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / (e : ℝ)))
    have hpow := Real.rpow_lt_rpow (by positivity) hlt (by positivity : (0 : ℝ) < (e : ℝ))
    have heR : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.rpow_mul hn_pos.le, one_div_mul_cancel heR, Real.rpow_one, Real.rpow_natCast] at hpow
    exact_mod_cast hpow
  have hsmol : 4 * ((r * (p - 1)) ^ (d + 1) + 2) ^ 2 ≤ n + 1 := by
    have h1' : (r * (p - 1)) ^ (d + 1) + 2 ≤ 2 * (r * p) ^ (d + 1) := by
      have hmul1 : 1 ≤ (r * (p - 1)) ^ (d + 1) :=
        Nat.one_le_pow _ _ (Nat.mul_pos hr_ge1 (by omega))
      have hp1 : p - 1 ≤ p := Nat.sub_le p 1
      have hpow_rp := Nat.pow_le_pow_left (Nat.mul_le_mul_left r hp1) (d + 1)
      have hrp2 : 2 ≤ (r * p) ^ (d + 1) :=
        (by nlinarith : 2 ≤ r * p).trans (Nat.le_self_pow (by omega) _)
      omega
    have h2' : 4 * ((r * (p - 1)) ^ (d + 1) + 2) ^ 2 ≤
        16 * p ^ (2 * (d + 1)) * r ^ (2 * (d + 1)) := by
      have hsq : ((r * (p - 1)) ^ (d + 1) + 2) ^ 2 ≤ (2 * (r * p) ^ (d + 1)) ^ 2 :=
        Nat.pow_le_pow_left h1' 2
      have heq : 4 * (2 * (r * p) ^ (d + 1)) ^ 2 =
          16 * p ^ (2 * (d + 1)) * r ^ (2 * (d + 1)) := by
        simp only [mul_pow, ← pow_mul]
        ring
      linarith
    have h3' : 16 * p ^ (2 * (d + 1)) ≤ r ^ (d + 1) := by
      have hA_le_r : A ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hrMin_le_r
      have h16 : 16 * p ^ (2 * (d + 1)) ≤ A := by
        dsimp only [A]
        have hmp : (2 * p) ^ (2 * (d + 1)) = 2 ^ (2 * (d + 1)) * p ^ (2 * (d + 1)) :=
          Nat.mul_pow _ _ _
        have h2d : 4 ≤ 2 ^ (2 * (d + 1)) := by
          have : 2 ≤ 2 * (d + 1) := by omega
          exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) this)
        have h4p : 4 * p ^ (2 * (d + 1)) ≤ (2 * p) ^ (2 * (d + 1)) := by
          rw [hmp]
          exact Nat.mul_le_mul_right _ h2d
        omega
      have hr_pow : r ≤ r ^ (d + 1) := Nat.le_self_pow (by omega) r
      omega
    have h4' : r ^ (d + 1) * r ^ (2 * (d + 1)) = r ^ e := by
      rw [← Nat.pow_add]; congr 1; dsimp only [e]; omega
    calc
      4 * ((r * (p - 1)) ^ (d + 1) + 2) ^ 2
          ≤ 16 * p ^ (2 * (d + 1)) * r ^ (2 * (d + 1)) := h2'
      _ ≤ r ^ (d + 1) * r ^ (2 * (d + 1)) := Nat.mul_le_mul_right _ h3'
      _ = r ^ e := h4'
      _ ≤ n + 1 := Nat.le_succ_of_le hr_pow_le_n
  have hstep_double : ∀ m : Nat, 2 * e ≤ m → (m + 1) ^ e ≤ 2 * m ^ e := by
    intro m hm
    have hj2 : ∀ j : Nat, 1 ≤ j → 2 ^ (j - 1) ≤ j.factorial := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
          rw [Nat.add_sub_cancel, Nat.factorial_succ]
          have hsub : k = (k - 1) + 1 := by omega
          calc
            2 ^ k = 2 ^ ((k - 1) + 1) := by rw [← hsub]
            _ = 2 * 2 ^ (k - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            _ ≤ (k + 1) * k.factorial := Nat.mul_le_mul (by omega) ih
    have hcj : ∀ j : Nat, 1 ≤ j → Nat.choose e j * 2 ^ j ≤ m ^ j := by
      intro j hj
      have h1 : Nat.choose e j * 2 ^ (j - 1) ≤ e ^ j := by
        have hf : Nat.choose e j * 2 ^ (j - 1) ≤ j.factorial * Nat.choose e j := by
          simpa [Nat.mul_comm] using Nat.mul_le_mul_left (Nat.choose e j) (hj2 j hj)
        rw [← Nat.descFactorial_eq_factorial_mul_choose] at hf
        exact hf.trans (Nat.descFactorial_le_pow e j)
      have h2 : Nat.choose e j * 2 ^ j ≤ (Nat.choose e j * 2 ^ (j - 1)) * 2 ^ j := by
        have hpos : 1 ≤ 2 ^ (j - 1) := Nat.pow_pos (by decide)
        calc
          Nat.choose e j * 2 ^ j = Nat.choose e j * 2 ^ j * 1 := (mul_one _).symm
          _ ≤ Nat.choose e j * 2 ^ j * 2 ^ (j - 1) := Nat.mul_le_mul_left _ hpos
          _ = Nat.choose e j * 2 ^ (j - 1) * 2 ^ j := by ring
      calc
        Nat.choose e j * 2 ^ j ≤ (Nat.choose e j * 2 ^ (j - 1)) * 2 ^ j := h2
        _ ≤ e ^ j * 2 ^ j := Nat.mul_le_mul_right _ h1
        _ = (2 * e) ^ j := by rw [← Nat.mul_pow, Nat.mul_comm e 2]
        _ ≤ m ^ j := Nat.pow_le_pow_left hm j
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hreal : ((m + 1 : Nat) : ℝ) ^ e ≤ 2 * (m : ℝ) ^ e := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ e := by exact_mod_cast Nat.one_le_pow e m (by omega)
      have hadd : ((m : ℝ) + 1) ^ e =
          ∑ j ∈ Finset.range (e + 1), ((Nat.choose e j : ℝ) * (m : ℝ) ^ (e - j)) := by
        rw [add_comm (m : ℝ) 1, add_pow]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      rw [Nat.cast_add, Nat.cast_one, hadd, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul]
      have hsum_tail : ∑ j ∈ Finset.range e,
          ((Nat.choose e (j + 1) : ℝ) * (m : ℝ) ^ (e - (j + 1))) ≤ (m : ℝ) ^ e := by
        have hterm : ∀ j ∈ Finset.range e,
            (Nat.choose e (j + 1) : ℝ) * (m : ℝ) ^ (e - (j + 1)) ≤
              (1 / 2 : ℝ) ^ (j + 1) * (m : ℝ) ^ e := by
          intro j hj
          have hje : j + 1 ≤ e := Finset.mem_range.mp hj
          have hnat : Nat.choose e (j + 1) * 2 ^ (j + 1) * m ^ (e - (j + 1)) ≤ m ^ e := by
            calc
              Nat.choose e (j + 1) * 2 ^ (j + 1) * m ^ (e - (j + 1))
                  ≤ m ^ (j + 1) * m ^ (e - (j + 1)) :=
                    Nat.mul_le_mul_right _ (hcj (j + 1) (by omega))
              _ = m ^ e := by rw [← Nat.pow_add, Nat.add_sub_of_le hje]
          have hnatR : (Nat.choose e (j + 1) : ℝ) * (2 : ℝ) ^ (j + 1) * (m : ℝ) ^ (e - (j + 1)) ≤
              (m : ℝ) ^ e := by
            exact_mod_cast hnat
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
          calc
            (Nat.choose e (j + 1) : ℝ) * (m : ℝ) ^ (e - (j + 1))
                = ((Nat.choose e (j + 1) : ℝ) * (2 : ℝ) ^ (j + 1) * (m : ℝ) ^ (e - (j + 1))) /
                    (2 : ℝ) ^ (j + 1) := by field_simp [h2pos.ne']
            _ ≤ (m : ℝ) ^ e / (2 : ℝ) ^ (j + 1) := div_le_div_of_nonneg_right hnatR h2pos.le
            _ = (1 / 2 : ℝ) ^ (j + 1) * (m : ℝ) ^ e := by
                rw [div_eq_mul_inv, one_div, inv_pow, mul_comm]
        have hgeo : ∑ j ∈ Finset.range e, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ e := by
          clear hterm hcj hm_pos hm1
          induction e with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
        calc
          ∑ j ∈ Finset.range e, (Nat.choose e (j + 1) : ℝ) * (m : ℝ) ^ (e - (j + 1))
              ≤ ∑ j ∈ Finset.range e, (1 / 2 : ℝ) ^ (j + 1) * (m : ℝ) ^ e :=
                Finset.sum_le_sum hterm
          _ = (∑ j ∈ Finset.range e, (1 / 2 : ℝ) ^ (j + 1)) * (m : ℝ) ^ e :=
                (Finset.sum_mul _ _ _).symm
          _ = (1 - (1 / 2 : ℝ) ^ e) * (m : ℝ) ^ e := by rw [hgeo]
          _ ≤ 1 * (m : ℝ) ^ e :=
              mul_le_mul_of_nonneg_right
                (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ e by positivity]) (by positivity)
          _ = (m : ℝ) ^ e := one_mul _
      linarith
    exact_mod_cast hreal
  have hpoly_all : ∀ s : Nat, r₀ ≤ s → 16 * 2 ^ e * (s + 1) ^ e < 2 ^ s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => exact hr₀_base
    | succ k hk ih =>
        have hk2e : 2 * e ≤ k + 1 := by omega
        have h2k : (k + 2) ^ e ≤ 2 * (k + 1) ^ e := hstep_double (k + 1) hk2e
        calc
          16 * 2 ^ e * (k + 2) ^ e ≤ 16 * 2 ^ e * (2 * (k + 1) ^ e) := Nat.mul_le_mul_left _ h2k
          _ = 2 * (16 * 2 ^ e * (k + 1) ^ e) := by ring
          _ < 2 * 2 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
          _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hr_half : 2 * r₀ ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hrMin_le_r
  have hs_ge : r₀ ≤ r / 2 := by omega
  have h16_half : 16 * (r + 1) ^ e < 2 ^ (r / 2) := by
    have hr1 : r + 1 ≤ 2 * (r / 2 + 1) := by omega
    have hpow : (r + 1) ^ e ≤ 2 ^ e * (r / 2 + 1) ^ e := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left hr1 e
    exact lt_of_le_of_lt (by nlinarith : 16 * (r + 1) ^ e ≤ 16 * 2 ^ e * (r / 2 + 1) ^ e)
      (hpoly_all (r / 2) hs_ge)
  have hpow23 : ∀ m : Nat, 2 ^ (m / 2) * 2 ^ m ≤ 3 ^ m := by
    intro m
    let q := m / 2
    change 2 ^ q * 2 ^ m ≤ 3 ^ m
    have hqm : 2 * q ≤ m := by omega
    have h89 : 8 ^ q ≤ 9 ^ q := Nat.pow_le_pow_left (by decide) q
    have hleft : 2 ^ q * 2 ^ (2 * q) = 8 ^ q := by
      calc
        2 ^ q * 2 ^ (2 * q) = 2 ^ (q + 2 * q) := (Nat.pow_add 2 q (2 * q)).symm
        _ = 2 ^ (3 * q) := by congr 1; omega
        _ = (2 ^ 3) ^ q := Nat.pow_mul 2 3 q
        _ = 8 ^ q := by rw [show (2 : Nat) ^ 3 = 8 by decide]
    have hright : 9 ^ q = 3 ^ (2 * q) := by
      rw [show (9 : Nat) = 3 ^ 2 by decide, ← Nat.pow_mul]
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hqt : q = t := by omega
      have hmt : m = 2 * q := by omega
      rw [hmt, hleft, ← hright]
      exact h89
    · have hqt : q = t := by omega
      have hmt : m = 2 * q + 1 := by omega
      rw [hmt, Nat.pow_succ (2 : Nat), Nat.pow_succ (3 : Nat)]
      calc
        2 ^ q * (2 ^ (2 * q) * 2) = 2 * (2 ^ q * 2 ^ (2 * q)) := by ring
        _ = 2 * 8 ^ q := by rw [hleft]
        _ ≤ 3 * 9 ^ q := Nat.mul_le_mul (by decide) h89
        _ = 3 ^ (2 * q) * 3 := by rw [hright, mul_comm]
  have hguard : 4 * (n + 1) < p ^ r := by
    have hn1 : n + 1 ≤ (r + 1) ^ e := by omega
    have h1 : 4 * (n + 1) < 2 ^ (r / 2) := by
      have : 4 * (n + 1) ≤ 16 * (r + 1) ^ e := by nlinarith
      exact lt_of_le_of_lt this h16_half
    have h2 : 2 ^ (r / 2) ≤ 3 ^ r := by
      calc
        2 ^ (r / 2) ≤ 2 ^ (r / 2) * 2 ^ r := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
        _ ≤ 3 ^ r := hpow23 r
    exact lt_of_lt_of_le h1 (h2.trans (Nat.pow_le_pow_left hp3 r))
  have hthm4 := hir17_theorem_4_ac0p_one_sided_correlation (p := p) (n := n) (d := d) (ℓ := r)
    hp2 (by omega) hr_ge1 hsmol hguard C hdepth h1
  refine hthm4.trans ?_
  refine add_le_add le_rfl ?_
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hden_ge : 4 * (1 + (n : ℝ) * Real.log 2) * (2 : ℝ) ^ r ≤
      (p : ℝ) ^ r - 4 * ((n : ℝ) + 1) := by
    have hn1R : (n : ℝ) + 1 ≤ ((r + 1 : Nat) : ℝ) ^ e := by
      exact_mod_cast (by omega : n + 1 ≤ (r + 1) ^ e)
    have h4_le : 4 * (1 + (n : ℝ) * Real.log 2) * (2 : ℝ) ^ r + 4 * ((n : ℝ) + 1) ≤
        16 * ((r + 1 : Nat) : ℝ) ^ e * (2 : ℝ) ^ r := by
      have h1n : 1 + (n : ℝ) * Real.log 2 ≤ ((r + 1 : Nat) : ℝ) ^ e := by
        have hln : (n : ℝ) * Real.log 2 ≤ (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg n)
        linarith
      have h2r1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.one_le_pow r 2 (by decide)
      have hsum : 4 * (1 + (n : ℝ) * Real.log 2) * (2 : ℝ) ^ r + 4 * ((n : ℝ) + 1) ≤
          4 * ((r + 1 : Nat) : ℝ) ^ e * (2 : ℝ) ^ r +
          4 * ((r + 1 : Nat) : ℝ) ^ e * (2 : ℝ) ^ r := by
        have ha : 4 * (1 + (n : ℝ) * Real.log 2) * (2 : ℝ) ^ r ≤
            4 * ((r + 1 : Nat) : ℝ) ^ e * (2 : ℝ) ^ r := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left h1n (by norm_num)
        have hb : 4 * ((n : ℝ) + 1) ≤ 4 * ((r + 1 : Nat) : ℝ) ^ e * (2 : ℝ) ^ r := by
          calc
            4 * ((n : ℝ) + 1) ≤ 4 * ((r + 1 : Nat) : ℝ) ^ e :=
                mul_le_mul_of_nonneg_left hn1R (by norm_num)
            _ ≤ 4 * ((r + 1 : Nat) : ℝ) ^ e * (2 : ℝ) ^ r :=
                le_mul_of_one_le_right (by positivity) h2r1
        linarith
      have hprod : (0 : ℝ) ≤ ((r + 1 : Nat) : ℝ) ^ e * (2 : ℝ) ^ r := by positivity
      linarith [hsum, hprod]
    have hpow_nat : 16 * (r + 1) ^ e * 2 ^ r ≤ p ^ r := by
      calc
        16 * (r + 1) ^ e * 2 ^ r ≤ 2 ^ (r / 2) * 2 ^ r := Nat.mul_le_mul_right _ h16_half.le
        _ ≤ 3 ^ r := hpow23 r
        _ ≤ p ^ r := Nat.pow_le_pow_left hp3 r
    have hpow_real : 16 * ((r + 1 : Nat) : ℝ) ^ e * (2 : ℝ) ^ r ≤ (p : ℝ) ^ r := by
      exact_mod_cast hpow_nat
    linarith
  have hden_pos : (0 : ℝ) < (p : ℝ) ^ r - 4 * ((n : ℝ) + 1) := by
    have : (4 * (n + 1) : ℝ) < (p : ℝ) ^ r := by exact_mod_cast hguard
    linarith
  have h2r_inv : (2 * (1 + (n : ℝ) * Real.log 2) : ℝ) / ((p : ℝ) ^ r - 4 * ((n : ℝ) + 1)) ≤
      (1 / 2 : ℝ) * ((2 : ℝ) ^ r)⁻¹ := by
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    have hinv_eq : (1 / 2 : ℝ) * ((2 : ℝ) ^ r)⁻¹ = 1 / (2 * (2 : ℝ) ^ r) := by ring
    rw [hinv_eq, div_le_div_iff₀ hden_pos (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ r)]
    linarith
  have hpow_exp : (1 / 2 : ℝ) * ((2 : ℝ) ^ r)⁻¹ ≤
      (2 : ℝ) ^ (-((n : ℝ) ^ ((1 : ℝ) / (3 * ((d : ℝ) + 1))))) := by
    have hlt_r1 : (n : ℝ) ^ ((1 : ℝ) / (e : ℝ)) < ((r + 1 : Nat) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      simpa [r] using Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / (e : ℝ)))
    have hexp_eq : -(((r + 1 : Nat) : ℝ)) ≤ -((n : ℝ) ^ ((1 : ℝ) / (3 * ((d : ℝ) + 1)))) := by
      have he_cast : (e : ℝ) = 3 * ((d : ℝ) + 1) := by dsimp only [e]; push_cast; ring
      rw [← he_cast]
      linarith
    have hpow_lhs : (1 / 2 : ℝ) * ((2 : ℝ) ^ r)⁻¹ = (2 : ℝ) ^ (-(((r + 1 : Nat) : ℝ))) := by
      rw [one_div, ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_natCast (2 : ℝ) r,
        ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast; ring
    rw [hpow_lhs]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_eq
  calc
    2 * (1 + (n : ℝ) * Real.log 2) * (C.size : ℝ) / ((p : ℝ) ^ r - 4 * ((n : ℝ) + 1))
        = (C.size : ℝ) * (2 * (1 + (n : ℝ) * Real.log 2) / ((p : ℝ) ^ r - 4 * ((n : ℝ) + 1))) := by ring
    _ ≤ (C.size : ℝ) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ r)⁻¹) :=
        mul_le_mul_of_nonneg_left h2r_inv (Nat.cast_nonneg _)
    _ ≤ (C.size : ℝ) * (2 : ℝ) ^ (-((n : ℝ) ^ ((1 : ℝ) / (3 * ((d : ℝ) + 1))))) :=
        mul_le_mul_of_nonneg_left hpow_exp (Nat.cast_nonneg _)

end AC0pCorrelation

end PNP.UniversalDepth2ApproxAndAC0pCorrelationCore
