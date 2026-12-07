/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazYehudayoffProductDecompositionCore
import PNP.RazPermanentDeterminantMultilinearLB
import PNP.MultilinearCircuitVsFormulaAtlas

/-!
# Raz–Yehudayoff (2009) Exponential Lower Bounds & Strict Constant-Depth Multilinear Hierarchy

This module derives the main lower-bound and depth-hierarchy theorems of Ran Raz and Amir
Yehudayoff (*Lower Bounds and Separations for Constant Depth Multilinear Circuits*, Comput.
Complex. 18(2):171–207, 2009, `doi:10.1007/s00037-009-0270-8`; preliminary version CCC 2008,
pp. 128–139, `doi:10.1109/ccc.2008.8`) over **every field `F`**, building on
`PNP.ConstDepthMultilinearCircuitCore` and `PNP.RazYehudayoffProductDecompositionCore`.

## Main Results

1. **Master All-Field Exponential Lower Bounds (`Section 1`):**
   - `ry_constDepth_multilin_exp_lb`: For any polynomial `P` satisfying
     `HasAllPartitionFullRank emb inv P` on `2 * m` primary variables, any product depth `d + 1`,
     and any root scale `r` satisfying `ryA m d ≤ r` and `3 * (11 * r) ^ (d + 1) ≤ m`, every
     alternating syntactically multilinear circuit `C : MultilinAC0Circuit F N` of product depth
     `≤ d + 1` computing `P` satisfies `2 ^ r ≤ C.size + 1` (i.e., `2 ^ Ω(m ^ (1 / (d + 1)))`).
   - Concrete corollaries over every `[Field F]` for the `n × n` Permanent (`ry_perm_constDepth_exp_lb`),
     the `n × n` Determinant (`ry_det_constDepth_exp_lb`), and Raz's non-crossing matching witness
     (`ry_witness_constDepth_exp_lb`), together with super-polynomial lower bounds for all constant
     depths (`ry_constDepth_superpoly_lb`).

2. **Non-Crossing Parse Trees & 0-Hole/1-Hole Cluster Partitioning (`Section 2`):**
   - Constructs a balanced non-crossing binary parse tree `NCMTree m` for any balanced bipartition
     `(Y, Z)` of `Fin (2 * m)` (`exists_balanced_ncmTree`), where every subtree covers a contiguous
     0-hole interval and every 1-hole spine covers a 1-hole region `[a, b) ∪ [c, d)`.
   - Proves the **Binary-Tree Cluster Partition Lemma (`structPiece_cluster_split`)**: every
     nonempty 0-hole subtree, 1-hole spine, or single-pair piece of `s ≤ B * cap` matched pairs
     decomposes into at most `8 * B` pairwise disjoint nonempty 0-hole/1-hole sub-pieces, each
     containing at most `cap` pairs.

3. **Explicit Depth-`(d + 2)` Full-Rank Hierarchy Polynomial & Circuit (`Section 3`):**
   - Defines `ryHierarchyCirc F d B` and `ryHierarchyPoly F d B` on `N = ryHierVars d B` variables
     (`2 * B ^ (d + 2)` primary variables plus fresh region-and-decomposition selectors) using
     level-0 sums `X_a + X_b` (`prodDepth = 0`) so that level `h` (`0 ≤ h ≤ d + 1`) has exact
     product depth `h + 1`.
   - Proves `ryHierarchyCirc_spec`: exact evaluation `ryHierarchyPoly F d B`, exact product depth
     `d + 2` (depth `2 * d + 5`), wire-plus-gate size `≤ 16 * (ryHierVars d B + 2) ^ 2` (and
     `≤ (8 * B + 8) * ryHierVars d B`), variable bound
     `ryHierVars d B ≤ (2 * B) ^ ((d + 2) * (32 * B + 5))`, and full-rank specialization
     `ryHierarchyPoly_hasAllPartitionFullRank` over every field `F`.

4. **Strict Constant-Depth Multilinear Hierarchy & Base Depth-2 Separation (`Section 4`):**
   - `ry_constDepth_multilin_hierarchy`: At `B = s ^ (d + 1)`, `ryHierarchyPoly F d B` is computed
     in product depth `d + 2` with quadratic size `≤ 16 * (N + 2) ^ 2`, while every product-depth
     `≤ d + 1` circuit requires size `≥ 2 ^ (s ^ (d + 2) / 33) - 1`, beating every polynomial
     `c * (N + 2) ^ k` (`ry_strict_constDepth_hierarchy`) over every field `F`.
   - `ry_constDepth_sep_from_multilinCirc_and_vp`: Unconditional super-polynomial separation of
     constant-depth multilinear circuits from `MultilinearCircuit_poly` (via `razWitnessCirc`) and
     `VP` (via `detFamily` / `birdDetDAG`).
   - `ry_base_depth2_piSigma_vs_sigmaPi`: Base depth-2 separation showing `canonicalPairProdCircuit`
     (`ΠΣ`, depth `2`, size `6 * m + 1`) requires `≥ 2 ^ m` terms as any `ΣΠ` sum of monomials.
-/

namespace PNP.RazYehudayoffExpLBAndHierarchy

open scoped BigOperators
open PNP.MultilinearFormulaAndLogProdCore
open PNP.PartialDerivMatrixRankBounds
open PNP.RazPermanentDeterminantMultilinearLB
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.ConstDepthMultilinearCircuitCore
open PNP.RazYehudayoffProductDecompositionCore

/-! ## Section 1: Master All-Field Exponential Lower Bounds -/

/-- **Raw Parameter Lower Bound from `HasAllPartitionFullRank` (`ry_constDepth_param_lb`):**
Over any field `F`, if `P : MvPolynomial (Fin N) F` has full rank `2 ^ m` under every balanced
bipartition of `2 * m` projected variables and is computed by an alternating syntactically
multilinear circuit `C` of product depth `≤ d + 1`, then
`m < 11 * ryX (Nat.log 2 (C.size + 1) + 1) (ryA m d) d + 2`. -/
theorem ry_constDepth_param_lb {F : Type} [Field F] {N m d : Nat}
    {emb : Fin (2 * m) → Fin N} {inv : Fin N → Option (Fin (2 * m))}
    {P : MvPolynomial (Fin N) F} (hfull : HasAllPartitionFullRank emb inv P)
    (C : MultilinAC0Circuit F N) (hpd : C.prodDepth C.output ≤ d + 1) (heval : C.eval = P) :
    m < 11 * ryX (Nat.log 2 (C.size + 1) + 1) (ryA m d) d + 2 := by
  by_contra hnot
  have hparam : 11 * ryX (Nat.log 2 (C.size + 1) + 1) (ryA m d) d + 2 ≤ m := Nat.le_of_not_gt hnot
  let C' := C.project emb inv hfull.1 hfull.2.1
  have hpd' : C'.prodDepth C'.output ≤ d + 1 := hpd
  have hsz' : C'.size = C.size := C.project_size emb inv hfull.1 hfull.2.1
  have hparam' : 11 * ryX (Nat.log 2 (C'.size + 1) + 1) (ryA m d) d + 2 ≤ m := by
    rw [hsz']; exact hparam
  obtain ⟨Y, Z, hdisj, hcov, hY, hZ, hlt⟩ := ry_circuit_exists_lt_full_rank C' hpd' hparam'
  obtain ⟨σ, hrank⟩ := hfull.2.2 hdisj hcov hY hZ
  have hltσ := hlt F (MvPolynomial.eval σ)
  have hmap := C.map_eval_project emb inv hfull.1 hfull.2.1 σ
  have hmap' : MvPolynomial.map (MvPolynomial.eval σ) (C.project emb inv hfull.1 hfull.2.1).eval =
      MvPolynomial.eval₂ MvPolynomial.C (projSubst inv σ) P := by
    rw [hmap, heval]; rfl
  rw [hmap', hrank] at hltσ
  exact lt_irrefl _ hltσ

/-- **Master All-Field Exponential Lower Bound (`ry_constDepth_multilin_exp_lb`):**
Over every field `F`, for any polynomial `P` satisfying `HasAllPartitionFullRank emb inv P` on
`2 * m` primary variables, any product depth `d + 1`, and any root scale `r` satisfying
`ryA m d ≤ r` and `3 * (11 * r) ^ (d + 1) ≤ m`, every alternating syntactically multilinear
circuit `C : MultilinAC0Circuit F N` of product depth `≤ d + 1` computing `P` satisfies
`2 ^ r ≤ C.size + 1`. -/
theorem ry_constDepth_multilin_exp_lb {F : Type} [Field F] {N m d r : Nat}
    {emb : Fin (2 * m) → Fin N} {inv : Fin N → Option (Fin (2 * m))}
    {P : MvPolynomial (Fin N) F} (hfull : HasAllPartitionFullRank emb inv P)
    (hAr : ryA m d ≤ r) (hroot : 3 * (11 * r) ^ (d + 1) ≤ m)
    (C : MultilinAC0Circuit F N) (hpd : C.prodDepth C.output ≤ d + 1) (heval : C.eval = P) :
    2 ^ r ≤ C.size + 1 := by
  have hparam := ry_constDepth_param_lb hfull C hpd heval
  have hr1 : 1 ≤ r := by
    have hA4 : 4 ≤ ryA m d := by unfold ryA; omega
    omega
  set L := Nat.log 2 (C.size + 1) + 1
  have hr_lt_L : r < L := by
    by_contra hnot
    have hLr : L ≤ r := Nat.le_of_not_gt hnot
    have h1 : 10 * L + 1 ≤ 11 * r := by omega
    have h2 : L + ryA m d ≤ 2 * r := by omega
    have hpow_ge : 2 ≤ (11 * r) ^ (d + 1) := by
      have hbase : 11 ≤ 11 * r := by omega
      have h11 : 11 ^ 1 ≤ (11 * r) ^ (d + 1) :=
        (Nat.pow_le_pow_left hbase 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hbound : 11 * ryX L (ryA m d) d + 2 ≤ 3 * (11 * r) ^ (d + 1) := by
      rw [ryX_eq]
      calc 11 * ((10 * L + 1) ^ d * (L + ryA m d)) + 2
          ≤ 11 * ((11 * r) ^ d * (2 * r)) + 2 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 11
              (Nat.mul_le_mul (Nat.pow_le_pow_left h1 d) h2)) 2
        _ = 2 * ((11 * r) ^ d * (11 * r)) + 2 := by ring
        _ = 2 * (11 * r) ^ (d + 1) + 2 := by rw [← Nat.pow_succ]
        _ ≤ 2 * (11 * r) ^ (d + 1) + (11 * r) ^ (d + 1) := Nat.add_le_add_left hpow_ge _
        _ = 3 * (11 * r) ^ (d + 1) := by ring
    omega
  have hr_le_log : r ≤ Nat.log 2 (C.size + 1) := by omega
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hr_le_log).trans
    (Nat.pow_log_le_self 2 (Nat.succ_ne_zero C.size))

/-- **Permanent Constant-Depth Exponential Lower Bound (`ry_perm_constDepth_exp_lb`):**
Over every field `F`, if `ryA (n / 2) d ≤ r` and `3 * (11 * r) ^ (d + 1) ≤ n / 2`, then every
product-depth-`(d + 1)` alternating syntactically multilinear circuit computing `permPoly F n`
satisfies `2 ^ r ≤ C.size + 1`. -/
theorem ry_perm_constDepth_exp_lb {F : Type} [Field F] {n d r : Nat}
    (hAr : ryA (n / 2) d ≤ r) (hroot : 3 * (11 * r) ^ (d + 1) ≤ n / 2)
    (C : MultilinAC0Circuit F (n * n)) (hpd : C.prodDepth C.output ≤ d + 1)
    (heval : C.eval = permPoly F n) :
    2 ^ r ≤ C.size + 1 :=
  ry_constDepth_multilin_exp_lb (permPoly_hasAllPartitionFullRank F n) hAr hroot C hpd heval

/-- **Determinant Constant-Depth Exponential Lower Bound (`ry_det_constDepth_exp_lb`):**
Over every field `F`, if `ryA (n / 2) d ≤ r` and `3 * (11 * r) ^ (d + 1) ≤ n / 2`, then every
product-depth-`(d + 1)` alternating syntactically multilinear circuit computing `detPoly F n`
satisfies `2 ^ r ≤ C.size + 1`. -/
theorem ry_det_constDepth_exp_lb {F : Type} [Field F] {n d r : Nat}
    (hAr : ryA (n / 2) d ≤ r) (hroot : 3 * (11 * r) ^ (d + 1) ≤ n / 2)
    (C : MultilinAC0Circuit F (n * n)) (hpd : C.prodDepth C.output ≤ d + 1)
    (heval : C.eval = detPoly F n) :
    2 ^ r ≤ C.size + 1 :=
  ry_constDepth_multilin_exp_lb (detPoly_hasAllPartitionFullRank F n) hAr hroot C hpd heval

/-- **Raz Witness Constant-Depth Exponential Lower Bound (`ry_witness_constDepth_exp_lb`):**
Over every field `F`, if `ryA m d ≤ r` and `3 * (11 * r) ^ (d + 1) ≤ m`, then every
product-depth-`(d + 1)` alternating syntactically multilinear circuit computing `razWitnessPoly F m`
satisfies `2 ^ r ≤ C.size + 1`. -/
theorem ry_witness_constDepth_exp_lb {F : Type} [Field F] {m d r : Nat}
    (hAr : ryA m d ≤ r) (hroot : 3 * (11 * r) ^ (d + 1) ≤ m)
    (C : MultilinAC0Circuit F (razVars m)) (hpd : C.prodDepth C.output ≤ d + 1)
    (heval : C.eval = razWitnessPoly F m) :
    2 ^ r ≤ C.size + 1 :=
  ry_constDepth_multilin_exp_lb (razWitnessPoly_hasAllPartitionFullRank F m) hAr hroot C hpd heval

private theorem sq_le_two_pow_of_ge_four : ∀ q : Nat, 4 ≤ q → q ^ 2 ≤ 2 ^ q
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | q + 5, _ => by
      have ih := sq_le_two_pow_of_ge_four (q + 4) (by omega)
      have hlin : (q + 5) ^ 2 ≤ 2 * (q + 4) ^ 2 := by
        have h1 : (q + 5) ^ 2 = q ^ 2 + 10 * q + 25 := by ring
        have h2 : 2 * (q + 4) ^ 2 = 2 * q ^ 2 + 16 * q + 32 := by ring
        omega
      calc (q + 5) ^ 2
          ≤ 2 * (q + 4) ^ 2 := hlin
        _ ≤ 2 * 2 ^ (q + 4) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (q + 5) := by rw [Nat.pow_succ 2 (q + 4), Nat.mul_comm]

/-- **Polynomial vs. Exponential Dominance (`exists_poly_le_two_pow`):**
For every coefficient `C` and exponent `e`, there exists `L₀` such that for all `L ≥ L₀`,
`C * (L + 2) ^ e ≤ 2 ^ L`. -/
theorem exists_poly_le_two_pow (C e : Nat) :
    ∃ L₀ : Nat, ∀ L : Nat, L₀ ≤ L → C * (L + 2) ^ e ≤ 2 ^ L := by
  let Q := max 4 (max C (2 * (e + 1) + 4))
  refine ⟨Q * (e + 1), fun L hL => ?_⟩
  let q := L / (e + 1)
  have hq_ge : Q ≤ q := by
    have hmul : Q * (e + 1) / (e + 1) ≤ L / (e + 1) := Nat.div_le_div_right hL
    rwa [Nat.mul_div_cancel Q (Nat.succ_pos e)] at hmul
  have hq4 : 4 ≤ q := (le_max_left 4 _).trans hq_ge
  have hC_le : C ≤ q := ((le_max_left C _).trans (le_max_right 4 _)).trans hq_ge
  have he_le : 2 * (e + 1) + 4 ≤ q := ((le_max_right C _).trans (le_max_right 4 _)).trans hq_ge
  have hsq : q ^ 2 ≤ 2 ^ q := sq_le_two_pow_of_ge_four q hq4
  have hC_pow : C ≤ 2 ^ q := by
    have h1 : q ≤ q ^ 2 := by
      have : q * 1 ≤ q * q := Nat.mul_le_mul_left q (by omega)
      simpa [sq] using this
    exact hC_le.trans (h1.trans hsq)
  have hL_lt : L < (q + 1) * (e + 1) := by
    have hmod := Nat.div_add_mod L (e + 1)
    have hrem := Nat.mod_lt L (Nat.succ_pos e)
    have hmul : (q + 1) * (e + 1) = (e + 1) * q + (e + 1) := by ring
    calc L = (e + 1) * q + L % (e + 1) := hmod.symm
      _ < (e + 1) * q + (e + 1) := Nat.add_lt_add_left hrem _
      _ = (q + 1) * (e + 1) := hmul.symm
  have hL2_le : L + 2 ≤ 2 ^ q := by
    have h1 : L + 2 ≤ q * (e + 1) + (e + 1) + 2 := by
      have : (q + 1) * (e + 1) = q * (e + 1) + (e + 1) := by ring
      omega
    have h2 : q * (e + 1) + (e + 1) + 2 ≤ q * q := by
      have h3 : (e + 1) + 2 ≤ q := by omega
      have h4 : q * (e + 1) + q = q * (e + 2) := by ring
      have h5 : q * (e + 2) ≤ q * q := Nat.mul_le_mul_left q (by omega)
      omega
    exact h1.trans (h2.trans (by simpa [sq] using hsq))
  have hqmul : q * (e + 1) ≤ L := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le L (e + 1)
  calc C * (L + 2) ^ e
      ≤ 2 ^ q * (2 ^ q) ^ e := Nat.mul_le_mul hC_pow (Nat.pow_le_pow_left hL2_le e)
    _ = (2 ^ q) ^ (e + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ = 2 ^ (q * (e + 1)) := (Nat.pow_mul 2 q (e + 1)).symm
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) hqmul

private theorem log_mul_pow_le (c k m : Nat) :
    Nat.log 2 (c * (m + 2) ^ k + 1) ≤ (Nat.log 2 (c + 1) + 1) + k * (Nat.log 2 (m + 2) + 1) := by
  have hc : c + 1 < 2 ^ (Nat.log 2 (c + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (c + 1)
  have hm : m + 2 < 2 ^ (Nat.log 2 (m + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 2)
  have hprod : c * (m + 2) ^ k + 1 <
      2 ^ ((Nat.log 2 (c + 1) + 1) + k * (Nat.log 2 (m + 2) + 1)) := by
    rw [Nat.pow_add, Nat.mul_comm k, Nat.pow_mul]
    have hpow_pos : 1 ≤ (m + 2) ^ k := Nat.one_le_pow k (m + 2) (by omega)
    have h1 : c * (m + 2) ^ k + 1 ≤ (c + 1) * (m + 2) ^ k := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (c + 1) * (m + 2) ^ k <
        2 ^ (Nat.log 2 (c + 1) + 1) * (2 ^ (Nat.log 2 (m + 2) + 1)) ^ k :=
      Nat.mul_lt_mul_of_lt_of_le' hc (Nat.pow_le_pow_left (Nat.le_of_lt hm) k) hpow_pos
    exact lt_of_le_of_lt h1 h2
  have hlog : Nat.log 2 (c * (m + 2) ^ k + 1) <
      (Nat.log 2 (c + 1) + 1) + k * (Nat.log 2 (m + 2) + 1) :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hprod
  omega

/-- **All-Field Super-Polynomial Lower Bound for Constant Depth (`ry_constDepth_superpoly_lb`):**
For every product depth `d + 1` and polynomial bound `c * (m + 2) ^ k`, there exists a threshold
`m₀` such that for all `m ≥ m₀`, every field `F`, every polynomial `P` with
`HasAllPartitionFullRank emb inv P` on `2 * m` variables, and every product-depth-`(d + 1)`
alternating syntactically multilinear circuit `C` computing `P`, `c * (m + 2) ^ k < C.size`. -/
theorem ry_constDepth_superpoly_lb (d c k : Nat) :
    ∃ m₀ : Nat, ∀ (m : Nat), m₀ ≤ m →
      ∀ (F : Type) [Field F] {N : Nat}
        {emb : Fin (2 * m) → Fin N} {inv : Fin N → Option (Fin (2 * m))}
        {P : MvPolynomial (Fin N) F},
        HasAllPartitionFullRank emb inv P →
        ∀ (C : MultilinAC0Circuit F N), C.prodDepth C.output ≤ d + 1 → C.eval = P →
          c * (m + 2) ^ k < C.size := by
  let A₀ := Nat.log 2 (c + 1) + Nat.log 2 (d + 2) + 10
  let B₀ := k + 2 + A₀
  obtain ⟨L₀, hL₀⟩ := exists_poly_le_two_pow (3 * (11 * B₀) ^ (d + 1)) (d + 1)
  refine ⟨max 4 (2 ^ L₀), fun m hm F _ N emb inv P hfull C hpd heval => ?_⟩
  have hm4 : 4 ≤ m := (le_max_left 4 _).trans hm
  have hmL : 2 ^ L₀ ≤ m := (le_max_right 4 _).trans hm
  let L := Nat.log 2 m
  have hL_ge : L₀ ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hmL
  have hpowL : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hlog2m : Nat.log 2 (2 * m + 1) ≤ L + 2 := by
    have h1 : 2 * m + 1 < 2 ^ (L + 2) := by
      have hlt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
      have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ 2 (L + 1), Nat.mul_comm]
      omega
    have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr h1
    omega
  have hlogm2 : Nat.log 2 (m + 2) ≤ L + 1 := by
    have h1 : m + 2 < 2 ^ (L + 2) := by
      have hlt : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
      have h2 : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by rw [Nat.pow_succ 2 (L + 1), Nat.mul_comm]
      omega
    have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr h1
    omega
  let r := Nat.log 2 (c * (m + 2) ^ k + 1) + ryA m d + 1
  have hAr : ryA m d ≤ r := by omega
  have hr_le : r ≤ B₀ * (L + 2) := by
    have h1 := log_mul_pow_le c k m
    have h2 : ryA m d ≤ L + 2 + Nat.log 2 (d + 2) + 4 := by unfold ryA; omega
    have h3 : r ≤ A₀ + (k + 1) * (L + 2) := by
      have hk : k * (Nat.log 2 (m + 2) + 1) ≤ k * (L + 2) := Nat.mul_le_mul_left k (by omega)
      have hmul : (k + 1) * (L + 2) = k * (L + 2) + (L + 2) := by ring
      dsimp only [r, A₀]
      omega
    have h4 : A₀ ≤ A₀ * (L + 2) := Nat.le_mul_of_pos_right A₀ (by omega)
    have h5 : A₀ * (L + 2) + (k + 1) * (L + 2) ≤ B₀ * (L + 2) := by
      have : A₀ * (L + 2) + (k + 1) * (L + 2) = (A₀ + k + 1) * (L + 2) := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ (by dsimp only [B₀]; omega)
    omega
  have hroot : 3 * (11 * r) ^ (d + 1) ≤ m := by
    calc 3 * (11 * r) ^ (d + 1)
        ≤ 3 * (11 * (B₀ * (L + 2))) ^ (d + 1) :=
          Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 11 hr_le) _)
      _ = 3 * (11 * B₀) ^ (d + 1) * (L + 2) ^ (d + 1) := by
          rw [← Nat.mul_assoc, Nat.mul_pow]; ring
      _ ≤ 2 ^ L := hL₀ L hL_ge
      _ ≤ m := hpowL
  have hlb := ry_constDepth_multilin_exp_lb hfull hAr hroot C hpd heval
  have hgt : c * (m + 2) ^ k + 1 < 2 ^ r := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (c * (m + 2) ^ k + 1)
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [r]; omega))
  omega

/-! ## Section 2: Non-Crossing Parse Trees & 0-Hole/1-Hole Cluster Partitioning -/

/-- A 0-hole or 1-hole region `[a, b) ∪ [c, d)` inside `Fin (2 * m)`, encoded as a 4-tuple of
endpoints in `Fin (2 * m + 1)`. -/
abbrev Region (m : Nat) : Type :=
  Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1) × Fin (2 * m + 1)

/-- The set of primary indices in `Fin (2 * m)` covered by region `R = (a, b, c, d)`. -/
def Region.toFinset {m : Nat} (R : Region m) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun i : Fin (2 * m) =>
    (R.1.val ≤ i.val ∧ i.val < R.2.1.val) ∨ (R.2.2.1.val ≤ i.val ∧ i.val < R.2.2.2.val)

/-- Full region `[0, 2 * m)` covering all of `Fin (2 * m)`. -/
def Region.full (m : Nat) : Region m :=
  (⟨0, by omega⟩, ⟨2 * m, by omega⟩, ⟨2 * m, by omega⟩, ⟨2 * m, by omega⟩)

/-- `Region.full m` covers `Finset.univ`. -/
theorem Region.toFinset_full (m : Nat) : (Region.full m).toFinset = Finset.univ := by
  ext i
  simp [Region.toFinset, Region.full]

/-- 0-hole interval region `[lo, hi)` inside `Fin (2 * m)`. -/
def Region.interval {m : Nat} (lo hi : Nat) (hlo : lo ≤ 2 * m) (hhi : hi ≤ 2 * m) : Region m :=
  (⟨lo, by omega⟩, ⟨hi, by omega⟩, ⟨hi, by omega⟩, ⟨hi, by omega⟩)

/-- 1-hole region `[lo, hlo) ∪ [hhi, hi)` inside `Fin (2 * m)`. -/
def Region.oneHole {m : Nat} (lo hlo hhi hi : Nat)
    (h1 : lo ≤ 2 * m) (h2 : hlo ≤ 2 * m) (h3 : hhi ≤ 2 * m) (h4 : hi ≤ 2 * m) : Region m :=
  (⟨lo, by omega⟩, ⟨hlo, by omega⟩, ⟨hhi, by omega⟩, ⟨hi, by omega⟩)

/-- Single-pair region `{a, b}` encoded as the 1-hole region `[a, a+1) ∪ [b, b+1)`. -/
def Region.pair {m : Nat} (a b : Fin (2 * m)) : Region m :=
  (⟨a.val, by omega⟩, ⟨a.val + 1, by omega⟩, ⟨b.val, by omega⟩, ⟨b.val + 1, by omega⟩)

/-- `Region.pair a b` covers `{a, b}` exactly. -/
theorem Region.toFinset_pair {m : Nat} (a b : Fin (2 * m)) :
    (Region.pair a b).toFinset = ({a, b} : Finset (Fin (2 * m))) := by
  ext i
  unfold Region.toFinset Region.pair
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Fin.ext (by omega))
  · rintro (rfl | rfl)
    · exact Or.inl ⟨le_refl _, by omega⟩
    · exact Or.inr ⟨le_refl _, by omega⟩

private theorem mem_toFinset_interval {m lo hi : Nat} (hlo : lo ≤ 2 * m) (hhi : hi ≤ 2 * m)
    (i : Fin (2 * m)) :
    i ∈ (Region.interval lo hi hlo hhi).toFinset ↔ lo ≤ i.val ∧ i.val < hi := by
  unfold Region.toFinset Region.interval
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  omega

private theorem mem_toFinset_oneHole {m lo hlo hhi hi : Nat}
    (h1 : lo ≤ 2 * m) (h2 : hlo ≤ 2 * m) (h3 : hhi ≤ 2 * m) (h4 : hi ≤ 2 * m)
    (i : Fin (2 * m)) :
    i ∈ (Region.oneHole lo hlo hhi hi h1 h2 h3 h4).toFinset ↔
      (lo ≤ i.val ∧ i.val < hlo) ∨ (hhi ≤ i.val ∧ i.val < hi) := by
  unfold Region.toFinset Region.oneHole
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Binary parse tree of a non-crossing matching on a contiguous interval of `Fin (2 * m)`. -/
inductive NCMTree (m : Nat) : Type
  | empty (lo : Nat) : NCMTree m
  | node (a b : Fin (2 * m)) (left right : NCMTree m) : NCMTree m

/-- Number of matched pairs (internal nodes) in an `NCMTree m`. -/
def NCMTree.pairs {m : Nat} : NCMTree m → Nat
  | .empty _ => 0
  | .node _ _ l r => 1 + l.pairs + r.pairs

/-- List of matched pairs in an `NCMTree m`. -/
def NCMTree.edges {m : Nat} : NCMTree m → List (Fin (2 * m) × Fin (2 * m))
  | .empty _ => []
  | .node a b l r => (a, b) :: (l.edges ++ r.edges)

/-- Left endpoint of the contiguous interval covered by an `NCMTree m`. -/
def NCMTree.lo {m : Nat} : NCMTree m → Nat
  | .empty lo => lo
  | .node a _ _ _ => a.val

/-- Right endpoint (exclusive) of the contiguous interval covered by an `NCMTree m`. -/
def NCMTree.hi {m : Nat} : NCMTree m → Nat
  | .empty lo => lo
  | .node _ _ _ r => r.hi

/-- Length of `t.edges` equals `t.pairs`. -/
theorem NCMTree.edges_length {m : Nat} : ∀ t : NCMTree m, t.edges.length = t.pairs
  | .empty _ => rfl
  | .node _ _ l r => by
      simp only [NCMTree.edges, NCMTree.pairs, List.length_cons, List.length_append,
        l.edges_length, r.edges_length]
      omega

/-- Structural well-formedness of an `NCMTree m` on `[t.lo, t.hi)` inside `Fin (2 * m)`:
each node `node a b l r` pairs `a < b`, with `l` covering `[a + 1, b)` and `r` covering `[b + 1, hi)`. -/
def NCMTree.Valid {m : Nat} : NCMTree m → Prop
  | .empty lo => lo ≤ 2 * m
  | .node a b l r =>
      a.val < b.val ∧ l.Valid ∧ r.Valid ∧
      l.lo = a.val + 1 ∧ l.hi = b.val ∧ r.lo = b.val + 1

private theorem NCMTree.lo_le_hi {m : Nat} :
    ∀ {t : NCMTree m}, t.Valid → t.lo ≤ t.hi ∧ t.hi ≤ 2 * m ∧ t.hi - t.lo = 2 * t.pairs
  | .empty lo, h => ⟨le_refl _, h, by simp [NCMTree.lo, NCMTree.hi, NCMTree.pairs]⟩
  | .node a b l r, ⟨hab, hl, hr, hllo, hlhi, hrlo⟩ => by
      obtain ⟨h1, _, h3⟩ := l.lo_le_hi hl
      obtain ⟨h4, h5, h6⟩ := r.lo_le_hi hr
      simp only [NCMTree.lo, NCMTree.hi, NCMTree.pairs]
      omega

private theorem NCMTree.edges_valid {m : Nat} :
    ∀ {t : NCMTree m}, t.Valid →
      (t.edges.Pairwise fun p q => Disjoint ({p.1, p.2} : Finset (Fin (2 * m))) {q.1, q.2}) ∧
      (∀ e ∈ t.edges, e.1.val < e.2.val ∧ t.lo ≤ e.1.val ∧ e.2.val < t.hi)
  | .empty _, _ => ⟨List.Pairwise.nil, fun _ h => False.elim (List.not_mem_nil h)⟩
  | .node a b l r, ⟨hab, hl, hr, hllo, hlhi, hrlo⟩ => by
      obtain ⟨hlpd, hlrng⟩ := l.edges_valid hl
      obtain ⟨hrpd, hrrng⟩ := r.edges_valid hr
      obtain ⟨_, _, _⟩ := l.lo_le_hi hl
      obtain ⟨_, _, _⟩ := r.lo_le_hi hr
      refine ⟨?_, ?_⟩
      · simp only [NCMTree.edges, List.pairwise_cons, List.pairwise_append]
        refine ⟨fun e he => ?_, hlpd, hrpd, fun p hp q hq => ?_⟩
        · rcases List.mem_append.mp he with h1 | h2
          · have hr1 := hlrng e h1
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
              (have hv := congrArg Fin.val h; omega)
          · have hr2 := hrrng e h2
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
            rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
              (have hv := congrArg Fin.val h; omega)
        · have hr1 := hlrng p hp
          have hr2 := hrrng q hq
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
            (have hv := congrArg Fin.val h; omega)
      · intro e he
        simp only [NCMTree.edges, List.mem_cons, List.mem_append] at he
        rcases he with rfl | h1 | h2
        · have := r.lo_le_hi hr
          simp only [NCMTree.lo, NCMTree.hi]; omega
        · have hr1 := hlrng e h1
          have := r.lo_le_hi hr
          simp only [NCMTree.lo, NCMTree.hi]; omega
        · have hr2 := hrrng e h2
          simp only [NCMTree.lo, NCMTree.hi]; omega

private def ncmCountY {m : Nat} (Y : Finset (Fin (2 * m))) (lo len : Nat) : Nat :=
  (Finset.univ.filter fun i : Fin (2 * m) => lo ≤ i.val ∧ i.val < lo + len ∧ i ∈ Y).card

private theorem ncmCountY_zero {m : Nat} (Y : Finset (Fin (2 * m))) (lo : Nat) :
    ncmCountY Y lo 0 = 0 := by
  unfold ncmCountY
  have : (Finset.univ.filter fun i : Fin (2 * m) => lo ≤ i.val ∧ i.val < lo + 0 ∧ i ∈ Y) = ∅ := by
    ext i; simp; omega
  rw [this, Finset.card_empty]

private theorem ncmCountY_succ {m : Nat} (Y : Finset (Fin (2 * m))) (lo len : Nat)
    (hlt : lo + len < 2 * m) :
    ncmCountY Y lo (len + 1) =
      ncmCountY Y lo len + if (⟨lo + len, hlt⟩ : Fin (2 * m)) ∈ Y then 1 else 0 := by
  unfold ncmCountY
  let x : Fin (2 * m) := ⟨lo + len, hlt⟩
  let S := Finset.univ.filter fun i : Fin (2 * m) => lo ≤ i.val ∧ i.val < lo + len ∧ i ∈ Y
  let S' := Finset.univ.filter fun i : Fin (2 * m) => lo ≤ i.val ∧ i.val < lo + (len + 1) ∧ i ∈ Y
  by_cases hx : x ∈ Y
  · have hEq : S' = insert x S := by
      ext i
      simp only [S', S, x, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2, h3⟩
        by_cases he : i.val = lo + len
        · exact Or.inl (Fin.ext he)
        · exact Or.inr ⟨h1, by omega, h3⟩
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · dsimp only [x]; exact ⟨by omega, by omega, hx⟩
        · exact ⟨h1, by omega, h3⟩
    have hnot : x ∉ S := by simp [S, x]
    rw [show S'.card = (insert x S).card by rw [hEq], Finset.card_insert_of_notMem hnot,
      ite_eq_left hx]
  · have hEq : S' = S := by
      ext i
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hne : i.val ≠ lo + len := fun he => hx (by convert h3 using 1; exact Fin.ext he.symm)
        exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, by omega, h3⟩
    rw [show S'.card = S.card by rw [hEq], ite_eq_right hx, Nat.add_zero]

private theorem ncmCountY_add {m : Nat} (Y : Finset (Fin (2 * m))) (lo a b : Nat)
    (hlt : lo + a + b ≤ 2 * m) :
    ncmCountY Y lo (a + b) = ncmCountY Y lo a + ncmCountY Y (lo + a) b := by
  induction b with
  | zero => simp [ncmCountY_zero]
  | succ b ih =>
      rw [← Nat.add_assoc, ncmCountY_succ Y lo (a + b) (by omega),
        ncmCountY_succ Y (lo + a) b (by omega), ih (by omega), Nat.add_assoc]
      congr 2
      have hf : (⟨lo + (a + b), by omega⟩ : Fin (2 * m)) = ⟨lo + a + b, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hf]

private theorem ncmCountY_full {m : Nat} (Y : Finset (Fin (2 * m))) :
    ncmCountY Y 0 (2 * m) = Y.card := by
  unfold ncmCountY
  congr 1; ext i; simp

private def ncmBal {m : Nat} (Y : Finset (Fin (2 * m))) (lo t : Nat) : Int :=
  2 * (ncmCountY Y lo t : Int) - (t : Int)

private theorem ncmBal_step {m : Nat} (Y : Finset (Fin (2 * m))) (lo t : Nat)
    (hlt : lo + t < 2 * m) :
    ncmBal Y lo (t + 1) = ncmBal Y lo t + if (⟨lo + t, hlt⟩ : Fin (2 * m)) ∈ Y then 1 else -1 := by
  unfold ncmBal
  rw [ncmCountY_succ Y lo t hlt]
  by_cases hm : (⟨lo + t, hlt⟩ : Fin (2 * m)) ∈ Y <;> simp [hm] <;> omega

private theorem ncmBal_pos_of_nz {m : Nat} (Y : Finset (Fin (2 * m))) (lo : Nat)
    (hlo : lo < 2 * m) (hstart : (⟨lo, hlo⟩ : Fin (2 * m)) ∈ Y) :
    ∀ k : Nat, 1 ≤ k → lo + k ≤ 2 * m →
      (∀ t : Nat, 1 ≤ t → t ≤ k → ncmBal Y lo t ≠ 0) → 0 < ncmBal Y lo k := by
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
      intro _ hle hnz
      cases k with
      | zero =>
          have hs := ncmBal_step Y lo 0 (by omega)
          have h0 : ncmBal Y lo 0 = 0 := by simp [ncmBal, ncmCountY_zero]
          have hf : (⟨lo + 0, by omega⟩ : Fin (2 * m)) = ⟨lo, hlo⟩ := Fin.ext (Nat.add_zero lo)
          rw [hs, h0, hf, ite_eq_left hstart]; omega
      | succ k' =>
          have hp := ih (by omega) (by omega) (fun t ht1 ht2 => hnz t ht1 (by omega))
          have hs := ncmBal_step Y lo (k' + 1) (by omega)
          have hne := hnz (k' + 2) (by omega) (le_refl _)
          by_cases hm : (⟨lo + (k' + 1), by omega⟩ : Fin (2 * m)) ∈ Y
          · rw [hs, ite_eq_left hm]; omega
          · rw [hs, ite_eq_right hm] at hne ⊢; omega

private theorem ncmBal_neg_of_nz {m : Nat} (Y : Finset (Fin (2 * m))) (lo : Nat)
    (hlo : lo < 2 * m) (hstart : (⟨lo, hlo⟩ : Fin (2 * m)) ∉ Y) :
    ∀ k : Nat, 1 ≤ k → lo + k ≤ 2 * m →
      (∀ t : Nat, 1 ≤ t → t ≤ k → ncmBal Y lo t ≠ 0) → ncmBal Y lo k < 0 := by
  intro k
  induction k with
  | zero => intro h1; omega
  | succ k ih =>
      intro _ hle hnz
      cases k with
      | zero =>
          have hs := ncmBal_step Y lo 0 (by omega)
          have h0 : ncmBal Y lo 0 = 0 := by simp [ncmBal, ncmCountY_zero]
          have hf : (⟨lo + 0, by omega⟩ : Fin (2 * m)) = ⟨lo, hlo⟩ := Fin.ext (Nat.add_zero lo)
          rw [hs, h0, hf, ite_eq_right hstart]; omega
      | succ k' =>
          have hp := ih (by omega) (by omega) (fun t ht1 ht2 => hnz t ht1 (by omega))
          have hs := ncmBal_step Y lo (k' + 1) (by omega)
          have hne := hnz (k' + 2) (by omega) (le_refl _)
          by_cases hm : (⟨lo + (k' + 1), by omega⟩ : Fin (2 * m)) ∈ Y
          · rw [hs, ite_eq_left hm] at hne ⊢; omega
          · rw [hs, ite_eq_right hm]; omega

private theorem exists_balanced_ncmTree_aux {m : Nat} {Y Z : Finset (Fin (2 * m))}
    (hcov : Y ∪ Z = Finset.univ) :
    ∀ (L lo : Nat), lo + 2 * L ≤ 2 * m → ncmCountY Y lo (2 * L) = L →
      ∃ t : NCMTree m,
        t.Valid ∧ t.lo = lo ∧ t.hi = lo + 2 * L ∧ t.pairs = L ∧
        ∀ e ∈ t.edges, (e.1 ∈ Y ∧ e.2 ∈ Z) ∨ (e.1 ∈ Z ∧ e.2 ∈ Y) := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
      intro lo hlo hbal
      cases L with
      | zero =>
          exact ⟨.empty lo, by simp [NCMTree.Valid]; omega, rfl, by simp [NCMTree.hi], rfl,
            fun _ h => False.elim (List.not_mem_nil h)⟩
      | succ L' =>
          classical
          have hex : ∃ t : Nat, 1 ≤ t ∧ t ≤ 2 * (L' + 1) ∧ ncmBal Y lo t = 0 :=
            ⟨2 * (L' + 1), by omega, le_refl _, by unfold ncmBal; rw [hbal]; omega⟩
          let t₀ := Nat.find hex
          obtain ⟨ht1, htle, ht0⟩ := Nat.find_spec hex
          have hmin : ∀ t : Nat, 1 ≤ t → t < t₀ → ncmBal Y lo t ≠ 0 :=
            fun t h1 hlt hz => Nat.find_min hex hlt ⟨h1, by omega, hz⟩
          have heven : 2 * ncmCountY Y lo t₀ = t₀ := by
            have hInt : 2 * (ncmCountY Y lo t₀ : Int) - (t₀ : Int) = 0 := ht0
            omega
          let jv := ncmCountY Y lo t₀ - 1
          have ht0_eq : t₀ = 2 * jv + 2 := by omega
          have hj_lt : jv < L' + 1 := by omega
          have hc_t0 : ncmCountY Y lo (2 * jv + 2) = jv + 1 := by rw [← ht0_eq]; omega
          let a : Fin (2 * m) := ⟨lo, by omega⟩
          let b : Fin (2 * m) := ⟨lo + 2 * jv + 1, by omega⟩
          have hstep : 0 = ncmBal Y lo (2 * jv + 1) + if b ∈ Y then 1 else -1 := by
            have hs := ncmBal_step Y lo (2 * jv + 1) (by omega)
            have hfb : (⟨lo + (2 * jv + 1), by omega⟩ : Fin (2 * m)) = b :=
              Fin.ext (by dsimp [b]; omega)
            rw [show 2 * jv + 1 + 1 = t₀ by omega, ht0, hfb] at hs
            exact hs
          have hopp : (a ∈ Y ∧ b ∉ Y) ∨ (a ∉ Y ∧ b ∈ Y) := by
            by_cases ha : a ∈ Y
            · have hp := ncmBal_pos_of_nz Y lo (by omega) ha (2 * jv + 1) (by omega) (by omega)
                (fun t h1 h2 => hmin t h1 (by omega))
              have hb : b ∉ Y := fun hb => by rw [ite_eq_left hb] at hstep; omega
              exact Or.inl ⟨ha, hb⟩
            · have hn := ncmBal_neg_of_nz Y lo (by omega) ha (2 * jv + 1) (by omega) (by omega)
                (fun t h1 h2 => hmin t h1 (by omega))
              have hb : b ∈ Y := by by_contra hb; rw [ite_eq_right hb] at hstep; omega
              exact Or.inr ⟨ha, hb⟩
          have hcol : (a ∈ Y ∧ b ∈ Z) ∨ (a ∈ Z ∧ b ∈ Y) := by
            rcases hopp with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inl ⟨ha, (Finset.mem_union.mp (hcov ▸ Finset.mem_univ b)).resolve_left hb⟩
            · exact Or.inr ⟨(Finset.mem_union.mp (hcov ▸ Finset.mem_univ a)).resolve_left ha, hb⟩
          have hbal1 : ncmCountY Y (lo + 1) (2 * jv) = jv := by
            have hs1 := ncmCountY_add Y lo 1 (2 * jv + 1) (by omega)
            have hs2 := ncmCountY_add Y (lo + 1) (2 * jv) 1 (by omega)
            rw [show 1 + (2 * jv + 1) = 2 * jv + 2 by omega, hc_t0, hs2] at hs1
            have hc1 : ncmCountY Y lo 1 = if a ∈ Y then 1 else 0 := by
              have h := ncmCountY_succ Y lo 0 (by omega)
              rw [ncmCountY_zero, Nat.zero_add] at h
              have hfa : (⟨lo + 0, by omega⟩ : Fin (2 * m)) = a := Fin.ext (Nat.add_zero lo)
              simpa [hfa] using h
            have hc2 : ncmCountY Y (lo + 1 + 2 * jv) 1 = if b ∈ Y then 1 else 0 := by
              have h := ncmCountY_succ Y (lo + 1 + 2 * jv) 0 (by omega)
              rw [ncmCountY_zero, Nat.zero_add] at h
              have hfb : (⟨lo + 1 + 2 * jv, by omega⟩ : Fin (2 * m)) = b :=
                Fin.ext (by dsimp [b]; omega)
              simpa [hfb] using h
            rw [hc1, hc2] at hs1
            rcases hopp with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · rw [ite_eq_left ha, ite_eq_right hb] at hs1; omega
            · rw [ite_eq_right ha, ite_eq_left hb] at hs1; omega
          have hbal2 : ncmCountY Y (lo + 2 * jv + 2) (2 * (L' - jv)) = L' - jv := by
            have hs := ncmCountY_add Y lo (2 * jv + 2) (2 * (L' - jv)) (by omega)
            rw [show 2 * jv + 2 + 2 * (L' - jv) = 2 * (L' + 1) by omega, hbal, hc_t0] at hs
            rw [show lo + 2 * jv + 2 = lo + (2 * jv + 2) by omega]
            omega
          obtain ⟨tl, hvl, hll, hhl, hpl, hcl⟩ := ih jv hj_lt (lo + 1) (by omega) hbal1
          obtain ⟨tr, hvr, hlr, hhr, hpr, hcr⟩ :=
            ih (L' - jv) (by omega) (lo + 2 * jv + 2) (by omega) hbal2
          refine ⟨.node a b tl tr, ?_, rfl, ?_, ?_, ?_⟩
          · refine ⟨by dsimp [a, b]; omega, hvl, hvr, hll, ?_, ?_⟩
            · dsimp [b]; omega
            · dsimp [b]; omega
          · simp only [NCMTree.hi, hhr]; omega
          · simp only [NCMTree.pairs, hpl, hpr]; omega
          · intro e he
            simp only [NCMTree.edges, List.mem_cons, List.mem_append] at he
            rcases he with rfl | h1 | h2
            · exact hcol
            · exact hcl e h1
            · exact hcr e h2

/-- **Balanced Non-Crossing Parse Tree Existence (`exists_balanced_ncmTree`):**
Every balanced bipartition `(Y, Z)` of `Fin (2 * m)` admits a valid non-crossing binary parse tree
`t : NCMTree m` covering `[0, 2 * m)` with `m` pairs, every pair matching one element of `Y` with
one element of `Z`. -/
theorem exists_balanced_ncmTree {m : Nat} {Y Z : Finset (Fin (2 * m))}
    (hcov : Y ∪ Z = Finset.univ) (hY : Y.card = m) :
    ∃ t : NCMTree m,
      t.Valid ∧ t.lo = 0 ∧ t.hi = 2 * m ∧ t.pairs = m ∧
      ∀ e ∈ t.edges, (e.1 ∈ Y ∧ e.2 ∈ Z) ∨ (e.1 ∈ Z ∧ e.2 ∈ Y) := by
  have hbal : ncmCountY Y 0 (2 * m) = m := by rw [ncmCountY_full, hY]
  obtain ⟨t, hv, hlo, hhi, hp, hc⟩ := exists_balanced_ncmTree_aux hcov m 0 (by omega) hbal
  exact ⟨t, hv, hlo, by omega, hp, hc⟩

/-- One step along the root-to-hole spine of a 1-hole context inside an `NCMTree m`. -/
inductive CtxStep (m : Nat) : Type
  | goLeft (a b : Fin (2 * m)) (right : NCMTree m) : CtxStep m
  | goRight (a b : Fin (2 * m)) (left : NCMTree m) : CtxStep m

/-- Number of pairs contributed by a single spine step (`1 + sibling.pairs`). -/
def CtxStep.pairs {m : Nat} : CtxStep m → Nat
  | .goLeft _ _ r => 1 + r.pairs
  | .goRight _ _ l => 1 + l.pairs

/-- Matched pairs contributed by a single spine step. -/
def CtxStep.edges {m : Nat} : CtxStep m → List (Fin (2 * m) × Fin (2 * m))
  | .goLeft a b r => (a, b) :: r.edges
  | .goRight a b l => (a, b) :: l.edges

/-- Plug a subtree `hole` into a 1-hole spine `cs : List (CtxStep m)`. -/
def plugSpine {m : Nat} : List (CtxStep m) → NCMTree m → NCMTree m
  | [], hole => hole
  | .goLeft a b r :: tl, hole => .node a b (plugSpine tl hole) r
  | .goRight a b l :: tl, hole => .node a b l (plugSpine tl hole)

/-- Total pair count of a 1-hole spine. -/
def spinePairs {m : Nat} (cs : List (CtxStep m)) : Nat :=
  (cs.map CtxStep.pairs).sum

/-- All matched pairs belonging to a 1-hole spine. -/
def spineEdges {m : Nat} (cs : List (CtxStep m)) : List (Fin (2 * m) × Fin (2 * m)) :=
  cs.flatMap CtxStep.edges

private theorem spinePairs_cons {m : Nat} (st : CtxStep m) (tl : List (CtxStep m)) :
    spinePairs (st :: tl) = st.pairs + spinePairs tl := rfl

private theorem spineEdges_length {m : Nat} (cs : List (CtxStep m)) :
    (spineEdges cs).length = spinePairs cs := by
  induction cs with
  | nil => rfl
  | cons st tl ih =>
      unfold spineEdges spinePairs at ih ⊢
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
      cases st with
      | goLeft a b r => simp [CtxStep.edges, CtxStep.pairs, r.edges_length]; omega
      | goRight a b l => simp [CtxStep.edges, CtxStep.pairs, l.edges_length]; omega

private theorem plugSpine_pairs {m : Nat} (cs : List (CtxStep m)) (hole : NCMTree m) :
    (plugSpine cs hole).pairs = spinePairs cs + hole.pairs := by
  induction cs with
  | nil => simp [plugSpine, spinePairs]
  | cons st tl ih =>
      cases st with
      | goLeft a b r =>
          simp only [plugSpine, NCMTree.pairs, spinePairs_cons, CtxStep.pairs, ih]; omega
      | goRight a b l =>
          simp only [plugSpine, NCMTree.pairs, spinePairs_cons, CtxStep.pairs, ih]; omega

private theorem plugSpine_edges_perm {m : Nat} (cs : List (CtxStep m)) (hole : NCMTree m) :
    (plugSpine cs hole).edges.Perm (spineEdges cs ++ hole.edges) := by
  induction cs with
  | nil => simp [plugSpine, spineEdges]
  | cons st tl ih =>
      cases st with
      | goLeft a b r =>
          simp only [plugSpine, NCMTree.edges, spineEdges, List.flatMap_cons, CtxStep.edges,
            List.cons_append]
          refine List.Perm.cons (a, b) ?_
          have h1 : ((plugSpine tl hole).edges ++ r.edges).Perm
              ((spineEdges tl ++ hole.edges) ++ r.edges) := ih.append_right r.edges
          have h2 : ((spineEdges tl ++ hole.edges) ++ r.edges).Perm
              (r.edges ++ (spineEdges tl ++ hole.edges)) := List.perm_append_comm
          simpa [spineEdges, List.append_assoc] using h1.trans h2
      | goRight a b l =>
          simp only [plugSpine, NCMTree.edges, spineEdges, List.flatMap_cons, CtxStep.edges,
            List.cons_append, List.append_assoc]
          exact List.Perm.cons (a, b) (ih.append_left l.edges)

private theorem plugSpine_append {m : Nat} (cs₁ cs₂ : List (CtxStep m)) (hole : NCMTree m) :
    plugSpine (cs₁ ++ cs₂) hole = plugSpine cs₁ (plugSpine cs₂ hole) := by
  induction cs₁ with
  | nil => rfl
  | cons st tl ih =>
      cases st with
      | goLeft a b r => simp [plugSpine, ih]
      | goRight a b l => simp [plugSpine, ih]

private theorem NCMTree.lo_node {m : Nat} (a b : Fin (2 * m)) (l r : NCMTree m) :
    (NCMTree.node a b l r).lo = a.val := rfl

private theorem NCMTree.hi_node {m : Nat} (a b : Fin (2 * m)) (l r : NCMTree m) :
    (NCMTree.node a b l r).hi = r.hi := rfl

private theorem plugSpine_valid_hole {m : Nat} :
    ∀ (cs : List (CtxStep m)) (hole : NCMTree m),
      (plugSpine cs hole).Valid →
      hole.Valid ∧ (plugSpine cs hole).lo ≤ hole.lo ∧ hole.hi ≤ (plugSpine cs hole).hi
  | [], hole, hv => ⟨hv, le_refl _, le_refl _⟩
  | .goLeft a b r :: tl, hole, hv => by
      obtain ⟨hab, hlv, hrv, hllo, hlhi, hrlo⟩ := hv
      obtain ⟨hhv, hlo, hhi⟩ := plugSpine_valid_hole tl hole hlv
      obtain ⟨htl1, htl2, htl3⟩ := (plugSpine tl hole).lo_le_hi hlv
      obtain ⟨hh1, hh2, hh3⟩ := hole.lo_le_hi hhv
      obtain ⟨hr1, hr2, hr3⟩ := r.lo_le_hi hrv
      simp only [plugSpine, NCMTree.lo_node, NCMTree.hi_node]
      exact ⟨hhv, by omega, by omega⟩
  | .goRight a b l :: tl, hole, hv => by
      obtain ⟨hab, hlv, hrv, hllo, hlhi, hrlo⟩ := hv
      obtain ⟨hhv, hlo, hhi⟩ := plugSpine_valid_hole tl hole hrv
      obtain ⟨htl1, htl2, htl3⟩ := (plugSpine tl hole).lo_le_hi hrv
      obtain ⟨hh1, hh2, hh3⟩ := hole.lo_le_hi hhv
      obtain ⟨hl1, hl2, hl3⟩ := l.lo_le_hi hlv
      simp only [plugSpine, NCMTree.lo_node, NCMTree.hi_node]
      exact ⟨hhv, by omega, by omega⟩

private theorem spineEdges_subset_oneHole {m : Nat} :
    ∀ (cs : List (CtxStep m)) (hole : NCMTree m), (plugSpine cs hole).Valid →
      let outer := plugSpine cs hole
      ∀ e ∈ spineEdges cs,
        e.1.val < e.2.val ∧
        ((outer.lo ≤ e.1.val ∧ e.1.val < hole.lo) ∨ (hole.hi ≤ e.1.val ∧ e.1.val < outer.hi)) ∧
        ((outer.lo ≤ e.2.val ∧ e.2.val < hole.lo) ∨ (hole.hi ≤ e.2.val ∧ e.2.val < outer.hi))
  | [], _, _, _, h => False.elim (List.not_mem_nil h)
  | .goLeft a b r :: tl, hole, hv, e, he => by
      obtain ⟨hab, hlv, hrv, hllo, hlhi, hrlo⟩ := hv
      obtain ⟨hhv, hlo, hhi⟩ := plugSpine_valid_hole tl hole hlv
      obtain ⟨htl1, htl2, htl3⟩ := (plugSpine tl hole).lo_le_hi hlv
      obtain ⟨hh1, hh2, hh3⟩ := hole.lo_le_hi hhv
      obtain ⟨hr1, hr2, hr3⟩ := r.lo_le_hi hrv
      obtain ⟨_, hrrng⟩ := r.edges_valid hrv
      simp only [spineEdges, List.flatMap_cons, CtxStep.edges, List.mem_append, List.mem_cons] at he
      simp only [plugSpine, NCMTree.lo_node, NCMTree.hi_node]
      rcases he with (rfl | hr_mem) | htl_mem
      · dsimp only; exact ⟨hab, Or.inl ⟨le_refl _, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
      · have hre := hrrng e hr_mem
        exact ⟨hre.1, Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩⟩
      · have ih := spineEdges_subset_oneHole tl hole hlv e htl_mem
        refine ⟨ih.1, ?_, ?_⟩
        · rcases ih.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by omega, h2⟩
          · exact Or.inr ⟨h1, by omega⟩
        · rcases ih.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by omega, h2⟩
          · exact Or.inr ⟨h1, by omega⟩
  | .goRight a b l :: tl, hole, hv, e, he => by
      obtain ⟨hab, hlv, hrv, hllo, hlhi, hrlo⟩ := hv
      obtain ⟨hhv, hlo, hhi⟩ := plugSpine_valid_hole tl hole hrv
      obtain ⟨htl1, htl2, htl3⟩ := (plugSpine tl hole).lo_le_hi hrv
      obtain ⟨hh1, hh2, hh3⟩ := hole.lo_le_hi hhv
      obtain ⟨hl1, hl2, hl3⟩ := l.lo_le_hi hlv
      obtain ⟨_, hlrng⟩ := l.edges_valid hlv
      simp only [spineEdges, List.flatMap_cons, CtxStep.edges, List.mem_append, List.mem_cons] at he
      simp only [plugSpine, NCMTree.lo_node, NCMTree.hi_node]
      rcases he with (rfl | hl_mem) | htl_mem
      · dsimp only; exact ⟨hab, Or.inl ⟨le_refl _, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
      · have hle := hlrng e hl_mem
        exact ⟨hle.1, Or.inl ⟨by omega, by omega⟩, Or.inl ⟨by omega, by omega⟩⟩
      · have ih := spineEdges_subset_oneHole tl hole hrv e htl_mem
        refine ⟨ih.1, ?_, ?_⟩
        · rcases ih.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by omega, h2⟩
          · exact Or.inr ⟨h1, by omega⟩
        · rcases ih.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by omega, h2⟩
          · exact Or.inr ⟨h1, by omega⟩

private theorem exists_heavy_minimal_node {m : Nat} (cap : Nat) :
    ∀ (t : NCMTree m), cap < t.pairs →
      ∃ (cs : List (CtxStep m)) (a b : Fin (2 * m)) (l r : NCMTree m),
        t = plugSpine cs (.node a b l r) ∧
        cap < (NCMTree.node a b l r).pairs ∧
        l.pairs ≤ cap ∧ r.pairs ≤ cap
  | .empty _, h => by simp [NCMTree.pairs] at h
  | .node a b l r, h => by
      by_cases hl : cap < l.pairs
      · obtain ⟨cs, a', b', l', r', heq, hgt, hll, hrr⟩ := exists_heavy_minimal_node cap l hl
        exact ⟨.goLeft a b r :: cs, a', b', l', r', by simp [plugSpine, heq], hgt, hll, hrr⟩
      · by_cases hr : cap < r.pairs
        · obtain ⟨cs, a', b', l', r', heq, hgt, hll, hrr⟩ := exists_heavy_minimal_node cap r hr
          exact ⟨.goRight a b l :: cs, a', b', l', r', by simp [plugSpine, heq], hgt, hll, hrr⟩
        · exact ⟨[], a, b, l, r, rfl, h, Nat.le_of_not_gt hl, Nat.le_of_not_gt hr⟩

private theorem exists_spine_cut {m : Nat} (cap : Nat) :
    ∀ (cs : List (CtxStep m)), cap < spinePairs cs →
      ∃ (pre : List (CtxStep m)) (st : CtxStep m) (suf : List (CtxStep m)),
        cs = pre ++ st :: suf ∧
        spinePairs pre ≤ cap ∧
        cap < spinePairs pre + st.pairs
  | [], h => by simp [spinePairs] at h
  | st :: tl, h => by
      by_cases hst : cap < st.pairs
      · exact ⟨[], st, tl, rfl, by simp [spinePairs], by simpa [spinePairs] using hst⟩
      · have htl_gt : cap - st.pairs < spinePairs tl := by
          rw [spinePairs_cons] at h; omega
        obtain ⟨pre, st', suf, heq, hle, hgt⟩ := exists_spine_cut (cap - st.pairs) tl htl_gt
        refine ⟨st :: pre, st', suf, by simp [heq], ?_, ?_⟩
        · rw [spinePairs_cons]; omega
        · rw [spinePairs_cons]; omega

/-- A structured nonempty piece of a valid non-crossing parse tree: either a 0-hole subtree, a
1-hole spine context, or a single matched pair. -/
inductive StructPiece (m : Nat) : Type
  | tree (t : NCMTree m) (hv : t.Valid) (hpos : 1 ≤ t.pairs) : StructPiece m
  | spine (cs : List (CtxStep m)) (hole : NCMTree m)
      (hv : (plugSpine cs hole).Valid) (hpos : 1 ≤ spinePairs cs) : StructPiece m
  | pair (a b : Fin (2 * m)) (hab : a.val < b.val) : StructPiece m

/-- Underlying `Region m` covered by a `StructPiece m`. -/
def StructPiece.region {m : Nat} : StructPiece m → Region m
  | .tree t hv _ =>
      Region.interval t.lo t.hi ((t.lo_le_hi hv).1.trans (t.lo_le_hi hv).2.1) (t.lo_le_hi hv).2.1
  | .spine cs hole hv _ =>
      let outer := plugSpine cs hole
      have hoh := outer.lo_le_hi hv
      have hvh := plugSpine_valid_hole cs hole hv
      have hhh := hole.lo_le_hi hvh.1
      Region.oneHole outer.lo hole.lo hole.hi outer.hi
        (hoh.1.trans hoh.2.1) (hhh.1.trans hhh.2.1) hhh.2.1 hoh.2.1
  | .pair a b _ => Region.pair a b

/-- Matched pairs belonging to a `StructPiece m`. -/
def StructPiece.edges {m : Nat} : StructPiece m → List (Fin (2 * m) × Fin (2 * m))
  | .tree t _ _ => t.edges
  | .spine cs _ _ _ => spineEdges cs
  | .pair a b _ => [(a, b)]

/-- Number of pairs in a `StructPiece m`. -/
def StructPiece.pairs {m : Nat} : StructPiece m → Nat
  | .tree t _ _ => t.pairs
  | .spine cs _ _ _ => spinePairs cs
  | .pair _ _ _ => 1

/-- `p.edges.length = p.pairs`. -/
theorem StructPiece.edges_length {m : Nat} : ∀ p : StructPiece m, p.edges.length = p.pairs
  | .tree t _ _ => t.edges_length
  | .spine cs _ _ _ => spineEdges_length cs
  | .pair _ _ _ => rfl

/-- Every `StructPiece` has at least one pair. -/
theorem StructPiece.pairs_pos {m : Nat} : ∀ p : StructPiece m, 1 ≤ p.pairs
  | .tree _ _ hpos => hpos
  | .spine _ _ _ hpos => hpos
  | .pair _ _ _ => le_refl 1

/-- Every edge of a `StructPiece` has distinct endpoints contained in `p.region.toFinset`, and the
edges are pairwise vertex-disjoint. -/
theorem StructPiece.edges_spec {m : Nat} :
    ∀ p : StructPiece m,
      (∀ e ∈ p.edges, e.1 ≠ e.2 ∧ ({e.1, e.2} : Finset (Fin (2 * m))) ⊆ p.region.toFinset) ∧
      (p.edges.Pairwise fun e₁ e₂ => Disjoint ({e₁.1, e₁.2} : Finset (Fin (2 * m))) {e₂.1, e₂.2})
  | .tree t hv _ => by
      refine ⟨fun e he => ?_, (t.edges_valid hv).1⟩
      have hr := (t.edges_valid hv).2 e he
      refine ⟨fun h => by have := congrArg Fin.val h; omega, fun x hx => ?_⟩
      dsimp only [StructPiece.region]
      rw [mem_toFinset_interval]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> omega
  | .spine cs hole hv _ => by
      refine ⟨fun e he => ?_, ?_⟩
      · have hr := spineEdges_subset_oneHole cs hole hv e he
        refine ⟨fun h => by have := congrArg Fin.val h; omega, fun x hx => ?_⟩
        dsimp only [StructPiece.region]
        rw [mem_toFinset_oneHole]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hr.2.1
        · exact hr.2.2
      · have hpd := ((plugSpine cs hole).edges_valid hv).1
        have hperm := plugSpine_edges_perm cs hole
        have hpd' : (spineEdges cs ++ hole.edges).Pairwise
            fun e₁ e₂ => Disjoint ({e₁.1, e₁.2} : Finset (Fin (2 * m))) {e₂.1, e₂.2} :=
          (List.Perm.pairwise_iff (fun {_ _} hd => hd.symm) hperm).mp hpd
        exact (List.pairwise_append.mp hpd').1
  | .pair a b hab => by
      refine ⟨fun e he => ?_, by simp [StructPiece.edges]⟩
      simp only [StructPiece.edges, List.mem_singleton] at he; subst he
      dsimp only [StructPiece.region]
      rw [Region.toFinset_pair]
      exact ⟨fun h => by have := congrArg Fin.val h; omega, Finset.Subset.refl _⟩

/-- Every `StructPiece` has a nonempty underlying `Finset`. -/
theorem StructPiece.region_nonempty {m : Nat} (p : StructPiece m) : p.region.toFinset.Nonempty := by
  have hpos : 1 ≤ p.edges.length := by rw [p.edges_length]; exact p.pairs_pos
  cases h : p.edges with
  | nil => rw [h] at hpos; simp at hpos
  | cons e _ =>
      have hin := (p.edges_spec.1 e (h ▸ List.mem_cons_self)).2
      exact ⟨e.1, hin (Finset.mem_insert_self _ _)⟩

private theorem cluster_decomp_both {m : Nat} (cap : Nat) (hcap : 1 ≤ cap) :
    ∀ s : Nat,
      (∀ (t : NCMTree m) (hv : t.Valid), t.pairs = s →
        ∃ ps : List (StructPiece m),
          (ps.map StructPiece.region).Pairwise (fun R₁ R₂ => Disjoint R₁.toFinset R₂.toFinset) ∧
          (∀ p ∈ ps,
            p.region.toFinset ⊆
              (Region.interval t.lo t.hi
                ((t.lo_le_hi hv).1.trans (t.lo_le_hi hv).2.1) (t.lo_le_hi hv).2.1).toFinset ∧
            p.pairs ≤ cap) ∧
          (ps.flatMap StructPiece.edges).Perm t.edges ∧
          (s = 0 → ps.length = 0) ∧
          (1 ≤ s → s ≤ cap → ps.length = 1) ∧
          (cap < s → (ps.length + 4) * (cap + 1) ≤ 8 * s)) ∧
      (∀ (cs : List (CtxStep m)) (hole : NCMTree m) (hv : (plugSpine cs hole).Valid),
        spinePairs cs = s →
        let outer := plugSpine cs hole
        let reg :=
          Region.oneHole outer.lo hole.lo hole.hi outer.hi
            ((outer.lo_le_hi hv).1.trans (outer.lo_le_hi hv).2.1)
            (((hole.lo_le_hi (plugSpine_valid_hole cs hole hv).1).1).trans
              (hole.lo_le_hi (plugSpine_valid_hole cs hole hv).1).2.1)
            (hole.lo_le_hi (plugSpine_valid_hole cs hole hv).1).2.1
            (outer.lo_le_hi hv).2.1
        ∃ ps : List (StructPiece m),
          (ps.map StructPiece.region).Pairwise (fun R₁ R₂ => Disjoint R₁.toFinset R₂.toFinset) ∧
          (∀ p ∈ ps, p.region.toFinset ⊆ reg.toFinset ∧ p.pairs ≤ cap) ∧
          (ps.flatMap StructPiece.edges).Perm (spineEdges cs) ∧
          (s = 0 → ps.length = 0) ∧
          (1 ≤ s → s ≤ cap → ps.length = 1) ∧
          (cap < s → (ps.length + 1) * (cap + 1) ≤ 8 * s)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      constructor
      · intro t hv hs
        by_cases h0 : s = 0
        · refine ⟨[], by simp, fun _ h => False.elim (List.not_mem_nil h), ?_,
            fun _ => rfl, fun h1 _ => by omega, fun hgt => by omega⟩
          have hlen : t.edges.length = 0 := by rw [t.edges_length, hs, h0]
          rw [List.length_eq_zero_iff.mp hlen]; simp
        · by_cases hle : s ≤ cap
          · let p0 := StructPiece.tree t hv (by omega)
            refine ⟨[p0], by simp, ?_, by simp [p0, StructPiece.edges],
              fun h => absurd h h0, fun _ _ => rfl, fun hgt => by omega⟩
            intro p hp
            simp only [List.mem_singleton] at hp; subst hp
            exact ⟨Finset.Subset.refl _, by simp [p0, StructPiece.pairs, hs, hle]⟩
          · have hgt : cap < t.pairs := by omega
            obtain ⟨cs, a, b, l, r, hteq, hv_gt, hl_le, hr_le⟩ :=
              exists_heavy_minimal_node cap t hgt
            let v := NCMTree.node a b l r
            have hv_plug : (plugSpine cs v).Valid := hteq ▸ hv
            have hvh := plugSpine_valid_hole cs v hv_plug
            obtain ⟨hab, hlv, hrv, hllo, hlhi, hrlo⟩ := hvh.1
            have hs_eq : s = spinePairs cs + v.pairs := by
              rw [← hs, hteq, plugSpine_pairs]
            have hcs_lt : spinePairs cs < s := by
              have : cap < v.pairs := hv_gt; omega
            obtain ⟨ps_cs, hpd_cs, hsub_cs, hperm_cs, hlen0_cs, hlen1_cs, hlenbig_cs⟩ :=
              (ih (spinePairs cs) hcs_lt).2 cs v hv_plug rfl
            let p_ab := StructPiece.pair a b hab
            let ps_l : List (StructPiece m) :=
              if hlp : 1 ≤ l.pairs then [StructPiece.tree l hlv hlp] else []
            let ps_r : List (StructPiece m) :=
              if hrp : 1 ≤ r.pairs then [StructPiece.tree r hrv hrp] else []
            let ps := ps_cs ++ [p_ab] ++ ps_l ++ ps_r
            have hlo_v : v.lo = a.val := rfl
            have hhi_v : v.hi = r.hi := rfl
            have hoh := (plugSpine cs v).lo_le_hi hv_plug
            have hlo_l := l.lo_le_hi hlv
            have hlo_r := r.lo_le_hi hrv
            have hsub_t : ∀ p ∈ ps,
                p.region.toFinset ⊆
                  (Region.interval t.lo t.hi
                    ((t.lo_le_hi hv).1.trans (t.lo_le_hi hv).2.1) (t.lo_le_hi hv).2.1).toFinset ∧
                p.pairs ≤ cap := by
              intro p hp
              simp only [ps, List.mem_append, List.mem_singleton] at hp
              rcases hp with ((h1 | rfl) | h3) | h4
              · have hs1 := hsub_cs p h1
                refine ⟨fun x hx => ?_, hs1.2⟩
                have hx1 := hs1.1 hx
                rw [mem_toFinset_oneHole] at hx1
                rw [mem_toFinset_interval]
                have htlo : t.lo = (plugSpine cs v).lo := congrArg NCMTree.lo hteq
                have hthi : t.hi = (plugSpine cs v).hi := congrArg NCMTree.hi hteq
                rcases hx1 with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩ <;> omega
              · refine ⟨fun x hx => ?_, by simp [p_ab, StructPiece.pairs]; omega⟩
                dsimp only [p_ab, StructPiece.region] at hx
                rw [Region.toFinset_pair] at hx
                rw [mem_toFinset_interval]
                have htlo : t.lo = (plugSpine cs v).lo := congrArg NCMTree.lo hteq
                have hthi : t.hi = (plugSpine cs v).hi := congrArg NCMTree.hi hteq
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> omega
              · dsimp only [ps_l] at h3
                split_ifs at h3 with hlp
                · simp only [List.mem_singleton] at h3; subst h3
                  refine ⟨fun x hx => ?_, by simp [StructPiece.pairs, hl_le]⟩
                  dsimp only [StructPiece.region] at hx
                  rw [mem_toFinset_interval] at hx ⊢
                  have htlo : t.lo = (plugSpine cs v).lo := congrArg NCMTree.lo hteq
                  have hthi : t.hi = (plugSpine cs v).hi := congrArg NCMTree.hi hteq
                  omega
                · exact False.elim (List.not_mem_nil h3)
              · dsimp only [ps_r] at h4
                split_ifs at h4 with hrp
                · simp only [List.mem_singleton] at h4; subst h4
                  refine ⟨fun x hx => ?_, by simp [StructPiece.pairs, hr_le]⟩
                  dsimp only [StructPiece.region] at hx
                  rw [mem_toFinset_interval] at hx ⊢
                  have htlo : t.lo = (plugSpine cs v).lo := congrArg NCMTree.lo hteq
                  have hthi : t.hi = (plugSpine cs v).hi := congrArg NCMTree.hi hteq
                  omega
                · exact False.elim (List.not_mem_nil h4)
            have hdisj_all :
                (ps.map StructPiece.region).Pairwise
                  (fun R₁ R₂ => Disjoint R₁.toFinset R₂.toFinset) := by
              have hdisj_cs_v : ∀ p ∈ ps_cs, ∀ x ∈ p.region.toFinset,
                  x.val < a.val ∨ r.hi ≤ x.val := by
                intro p hp x hx
                have hx1 := (hsub_cs p hp).1 hx
                rw [mem_toFinset_oneHole] at hx1
                rcases hx1 with ⟨_, h2⟩ | ⟨h1, _⟩
                · exact Or.inl (by omega)
                · exact Or.inr (by omega)
              have hmem_l : ∀ p ∈ ps_l, ∀ x ∈ p.region.toFinset,
                  a.val + 1 ≤ x.val ∧ x.val < b.val := by
                intro p hp x hx
                dsimp only [ps_l] at hp
                split_ifs at hp with hlp
                · simp only [List.mem_singleton] at hp; subst hp
                  dsimp only [StructPiece.region] at hx
                  rw [mem_toFinset_interval] at hx; omega
                · exact False.elim (List.not_mem_nil hp)
              have hmem_r : ∀ p ∈ ps_r, ∀ x ∈ p.region.toFinset,
                  b.val + 1 ≤ x.val ∧ x.val < r.hi := by
                intro p hp x hx
                dsimp only [ps_r] at hp
                split_ifs at hp with hrp
                · simp only [List.mem_singleton] at hp; subst hp
                  dsimp only [StructPiece.region] at hx
                  rw [mem_toFinset_interval] at hx; omega
                · exact False.elim (List.not_mem_nil hp)
              have hpd_l : (ps_l.map StructPiece.region).Pairwise
                  (fun R₁ R₂ => Disjoint R₁.toFinset R₂.toFinset) := by
                dsimp only [ps_l]; split_ifs <;> simp
              have hpd_r : (ps_r.map StructPiece.region).Pairwise
                  (fun R₁ R₂ => Disjoint R₁.toFinset R₂.toFinset) := by
                dsimp only [ps_r]; split_ifs <;> simp
              simp only [ps, List.map_append, List.map_cons, List.map_nil, List.pairwise_append]
              refine ⟨⟨⟨hpd_cs, by simp, fun R₁ hR₁ R₂ hR₂ => ?_⟩, hpd_l,
                fun R₁ hR₁ R₂ hR₂ => ?_⟩, hpd_r, fun R₁ hR₁ R₂ hR₂ => ?_⟩
              · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hR₁
                simp only [List.mem_singleton] at hR₂; subst hR₂
                rw [Finset.disjoint_left]; intro x hx1 hx2
                have h1 := hdisj_cs_v p hp x hx1
                dsimp only [p_ab, StructPiece.region] at hx2
                rw [Region.toFinset_pair] at hx2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
                rcases hx2 with rfl | rfl <;> omega
              · obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hR₂
                rw [Finset.disjoint_left]; intro x hx1 hx2
                have h2 := hmem_l p₂ hp₂ x hx2
                rcases List.mem_append.mp hR₁ with h1a | h1b
                · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp h1a
                  have := hdisj_cs_v p₁ hp₁ x hx1; omega
                · simp only [List.mem_singleton] at h1b; subst h1b
                  dsimp only [p_ab, StructPiece.region] at hx1
                  rw [Region.toFinset_pair] at hx1
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
                  rcases hx1 with rfl | rfl <;> omega
              · obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hR₂
                rw [Finset.disjoint_left]; intro x hx1 hx2
                have h2 := hmem_r p₂ hp₂ x hx2
                rcases List.mem_append.mp hR₁ with h1ab | h1c
                · rcases List.mem_append.mp h1ab with h1a | h1b
                  · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp h1a
                    have := hdisj_cs_v p₁ hp₁ x hx1; omega
                  · simp only [List.mem_singleton] at h1b; subst h1b
                    dsimp only [p_ab, StructPiece.region] at hx1
                    rw [Region.toFinset_pair] at hx1
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
                    rcases hx1 with rfl | rfl <;> omega
                · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp h1c
                  have := hmem_l p₁ hp₁ x hx1; omega
            have hperm_all : (ps.flatMap StructPiece.edges).Perm t.edges := by
              have hl_ed : ps_l.flatMap StructPiece.edges = l.edges := by
                dsimp only [ps_l]
                split_ifs with hlp
                · simp [StructPiece.edges]
                · have hlen : l.edges.length = 0 := by rw [l.edges_length]; omega
                  rw [List.length_eq_zero_iff.mp hlen]; simp
              have hr_ed : ps_r.flatMap StructPiece.edges = r.edges := by
                dsimp only [ps_r]
                split_ifs with hrp
                · simp [StructPiece.edges]
                · have hlen : r.edges.length = 0 := by rw [r.edges_length]; omega
                  rw [List.length_eq_zero_iff.mp hlen]; simp
              have h1 : ps.flatMap StructPiece.edges =
                  ps_cs.flatMap StructPiece.edges ++ ((a, b) :: (l.edges ++ r.edges)) := by
                simp only [ps, List.flatMap_append, List.flatMap_cons,
                  p_ab, StructPiece.edges, hl_ed, hr_ed, List.append_assoc,
                  List.cons_append, List.nil_append]
              rw [h1, hteq]
              exact (hperm_cs.append_right v.edges).trans (plugSpine_edges_perm cs v).symm
            have hps_len : ps.length ≤ ps_cs.length + 3 := by
              have hll : ps_l.length ≤ 1 := by dsimp only [ps_l]; split_ifs <;> simp
              have hrl : ps_r.length ≤ 1 := by dsimp only [ps_r]; split_ifs <;> simp
              simp only [ps, List.length_append, List.length_singleton]; omega
            refine ⟨ps, hdisj_all, hsub_t, hperm_all,
              fun h => absurd h h0, fun _ h2 => absurd h2 hle, fun _ => ?_⟩
            by_cases hcs0 : spinePairs cs = 0
            · have h0' := hlen0_cs hcs0
              exact (Nat.mul_le_mul_right _ (by omega : ps.length + 4 ≤ 7)).trans (by omega)
            · by_cases hcsle : spinePairs cs ≤ cap
              · have h1' := hlen1_cs (by omega) hcsle
                exact (Nat.mul_le_mul_right _ (by omega : ps.length + 4 ≤ 8)).trans (by omega)
              · have hbig := hlenbig_cs (Nat.lt_of_not_ge hcsle)
                calc (ps.length + 4) * (cap + 1)
                    ≤ (ps_cs.length + 7) * (cap + 1) := Nat.mul_le_mul_right _ (by omega)
                  _ = (ps_cs.length + 1) * (cap + 1) + 6 * (cap + 1) := by ring
                  _ ≤ 8 * spinePairs cs + 6 * (cap + 1) := Nat.add_le_add_right hbig _
                  _ ≤ 8 * spinePairs cs + 8 * v.pairs := by
                      have : cap + 1 ≤ v.pairs := hv_gt; omega
                  _ = 8 * s := by rw [hs_eq]; ring
      · intro cs hole hv hs
        let outer := plugSpine cs hole
        have hoh := outer.lo_le_hi hv
        have hvh := plugSpine_valid_hole cs hole hv
        have hhh := hole.lo_le_hi hvh.1
        let reg := Region.oneHole outer.lo hole.lo hole.hi outer.hi
          (hoh.1.trans hoh.2.1) (hhh.1.trans hhh.2.1) hhh.2.1 hoh.2.1
        by_cases h0 : s = 0
        · refine ⟨[], by simp, fun _ h => False.elim (List.not_mem_nil h), ?_,
            fun _ => rfl, fun h1 _ => by omega, fun hgt => by omega⟩
          have hlen : (spineEdges cs).length = 0 := by rw [spineEdges_length, hs, h0]
          rw [List.length_eq_zero_iff.mp hlen]; simp
        · by_cases hle : s ≤ cap
          · let p0 := StructPiece.spine cs hole hv (by omega)
            refine ⟨[p0], by simp, ?_, by simp [p0, StructPiece.edges],
              fun h => absurd h h0, fun _ _ => rfl, fun hgt => by omega⟩
            intro p hp
            simp only [List.mem_singleton] at hp; subst hp
            exact ⟨Finset.Subset.refl _, by simp [p0, StructPiece.pairs, hs, hle]⟩
          · have hgt : cap < spinePairs cs := by omega
            obtain ⟨pre, st, suf, hcseq, hpre_le, hcut_gt⟩ := exists_spine_cut cap cs hgt
            have hv_split : (plugSpine pre (plugSpine (st :: suf) hole)).Valid := by
              rw [← plugSpine_append, ← hcseq]; exact hv
            let midHole := plugSpine (st :: suf) hole
            have hvh_mid := plugSpine_valid_hole pre midHole hv_split
            let ps_pre : List (StructPiece m) :=
              if hpp : 1 ≤ spinePairs pre then
                [StructPiece.spine pre midHole hv_split hpp]
              else []
            have hs_split : s = spinePairs pre + st.pairs + spinePairs suf := by
              rw [← hs, hcseq]
              simp only [spinePairs, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
              omega
            cases st with
            | goLeft a b sib =>
                have hv_st : (NCMTree.node a b (plugSpine suf hole) sib).Valid := hvh_mid.1
                obtain ⟨hab, hvsuf, hvsib, hllo, hlhi, hrlo⟩ := hv_st
                have hsuf_lt : spinePairs suf < s := by
                  simp only [CtxStep.pairs] at hcut_gt hs_split; omega
                have hsib_lt : sib.pairs < s := by
                  simp only [CtxStep.pairs] at hs_split; omega
                obtain ⟨ps_suf, hpd_suf, hsub_suf, hperm_suf, hlen0_suf, hlen1_suf, hlenbig_suf⟩ :=
                  (ih (spinePairs suf) hsuf_lt).2 suf hole hvsuf rfl
                obtain ⟨ps_sib, hpd_sib, hsub_sib, hperm_sib, hlen0_sib, hlen1_sib, hlenbig_sib⟩ :=
                  (ih sib.pairs hsib_lt).1 sib hvsib rfl
                let p_ab := StructPiece.pair a b hab
                let ps := ps_pre ++ [p_ab] ++ ps_sib ++ ps_suf
                have hsuf_hole := plugSpine_valid_hole suf hole hvsuf
                have hsuf_oh := (plugSpine suf hole).lo_le_hi hvsuf
                have hsib_oh := sib.lo_le_hi hvsib
                have hmid_lo : midHole.lo = a.val := rfl
                have hmid_hi : midHole.hi = sib.hi := rfl
                have houter_eq : outer = plugSpine pre midHole := by
                  dsimp only [outer, midHole]; rw [← plugSpine_append, ← hcseq]
                have hmem_pre : ∀ p ∈ ps_pre, ∀ x ∈ p.region.toFinset,
                    (outer.lo ≤ x.val ∧ x.val < a.val) ∨ (sib.hi ≤ x.val ∧ x.val < outer.hi) := by
                  intro p hp x hx
                  dsimp only [ps_pre] at hp
                  split_ifs at hp with hpp
                  · simp only [List.mem_singleton] at hp; subst hp
                    dsimp only [StructPiece.region] at hx
                    rw [mem_toFinset_oneHole] at hx
                    rw [houter_eq]; exact hx
                  · exact False.elim (List.not_mem_nil hp)
                have hmem_sib : ∀ p ∈ ps_sib, ∀ x ∈ p.region.toFinset,
                    b.val + 1 ≤ x.val ∧ x.val < sib.hi := by
                  intro p hp x hx
                  have h1 := (hsub_sib p hp).1 hx
                  rw [mem_toFinset_interval] at h1; omega
                have hmem_suf : ∀ p ∈ ps_suf, ∀ x ∈ p.region.toFinset,
                    (a.val + 1 ≤ x.val ∧ x.val < hole.lo) ∨ (hole.hi ≤ x.val ∧ x.val < b.val) := by
                  intro p hp x hx
                  have h1 := (hsub_suf p hp).1 hx
                  rw [mem_toFinset_oneHole] at h1; omega
                have hsub_all : ∀ p ∈ ps, p.region.toFinset ⊆ reg.toFinset ∧ p.pairs ≤ cap := by
                  intro p hp
                  simp only [ps, List.mem_append, List.mem_singleton] at hp
                  rcases hp with ((h1 | rfl) | h3) | h4
                  · refine ⟨fun x hx => ?_, ?_⟩
                    · rw [mem_toFinset_oneHole]
                      have hmp := hmem_pre p h1 x hx
                      rcases hmp with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
                      · exact Or.inl ⟨ha1, by omega⟩
                      · exact Or.inr ⟨by omega, hb2⟩
                    · dsimp only [ps_pre] at h1
                      split_ifs at h1 with hpp
                      · simp only [List.mem_singleton] at h1; subst h1
                        simp [StructPiece.pairs, hpre_le]
                      · exact False.elim (List.not_mem_nil h1)
                  · refine ⟨fun x hx => ?_, by simp [p_ab, StructPiece.pairs]; omega⟩
                    dsimp only [p_ab, StructPiece.region] at hx
                    rw [Region.toFinset_pair] at hx
                    rw [mem_toFinset_oneHole]
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    have hlo_o : outer.lo ≤ a.val := by rw [houter_eq]; exact hvh_mid.2.1
                    have hhi_o : sib.hi ≤ outer.hi := by rw [houter_eq]; exact hvh_mid.2.2
                    rcases hx with rfl | rfl
                    · exact Or.inl ⟨hlo_o, by omega⟩
                    · exact Or.inr ⟨by omega, by omega⟩
                  · refine ⟨fun x hx => ?_, (hsub_sib p h3).2⟩
                    rw [mem_toFinset_oneHole]
                    have hms := hmem_sib p h3 x hx
                    have hhi_o : sib.hi ≤ outer.hi := by rw [houter_eq]; exact hvh_mid.2.2
                    exact Or.inr ⟨by omega, by omega⟩
                  · refine ⟨fun x hx => ?_, (hsub_suf p h4).2⟩
                    rw [mem_toFinset_oneHole]
                    have hms := hmem_suf p h4 x hx
                    have hlo_o : outer.lo ≤ a.val := by rw [houter_eq]; exact hvh_mid.2.1
                    have hhi_o : sib.hi ≤ outer.hi := by rw [houter_eq]; exact hvh_mid.2.2
                    rcases hms with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
                    · exact Or.inl ⟨by omega, ha2⟩
                    · exact Or.inr ⟨hb1, by omega⟩
                have hdisj_all :
                    (ps.map StructPiece.region).Pairwise
                      (fun R₁ R₂ => Disjoint R₁.toFinset R₂.toFinset) := by
                  have hpd_pre : (ps_pre.map StructPiece.region).Pairwise
                      (fun R₁ R₂ => Disjoint R₁.toFinset R₂.toFinset) := by
                    dsimp only [ps_pre]; split_ifs <;> simp
                  simp only [ps, List.map_append, List.map_cons, List.map_nil, List.pairwise_append]
                  refine ⟨⟨⟨hpd_pre, by simp, fun R₁ hR₁ R₂ hR₂ => ?_⟩, hpd_sib,
                    fun R₁ hR₁ R₂ hR₂ => ?_⟩, hpd_suf, fun R₁ hR₁ R₂ hR₂ => ?_⟩
                  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hR₁
                    simp only [List.mem_singleton] at hR₂; subst hR₂
                    rw [Finset.disjoint_left]; intro x hx1 hx2
                    have h1 := hmem_pre p hp x hx1
                    dsimp only [p_ab, StructPiece.region] at hx2
                    rw [Region.toFinset_pair] at hx2
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
                    rcases hx2 with rfl | rfl <;> omega
                  · obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hR₂
                    rw [Finset.disjoint_left]; intro x hx1 hx2
                    have h2 := hmem_sib p₂ hp₂ x hx2
                    rcases List.mem_append.mp hR₁ with h1a | h1b
                    · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp h1a
                      have := hmem_pre p₁ hp₁ x hx1; omega
                    · simp only [List.mem_singleton] at h1b; subst h1b
                      dsimp only [p_ab, StructPiece.region] at hx1
                      rw [Region.toFinset_pair] at hx1
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
                      rcases hx1 with rfl | rfl <;> omega
                  · obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hR₂
                    rw [Finset.disjoint_left]; intro x hx1 hx2
                    have h2 := hmem_suf p₂ hp₂ x hx2
                    rcases List.mem_append.mp hR₁ with h1ab | h1c
                    · rcases List.mem_append.mp h1ab with h1a | h1b
                      · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp h1a
                        have := hmem_pre p₁ hp₁ x hx1; omega
                      · simp only [List.mem_singleton] at h1b; subst h1b
                        dsimp only [p_ab, StructPiece.region] at hx1
                        rw [Region.toFinset_pair] at hx1
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
                        rcases hx1 with rfl | rfl <;> omega
                    · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp h1c
                      have := hmem_sib p₁ hp₁ x hx1; omega
                have hperm_all : (ps.flatMap StructPiece.edges).Perm (spineEdges cs) := by
                  have hpre_ed : ps_pre.flatMap StructPiece.edges = spineEdges pre := by
                    dsimp only [ps_pre]
                    split_ifs with hpp
                    · simp [StructPiece.edges]
                    · have hlen : (spineEdges pre).length = 0 := by rw [spineEdges_length]; omega
                      rw [List.length_eq_zero_iff.mp hlen]; simp
                  rw [hcseq]
                  simp only [ps, spineEdges, List.flatMap_append, List.flatMap_cons,
                    p_ab, StructPiece.edges, CtxStep.edges,
                    hpre_ed, List.cons_append, List.nil_append, List.append_assoc]
                  exact (List.Perm.cons (a, b) (hperm_sib.append hperm_suf)).append_left _
                have hpre_len : ps_pre.length ≤ 1 := by dsimp only [ps_pre]; split_ifs <;> simp
                have hps_len : ps.length = ps_pre.length + 1 + ps_sib.length + ps_suf.length := by
                  simp only [ps, List.length_append, List.length_singleton]
                refine ⟨ps, hdisj_all, hsub_all, hperm_all,
                  fun h => absurd h h0, fun _ h2 => absurd h2 hle, fun _ => ?_⟩
                simp only [CtxStep.pairs] at hcut_gt hs_split
                by_cases hsib_le : sib.pairs ≤ cap
                · have hsib_1 : ps_sib.length ≤ 1 := by
                    by_cases h0s : sib.pairs = 0
                    · rw [hlen0_sib h0s]; omega
                    · rw [hlen1_sib (by omega) hsib_le]
                  by_cases hsuf0 : spinePairs suf = 0
                  · rw [hlen0_suf hsuf0] at hps_len
                    exact (Nat.mul_le_mul_right _ (by omega : ps.length + 1 ≤ 4)).trans (by omega)
                  · by_cases hsufle : spinePairs suf ≤ cap
                    · rw [hlen1_suf (by omega) hsufle] at hps_len
                      exact (Nat.mul_le_mul_right _ (by omega : ps.length + 1 ≤ 5)).trans (by omega)
                    · have hbig_suf := hlenbig_suf (Nat.lt_of_not_ge hsufle)
                      calc (ps.length + 1) * (cap + 1)
                          ≤ (ps_suf.length + 4) * (cap + 1) := Nat.mul_le_mul_right _ (by omega)
                        _ = (ps_suf.length + 1) * (cap + 1) + 3 * (cap + 1) := by ring
                        _ ≤ 8 * spinePairs suf + 3 * (cap + 1) := Nat.add_le_add_right hbig_suf _
                        _ ≤ 8 * spinePairs suf + 8 * (spinePairs pre + (1 + sib.pairs)) := by omega
                        _ = 8 * s := by rw [hs_split]; ring
                · have hbig_sib := hlenbig_sib (Nat.lt_of_not_ge hsib_le)
                  by_cases hsuf0 : spinePairs suf = 0
                  · rw [hlen0_suf hsuf0] at hps_len
                    calc (ps.length + 1) * (cap + 1)
                        ≤ (ps_sib.length + 4) * (cap + 1) := Nat.mul_le_mul_right _ (by omega)
                      _ ≤ 8 * sib.pairs := hbig_sib
                      _ ≤ 8 * s := by omega
                  · by_cases hsufle : spinePairs suf ≤ cap
                    · rw [hlen1_suf (by omega) hsufle] at hps_len
                      calc (ps.length + 1) * (cap + 1)
                          ≤ (ps_sib.length + 4) * (cap + 1) := Nat.mul_le_mul_right _ (by omega)
                        _ ≤ 8 * sib.pairs := hbig_sib
                        _ ≤ 8 * s := by omega
                    · have hbig_suf := hlenbig_suf (Nat.lt_of_not_ge hsufle)
                      calc (ps.length + 1) * (cap + 1)
                          ≤ (ps_sib.length + 4 + (ps_suf.length + 1)) * (cap + 1) :=
                            Nat.mul_le_mul_right _ (by omega)
                        _ = (ps_sib.length + 4) * (cap + 1) + (ps_suf.length + 1) * (cap + 1) := by
                            ring
                        _ ≤ 8 * sib.pairs + 8 * spinePairs suf :=
                            Nat.add_le_add hbig_sib hbig_suf
                        _ ≤ 8 * s := by omega
            | goRight a b sib =>
                have hv_st : (NCMTree.node a b sib (plugSpine suf hole)).Valid := hvh_mid.1
                obtain ⟨hab, hvsib, hvsuf, hllo, hlhi, hrlo⟩ := hv_st
                have hsuf_lt : spinePairs suf < s := by
                  simp only [CtxStep.pairs] at hcut_gt hs_split; omega
                have hsib_lt : sib.pairs < s := by
                  simp only [CtxStep.pairs] at hs_split; omega
                obtain ⟨ps_suf, hpd_suf, hsub_suf, hperm_suf, hlen0_suf, hlen1_suf, hlenbig_suf⟩ :=
                  (ih (spinePairs suf) hsuf_lt).2 suf hole hvsuf rfl
                obtain ⟨ps_sib, hpd_sib, hsub_sib, hperm_sib, hlen0_sib, hlen1_sib, hlenbig_sib⟩ :=
                  (ih sib.pairs hsib_lt).1 sib hvsib rfl
                let p_ab := StructPiece.pair a b hab
                let ps := ps_pre ++ [p_ab] ++ ps_sib ++ ps_suf
                have hsuf_hole := plugSpine_valid_hole suf hole hvsuf
                have hsuf_oh := (plugSpine suf hole).lo_le_hi hvsuf
                have hsib_oh := sib.lo_le_hi hvsib
                have hmid_lo : midHole.lo = a.val := rfl
                have hmid_hi : midHole.hi = (plugSpine suf hole).hi := rfl
                have houter_eq : outer = plugSpine pre midHole := by
                  dsimp only [outer, midHole]; rw [← plugSpine_append, ← hcseq]
                have hmem_pre : ∀ p ∈ ps_pre, ∀ x ∈ p.region.toFinset,
                    (outer.lo ≤ x.val ∧ x.val < a.val) ∨
                      ((plugSpine suf hole).hi ≤ x.val ∧ x.val < outer.hi) := by
                  intro p hp x hx
                  dsimp only [ps_pre] at hp
                  split_ifs at hp with hpp
                  · simp only [List.mem_singleton] at hp; subst hp
                    dsimp only [StructPiece.region] at hx
                    rw [mem_toFinset_oneHole] at hx
                    rw [houter_eq]; exact hx
                  · exact False.elim (List.not_mem_nil hp)
                have hmem_sib : ∀ p ∈ ps_sib, ∀ x ∈ p.region.toFinset,
                    a.val + 1 ≤ x.val ∧ x.val < b.val := by
                  intro p hp x hx
                  have h1 := (hsub_sib p hp).1 hx
                  rw [mem_toFinset_interval] at h1; omega
                have hmem_suf : ∀ p ∈ ps_suf, ∀ x ∈ p.region.toFinset,
                    (b.val + 1 ≤ x.val ∧ x.val < hole.lo) ∨
                      (hole.hi ≤ x.val ∧ x.val < (plugSpine suf hole).hi) := by
                  intro p hp x hx
                  have h1 := (hsub_suf p hp).1 hx
                  rw [mem_toFinset_oneHole] at h1; omega
                have hsub_all : ∀ p ∈ ps, p.region.toFinset ⊆ reg.toFinset ∧ p.pairs ≤ cap := by
                  intro p hp
                  simp only [ps, List.mem_append, List.mem_singleton] at hp
                  rcases hp with ((h1 | rfl) | h3) | h4
                  · refine ⟨fun x hx => ?_, ?_⟩
                    · rw [mem_toFinset_oneHole]
                      have hmp := hmem_pre p h1 x hx
                      rcases hmp with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
                      · exact Or.inl ⟨ha1, by omega⟩
                      · exact Or.inr ⟨by omega, hb2⟩
                    · dsimp only [ps_pre] at h1
                      split_ifs at h1 with hpp
                      · simp only [List.mem_singleton] at h1; subst h1
                        simp [StructPiece.pairs, hpre_le]
                      · exact False.elim (List.not_mem_nil h1)
                  · refine ⟨fun x hx => ?_, by simp [p_ab, StructPiece.pairs]; omega⟩
                    dsimp only [p_ab, StructPiece.region] at hx
                    rw [Region.toFinset_pair] at hx
                    rw [mem_toFinset_oneHole]
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    have hlo_o : outer.lo ≤ a.val := by rw [houter_eq]; exact hvh_mid.2.1
                    rcases hx with rfl | rfl
                    · exact Or.inl ⟨hlo_o, by omega⟩
                    · exact Or.inl ⟨by omega, by omega⟩
                  · refine ⟨fun x hx => ?_, (hsub_sib p h3).2⟩
                    rw [mem_toFinset_oneHole]
                    have hms := hmem_sib p h3 x hx
                    have hlo_o : outer.lo ≤ a.val := by rw [houter_eq]; exact hvh_mid.2.1
                    exact Or.inl ⟨by omega, by omega⟩
                  · refine ⟨fun x hx => ?_, (hsub_suf p h4).2⟩
                    rw [mem_toFinset_oneHole]
                    have hms := hmem_suf p h4 x hx
                    have hlo_o : outer.lo ≤ a.val := by rw [houter_eq]; exact hvh_mid.2.1
                    have hhi_o : (plugSpine suf hole).hi ≤ outer.hi := by
                      rw [houter_eq]; exact hvh_mid.2.2
                    rcases hms with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩
                    · exact Or.inl ⟨by omega, ha2⟩
                    · exact Or.inr ⟨hb1, by omega⟩
                have hdisj_all :
                    (ps.map StructPiece.region).Pairwise
                      (fun R₁ R₂ => Disjoint R₁.toFinset R₂.toFinset) := by
                  have hpd_pre : (ps_pre.map StructPiece.region).Pairwise
                      (fun R₁ R₂ => Disjoint R₁.toFinset R₂.toFinset) := by
                    dsimp only [ps_pre]; split_ifs <;> simp
                  simp only [ps, List.map_append, List.map_cons, List.map_nil, List.pairwise_append]
                  refine ⟨⟨⟨hpd_pre, by simp, fun R₁ hR₁ R₂ hR₂ => ?_⟩, hpd_sib,
                    fun R₁ hR₁ R₂ hR₂ => ?_⟩, hpd_suf, fun R₁ hR₁ R₂ hR₂ => ?_⟩
                  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hR₁
                    simp only [List.mem_singleton] at hR₂; subst hR₂
                    rw [Finset.disjoint_left]; intro x hx1 hx2
                    have h1 := hmem_pre p hp x hx1
                    dsimp only [p_ab, StructPiece.region] at hx2
                    rw [Region.toFinset_pair] at hx2
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
                    rcases hx2 with rfl | rfl <;> omega
                  · obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hR₂
                    rw [Finset.disjoint_left]; intro x hx1 hx2
                    have h2 := hmem_sib p₂ hp₂ x hx2
                    rcases List.mem_append.mp hR₁ with h1a | h1b
                    · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp h1a
                      have := hmem_pre p₁ hp₁ x hx1; omega
                    · simp only [List.mem_singleton] at h1b; subst h1b
                      dsimp only [p_ab, StructPiece.region] at hx1
                      rw [Region.toFinset_pair] at hx1
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
                      rcases hx1 with rfl | rfl <;> omega
                  · obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.mp hR₂
                    rw [Finset.disjoint_left]; intro x hx1 hx2
                    have h2 := hmem_suf p₂ hp₂ x hx2
                    rcases List.mem_append.mp hR₁ with h1ab | h1c
                    · rcases List.mem_append.mp h1ab with h1a | h1b
                      · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp h1a
                        have := hmem_pre p₁ hp₁ x hx1; omega
                      · simp only [List.mem_singleton] at h1b; subst h1b
                        dsimp only [p_ab, StructPiece.region] at hx1
                        rw [Region.toFinset_pair] at hx1
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
                        rcases hx1 with rfl | rfl <;> omega
                    · obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp h1c
                      have := hmem_sib p₁ hp₁ x hx1; omega
                have hperm_all : (ps.flatMap StructPiece.edges).Perm (spineEdges cs) := by
                  have hpre_ed : ps_pre.flatMap StructPiece.edges = spineEdges pre := by
                    dsimp only [ps_pre]
                    split_ifs with hpp
                    · simp [StructPiece.edges]
                    · have hlen : (spineEdges pre).length = 0 := by rw [spineEdges_length]; omega
                      rw [List.length_eq_zero_iff.mp hlen]; simp
                  rw [hcseq]
                  simp only [ps, spineEdges, List.flatMap_append, List.flatMap_cons,
                    p_ab, StructPiece.edges, CtxStep.edges,
                    hpre_ed, List.cons_append, List.nil_append, List.append_assoc]
                  exact (List.Perm.cons (a, b) (hperm_sib.append hperm_suf)).append_left _
                have hpre_len : ps_pre.length ≤ 1 := by dsimp only [ps_pre]; split_ifs <;> simp
                have hps_len : ps.length = ps_pre.length + 1 + ps_sib.length + ps_suf.length := by
                  simp only [ps, List.length_append, List.length_singleton]
                refine ⟨ps, hdisj_all, hsub_all, hperm_all,
                  fun h => absurd h h0, fun _ h2 => absurd h2 hle, fun _ => ?_⟩
                simp only [CtxStep.pairs] at hcut_gt hs_split
                by_cases hsib_le : sib.pairs ≤ cap
                · have hsib_1 : ps_sib.length ≤ 1 := by
                    by_cases h0s : sib.pairs = 0
                    · rw [hlen0_sib h0s]; omega
                    · rw [hlen1_sib (by omega) hsib_le]
                  by_cases hsuf0 : spinePairs suf = 0
                  · rw [hlen0_suf hsuf0] at hps_len
                    exact (Nat.mul_le_mul_right _ (by omega : ps.length + 1 ≤ 4)).trans (by omega)
                  · by_cases hsufle : spinePairs suf ≤ cap
                    · rw [hlen1_suf (by omega) hsufle] at hps_len
                      exact (Nat.mul_le_mul_right _ (by omega : ps.length + 1 ≤ 5)).trans (by omega)
                    · have hbig_suf := hlenbig_suf (Nat.lt_of_not_ge hsufle)
                      calc (ps.length + 1) * (cap + 1)
                          ≤ (ps_suf.length + 4) * (cap + 1) := Nat.mul_le_mul_right _ (by omega)
                        _ = (ps_suf.length + 1) * (cap + 1) + 3 * (cap + 1) := by ring
                        _ ≤ 8 * spinePairs suf + 3 * (cap + 1) := Nat.add_le_add_right hbig_suf _
                        _ ≤ 8 * spinePairs suf + 8 * (spinePairs pre + (1 + sib.pairs)) := by omega
                        _ = 8 * s := by rw [hs_split]; ring
                · have hbig_sib := hlenbig_sib (Nat.lt_of_not_ge hsib_le)
                  by_cases hsuf0 : spinePairs suf = 0
                  · rw [hlen0_suf hsuf0] at hps_len
                    calc (ps.length + 1) * (cap + 1)
                        ≤ (ps_sib.length + 4) * (cap + 1) := Nat.mul_le_mul_right _ (by omega)
                      _ ≤ 8 * sib.pairs := hbig_sib
                      _ ≤ 8 * s := by omega
                  · by_cases hsufle : spinePairs suf ≤ cap
                    · rw [hlen1_suf (by omega) hsufle] at hps_len
                      calc (ps.length + 1) * (cap + 1)
                          ≤ (ps_sib.length + 4) * (cap + 1) := Nat.mul_le_mul_right _ (by omega)
                        _ ≤ 8 * sib.pairs := hbig_sib
                        _ ≤ 8 * s := by omega
                    · have hbig_suf := hlenbig_suf (Nat.lt_of_not_ge hsufle)
                      calc (ps.length + 1) * (cap + 1)
                          ≤ (ps_sib.length + 4 + (ps_suf.length + 1)) * (cap + 1) :=
                            Nat.mul_le_mul_right _ (by omega)
                        _ = (ps_sib.length + 4) * (cap + 1) + (ps_suf.length + 1) * (cap + 1) := by
                            ring
                        _ ≤ 8 * sib.pairs + 8 * spinePairs suf :=
                            Nat.add_le_add hbig_sib hbig_suf
                        _ ≤ 8 * s := by omega

/-- **Binary-Tree Cluster Partition Lemma (`structPiece_cluster_split`):**
Every nonempty `StructPiece m` of at most `B * cap` pairs (`1 ≤ B`, `1 ≤ cap`) splits into a list
`ps` of at most `8 * B` pairwise disjoint nonempty `StructPiece m` sub-pieces contained in
`p.region.toFinset`, each having at most `cap` pairs, whose combined edges are a permutation of
`p.edges`. -/
theorem structPiece_cluster_split {m B cap : Nat} (hB : 1 ≤ B) (hcap : 1 ≤ cap)
    (p : StructPiece m) (hsz : p.pairs ≤ B * cap) :
    ∃ ps : List (StructPiece m),
      ps.length ≤ 8 * B ∧
      (ps.map StructPiece.region).Pairwise (fun R₁ R₂ => Disjoint R₁.toFinset R₂.toFinset) ∧
      (∀ q ∈ ps, q.region.toFinset ⊆ p.region.toFinset ∧ q.pairs ≤ cap) ∧
      (ps.flatMap StructPiece.edges).Perm p.edges := by
  cases p with
  | tree t hv hpos =>
      obtain ⟨ps, hpd, hsub, hperm, _, h1, hbig⟩ := (cluster_decomp_both cap hcap t.pairs).1 t hv rfl
      refine ⟨ps, ?_, hpd, hsub, hperm⟩
      by_cases hle : t.pairs ≤ cap
      · rw [h1 hpos hle]; omega
      · have hb := hbig (Nat.lt_of_not_ge hle)
        have hmul : ps.length * (cap + 1) ≤ 8 * B * (cap + 1) := by
          have h1' : 8 * t.pairs ≤ 8 * (B * cap) := Nat.mul_le_mul_left 8 hsz
          have h2' : 8 * (B * cap) ≤ 8 * B * (cap + 1) := by
            have : 8 * B * (cap + 1) = 8 * (B * cap) + 8 * B := by ring
            omega
          have h3' : ps.length * (cap + 1) ≤ (ps.length + 4) * (cap + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
  | spine cs hole hv hpos =>
      obtain ⟨ps, hpd, hsub, hperm, _, h1, hbig⟩ :=
        (cluster_decomp_both cap hcap (spinePairs cs)).2 cs hole hv rfl
      refine ⟨ps, ?_, hpd, hsub, hperm⟩
      by_cases hle : spinePairs cs ≤ cap
      · rw [h1 hpos hle]; omega
      · have hb := hbig (Nat.lt_of_not_ge hle)
        have hmul : ps.length * (cap + 1) ≤ 8 * B * (cap + 1) := by
          have h1' : 8 * spinePairs cs ≤ 8 * (B * cap) := Nat.mul_le_mul_left 8 hsz
          have h2' : 8 * (B * cap) ≤ 8 * B * (cap + 1) := by
            have : 8 * B * (cap + 1) = 8 * (B * cap) + 8 * B := by ring
            omega
          have h3' : ps.length * (cap + 1) ≤ (ps.length + 1) * (cap + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
  | pair a b hab =>
      refine ⟨[.pair a b hab], by simp; omega, by simp, fun q hq => ?_, by simp [StructPiece.edges]⟩
      simp only [List.mem_singleton] at hq; subst hq
      exact ⟨Finset.Subset.refl _, hcap⟩

/-! ## Section 3: Explicit Depth-`(d + 2)` Full-Rank Hierarchy Polynomial & Circuit -/

/-- Level-0 pairing code: up to `B` optional primary index pairs in `Fin (2 * m)`. -/
abbrev BasePairing (m B : Nat) : Type :=
  Fin B → Option (Fin (2 * m) × Fin (2 * m))

/-- Active pair list extracted from a `BasePairing m B`. -/
def pairsOf {m B : Nat} (P : BasePairing m B) : List (Fin (2 * m) × Fin (2 * m)) :=
  (List.finRange B).filterMap P

/-- Validity predicate for a level-0 pairing `P` inside a nonempty region `R`: pairs are
pairwise vertex-disjoint and each pair has distinct endpoints inside `R.toFinset`. -/
def ValidBasePairing {m B : Nat} (R : Region m) (P : BasePairing m B) : Prop :=
  R.toFinset.Nonempty ∧
  (pairsOf P).Pairwise (fun p q => Disjoint ({p.1, p.2} : Finset (Fin (2 * m))) {q.1, q.2}) ∧
  ∀ p ∈ pairsOf P, p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset (Fin (2 * m))) ⊆ R.toFinset

/-- Internal-level split code: up to `8 * B` optional sub-regions in `Region m`. -/
abbrev LevelSplit (m B : Nat) : Type :=
  Fin (8 * B) → Option (Region m)

/-- Active child-region list extracted from a `LevelSplit m B`. -/
def childrenOf {m B : Nat} (π : LevelSplit m B) : List (Region m) :=
  (List.finRange (8 * B)).filterMap π

/-- Validity predicate for an internal-level split `π` of a nonempty region `R`: child regions
are pairwise disjoint, nonempty, and contained in `R.toFinset`. -/
def ValidLevelSplit {m B : Nat} (R : Region m) (π : LevelSplit m B) : Prop :=
  R.toFinset.Nonempty ∧
  (childrenOf π).Pairwise (fun R₁ R₂ => Disjoint R₁.toFinset R₂.toFinset) ∧
  ∀ R' ∈ childrenOf π, R'.toFinset.Nonempty ∧ R'.toFinset ⊆ R.toFinset

/-- Variable index type of the Raz–Yehudayoff depth-`(d + 2)` hierarchy polynomial at branching
parameter `B` (`m = B ^ (d + 2)`): `2 * m` primary variables, level-0 pairing selectors, and
level-`1 … d + 1` region-split selectors. -/
abbrev HierVar (d B : Nat) : Type :=
  Fin (2 * B ^ (d + 2)) ⊕
  (Region (B ^ (d + 2)) × BasePairing (B ^ (d + 2)) B) ⊕
  (Fin (d + 1) × Region (B ^ (d + 2)) × LevelSplit (B ^ (d + 2)) B)

/-- Total number of variables of `ryHierarchyPoly F d B`. -/
noncomputable def ryHierVars (d B : Nat) : Nat :=
  Fintype.card (HierVar d B)

/-- Canonical equivalence between `HierVar d B` and `Fin (ryHierVars d B)`. -/
noncomputable def hierVarEquiv (d B : Nat) : HierVar d B ≃ Fin (ryHierVars d B) :=
  Fintype.equivFin (HierVar d B)

/-- Primary-variable embedding `Fin (2 * B ^ (d + 2)) → Fin (ryHierVars d B)`. -/
noncomputable def hierXEmb (d B : Nat) (i : Fin (2 * B ^ (d + 2))) : Fin (ryHierVars d B) :=
  hierVarEquiv d B (Sum.inl i)

/-- Partial inverse of `hierXEmb d B`, returning `some i` on primary variables and `none` on
selector variables. -/
noncomputable def hierXInv (d B : Nat) (v : Fin (ryHierVars d B)) :
    Option (Fin (2 * B ^ (d + 2))) :=
  match (hierVarEquiv d B).symm v with
  | Sum.inl i => some i
  | Sum.inr _ => none

/-- Left-inverse property `hierXInv d B (hierXEmb d B i) = some i`. -/
theorem hierXInv_hierXEmb (d B : Nat) (i : Fin (2 * B ^ (d + 2))) :
    hierXInv d B (hierXEmb d B i) = some i := by
  simp [hierXInv, hierXEmb]

/-- Right-inverse property `hierXInv d B v = some i → hierXEmb d B i = v`. -/
theorem hierXEmb_of_hierXInv_some (d B : Nat) (v : Fin (ryHierVars d B))
    (i : Fin (2 * B ^ (d + 2))) (h : hierXInv d B v = some i) :
    hierXEmb d B i = v := by
  unfold hierXInv at h
  cases hv : (hierVarEquiv d B).symm v with
  | inl j =>
      rw [hv] at h
      have hij : j = i := Option.some.inj h
      subst hij
      unfold hierXEmb
      rw [← hv, Equiv.apply_symm_apply]
  | inr _ =>
      rw [hv] at h; cases h

/-- **Explicit Variable-Count Upper Bound (`ryHierVars_le`):**
For every `d : Nat` and `B ≥ 2`, `ryHierVars d B ≤ (2 * B) ^ ((d + 2) * (32 * B + 5))`. -/
theorem ryHierVars_le (d B : Nat) (hB : 2 ≤ B) :
    ryHierVars d B ≤ (2 * B) ^ ((d + 2) * (32 * B + 5)) := by
  let m := B ^ (d + 2)
  have hm1 : 1 ≤ m := Nat.one_le_pow (d + 2) B (by omega)
  have hd_le_m : d + 2 ≤ m := by
    have h2 : d + 2 ≤ 2 ^ (d + 2) := by
      have : ∀ k : Nat, k ≤ 2 ^ k := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
            rw [Nat.pow_succ]; omega
      exact this (d + 2)
    exact h2.trans (Nat.pow_le_pow_left hB (d + 2))
  have hcard : ryHierVars d B =
      2 * m + (2 * m + 1) ^ 4 * (4 * m * m + 1) ^ B +
        (d + 1) * (2 * m + 1) ^ 4 * ((2 * m + 1) ^ 4 + 1) ^ (8 * B) := by
    unfold ryHierVars
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
      Fintype.card_option, Finset.prod_const, Finset.card_univ]
    have h1 : (2 * m + 1) * ((2 * m + 1) * ((2 * m + 1) * (2 * m + 1))) = (2 * m + 1) ^ 4 := by
      ring
    have h2 : 2 * m * (2 * m) + 1 = 4 * m * m + 1 := by ring
    rw [h1, h2]
    ring
  have hbase_le : (2 * m + 1) ^ 4 + 1 ≤ (4 * m) ^ 4 := by
    have h1 : 2 * m + 1 ≤ 3 * m := by omega
    have h2 : (2 * m + 1) ^ 4 ≤ (3 * m) ^ 4 := Nat.pow_le_pow_left h1 4
    have h3 : (3 * m) ^ 4 = 81 * m ^ 4 := by ring
    have h4 : (4 * m) ^ 4 = 256 * m ^ 4 := by ring
    have hm4 : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m (by omega)
    omega
  have hpair_le : 4 * m * m + 1 ≤ (4 * m) ^ 4 := by
    have h1 : 4 * m * m ≤ 4 * m ^ 4 := by
      have hm2 : m ^ 2 ≤ m ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have h4m : 4 * m ^ 2 ≤ 4 * m ^ 4 := Nat.mul_le_mul_left 4 hm2
      have heq : 4 * m * m = 4 * m ^ 2 := by ring
      omega
    have h4 : (4 * m) ^ 4 = 256 * m ^ 4 := by ring
    have hm4 : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m (by omega)
    omega
  have h1_le : 2 * m ≤ (4 * m) ^ 4 * ((4 * m) ^ 4) ^ (8 * B) := by
    have hpow : 1 ≤ ((4 * m) ^ 4) ^ (8 * B) := Nat.one_le_pow _ _ (by positivity)
    have h4 : (4 * m) ^ 4 = 256 * m ^ 4 := by ring
    have hm4 : m ≤ m ^ 4 := by
      have : m ^ 1 ≤ m ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      simpa using this
    calc 2 * m ≤ (4 * m) ^ 4 := by omega
      _ = (4 * m) ^ 4 * 1 := (Nat.mul_one _).symm
      _ ≤ (4 * m) ^ 4 * ((4 * m) ^ 4) ^ (8 * B) := Nat.mul_le_mul_left _ hpow
  have h2_le : (2 * m + 1) ^ 4 * (4 * m * m + 1) ^ B ≤
      (4 * m) ^ 4 * ((4 * m) ^ 4) ^ (8 * B) := by
    have ha : (2 * m + 1) ^ 4 ≤ (4 * m) ^ 4 := by omega
    have hb : (4 * m * m + 1) ^ B ≤ ((4 * m) ^ 4) ^ (8 * B) :=
      (Nat.pow_le_pow_left hpair_le B).trans
        (Nat.pow_le_pow_right (by positivity) (by omega))
    exact Nat.mul_le_mul ha hb
  have hsum_le : ryHierVars d B ≤ (4 * m) ^ (32 * B + 5) := by
    rw [hcard]
    have h3_tight : (d + 1) * (2 * m + 1) ^ 4 * ((2 * m + 1) ^ 4 + 1) ^ (8 * B) ≤
        m * (4 * m) ^ 4 * ((4 * m) ^ 4) ^ (8 * B) := by
      have ha : d + 1 ≤ m := by omega
      have hb : (2 * m + 1) ^ 4 ≤ (4 * m) ^ 4 := by
        exact Nat.pow_le_pow_left (by omega) 4
      have hc : ((2 * m + 1) ^ 4 + 1) ^ (8 * B) ≤ ((4 * m) ^ 4) ^ (8 * B) :=
        Nat.pow_le_pow_left hbase_le (8 * B)
      exact Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    have htot : 2 * m + (2 * m + 1) ^ 4 * (4 * m * m + 1) ^ B +
        (d + 1) * (2 * m + 1) ^ 4 * ((2 * m + 1) ^ 4 + 1) ^ (8 * B) ≤
        (2 + m) * ((4 * m) ^ 4 * ((4 * m) ^ 4) ^ (8 * B)) := by
      have : (2 + m) * ((4 * m) ^ 4 * ((4 * m) ^ 4) ^ (8 * B)) =
          (4 * m) ^ 4 * ((4 * m) ^ 4) ^ (8 * B) +
          (4 * m) ^ 4 * ((4 * m) ^ 4) ^ (8 * B) +
          m * (4 * m) ^ 4 * ((4 * m) ^ 4) ^ (8 * B) := by ring
      omega
    have h2m4m : 2 + m ≤ 4 * m := by omega
    calc 2 * m + (2 * m + 1) ^ 4 * (4 * m * m + 1) ^ B +
          (d + 1) * (2 * m + 1) ^ 4 * ((2 * m + 1) ^ 4 + 1) ^ (8 * B)
        ≤ (2 + m) * ((4 * m) ^ 4 * ((4 * m) ^ 4) ^ (8 * B)) := htot
      _ ≤ (4 * m) * ((4 * m) ^ 4 * ((4 * m) ^ 4) ^ (8 * B)) := Nat.mul_le_mul_right _ h2m4m
      _ = (4 * m) ^ 1 * ((4 * m) ^ 4 * (4 * m) ^ (4 * (8 * B))) := by
          rw [pow_one, ← Nat.pow_mul]
      _ = (4 * m) ^ (32 * B + 5) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; ring
  have h4m_le : 4 * m ≤ (2 * B) ^ (d + 2) := by
    rw [Nat.mul_pow]
    have h4 : 4 ≤ 2 ^ (d + 2) := by
      have : 2 ^ 2 ≤ 2 ^ (d + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    exact Nat.mul_le_mul_right m h4
  calc ryHierVars d B
      ≤ (4 * m) ^ (32 * B + 5) := hsum_le
    _ ≤ ((2 * B) ^ (d + 2)) ^ (32 * B + 5) := Nat.pow_le_pow_left h4m_le _
    _ = (2 * B) ^ ((d + 2) * (32 * B + 5)) := (Nat.pow_mul _ _ _).symm

/-- Syntactic variable set assigned to level-`h` sum gate `G_h(R)` (`0 ≤ h ≤ d + 1`) inside
`HierVar d B`: primary variables in `R`, level-0 selectors for nonempty `R' ⊆ R`, and level-`ℓ`
selectors for `ℓ < h` and nonempty `R' ⊆ R`. -/
noncomputable def hierRegionVarSet (d B h : Nat) (R : Region (B ^ (d + 2))) :
    Finset (Fin (ryHierVars d B)) :=
  by
    classical
    exact Finset.univ.filter fun v : Fin (ryHierVars d B) =>
      match (hierVarEquiv d B).symm v with
      | Sum.inl i => i ∈ R.toFinset
      | Sum.inr (Sum.inl (R', _)) => R'.toFinset.Nonempty ∧ R'.toFinset ⊆ R.toFinset
      | Sum.inr (Sum.inr (ℓ, R', _)) =>
          ℓ.val < h ∧ R'.toFinset.Nonempty ∧ R'.toFinset ⊆ R.toFinset

private theorem hierRegionVarSet_mono {d B h₁ h₂ : Nat} {R₁ R₂ : Region (B ^ (d + 2))}
    (hh : h₁ ≤ h₂) (hR : R₁.toFinset ⊆ R₂.toFinset) :
    hierRegionVarSet d B h₁ R₁ ⊆ hierRegionVarSet d B h₂ R₂ := by
  intro v hv
  classical
  simp only [hierRegionVarSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  generalize (hierVarEquiv d B).symm v = u at hv ⊢
  rcases u with i | ⟨R', P⟩ | ⟨ℓ, R', π⟩
  · exact hR hv
  · exact ⟨hv.1, hv.2.trans hR⟩
  · exact ⟨lt_of_lt_of_le hv.1 hh, hv.2.1, hv.2.2.trans hR⟩

private theorem hierRegionVarSet_disjoint {d B h : Nat} {R₁ R₂ : Region (B ^ (d + 2))}
    (hdisj : Disjoint R₁.toFinset R₂.toFinset) :
    Disjoint (hierRegionVarSet d B h R₁) (hierRegionVarSet d B h R₂) := by
  classical
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [hierRegionVarSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
  generalize (hierVarEquiv d B).symm v = u at hv1 hv2
  rcases u with i | ⟨R', P⟩ | ⟨ℓ, R', π⟩
  · exact Finset.disjoint_left.mp hdisj hv1 hv2
  · obtain ⟨x, hx⟩ := hv1.1
    exact Finset.disjoint_left.mp hdisj (hv1.2 hx) (hv2.2 hx)
  · obtain ⟨x, hx⟩ := hv1.2.1
    exact Finset.disjoint_left.mp hdisj (hv1.2.2 hx) (hv2.2.2 hx)

/-- Gate-index sum type for `ryHierarchyCirc F d B`:
1. Input variables (`depth 0, prodDepth 0`),
2. Primary pair sums `X_a + X_b` (`depth 1, prodDepth 0`),
3. Level-0 product gates (`depth 2, prodDepth 1`),
4. Level-0 sum gates `G_0(R)` (`depth 3, prodDepth 1`),
5. Level-`h + 1` product gates (`depth 2*h + 4, prodDepth h + 2`),
6. Level-`h + 1` sum gates `G_{h+1}(R)` (`depth 2*h + 5, prodDepth h + 2`). -/
abbrev HierGateIdx (d B : Nat) : Type :=
  HierVar d B ⊕
  (Fin (2 * B ^ (d + 2)) × Fin (2 * B ^ (d + 2))) ⊕
  (Region (B ^ (d + 2)) × BasePairing (B ^ (d + 2)) B) ⊕
  Region (B ^ (d + 2)) ⊕
  (Fin (d + 1) × Region (B ^ (d + 2)) × LevelSplit (B ^ (d + 2)) B) ⊕
  (Fin (d + 1) × Region (B ^ (d + 2)))

/-- Canonical equivalence between `HierGateIdx d B` and `Fin (Fintype.card (HierGateIdx d B))`. -/
noncomputable def hierGateEquiv (d B : Nat) :
    HierGateIdx d B ≃ Fin (Fintype.card (HierGateIdx d B)) :=
  Fintype.equivFin (HierGateIdx d B)

-- Helper constructors for the 6 gate layers of `ryHierarchyCirc`.
private noncomputable def gVar (d B : Nat) (v : HierVar d B) :
    Fin (Fintype.card (HierGateIdx d B)) :=
  hierGateEquiv d B (Sum.inl v)

private noncomputable def gPairSum (d B : Nat) (a b : Fin (2 * B ^ (d + 2))) :
    Fin (Fintype.card (HierGateIdx d B)) :=
  hierGateEquiv d B (Sum.inr (Sum.inl (a, b)))

private noncomputable def gL0Prod (d B : Nat) (R : Region (B ^ (d + 2)))
    (P : BasePairing (B ^ (d + 2)) B) : Fin (Fintype.card (HierGateIdx d B)) :=
  hierGateEquiv d B (Sum.inr (Sum.inr (Sum.inl (R, P))))

private noncomputable def gL0Sum (d B : Nat) (R : Region (B ^ (d + 2))) :
    Fin (Fintype.card (HierGateIdx d B)) :=
  hierGateEquiv d B (Sum.inr (Sum.inr (Sum.inr (Sum.inl R))))

private noncomputable def gHiProd (d B : Nat) (ℓ : Fin (d + 1)) (R : Region (B ^ (d + 2)))
    (π : LevelSplit (B ^ (d + 2)) B) : Fin (Fintype.card (HierGateIdx d B)) :=
  hierGateEquiv d B (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ℓ, R, π))))))

private noncomputable def gHiSum (d B : Nat) (ℓ : Fin (d + 1)) (R : Region (B ^ (d + 2))) :
    Fin (Fintype.card (HierGateIdx d B)) :=
  hierGateEquiv d B (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ℓ, R))))))

-- Child region sum gate referenced by a level-`ℓ` product gate (`G_0` if `ℓ = 0`, `G_ℓ` otherwise).
private noncomputable def gPrevSum (d B : Nat) (ℓ : Fin (d + 1)) (R : Region (B ^ (d + 2))) :
    Fin (Fintype.card (HierGateIdx d B)) :=
  if h0 : ℓ.val = 0 then gL0Sum d B R else gHiSum d B ⟨ℓ.val - 1, by omega⟩ R

/-- **Explicit Product-Depth-`(d + 2)` Syntactically Multilinear Hierarchy Circuit
(`ryHierarchyCirc F d B`):**
Computes `ryHierarchyPoly F d B` on `ryHierVars d B` variables with exact `prodDepth = d + 2`,
exact `depth = 2 * d + 5`, and quadratic size `≤ 16 * (ryHierVars d B + 2) ^ 2`. -/
noncomputable def ryHierarchyCirc (F : Type) [CommSemiring F] (d B : Nat) :
    MultilinAC0Circuit F (ryHierVars d B) := by
  classical
  refine
    { numGates := Fintype.card (HierGateIdx d B)
      gates := fun g =>
        match (hierGateEquiv d B).symm g with
        | Sum.inl v => .var (hierVarEquiv d B v)
        | Sum.inr (Sum.inl (a, b)) =>
            .sum [(1, gVar d B (Sum.inl a)), (1, gVar d B (Sum.inl b))]
        | Sum.inr (Sum.inr (Sum.inl (R, P))) =>
            if ValidBasePairing R P then
              .prod 1 (gVar d B (Sum.inr (Sum.inl (R, P))) ::
                (pairsOf P).map fun p => gPairSum d B p.1 p.2)
            else .const 0
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl R))) =>
            .sum (((Finset.univ : Finset (BasePairing (B ^ (d + 2)) B)).toList.filter
              fun P => decide (ValidBasePairing R P)).map fun P => (1, gL0Prod d B R P))
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ℓ, R, π))))) =>
            if ValidLevelSplit R π then
              .prod 1 (gVar d B (Sum.inr (Sum.inr (ℓ, R, π))) ::
                (childrenOf π).map fun R' => gPrevSum d B ℓ R')
            else .const 0
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ℓ, R))))) =>
            .sum (((Finset.univ : Finset (LevelSplit (B ^ (d + 2)) B)).toList.filter
              fun π => decide (ValidLevelSplit R π)).map fun π => (1, gHiProd d B ℓ R π))
      output := gHiSum d B ⟨d, by omega⟩ (Region.full (B ^ (d + 2)))
      vars := fun g =>
        match (hierGateEquiv d B).symm g with
        | Sum.inl v => {hierVarEquiv d B v}
        | Sum.inr (Sum.inl (a, b)) => {hierXEmb d B a, hierXEmb d B b}
        | Sum.inr (Sum.inr (Sum.inl (R, P))) =>
            if ValidBasePairing R P then hierRegionVarSet d B 0 R else ∅
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl R))) => hierRegionVarSet d B 0 R
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ℓ, R, π))))) =>
            if ValidLevelSplit R π then hierRegionVarSet d B (ℓ.val + 1) R else ∅
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ℓ, R))))) =>
            hierRegionVarSet d B (ℓ.val + 1) R
      depth := fun g =>
        match (hierGateEquiv d B).symm g with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr (Sum.inl _)) => 2
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 3
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ℓ, _, _))))) => 2 * ℓ.val + 4
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ℓ, _))))) => 2 * ℓ.val + 5
      prodDepth := fun g =>
        match (hierGateEquiv d B).symm g with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl _) => 0
        | Sum.inr (Sum.inr (Sum.inl _)) => 1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => 1
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ℓ, _, _))))) => ℓ.val + 2
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ℓ, _))))) => ℓ.val + 2
      valid := fun g => ?_ }
  cases hg : (hierGateEquiv d B).symm g with
  | inl v => trivial
  | inr s1 =>
      cases s1 with
      | inl ab =>
          rcases ab with ⟨a, b⟩
          intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · simp [gVar, hierXEmb, AC0Gate.isSum]
          · simp [gVar, hierXEmb, AC0Gate.isSum]
      | inr s2 =>
          cases s2 with
          | inl RP =>
              rcases RP with ⟨R, P⟩
              dsimp only
              split_ifs with hval
              · refine ⟨le_refl 1, ?_, fun u hu => ?_⟩
                · simp only [List.map_cons, List.pairwise_cons, List.map_map, List.pairwise_map]
                  refine ⟨fun S hS => ?_, ?_⟩
                  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hS
                    simp only [Function.comp_apply, gVar, gPairSum, Equiv.symm_apply_apply]
                    rw [Finset.disjoint_left]
                    intro x hx1 hx2
                    simp only [Finset.mem_singleton] at hx1; subst hx1
                    simp only [Finset.mem_insert, Finset.mem_singleton, hierXEmb] at hx2
                    rcases hx2 with h | h <;>
                      (have := (hierVarEquiv d B).injective h; cases this)
                  · refine hval.2.1.imp fun {p q} hdisj => ?_
                    simp only [Function.comp_apply, gPairSum, Equiv.symm_apply_apply]
                    rw [Finset.disjoint_left]
                    intro x hx1 hx2
                    simp only [Finset.mem_insert, Finset.mem_singleton, hierXEmb] at hx1 hx2
                    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
                    · have hEq' := Sum.inl.inj ((hierVarEquiv d B).injective h)
                      exact Finset.disjoint_left.mp hdisj
                        (Finset.mem_insert_self _ _) (by simp [hEq'])
                    · have hEq' := Sum.inl.inj ((hierVarEquiv d B).injective h)
                      exact Finset.disjoint_left.mp hdisj
                        (Finset.mem_insert_self _ _) (by simp [hEq'])
                    · have hEq' := Sum.inl.inj ((hierVarEquiv d B).injective h)
                      exact Finset.disjoint_left.mp hdisj
                        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by simp [hEq'])
                    · have hEq' := Sum.inl.inj ((hierVarEquiv d B).injective h)
                      exact Finset.disjoint_left.mp hdisj
                        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by simp [hEq'])
                · simp only [List.mem_cons] at hu
                  rcases hu with rfl | hu'
                  · refine ⟨by simp [gVar], by simp [gVar], fun x hx => ?_⟩
                    simp only [gVar, Equiv.symm_apply_apply, Finset.mem_singleton] at hx; subst hx
                    simp only [hierRegionVarSet, Finset.mem_filter, Finset.mem_univ, true_and,
                      Equiv.symm_apply_apply]
                    exact ⟨hval.1, Finset.Subset.refl _⟩
                  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu'
                    refine ⟨by simp [gPairSum], by simp [gPairSum], fun x hx => ?_⟩
                    simp only [gPairSum, Equiv.symm_apply_apply, Finset.mem_insert,
                      Finset.mem_singleton, hierXEmb] at hx
                    simp only [hierRegionVarSet, Finset.mem_filter, Finset.mem_univ, true_and]
                    rcases hx with rfl | rfl
                    · simp only [Equiv.symm_apply_apply]
                      exact (hval.2.2 p hp).2 (Finset.mem_insert_self _ _)
                    · simp only [Equiv.symm_apply_apply]
                      exact (hval.2.2 p hp).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              · rfl
          | inr s3 =>
              cases s3 with
              | inl R =>
                  intro p hp
                  obtain ⟨P, _, rfl⟩ := List.mem_map.mp hp
                  refine ⟨by simp [gL0Prod], by simp [gL0Prod], ?_, ?_⟩
                  · simp only [gL0Prod, Equiv.symm_apply_apply]
                    split_ifs
                    · exact Finset.Subset.refl _
                    · exact Finset.empty_subset _
                  · simp only [gL0Prod, Equiv.symm_apply_apply]
                    split_ifs <;> rfl
              | inr s4 =>
                  cases s4 with
                  | inl lRpi =>
                      rcases lRpi with ⟨ℓ, R, π⟩
                      dsimp only
                      split_ifs with hval
                      · have hprev_vars : ∀ R',
                            (match (hierGateEquiv d B).symm (gPrevSum d B ℓ R') with
                              | Sum.inl v => {hierVarEquiv d B v}
                              | Sum.inr (Sum.inl (a, b)) => {hierXEmb d B a, hierXEmb d B b}
                              | Sum.inr (Sum.inr (Sum.inl (R'', P''))) =>
                                  if ValidBasePairing R'' P'' then hierRegionVarSet d B 0 R'' else ∅
                              | Sum.inr (Sum.inr (Sum.inr (Sum.inl R''))) => hierRegionVarSet d B 0 R''
                              | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ℓ', R'', π''))))) =>
                                  if ValidLevelSplit R'' π'' then
                                    hierRegionVarSet d B (ℓ'.val + 1) R'' else ∅
                              | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (ℓ', R''))))) =>
                                  hierRegionVarSet d B (ℓ'.val + 1) R'') =
                              hierRegionVarSet d B ℓ.val R' := by
                          intro R'
                          unfold gPrevSum
                          split_ifs with h0
                          · simp [gL0Sum, h0]
                          · simp only [gHiSum, Equiv.symm_apply_apply]
                            have hsub : ℓ.val - 1 + 1 = ℓ.val := by omega
                            rw [hsub]
                        refine ⟨by omega, ?_, fun u hu => ?_⟩
                        · simp only [List.map_cons, List.pairwise_cons, List.map_map,
                            List.pairwise_map]
                          refine ⟨fun S hS => ?_, ?_⟩
                          · obtain ⟨R', _, rfl⟩ := List.mem_map.mp hS
                            simp only [Function.comp_apply, gVar, Equiv.symm_apply_apply,
                              hprev_vars R']
                            rw [Finset.disjoint_left]
                            intro x hx1 hx2
                            simp only [Finset.mem_singleton] at hx1; subst hx1
                            simp only [hierRegionVarSet, Finset.mem_filter, Finset.mem_univ,
                              true_and, Equiv.symm_apply_apply] at hx2
                            omega
                          · refine hval.2.1.imp fun {R₁ R₂} hdisj => ?_
                            simp only [Function.comp_apply, hprev_vars R₁, hprev_vars R₂]
                            exact hierRegionVarSet_disjoint hdisj
                        · simp only [List.mem_cons] at hu
                          rcases hu with rfl | hu'
                          · refine ⟨by simp [gVar], by simp [gVar], fun x hx => ?_⟩
                            simp only [gVar, Equiv.symm_apply_apply, Finset.mem_singleton] at hx
                            subst hx
                            simp only [hierRegionVarSet, Finset.mem_filter, Finset.mem_univ,
                              true_and, Equiv.symm_apply_apply]
                            exact ⟨by omega, hval.1, Finset.Subset.refl _⟩
                          · obtain ⟨R', hR', rfl⟩ := List.mem_map.mp hu'
                            refine ⟨?_, ?_, ?_⟩
                            · unfold gPrevSum
                              split_ifs with h0
                              · simp [gL0Sum, h0]
                              · simp only [gHiSum, Equiv.symm_apply_apply]; omega
                            · unfold gPrevSum
                              split_ifs with h0
                              · simp [gL0Sum, h0]
                              · simp only [gHiSum, Equiv.symm_apply_apply]; omega
                            · rw [hprev_vars R']
                              exact hierRegionVarSet_mono (by omega) (hval.2.2 R' hR').2
                      · rfl
                  | inr lR =>
                      rcases lR with ⟨ℓ, R⟩
                      intro p hp
                      obtain ⟨π, _, rfl⟩ := List.mem_map.mp hp
                      refine ⟨by simp [gHiProd], by simp [gHiProd], ?_, ?_⟩
                      · simp only [gHiProd, Equiv.symm_apply_apply]
                        split_ifs
                        · exact Finset.Subset.refl _
                        · exact Finset.empty_subset _
                      · simp only [gHiProd, Equiv.symm_apply_apply]
                        split_ifs <;> rfl

/-- **Explicit Raz–Yehudayoff Depth-`(d + 2)` Hierarchy Polynomial (`ryHierarchyPoly F d B`):**
The formal polynomial computed by `ryHierarchyCirc F d B` over any commutative semiring `F`. -/
noncomputable def ryHierarchyPoly (F : Type) [CommSemiring F] (d B : Nat) :
    MvPolynomial (Fin (ryHierVars d B)) F :=
  (ryHierarchyCirc F d B).eval

private theorem sum_sum6 {α₁ α₂ α₃ α₄ α₅ α₆ : Type}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype α₄] [Fintype α₅] [Fintype α₆]
    (f : α₁ ⊕ α₂ ⊕ α₃ ⊕ α₄ ⊕ α₅ ⊕ α₆ → Nat) :
    ∑ x, f x =
      (∑ x, f (Sum.inl x)) + (∑ x, f (Sum.inr (Sum.inl x))) +
      (∑ x, f (Sum.inr (Sum.inr (Sum.inl x)))) +
      (∑ x, f (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) +
      (∑ x, f (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))) +
      (∑ x, f (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  omega

/-- **Circuit Depth & Size Specification (`ryHierarchyCirc_spec`):**
For every commutative semiring `F`, `d : Nat`, and `B ≥ 1`:
1. `(ryHierarchyCirc F d B).eval = ryHierarchyPoly F d B`,
2. `(ryHierarchyCirc F d B).prodDepth (ryHierarchyCirc F d B).output = d + 2`,
3. `(ryHierarchyCirc F d B).depth (ryHierarchyCirc F d B).output = 2 * d + 5`,
4. `(ryHierarchyCirc F d B).size ≤ (8 * B + 8) * ryHierVars d B`, and
5. `(ryHierarchyCirc F d B).size ≤ 16 * (ryHierVars d B + 2) ^ 2`. -/
theorem ryHierarchyCirc_spec (F : Type) [CommSemiring F] (d B : Nat) (hB : 1 ≤ B) :
    (ryHierarchyCirc F d B).eval = ryHierarchyPoly F d B ∧
    (ryHierarchyCirc F d B).prodDepth (ryHierarchyCirc F d B).output = d + 2 ∧
    (ryHierarchyCirc F d B).depth (ryHierarchyCirc F d B).output = 2 * d + 5 ∧
    (ryHierarchyCirc F d B).size ≤ (8 * B + 8) * ryHierVars d B ∧
    (ryHierarchyCirc F d B).size ≤ 16 * (ryHierVars d B + 2) ^ 2 := by
  classical
  have hpd : (ryHierarchyCirc F d B).prodDepth (ryHierarchyCirc F d B).output = d + 2 := by
    simp [ryHierarchyCirc, gHiSum]
  have hdep : (ryHierarchyCirc F d B).depth (ryHierarchyCirc F d B).output = 2 * d + 5 := by
    simp [ryHierarchyCirc, gHiSum]
  let m := B ^ (d + 2)
  let N := ryHierVars d B
  let N0 := Fintype.card (Region m × BasePairing m B)
  let Nhi := Fintype.card (Fin (d + 1) × Region m × LevelSplit m B)
  have hN_eq : N = 2 * m + N0 + Nhi := by
    dsimp only [N, ryHierVars, N0, Nhi, m]
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsz_lin : (ryHierarchyCirc F d B).size ≤ (8 * B + 8) * N := by
    unfold MultilinAC0Circuit.size
    change ∑ g : Fin (Fintype.card (HierGateIdx d B)),
      (1 + ((ryHierarchyCirc F d B).gates g).fanIn) ≤ (8 * B + 8) * N
    rw [← (hierGateEquiv d B).sum_comp]
    rw [sum_sum6 (f := fun x : HierGateIdx d B =>
      1 + ((ryHierarchyCirc F d B).gates (hierGateEquiv d B x)).fanIn)]
    -- Layer 1: variable gates
    have hL1 : ∑ v : HierVar d B,
        (1 + ((ryHierarchyCirc F d B).gates (hierGateEquiv d B (Sum.inl v))).fanIn) = N := by
      have h1 : ∀ v : HierVar d B,
          1 + ((ryHierarchyCirc F d B).gates (hierGateEquiv d B (Sum.inl v))).fanIn = 1 := by
        intro v; simp [ryHierarchyCirc, AC0Gate.fanIn]
      rw [Finset.sum_congr rfl fun v _ => h1 v]
      simp [N, ryHierVars]
    -- Layer 2: pair sums `X_a + X_b`
    have hL2 : ∑ p : Fin (2 * m) × Fin (2 * m),
        (1 + ((ryHierarchyCirc F d B).gates (hierGateEquiv d B (Sum.inr (Sum.inl p)))).fanIn) ≤
        3 * N := by
      have h2 : ∀ p : Fin (2 * m) × Fin (2 * m),
          1 + ((ryHierarchyCirc F d B).gates (hierGateEquiv d B (Sum.inr (Sum.inl p)))).fanIn =
            3 := by
        intro ⟨a, b⟩; simp [ryHierarchyCirc, AC0Gate.fanIn]
      rw [Finset.sum_congr rfl fun p _ => h2 p]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
        Fintype.card_fin]
      have hcard_le : 2 * m * (2 * m) ≤ N0 := by
        dsimp only [N0]
        simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Fintype.card_option,
          Finset.prod_const, Finset.card_univ]
        have hbp : 1 ≤ (2 * m * (2 * m) + 1) ^ B := Nat.one_le_pow _ _ (by omega)
        have hreg : 2 * m * (2 * m) ≤
            (2 * m + 1) * ((2 * m + 1) * ((2 * m + 1) * (2 * m + 1))) := by
          have h1 : 2 * m ≤ 2 * m + 1 := by omega
          have h2' : 1 ≤ (2 * m + 1) * (2 * m + 1) := Nat.mul_pos (by omega) (by omega)
          calc 2 * m * (2 * m) ≤ (2 * m + 1) * (2 * m + 1) := Nat.mul_le_mul h1 h1
            _ = (2 * m + 1) * (2 * m + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ (2 * m + 1) * (2 * m + 1) * ((2 * m + 1) * (2 * m + 1)) :=
                Nat.mul_le_mul_left _ h2'
            _ = (2 * m + 1) * ((2 * m + 1) * ((2 * m + 1) * (2 * m + 1))) := by ring
        calc 2 * m * (2 * m)
            = 2 * m * (2 * m) * 1 := (Nat.mul_one _).symm
          _ ≤ (2 * m + 1) * ((2 * m + 1) * ((2 * m + 1) * (2 * m + 1))) *
                (2 * m * (2 * m) + 1) ^ B := Nat.mul_le_mul hreg hbp
      omega
    -- Layer 3: level-0 product gates
    have hL3 : ∑ p : Region m × BasePairing m B,
        (1 + ((ryHierarchyCirc F d B).gates
          (hierGateEquiv d B (Sum.inr (Sum.inr (Sum.inl p))))).fanIn) ≤ (B + 2) * N0 := by
      have hterm : ∀ p : Region m × BasePairing m B,
          1 + ((ryHierarchyCirc F d B).gates
            (hierGateEquiv d B (Sum.inr (Sum.inr (Sum.inl p))))).fanIn ≤ B + 2 := by
        intro ⟨R, P⟩
        simp only [ryHierarchyCirc, Equiv.symm_apply_apply]
        split_ifs
        · simp only [AC0Gate.fanIn, List.length_cons, List.length_map]
          have hlen : (pairsOf P).length ≤ B := by
            unfold pairsOf
            exact (List.length_filterMap_le P (List.finRange B)).trans (by simp)
          omega
        · simp [AC0Gate.fanIn]
      calc ∑ p : Region m × BasePairing m B, _
          ≤ ∑ _p : Region m × BasePairing m B, (B + 2) := Finset.sum_le_sum fun p _ => hterm p
        _ = N0 * (B + 2) := by simp [N0]
        _ = (B + 2) * N0 := Nat.mul_comm _ _
    -- Layer 4: level-0 sum gates
    have hL4 : ∑ R : Region m,
        (1 + ((ryHierarchyCirc F d B).gates
          (hierGateEquiv d B (Sum.inr (Sum.inr (Sum.inr (Sum.inl R)))))).fanIn) ≤ 2 * N0 := by
      have hterm : ∀ R : Region m,
          1 + ((ryHierarchyCirc F d B).gates
            (hierGateEquiv d B (Sum.inr (Sum.inr (Sum.inr (Sum.inl R)))))).fanIn ≤
            1 + Fintype.card (BasePairing m B) := by
        intro R
        simp only [ryHierarchyCirc, Equiv.symm_apply_apply, AC0Gate.fanIn, List.length_map]
        exact Nat.add_le_add_left
          ((List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ])) 1
      have hbp1 : 1 ≤ Fintype.card (BasePairing m B) := by
        simp only [Fintype.card_pi, Fintype.card_option, Finset.prod_const, Finset.card_univ]
        exact Nat.one_le_pow _ _ (by omega)
      calc ∑ R : Region m, _
          ≤ ∑ _R : Region m, (1 + Fintype.card (BasePairing m B)) :=
            Finset.sum_le_sum fun R _ => hterm R
        _ = Fintype.card (Region m) * (1 + Fintype.card (BasePairing m B)) := by simp
        _ ≤ Fintype.card (Region m) * (2 * Fintype.card (BasePairing m B)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 * N0 := by simp only [N0, Fintype.card_prod]; ring
    -- Layer 5: level-(h+1) product gates
    have hL5 : ∑ p : Fin (d + 1) × Region m × LevelSplit m B,
        (1 + ((ryHierarchyCirc F d B).gates
          (hierGateEquiv d B (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))).fanIn) ≤
        (8 * B + 2) * Nhi := by
      have hterm : ∀ p : Fin (d + 1) × Region m × LevelSplit m B,
          1 + ((ryHierarchyCirc F d B).gates
            (hierGateEquiv d B (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))).fanIn ≤
            8 * B + 2 := by
        intro ⟨ℓ, R, π⟩
        simp only [ryHierarchyCirc, Equiv.symm_apply_apply]
        split_ifs
        · simp only [AC0Gate.fanIn, List.length_cons, List.length_map]
          have hlen : (childrenOf π).length ≤ 8 * B := by
            unfold childrenOf
            exact (List.length_filterMap_le π (List.finRange (8 * B))).trans (by simp)
          omega
        · simp [AC0Gate.fanIn]
      calc ∑ p : Fin (d + 1) × Region m × LevelSplit m B, _
          ≤ ∑ _p : Fin (d + 1) × Region m × LevelSplit m B, (8 * B + 2) :=
            Finset.sum_le_sum fun p _ => hterm p
        _ = Nhi * (8 * B + 2) := by simp [Nhi]
        _ = (8 * B + 2) * Nhi := Nat.mul_comm _ _
    -- Layer 6: level-(h+1) sum gates
    have hL6 : ∑ p : Fin (d + 1) × Region m,
        (1 + ((ryHierarchyCirc F d B).gates
          (hierGateEquiv d B (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))))).fanIn) ≤
        2 * Nhi := by
      have hterm : ∀ p : Fin (d + 1) × Region m,
          1 + ((ryHierarchyCirc F d B).gates
            (hierGateEquiv d B (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))))).fanIn ≤
            1 + Fintype.card (LevelSplit m B) := by
        intro ⟨ℓ, R⟩
        simp only [ryHierarchyCirc, Equiv.symm_apply_apply, AC0Gate.fanIn, List.length_map]
        exact Nat.add_le_add_left
          ((List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ])) 1
      have hsp1 : 1 ≤ Fintype.card (LevelSplit m B) := by
        simp only [Fintype.card_pi, Fintype.card_option, Finset.prod_const, Finset.card_univ]
        exact Nat.one_le_pow _ _ (by omega)
      calc ∑ p : Fin (d + 1) × Region m, _
          ≤ ∑ _p : Fin (d + 1) × Region m, (1 + Fintype.card (LevelSplit m B)) :=
            Finset.sum_le_sum fun p _ => hterm p
        _ = Fintype.card (Fin (d + 1) × Region m) * (1 + Fintype.card (LevelSplit m B)) := by simp
        _ ≤ Fintype.card (Fin (d + 1) × Region m) * (2 * Fintype.card (LevelSplit m B)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 * Nhi := by
            dsimp only [Nhi]; simp only [Fintype.card_prod]; ring
    have hcomb : N + 3 * N + (B + 2) * N0 + 2 * N0 + (8 * B + 2) * Nhi + 2 * Nhi ≤
        (8 * B + 8) * N := by
      have h1 : (B + 2) * N0 + 2 * N0 ≤ (8 * B + 4) * N0 := by
        have : (8 * B + 4) * N0 = (B + 2) * N0 + 2 * N0 + 7 * B * N0 := by ring
        omega
      have h2 : (8 * B + 2) * Nhi + 2 * Nhi = (8 * B + 4) * Nhi := by ring
      have h3 : (8 * B + 4) * N0 + (8 * B + 4) * Nhi ≤ (8 * B + 4) * N := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by omega)
      have h4 : 4 * N + (8 * B + 4) * N = (8 * B + 8) * N := by ring
      omega
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (le_of_eq hL1) hL2) hL3) hL4) hL5) hL6).trans hcomb
  have hsz_quad : (ryHierarchyCirc F d B).size ≤ 16 * (N + 2) ^ 2 := by
    have hB_le_N : B ≤ N := by
      have hm_ge : B ≤ m := by
        have : B ^ 1 ≤ B ^ (d + 2) := Nat.pow_le_pow_right hB (by omega)
        simpa using this
      omega
    have h1 : (8 * B + 8) * N ≤ (8 * N + 8) * N := Nat.mul_le_mul_right N (by omega)
    have h2 : (8 * N + 8) * N ≤ 16 * (N + 2) ^ 2 := by
      have : 16 * (N + 2) ^ 2 = 16 * N ^ 2 + 64 * N + 64 := by ring
      have : (8 * N + 8) * N = 8 * N ^ 2 + 8 * N := by ring
      omega
    exact hsz_lin.trans (h1.trans h2)
  exact ⟨rfl, hpd, hdep, hsz_lin, hsz_quad⟩

-- Helper: encoding a list of length ≤ k as a function `Fin k → Option α` and recovering it via
-- `filterMap` over `List.finRange k`.
private def listToOptFn {α : Type} (k : Nat) (l : List α) : Fin k → Option α :=
  fun i => l[i.val]?

private theorem filterMap_finRange_listToOptFn {α : Type} :
    ∀ (k : Nat) (l : List α), l.length ≤ k →
      (List.finRange k).filterMap (listToOptFn k l) = l := by
  intro k
  induction k with
  | zero =>
      intro l hl
      have : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst this; rfl
  | succ k ih =>
      intro l hl
      cases l with
      | nil =>
          have : ∀ (n : Nat), (List.finRange n).filterMap (fun _ : Fin n => (none : Option α)) = [] := by
            intro n; simp
          exact this (k + 1)
      | cons a tl =>
          rw [List.finRange_succ, List.filterMap_cons]
          simp only [listToOptFn, Fin.val_zero, List.getElem?_cons_zero]
          congr 1
          rw [List.filterMap_map]
          have hfn : (listToOptFn (k + 1) (a :: tl) ∘ Fin.succ) = listToOptFn k tl := by
            funext i; rfl
          rw [hfn]
          exact ih tl (by simp at hl; omega)

-- Helper: list sum where all terms vanish except at a unique element `x₀` in a `Nodup` list.
private theorem list_sum_eq_single_nodup {α R : Type} [CommSemiring R] [DecidableEq α]
    {l : List α} (hnd : l.Nodup) {x₀ : α} (hmem : x₀ ∈ l) (f : α → R)
    (hzero : ∀ x ∈ l, x ≠ x₀ → f x = 0) :
    (l.map f).sum = f x₀ := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hmem)
  | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases ha : a = x₀
      · subst ha
        have htl0 : (tl.map f).sum = 0 := List.sum_eq_zero fun r hr => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
          exact hzero b (List.mem_cons_of_mem a hb) (fun h => hnd.1 (h ▸ hb))
        rw [htl0, add_zero]
      · have hmem' : x₀ ∈ tl := (List.mem_cons.mp hmem).resolve_left (Ne.symm ha)
        rw [hzero a List.mem_cons_self ha, zero_add]
        exact ih hnd.2 hmem' (fun x hx hne => hzero x (List.mem_cons_of_mem a hx) hne)

private theorem evalGate_prod_cons_map {R α : Type} [CommSemiring R] {n : Nat}
    (C : MultilinAC0Circuit R n) {g u : Fin C.numGates}
    (f : α → Fin C.numGates) (xs : List α)
    (hg : C.gates g = .prod 1 (u :: xs.map f)) :
    C.evalGate g = C.evalGate u * (xs.map fun x => C.evalGate (f x)).prod := by
  rw [C.evalGate_prod hg, map_one, one_mul, List.map_cons, List.prod_cons, List.map_map]
  rfl

-- Level-`h` region sum gate in `ryHierarchyCirc F d B`.
private noncomputable def hierSumGate (d B : Nat) (h : Nat) (hh : h ≤ d + 1)
    (R : Region (B ^ (d + 2))) : Fin (Fintype.card (HierGateIdx d B)) :=
  match h with
  | 0 => gL0Sum d B R
  | h' + 1 => gHiSum d B ⟨h', by omega⟩ R

private theorem eval₂_hier_gate_const {F : Type} [CommSemiring F] {d B : Nat}
    (σ : Fin (ryHierVars d B) → F) (v : HierVar d B) :
    MvPolynomial.eval₂ MvPolynomial.C (projSubst (hierXInv d B) σ)
      ((ryHierarchyCirc F d B).evalGate (gVar d B v)) =
    match v with
    | Sum.inl i => MvPolynomial.X i
    | Sum.inr _ => MvPolynomial.C (σ (hierVarEquiv d B v)) := by
  have hg : (ryHierarchyCirc F d B).gates (gVar d B v) = .var (hierVarEquiv d B v) := by
    simp only [ryHierarchyCirc, gVar, Equiv.symm_apply_apply]
  rw [(ryHierarchyCirc F d B).evalGate_var hg, MvPolynomial.eval₂_X]
  unfold projSubst hierXInv
  cases v with
  | inl i => simp
  | inr w => simp

private theorem eval₂_hier_pairSum {F : Type} [CommSemiring F] {d B : Nat}
    (σ : Fin (ryHierVars d B) → F) (a b : Fin (2 * B ^ (d + 2))) :
    MvPolynomial.eval₂ MvPolynomial.C (projSubst (hierXInv d B) σ)
      ((ryHierarchyCirc F d B).evalGate (gPairSum d B a b)) =
    MvPolynomial.X a + MvPolynomial.X b := by
  have hg : (ryHierarchyCirc F d B).gates (gPairSum d B a b) =
      .sum [(1, gVar d B (Sum.inl a)), (1, gVar d B (Sum.inl b))] := by
    simp only [ryHierarchyCirc, gPairSum, Equiv.symm_apply_apply]
  rw [(ryHierarchyCirc F d B).evalGate_sum hg]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_one, one_mul, add_zero]
  change MvPolynomial.eval₂Hom MvPolynomial.C (projSubst (hierXInv d B) σ) _ = _
  rw [map_add]
  change MvPolynomial.eval₂ MvPolynomial.C (projSubst (hierXInv d B) σ) _ +
      MvPolynomial.eval₂ MvPolynomial.C (projSubst (hierXInv d B) σ) _ = _
  rw [eval₂_hier_gate_const σ (Sum.inl a), eval₂_hier_gate_const σ (Sum.inl b)]

private theorem eval₂_list_sum {F : Type} [CommSemiring F] {N k : Nat}
    (f : Fin N → MvPolynomial (Fin k) F) (Ps : List (MvPolynomial (Fin N) F)) :
    MvPolynomial.eval₂ MvPolynomial.C f Ps.sum =
      (Ps.map (MvPolynomial.eval₂ MvPolynomial.C f)).sum := by
  induction Ps with
  | nil => simp
  | cons P tl ih =>
      simp only [List.sum_cons, List.map_cons, MvPolynomial.eval₂_add, ih]

private theorem eval₂_list_prod {F : Type} [CommSemiring F] {N k : Nat}
    (f : Fin N → MvPolynomial (Fin k) F) (Ps : List (MvPolynomial (Fin N) F)) :
    MvPolynomial.eval₂ MvPolynomial.C f Ps.prod =
      (Ps.map (MvPolynomial.eval₂ MvPolynomial.C f)).prod := by
  induction Ps with
  | nil => simp
  | cons P tl ih =>
      simp only [List.prod_cons, List.map_cons, MvPolynomial.eval₂_mul, ih]

-- Inductive assignment construction: for any level `h ≤ d + 1` and any `StructPiece m` of size
-- `≤ B ^ (h + 1)`, there is a `{0, 1}` assignment `σ` supported inside `hierRegionVarSet d B h R`
-- under which ANY extension `σ'` agreeing on `hierRegionVarSet d B h R` specializes `G_h(R)` to
-- the exact paired-sum product `∏_{(a, b) ∈ p.edges} (X_a + X_b)`.
private theorem exists_hier_assign_for_piece (F : Type) [CommSemiring F] {d B : Nat} (hB : 1 ≤ B) :
    ∀ (h : Nat) (hh : h ≤ d + 1) (p : StructPiece (B ^ (d + 2))),
      p.pairs ≤ B ^ (h + 1) →
      ∃ σ : Fin (ryHierVars d B) → F,
        (∀ v, v ∉ hierRegionVarSet d B h p.region → σ v = 0) ∧
        ∀ σ' : Fin (ryHierVars d B) → F,
          (∀ v ∈ hierRegionVarSet d B h p.region, σ' v = σ v) →
          MvPolynomial.eval₂ MvPolynomial.C (projSubst (hierXInv d B) σ')
            ((ryHierarchyCirc F d B).evalGate (hierSumGate d B h hh p.region)) =
            (p.edges.map fun e => MvPolynomial.X e.1 + MvPolynomial.X e.2).prod := by
  classical
  intro h
  induction h with
  | zero =>
      intro hh p hsz
      let P0 : BasePairing (B ^ (d + 2)) B := listToOptFn B p.edges
      have hP0_pairs : pairsOf P0 = p.edges := by
        unfold pairsOf P0
        have hlen : p.edges.length ≤ B := by rw [p.edges_length]; simpa using hsz
        exact filterMap_finRange_listToOptFn B p.edges hlen
      have hP0_valid : ValidBasePairing p.region P0 := by
        refine ⟨p.region_nonempty, ?_, ?_⟩
        · rw [hP0_pairs]; exact p.edges_spec.2
        · rw [hP0_pairs]; exact p.edges_spec.1
      let v0 : Fin (ryHierVars d B) := hierVarEquiv d B (Sum.inr (Sum.inl (p.region, P0)))
      have hv0_mem : v0 ∈ hierRegionVarSet d B 0 p.region := by
        simp only [hierRegionVarSet, Finset.mem_filter, Finset.mem_univ, true_and, v0,
          Equiv.symm_apply_apply]
        exact ⟨p.region_nonempty, Finset.Subset.refl _⟩
      let σ : Fin (ryHierVars d B) → F := fun v => if v = v0 then 1 else 0
      refine ⟨σ, fun v hv => by simp [σ, show v ≠ v0 from fun h => hv (h ▸ hv0_mem)],
        fun σ' hagree => ?_⟩
      have hg : (ryHierarchyCirc F d B).gates (hierSumGate d B 0 hh p.region) =
          .sum (((Finset.univ : Finset (BasePairing (B ^ (d + 2)) B)).toList.filter
            fun P => decide (ValidBasePairing p.region P)).map fun P =>
              (1, gL0Prod d B p.region P)) := by
        simp only [ryHierarchyCirc, hierSumGate, gL0Sum, Equiv.symm_apply_apply]
      rw [(ryHierarchyCirc F d B).evalGate_sum hg, eval₂_list_sum, List.map_map, List.map_map]
      let validPs := (Finset.univ : Finset (BasePairing (B ^ (d + 2)) B)).toList.filter
        fun P => decide (ValidBasePairing p.region P)
      have hnd : validPs.Nodup := (Finset.nodup_toList _).filter _
      have hmem : P0 ∈ validPs := by
        simp [validPs, hP0_valid]
      have heval_each : ∀ P ∈ validPs,
          MvPolynomial.eval₂ MvPolynomial.C (projSubst (hierXInv d B) σ')
            (MvPolynomial.C (1 : F) * (ryHierarchyCirc F d B).evalGate (gL0Prod d B p.region P)) =
          MvPolynomial.C (σ' (hierVarEquiv d B (Sum.inr (Sum.inl (p.region, P))))) *
            ((pairsOf P).map fun e => MvPolynomial.X e.1 + MvPolynomial.X e.2).prod := by
        intro P hP
        have hPv : ValidBasePairing p.region P := of_decide_eq_true (List.mem_filter.mp hP).2
        have hgp : (ryHierarchyCirc F d B).gates (gL0Prod d B p.region P) =
            .prod 1 (gVar d B (Sum.inr (Sum.inl (p.region, P))) ::
              (pairsOf P).map fun q => gPairSum d B q.1 q.2) := by
          simp only [ryHierarchyCirc, gL0Prod, Equiv.symm_apply_apply, hPv, ↓reduceIte]
        have hev := evalGate_prod_cons_map (ryHierarchyCirc F d B)
          (fun q : Fin (2 * B ^ (d + 2)) × Fin (2 * B ^ (d + 2)) => gPairSum d B q.1 q.2)
          (pairsOf P) hgp
        rw [hev, map_one, one_mul, MvPolynomial.eval₂_mul,
          eval₂_hier_gate_const, eval₂_list_prod, List.map_map]
        congr 1
        refine congrArg List.prod (List.map_congr_left fun q _ => ?_)
        exact eval₂_hier_pairSum σ' q.1 q.2
      rw [list_sum_eq_single_nodup hnd hmem]
      · simp only [Function.comp_apply]
        rw [heval_each P0 hmem, hagree v0 hv0_mem]
        simp [σ, v0, hP0_pairs]
      · intro P hP hne
        simp only [Function.comp_apply]
        rw [heval_each P hP]
        let vP := hierVarEquiv d B (Sum.inr (Sum.inl (p.region, P)))
        have hvP_mem : vP ∈ hierRegionVarSet d B 0 p.region := by
          simp only [hierRegionVarSet, Finset.mem_filter, Finset.mem_univ, true_and, vP,
            Equiv.symm_apply_apply]
          exact ⟨p.region_nonempty, Finset.Subset.refl _⟩
        have hvP_ne : vP ≠ v0 := by
          intro hEq
          have h1 := (hierVarEquiv d B).injective hEq
          exact hne (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h1))).2
        rw [hagree vP hvP_mem]
        simp [σ, vP, hvP_ne]
  | succ h ih =>
      intro hh p hsz
      have hcap : 1 ≤ B ^ (h + 1) := Nat.one_le_pow (h + 1) B hB
      have hsz' : p.pairs ≤ B * B ^ (h + 1) := by
        simpa [Nat.pow_succ, Nat.mul_comm] using hsz
      obtain ⟨ps, hps_len, hps_disj, hps_sub, hps_perm⟩ :=
        structPiece_cluster_split hB hcap p hsz'
      have hchild_ex : ∀ q ∈ ps,
          ∃ σq : Fin (ryHierVars d B) → F,
            (∀ v, v ∉ hierRegionVarSet d B h q.region → σq v = 0) ∧
            ∀ σ' : Fin (ryHierVars d B) → F,
              (∀ v ∈ hierRegionVarSet d B h q.region, σ' v = σq v) →
              MvPolynomial.eval₂ MvPolynomial.C (projSubst (hierXInv d B) σ')
                ((ryHierarchyCirc F d B).evalGate (hierSumGate d B h (by omega) q.region)) =
                (q.edges.map fun e => MvPolynomial.X e.1 + MvPolynomial.X e.2).prod :=
        fun q hq => ih (by omega) q (hps_sub q hq).2
      -- Choose one assignment per child and sum them pointwise (their supports are disjoint!).
      let σChild : (q : StructPiece (B ^ (d + 2))) → Fin (ryHierVars d B) → F :=
        fun q => if hq : q ∈ ps then Classical.choose (hchild_ex q hq) else fun _ => 0
      have hσChild_spec : ∀ q (hq : q ∈ ps),
          (∀ v, v ∉ hierRegionVarSet d B h q.region → σChild q v = 0) ∧
          ∀ σ' : Fin (ryHierVars d B) → F,
            (∀ v ∈ hierRegionVarSet d B h q.region, σ' v = σChild q v) →
            MvPolynomial.eval₂ MvPolynomial.C (projSubst (hierXInv d B) σ')
              ((ryHierarchyCirc F d B).evalGate (hierSumGate d B h (by omega) q.region)) =
              (q.edges.map fun e => MvPolynomial.X e.1 + MvPolynomial.X e.2).prod := by
        intro q hq
        simp only [σChild, hq, ↓reduceDIte]
        exact Classical.choose_spec (hchild_ex q hq)
      let ℓ : Fin (d + 1) := ⟨h, by omega⟩
      let π0 : LevelSplit (B ^ (d + 2)) B := listToOptFn (8 * B) (ps.map StructPiece.region)
      have hπ0_ch : childrenOf π0 = ps.map StructPiece.region := by
        unfold childrenOf π0
        exact filterMap_finRange_listToOptFn (8 * B) (ps.map StructPiece.region) (by simp [hps_len])
      have hπ0_valid : ValidLevelSplit p.region π0 := by
        refine ⟨p.region_nonempty, ?_, ?_⟩
        · rw [hπ0_ch]; exact hps_disj
        · rw [hπ0_ch]
          intro R' hR'
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hR'
          exact ⟨q.region_nonempty, (hps_sub q hq).1⟩
      let v0 : Fin (ryHierVars d B) := hierVarEquiv d B (Sum.inr (Sum.inr (ℓ, p.region, π0)))
      have hv0_mem : v0 ∈ hierRegionVarSet d B (h + 1) p.region := by
        simp only [hierRegionVarSet, Finset.mem_filter, Finset.mem_univ, true_and, v0,
          Equiv.symm_apply_apply]
        exact ⟨by dsimp [ℓ]; omega, p.region_nonempty, Finset.Subset.refl _⟩
      -- Combined assignment: 1 at `v0`, sum of child assignments elsewhere.
      let σ : Fin (ryHierVars d B) → F :=
        fun v => (if v = v0 then 1 else 0) + (ps.map fun q => σChild q v).sum
      have hsum_zero_outside : ∀ (l : List (StructPiece (B ^ (d + 2)))) (v : Fin (ryHierVars d B)),
          (∀ q ∈ l, σChild q v = 0) → (l.map fun q => σChild q v).sum = 0 := by
        intro l v hl
        induction l with
        | nil => simp
        | cons a tl ihtl =>
            simp only [List.map_cons, List.sum_cons, hl a List.mem_cons_self, zero_add]
            exact ihtl fun q hq => hl q (List.mem_cons_of_mem a hq)
      have hσ_supp : ∀ v, v ∉ hierRegionVarSet d B (h + 1) p.region → σ v = 0 := by
        intro v hv
        have hne : v ≠ v0 := fun hEq => hv (hEq ▸ hv0_mem)
        have hch0 : (ps.map fun q => σChild q v).sum = 0 := by
          refine hsum_zero_outside ps v fun q hq => (hσChild_spec q hq).1 v fun hmem => hv ?_
          exact hierRegionVarSet_mono (by omega) (hps_sub q hq).1 hmem
        simp [σ, hne, hch0]
      -- On each child `q ∈ ps`, `σ` agrees identically with `σChild q` on `hierRegionVarSet d B h q.region`.
      have hσ_agrees_child : ∀ q ∈ ps, ∀ v ∈ hierRegionVarSet d B h q.region,
          σ v = σChild q v := by
        -- Prove using `ps` pairwise disjointness!
        have haux : ∀ (l : List (StructPiece (B ^ (d + 2)))),
            (l.map StructPiece.region).Pairwise (fun R₁ R₂ => Disjoint R₁.toFinset R₂.toFinset) →
            (∀ q ∈ l, ∀ v, v ∉ hierRegionVarSet d B h q.region → σChild q v = 0) →
            ∀ q ∈ l, ∀ v ∈ hierRegionVarSet d B h q.region,
              (l.map fun q' => σChild q' v).sum = σChild q v := by
          intro l hpd hsupp q hq v hv
          induction l with
          | nil => exact False.elim (List.not_mem_nil hq)
          | cons a tl ihtl =>
              simp only [List.map_cons, List.pairwise_cons] at hpd
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hq with rfl | hqtl
              · have htl0 : (tl.map fun q' => σChild q' v).sum = 0 := by
                  refine hsum_zero_outside tl v fun q' hq' => ?_
                  refine hsupp q' (List.mem_cons_of_mem q hq') v fun hv' => ?_
                  have hd := hpd.1 q'.region (List.mem_map.mpr ⟨q', hq', rfl⟩)
                  exact Finset.disjoint_left.mp (hierRegionVarSet_disjoint hd) hv hv'
                rw [htl0, add_zero]
              · have ha0 : σChild a v = 0 := by
                  refine hsupp a List.mem_cons_self v fun hva => ?_
                  have hd := hpd.1 q.region (List.mem_map.mpr ⟨q, hqtl, rfl⟩)
                  exact Finset.disjoint_left.mp (hierRegionVarSet_disjoint hd) hva hv
                rw [ha0, zero_add]
                exact ihtl hpd.2 (fun q' hq' => hsupp q' (List.mem_cons_of_mem a hq')) hqtl
        intro q hq v hv
        have hne : v ≠ v0 := by
          intro hEq; subst hEq
          simp only [hierRegionVarSet, Finset.mem_filter, Finset.mem_univ, true_and, v0,
            Equiv.symm_apply_apply] at hv
          dsimp only [ℓ] at hv; omega
        have hsum_eq := haux ps hps_disj (fun q' hq' => (hσChild_spec q' hq').1) q hq v hv
        simp [σ, hne, hsum_eq]
      -- On any level-`h` selector `vπ = (ℓ, p.region, π)`, every child assignment is `0`!
      have hσ_sel : ∀ (π : LevelSplit (B ^ (d + 2)) B),
          σ (hierVarEquiv d B (Sum.inr (Sum.inr (ℓ, p.region, π)))) =
            if π = π0 then 1 else 0 := by
        intro π
        let vπ := hierVarEquiv d B (Sum.inr (Sum.inr (ℓ, p.region, π)))
        have hch0 : (ps.map fun q => σChild q vπ).sum = 0 := by
          refine hsum_zero_outside ps vπ fun q hq => (hσChild_spec q hq).1 vπ fun hmem => ?_
          simp only [hierRegionVarSet, Finset.mem_filter, Finset.mem_univ, true_and, vπ,
            Equiv.symm_apply_apply] at hmem
          dsimp only [ℓ] at hmem; omega
        have hiff : vπ = v0 ↔ π = π0 := by
          constructor
          · intro hEq
            have h1 := (hierVarEquiv d B).injective hEq
            exact (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h1))).2).2
          · rintro rfl; rfl
        dsimp only [σ]
        rw [hch0, add_zero]
        by_cases hEq : π = π0
        · rw [ite_eq_left hEq, ite_eq_left (hiff.mpr hEq)]
        · rw [ite_eq_right hEq, ite_eq_right (fun h => hEq (hiff.mp h))]
      refine ⟨σ, hσ_supp, fun σ' hagree => ?_⟩
      have hg : (ryHierarchyCirc F d B).gates (hierSumGate d B (h + 1) hh p.region) =
          .sum (((Finset.univ : Finset (LevelSplit (B ^ (d + 2)) B)).toList.filter
            fun π => decide (ValidLevelSplit p.region π)).map fun π =>
              (1, gHiProd d B ℓ p.region π)) := by
        simp only [ryHierarchyCirc, hierSumGate, gHiSum, ℓ, Equiv.symm_apply_apply]
      rw [(ryHierarchyCirc F d B).evalGate_sum hg, eval₂_list_sum, List.map_map, List.map_map]
      let validPis := (Finset.univ : Finset (LevelSplit (B ^ (d + 2)) B)).toList.filter
        fun π => decide (ValidLevelSplit p.region π)
      have hnd : validPis.Nodup := (Finset.nodup_toList _).filter _
      have hmem : π0 ∈ validPis := by simp [validPis, hπ0_valid]
      have hprev_eq : ∀ R', gPrevSum d B ℓ R' = hierSumGate d B h (by omega) R' := by
        intro R'
        unfold gPrevSum hierSumGate
        cases h with
        | zero => simp [ℓ]
        | succ h' => simp [ℓ]
      have heval_each : ∀ π ∈ validPis,
          MvPolynomial.eval₂ MvPolynomial.C (projSubst (hierXInv d B) σ')
            (MvPolynomial.C (1 : F) *
              (ryHierarchyCirc F d B).evalGate (gHiProd d B ℓ p.region π)) =
          MvPolynomial.C (σ' (hierVarEquiv d B (Sum.inr (Sum.inr (ℓ, p.region, π))))) *
            ((childrenOf π).map fun R' =>
              MvPolynomial.eval₂ MvPolynomial.C (projSubst (hierXInv d B) σ')
                ((ryHierarchyCirc F d B).evalGate (hierSumGate d B h (by omega) R'))).prod := by
        intro π hπ
        have hπv : ValidLevelSplit p.region π := of_decide_eq_true (List.mem_filter.mp hπ).2
        have hgp : (ryHierarchyCirc F d B).gates (gHiProd d B ℓ p.region π) =
            .prod 1 (gVar d B (Sum.inr (Sum.inr (ℓ, p.region, π))) ::
              (childrenOf π).map fun R' => gPrevSum d B ℓ R') := by
          simp only [ryHierarchyCirc, gHiProd, Equiv.symm_apply_apply, hπv, ↓reduceIte]
        have hev := evalGate_prod_cons_map (ryHierarchyCirc F d B)
          (fun R' => gPrevSum d B ℓ R') (childrenOf π) hgp
        rw [hev, map_one, one_mul, MvPolynomial.eval₂_mul, eval₂_hier_gate_const,
          eval₂_list_prod, List.map_map]
        congr 1
        refine congrArg List.prod (List.map_congr_left fun R' _ => ?_)
        simp only [Function.comp_apply, hprev_eq R']
      rw [list_sum_eq_single_nodup hnd hmem]
      · simp only [Function.comp_apply]
        rw [heval_each π0 hmem, hagree v0 hv0_mem, hσ_sel π0]
        simp only [↓reduceIte, map_one, one_mul, hπ0_ch, List.map_map]
        have hch_prod : (ps.map ((fun R' =>
              MvPolynomial.eval₂ MvPolynomial.C (projSubst (hierXInv d B) σ')
                ((ryHierarchyCirc F d B).evalGate (hierSumGate d B h (by omega) R'))) ∘
              StructPiece.region)).prod =
            (ps.map fun q => (q.edges.map fun e => MvPolynomial.X e.1 + MvPolynomial.X e.2).prod).prod := by
          refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
          simp only [Function.comp_apply]
          refine (hσChild_spec q hq).2 σ' fun v hv => ?_
          have hv_big : v ∈ hierRegionVarSet d B (h + 1) p.region :=
            hierRegionVarSet_mono (by omega) (hps_sub q hq).1 hv
          rw [hagree v hv_big, hσ_agrees_child q hq v hv]
        rw [hch_prod]
        have hflat : (ps.map fun q =>
              (q.edges.map fun e => (MvPolynomial.X e.1 + MvPolynomial.X e.2 :
                MvPolynomial (Fin (2 * B ^ (d + 2))) F)).prod).prod =
            ((ps.flatMap StructPiece.edges).map
              fun e => (MvPolynomial.X e.1 + MvPolynomial.X e.2 :
                MvPolynomial (Fin (2 * B ^ (d + 2))) F)).prod := by
          clear * -
          induction ps with
          | nil => simp
          | cons q tl ih =>
              simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append,
                List.prod_append, ih]
        rw [hflat]
        exact (hps_perm.map _).prod_eq
      · intro π hπ hne
        simp only [Function.comp_apply]
        rw [heval_each π hπ]
        let vπ := hierVarEquiv d B (Sum.inr (Sum.inr (ℓ, p.region, π)))
        have hvπ_mem : vπ ∈ hierRegionVarSet d B (h + 1) p.region := by
          simp only [hierRegionVarSet, Finset.mem_filter, Finset.mem_univ, true_and, vπ,
            Equiv.symm_apply_apply]
          exact ⟨by dsimp [ℓ]; omega, p.region_nonempty, Finset.Subset.refl _⟩
        rw [hagree vπ hvπ_mem, hσ_sel π, ite_eq_right hne, map_zero, zero_mul]

/-- **All-Partition Full-Rank Theorem for `ryHierarchyPoly F d B`
(`ryHierarchyPoly_hasAllPartitionFullRank`):**
Over every field `F`, for every `d : Nat` and `B ≥ 1`, `ryHierarchyPoly F d B` satisfies
`HasAllPartitionFullRank (hierXEmb d B) (hierXInv d B)` on all `2 * B ^ (d + 2)` primary variables:
under every balanced bipartition `(Y, Z)`, a `{0, 1}` selector assignment specializes
`ryHierarchyPoly F d B` to exact partial-derivative matrix rank `2 ^ (B ^ (d + 2))`. -/
theorem ryHierarchyPoly_hasAllPartitionFullRank (F : Type) [Field F] (d B : Nat) (hB : 1 ≤ B) :
    HasAllPartitionFullRank (hierXEmb d B) (hierXInv d B) (ryHierarchyPoly F d B) := by
  classical
  let m := B ^ (d + 2)
  have hm1 : 1 ≤ m := Nat.one_le_pow (d + 2) B hB
  refine ⟨hierXInv_hierXEmb d B, hierXEmb_of_hierXInv_some d B, fun {Y Z} hdisj hcov hY hZ => ?_⟩
  obtain ⟨t, htv, htlo, hthi, htpairs, htcol⟩ := exists_balanced_ncmTree (m := m) hcov hY
  let pFull : StructPiece m := StructPiece.tree t htv (by omega)
  have hpFull_reg : pFull.region = Region.full m := by
    dsimp only [pFull, StructPiece.region, Region.interval, Region.full]
    ext <;> simp [htlo, hthi]
  have hpFull_sz : pFull.pairs ≤ B ^ (d + 2) := by
    change t.pairs ≤ B ^ (d + 2); omega
  obtain ⟨σ, _, hσ_eval⟩ :=
    exists_hier_assign_for_piece F hB (d + 1) (le_refl _) pFull hpFull_sz
  refine ⟨σ, ?_⟩
  have hev : MvPolynomial.eval₂ MvPolynomial.C (projSubst (hierXInv d B) σ)
      (ryHierarchyPoly F d B) =
      (t.edges.map fun e => MvPolynomial.X e.1 + MvPolynomial.X e.2).prod := by
    have h1 := hσ_eval σ (fun _ _ => rfl)
    have hgate : hierSumGate d B (d + 1) (le_refl _) pFull.region =
        (ryHierarchyCirc F d B).output := by
      rw [hpFull_reg]; rfl
    rw [hgate] at h1
    exact h1
  rw [hev]
  -- Orient each matched edge `(a, b) ∈ t.edges` into `(y k, z k) ∈ Y × Z` and apply
  -- `sumPairProd_partMatrix_rank_eq`.
  have hlen : t.edges.length = m := by rw [t.edges_length, htpairs]
  let y : Fin m → Fin (2 * m) := fun k =>
    let e := t.edges[k.val]'(by omega)
    if e.1 ∈ Y then e.1 else e.2
  let z : Fin m → Fin (2 * m) := fun k =>
    let e := t.edges[k.val]'(by omega)
    if e.1 ∈ Y then e.2 else e.1
  have hy_mem : ∀ k : Fin m, y k ∈ Y := fun k => by
    have hmem : t.edges[k.val]'(by omega) ∈ t.edges := List.getElem_mem _
    rcases htcol _ hmem with ⟨h1, _⟩ | ⟨_, h2⟩
    · simp [y, h1]
    · by_cases hY1 : (t.edges[k.val]'(by omega)).1 ∈ Y
      · simp [y, hY1]
      · simp [y, hY1, h2]
  have hz_mem : ∀ k : Fin m, z k ∈ Z := fun k => by
    have hmem : t.edges[k.val]'(by omega) ∈ t.edges := List.getElem_mem _
    rcases htcol _ hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [z, h1, h2]
    · have hnot : (t.edges[k.val]'(by omega)).1 ∉ Y := Finset.disjoint_right.mp hdisj h1
      simp [z, hnot, h1]
  have hpd := (t.edges_valid htv).1
  have hpd_get : ∀ i j : Fin m, i ≠ j →
      Disjoint ({(t.edges[i.val]'(by omega)).1, (t.edges[i.val]'(by omega)).2} : Finset (Fin (2 * m)))
        ({(t.edges[j.val]'(by omega)).1, (t.edges[j.val]'(by omega)).2} : Finset (Fin (2 * m))) := by
    intro i j hij
    have hlt_or : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun h => hij (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpd) i.val j.val (by omega) (by omega) hlt
    · exact ((List.pairwise_iff_getElem.mp hpd) j.val i.val (by omega) (by omega) hlt).symm
  have hy_inj : Function.Injective y := by
    intro i j hij
    by_contra hne
    have hd := hpd_get i j hne
    have h1 : y i ∈ ({(t.edges[i.val]'(by omega)).1, (t.edges[i.val]'(by omega)).2} :
        Finset (Fin (2 * m))) := by dsimp [y]; split_ifs <;> simp
    have h2 : y j ∈ ({(t.edges[j.val]'(by omega)).1, (t.edges[j.val]'(by omega)).2} :
        Finset (Fin (2 * m))) := by dsimp [y]; split_ifs <;> simp
    exact Finset.disjoint_left.mp hd h1 (hij ▸ h2)
  have hz_inj : Function.Injective z := by
    intro i j hij
    by_contra hne
    have hd := hpd_get i j hne
    have h1 : z i ∈ ({(t.edges[i.val]'(by omega)).1, (t.edges[i.val]'(by omega)).2} :
        Finset (Fin (2 * m))) := by dsimp [z]; split_ifs <;> simp
    have h2 : z j ∈ ({(t.edges[j.val]'(by omega)).1, (t.edges[j.val]'(by omega)).2} :
        Finset (Fin (2 * m))) := by dsimp [z]; split_ifs <;> simp
    exact Finset.disjoint_left.mp hd h1 (hij ▸ h2)
  have hYimg : Finset.univ.image y = Y := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hy_mem k
    · rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin, hY]
  have hZimg : Finset.univ.image z = Z := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact hz_mem k
    · rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin, hZ]
  have hprod_eq : (t.edges.map fun e => (MvPolynomial.X e.1 + MvPolynomial.X e.2 :
        MvPolynomial (Fin (2 * m)) F)).prod = sumPairProdPoly y z := by
    unfold sumPairProdPoly
    have hfin : (List.finRange m).toFinset = (Finset.univ : Finset (Fin m)) := by ext k; simp
    rw [← hfin, List.prod_toFinset _ (List.nodup_finRange m)]
    congr 1
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_finRange]
    dsimp only [y, z]
    split_ifs <;> [rfl; exact add_comm _ _]
  rw [hprod_eq]
  exact sumPairProd_partMatrix_rank_eq hdisj hy_inj hz_inj hYimg hZimg

/-! ## Section 4: Strict Constant-Depth Multilinear Hierarchy & Base Depth-2 Separation -/

/-- **Quantitative Exponential Constant-Depth Separation (`ry_constDepth_multilin_hierarchy`):**
For every field `F`, every product depth `d : Nat`, and every scale parameter `s ≥ 2` satisfying
`33 * ryA (s ^ ((d + 1) * (d + 2))) d ≤ s ^ (d + 2)`, setting `B = s ^ (d + 1)` and
`N = ryHierVars d B`:
1. `N ≤ (2 * B) ^ ((d + 2) * (32 * B + 5))`,
2. `ryHierarchyCirc F d B` computes `ryHierarchyPoly F d B` in **product depth `d + 2`** (depth
   `2 * d + 5`) with size `≤ (8 * B + 8) * N ≤ 16 * (N + 2) ^ 2`, while
3. every alternating syntactically multilinear circuit `C` of **product depth `≤ d + 1`**
   computing `ryHierarchyPoly F d B` satisfies `2 ^ (s ^ (d + 2) / 33) ≤ C.size + 1`. -/
theorem ry_constDepth_multilin_hierarchy (F : Type) [Field F] (d s : Nat) (hs : 2 ≤ s)
    (hscale : 33 * ryA (s ^ ((d + 1) * (d + 2))) d ≤ s ^ (d + 2)) :
    let B := s ^ (d + 1)
    let N := ryHierVars d B
    N ≤ (2 * B) ^ ((d + 2) * (32 * B + 5)) ∧
    ((ryHierarchyCirc F d B).eval = ryHierarchyPoly F d B ∧
      (ryHierarchyCirc F d B).prodDepth (ryHierarchyCirc F d B).output = d + 2 ∧
      (ryHierarchyCirc F d B).size ≤ (8 * B + 8) * N ∧
      (ryHierarchyCirc F d B).size ≤ 16 * (N + 2) ^ 2) ∧
    ∀ (C : MultilinAC0Circuit F N), C.prodDepth C.output ≤ d + 1 →
      C.eval = ryHierarchyPoly F d B →
      2 ^ (s ^ (d + 2) / 33) ≤ C.size + 1 := by
  let B := s ^ (d + 1)
  have hB2 : 2 ≤ B := by
    have : 2 ^ 1 ≤ s ^ (d + 1) :=
      (Nat.pow_le_pow_left hs 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
    simpa using this
  have hB1 : 1 ≤ B := by omega
  have hsp := ryHierarchyCirc_spec F d B hB1
  refine ⟨ryHierVars_le d B hB2, ⟨hsp.1, hsp.2.1, hsp.2.2.2.1, hsp.2.2.2.2⟩,
    fun C hpd heval => ?_⟩
  have hm_eq : B ^ (d + 2) = s ^ ((d + 1) * (d + 2)) := (Nat.pow_mul s (d + 1) (d + 2)).symm
  let r := s ^ (d + 2) / 33
  have hAr : ryA (B ^ (d + 2)) d ≤ r := by
    rw [hm_eq]
    dsimp only [r]
    have hdiv := Nat.div_le_div_right (c := 33) hscale
    rwa [Nat.mul_div_cancel_left _ (by decide : 0 < 33)] at hdiv
  have hroot : 3 * (11 * r) ^ (d + 1) ≤ B ^ (d + 2) := by
    have h33 : 33 * r ≤ s ^ (d + 2) := Nat.mul_div_le _ 33
    have h11 : 3 * (11 * r) ^ (d + 1) ≤ (33 * r) ^ (d + 1) := by
      have hsplit : (33 * r) ^ (d + 1) = 3 ^ (d + 1) * (11 * r) ^ (d + 1) := by
        rw [show 33 * r = 3 * (11 * r) by ring, Nat.mul_pow]
      rw [hsplit]
      have h3p : 3 ≤ 3 ^ (d + 1) := by
        have : 3 ^ 1 ≤ 3 ^ (d + 1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
        simpa using this
      exact Nat.mul_le_mul_right _ h3p
    calc 3 * (11 * r) ^ (d + 1)
        ≤ (33 * r) ^ (d + 1) := h11
      _ ≤ (s ^ (d + 2)) ^ (d + 1) := Nat.pow_le_pow_left h33 (d + 1)
      _ = s ^ ((d + 2) * (d + 1)) := (Nat.pow_mul s (d + 2) (d + 1)).symm
      _ = B ^ (d + 2) := by rw [hm_eq, Nat.mul_comm]
  exact ry_constDepth_multilin_exp_lb
    (ryHierarchyPoly_hasAllPartitionFullRank F d B hB1) hAr hroot C hpd heval

/-- **Strict Constant-Depth Multilinear Hierarchy (`ry_strict_constDepth_hierarchy`):**
Over every field `F`, for every product depth `d : Nat` and every polynomial bound
`c * (N + 2) ^ k`, there exists `B ≥ 2` such that `N := ryHierVars d B` and
`P := ryHierarchyPoly F d B` are computed in product depth `d + 2` with quadratic size
`≤ 16 * (N + 2) ^ 2`, yet EVERY product-depth-`(d + 1)` alternating syntactically multilinear
circuit computing `P` has size strictly exceeding `c * (N + 2) ^ k`. -/
theorem ry_strict_constDepth_hierarchy (F : Type) [Field F] (d c k : Nat) :
    ∃ B : Nat, 2 ≤ B ∧
      let N := ryHierVars d B
      (∃ C_hi : MultilinAC0Circuit F N,
        C_hi.prodDepth C_hi.output = d + 2 ∧
        C_hi.size ≤ 16 * (N + 2) ^ 2 ∧
        C_hi.eval = ryHierarchyPoly F d B) ∧
      ∀ (C_lo : MultilinAC0Circuit F N),
        C_lo.prodDepth C_lo.output ≤ d + 1 →
        C_lo.eval = ryHierarchyPoly F d B →
        c * (N + 2) ^ k < C_lo.size := by
  let D := (d + 2) * (d + 1)
  let K0 := 33 * ((Nat.log 2 (c + 1) + 4) + 37 * k * (d + 2) * (d + 2) + 20 * D + 20)
  obtain ⟨L0, hL0⟩ := exists_poly_le_two_pow K0 1
  let L := max 4 L0
  let s := 2 ^ L
  have hs2 : 2 ≤ s := by
    have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    simpa [s] using this
  have hK0_le_s : K0 * (L + 2) ≤ s := by
    have := hL0 L (le_max_right 4 L0)
    simpa [s] using this
  let B := s ^ (d + 1)
  have hB2 : 2 ≤ B := by
    have : 2 ^ 1 ≤ s ^ (d + 1) :=
      (Nat.pow_le_pow_left hs2 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
    simpa [B] using this
  have hB1 : 1 ≤ B := by omega
  -- Bound `ryA (s ^ ((d+1)*(d+2))) d` linearly in `L`.
  have hryA_le : ryA (s ^ ((d + 1) * (d + 2))) d ≤ D * L + d + 10 := by
    unfold ryA
    have h1 : 2 * s ^ ((d + 1) * (d + 2)) + 1 < 2 ^ (D * L + 2) := by
      have hpow : s ^ ((d + 1) * (d + 2)) = 2 ^ (D * L) := by
        dsimp only [s, D]; rw [← Nat.pow_mul]; congr 1; ring
      rw [hpow]
      have h2 : 2 ^ (D * L + 2) = 4 * 2 ^ (D * L) := by rw [Nat.pow_add]; ring
      have hpos : 1 ≤ 2 ^ (D * L) := Nat.one_le_pow _ 2 (by decide)
      omega
    have hlog1 : Nat.log 2 (2 * s ^ ((d + 1) * (d + 2)) + 1) < D * L + 2 :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr h1
    have hlog2 : Nat.log 2 (d + 2) ≤ d + 2 :=
      Nat.log_le_self 2 (d + 2)
    omega
  have hscale : 33 * ryA (s ^ ((d + 1) * (d + 2))) d ≤ s ^ (d + 2) := by
    have h1 : 33 * ryA (s ^ ((d + 1) * (d + 2))) d ≤ K0 * (L + 2) := by
      have hD : 1 ≤ D := Nat.mul_pos (by omega) (by omega)
      have hdD : d ≤ D := by
        have : (d + 2) * 1 ≤ (d + 2) * (d + 1) := Nat.mul_le_mul_left _ (by omega)
        dsimp only [D]; omega
      have hinner : ryA (s ^ ((d + 1) * (d + 2))) d ≤ (20 * D + 20) * (L + 2) := by
        have hexp : (20 * D + 20) * (L + 2) = 20 * D * L + 40 * D + 20 * L + 40 := by ring
        have hDL : D * L ≤ 20 * D * L := Nat.mul_le_mul_right L (by omega)
        omega
      have hK : 33 * (20 * D + 20) ≤ K0 := by
        dsimp only [K0]
        apply Nat.mul_le_mul_left 33
        omega
      calc 33 * ryA (s ^ ((d + 1) * (d + 2))) d
          ≤ 33 * ((20 * D + 20) * (L + 2)) := Nat.mul_le_mul_left 33 hinner
        _ = (33 * (20 * D + 20)) * (L + 2) := by ring
        _ ≤ K0 * (L + 2) := Nat.mul_le_mul_right (L + 2) hK
    have hs_le : s ≤ s ^ (d + 2) := by
      have : s ^ 1 ≤ s ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    exact h1.trans (hK0_le_s.trans hs_le)
  have hhier := ry_constDepth_multilin_hierarchy F d s hs2 hscale
  refine ⟨B, hB2, ⟨ryHierarchyCirc F d B, hhier.2.1.2.1, hhier.2.1.2.2.2, hhier.2.1.1⟩,
    fun C_lo hpd heval => ?_⟩
  have hlb := hhier.2.2 C_lo hpd heval
  -- Show `c * (ryHierVars d B + 2) ^ k + 1 < 2 ^ (s ^ (d + 2) / 33)`.
  let N := ryHierVars d B
  have hN_pow : N + 2 ≤ 2 ^ ((d + 2) * (32 * B + 5) * ((d + 1) * L + 1) + 2) := by
    have h1 : N ≤ (2 * B) ^ ((d + 2) * (32 * B + 5)) := hhier.1
    have h2B : 2 * B = 2 ^ ((d + 1) * L + 1) := by
      dsimp only [B, s]
      rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_comm]
      congr 1; ring
    have h2 : N ≤ 2 ^ ((d + 2) * (32 * B + 5) * ((d + 1) * L + 1)) := by
      calc N ≤ (2 * B) ^ ((d + 2) * (32 * B + 5)) := h1
        _ = (2 ^ ((d + 1) * L + 1)) ^ ((d + 2) * (32 * B + 5)) := by rw [h2B]
        _ = 2 ^ ((d + 2) * (32 * B + 5) * ((d + 1) * L + 1)) := by
            rw [← Nat.pow_mul, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ ((d + 2) * (32 * B + 5) * ((d + 1) * L + 1)) :=
      Nat.one_le_pow _ 2 (by decide)
    have h4 : 2 ^ ((d + 2) * (32 * B + 5) * ((d + 1) * L + 1) + 2) =
        4 * 2 ^ ((d + 2) * (32 * B + 5) * ((d + 1) * L + 1)) := by
      rw [Nat.pow_add]; ring
    omega
  have hlogN2 : Nat.log 2 (N + 2) ≤ (d + 2) * (32 * B + 5) * ((d + 1) * L + 1) + 2 := by
    have hlt : N + 2 < 2 ^ ((d + 2) * (32 * B + 5) * ((d + 1) * L + 1) + 3) := by
      have h2 : 2 ^ ((d + 2) * (32 * B + 5) * ((d + 1) * L + 1) + 3) =
          2 * 2 ^ ((d + 2) * (32 * B + 5) * ((d + 1) * L + 1) + 2) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ ((d + 2) * (32 * B + 5) * ((d + 1) * L + 1) + 2) :=
        Nat.one_le_pow _ 2 (by decide)
      omega
    have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr hlt
    omega
  have hlog_poly : Nat.log 2 (c * (N + 2) ^ k + 1) + 1 ≤ s ^ (d + 2) / 33 := by
    have h1 := log_mul_pow_le c k N
    have hterm : (d + 2) * (32 * B + 5) * ((d + 1) * L + 1) + 3 ≤
        37 * (d + 2) * (d + 2) * B * (L + 2) := by
      have h32 : 32 * B + 5 ≤ 37 * B := by omega
      have hL1 : (d + 1) * L + 1 ≤ (d + 2) * (L + 1) := by
        have : (d + 2) * (L + 1) = (d + 1) * L + L + d + 2 := by ring
        omega
      have hmain : (d + 2) * (32 * B + 5) * ((d + 1) * L + 1) ≤
          (d + 2) * (37 * B) * ((d + 2) * (L + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h32) hL1
      have hre : (d + 2) * (37 * B) * ((d + 2) * (L + 1)) =
          37 * (d + 2) * (d + 2) * B * (L + 1) := by ring
      have hplus : 37 * (d + 2) * (d + 2) * B * (L + 2) =
          37 * (d + 2) * (d + 2) * B * (L + 1) + 37 * (d + 2) * (d + 2) * B := by ring
      have hbig : 3 ≤ 37 * (d + 2) * (d + 2) * B := by
        have : 37 * 2 * 2 * 2 ≤ 37 * (d + 2) * (d + 2) * B := by
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 37 (by omega)) (by omega)) hB2
        omega
      omega
    have h33_le : 33 * (Nat.log 2 (c * (N + 2) ^ k + 1) + 1) ≤ s ^ (d + 2) := by
      have hs_eq : s ^ (d + 2) = B * s := by
        dsimp only [B]; rw [Nat.pow_succ]
      have hA : Nat.log 2 (c + 1) + 2 ≤ (Nat.log 2 (c + 1) + 4) * (L + 2) * B := by
        have h1' : Nat.log 2 (c + 1) + 2 ≤ Nat.log 2 (c + 1) + 4 := by omega
        have h2' : 1 ≤ (L + 2) * B := Nat.mul_pos (by omega) hB1
        calc Nat.log 2 (c + 1) + 2 ≤ (Nat.log 2 (c + 1) + 4) * 1 := by omega
          _ ≤ (Nat.log 2 (c + 1) + 4) * ((L + 2) * B) := Nat.mul_le_mul_left _ h2'
          _ = (Nat.log 2 (c + 1) + 4) * (L + 2) * B := by ring
      have hBterm : k * (Nat.log 2 (N + 2) + 1) ≤
          37 * k * (d + 2) * (d + 2) * (L + 2) * B := by
        have hk := Nat.mul_le_mul_left k (show Nat.log 2 (N + 2) + 1 ≤
          37 * (d + 2) * (d + 2) * B * (L + 2) by omega)
        have hre : k * (37 * (d + 2) * (d + 2) * B * (L + 2)) =
            37 * k * (d + 2) * (d + 2) * (L + 2) * B := by ring
        omega
      have hsum : 33 * (Nat.log 2 (c * (N + 2) ^ k + 1) + 1) ≤ K0 * (L + 2) * B := by
        have hsum0 : Nat.log 2 (c * (N + 2) ^ k + 1) + 1 ≤
            ((Nat.log 2 (c + 1) + 4) + 37 * k * (d + 2) * (d + 2)) * (L + 2) * B := by
          have : ((Nat.log 2 (c + 1) + 4) + 37 * k * (d + 2) * (d + 2)) * (L + 2) * B =
              (Nat.log 2 (c + 1) + 4) * (L + 2) * B +
              37 * k * (d + 2) * (d + 2) * (L + 2) * B := by ring
          omega
        have hK : 33 * ((Nat.log 2 (c + 1) + 4) + 37 * k * (d + 2) * (d + 2)) ≤ K0 := by
          dsimp only [K0]
          apply Nat.mul_le_mul_left 33
          omega
        calc 33 * (Nat.log 2 (c * (N + 2) ^ k + 1) + 1)
            ≤ 33 * (((Nat.log 2 (c + 1) + 4) + 37 * k * (d + 2) * (d + 2)) * (L + 2) * B) :=
              Nat.mul_le_mul_left 33 hsum0
          _ = 33 * ((Nat.log 2 (c + 1) + 4) + 37 * k * (d + 2) * (d + 2)) * (L + 2) * B := by ring
          _ ≤ K0 * (L + 2) * B :=
              Nat.mul_le_mul_right B (Nat.mul_le_mul_right (L + 2) hK)
      calc 33 * (Nat.log 2 (c * (N + 2) ^ k + 1) + 1)
          ≤ K0 * (L + 2) * B := hsum
        _ ≤ s * B := Nat.mul_le_mul_right B hK0_le_s
        _ = B * s := Nat.mul_comm _ _
        _ = s ^ (d + 2) := hs_eq.symm
    have hdiv := Nat.div_le_div_right (c := 33) h33_le
    rwa [Nat.mul_div_cancel_left _ (by decide : 0 < 33)] at hdiv
  have hgt : c * (N + 2) ^ k + 1 < 2 ^ (s ^ (d + 2) / 33) := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (c * (N + 2) ^ k + 1)
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) hlog_poly)
  dsimp only [N] at hgt
  omega

/-- **Separation of Constant-Depth Multilinear Circuits from `MultilinearCircuit_poly` and `VP`
(`ry_constDepth_sep_from_multilinCirc_and_vp`):**
Over every field `F`:
1. `razWitnessFamily F ∈ MultilinearCircuit_poly` (size `≤ 20 * m ^ 3 + 3`) and
   `detFamily F ∈ VP`, yet
2. for every fixed product depth `d + 1` and polynomial bound `c * (m + 2) ^ k`, both
   `razWitnessPoly F m` and `detPoly F (2 * m)` (as well as `permPoly F (2 * m)`) require
   constant-depth alternating syntactically multilinear circuit size strictly exceeding
   `c * (m + 2) ^ k` for all sufficiently large `m`. -/
theorem ry_constDepth_sep_from_multilinCirc_and_vp (F : Type) [Field F] :
    (InMultilinearCircuitPoly F (razWitnessFamily F) ∧
      PNP.IdealProofSystem.InVP F (detFamily F) ∧
      PNP.IdealProofSystem.InVNP F (PNP.IdealProofSystem.permanentFamily F)) ∧
    ∀ d c k : Nat, ∃ m₀ : Nat, ∀ m : Nat, m₀ ≤ m →
      (∀ C : MultilinAC0Circuit F (razVars m),
        C.prodDepth C.output ≤ d + 1 → C.eval = razWitnessPoly F m → c * (m + 2) ^ k < C.size) ∧
      (∀ C : MultilinAC0Circuit F ((2 * m) * (2 * m)),
        C.prodDepth C.output ≤ d + 1 → C.eval = detPoly F (2 * m) → c * (m + 2) ^ k < C.size) ∧
      (∀ C : MultilinAC0Circuit F ((2 * m) * (2 * m)),
        C.prodDepth C.output ≤ d + 1 → C.eval = permPoly F (2 * m) → c * (m + 2) ^ k < C.size) := by
  refine ⟨⟨razWitnessFamily_inMultilinearCircuitPoly F, detFamily_inVP F,
      PNP.IdealProofSystem.permanent_in_vnp F⟩, fun d c k => ?_⟩
  obtain ⟨m₀, hm₀⟩ := ry_constDepth_superpoly_lb d c k
  refine ⟨m₀, fun m hm => ⟨?_, ?_, ?_⟩⟩
  · intro C hpd heval
    exact hm₀ m hm F (razWitnessPoly_hasAllPartitionFullRank F m) C hpd heval
  · intro C hpd heval
    have h := hm₀ (2 * m / 2) (by omega) F (detPoly_hasAllPartitionFullRank F (2 * m)) C hpd heval
    simpa [show 2 * m / 2 = m by omega] using h
  · intro C hpd heval
    have h := hm₀ (2 * m / 2) (by omega) F (permPoly_hasAllPartitionFullRank F (2 * m)) C hpd heval
    simpa [show 2 * m / 2 = m by omega] using h

/-- A `ΣΠ` depth-2 multilinear representation of a polynomial `P : MvPolynomial (Fin n) F` with
`terms.length` multilinear monomials `c * ∏_{i ∈ S} X_i`. -/
structure SigmaPiMultilinRep (F : Type) [CommSemiring F] (n : Nat) where
  -- List of `(scalar, variable subset)` monomial terms.
  terms : List (F × Finset (Fin n))

/-- Formal polynomial evaluated by a `SigmaPiMultilinRep F n`. -/
noncomputable def SigmaPiMultilinRep.eval {F : Type} [CommSemiring F] {n : Nat}
    (M : SigmaPiMultilinRep F n) : MvPolynomial (Fin n) F :=
  (M.terms.map fun p => MvPolynomial.C p.1 * ∏ i ∈ p.2, MvPolynomial.X i).sum

private theorem monomial_partMatrix_rank_le_one {F : Type} [Field F] {n : Nat}
    {Y Z : Finset (Fin n)} (hdisj : Disjoint Y Z) (c : F) (S : Finset (Fin n)) :
    (partMatrix Y Z (MvPolynomial.C c * ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) F))).rank ≤
      1 := by
  classical
  rw [← MvPolynomial.smul_eq_C_mul]
  refine (partMatrix_rank_smul_le Y Z c _).trans ?_
  induction S using Finset.induction with
  | empty =>
      simp only [Finset.prod_empty]
      have h0 := blockProd_rank_le_two_pow_sum_min Y Z
        (P := ({ blocks := [], pairwiseDisjoint := List.Pairwise.nil,
                 supported := fun _ h => False.elim (List.not_mem_nil h) } : BlockProd F n))
      simpa [BlockProd.eval] using h0
  | insert a S ha ih =>
      rw [Finset.prod_insert ha]
      have hd : Disjoint ({a} : Finset (Fin n)) S := Finset.disjoint_singleton_left.mpr ha
      have hdep1 : DependsOnlyOn (MvPolynomial.X a : MvPolynomial (Fin n) F)
          ({a} : Finset (Fin n)) :=
        dependsOnlyOn_X (R := F) (Finset.mem_singleton_self a)
      have hdep2 : DependsOnlyOn (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) F)) S := by
        clear * -
        induction S using Finset.induction with
        | empty => simpa using dependsOnlyOn_C (1 : F) (∅ : Finset (Fin n))
        | insert b S' hb ihS =>
            rw [Finset.prod_insert hb]
            have h1 := dependsOnlyOn_X (R := F) (Finset.mem_insert_self b S')
            have h2 := dependsOnlyOn_mono (Finset.subset_insert b S') ihS
            simpa using dependsOnlyOn_mul h1 h2
      rw [partMatrix_mul_rank_eq Y Z ({a} : Finset (Fin n)) S _ _ hdep1 hdep2 hd]
      have hX1 : (partMatrix Y Z (MvPolynomial.X a : MvPolynomial (Fin n) F)).rank ≤ 1 := by
        have hbp := blockProd_rank_le_two_pow_sum_min Y Z
          (P := ({ blocks := [({a}, MvPolynomial.X a)],
                   pairwiseDisjoint := List.pairwise_singleton _ _,
                   supported := fun p hp => by
                     simp only [List.mem_singleton] at hp; subst hp
                     exact dependsOnlyOn_X (R := F) (Finset.mem_singleton_self a) } : BlockProd F n))
        have hmin0 : min (Y ∩ ({a} : Finset (Fin n))).card (Z ∩ ({a} : Finset (Fin n))).card = 0 := by
          by_cases haY : a ∈ Y
          · have haZ : a ∉ Z := Finset.disjoint_left.mp hdisj haY
            have hZ0 : Z ∩ ({a} : Finset (Fin n)) = ∅ := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
              rintro ⟨hx, rfl⟩; exact haZ hx
            simp [hZ0]
          · have hY0 : Y ∩ ({a} : Finset (Fin n)) = ∅ := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
              rintro ⟨hx, rfl⟩; exact haY hx
            simp [hY0]
        simpa [BlockProd.eval, hmin0] using hbp
      calc (partMatrix Y Z (MvPolynomial.X a : MvPolynomial (Fin n) F)).rank *
            (partMatrix Y Z (∏ i ∈ S, MvPolynomial.X i)).rank
          ≤ 1 * 1 := Nat.mul_le_mul hX1 ih
        _ = 1 := rfl

/-- **Base Depth-2 Separation (`ry_base_depth2_piSigma_vs_sigmaPi`):**
Over every field `F` and every `m : Nat`, `canonicalPairProdCircuit F m` computes
`∏ k : Fin m, (X (2 * k) + X (2 * k + 1))` as a depth-2 (`ΠΣ`, `prodDepth = 1`) syntactically
multilinear circuit of linear size `6 * m + 1`, whereas every `ΣΠ` multilinear monomial sum
computing the same polynomial requires at least `2 ^ m` terms. -/
theorem ry_base_depth2_piSigma_vs_sigmaPi (F : Type) [Field F] (m : Nat) :
    ((canonicalPairProdCircuit F m).depth (canonicalPairProdCircuit F m).output = 2 ∧
      (canonicalPairProdCircuit F m).prodDepth (canonicalPairProdCircuit F m).output = 1 ∧
      (canonicalPairProdCircuit F m).size = 6 * m + 1) ∧
    ∀ M : SigmaPiMultilinRep F (2 * m),
      M.eval = (canonicalPairProdCircuit F m).eval → 2 ^ m ≤ M.terms.length := by
  have hsp := canonicalPairProdCircuit_spec F m
  refine ⟨⟨hsp.2.1, hsp.2.2.1, hsp.2.2.2⟩, fun M hMeval => ?_⟩
  classical
  let y : Fin m → Fin (2 * m) := fun k => ⟨2 * k.val, by omega⟩
  let z : Fin m → Fin (2 * m) := fun k => ⟨2 * k.val + 1, by omega⟩
  let Y : Finset (Fin (2 * m)) := Finset.univ.image y
  let Z : Finset (Fin (2 * m)) := Finset.univ.image z
  have hy : Function.Injective y := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [y] at this; omega)
  have hz : Function.Injective z := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [z] at this; omega)
  have hdisj : Disjoint Y Z := by
    rw [Finset.disjoint_left]
    intro x hxY hxZ
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxY
    obtain ⟨b, _, hEq⟩ := Finset.mem_image.mp hxZ
    have := congrArg Fin.val hEq; dsimp [y, z] at this; omega
  have hfull : (partMatrix Y Z M.eval).rank = 2 ^ m := by
    rw [hMeval, hsp.1]
    exact sumPairProd_partMatrix_rank_eq hdisj hy hz rfl rfl
  have hrank_le : (partMatrix Y Z M.eval).rank ≤ M.terms.length := by
    unfold SigmaPiMultilinRep.eval
    refine (partMatrix_rank_list_sum_le Y Z _).trans ?_
    rw [List.map_map]
    have haux : ∀ l : List (F × Finset (Fin (2 * m))),
        (l.map fun p => (partMatrix Y Z (MvPolynomial.C p.1 * ∏ i ∈ p.2, MvPolynomial.X i)).rank).sum ≤
          l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := monomial_partMatrix_rank_le_one (F := F) hdisj a.1 a.2
          omega
    exact haux M.terms
  omega

end PNP.RazYehudayoffExpLBAndHierarchy
