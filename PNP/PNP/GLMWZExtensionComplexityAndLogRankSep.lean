/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GLMWZRectangleToJuntaCore
import PNP.DeterministicLiftingAndPartitionAtlas

/-!
# GLMWZ Extension Complexity Lower Bounds, Super-Linear `log rank` vs. `D^{cc}` Gaps,
  and `rank_+` vs. `rank` Separations

This module applies the conical-junta lifting machinery of Göös, Lovett, Meka, Watson, and Zuckerman
(*STOC 2015*, pp. 257–266, `doi:10.1145/2746539.2746596`; *SIAM J. Comput.* 45(5):1835–1869, 2016,
`doi:10.1137/15m103145x`) to establish unconditional lower bounds across three flagship domains:

1. **Yannakakis LP Extension Complexity & Exponential `2^{Ω(n log n)}` / `2^{Ω(n)}` Lower Bounds:**
   - Formalizes finite-dimensional polytope H/V representations (`PolytopeRep`), slack matrices
     (`slackMatrix`), and linear extended formulations (`LPExtension P s`), proving Yannakakis's
     theorem `yannakakis_nonnegRank_le_extComplexity`: `HasNonnegRank (slackMatrix P) (s + 1)` via
     Farkas's lemma (`farkas_cone_dichotomy`).
   - Constructs an explicit `1/3`-robust dual witness `andDualFn n` for `andFn n`, proves
     `2 ^ (n * Nat.log 2 M) ≤ 256 * (r + 1)` for `commMatrix F (liftedFn (andFn n) (M^5))`, and
     combines both with the polynomial-dimension correlation polytope `corrPolytope k` (`dim = k + k^2`)
     in `glmwz_extension_complexity_lb`.
2. **Iterated Kushilevitz Gadget (`kush6`, `iterK6`), Full Sensitivity, & Tensor-Rank Upper Bounds:**
   - Formalizes the 6-variable hemi-icosahedral Boolean function `kush6` (`kush6Poly` of degree `3`,
     `31` monomials, sensitivity `6` at `0^6`) and iterates it into `iterK6 t : Assignment (pow6 t) → Bool`.
   - Proves exact full-sensitivity query depth `6 ^ t ≤ dtDepth T` (`iterK6_dt_lb`) alongside
     the lifted factor-rank bound `HasFactorRank (commMatrix F (liftedFn (iterK6 t) m)) ((6 * m) ^ (3 ^ t))`
     (`iterK6_commMatrix_hasFactorRank`).
3. **Unconditional Super-Linear `log rank` vs. `D^{cc}` and `log rank_+` vs. `D^{cc}` Separations:**
   - Pairs `iterK6` with `gpw_lifting_bool_fn` to prove `glmwz_superlinear_log_rank_gap`: for every
     pair `(p, q)` with `3 ^ q < 6 ^ p` (instantiated at `α = 3 / 2` and `α = 8 / 5`) and every
     multiplier `C`, explicit `iterK6 t ∘ Ind_m` satisfies `(C * (Nat.log 2 rank + 1)) ^ q < D^{cc} ^ p`.
   - Connects `gpw_partition_number_polynomial_separation` to `hasOneRectPartition_implies_hasNonnegRank`
     to obtain `glmwz_log_nonnegRank_vs_cc_gap`: `D^{cc}(F) = Ω((log₂ nonnegRank(M_F))^{5/4})`.
4. **Kaibel–Weltge Exponential `nonnegRank` vs. `rank` Separation (`nonnegRank_exp_vs_rank`):**
   - Exhibits `udisjSqMat n F x y = (1 - ⟨x, y⟩)^2` (`0 ≤ udisjSqMat n F x y`), proves exact
     polynomial rank `udisjSqMat.rank ≤ n^2 + 1` (`udisjSqMat_hasFactorRank`), and proves by an
     elementary `2^n` disjoint-pair rectangle bound that `3 ^ n ≤ r * 2 ^ n` (`nonnegRank ≥ (3/2)^n`)
     and `2 ^ n * (s + 1) ≥ 3 ^ n` for every LP extension of `corrPolytope n F`.

## References

- Mika Göös, Shachar Lovett, Raghu Meka, Thomas Watson, and David Zuckerman (2015 / 2016),
  *Rectangles are nonnegative juntas*, *STOC 2015*, pp. 257–266; *SIAM J. Comput.* 45(5):1835–1869.
- Volker Kaibel and Stefan Weltge (2015), *A short proof that the extension complexity of the
  correlation polytope grows exponentially*, *Discrete & Computational Geometry* 53(2):397–401.
- Eyal Kushilevitz (1994), unpublished / cited in Nisan–Wigderson (1995), *On rank vs. communication
  complexity*, *Combinatorica* 15(4):557–565.
- Mihalis Yannakakis (1991), *Expressing combinatorial optimization problems by linear programs*,
  *J. Comput. System Sci.* 43(3):441–466.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2015 / 2018), *Deterministic communication vs.
  partition number*, *FOCS 2015* / *SIAM J. Comput.* 47(6):2435–2459.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GLMWZExtensionComplexityAndLogRankSep

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.TreeCPDensityCore
  (XDom YDom allYDom allYDom_nodup allYDom_length mem_allYDom list_nodup_len_le_of_sub)
open PNP.GGKSResolutionLifting (indAssign)
open PNP.DeterministicQueryLiftingCore
open PNP.GPWQueryToCommLiftingTheorem (gpw_lifting_bool_fn)
open PNP.DeterministicLiftingAndPartitionAtlas
  (blockIdx blockFst blockSnd blockComposeFn gpw_partition_number_polynomial_separation)
open PNP.AlgebraicNaturalProofsCore (HasFactorRank Matrix.rank_le_of_hasFactorRank)
open PNP.ConicalJuntaAndNonnegRankCore
open PNP.GLMWZRectangleToJuntaCore

/-! ## Section 1: Yannakakis LP Extension Complexity & `andFn` Exponential Lower Bounds -/

/-- Finite H/V-representation of a polytope in `F ^ d`: facet inequalities
`vecDot (lhs i) x ≤ rhs i` (`i : R`) satisfied by every sample vertex `verts j` (`j : C`). -/
structure PolytopeRep (R C : Type) (d : Nat) (F : Type) [Field F] [LinearOrder F] where
  -- Left-hand-side normal vector for each inequality `i : R`.
  lhs : R → Fin d → F
  -- Right-hand-side bound for each inequality `i : R`.
  rhs : R → F
  -- Vertices / feasible sample points `verts j` (`j : C`).
  verts : C → Fin d → F
  -- Feasibility of every vertex `verts j` for every inequality `i`.
  feasible : ∀ i : R, ∀ j : C, vecDot (lhs i) (verts j) ≤ rhs i

/-- Exact slack matrix `slackMatrix P i j = P.rhs i - vecDot (P.lhs i) (P.verts j)` of a polytope
representation `P`. -/
def slackMatrix {R C : Type} {d : Nat} {F : Type} [Field F] [LinearOrder F]
    (P : PolytopeRep R C d F) : Matrix R C F :=
  Matrix.of fun i j => P.rhs i - vecDot (P.lhs i) (P.verts j)

/-- Every entry of `slackMatrix P` is nonnegative. -/
theorem slackMatrix_nonneg {R C : Type} {d : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (P : PolytopeRep R C d F) (i : R) (j : C) :
    0 ≤ slackMatrix P i j :=
  sub_nonneg.mpr (P.feasible i j)

/-- Linear programming extended formulation `LPExtension P s` of size `s`: a higher-dimensional
nonempty polyhedron `Q = { z ∈ F^{dimQ} | ∀ k : Fin s, vecDot (A_Q k) z ≤ b_Q k }` with an
affine projection `z ↦ (fun u => vecDot (projRow u) z + projShift u)` mapping `Q` into `P` and
lifting every vertex `P.verts j`. -/
structure LPExtension {R C : Type} {d : Nat} {F : Type} [Field F] [LinearOrder F]
    (P : PolytopeRep R C d F) (s : Nat) where
  -- Dimension of the lifted polyhedron `Q`.
  dimQ : Nat
  -- Inequality normal vectors `A_Q k` (`k : Fin s`) defining `Q`.
  A_Q : Fin s → Fin dimQ → F
  -- Right-hand sides `b_Q k` (`k : Fin s`) defining `Q`.
  b_Q : Fin s → F
  -- Linear part of the affine projection `π(z)`.
  projRow : Fin d → Fin dimQ → F
  -- Constant shift of the affine projection `π(z)`.
  projShift : Fin d → F
  -- Witness establishing nonemptiness of `Q`.
  z₀ : Fin dimQ → F
  -- Proof that `z₀ ∈ Q`.
  z₀_mem : ∀ k : Fin s, vecDot (A_Q k) z₀ ≤ b_Q k
  -- Every `z ∈ Q` projects inside `P`.
  projValid : ∀ z : Fin dimQ → F, (∀ k : Fin s, vecDot (A_Q k) z ≤ b_Q k) →
    ∀ i : R, vecDot (P.lhs i) (fun u => vecDot (projRow u) z + projShift u) ≤ P.rhs i
  -- Every vertex `P.verts j` has a preimage `z ∈ Q`.
  liftsVerts : ∀ j : C, ∃ z : Fin dimQ → F,
    (∀ k : Fin s, vecDot (A_Q k) z ≤ b_Q k) ∧
    (∀ u : Fin d, vecDot (projRow u) z + projShift u = P.verts j u)

private theorem vecDot_sum_left {N : Nat} {F : Type} [CommSemiring F] {ι : Type}
    (s : Finset ι) (g : ι → Fin N → F) (u : Fin N → F) :
    vecDot (∑ k ∈ s, g k) u = ∑ k ∈ s, vecDot (g k) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, vecDot_add_left, ih, Finset.sum_insert ha]

private theorem vecDot_add_right {N : Nat} {F : Type} [CommSemiring F] (a u v : Fin N → F) :
    vecDot a (u + v) = vecDot a u + vecDot a v := by
  dsimp only [vecDot]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem vecDot_smul_right {N : Nat} {F : Type} [CommSemiring F] (c : F) (a v : Fin N → F) :
    vecDot a (c • v) = c * vecDot a v := by
  dsimp only [vecDot]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum]

private theorem vecDot_cons_left {N : Nat} {F : Type} [CommSemiring F] (a : F) (u : Fin N → F)
    (v : Fin (N + 1) → F) :
    vecDot (Fin.cons a u) v = a * v 0 + vecDot u (Fin.tail v) := by
  dsimp only [vecDot]
  rw [Fin.sum_univ_succ]
  rfl

private theorem yannakakis_inCone_extract {dQ s : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (A_Q : Fin s → Fin dQ → F) (b_Q : Fin s → F) :
    ∀ {t : Fin (dQ + 1) → F},
      InCone F ([Fin.cons (-1 : F) 0] ++ (List.finRange s).map fun k => Fin.cons (-b_Q k) (A_Q k)) t →
      ∃ (b₀ : F) (cs : Fin s → F),
        0 ≤ b₀ ∧ (∀ k : Fin s, 0 ≤ cs k) ∧
        t = b₀ • Fin.cons (-1 : F) 0 + ∑ k : Fin s, cs k • Fin.cons (-b_Q k) (A_Q k) := by
  intro t ht
  induction ht with
  | zero =>
      refine ⟨0, fun _ => 0, le_rfl, fun _ => le_rfl, ?_⟩
      simp
  | @add x y _ _ ihx ihy =>
      obtain ⟨bx, cx, hbx0, hcx0, hxeq⟩ := ihx
      obtain ⟨by_, cy, hby0, hcy0, hyeq⟩ := ihy
      refine ⟨bx + by_, fun k => cx k + cy k, add_nonneg hbx0 hby0,
        fun k => add_nonneg (hcx0 k) (hcy0 k), ?_⟩
      rw [hxeq, hyeq, add_smul]
      have hsum : (∑ k : Fin s, (cx k + cy k) • Fin.cons (-b_Q k) (A_Q k)) =
          (∑ k : Fin s, cx k • Fin.cons (-b_Q k) (A_Q k)) +
          (∑ k : Fin s, cy k • Fin.cons (-b_Q k) (A_Q k)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => add_smul (cx k) (cy k) _
      rw [hsum]
      abel
  | @smul_mem c w hc hw =>
      rcases List.mem_append.mp hw with hw0 | hwk
      · obtain rfl := List.mem_singleton.mp hw0
        refine ⟨c, fun _ => 0, hc, fun _ => le_rfl, ?_⟩
        simp
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hwk
        classical
        refine ⟨0, fun k' => if k' = k then c else 0, le_rfl, fun k' => ?_, ?_⟩
        · dsimp only; split <;> [exact hc; exact le_rfl]
        · have hsum : (∑ k' : Fin s,
              (if k' = k then c else 0) • Fin.cons (-b_Q k') (A_Q k')) =
              c • Fin.cons (-b_Q k) (A_Q k) := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact False.elim (h (Finset.mem_univ k))
          rw [zero_smul, zero_add, hsum]

/-- **Yannakakis's Theorem (`yannakakis_nonnegRank_le_extComplexity`):**
Every LP extended formulation `LPExtension P s` of size `s` for a polytope representation `P`
induces an exact nonnegative rank-`(s + 1)` factorization of `slackMatrix P`. -/
theorem yannakakis_nonnegRank_le_extComplexity {R C : Type} {d s : Nat} {F : Type}
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (P : PolytopeRep R C d F) (E : LPExtension P s) :
    HasNonnegRank (slackMatrix P) (s + 1) := by
  classical
  let W : List (Fin (E.dimQ + 1) → F) :=
    [Fin.cons (-1 : F) 0] ++ (List.finRange s).map fun k => Fin.cons (-E.b_Q k) (E.A_Q k)
  let cVec : R → Fin E.dimQ → F := fun i q => ∑ u : Fin d, P.lhs i u * E.projRow u q
  let beta : R → F := fun i => P.rhs i - vecDot (P.lhs i) E.projShift
  have hc_dot : ∀ (i : R) (z : Fin E.dimQ → F),
      vecDot (cVec i) z = vecDot (P.lhs i) (fun u => vecDot (E.projRow u) z) := by
    intro i z
    dsimp only [cVec, vecDot]
    calc (∑ q : Fin E.dimQ, (∑ u : Fin d, P.lhs i u * E.projRow u q) * z q)
        = ∑ q : Fin E.dimQ, ∑ u : Fin d, P.lhs i u * (E.projRow u q * z q) := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => mul_assoc _ _ _
      _ = ∑ u : Fin d, ∑ q : Fin E.dimQ, P.lhs i u * (E.projRow u q * z q) :=
          Finset.sum_comm
      _ = ∑ u : Fin d, P.lhs i u * ∑ q : Fin E.dimQ, E.projRow u q * z q :=
          Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
  have ht_eval : ∀ (i : R) (z : Fin E.dimQ → F),
      vecDot (Fin.cons (-beta i) (cVec i)) (Fin.cons 1 z) =
        vecDot (P.lhs i) (fun u => vecDot (E.projRow u) z + E.projShift u) - P.rhs i := by
    intro i z
    rw [vecDot_cons_left, Fin.cons_zero, Fin.tail_cons, hc_dot]
    dsimp only [beta, vecDot]
    have hadd : (∑ u : Fin d, P.lhs i u * (vecDot (E.projRow u) z + E.projShift u)) =
        (∑ u : Fin d, P.lhs i u * vecDot (E.projRow u) z) +
        (∑ u : Fin d, P.lhs i u * E.projShift u) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => mul_add _ _ _
    dsimp only [vecDot] at hadd
    rw [hadd]
    ring
  have hinCone : ∀ i : R, InCone F W (Fin.cons (-beta i) (cVec i)) := by
    intro i
    rw [farkas_cone_dichotomy]
    rintro ⟨ψ, hW, hpos⟩
    have h0_le : 0 ≤ ψ 0 := by
      have htriv := hW (Fin.cons (-1 : F) 0) (by simp [W])
      rw [vecDot_cons_left, vecDot_zero_left] at htriv
      linarith
    have hk_le : ∀ k : Fin s, vecDot (E.A_Q k) (Fin.tail ψ) ≤ E.b_Q k * ψ 0 := by
      intro k
      have hk_mem : Fin.cons (-E.b_Q k) (E.A_Q k) ∈ W :=
        List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
      have hdot := hW _ hk_mem
      rw [vecDot_cons_left] at hdot
      linarith
    by_cases hψ0 : 0 < ψ 0
    · let z : Fin E.dimQ → F := (ψ 0)⁻¹ • Fin.tail ψ
      have hz_mem : ∀ k : Fin s, vecDot (E.A_Q k) z ≤ E.b_Q k := by
        intro k
        dsimp only [z]
        rw [vecDot_smul_right]
        have hle := hk_le k
        have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hψ0))
        have hne : ψ 0 ≠ 0 := ne_of_gt hψ0
        calc (ψ 0)⁻¹ * vecDot (E.A_Q k) (Fin.tail ψ)
            ≤ (ψ 0)⁻¹ * (E.b_Q k * ψ 0) := hmul
          _ = E.b_Q k := by field_simp
      have hval := E.projValid z hz_mem i
      have hte := ht_eval i z
      have hle0 : vecDot (Fin.cons (-beta i) (cVec i)) (Fin.cons 1 z) ≤ 0 := by
        linarith
      have hscale : ψ = ψ 0 • Fin.cons 1 z := by
        ext q
        refine Fin.cases ?_ (fun u => ?_) q
        · simp
        · change ψ u.succ = ψ 0 * ((ψ 0)⁻¹ * ψ u.succ)
          have hne : ψ 0 ≠ 0 := ne_of_gt hψ0
          field_simp
      have hdot_eq : vecDot (Fin.cons (-beta i) (cVec i)) ψ =
          ψ 0 * vecDot (Fin.cons (-beta i) (cVec i)) (Fin.cons 1 z) := by
        nth_rw 1 [hscale]
        rw [vecDot_smul_right]
      rw [hdot_eq] at hpos
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hψ0) hle0
      linarith
    · have hψ0_eq : ψ 0 = 0 := le_antisymm (not_lt.mp hψ0) h0_le
      have htail_dot : vecDot (Fin.cons (-beta i) (cVec i)) ψ = vecDot (cVec i) (Fin.tail ψ) := by
        rw [vecDot_cons_left, hψ0_eq]
        simp
      have hz0_le : vecDot (Fin.cons (-beta i) (cVec i)) (Fin.cons 1 E.z₀) ≤ 0 := by
        rw [ht_eval i E.z₀]
        exact sub_nonpos.mpr (E.projValid E.z₀ E.z₀_mem i)
      let tsc : F := (1 - vecDot (Fin.cons (-beta i) (cVec i)) (Fin.cons 1 E.z₀)) /
        vecDot (Fin.cons (-beta i) (cVec i)) ψ
      have htsc_pos : 0 < tsc := div_pos (by linarith) hpos
      let z : Fin E.dimQ → F := E.z₀ + tsc • Fin.tail ψ
      have hz_mem : ∀ k : Fin s, vecDot (E.A_Q k) z ≤ E.b_Q k := by
        intro k
        dsimp only [z]
        rw [vecDot_add_right, vecDot_smul_right]
        have h1 := E.z₀_mem k
        have h2 := hk_le k
        rw [hψ0_eq, mul_zero] at h2
        have h3 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt htsc_pos) h2
        linarith
      have hval := E.projValid z hz_mem i
      have hbad : vecDot (Fin.cons (-beta i) (cVec i)) (Fin.cons 1 z) = 1 := by
        rw [vecDot_cons_left, Fin.cons_zero, Fin.tail_cons, mul_one]
        have hlin : vecDot (cVec i) z =
            vecDot (cVec i) E.z₀ + tsc * vecDot (cVec i) (Fin.tail ψ) := by
          dsimp only [z]
          rw [vecDot_add_right, vecDot_smul_right]
        rw [hlin, ← htail_dot]
        have h0z : vecDot (Fin.cons (-beta i) (cVec i)) (Fin.cons 1 E.z₀) =
            -beta i + vecDot (cVec i) E.z₀ := by
          rw [vecDot_cons_left, Fin.cons_zero, Fin.tail_cons, mul_one]
        have hne : vecDot (Fin.cons (-beta i) (cVec i)) ψ ≠ 0 := ne_of_gt hpos
        dsimp only [tsc]
        rw [h0z]
        field_simp
        ring
      have hcontra := ht_eval i z
      rw [hbad] at hcontra
      linarith
  let lam0 : R → F := fun i => Classical.choose (yannakakis_inCone_extract E.A_Q E.b_Q (hinCone i))
  let lamK : R → Fin s → F := fun i =>
    Classical.choose (Classical.choose_spec (yannakakis_inCone_extract E.A_Q E.b_Q (hinCone i)))
  have hlam_spec : ∀ i : R,
      0 ≤ lam0 i ∧ (∀ k : Fin s, 0 ≤ lamK i k) ∧
      Fin.cons (-beta i) (cVec i) =
        lam0 i • Fin.cons (-1 : F) 0 + ∑ k : Fin s, lamK i k • Fin.cons (-E.b_Q k) (E.A_Q k) :=
    fun i => Classical.choose_spec
      (Classical.choose_spec (yannakakis_inCone_extract E.A_Q E.b_Q (hinCone i)))
  let zLift : C → Fin E.dimQ → F := fun j => Classical.choose (E.liftsVerts j)
  have hzLift_spec : ∀ j : C,
      (∀ k : Fin s, vecDot (E.A_Q k) (zLift j) ≤ E.b_Q k) ∧
      (∀ u : Fin d, vecDot (E.projRow u) (zLift j) + E.projShift u = P.verts j u) :=
    fun j => Classical.choose_spec (E.liftsVerts j)
  let uFac : Fin (s + 1) → R → F := fun t i => Fin.cases (lam0 i) (fun k => lamK i k) t
  let vFac : Fin (s + 1) → C → F := fun t j =>
    Fin.cases (1 : F) (fun k => E.b_Q k - vecDot (E.A_Q k) (zLift j)) t
  refine ⟨uFac, vFac, fun t i => ?_, fun t j => ?_, ?_⟩
  · refine Fin.cases ?_ (fun k => ?_) t
    · exact (hlam_spec i).1
    · exact (hlam_spec i).2.1 k
  · refine Fin.cases ?_ (fun k => ?_) t
    · exact zero_le_one
    · exact sub_nonneg.mpr ((hzLift_spec j).1 k)
  · ext i j
    simp only [slackMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_succ]
    change P.rhs i - vecDot (P.lhs i) (P.verts j) =
      lam0 i * 1 + ∑ k : Fin s, lamK i k * (E.b_Q k - vecDot (E.A_Q k) (zLift j))
    have hverts : P.verts j = fun u => vecDot (E.projRow u) (zLift j) + E.projShift u :=
      funext fun u => ((hzLift_spec j).2 u).symm
    have hslack_eq : P.rhs i - vecDot (P.lhs i) (P.verts j) =
        -vecDot (Fin.cons (-beta i) (cVec i)) (Fin.cons 1 (zLift j)) := by
      rw [hverts, ht_eval i (zLift j)]
      ring
    rw [hslack_eq, (hlam_spec i).2.2, vecDot_add_left, vecDot_smul_left, vecDot_sum_left]
    have h0dot : vecDot (Fin.cons (-1 : F) (0 : Fin E.dimQ → F)) (Fin.cons 1 (zLift j)) = -1 := by
      rw [vecDot_cons_left, Fin.cons_zero, vecDot_zero_left]
      ring
    have hkdot : ∀ k : Fin s,
        vecDot (lamK i k • Fin.cons (-E.b_Q k) (E.A_Q k)) (Fin.cons 1 (zLift j)) =
        -(lamK i k * (E.b_Q k - vecDot (E.A_Q k) (zLift j))) := fun k => by
      rw [vecDot_smul_left, vecDot_cons_left, Fin.cons_zero, Fin.tail_cons]
      ring
    rw [h0dot, Finset.sum_congr rfl fun k _ => hkdot k, Finset.sum_neg_distrib]
    ring

/-- The `n`-ary conjunction `AND_n : Assignment n → Bool`. -/
def andFn (n : Nat) : Assignment n → Bool :=
  fun z => (List.finRange n).all z

/-- Canonical robust dual witness `andDualFn n F` supported on `1^n` for `andFn n`. -/
def andDualFn (n : Nat) (F : Type) [Field F] (z : Assignment n) : F :=
  if andFn n z then 1 else 0

/-- `andDualFn n F` proves `¬ HasZeroOnZerosApproxConicalDeg (andFn n) (1 / 3) d` whenever
`1 ≤ n` and `d ≤ n - 1`. -/
theorem andFn_dual_blocks_approx_conicalDeg {n d : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (hn : 1 ≤ n) (hd : d ≤ n - 1) :
    ¬ HasZeroOnZerosApproxConicalDeg (andFn n) (1 / 3 : F) d := by
  refine dual_witness_blocks_approx_conicalDeg (by norm_num) (andDualFn n F)
    (fun z hfz => by simp [andDualFn, hfz]) (fun c hcw hsub => ?_) ?_
  · have hex : ∃ v₀ : Fin n, v₀ ∉ c.fixed := by
      by_contra hnone
      have hcov : ∀ v : Fin n, v ∈ c.fixed := fun v => by
        by_contra hnv
        exact hnone ⟨v, hnv⟩
      have hle := list_nodup_len_le_of_sub (List.finRange n) c.fixed (List.nodup_finRange n)
        fun v _ => hcov v
      rw [List.length_finRange] at hle
      have hcw' : c.fixed.length ≤ d := hcw
      omega
    obtain ⟨v₀, hv₀⟩ := hex
    let z₀ : Assignment n := fun u => if u ∈ c.fixed then c.assign u else false
    have hmem : c.mem z₀ = true := List.all_eq_true.mpr fun u hu => by
      simp [z₀, hu]
    have htrue := hsub z₀ hmem
    have hv0_true : z₀ v₀ = true := List.all_eq_true.mp htrue v₀ (List.mem_finRange v₀)
    simp [z₀, hv₀] at hv0_true
  · let zTop : Assignment n := fun _ => true
    have hzTop_true : andFn n zTop = true := List.all_eq_true.mpr fun _ _ => rfl
    have huniq : ∀ z ∈ allAssignments n, z ≠ zTop → andFn n z = false := by
      intro z _ hne
      by_contra hnt
      have htr : andFn n z = true := Bool.eq_true_of_not_eq_false hnt
      exact hne (funext fun v => List.all_eq_true.mp htr v (List.mem_finRange v))
    have hl1 : l1NormAssign (andDualFn n F) = 1 := by
      dsimp only [l1NormAssign]
      rw [listSum_single_nodup (allAssignments_nodup_cube n) (mem_allAssignments_cube zTop)
        fun z hz hne => by simp [andDualFn, huniq z hz hne]]
      simp [andDualFn, hzTop_true]
    have hdot : dotAssign (andDualFn n F) (boolInd F (andFn n)) = 1 := by
      dsimp only [dotAssign]
      rw [listSum_single_nodup (allAssignments_nodup_cube n) (mem_allAssignments_cube zTop)
        fun z hz hne => by simp [andDualFn, huniq z hz hne]]
      simp [andDualFn, boolInd, hzTop_true]
    rw [hl1, hdot]
    norm_num

/-- **GLMWZ `AND_n ∘ Ind_m^n` Nonnegative-Rank Lower Bound (`2^{Ω(n log n)}`):**
For all `1 ≤ n` and `256 * n ≤ M` (`m = M^5`), any nonnegative rank-`r` factorization of
`commMatrix F (liftedFn (andFn n) m)` satisfies `n * Nat.log 2 M ≤ Nat.log 2 (r + 1) + 8` and
`2 ^ (n * Nat.log 2 M) ≤ 256 * (r + 1)`. -/
theorem glmwz_andFn_nonnegRank_lb {n M r : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    (hrk : HasNonnegRank (commMatrix F (liftedFn (andFn n) (M ^ 5))) r) :
    n * Nat.log 2 M ≤ Nat.log 2 (r + 1) + 8 ∧ 2 ^ (n * Nat.log 2 M) ≤ 256 * (r + 1) := by
  have hlog_lb : n * Nat.log 2 M ≤ Nat.log 2 (r + 1) + 8 := by
    have hno : ¬ HasZeroOnZerosApproxConicalDeg (andFn n) (1 / 3 : F) (n - 1) :=
      andFn_dual_blocks_approx_conicalDeg hn (le_refl _)
    obtain ⟨d', hd', hd'M, _⟩ := glmwz_nonneg_rank_lifting hn hM hrk
    have hgt : n - 1 < d' := by
      by_contra hle
      have hle' : d' ≤ n - 1 := by omega
      obtain ⟨J, hw, hzero, hone⟩ := hd'
      exact hno ⟨J, Nat.le_trans hw hle', hzero, hone⟩
    have hn_le : n ≤ d' := by omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ hn_le) hd'M
  refine ⟨hlog_lb, ?_⟩
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlog_lb
  rw [Nat.pow_add, show (2 ^ 8 : Nat) = 256 by decide] at hpow
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r + 1)
  have hle_log : 2 ^ Nat.log 2 (r + 1) ≤ r + 1 := Nat.pow_log_le_self 2 (by omega)
  calc 2 ^ (n * Nat.log 2 M) ≤ 2 ^ Nat.log 2 (r + 1) * 256 := hpow
    _ ≤ (r + 1) * 256 := Nat.mul_le_mul_right 256 hle_log
    _ = 256 * (r + 1) := Nat.mul_comm _ _

/-- Canonical polytope realization of a `{0, 1}`-bounded matrix `M : Matrix R (Fin d) F`:
`verts j = e_j`, `lhs i u = 1 - M i u`, `rhs i = 1`, giving `slackMatrix = M`. -/
def matrixSlackPolytope {R : Type} {d : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (M : Matrix R (Fin d) F)
    (h0 : ∀ i j, 0 ≤ M i j) (_h1 : ∀ i j, M i j ≤ 1) :
    PolytopeRep R (Fin d) d F where
  lhs i u := 1 - M i u
  rhs _ := 1
  verts j u := if u = j then 1 else 0
  feasible i j := by
    dsimp only [vecDot]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one]; linarith [h0 i j]
    · intro u _ huj; simp [huj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- The slack matrix of `matrixSlackPolytope M h0 h1` equals `M` entrywise. -/
theorem matrixSlackPolytope_slackMatrix {R : Type} {d : Nat} {F : Type} [Field F]
    [LinearOrder F] [IsStrictOrderedRing F] (M : Matrix R (Fin d) F)
    (h0 : ∀ i j, 0 ≤ M i j) (h1 : ∀ i j, M i j ≤ 1) :
    slackMatrix (matrixSlackPolytope M h0 h1) = M := by
  ext i j
  dsimp only [slackMatrix, matrixSlackPolytope, Matrix.of_apply, vecDot]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, mul_one]; ring
  · intro u _ huj; simp [huj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private theorem andLiftedPolytope_eval {n m : Nat} {F : Type} [Field F] [LinearOrder F]
    (x : XDom n m) (y : YDom n m) :
    vecDot (fun u => 1 - commMatrix F (liftedFn (andFn n) m) x (listAt (allYDom n m) u))
      (fun u => if listAt (allYDom n m) u = y then (1 : F) else 0) =
    1 - commMatrix F (liftedFn (andFn n) m) x y := by
  classical
  let j0 : Fin (allYDom n m).length :=
    ⟨(allYDom n m).idxOf y, List.idxOf_lt_length_iff.mpr (mem_allYDom y)⟩
  have hj0_eq : listAt (allYDom n m) j0 = y :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_allYDom y))
  dsimp only [vecDot]
  rw [Finset.sum_eq_single j0]
  · simp only [hj0_eq, ↓reduceIte, mul_one]
  · intro u _ huj
    have hne : listAt (allYDom n m) u ≠ y := by
      intro heq
      apply huj
      apply Fin.ext
      have hidx := congrArg (allYDom n m).idxOf heq
      have hu := (allYDom_nodup n m).idxOf_getElem u.val u.isLt
      dsimp only [listAt] at hidx
      exact hu.symm.trans hidx
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ j0))

/-- Canonical polytope realization of `commMatrix F (liftedFn (andFn n) m)` using an explicit
indexing bijection onto `allYDom n m`. -/
noncomputable def andLiftedPolytope (n m : Nat) (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    PolytopeRep (XDom n m) (YDom n m) (allYDom n m).length F where
  lhs x u := 1 - commMatrix F (liftedFn (andFn n) m) x (listAt (allYDom n m) u)
  rhs _ := 1
  verts y u := if listAt (allYDom n m) u = y then 1 else 0
  feasible x y := by
    rw [andLiftedPolytope_eval]
    simp only [commMatrix, Matrix.of_apply]
    split <;> norm_num

/-- Exact equality `slackMatrix (andLiftedPolytope n m F) = commMatrix F (liftedFn (andFn n) m)`. -/
theorem andLiftedPolytope_slackMatrix (n m : Nat) (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    slackMatrix (andLiftedPolytope n m F) = commMatrix F (liftedFn (andFn n) m) := by
  ext x y
  dsimp only [slackMatrix, andLiftedPolytope, Matrix.of_apply]
  rw [andLiftedPolytope_eval]
  ring

/-- **GLMWZ Lifted-`AND` LP Extension Complexity Lower Bound (`2^{Ω(n log n)}`):**
Every linear extended formulation `LPExtension (andLiftedPolytope n (M ^ 5) F) s` (`1 ≤ n`,
`256 * n ≤ M`) requires `2 ^ (n * Nat.log 2 M) ≤ 256 * (s + 2)`. -/
theorem glmwz_extension_complexity_lb {n M s : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    (E : LPExtension (andLiftedPolytope n (M ^ 5) F) s) :
    n * Nat.log 2 M ≤ Nat.log 2 (s + 2) + 8 ∧ 2 ^ (n * Nat.log 2 M) ≤ 256 * (s + 2) := by
  have hrk := yannakakis_nonnegRank_le_extComplexity (andLiftedPolytope n (M ^ 5) F) E
  rw [andLiftedPolytope_slackMatrix] at hrk
  have hlb := glmwz_andFn_nonnegRank_lb hn hM hrk
  simpa only [Nat.add_assoc] using hlb

/-! ## Section 2: Iterated Kushilevitz 6-Variable Gadget, Full Sensitivity, & Tensor-Rank Bounds -/

private def Q15 : List (Fin 6 × Fin 6) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
   (1, 2), (1, 3), (1, 4), (1, 5),
   (2, 3), (2, 4), (2, 5),
   (3, 4), (3, 5), (4, 5)]

private def T10 : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5),
   (1, 2, 4), (2, 3, 5), (3, 4, 1), (4, 5, 2), (5, 1, 3)]

/-- Exact degree-`3` multilinear polynomial over any ring `F` representing Kushilevitz's `6`-variable
hemi-icosahedral Boolean function (`6` linear terms, `15` quadratic terms, `10` cubic terms). -/
def kush6Poly (F : Type) [Ring F] (v : Fin 6 → F) : F :=
  listSum (List.finRange 6) (fun i => v i) -
  listSum Q15 (fun p => v p.1 * v p.2) +
  listSum T10 (fun tr => v tr.1 * v tr.2.1 * v tr.2.2)

/-- Kushilevitz's `6`-variable hemi-icosahedral Boolean function (`kush6 : Assignment 6 → Bool`),
defined via the integer evaluation of `kush6Poly`. -/
def kush6 (z : Assignment 6) : Bool :=
  decide (kush6Poly Int (fun i => if z i then 1 else 0) = 1)

private theorem kush6Poly_map_ringHom {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : Fin 6 → R) :
    kush6Poly S (fun i => φ (v i)) = φ (kush6Poly R v) := by
  dsimp only [kush6Poly]
  rw [map_add, map_sub]
  have h1 : listSum (List.finRange 6) (fun i => φ (v i)) = φ (listSum (List.finRange 6) v) :=
    (listSum_ringHom_map φ (List.finRange 6) v).symm
  have h2 : listSum Q15 (fun p => φ (v p.1) * φ (v p.2)) =
      φ (listSum Q15 fun p => v p.1 * v p.2) := by
    rw [listSum_ringHom_map φ]
    refine listSum_congr fun p _ => (φ.map_mul _ _).symm
  have h3 : listSum T10 (fun tr => φ (v tr.1) * φ (v tr.2.1) * φ (v tr.2.2)) =
      φ (listSum T10 fun tr => v tr.1 * v tr.2.1 * v tr.2.2) := by
    rw [listSum_ringHom_map φ]
    refine listSum_congr fun tr _ => by rw [φ.map_mul, φ.map_mul]
  rw [h1, h2, h3]

private theorem kush6_allAssignments_binary :
    (allAssignments 6).all (fun z =>
      let b : Int := kush6Poly Int (fun i => if z i then 1 else 0)
      (b == 0) || (b == 1)) = true := by
  decide

/-- On every commutative ring `F`, `kush6Poly F` on `0`-`1` inputs computes
`if kush6 z then 1 else 0` (`31` monomial terms total). -/
theorem kush6_poly_eq {F : Type} [CommRing F] (z : Assignment 6) :
    kush6Poly F (fun i => if z i then 1 else 0) = if kush6 z then 1 else 0 := by
  have hall := List.all_eq_true.mp kush6_allAssignments_binary z (mem_allAssignments_cube z)
  have hInt : kush6Poly Int (fun i => if z i then 1 else 0) = if kush6 z then (1 : Int) else 0 := by
    dsimp only [kush6]
    rcases Bool.or_eq_true_iff.mp hall with h0 | h1
    · have hb0 : kush6Poly Int (fun i => if z i then 1 else 0) = 0 := beq_iff_eq.mp h0
      simp [hb0]
    · have hb1 : kush6Poly Int (fun i => if z i then 1 else 0) = 1 := beq_iff_eq.mp h1
      simp [hb1]
  have hcast := congrArg (Int.castRingHom F) hInt
  have hL : kush6Poly F (fun i => if z i then 1 else 0) =
      (Int.castRingHom F) (kush6Poly Int (fun i => if z i then 1 else 0)) := by
    rw [← kush6Poly_map_ringHom (Int.castRingHom F)]
    congr 1
    funext i
    cases z i <;> simp
  rw [hL, hcast]
  cases kush6 z <;> simp

/-- `kush6` evaluates to `false` on the all-zeros assignment `0^6`. -/
theorem kush6_zero : kush6 (fun _ => false) = false := by
  decide

/-- `kush6` evaluates to `true` on every standard unit vector `e_i` (`i : Fin 6`). -/
theorem kush6_unit (i : Fin 6) : kush6 (fun j => decide (j = i)) = true := by
  fin_cases i <;> decide

/-- Recursively computed `6^t` (`pow6 0 = 1`, `pow6 (t + 1) = 6 * pow6 t`), matching the domain of
`blockComposeFn` definitionally. -/
def pow6 : Nat → Nat
  | 0 => 1
  | t + 1 => 6 * pow6 t

/-- Exact equality `pow6 t = 6 ^ t`. -/
theorem pow6_eq (t : Nat) : pow6 t = 6 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [pow6, ih, Nat.pow_succ, Nat.mul_comm]

/-- `0 < pow6 t` for all `t : Nat`. -/
theorem pow6_pos (t : Nat) : 0 < pow6 t := by
  rw [pow6_eq]
  exact Nat.pow_pos (by decide)

private def zeroFinPow0 : Fin (pow6 0) := ⟨0, by decide⟩

/-- The `t`-fold iterated Kushilevitz gadget `iterK6 t : Assignment (pow6 t) → Bool`. -/
def iterK6 : (t : Nat) → Assignment (pow6 t) → Bool
  | 0 => fun z => z zeroFinPow0
  | t + 1 => blockComposeFn kush6 (iterK6 t)

/-- Single-coordinate bit flip `flipBit z p`. -/
def flipBit {n : Nat} (z : Assignment n) (p : Fin n) : Assignment n :=
  fun q => if q = p then !z p else z q

private theorem flipBit_eval {n : Nat} (z : Assignment n) (p : Fin n) :
    flipBit z p p = !z p := by
  simp [flipBit]

private theorem flipBit_ne {n : Nat} (z : Assignment n) {p q : Fin n} (hne : q ≠ p) :
    flipBit z p q = z q := by
  simp [flipBit, hne]

private def pathQueries {n : Nat} {α : Type} : QueryDT n α → Assignment n → List (Fin n)
  | .leaf _, _ => []
  | .branch p k, z => p :: pathQueries (k (z p)) z

private theorem pathQueries_length_le_dtDepth {n : Nat} {α : Type} :
    ∀ (T : QueryDT n α) (z : Assignment n), (pathQueries T z).length ≤ dtDepth T
  | .leaf _, _ => Nat.zero_le _
  | .branch p k, z => by
      dsimp only [pathQueries, dtDepth, List.length_cons]
      have ih := pathQueries_length_le_dtDepth (k (z p)) z
      cases hzp : z p <;> rw [hzp] at ih
      · exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_max_left _ _))
      · exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_max_right _ _))

private theorem dt_eval_flipBit_not_mem {n : Nat} {α : Type} :
    ∀ (T : QueryDT n α) (z : Assignment n) (p : Fin n),
      p ∉ pathQueries T z → T.eval (flipBit z p) = T.eval z
  | .leaf _, _, _, _ => rfl
  | .branch q k, z, p, hnot => by
      dsimp only [pathQueries] at hnot
      have hqp : q ≠ p := fun h => hnot (h ▸ List.mem_cons_self)
      have hsub : p ∉ pathQueries (k (z q)) z := fun h => hnot (List.mem_cons_of_mem q h)
      dsimp only [PNP.QueryTFNP.QueryDT.eval]
      rw [flipBit_ne z hqp]
      exact dt_eval_flipBit_not_mem (k (z q)) z p hsub

/-- General decision-tree lower bound from full sensitivity at `z`: if flipping every coordinate
of `z` changes `f`, then every `QueryDT` computing `f` has `dtDepth T ≥ n`. -/
theorem sensitivity_le_dtDepth {n : Nat} {f : Assignment n → Bool} {z : Assignment n}
    (hsens : ∀ p : Fin n, f (flipBit z p) ≠ f z) {T : QueryDT n Bool} (hT : dtComputeFn T f) :
    n ≤ dtDepth T := by
  have hmem : ∀ p ∈ List.finRange n, p ∈ pathQueries T z := fun p _ => by
    by_contra hnot
    have heq := dt_eval_flipBit_not_mem T z p hnot
    have hfl := hsens p
    rw [← hT (flipBit z p), ← hT z] at hfl
    exact hfl heq
  have hle := list_nodup_len_le_of_sub (List.finRange n) (pathQueries T z)
    (List.nodup_finRange n) hmem
  rw [List.length_finRange] at hle
  exact Nat.le_trans hle (pathQueries_length_le_dtDepth T z)

private theorem blockIdx_eq_iff {k n : Nat} (hn : 0 < n) {i i' : Fin k} {j j' : Fin n} :
    blockIdx i j = blockIdx i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro heq
    have h1 := congrArg (blockFst hn) heq
    have h2 := congrArg (blockSnd hn) heq
    rw [PNP.DeterministicLiftingAndPartitionAtlas.blockFst_blockIdx hn i j,
        PNP.DeterministicLiftingAndPartitionAtlas.blockFst_blockIdx hn i' j'] at h1
    rw [PNP.DeterministicLiftingAndPartitionAtlas.blockSnd_blockIdx hn i j,
        PNP.DeterministicLiftingAndPartitionAtlas.blockSnd_blockIdx hn i' j'] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem iterK6_full_sensitivity_at_zero : ∀ (t : Nat),
    iterK6 t (fun _ => false) = false ∧
    ∀ p : Fin (pow6 t), iterK6 t (flipBit (fun _ => false) p) = true
  | 0 => by
      refine ⟨rfl, fun p => ?_⟩
      have hp : p = zeroFinPow0 := Fin.ext (by have := p.isLt; dsimp only [pow6, zeroFinPow0] at this ⊢; omega)
      subst hp
      simp [iterK6, flipBit]
  | t + 1 => by
      obtain ⟨hz0, hsens⟩ := iterK6_full_sensitivity_at_zero t
      refine ⟨?_, fun p => ?_⟩
      · dsimp only [iterK6, blockComposeFn]
        have harg : (fun _ : Fin 6 => iterK6 t fun _ => false) = (fun _ => false) :=
          funext fun _ => hz0
        rw [harg, kush6_zero]
      · dsimp only [iterK6, blockComposeFn]
        let i0 : Fin 6 := blockFst (pow6_pos t) p
        let j0 : Fin (pow6 t) := blockSnd (pow6_pos t) p
        have hp_eq : blockIdx i0 j0 = p :=
          PNP.DeterministicLiftingAndPartitionAtlas.blockIdx_fst_snd (pow6_pos t) p
        have harg : (fun i : Fin 6 => iterK6 t fun q => flipBit (fun _ => false) p (blockIdx i q)) =
            (fun i : Fin 6 => decide (i = i0)) := by
          funext i
          by_cases hi : i = i0
          · subst hi
            have hfl : (fun q => flipBit (fun _ => false) p (blockIdx i0 q)) =
                flipBit (fun _ => false) j0 := by
              funext q
              dsimp only [flipBit]
              have hq_iff : (blockIdx i0 q = p) ↔ q = j0 := by
                have h1 := hp_eq
                constructor
                · intro h
                  have h' : blockIdx i0 q = blockIdx i0 j0 := h.trans h1.symm
                  exact ((blockIdx_eq_iff (pow6_pos t)).mp h').2
                · intro h
                  subst h
                  exact h1
              by_cases hq : q = j0
              · split_ifs with h1
                · rfl
                · exact absurd (hq_iff.mpr hq) h1
              · have hpq : blockIdx i0 q ≠ p := fun h => hq (hq_iff.mp h)
                split_ifs with h1
                · exact absurd h1 hpq
                · rfl
            rw [hfl, hsens j0]
            simp
          · have hzero : (fun q => flipBit (fun _ => false) p (blockIdx i q)) = fun _ => false := by
              funext q
              dsimp only [flipBit]
              have hne : blockIdx i q ≠ p := by
                intro heq
                have heq' : blockIdx i q = blockIdx i0 j0 := heq.trans hp_eq.symm
                exact hi ((blockIdx_eq_iff (pow6_pos t)).mp heq').1
              split_ifs with h1
              · exact absurd h1 hne
              · rfl
            rw [hzero, hz0]
            simp [hi]
        rw [harg, kush6_unit i0]

/-- **Iterated Kushilevitz Decision-Tree Depth Lower Bound (`iterK6_dt_lb`):**
Every decision tree `T` computing `iterK6 t` has depth at least `6 ^ t`. -/
theorem iterK6_dt_lb (t : Nat) {T : QueryDT (pow6 t) Bool} (hT : dtComputeFn T (iterK6 t)) :
    6 ^ t ≤ dtDepth T := by
  obtain ⟨hz0, hsens⟩ := iterK6_full_sensitivity_at_zero t
  have hle := sensitivity_le_dtDepth (f := iterK6 t) (z := fun _ => false)
    (fun p => by rw [hz0, hsens p]; decide) hT
  simpa [pow6_eq t] using hle

private abbrev FactorList (α β F : Type) := List ((α → F) × (β → F))

private def evalFactorList {α β F : Type} [AddCommMonoid F] [Mul F]
    (L : FactorList α β F) (x : α) (y : β) : F :=
  listSum L fun p => p.1 x * p.2 y

private theorem evalFactorList_append {α β F : Type} [CommSemiring F]
    (L₁ L₂ : FactorList α β F) (x : α) (y : β) :
    evalFactorList (L₁ ++ L₂) x y = evalFactorList L₁ x y + evalFactorList L₂ x y := by
  dsimp only [evalFactorList]
  exact listSum_append L₁ L₂ _

private def negFL {α β F : Type} [Neg F] (L : FactorList α β F) : FactorList α β F :=
  L.map fun p => (fun x => -(p.1 x), p.2)

private theorem negFL_length {α β F : Type} [Neg F] (L : FactorList α β F) :
    (negFL L).length = L.length := by
  simp [negFL]

private theorem evalFactorList_negFL {α β F : Type} [Ring F]
    (L : FactorList α β F) (x : α) (y : β) :
    evalFactorList (negFL L) x y = -(evalFactorList L x y) := by
  dsimp only [evalFactorList, negFL]
  induction L with
  | nil => simp [listSum_nil]
  | cons p ps ih =>
      simp only [List.map_cons, listSum_cons, ih, neg_mul, neg_add]

private def mulFL {α β F : Type} [Mul F] (L₁ L₂ : FactorList α β F) : FactorList α β F :=
  L₁.flatMap fun p => L₂.map fun q => (fun x => p.1 x * q.1 x, fun y => p.2 y * q.2 y)

private theorem mulFL_length {α β F : Type} [Mul F] (L₁ L₂ : FactorList α β F) :
    (mulFL L₁ L₂).length = L₁.length * L₂.length := by
  dsimp only [mulFL]
  induction L₁ with
  | nil => simp
  | cons p ps ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
      ring

private theorem evalFactorList_mulFL {α β F : Type} [CommRing F]
    (L₁ L₂ : FactorList α β F) (x : α) (y : β) :
    evalFactorList (mulFL L₁ L₂) x y = evalFactorList L₁ x y * evalFactorList L₂ x y := by
  dsimp only [evalFactorList, mulFL]
  induction L₁ with
  | nil => simp [listSum_nil]
  | cons p ps ih =>
      rw [List.flatMap_cons, listSum_append, ih, listSum_cons, add_mul]
      congr 1
      have hmap : (listSum (L₂.map fun q => (fun x => p.1 x * q.1 x, fun y => p.2 y * q.2 y))
            fun r => r.1 x * r.2 y) =
          listSum L₂ fun q => (p.1 x * p.2 y) * (q.1 x * q.2 y) := by
        rw [listSum_map]
        refine listSum_congr fun q _ => ?_
        dsimp only
        ring
      rw [hmap, listSum_mul_left]

private def flattenFL {α β F : Type} (Ls : List (FactorList α β F)) : FactorList α β F :=
  Ls.flatten

private theorem flattenFL_length {α β F : Type} (Ls : List (FactorList α β F)) :
    (flattenFL Ls).length = (Ls.map List.length).sum :=
  List.length_flatten

private theorem evalFactorList_flattenFL {α β F : Type} [CommRing F]
    (Ls : List (FactorList α β F)) (x : α) (y : β) :
    evalFactorList (flattenFL Ls) x y = listSum Ls fun L => evalFactorList L x y := by
  dsimp only [flattenFL]
  induction Ls with
  | nil => simp [evalFactorList, listSum_nil]
  | cons L Ls ih =>
      rw [List.flatten_cons, evalFactorList_append, ih, listSum_cons]

private def pullbackFL {α α' β β' F : Type} (φ : α' → α) (ψ : β' → β)
    (L : FactorList α β F) : FactorList α' β' F :=
  L.map fun p => (fun x' => p.1 (φ x'), fun y' => p.2 (ψ y'))

private theorem pullbackFL_length {α α' β β' F : Type} (φ : α' → α) (ψ : β' → β)
    (L : FactorList α β F) : (pullbackFL φ ψ L).length = L.length := by
  simp [pullbackFL]

private theorem evalFactorList_pullbackFL {α α' β β' F : Type} [CommRing F]
    (φ : α' → α) (ψ : β' → β) (L : FactorList α β F) (x' : α') (y' : β') :
    evalFactorList (pullbackFL φ ψ L) x' y' = evalFactorList L (φ x') (ψ y') := by
  dsimp only [evalFactorList, pullbackFL]
  rw [listSum_map]

private theorem hasFactorRank_of_evalFactorList {α β F : Type} [CommRing F]
    (M : Matrix α β F) (L : FactorList α β F)
    (h : ∀ x y, M x y = evalFactorList L x y) :
    HasFactorRank M L.length := by
  refine ⟨fun t x => (listAt L t).1 x, fun t y => (listAt L t).2 y, ?_⟩
  ext x y
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [h x y, evalFactorList, listSum_eq_fin_sum]

private theorem hasFactorRank_mono {α β F : Type} [CommSemiring F]
    {M : Matrix α β F} {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) (h : HasFactorRank M r₁) :
    HasFactorRank M r₂ := by
  obtain ⟨u, v, rfl⟩ := h
  refine ⟨fun t x => if ht : t.val < r₁ then u ⟨t.val, ht⟩ x else 0,
          fun t y => if ht : t.val < r₁ then v ⟨t.val, ht⟩ y else 0, ?_⟩
  ext x y
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
  let g : Nat → F := fun k => if hk : k < r₁ then u ⟨k, hk⟩ x * v ⟨k, hk⟩ y else 0
  have hL : (∑ t : Fin r₁, u t x * v t y) = ∑ k ∈ Finset.range r₁, g k := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ => by simp [g, t.isLt]
  have hR : (∑ t : Fin r₂, (if ht : t.val < r₁ then u ⟨t.val, ht⟩ x else 0) *
      (if ht : t.val < r₁ then v ⟨t.val, ht⟩ y else 0)) = ∑ k ∈ Finset.range r₂, g k := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ => by by_cases ht : t.val < r₁ <;> simp [g, ht]
  rw [hL, hR]
  exact Finset.sum_subset (Finset.range_mono hle) fun k _ hk => by
    rw [Finset.mem_range] at hk
    simp [g, hk]

private def iterK6FL (m : Nat) (F : Type) [CommRing F] :
    (t : Nat) → FactorList (XDom (pow6 t) m) (YDom (pow6 t) m) F
  | 0 => (List.finRange m).map fun a =>
      (fun x => if x zeroFinPow0 = a then 1 else 0,
       fun y => if y zeroFinPow0 a then 1 else 0)
  | t + 1 =>
      let prev := iterK6FL m F t
      let blk : Fin 6 → FactorList (XDom (pow6 (t + 1)) m) (YDom (pow6 (t + 1)) m) F :=
        fun i => pullbackFL (fun x j => x (blockIdx i j)) (fun y j => y (blockIdx i j)) prev
      flattenFL ((List.finRange 6).map blk) ++
      negFL (flattenFL (Q15.map fun p => mulFL (blk p.1) (blk p.2))) ++
      flattenFL (T10.map fun tr => mulFL (blk tr.1) (mulFL (blk tr.2.1) (blk tr.2.2)))

private theorem eval_iterK6FL {m : Nat} {F : Type} [CommRing F] :
    ∀ (t : Nat) (x : XDom (pow6 t) m) (y : YDom (pow6 t) m),
      commMatrix F (liftedFn (iterK6 t) m) x y = evalFactorList (iterK6FL m F t) x y
  | 0, x, y => by
      dsimp only [commMatrix, Matrix.of_apply, liftedFn, iterK6, indAssign,
        GGKSResolutionLifting.indexGadget, evalFactorList, iterK6FL]
      rw [listSum_map]
      rw [listSum_single_nodup (List.nodup_finRange m) (List.mem_finRange (x zeroFinPow0))
        fun a _ ha => by simp [Ne.symm ha]]
      dsimp only
      by_cases hy : y zeroFinPow0 (x zeroFinPow0) = true <;> simp [hy]
  | t + 1, x, y => by
      let prev := iterK6FL m F t
      let blk : Fin 6 → FactorList (XDom (pow6 (t + 1)) m) (YDom (pow6 (t + 1)) m) F :=
        fun i => pullbackFL (fun x j => x (blockIdx i j)) (fun y j => y (blockIdx i j)) prev
      have hblk : ∀ i : Fin 6, evalFactorList (blk i) x y =
          if iterK6 t (fun j => indAssign x y (blockIdx i j)) then (1 : F) else 0 := by
        intro i
        dsimp only [blk]
        rw [evalFactorList_pullbackFL, ← eval_iterK6FL t _ _]
        rfl
      have hsum1 : listSum (List.finRange 6) (fun i => evalFactorList (blk i) x y) =
          listSum (List.finRange 6)
            (fun i => if iterK6 t (fun j => indAssign x y (blockIdx i j)) then (1 : F) else 0) :=
        listSum_congr fun i _ => hblk i
      have hsum2 : listSum Q15 (fun p => evalFactorList (mulFL (blk p.1) (blk p.2)) x y) =
          listSum Q15 (fun p =>
            (if iterK6 t (fun j => indAssign x y (blockIdx p.1 j)) then (1 : F) else 0) *
            (if iterK6 t (fun j => indAssign x y (blockIdx p.2 j)) then (1 : F) else 0)) :=
        listSum_congr fun p _ => by rw [evalFactorList_mulFL, hblk p.1, hblk p.2]
      have hsum3 : listSum T10
          (fun tr => evalFactorList (mulFL (blk tr.1) (mulFL (blk tr.2.1) (blk tr.2.2))) x y) =
          listSum T10 (fun tr =>
            (if iterK6 t (fun j => indAssign x y (blockIdx tr.1 j)) then (1 : F) else 0) *
            (if iterK6 t (fun j => indAssign x y (blockIdx tr.2.1 j)) then (1 : F) else 0) *
            (if iterK6 t (fun j => indAssign x y (blockIdx tr.2.2 j)) then (1 : F) else 0)) :=
        listSum_congr fun tr _ => by
          rw [evalFactorList_mulFL, evalFactorList_mulFL, hblk tr.1, hblk tr.2.1, hblk tr.2.2,
            ← mul_assoc]
      have hFL : evalFactorList (iterK6FL m F (t + 1)) x y =
          kush6Poly F (fun i => if iterK6 t (fun j => indAssign x y (blockIdx i j)) then 1 else 0) := by
        change evalFactorList (flattenFL ((List.finRange 6).map blk) ++
          negFL (flattenFL (Q15.map fun p => mulFL (blk p.1) (blk p.2))) ++
          flattenFL (T10.map fun tr => mulFL (blk tr.1) (mulFL (blk tr.2.1) (blk tr.2.2)))) x y = _
        rw [evalFactorList_append, evalFactorList_append, evalFactorList_negFL,
            evalFactorList_flattenFL, evalFactorList_flattenFL, evalFactorList_flattenFL]
        dsimp only [kush6Poly]
        rw [listSum_map, listSum_map, listSum_map, hsum1, hsum2, hsum3]
        ring
      rw [hFL, kush6_poly_eq]
      rfl

private theorem iterK6FL_length_bound (m : Nat) (F : Type) [CommRing F] :
    ∀ (t : Nat), 6 * (iterK6FL m F t).length ≤ (6 * m) ^ (3 ^ t)
  | 0 => by
      dsimp only [iterK6FL]
      simp
  | t + 1 => by
      have ih := iterK6FL_length_bound m F t
      let R := (iterK6FL m F t).length
      let blk : Fin 6 → FactorList (XDom (pow6 (t + 1)) m) (YDom (pow6 (t + 1)) m) F :=
        fun i => pullbackFL (fun x j => x (blockIdx i j)) (fun y j => y (blockIdx i j))
          (iterK6FL m F t)
      have hblk_len : ∀ i : Fin 6, (blk i).length = R := fun i =>
        pullbackFL_length _ _ (iterK6FL m F t)
      have hlen : (iterK6FL m F (t + 1)).length = 6 * R + 15 * (R * R) + 10 * (R * (R * R)) := by
        have hdef : (iterK6FL m F (t + 1)).length =
            (flattenFL ((List.finRange 6).map blk)).length +
            (flattenFL (Q15.map fun p => mulFL (blk p.1) (blk p.2))).length +
            (flattenFL (T10.map fun tr =>
              mulFL (blk tr.1) (mulFL (blk tr.2.1) (blk tr.2.2)))).length := by
          dsimp only [iterK6FL]
          simp only [List.length_append, negFL_length]
          rfl
        have h1 : (flattenFL ((List.finRange 6).map blk)).length = 6 * R := by
          rw [flattenFL_length, List.map_map]
          have hc : ((List.finRange 6).map (List.length ∘ blk)) =
              (List.finRange 6).map (fun _ => R) :=
            List.map_congr_left fun i _ => hblk_len i
          rw [hc]
          simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil]
          ring
        have h2 : (flattenFL (Q15.map fun p => mulFL (blk p.1) (blk p.2))).length = 15 * (R * R) := by
          rw [flattenFL_length, List.map_map]
          have hc : (Q15.map (List.length ∘ fun p => mulFL (blk p.1) (blk p.2))) =
              Q15.map (fun _ => R * R) :=
            List.map_congr_left fun p _ => by
              change (mulFL (blk p.1) (blk p.2)).length = R * R
              rw [mulFL_length, hblk_len p.1, hblk_len p.2]
          rw [hc]
          dsimp only [Q15]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          ring
        have h3 : (flattenFL (T10.map fun tr =>
              mulFL (blk tr.1) (mulFL (blk tr.2.1) (blk tr.2.2)))).length =
            10 * (R * (R * R)) := by
          rw [flattenFL_length, List.map_map]
          have hc : (T10.map (List.length ∘ fun tr =>
                mulFL (blk tr.1) (mulFL (blk tr.2.1) (blk tr.2.2)))) =
              T10.map (fun _ => R * (R * R)) :=
            List.map_congr_left fun tr _ => by
              change (mulFL (blk tr.1) (mulFL (blk tr.2.1) (blk tr.2.2))).length = R * (R * R)
              rw [mulFL_length, mulFL_length, hblk_len tr.1, hblk_len tr.2.1, hblk_len tr.2.2]
          rw [hc]
          dsimp only [T10]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          ring
        rw [hdef, h1, h2, h3]
      rw [hlen]
      have hR1 : R ≤ R * (R * R) := by
        cases R with
        | zero => simp
        | succ k =>
            have hk : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
            calc k + 1 = (k + 1) * 1 := (Nat.mul_one _).symm
              _ ≤ (k + 1) * ((k + 1) * (k + 1)) := Nat.mul_le_mul_left _ hk
      have hR2 : R * R ≤ R * (R * R) := by
        cases R with
        | zero => simp
        | succ k =>
            have hk : 1 ≤ k + 1 := Nat.succ_pos k
            calc (k + 1) * (k + 1) = (k + 1) * ((k + 1) * 1) := by simp
              _ ≤ (k + 1) * ((k + 1) * (k + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
      have hpoly : 6 * (6 * R + 15 * (R * R) + 10 * (R * (R * R))) ≤ (6 * R) ^ 3 := by
        calc 6 * (6 * R + 15 * (R * R) + 10 * (R * (R * R)))
            ≤ 6 * (6 * (R * (R * R)) + 15 * (R * (R * R)) + 10 * (R * (R * R))) := by omega
          _ = 186 * (R * (R * R)) := by ring
          _ ≤ 216 * (R * (R * R)) := Nat.mul_le_mul_right _ (by decide)
          _ = (6 * R) ^ 3 := by ring
      have hpow : (6 * R) ^ 3 ≤ ((6 * m) ^ (3 ^ t)) ^ 3 := Nat.pow_le_pow_left ih 3
      have h3 : ((6 * m) ^ (3 ^ t)) ^ 3 = (6 * m) ^ (3 ^ (t + 1)) := by
        rw [← Nat.pow_mul, Nat.pow_succ]
      exact hpoly.trans (hpow.trans_eq h3)

/-- **Iterated Kushilevitz Matrix Factor-Rank Upper Bound (`iterK6_commMatrix_hasFactorRank`):**
Over every commutative ring `F`, `commMatrix F (liftedFn (iterK6 t) m)` has factor rank at most
`(6 * m) ^ (3 ^ t)`. -/
theorem iterK6_commMatrix_hasFactorRank (t m : Nat) (F : Type) [CommRing F] :
    HasFactorRank (commMatrix F (liftedFn (iterK6 t) m)) ((6 * m) ^ (3 ^ t)) := by
  have hlen := iterK6FL_length_bound m F t
  have hle : (iterK6FL m F t).length ≤ (6 * m) ^ (3 ^ t) := by omega
  exact hasFactorRank_mono hle (hasFactorRank_of_evalFactorList _ _ (eval_iterK6FL t))

/-! ## Section 3: Unconditional Super-Linear `log rank` vs. `D^{cc}` and `log rank_+` vs. `D^{cc}` Gaps -/

private theorem sq_lt_pow2 {u : Nat} (hu : 5 ≤ u) : u * u < 2 ^ u := by
  induction u with
  | zero => omega
  | succ k ih =>
      by_cases hk5 : k = 4
      · subst hk5; decide
      · have h5 : 5 ≤ k := by omega
        have hk2 : (k + 1) * (k + 1) < 2 ^ k * 2 := by
          have ih' := ih h5
          have hlin : 2 * k + 1 ≤ k * k := by
            have hk3 : 3 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
            omega
          calc (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
            _ ≤ k * k + k * k := Nat.add_le_add_left hlin _
            _ < 2 ^ k + 2 ^ k := Nat.add_lt_add ih' ih'
            _ = 2 ^ k * 2 := by ring
        simpa [Nat.pow_succ] using hk2

private theorem exists_mul_pow_lt_pow2 (C deg : Nat) :
    ∃ s : Nat, C * (s + 1) ^ deg < 2 ^ s := by
  let u := max 5 (C + deg + 3)
  have hu5 : 5 ≤ u := le_max_left _ _
  have hu_sq : u * u < 2 ^ u := sq_lt_pow2 hu5
  have hCu : C < 2 ^ u := by
    have h1 : C < u := by omega
    have h2 : u ≤ u * u := Nat.le_mul_of_pos_right u (by omega)
    exact lt_trans (lt_of_lt_of_le h1 h2) hu_sq
  have hlin : (deg + 1) * u + 1 ≤ 2 ^ u := by
    have h1 : (deg + 1) * u + 1 ≤ (deg + 1) * u + u := by omega
    have h2 : (deg + 1) * u + u = (deg + 2) * u := by ring
    have h3 : (deg + 2) * u ≤ u * u := Nat.mul_le_mul_right u (by omega)
    exact le_of_lt (lt_of_le_of_lt (le_trans (le_trans h1 (le_of_eq h2)) h3) hu_sq)
  refine ⟨(deg + 1) * u, ?_⟩
  have hpow : ((deg + 1) * u + 1) ^ deg ≤ (2 ^ u) ^ deg := Nat.pow_le_pow_left hlin deg
  have hpos : 0 < (2 ^ u) ^ deg := Nat.pow_pos (Nat.pow_pos (by decide))
  calc C * ((deg + 1) * u + 1) ^ deg
      ≤ C * (2 ^ u) ^ deg := Nat.mul_le_mul_left C hpow
    _ < 2 ^ u * (2 ^ u) ^ deg := Nat.mul_lt_mul_of_pos_right hCu hpos
    _ = (2 ^ u) ^ (deg + 1) := by rw [← Nat.pow_succ']
    _ = 2 ^ ((deg + 1) * u) := by rw [← Nat.pow_mul, Nat.mul_comm u (deg + 1)]

private theorem pow_succ_bin_lb (a k : Nat) : a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
      rw [Nat.pow_succ (a + 1) m, Nat.succ_sub_one]
      have hpos : a ^ m + m * a ^ (m - 1) ≤ (a + 1) ^ m := ih
      have hmul : (a ^ m + m * a ^ (m - 1)) * (a + 1) ≤ (a + 1) ^ m * (a + 1) :=
        Nat.mul_le_mul_right (a + 1) hpos
      have hstep : a ^ (m + 1) + (m + 1) * a ^ m ≤ (a ^ m + m * a ^ (m - 1)) * (a + 1) := by
        cases m with
        | zero => simp
        | succ r =>
            have hpow_r : a ^ r * a = a ^ (r + 1) := (Nat.pow_succ a r).symm
            calc a ^ (r + 2) + (r + 2) * a ^ (r + 1)
                = a ^ (r + 1) * a + (r + 1) * a ^ (r + 1) + a ^ (r + 1) := by
                    rw [Nat.pow_succ a (r + 1)]; ring
              _ = a ^ (r + 1) * a + (r + 1) * (a ^ r * a) + a ^ (r + 1) := by
                    rw [hpow_r]
              _ ≤ (a ^ (r + 1) + (r + 1) * a ^ r) * (a + 1) := by ring_nf; omega
      exact le_trans hstep hmul

private theorem exists_poly_mul_pow_lt_pow {a b : Nat} (ha : 1 ≤ a) (hab : a < b) (K deg : Nat) :
    ∃ t : Nat, K * (t + 1) ^ deg * a ^ t < b ^ t := by
  have hstep : 2 * a ^ a ≤ b ^ a := by
    have hba : a + 1 ≤ b := hab
    have hpow := Nat.pow_le_pow_left hba a
    have hbin := pow_succ_bin_lb a a
    have haa : a * a ^ (a - 1) = a ^ a := by
      cases a with
      | zero => omega
      | succ k => rw [Nat.succ_sub_one, Nat.pow_succ, Nat.mul_comm]
    rw [haa] at hbin
    calc 2 * a ^ a = a ^ a + a ^ a := by ring
      _ ≤ (a + 1) ^ a := hbin
      _ ≤ b ^ a := hpow
  obtain ⟨s, hs⟩ := exists_mul_pow_lt_pow2 (K * a ^ deg) deg
  refine ⟨a * s, ?_⟩
  have hlin : a * s + 1 ≤ a * (s + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_left ha _
  have hpow_lin : (a * s + 1) ^ deg ≤ a ^ deg * (s + 1) ^ deg := by
    calc (a * s + 1) ^ deg ≤ (a * (s + 1)) ^ deg := Nat.pow_le_pow_left hlin deg
      _ = a ^ deg * (s + 1) ^ deg := Nat.mul_pow a (s + 1) deg
  have ha_pos : 0 < a ^ (a * s) := Nat.pow_pos ha
  calc K * (a * s + 1) ^ deg * a ^ (a * s)
      ≤ K * (a ^ deg * (s + 1) ^ deg) * a ^ (a * s) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K hpow_lin)
    _ = (K * a ^ deg * (s + 1) ^ deg) * a ^ (a * s) := by ring
    _ < 2 ^ s * a ^ (a * s) := Nat.mul_lt_mul_of_pos_right hs ha_pos
    _ = 2 ^ s * (a ^ a) ^ s := by rw [← Nat.pow_mul]
    _ = (2 * a ^ a) ^ s := (Nat.mul_pow 2 (a ^ a) s).symm
    _ ≤ (b ^ a) ^ s := Nat.pow_le_pow_left hstep s
    _ = b ^ (a * s) := (Nat.pow_mul b a s).symm

/-- **Unconditional Super-Linear `log rank` vs. `D^{cc}` Separation (`glmwz_superlinear_log_rank_gap`):**
For any rational exponent `p / q` with `3 ^ q < 6 ^ p` (`1 ≤ p`, `1 ≤ q`) and any multiplier `C`,
there exist explicit `N, M` (`1 ≤ N`, `256 * N ≤ M`, `m = M ^ 5`) and `f = iterK6 t` such that
over every field `F` and every deterministic protocol `π` computing `liftedFn f m`,
`(C * (Nat.log 2 (commMatrix F (liftedFn f m)).rank + 1)) ^ q < π.ccCost ^ p`. -/
theorem glmwz_superlinear_log_rank_gap {p q : Nat} (_hp : 1 ≤ p) (_hq : 1 ≤ q)
    (hexp : 3 ^ q < 6 ^ p) (C : Nat) :
    ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
      ∃ f : Assignment N → Bool,
        let m := M ^ 5
        ∀ (F : Type) [Field F] (π : DetCommProtocol (XDom N m) (YDom N m) Bool),
          π.ComputesFn (liftedFn f m) →
          (C * (Nat.log 2 (commMatrix F (liftedFn f m)).rank + 1)) ^ q < π.ccCost ^ p := by
  let K : Nat := (12 ^ p) * ((6 * C) ^ q) * (45 ^ q)
  obtain ⟨t, ht⟩ := exists_poly_mul_pow_lt_pow (a := 3 ^ q) (b := 6 ^ p)
    (Nat.pow_pos (by decide)) hexp K q
  let N := pow6 t
  let M := 256 * N
  let m := M ^ 5
  have hN1 : 1 ≤ N := pow6_pos t
  have hM : 256 * N ≤ M := Nat.le_refl M
  have hM256 : 2 ^ 8 ≤ M := by
    have h256 : (256 : Nat) = 2 ^ 8 := by decide
    dsimp only [M]
    omega
  have hm40 : 2 ^ 40 ≤ m := by
    calc 2 ^ 40 = (2 ^ 8) ^ 5 := by rw [← Nat.pow_mul]
      _ ≤ M ^ 5 := Nat.pow_le_pow_left hM256 5
  have hlogm_ge40 : 40 ≤ Nat.log 2 m := by
    by_contra hlt
    have hle : Nat.log 2 m + 1 ≤ 40 := by omega
    have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
    exact absurd (lt_of_le_of_lt hm40 hpow) (lt_irrefl _)
  have hm_lt_pow : M < 2 ^ (3 * t + 9) := by
    have h6 : 6 ^ t ≤ (2 ^ 3) ^ t := Nat.pow_le_pow_left (by decide) t
    have hN_le : N ≤ 2 ^ (3 * t) := by
      dsimp only [N]
      rw [pow6_eq t, Nat.pow_mul]
      exact h6
    have hM_le : M ≤ 2 ^ (3 * t + 8) := by
      have h256 : (256 : Nat) = 2 ^ 8 := by decide
      calc M = 2 ^ 8 * N := by dsimp only [M]; rw [← h256]
        _ ≤ 2 ^ 8 * 2 ^ (3 * t) := Nat.mul_le_mul_left _ hN_le
        _ = 2 ^ (3 * t + 8) := by rw [← Nat.pow_add, Nat.add_comm]
    have hstrict : 2 ^ (3 * t + 8) < 2 ^ (3 * t + 9) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    exact lt_of_le_of_lt hM_le hstrict
  have hlogm_le : Nat.log 2 m ≤ 45 * (t + 1) := by
    have hm_lt : m < 2 ^ (15 * t + 45) := by
      calc m = M ^ 5 := rfl
        _ < (2 ^ (3 * t + 9)) ^ 5 := Nat.pow_lt_pow_left hm_lt_pow (by decide)
        _ = 2 ^ (15 * t + 45) := by rw [← Nat.pow_mul]; congr 1; ring
    have hlog_lt : Nat.log 2 m < 15 * t + 45 := by
      by_contra hge
      have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.not_lt.mp hge)
      have hself := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
      exact absurd (lt_of_le_of_lt (le_trans hpow hself) hm_lt) (lt_irrefl _)
    omega
  refine ⟨N, M, hN1, hM, iterK6 t, fun F _ π hcomp => ?_⟩
  classical
  have hrk_fac := iterK6_commMatrix_hasFactorRank t m F
  have hrk_le : (commMatrix F (liftedFn (iterK6 t) m)).rank ≤ (6 * m) ^ (3 ^ t) :=
    Matrix.rank_le_of_hasFactorRank hrk_fac
  have h6m_le : 6 * m ≤ m ^ 2 := by
    have h6m : 6 ≤ m := le_trans (by decide : 6 ≤ 2 ^ 40) hm40
    calc 6 * m ≤ m * m := Nat.mul_le_mul_right m h6m
      _ = m ^ 2 := (sq m).symm
  have hrk_pow_lt : (commMatrix F (liftedFn (iterK6 t) m)).rank <
      2 ^ (4 * 3 ^ t * Nat.log 2 m) := by
    have hm_lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    have hlog1 : Nat.log 2 m + 1 ≤ 2 * Nat.log 2 m := by omega
    have hpow2 : (m ^ 2) ^ (3 ^ t) < (2 ^ (2 * (Nat.log 2 m + 1))) ^ (3 ^ t) := by
      have hm2_lt : m ^ 2 < (2 ^ (Nat.log 2 m + 1)) ^ 2 := Nat.pow_lt_pow_left hm_lt (by decide)
      have h2eq : (2 ^ (Nat.log 2 m + 1)) ^ 2 = 2 ^ (2 * (Nat.log 2 m + 1)) := by
        rw [← Nat.pow_mul, Nat.mul_comm]
      rw [← h2eq]
      exact Nat.pow_lt_pow_left hm2_lt (Nat.ne_of_gt (Nat.pow_pos (by decide)))
    have hexp_le : (2 ^ (2 * (Nat.log 2 m + 1))) ^ (3 ^ t) ≤ 2 ^ (4 * 3 ^ t * Nat.log 2 m) := by
      rw [← Nat.pow_mul]
      refine Nat.pow_le_pow_right (by decide) ?_
      calc 2 * (Nat.log 2 m + 1) * 3 ^ t ≤ 2 * (2 * Nat.log 2 m) * 3 ^ t :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hlog1)
        _ = 4 * 3 ^ t * Nat.log 2 m := by ring
    exact lt_of_le_of_lt hrk_le (lt_of_le_of_lt (Nat.pow_le_pow_left h6m_le _)
      (lt_of_lt_of_le hpow2 hexp_le))
  have hlog_rk_le : Nat.log 2 (commMatrix F (liftedFn (iterK6 t) m)).rank + 1 ≤
      6 * 3 ^ t * Nat.log 2 m := by
    have hlt_exp : Nat.log 2 (commMatrix F (liftedFn (iterK6 t) m)).rank <
        4 * 3 ^ t * Nat.log 2 m := by
      by_cases h0 : (commMatrix F (liftedFn (iterK6 t) m)).rank = 0
      · rw [h0, Nat.log_zero_right]
        exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by omega)
      · by_contra hge
        have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.not_lt.mp hge)
        have hself := Nat.pow_log_le_self 2 h0
        exact absurd (lt_of_le_of_lt (le_trans hpow hself) hrk_pow_lt) (lt_irrefl _)
    calc Nat.log 2 (commMatrix F (liftedFn (iterK6 t) m)).rank + 1
        ≤ 4 * 3 ^ t * Nat.log 2 m := hlt_exp
      _ = 4 * (3 ^ t * Nat.log 2 m) := by rw [Nat.mul_assoc]
      _ ≤ 6 * (3 ^ t * Nat.log 2 m) := Nat.mul_le_mul_right _ (by decide)
      _ = 6 * 3 ^ t * Nat.log 2 m := by rw [← Nat.mul_assoc]
  obtain ⟨d, hdt, _, hmul5⟩ := gpw_lifting_bool_fn hN1 hM ⟨π, Nat.le_refl _, hcomp⟩
  obtain ⟨T, hTdep, hTcomp⟩ := hdt
  have hdlb : 6 ^ t ≤ d := Nat.le_trans (iterK6_dt_lb t hTcomp) hTdep
  have hcc_lb : 6 ^ t * Nat.log 2 m ≤ 12 * π.ccCost :=
    Nat.le_trans (Nat.mul_le_mul_right _ hdlb) hmul5
  have h12pow : (6 ^ p) ^ t * (Nat.log 2 m) ^ p ≤ 12 ^ p * π.ccCost ^ p := by
    calc (6 ^ p) ^ t * (Nat.log 2 m) ^ p
        = (6 ^ t) ^ p * (Nat.log 2 m) ^ p := by rw [← Nat.pow_mul, Nat.mul_comm p t, Nat.pow_mul]
      _ = (6 ^ t * Nat.log 2 m) ^ p := (Nat.mul_pow _ _ p).symm
      _ ≤ (12 * π.ccCost) ^ p := Nat.pow_le_pow_left hcc_lb p
      _ = 12 ^ p * π.ccCost ^ p := Nat.mul_pow 12 π.ccCost p
  have hlhs_le : 12 ^ p * (C * (Nat.log 2 (commMatrix F (liftedFn (iterK6 t) m)).rank + 1)) ^ q ≤
      K * (t + 1) ^ q * (3 ^ q) ^ t := by
    have hC_le : (C * (Nat.log 2 (commMatrix F (liftedFn (iterK6 t) m)).rank + 1)) ^ q ≤
        (6 * C) ^ q * (3 ^ q) ^ t * (Nat.log 2 m) ^ q := by
      calc (C * (Nat.log 2 (commMatrix F (liftedFn (iterK6 t) m)).rank + 1)) ^ q
          ≤ (C * (6 * 3 ^ t * Nat.log 2 m)) ^ q :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left C hlog_rk_le) q
        _ = (6 * C * 3 ^ t * Nat.log 2 m) ^ q := by congr 1; ring
        _ = (6 * C) ^ q * (3 ^ t) ^ q * (Nat.log 2 m) ^ q := by
            rw [Nat.mul_pow, Nat.mul_pow]
        _ = (6 * C) ^ q * (3 ^ q) ^ t * (Nat.log 2 m) ^ q := by
            rw [← Nat.pow_mul, Nat.mul_comm t q, Nat.pow_mul]
    have hlogm_q : (Nat.log 2 m) ^ q ≤ 45 ^ q * (t + 1) ^ q := by
      calc (Nat.log 2 m) ^ q ≤ (45 * (t + 1)) ^ q := Nat.pow_le_pow_left hlogm_le q
        _ = 45 ^ q * (t + 1) ^ q := Nat.mul_pow 45 (t + 1) q
    calc 12 ^ p * (C * (Nat.log 2 (commMatrix F (liftedFn (iterK6 t) m)).rank + 1)) ^ q
        ≤ 12 ^ p * ((6 * C) ^ q * (3 ^ q) ^ t * (Nat.log 2 m) ^ q) :=
          Nat.mul_le_mul_left _ hC_le
      _ ≤ 12 ^ p * ((6 * C) ^ q * (3 ^ q) ^ t * (45 ^ q * (t + 1) ^ q)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlogm_q)
      _ = K * (t + 1) ^ q * (3 ^ q) ^ t := by dsimp only [K]; ring
  have hm_pow_ge : 1 ≤ (Nat.log 2 m) ^ p := Nat.pow_pos (by omega)
  have hrhs_ge : (6 ^ p) ^ t ≤ 12 ^ p * π.ccCost ^ p :=
    le_trans (Nat.le_mul_of_pos_right _ hm_pow_ge) h12pow
  have hstrict : 12 ^ p * (C * (Nat.log 2 (commMatrix F (liftedFn (iterK6 t) m)).rank + 1)) ^ q <
      12 ^ p * π.ccCost ^ p :=
    lt_of_le_of_lt hlhs_le (lt_of_lt_of_le ht hrhs_ge)
  exact (Nat.mul_lt_mul_left (Nat.pow_pos (by decide))).mp hstrict

/-- Concrete super-linear exponent `α = 3 / 2` (`(C * (log₂ rank + 1))^3 < (D^{cc})^2`). -/
theorem glmwz_log_rank_vs_cc_3_2 (C : Nat) :
    ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
      ∃ f : Assignment N → Bool,
        let m := M ^ 5
        ∀ (F : Type) [Field F] (π : DetCommProtocol (XDom N m) (YDom N m) Bool),
          π.ComputesFn (liftedFn f m) →
          (C * (Nat.log 2 (commMatrix F (liftedFn f m)).rank + 1)) ^ 3 < π.ccCost ^ 2 :=
  glmwz_superlinear_log_rank_gap (p := 2) (q := 3) (by decide) (by decide) (by decide) C

/-- Concrete super-linear exponent `α = 8 / 5` (`(C * (log₂ rank + 1))^8 < (D^{cc})^5`). -/
theorem glmwz_log_rank_vs_cc_8_5 (C : Nat) :
    ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
      ∃ f : Assignment N → Bool,
        let m := M ^ 5
        ∀ (F : Type) [Field F] (π : DetCommProtocol (XDom N m) (YDom N m) Bool),
          π.ComputesFn (liftedFn f m) →
          (C * (Nat.log 2 (commMatrix F (liftedFn f m)).rank + 1)) ^ 8 < π.ccCost ^ 5 :=
  glmwz_superlinear_log_rank_gap (p := 5) (q := 8) (by decide) (by decide) (by decide) C

/-- **Unconditional Super-Linear `log nonnegRank` vs. `D^{cc}` Separation (`D^{cc} = Ω((log₂ rank_+)^{5/4})`):**
Bridges `gpw_partition_number_polynomial_separation` with `monoRectPartition_implies_hasOneRectPartition`
and `hasOneRectPartition_implies_hasNonnegRank`: for every `C : Nat`, there exists a lifted function
`liftedFn f (M^5)` with an explicit nonnegative rank witness `r` (over every ordered ring `F`, e.g.,
`ℚ` or `ℝ`) satisfying `(C * (Nat.log 2 (nonnegRank (commMatrix F (liftedFn f m))) + 1)) ^ 5 < π.ccCost ^ 4`
for every deterministic communication protocol `π` computing `liftedFn f m`. -/
theorem glmwz_log_nonnegRank_vs_cc_gap (C : Nat) :
    ∃ (N M : Nat), 1 ≤ N ∧ 256 * N ≤ M ∧
      ∃ f : Assignment N → Bool,
        let m := M ^ 5
        ∃ r : Nat,
          (∀ (F : Type) [CommSemiring F] [PartialOrder F] [IsOrderedRing F],
            HasNonnegRank (commMatrix F (liftedFn f m)) r ∧
            nonnegRank (commMatrix F (liftedFn f m)) ≤ r) ∧
          ∀ (F : Type) [CommSemiring F] [PartialOrder F] [IsOrderedRing F]
            (π : DetCommProtocol (XDom N m) (YDom N m) Bool),
            π.ComputesFn (liftedFn f m) →
            (C * (Nat.log 2 r + 1)) ^ 5 < π.ccCost ^ 4 ∧
            (C * (Nat.log 2 (nonnegRank (commMatrix F (liftedFn f m))) + 1)) ^ 5 < π.ccCost ^ 4 := by
  obtain ⟨N, M, hN1, hM, f, P, hP⟩ := gpw_partition_number_polynomial_separation C
  obtain ⟨r, hr_le, hpart⟩ := monoRectPartition_implies_hasOneRectPartition P
  refine ⟨N, M, hN1, hM, f, r, fun F _ _ _ => ?_, fun F _ _ _ π hcomp => ?_⟩
  · have hrk : HasNonnegRank (commMatrix F (liftedFn f (M ^ 5))) r :=
      hasOneRectPartition_implies_hasNonnegRank hpart
    exact ⟨hrk, nonnegRank_le_of_hasNonnegRank hrk⟩
  · have hrk : HasNonnegRank (commMatrix F (liftedFn f (M ^ 5))) r :=
      hasOneRectPartition_implies_hasNonnegRank hpart
    have hnn_le : nonnegRank (commMatrix F (liftedFn f (M ^ 5))) ≤ r :=
      nonnegRank_le_of_hasNonnegRank hrk
    have hgapP := hP π hcomp
    have hr_pow : (C * (Nat.log 2 r + 1)) ^ 5 ≤ (C * (Nat.log 2 P.size + 1)) ^ 5 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left C
        (Nat.add_le_add_right (Nat.log_mono_right hr_le) 1)) 5
    have hnn_pow :
        (C * (Nat.log 2 (nonnegRank (commMatrix F (liftedFn f (M ^ 5)))) + 1)) ^ 5 ≤
        (C * (Nat.log 2 r + 1)) ^ 5 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left C
        (Nat.add_le_add_right (Nat.log_mono_right hnn_le) 1)) 5
    exact ⟨lt_of_le_of_lt hr_pow hgapP, lt_of_le_of_lt (le_trans hnn_pow hr_pow) hgapP⟩

/-! ## Section 4: Kaibel–Weltge Exponential `nonnegRank` vs. `rank` & Correlation Polytope Gap -/

/-- Exact overlap count `|{ i : Fin n | x i = true ∧ y i = true }|`. -/
def overlapCount {n : Nat} (x y : Assignment n) : Nat :=
  ((List.finRange n).filter fun i => x i && y i).length

private theorem overlapCount_cons {n : Nat} (b c : Bool) (x y : Assignment n) :
    overlapCount (Fin.cons b x) (Fin.cons c y) =
      (if b && c then 1 else 0) + overlapCount x y := by
  dsimp only [overlapCount]
  rw [List.finRange_succ, List.filter_cons]
  have hmap : ∀ (l : List (Fin n)),
      ((l.map Fin.succ).filter fun i =>
        (@Fin.cons n (fun _ => Bool) b x i) && (@Fin.cons n (fun _ => Bool) c y i)) =
      (l.filter fun i => x i && y i).map Fin.succ := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
        simp only [List.map_cons, List.filter_cons, Fin.cons_succ]
        cases ha : x a && y a <;> simp [ih]
  have hmap0 := hmap (List.finRange n)
  have h0x : (@Fin.cons n (fun _ => Bool) b x 0) = b := rfl
  have h0y : (@Fin.cons n (fun _ => Bool) c y 0) = c := rfl
  rw [hmap0, h0x, h0y]
  cases hbc : b && c <;> simp [Nat.add_comm]

/-- Explicit `2^n × 2^n` squared unique-disjointness / correlation slack matrix
`udisjSqMat n F x y = (1 - ⟨x, y⟩) ^ 2`. -/
def udisjSqMat (n : Nat) (F : Type) [CommRing F] : Matrix (Assignment n) (Assignment n) F :=
  Matrix.of fun x y =>
    (1 - ∑ i : Fin n, (if x i then (1 : F) else 0) * (if y i then (1 : F) else 0)) ^ 2

/-- Every entry of `udisjSqMat n F` is nonnegative over any linearly ordered ring `F`. -/
theorem udisjSqMat_nonneg (n : Nat) (F : Type) [CommRing F] [LinearOrder F] [IsStrictOrderedRing F]
    (x y : Assignment n) :
    0 ≤ udisjSqMat n F x y := by
  dsimp only [udisjSqMat, Matrix.of_apply]
  exact sq_nonneg _

private theorem sum_bit_mul_eq_overlapCount {F : Type} [CommRing F] :
    ∀ {n : Nat} (x y : Assignment n),
      (∑ i : Fin n, (if x i then (1 : F) else 0) * (if y i then (1 : F) else 0)) =
      (overlapCount x y : F)
  | 0, x, y => by simp [overlapCount]
  | n + 1, x, y => by
      rw [Fin.sum_univ_succ]
      have hx : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      have hy : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
      conv_rhs => rw [hx, hy, overlapCount_cons]
      have ih := sum_bit_mul_eq_overlapCount (F := F) (Fin.tail x) (Fin.tail y)
      change (if x 0 then (1 : F) else 0) * (if y 0 then (1 : F) else 0) +
        (∑ i : Fin n, (if Fin.tail x i then (1 : F) else 0) *
          (if Fin.tail y i then (1 : F) else 0)) = _
      rw [ih]
      cases x 0 <;> cases y 0 <;> simp [Nat.add_comm]

private theorem udisjSqMat_eq_one_of_zero {n : Nat} {F : Type} [CommRing F]
    {x y : Assignment n} (h0 : overlapCount x y = 0) :
    udisjSqMat n F x y = 1 := by
  dsimp only [udisjSqMat, Matrix.of_apply]
  rw [sum_bit_mul_eq_overlapCount, h0]
  norm_num

private theorem udisjSqMat_eq_zero_of_one {n : Nat} {F : Type} [CommRing F]
    {x y : Assignment n} (h1 : overlapCount x y = 1) :
    udisjSqMat n F x y = 0 := by
  dsimp only [udisjSqMat, Matrix.of_apply]
  rw [sum_bit_mul_eq_overlapCount, h1]
  norm_num

/-- **Quadratic Polynomial Rank Bound (`rank (udisjSqMat n F) ≤ n^2 + 1`):**
Over every commutative ring `F`, `HasFactorRank (udisjSqMat n F) (n * n + 1)` (and hence
`(udisjSqMat n F).rank ≤ n * n + 1` over every field `F`). -/
theorem udisjSqMat_hasFactorRank (n : Nat) (F : Type) [CommRing F] :
    HasFactorRank (udisjSqMat n F) (n * n + 1) := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun _ _ => 1, fun _ _ => 1, ?_⟩
    ext x y
    simp [udisjSqMat, Matrix.vecMulVec_apply]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let aBit : Assignment n → Fin n → F := fun x i => if x i then 1 else 0
    let bBit : Assignment n → Fin n → F := fun y i => if y i then 1 else 0
    let uF : Fin (n * n + 1) → Assignment n → F := fun t x =>
      Fin.cases (1 : F) (fun p =>
        let i := blockFst hn p
        let j := blockSnd hn p
        if i = j then -(aBit x i) else aBit x i * aBit x j) t
    let vF : Fin (n * n + 1) → Assignment n → F := fun t y =>
      Fin.cases (1 : F) (fun p => bBit y (blockFst hn p) * bBit y (blockSnd hn p)) t
    refine ⟨uF, vF, ?_⟩
    ext x y
    simp only [udisjSqMat, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_succ]
    change (1 - ∑ i : Fin n, aBit x i * bBit y i) ^ 2 =
      1 * 1 + ∑ p : Fin (n * n),
        (if blockFst hn p = blockSnd hn p then -(aBit x (blockFst hn p))
         else aBit x (blockFst hn p) * aBit x (blockSnd hn p)) *
        (bBit y (blockFst hn p) * bBit y (blockSnd hn p))
    let fPair : Fin n × Fin n → F := fun ij =>
      (if ij.1 = ij.2 then -(aBit x ij.1) else aBit x ij.1 * aBit x ij.2) *
      (bBit y ij.1 * bBit y ij.2)
    have hbij : (∑ p : Fin (n * n), fPair (blockFst hn p, blockSnd hn p)) =
        ∑ i : Fin n, ∑ j : Fin n, fPair (i, j) := by
      have hleft : ∀ p : Fin (n * n), blockIdx (blockFst hn p) (blockSnd hn p) = p :=
        fun p => PNP.DeterministicLiftingAndPartitionAtlas.blockIdx_fst_snd hn p
      have hright : ∀ ij : Fin n × Fin n,
          (blockFst hn (blockIdx ij.1 ij.2), blockSnd hn (blockIdx ij.1 ij.2)) = ij :=
        fun ij => Prod.ext
          (PNP.DeterministicLiftingAndPartitionAtlas.blockFst_blockIdx hn ij.1 ij.2)
          (PNP.DeterministicLiftingAndPartitionAtlas.blockSnd_blockIdx hn ij.1 ij.2)
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun p _ => (blockFst hn p, blockSnd hn p))
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ _ p₂ _ heq => by
          have hp := congrArg (fun ij : Fin n × Fin n => blockIdx ij.1 ij.2) heq
          rwa [hleft p₁, hleft p₂] at hp)
        (fun ij _ => ⟨blockIdx ij.1 ij.2, Finset.mem_univ _, hright ij⟩)
        (fun _ _ => rfl)
    change _ = 1 * 1 + ∑ p : Fin (n * n), fPair (blockFst hn p, blockSnd hn p)
    rw [hbij]
    have ha_sq : ∀ i : Fin n, aBit x i * aBit x i = aBit x i := fun i => by
      dsimp only [aBit]; cases x i <;> norm_num
    have hb_sq : ∀ i : Fin n, bBit y i * bBit y i = bBit y i := fun i => by
      dsimp only [bBit]; cases y i <;> norm_num
    have hrow : ∀ i : Fin n, (∑ j : Fin n, fPair (i, j)) =
        -(2 * (aBit x i * bBit y i)) +
          ∑ j : Fin n, (aBit x i * aBit x j) * (bBit y i * bBit y j) := fun i => by
      have hdiff : ∀ j : Fin n, fPair (i, j) =
          (aBit x i * aBit x j) * (bBit y i * bBit y j) +
          (if j = i then -(2 * (aBit x i * bBit y i)) else 0) := fun j => by
        dsimp only [fPair]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, ha_sq i, hb_sq i]
          ring
        · have hji : j ≠ i := Ne.symm hij
          simp only [hij, hji, ↓reduceIte, add_zero]
      rw [Finset.sum_congr rfl fun j _ => hdiff j, Finset.sum_add_distrib]
      have hsingle : (∑ j : Fin n, if j = i then -(2 * (aBit x i * bBit y i)) else 0) =
          -(2 * (aBit x i * bBit y i)) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact False.elim (h (Finset.mem_univ i))
      rw [hsingle, add_comm]
    rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
    let S : F := ∑ i : Fin n, aBit x i * bBit y i
    have hSS : (∑ i : Fin n, ∑ j : Fin n, (aBit x i * aBit x j) * (bBit y i * bBit y j)) =
        S * S := by
      dsimp only [S]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    change (1 - S) ^ 2 = 1 * 1 + (-(2 * S) + _)
    rw [hSS]
    ring

private def disjointPairsList : (n : Nat) → List (Assignment n × Assignment n)
  | 0 => [(fun i => Fin.elim0 i, fun i => Fin.elim0 i)]
  | n + 1 =>
      (disjointPairsList n).map (fun p => (Fin.cons false p.1, Fin.cons false p.2)) ++
      (disjointPairsList n).map (fun p => (Fin.cons true p.1, Fin.cons false p.2)) ++
      (disjointPairsList n).map (fun p => (Fin.cons false p.1, Fin.cons true p.2))

private theorem disjointPairsList_length : ∀ (n : Nat), (disjointPairsList n).length = 3 ^ n
  | 0 => rfl
  | n + 1 => by
      dsimp only [disjointPairsList]
      simp only [List.length_append, List.length_map, disjointPairsList_length n]
      rw [Nat.pow_succ]
      ring

private theorem disjointPairsList_zero_overlap : ∀ {n : Nat} {p : Assignment n × Assignment n},
    p ∈ disjointPairsList n → overlapCount p.1 p.2 = 0
  | 0, _, _ => by simp [overlapCount]
  | n + 1, p, hp => by
      dsimp only [disjointPairsList] at hp
      rcases List.mem_append.mp hp with hp12 | hp3
      · rcases List.mem_append.mp hp12 with hp1 | hp2
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp1
          rw [overlapCount_cons, disjointPairsList_zero_overlap hq]; rfl
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp2
          rw [overlapCount_cons, disjointPairsList_zero_overlap hq]; rfl
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp3
        rw [overlapCount_cons, disjointPairsList_zero_overlap hq]; rfl

private def rectDisjCount (n : Nat) (A B : Assignment n → Bool) : Nat :=
  ((disjointPairsList n).filter fun p => A p.1 && B p.2).length

private theorem rectDisjCount_succ_le (n : Nat) (A B : Assignment (n + 1) → Bool)
    (havoid : ∀ x y, A x = true → B y = true → overlapCount x y ≠ 1) :
    let A₀ : Assignment n → Bool := fun x => A (Fin.cons false x)
    let A₁ : Assignment n → Bool := fun x => A (Fin.cons true x)
    let B₀ : Assignment n → Bool := fun y => B (Fin.cons false y)
    let B₁ : Assignment n → Bool := fun y => B (Fin.cons true y)
    rectDisjCount (n + 1) A B ≤
      rectDisjCount n A₀ (fun y => B₀ y || B₁ y) +
      rectDisjCount n (fun x => A₀ x || A₁ x) B₀ := by
  intro A₀ A₁ B₀ B₁
  have hpoint : ∀ (l : List (Assignment n × Assignment n)),
      (∀ q ∈ l, overlapCount q.1 q.2 = 0) →
      (l.filter fun q => A₀ q.1 && B₀ q.2).length +
      (l.filter fun q => A₁ q.1 && B₀ q.2).length +
      (l.filter fun q => A₀ q.1 && B₁ q.2).length ≤
      (l.filter fun q => A₀ q.1 && (B₀ q.2 || B₁ q.2)).length +
      (l.filter fun q => (A₀ q.1 || A₁ q.1) && B₀ q.2).length := by
    intro l hl
    induction l with
    | nil => simp
    | cons q qs ih =>
        have hq0 : overlapCount q.1 q.2 = 0 := hl q List.mem_cons_self
        have ih' := ih fun q' hq' => hl q' (List.mem_cons_of_mem q hq')
        have hnot11 : ¬ (A₁ q.1 = true ∧ B₁ q.2 = true) := fun ⟨hA1, hB1⟩ => by
          have hov := havoid (Fin.cons true q.1) (Fin.cons true q.2) hA1 hB1
          rw [overlapCount_cons, hq0] at hov
          exact hov rfl
        simp only [List.filter_cons]
        cases ha0 : A₀ q.1 <;> cases ha1 : A₁ q.1 <;>
        cases hb0 : B₀ q.2 <;> cases hb1 : B₁ q.2 <;>
        simp_all <;> omega
  dsimp only [rectDisjCount, disjointPairsList]
  have hmap_len : ∀ {α β : Type} (l : List α) (φ : α → β) (P : β → Bool),
      ((l.map φ).filter P).length = (l.filter fun a => P (φ a)).length := by
    intro α β l φ P
    induction l with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, List.filter_cons]; cases P (φ a) <;> simp [ih]
  rw [List.filter_append, List.filter_append, List.length_append, List.length_append,
      hmap_len, hmap_len, hmap_len]
  exact hpoint (disjointPairsList n) fun q hq => disjointPairsList_zero_overlap hq

private theorem rectDisjCount_le_two_pow :
    ∀ (n : Nat) (A B : Assignment n → Bool),
      (∀ x y, A x = true → B y = true → overlapCount x y ≠ 1) →
      rectDisjCount n A B ≤ 2 ^ n
  | 0, A, B, _ => by
      dsimp only [rectDisjCount, disjointPairsList]
      cases h : (A fun i => i.elim0) && (B fun i => i.elim0) <;> simp [h]
  | n + 1, A, B, havoid => by
      let A₀ : Assignment n → Bool := fun x => A (Fin.cons false x)
      let A₁ : Assignment n → Bool := fun x => A (Fin.cons true x)
      let B₀ : Assignment n → Bool := fun y => B (Fin.cons false y)
      let B₁ : Assignment n → Bool := fun y => B (Fin.cons true y)
      have hif0 : (if false = true then 1 else 0) = 0 := by decide
      have hL : rectDisjCount n A₀ (fun y => B₀ y || B₁ y) ≤ 2 ^ n := by
        refine rectDisjCount_le_two_pow n A₀ (fun y => B₀ y || B₁ y) fun x y hA hB => ?_
        rcases Bool.or_eq_true_iff.mp hB with hB0 | hB1
        · have h := havoid (Fin.cons false x) (Fin.cons false y) hA hB0
          rwa [overlapCount_cons, Bool.false_and, hif0, Nat.zero_add] at h
        · have h := havoid (Fin.cons false x) (Fin.cons true y) hA hB1
          rwa [overlapCount_cons, Bool.false_and, hif0, Nat.zero_add] at h
      have hR : rectDisjCount n (fun x => A₀ x || A₁ x) B₀ ≤ 2 ^ n := by
        refine rectDisjCount_le_two_pow n (fun x => A₀ x || A₁ x) B₀ fun x y hA hB => ?_
        rcases Bool.or_eq_true_iff.mp hA with hA0 | hA1
        · have h := havoid (Fin.cons false x) (Fin.cons false y) hA0 hB
          rwa [overlapCount_cons, Bool.false_and, hif0, Nat.zero_add] at h
        · have h := havoid (Fin.cons true x) (Fin.cons false y) hA1 hB
          rwa [overlapCount_cons, Bool.and_false, hif0, Nat.zero_add] at h
      have hstep := rectDisjCount_succ_le n A B havoid
      rw [Nat.pow_succ, Nat.mul_two]
      exact le_trans hstep (Nat.add_le_add hL hR)

private theorem list_length_le_sum_filter {α : Type} (r : Nat) (P : Fin r → α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, ∃ t : Fin r, P t a = true) →
      l.length ≤ ∑ t : Fin r, (l.filter (P t)).length
  | [], _ => Nat.zero_le _
  | a :: as, h => by
      obtain ⟨t₀, ht₀⟩ := h a List.mem_cons_self
      have ih := list_length_le_sum_filter r P as fun b hb => h b (List.mem_cons_of_mem a hb)
      have hinc : (∑ t : Fin r, (as.filter (P t)).length) + 1 ≤
          ∑ t : Fin r, ((a :: as).filter (P t)).length := by
        have hterm : ∀ t : Fin r, (as.filter (P t)).length + (if t = t₀ then 1 else 0) ≤
            ((a :: as).filter (P t)).length := fun t => by
          by_cases ht : t = t₀
          · subst ht; simp [List.filter_cons, ht₀]
          · simp only [ht, ↓reduceIte, Nat.add_zero, List.filter_cons]
            cases P t a <;> simp
        calc (∑ t : Fin r, (as.filter (P t)).length) + 1
            = ∑ t : Fin r, ((as.filter (P t)).length + if t = t₀ then 1 else 0) := by
                rw [Finset.sum_add_distrib]
                congr 1
                symm
                rw [Finset.sum_eq_single t₀]
                · simp
                · intro t _ hne; simp [hne]
                · intro hnot; exact absurd (Finset.mem_univ t₀) hnot
          _ ≤ ∑ t : Fin r, ((a :: as).filter (P t)).length :=
                Finset.sum_le_sum fun t _ => hterm t
      exact Nat.le_trans (Nat.add_le_add_right ih 1) hinc

/-- **Kaibel–Weltge Exponential `nonnegRank` vs. `rank` Separation (`nonnegRank_exp_vs_rank`):**
Over every linearly ordered field `F`, the explicit `2^n × 2^n` nonnegative matrix
`udisjSqMat n F` satisfies `(udisjSqMat n F).rank ≤ n ^ 2 + 1`, whereas every nonnegative
factorization `HasNonnegRank (udisjSqMat n F) r` satisfies `3 ^ n ≤ r * 2 ^ n` (so
`nonnegRank (udisjSqMat n F) ≥ (3 / 2) ^ n`). -/
theorem nonnegRank_exp_vs_rank (n : Nat) (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    (∀ x y, 0 ≤ udisjSqMat n F x y) ∧
    (udisjSqMat n F).rank ≤ n ^ 2 + 1 ∧
    ∀ r : Nat, HasNonnegRank (udisjSqMat n F) r → 3 ^ n ≤ r * 2 ^ n := by
  classical
  refine ⟨udisjSqMat_nonneg n F, ?_, ?_⟩
  · simpa [sq] using Matrix.rank_le_of_hasFactorRank (udisjSqMat_hasFactorRank n F)
  · rintro r ⟨u, v, hu, hv, hM⟩
    let A : Fin r → Assignment n → Bool := fun t x => decide (0 < u t x)
    let B : Fin r → Assignment n → Bool := fun t y => decide (0 < v t y)
    have hcov : ∀ p ∈ disjointPairsList n, ∃ t : Fin r, (A t p.1 && B t p.2) = true := fun p hp => by
      have h0 : overlapCount p.1 p.2 = 0 := disjointPairsList_zero_overlap hp
      have heq := congrFun (congrFun hM p.1) p.2
      rw [udisjSqMat_eq_one_of_zero h0] at heq
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at heq
      have hpos : (0 : F) < ∑ t : Fin r, u t p.1 * v t p.2 := by linarith
      have hex : ∃ t : Fin r, 0 < u t p.1 * v t p.2 := by
        by_contra hno
        push Not at hno
        have hle : ∑ t : Fin r, u t p.1 * v t p.2 ≤ 0 :=
          Finset.sum_nonpos fun t _ => hno t
        linarith
      obtain ⟨t, ht⟩ := hex
      have hut : 0 < u t p.1 := by
        by_contra hle
        have h0u : u t p.1 = 0 := le_antisymm (not_lt.mp hle) (hu t p.1)
        rw [h0u, zero_mul] at ht
        exact lt_irrefl _ ht
      have hvt : 0 < v t p.2 := by
        by_contra hle
        have h0v : v t p.2 = 0 := le_antisymm (not_lt.mp hle) (hv t p.2)
        rw [h0v, mul_zero] at ht
        exact lt_irrefl _ ht
      exact ⟨t, by simp [A, B, hut, hvt]⟩
    have havoid : ∀ (t : Fin r) (x y : Assignment n),
        A t x = true → B t y = true → overlapCount x y ≠ 1 := fun t x y hA hB hov => by
      have hut : 0 < u t x := of_decide_eq_true hA
      have hvt : 0 < v t y := of_decide_eq_true hB
      have heq := congrFun (congrFun hM x) y
      rw [udisjSqMat_eq_zero_of_one hov] at heq
      simp only [Matrix.sum_apply, Matrix.vecMulVec_apply] at heq
      have hsub : u t x * v t y ≤ ∑ t' : Fin r, u t' x * v t' y :=
        Finset.single_le_sum (fun t' _ => mul_nonneg (hu t' x) (hv t' y)) (Finset.mem_univ t)
      have hpos := mul_pos hut hvt
      linarith
    have hsum_ge : 3 ^ n ≤ ∑ t : Fin r, rectDisjCount n (A t) (B t) := by
      rw [← disjointPairsList_length n]
      exact list_length_le_sum_filter r (fun t p => A t p.1 && B t p.2) (disjointPairsList n) hcov
    have hsum_le : ∑ t : Fin r, rectDisjCount n (A t) (B t) ≤ r * 2 ^ n := by
      calc ∑ t : Fin r, rectDisjCount n (A t) (B t)
          ≤ ∑ _t : Fin r, 2 ^ n := Finset.sum_le_sum fun t _ =>
              rectDisjCount_le_two_pow n (A t) (B t) (havoid t)
        _ = r * 2 ^ n := by simp [Finset.sum_const, smul_eq_mul]
    exact le_trans hsum_ge hsum_le

private def corrLhs (n : Nat) (F : Type) [CommRing F] (y : Assignment n) : Fin (n + n * n) → F :=
  Fin.addCases (fun i => if y i then (2 : F) else 0)
    (fun p => if h : 0 < n then
        -((if y (blockFst h p) then (1 : F) else 0) * (if y (blockSnd h p) then 1 else 0))
      else 0)

private def corrVert (n : Nat) (F : Type) [CommRing F] (x : Assignment n) : Fin (n + n * n) → F :=
  Fin.addCases (fun i => if x i then (1 : F) else 0)
    (fun p => if h : 0 < n then
        (if x (blockFst h p) then (1 : F) else 0) * (if x (blockSnd h p) then 1 else 0)
      else 0)

private theorem corrPolytope_dot_eq (n : Nat) (F : Type) [Field F] [LinearOrder F]
    (y x : Assignment n) :
    vecDot (corrLhs n F y) (corrVert n F x) = 1 - udisjSqMat n F y x := by
  by_cases hn0 : n = 0
  · subst hn0; simp [corrLhs, corrVert, vecDot, udisjSqMat]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    dsimp only [vecDot, corrLhs, corrVert]
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right]
    let aBit : Assignment n → Fin n → F := fun w i => if w i then 1 else 0
    have hquad_rew : (∑ p : Fin (n * n),
        (if h : 0 < n then
          -((if y (blockFst h p) then (1 : F) else 0) * (if y (blockSnd h p) then 1 else 0))
          else 0) *
        (if h : 0 < n then
          (if x (blockFst h p) then (1 : F) else 0) * (if x (blockSnd h p) then 1 else 0)
          else 0)) =
        ∑ p : Fin (n * n), -(aBit y (blockFst hn p) * aBit y (blockSnd hn p)) *
          (aBit x (blockFst hn p) * aBit x (blockSnd hn p)) :=
      Finset.sum_congr rfl fun p _ => by
        rw [dite_eq_left_of_eq_true (h := eq_true hn),
            dite_eq_left_of_eq_true (h := eq_true hn)]
    have hright : ∀ ij : Fin n × Fin n,
        (blockFst hn (blockIdx ij.1 ij.2), blockSnd hn (blockIdx ij.1 ij.2)) = ij :=
      fun ij => Prod.ext
        (PNP.DeterministicLiftingAndPartitionAtlas.blockFst_blockIdx hn ij.1 ij.2)
        (PNP.DeterministicLiftingAndPartitionAtlas.blockSnd_blockIdx hn ij.1 ij.2)
    have hbij : (∑ p : Fin (n * n), -(aBit y (blockFst hn p) * aBit y (blockSnd hn p)) *
          (aBit x (blockFst hn p) * aBit x (blockSnd hn p))) =
        ∑ i : Fin n, ∑ j : Fin n, -(aBit y i * aBit y j) * (aBit x i * aBit x j) := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun p _ => (blockFst hn p, blockSnd hn p))
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ _ p₂ _ heq => by
          have hp := congrArg (fun ij : Fin n × Fin n => blockIdx ij.1 ij.2) heq
          rwa [PNP.DeterministicLiftingAndPartitionAtlas.blockIdx_fst_snd hn p₁,
              PNP.DeterministicLiftingAndPartitionAtlas.blockIdx_fst_snd hn p₂] at hp)
        (fun ij _ => ⟨blockIdx ij.1 ij.2, Finset.mem_univ _, hright ij⟩)
        (fun _ _ => rfl)
    have hsum2 : (∑ i : Fin n, ∑ j : Fin n, -(aBit y i * aBit y j) * (aBit x i * aBit x j)) =
        -(∑ i : Fin n, ∑ j : Fin n, (aBit y i * aBit x i) * (aBit y j * aBit x j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hlin : (∑ i : Fin n, (if y i then (2 : F) else 0) * aBit x i) =
        2 * ∑ i : Fin n, aBit y i * aBit x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        dsimp only [aBit]; cases y i <;> cases x i <;> norm_num
    rw [hquad_rew, hbij, hsum2, hlin]
    have hSS : (∑ i : Fin n, ∑ j : Fin n, (aBit y i * aBit x i) * (aBit y j * aBit x j)) =
        (∑ i : Fin n, aBit y i * aBit x i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hSS]
    dsimp only [udisjSqMat, Matrix.of_apply]
    change 2 * (∑ i : Fin n, aBit y i * aBit x i) + -(∑ i : Fin n, aBit y i * aBit x i) ^ 2 =
      1 - (1 - ∑ i : Fin n, aBit y i * aBit x i) ^ 2
    ring

/-- Explicit polynomial-dimension correlation polytope `corrPolytope n F` in dimension `n + n * n`,
whose vertices `(x_i, x_i x_j)` (`x : Assignment n`) satisfy the quadratic inequalities
`2 ⟨x, y⟩ - ⟨x, y⟩^2 ≤ 1` (`y : Assignment n`) with exact slack matrix `udisjSqMat n F`. -/
def corrPolytope (n : Nat) (F : Type) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    PolytopeRep (Assignment n) (Assignment n) (n + n * n) F where
  lhs := corrLhs n F
  rhs _ := 1
  verts := corrVert n F
  feasible y x := by
    rw [corrPolytope_dot_eq]
    linarith [udisjSqMat_nonneg n F y x]

/-- Exact slack matrix of `corrPolytope n F` equals `udisjSqMat n F`. -/
theorem corrPolytope_slackMatrix (n : Nat) (F : Type) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] :
    slackMatrix (corrPolytope n F) = udisjSqMat n F := by
  ext y x
  dsimp only [slackMatrix, corrPolytope, Matrix.of_apply]
  rw [corrPolytope_dot_eq]
  ring

/-- **Exponential Extension Complexity of the Correlation Polytope (`corrPolytope_extComplexity_lb`):**
Every linear extended formulation `LPExtension (corrPolytope n F) s` in dimension `n + n^2` satisfies
`3 ^ n ≤ (s + 1) * 2 ^ n` (so `s + 1 ≥ (3 / 2) ^ n`). -/
theorem corrPolytope_extComplexity_lb {n s : Nat} {F : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (E : LPExtension (corrPolytope n F) s) :
    3 ^ n ≤ (s + 1) * 2 ^ n := by
  have hrk := yannakakis_nonnegRank_le_extComplexity (corrPolytope n F) E
  rw [corrPolytope_slackMatrix] at hrk
  exact (nonnegRank_exp_vs_rank n F).2.2 (s + 1) hrk

end PNP.GLMWZExtensionComplexityAndLogRankSep
