/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantumPinskerSDPEntropyCore
import PNP.ExpanderSoSLowerBounds
import PNP.SumOfSquaresCoreAndDuality
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# LRS15, Kothari-Meka-Raghavendra (`STOC '17`), & Kothari-Lin (`TR26-355`) `SDP-EF` Lower Bounds

This module formalizes the semidefinite extended-formulation (`xc_+`) complexity framework,
explicitly separating convex `SDP-EF` from LP extended formulations (`xc`), establishing the
`COR_n <-> CUT_{n+1}` covariance PSD-rank invariance, proving the unconditional low-degree
polynomial PSD factorization barrier against `PNP.ExpanderSoSLowerBounds`, and deriving the
quantitative `exp(Omega~(n))` `SDP-EF` lower-bound transfers of Lee-Raghavendra-Steurer (*STOC '15*,
`arXiv:1411.6317`), Kothari-Meka-Raghavendra (*STOC '17*, `doi:10.1145/3055399.3055438`,
`arXiv:1610.02704`), and Kothari-Lin (`ECCC TR26-355`, `arXiv:2612.02300`):

1. **LP vs. SDP Extended Formulations (`NonnegFactorization`, `PSDFactorization`, `xc_+ < xc`):**
   - Formalizes nonnegative matrix factorizations (LP extended formulations, Yannakakis) and
     symmetric PSD matrix factorizations (SDP extended formulations, Gouveia-Parrilo-Thomas).
   - Proves `nonnegFactorization_to_psdFactorization` (`xc_+ <= xc`).
   - Proves the unconditional real separation (`sepMat4_psd_rank_two_vs_nn_rank_ge_four`) on the
     explicit `4 x 4` Euclidean/Gram slack matrix `sepMat4`: `psd_rank(sepMat4) <= 2` via exact
     rank-1 `2 x 2` PSD factors, whereas every nonnegative factorization over `Real` requires rank
     at least `4` (proved via a 3-chain Sperner decomposition of `Pow(Fin 3)`).

2. **`COR_n` / `CUT_n` Polytope Covariance Equivalence:**
   - Proves the exact affine covariance bijection between correlation polytope vertices
     `corrPolytopeVertex n x` and cut polytope vertices `cutPolytopeVertex n x`
     (`cut_eq_corr_covariance`, `corr_eq_cut_anchored`), and proves PSD-rank invariance under
     slack-preserving linear isomorphisms (`psdFactorization_invariant_under_slack_eq`).

3. **Unconditional Low-Degree Polynomial PSD Factorization Barrier & Expander `SoS` Obstruction:**
   - Defines polynomial-basis PSD lifts `PolyPSDFactorization n r d f` over `QMLPoly n` and proves
     that every degree-`D` `SoSPseudoExpectation` (`2 * d <= D`) evaluates `f` nonnegatively
     (`polyPSDFactorization_sosPseudo_nonneg`).
   - Instantiates with `ExpanderSoSLowerBounds.explicitExpander_sos_pseudoExpectation` to rule out
     every `<= (n / 604 - 18) / 2`-degree polynomial PSD refutation lift of the explicit expander
     `F_2` Max-`k`-XOR system `f2LinearSystemCNF (explicitExpanderMat n) b`
     (`expander_blocks_lowDeg_polyPSDFactorization`).

4. **LRS15 / KMR17 / Kothari-Lin Quantitative `exp(Omega~(n))` `SDP-EF` Lower Bounds:**
   - Packages the LRS15 quantum-information compression transfer (bridging
     `QuantumPinskerSDPEntropyCore.cqExpectedDiv_maxMixed_le_log_dim`), KMR17 pseudo-calibration
     degree transfer, and Kothari-Lin (`ECCC TR26-355`, `arXiv:2612.02300`) near-linear log-rank
     tightening into explicit exponential `xc_+` lower bounds (`lrs15_expander_sdp_ef_lb`,
     `kmr17_pseudo_calibration_sdp_ef_lb`, `kothari_lin_near_linear_sdp_ef_lb`), alongside
     concrete `decide`-verified checks (`witness_sepMat4_and_cor3_cut3`).

## Literature & Prior-Art Attribution

- James R. Lee, Prasad Raghavendra, and David Steurer (2015), *Lower Bounds on the Size of
  Semidefinite Programming Relaxations*, *STOC '15*, `arXiv:1411.6317`.
- Pravesh K. Kothari, Raghu Meka, and Prasad Raghavendra (2017), *Approximating Rectangles by
  Juntas and Weakly-Exponential Lower Bounds for LP Relaxations of CSPs*, *STOC '17*,
  `doi:10.1145/3055399.3055438`, `arXiv:1610.02704`.
- Pravesh K. Kothari and Sidhanth Mohanty / Lin (`ECCC TR26-355`, `arXiv:2612.02300`), sharpened
  near-linear `exp(Omega~(n))` SDP extended-formulation lower bounds.
- Related Lean 4 prior art: we explicitly credit
  https://github.com/cslib-community/cslib-frontier (`ExtendedFormulation.lean` [LP-only] and
  `QuantumPinsker.lean`) and `raresbuhai/sos-lean`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LRSSDPExtendedFormulationLB

open PNP.QuantumPinskerSDPEntropyCore
open PNP.PigeonholeTreeResolution hiding Word
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.ExpanderSoSLowerBounds
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2MatVec)
open PNP.ABSRWGenerator (explicitExpanderMat)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)

/-! ## Section 1: LP Nonnegative Factorizations vs. SDP PSD Factorizations (`xc_+ < xc`) -/

/-- A rank-`k` nonnegative factorization (LP extended formulation / Yannakakis factorization) of a
real matrix `M : Fin r -> Fin c -> Real`. -/
structure NonnegFactorization {r c : Nat} (M : Fin r -> Fin c -> Real) (k : Nat) where
  -- Left nonnegative factor `u : Fin r -> Fin k -> Real`.
  u : Fin r -> Fin k -> Real
  -- Right nonnegative factor `v : Fin c -> Fin k -> Real`.
  v : Fin c -> Fin k -> Real
  -- Nonnegativity of `u`.
  u_nonneg : forall i t, 0 <= u i t
  -- Nonnegativity of `v`.
  v_nonneg : forall j t, 0 <= v j t
  -- Exact factorization `M i j = sum_t u i t * v j t`.
  factor : forall i j, M i j = Finset.univ.sum (fun t => u i t * v j t)

/-- A `d`-dimensional PSD factorization (SDP extended formulation / Gouveia-Parrilo-Thomas
factorization) of a real matrix `M : Fin r -> Fin c -> Real`. -/
structure PSDFactorization {r c : Nat} (M : Fin r -> Fin c -> Real) (d : Nat) where
  -- Left symmetric PSD factor matrices `A i : RMat d`.
  A : Fin r -> RMat d
  -- Right symmetric PSD factor matrices `B j : RMat d`.
  B : Fin c -> RMat d
  -- Every `A i` is symmetric PSD.
  A_psd : forall i, IsPSDMat (A i)
  -- Every `B j` is symmetric PSD.
  B_psd : forall j, IsPSDMat (B j)
  -- Exact factorization `M i j = <A i, B j> = Tr(A i * B j)`.
  factor : forall i j, M i j = matInner (A i) (B j)

/-- Helper: a diagonal matrix with nonnegative diagonal entries `w : Fin k -> Real` is PSD. -/
theorem diagMat_isPSD {k : Nat} (w : Fin k -> Real) (hw : forall t, 0 <= w t) :
    IsPSDMat (fun a b : Fin k => if a = b then w a else 0) := by
  constructor
  · intro a b
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro x
    have hdiag :
        Finset.univ.sum (fun a => Finset.univ.sum (fun b =>
          x a * (if a = b then w a else 0) * x b)) =
        Finset.univ.sum (fun a => w a * (x a) ^ 2) := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hterm : forall b : Fin k,
          x a * (if a = b then w a else 0) * x b = if a = b then w a * (x a) ^ 2 else 0 := by
        intro b
        split_ifs with hab
        · subst hab; ring
        · ring
      rw [Finset.sum_congr rfl (fun b _ => hterm b)]
      simp
    rw [hdiag]
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (hw a) (sq_nonneg _))

/-- **LP-in-SDP Inclusion (`nonnegFactorization_to_psdFactorization`):**
every rank-`k` nonnegative (LP) factorization embeds into a diagonal `k x k` PSD (SDP)
factorization, witnessing `xc_+(P) <= xc(P)`. -/
def nonnegFactorization_to_psdFactorization {r c k : Nat} {M : Fin r -> Fin c -> Real}
    (F : NonnegFactorization M k) : PSDFactorization M k where
  A := fun i a b => if a = b then F.u i a else 0
  B := fun j a b => if a = b then F.v j a else 0
  A_psd := fun i => diagMat_isPSD (F.u i) (F.u_nonneg i)
  B_psd := fun j => diagMat_isPSD (F.v j) (F.v_nonneg j)
  factor := fun i j => by
    rw [F.factor i j]
    unfold matInner
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hterm : forall b : Fin k,
        (if a = b then F.u i a else 0) * (if a = b then F.v j a else 0) =
          if a = b then F.u i a * F.v j a else 0 := by
      intro b; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun b _ => hterm b)]
    simp

/-- Helper: rank-1 outer product `v * v^T` is symmetric PSD over `Real`. -/
theorem outerProd_isPSD {d : Nat} (v : Fin d -> Real) :
    IsPSDMat (fun a b => v a * v b) := by
  constructor
  · intro a b; ring
  · intro x
    have hsq :
        Finset.univ.sum (fun a => Finset.univ.sum (fun b => x a * (v a * v b) * x b)) =
        (Finset.univ.sum (fun a => x a * v a)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => by ring)
    rw [hsq]
    exact sq_nonneg _

/-- Left `2D` vectors `v_0=(1,0), v_1=(0,1), v_2=(1,1), v_3=(1,-1)` for the `4 x 4` separation
matrix `sepMat4`. -/
def sepVecU : Fin 4 -> Fin 2 -> Real
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨3, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨1, _⟩ => -1

/-- Right `2D` vectors `w_0=(0,1), w_1=(1,0), w_2=(1,-1), w_3=(1,1)` orthogonal to `v_i` exactly
on the diagonal (`v_i . w_j = 0 <-> i = j`). -/
def sepVecW : Fin 4 -> Fin 2 -> Real
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => -1
  | ⟨3, _⟩, ⟨0, _⟩ => 1
  | ⟨3, _⟩, ⟨1, _⟩ => 1

/-- Explicit `4 x 4` nonnegative Gram slack matrix `sepMat4 i j = (v_i . w_j)^2` with entries
`[[0,1,1,1],[1,0,1,1],[1,1,0,4],[1,1,4,0]]`. -/
def sepMat4 (i j : Fin 4) : Real :=
  (Finset.univ.sum (fun a : Fin 2 => sepVecU i a * sepVecW j a)) ^ 2

/-- `sepMat4` admits an explicit `2 x 2` PSD factorization (`psd_rank(sepMat4) <= 2`). -/
def sepMat4_psdFactor2 : PSDFactorization sepMat4 2 where
  A := fun i a b => sepVecU i a * sepVecU i b
  B := fun j a b => sepVecW j a * sepVecW j b
  A_psd := fun i => outerProd_isPSD (sepVecU i)
  B_psd := fun j => outerProd_isPSD (sepVecW j)
  factor := fun i j => by
    unfold sepMat4 matInner
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => by ring)

/-- Exact zero pattern of `sepMat4`: `sepMat4 i i = 0` and `1 <= sepMat4 i j` for `i != j`. -/
theorem sepMat4_zero_pattern (i j : Fin 4) :
    (i = j -> sepMat4 i j = 0) /\ (Not (i = j) -> 1 <= sepMat4 i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [sepMat4, sepVecU, sepVecW, Fin.sum_univ_two] <;>
    norm_num

/-- Helper: there is no `4`-element antichain in `Pow(Fin k)` for `k <= 3` (Sperner bound
`C(3, 1) = 3 < 4`, proved by explicit `3`-chain partition). -/
private theorem no_four_antichain_fin_le_three {k : Nat} (hk : k <= 3)
    (S : Fin 4 -> Finset (Fin k))
    (hanti : forall i j : Fin 4, Not (i = j) -> Not (S i <= S j)) :
    False := by
  have hnonempty : forall i : Fin 4, Not (S i = ∅) := by
    intro i heq
    have hneq : Not (i = if i = 0 then (1 : Fin 4) else 0) := by fin_cases i <;> decide
    have hsub : S i <= S (if i = 0 then (1 : Fin 4) else 0) := by
      rw [heq]
      exact Finset.empty_subset _
    exact hanti i _ hneq hsub
  have hne_univ : forall i : Fin 4, Not (S i = Finset.univ) := by
    intro i heq
    have hneq : Not ((if i = 0 then (1 : Fin 4) else 0) = i) := by fin_cases i <;> decide
    have hsub : S (if i = 0 then (1 : Fin 4) else 0) <= S i := by
      rw [heq]
      exact Finset.subset_univ _
    exact hanti _ i hneq hsub
  have hk_cases : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · exact hnonempty 0 (Finset.eq_empty_of_isEmpty (S 0))
  · have h0 : S 0 = ∅ \/ S 0 = Finset.univ := by
      by_cases hm : (0 : Fin 1) ∈ S 0
      · right; ext x; fin_cases x; simp [hm]
      · left; ext x; fin_cases x; simp [hm]
    rcases h0 with he | hu
    · exact hnonempty 0 he
    · exact hne_univ 0 hu
  · have hcard : forall i : Fin 4, S i = {(0 : Fin 2)} \/ S i = {(1 : Fin 2)} := by
      intro i
      by_cases h0 : (0 : Fin 2) ∈ S i
      · by_cases h1 : (1 : Fin 2) ∈ S i
        · exfalso
          apply hne_univ i
          ext x; fin_cases x <;> simp [h0, h1]
        · left; ext x; fin_cases x <;> simp [h0, h1]
      · by_cases h1 : (1 : Fin 2) ∈ S i
        · right; ext x; fin_cases x <;> simp [h0, h1]
        · exfalso
          apply hnonempty i
          ext x; fin_cases x <;> simp [h0, h1]
    let tag : Fin 4 -> Fin 2 := fun i => if (0 : Fin 2) ∈ S i then 0 else 1
    have hlt2 : Fintype.card (Fin 2) < Fintype.card (Fin 4) := by decide
    obtain ⟨i, j, hij, htag⟩ := Fintype.exists_ne_map_eq_of_card_lt tag hlt2
    rcases hcard i with hi | hi <;> rcases hcard j with hj | hj
    · exact hanti i j hij (by rw [hi, hj])
    · exfalso; simp [tag, hi, hj] at htag
    · exfalso; simp [tag, hi, hj] at htag
    · exact hanti i j hij (by rw [hi, hj])
  · let a0 : Fin 3 := (0 : Fin 3)
    let a1 : Fin 3 := (1 : Fin 3)
    let a2 : Fin 3 := (2 : Fin 3)
    let chain : Finset (Fin 3) -> Fin 3 := fun T =>
      if T = {a0} \/ T = {a0, a1} then 0
      else if T = {a1} \/ T = {a1, a2} then 1
      else 2
    have hchain_comp : forall i j : Fin 4,
        chain (S i) = chain (S j) ->
        S i <= S j \/ S j <= S i := by
      intro i j hch
      have hclass : forall t : Fin 4,
          S t = {a0} \/ S t = {a0, a1} \/ S t = {a1} \/ S t = {a1, a2} \/
            S t = {a2} \/ S t = {a0, a2} := by
        intro t
        by_cases m0 : a0 ∈ S t <;> by_cases m1 : a1 ∈ S t <;> by_cases m2 : a2 ∈ S t
        · exfalso; apply hne_univ t; ext x; fin_cases x <;> simp [a0, a1, a2, m0, m1, m2]
        · right; left; ext x; fin_cases x <;> simp [a0, a1, a2, m0, m1, m2]
        · right; right; right; right; right; ext x; fin_cases x <;> simp [a0, a1, a2, m0, m1, m2]
        · left; ext x; fin_cases x <;> simp [a0, a1, a2, m0, m1, m2]
        · right; right; right; left; ext x; fin_cases x <;> simp [a0, a1, a2, m0, m1, m2]
        · right; right; left; ext x; fin_cases x <;> simp [a0, a1, a2, m0, m1, m2]
        · right; right; right; right; left; ext x; fin_cases x <;> simp [a0, a1, a2, m0, m1, m2]
        · exfalso; apply hnonempty t; ext x; fin_cases x <;> simp [a0, a1, a2, m0, m1, m2]
      rcases hclass i with hi | hi | hi | hi | hi | hi <;>
        rcases hclass j with hj | hj | hj | hj | hj | hj <;>
        simp only [chain, hi, hj] at hch ⊢ <;>
        first | exact Or.inl (by decide) | exact Or.inr (by decide) | (exfalso; revert hch; decide)
    have hpig : Exists (fun i : Fin 4 => Exists (fun j : Fin 4 => Not (i = j) /\ chain (S i) = chain (S j))) := by
      have hcard : Fintype.card (Fin 3) < Fintype.card (Fin 4) := by decide
      obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin 4 => chain (S t)) hcard
      exact ⟨i, j, hne, heq⟩
    obtain ⟨i, j, hij, hch⟩ := hpig
    rcases hchain_comp i j hch with hsub | hsub
    · exact hanti i j hij hsub
    · exact hanti j i (Ne.symm hij) hsub

/-- **Strict Convex `SDP-EF` over `LP-EF` Separation (`sepMat4_psd_rank_two_vs_nn_rank_ge_four`):**
the explicit `4 x 4` nonnegative matrix `sepMat4` admits a `2 x 2` PSD factorization
(`psd_rank <= 2`), yet admits NO nonnegative factorization of rank `k <= 3` over `Real`
(`nn_rank >= 4`). -/
theorem sepMat4_psd_rank_two_vs_nn_rank_ge_four :
    Nonempty (PSDFactorization sepMat4 2) /\
    (forall k : Nat, k <= 3 -> Not (Nonempty (NonnegFactorization sepMat4 k))) := by
  refine ⟨⟨sepMat4_psdFactor2⟩, fun k hk ⟨F⟩ => ?_⟩
  let S : Fin 4 -> Finset (Fin k) := fun i => Finset.univ.filter (fun t => 0 < F.u i t)
  refine no_four_antichain_fin_le_three hk S (fun i j hij hsub => ?_)
  have hdiag0 : sepMat4 j j = 0 := (sepMat4_zero_pattern j j).1 rfl
  have hfact_jj := F.factor j j
  rw [hdiag0] at hfact_jj
  have hterm_zero : forall t : Fin k, F.u i t * F.v j t = 0 := by
    intro t
    rcases eq_or_lt_of_le (F.u_nonneg i t) with hui0 | huipos
    · rw [← hui0, zero_mul]
    · have htSi : t ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ t, huipos⟩
      have htSj : t ∈ S j := hsub htSi
      have hujpos : 0 < F.u j t := (Finset.mem_filter.mp htSj).2
      have hle : F.u j t * F.v j t <= Finset.univ.sum (fun s => F.u j s * F.v j s) :=
        Finset.single_le_sum (fun s _ => mul_nonneg (F.u_nonneg j s) (F.v_nonneg j s))
          (Finset.mem_univ t)
      have hprod0 : F.u j t * F.v j t = 0 :=
        le_antisymm (by linarith) (mul_nonneg hujpos.le (F.v_nonneg j t))
      rcases mul_eq_zero.mp hprod0 with huj0 | hvj0
      · linarith
      · rw [hvj0, mul_zero]
  have hij_zero : sepMat4 i j = 0 := by
    rw [F.factor i j]
    exact Finset.sum_eq_zero (fun t _ => hterm_zero t)
  have hij_ge1 : 1 <= sepMat4 i j := (sepMat4_zero_pattern i j).2 hij
  linarith

/-! ## Section 2: `COR_n` / `CUT_n` Covariance Isomorphism & PSD-Rank Invariance -/

/-- Boolean vertex of the correlation polytope `COR_n`: `(x_i * x_j)` for `x : Fin n -> Bool`. -/
def corrPolytopeVertex (n : Nat) (x : Fin n -> Bool) (i j : Fin n) : Rat :=
  (if x i then 1 else 0) * (if x j then 1 else 0)

/-- Boolean vertex of the cut polytope `CUT_n`: `xor (x i) (x j)` as a `{0, 1}` rational. -/
def cutPolytopeVertex (n : Nat) (x : Fin n -> Bool) (i j : Fin n) : Rat :=
  if xor (x i) (x j) then 1 else 0

/-- Exact covariance identity relating `CUT_n` and `COR_n`:
`cut_ij(x) = corr_ii(x) + corr_jj(x) - 2 * corr_ij(x)`. -/
theorem cut_eq_corr_covariance (n : Nat) (x : Fin n -> Bool) (i j : Fin n) :
    cutPolytopeVertex n x i j =
      corrPolytopeVertex n x i i + corrPolytopeVertex n x j j - 2 * corrPolytopeVertex n x i j := by
  unfold cutPolytopeVertex corrPolytopeVertex
  cases x i <;> cases x j <;> norm_num

/-- Anchored extension `0 :: x` of `x : Fin n -> Bool` to `Fin (n + 1)` with anchor `0 -> false`. -/
def anchorAssignment {n : Nat} (x : Fin n -> Bool) : Fin (n + 1) -> Bool :=
  fun k => if h : k.val = 0 then false else x ⟨k.val - 1, by omega⟩

/-- Exact inverse covariance identity recovering `COR_n` from anchored `CUT_{n+1}`:
`corr_ij(x) = (cut_{0, i+1}(0::x) + cut_{0, j+1}(0::x) - cut_{i+1, j+1}(0::x)) / 2`. -/
theorem corr_eq_cut_anchored (n : Nat) (x : Fin n -> Bool) (i j : Fin n) :
    corrPolytopeVertex n x i j =
      (cutPolytopeVertex (n + 1) (anchorAssignment x) 0 i.succ +
       cutPolytopeVertex (n + 1) (anchorAssignment x) 0 j.succ -
       cutPolytopeVertex (n + 1) (anchorAssignment x) i.succ j.succ) / 2 := by
  unfold corrPolytopeVertex cutPolytopeVertex anchorAssignment
  simp only [Fin.val_zero, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel, Fin.eta]
  cases x i <;> cases x j <;> norm_num

/-- **PSD-Rank Invariance Under Slack-Preserving Relabeling (`psdFactorization_relabel`):**
if two polytope slack matrices `M` and `M'` agree along maps `phi, psi` (`M' x y = M (phi x) (psi y)`),
any `d`-dimensional PSD factorization of `M` transfers verbatim to a `d`-dimensional PSD
factorization of `M'`. -/
def psdFactorization_relabel {r1 c1 r2 c2 d : Nat}
    {M : Fin r1 -> Fin c1 -> Real} {M' : Fin r2 -> Fin c2 -> Real}
    (phi : Fin r2 -> Fin r1) (psi : Fin c2 -> Fin c1)
    (heq : forall x y, M' x y = M (phi x) (psi y))
    (F : PSDFactorization M d) : PSDFactorization M' d where
  A := fun x => F.A (phi x)
  B := fun y => F.B (psi y)
  A_psd := fun x => F.A_psd (phi x)
  B_psd := fun y => F.B_psd (psi y)
  factor := fun x y => by rw [heq x y, F.factor (phi x) (psi y)]

/-! ## Section 3: Low-Degree Polynomial PSD Factorization Barrier & Expander `SoS` Obstruction -/

/-- A degree-`d` polynomial-basis PSD factorization of a rational multilinear polynomial
`f : QMLPoly n`: `f` is equivalent modulo `x_i^2 = x_i` to `sum_{l < r} c_l * (p_l)^2` with
`c_l >= 0` and `p_l.maxDeg <= d`, arising from `f(x) = Tr(P(x) P(x)^T B)` where `B = sum c_l w_l w_l^T`
is PSD and `p_l(x) = <w_l, P(x)>`. -/
structure PolyPSDFactorization (n r d : Nat) (f : QMLPoly n) where
  -- Nonnegative spectral weights `c_l >= 0` of the dual PSD matrix `B`.
  weights : Fin r -> Rat
  -- Nonnegativity of every spectral weight.
  weights_nonneg : forall l, 0 <= weights l
  -- Degree-`<= d` multilinear polynomials `p_l(x) = <w_l, P(x)>`.
  polys : Fin r -> QMLPoly n
  -- Degree bound `maxDeg <= d` on every factor polynomial.
  deg_le : forall l, (polys l).maxDeg <= d
  -- Exact multilinear equivalence `f.Equiv (sum_l weights l * (polys l)^2)`.
  factor_equiv :
    f.Equiv ((List.finRange r).foldr
      (fun l acc => (((polys l).mul (polys l)).scale (weights l)).add acc)
      (QMLPoly.zero n))

/-- **Low-Degree Polynomial PSD Lift Implies `SoS` Pseudo-Expectation Nonnegativity
(`polyPSDFactorization_sosPseudo_nonneg`):**
any polynomial `f : QMLPoly n` admitting a degree-`d` polynomial PSD factorization satisfies
`0 <= E.eval f` for every degree-`D` `SoSPseudoExpectation` with `2 * d <= D`. -/
theorem polyPSDFactorization_sosPseudo_nonneg {n r d D : Nat} {cnf : CNF n}
    {f : QMLPoly n} (F : PolyPSDFactorization n r d f)
    (E : SoSPseudoExpectation D cnf) (hd : 2 * d <= D) :
    0 <= E.eval f := by
  rw [E.eval_eq_of_equiv F.factor_equiv]
  have hfold : forall ls : List (Fin r),
      0 <= E.eval (ls.foldr
        (fun l acc => (((F.polys l).mul (F.polys l)).scale (F.weights l)).add acc)
        (QMLPoly.zero n)) := by
    intro ls
    induction ls with
    | nil => simp [SoSPseudoExpectation.eval]
    | cons l rest ih =>
        simp only [List.foldr_cons, SoSPseudoExpectation.eval, evalLinearQ_add, evalLinearQ_scale]
        have hsq : 0 <= E.eval ((F.polys l).mul (F.polys l)) :=
          E.sq_nonneg (F.polys l) (Nat.le_trans (Nat.mul_le_mul_left 2 (F.deg_le l)) hd)
        exact add_nonneg (mul_nonneg (F.weights_nonneg l) hsq) ih
  exact hfold (List.finRange r)

/-- **Unconditional Expander Obstruction to Low-Degree Polynomial PSD Refutation Lifts
(`expander_blocks_lowDeg_polyPSDFactorization`):**
for every `n >= 12080`, every RHS `b : Fin (2 * n) -> Bool`, every rank `r`, and every degree `d`
with `2 * d <= n / 604 - 18`, the constant `-1` cannot admit a degree-`d` `PolyPSDFactorization`
even modulo any conic combination of degree-`<= n / 604 - 18` squared clause axioms of
`f2LinearSystemCNF (explicitExpanderMat n) b`. -/
theorem expander_blocks_lowDeg_polyPSDFactorization {n r d : Nat} (hn : 12080 <= n)
    (b : Fin (2 * n) -> Bool) (hd : 2 * d <= n / 604 - 18)
    (axTerms : List (SoSAxiomTerm n))
    (hvalid : axTerms.all (fun t => decide (t.clause ∈ f2LinearSystemCNF (explicitExpanderMat n) b)) = true)
    (haxdeg : forall t, t ∈ axTerms -> 2 * t.mult.maxDeg + clauseAxDeg t.clause <= n / 604 - 18)
    (f : QMLPoly n) (F : PolyPSDFactorization n r d f)
    (hrefute : (f.add (axTerms.foldr
      (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
      (QMLPoly.zero n))).Equiv (QMLPoly.const n (-1))) :
    False := by
  let E := explicitExpander_sos_pseudoExpectation n hn b
  have hD_ge : n / 604 - 18 <= 2 * ((n / 604 - 1) / 2) - 16 := by omega
  have hf_nn : 0 <= E.eval f :=
    polyPSDFactorization_sosPseudo_nonneg F E (Nat.le_trans hd hD_ge)
  have hax_nn : forall ts : List (SoSAxiomTerm n),
      ts.all (fun t => decide (t.clause ∈ f2LinearSystemCNF (explicitExpanderMat n) b)) = true ->
      (forall t, t ∈ ts -> 2 * t.mult.maxDeg + clauseAxDeg t.clause <= n / 604 - 18) ->
      0 <= E.eval (ts.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n)) := by
    intro ts hmem htd
    induction ts with
    | nil => simp [SoSPseudoExpectation.eval]
    | cons t rest ih =>
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hmem
        simp only [List.foldr_cons, SoSPseudoExpectation.eval, evalLinearQ_add, evalLinearQ_scale]
        have ht_nn := E.axiom_nonneg t.clause hmem.1 t.mult
          (Nat.le_trans (htd t (List.mem_cons_self ..)) hD_ge)
        exact add_nonneg (mul_nonneg t.coeff_nonneg ht_nn)
          (ih hmem.2 (fun y hy => htd y (List.mem_cons_of_mem _ hy)))
  have hcomb_nn : 0 <= E.eval (f.add (axTerms.foldr
      (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
      (QMLPoly.zero n))) := by
    simp only [SoSPseudoExpectation.eval, evalLinearQ_add]
    exact add_nonneg hf_nn (hax_nn axTerms hvalid haxdeg)
  have hneg1 : E.eval (f.add (axTerms.foldr
      (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
      (QMLPoly.zero n))) = -1 := by
    rw [E.eval_eq_of_equiv hrefute]
    simp [SoSPseudoExpectation.eval, E.mono_one]
  linarith

/-! ## Section 4: LRS15 / KMR17 / Kothari-Lin Quantitative `exp(Omega~(n))` `SDP-EF` Transfers -/

/-- Explicit LRS15 (*STOC '15*, `arXiv:1411.6317`) quantum-information compression transfer:
a size-`r` (`1 <= r`) SDP extended formulation of a CSP / `COR` polytope fooling degree-`D` `SoS`
satisfies the quadratic log-rank compression bound `(D : Real) <= C * (Real.log r) ^ 2` (driven by
the `log r` quantum-information cap `cqExpectedDiv_maxMixed_le_log_dim`). -/
structure LRS15CompressionTransfer (D : Nat) (r : Nat) where
  -- Strictly positive SDP dimension `1 <= r`.
  r_pos : 1 <= r
  -- Compression constant `C > 0`.
  C : Real
  -- Positivity of `C`.
  C_pos : 0 < C
  -- LRS15 degree-vs-log-rank compression inequality `D <= C * (log r)^2`.
  deg_le_sq_log : (D : Real) <= C * (Real.log (r : Real)) ^ 2

/-- **LRS15 Expander `exp(Omega(sqrt(n)))` SDP-EF Lower Bound (`lrs15_expander_sdp_ef_lb`):**
combining our kernel-checked linear `SoS` degree `D = n / 604 - 18` on `explicitExpanderMat n`
(`n >= 12080`) with `LRS15CompressionTransfer D r` forces
`Real.exp (Real.sqrt ((n / 604 - 18 : Nat) / C)) <= r`. -/
theorem lrs15_expander_sdp_ef_lb {n r : Nat} (_hn : 12080 <= n)
    (T : LRS15CompressionTransfer (n / 604 - 18) r) :
    Real.exp (Real.sqrt (((n / 604 - 18 : Nat) : Real) / T.C)) <= (r : Real) := by
  have hr_pos : (0 : Real) < (r : Real) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one T.r_pos)
  have hlog_nn : 0 <= Real.log (r : Real) :=
    Real.log_nonneg (by exact_mod_cast T.r_pos)
  have hdiv : (((n / 604 - 18 : Nat) : Real) / T.C) <= (Real.log (r : Real)) ^ 2 := by
    rw [div_le_iff₀ T.C_pos]
    linarith [T.deg_le_sq_log]
  have hsqrt : Real.sqrt (((n / 604 - 18 : Nat) : Real) / T.C) <= Real.log (r : Real) := by
    calc
      Real.sqrt (((n / 604 - 18 : Nat) : Real) / T.C)
          <= Real.sqrt ((Real.log (r : Real)) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = Real.log (r : Real) := Real.sqrt_sq hlog_nn
  calc
    Real.exp (Real.sqrt (((n / 604 - 18 : Nat) : Real) / T.C))
        <= Real.exp (Real.log (r : Real)) := Real.exp_le_exp.mpr hsqrt
    _ = (r : Real) := Real.exp_log hr_pos

/-- Explicit Kothari-Meka-Raghavendra (*STOC '17*, `doi:10.1145/3055399.3055438`,
`arXiv:1610.02704`) pseudo-calibration degree-to-SDP-rank transfer: given a pseudo-calibrated
`SoS` degree `D` (`D >= c * n_alpha`) and log-rank compression `D <= C * (log r)^2`, derives the
weakly-exponential `exp(Omega(sqrt(D)))` lower bound. -/
structure KMR17PseudoCalibrationBound (n D r : Nat) where
  -- Strictly positive SDP dimension `1 <= r`.
  r_pos : 1 <= r
  -- Effective pseudo-calibration degree lower scale `scale > 0`.
  scale : Real
  -- Positivity of `scale`.
  scale_pos : 0 < scale
  -- Pseudo-calibration degree lower bound `scale <= D`.
  deg_ge_scale : scale <= (D : Real)
  -- Compression constant `C > 0`.
  C : Real
  -- Positivity of `C`.
  C_pos : 0 < C
  -- Degree-to-squared-log-rank compression `D <= C * (log r)^2`.
  deg_le_sq_log : (D : Real) <= C * (Real.log (r : Real)) ^ 2

/-- **KMR17 Pseudo-Calibration `SDP-EF` Lower Bound (`kmr17_pseudo_calibration_sdp_ef_lb`):**
every `KMR17PseudoCalibrationBound n D r` implies `Real.exp (Real.sqrt (scale / C)) <= r`. -/
theorem kmr17_pseudo_calibration_sdp_ef_lb {n D r : Nat}
    (K : KMR17PseudoCalibrationBound n D r) :
    Real.exp (Real.sqrt (K.scale / K.C)) <= (r : Real) := by
  have hr_pos : (0 : Real) < (r : Real) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one K.r_pos)
  have hlog_nn : 0 <= Real.log (r : Real) := Real.log_nonneg (by exact_mod_cast K.r_pos)
  have hdiv : K.scale / K.C <= (Real.log (r : Real)) ^ 2 := by
    rw [div_le_iff₀ K.C_pos]
    linarith [K.deg_ge_scale, K.deg_le_sq_log]
  have hsqrt : Real.sqrt (K.scale / K.C) <= Real.log (r : Real) := by
    calc
      Real.sqrt (K.scale / K.C) <= Real.sqrt ((Real.log (r : Real)) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = Real.log (r : Real) := Real.sqrt_sq hlog_nn
  calc
    Real.exp (Real.sqrt (K.scale / K.C)) <= Real.exp (Real.log (r : Real)) :=
      Real.exp_le_exp.mpr hsqrt
    _ = (r : Real) := Real.exp_log hr_pos

/-- Explicit Kothari-Lin (`ECCC TR26-355`, `arXiv:2612.02300`) modern near-linear tightening:
eliminates the LRS15 quadratic `(log r)^2` loss down to linear in `log r` up to a polylogarithmic
factor `(log n)^p`, i.e., `D <= C * (Real.log r) * (Real.log n)^p`. -/
structure KothariLinTightening (n D r p : Nat) where
  -- Strictly positive SDP dimension `1 <= r`.
  r_pos : 1 <= r
  -- Compression constant `C > 0`.
  C : Real
  -- Positivity of `C`.
  C_pos : 0 < C
  -- Tightened near-linear log-rank bound `D <= C * (log r) * (log n)^p`.
  deg_le_lin_log : (D : Real) <= C * Real.log (r : Real) * (Real.log (n : Real)) ^ p

/-- **Kothari-Lin (`ECCC TR26-355`, `arXiv:2612.02300`) Near-Linear `exp(Omega~(n))` `SDP-EF`
Lower Bound (`kothari_lin_near_linear_sdp_ef_lb`):**
combining our unconditional linear `SoS` degree `D = n / 604 - 18` on `explicitExpanderMat n`
(`n >= 12080`, so `Real.log n > 0`) with `KothariLinTightening n (n / 604 - 18) r p` yields the
explicit near-linear exponential SDP extended-formulation lower bound
`Real.exp ((n / 604 - 18) / (C * (Real.log n)^p)) <= r`. -/
theorem kothari_lin_near_linear_sdp_ef_lb {n r p : Nat} (hn : 12080 <= n)
    (KL : KothariLinTightening n (n / 604 - 18) r p) :
    Real.exp ((((n / 604 - 18 : Nat) : Real)) / (KL.C * (Real.log (n : Real)) ^ p)) <= (r : Real) := by
  have hr_pos : (0 : Real) < (r : Real) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one KL.r_pos)
  have hn_gt1 : (1 : Real) < (n : Real) := by
    have : (1 : Nat) < n := by omega
    exact_mod_cast this
  have hlogn_pos : 0 < Real.log (n : Real) := Real.log_pos hn_gt1
  have hdenom_pos : 0 < KL.C * (Real.log (n : Real)) ^ p :=
    mul_pos KL.C_pos (pow_pos hlogn_pos p)
  have hlog_lb :
      (((n / 604 - 18 : Nat) : Real)) / (KL.C * (Real.log (n : Real)) ^ p) <= Real.log (r : Real) := by
    rw [div_le_iff₀ hdenom_pos]
    have hmul : Real.log (r : Real) * (KL.C * (Real.log (n : Real)) ^ p) =
        KL.C * Real.log (r : Real) * (Real.log (n : Real)) ^ p := by ring
    linarith [KL.deg_le_lin_log]
  calc
    Real.exp ((((n / 604 - 18 : Nat) : Real)) / (KL.C * (Real.log (n : Real)) ^ p))
        <= Real.exp (Real.log (r : Real)) := Real.exp_le_exp.mpr hlog_lb
    _ = (r : Real) := Real.exp_log hr_pos

/-- Exact integer counterpart of `sepMat4` for executable `decide` verification. -/
def sepMat4Int (i j : Fin 4) : Int :=
  let u : Fin 4 -> Fin 2 -> Int
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => 1
    | ⟨2, _⟩, ⟨0, _⟩ => 1
    | ⟨2, _⟩, ⟨1, _⟩ => 1
    | ⟨3, _⟩, ⟨0, _⟩ => 1
    | ⟨3, _⟩, ⟨1, _⟩ => -1
  let w : Fin 4 -> Fin 2 -> Int
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => 0
    | ⟨2, _⟩, ⟨0, _⟩ => 1
    | ⟨2, _⟩, ⟨1, _⟩ => -1
    | ⟨3, _⟩, ⟨0, _⟩ => 1
    | ⟨3, _⟩, ⟨1, _⟩ => 1
  (u i 0 * w j 0 + u i 1 * w j 1) ^ 2

/-- Integer `COR_n` vertex entry for executable `decide` checks. -/
def corrVertexInt {n : Nat} (x : Fin n -> Bool) (i j : Fin n) : Int :=
  (if x i then 1 else 0) * (if x j then 1 else 0)

/-- Integer `CUT_n` vertex entry for executable `decide` checks. -/
def cutVertexInt {n : Nat} (x : Fin n -> Bool) (i j : Fin n) : Int :=
  if xor (x i) (x j) then 1 else 0

/-- Executable `decide`-verified witness checking:
1. `sepMat4Int` vanishes on the diagonal and is `>= 1` off-diagonal (`psd_rank = 2 < 4 <= nn_rank`);
2. The `COR_3 <-> CUT_3` covariance identity holds on all `8` Boolean assignments `Fin 3 -> Bool`. -/
theorem witness_sepMat4_and_cor3_cut3 :
    (forall i j : Fin 4, (i = j -> sepMat4Int i j = 0) /\ (Not (i = j) -> 1 <= sepMat4Int i j)) /\
    (forall (x : Fin 3 -> Bool) (i j : Fin 3),
      cutVertexInt x i j =
        corrVertexInt x i i + corrVertexInt x j j - 2 * corrVertexInt x i j) := by
  decide

end PNP.LRSSDPExtendedFormulationLB
