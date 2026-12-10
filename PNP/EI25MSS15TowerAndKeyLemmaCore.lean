/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EI25OneStiflingResXorLiftingCore
import PNP.MSS15InterlacingRamanujanCore
import PNP.ExpanderRestrictionAndTseitinCore
import PNP.ResXorStiflingBoundedDepthLB
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated `MSS15` Ramanujan Tower & Amortized-Closure Key Lemma (`EI '25` §5.1)

This module formalizes Section 5 of Klim Efremenko and Dmitry Itsykson, *Amortized Closure and Its
Applications in Lifting for Resolution over Parities* (*CCC 2025*, LIPIcs Vol. 339, Art. 8,
pp. 8:1–8:24, `doi:10.4230/LIPIcs.CCC.2025.8`; full version ECCC `TR25-039`,
https://eccc.weizmann.ac.il/report/2025/039/), together with the self-contained inline `2`-stifling
random-walk engine of Alekseev–Itsykson (*STOC 2025*, `doi:10.1145/3717823.3718150`; ECCC
`TR24-128`, https://eccc.weizmann.ac.il/report/2024/128/) and the iterated Marcus–Spielman–
Srivastava (`MSS '15a`) `2`-lift Ramanujan expander tower.

## Contents

1. **Iterated `MSS15` `2`-Lift Ramanujan Expander Tower & Rayleigh Bridge (`Section 1`):**
   - Explicit `SimpleGraphSpec (n + n)` `2`-lift construction `twoLiftGraph` preserving `d`-regularity,
     bipartiteness, characteristic polynomial factorization, and simple top eigenspace
     `ker(A - d I) = span {1}`.
   - Real symmetric (`IsHermitian`) orthonormal-eigenbasis Rayleigh bridge converting charpoly root
     bounds + simple top eigenspace directly into `cheeger_edge_expansion_of_spectral_gap`.
   - Unconditional `MSS15` `2`-lift tower `mss15_iterated_twoLift_tower` (`n_k = 2 ^ (k + 1) * d`,
     `d ≥ 15`, `2 √(d - 1) < d / 2` via `15 ^ 2 = 225 > 224 = 16 * 14`, `α = 1 / 2`) converted into
     `TseitinGraph` with exact degree, edge-count, and cut-expansion bounds.
2. **Amortized-Closure Key Lemma (`Section 2`, *CCC '25* `Lemma 38` & `Claim 39`, `[EI25-E5]`):**
   - `ei25_claim39_free_system_prob`: exact affine solution-count identity `2 ^ r * |sols| = |Σ|`
     for satisfiable linear systems over the safe-system free coordinates.
   - `ei25_lemma38_amortized_closure_prob`: exact probability bound
     `2 ^ |Cl~(L(Ψ))| * |{τ ∈ Σ | τ ⊨ Ψ}| ≤ 2 ^ |Cl~(L(Φ))| * |Σ|` incorporating the `[EI25-E5]`
     explicit unsatisfiable-`Ψ'` branch (`Pr = 0`), plus a concrete `[EI25-E5]` UNSAT witness.
-/

set_option autoImplicit false

namespace PNP.EI25MSS15TowerAndKeyLemmaCore

open scoped BigOperators
open Polynomial Matrix
open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize
open PNP.ResXorLinearAlgebraCore PNP.ResXorStiflingBoundedDepthLB
open PNP.ExpanderRestrictionAndTseitinCore
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec HasMaxDeg nbrs mem_nbrs_iff nodup_nbrs)
open PNP.SlySunPhaseCoexistenceHardnessCore (completeBipartiteGraph)
open PNP.MSS15InterlacingRamanujanCore (GraphEdge edgeOfAdj edgeOfAdj_symm signedAdjMatrix
  isHermitian_signedAdjMatrix signedPosAdj signedNegAdj twoLiftBlockAdj
  twoLift_charpoly_factorization k_d_d_isBipartiteRamanujan
  mss15a_bipartite_ramanujan_twoLift_existence cheeger_edge_expansion_of_spectral_gap)
open PNP.EI25ClosureAndAmortizedClosureCore
open PNP.EI25OneStiflingResXorLiftingCore

/-! ## Section 1: Iterated `MSS15` `2`-Lift Ramanujan Tower & Rayleigh Bridge -/

section MSS15TowerAndRayleigh

/-- Explicit `SimpleGraphSpec (n + n)` encoding the signed `2`-lift of `G` under signing `s`:
within each sheet (`inl`–`inl` or `inr`–`inr`) edges with `s e = true` run in parallel, while
edges with `s e = false` cross between sheets (`inl`–`inr` and `inr`–`inl`). -/
def twoLiftGraph {n : Nat} (G : SimpleGraphSpec n) (s : GraphEdge G → Bool) :
    SimpleGraphSpec (n + n) where
  adj x y :=
    match finSumFinEquiv.symm x, finSumFinEquiv.symm y with
    | Sum.inl u, Sum.inl v => if h : G.adj u v = true then s (edgeOfAdj h) else false
    | Sum.inr u, Sum.inr v => if h : G.adj u v = true then s (edgeOfAdj h) else false
    | Sum.inl u, Sum.inr v => if h : G.adj u v = true then !(s (edgeOfAdj h)) else false
    | Sum.inr u, Sum.inl v => if h : G.adj u v = true then !(s (edgeOfAdj h)) else false
  symm x y := by
    cases hx : finSumFinEquiv.symm x with
    | inl u =>
        cases hy : finSumFinEquiv.symm y with
        | inl v =>
            by_cases huv : G.adj u v = true
            · have hvu : G.adj v u = true := by rwa [G.symm]
              simp only [huv, hvu, ↓reduceDIte]
              exact congrArg s (edgeOfAdj_symm huv).symm
            · have hvu : ¬ (G.adj v u = true) := fun h => huv (by rwa [G.symm])
              simp [huv, hvu]
        | inr v =>
            by_cases huv : G.adj u v = true
            · have hvu : G.adj v u = true := by rwa [G.symm]
              simp only [huv, hvu, ↓reduceDIte]
              exact congrArg (fun e => !(s e)) (edgeOfAdj_symm huv).symm
            · have hvu : ¬ (G.adj v u = true) := fun h => huv (by rwa [G.symm])
              simp [huv, hvu]
    | inr u =>
        cases hy : finSumFinEquiv.symm y with
        | inl v =>
            by_cases huv : G.adj u v = true
            · have hvu : G.adj v u = true := by rwa [G.symm]
              simp only [huv, hvu, ↓reduceDIte]
              exact congrArg (fun e => !(s e)) (edgeOfAdj_symm huv).symm
            · have hvu : ¬ (G.adj v u = true) := fun h => huv (by rwa [G.symm])
              simp [huv, hvu]
        | inr v =>
            by_cases huv : G.adj u v = true
            · have hvu : G.adj v u = true := by rwa [G.symm]
              simp only [huv, hvu, ↓reduceDIte]
              exact congrArg s (edgeOfAdj_symm huv).symm
            · have hvu : ¬ (G.adj v u = true) := fun h => huv (by rwa [G.symm])
              simp [huv, hvu]
  irrefl x := by
    cases hx : finSumFinEquiv.symm x with
    | inl u => simp [G.irrefl u]
    | inr u => simp [G.irrefl u]

/-- The unsigned adjacency matrix of `twoLiftGraph G s` equals `twoLiftBlockAdj G s` reindexed
along `finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)`. -/
theorem twoLiftGraph_adj_eq_reindex {n : Nat} (G : SimpleGraphSpec n) (s : GraphEdge G → Bool) :
    signedAdjMatrix (twoLiftGraph G s) (fun _ => true) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (twoLiftBlockAdj G s) := by
  ext x y
  simp only [signedAdjMatrix, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    twoLiftBlockAdj, twoLiftGraph]
  cases hx : finSumFinEquiv.symm x with
  | inl u =>
      cases hy : finSumFinEquiv.symm y with
      | inl v =>
          simp only [Matrix.fromBlocks_apply₁₁, signedPosAdj, Matrix.of_apply]
          by_cases h : G.adj u v = true
          · simp only [h, ↓reduceDIte]; cases s (edgeOfAdj h) <;> simp
          · simp [h]
      | inr v =>
          simp only [Matrix.fromBlocks_apply₁₂, signedNegAdj, Matrix.of_apply]
          by_cases h : G.adj u v = true
          · simp only [h, ↓reduceDIte]; cases s (edgeOfAdj h) <;> simp
          · simp [h]
  | inr u =>
      cases hy : finSumFinEquiv.symm y with
      | inl v =>
          simp only [Matrix.fromBlocks_apply₂₁, signedNegAdj, Matrix.of_apply]
          by_cases h : G.adj u v = true
          · simp only [h, ↓reduceDIte]; cases s (edgeOfAdj h) <;> simp
          · simp [h]
      | inr v =>
          simp only [Matrix.fromBlocks_apply₂₂, signedPosAdj, Matrix.of_apply]
          by_cases h : G.adj u v = true
          · simp only [h, ↓reduceDIte]; cases s (edgeOfAdj h) <;> simp
          · simp [h]

/-- Characteristic polynomial factorization for `twoLiftGraph G s`:
`charpoly(A_{2-lift}) = charpoly(A_G) * charpoly(A_{G, s})`. -/
theorem twoLiftGraph_charpoly {n : Nat} (G : SimpleGraphSpec n) (s : GraphEdge G → Bool) :
    (signedAdjMatrix (twoLiftGraph G s) (fun _ => true)).charpoly =
      (signedAdjMatrix G (fun _ => true)).charpoly * (signedAdjMatrix G s).charpoly := by
  rw [twoLiftGraph_adj_eq_reindex, Matrix.charpoly_reindex, twoLift_charpoly_factorization]

/-- `twoLiftGraph G s` preserves exact `d`-regularity. -/
theorem twoLiftGraph_regular {n d : Nat} (G : SimpleGraphSpec n) (s : GraphEdge G → Bool)
    (hreg : ∀ u : Fin n, (Finset.univ.filter fun v => G.adj u v = true).card = d) :
    ∀ x : Fin (n + n), (Finset.univ.filter fun y => (twoLiftGraph G s).adj x y = true).card = d := by
  intro x
  cases hx : finSumFinEquiv.symm x with
  | inl u =>
      rw [← hreg u]
      refine Finset.card_bij
        (fun y _ => match finSumFinEquiv.symm y with | Sum.inl v => v | Sum.inr v => v)
        (fun y hy => ?_) (fun y₁ hy₁ y₂ hy₂ hEq => ?_) (fun v hv => ?_)
      · have hadj := (Finset.mem_filter.mp hy).2
        dsimp only [twoLiftGraph] at hadj; rw [hx] at hadj
        cases hy' : finSumFinEquiv.symm y with
        | inl v =>
            rw [hy'] at hadj
            by_cases h : G.adj u v = true
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
            · simp [h] at hadj
        | inr v =>
            rw [hy'] at hadj
            by_cases h : G.adj u v = true
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
            · simp [h] at hadj
      · have ha1 := (Finset.mem_filter.mp hy₁).2
        have ha2 := (Finset.mem_filter.mp hy₂).2
        dsimp only [twoLiftGraph] at ha1 ha2; rw [hx] at ha1 ha2
        apply finSumFinEquiv.symm.injective
        cases h1 : finSumFinEquiv.symm y₁ with
        | inl v₁ =>
            cases h2 : finSumFinEquiv.symm y₂ with
            | inl v₂ =>
                simp only [h1, h2] at hEq; exact congrArg Sum.inl hEq
            | inr v₂ =>
                simp only [h1, h2] at hEq ha1 ha2; subst hEq
                by_cases h : G.adj u v₁ = true
                · simp only [h, ↓reduceDIte] at ha1 ha2
                  rw [ha1] at ha2; cases ha2
                · simp [h] at ha1
        | inr v₁ =>
            cases h2 : finSumFinEquiv.symm y₂ with
            | inl v₂ =>
                simp only [h1, h2] at hEq ha1 ha2; subst hEq
                by_cases h : G.adj u v₁ = true
                · simp only [h, ↓reduceDIte] at ha1 ha2
                  rw [ha2] at ha1; cases ha1
                · simp [h] at ha1
            | inr v₂ =>
                simp only [h1, h2] at hEq; exact congrArg Sum.inr hEq
      · have huv : G.adj u v = true := (Finset.mem_filter.mp hv).2
        let y : Fin (n + n) :=
          finSumFinEquiv (if s (edgeOfAdj huv) then Sum.inl v else Sum.inr v)
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, ?_⟩
        · dsimp only [twoLiftGraph, y]; rw [hx, Equiv.symm_apply_apply]
          cases hs : s (edgeOfAdj huv) <;> simp [huv, hs]
        · dsimp only [y]; rw [Equiv.symm_apply_apply]
          cases s (edgeOfAdj huv) <;> rfl
  | inr u =>
      rw [← hreg u]
      refine Finset.card_bij
        (fun y _ => match finSumFinEquiv.symm y with | Sum.inl v => v | Sum.inr v => v)
        (fun y hy => ?_) (fun y₁ hy₁ y₂ hy₂ hEq => ?_) (fun v hv => ?_)
      · have hadj := (Finset.mem_filter.mp hy).2
        dsimp only [twoLiftGraph] at hadj; rw [hx] at hadj
        cases hy' : finSumFinEquiv.symm y with
        | inl v =>
            rw [hy'] at hadj
            by_cases h : G.adj u v = true
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
            · simp [h] at hadj
        | inr v =>
            rw [hy'] at hadj
            by_cases h : G.adj u v = true
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
            · simp [h] at hadj
      · have ha1 := (Finset.mem_filter.mp hy₁).2
        have ha2 := (Finset.mem_filter.mp hy₂).2
        dsimp only [twoLiftGraph] at ha1 ha2; rw [hx] at ha1 ha2
        apply finSumFinEquiv.symm.injective
        cases h1 : finSumFinEquiv.symm y₁ with
        | inl v₁ =>
            cases h2 : finSumFinEquiv.symm y₂ with
            | inl v₂ =>
                simp only [h1, h2] at hEq; exact congrArg Sum.inl hEq
            | inr v₂ =>
                simp only [h1, h2] at hEq ha1 ha2; subst hEq
                by_cases h : G.adj u v₁ = true
                · simp only [h, ↓reduceDIte] at ha1 ha2
                  rw [ha2] at ha1; cases ha1
                · simp [h] at ha1
        | inr v₁ =>
            cases h2 : finSumFinEquiv.symm y₂ with
            | inl v₂ =>
                simp only [h1, h2] at hEq ha1 ha2; subst hEq
                by_cases h : G.adj u v₁ = true
                · simp only [h, ↓reduceDIte] at ha1 ha2
                  rw [ha1] at ha2; cases ha2
                · simp [h] at ha1
            | inr v₂ =>
                simp only [h1, h2] at hEq; exact congrArg Sum.inr hEq
      · have huv : G.adj u v = true := (Finset.mem_filter.mp hv).2
        let y : Fin (n + n) :=
          finSumFinEquiv (if s (edgeOfAdj huv) then Sum.inr v else Sum.inl v)
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, ?_⟩
        · dsimp only [twoLiftGraph, y]; rw [hx, Equiv.symm_apply_apply]
          cases hs : s (edgeOfAdj huv) <;> simp [huv, hs]
        · dsimp only [y]; rw [Equiv.symm_apply_apply]
          cases s (edgeOfAdj huv) <;> rfl

/-- Regularity immediately implies `HasMaxDeg G d`. -/
theorem hasMaxDeg_of_regular {n d : Nat} {G : SimpleGraphSpec n}
    (hreg : ∀ u : Fin n, (Finset.univ.filter fun v => G.adj u v = true).card = d) :
    HasMaxDeg G d := by
  intro u
  rw [← List.toFinset_card_of_nodup (nodup_nbrs G u)]
  have hto : (nbrs G u).toFinset = Finset.univ.filter (fun v : Fin n => G.adj u v = true) := by
    ext v; simp [mem_nbrs_iff]
  rw [hto, hreg u]

/-- `twoLiftGraph G s` preserves bipartiteness. -/
theorem twoLiftGraph_bipartite {n : Nat} {G : SimpleGraphSpec n} (s : GraphEdge G → Bool)
    {isLeft : Fin n → Bool} (hbip : ∀ u v, G.adj u v = true → isLeft u ≠ isLeft v) :
    ∃ isLeft' : Fin (n + n) → Bool,
      ∀ x y, (twoLiftGraph G s).adj x y = true → isLeft' x ≠ isLeft' y := by
  refine ⟨fun x => match finSumFinEquiv.symm x with | Sum.inl u => isLeft u | Sum.inr u => isLeft u,
    fun x y hxy => ?_⟩
  dsimp only [twoLiftGraph] at hxy ⊢
  cases hx : finSumFinEquiv.symm x with
  | inl u =>
      cases hy : finSumFinEquiv.symm y with
      | inl v =>
          rw [hx, hy] at hxy; dsimp only
          by_cases h : G.adj u v = true
          · exact hbip u v h
          · simp [h] at hxy
      | inr v =>
          rw [hx, hy] at hxy; dsimp only
          by_cases h : G.adj u v = true
          · exact hbip u v h
          · simp [h] at hxy
  | inr u =>
      cases hy : finSumFinEquiv.symm y with
      | inl v =>
          rw [hx, hy] at hxy; dsimp only
          by_cases h : G.adj u v = true
          · exact hbip u v h
          · simp [h] at hxy
      | inr v =>
          rw [hx, hy] at hxy; dsimp only
          by_cases h : G.adj u v = true
          · exact hbip u v h
          · simp [h] at hxy

/-- Preservation of the simple top eigenspace `ker(A - d I) = span {1}` across a signed `2`-lift
whenever `d` is not an eigenvalue of the signed adjacency matrix `signedAdjMatrix G s`. -/
theorem twoLiftGraph_const_eigenspace {n d : Nat} {G : SimpleGraphSpec n} (s : GraphEdge G → Bool)
    (hconst : ∀ w : Fin n → ℝ, signedAdjMatrix G (fun _ => true) *ᵥ w = (d : ℝ) • w →
      ∃ c : ℝ, w = fun _ => c)
    (hno_d : (signedAdjMatrix G s).charpoly.eval (d : ℝ) ≠ 0) :
    ∀ w : Fin (n + n) → ℝ,
      signedAdjMatrix (twoLiftGraph G s) (fun _ => true) *ᵥ w = (d : ℝ) • w →
      ∃ c : ℝ, w = fun _ => c := by
  intro w hw
  let w₀ : Fin n → ℝ := fun u => w (finSumFinEquiv (Sum.inl u))
  let w₁ : Fin n → ℝ := fun u => w (finSumFinEquiv (Sum.inr u))
  have hblk : twoLiftBlockAdj G s *ᵥ (Sum.elim w₀ w₁) = (d : ℝ) • (Sum.elim w₀ w₁) := by
    ext z
    have hz := congrFun hw (finSumFinEquiv z)
    rw [twoLiftGraph_adj_eq_reindex] at hz
    have hmul : (Matrix.reindex finSumFinEquiv finSumFinEquiv (twoLiftBlockAdj G s) *ᵥ w)
        (finSumFinEquiv z) = (twoLiftBlockAdj G s *ᵥ (Sum.elim w₀ w₁)) z := by
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply]
      refine (Fintype.sum_equiv finSumFinEquiv.symm _ _ fun y => ?_)
      cases hy : finSumFinEquiv.symm y with
      | inl u =>
          have hy' : y = finSumFinEquiv (Sum.inl u) := (Equiv.symm_apply_eq _).mp hy
          simp [w₀, hy']
      | inr u =>
          have hy' : y = finSumFinEquiv (Sum.inr u) := (Equiv.symm_apply_eq _).mp hy
          simp [w₁, hy']
    rw [← hmul, hz]
    cases z with
    | inl u => rfl
    | inr u => rfl
  have hL : signedPosAdj G s *ᵥ w₀ + signedNegAdj G s *ᵥ w₁ = (d : ℝ) • w₀ := by
    ext u
    have := congrFun hblk (Sum.inl u)
    simpa [twoLiftBlockAdj, Matrix.fromBlocks_mulVec] using this
  have hR : signedNegAdj G s *ᵥ w₀ + signedPosAdj G s *ᵥ w₁ = (d : ℝ) • w₁ := by
    ext u
    have := congrFun hblk (Sum.inr u)
    simpa [twoLiftBlockAdj, Matrix.fromBlocks_mulVec] using this
  have hadd : signedPosAdj G s + signedNegAdj G s = signedAdjMatrix G (fun _ => true) := by
    ext u v
    simp only [Matrix.add_apply, signedPosAdj, signedNegAdj, signedAdjMatrix, Matrix.of_apply]
    by_cases h : G.adj u v = true
    · simp only [h, ↓reduceDIte]; cases s (edgeOfAdj h) <;> norm_num
    · simp [h]
  have hsub : signedPosAdj G s - signedNegAdj G s = signedAdjMatrix G s := by
    ext u v
    simp only [Matrix.sub_apply, signedPosAdj, signedNegAdj, signedAdjMatrix, Matrix.of_apply]
    by_cases h : G.adj u v = true
    · simp only [h, ↓reduceDIte]; cases s (edgeOfAdj h) <;> norm_num
    · simp [h]
  have hdiff_eq : (Matrix.scalar (Fin n) (d : ℝ) - signedAdjMatrix G s) *ᵥ (w₀ - w₁) = 0 := by
    have h1 : signedAdjMatrix G s *ᵥ (w₀ - w₁) = (d : ℝ) • (w₀ - w₁) := by
      rw [← hsub, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub]
      ext u
      have hLu := congrFun hL u; have hRu := congrFun hR u
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hLu hRu ⊢
      linarith
    have hsc : Matrix.scalar (Fin n) (d : ℝ) *ᵥ (w₀ - w₁) = (d : ℝ) • (w₀ - w₁) := by
      rw [Matrix.scalar_apply]
      ext u; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    rw [Matrix.sub_mulVec, hsc, h1, sub_self]
  have hdet_ne : (Matrix.scalar (Fin n) (d : ℝ) - signedAdjMatrix G s).det ≠ 0 := by
    rwa [← Matrix.eval_charpoly]
  have hw01 : w₀ = w₁ := by
    have hzero : w₀ - w₁ = 0 := by
      let M := Matrix.scalar (Fin n) (d : ℝ) - signedAdjMatrix G s
      have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet_ne)
      calc
        w₀ - w₁ = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (w₀ - w₁) := (Matrix.one_mulVec _).symm
        _ = (M⁻¹ * M) *ᵥ (w₀ - w₁) := by rw [hinv]
        _ = M⁻¹ *ᵥ (M *ᵥ (w₀ - w₁)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = M⁻¹ *ᵥ 0 := by rw [hdiff_eq]
        _ = 0 := Matrix.mulVec_zero _
    exact sub_eq_zero.mp hzero
  have hsum_eq : signedAdjMatrix G (fun _ => true) *ᵥ w₀ = (d : ℝ) • w₀ := by
    rw [← hw01] at hL
    rw [← hadd, Matrix.add_mulVec]
    exact hL
  obtain ⟨c, hc⟩ := hconst w₀ hsum_eq
  refine ⟨c, funext fun x => ?_⟩
  cases hx : finSumFinEquiv.symm x with
  | inl u =>
      have hx' : x = finSumFinEquiv (Sum.inl u) := (Equiv.symm_apply_eq _).mp hx
      rw [hx']; exact congrFun hc u
  | inr u =>
      have hx' : x = finSumFinEquiv (Sum.inr u) := (Equiv.symm_apply_eq _).mp hx
      rw [hx']; change w₁ u = c; rw [← hw01]; exact congrFun hc u

/-- Base-case simple top eigenspace for `K_{d, d}` (`completeBipartiteGraph d`, `1 ≤ d`):
every eigenvector of eigenvalue `d` is constant. -/
theorem k_d_d_const_eigenspace {d : Nat} (hd : 1 ≤ d) :
    ∀ w : Fin (d + d) → ℝ,
      signedAdjMatrix (completeBipartiteGraph d) (fun _ => true) *ᵥ w = (d : ℝ) • w →
      ∃ c : ℝ, w = fun _ => c := by
  intro w hw
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let sR : ℝ := ∑ v ∈ Finset.univ.filter (fun v : Fin (d + d) => d ≤ v.1), w v
  let sL : ℝ := ∑ v ∈ Finset.univ.filter (fun v : Fin (d + d) => v.1 < d), w v
  have hleft : ∀ u : Fin (d + d), u.1 < d → (d : ℝ) * w u = sR := by
    intro u hu
    have h := congrFun hw u
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, signedAdjMatrix,
      Matrix.of_apply, completeBipartiteGraph] at h
    rw [← h]
    dsimp only [sR]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v.1 < d
    · have hge : ¬ (d ≤ v.1) := by omega
      simp [hu, hv, hge]
    · have hge : d ≤ v.1 := by omega
      simp [hu, hv, hge]
  have hright : ∀ u : Fin (d + d), d ≤ u.1 → (d : ℝ) * w u = sL := by
    intro u hu
    have h := congrFun hw u
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, signedAdjMatrix,
      Matrix.of_apply, completeBipartiteGraph] at h
    rw [← h]
    dsimp only [sL]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hlt : ¬ (u.1 < d) := by omega
    by_cases hv : v.1 < d
    · simp [hlt, hv]
    · simp [hlt, hv]
  have hcardL : (Finset.univ.filter (fun v : Fin (d + d) => v.1 < d)).card = d := by
    refine (Finset.card_bij (fun (v : Fin (d + d)) hv =>
      (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : Fin d)) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun x _ => ⟨⟨x.1, by omega⟩, by simp [x.isLt], Fin.ext rfl⟩)).trans (by simp)
  have hcardR : (Finset.univ.filter (fun v : Fin (d + d) => d ≤ v.1)).card = d := by
    refine (Finset.card_bij (fun (v : Fin (d + d)) _ =>
      (⟨v.1 - d, by have := v.isLt; omega⟩ : Fin d)) (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun x _ => ⟨⟨d + x.1, by omega⟩, by simp, Fin.ext (by dsimp; omega)⟩)).trans (by simp)
  have hsL_eq : (d : ℝ) * sL = (d : ℝ) * sR := by
    calc
      (d : ℝ) * sL = ∑ u ∈ Finset.univ.filter (fun v : Fin (d + d) => v.1 < d), (d : ℝ) * w u := by
        rw [Finset.mul_sum]
      _ = ∑ _u ∈ Finset.univ.filter (fun v : Fin (d + d) => v.1 < d), sR :=
        Finset.sum_congr rfl fun u hu => hleft u (Finset.mem_filter.mp hu).2
      _ = (d : ℝ) * sR := by rw [Finset.sum_const, hcardL, nsmul_eq_mul]
  have hs_eq : sL = sR := mul_left_cancel₀ hd_ne hsL_eq
  refine ⟨sR / (d : ℝ), funext fun u => ?_⟩
  by_cases hu : u.1 < d
  · have h := hleft u hu
    exact (eq_div_iff hd_ne).mpr (by linarith)
  · have h := hright u (by omega)
    rw [hs_eq] at h
    exact (eq_div_iff hd_ne).mpr (by linarith)

/-- Exact `d`-regularity of `completeBipartiteGraph d`. -/
theorem k_d_d_regular (d : Nat) :
    ∀ u : Fin (d + d),
      (Finset.univ.filter fun v => (completeBipartiteGraph d).adj u v = true).card = d := by
  intro u
  by_cases hu : u.1 < d
  · have heq : Finset.univ.filter (fun v : Fin (d + d) => (completeBipartiteGraph d).adj u v = true) =
        Finset.univ.filter (fun v : Fin (d + d) => d ≤ v.1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, completeBipartiteGraph,
        decide_eq_true_eq]
      by_cases hv : v.1 < d
      · simp [hu, hv]
      · simp [hu, hv]; omega
    rw [heq]
    refine (Finset.card_bij (fun (v : Fin (d + d)) _ =>
      (⟨v.1 - d, by have := v.isLt; omega⟩ : Fin d)) (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun x _ => ⟨⟨d + x.1, by omega⟩, by simp, Fin.ext (by dsimp; omega)⟩)).trans (by simp)
  · have heq : Finset.univ.filter (fun v : Fin (d + d) => (completeBipartiteGraph d).adj u v = true) =
        Finset.univ.filter (fun v : Fin (d + d) => v.1 < d) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, completeBipartiteGraph,
        decide_eq_true_eq]
      by_cases hv : v.1 < d
      · simp [hu, hv]
      · simp [hu, hv]
    rw [heq]
    refine (Finset.card_bij (fun (v : Fin (d + d)) hv =>
      (⟨v.1, (Finset.mem_filter.mp hv).2⟩ : Fin d)) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun x _ => ⟨⟨x.1, by omega⟩, by simp [x.isLt], Fin.ext rfl⟩)).trans (by simp)

/-- **Hermitian Spectral-Theorem Rayleigh Bridge (`hermitian_rayleigh_of_charpoly_and_const_eigenspace`):**
If a real symmetric matrix `A : Matrix (Fin n) (Fin n) ℝ` has every characteristic-polynomial root
either equal to `d` or `≤ lam`, and every eigenvector of eigenvalue `d` is constant, then for every
vector `w ⊥ 1` (`∑ u, w u = 0`), `dotProduct w (A *ᵥ w) ≤ lam * dotProduct w w`. -/
theorem hermitian_rayleigh_of_charpoly_and_const_eigenspace {n : Nat}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) {d lam : ℝ}
    (hroots : ∀ μ : ℝ, A.charpoly.eval μ = 0 → μ = d ∨ μ ≤ lam)
    (hconst : ∀ v : Fin n → ℝ, A *ᵥ v = d • v → ∃ c : ℝ, v = fun _ => c) :
    ∀ w : Fin n → ℝ, (∑ u : Fin n, w u = 0) →
      dotProduct w (A *ᵥ w) ≤ lam * dotProduct w w := by
  intro w hw0
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let x : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm w
  have hinner : inner ℝ x (Matrix.toEuclideanLin A x) =
      ∑ i : Fin (Fintype.card (Fin n)), hA.eigenvalues₀ i * (b.repr x i) ^ 2 := by
    have him : inner ℝ x (Matrix.toEuclideanLin A x) =
        inner ℝ (b.repr x) (b.repr (Matrix.toEuclideanLin A x)) :=
      (b.repr.inner_map_map x (Matrix.toEuclideanLin A x)).symm
    rw [him, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT.eigenvectorBasis_apply_self_apply finrank_euclideanSpace x i]
    change (hA.eigenvalues₀ i * (b.repr x) i) * (b.repr x) i = hA.eigenvalues₀ i * ((b.repr x) i) ^ 2
    ring
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin (Fintype.card (Fin n)), (b.repr x i) ^ 2 := by
    have hn : ‖x‖ ^ 2 = ‖b.repr x‖ ^ 2 := by rw [b.repr.norm_map]
    rw [hn, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by simp [sq]
  have hdot_lhs : dotProduct w (A *ᵥ w) = inner ℝ x (Matrix.toEuclideanLin A x) := by
    change dotProduct w (A *ᵥ w) = inner ℝ x (Matrix.toLpLin 2 2 A x)
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.toLpLin_apply, x]
    exact dotProduct_comm _ _
  have hdot_rhs : dotProduct w w = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    dsimp only [dotProduct]
    refine Finset.sum_congr rfl fun u _ => by simp [x, Real.norm_eq_abs, sq]
  rw [hdot_lhs, hdot_rhs, hinner, hnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have heig : A *ᵥ (b i).ofLp = hA.eigenvalues₀ i • (b i).ofLp := by
    have h1 := hT.apply_eigenvectorBasis finrank_euclideanSpace i
    change Matrix.toLpLin 2 2 A (b i) = hA.eigenvalues₀ i • b i at h1
    ext u
    have h2 := congrFun (congrArg WithLp.ofLp h1) u
    simpa [Matrix.toLpLin_apply] using h2
  have hbi_ne : (b i).ofLp ≠ 0 := by
    intro h0
    have hn1 : ‖b i‖ = 1 := b.orthonormal.1 i
    have hb0 : b i = 0 := by ext u; exact congrFun h0 u
    rw [hb0, norm_zero] at hn1
    norm_num at hn1
  have hroot : A.charpoly.eval (hA.eigenvalues₀ i) = 0 := by
    rw [Matrix.eval_charpoly]
    by_contra hdet_ne
    let M := Matrix.scalar (Fin n) (hA.eigenvalues₀ i) - A
    have hMv : M *ᵥ (b i).ofLp = 0 := by
      dsimp only [M]
      have hsc : Matrix.scalar (Fin n) (hA.eigenvalues₀ i) *ᵥ (b i).ofLp =
          hA.eigenvalues₀ i • (b i).ofLp := by
        rw [Matrix.scalar_apply]
        ext u; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
      rw [Matrix.sub_mulVec, hsc, heig, sub_self]
    have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet_ne)
    have hzero : (b i).ofLp = 0 := by
      calc
        (b i).ofLp = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (b i).ofLp := (Matrix.one_mulVec _).symm
        _ = (M⁻¹ * M) *ᵥ (b i).ofLp := by rw [hinv]
        _ = M⁻¹ *ᵥ (M *ᵥ (b i).ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = M⁻¹ *ᵥ 0 := by rw [hMv]
        _ = 0 := Matrix.mulVec_zero _
    exact hbi_ne hzero
  rcases hroots (hA.eigenvalues₀ i) hroot with hd_eq | hle_lam
  · rw [hd_eq] at heig
    obtain ⟨c, hc⟩ := hconst (b i).ofLp heig
    have hrepr0 : b.repr x i = 0 := by
      rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, hc, x]
      change ∑ u : Fin n, w u * c = 0
      rw [← Finset.sum_mul, hw0, zero_mul]
    rw [hrepr0]; simp
  · exact mul_le_mul_of_nonneg_right hle_lam (sq_nonneg _)

/-- Elementary arithmetic bound: for `d ≥ 15`, `2 √(d - 1) < d / 2` (since `16(d - 1) < d²`). -/
theorem two_sqrt_lt_half_deg {d : Nat} (hd : 15 ≤ d) :
    2 * Real.sqrt ((d : ℝ) - 1) < (d : ℝ) / 2 := by
  have h1 : (15 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsq : (4 * Real.sqrt ((d : ℝ) - 1)) ^ 2 < (d : ℝ) ^ 2 := by
    have hdm1 : 0 ≤ (d : ℝ) - 1 := by linarith
    have hmul : (Real.sqrt ((d : ℝ) - 1)) ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt hdm1
    nlinarith
  have hpos : 0 ≤ 4 * Real.sqrt ((d : ℝ) - 1) := by positivity
  have hdpos : 0 ≤ (d : ℝ) := by linarith
  have hlt : 4 * Real.sqrt ((d : ℝ) - 1) < (d : ℝ) := by nlinarith
  linarith

/-- **Iterated `MSS15` `2`-Lift Ramanujan Expander Tower (`mss15_iterated_twoLift_tower`):**
For every `k : Nat` and `d ≥ 15`, iterating `mss15a_bipartite_ramanujan_twoLift_existence` `k`
times starting from `K_{d, d}` produces a `d`-regular bipartite Ramanujan graph `G` on
`n = 2 ^ k * (d + d)` vertices whose adjacency Rayleigh quotient on `1^⊥` is at most
`2 √(d - 1) < d / 2` (spectral ratio `α = 1 / 2`), and therefore satisfies Cheeger edge expansion
`((d : ℝ) / 2) * |S| * (n - |S|) ≤ n * |∂_ordered(S)|` for every vertex subset `S`. -/
theorem mss15_iterated_twoLift_tower (k d : Nat) (hd : 15 ≤ d) :
    ∃ G : SimpleGraphSpec (2 ^ k * (d + d)),
      (∀ u : Fin (2 ^ k * (d + d)),
        (Finset.univ.filter fun v => G.adj u v = true).card = d) ∧
      (∀ w : Fin (2 ^ k * (d + d)) → ℝ, (∑ u, w u = 0) →
        dotProduct w (signedAdjMatrix G (fun _ => true) *ᵥ w) ≤
          ((d : ℝ) / 2) * dotProduct w w) ∧
      (∀ S : Finset (Fin (2 ^ k * (d + d))),
        ((d : ℝ) / 2) * (S.card : ℝ) * ((2 ^ k * (d + d) - S.card : Nat) : ℝ) ≤
          ((2 ^ k * (d + d) : Nat) : ℝ) *
            ((Finset.univ.filter fun p : Fin (2 ^ k * (d + d)) × Fin (2 ^ k * (d + d)) =>
              p.1 ∈ S ∧ p.2 ∉ S ∧ G.adj p.1 p.2 = true).card : ℝ)) := by
  have hlt_half : 2 * Real.sqrt ((d : ℝ) - 1) < (d : ℝ) / 2 := two_sqrt_lt_half_deg hd
  have hlt_d : 2 * Real.sqrt ((d : ℝ) - 1) < (d : ℝ) := by
    have : (15 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have htower : ∀ j : Nat, ∃ G : SimpleGraphSpec (2 ^ j * (d + d)),
      (∀ u, (Finset.univ.filter fun v => G.adj u v = true).card = d) ∧
      (∃ isLeft : Fin (2 ^ j * (d + d)) → Bool,
        ∀ u v, G.adj u v = true → isLeft u ≠ isLeft v) ∧
      (∀ μ : ℝ, (signedAdjMatrix G (fun _ => true)).charpoly.eval μ = 0 →
        μ = (d : ℝ) ∨ μ ≤ 2 * Real.sqrt ((d : ℝ) - 1)) ∧
      (∀ w : Fin (2 ^ j * (d + d)) → ℝ,
        signedAdjMatrix G (fun _ => true) *ᵥ w = (d : ℝ) • w → ∃ c : ℝ, w = fun _ => c) := by
    intro j
    induction j with
    | zero =>
        have heq : 2 ^ 0 * (d + d) = d + d := by simp
        rw [heq]
        obtain ⟨_, hbip, _, hspec⟩ := k_d_d_isBipartiteRamanujan (d := d) (by omega)
        refine ⟨completeBipartiteGraph d, k_d_d_regular d, ⟨fun u => decide (u.1 < d), hbip⟩,
          fun μ hμ => ?_, k_d_d_const_eigenspace (by omega)⟩
        rcases hspec μ hμ with rfl | rfl | rfl
        · right; positivity
        · left; rfl
        · right
          have h1 : (0 : ℝ) ≤ (d : ℝ) := by positivity
          have h2 : (0 : ℝ) ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by positivity
          linarith
    | succ j ih =>
        obtain ⟨G, hreg, ⟨isLeft, hbip⟩, hspec, hconst⟩ := ih
        obtain ⟨s, hpos_s, hle_s, _⟩ :=
          mss15a_bipartite_ramanujan_twoLift_existence (by omega : 2 ≤ d) G (hasMaxDeg_of_regular hreg)
        have hno_d : (signedAdjMatrix G s).charpoly.eval (d : ℝ) ≠ 0 := ne_of_gt (hpos_s (d : ℝ) hlt_d)
        let G' : SimpleGraphSpec (2 ^ j * (d + d) + 2 ^ j * (d + d)) := twoLiftGraph G s
        have hsz : 2 ^ j * (d + d) + 2 ^ j * (d + d) = 2 ^ (j + 1) * (d + d) := by
          rw [Nat.pow_succ]; ring
        refine hsz ▸ ⟨G', twoLiftGraph_regular G s hreg, twoLiftGraph_bipartite s hbip, ?_, ?_⟩
        · intro μ hμ
          rw [twoLiftGraph_charpoly, Polynomial.eval_mul, mul_eq_zero] at hμ
          rcases hμ with hG | hs
          · exact hspec μ hG
          · exact Or.inr (hle_s μ hs)
        · exact twoLiftGraph_const_eigenspace s hconst hno_d
  obtain ⟨G, hreg, _, hspec, hconst⟩ := htower k
  have hray : ∀ w : Fin (2 ^ k * (d + d)) → ℝ, (∑ u, w u = 0) →
      dotProduct w (signedAdjMatrix G (fun _ => true) *ᵥ w) ≤ ((d : ℝ) / 2) * dotProduct w w := by
    intro w hw0
    have h1 := hermitian_rayleigh_of_charpoly_and_const_eigenspace
      (signedAdjMatrix G (fun _ => true)) (isHermitian_signedAdjMatrix G (fun _ => true))
      (fun μ hμ => (hspec μ hμ).imp id (fun h => le_trans h (le_of_lt hlt_half))) hconst w hw0
    exact h1
  refine ⟨G, hreg, hray, fun S => ?_⟩
  have hch := cheeger_edge_expansion_of_spectral_gap G hreg hray S
  have hsub : (d : ℝ) - (d : ℝ) / 2 = (d : ℝ) / 2 := by ring
  rwa [hsub] at hch

/-- Convert any `SimpleGraphSpec n` into a `TseitinGraph` on `n` vertices whose edges are indexed
by `Fin (Fintype.card (GraphEdge G))` via `Fintype.equivFin (GraphEdge G)`. -/
noncomputable abbrev simpleGraphToTseitinGraph {n : Nat} (G : SimpleGraphSpec n) : TseitinGraph where
  numV := n
  numE := Fintype.card (GraphEdge G)
  endpoints e := ((Fintype.equivFin (GraphEdge G)).symm e).1.1
  no_self_loop e := ne_of_lt ((Fintype.equivFin (GraphEdge G)).symm e).1.2

/-- Exact edge-count identity for `simpleGraphToTseitinGraph G`: in a `d`-regular graph on `n`
vertices, `2 * numE = d * n`. -/
theorem simpleGraphToTseitinGraph_two_mul_numE {n d : Nat} (G : SimpleGraphSpec n)
    (hreg : ∀ u : Fin n, (Finset.univ.filter fun v => G.adj u v = true).card = d) :
    2 * (simpleGraphToTseitinGraph G).numE = d * n := by
  classical
  dsimp only [simpleGraphToTseitinGraph]
  -- Count ordered adjacent pairs `{(u, v) | G.adj u v = true}` two ways.
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p => G.adj p.1 p.2 = true
  have hP_dn : P.card = d * n := by
    dsimp only [P]
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hrow : ∀ u : Fin n, (∑ v : Fin n, if G.adj u v = true then 1 else 0) = d := fun u => by
      rw [← Finset.card_filter]; exact hreg u
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hP_2e : P.card = 2 * Fintype.card (GraphEdge G) := by
    have hcard : Fintype.card (GraphEdge G × Bool) = 2 * Fintype.card (GraphEdge G) := by
      rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
    rw [← hcard, ← Finset.card_univ]
    refine Finset.card_bij
      (fun p hp =>
        (edgeOfAdj (Finset.mem_filter.mp hp).2, decide (p.1.1 < p.2.1)))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro p₁ hp1 p₂ hp2 hEq
      have ha1 := (Finset.mem_filter.mp hp1).2
      have ha2 := (Finset.mem_filter.mp hp2).2
      have he : edgeOfAdj ha1 = edgeOfAdj ha2 := (Prod.mk.inj hEq).1
      have hb : decide (p₁.1.1 < p₁.2.1) = decide (p₂.1.1 < p₂.2.1) := (Prod.mk.inj hEq).2
      have hne1 : p₁.1 ≠ p₁.2 := by
        intro h; rw [h, G.irrefl] at ha1; cases ha1
      have hne2 : p₂.1 ≠ p₂.2 := by
        intro h; rw [h, G.irrefl] at ha2; cases ha2
      have hval := congrArg (fun e : GraphEdge G => e.1.1) he
      dsimp only [edgeOfAdj, PNP.RossmanThresholdGraphPatternCore.mkUndirEdge] at hval
      by_cases hlt1 : p₁.1 < p₁.2
      · have hlt2 : p₂.1 < p₂.2 := by
          have hb1 : decide (p₁.1.1 < p₁.2.1) = true := decide_eq_true hlt1
          rw [hb1] at hb; exact of_decide_eq_true hb.symm
        simp only [hlt1, hlt2] at hval
        exact hval
      · have hlt2 : ¬ (p₂.1 < p₂.2) := by
          have hb1 : decide (p₁.1.1 < p₁.2.1) = false := decide_eq_false hlt1
          rw [hb1] at hb; exact of_decide_eq_false hb.symm
        simp only [hlt1, hlt2] at hval
        exact Prod.ext (Prod.mk.inj hval).2 (Prod.mk.inj hval).1
    · intro ⟨e, b⟩ _
      rcases e with ⟨⟨⟨u, v⟩, hlt⟩, huv⟩
      cases b with
      | true =>
          refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, ?_⟩
          refine Prod.ext ?_ (decide_eq_true hlt)
          apply Subtype.ext; apply Subtype.ext
          dsimp only [edgeOfAdj, PNP.RossmanThresholdGraphPatternCore.mkUndirEdge]
          simp [hlt]
      | false =>
          have hvu : G.adj v u = true := by rwa [G.symm]
          have hlt' : u.1 < v.1 := hlt
          have hnot : ¬ (v.1 < u.1) := by omega
          refine ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩, ?_⟩
          refine Prod.ext ?_ (decide_eq_false hnot)
          apply Subtype.ext; apply Subtype.ext
          dsimp only [edgeOfAdj, PNP.RossmanThresholdGraphPatternCore.mkUndirEdge]
          have hnot' : ¬ (v < u) := hnot
          simp [hnot']
  omega

/-- Exact vertex degree preservation: every vertex in `simpleGraphToTseitinGraph G` has
`(incEdges _ v).length = d` whenever `G` is `d`-regular. -/
theorem simpleGraphToTseitinGraph_degree {n d : Nat} (G : SimpleGraphSpec n)
    (hreg : ∀ u : Fin n, (Finset.univ.filter fun v => G.adj u v = true).card = d)
    (v : Fin n) :
    (incEdges (simpleGraphToTseitinGraph G) v).length = d := by
  classical
  have hnd : (incEdges (simpleGraphToTseitinGraph G) v).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnd, ← hreg v]
  refine Finset.card_bij
    (fun e _ =>
      let ep := (simpleGraphToTseitinGraph G).endpoints e
      if ep.1 = v then ep.2 else ep.1)
    (fun e he => ?_) (fun e₁ he₁ e₂ he₂ hEq => ?_) (fun u hu => ?_)
  · have hmem := List.mem_filter.mp (List.mem_toFinset.mp he)
    have hdisj : ((simpleGraphToTseitinGraph G).endpoints e).1 = v ∨
        ((simpleGraphToTseitinGraph G).endpoints e).2 = v := by
      simpa [Bool.or_eq_true] using of_decide_eq_true hmem.2
    have hadj := ((Fintype.equivFin (GraphEdge G)).symm e).2
    dsimp only [simpleGraphToTseitinGraph] at hdisj ⊢
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases h1 : (((Fintype.equivFin (GraphEdge G)).symm e).1.1).1 = v
    · simp only [h1, ↓reduceIte]; rwa [← h1]
    · simp only [h1, ↓reduceIte]
      have h2 : (((Fintype.equivFin (GraphEdge G)).symm e).1.1).2 = v := hdisj.resolve_left h1
      rw [← h2, G.symm]; exact hadj
  · have hm1 := List.mem_filter.mp (List.mem_toFinset.mp he₁)
    have hm2 := List.mem_filter.mp (List.mem_toFinset.mp he₂)
    have hd1 : ((simpleGraphToTseitinGraph G).endpoints e₁).1 = v ∨
        ((simpleGraphToTseitinGraph G).endpoints e₁).2 = v := by
      simpa [Bool.or_eq_true] using of_decide_eq_true hm1.2
    have hd2 : ((simpleGraphToTseitinGraph G).endpoints e₂).1 = v ∨
        ((simpleGraphToTseitinGraph G).endpoints e₂).2 = v := by
      simpa [Bool.or_eq_true] using of_decide_eq_true hm2.2
    let ge1 := (Fintype.equivFin (GraphEdge G)).symm e₁
    let ge2 := (Fintype.equivFin (GraphEdge G)).symm e₂
    have hlt1 : ge1.1.1.1 < ge1.1.1.2 := ge1.1.2
    have hlt2 : ge2.1.1.1 < ge2.1.1.2 := ge2.1.2
    have hge_eq : ge1 = ge2 := by
      apply Subtype.ext; apply Subtype.ext
      dsimp only [simpleGraphToTseitinGraph] at hd1 hd2 hEq
      have hEq' : (if ge1.1.1.1 = v then ge1.1.1.2 else ge1.1.1.1) =
          (if ge2.1.1.1 = v then ge2.1.1.2 else ge2.1.1.1) := hEq
      by_cases h1 : ge1.1.1.1 = v
      · by_cases h2 : ge2.1.1.1 = v
        · simp only [h1, h2, ↓reduceIte] at hEq'
          exact Prod.ext (h1.trans h2.symm) hEq'
        · have h2' : ge2.1.1.2 = v := hd2.resolve_left h2
          simp only [h1, h2, ↓reduceIte] at hEq'
          exfalso
          have : ge1.1.1.2 < v := hEq' ▸ (h2' ▸ hlt2)
          have : v < ge1.1.1.2 := h1 ▸ hlt1
          omega
      · have h1' : ge1.1.1.2 = v := hd1.resolve_left h1
        by_cases h2 : ge2.1.1.1 = v
        · simp only [h1, h2, ↓reduceIte] at hEq'
          exfalso
          have : v < ge1.1.1.1 := hEq' ▸ (h2 ▸ hlt2)
          have : ge1.1.1.1 < v := h1' ▸ hlt1
          omega
        · have h2' : ge2.1.1.2 = v := hd2.resolve_left h2
          simp only [h1, h2, ↓reduceIte] at hEq'
          exact Prod.ext hEq' (h1'.trans h2'.symm)
    exact (Fintype.equivFin (GraphEdge G)).symm.injective hge_eq
  · have hvu : G.adj v u = true := (Finset.mem_filter.mp hu).2
    let ge : GraphEdge G := edgeOfAdj hvu
    let e : Fin (Fintype.card (GraphEdge G)) := Fintype.equivFin (GraphEdge G) ge
    have hsym : (Fintype.equivFin (GraphEdge G)).symm e = ge := Equiv.symm_apply_apply _ _
    have hne : v ≠ u := fun h => by rw [h, G.irrefl] at hvu; cases hvu
    by_cases hlt : v < u
    · have hep : (simpleGraphToTseitinGraph G).endpoints e = (v, u) := by
        dsimp only [simpleGraphToTseitinGraph]; rw [hsym]
        dsimp only [ge, edgeOfAdj, PNP.RossmanThresholdGraphPatternCore.mkUndirEdge]
        simp [hlt]
      refine ⟨e, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩), ?_⟩
      · rw [hep]; simp
      · rw [hep]; simp
    · have hgt : u < v := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      have hep : (simpleGraphToTseitinGraph G).endpoints e = (u, v) := by
        dsimp only [simpleGraphToTseitinGraph]; rw [hsym]
        dsimp only [ge, edgeOfAdj, PNP.RossmanThresholdGraphPatternCore.mkUndirEdge]
        simp [hlt]
      refine ⟨e, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩), ?_⟩
      · rw [hep]; simp
      · rw [hep]; simp [hne.symm]

/-- Exact cut-boundary bijection between `cutEdges (simpleGraphToTseitinGraph G) S` and the
ordered boundary pairs `{(u, v) | u ∈ S ∧ v ∉ S ∧ G.adj u v = true}` from Cheeger's inequality. -/
theorem simpleGraphToTseitinGraph_cutEdges_eq {n : Nat} (G : SimpleGraphSpec n)
    (S : Finset (Fin n)) (SL : List (Fin n)) (hSL : ∀ v, v ∈ SL ↔ v ∈ S) :
    (cutEdges (simpleGraphToTseitinGraph G) SL).length =
      (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 ∈ S ∧ p.2 ∉ S ∧ G.adj p.1 p.2 = true).card := by
  classical
  have hnd : (cutEdges (simpleGraphToTseitinGraph G) SL).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hmemB : ∀ v : Fin n, memBool v SL = true ↔ v ∈ S := fun v => by
    have h1 : memBool v SL = true ↔ v ∈ SL := by
      unfold memBool; simp
    exact h1.trans (hSL v)
  refine Finset.card_bij
    (fun e _ =>
      let ep := (simpleGraphToTseitinGraph G).endpoints e
      if ep.1 ∈ S then (ep.1, ep.2) else (ep.2, ep.1))
    (fun e he => ?_) (fun e₁ he₁ e₂ he₂ hEq => ?_) (fun p hp => ?_)
  · have hfilt := (List.mem_filter.mp (List.mem_toFinset.mp he)).2
    have hadj := ((Fintype.equivFin (GraphEdge G)).symm e).2
    let ep := (simpleGraphToTseitinGraph G).endpoints e
    have hxor : xor (memBool ep.1 SL) (memBool ep.2 SL) = true := hfilt
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases h1 : ep.1 ∈ S
    · have hm1 : memBool ep.1 SL = true := (hmemB ep.1).mpr h1
      have hm2 : memBool ep.2 SL = false := by
        rw [hm1] at hxor; cases h2 : memBool ep.2 SL <;> simp_all
      have h2 : ep.2 ∉ S := fun h => by rw [(hmemB ep.2).mpr h] at hm2; cases hm2
      change (if ep.1 ∈ S then (ep.1, ep.2) else (ep.2, ep.1)).1 ∈ S ∧
        (if ep.1 ∈ S then (ep.1, ep.2) else (ep.2, ep.1)).2 ∉ S ∧
        G.adj (if ep.1 ∈ S then (ep.1, ep.2) else (ep.2, ep.1)).1
          (if ep.1 ∈ S then (ep.1, ep.2) else (ep.2, ep.1)).2 = true
      simp only [h1, ↓reduceIte]
      exact ⟨trivial, h2, hadj⟩
    · have hm1 : memBool ep.1 SL = false := Bool.eq_false_iff.mpr fun h => h1 ((hmemB ep.1).mp h)
      have hm2 : memBool ep.2 SL = true := by
        rw [hm1] at hxor; cases h2 : memBool ep.2 SL <;> simp_all
      have h2 : ep.2 ∈ S := (hmemB ep.2).mp hm2
      change (if ep.1 ∈ S then (ep.1, ep.2) else (ep.2, ep.1)).1 ∈ S ∧
        (if ep.1 ∈ S then (ep.1, ep.2) else (ep.2, ep.1)).2 ∉ S ∧
        G.adj (if ep.1 ∈ S then (ep.1, ep.2) else (ep.2, ep.1)).1
          (if ep.1 ∈ S then (ep.1, ep.2) else (ep.2, ep.1)).2 = true
      simp only [h1, ↓reduceIte]
      exact ⟨h2, not_false, by rwa [G.symm]⟩
  · have h1 := (List.mem_filter.mp (List.mem_toFinset.mp he₁)).2
    have h2 := (List.mem_filter.mp (List.mem_toFinset.mp he₂)).2
    let ge1 := (Fintype.equivFin (GraphEdge G)).symm e₁
    let ge2 := (Fintype.equivFin (GraphEdge G)).symm e₂
    have hlt1 : ge1.1.1.1 < ge1.1.1.2 := ge1.1.2
    have hlt2 : ge2.1.1.1 < ge2.1.1.2 := ge2.1.2
    have hge_eq : ge1 = ge2 := by
      apply Subtype.ext; apply Subtype.ext
      dsimp only [simpleGraphToTseitinGraph] at hEq h1 h2
      change (if ge1.1.1.1 ∈ S then (ge1.1.1.1, ge1.1.1.2) else (ge1.1.1.2, ge1.1.1.1)) =
        (if ge2.1.1.1 ∈ S then (ge2.1.1.1, ge2.1.1.2) else (ge2.1.1.2, ge2.1.1.1)) at hEq
      by_cases hs1 : ge1.1.1.1 ∈ S
      · by_cases hs2 : ge2.1.1.1 ∈ S
        · simp only [hs1, hs2, ↓reduceIte] at hEq; exact hEq
        · simp only [hs1, hs2, ↓reduceIte] at hEq
          exfalso
          have hp1 := (Prod.mk.inj hEq).1; have hp2 := (Prod.mk.inj hEq).2
          have : ge1.1.1.1 < ge1.1.1.2 := hlt1
          rw [hp1, hp2] at this; omega
      · by_cases hs2 : ge2.1.1.1 ∈ S
        · simp only [hs1, hs2, ↓reduceIte] at hEq
          exfalso
          have hp1 := (Prod.mk.inj hEq).1; have hp2 := (Prod.mk.inj hEq).2
          have : ge1.1.1.1 < ge1.1.1.2 := hlt1
          rw [hp1, hp2] at this; omega
        · simp only [hs1, hs2, ↓reduceIte] at hEq
          exact Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1
    exact (Fintype.equivFin (GraphEdge G)).symm.injective hge_eq
  · obtain ⟨h1, h2, hadj⟩ := (Finset.mem_filter.mp hp).2
    let ge : GraphEdge G := edgeOfAdj hadj
    let e : Fin (Fintype.card (GraphEdge G)) := Fintype.equivFin (GraphEdge G) ge
    have hsym : (Fintype.equivFin (GraphEdge G)).symm e = ge := Equiv.symm_apply_apply _ _
    have hm1 : memBool p.1 SL = true := (hmemB p.1).mpr h1
    have hm2 : memBool p.2 SL = false := Bool.eq_false_iff.mpr fun h => h2 ((hmemB p.2).mp h)
    by_cases hlt : p.1 < p.2
    · have hep : (simpleGraphToTseitinGraph G).endpoints e = (p.1, p.2) := by
        dsimp only [simpleGraphToTseitinGraph]; rw [hsym]
        dsimp only [ge, edgeOfAdj, PNP.RossmanThresholdGraphPatternCore.mkUndirEdge]
        simp [hlt]
      refine ⟨e, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩), ?_⟩
      · rw [hep, hm1, hm2]; rfl
      · change (if ((simpleGraphToTseitinGraph G).endpoints e).1 ∈ S then
            (((simpleGraphToTseitinGraph G).endpoints e).1, ((simpleGraphToTseitinGraph G).endpoints e).2)
          else
            (((simpleGraphToTseitinGraph G).endpoints e).2, ((simpleGraphToTseitinGraph G).endpoints e).1)) = p
        rw [hep]; simp only [h1, ↓reduceIte]
    · have hep : (simpleGraphToTseitinGraph G).endpoints e = (p.2, p.1) := by
        dsimp only [simpleGraphToTseitinGraph]; rw [hsym]
        dsimp only [ge, edgeOfAdj, PNP.RossmanThresholdGraphPatternCore.mkUndirEdge]
        simp [hlt]
      refine ⟨e, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange e, ?_⟩), ?_⟩
      · rw [hep, hm1, hm2]; rfl
      · change (if ((simpleGraphToTseitinGraph G).endpoints e).1 ∈ S then
            (((simpleGraphToTseitinGraph G).endpoints e).1, ((simpleGraphToTseitinGraph G).endpoints e).2)
          else
            (((simpleGraphToTseitinGraph G).endpoints e).2, ((simpleGraphToTseitinGraph G).endpoints e).1)) = p
        rw [hep]; simp only [h2, ↓reduceIte]

end MSS15TowerAndRayleigh

/-! ## Section 2: Amortized-Closure Key Lemma (`Lemma 38`, `Claim 39`, & `[EI25-E5]`) -/

section KeyLemma38

/-- Solution set `Σ(Φ, π)` of all `τ : F2Vec (m * ℓ)` satisfying `Φ` and agreeing with `π` on
`plainClosure (linSysSpan Φ)`. -/
noncomputable def solSet {m ℓ : Nat} (Φ : List (LinLit (m * ℓ))) (π : F2Vec (m * ℓ)) :
    Finset (F2Vec (m * ℓ)) := by
  classical
  exact Finset.univ.filter fun τ =>
    linSysSat Φ τ ∧ agreesOnBlocks (plainClosure (linSysSpan Φ)) τ π

/-- Membership characterization for `solSet`. -/
theorem mem_solSet_iff {m ℓ : Nat} (Φ : List (LinLit (m * ℓ))) (π τ : F2Vec (m * ℓ)) :
    τ ∈ solSet Φ π ↔ linSysSat Φ τ ∧ agreesOnBlocks (plainClosure (linSysSpan Φ)) τ π := by
  classical
  simp [solSet]

/-- Cardinality of any finite-dimensional vector space `V` over `ZMod 2` equals
`2 ^ Module.finrank (ZMod 2) V`. -/
theorem card_eq_two_pow_finrank_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
  classical
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
  simpa [ZMod.card, Nat.card_eq_fintype_card] using h

/-- **Inner `Claim 39` (*CCC '25* §5.1; Exact Affine Coset Count over `FreeCoord`):**
For any linear subspace `W ≤ (FreeCoord → ZMod 2)` and any coset basepoint `v₀ : FreeCoord → ZMod 2`,
the number of vectors `v : FreeCoord → ZMod 2` orthogonal to `W` relative to `v₀`
(`∀ h ∈ W, ∑ y, h y * (v y + v₀ y) = 0`) satisfies
`2 ^ finrank W * count = 2 ^ Fintype.card FreeCoord`. -/
theorem ei25_claim39_free_system_prob {FreeCoord : Type*} [Fintype FreeCoord] [DecidableEq FreeCoord]
    (W : Submodule (ZMod 2) (FreeCoord → ZMod 2)) (v₀ : FreeCoord → ZMod 2) :
    let K : Finset (FreeCoord → ZMod 2) := by
      classical
      exact Finset.univ.filter fun v => ∀ h ∈ W, ∑ y : FreeCoord, h y * (v y + v₀ y) = 0
    2 ^ Module.finrank (ZMod 2) W * K.card = 2 ^ Fintype.card FreeCoord := by
  classical
  intro K
  -- Define the evaluation map `ev : (FreeCoord → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) W`.
  let ev : (FreeCoord → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) W :=
    { toFun := fun d =>
        { toFun := fun h => ∑ y : FreeCoord, h.1 y * d y
          map_add' := fun h₁ h₂ => by
            simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c h => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
              Finset.mul_sum] }
      map_add' := fun d₁ d₂ => by
        ext h; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c d => by
        ext h
        change ∑ y : FreeCoord, h.1 y * (c * d y) = c * ∑ y : FreeCoord, h.1 y * d y
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring }
  -- `ev` is surjective: dualizing the inclusion `W ↪ (FreeCoord → ZMod 2)` is surjective since
  -- `FreeCoord → ZMod 2` is self-dual via the standard dot product!
  have hev_surj : Function.Surjective ev := by
    intro φ
    -- Extend `φ : W →ₗ[ZMod 2] ZMod 2` to `FreeCoord → ZMod 2` via a complement of `W`.
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let proj : (FreeCoord → ZMod 2) →ₗ[ZMod 2] W := W.projectionOnto W' hW'
    let ψ : (FreeCoord → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ.comp proj
    let d : FreeCoord → ZMod 2 := fun y => ψ (fun z => if z = y then 1 else 0)
    refine ⟨d, ?_⟩
    ext ⟨h, hh⟩
    change ∑ y : FreeCoord, h y * d y = φ ⟨h, hh⟩
    have hdecomp : h = ∑ y : FreeCoord, h y • (fun z : FreeCoord => if z = y then 1 else 0) := by
      ext z; simp [Finset.sum_apply]
    have hψ_eq : ψ h = ∑ y : FreeCoord, h y * d y := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul]
    rw [← hψ_eq]
    dsimp only [ψ, LinearMap.comp_apply]
    congr 1
    exact Submodule.projectionOnto_apply_left hW' ⟨h, hh⟩
  -- `K` is in bijection with `LinearMap.ker ev` via `v ↦ v + v₀`.
  have hK_card : K.card = Fintype.card (LinearMap.ker ev) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun v hv => ⟨v + v₀, by
        ext h
        exact (Finset.mem_filter.mp hv).2 h.1 h.2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun v₁ _ v₂ _ hEq => by
        have h1 : v₁ + v₀ = v₂ + v₀ := congrArg Subtype.val hEq
        exact add_right_cancel h1)
      (fun ⟨d, hd⟩ _ => ⟨d + v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h hh => by
        have hdd : (d + v₀) + v₀ = d := by
          ext y
          have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
          calc (d y + v₀ y) + v₀ y = d y + (v₀ y + v₀ y) := by ring
            _ = d y := by rw [hz2, add_zero]
        have he0 : ∑ y : FreeCoord, h y * d y = 0 := by
          have := LinearMap.mem_ker.mp hd
          exact congrFun (congrArg DFunLike.coe this) ⟨h, hh⟩
        have heq_sum : ∑ y : FreeCoord, h y * ((d + v₀) y + v₀ y) = ∑ y : FreeCoord, h y * d y :=
          Finset.sum_congr rfl fun y _ => by
            have hy : (d + v₀) y + v₀ y = d y := congrFun hdd y
            rw [hy]
        exact heq_sum.trans he0⟩, Subtype.ext (by
        ext y
        have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
        calc (d y + v₀ y) + v₀ y = d y + (v₀ y + v₀ y) := by ring
          _ = d y := by rw [hz2, add_zero])⟩)
  -- Apply Rank–Nullity: `finrank (range ev) + finrank (ker ev) = finrank (FreeCoord → ZMod 2)`.
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  have hrange : LinearMap.range ev = ⊤ := LinearMap.range_eq_top.mpr hev_surj
  rw [hrange, finrank_top, Subspace.dual_finrank_eq] at hrn
  have hdom : Module.finrank (ZMod 2) (FreeCoord → ZMod 2) = Fintype.card FreeCoord := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Module.finrank_self, mul_one]
  rw [hdom] at hrn
  rw [hK_card, card_eq_two_pow_finrank_zmod2, ← pow_add, hrn]

/-- Helper: adding `LinearMap.ker (restrictFormLM (plainClosure U))` to `U` leaves
`amortizedClosure` unchanged. -/
theorem amortizedClosure_sup_ker_plainClosure {m ℓ : Nat}
    (U : Submodule (ZMod 2) (LinForm m ℓ)) :
    amortizedClosure (LinearMap.ker (restrictFormLM (plainClosure U)) ⊔ U) =
      amortizedClosure U := by
  let C := plainClosure U
  let U' := LinearMap.ker (restrictFormLM C) ⊔ U
  have hrest_eq : restrictSubspace C U' = restrictSubspace C U := by
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      rcases Submodule.mem_sup.mp hf with ⟨g, hg, u, hu, rfl⟩
      rw [map_add, LinearMap.mem_ker.mp hg, zero_add]
      exact ⟨u, hu, rfl⟩
    · exact restrictSubspace_mono C le_sup_right
  rw [ei25_lemma25_plain_split (U₁ := U) (U₂ := U') le_sup_right,
    ei25_lemma25_plain_split (U₁ := U) (U₂ := U) (le_refl U)]
  change C ∪ amortizedClosure (restrictSubspace C U') = C ∪ amortizedClosure (restrictSubspace C U)
  rw [hrest_eq]

/-- **Lemma 38 (*CCC '25* §5.1; `TR25-039` Lemma 5.1, with `[EI25-E5]` UNSAT Guard):**
Let `Φ, Ψ` be `𝔽₂` linear systems over `m * ℓ` lifted variables, and let `Σ = solSet Φ π` be the
set of solutions to `Φ` agreeing with `π` on `Cl(L(Φ))`. Assuming `Σ` is nonempty, the number of
assignments `τ ∈ Σ` satisfying `Ψ` obeys the exact amortized-closure probability bound:
`2 ^ |Cl~(L(Ψ))| * |{τ ∈ Σ | linSysSat Ψ τ}| ≤ 2 ^ |Cl~(L(Φ))| * |Σ|`
(equivalently, `Pr_{τ ∈ Σ}[τ ⊨ Ψ] ≤ 2 ^ (|Cl~(L(Φ))| - |Cl~(L(Ψ))|)`) — handling both the
satisfiable case (via `Claim 39` + `ei25_amortizedClosure_sup_card_le`) and the `[EI25-E5]`
unsatisfiable-`Ψ'` branch (`Pr = 0`). -/
theorem ei25_lemma38_amortized_closure_prob {m ℓ : Nat}
    (Φ Ψ : List (LinLit (m * ℓ))) (π : F2Vec (m * ℓ))
    (_hne : (solSet Φ π).Nonempty) :
    let hits : Finset (F2Vec (m * ℓ)) := by
      classical
      exact (solSet Φ π).filter fun τ => linSysSat Ψ τ
    2 ^ (amortizedClosure (linSysSpan Ψ)).card * hits.card ≤
      2 ^ (amortizedClosure (linSysSpan Φ)).card * (solSet Φ π).card := by
  classical
  intro hits
  by_cases hhits : hits.Nonempty
  · -- **Satisfiable branch:** pick a witness `τ₀ ∈ hits` (so `τ₀ ∈ solSet Φ π` and `linSysSat Ψ τ₀`).
    obtain ⟨τ₀, hτ₀_mem⟩ := hhits
    have hτ₀_sol : τ₀ ∈ solSet Φ π := (Finset.mem_filter.mp hτ₀_mem).1
    have hτ₀_Φ : linSysSat Φ τ₀ := ((mem_solSet_iff Φ π τ₀).mp hτ₀_sol).1
    have hτ₀_C : agreesOnBlocks (plainClosure (linSysSpan Φ)) τ₀ π :=
      ((mem_solSet_iff Φ π τ₀).mp hτ₀_sol).2
    have hτ₀_Ψ : linSysSat Ψ τ₀ := (Finset.mem_filter.mp hτ₀_mem).2
    let C := plainClosure (linSysSpan Φ)
    -- Apply safe-system affine parameterization to `Φ` centered at witness `τ₀`.
    obtain ⟨A, piv, pivotLin, hdisj, _, hsolve, huniq⟩ :=
      safeSystem_affine_parameterization Φ hτ₀_Φ C (plainClosure_safe (linSysSpan Φ))
    let FreeCoord := { x : Fin (m * ℓ) // blockOfVar x ∉ C ∧ ∀ i : A, x ≠ blockVar m ℓ i.1 (piv i) }
    -- Exact bijection `solSet Φ π ≃ (FreeCoord → ZMod 2)`, giving `|solSet Φ π| = 2 ^ |FreeCoord|`.
    have hsol_card : (solSet Φ π).card = 2 ^ Fintype.card FreeCoord := by
      have hcard_fn : Fintype.card (FreeCoord → ZMod 2) = 2 ^ Fintype.card FreeCoord := by
        rw [Fintype.card_fun, ZMod.card]
      rw [← hcard_fn, ← Finset.card_univ]
      refine Finset.card_bij
        (fun τ _ => fun y : FreeCoord => f2VecToZMod2 τ y.1)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro τ₁ h1 τ₂ h2 hEq
        have h1' := (mem_solSet_iff Φ π τ₁).mp h1
        have h2' := (mem_solSet_iff Φ π τ₂).mp h2
        have h1C : agreesOnBlocks C τ₁ τ₀ := fun x hx => (h1'.2 x hx).trans (hτ₀_C x hx).symm
        have h2C : agreesOnBlocks C τ₂ τ₀ := fun x hx => (h2'.2 x hx).trans (hτ₀_C x hx).symm
        funext x
        by_cases hxC : blockOfVar x ∈ C
        · exact (h1'.2 x hxC).trans (h2'.2 x hxC).symm
        · by_cases hxA : ∃ i : A, x = blockVar m ℓ i.1 (piv i)
          · obtain ⟨i, rfl⟩ := hxA
            have hp1 := huniq τ₁ h1'.1 h1C i
            have hp2 := huniq τ₂ h2'.1 h2C i
            have hfree_eq : (fun y : FreeCoord => f2VecToZMod2 τ₁ y.1 + boolToZMod2 (τ₀ y.1)) =
                (fun y : FreeCoord => f2VecToZMod2 τ₂ y.1 + boolToZMod2 (τ₀ y.1)) :=
              funext fun y => by rw [congrFun hEq y]
            rw [hfree_eq] at hp1
            have hz : boolToZMod2 (τ₁ (blockVar m ℓ i.1 (piv i))) =
                boolToZMod2 (τ₂ (blockVar m ℓ i.1 (piv i))) := hp1.trans hp2.symm
            have := congrArg zmod2ToBool hz
            rwa [zmod2ToBool_boolToZMod2, zmod2ToBool_boolToZMod2] at this
          · let y : FreeCoord := ⟨x, hxC, fun i hi => hxA ⟨i, hi⟩⟩
            have hz : boolToZMod2 (τ₁ x) = boolToZMod2 (τ₂ x) := congrFun hEq y
            have := congrArg zmod2ToBool hz
            rwa [zmod2ToBool_boolToZMod2, zmod2ToBool_boolToZMod2] at this
      · intro v _
        obtain ⟨τ, hτ_sat, hτ_C₀, hτ_free⟩ := hsolve v
        have hτ_π : agreesOnBlocks C τ π := fun x hx => (hτ_C₀ x hx).trans (hτ₀_C x hx)
        exact ⟨τ, (mem_solSet_iff Φ π τ).mpr ⟨hτ_sat, hτ_π⟩, funext hτ_free⟩
    -- Build the substitution linear map `substFree : LinForm m ℓ →ₗ[ZMod 2] (FreeCoord → ZMod 2)`
    -- expressing `⟨f, τ - τ₀⟩ = ⟨substFree f, τ_free - τ₀_free⟩` for every `τ ∈ solSet Φ π`!
    let substFree : LinForm m ℓ →ₗ[ZMod 2] (FreeCoord → ZMod 2) :=
      { toFun := fun f y =>
          f y.1 + ∑ i : A, f (blockVar m ℓ i.1 (piv i)) *
            pivotLin (fun z => if z = y then 1 else 0) i
        map_add' := fun f₁ f₂ => by
          ext y
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          ring
        map_smul' := fun c f => by
          ext y
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
          ring }
    have hsubst_dot : ∀ (f : LinForm m ℓ) (τ : F2Vec (m * ℓ)), τ ∈ solSet Φ π →
        ∑ x : Fin (m * ℓ), f x * f2VecToZMod2 (f2Add τ τ₀) x =
          ∑ y : FreeCoord, substFree f y * (f2VecToZMod2 τ y.1 + boolToZMod2 (τ₀ y.1)) := by
      intro f τ hτ
      have hτ' := (mem_solSet_iff Φ π τ).mp hτ
      have hτC : agreesOnBlocks C τ τ₀ := fun x hx => (hτ'.2 x hx).trans (hτ₀_C x hx).symm
      let dFree : FreeCoord → ZMod 2 := fun y => f2VecToZMod2 τ y.1 + boolToZMod2 (τ₀ y.1)
      have hpiv_diff : ∀ i : A,
          f2VecToZMod2 (f2Add τ τ₀) (blockVar m ℓ i.1 (piv i)) = pivotLin dFree i := by
        intro i
        rw [f2VecToZMod2_add]
        change f2VecToZMod2 τ (blockVar m ℓ i.1 (piv i)) +
          boolToZMod2 (τ₀ (blockVar m ℓ i.1 (piv i))) = pivotLin dFree i
        rw [huniq τ hτ'.1 hτC i]
        have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
        calc
          boolToZMod2 (τ₀ (blockVar m ℓ i.1 (piv i))) + pivotLin dFree i +
              boolToZMod2 (τ₀ (blockVar m ℓ i.1 (piv i)))
            = (boolToZMod2 (τ₀ (blockVar m ℓ i.1 (piv i))) +
                boolToZMod2 (τ₀ (blockVar m ℓ i.1 (piv i)))) + pivotLin dFree i := by ring
          _ = pivotLin dFree i := by rw [hz2, zero_add]
      have hdecomp_dFree : dFree =
          ∑ y : FreeCoord, dFree y • (fun z : FreeCoord => if z = y then 1 else 0) := by
        ext z
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]; simp
      have hpivot_expand : ∀ i : A,
          pivotLin dFree i =
            ∑ y : FreeCoord, dFree y * pivotLin (fun z => if z = y then 1 else 0) i := by
        intro i
        conv_lhs => rw [hdecomp_dFree]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun y _ => by rw [map_smul]; rfl
      -- Split `∑ x : Fin (m * ℓ)` into `Z` (pivots) + `FreeCoord` (since `C` terms vanish).
      let Zset : Finset (Fin (m * ℓ)) := Finset.univ.image (fun i : A => blockVar m ℓ i.1 (piv i))
      let Fset : Finset (Fin (m * ℓ)) :=
        Finset.univ.filter (fun x => blockOfVar x ∉ C ∧ ∀ i : A, x ≠ blockVar m ℓ i.1 (piv i))
      have hZF_disj : Disjoint Zset Fset := by
        rw [Finset.disjoint_left]
        intro x hxZ hxF
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxZ
        exact (Finset.mem_filter.mp hxF).2.2 i rfl
      have hsum_split : ∑ x : Fin (m * ℓ), f x * f2VecToZMod2 (f2Add τ τ₀) x =
          (∑ i : A, f (blockVar m ℓ i.1 (piv i)) * pivotLin dFree i) +
          ∑ y : FreeCoord, f y.1 * dFree y := by
        have hsub : ∑ x : Fin (m * ℓ), f x * f2VecToZMod2 (f2Add τ τ₀) x =
            ∑ x ∈ Zset ∪ Fset, f x * f2VecToZMod2 (f2Add τ τ₀) x := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          by_cases hxC : blockOfVar x ∈ C
          · rw [f2VecToZMod2_add]
            change f x * (boolToZMod2 (τ x) + boolToZMod2 (τ₀ x)) = 0
            rw [hτC x hxC]
            have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
            rw [hz2, mul_zero]
          · exfalso; apply hx
            by_cases hxZ : ∃ i : A, x = blockVar m ℓ i.1 (piv i)
            · obtain ⟨i, rfl⟩ := hxZ
              exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
            · push Not at hxZ
              exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxC, hxZ⟩)
        rw [hsub, Finset.sum_union hZF_disj]
        congr 1
        · rw [Finset.sum_image (fun i _ j _ hij => Subtype.ext (blockVar_injective hij).1)]
          refine Finset.sum_congr rfl fun i _ => by rw [hpiv_diff i]
        · refine Finset.sum_bij
            (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2⟩ : FreeCoord))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ hab => congrArg Subtype.val hab)
            (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩, Subtype.ext rfl⟩)
            (fun x _ => by rw [f2VecToZMod2_add]; rfl)
      rw [hsum_split]
      have h1 : ∑ i : A, f (blockVar m ℓ i.1 (piv i)) * pivotLin dFree i =
          ∑ y : FreeCoord, (∑ i : A, f (blockVar m ℓ i.1 (piv i)) *
            pivotLin (fun z => if z = y then 1 else 0) i) * dFree y := by
        simp_rw [hpivot_expand, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by
        dsimp only [substFree, LinearMap.coe_mk, AddHom.coe_mk, dFree]
        ring
    -- Image subspace `W := (linSysSpan Ψ).map substFree ≤ (FreeCoord → ZMod 2)`.
    let W : Submodule (ZMod 2) (FreeCoord → ZMod 2) := (linSysSpan Ψ).map substFree
    let v₀ : FreeCoord → ZMod 2 := fun y => boolToZMod2 (τ₀ y.1)
    let K : Finset (FreeCoord → ZMod 2) :=
      Finset.univ.filter fun v => ∀ h ∈ W, ∑ y : FreeCoord, h y * (v y + v₀ y) = 0
    -- Exact count via `Claim 39`: `2 ^ finrank W * hits.card = (solSet Φ π).card`.
    have hhits_eq_K : hits.card = K.card := by
      refine Finset.card_bij
        (fun τ _ => fun y : FreeCoord => f2VecToZMod2 τ y.1)
        (fun τ hτ => ?_) ?_ ?_
      · have hτ_sol := (Finset.mem_filter.mp hτ).1
        have hτ_Ψ := (Finset.mem_filter.mp hτ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rintro h ⟨f, hfΨ, rfl⟩
        rw [← hsubst_dot f τ hτ_sol]
        exact (linSysSat_iff_orthog Ψ hτ₀_Ψ τ).mp hτ_Ψ f hfΨ
      · intro τ₁ h1 τ₂ h2 hEq
        have h1_sol := (mem_solSet_iff Φ π τ₁).mp (Finset.mem_filter.mp h1).1
        have h2_sol := (mem_solSet_iff Φ π τ₂).mp (Finset.mem_filter.mp h2).1
        have h1C : agreesOnBlocks C τ₁ τ₀ := fun x hx => (h1_sol.2 x hx).trans (hτ₀_C x hx).symm
        have h2C : agreesOnBlocks C τ₂ τ₀ := fun x hx => (h2_sol.2 x hx).trans (hτ₀_C x hx).symm
        funext x
        by_cases hxC : blockOfVar x ∈ C
        · exact (h1_sol.2 x hxC).trans (h2_sol.2 x hxC).symm
        · by_cases hxA : ∃ i : A, x = blockVar m ℓ i.1 (piv i)
          · obtain ⟨i, rfl⟩ := hxA
            have hp1 := huniq τ₁ h1_sol.1 h1C i
            have hp2 := huniq τ₂ h2_sol.1 h2C i
            have hfree_eq : (fun y : FreeCoord => f2VecToZMod2 τ₁ y.1 + boolToZMod2 (τ₀ y.1)) =
                (fun y : FreeCoord => f2VecToZMod2 τ₂ y.1 + boolToZMod2 (τ₀ y.1)) :=
              funext fun y => by rw [congrFun hEq y]
            rw [hfree_eq] at hp1
            have hz : boolToZMod2 (τ₁ (blockVar m ℓ i.1 (piv i))) =
                boolToZMod2 (τ₂ (blockVar m ℓ i.1 (piv i))) := hp1.trans hp2.symm
            have := congrArg zmod2ToBool hz
            rwa [zmod2ToBool_boolToZMod2, zmod2ToBool_boolToZMod2] at this
          · let y : FreeCoord := ⟨x, hxC, fun i hi => hxA ⟨i, hi⟩⟩
            have hz : boolToZMod2 (τ₁ x) = boolToZMod2 (τ₂ x) := congrFun hEq y
            have := congrArg zmod2ToBool hz
            rwa [zmod2ToBool_boolToZMod2, zmod2ToBool_boolToZMod2] at this
      · intro v hv
        obtain ⟨τ, hτ_sat, hτ_C₀, hτ_free⟩ := hsolve v
        have hτ_sol : τ ∈ solSet Φ π :=
          (mem_solSet_iff Φ π τ).mpr ⟨hτ_sat, fun x hx => (hτ_C₀ x hx).trans (hτ₀_C x hx)⟩
        have hτ_Ψ : linSysSat Ψ τ := by
          rw [linSysSat_iff_orthog Ψ hτ₀_Ψ τ]
          intro f hfΨ
          rw [hsubst_dot f τ hτ_sol]
          have hmemW : substFree f ∈ W := ⟨f, hfΨ, rfl⟩
          have horth := (Finset.mem_filter.mp hv).2 (substFree f) hmemW
          simpa [hτ_free, v₀] using horth
        exact ⟨τ, Finset.mem_filter.mpr ⟨hτ_sol, hτ_Ψ⟩, funext hτ_free⟩
    have hclaim39 : 2 ^ Module.finrank (ZMod 2) W * hits.card = (solSet Φ π).card := by
      rw [hhits_eq_K, hsol_card]
      exact ei25_claim39_free_system_prob W v₀
    -- **Amortized-closure rank inequality:** `|Cl~(L(Ψ))| ≤ |Cl~(L(Φ))| + finrank W`!
    -- Embed `W` back into `LinForm m ℓ` supported strictly on `FreeCoord`.
    let liftFreeLM : (FreeCoord → ZMod 2) →ₗ[ZMod 2] LinForm m ℓ :=
      { toFun := fun h x =>
          if hx : blockOfVar x ∉ C ∧ ∀ i : A, x ≠ blockVar m ℓ i.1 (piv i) then h ⟨x, hx⟩ else 0
        map_add' := fun h₁ h₂ => by
          ext x
          change (if hx : _ then (h₁ + h₂) ⟨x, hx⟩ else 0) =
            (if hx : _ then h₁ ⟨x, hx⟩ else 0) + (if hx : _ then h₂ ⟨x, hx⟩ else 0)
          split_ifs with hx
          · rfl
          · rw [add_zero]
        map_smul' := fun c h => by
          ext x
          change (if hx : _ then (c • h) ⟨x, hx⟩ else 0) =
            c * (if hx : _ then h ⟨x, hx⟩ else 0)
          split_ifs with hx
          · rfl
          · rw [mul_zero] }
    let U_G : Submodule (ZMod 2) (LinForm m ℓ) := W.map liftFreeLM
    have hUG_rank : Module.finrank (ZMod 2) U_G ≤ Module.finrank (ZMod 2) W :=
      Submodule.finrank_map_le liftFreeLM W
    -- Show `linSysSpan Ψ ≤ LinearMap.ker (restrictFormLM C) ⊔ linSysSpan Φ ⊔ U_G`.
    have hspan_incl : linSysSpan Ψ ≤ LinearMap.ker (restrictFormLM C) ⊔ linSysSpan Φ ⊔ U_G := by
      intro f hfΨ
      let g : LinForm m ℓ := liftFreeLM (substFree f)
      have hg_mem : g ∈ U_G := ⟨substFree f, ⟨f, hfΨ, rfl⟩, rfl⟩
      -- Show `f + g ∈ LinearMap.ker (restrictFormLM C) ⊔ linSysSpan Φ` by orthogonality to `solSet Φ π`!
      have hfg_in : f + g ∈ LinearMap.ker (restrictFormLM C) ⊔ linSysSpan Φ := by
        -- Construct the combined linear system `sysCP` whose span lies in `ker (restrictFormLM C) ⊔ linSysSpan Φ`.
        let Ccoords : List (Fin (m * ℓ)) := (List.finRange (m * ℓ)).filter fun x => decide (blockOfVar x ∈ C)
        let cSys : List (LinLit (m * ℓ)) := Ccoords.map fun x => ⟨f2Unit (m * ℓ) x, τ₀ x⟩
        let sysCP : List (LinLit (m * ℓ)) := cSys ++ Φ
        have hsysCP_sat : linSysSat sysCP τ₀ := by
          intro e he
          rcases List.mem_append.mp he with heC | heΦ
          · obtain ⟨x, _, rfl⟩ := List.mem_map.mp heC
            dsimp only [LinLit.eval]; rw [f2Dot_unit_left]; exact beq_self_eq_true _
          · exact hτ₀_Φ e heΦ
        have hsysCP_span : linSysSpan sysCP ≤ LinearMap.ker (restrictFormLM C) ⊔ linSysSpan Φ := by
          rw [linSysSpan, Submodule.span_le]
          rintro _ ⟨⟨e, he⟩, rfl⟩
          rcases List.mem_append.mp he with heC | heΦ
          · obtain ⟨x, hxC, rfl⟩ := List.mem_map.mp heC
            have hx_in : blockOfVar x ∈ C := of_decide_eq_true (List.mem_filter.mp hxC).2
            refine Submodule.mem_sup_left ?_
            rw [LinearMap.mem_ker]
            ext y
            simp only [restrictFormLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
            by_cases hyC : blockOfVar y ∈ C
            · simp [hyC]
            · simp only [hyC, ↓reduceIte, f2VecToZMod2, f2Unit, boolToZMod2]
              have hne : y ≠ x := fun h => hyC (h ▸ hx_in)
              simp [hne]
          · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨e, heΦ⟩, rfl⟩)
        let fg_lit : LinLit (m * ℓ) := ⟨zmod2ToF2Vec (f + g), f2Dot (zmod2ToF2Vec (f + g)) τ₀⟩
        have himp_fg : ∀ τ, linSysSat sysCP τ → linSysSat [fg_lit] τ := by
          intro τ hτ_CP e he
          rcases List.mem_singleton.mp he with rfl
          have hτ_Φ : linSysSat Φ τ := fun e' he' => hτ_CP e' (List.mem_append_right _ he')
          have hτ_C₀ : agreesOnBlocks C τ τ₀ := by
            intro x hxC
            have hx_mem : x ∈ Ccoords := List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hxC⟩
            have he_mem : (⟨f2Unit (m * ℓ) x, τ₀ x⟩ : LinLit (m * ℓ)) ∈ sysCP :=
              List.mem_append_left _ (List.mem_map.mpr ⟨x, hx_mem, rfl⟩)
            have hsat := hτ_CP _ he_mem
            dsimp only [LinLit.eval] at hsat
            rw [f2Dot_unit_left] at hsat
            exact eq_of_beq hsat
          have hτ_sol : τ ∈ solSet Φ π :=
            (mem_solSet_iff Φ π τ).mpr ⟨hτ_Φ, fun x hx => (hτ_C₀ x hx).trans (hτ₀_C x hx)⟩
          have hfg_orth : ∑ x : Fin (m * ℓ), (f + g) x * f2VecToZMod2 (f2Add τ τ₀) x = 0 := by
            have hg_dot : ∑ x : Fin (m * ℓ), g x * f2VecToZMod2 (f2Add τ τ₀) x =
                ∑ y : FreeCoord, substFree f y * (f2VecToZMod2 τ y.1 + boolToZMod2 (τ₀ y.1)) := by
              let Fset : Finset (Fin (m * ℓ)) :=
                Finset.univ.filter fun x => blockOfVar x ∉ C ∧ ∀ i : A, x ≠ blockVar m ℓ i.1 (piv i)
              have hsub : ∑ x : Fin (m * ℓ), g x * f2VecToZMod2 (f2Add τ τ₀) x =
                  ∑ x ∈ Fset, g x * f2VecToZMod2 (f2Add τ τ₀) x := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
                have hnot : ¬ (blockOfVar x ∉ C ∧ ∀ i : A, x ≠ blockVar m ℓ i.1 (piv i)) :=
                  fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
                have hg0 : g x = 0 :=
                  dite_eq_right_iff.mpr fun h => absurd h hnot
                rw [hg0, zero_mul]
              rw [hsub]
              refine Finset.sum_bij
                (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2⟩ : FreeCoord))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ hab => congrArg Subtype.val hab)
                (fun y _ => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩, Subtype.ext rfl⟩)
                (fun x hx => by
                  have hcond := (Finset.mem_filter.mp hx).2
                  rw [f2VecToZMod2_add]
                  have hgx : g x = substFree f ⟨x, hcond⟩ := by
                    change (if h : _ then substFree f ⟨x, h⟩ else 0) = substFree f ⟨x, hcond⟩
                    rw [dite_eq_left_of_eq_true (eq_true hcond)]
                  rw [hgx]; rfl)
            simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
            rw [hsubst_dot f τ hτ_sol, hg_dot]
            exact (by decide : ∀ a : ZMod 2, a + a = 0) _
          have hdot_zero : boolToZMod2 (f2Dot (zmod2ToF2Vec (f + g)) (f2Add τ τ₀)) = 0 := by
            rw [boolToZMod2_f2Dot, f2VecToZMod2_zmod2ToF2Vec]
            exact hfg_orth
          have hxor : xor (f2Dot (zmod2ToF2Vec (f + g)) τ) (f2Dot (zmod2ToF2Vec (f + g)) τ₀) = false := by
            rw [← f2Dot_add_right]
            have h := congrArg zmod2ToBool hdot_zero
            rw [zmod2ToBool_boolToZMod2] at h; exact h
          dsimp only [fg_lit, LinLit.eval]
          cases h1 : f2Dot (zmod2ToF2Vec (f + g)) τ <;>
            cases h2 : f2Dot (zmod2ToF2Vec (f + g)) τ₀ <;> simp_all
        have hfg_span := linSysSpan_le_of_semantic_imp ⟨τ₀, hsysCP_sat⟩ himp_fg
        have hmem_single : f + g ∈ linSysSpan [fg_lit] := by
          have : f2VecToZMod2 fg_lit.vec = f + g := f2VecToZMod2_zmod2ToF2Vec (f + g)
          rw [← this]
          exact Submodule.subset_span ⟨⟨fg_lit, List.mem_singleton_self _⟩, rfl⟩
        exact hsysCP_span (hfg_span hmem_single)
      have hf_eq : f = (f + g) + g := by
        ext x
        have hz2 : ∀ a : ZMod 2, a + a = 0 := by decide
        calc f x = f x + 0 := (add_zero _).symm
          _ = f x + (g x + g x) := by rw [hz2]
          _ = (f x + g x) + g x := by ring
      rw [hf_eq]
      exact Submodule.add_mem_sup hfg_in hg_mem
    have hcl_bound : (amortizedClosure (linSysSpan Ψ)).card ≤
        (amortizedClosure (linSysSpan Φ)).card + Module.finrank (ZMod 2) W := by
      have h1 : (amortizedClosure (linSysSpan Ψ)).card ≤
          (amortizedClosure (LinearMap.ker (restrictFormLM C) ⊔ linSysSpan Φ ⊔ U_G)).card :=
        Finset.card_le_card (ei25_cor22_amortizedClosure_mono hspan_incl)
      have h2 := ei25_amortizedClosure_sup_card_le (LinearMap.ker (restrictFormLM C) ⊔ linSysSpan Φ) U_G
      rw [amortizedClosure_sup_ker_plainClosure (linSysSpan Φ)] at h2
      omega
    have hpow_le : 2 ^ (amortizedClosure (linSysSpan Ψ)).card ≤
        2 ^ (amortizedClosure (linSysSpan Φ)).card * 2 ^ Module.finrank (ZMod 2) W := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) hcl_bound
    calc
      2 ^ (amortizedClosure (linSysSpan Ψ)).card * hits.card
        ≤ (2 ^ (amortizedClosure (linSysSpan Φ)).card * 2 ^ Module.finrank (ZMod 2) W) * hits.card :=
          Nat.mul_le_mul_right hits.card hpow_le
      _ = 2 ^ (amortizedClosure (linSysSpan Φ)).card * (2 ^ Module.finrank (ZMod 2) W * hits.card) := by
          ring
      _ = 2 ^ (amortizedClosure (linSysSpan Φ)).card * (solSet Φ π).card := by rw [hclaim39]
  · -- **`[EI25-E5]` Unsatisfiable-`Ψ'` branch:** `hits = ∅`, so `hits.card = 0` and bound is trivial!
    have hzero : hits.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hhits)
    rw [hzero, mul_zero]
    exact Nat.zero_le _

/-- **Erratum `[EI25-E5]` Concrete Unsatisfiable-`Ψ'` Witness (*CCC '25* Lemma 38 / Claim 39):**
With `m = 2, ℓ = 2`, `Φ = [x_{0,0} = false]` (satisfiable, `|Σ| = 8`), `π = 0`, and conflicting
`Ψ = [x_{0,0} = true]`, every assignment in `Σ = solSet Φ π` falsifies `Ψ`, so the substituted
system `Ψ'` is unsatisfiable (`hits.card = 0`), illustrating why Lemma 38 requires an explicit
unsatisfiability guard before invoking `Claim 39` (`Pr = 0 ≤ 2 ^ (|Cl~(L(Φ))| - |Cl~(L(Ψ))|)`). -/
theorem ei25_erratum_e5_unsat_guard_witness :
    let Φ : List (LinLit (2 * 2)) := [⟨f2Unit (2 * 2) ⟨0, by decide⟩, false⟩]
    let Ψ : List (LinLit (2 * 2)) := [⟨f2Unit (2 * 2) ⟨0, by decide⟩, true⟩]
    let π : F2Vec (2 * 2) := f2Zero (2 * 2)
    (solSet Φ π).Nonempty ∧
    (∀ τ ∈ solSet Φ π, ¬ linSysSat Ψ τ) ∧
    2 ^ (amortizedClosure (linSysSpan Ψ)).card * 0 ≤
      2 ^ (amortizedClosure (linSysSpan Φ)).card * (solSet Φ π).card := by
  dsimp only
  have hne : (solSet [⟨f2Unit (2 * 2) ⟨0, by decide⟩, false⟩] (f2Zero (2 * 2))).Nonempty := by
    refine ⟨f2Zero (2 * 2), (mem_solSet_iff _ _ _).mpr ⟨?_, fun _ _ => rfl⟩⟩
    intro e he
    rcases List.mem_singleton.mp he with rfl
    decide
  refine ⟨hne, fun τ hτ hΨ => ?_, by simp⟩
  have hΦ := ((mem_solSet_iff _ _ _).mp hτ).1 ⟨f2Unit (2 * 2) ⟨0, by decide⟩, false⟩
    (List.mem_singleton_self _)
  have hΨ' := hΨ ⟨f2Unit (2 * 2) ⟨0, by decide⟩, true⟩ (List.mem_singleton_self _)
  dsimp only [LinLit.eval] at hΦ hΨ'
  rw [f2Dot_unit_left] at hΦ hΨ'
  have h1 := eq_of_beq hΦ; have h2 := eq_of_beq hΨ'
  rw [h1] at h2; cases h2

end KeyLemma38

end PNP.EI25MSS15TowerAndKeyLemmaCore
