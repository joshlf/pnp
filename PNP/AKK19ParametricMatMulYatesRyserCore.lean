/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKK19SocketedMultilinearNetworkCore
import PNP.ACDM18ScaledHadamardRyserCore

/-!
# AKK '19 Module 2A: Parametric Matrix Multiplication, Yates Transforms, & Ryser Permanent

This module builds the core parametric tensor-network upper-bound constructions over arbitrary
commutative rings `[CommRing R]`, following Sections 5.2, 5.5, and 5.6 of:

- **Per Austrin, Petteri Kaski, & Kaie Kubjas**, *"Tensor Network Complexity of Multilinear Maps"*,
  *10th Innovations in Theoretical Computer Science Conference (ITCS 2019)*, LIPIcs Vol. 124,
  Art. 7, pp. 7:1–7:21 (2019), `https://doi.org/10.4230/LIPIcs.ITCS.2019.7`; full version
  `arXiv:1712.09630v3` (2018), `https://doi.org/10.48550/arXiv.1712.09630`.

## Main Verified Results (Zero Black-Boxes, Zero `Spec`s)

1. **Parametric Square & Rectangular Matrix Multiplication (`Section 1`, `Lemmas 5.3–5.5`, `[AKK19-E4]`):**
   - Repairs `Eq. (11)` (`r₁ * r₂` instead of `r₁ * r₁`) via `hasBilinearDecomp_matMul_kron`.
   - Proves `squareMatMul_kroneckerPow_cost_le` parametrically in any
     `BilinearDecomp R (matMulTensor R q q q) d` (`q ≥ 2`, `q^2 ≤ d`), instantiated with trivial
     `(2, 8)` (`≤ 4 * 8^k`) and Strassen `(2, 7)` (`≤ 4 * 7^k`).
   - Builds the explicit `I_q`-batched bilinear realization (`Fig. (33)` & `Fig. (34)`), proves
     **`[AKK19-E4]`**: each `I_q` identity-matrix contraction with `Y` has exact **nonzero** step
     cost `q * n * r > 0` (refuting the "zero-cost" prose), and proves parametric `Lemma 5.4(i)`
     (`≤ q^s * q^2 * d^k`, matching `O(n^{ω₀ - 1} r)`), `Lemma 5.4(ii)` (`≤ q^{2s} * q^2 * d^k`,
     matching `O(n^2 r^{ω₀ - 2})`), and `Lemma 5.5` (`(cost / q^2)^2 ≤ d^{max(a+b, b+c, a+c)}`).
   - Exports reusable contraction primitives (`replayExec_with_passive_modes`, `contractIdBatch`,
     `prod_ite_one_zero`, and `batchBilinearRealization`) used by Module 2B for branchwidth
     homomorphism contraction, Kruskal upper bounds, and Nešetřil–Poljak clique networks.
2. **Yates, Walsh–Hadamard, Zeta–Möbius (`Section 2`, `Lemma 5.8`), & Ryser Permanent (`Lemma 5.12`):**
   - Proves `yates_kroneckerPow_mapCost_le` (`≤ 2^(k + 1)` on `k + 1` vertices for `H_2`, `Z_2`, `M_2`).
   - Bridges `PNP.ACDM18ScaledHadamardRyserCore.lemma1_comm_ryser_eq` into `MultilinearRankDecomp` to
     prove `permSocketMap_mapCost_le_ryser`: `c(per_n) ≤ n * 2^n` on `2n + 1` vertices over every
     `[CommRing R]` (`Theorem 1.1`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AKK19ParametricMatMulYatesRyserCore

open scoped BigOperators
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.HK71BilinearTensorRankCore
open PNP.AKK19HypergraphTensorNetworkCore
open PNP.AKK19SocketedMultilinearNetworkCore
open PNP.ACDM18ScaledHadamardRyserCore

/-! ## Section 1: Parametric Square & Rectangular Matrix Multiplication (`Lemmas 5.3–5.5`, `[AKK19-E4]`) -/

/-- Coordinate-level Kronecker isomorphism for matrix indices (`Fin ((a₁*a₂)*(b₁*b₂)) ≃ Fin ((a₁*b₁)*(a₂*b₂))`). -/
private def kronMatEquiv (a₁ b₁ a₂ b₂ : Nat) :
    Fin ((a₁ * a₂) * (b₁ * b₂)) ≃ Fin ((a₁ * b₁) * (a₂ * b₂)) :=
  finProdFinEquiv.symm.trans <|
    (Equiv.prodCongr finProdFinEquiv.symm finProdFinEquiv.symm).trans <|
      (Equiv.prodProdProdComm (Fin a₁) (Fin a₂) (Fin b₁) (Fin b₂)).trans <|
        (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

/-- **`[AKK19-E4]` Repaired `Eq. (11)` Bilinear Kronecker Closure (`r₁ * r₂`):**
fixes the `r₁ * r₁` typo in `Eq. (11)`: if `⟨m₁, k₁, n₁⟩` has bilinear rank `≤ r₁` and `⟨m₂, k₂, n₂⟩`
has bilinear rank `≤ r₂`, then `⟨m₁ * m₂, k₁ * k₂, n₁ * n₂⟩` has bilinear rank `≤ r₁ * r₂`. -/
theorem hasBilinearDecomp_matMul_kron {R : Type} [CommSemiring R]
    {m₁ k₁ n₁ m₂ k₂ n₂ r₁ r₂ : Nat}
    (h₁ : HasBilinearDecomp (matMulTensor R m₁ k₁ n₁) r₁)
    (h₂ : HasBilinearDecomp (matMulTensor R m₂ k₂ n₂) r₂) :
    HasBilinearDecomp (matMulTensor R (m₁ * m₂) (k₁ * k₂) (n₁ * n₂)) (r₁ * r₂) := by
  let eA := kronMatEquiv m₁ k₁ m₂ k₂
  let eB := kronMatEquiv k₁ n₁ k₂ n₂
  let eC := kronMatEquiv m₁ n₁ m₂ n₂
  have hre : matMulTensor R (m₁ * m₂) (k₁ * k₂) (n₁ * n₂) =
      reindexTensor3 eA eB eC
        (kronTensor3 (matMulTensor R m₁ k₁ n₁) (matMulTensor R m₂ k₂ n₂)) := by
    funext idxA idxB idxC
    simp only [reindexTensor3, kronTensor3, matMulTensor, eA, eB, eC, kronMatEquiv,
      Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
      Equiv.prodProdProdComm_apply, Prod.map_fst, Prod.map_snd]
    set pA := finProdFinEquiv.symm idxA
    set pB := finProdFinEquiv.symm idxB
    set pC := finProdFinEquiv.symm idxC
    have h1 : pA.1 = pC.1 ↔
        (finProdFinEquiv.symm pA.1).1 = (finProdFinEquiv.symm pC.1).1 ∧
        (finProdFinEquiv.symm pA.1).2 = (finProdFinEquiv.symm pC.1).2 := by
      rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
    have h2 : pA.2 = pB.1 ↔
        (finProdFinEquiv.symm pA.2).1 = (finProdFinEquiv.symm pB.1).1 ∧
        (finProdFinEquiv.symm pA.2).2 = (finProdFinEquiv.symm pB.1).2 := by
      rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
    have h3 : pB.2 = pC.2 ↔
        (finProdFinEquiv.symm pB.2).1 = (finProdFinEquiv.symm pC.2).1 ∧
        (finProdFinEquiv.symm pB.2).2 = (finProdFinEquiv.symm pC.2).2 := by
      rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq]
    by_cases ha : (finProdFinEquiv.symm pA.1).1 = (finProdFinEquiv.symm pC.1).1 ∧
        (finProdFinEquiv.symm pA.2).1 = (finProdFinEquiv.symm pB.1).1 ∧
        (finProdFinEquiv.symm pB.2).1 = (finProdFinEquiv.symm pC.2).1 <;>
    by_cases hb : (finProdFinEquiv.symm pA.1).2 = (finProdFinEquiv.symm pC.1).2 ∧
        (finProdFinEquiv.symm pA.2).2 = (finProdFinEquiv.symm pB.1).2 ∧
        (finProdFinEquiv.symm pB.2).2 = (finProdFinEquiv.symm pC.2).2
    · have hc : pA.1 = pC.1 ∧ pA.2 = pB.1 ∧ pB.2 = pC.2 :=
        ⟨h1.mpr ⟨ha.1, hb.1⟩, h2.mpr ⟨ha.2.1, hb.2.1⟩, h3.mpr ⟨ha.2.2, hb.2.2⟩⟩
      simp only [ha, hb, hc, and_self, ↓reduceIte, mul_one]
    · have hnc : ¬(pA.1 = pC.1 ∧ pA.2 = pB.1 ∧ pB.2 = pC.2) := fun hc =>
        hb ⟨(h1.mp hc.1).2, (h2.mp hc.2.1).2, (h3.mp hc.2.2).2⟩
      simp only [ha, hb, hnc, and_self, ↓reduceIte, mul_zero]
    · have hnc : ¬(pA.1 = pC.1 ∧ pA.2 = pB.1 ∧ pB.2 = pC.2) := fun hc =>
        ha ⟨(h1.mp hc.1).1, (h2.mp hc.2.1).1, (h3.mp hc.2.2).1⟩
      simp only [ha, hb, hnc, and_self, ↓reduceIte, zero_mul]
    · have hnc : ¬(pA.1 = pC.1 ∧ pA.2 = pB.1 ∧ pB.2 = pC.2) := fun hc =>
        ha ⟨(h1.mp hc.1).1, (h2.mp hc.2.1).1, (h3.mp hc.2.2).1⟩
      simp only [ha, hb, hnc, and_self, ↓reduceIte, mul_zero]
  rw [hre, hasBilinearDecomp_reindexTensor3]
  exact h₁.kron h₂

/-- Standard schoolbook bilinear decomposition of `matMulTensor R m k n` of rank `m * k * n`. -/
def trivialMatMulBilinearDecomp (R : Type) [CommRing R] (m k n : Nat) :
    BilinearDecomp R (matMulTensor R m k n) ((m * k) * n) where
  left t idxA :=
    if idxA = (finProdFinEquiv.symm t).1 then 1 else 0
  mid t idxB :=
    let pA := finProdFinEquiv.symm (finProdFinEquiv.symm t).1
    let l := (finProdFinEquiv.symm t).2
    if idxB = finProdFinEquiv (pA.2, l) then 1 else 0
  right t idxC :=
    let pA := finProdFinEquiv.symm (finProdFinEquiv.symm t).1
    let l := (finProdFinEquiv.symm t).2
    if idxC = finProdFinEquiv (pA.1, l) then 1 else 0
  decomp idxA idxB idxC := by
    have hEqB : (idxB = finProdFinEquiv ((finProdFinEquiv.symm idxA).2, (finProdFinEquiv.symm idxB).2)) ↔
        (finProdFinEquiv.symm idxA).2 = (finProdFinEquiv.symm idxB).1 := by
      constructor
      · intro h
        have h' := congrArg finProdFinEquiv.symm h
        rw [Equiv.symm_apply_apply] at h'
        exact (Prod.mk.inj h').1.symm
      · intro h
        apply finProdFinEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        exact Prod.ext h.symm rfl
    have hEqC : (idxC = finProdFinEquiv ((finProdFinEquiv.symm idxA).1, (finProdFinEquiv.symm idxB).2)) ↔
        (finProdFinEquiv.symm idxA).1 = (finProdFinEquiv.symm idxC).1 ∧
        (finProdFinEquiv.symm idxB).2 = (finProdFinEquiv.symm idxC).2 := by
      constructor
      · intro h
        have h' := congrArg finProdFinEquiv.symm h
        rw [Equiv.symm_apply_apply] at h'
        exact ⟨(Prod.mk.inj h').1.symm, (Prod.mk.inj h').2.symm⟩
      · rintro ⟨h1, h2⟩
        apply finProdFinEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        exact Prod.ext h1.symm h2.symm
    unfold matMulTensor
    dsimp only
    rw [sum_fin_mul]
    rw [Finset.sum_eq_single idxA]
    · rw [Finset.sum_eq_single (finProdFinEquiv.symm idxB).2]
      · simp only [Equiv.symm_apply_apply, ↓reduceIte, one_mul]
        by_cases h1 : (finProdFinEquiv.symm idxA).1 = (finProdFinEquiv.symm idxC).1 ∧
            (finProdFinEquiv.symm idxA).2 = (finProdFinEquiv.symm idxB).1 ∧
            (finProdFinEquiv.symm idxB).2 = (finProdFinEquiv.symm idxC).2
        · have h2 := hEqB.mpr h1.2.1
          have h3 := hEqC.mpr ⟨h1.1, h1.2.2⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
            ite_eq_left_iff.mpr (fun h => absurd h2 h),
            ite_eq_left_iff.mpr (fun h => absurd h3 h), mul_one]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
          by_cases hb : idxB = finProdFinEquiv ((finProdFinEquiv.symm idxA).2, (finProdFinEquiv.symm idxB).2)
          · have hnc : idxC ≠ finProdFinEquiv ((finProdFinEquiv.symm idxA).1, (finProdFinEquiv.symm idxB).2) :=
              fun hcc => h1 ⟨(hEqC.mp hcc).1, hEqB.mp hb, (hEqC.mp hcc).2⟩
            rw [ite_eq_left_iff.mpr (fun h => absurd hb h),
              ite_eq_right_iff.mpr (fun h => absurd h hnc), mul_zero]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hb), zero_mul]
      · intro l _ hne
        have hnb : idxB ≠ finProdFinEquiv ((finProdFinEquiv.symm idxA).2, l) := fun h => by
          have h' := congrArg (fun x => (finProdFinEquiv.symm x).2) h
          rw [Equiv.symm_apply_apply] at h'
          exact hne h'.symm
        simp only [Equiv.symm_apply_apply, hnb, ↓reduceIte, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro idxA' _ hne
      refine Finset.sum_eq_zero fun l _ => ?_
      simp only [Equiv.symm_apply_apply, hne.symm, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Parametric `Lemma 5.3` (`squareMatMul_kroneckerPow_cost_le`):**
for **every** `[CommRing R]`, every base dimension `q ≥ 2`, every rank `d ≥ q^2` admitting a
bilinear decomposition `B : BilinearDecomp R (matMulTensor R q q q) d`, and every `k ≥ 1`,
`((matMulSocketMap R q q q _ _ _).kroneckerPow k).mapCost ≤ q ^ 2 * d ^ k` on at most `5 * k`
vertices! -/
theorem squareMatMul_kroneckerPow_cost_le {R : Type} [CommRing R] {q d : Nat}
    (hq : 2 ≤ q) (hd : q * q ≤ d)
    (B : BilinearDecomp R (matMulTensor R q q q) d) (k : Nat) (hk : 1 ≤ k) :
    let hq1 : 1 ≤ q := by omega
    let A := matMulSocketMap R q q q hq1 hq1 hq1
    let D := multilinearRankDecomp_of_matMulBilinear hq1 hq1 hq1 B
    let R_A := D.starRealization (by omega) (by nlinarith)
    (A.kroneckerPow k).mapCost ≤ q * q * d ^ k ∧
    (R_A.kroneckerPow k hk).net.verts.card ≤ 5 * k := by
  intro hq1 A D R_A
  have hM : A.maxSocketVol = q * q := matMulSocketMap_square_maxSocketVol R q hq1
  have hCost := A.mapCost_kroneckerPow_le_of_rank (by omega) (by nlinarith) D k hk
  rw [hM, max_eq_left hd, min_eq_right hd, Nat.mul_comm] at hCost
  have hVerts := (R_A.kroneckerPow_verts_card k hk).2
  have hCard5 : R_A.net.verts.card = 5 := by
    rw [SocketedMultilinearMap.Realization.net, R_A.netWith_verts_card]
    change (Finset.range 3).card + 2 = 5
    simp
  rw [hCard5, Nat.mul_comm] at hVerts
  exact ⟨hCost, hVerts⟩

/-- Concrete instantiation of parametric `Lemma 5.3` with trivial `(2, 8)` vs Strassen `(2, 7)`:
over every `[CommRing R]` and `k ≥ 1`, schoolbook `(2, 8)` yields `≤ 4 * 8 ^ k` while Strassen
`(2, 7)` yields `≤ 4 * 7 ^ k` (strictly smaller for every `k ≥ 1`). -/
theorem squareMatMul_trivial_vs_strassen (R : Type) [CommRing R] (k : Nat) (hk : 1 ≤ k) :
    let h2 : 1 ≤ 2 := by omega
    let A := matMulSocketMap R 2 2 2 h2 h2 h2
    (A.kroneckerPow k).mapCost ≤ 4 * 8 ^ k ∧
    (A.kroneckerPow k).mapCost ≤ 4 * 7 ^ k ∧
    4 * 7 ^ k < 4 * 8 ^ k := by
  intro h2 A
  have hTriv := (squareMatMul_kroneckerPow_cost_le (q := 2) (d := 8) (by omega) (by omega)
    (trivialMatMulBilinearDecomp R 2 2 2) k hk).1
  have hStr := (squareMatMul_kroneckerPow_cost_le (q := 2) (d := 7) (by omega) (by omega)
    (strassenBilinearDecomp R) k hk).1
  refine ⟨hTriv, hStr, ?_⟩
  have hPow : 7 ^ k < 8 ^ k := Nat.pow_lt_pow_left (by omega) (by omega)
  omega

/-- Auxiliary mode type for a batched bilinear map `A_base` augmented by `sL` left-to-out,
`sI` left-to-right (summed), and `sR` right-to-out length-`q` identity-coupled modes
(`Fig. (33)` & `Fig. (34)` of AKK '19). -/
inductive BatchMode (M : Type) (sL sI sR : Nat) : Type
  -- Original mode from the base bilinear map `A`.
  | base (e : M)
  -- Left-to-out identity batch mode `(a, 0)` (in socket `0`) or `(a, 1)` (in output socket).
  | leftOut (a : Fin sL) (side : Fin 2)
  -- Left-to-right inner-contraction identity batch mode `(b, 0)` (socket `0`) or `(b, 1)` (socket `1`).
  | inner (b : Fin sI) (side : Fin 2)
  -- Right-to-out identity batch mode `(c, 0)` (in socket `1`) or `(c, 1)` (in output socket).
  | rightOut (c : Fin sR) (side : Fin 2)
  deriving DecidableEq

/-- Embedding of base modes `M` into `BatchMode M sL sI sR`. -/
def batchBaseEmbed (M : Type) (sL sI sR : Nat) : M ↪ BatchMode M sL sI sR where
  toFun := BatchMode.base
  inj' _ _ h := by cases h; rfl

/-- Mode typing extending `J : ModeTyping M` with length-`q` batch modes on `BatchMode M sL sI sR`. -/
def batchModeTyping {M : Type} (J : ModeTyping M) (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) :
    ModeTyping (BatchMode M sL sI sR) where
  len := fun
    | .base e => J.len e
    | .leftOut _ _ => q
    | .inner _ _ => q
    | .rightOut _ _ => q
  len_pos := fun
    | .base e => J.len_pos e
    | .leftOut _ _ => hq
    | .inner _ _ => hq
    | .rightOut _ _ => hq

/-- Left-socket batch modes: `.leftOut a 0` for `a : Fin sL` and `.inner b 0` for `b : Fin sI`. -/
def batchLeftModes (M : Type) [DecidableEq M] (sL sI sR : Nat) : Finset (BatchMode M sL sI sR) :=
  ((Finset.univ : Finset (Fin sL)).image fun a => BatchMode.leftOut a 0) ∪
  ((Finset.univ : Finset (Fin sI)).image fun b => BatchMode.inner b 0)

/-- Right-socket batch modes: `.inner b 1` for `b : Fin sI` and `.rightOut c 0` for `c : Fin sR`. -/
def batchRightModes (M : Type) [DecidableEq M] (sL sI sR : Nat) : Finset (BatchMode M sL sI sR) :=
  ((Finset.univ : Finset (Fin sI)).image fun b => BatchMode.inner b 1) ∪
  ((Finset.univ : Finset (Fin sR)).image fun c => BatchMode.rightOut c 0)

/-- Output-socket batch modes: `.leftOut a 1` for `a : Fin sL` and `.rightOut c 1` for `c : Fin sR`. -/
def batchOutModes (M : Type) [DecidableEq M] (sL sI sR : Nat) : Finset (BatchMode M sL sI sR) :=
  ((Finset.univ : Finset (Fin sL)).image fun a => BatchMode.leftOut a 1) ∪
  ((Finset.univ : Finset (Fin sR)).image fun c => BatchMode.rightOut c 1)

/-- Batched bilinear map `batchBilinearMap A q hq sL sI sR`: multiplies `A` by `sL` left-to-out,
`sI` inner-contraction, and `sR` right-to-out `q`-dimensional identity Kronecker factors. -/
def batchBilinearMap {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    (A : SocketedMultilinearMap R J 2) (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) :
    SocketedMultilinearMap R (batchModeTyping J q hq sL sI sR) 2 where
  inSockets := fun s =>
    if s.1 = 0 then (A.inSockets 0).map (batchBaseEmbed M sL sI sR) ∪ batchLeftModes M sL sI sR
    else (A.inSockets 1).map (batchBaseEmbed M sL sI sR) ∪ batchRightModes M sL sI sR
  outSocket := A.outSocket.map (batchBaseEmbed M sL sI sR) ∪ batchOutModes M sL sI sR
  pairwise_disjoint_in s₁ s₂ hne := by
    have hDisj01 : Disjoint
        ((A.inSockets 0).map (batchBaseEmbed M sL sI sR) ∪ batchLeftModes M sL sI sR)
        ((A.inSockets 1).map (batchBaseEmbed M sL sI sR) ∪ batchRightModes M sL sI sR) := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      rcases Finset.mem_union.mp h1 with h1A | h1B <;> rcases Finset.mem_union.mp h2 with h2A | h2B
      · obtain ⟨e, he1, rfl⟩ := Finset.mem_map.mp h1A
        exact Finset.disjoint_left.mp (A.pairwise_disjoint_in 0 1 (by decide)) he1
          ((Finset.mem_map' _).mp h2A)
      · obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp h1A
        simp [batchRightModes, batchBaseEmbed] at h2B
      · obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp h2A
        simp [batchLeftModes, batchBaseEmbed] at h1B
      · simp [batchLeftModes, batchRightModes] at h1B h2B
        rcases h1B with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases h2B with ⟨b', h⟩ | ⟨c', h⟩ <;> cases h
    fin_cases s₁ <;> fin_cases s₂
    · exact absurd rfl hne
    · simpa using hDisj01
    · simpa using hDisj01.symm
    · exact absurd rfl hne
  disjoint_in_out s := by
    fin_cases s
    · dsimp only
      simp only [Fin.isValue, Fin.val_zero, ↓reduceIte]
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      rcases Finset.mem_union.mp h1 with h1A | h1B <;> rcases Finset.mem_union.mp h2 with h2A | h2B
      · obtain ⟨e, he1, rfl⟩ := Finset.mem_map.mp h1A
        exact Finset.disjoint_left.mp (A.disjoint_in_out 0) he1 ((Finset.mem_map' _).mp h2A)
      · obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp h1A; simp [batchOutModes, batchBaseEmbed] at h2B
      · obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp h2A; simp [batchLeftModes, batchBaseEmbed] at h1B
      · simp [batchLeftModes, batchOutModes] at h1B h2B
        rcases h1B with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases h2B with ⟨a', h⟩ | ⟨c', h⟩ <;> cases h
    · dsimp only
      simp only [Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte]
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      rcases Finset.mem_union.mp h1 with h1A | h1B <;> rcases Finset.mem_union.mp h2 with h2A | h2B
      · obtain ⟨e, he1, rfl⟩ := Finset.mem_map.mp h1A
        exact Finset.disjoint_left.mp (A.disjoint_in_out 1) he1 ((Finset.mem_map' _).mp h2A)
      · obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp h1A; simp [batchOutModes, batchBaseEmbed] at h2B
      · obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp h2A; simp [batchRightModes, batchBaseEmbed] at h1B
      · simp [batchRightModes, batchOutModes] at h1B h2B
        rcases h1B with ⟨b, rfl⟩ | ⟨c, rfl⟩ <;> rcases h2B with ⟨a', h⟩ | ⟨c', h⟩ <;> cases h
  coeff j :=
    let inS : Fin 2 → Finset (BatchMode M sL sI sR) := fun s =>
      if s.1 = 0 then (A.inSockets 0).map (batchBaseEmbed M sL sI sR) ∪ batchLeftModes M sL sI sR
      else (A.inSockets 1).map (batchBaseEmbed M sL sI sR) ∪ batchRightModes M sL sI sR
    let outS : Finset (BatchMode M sL sI sR) :=
      A.outSocket.map (batchBaseEmbed M sL sI sR) ∪ batchOutModes M sL sI sR
    let allS : Finset (BatchMode M sL sI sR) := Finset.univ.biUnion inS ∪ outS
    let j' : ModePos (batchModeTyping J q hq sL sI sR) allS := j
    let basePos : ModePos J A.allModes := fun ⟨e, he⟩ =>
      j' ⟨.base e, by
        rcases Finset.mem_union.mp he with heIn | heOut
        · obtain ⟨s, _, hes⟩ := Finset.mem_biUnion.mp heIn
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩)
          fin_cases s
          · exact Finset.mem_union_left _ ((Finset.mem_map' _).mpr hes)
          · exact Finset.mem_union_left _ ((Finset.mem_map' _).mpr hes)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ ((Finset.mem_map' _).mpr heOut))⟩
    have hL0 : ∀ a : Fin sL, BatchMode.leftOut a 0 ∈ allS := fun a =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _,
        Finset.mem_union_right _
        (by unfold batchLeftModes; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))⟩)
    have hL1 : ∀ a : Fin sL, BatchMode.leftOut a 1 ∈ allS := fun a =>
      Finset.mem_union_right _ (Finset.mem_union_right _
        (by unfold batchOutModes; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
    have hI0 : ∀ b : Fin sI, BatchMode.inner b 0 ∈ allS := fun b =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _,
        Finset.mem_union_right _
        (by unfold batchLeftModes; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))⟩)
    have hI1 : ∀ b : Fin sI, BatchMode.inner b 1 ∈ allS := fun b =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _,
        Finset.mem_union_right _
        (by unfold batchRightModes; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))⟩)
    have hR0 : ∀ c : Fin sR, BatchMode.rightOut c 0 ∈ allS := fun c =>
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _,
        Finset.mem_union_right _
        (by unfold batchRightModes; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))⟩)
    have hR1 : ∀ c : Fin sR, BatchMode.rightOut c 1 ∈ allS := fun c =>
      Finset.mem_union_right _ (Finset.mem_union_right _
        (by unfold batchOutModes; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))))
    if (∀ a : Fin sL, (j' ⟨_, hL0 a⟩).1 = (j' ⟨_, hL1 a⟩).1) ∧
       (∀ b : Fin sI, (j' ⟨_, hI0 b⟩).1 = (j' ⟨_, hI1 b⟩).1) ∧
       (∀ c : Fin sR, (j' ⟨_, hR0 c⟩).1 = (j' ⟨_, hR1 c⟩).1) then
      A.coeff basePos
    else
      0

/-- Replay any execution `E : NetExec D₁` on a passive-mode-enriched network `D₂` sharing the exact
same vertex set and base incidences plus a disjoint set `P` of extra modes that are never loops in
`D₂`: every step cost is multiplied by at most `J₂.modeVol P`. -/
theorem replayExec_with_passive_modes {R M₁ M₂ : Type} [CommRing R]
    [DecidableEq M₁] [DecidableEq M₂] {J₁ : ModeTyping M₁} {J₂ : ModeTyping M₂}
    (ι : M₁ ↪ M₂) (hLen : ∀ e : M₁, J₂.len (ι e) = J₁.len e)
    (P : Finset M₂) (hPDisj : ∀ e : M₁, ι e ∉ P) :
    ∀ {D₁ : HyperTensorNet R J₁} (E : NetExec D₁) (D₂ : HyperTensorNet R J₂) (φ : Nat → Nat),
      (∀ u ∈ D₁.verts, ∀ v ∈ D₁.verts, φ u = φ v → u = v) →
      D₂.verts = D₁.verts.image φ →
      D₁.modes.map ι ⊆ D₂.modes →
      D₂.modes ⊆ D₁.modes.map ι ∪ P →
      (∀ e ∈ D₁.modes, ι e ∈ D₂.boundary ↔ e ∈ D₁.boundary) →
      (∀ v ∈ D₁.verts, ∀ e : M₁, ι e ∈ D₂.inc (φ v) ↔ e ∈ D₁.inc v) →
      (∀ v ∈ D₁.verts, D₂.inc (φ v) ⊆ (D₁.inc v).map ι ∪ P) →
      (∀ p ∈ P, ¬D₂.isLoop p) →
      ∃ E₂ : NetExec D₂, E₂.cost ≤ J₂.modeVol P * E.cost := by
  intro D₁ E
  induction E with
  | @done D₁ hCard₁ hLoop₁ =>
      intro D₂ φ hInj hVerts hMSub hMSup hBnd hIncIff hIncSub hPLoop
      have hCard₂ : D₂.verts.card = 1 := by
        rw [hVerts, Finset.card_image_of_injOn (fun u hu v hv => hInj u hu v hv), hCard₁]
      have hLoop₂ : D₂.IsLoopless := by
        intro x hx
        rcases Finset.mem_union.mp (hMSup hx.1) with hIn | hInP
        · obtain ⟨e, heM, rfl⟩ := Finset.mem_map.mp hIn
          have hNB₁ : e ∉ D₁.boundary := fun hb => hx.2.1 ((hBnd e heM).mpr hb)
          have hIncV : D₂.incVerts (ι e) = (D₁.incVerts e).image φ := by
            ext w
            simp only [HyperTensorNet.mem_incVerts, Finset.mem_image, hVerts]
            constructor
            · rintro ⟨⟨v, hv, rfl⟩, hvi⟩
              exact ⟨v, ⟨hv, (hIncIff v hv e).mp hvi⟩, rfl⟩
            · rintro ⟨v, ⟨hv, hvi⟩, rfl⟩
              exact ⟨⟨v, hv, rfl⟩, (hIncIff v hv e).mpr hvi⟩
          have hCardEq : (D₂.incVerts (ι e)).card = (D₁.incVerts e).card := by
            rw [hIncV, Finset.card_image_of_injOn]
            exact fun u hu v hv => hInj u (D₁.mem_incVerts e u |>.mp hu).1
              v (D₁.mem_incVerts e v |>.mp hv).1
          exact hLoop₁ e ⟨heM, hNB₁, hCardEq ▸ hx.2.2⟩
        · exact hPLoop x hInP hx
      exact ⟨.done hCard₂ hLoop₂, Nat.zero_le _⟩
  | @step D₁ W₁ hSub₁ hValid₁ rest ih =>
      intro D₂ φ hInj hVerts hMSub hMSup hBnd hIncIff hIncSub hPLoop
      let W₂ : Finset Nat := W₁.image φ
      have hSub₂ : W₂ ⊆ D₂.verts := by
        rw [hVerts]; exact Finset.image_subset_image hSub₁
      have hCardW : W₂.card = W₁.card :=
        Finset.card_image_of_injOn fun u hu v hv => hInj u (hSub₁ hu) v (hSub₁ hv)
      have hSubModesIff : ∀ e ∈ D₁.modes, ι e ∈ D₂.subModes W₂ ↔ e ∈ D₁.subModes W₁ := by
        intro e heM
        simp only [HyperTensorNet.mem_subModes, hMSub (Finset.mem_map.mpr ⟨e, heM, rfl⟩), heM,
          true_and]
        constructor
        · rintro ⟨w, hw, hwi⟩
          obtain ⟨hwW₂, _⟩ := Finset.mem_inter.mp hw
          obtain ⟨v, hvW₁, rfl⟩ := Finset.mem_image.mp hwW₂
          exact ⟨v, Finset.mem_inter.mpr ⟨hvW₁, hSub₁ hvW₁⟩, (hIncIff v (hSub₁ hvW₁) e).mp hwi⟩
        · rintro ⟨v, hv, hvi⟩
          obtain ⟨hvW₁, hvD₁⟩ := Finset.mem_inter.mp hv
          exact ⟨φ v, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem φ hvW₁,
            hVerts ▸ Finset.mem_image_of_mem φ hvD₁⟩, (hIncIff v hvD₁ e).mpr hvi⟩
      have hSubBndIff : ∀ e ∈ D₁.modes, ι e ∈ D₂.subBoundary W₂ ↔ e ∈ D₁.subBoundary W₁ := by
        intro e heM
        simp only [HyperTensorNet.mem_subBoundary, hSubModesIff e heM, hBnd e heM]
        refine and_congr_right fun _ => or_congr_right ?_
        constructor
        · rintro ⟨w, hw, hwi⟩
          obtain ⟨hwV₂, hnwW₂⟩ := Finset.mem_sdiff.mp hw
          rw [hVerts] at hwV₂
          obtain ⟨v, hvD₁, rfl⟩ := Finset.mem_image.mp hwV₂
          have hnvW₁ : v ∉ W₁ := fun h => hnwW₂ (Finset.mem_image_of_mem φ h)
          exact ⟨v, Finset.mem_sdiff.mpr ⟨hvD₁, hnvW₁⟩, (hIncIff v hvD₁ e).mp hwi⟩
        · rintro ⟨v, hv, hvi⟩
          obtain ⟨hvD₁, hnvW₁⟩ := Finset.mem_sdiff.mp hv
          have hnwW₂ : φ v ∉ W₂ := by
            intro h
            obtain ⟨u, huW₁, heq⟩ := Finset.mem_image.mp h
            exact hnvW₁ ((hInj u (hSub₁ huW₁) v hvD₁ heq) ▸ huW₁)
          exact ⟨φ v, Finset.mem_sdiff.mpr ⟨hVerts ▸ Finset.mem_image_of_mem φ hvD₁, hnwW₂⟩,
            (hIncIff v hvD₁ e).mpr hvi⟩
      have hValid₂ : 2 ≤ W₂.card ∨ (W₂.card = 1 ∧ ∃ w ∈ W₂, ∃ x, D₂.isLoop x ∧ x ∈ D₂.inc w) := by
        rcases hValid₁ with h2 | ⟨h1, v, hvW₁, e, hle, hvi⟩
        · exact Or.inl (by omega)
        · right
          refine ⟨by omega, φ v, Finset.mem_image_of_mem φ hvW₁, ι e, ?_,
            (hIncIff v (hSub₁ hvW₁) e).mpr hvi⟩
          have hIncV : D₂.incVerts (ι e) = (D₁.incVerts e).image φ := by
            ext w
            simp only [HyperTensorNet.mem_incVerts, Finset.mem_image, hVerts]
            constructor
            · rintro ⟨⟨u, hu, rfl⟩, hui⟩
              exact ⟨u, ⟨hu, (hIncIff u hu e).mp hui⟩, rfl⟩
            · rintro ⟨u, ⟨hu, hui⟩, rfl⟩
              exact ⟨⟨u, hu, rfl⟩, (hIncIff u hu e).mpr hui⟩
          have hCardEq : (D₂.incVerts (ι e)).card = (D₁.incVerts e).card := by
            rw [hIncV, Finset.card_image_of_injOn]
            exact fun u hu w hw => hInj u (D₁.mem_incVerts e u |>.mp hu).1
              w (D₁.mem_incVerts e w |>.mp hw).1
          exact ⟨hMSub (Finset.mem_map.mpr ⟨e, hle.1, rfl⟩),
            fun hb => hle.2.1 ((hBnd e hle.1).mp hb), hCardEq.trans hle.2.2⟩
      have hStepModesSub : D₂.subModes W₂ ⊆ (D₁.subModes W₁).map ι ∪ P := by
        intro x hx
        rcases Finset.mem_union.mp (hMSup (D₂.subModes_sub_modes W₂ hx)) with hIn | hInP
        · obtain ⟨e, heM, rfl⟩ := Finset.mem_map.mp hIn
          exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e, (hSubModesIff e heM).mp hx, rfl⟩)
        · exact Finset.mem_union_right _ hInP
      have hDisjMapP : Disjoint ((D₁.subModes W₁).map ι) P := by
        refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
        obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hx1
        exact hPDisj e hx2
      have hStepLe : D₂.stepCost W₂ ≤ J₂.modeVol P * D₁.stepCost W₁ := by
        unfold HyperTensorNet.stepCost
        calc
          J₂.modeVol (D₂.subModes W₂) ≤ J₂.modeVol ((D₁.subModes W₁).map ι ∪ P) :=
            J₂.modeVol_mono hStepModesSub
          _ = J₂.modeVol ((D₁.subModes W₁).map ι) * J₂.modeVol P :=
            J₂.modeVol_union_disjoint hDisjMapP
          _ = J₁.modeVol (D₁.subModes W₁) * J₂.modeVol P := by
            congr 1; unfold ModeTyping.modeVol; rw [Finset.prod_map]
            exact Finset.prod_congr rfl fun e _ => hLen e
          _ = J₂.modeVol P * J₁.modeVol (D₁.subModes W₁) := Nat.mul_comm _ _
      let φ' : Nat → Nat := fun u => if u = D₁.freshVert then D₂.freshVert else φ u
      have hw₁ : D₁.freshVert ∉ D₁.verts \ W₁ := fun h => D₁.freshVert_notMem (Finset.mem_sdiff.mp h).1
      have hw₂ : D₂.freshVert ∉ D₂.verts \ W₂ := fun h => D₂.freshVert_notMem (Finset.mem_sdiff.mp h).1
      have hRemImg : D₂.verts \ W₂ = (D₁.verts \ W₁).image φ := by
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_image, hVerts, W₂]
        constructor
        · rintro ⟨⟨v, hvD₁, rfl⟩, hnw⟩
          exact ⟨v, ⟨hvD₁, fun hvW₁ => hnw ⟨v, hvW₁, rfl⟩⟩, rfl⟩
        · rintro ⟨v, ⟨hvD₁, hnvW₁⟩, rfl⟩
          refine ⟨⟨v, hvD₁, rfl⟩, fun ⟨u, huW₁, heq⟩ => hnvW₁ ((hInj u (hSub₁ huW₁) v hvD₁ heq) ▸ huW₁)⟩
      have hInj' : ∀ u ∈ (D₁.contractSubset W₁).verts, ∀ v ∈ (D₁.contractSubset W₁).verts,
          φ' u = φ' v → u = v := by
        intro u hu v hv heq
        rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
        · rfl
        · have hne : v ≠ D₁.freshVert := fun h => hw₁ (h ▸ hv')
          simp only [φ', hne, ↓reduceIte] at heq
          exact absurd (heq ▸ (hRemImg.symm ▸ Finset.mem_image_of_mem φ hv')) hw₂
        · have hne : u ≠ D₁.freshVert := fun h => hw₁ (h ▸ hu')
          simp only [φ', hne, ↓reduceIte] at heq
          exact absurd (heq.symm ▸ (hRemImg.symm ▸ Finset.mem_image_of_mem φ hu')) hw₂
        · have hneu : u ≠ D₁.freshVert := fun h => hw₁ (h ▸ hu')
          have hnev : v ≠ D₁.freshVert := fun h => hw₁ (h ▸ hv')
          simp only [φ', hneu, hnev, ↓reduceIte] at heq
          exact hInj u (Finset.mem_sdiff.mp hu').1 v (Finset.mem_sdiff.mp hv').1 heq
      have hVerts' : (D₂.contractSubset W₂).verts = (D₁.contractSubset W₁).verts.image φ' := by
        ext w
        change w ∈ insert D₂.freshVert (D₂.verts \ W₂) ↔
          w ∈ (insert D₁.freshVert (D₁.verts \ W₁)).image φ'
        rw [hRemImg]
        simp only [Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro (rfl | ⟨v, hv, rfl⟩)
          · exact ⟨D₁.freshVert, Or.inl rfl, by simp [φ']⟩
          · have hne : v ≠ D₁.freshVert := fun h => hw₁ (h ▸ hv)
            exact ⟨v, Or.inr hv, by simp [φ', hne]⟩
        · rintro ⟨u, rfl | hu, rfl⟩
          · exact Or.inl (by simp [φ'])
          · have hne : u ≠ D₁.freshVert := fun h => hw₁ (h ▸ hu)
            simp only [φ', hne, ↓reduceIte]
            exact Or.inr ⟨u, hu, rfl⟩
      have hMSub' : (D₁.contractSubset W₁).modes.map ι ⊆ (D₂.contractSubset W₂).modes := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨heM, heNotInt⟩ := Finset.mem_sdiff.mp he
        refine Finset.mem_sdiff.mpr ⟨hMSub (Finset.mem_map.mpr ⟨e, heM, rfl⟩), fun hbad => ?_⟩
        obtain ⟨hs, hnb⟩ := Finset.mem_sdiff.mp hbad
        exact heNotInt (Finset.mem_sdiff.mpr ⟨(hSubModesIff e heM).mp hs,
          fun hb => hnb ((hSubBndIff e heM).mpr hb)⟩)
      have hMSup' : (D₂.contractSubset W₂).modes ⊆ (D₁.contractSubset W₁).modes.map ι ∪ P := by
        intro x hx
        obtain ⟨hxM, hxNotInt⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp (hMSup hxM) with hIn | hInP
        · obtain ⟨e, heM, rfl⟩ := Finset.mem_map.mp hIn
          refine Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e, Finset.mem_sdiff.mpr ⟨heM,
            fun hbad => hxNotInt (Finset.mem_sdiff.mpr ⟨(hSubModesIff e heM).mpr (Finset.mem_sdiff.mp hbad).1,
              fun hb => (Finset.mem_sdiff.mp hbad).2 ((hSubBndIff e heM).mp hb)⟩)⟩, rfl⟩)
        · exact Finset.mem_union_right _ hInP
      have hBnd' : ∀ e ∈ (D₁.contractSubset W₁).modes,
          ι e ∈ (D₂.contractSubset W₂).boundary ↔ e ∈ (D₁.contractSubset W₁).boundary :=
        fun e he => hBnd e (Finset.mem_sdiff.mp he).1
      have hIncIff' : ∀ v ∈ (D₁.contractSubset W₁).verts, ∀ e : M₁,
          ι e ∈ (D₂.contractSubset W₂).inc (φ' v) ↔ e ∈ (D₁.contractSubset W₁).inc v := by
        intro v hv e
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp only [φ', ↓reduceIte, D₁.contractSubset_inc_fresh W₁, D₂.contractSubset_inc_fresh W₂]
          by_cases heM : e ∈ D₁.modes
          · exact hSubBndIff e heM
          · exact ⟨fun h => False.elim (heM (by
                have hIn := hMSup (D₂.subModes_sub_modes W₂ (D₂.subBoundary_sub_subModes W₂ h))
                rcases Finset.mem_union.mp hIn with h1 | h2
                · obtain ⟨e', he', heq⟩ := Finset.mem_map.mp h1
                  exact (ι.injective heq) ▸ he'
                · exact False.elim (hPDisj e h2))),
              fun h => False.elim (heM (D₁.subModes_sub_modes W₁ (D₁.subBoundary_sub_subModes W₁ h)))⟩
        · have hne : v ≠ D₁.freshVert := fun h => hw₁ (h ▸ hv')
          have hφv : φ v ∈ D₂.verts \ W₂ := hRemImg.symm ▸ Finset.mem_image_of_mem φ hv'
          simp only [φ', hne, ↓reduceIte, D₁.contractSubset_inc_rem W₁ hv',
            D₂.contractSubset_inc_rem W₂ hφv]
          exact hIncIff v (Finset.mem_sdiff.mp hv').1 e
      have hIncSub' : ∀ v ∈ (D₁.contractSubset W₁).verts,
          (D₂.contractSubset W₂).inc (φ' v) ⊆ ((D₁.contractSubset W₁).inc v).map ι ∪ P := by
        intro v hv x hx
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp only [φ', ↓reduceIte, D₂.contractSubset_inc_fresh W₂] at hx
          rw [D₁.contractSubset_inc_fresh W₁]
          rcases Finset.mem_union.mp
              (hMSup (D₂.subModes_sub_modes W₂ (D₂.subBoundary_sub_subModes W₂ hx))) with hIn | hInP
          · obtain ⟨e, heM, rfl⟩ := Finset.mem_map.mp hIn
            exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e, (hSubBndIff e heM).mp hx, rfl⟩)
          · exact Finset.mem_union_right _ hInP
        · have hne : v ≠ D₁.freshVert := fun h => hw₁ (h ▸ hv')
          have hφv : φ v ∈ D₂.verts \ W₂ := hRemImg.symm ▸ Finset.mem_image_of_mem φ hv'
          simp only [φ', hne, ↓reduceIte, D₂.contractSubset_inc_rem W₂ hφv] at hx
          rw [D₁.contractSubset_inc_rem W₁ hv']
          exact hIncSub v (Finset.mem_sdiff.mp hv').1 hx
      have hPLoop' : ∀ p ∈ P, ¬(D₂.contractSubset W₂).isLoop p := by
        intro p hp ⟨hpM, hpNB, hpCard⟩
        obtain ⟨hpD₂, hpNotInt⟩ := Finset.mem_sdiff.mp hpM
        by_cases hsub : p ∈ D₂.subModes W₂
        · have hbW : p ∈ D₂.subBoundary W₂ := by
            by_contra hnb; exact hpNotInt (Finset.mem_sdiff.mpr ⟨hsub, hnb⟩)
          rcases ((D₂.mem_subBoundary W₂ p).mp hbW).2 with hbD₂ | ⟨z, hz_rem, hzi⟩
          · exact hpNB hbD₂
          · have h1 : D₂.freshVert ∈ (D₂.contractSubset W₂).incVerts p := by
              rw [HyperTensorNet.mem_incVerts, D₂.contractSubset_inc_fresh W₂]
              exact ⟨Finset.mem_insert_self _ _, hbW⟩
            have h2 : z ∈ (D₂.contractSubset W₂).incVerts p := by
              rw [HyperTensorNet.mem_incVerts, D₂.contractSubset_inc_rem W₂ hz_rem]
              exact ⟨Finset.mem_insert_of_mem hz_rem, hzi⟩
            have hne : D₂.freshVert ≠ z := fun h => hw₂ (h ▸ hz_rem)
            have hge2 : 2 ≤ ((D₂.contractSubset W₂).incVerts p).card :=
              Finset.one_lt_card.mpr ⟨D₂.freshVert, h1, z, h2, hne⟩
            omega
        · have hEqV : (D₂.contractSubset W₂).incVerts p = D₂.incVerts p := by
            ext v
            simp only [HyperTensorNet.mem_incVerts]
            constructor
            · rintro ⟨hv, hvi⟩
              rcases Finset.mem_insert.mp hv with rfl | hv_rem
              · rw [D₂.contractSubset_inc_fresh W₂] at hvi
                exact absurd (D₂.subBoundary_sub_subModes W₂ hvi) hsub
              · rw [D₂.contractSubset_inc_rem W₂ hv_rem] at hvi
                exact ⟨(Finset.mem_sdiff.mp hv_rem).1, hvi⟩
            · rintro ⟨hvD₂, hvi⟩
              have hv_rem : v ∈ D₂.verts \ W₂ := Finset.mem_sdiff.mpr ⟨hvD₂, fun hvW =>
                hsub ((D₂.mem_subModes W₂ p).mpr ⟨hpD₂, v, Finset.mem_inter.mpr ⟨hvW, hvD₂⟩, hvi⟩)⟩
              rw [D₂.contractSubset_inc_rem W₂ hv_rem]
              exact ⟨Finset.mem_insert_of_mem hv_rem, hvi⟩
          rw [hEqV] at hpCard
          exact hPLoop p hp ⟨hpD₂, hpNB, hpCard⟩
      obtain ⟨rest₂, hRestLe⟩ := ih (D₂.contractSubset W₂) φ' hInj' hVerts' hMSub' hMSup'
        hBnd' hIncIff' hIncSub' hPLoop'
      refine ⟨.step W₂ hSub₂ hValid₂ rest₂, ?_⟩
      dsimp only [NetExec.cost]
      rw [← Nat.mul_max_mul_left]
      exact max_le_max hStepLe hRestLe

/-- Helper: contracting `s` degree-2 identity vertices `I_q` one by one into a target vertex `v₀`
(each replacing one `v₀`-private mode `e₀(i)` with a new surviving mode `e₁(i)`), proving:
1. every single `I_q` contraction step has **exact nonzero step cost** `q * |J(D.inc v₀)|` (`[AKK19-E4]`),
2. the resulting network has `v₀` replaced by a fresh vertex carrying `(D.inc v₀ \ {e₀(i)}) ∪ {e₁(i)}`. -/
theorem contractIdBatch {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    (q : Nat) :
    ∀ (m : Nat) (D : HyperTensorNet R J) (v₀ : Nat) (idVerts : Fin m → Nat)
      (eOld eNew : Fin m → M),
      v₀ ∈ D.verts →
      Function.Injective idVerts →
      (∀ i, idVerts i ∈ D.verts ∧ idVerts i ≠ v₀) →
      Function.Injective eOld →
      Function.Injective eNew →
      (∀ i, J.len (eOld i) = q ∧ J.len (eNew i) = q) →
      (∀ i, eOld i ∈ D.inc v₀) →
      (∀ i, eNew i ∉ D.inc v₀) →
      (∀ i j, eOld i ≠ eNew j) →
      (∀ i, eOld i ∉ D.boundary) →
      (∀ i, D.inc (idVerts i) = {eOld i, eNew i}) →
      (∀ i, ∀ z ∈ D.verts, z ≠ v₀ → z ≠ idVerts i → eOld i ∉ D.inc z) →
      (∀ i, eNew i ∈ D.boundary ∨ ∃ z ∈ D.verts, z ≠ v₀ ∧ (∀ j, z ≠ idVerts j) ∧ eNew i ∈ D.inc z) →
      (∀ e ∈ D.inc v₀, (∀ i, e ≠ eOld i) →
        e ∈ D.boundary ∨ ∃ z ∈ D.verts, z ≠ v₀ ∧ (∀ j, z ≠ idVerts j) ∧ e ∈ D.inc z) →
      ∃ (D' : HyperTensorNet R J) (v' : Nat)
        (wrap : NetExec D' → NetExec D),
        (∀ rest : NetExec D', (wrap rest).cost ≤ max (if m = 0 then 0 else q * J.modeVol (D.inc v₀)) rest.cost) ∧
        (∀ hm : m > 0, D.stepCost {v₀, idVerts ⟨0, hm⟩} = q * J.modeVol (D.inc v₀)) ∧
        v' ∈ D'.verts ∧
        v' ∉ D.verts \ (insert v₀ (Finset.univ.image idVerts)) ∧
        D'.verts = insert v' (D.verts \ (insert v₀ (Finset.univ.image idVerts))) ∧
        (∀ u ∈ D.verts \ (insert v₀ (Finset.univ.image idVerts)), D'.inc u = D.inc u) ∧
        D'.inc v' = (D.inc v₀ \ Finset.univ.image eOld) ∪ Finset.univ.image eNew ∧
        D'.modes = D.modes \ Finset.univ.image eOld ∧
        D'.boundary = D.boundary := by
  intro m
  induction m with
  | zero =>
      intro D v₀ _ _ _ hv₀ _ _ _ _ _ _ _ _ _ _ _ _ _
      refine ⟨D, v₀, id, fun rest => by simp, fun h => by omega, hv₀, by simp, ?_, fun _ _ => rfl, ?_, ?_, rfl⟩
      · ext x
        simp only [Finset.univ_eq_empty, Finset.image_empty, Finset.mem_insert, Finset.mem_sdiff,
          Finset.notMem_empty, or_false]
        exact ⟨fun hx => by by_cases hxv : x = v₀; exact Or.inl hxv; exact Or.inr ⟨hx, hxv⟩,
          fun h => h.elim (fun hxv => hxv ▸ hv₀) And.left⟩
      · simp [Finset.univ_eq_empty]
      · simp [Finset.univ_eq_empty]
  | succ m ih =>
      intro D v₀ idVerts eOld eNew hv₀ hInjV hIdV hInjOld hInjNew hLen hOldIn hNewNot
        hOldNeNew hOldNB hIncId hOldPriv hNewAlive hV₀Alive
      let idx0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
      let w0 := idVerts idx0
      have hw0V : w0 ∈ D.verts := (hIdV idx0).1
      have hw0Ne : w0 ≠ v₀ := (hIdV idx0).2
      let W : Finset Nat := {v₀, w0}
      have hSubW : W ⊆ D.verts := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hv₀
        · exact (Finset.mem_singleton.mp hx') ▸ hw0V
      have hCardW : W.card = 2 := Finset.card_pair hw0Ne.symm
      have hSubModesW : D.subModes W = insert (eNew idx0) (D.inc v₀) := by
        ext e
        simp only [HyperTensorNet.mem_subModes, Finset.mem_insert]
        constructor
        · rintro ⟨_, z, hz, hzi⟩
          rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).1 with rfl | hzw
          · exact Or.inr hzi
          · rw [Finset.mem_singleton.mp hzw, hIncId idx0] at hzi
            rcases Finset.mem_insert.mp hzi with rfl | heN
            · exact Or.inr (hOldIn idx0)
            · exact Or.inl (Finset.mem_singleton.mp heN)
        · rintro (rfl | hvi)
          · have hMem : eNew idx0 ∈ D.inc w0 := by rw [hIncId idx0]; simp
            exact ⟨D.inc_sub w0 hw0V hMem, w0, Finset.mem_inter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hw0V⟩, hMem⟩
          · exact ⟨D.inc_sub v₀ hv₀ hvi, v₀, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hv₀⟩, hvi⟩
      have hStepEq : D.stepCost W = q * J.modeVol (D.inc v₀) := by
        unfold HyperTensorNet.stepCost ModeTyping.modeVol
        rw [hSubModesW, Finset.prod_insert (hNewNot idx0), (hLen idx0).2]
      have hSubBndW : D.subBoundary W = insert (eNew idx0) ((D.inc v₀).erase (eOld idx0)) := by
        ext e
        rw [HyperTensorNet.mem_subBoundary, hSubModesW]
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | hvi, hout⟩
          · exact Or.inl rfl
          · right
            refine ⟨?_, hvi⟩
            rintro rfl
            rcases hout with hb | ⟨z, hz, hzi⟩
            · exact hOldNB idx0 hb
            · obtain ⟨hzV, hnzW⟩ := Finset.mem_sdiff.mp hz
              exact hOldPriv idx0 z hzV (fun h => hnzW (Finset.mem_insert.mpr (Or.inl h)))
                (fun h => hnzW (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))) hzi
        · rintro (rfl | ⟨hne, hvi⟩)
          · refine ⟨Or.inl rfl, ?_⟩
            rcases hNewAlive idx0 with hb | ⟨z, hzV, hzv, hzId, hzi⟩
            · exact Or.inl hb
            · refine Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨hzV, fun h => ?_⟩, hzi⟩
              rcases Finset.mem_insert.mp h with rfl | hz'
              · exact hzv rfl
              · exact hzId idx0 (Finset.mem_singleton.mp hz')
          · refine ⟨Or.inr hvi, ?_⟩
            by_cases hIsOld : ∃ i, e = eOld i
            · obtain ⟨i, rfl⟩ := hIsOld
              have hi0 : i ≠ idx0 := fun h => hne (congrArg eOld h)
              have hwi : idVerts i ∈ D.verts \ W := Finset.mem_sdiff.mpr
                ⟨(hIdV i).1, fun h => by
                  rcases Finset.mem_insert.mp h with h1 | h2
                  · exact (hIdV i).2 h1
                  · exact hi0 (hInjV (Finset.mem_singleton.mp h2))⟩
              exact Or.inr ⟨idVerts i, hwi, by rw [hIncId i]; exact Finset.mem_insert_self _ _⟩
            · have hNoOld : ∀ i, e ≠ eOld i := fun i h => hIsOld ⟨i, h⟩
              rcases hV₀Alive e hvi hNoOld with hb | ⟨z, hzV, hzv, hzId, hzi⟩
              · exact Or.inl hb
              · refine Or.inr ⟨z, Finset.mem_sdiff.mpr ⟨hzV, fun h => ?_⟩, hzi⟩
                rcases Finset.mem_insert.mp h with rfl | hz'
                · exact hzv rfl
                · exact hzId idx0 (Finset.mem_singleton.mp hz')
      let D₁ := D.contractSubset W
      let v₁ := D.freshVert
      have hv₁NotD : v₁ ∉ D.verts := D.freshVert_notMem
      have hD₁IncV₁ : D₁.inc v₁ = insert (eNew idx0) ((D.inc v₀).erase (eOld idx0)) := by
        rw [D.contractSubset_inc_fresh W, hSubBndW]
      have hD₁Modes : D₁.modes = D.modes \ {eOld idx0} := by
        ext e
        change e ∈ D.modes \ (D.subModes W \ D.subBoundary W) ↔ e ∈ D.modes \ {eOld idx0}
        rw [hSubModesW, hSubBndW]
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨heM, hnot⟩
          refine ⟨heM, ?_⟩
          rintro rfl
          exact hnot ⟨Or.inr (hOldIn idx0), fun h => by
            rcases h with h1 | ⟨h2, _⟩
            · exact hOldNeNew idx0 idx0 h1
            · exact h2 rfl⟩
        · rintro ⟨heM, hne⟩
          refine ⟨heM, fun ⟨hsub, hnb⟩ => hnb ?_⟩
          rcases hsub with rfl | hvi
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, hvi⟩
      have hVolEq : J.modeVol (D₁.inc v₁) = J.modeVol (D.inc v₀) := by
        rw [hD₁IncV₁]
        have hNotEr : eNew idx0 ∉ (D.inc v₀).erase (eOld idx0) :=
          fun h => hNewNot idx0 (Finset.mem_of_mem_erase h)
        unfold ModeTyping.modeVol
        rw [Finset.prod_insert hNotEr, (hLen idx0).2, ← (hLen idx0).1,
          Finset.mul_prod_erase (D.inc v₀) J.len (hOldIn idx0)]
      let idVerts' : Fin m → Nat := fun i => idVerts i.succ
      let eOld' : Fin m → M := fun i => eOld i.succ
      let eNew' : Fin m → M := fun i => eNew i.succ
      have hIdRem : ∀ i : Fin m, idVerts' i ∈ D.verts \ W := fun i =>
        Finset.mem_sdiff.mpr ⟨(hIdV i.succ).1, fun h => by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact (hIdV i.succ).2 h1
          · exact Fin.succ_ne_zero i (hInjV (Finset.mem_singleton.mp h2))⟩
      have hIdV' : ∀ i : Fin m, idVerts' i ∈ D₁.verts ∧ idVerts' i ≠ v₁ := fun i =>
        ⟨Finset.mem_insert_of_mem (hIdRem i), fun h => hv₁NotD (h ▸ (hIdV i.succ).1)⟩
      have hOldIn' : ∀ i : Fin m, eOld' i ∈ D₁.inc v₁ := fun i => by
        rw [hD₁IncV₁]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun h => Fin.succ_ne_zero i (hInjOld h), hOldIn i.succ⟩)
      have hNewNot' : ∀ i : Fin m, eNew' i ∉ D₁.inc v₁ := fun i h => by
        rw [hD₁IncV₁] at h
        rcases Finset.mem_insert.mp h with h1 | h2
        · exact Fin.succ_ne_zero i (hInjNew h1)
        · exact hNewNot i.succ (Finset.mem_of_mem_erase h2)
      have hIncId' : ∀ i : Fin m, D₁.inc (idVerts' i) = {eOld' i, eNew' i} := fun i => by
        rw [D.contractSubset_inc_rem W (hIdRem i), hIncId i.succ]
      have hOldPriv' : ∀ i : Fin m, ∀ z ∈ D₁.verts, z ≠ v₁ → z ≠ idVerts' i → eOld' i ∉ D₁.inc z := by
        intro i z hz hzv₁ hzi
        rcases Finset.mem_insert.mp hz with rfl | hzRem
        · exact absurd rfl hzv₁
        · rw [D.contractSubset_inc_rem W hzRem]
          obtain ⟨hzV, hnzW⟩ := Finset.mem_sdiff.mp hzRem
          exact hOldPriv i.succ z hzV (fun h => hnzW (Finset.mem_insert.mpr (Or.inl h))) hzi
      have hNewAlive' : ∀ i : Fin m, eNew' i ∈ D₁.boundary ∨
          ∃ z ∈ D₁.verts, z ≠ v₁ ∧ (∀ j, z ≠ idVerts' j) ∧ eNew' i ∈ D₁.inc z := by
        intro i
        rcases hNewAlive i.succ with hb | ⟨z, hzV, hzv₀, hzId, hzi⟩
        · exact Or.inl hb
        · have hzRem : z ∈ D.verts \ W := Finset.mem_sdiff.mpr ⟨hzV, fun h => by
            rcases Finset.mem_insert.mp h with rfl | h2
            · exact hzv₀ rfl
            · exact hzId idx0 (Finset.mem_singleton.mp h2)⟩
          exact Or.inr ⟨z, Finset.mem_insert_of_mem hzRem, fun h => hv₁NotD (h ▸ hzV),
            fun j => hzId j.succ, by rw [D.contractSubset_inc_rem W hzRem]; exact hzi⟩
      have hV₀Alive' : ∀ e ∈ D₁.inc v₁, (∀ i : Fin m, e ≠ eOld' i) →
          e ∈ D₁.boundary ∨ ∃ z ∈ D₁.verts, z ≠ v₁ ∧ (∀ j : Fin m, z ≠ idVerts' j) ∧ e ∈ D₁.inc z := by
        intro e he hNoOld'
        rw [hD₁IncV₁] at he
        rcases Finset.mem_insert.mp he with rfl | heEr
        · rcases hNewAlive idx0 with hb | ⟨z, hzV, hzv₀, hzId, hzi⟩
          · exact Or.inl hb
          · have hzRem : z ∈ D.verts \ W := Finset.mem_sdiff.mpr ⟨hzV, fun h => by
              rcases Finset.mem_insert.mp h with rfl | h2
              · exact hzv₀ rfl
              · exact hzId idx0 (Finset.mem_singleton.mp h2)⟩
            exact Or.inr ⟨z, Finset.mem_insert_of_mem hzRem, fun h => hv₁NotD (h ▸ hzV),
              fun j => hzId j.succ, by rw [D.contractSubset_inc_rem W hzRem]; exact hzi⟩
        · obtain ⟨hne0, hvi⟩ := Finset.mem_erase.mp heEr
          have hNoOld : ∀ i : Fin (m + 1), e ≠ eOld i := fun i =>
            Fin.cases hne0 hNoOld' i
          rcases hV₀Alive e hvi hNoOld with hb | ⟨z, hzV, hzv₀, hzId, hzi⟩
          · exact Or.inl hb
          · have hzRem : z ∈ D.verts \ W := Finset.mem_sdiff.mpr ⟨hzV, fun h => by
              rcases Finset.mem_insert.mp h with rfl | h2
              · exact hzv₀ rfl
              · exact hzId idx0 (Finset.mem_singleton.mp h2)⟩
            exact Or.inr ⟨z, Finset.mem_insert_of_mem hzRem, fun h => hv₁NotD (h ▸ hzV),
              fun j => hzId j.succ, by rw [D.contractSubset_inc_rem W hzRem]; exact hzi⟩
      obtain ⟨D', v', wrap₁, hCost₁, _, hv'In, hv'NotRem, hVerts', hIncRem', hIncV', hModes', hBnd'⟩ :=
        ih D₁ v₁ idVerts' eOld' eNew' (Finset.mem_insert_self _ _)
          (fun _ _ h => Fin.succ_injective _ (hInjV h)) hIdV'
          (fun _ _ h => Fin.succ_injective _ (hInjOld h))
          (fun _ _ h => Fin.succ_injective _ (hInjNew h))
          (fun i => hLen i.succ) hOldIn' hNewNot'
          (fun i j => hOldNeNew i.succ j.succ) (fun i => hOldNB i.succ)
          hIncId' hOldPriv' hNewAlive' hV₀Alive'
      have hImgSplit : ∀ {α : Type} [DecidableEq α] (f : Fin (m + 1) → α),
          (Finset.univ : Finset (Fin (m + 1))).image f =
            insert (f idx0) ((Finset.univ : Finset (Fin m)).image (fun i => f i.succ)) := by
        intro α _ f
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨i, rfl⟩
          refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨idx0, rfl⟩
          · exact ⟨j.succ, rfl⟩
      have hRemEq : D₁.verts \ insert v₁ (Finset.univ.image idVerts') =
          D.verts \ insert v₀ (Finset.univ.image idVerts) := by
        ext u
        change u ∈ (insert v₁ (D.verts \ W)) \ insert v₁ (Finset.univ.image idVerts') ↔
          u ∈ D.verts \ insert v₀ (Finset.univ.image idVerts)
        rw [hImgSplit idVerts]
        simp only [W, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨rfl | ⟨huV, hnv₀, hnw₀⟩, hnv₁, hnid'⟩
          · exact absurd rfl hnv₁
          · exact ⟨huV, hnv₀, hnw₀, hnid'⟩
        · rintro ⟨huV, hnv₀, hnw₀, hnid'⟩
          exact ⟨Or.inr ⟨huV, hnv₀, hnw₀⟩, fun h => hv₁NotD (h ▸ huV), hnid'⟩
      refine ⟨D', v', fun rest => .step W hSubW (Or.inl (by omega)) (wrap₁ rest), ?_,
        fun _ => hStepEq, hv'In, hRemEq ▸ hv'NotRem, ?_, ?_, ?_, ?_, hBnd'⟩
      · intro rest
        dsimp only [NetExec.cost]
        rw [hStepEq]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hSubCost := hCost₁ rest
        rw [hVolEq] at hSubCost
        have hIfLe : (if m = 0 then 0 else q * J.modeVol (D.inc v₀)) ≤ q * J.modeVol (D.inc v₀) := by
          split_ifs <;> omega
        exact max_le (le_max_left _ _)
          (le_trans hSubCost (max_le (le_trans hIfLe (le_max_left _ _)) (le_max_right _ _)))
      · rw [hVerts', hRemEq]
      · intro u hu
        have hu₁ : u ∈ D₁.verts \ insert v₁ (Finset.univ.image idVerts') := hRemEq.symm ▸ hu
        rw [hIncRem' u hu₁]
        have huRemW : u ∈ D.verts \ W := by
          rw [Finset.mem_sdiff] at hu ⊢
          rw [hImgSplit idVerts] at hu
          refine ⟨hu.1, fun h => hu.2 ?_⟩
          rcases Finset.mem_insert.mp h with rfl | h2
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h2)))
        exact D.contractSubset_inc_rem W huRemW
      · rw [hIncV', hD₁IncV₁, hImgSplit eOld, hImgSplit eNew]
        ext e
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_image, Finset.mem_univ, true_and, not_or]
        constructor
        · rintro (⟨rfl | ⟨hne0, hvi⟩, hnot'⟩ | ⟨j, rfl⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨hvi, hne0, hnot'⟩
          · exact Or.inr (Or.inr ⟨j, rfl⟩)
        · rintro (⟨hvi, hne0, hnot'⟩ | (rfl | ⟨j, rfl⟩))
          · exact Or.inl ⟨Or.inr ⟨hne0, hvi⟩, hnot'⟩
          · refine Or.inl ⟨Or.inl rfl, fun ⟨j, hj⟩ => hOldNeNew j.succ idx0 hj⟩
          · exact Or.inr ⟨j, rfl⟩
      · rw [hModes', hD₁Modes, hImgSplit eOld]
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, not_or]
        tauto

/-- Mode embedding from `M ⊕ Nat` into `BatchMode M sL sI sR ⊕ Nat` preserving auxiliary modes. -/
private def batchExtEmbed {M : Type} (sL sI sR : Nat) :
    (M ⊕ Nat) ↪ (BatchMode M sL sI sR ⊕ Nat) where
  toFun
    | .inl e => .inl (.base e)
    | .inr k => .inr k
  inj' := by
    rintro (e₁ | k₁) (e₂ | k₂) h <;> cases h <;> rfl

/-- All batch-added modes across the three sockets of `batchBilinearMap`. -/
private def batchAllAddedModes (M : Type) [DecidableEq M] (sL sI sR : Nat) :
    Finset (BatchMode M sL sI sR) :=
  batchLeftModes M sL sI sR ∪ batchRightModes M sL sI sR ∪ batchOutModes M sL sI sR

/-- Shorthand for an embedded left-to-out batch mode `.leftOut a side`. -/
private abbrev bLMode {M : Type} {sL sI sR : Nat} (a : Fin sL) (side : Fin 2) :
    BatchMode M sL sI sR ⊕ Nat :=
  Sum.inl (BatchMode.leftOut a side)

/-- Shorthand for an embedded inner-contraction batch mode `.inner b side`. -/
private abbrev bIMode {M : Type} {sL sI sR : Nat} (b : Fin sI) (side : Fin 2) :
    BatchMode M sL sI sR ⊕ Nat :=
  Sum.inl (BatchMode.inner b side)

/-- Shorthand for an embedded right-to-out batch mode `.rightOut c side`. -/
private abbrev bRMode {M : Type} {sL sI sR : Nat} (c : Fin sR) (side : Fin 2) :
    BatchMode M sL sI sR ⊕ Nat :=
  Sum.inl (BatchMode.rightOut c side)

/-- Product of `0`/`1` indicators over a finite set equals `1` iff the predicate holds everywhere. -/
theorem prod_ite_one_zero {R α : Type} [CommRing R] (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    (∏ i ∈ s, if P i then (1 : R) else 0) = if ∀ i ∈ s, P i then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_eq_one fun i hi => by simp only [h i hi, ↓reduceIte]
  · push Not at h
    obtain ⟨i, hi, hni⟩ := h
    exact Finset.prod_eq_zero hi (by simp only [hni, ↓reduceIte])

/-- Core network of `batchBilinearRealization` (`Fig. (33)` & `Fig. (34)` of AKK '19):
adjoins `sL + sI + sR` degree-2 identity vertices `I_q` to `R_A.core`. -/
private def batchBilinearCore {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {A : SocketedMultilinearMap R J 2} (R_A : A.Realization)
    (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) :
    HyperTensorNet R ((batchModeTyping J q hq sL sI sR).extendNat R_A.auxLen R_A.auxLen_pos) :=
  let ι := batchExtEmbed (M := M) sL sI sR
  let base := R_A.core.freshVert
  let vL : Finset Nat := (Finset.univ : Finset (Fin sL)).image fun a => base + a.1
  let vI : Finset Nat := (Finset.univ : Finset (Fin sI)).image fun b => base + sL + b.1
  let vR : Finset Nat := (Finset.univ : Finset (Fin sR)).image fun c => base + sL + sI + c.1
  let verts' : Finset Nat := R_A.core.verts ∪ vL ∪ vI ∪ vR
  let modes' : Finset (BatchMode M sL sI sR ⊕ Nat) :=
    R_A.core.modes.map ι ∪ embedModes (batchAllAddedModes M sL sI sR)
  let bnd' : Finset (BatchMode M sL sI sR ⊕ Nat) :=
    embedModes (batchBilinearMap A q hq sL sI sR).allModes
  let inc' : Nat → Finset (BatchMode M sL sI sR ⊕ Nat) := fun u =>
    if u ∈ R_A.core.verts then (R_A.core.inc u).map ι
    else if hL : base ≤ u ∧ u - base < sL then
      {bLMode ⟨u - base, hL.2⟩ 0, bLMode ⟨u - base, hL.2⟩ 1}
    else if hI : base + sL ≤ u ∧ u - (base + sL) < sI then
      {bIMode ⟨u - (base + sL), hI.2⟩ 0, bIMode ⟨u - (base + sL), hI.2⟩ 1}
    else if hR : base + sL + sI ≤ u ∧ u - (base + sL + sI) < sR then
      {bRMode ⟨u - (base + sL + sI), hR.2⟩ 0, bRMode ⟨u - (base + sL + sI), hR.2⟩ 1}
    else ∅
  have hBndSub : bnd' ⊆ modes' := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hx
    rcases Finset.mem_union.mp hm with hmIn | hmOut
    · obtain ⟨s, _, hms⟩ := Finset.mem_biUnion.mp hmIn
      fin_cases s
      · dsimp only [batchBilinearMap] at hms
        simp only [Fin.isValue, Fin.val_zero, ↓reduceIte] at hms
        rcases Finset.mem_union.mp hms with hA | hB
        · obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hA
          have heCore : Sum.inl e ∈ R_A.core.modes :=
            R_A.core.boundary_sub (R_A.core_boundary ▸ (mem_embedModes _ _).mpr (A.inSocket_sub_allModes 0 he))
          exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨.inl e, heCore, rfl⟩)
        · exact Finset.mem_union_right _ ((mem_embedModes _ _).mpr
            (Finset.mem_union_left _ (Finset.mem_union_left _ hB)))
      · dsimp only [batchBilinearMap] at hms
        simp only [Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte] at hms
        rcases Finset.mem_union.mp hms with hA | hB
        · obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hA
          have heCore : Sum.inl e ∈ R_A.core.modes :=
            R_A.core.boundary_sub (R_A.core_boundary ▸ (mem_embedModes _ _).mpr (A.inSocket_sub_allModes 1 he))
          exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨.inl e, heCore, rfl⟩)
        · exact Finset.mem_union_right _ ((mem_embedModes _ _).mpr
            (Finset.mem_union_left _ (Finset.mem_union_right _ hB)))
    · dsimp only [batchBilinearMap] at hmOut
      rcases Finset.mem_union.mp hmOut with hA | hB
      · obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hA
        have heCore : Sum.inl e ∈ R_A.core.modes :=
          R_A.core.boundary_sub (R_A.core_boundary ▸ (mem_embedModes _ _).mpr (Finset.mem_union_right _ he))
        exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨.inl e, heCore, rfl⟩)
      · exact Finset.mem_union_right _ ((mem_embedModes _ _).mpr (Finset.mem_union_right _ hB))
  have hIncSub : ∀ u ∈ verts', inc' u ⊆ modes' := by
    intro u _ x hx
    dsimp only [inc'] at hx
    by_cases huC : u ∈ R_A.core.verts
    · simp only [huC, ↓reduceIte] at hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e, R_A.core.inc_sub u huC he, rfl⟩)
    · simp only [huC, ↓reduceIte] at hx
      split_ifs at hx with hL hI hR
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_union_right _ ((mem_embedModes _ _).mpr
            (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_union_right _ ((mem_embedModes _ _).mpr
            (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_union_right _ ((mem_embedModes _ _).mpr
            (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_union_right _ ((mem_embedModes _ _).mpr
            (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_union_right _ ((mem_embedModes _ _).mpr
            (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))))
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_union_right _ ((mem_embedModes _ _).mpr
            (Finset.mem_union_right _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
      · exact False.elim (Finset.notMem_empty x hx)
  have hIncOut : ∀ u, u ∉ verts' → inc' u = ∅ := by
    intro u hnu
    have hnuC : u ∉ R_A.core.verts := fun h =>
      hnu (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have hnuL : ¬(base ≤ u ∧ u - base < sL) := fun h =>
      hnu (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨u - base, h.2⟩, Finset.mem_univ _, by dsimp; omega⟩))))
    have hnuI : ¬(base + sL ≤ u ∧ u - (base + sL) < sI) := fun h =>
      hnu (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨u - (base + sL), h.2⟩, Finset.mem_univ _, by dsimp; omega⟩)))
    have hnuR : ¬(base + sL + sI ≤ u ∧ u - (base + sL + sI) < sR) := fun h =>
      hnu (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨⟨u - (base + sL + sI), h.2⟩, Finset.mem_univ _, by dsimp; omega⟩))
    dsimp only [inc']
    simp only [hnuC, hnuL, hnuI, hnuR, ↓reduceIte, ↓reduceDIte]
  have hIncL : ∀ a : Fin sL, inc' (base + a.1) = {bLMode a 0, bLMode a 1} := fun a => by
    have hnc : base + a.1 ∉ R_A.core.verts := fun h => by have := R_A.core.lt_freshVert h; omega
    have hL : base ≤ base + a.1 ∧ base + a.1 - base < sL := ⟨by omega, by omega⟩
    have hEq : (⟨base + a.1 - base, hL.2⟩ : Fin sL) = a := Fin.ext (by dsimp; omega)
    dsimp only [inc']; simp only [hnc, hL, and_self, ↓reduceIte, ↓reduceDIte, hEq]
  have hIncI : ∀ b : Fin sI, inc' (base + sL + b.1) = {bIMode b 0, bIMode b 1} := fun b => by
    have hnc : base + sL + b.1 ∉ R_A.core.verts := fun h => by have := R_A.core.lt_freshVert h; omega
    have hnL : ¬(base ≤ base + sL + b.1 ∧ base + sL + b.1 - base < sL) := by omega
    have hI : base + sL ≤ base + sL + b.1 ∧ base + sL + b.1 - (base + sL) < sI := ⟨by omega, by omega⟩
    have hEq : (⟨base + sL + b.1 - (base + sL), hI.2⟩ : Fin sI) = b := Fin.ext (by dsimp; omega)
    dsimp only [inc']; simp only [hnc, hnL, hI, and_self, ↓reduceIte, ↓reduceDIte, hEq]
  have hIncR : ∀ c : Fin sR, inc' (base + sL + sI + c.1) = {bRMode c 0, bRMode c 1} := fun c => by
    have hnc : base + sL + sI + c.1 ∉ R_A.core.verts := fun h => by have := R_A.core.lt_freshVert h; omega
    have hnL : ¬(base ≤ base + sL + sI + c.1 ∧ base + sL + sI + c.1 - base < sL) := by omega
    have hnI : ¬(base + sL ≤ base + sL + sI + c.1 ∧ base + sL + sI + c.1 - (base + sL) < sI) := by omega
    have hR : base + sL + sI ≤ base + sL + sI + c.1 ∧ base + sL + sI + c.1 - (base + sL + sI) < sR :=
      ⟨by omega, by omega⟩
    have hEq : (⟨base + sL + sI + c.1 - (base + sL + sI), hR.2⟩ : Fin sR) = c := Fin.ext (by dsimp; omega)
    dsimp only [inc']; simp only [hnc, hnL, hnI, hR, and_self, ↓reduceIte, ↓reduceDIte, hEq]
  have hNondeg : ∀ x ∈ modes', ∃ u ∈ verts', x ∈ inc' u := by
    intro x hx
    rcases Finset.mem_union.mp hx with hC | hB
    · obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hC
      obtain ⟨u, huC, hue⟩ := R_A.core.nondegenerate e he
      refine ⟨u, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ huC)), ?_⟩
      dsimp only [inc']; simp only [huC, ↓reduceIte]
      exact Finset.mem_map.mpr ⟨e, hue, rfl⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hB
      unfold batchAllAddedModes batchLeftModes batchRightModes batchOutModes at hm
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hm
      rcases hm with ((⟨a, rfl⟩ | ⟨b, rfl⟩) | (⟨b, rfl⟩ | ⟨c, rfl⟩)) | (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · exact ⟨base + a.1, Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))),
          by rw [hIncL a]; exact Finset.mem_insert_self _ _⟩
      · exact ⟨base + sL + b.1, Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))),
          by rw [hIncI b]; exact Finset.mem_insert_self _ _⟩
      · exact ⟨base + sL + b.1, Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))),
          by rw [hIncI b]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      · exact ⟨base + sL + sI + c.1,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)),
          by rw [hIncR c]; exact Finset.mem_insert_self _ _⟩
      · exact ⟨base + a.1, Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))),
          by rw [hIncL a]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      · exact ⟨base + sL + sI + c.1,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)),
          by rw [hIncR c]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  { verts := verts'
    modes := modes'
    boundary := bnd'
    inc := inc'
    boundary_sub := hBndSub
    inc_sub := hIncSub
    inc_outside := hIncOut
    nondegenerate := hNondeg
    tensor := fun u p =>
      if hu : u ∈ R_A.core.verts then
        R_A.core.tensor u fun ⟨e, he⟩ =>
          let hMem : ι e ∈ inc' u := by
            dsimp only [inc']; simp only [hu, ↓reduceIte]
            exact Finset.mem_map.mpr ⟨e, he, rfl⟩
          ⟨(p ⟨ι e, hMem⟩).1, by
            have hlt := (p ⟨ι e, hMem⟩).2
            cases e <;> exact hlt⟩
      else if hL : base ≤ u ∧ u - base < sL then
        let a : Fin sL := ⟨u - base, hL.2⟩
        have h0 : bLMode (M := M) (sI := sI) (sR := sR) a 0 ∈ inc' u := by
          dsimp only [inc']; simp only [hu, hL, ↓reduceIte, ↓reduceDIte]; exact Finset.mem_insert_self _ _
        have h1 : bLMode (M := M) (sI := sI) (sR := sR) a 1 ∈ inc' u := by
          dsimp only [inc']; simp only [hu, hL, ↓reduceIte, ↓reduceDIte]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        if (p ⟨_, h0⟩).1 = (p ⟨_, h1⟩).1 then 1 else 0
      else if hI : base + sL ≤ u ∧ u - (base + sL) < sI then
        let b : Fin sI := ⟨u - (base + sL), hI.2⟩
        have h0 : bIMode (M := M) (sL := sL) (sR := sR) b 0 ∈ inc' u := by
          dsimp only [inc']; simp only [hu, hL, hI, ↓reduceIte, ↓reduceDIte]; exact Finset.mem_insert_self _ _
        have h1 : bIMode (M := M) (sL := sL) (sR := sR) b 1 ∈ inc' u := by
          dsimp only [inc']; simp only [hu, hL, hI, ↓reduceIte, ↓reduceDIte]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        if (p ⟨_, h0⟩).1 = (p ⟨_, h1⟩).1 then 1 else 0
      else if hR : base + sL + sI ≤ u ∧ u - (base + sL + sI) < sR then
        let c : Fin sR := ⟨u - (base + sL + sI), hR.2⟩
        have h0 : bRMode (M := M) (sL := sL) (sI := sI) c 0 ∈ inc' u := by
          dsimp only [inc']; simp only [hu, hL, hI, hR, ↓reduceIte, ↓reduceDIte]; exact Finset.mem_insert_self _ _
        have h1 : bRMode (M := M) (sL := sL) (sI := sI) c 1 ∈ inc' u := by
          dsimp only [inc']; simp only [hu, hL, hI, hR, ↓reduceIte, ↓reduceDIte]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        if (p ⟨_, h0⟩).1 = (p ⟨_, h1⟩).1 then 1 else 0
      else 0 }

/-- Tensor lookup of `batchBilinearCore` on an original core vertex `u ∈ R_A.core.verts`. -/
private theorem batchBilinearCore_tensor_core {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {A : SocketedMultilinearMap R J 2} (R_A : A.Realization)
    (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) {u : Nat} (hu : u ∈ R_A.core.verts)
    (p : ModePos ((batchModeTyping J q hq sL sI sR).extendNat R_A.auxLen R_A.auxLen_pos)
      ((batchBilinearCore R_A q hq sL sI sR).inc u)) :
    (batchBilinearCore R_A q hq sL sI sR).tensor u p =
      R_A.core.tensor u fun ⟨e, he⟩ =>
        let hMem : batchExtEmbed sL sI sR e ∈ (batchBilinearCore R_A q hq sL sI sR).inc u := by
          dsimp only [batchBilinearCore]; simp only [hu, ↓reduceIte]
          exact Finset.mem_map.mpr ⟨e, he, rfl⟩
        ⟨(p ⟨batchExtEmbed sL sI sR e, hMem⟩).1, by
          have hlt := (p ⟨batchExtEmbed sL sI sR e, hMem⟩).2; cases e <;> exact hlt⟩ := by
  dsimp only [batchBilinearCore]
  simp only [hu, ↓reduceDIte]

/-- Tensor lookup of `batchBilinearCore` on a left-to-out identity vertex `base + a`. -/
private theorem batchBilinearCore_tensor_vL {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {A : SocketedMultilinearMap R J 2} (R_A : A.Realization)
    (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) (a : Fin sL)
    (p : ModePos ((batchModeTyping J q hq sL sI sR).extendNat R_A.auxLen R_A.auxLen_pos)
      ((batchBilinearCore R_A q hq sL sI sR).inc (R_A.core.freshVert + a.1)))
    (h0 : bLMode (M := M) (sI := sI) (sR := sR) a 0 ∈
      (batchBilinearCore R_A q hq sL sI sR).inc (R_A.core.freshVert + a.1))
    (h1 : bLMode (M := M) (sI := sI) (sR := sR) a 1 ∈
      (batchBilinearCore R_A q hq sL sI sR).inc (R_A.core.freshVert + a.1)) :
    (batchBilinearCore R_A q hq sL sI sR).tensor (R_A.core.freshVert + a.1) p =
      if (p ⟨bLMode a 0, h0⟩).1 = (p ⟨bLMode a 1, h1⟩).1 then 1 else 0 := by
  have hnc : R_A.core.freshVert + a.1 ∉ R_A.core.verts := fun h => by
    have := R_A.core.lt_freshVert h; omega
  have hL : R_A.core.freshVert ≤ R_A.core.freshVert + a.1 ∧
      R_A.core.freshVert + a.1 - R_A.core.freshVert < sL := ⟨by omega, by omega⟩
  have hIdx : (⟨R_A.core.freshVert + a.1 - R_A.core.freshVert, hL.2⟩ : Fin sL) = a :=
    Fin.ext (by dsimp; omega)
  change (if hu : R_A.core.freshVert + a.1 ∈ R_A.core.verts then _
    else if hL' : R_A.core.freshVert ≤ R_A.core.freshVert + a.1 ∧
      R_A.core.freshVert + a.1 - R_A.core.freshVert < sL then _ else _) = _
  simp only [hnc, hL, and_self, ↓reduceDIte]
  exact if_congr (Iff.of_eq (congrArg₂ (· = ·)
    (congrArg (fun z => (p z).1) (Subtype.ext (congrArg (fun x => bLMode x 0) hIdx)))
    (congrArg (fun z => (p z).1) (Subtype.ext (congrArg (fun x => bLMode x 1) hIdx))))) rfl rfl

/-- Tensor lookup of `batchBilinearCore` on an inner-contraction identity vertex `base + sL + b`. -/
private theorem batchBilinearCore_tensor_vI {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {A : SocketedMultilinearMap R J 2} (R_A : A.Realization)
    (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) (b : Fin sI)
    (p : ModePos ((batchModeTyping J q hq sL sI sR).extendNat R_A.auxLen R_A.auxLen_pos)
      ((batchBilinearCore R_A q hq sL sI sR).inc (R_A.core.freshVert + sL + b.1)))
    (h0 : bIMode (M := M) (sL := sL) (sR := sR) b 0 ∈
      (batchBilinearCore R_A q hq sL sI sR).inc (R_A.core.freshVert + sL + b.1))
    (h1 : bIMode (M := M) (sL := sL) (sR := sR) b 1 ∈
      (batchBilinearCore R_A q hq sL sI sR).inc (R_A.core.freshVert + sL + b.1)) :
    (batchBilinearCore R_A q hq sL sI sR).tensor (R_A.core.freshVert + sL + b.1) p =
      if (p ⟨bIMode b 0, h0⟩).1 = (p ⟨bIMode b 1, h1⟩).1 then 1 else 0 := by
  have hnc : R_A.core.freshVert + sL + b.1 ∉ R_A.core.verts := fun h => by
    have := R_A.core.lt_freshVert h; omega
  have hnL : ¬(R_A.core.freshVert ≤ R_A.core.freshVert + sL + b.1 ∧
      R_A.core.freshVert + sL + b.1 - R_A.core.freshVert < sL) := by omega
  have hI : R_A.core.freshVert + sL ≤ R_A.core.freshVert + sL + b.1 ∧
      R_A.core.freshVert + sL + b.1 - (R_A.core.freshVert + sL) < sI := ⟨by omega, by omega⟩
  have hIdx : (⟨R_A.core.freshVert + sL + b.1 - (R_A.core.freshVert + sL), hI.2⟩ : Fin sI) = b :=
    Fin.ext (by dsimp; omega)
  change (if hu : R_A.core.freshVert + sL + b.1 ∈ R_A.core.verts then _
    else if hL' : R_A.core.freshVert ≤ R_A.core.freshVert + sL + b.1 ∧
      R_A.core.freshVert + sL + b.1 - R_A.core.freshVert < sL then _
    else if hI' : R_A.core.freshVert + sL ≤ R_A.core.freshVert + sL + b.1 ∧
      R_A.core.freshVert + sL + b.1 - (R_A.core.freshVert + sL) < sI then _ else _) = _
  simp only [hnc, hnL, hI, and_self, ↓reduceDIte]
  exact if_congr (Iff.of_eq (congrArg₂ (· = ·)
    (congrArg (fun z => (p z).1) (Subtype.ext (congrArg (fun x => bIMode x 0) hIdx)))
    (congrArg (fun z => (p z).1) (Subtype.ext (congrArg (fun x => bIMode x 1) hIdx))))) rfl rfl

/-- Tensor lookup of `batchBilinearCore` on a right-to-out identity vertex `base + sL + sI + c`. -/
private theorem batchBilinearCore_tensor_vR {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {A : SocketedMultilinearMap R J 2} (R_A : A.Realization)
    (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) (c : Fin sR)
    (p : ModePos ((batchModeTyping J q hq sL sI sR).extendNat R_A.auxLen R_A.auxLen_pos)
      ((batchBilinearCore R_A q hq sL sI sR).inc (R_A.core.freshVert + sL + sI + c.1)))
    (h0 : bRMode (M := M) (sL := sL) (sI := sI) c 0 ∈
      (batchBilinearCore R_A q hq sL sI sR).inc (R_A.core.freshVert + sL + sI + c.1))
    (h1 : bRMode (M := M) (sL := sL) (sI := sI) c 1 ∈
      (batchBilinearCore R_A q hq sL sI sR).inc (R_A.core.freshVert + sL + sI + c.1)) :
    (batchBilinearCore R_A q hq sL sI sR).tensor (R_A.core.freshVert + sL + sI + c.1) p =
      if (p ⟨bRMode c 0, h0⟩).1 = (p ⟨bRMode c 1, h1⟩).1 then 1 else 0 := by
  have hnc : R_A.core.freshVert + sL + sI + c.1 ∉ R_A.core.verts := fun h => by
    have := R_A.core.lt_freshVert h; omega
  have hnL : ¬(R_A.core.freshVert ≤ R_A.core.freshVert + sL + sI + c.1 ∧
      R_A.core.freshVert + sL + sI + c.1 - R_A.core.freshVert < sL) := by omega
  have hnI : ¬(R_A.core.freshVert + sL ≤ R_A.core.freshVert + sL + sI + c.1 ∧
      R_A.core.freshVert + sL + sI + c.1 - (R_A.core.freshVert + sL) < sI) := by omega
  have hR : R_A.core.freshVert + sL + sI ≤ R_A.core.freshVert + sL + sI + c.1 ∧
      R_A.core.freshVert + sL + sI + c.1 - (R_A.core.freshVert + sL + sI) < sR := ⟨by omega, by omega⟩
  have hIdx : (⟨R_A.core.freshVert + sL + sI + c.1 - (R_A.core.freshVert + sL + sI), hR.2⟩ : Fin sR) = c :=
    Fin.ext (by dsimp; omega)
  change (if hu : R_A.core.freshVert + sL + sI + c.1 ∈ R_A.core.verts then _
    else if hL' : R_A.core.freshVert ≤ R_A.core.freshVert + sL + sI + c.1 ∧
      R_A.core.freshVert + sL + sI + c.1 - R_A.core.freshVert < sL then _
    else if hI' : R_A.core.freshVert + sL ≤ R_A.core.freshVert + sL + sI + c.1 ∧
      R_A.core.freshVert + sL + sI + c.1 - (R_A.core.freshVert + sL) < sI then _
    else if hR' : R_A.core.freshVert + sL + sI ≤ R_A.core.freshVert + sL + sI + c.1 ∧
      R_A.core.freshVert + sL + sI + c.1 - (R_A.core.freshVert + sL + sI) < sR then _ else _) = _
  simp only [hnc, hnL, hnI, hR, and_self, ↓reduceDIte]
  exact if_congr (Iff.of_eq (congrArg₂ (· = ·)
    (congrArg (fun z => (p z).1) (Subtype.ext (congrArg (fun x => bRMode x 0) hIdx)))
    (congrArg (fun z => (p z).1) (Subtype.ext (congrArg (fun x => bRMode x 1) hIdx))))) rfl rfl

/-- Incidence lookup of `batchBilinearCore` on a left-to-out identity vertex `base + a`. -/
private theorem batchBilinearCore_inc_vL {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {A : SocketedMultilinearMap R J 2} (R_A : A.Realization)
    (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) (a : Fin sL) :
    (batchBilinearCore R_A q hq sL sI sR).inc (R_A.core.freshVert + a.1) =
      {bLMode a 0, bLMode a 1} := by
  have hnc : R_A.core.freshVert + a.1 ∉ R_A.core.verts := fun h => by
    have := R_A.core.lt_freshVert h; omega
  have hL : R_A.core.freshVert ≤ R_A.core.freshVert + a.1 ∧
      R_A.core.freshVert + a.1 - R_A.core.freshVert < sL := ⟨by omega, by omega⟩
  have hIdx : (⟨R_A.core.freshVert + a.1 - R_A.core.freshVert, hL.2⟩ : Fin sL) = a :=
    Fin.ext (by dsimp; omega)
  dsimp only [batchBilinearCore]; simp only [hnc, hL, and_self, ↓reduceIte, ↓reduceDIte, hIdx]

/-- Incidence lookup of `batchBilinearCore` on an inner-contraction identity vertex `base + sL + b`. -/
private theorem batchBilinearCore_inc_vI {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {A : SocketedMultilinearMap R J 2} (R_A : A.Realization)
    (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) (b : Fin sI) :
    (batchBilinearCore R_A q hq sL sI sR).inc (R_A.core.freshVert + sL + b.1) =
      {bIMode b 0, bIMode b 1} := by
  have hnc : R_A.core.freshVert + sL + b.1 ∉ R_A.core.verts := fun h => by
    have := R_A.core.lt_freshVert h; omega
  have hnL : ¬(R_A.core.freshVert ≤ R_A.core.freshVert + sL + b.1 ∧
      R_A.core.freshVert + sL + b.1 - R_A.core.freshVert < sL) := by omega
  have hI : R_A.core.freshVert + sL ≤ R_A.core.freshVert + sL + b.1 ∧
      R_A.core.freshVert + sL + b.1 - (R_A.core.freshVert + sL) < sI := ⟨by omega, by omega⟩
  have hIdx : (⟨R_A.core.freshVert + sL + b.1 - (R_A.core.freshVert + sL), hI.2⟩ : Fin sI) = b :=
    Fin.ext (by dsimp; omega)
  dsimp only [batchBilinearCore]; simp only [hnc, hnL, hI, and_self, ↓reduceIte, ↓reduceDIte, hIdx]

/-- Incidence lookup of `batchBilinearCore` on a right-to-out identity vertex `base + sL + sI + c`. -/
private theorem batchBilinearCore_inc_vR {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {A : SocketedMultilinearMap R J 2} (R_A : A.Realization)
    (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) (c : Fin sR) :
    (batchBilinearCore R_A q hq sL sI sR).inc (R_A.core.freshVert + sL + sI + c.1) =
      {bRMode c 0, bRMode c 1} := by
  have hnc : R_A.core.freshVert + sL + sI + c.1 ∉ R_A.core.verts := fun h => by
    have := R_A.core.lt_freshVert h; omega
  have hnL : ¬(R_A.core.freshVert ≤ R_A.core.freshVert + sL + sI + c.1 ∧
      R_A.core.freshVert + sL + sI + c.1 - R_A.core.freshVert < sL) := by omega
  have hnI : ¬(R_A.core.freshVert + sL ≤ R_A.core.freshVert + sL + sI + c.1 ∧
      R_A.core.freshVert + sL + sI + c.1 - (R_A.core.freshVert + sL) < sI) := by omega
  have hR : R_A.core.freshVert + sL + sI ≤ R_A.core.freshVert + sL + sI + c.1 ∧
      R_A.core.freshVert + sL + sI + c.1 - (R_A.core.freshVert + sL + sI) < sR := ⟨by omega, by omega⟩
  have hIdx : (⟨R_A.core.freshVert + sL + sI + c.1 - (R_A.core.freshVert + sL + sI), hR.2⟩ : Fin sR) = c :=
    Fin.ext (by dsimp; omega)
  dsimp only [batchBilinearCore]; simp only [hnc, hnL, hnI, hR, and_self, ↓reduceIte, ↓reduceDIte, hIdx]

/-- Boundary equivalence for `batchBilinearCore`: an embedded `R_A.core` mode lies on the
boundary of `batchBilinearCore` iff it lies on `R_A.core.boundary`. -/
private theorem batchBilinearCore_mem_boundary_iff {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {A : SocketedMultilinearMap R J 2} (R_A : A.Realization)
    (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) (e : M ⊕ Nat) :
    batchExtEmbed sL sI sR e ∈ (batchBilinearCore R_A q hq sL sI sR).boundary ↔
      e ∈ R_A.core.boundary := by
  rw [R_A.core_boundary]
  cases e with
  | inr k =>
      change Sum.inr k ∈ embedModes (batchBilinearMap A q hq sL sI sR).allModes ↔
        Sum.inr k ∈ embedModes A.allModes
      simp only [embedModes, Finset.mem_map]
      constructor
      · rintro ⟨_, _, h⟩; cases h
      · rintro ⟨_, _, h⟩; cases h
  | inl m =>
      change Sum.inl (BatchMode.base m) ∈ embedModes (batchBilinearMap A q hq sL sI sR).allModes ↔
        Sum.inl m ∈ embedModes A.allModes
      simp only [mem_embedModes]
      constructor
      · intro hm
        rcases Finset.mem_union.mp hm with hmIn | hmOut
        · obtain ⟨s, _, hms⟩ := Finset.mem_biUnion.mp hmIn
          fin_cases s
          · dsimp only [batchBilinearMap] at hms
            simp only [Fin.isValue, Fin.val_zero, ↓reduceIte] at hms
            rcases Finset.mem_union.mp hms with hA | hB
            · exact A.inSocket_sub_allModes 0 ((Finset.mem_map' (batchBaseEmbed M sL sI sR)).mp hA)
            · simp [batchLeftModes] at hB
          · dsimp only [batchBilinearMap] at hms
            simp only [Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte] at hms
            rcases Finset.mem_union.mp hms with hA | hB
            · exact A.inSocket_sub_allModes 1 ((Finset.mem_map' (batchBaseEmbed M sL sI sR)).mp hA)
            · simp [batchRightModes] at hB
        · dsimp only [batchBilinearMap] at hmOut
          rcases Finset.mem_union.mp hmOut with hA | hB
          · exact Finset.mem_union_right _ ((Finset.mem_map' (batchBaseEmbed M sL sI sR)).mp hA)
          · simp [batchOutModes] at hB
      · intro hm
        rcases Finset.mem_union.mp hm with hmIn | hmOut
        · obtain ⟨s, _, hms⟩ := Finset.mem_biUnion.mp hmIn
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, ?_⟩)
          fin_cases s
          · dsimp only [batchBilinearMap]; simp only [Fin.isValue, Fin.val_zero, ↓reduceIte]
            exact Finset.mem_union_left _ ((Finset.mem_map' (batchBaseEmbed M sL sI sR)).mpr hms)
          · dsimp only [batchBilinearMap]; simp only [Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte]
            exact Finset.mem_union_left _ ((Finset.mem_map' (batchBaseEmbed M sL sI sR)).mpr hms)
        · refine Finset.mem_union_right _ ?_
          dsimp only [batchBilinearMap]
          exact Finset.mem_union_left _ ((Finset.mem_map' (batchBaseEmbed M sL sI sR)).mpr hmOut)

/-- Internal modes of `batchBilinearCore` coincide with the embedded internal modes of `R_A.core`. -/
private theorem batchBilinearCore_intModes {R M : Type} [CommRing R] [DecidableEq M]
    {J : ModeTyping M} {A : SocketedMultilinearMap R J 2} (R_A : A.Realization)
    (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) :
    (batchBilinearCore R_A q hq sL sI sR).modes \ (batchBilinearCore R_A q hq sL sI sR).boundary =
      (R_A.core.modes \ R_A.core.boundary).map (batchExtEmbed sL sI sR) := by
  have hAddedSubBnd : embedModes (batchAllAddedModes M sL sI sR) ⊆
      (batchBilinearCore R_A q hq sL sI sR).boundary := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hx
    change Sum.inl m ∈ embedModes (batchBilinearMap A q hq sL sI sR).allModes
    rw [mem_embedModes]
    unfold batchAllAddedModes at hm
    rcases Finset.mem_union.mp hm with hLR | hOut
    · rcases Finset.mem_union.mp hLR with hL | hR
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _,
          Finset.mem_union_right _ hL⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _,
          Finset.mem_union_right _ hR⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hOut)
  ext x
  have hM : (batchBilinearCore R_A q hq sL sI sR).modes =
      R_A.core.modes.map (batchExtEmbed sL sI sR) ∪ embedModes (batchAllAddedModes M sL sI sR) := rfl
  rw [hM]
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro ⟨⟨e, he, rfl⟩ | hAdd, hnb⟩
    · exact ⟨e, ⟨he, fun hb => hnb ((batchBilinearCore_mem_boundary_iff R_A q hq sL sI sR e).mpr hb)⟩, rfl⟩
    · exact False.elim (hnb (hAddedSubBnd hAdd))
  · rintro ⟨e, ⟨heM, heNB⟩, rfl⟩
    exact ⟨Or.inl ⟨e, heM, rfl⟩, fun hb => heNB ((batchBilinearCore_mem_boundary_iff R_A q hq sL sI sR e).mp hb)⟩

/-- Evaluation theorem for `batchBilinearCore`: agrees with `(batchBilinearMap A q hq sL sI sR).coeff`. -/
private theorem batchBilinearCore_eval {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {A : SocketedMultilinearMap R J 2} (R_A : A.Realization)
    (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat)
    (j : ModePos (batchModeTyping J q hq sL sI sR) (batchBilinearMap A q hq sL sI sR).allModes) :
    (batchBilinearCore R_A q hq sL sI sR).evalTensor
      ((equivPosOfEq (rfl : (batchBilinearCore R_A q hq sL sI sR).boundary =
        embedModes (batchBilinearMap A q hq sL sI sR).allModes)).symm
      ((embedModePos (batchModeTyping J q hq sL sI sR) R_A.auxLen R_A.auxLen_pos).symm j)) =
      (batchBilinearMap A q hq sL sI sR).coeff j := by
  let J' := batchModeTyping J q hq sL sI sR
  let J_ext := J.extendNat R_A.auxLen R_A.auxLen_pos
  let J_ext' := J'.extendNat R_A.auxLen R_A.auxLen_pos
  let ι := batchExtEmbed (M := M) sL sI sR
  let base := R_A.core.freshVert
  let vL : Finset Nat := (Finset.univ : Finset (Fin sL)).image fun a => base + a.1
  let vI : Finset Nat := (Finset.univ : Finset (Fin sI)).image fun b => base + sL + b.1
  let vR : Finset Nat := (Finset.univ : Finset (Fin sR)).image fun c => base + sL + sI + c.1
  let core' := batchBilinearCore R_A q hq sL sI sR
  have hBndEq : core'.boundary = embedModes (batchBilinearMap A q hq sL sI sR).allModes := rfl
  have hBndIff : ∀ e, ι e ∈ core'.boundary ↔ e ∈ R_A.core.boundary :=
    batchBilinearCore_mem_boundary_iff R_A q hq sL sI sR
  have hIntEq : core'.modes \ core'.boundary = (R_A.core.modes \ R_A.core.boundary).map ι :=
    batchBilinearCore_intModes R_A q hq sL sI sR
  let eInt : ModePos J_ext (R_A.core.modes \ R_A.core.boundary) ≃
      ModePos J_ext' (core'.modes \ core'.boundary) :=
    { toFun := fun k ⟨x, hx⟩ =>
        have hxMap : x ∈ (R_A.core.modes \ R_A.core.boundary).map ι := hIntEq ▸ hx
        let e : M ⊕ Nat := match x with | .inl (.base m) => .inl m | .inr n => .inr n | .inl _ => .inr 0
        have hxEq : ι e = x := by
          obtain ⟨e₀, _, rfl⟩ := Finset.mem_map.mp hxMap
          cases e₀ <;> rfl
        have heMem : e ∈ R_A.core.modes \ R_A.core.boundary := by
          obtain ⟨e₀, he₀, heq⟩ := Finset.mem_map.mp hxMap
          have : e = e₀ := ι.injective (hxEq.trans heq.symm)
          exact this ▸ he₀
        have hLenEq : J_ext'.len x = J_ext.len e := by
          rw [← hxEq]; cases e <;> rfl
        ⟨(k ⟨e, heMem⟩).1, hLenEq.symm ▸ (k ⟨e, heMem⟩).2⟩
      invFun := fun k' ⟨e, he⟩ =>
        let hMem : ι e ∈ core'.modes \ core'.boundary := hIntEq ▸ Finset.mem_map.mpr ⟨e, he, rfl⟩
        have hLenEq : J_ext'.len (ι e) = J_ext.len e := by cases e <;> rfl
        ⟨(k' ⟨ι e, hMem⟩).1, hLenEq ▸ (k' ⟨ι e, hMem⟩).2⟩
      left_inv := fun k => by funext ⟨e, he⟩; apply Fin.ext; cases e <;> rfl
      right_inv := fun k' => by
        funext ⟨x, hx⟩
        have hxMap : x ∈ (R_A.core.modes \ R_A.core.boundary).map ι := hIntEq ▸ hx
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp hxMap
        apply Fin.ext; cases e₀ <;> rfl }
  have hDisjCI : Disjoint R_A.core.verts vL := Finset.disjoint_left.mpr fun u huC huL => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp huL; have := R_A.core.lt_freshVert huC; omega
  have hDisjCLI : Disjoint (R_A.core.verts ∪ vL) vI := Finset.disjoint_left.mpr fun u hu1 hu2 => by
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hu2
    rcases Finset.mem_union.mp hu1 with huC | huL
    · have := R_A.core.lt_freshVert huC; omega
    · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp huL; omega
  have hDisjCLIR : Disjoint (R_A.core.verts ∪ vL ∪ vI) vR := Finset.disjoint_left.mpr fun u hu1 hu2 => by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hu2
    rcases Finset.mem_union.mp hu1 with huCL | huI
    · rcases Finset.mem_union.mp huCL with huC | huL
      · have := R_A.core.lt_freshVert huC; omega
      · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp huL; omega
    · obtain ⟨b, _, heq⟩ := Finset.mem_image.mp huI; omega
  let jBnd : ModePos J_ext' core'.boundary :=
    (equivPosOfEq hBndEq).symm ((embedModePos J' R_A.auxLen R_A.auxLen_pos).symm j)
  let basePos : ModePos J A.allModes := fun ⟨e, he⟩ =>
    j ⟨.base e, by
      have : Sum.inl e ∈ R_A.core.boundary := R_A.core_boundary ▸ (mem_embedModes _ _).mpr he
      have : ι (.inl e) ∈ core'.boundary := (hBndIff (.inl e)).mpr this
      exact (mem_embedModes _ _).mp (hBndEq ▸ this)⟩
  let jCore : ModePos J_ext R_A.core.boundary :=
    (equivPosOfEq R_A.core_boundary).symm ((embedModePos J R_A.auxLen R_A.auxLen_pos).symm basePos)
  have hGlueCore : ∀ (k : ModePos J_ext (R_A.core.modes \ R_A.core.boundary))
      (u : Nat) (hu : u ∈ R_A.core.verts),
      core'.tensor u (gluePos (core'.inc_sub_boundary_union_sdiff u) jBnd (eInt k)) =
      R_A.core.tensor u (gluePos (R_A.core.inc_sub_boundary_union_sdiff u) jCore k) := by
    intro k u hu
    rw [batchBilinearCore_tensor_core R_A q hq sL sI sR hu]
    congr 1
    funext ⟨e, he⟩
    apply Fin.ext
    dsimp only [gluePos]
    by_cases heB : e ∈ R_A.core.boundary
    · have hιB : batchExtEmbed sL sI sR e ∈ core'.boundary := (hBndIff e).mpr heB
      simp only [hιB, heB, ↓reduceDIte]
      cases e with
      | inl m => rfl
      | inr n =>
          rw [R_A.core_boundary] at heB
          obtain ⟨_, _, h⟩ := Finset.mem_map.mp heB
          cases h
    · have hιB : batchExtEmbed sL sI sR e ∉ core'.boundary := fun h => heB ((hBndIff e).mp h)
      simp only [hιB, heB, ↓reduceDIte]
      dsimp only [eInt]
      cases e <;> rfl
  have hL0 : ∀ a : Fin sL, BatchMode.leftOut a 0 ∈ (batchBilinearMap A q hq sL sI sR).allModes :=
    fun a => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _,
      Finset.mem_union_right _
        (by unfold batchLeftModes; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))⟩)
  have hL1 : ∀ a : Fin sL, BatchMode.leftOut a 1 ∈ (batchBilinearMap A q hq sL sI sR).allModes :=
    fun a => Finset.mem_union_right _ (Finset.mem_union_right _
      (by unfold batchOutModes; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  have hI0 : ∀ b : Fin sI, BatchMode.inner b 0 ∈ (batchBilinearMap A q hq sL sI sR).allModes :=
    fun b => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _,
      Finset.mem_union_right _
        (by unfold batchLeftModes; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))⟩)
  have hI1 : ∀ b : Fin sI, BatchMode.inner b 1 ∈ (batchBilinearMap A q hq sL sI sR).allModes :=
    fun b => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _,
      Finset.mem_union_right _
        (by unfold batchRightModes; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))⟩)
  have hR0 : ∀ c : Fin sR, BatchMode.rightOut c 0 ∈ (batchBilinearMap A q hq sL sI sR).allModes :=
    fun c => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _,
      Finset.mem_union_right _
        (by unfold batchRightModes; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))⟩)
  have hR1 : ∀ c : Fin sR, BatchMode.rightOut c 1 ∈ (batchBilinearMap A q hq sL sI sR).allModes :=
    fun c => Finset.mem_union_right _ (Finset.mem_union_right _
      (by unfold batchOutModes; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))))
  have hProdL : ∀ k : ModePos J_ext (R_A.core.modes \ R_A.core.boundary),
      (∏ u ∈ vL, core'.tensor u (gluePos (core'.inc_sub_boundary_union_sdiff u) jBnd (eInt k))) =
      if ∀ a : Fin sL, (j ⟨_, hL0 a⟩).1 = (j ⟨_, hL1 a⟩).1 then (1 : R) else 0 := by
    intro k
    rw [Finset.prod_image (fun a₁ _ a₂ _ h => Fin.ext (by omega))]
    have hEach : ∀ a : Fin sL,
        core'.tensor (base + a.1) (gluePos (core'.inc_sub_boundary_union_sdiff (base + a.1)) jBnd (eInt k)) =
        if (j ⟨_, hL0 a⟩).1 = (j ⟨_, hL1 a⟩).1 then 1 else 0 := by
      intro a
      have h0 : bLMode (M := M) (sI := sI) (sR := sR) a 0 ∈ core'.inc (base + a.1) := by
        rw [batchBilinearCore_inc_vL]; exact Finset.mem_insert_self _ _
      have h1 : bLMode (M := M) (sI := sI) (sR := sR) a 1 ∈ core'.inc (base + a.1) := by
        rw [batchBilinearCore_inc_vL]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [batchBilinearCore_tensor_vL R_A q hq sL sI sR a _ h0 h1]
      have hm0 : bLMode (M := M) (sI := sI) (sR := sR) a 0 ∈ core'.boundary :=
        hBndEq.symm ▸ (mem_embedModes _ _).mpr (hL0 a)
      have hm1 : bLMode (M := M) (sI := sI) (sR := sR) a 1 ∈ core'.boundary :=
        hBndEq.symm ▸ (mem_embedModes _ _).mpr (hL1 a)
      dsimp only [gluePos]; simp only [hm0, hm1, ↓reduceDIte]; rfl
    rw [Finset.prod_congr rfl fun a _ => hEach a, prod_ite_one_zero]
    simp only [Finset.mem_univ, forall_const]
  have hProdI : ∀ k : ModePos J_ext (R_A.core.modes \ R_A.core.boundary),
      (∏ u ∈ vI, core'.tensor u (gluePos (core'.inc_sub_boundary_union_sdiff u) jBnd (eInt k))) =
      if ∀ b : Fin sI, (j ⟨_, hI0 b⟩).1 = (j ⟨_, hI1 b⟩).1 then (1 : R) else 0 := by
    intro k
    rw [Finset.prod_image (fun b₁ _ b₂ _ h => Fin.ext (by omega))]
    have hEach : ∀ b : Fin sI,
        core'.tensor (base + sL + b.1)
          (gluePos (core'.inc_sub_boundary_union_sdiff (base + sL + b.1)) jBnd (eInt k)) =
        if (j ⟨_, hI0 b⟩).1 = (j ⟨_, hI1 b⟩).1 then 1 else 0 := by
      intro b
      have h0 : bIMode (M := M) (sL := sL) (sR := sR) b 0 ∈ core'.inc (base + sL + b.1) := by
        rw [batchBilinearCore_inc_vI]; exact Finset.mem_insert_self _ _
      have h1 : bIMode (M := M) (sL := sL) (sR := sR) b 1 ∈ core'.inc (base + sL + b.1) := by
        rw [batchBilinearCore_inc_vI]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [batchBilinearCore_tensor_vI R_A q hq sL sI sR b _ h0 h1]
      have hm0 : bIMode (M := M) (sL := sL) (sR := sR) b 0 ∈ core'.boundary :=
        hBndEq.symm ▸ (mem_embedModes _ _).mpr (hI0 b)
      have hm1 : bIMode (M := M) (sL := sL) (sR := sR) b 1 ∈ core'.boundary :=
        hBndEq.symm ▸ (mem_embedModes _ _).mpr (hI1 b)
      dsimp only [gluePos]; simp only [hm0, hm1, ↓reduceDIte]; rfl
    rw [Finset.prod_congr rfl fun b _ => hEach b, prod_ite_one_zero]
    simp only [Finset.mem_univ, forall_const]
  have hProdR : ∀ k : ModePos J_ext (R_A.core.modes \ R_A.core.boundary),
      (∏ u ∈ vR, core'.tensor u (gluePos (core'.inc_sub_boundary_union_sdiff u) jBnd (eInt k))) =
      if ∀ c : Fin sR, (j ⟨_, hR0 c⟩).1 = (j ⟨_, hR1 c⟩).1 then (1 : R) else 0 := by
    intro k
    rw [Finset.prod_image (fun c₁ _ c₂ _ h => Fin.ext (by omega))]
    have hEach : ∀ c : Fin sR,
        core'.tensor (base + sL + sI + c.1)
          (gluePos (core'.inc_sub_boundary_union_sdiff (base + sL + sI + c.1)) jBnd (eInt k)) =
        if (j ⟨_, hR0 c⟩).1 = (j ⟨_, hR1 c⟩).1 then 1 else 0 := by
      intro c
      have h0 : bRMode (M := M) (sL := sL) (sI := sI) c 0 ∈ core'.inc (base + sL + sI + c.1) := by
        rw [batchBilinearCore_inc_vR]; exact Finset.mem_insert_self _ _
      have h1 : bRMode (M := M) (sL := sL) (sI := sI) c 1 ∈ core'.inc (base + sL + sI + c.1) := by
        rw [batchBilinearCore_inc_vR]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [batchBilinearCore_tensor_vR R_A q hq sL sI sR c _ h0 h1]
      have hm0 : bRMode (M := M) (sL := sL) (sI := sI) c 0 ∈ core'.boundary :=
        hBndEq.symm ▸ (mem_embedModes _ _).mpr (hR0 c)
      have hm1 : bRMode (M := M) (sL := sL) (sI := sI) c 1 ∈ core'.boundary :=
        hBndEq.symm ▸ (mem_embedModes _ _).mpr (hR1 c)
      dsimp only [gluePos]; simp only [hm0, hm1, ↓reduceDIte]; rfl
    rw [Finset.prod_congr rfl fun c _ => hEach c, prod_ite_one_zero]
    simp only [Finset.mem_univ, forall_const]
  unfold HyperTensorNet.evalTensor
  rw [← Equiv.sum_comp eInt]
  have hSplit : ∀ k : ModePos J_ext (R_A.core.modes \ R_A.core.boundary),
      (∏ u ∈ core'.verts,
        core'.tensor u (gluePos (core'.inc_sub_boundary_union_sdiff u) jBnd (eInt k))) =
      (∏ u ∈ R_A.core.verts,
        R_A.core.tensor u (gluePos (R_A.core.inc_sub_boundary_union_sdiff u) jCore k)) *
      ((if ∀ a : Fin sL, (j ⟨_, hL0 a⟩).1 = (j ⟨_, hL1 a⟩).1 then (1 : R) else 0) *
       (if ∀ b : Fin sI, (j ⟨_, hI0 b⟩).1 = (j ⟨_, hI1 b⟩).1 then (1 : R) else 0) *
       (if ∀ c : Fin sR, (j ⟨_, hR0 c⟩).1 = (j ⟨_, hR1 c⟩).1 then (1 : R) else 0)) := by
    intro k
    have hV : core'.verts = R_A.core.verts ∪ vL ∪ vI ∪ vR := rfl
    rw [hV, Finset.prod_union hDisjCLIR, Finset.prod_union hDisjCLI, Finset.prod_union hDisjCI,
      hProdL k, hProdI k, hProdR k,
      Finset.prod_congr rfl fun u hu => hGlueCore k u hu]
    ring
  have hSum : (∑ k : ModePos J_ext (R_A.core.modes \ R_A.core.boundary),
      ∏ u ∈ core'.verts,
        core'.tensor u (gluePos (core'.inc_sub_boundary_union_sdiff u) jBnd (eInt k))) =
      (∑ k : ModePos J_ext (R_A.core.modes \ R_A.core.boundary),
        ∏ u ∈ R_A.core.verts,
          R_A.core.tensor u (gluePos (R_A.core.inc_sub_boundary_union_sdiff u) jCore k)) *
      ((if ∀ a : Fin sL, (j ⟨_, hL0 a⟩).1 = (j ⟨_, hL1 a⟩).1 then (1 : R) else 0) *
       (if ∀ b : Fin sI, (j ⟨_, hI0 b⟩).1 = (j ⟨_, hI1 b⟩).1 then (1 : R) else 0) *
       (if ∀ c : Fin sR, (j ⟨_, hR0 c⟩).1 = (j ⟨_, hR1 c⟩).1 then (1 : R) else 0)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => hSplit k
  change (∑ k : ModePos J_ext (R_A.core.modes \ R_A.core.boundary),
    ∏ u ∈ core'.verts,
      core'.tensor u (gluePos (core'.inc_sub_boundary_union_sdiff u) jBnd (eInt k))) = _
  rw [hSum]
  have hCoreEval : (∑ k : ModePos J_ext (R_A.core.modes \ R_A.core.boundary),
      ∏ u ∈ R_A.core.verts,
        R_A.core.tensor u (gluePos (R_A.core.inc_sub_boundary_union_sdiff u) jCore k)) = A.coeff basePos :=
    R_A.core_eval basePos
  rw [hCoreEval]
  change A.coeff basePos *
    ((if ∀ a : Fin sL, (j ⟨_, hL0 a⟩).1 = (j ⟨_, hL1 a⟩).1 then (1 : R) else 0) *
     (if ∀ b : Fin sI, (j ⟨_, hI0 b⟩).1 = (j ⟨_, hI1 b⟩).1 then (1 : R) else 0) *
     (if ∀ c : Fin sR, (j ⟨_, hR0 c⟩).1 = (j ⟨_, hR1 c⟩).1 then (1 : R) else 0)) =
    if (∀ a : Fin sL, (j ⟨_, hL0 a⟩).1 = (j ⟨_, hL1 a⟩).1) ∧
       (∀ b : Fin sI, (j ⟨_, hI0 b⟩).1 = (j ⟨_, hI1 b⟩).1) ∧
       (∀ c : Fin sR, (j ⟨_, hR0 c⟩).1 = (j ⟨_, hR1 c⟩).1) then
      A.coeff basePos
    else 0
  by_cases h1 : ∀ a : Fin sL, (j ⟨_, hL0 a⟩).1 = (j ⟨_, hL1 a⟩).1 <;>
  by_cases h2 : ∀ b : Fin sI, (j ⟨_, hI0 b⟩).1 = (j ⟨_, hI1 b⟩).1 <;>
  by_cases h3 : ∀ c : Fin sR, (j ⟨_, hR0 c⟩).1 = (j ⟨_, hR1 c⟩).1 <;>
  simp only [h1, h2, h3, implies_true, and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero, zero_mul]

/-- Explicit `I_q`-augmented realization of `batchBilinearMap A q hq sL sI sR` obtained by adjoining
`sL + sI + sR` degree-2 identity vertices `I_q` to `R_A.core` (`Fig. (33)` & `Fig. (34)` of AKK '19). -/
def batchBilinearRealization {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {A : SocketedMultilinearMap R J 2} (R_A : A.Realization)
    (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) :
    (batchBilinearMap A q hq sL sI sR).Realization where
  auxLen := R_A.auxLen
  auxLen_pos := R_A.auxLen_pos
  core := batchBilinearCore R_A q hq sL sI sR
  core_nonempty := R_A.core_nonempty.mono (Finset.subset_union_left.trans
    (Finset.subset_union_left.trans Finset.subset_union_left))
  core_boundary := rfl
  core_eval := batchBilinearCore_eval R_A q hq sL sI sR

/-- Exact volumes of sockets `0` and `1` in `(batchBilinearRealization R_A q hq sL sI sR).net`. -/
private theorem batchBilinear_sock_vols {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {A : SocketedMultilinearMap R J 2} (R_A : A.Realization)
    (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) :
    let R_B := batchBilinearRealization R_A q hq sL sI sR
    let J_ext' := (batchModeTyping J q hq sL sI sR).extendNat R_A.auxLen R_A.auxLen_pos
    J_ext'.modeVol (R_B.net.inc (R_B.sockVert 0)) = q ^ (sL + sI) * J.modeVol (A.inSockets 0) ∧
    J_ext'.modeVol (R_B.net.inc (R_B.sockVert 1)) = q ^ (sI + sR) * J.modeVol (A.inSockets 1) := by
  intro R_B J_ext'
  constructor
  · rw [SocketedMultilinearMap.Realization.net, R_B.netWith_inc_sockVert _ 0]
    change J_ext'.modeVol (embedModes ((A.inSockets 0).map (batchBaseEmbed M sL sI sR) ∪ batchLeftModes M sL sI sR)) = _
    rw [embedModes_union]
    have hDisj0 : Disjoint (embedModes ((A.inSockets 0).map (batchBaseEmbed M sL sI sR)))
        (embedModes (batchLeftModes M sL sI sR)) := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨m, hm1, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hm1
      have hm2 := (mem_embedModes _ _).mp h2
      simp [batchLeftModes, batchBaseEmbed] at hm2
    rw [J_ext'.modeVol_union_disjoint hDisj0]
    have hVolA : J_ext'.modeVol (embedModes ((A.inSockets 0).map (batchBaseEmbed M sL sI sR))) =
        J.modeVol (A.inSockets 0) := by
      unfold ModeTyping.modeVol embedModes
      rw [Finset.prod_map, Finset.prod_map]; rfl
    have hVolL : J_ext'.modeVol (embedModes (batchLeftModes M sL sI sR)) = q ^ (sL + sI) := by
      unfold batchLeftModes
      rw [embedModes_union]
      have hD : Disjoint
          (embedModes ((Finset.univ : Finset (Fin sL)).image fun a => (BatchMode.leftOut a 0 : BatchMode M sL sI sR)))
          (embedModes ((Finset.univ : Finset (Fin sI)).image
            fun b => (BatchMode.inner b 0 : BatchMode M sL sI sR))) := by
        refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
        obtain ⟨m, hm1, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm1
        have hm2 := (mem_embedModes _ _).mp h2
        simp at hm2
      rw [J_ext'.modeVol_union_disjoint hD, Nat.pow_add]
      congr 1
      · unfold ModeTyping.modeVol embedModes
        rw [Finset.prod_map, Finset.prod_image (fun _ _ _ _ h => by cases h; rfl)]
        exact (Finset.prod_const q).trans (by simp)
      · unfold ModeTyping.modeVol embedModes
        rw [Finset.prod_map, Finset.prod_image (fun _ _ _ _ h => by cases h; rfl)]
        exact (Finset.prod_const q).trans (by simp)
    rw [hVolA, hVolL, Nat.mul_comm]
  · rw [SocketedMultilinearMap.Realization.net, R_B.netWith_inc_sockVert _ 1]
    change J_ext'.modeVol
      (embedModes ((A.inSockets 1).map (batchBaseEmbed M sL sI sR) ∪ batchRightModes M sL sI sR)) = _
    rw [embedModes_union]
    have hDisj1 : Disjoint (embedModes ((A.inSockets 1).map (batchBaseEmbed M sL sI sR)))
        (embedModes (batchRightModes M sL sI sR)) := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨m, hm1, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hm1
      have hm2 := (mem_embedModes _ _).mp h2
      simp [batchRightModes, batchBaseEmbed] at hm2
    rw [J_ext'.modeVol_union_disjoint hDisj1]
    have hVolA : J_ext'.modeVol (embedModes ((A.inSockets 1).map (batchBaseEmbed M sL sI sR))) =
        J.modeVol (A.inSockets 1) := by
      unfold ModeTyping.modeVol embedModes
      rw [Finset.prod_map, Finset.prod_map]; rfl
    have hVolR : J_ext'.modeVol (embedModes (batchRightModes M sL sI sR)) = q ^ (sI + sR) := by
      unfold batchRightModes
      rw [embedModes_union]
      have hD : Disjoint
          (embedModes ((Finset.univ : Finset (Fin sI)).image fun b => (BatchMode.inner b 1 : BatchMode M sL sI sR)))
          (embedModes ((Finset.univ : Finset (Fin sR)).image
            fun c => (BatchMode.rightOut c 0 : BatchMode M sL sI sR))) := by
        refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
        obtain ⟨m, hm1, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hm1
        have hm2 := (mem_embedModes _ _).mp h2
        simp at hm2
      rw [J_ext'.modeVol_union_disjoint hD, Nat.pow_add]
      congr 1
      · unfold ModeTyping.modeVol embedModes
        rw [Finset.prod_map, Finset.prod_image (fun _ _ _ _ h => by cases h; rfl)]
        exact (Finset.prod_const q).trans (by simp)
      · unfold ModeTyping.modeVol embedModes
        rw [Finset.prod_map, Finset.prod_image (fun _ _ _ _ h => by cases h; rfl)]
        exact (Finset.prod_const q).trans (by simp)
    rw [hVolA, hVolR, Nat.mul_comm]

/-- **`[AKK19-E4]` Exact Nonzero `I_q` Contraction Step Cost Witness:**
in `batchBilinearRealization R_A q hq sL sI sR` with `sI > 0`, contracting the first inner
degree-2 identity vertex `I_q` (`R_A.core.freshVert + sL`) with socket `1` (`Y`) has **exact
nonzero step cost** `q * (q ^ (sI + sR) * |J(A.inSockets 1)|) > 0` (refuting the "zero-cost"
prose claim in AKK '19 `Lemma 5.4(i)`). -/
theorem batchBilinear_idStepCost_eq {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {A : SocketedMultilinearMap R J 2} (R_A : A.Realization)
    (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) (hsI : 0 < sI) :
    let R_B := batchBilinearRealization R_A q hq sL sI sR
    R_B.net.stepCost {R_B.sockVert 1, R_A.core.freshVert + sL} =
      q * (q ^ (sI + sR) * J.modeVol (A.inSockets 1)) ∧
    0 < R_B.net.stepCost {R_B.sockVert 1, R_A.core.freshVert + sL} := by
  intro R_B
  let b0 : Fin sI := ⟨0, hsI⟩
  have hb0Add : R_A.core.freshVert + sL + b0.1 = R_A.core.freshVert + sL := Nat.add_zero _
  have hv1 : R_B.sockVert 1 ∈ R_B.net.verts :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ 1))
  have hw0C : R_A.core.freshVert + sL ∈ R_B.core.verts := by
    rw [← hb0Add]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b0)))
  have hw0V : R_A.core.freshVert + sL ∈ R_B.net.verts := Finset.mem_union_left _ hw0C
  have hw0Inc : R_B.net.inc (R_A.core.freshVert + sL) = {bIMode b0 0, bIMode b0 1} := by
    change (if R_A.core.freshVert + sL ∈ R_B.core.verts then R_B.core.inc _ else _) = _
    simp only [hw0C, ↓reduceIte]
    rw [← hb0Add]
    exact batchBilinearCore_inc_vI R_A q hq sL sI sR b0
  have hb0Not : bIMode (M := M) (sL := sL) (sR := sR) b0 0 ∉ R_B.net.inc (R_B.sockVert 1) := by
    rw [SocketedMultilinearMap.Realization.net, R_B.netWith_inc_sockVert _ 1]
    intro h
    have hm := (mem_embedModes _ _).mp h
    simp [batchBilinearMap, batchRightModes, batchBaseEmbed] at hm
  have hb1In : bIMode (M := M) (sL := sL) (sR := sR) b0 1 ∈ R_B.net.inc (R_B.sockVert 1) := by
    rw [SocketedMultilinearMap.Realization.net, R_B.netWith_inc_sockVert _ 1]
    refine (mem_embedModes _ _).mpr ?_
    change BatchMode.inner b0 1 ∈ (A.inSockets 1).map (batchBaseEmbed M sL sI sR) ∪ batchRightModes M sL sI sR
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b0)))
  have hSubModes : R_B.net.subModes {R_B.sockVert 1, R_A.core.freshVert + sL} =
      insert (bIMode b0 0) (R_B.net.inc (R_B.sockVert 1)) := by
    ext e
    simp only [HyperTensorNet.mem_subModes, Finset.mem_insert]
    constructor
    · rintro ⟨_, z, hz, hzi⟩
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).1 with rfl | hzw
      · exact Or.inr hzi
      · rw [Finset.mem_singleton.mp hzw, hw0Inc] at hzi
        rcases Finset.mem_insert.mp hzi with rfl | h1
        · exact Or.inl rfl
        · rw [Finset.mem_singleton.mp h1]; exact Or.inr hb1In
    · rintro (rfl | hvi)
      · have hMem : bIMode b0 0 ∈ R_B.net.inc (R_A.core.freshVert + sL) := by
          rw [hw0Inc]; exact Finset.mem_insert_self _ _
        exact ⟨R_B.net.inc_sub _ hw0V hMem, R_A.core.freshVert + sL,
          Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hw0V⟩, hMem⟩
      · exact ⟨R_B.net.inc_sub _ hv1 hvi, R_B.sockVert 1,
          Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hv1⟩, hvi⟩
  have hEq : R_B.net.stepCost {R_B.sockVert 1, R_A.core.freshVert + sL} =
      q * (q ^ (sI + sR) * J.modeVol (A.inSockets 1)) := by
    unfold HyperTensorNet.stepCost
    rw [hSubModes]
    unfold ModeTyping.modeVol
    rw [Finset.prod_insert hb0Not]
    exact congrArg (q * ·) (batchBilinear_sock_vols R_A q hq sL sI sR).2
  refine ⟨hEq, ?_⟩
  rw [hEq]
  have h1 : 0 < q := by omega
  have h2 : 0 < q ^ (sI + sR) := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  have h3 : 0 < J.modeVol (A.inSockets 1) := J.one_le_modeVol _
  exact Nat.mul_pos h1 (Nat.mul_pos h2 h3)

/-- **Master Batched Bilinear Cost Bound (`Fig. (33)` & `Fig. (34)` of AKK '19):**
for any realization `R_A` of a bilinear map `A`, `batchBilinearRealization R_A q hq sL sI sR`
satisfies:
`netCost ≤ max (max cL cIR) (q ^ (sL + sI + sR) * R_A.net.netCost)`,
where `cL = q * (q ^ (sL + sI) * |J(A.inSockets 0)|)` (if `sL > 0`) and
`cIR = q * (q ^ (sI + sR) * |J(A.inSockets 1)|)` (if `sI + sR > 0`). -/
theorem batchBilinear_netCost_le {R M : Type} [CommRing R] [DecidableEq M] {J : ModeTyping M}
    {A : SocketedMultilinearMap R J 2} (R_A : A.Realization)
    (q : Nat) (hq : 1 ≤ q) (sL sI sR : Nat) :
    let R_B := batchBilinearRealization R_A q hq sL sI sR
    R_B.net.netCost ≤
      max (max (if sL = 0 then 0 else q * (q ^ (sL + sI) * J.modeVol (A.inSockets 0)))
               (if sI + sR = 0 then 0 else q * (q ^ (sI + sR) * J.modeVol (A.inSockets 1))))
          (q ^ (sL + sI + sR) * R_A.net.netCost) := by
  intro R_B
  let D0 := R_B.net
  let J_ext' := (batchModeTyping J q hq sL sI sR).extendNat R_A.auxLen R_A.auxLen_pos
  let base := R_A.core.freshVert
  let ι := batchExtEmbed (M := M) sL sI sR
  let idL : Fin sL → Nat := fun a => base + a.1
  let idI : Fin sI → Nat := fun b => base + sL + b.1
  let idR : Fin sR → Nat := fun c => base + sL + sI + c.1
  have hSock0V : R_B.sockVert 0 ∈ D0.verts :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
  have hSock1V : R_B.sockVert 1 ∈ D0.verts :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ 1))
  have hCoreSubC : R_A.core.verts ⊆ R_B.core.verts :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hCoreSub0 : R_A.core.verts ⊆ D0.verts := hCoreSubC.trans Finset.subset_union_left
  have hIdLC : ∀ a : Fin sL, idL a ∈ R_B.core.verts := fun a =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ a))))
  have hIdIC : ∀ b : Fin sI, idI b ∈ R_B.core.verts := fun b =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have hIdRC : ∀ c : Fin sR, idR c ∈ R_B.core.verts := fun c =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))
  have hD0IncCore : ∀ u ∈ R_A.core.verts, D0.inc u = (R_A.core.inc u).map ι := fun u hu => by
    have huC : u ∈ R_B.core.verts := hCoreSubC hu
    change (if u ∈ R_B.core.verts then R_B.core.inc u else _) = _
    simp only [huC, ↓reduceIte]
    dsimp only [R_B, batchBilinearRealization, batchBilinearCore]
    simp only [hu, ↓reduceIte]; rfl
  have hD0IncS0 : D0.inc (R_B.sockVert 0) = embedModes ((batchBilinearMap A q hq sL sI sR).inSockets 0) :=
    R_B.netWith_inc_sockVert _ 0
  have hD0IncS1 : D0.inc (R_B.sockVert 1) = embedModes ((batchBilinearMap A q hq sL sI sR).inSockets 1) :=
    R_B.netWith_inc_sockVert _ 1
  have hD0IncL : ∀ a : Fin sL, D0.inc (idL a) = {bLMode a 0, bLMode a 1} := fun a => by
    change (if idL a ∈ R_B.core.verts then R_B.core.inc (idL a) else _) = _
    simp only [hIdLC a, ↓reduceIte]; exact batchBilinearCore_inc_vL R_A q hq sL sI sR a
  have hD0IncI : ∀ b : Fin sI, D0.inc (idI b) = {bIMode b 0, bIMode b 1} := fun b => by
    change (if idI b ∈ R_B.core.verts then R_B.core.inc (idI b) else _) = _
    simp only [hIdIC b, ↓reduceIte]; exact batchBilinearCore_inc_vI R_A q hq sL sI sR b
  have hD0IncR : ∀ c : Fin sR, D0.inc (idR c) = {bRMode c 0, bRMode c 1} := fun c => by
    change (if idR c ∈ R_B.core.verts then R_B.core.inc (idR c) else _) = _
    simp only [hIdRC c, ↓reduceIte]; exact batchBilinearCore_inc_vR R_A q hq sL sI sR c
  have hLtFresh : ∀ u ∈ R_B.core.verts, u < R_B.core.freshVert := fun u hu => R_B.core.lt_freshVert hu
  have hD0VertCases : ∀ z ∈ D0.verts, z ∈ R_A.core.verts ∨ (∃ a : Fin sL, z = idL a) ∨
      (∃ b : Fin sI, z = idI b) ∨ (∃ c : Fin sR, z = idR c) ∨ z = R_B.sockVert 0 ∨ z = R_B.sockVert 1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzC | hzS
    · rcases Finset.mem_union.mp hzC with hzCLI | hzR
      · rcases Finset.mem_union.mp hzCLI with hzCL | hzI
        · rcases Finset.mem_union.mp hzCL with hzA | hzL
          · exact Or.inl hzA
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hzL; exact Or.inr (Or.inl ⟨a, rfl⟩)
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hzI; exact Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))
      · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hzR; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩)))
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hzS
      fin_cases s
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hVol0 : J_ext'.modeVol (D0.inc (R_B.sockVert 0)) = q ^ (sL + sI) * J.modeVol (A.inSockets 0) :=
    (batchBilinear_sock_vols R_A q hq sL sI sR).1
  have hVol1 : J_ext'.modeVol (D0.inc (R_B.sockVert 1)) = q ^ (sI + sR) * J.modeVol (A.inSockets 1) :=
    (batchBilinear_sock_vols R_A q hq sL sI sR).2
  -- Step 1: contract `idL` into `R_B.sockVert 0`
  obtain ⟨D₁, vL', wrapL, hCostL, _, hvL'In, hvL'Fresh, hVerts1, hIncRem1, hIncVL', hModes1, hBnd1⟩ :=
    contractIdBatch q sL D0 (R_B.sockVert 0) idL (fun a => bLMode a 0) (fun a => bLMode a 1)
      hSock0V (fun _ _ h => Fin.ext (by dsimp [idL] at h; omega))
      (fun a => ⟨Finset.mem_union_left _ (hIdLC a), fun h => by
        have := hLtFresh _ (hIdLC a); dsimp [SocketedMultilinearMap.Realization.sockVert] at h; omega⟩)
      (fun _ _ h => by cases h; rfl) (fun _ _ h => by cases h; rfl)
      (fun _ => ⟨rfl, rfl⟩)
      (fun a => by
        rw [hD0IncS0]
        refine (mem_embedModes _ _).mpr (Finset.mem_union_right _ ?_)
        unfold batchLeftModes; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      (fun a h => by
        rw [hD0IncS0] at h
        have hm := (mem_embedModes _ _).mp h
        simp [batchBilinearMap, batchLeftModes, batchBaseEmbed] at hm)
      (fun _ _ h => by cases h)
      (fun a h => by
        have hm := (mem_embedModes _ _).mp h
        simp [batchBilinearMap, batchOutModes, batchBaseEmbed] at hm)
      hD0IncL
      (fun a z hz hzs0 hza hzi => by
        rcases hD0VertCases z hz with hzC | ⟨a', rfl⟩ | ⟨b, rfl⟩ | ⟨c, rfl⟩ | rfl | rfl
        · rw [hD0IncCore z hzC] at hzi; obtain ⟨e, _, heq⟩ := Finset.mem_map.mp hzi; cases e <;> cases heq
        · rw [hD0IncL a'] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton] at hzi
          rcases hzi with h1 | h2
          · cases h1; exact hza rfl
          · cases h2
        · rw [hD0IncI b] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton] at hzi
          rcases hzi with h | h <;> cases h
        · rw [hD0IncR c] at hzi; simp only [Finset.mem_insert, Finset.mem_singleton] at hzi
          rcases hzi with h | h <;> cases h
        · exact hzs0 rfl
        · rw [hD0IncS1] at hzi
          have hm := (mem_embedModes _ _).mp hzi; simp [batchBilinearMap, batchRightModes, batchBaseEmbed] at hm)
      (fun a => Or.inl ((mem_embedModes _ _).mpr (Finset.mem_union_right _
        (by unfold batchOutModes; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
      (fun e he hNoL => by
        rw [hD0IncS0] at he
        obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp he
        change m ∈ (A.inSockets 0).map (batchBaseEmbed M sL sI sR) ∪ batchLeftModes M sL sI sR at hm
        rcases Finset.mem_union.mp hm with hA | hB
        · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp hA
          have heCore : Sum.inl e₀ ∈ R_A.core.modes :=
            R_A.core.boundary_sub (R_A.core_boundary ▸ (mem_embedModes _ _).mpr (A.inSocket_sub_allModes 0 he₀))
          obtain ⟨u, huC, hui⟩ := R_A.core.nondegenerate (.inl e₀) heCore
          refine Or.inr ⟨u, hCoreSub0 huC, fun h => by
            have := hLtFresh _ (hCoreSubC huC)
            dsimp [SocketedMultilinearMap.Realization.sockVert] at h; omega,
            fun j h => by have := R_A.core.lt_freshVert huC; dsimp [idL] at h; omega, ?_⟩
          rw [hD0IncCore u huC]; exact Finset.mem_map.mpr ⟨.inl e₀, hui, rfl⟩
        · unfold batchLeftModes at hB
          rcases Finset.mem_union.mp hB with hL | hI
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hL; exact absurd rfl (hNoL a)
          · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hI
            refine Or.inr ⟨idI b, Finset.mem_union_left _ (hIdIC b),
              fun h => by have := hLtFresh _ (hIdIC b); dsimp [SocketedMultilinearMap.Realization.sockVert] at h; omega,
              fun j h => by dsimp [idI, idL] at h; omega, ?_⟩
            rw [hD0IncI b]; exact Finset.mem_insert_self _ _)
  -- Step 2: contract `idI` into `R_B.sockVert 1` in `D₁`
  have hSock1Rem1 : R_B.sockVert 1 ∈ D0.verts \ insert (R_B.sockVert 0) (Finset.univ.image idL) := by
    refine Finset.mem_sdiff.mpr ⟨hSock1V, fun h => ?_⟩
    rcases Finset.mem_insert.mp h with h1 | h2
    · dsimp [SocketedMultilinearMap.Realization.sockVert] at h1; omega
    · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h2
      have := hLtFresh _ (hIdLC a); dsimp [SocketedMultilinearMap.Realization.sockVert] at heq; omega
  have hCoreRem1 : ∀ u ∈ R_A.core.verts, u ∈ D0.verts \ insert (R_B.sockVert 0) (Finset.univ.image idL) :=
    fun u hu => Finset.mem_sdiff.mpr ⟨hCoreSub0 hu, fun h => by
      rcases Finset.mem_insert.mp h with h1 | h2
      · have := hLtFresh _ (hCoreSubC hu); dsimp [SocketedMultilinearMap.Realization.sockVert] at h1; omega
      · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h2; have := R_A.core.lt_freshVert hu; dsimp [idL] at heq; omega⟩
  have hIdIRem1 : ∀ b : Fin sI, idI b ∈ D0.verts \ insert (R_B.sockVert 0) (Finset.univ.image idL) :=
    fun b => Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hIdIC b), fun h => by
      rcases Finset.mem_insert.mp h with h1 | h2
      · have := hLtFresh _ (hIdIC b); dsimp [SocketedMultilinearMap.Realization.sockVert] at h1; omega
      · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h2; dsimp [idI, idL] at heq; omega⟩
  have hIdRRem1 : ∀ c : Fin sR, idR c ∈ D0.verts \ insert (R_B.sockVert 0) (Finset.univ.image idL) :=
    fun c => Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (hIdRC c), fun h => by
      rcases Finset.mem_insert.mp h with h1 | h2
      · have := hLtFresh _ (hIdRC c); dsimp [SocketedMultilinearMap.Realization.sockVert] at h1; omega
      · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h2; dsimp [idR, idL] at heq; omega⟩
  have hD1VertCases : ∀ z ∈ D₁.verts, z = vL' ∨ z ∈ R_A.core.verts ∨
      (∃ b : Fin sI, z = idI b) ∨ (∃ c : Fin sR, z = idR c) ∨ z = R_B.sockVert 1 := by
    intro z hz
    rw [hVerts1] at hz
    rcases Finset.mem_insert.mp hz with rfl | hzRem
    · exact Or.inl rfl
    · obtain ⟨hz0, hnot⟩ := Finset.mem_sdiff.mp hzRem
      rcases hD0VertCases z hz0 with hzC | ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨c, rfl⟩ | rfl | rfl
      · exact Or.inr (Or.inl hzC)
      · exact absurd (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a))) hnot
      · exact Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩)))
      · exact absurd (Finset.mem_insert_self _ _) hnot
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hD1IncSock1 : D₁.inc (R_B.sockVert 1) = D0.inc (R_B.sockVert 1) := hIncRem1 _ hSock1Rem1
  obtain ⟨D₂, vI', wrapI, hCostI, _, hvI'In, hvI'Fresh, hVerts2, hIncRem2, hIncVI', hModes2, hBnd2⟩ :=
    contractIdBatch q sI D₁ (R_B.sockVert 1) idI (fun b => bIMode b 1) (fun b => bIMode b 0)
      (hVerts1 ▸ Finset.mem_insert_of_mem hSock1Rem1)
      (fun _ _ h => Fin.ext (by dsimp [idI] at h; omega))
      (fun b => ⟨hVerts1 ▸ Finset.mem_insert_of_mem (hIdIRem1 b),
        fun h => by have := hLtFresh _ (hIdIC b); dsimp [SocketedMultilinearMap.Realization.sockVert] at h; omega⟩)
      (fun _ _ h => by cases h; rfl) (fun _ _ h => by cases h; rfl)
      (fun _ => ⟨rfl, rfl⟩)
      (fun b => by
        rw [hD1IncSock1, hD0IncS1]
        refine (mem_embedModes _ _).mpr (Finset.mem_union_right _ ?_)
        unfold batchRightModes; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
      (fun b h => by
        rw [hD1IncSock1, hD0IncS1] at h
        have hm := (mem_embedModes _ _).mp h
        simp [batchBilinearMap, batchRightModes, batchBaseEmbed] at hm)
      (fun _ _ h => by cases h)
      (fun b h => by
        rw [hBnd1] at h; have hm := (mem_embedModes _ _).mp h
        simp [batchBilinearMap, batchOutModes, batchBaseEmbed] at hm)
      (fun b => by rw [hIncRem1 _ (hIdIRem1 b), hD0IncI b, Finset.pair_comm])
      (fun b z hz hzs1 hzb hzi => by
        rcases hD1VertCases z hz with rfl | hzC | ⟨b', rfl⟩ | ⟨c, rfl⟩ | rfl
        · rw [hIncVL'] at hzi
          rcases Finset.mem_union.mp hzi with h1 | h2
          · have h1' := (Finset.mem_sdiff.mp h1).1
            rw [hD0IncS0] at h1'
            have hm := (mem_embedModes _ _).mp h1'; simp [batchBilinearMap, batchLeftModes, batchBaseEmbed] at hm
          · obtain ⟨a, _, h⟩ := Finset.mem_image.mp h2; cases h
        · rw [hIncRem1 z (hCoreRem1 z hzC), hD0IncCore z hzC] at hzi
          obtain ⟨e, _, heq⟩ := Finset.mem_map.mp hzi; cases e <;> cases heq
        · rw [hIncRem1 _ (hIdIRem1 b'), hD0IncI b'] at hzi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzi
          rcases hzi with h1 | h2
          · cases h1
          · cases h2; exact hzb rfl
        · rw [hIncRem1 _ (hIdRRem1 c), hD0IncR c] at hzi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzi
          rcases hzi with h | h <;> cases h
        · exact hzs1 rfl)
      (fun b => Or.inr ⟨vL', hvL'In, fun h => hvL'Fresh (h ▸ hSock1Rem1),
        fun j h => hvL'Fresh (h ▸ hIdIRem1 j), by
          rw [hIncVL']
          refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, fun h => by
            obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h; cases heq⟩)
          rw [hD0IncS0]
          refine (mem_embedModes _ _).mpr (Finset.mem_union_right _ ?_)
          unfold batchLeftModes; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))⟩)
      (fun e he hNoI => by
        rw [hD1IncSock1, hD0IncS1] at he
        obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp he
        change m ∈ (A.inSockets 1).map (batchBaseEmbed M sL sI sR) ∪ batchRightModes M sL sI sR at hm
        rcases Finset.mem_union.mp hm with hA | hB
        · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp hA
          have heCore : Sum.inl e₀ ∈ R_A.core.modes :=
            R_A.core.boundary_sub (R_A.core_boundary ▸ (mem_embedModes _ _).mpr (A.inSocket_sub_allModes 1 he₀))
          obtain ⟨u, huC, hui⟩ := R_A.core.nondegenerate (.inl e₀) heCore
          refine Or.inr ⟨u, hVerts1 ▸ Finset.mem_insert_of_mem (hCoreRem1 u huC),
            fun h => by
              have := hLtFresh _ (hCoreSubC huC)
              dsimp [SocketedMultilinearMap.Realization.sockVert] at h; omega,
            fun j h => by have := R_A.core.lt_freshVert huC; dsimp [idI] at h; omega, ?_⟩
          rw [hIncRem1 u (hCoreRem1 u huC), hD0IncCore u huC]; exact Finset.mem_map.mpr ⟨.inl e₀, hui, rfl⟩
        · unfold batchRightModes at hB
          rcases Finset.mem_union.mp hB with hI | hR
          · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hI; exact absurd rfl (hNoI b)
          · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hR
            refine Or.inr ⟨idR c, hVerts1 ▸ Finset.mem_insert_of_mem (hIdRRem1 c),
              fun h => by have := hLtFresh _ (hIdRC c); dsimp [SocketedMultilinearMap.Realization.sockVert] at h; omega,
              fun j h => by dsimp [idR, idI] at h; omega, ?_⟩
            rw [hIncRem1 _ (hIdRRem1 c), hD0IncR c]; exact Finset.mem_insert_self _ _)
  -- Step 3: contract `idR` into `vI'` in `D₂`
  have hvL'Rem2 : vL' ∈ D₁.verts \ insert (R_B.sockVert 1) (Finset.univ.image idI) :=
    Finset.mem_sdiff.mpr ⟨hvL'In, fun h => by
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hvL'Fresh (h1 ▸ hSock1Rem1)
      · obtain ⟨b, _, heq⟩ := Finset.mem_image.mp h2; exact hvL'Fresh (heq ▸ hIdIRem1 b)⟩
  have hCoreRem2 : ∀ u ∈ R_A.core.verts, u ∈ D₁.verts \ insert (R_B.sockVert 1) (Finset.univ.image idI) :=
    fun u hu => Finset.mem_sdiff.mpr ⟨hVerts1 ▸ Finset.mem_insert_of_mem (hCoreRem1 u hu), fun h => by
      rcases Finset.mem_insert.mp h with h1 | h2
      · have := hLtFresh _ (hCoreSubC hu); dsimp [SocketedMultilinearMap.Realization.sockVert] at h1; omega
      · obtain ⟨b, _, heq⟩ := Finset.mem_image.mp h2; have := R_A.core.lt_freshVert hu; dsimp [idI] at heq; omega⟩
  have hIdRRem2 : ∀ c : Fin sR, idR c ∈ D₁.verts \ insert (R_B.sockVert 1) (Finset.univ.image idI) :=
    fun c => Finset.mem_sdiff.mpr ⟨hVerts1 ▸ Finset.mem_insert_of_mem (hIdRRem1 c), fun h => by
      rcases Finset.mem_insert.mp h with h1 | h2
      · have := hLtFresh _ (hIdRC c); dsimp [SocketedMultilinearMap.Realization.sockVert] at h1; omega
      · obtain ⟨b, _, heq⟩ := Finset.mem_image.mp h2; dsimp [idR, idI] at heq; omega⟩
  have hD2VertCases : ∀ z ∈ D₂.verts, z = vI' ∨ z = vL' ∨ z ∈ R_A.core.verts ∨ ∃ c : Fin sR, z = idR c := by
    intro z hz
    rw [hVerts2] at hz
    rcases Finset.mem_insert.mp hz with rfl | hzRem
    · exact Or.inl rfl
    · obtain ⟨hz1, hnot⟩ := Finset.mem_sdiff.mp hzRem
      rcases hD1VertCases z hz1 with rfl | hzC | ⟨b, rfl⟩ | ⟨c, rfl⟩ | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl hzC))
      · exact absurd (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))) hnot
      · exact Or.inr (Or.inr (Or.inr ⟨c, rfl⟩))
      · exact absurd (Finset.mem_insert_self _ _) hnot
  have hVolVI' : J_ext'.modeVol (D₂.inc vI') = q ^ (sI + sR) * J.modeVol (A.inSockets 1) := by
    rw [hIncVI', hD1IncSock1]
    have hDisjU : Disjoint (D0.inc (R_B.sockVert 1) \ Finset.univ.image fun b : Fin sI => bIMode b 1)
        (Finset.univ.image fun b : Fin sI => bIMode b 0) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        have h1' := (Finset.mem_sdiff.mp h1).1
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h2
        rw [hD0IncS1] at h1'
        have hm := (mem_embedModes _ _).mp h1'; simp [batchBilinearMap, batchRightModes, batchBaseEmbed] at hm
    have hSubOld : (Finset.univ.image fun b : Fin sI => bIMode (M := M) (sL := sL) (sR := sR) b 1) ⊆
        D0.inc (R_B.sockVert 1) := by
      intro x hx; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
      rw [hD0IncS1]
      exact (mem_embedModes _ _).mpr (Finset.mem_union_right _
        (by unfold batchRightModes; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))))
    have hSplit0 : D0.inc (R_B.sockVert 1) =
        (D0.inc (R_B.sockVert 1) \ Finset.univ.image fun b : Fin sI => bIMode b 1) ∪
          Finset.univ.image fun b : Fin sI => bIMode b 1 := (Finset.sdiff_union_of_subset hSubOld).symm
    have hEqImg : J_ext'.modeVol (Finset.univ.image fun b : Fin sI => bIMode (M := M) (sL := sL) (sR := sR) b 0) =
        J_ext'.modeVol (Finset.univ.image fun b : Fin sI => bIMode (M := M) (sL := sL) (sR := sR) b 1) := by
      unfold ModeTyping.modeVol
      rw [Finset.prod_image (fun _ _ _ _ h => by cases h; rfl),
        Finset.prod_image (fun _ _ _ _ h => by cases h; rfl)]
      rfl
    rw [J_ext'.modeVol_union_disjoint hDisjU, hEqImg, ← J_ext'.modeVol_union_disjoint Finset.sdiff_disjoint,
      ← hSplit0, hVol1]
  obtain ⟨D₃, vR', wrapR, hCostR, _, hvR'In, hvR'Fresh, hVerts3, hIncRem3, hIncVR', hModes3, hBnd3⟩ :=
    contractIdBatch q sR D₂ vI' idR (fun c => bRMode c 0) (fun c => bRMode c 1)
      hvI'In (fun _ _ h => Fin.ext (by dsimp [idR] at h; omega))
      (fun c => ⟨hVerts2 ▸ Finset.mem_insert_of_mem (hIdRRem2 c),
        fun h => hvI'Fresh (h ▸ hIdRRem2 c)⟩)
      (fun _ _ h => by cases h; rfl) (fun _ _ h => by cases h; rfl)
      (fun _ => ⟨rfl, rfl⟩)
      (fun c => by
        rw [hIncVI', hD1IncSock1]
        refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, fun h => by
          obtain ⟨b, _, heq⟩ := Finset.mem_image.mp h; cases heq⟩)
        rw [hD0IncS1]
        exact (mem_embedModes _ _).mpr (Finset.mem_union_right _
          (by unfold batchRightModes; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))))
      (fun c h => by
        rw [hIncVI', hD1IncSock1] at h
        rcases Finset.mem_union.mp h with h1 | h2
        · have h1' := (Finset.mem_sdiff.mp h1).1
          rw [hD0IncS1] at h1'
          have hm := (mem_embedModes _ _).mp h1'; simp [batchBilinearMap, batchRightModes, batchBaseEmbed] at hm
        · obtain ⟨b, _, heq⟩ := Finset.mem_image.mp h2; cases heq)
      (fun _ _ h => by cases h)
      (fun c h => by
        rw [hBnd2, hBnd1] at h; have hm := (mem_embedModes _ _).mp h
        simp [batchBilinearMap, batchOutModes, batchBaseEmbed] at hm)
      (fun c => by rw [hIncRem2 _ (hIdRRem2 c), hIncRem1 _ (hIdRRem1 c), hD0IncR c])
      (fun c z hz hzvI hzc hzi => by
        rcases hD2VertCases z hz with rfl | rfl | hzC | ⟨c', rfl⟩
        · exact hzvI rfl
        · rw [hIncRem2 _ hvL'Rem2, hIncVL'] at hzi
          rcases Finset.mem_union.mp hzi with h1 | h2
          · have h1' := (Finset.mem_sdiff.mp h1).1
            rw [hD0IncS0] at h1'
            have hm := (mem_embedModes _ _).mp h1'; simp [batchBilinearMap, batchLeftModes, batchBaseEmbed] at hm
          · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h2; cases heq
        · rw [hIncRem2 z (hCoreRem2 z hzC), hIncRem1 z (hCoreRem1 z hzC), hD0IncCore z hzC] at hzi
          obtain ⟨e, _, heq⟩ := Finset.mem_map.mp hzi; cases e <;> cases heq
        · rw [hIncRem2 _ (hIdRRem2 c'), hIncRem1 _ (hIdRRem1 c'), hD0IncR c'] at hzi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzi
          rcases hzi with h1 | h2
          · cases h1; exact hzc rfl
          · cases h2)
      (fun c => Or.inl (by
        rw [hBnd2, hBnd1]
        exact (mem_embedModes _ _).mpr (Finset.mem_union_right _
          (by unfold batchOutModes; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))))))
      (fun e he hNoR => by
        rw [hIncVI', hD1IncSock1] at he
        rcases Finset.mem_union.mp he with h1 | h2
        · obtain ⟨he1, hnotI⟩ := Finset.mem_sdiff.mp h1
          rw [hD0IncS1] at he1
          obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp he1
          change m ∈ (A.inSockets 1).map (batchBaseEmbed M sL sI sR) ∪ batchRightModes M sL sI sR at hm
          rcases Finset.mem_union.mp hm with hA | hB
          · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp hA
            have heCore : Sum.inl e₀ ∈ R_A.core.modes :=
              R_A.core.boundary_sub (R_A.core_boundary ▸ (mem_embedModes _ _).mpr (A.inSocket_sub_allModes 1 he₀))
            obtain ⟨u, huC, hui⟩ := R_A.core.nondegenerate (.inl e₀) heCore
            refine Or.inr ⟨u, hVerts2 ▸ Finset.mem_insert_of_mem (hCoreRem2 u huC),
              fun h => hvI'Fresh (h ▸ hCoreRem2 u huC),
              fun j h => by have := R_A.core.lt_freshVert huC; dsimp [idR] at h; omega, ?_⟩
            rw [hIncRem2 u (hCoreRem2 u huC), hIncRem1 u (hCoreRem1 u huC), hD0IncCore u huC]
            exact Finset.mem_map.mpr ⟨.inl e₀, hui, rfl⟩
          · unfold batchRightModes at hB
            rcases Finset.mem_union.mp hB with hI | hR
            · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hI
              exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ b)) hnotI
            · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hR
              exact absurd rfl (hNoR c)
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h2
          refine Or.inr ⟨vL', hVerts2 ▸ Finset.mem_insert_of_mem hvL'Rem2,
            fun h => hvI'Fresh (h ▸ hvL'Rem2),
            fun j h => hvL'Fresh (h ▸ hIdRRem1 j), ?_⟩
          rw [hIncRem2 _ hvL'Rem2, hIncVL']
          refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, fun h => by
            obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h; cases heq⟩)
          rw [hD0IncS0]
          exact (mem_embedModes _ _).mpr (Finset.mem_union_right _
            (by unfold batchLeftModes; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))))
  -- Step 4: replay an optimal execution of `R_A.net` on `D₃` with passive modes `P`
  have hvL'Rem3 : vL' ∈ D₂.verts \ insert vI' (Finset.univ.image idR) :=
    Finset.mem_sdiff.mpr ⟨hVerts2 ▸ Finset.mem_insert_of_mem hvL'Rem2, fun h => by
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hvI'Fresh (h1.symm ▸ hvL'Rem2)
      · obtain ⟨c, _, heq⟩ := Finset.mem_image.mp h2; exact hvL'Fresh (heq ▸ hIdRRem1 c)⟩
  have hCoreRem3 : ∀ u ∈ R_A.core.verts, u ∈ D₂.verts \ insert vI' (Finset.univ.image idR) :=
    fun u hu => Finset.mem_sdiff.mpr ⟨hVerts2 ▸ Finset.mem_insert_of_mem (hCoreRem2 u hu), fun h => by
      rcases Finset.mem_insert.mp h with h1 | h2
      · exact hvI'Fresh (h1.symm ▸ hCoreRem2 u hu)
      · obtain ⟨c, _, heq⟩ := Finset.mem_image.mp h2; have := R_A.core.lt_freshVert hu; dsimp [idR] at heq; omega⟩
  have hD3VertsEq : D₃.verts = insert vR' (insert vL' R_A.core.verts) := by
    ext z
    rw [hVerts3]
    simp only [Finset.mem_insert, Finset.mem_sdiff]
    constructor
    · rintro (rfl | ⟨hz2, hnot⟩)
      · exact Or.inl rfl
      · rcases hD2VertCases z hz2 with rfl | rfl | hzC | ⟨c, rfl⟩
        · exact absurd (Or.inl rfl) hnot
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hzC)
        · exact absurd (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ c))) hnot
    · rintro (rfl | rfl | hzC)
      · exact Or.inl rfl
      · exact Or.inr ⟨(Finset.mem_sdiff.mp hvL'Rem3).1,
          fun h => (Finset.mem_sdiff.mp hvL'Rem3).2 (Finset.mem_insert.mpr h)⟩
      · exact Or.inr ⟨(Finset.mem_sdiff.mp (hCoreRem3 z hzC)).1,
          fun h => (Finset.mem_sdiff.mp (hCoreRem3 z hzC)).2 (Finset.mem_insert.mpr h)⟩
  have hvR'NeVL' : vR' ≠ vL' := fun h => hvR'Fresh (h ▸ hvL'Rem3)
  have hvR'NotC : ∀ u ∈ R_A.core.verts, vR' ≠ u := fun u hu h => hvR'Fresh (h ▸ hCoreRem3 u hu)
  have hvL'NotC : ∀ u ∈ R_A.core.verts, vL' ≠ u := fun u hu h => hvL'Fresh (h ▸ hCoreRem1 u hu)
  let P : Finset (BatchMode M sL sI sR ⊕ Nat) :=
    ((Finset.univ : Finset (Fin sL)).image fun a => bLMode a 1) ∪
    ((Finset.univ : Finset (Fin sI)).image fun b => bIMode b 0) ∪
    ((Finset.univ : Finset (Fin sR)).image fun c => bRMode c 1)
  have hVolP : J_ext'.modeVol P = q ^ (sL + sI + sR) := by
    have hD1 : Disjoint ((Finset.univ : Finset (Fin sL)).image fun a => bLMode (M := M) (sI := sI) (sR := sR) a 1)
        ((Finset.univ : Finset (Fin sI)).image fun b => bIMode b 0) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨b, _, h⟩ := Finset.mem_image.mp h2; cases h
    have hD2 : Disjoint (((Finset.univ : Finset (Fin sL)).image fun a => bLMode (M := M) (sI := sI) (sR := sR) a 1) ∪
        ((Finset.univ : Finset (Fin sI)).image fun b => bIMode b 0))
        ((Finset.univ : Finset (Fin sR)).image fun c => bRMode c 1) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h2
        rcases Finset.mem_union.mp h1 with hL | hI
        · obtain ⟨a, _, h⟩ := Finset.mem_image.mp hL; cases h
        · obtain ⟨b, _, h⟩ := Finset.mem_image.mp hI; cases h
    rw [J_ext'.modeVol_union_disjoint hD2, J_ext'.modeVol_union_disjoint hD1, Nat.pow_add, Nat.pow_add]
    congr 1; congr 1
    · unfold ModeTyping.modeVol; rw [Finset.prod_image (fun _ _ _ _ h => by cases h; rfl)]
      exact (Finset.prod_const q).trans (by simp)
    · unfold ModeTyping.modeVol; rw [Finset.prod_image (fun _ _ _ _ h => by cases h; rfl)]
      exact (Finset.prod_const q).trans (by simp)
    · unfold ModeTyping.modeVol; rw [Finset.prod_image (fun _ _ _ _ h => by cases h; rfl)]
      exact (Finset.prod_const q).trans (by simp)
  let φ : Nat → Nat := fun u =>
    if u = R_A.sockVert 0 then vL'
    else if u = R_A.sockVert 1 then vR'
    else u
  have hANetVerts : R_A.net.verts = insert (R_A.sockVert 1) (insert (R_A.sockVert 0) R_A.core.verts) := by
    ext u
    change u ∈ R_A.core.verts ∪ R_A.sockVertSet ↔ _
    simp only [Finset.mem_union, SocketedMultilinearMap.Realization.sockVertSet, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro (hu | ⟨s, rfl⟩)
      · exact Or.inr (Or.inr hu)
      · fin_cases s; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · rintro (rfl | rfl | hu)
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inl hu
  have hSock0NotC : R_A.sockVert 0 ∉ R_A.core.verts := fun h => by
    have hlt := R_A.core.lt_freshVert h; dsimp [SocketedMultilinearMap.Realization.sockVert] at hlt; omega
  have hSock1NotC : R_A.sockVert 1 ∉ R_A.core.verts := fun h => by
    have hlt := R_A.core.lt_freshVert h; dsimp [SocketedMultilinearMap.Realization.sockVert] at hlt; omega
  have hSock01Ne : R_A.sockVert 0 ≠ R_A.sockVert 1 := fun h => by
    dsimp [SocketedMultilinearMap.Realization.sockVert] at h; omega
  have hD3IncVL' : D₃.inc vL' =
      (R_A.net.inc (R_A.sockVert 0)).map ι ∪
        (((Finset.univ : Finset (Fin sL)).image fun a => bLMode a 1) ∪
         ((Finset.univ : Finset (Fin sI)).image fun b => bIMode b 0)) := by
    rw [hIncRem3 _ hvL'Rem3, hIncRem2 _ hvL'Rem2, hIncVL', hD0IncS0,
      SocketedMultilinearMap.Realization.net, R_A.netWith_inc_sockVert _ 0]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_map, Finset.mem_image,
      Finset.mem_univ, true_and, embedModes, batchLeftModes]
    constructor
    · rintro (⟨⟨m, hm, rfl⟩, hnotL⟩ | ⟨a, rfl⟩)
      · change m ∈ (A.inSockets 0).map (batchBaseEmbed M sL sI sR) ∪ _ at hm
        rcases Finset.mem_union.mp hm with hA | hB
        · obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hA
          exact Or.inl ⟨.inl e, ⟨e, he, rfl⟩, rfl⟩
        · rcases Finset.mem_union.mp hB with hL | hI
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hL; exact absurd ⟨a, rfl⟩ hnotL
          · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hI; exact Or.inr (Or.inr ⟨b, rfl⟩)
      · exact Or.inr (Or.inl ⟨a, rfl⟩)
    · rintro (⟨_, ⟨e, he, rfl⟩, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩)
      · refine Or.inl ⟨⟨.base e, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e, he, rfl⟩), rfl⟩, ?_⟩
        rintro ⟨a, h⟩; cases h
      · exact Or.inr ⟨a, rfl⟩
      · refine Or.inl ⟨⟨.inner b 0, Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))), rfl⟩, ?_⟩
        rintro ⟨a, h⟩; cases h
  have hD3IncVR' : D₃.inc vR' =
      (R_A.net.inc (R_A.sockVert 1)).map ι ∪
        (((Finset.univ : Finset (Fin sI)).image fun b => bIMode b 0) ∪
         ((Finset.univ : Finset (Fin sR)).image fun c => bRMode c 1)) := by
    rw [hIncVR', hIncVI', hD1IncSock1, hD0IncS1,
      SocketedMultilinearMap.Realization.net, R_A.netWith_inc_sockVert _ 1]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_map, Finset.mem_image,
      Finset.mem_univ, true_and, embedModes, batchRightModes]
    constructor
    · rintro (⟨⟨⟨m, hm, rfl⟩, hnotI⟩ | ⟨b, rfl⟩, hnotR⟩ | ⟨c, rfl⟩)
      · change m ∈ (A.inSockets 1).map (batchBaseEmbed M sL sI sR) ∪ _ at hm
        rcases Finset.mem_union.mp hm with hA | hB
        · obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hA
          exact Or.inl ⟨.inl e, ⟨e, he, rfl⟩, rfl⟩
        · rcases Finset.mem_union.mp hB with hI | hR
          · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hI; exact absurd ⟨b, rfl⟩ hnotI
          · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hR; exact absurd ⟨c, rfl⟩ hnotR
      · exact Or.inr (Or.inl ⟨b, rfl⟩)
      · exact Or.inr (Or.inr ⟨c, rfl⟩)
    · rintro (⟨_, ⟨e, he, rfl⟩, rfl⟩ | ⟨b, rfl⟩ | ⟨c, rfl⟩)
      · refine Or.inl ⟨Or.inl ⟨⟨.base e, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨e, he, rfl⟩), rfl⟩,
          fun ⟨b, h⟩ => by cases h⟩, fun ⟨c, h⟩ => by cases h⟩
      · exact Or.inl ⟨Or.inr ⟨b, rfl⟩, fun ⟨c, h⟩ => by cases h⟩
      · exact Or.inr ⟨c, rfl⟩
  have hD3ModesEq : D₃.modes = R_A.net.modes.map ι ∪ P := by
    rw [hModes3, hModes2, hModes1]
    have hM0 : D0.modes = R_A.net.modes.map ι ∪ embedModes (batchAllAddedModes M sL sI sR) := rfl
    rw [hM0]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map, Finset.mem_image,
      Finset.mem_univ, true_and, P, embedModes, batchAllAddedModes, batchLeftModes,
      batchRightModes, batchOutModes]
    constructor
    · rintro ⟨⟨⟨⟨e, he, rfl⟩ | ⟨m, hm, rfl⟩, hnotL⟩, hnotI⟩, hnotR⟩
      · exact Or.inl ⟨e, he, rfl⟩
      · rcases hm with ((⟨a, rfl⟩ | ⟨b, rfl⟩) | (⟨b, rfl⟩ | ⟨c, rfl⟩)) | (⟨a, rfl⟩ | ⟨c, rfl⟩)
        · exact absurd ⟨a, rfl⟩ hnotL
        · exact Or.inr (Or.inl (Or.inr ⟨b, rfl⟩))
        · exact absurd ⟨b, rfl⟩ hnotI
        · exact absurd ⟨c, rfl⟩ hnotR
        · exact Or.inr (Or.inl (Or.inl ⟨a, rfl⟩))
        · exact Or.inr (Or.inr ⟨c, rfl⟩)
    · rintro (⟨e, he, rfl⟩ | ((⟨a, rfl⟩ | ⟨b, rfl⟩) | ⟨c, rfl⟩))
      · exact ⟨⟨⟨Or.inl ⟨e, he, rfl⟩, fun ⟨a, h⟩ => by cases e <;> cases h⟩,
          fun ⟨b, h⟩ => by cases e <;> cases h⟩, fun ⟨c, h⟩ => by cases e <;> cases h⟩
      · exact ⟨⟨⟨Or.inr ⟨.leftOut a 1, Or.inr (Or.inl ⟨a, rfl⟩), rfl⟩, fun ⟨_, h⟩ => by cases h⟩,
          fun ⟨_, h⟩ => by cases h⟩, fun ⟨_, h⟩ => by cases h⟩
      · exact ⟨⟨⟨Or.inr ⟨.inner b 0, Or.inl (Or.inl (Or.inr ⟨b, rfl⟩)), rfl⟩, fun ⟨_, h⟩ => by cases h⟩,
          fun ⟨_, h⟩ => by cases h⟩, fun ⟨_, h⟩ => by cases h⟩
      · exact ⟨⟨⟨Or.inr ⟨.rightOut c 1, Or.inr (Or.inr ⟨c, rfl⟩), rfl⟩, fun ⟨_, h⟩ => by cases h⟩,
          fun ⟨_, h⟩ => by cases h⟩, fun ⟨_, h⟩ => by cases h⟩
  obtain ⟨E_A, hE_A⟩ := R_A.net.exists_minCost_exec (R_A.netWith_verts_nonempty _)
  obtain ⟨E₃, hE₃⟩ := replayExec_with_passive_modes (J₁ := J.extendNat R_A.auxLen R_A.auxLen_pos)
    (J₂ := J_ext') ι (fun e => by cases e <;> rfl) P
    (fun e h => by
      simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h
      rcases h with (⟨a, h⟩ | ⟨b, h⟩) | ⟨c, h⟩ <;> cases e <;> cases h)
    E_A D₃ φ
    (fun u hu v hv heq => by
      rw [hANetVerts] at hu hv
      rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
      · rfl
      · rcases Finset.mem_insert.mp hv' with rfl | hvC
        · simp only [φ, hSock01Ne.symm, ↓reduceIte] at heq; exact absurd heq hvR'NeVL'
        · have hv0 : v ≠ R_A.sockVert 0 := fun h => hSock0NotC (h ▸ hvC)
          have hv1 : v ≠ R_A.sockVert 1 := fun h => hSock1NotC (h ▸ hvC)
          simp only [φ, hSock01Ne.symm, hv0, hv1, ↓reduceIte] at heq; exact absurd heq (hvR'NotC v hvC)
      · rcases Finset.mem_insert.mp hu' with rfl | huC
        · simp only [φ, hSock01Ne.symm, ↓reduceIte] at heq; exact absurd heq.symm hvR'NeVL'
        · have hu0 : u ≠ R_A.sockVert 0 := fun h => hSock0NotC (h ▸ huC)
          have hu1 : u ≠ R_A.sockVert 1 := fun h => hSock1NotC (h ▸ huC)
          simp only [φ, hSock01Ne.symm, hu0, hu1, ↓reduceIte] at heq; exact absurd heq.symm (hvR'NotC u huC)
      · rcases Finset.mem_insert.mp hu' with rfl | huC <;> rcases Finset.mem_insert.mp hv' with rfl | hvC
        · rfl
        · have hv0 : v ≠ R_A.sockVert 0 := fun h => hSock0NotC (h ▸ hvC)
          have hv1 : v ≠ R_A.sockVert 1 := fun h => hSock1NotC (h ▸ hvC)
          simp only [φ, hv0, hv1, ↓reduceIte] at heq; exact absurd heq (hvL'NotC v hvC)
        · have hu0 : u ≠ R_A.sockVert 0 := fun h => hSock0NotC (h ▸ huC)
          have hu1 : u ≠ R_A.sockVert 1 := fun h => hSock1NotC (h ▸ huC)
          simp only [φ, hu0, hu1, ↓reduceIte] at heq; exact absurd heq.symm (hvL'NotC u huC)
        · have hu0 : u ≠ R_A.sockVert 0 := fun h => hSock0NotC (h ▸ huC)
          have hu1 : u ≠ R_A.sockVert 1 := fun h => hSock1NotC (h ▸ huC)
          have hv0 : v ≠ R_A.sockVert 0 := fun h => hSock0NotC (h ▸ hvC)
          have hv1 : v ≠ R_A.sockVert 1 := fun h => hSock1NotC (h ▸ hvC)
          simp only [φ, hu0, hu1, hv0, hv1, ↓reduceIte] at heq; exact heq)
    (by
      rw [hD3VertsEq, hANetVerts, Finset.image_insert, Finset.image_insert]
      simp only [φ, hSock01Ne.symm, ↓reduceIte]
      congr 2; ext z; simp only [Finset.mem_image]
      constructor
      · intro hz
        refine ⟨z, hz, ?_⟩
        have h0 : z ≠ R_A.sockVert 0 := fun h => hSock0NotC (h ▸ hz)
        have h1 : z ≠ R_A.sockVert 1 := fun h => hSock1NotC (h ▸ hz)
        simp only [h0, h1, ↓reduceIte]
      · rintro ⟨u, hu, rfl⟩
        have h0 : u ≠ R_A.sockVert 0 := fun h => hSock0NotC (h ▸ hu)
        have h1 : u ≠ R_A.sockVert 1 := fun h => hSock1NotC (h ▸ hu)
        simp only [h0, h1, ↓reduceIte]; exact hu)
    (hD3ModesEq ▸ Finset.subset_union_left)
    (hD3ModesEq ▸ Finset.Subset.refl _)
    (fun e _ => by
      rw [hBnd3, hBnd2, hBnd1]
      cases e with
      | inr k =>
          change Sum.inr k ∈ embedModes (batchBilinearMap A q hq sL sI sR).outSocket ↔
            Sum.inr k ∈ embedModes A.outSocket
          simp only [embedModes, Finset.mem_map]; constructor <;> rintro ⟨_, _, h⟩ <;> cases h
      | inl m =>
          change Sum.inl (BatchMode.base m) ∈ embedModes (batchBilinearMap A q hq sL sI sR).outSocket ↔
            Sum.inl m ∈ embedModes A.outSocket
          simp only [mem_embedModes]
          change BatchMode.base m ∈ A.outSocket.map (batchBaseEmbed M sL sI sR) ∪ batchOutModes M sL sI sR ↔ _
          simp only [Finset.mem_union, Finset.mem_map, batchOutModes, batchBaseEmbed,
            Function.Embedding.coeFn_mk, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨a, ha, h⟩ | (⟨_, h⟩ | ⟨_, h⟩))
            · cases h; exact ha
            · cases h
            · cases h
          · intro hm; exact Or.inl ⟨m, hm, rfl⟩)
    (fun v hv e => by
      rw [hANetVerts] at hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · simp only [φ, hSock01Ne.symm, ↓reduceIte, hD3IncVR', Finset.mem_union, Finset.mem_map,
          Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨e', he', heq⟩ | (⟨b, h⟩ | ⟨c, h⟩))
          · exact (ι.injective heq) ▸ he'
          · cases e <;> cases h
          · cases e <;> cases h
        · intro he; exact Or.inl ⟨e, he, rfl⟩
      · rcases Finset.mem_insert.mp hv' with rfl | hvC
        · simp only [φ, ↓reduceIte, hD3IncVL', Finset.mem_union, Finset.mem_map,
            Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨e', he', heq⟩ | (⟨a, h⟩ | ⟨b, h⟩))
            · exact (ι.injective heq) ▸ he'
            · cases e <;> cases h
            · cases e <;> cases h
          · intro he; exact Or.inl ⟨e, he, rfl⟩
        · have hv0 : v ≠ R_A.sockVert 0 := fun h => hSock0NotC (h ▸ hvC)
          have hv1 : v ≠ R_A.sockVert 1 := fun h => hSock1NotC (h ▸ hvC)
          simp only [φ, hv0, hv1, ↓reduceIte]
          rw [hIncRem3 v (hCoreRem3 v hvC), hIncRem2 v (hCoreRem2 v hvC),
            hIncRem1 v (hCoreRem1 v hvC), hD0IncCore v hvC]
          have hIncA : R_A.net.inc v = R_A.core.inc v := by
            change (if v ∈ R_A.core.verts then R_A.core.inc v else _) = _; simp only [hvC, ↓reduceIte]
          rw [hIncA]; exact Finset.mem_map' ι)
    (fun v hv => by
      rw [hANetVerts] at hv
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · simp only [φ, hSock01Ne.symm, ↓reduceIte, hD3IncVR']
        refine Finset.union_subset_union_right ?_
        intro x hx; rcases Finset.mem_union.mp hx with hI | hR
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hI)
        · exact Finset.mem_union_right _ hR
      · rcases Finset.mem_insert.mp hv' with rfl | hvC
        · simp only [φ, ↓reduceIte, hD3IncVL']
          exact Finset.union_subset_union_right Finset.subset_union_left
        · have hv0 : v ≠ R_A.sockVert 0 := fun h => hSock0NotC (h ▸ hvC)
          have hv1 : v ≠ R_A.sockVert 1 := fun h => hSock1NotC (h ▸ hvC)
          simp only [φ, hv0, hv1, ↓reduceIte]
          rw [hIncRem3 v (hCoreRem3 v hvC), hIncRem2 v (hCoreRem2 v hvC),
            hIncRem1 v (hCoreRem1 v hvC), hD0IncCore v hvC]
          have hIncA : R_A.net.inc v = R_A.core.inc v := by
            change (if v ∈ R_A.core.verts then R_A.core.inc v else _) = _; simp only [hvC, ↓reduceIte]
          rw [hIncA]; exact Finset.subset_union_left)
    (fun p hp ⟨_, hpNB, hpCard⟩ => by
      simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with (⟨a, rfl⟩ | ⟨b, rfl⟩) | ⟨c, rfl⟩
      · exact hpNB (by
          rw [hBnd3, hBnd2, hBnd1]
          exact (mem_embedModes _ _).mpr (Finset.mem_union_right _
            (by unfold batchOutModes; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))))
      · have h1 : vL' ∈ D₃.incVerts (bIMode b 0) := by
          rw [HyperTensorNet.mem_incVerts, hD3VertsEq, hD3IncVL']
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))⟩
        have h2 : vR' ∈ D₃.incVerts (bIMode b 0) := by
          rw [HyperTensorNet.mem_incVerts, hD3VertsEq, hD3IncVR']
          exact ⟨Finset.mem_insert_self _ _,
            Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))⟩
        have hge2 : 2 ≤ (D₃.incVerts (bIMode b 0)).card :=
          Finset.one_lt_card.mpr ⟨vL', h1, vR', h2, hvR'NeVL'.symm⟩
        have hEq1 : (D₃.incVerts (bIMode b 0)).card = 1 := hpCard
        omega
      · exact hpNB (by
          rw [hBnd3, hBnd2, hBnd1]
          exact (mem_embedModes _ _).mpr (Finset.mem_union_right _
            (by unfold batchOutModes; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))))))
  -- Combine all four cost bounds
  have hFinal : D0.netCost ≤ (wrapL (wrapI (wrapR E₃))).cost :=
    D0.netCost_le_of_exec (R_B.netWith_verts_nonempty _) _
  have hL : (wrapL (wrapI (wrapR E₃))).cost ≤
      max (if sL = 0 then 0 else q * J_ext'.modeVol (D0.inc (R_B.sockVert 0))) (wrapI (wrapR E₃)).cost :=
    hCostL (wrapI (wrapR E₃))
  have hI : (wrapI (wrapR E₃)).cost ≤
      max (if sI = 0 then 0 else q * J_ext'.modeVol (D₁.inc (R_B.sockVert 1))) (wrapR E₃).cost :=
    hCostI (wrapR E₃)
  have hR : (wrapR E₃).cost ≤
      max (if sR = 0 then 0 else q * J_ext'.modeVol (D₂.inc vI')) E₃.cost :=
    hCostR E₃
  rw [hVol0] at hL
  rw [hD1IncSock1, hVol1] at hI
  rw [hVolVI'] at hR
  rw [hVolP, hE_A] at hE₃
  have hIR : max (if sI = 0 then 0 else q * (q ^ (sI + sR) * J.modeVol (A.inSockets 1)))
      (if sR = 0 then 0 else q * (q ^ (sI + sR) * J.modeVol (A.inSockets 1))) ≤
      (if sI + sR = 0 then 0 else q * (q ^ (sI + sR) * J.modeVol (A.inSockets 1))) := by
    split_ifs <;> omega
  exact le_trans hFinal (le_trans hL (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans hI (max_le (le_trans (le_trans (le_max_left _ _) hIR) (le_trans (le_max_right _ _) (le_max_left _ _)))
      (le_trans hR (max_le (le_trans (le_trans (le_max_right _ _) hIR) (le_trans (le_max_right _ _) (le_max_left _ _)))
        (le_trans hE₃ (le_max_right _ _))))))))

/-- Exact volume `q ^ (2 * k)` of either input socket of `(matMulSocketMap R q q q).kroneckerPow k`. -/
theorem matMul_kroneckerPow_inSocket_vol (R : Type) [CommRing R] (q : Nat) (hq1 : 1 ≤ q)
    (k : Nat) (s : Fin 2) :
    ((matMulModeTyping q q q hq1 hq1 hq1).replicate k).modeVol
      (((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow k).inSockets s) = q ^ (2 * k) := by
  have hs : (matMulModeTyping q q q hq1 hq1 hq1).modeVol
      ((matMulSocketMap R q q q hq1 hq1 hq1).inSockets s) = q * q := by
    fin_cases s <;> (unfold ModeTyping.modeVol matMulSocketMap matMulModeTyping; rw [Finset.prod_pair (by decide)]; rfl)
  change ((matMulModeTyping q q q hq1 hq1 hq1).replicate k).modeVol
    ((Finset.univ : Finset (Fin k)) ×ˢ (matMulSocketMap R q q q hq1 hq1 hq1).inSockets s) = _
  rw [ModeTyping.modeVol_replicate_univ_product, hs, ← Nat.pow_two, ← Nat.pow_mul]

/-- **Parametric `Lemma 5.4(i)` (`⟨n, r, n⟩` with `n = q^k`, `r = q^{k + s}`):**
over every `[CommRing R]` and every bilinear decomposition `B : BilinearDecomp R (matMulTensor R q q q) d`
(`q ≥ 2, q^2 ≤ d`), multiplying `n × r` by `r × n` has `mapCost ≤ q^s * (q * q * d^k)` (matching
`O(n^{ω₀ - 1} r)`), AND for `s ≥ 1` the `I_q` identity-matrix contraction with `Y` has **exact
nonzero step cost** `q * (q^k * q^{k + s}) = q * n * r > 0` (`[AKK19-E4]`). -/
theorem rectMatMul_lemma5_4_i {R : Type} [CommRing R] {q d : Nat}
    (hq : 2 ≤ q) (hd : q * q ≤ d)
    (B : BilinearDecomp R (matMulTensor R q q q) d) (k s : Nat) (hk : 1 ≤ k) :
    let hq1 : 1 ≤ q := by omega
    let A_sq := (matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow k
    let A_rect := batchBilinearMap A_sq q hq1 0 s 0
    A_rect.mapCost ≤ q ^ s * (q * q * d ^ k) ∧
    (0 < s →
      let R_sq := ((multilinearRankDecomp_of_matMulBilinear hq1 hq1 hq1 B).starRealization
        (by omega) (by nlinarith)).kroneckerPow k hk
      let R_rect := batchBilinearRealization R_sq q hq1 0 s 0
      R_rect.net.stepCost {R_rect.sockVert 1, R_sq.core.freshVert} = q * (q ^ k * q ^ (k + s)) ∧
      0 < R_rect.net.stepCost {R_rect.sockVert 1, R_sq.core.freshVert}) := by
  intro hq1 A_sq A_rect
  have hSqMapCost : A_sq.mapCost ≤ q * q * d ^ k :=
    (squareMatMul_kroneckerPow_cost_le hq hd B k hk).1
  have hVolIn1 := matMul_kroneckerPow_inSocket_vol R q hq1 k 1
  constructor
  · obtain ⟨R_sq, hR_sq⟩ := A_sq.exists_minCost_realization
    let R_rect := batchBilinearRealization R_sq q hq1 0 s 0
    have hB := batchBilinear_netCost_le R_sq q hq1 0 s 0
    have hPowD : q ^ (2 * k) ≤ d ^ k := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) k
    have hIdLe : (if s + 0 = 0 then 0 else q * (q ^ (s + 0) * ((matMulModeTyping q q q hq1 hq1 hq1).replicate k).modeVol
        (A_sq.inSockets 1))) ≤ q ^ s * (q * q * d ^ k) := by
      split_ifs
      · exact Nat.zero_le _
      · rw [Nat.add_zero, hVolIn1]
        calc q * (q ^ s * q ^ (2 * k))
            = q ^ s * (q * q ^ (2 * k)) := by ring
          _ ≤ q ^ s * (q * q * d ^ k) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (by nlinarith) hPowD)
    refine le_trans (A_rect.mapCost_le_of_realization R_rect) (le_trans hB (max_le (max_le (by simp) hIdLe) ?_))
    simp only [Nat.zero_add, Nat.add_zero]
    exact Nat.mul_le_mul_left _ (le_trans (le_of_eq hR_sq) hSqMapCost)
  · intro hs
    let R_sq := ((multilinearRankDecomp_of_matMulBilinear hq1 hq1 hq1 B).starRealization
      (by omega) (by nlinarith)).kroneckerPow k hk
    have hStep := batchBilinear_idStepCost_eq R_sq q hq1 0 s 0 hs
    simp only [Nat.add_zero] at hStep
    rw [hVolIn1] at hStep
    have hAlg : q ^ s * q ^ (2 * k) = q ^ k * q ^ (k + s) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [hAlg] at hStep
    exact hStep

/-- **Parametric `Lemma 5.4(ii)` (`⟨n, r, n⟩` with `r = q^k`, `n = q^{k + s}`):**
over every `[CommRing R]` and every `B : BilinearDecomp R (matMulTensor R q q q) d`
(`q ≥ 2, q^2 ≤ d`), multiplying `n × r` by `r × n` has `mapCost ≤ q^(2 * s) * (q * q * d^k)`
(matching `O(n^2 r^{ω₀ - 2})`). -/
theorem rectMatMul_lemma5_4_ii {R : Type} [CommRing R] {q d : Nat}
    (hq : 2 ≤ q) (hd : q * q ≤ d)
    (B : BilinearDecomp R (matMulTensor R q q q) d) (k s : Nat) (hk : 1 ≤ k) :
    let hq1 : 1 ≤ q := by omega
    let A_sq := (matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow k
    let A_rect := batchBilinearMap A_sq q hq1 s 0 s
    A_rect.mapCost ≤ q ^ (2 * s) * (q * q * d ^ k) := by
  intro hq1 A_sq A_rect
  have hSqMapCost : A_sq.mapCost ≤ q * q * d ^ k :=
    (squareMatMul_kroneckerPow_cost_le hq hd B k hk).1
  obtain ⟨R_sq, hR_sq⟩ := A_sq.exists_minCost_realization
  let R_rect := batchBilinearRealization R_sq q hq1 s 0 s
  have hVolIn0 := matMul_kroneckerPow_inSocket_vol R q hq1 k 0
  have hVolIn1 := matMul_kroneckerPow_inSocket_vol R q hq1 k 1
  have hPowD : q ^ (2 * k) ≤ d ^ k := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) k
  have hPowS : q ^ s ≤ q ^ (2 * s) := Nat.pow_le_pow_right hq1 (by omega)
  have hB := batchBilinear_netCost_le R_sq q hq1 s 0 s
  refine le_trans (A_rect.mapCost_le_of_realization R_rect) (le_trans hB (max_le (max_le ?_ ?_) ?_))
  · split_ifs
    · exact Nat.zero_le _
    · rw [Nat.add_zero, hVolIn0]
      calc q * (q ^ s * q ^ (2 * k))
          = q ^ s * (q * q ^ (2 * k)) := by ring
        _ ≤ q ^ (2 * s) * (q * q * d ^ k) :=
            Nat.mul_le_mul hPowS (Nat.mul_le_mul (by nlinarith) hPowD)
  · split_ifs
    · exact Nat.zero_le _
    · rw [Nat.zero_add, hVolIn1]
      calc q * (q ^ s * q ^ (2 * k))
          = q ^ s * (q * q ^ (2 * k)) := by ring
        _ ≤ q ^ (2 * s) * (q * q * d ^ k) :=
            Nat.mul_le_mul hPowS (Nat.mul_le_mul (by nlinarith) hPowD)
  · have hExp : s + 0 + s = 2 * s := by omega
    rw [hExp]
    exact Nat.mul_le_mul_left _ (le_trans (le_of_eq hR_sq) hSqMapCost)

/-- **Parametric `Lemma 5.5` (General Rectangular Matrix Multiplication `⟨q^a, q^b, q^c⟩`):**
for all positive exponents `a, b, c ≥ 1` (with `m = min a (min b c) ≥ 1`), setting
`sL = a - m`, `sI = b - m`, `sR = c - m` yields `mapCost ≤ q * q * C` with
`C ^ 2 ≤ d ^ max (a + b) (max (b + c) (a + c))` (exact integer form of
`O(n^{max(a+b, b+c, a+c) * ω₀ / 2})`). -/
theorem rectMatMul_lemma5_5 {R : Type} [CommRing R] {q d : Nat}
    (hq : 2 ≤ q) (hd : q * q ≤ d)
    (B : BilinearDecomp R (matMulTensor R q q q) d) (a b c : Nat)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    let hq1 : 1 ≤ q := by omega
    let m := min a (min b c)
    let A_rect := batchBilinearMap ((matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow m)
      q hq1 (a - m) (b - m) (c - m)
    ∃ C : Nat, A_rect.mapCost ≤ q * q * C ∧ C ^ 2 ≤ d ^ max (a + b) (max (b + c) (a + c)) := by
  intro hq1 m A_rect
  have hm : 1 ≤ m := le_min ha (le_min hb hc)
  let sL := a - m
  let sI := b - m
  let sR := c - m
  let A_sq := (matMulSocketMap R q q q hq1 hq1 hq1).kroneckerPow m
  have hSqMapCost : A_sq.mapCost ≤ q * q * d ^ m :=
    (squareMatMul_kroneckerPow_cost_le hq hd B m hm).1
  obtain ⟨R_sq, hR_sq⟩ := A_sq.exists_minCost_realization
  let R_rect := batchBilinearRealization R_sq q hq1 sL sI sR
  have hVolIn0 := matMul_kroneckerPow_inSocket_vol R q hq1 m 0
  have hVolIn1 := matMul_kroneckerPow_inSocket_vol R q hq1 m 1
  have hPowD : q ^ (2 * m) ≤ d ^ m := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by nlinarith) m
  refine ⟨q ^ (sL + sI + sR) * d ^ m, ?_, ?_⟩
  · have hB := batchBilinear_netCost_le R_sq q hq1 sL sI sR
    refine le_trans (A_rect.mapCost_le_of_realization R_rect) (le_trans hB (max_le (max_le ?_ ?_) ?_))
    · split_ifs
      · exact Nat.zero_le _
      · rw [hVolIn0]
        calc q * (q ^ (sL + sI) * q ^ (2 * m))
            = (q * q ^ (2 * m)) * q ^ (sL + sI) := by ring
          _ ≤ (q * q * d ^ m) * q ^ (sL + sI + sR) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by nlinarith) hPowD) (Nat.pow_le_pow_right hq1 (by omega))
          _ = q * q * (q ^ (sL + sI + sR) * d ^ m) := by ring
    · split_ifs
      · exact Nat.zero_le _
      · rw [hVolIn1]
        calc q * (q ^ (sI + sR) * q ^ (2 * m))
            = (q * q ^ (2 * m)) * q ^ (sI + sR) := by ring
          _ ≤ (q * q * d ^ m) * q ^ (sL + sI + sR) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by nlinarith) hPowD) (Nat.pow_le_pow_right hq1 (by omega))
          _ = q * q * (q ^ (sL + sI + sR) * d ^ m) := by ring
    · calc q ^ (sL + sI + sR) * R_sq.net.netCost
          ≤ q ^ (sL + sI + sR) * (q * q * d ^ m) :=
            Nat.mul_le_mul_left _ (le_trans (le_of_eq hR_sq) hSqMapCost)
        _ = q * q * (q ^ (sL + sI + sR) * d ^ m) := by ring
  · have hExpEq : sL + sI + sR + 2 * m = max (a + b) (max (b + c) (a + c)) := by
      dsimp only [sL, sI, sR, m]; omega
    calc (q ^ (sL + sI + sR) * d ^ m) ^ 2
        = (q ^ 2) ^ (sL + sI + sR) * d ^ (2 * m) := by
            rw [mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm _ 2, Nat.pow_mul, Nat.mul_comm m 2]
      _ ≤ d ^ (sL + sI + sR) * d ^ (2 * m) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by nlinarith) _)
      _ = d ^ (sL + sI + sR + 2 * m) := (Nat.pow_add _ _ _).symm
      _ = d ^ max (a + b) (max (b + c) (a + c)) := by rw [hExpEq]

/-! ## Section 2: Yates / Walsh–Hadamard / Zeta–Möbius (`Lemma 5.8`) & Ryser Permanent (`Lemma 5.12`) -/

/-- Two-mode typing (`false` of length `s`, `true` of length `t`) for a linear map `R^s → R^t`. -/
def linearModeTyping (s t : Nat) (hs : 1 ≤ s) (ht : 1 ≤ t) : ModeTyping Bool where
  len b := if b then t else s
  len_pos b := by cases b <;> assumption

/-- Socketed `1`-linear map `R^s → R^t` associated to an explicit matrix `M_mat : Fin t → Fin s → R`
(`Section 5.5` of AKK '19). -/
def linearSocketMap {R : Type} [CommRing R] (s t : Nat) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (M_mat : Fin t → Fin s → R) : SocketedMultilinearMap R (linearModeTyping s t hs ht) 1 where
  inSockets _ := {false}
  outSocket := {true}
  pairwise_disjoint_in s₁ s₂ hne := by fin_cases s₁; fin_cases s₂; exact absurd rfl hne
  disjoint_in_out _ := by decide
  coeff j :=
    let hIn : false ∈ (Finset.univ.biUnion (fun _ : Fin 1 => ({false} : Finset Bool)) ∪ {true}) := by decide
    let hOut : true ∈ (Finset.univ.biUnion (fun _ : Fin 1 => ({false} : Finset Bool)) ∪ {true}) := by decide
    M_mat (j ⟨true, hOut⟩) (j ⟨false, hIn⟩)

/-- **Yates' Algorithm (`Section 5.5` / `Lemma 5.8`):**
for any `s × t` matrix `M_mat` over `[CommRing R]` and every `k ≥ 1`, the `k`-th Kronecker power
`A^{⊗k}` has `mapCost ≤ (max s t) ^ (k - 1) * (s * t)` on exactly `k + 1` vertices. -/
theorem yates_kroneckerPow_mapCost_le {R : Type} [CommRing R] (s t : Nat) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (M_mat : Fin t → Fin s → R) (k : Nat) (hk : 1 ≤ k) :
    let A := linearSocketMap s t hs ht M_mat
    let R_A := A.canonicalRealization
    (A.kroneckerPow k).mapCost ≤ (max s t) ^ (k - 1) * (s * t) ∧
    (R_A.kroneckerPow k hk).net.verts.card = k + 1 := by
  intro A R_A
  have hCoreV : R_A.core.verts = {0} := rfl
  have hFresh : R_A.core.freshVert = 1 := by
    unfold HyperTensorNet.freshVert
    rw [hCoreV]; simp
  have hSock0 : R_A.sockVert 0 = 1 := by
    dsimp only [SocketedMultilinearMap.Realization.sockVert]; rw [hFresh]; rfl
  have hNetV : R_A.net.verts = {0, 1} := by
    change R_A.core.verts ∪ R_A.sockVertSet = {0, 1}
    rw [hCoreV, SocketedMultilinearMap.Realization.sockVertSet]
    ext x; simp [hSock0]
  let T : BTree Nat := .node (.leaf 0) (.leaf 1)
  have hExec : R_A.net.IsExecTree T := by
    refine ⟨?_, ?_⟩
    · simp [T, BTree.leaves]
    · rw [hNetV]; ext x; simp [T, leafSet, BTree.leaves]
  have hLoop : R_A.net.IsLoopless := by
    refine R_A.isLoopless_netWith ?_ _
    intro e ⟨heM, heNB, _⟩
    exact heNB heM
  have hInc0 : R_A.net.inc 0 = {.inl false, .inl true} := by
    have h0 : (0 : Nat) ∈ R_A.core.verts := hCoreV ▸ Finset.mem_singleton_self 0
    dsimp only [SocketedMultilinearMap.Realization.net, SocketedMultilinearMap.Realization.netWith,
      SocketedMultilinearMap.attachInputs]
    simp only [h0, ↓reduceIte]
    change embedModes A.allModes = _
    ext x
    simp [embedModes, SocketedMultilinearMap.allModes, A, linearSocketMap]
    constructor <;> rintro (h | h) <;> simp [h]
  have hInc1 : R_A.net.inc 1 = {.inl false} := by
    have h := R_A.netWith_inc_sockVert (fun _ _ => 0) 0
    rw [hSock0] at h
    rw [SocketedMultilinearMap.Realization.net, h]
    ext x; simp [embedModes, A, linearSocketMap]
  have hBndNet : R_A.net.boundary = {.inl true} := by
    change embedModes A.outSocket = _
    ext x; simp [embedModes, A, linearSocketMap]
  have hSubBnd1 : R_A.net.subBoundary {1} = {.inl false} := by
    ext x
    rw [HyperTensorNet.mem_subBoundary, HyperTensorNet.mem_subModes]
    constructor
    · rintro ⟨⟨_, z, hz, hzi⟩, _⟩
      have hz1 : z = 1 := Finset.mem_singleton.mp (Finset.mem_inter.mp hz).1
      rw [hz1, hInc1] at hzi; exact hzi
    · intro hx
      rw [Finset.mem_singleton.mp hx]
      have hm : (Sum.inl false : Bool ⊕ Nat) ∈ R_A.net.inc 1 := by rw [hInc1]; simp
      refine ⟨⟨R_A.net.inc_sub 1 (hNetV ▸ by simp) hm, 1,
        Finset.mem_inter.mpr ⟨Finset.mem_singleton_self 1, hNetV ▸ by simp⟩, hm⟩, Or.inr ⟨0, ?_, ?_⟩⟩
      · exact Finset.mem_sdiff.mpr ⟨hNetV ▸ by simp, by simp⟩
      · rw [hInc0]; simp
  have hSubBnd01 : R_A.net.subBoundary {0, 1} = {.inl true} := by
    ext x
    rw [HyperTensorNet.mem_subBoundary, HyperTensorNet.mem_subModes, hBndNet]
    have hRemEmpty : R_A.net.verts \ {0, 1} = ∅ := by rw [hNetV, Finset.sdiff_self]
    rw [hRemEmpty]
    simp only [Finset.notMem_empty, false_and, exists_false, or_false]
    constructor
    · exact And.right
    · intro hx
      rw [Finset.mem_singleton.mp hx]
      have hm : (Sum.inl true : Bool ⊕ Nat) ∈ R_A.net.inc 0 := by rw [hInc0]; simp
      exact ⟨⟨R_A.net.inc_sub 0 (hNetV ▸ by simp) hm, 0,
        Finset.mem_inter.mpr ⟨by simp, hNetV ▸ by simp⟩, hm⟩, Finset.mem_singleton_self _⟩
  have hTreeCost : R_A.net.treeCost T = s * t := by
    have hSub0 : R_A.net.subBoundary {0} = {.inl false, .inl true} := by
      ext x
      rw [HyperTensorNet.mem_subBoundary, HyperTensorNet.mem_subModes, hBndNet]
      constructor
      · rintro ⟨⟨_, z, hz, hzi⟩, _⟩
        have hz0 : z = 0 := Finset.mem_singleton.mp (Finset.mem_inter.mp hz).1
        rw [hz0, hInc0] at hzi; exact hzi
      · intro hx
        have hM : x ∈ R_A.net.inc 0 := hInc0.symm ▸ hx
        refine ⟨⟨R_A.net.inc_sub 0 (hNetV ▸ by simp) hM, 0,
          Finset.mem_inter.mpr ⟨Finset.mem_singleton_self 0, hNetV ▸ by simp⟩, hM⟩, ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · refine Or.inr ⟨1, Finset.mem_sdiff.mpr ⟨hNetV ▸ by simp, by simp⟩, by rw [hInc1]; simp⟩
        · exact Or.inl hx'
    have hSteps : R_A.net.treeStepModes (.leaf 0) (.leaf 1) = {.inl false, .inl true} := by
      unfold HyperTensorNet.treeStepModes
      change R_A.net.subBoundary {0} ∪ R_A.net.subBoundary {1} = _
      rw [hSub0, hSubBnd1]; ext x; simp; tauto
    change max ((R_A.net.treeStepModes (.leaf 0) (.leaf 1)).prod _) (max 0 0) = _
    rw [hSteps, Finset.prod_pair (by decide)]
    simp [ModeTyping.extendNat, linearModeTyping]
  have hAmort : R_A.net.amortizedCost R_A.sockVertSet T = max s t := by
    have h0Not : ¬(leafSet (.leaf 0) ∩ R_A.sockVertSet).Nonempty := by
      rintro ⟨x, hx⟩
      obtain ⟨hx0, hxS⟩ := Finset.mem_inter.mp hx
      have : x = 0 := by simpa [leafSet, BTree.leaves] using hx0
      subst this
      obtain ⟨idx, _, h⟩ := Finset.mem_image.mp hxS
      fin_cases idx; change R_A.sockVert 0 = 0 at h; rw [hSock0] at h; omega
    have h1In : (leafSet (.leaf 1) ∩ R_A.sockVertSet).Nonempty :=
      ⟨1, Finset.mem_inter.mpr ⟨by simp [leafSet, BTree.leaves],
        Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, hSock0⟩⟩⟩
    unfold HyperTensorNet.amortizedCost HyperTensorNet.amortizedStepCost
    simp only [h0Not, h1In, ↓reduceIte]
    change max (max
        (((linearModeTyping s t hs ht).extendNat R_A.auxLen R_A.auxLen_pos).modeVol
          (R_A.net.subBoundary {0, 1}))
        (((linearModeTyping s t hs ht).extendNat R_A.auxLen R_A.auxLen_pos).modeVol
          (R_A.net.subBoundary {1}))) (max 1 1) = _
    rw [hSubBnd01, hSubBnd1, ModeTyping.modeVol_singleton, ModeTyping.modeVol_singleton]
    have hMax : 1 ≤ max t s := le_trans ht (le_max_left t s)
    simp only [ModeTyping.extendNat, linearModeTyping, Bool.false_eq_true, ↓reduceIte, max_self, max_eq_left hMax]
    exact max_comm t s
  have hMain := A.mapCost_kroneckerPow_le (by omega) R_A hLoop T hExec k hk
  rw [hAmort, hTreeCost] at hMain
  refine ⟨hMain.1, ?_⟩
  have hVCard := (R_A.kroneckerPow_verts_card k hk).1
  rw [hCoreV, Finset.card_singleton, Nat.mul_one] at hVCard
  exact hVCard

/-- Concrete `2 × 2` Walsh–Hadamard matrix `H_2 = [[1, 1], [1, -1]]` (`Eq. (36)` of AKK '19). -/
def walshHadamard2 (R : Type) [CommRing R] : Fin 2 → Fin 2 → R :=
  fun i j => if i.1 = 1 ∧ j.1 = 1 then -1 else 1

/-- Concrete `2 × 2` subset-lattice Zeta matrix `Z_2 = [[1, 1], [0, 1]]` (`Section 5.5`). -/
def zeta2 (R : Type) [CommRing R] : Fin 2 → Fin 2 → R :=
  fun i j => if i.1 = 1 ∧ j.1 = 0 then 0 else 1

/-- Concrete `2 × 2` subset-lattice Möbius matrix `M_2 = [[1, -1], [0, 1]]` (`Section 5.5`). -/
def mobius2 (R : Type) [CommRing R] : Fin 2 → Fin 2 → R :=
  fun i j => if i.1 = 0 ∧ j.1 = 1 then -1 else if i.1 = 1 ∧ j.1 = 0 then 0 else 1

/-- **`Lemma 5.8` & `Section 5.5` (Walsh–Hadamard, Fast Zeta, & Fast Möbius Transforms):**
for every `[CommRing R]` and `k ≥ 1`, each of `H_2^{⊗k}`, `Z_2^{⊗k}`, and `M_2^{⊗k}` has tensor
network cost `≤ 2 ^ (k + 1)` on `k + 1` vertices (yielding `O(k * 2^k)` total operations). -/
theorem yates_twoByTwo_transforms_cost_le (R : Type) [CommRing R] (k : Nat) (hk : 1 ≤ k) :
    ((linearSocketMap 2 2 (by omega) (by omega) (walshHadamard2 R)).kroneckerPow k).mapCost ≤ 2 ^ (k + 1) ∧
    ((linearSocketMap 2 2 (by omega) (by omega) (zeta2 R)).kroneckerPow k).mapCost ≤ 2 ^ (k + 1) ∧
    ((linearSocketMap 2 2 (by omega) (by omega) (mobius2 R)).kroneckerPow k).mapCost ≤ 2 ^ (k + 1) := by
  have hPow : (max 2 2) ^ (k - 1) * (2 * 2) = 2 ^ (k + 1) := by
    rw [max_self]
    calc 2 ^ (k - 1) * (2 * 2) = 2 ^ (k - 1) * 2 ^ 2 := rfl
      _ = 2 ^ (k - 1 + 2) := (Nat.pow_add 2 (k - 1) 2).symm
      _ = 2 ^ (k + 1) := by congr 1; omega
  exact ⟨hPow ▸ (yates_kroneckerPow_mapCost_le 2 2 (by omega) (by omega) (walshHadamard2 R) k hk).1,
    hPow ▸ (yates_kroneckerPow_mapCost_le 2 2 (by omega) (by omega) (zeta2 R) k hk).1,
    hPow ▸ (yates_kroneckerPow_mapCost_le 2 2 (by omega) (by omega) (mobius2 R) k hk).1⟩

/-- Constant mode typing assigning length `n ≥ 1` to every mode in `M`. -/
def constModeTyping (M : Type) (n : Nat) (hn : 1 ≤ n) : ModeTyping M where
  len _ := n
  len_pos _ := hn

/-- Socketed `n`-linear permanent form `per_n : (R^n)^n → R` (`Section 5.8`, `Eq. (7)` of AKK '19):
input socket `i : Fin n` carries row `i` (single mode `i` of length `n`), `outSocket = ∅`, and
`coeff j = 1` iff `j : Fin n → Fin n` is bijective (`0` otherwise). -/
def permSocketMap (R : Type) [CommRing R] (n : Nat) (hn : 1 ≤ n) :
    SocketedMultilinearMap R (constModeTyping (Fin n) n hn) n where
  inSockets i := {i}
  outSocket := ∅
  pairwise_disjoint_in _ _ hne := Finset.disjoint_singleton.mpr hne
  disjoint_in_out _ := Finset.disjoint_empty_right _
  coeff j :=
    let f : Fin n → Fin n := fun i =>
      let v := j ⟨i, Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_singleton_self i⟩)⟩
      ⟨v.1, v.2⟩
    if Function.Bijective f then 1 else 0

/-- Semantic verification: `permSocketMap R n hn` evaluates on the rows of any `n × n` matrix `A`
to the exact permanent `∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)`. -/
theorem evalMap_permSocketMap_eq {R : Type} [CommRing R] {n : Nat} (hn : 1 ≤ n)
    (A : Fin n → Fin n → R) (jOut : ModePos (constModeTyping (Fin n) n hn) (permSocketMap R n hn).outSocket) :
    let X : ∀ i : Fin n, ModeTensor R (constModeTyping (Fin n) n hn) ((permSocketMap R n hn).inSockets i) :=
      fun i p => A i ⟨(p ⟨i, Finset.mem_singleton_self i⟩).1, (p ⟨i, Finset.mem_singleton_self i⟩).2⟩
    (permSocketMap R n hn).evalMap X jOut =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i) := by
  intro X
  have hInEq : (permSocketMap R n hn).inModes = Finset.univ := by
    ext i; simp [SocketedMultilinearMap.inModes, permSocketMap]
  let eIn : (Fin n → Fin n) ≃ ModePos (constModeTyping (Fin n) n hn) (permSocketMap R n hn).inModes :=
    { toFun := fun f ⟨i, _⟩ => f i
      invFun := fun p i => ⟨(p ⟨i, hInEq ▸ Finset.mem_univ i⟩).1, (p ⟨i, hInEq ▸ Finset.mem_univ i⟩).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold SocketedMultilinearMap.evalMap
  rw [← Equiv.sum_comp eIn]
  have hTerm : ∀ f : Fin n → Fin n,
      (permSocketMap R n hn).coeff (gluePos (Finset.Subset.refl _) (eIn f) jOut) *
        (∏ i : Fin n, X i (resPos (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)) (eIn f))) =
      if Function.Bijective f then ∏ i : Fin n, A i (f i) else 0 := by
    intro f
    have hCoeff : (permSocketMap R n hn).coeff (gluePos (Finset.Subset.refl _) (eIn f) jOut) =
        if Function.Bijective f then 1 else 0 := by
      dsimp only [permSocketMap]
      refine if_congr (Iff.of_eq (congrArg Function.Bijective ?_)) rfl rfl
      funext i
      apply Fin.ext
      have hi : i ∈ (permSocketMap R n hn).inModes := hInEq ▸ Finset.mem_univ i
      change (gluePos (Finset.Subset.refl _) (eIn f) jOut ⟨i, _⟩).1 = (f i).1
      dsimp only [gluePos]; simp only [hi, ↓reduceDIte]; rfl
    have hProd : (∏ i : Fin n, X i (resPos (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)) (eIn f))) =
        ∏ i : Fin n, A i (f i) :=
      Finset.prod_congr rfl fun i _ => rfl
    rw [hCoeff, hProd]; split_ifs <;> simp
  simp_rw [hTerm, ← Finset.sum_filter]
  refine Finset.sum_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
    (fun _ _ => Finset.mem_univ _)
    (fun f₁ _ f₂ _ h => by funext i; exact congrArg (fun σ : Equiv.Perm (Fin n) => σ i) h)
    (fun σ _ => ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, by ext i; rfl⟩)
    (fun _ _ => rfl)

/-- **Ryser Inclusion-Exclusion Rank-`2^n` Decomposition (`Lemma 5.12` of AKK '19):**
built directly from `PNP.ACDM18ScaledHadamardRyserCore.lemma1_comm_ryser_eq` over every
`[CommRing R]`. -/
noncomputable def ryserPermDecomp (R : Type) [CommRing R] (n : Nat) (hn : 1 ≤ n) :
    MultilinearRankDecomp (permSocketMap R n hn) (2 ^ n) :=
  let eSub : Finset (Fin n) ≃ Fin (2 ^ n) :=
    (Fintype.equivFin (Finset (Fin n))).trans (finCongr (by rw [Fintype.card_finset, Fintype.card_fin]))
  { inFactor := fun t i p =>
      if (⟨(p ⟨i, Finset.mem_singleton_self i⟩).1, (p ⟨i, Finset.mem_singleton_self i⟩).2⟩ : Fin n) ∈ eSub.symm t
      then 1 else 0
    outFactor := fun t _ => (-1 : R) ^ (n - (eSub.symm t).card)
    decomp := fun j => by
      let f : Fin n → Fin n := fun i =>
        let v := j ⟨i, Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_singleton_self i⟩)⟩
        ⟨v.1, v.2⟩
      let M : Fin n → Fin n → R := fun i c => if c = f i then 1 else 0
      have hRyser := lemma1_comm_ryser_eq M
      have hLHS : (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i)) =
          if Function.Bijective f then 1 else 0 := by
        have hEach : ∀ σ : Equiv.Perm (Fin n),
            (∏ i : Fin n, M i (σ i)) = if ∀ i : Fin n, σ i = f i then 1 else 0 := fun σ => by
          simpa only [Finset.mem_univ, forall_const] using prod_ite_one_zero (R := R) Finset.univ (fun i => σ i = f i)
        simp_rw [hEach]
        by_cases hBij : Function.Bijective f
        · simp only [hBij, ↓reduceIte]
          rw [Finset.sum_eq_single (Equiv.ofBijective f hBij)]
          · simp
          · intro σ _ hne
            have hNotAll : ¬∀ i : Fin n, σ i = f i := fun h => hne (Equiv.ext h)
            simp only [hNotAll, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hBij, ↓reduceIte]
          refine Finset.sum_eq_zero fun σ _ => ?_
          have hNotAll : ¬∀ i : Fin n, σ i = f i := fun h => hBij (by
            have hEq : f = σ := funext fun i => (h i).symm
            rw [hEq]; exact σ.bijective)
          simp only [hNotAll, ↓reduceIte]
      have hRHS : (∑ S : Finset (Fin n), (-1 : R) ^ (n - S.card) * ∏ i : Fin n, ∑ c ∈ S, M i c) =
          ∑ t : Fin (2 ^ n),
            (∏ i : Fin n, if f i ∈ eSub.symm t then (1 : R) else 0) * (-1 : R) ^ (n - (eSub.symm t).card) := by
        rw [← Equiv.sum_comp eSub.symm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hmem : f i ∈ eSub.symm t
        · simp only [hmem, ↓reduceIte, M]
          rw [Finset.sum_eq_single (f i)]
          · simp
          · intro c _ hne; simp only [hne, ↓reduceIte]
          · intro h; exact absurd hmem h
        · simp only [hmem, ↓reduceIte, M]
          refine Finset.sum_eq_zero fun c hc => ?_
          have hne : c ≠ f i := fun h => hmem (h ▸ hc)
          simp only [hne, ↓reduceIte]
      change (if Function.Bijective f then 1 else 0) = _
      rw [← hLHS, hRyser, hRHS]
      rfl }

/-- **`Lemma 5.12` / `Theorem 1.1` (Ryser Permanent Tensor Network Upper Bound):**
over every `[CommRing R]` and every `n ≥ 1`, `permSocketMap R n hn` admits a star tensor network
realization on `2 * n + 1` vertices with execution cost `c(per_n) ≤ n * 2 ^ n` (giving `O(n * 2^n)`
ring operations). -/
theorem permSocketMap_mapCost_le_ryser (R : Type) [CommRing R] (n : Nat) (hn : 1 ≤ n) :
    let A := permSocketMap R n hn
    let R_A := (ryserPermDecomp R n hn).starRealization hn Nat.one_le_two_pow
    A.mapCost ≤ n * 2 ^ n ∧ R_A.net.verts.card = 2 * n + 1 := by
  intro A R_A
  have hSpec := (ryserPermDecomp R n hn).starExecTree_spec hn Nat.one_le_two_pow
  have hLoop : R_A.net.IsLoopless :=
    (ryserPermDecomp R n hn).starRealization_loopless hn Nat.one_le_two_pow
  have hMaxV : A.maxSocketVol = n := by
    unfold SocketedMultilinearMap.maxSocketVol
    have hOut : (constModeTyping (Fin n) n hn).modeVol A.outSocket = 1 :=
      ModeTyping.modeVol_empty _
    have hSup : ((Finset.univ : Finset (Fin n)).sup fun s =>
        (constModeTyping (Fin n) n hn).modeVol (A.inSockets s)) = n := by
      apply le_antisymm
      · refine Finset.sup_le fun s _ => ?_
        change (constModeTyping (Fin n) n hn).modeVol {s} ≤ n
        rw [ModeTyping.modeVol_singleton]; exact le_rfl
      · have h0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
        have hle := Finset.le_sup (f := fun s : Fin n =>
          (constModeTyping (Fin n) n hn).modeVol (A.inSockets s)) h0
        simpa [A, permSocketMap, constModeTyping] using hle
    rw [hOut, hSup, max_eq_right hn]
  have hCost : A.mapCost ≤ n * 2 ^ n := by
    have hMinLe := (R_A.net.exists_minCost_execTree (R_A.netWith_verts_nonempty _) hLoop).1
      (starExecTree n) hSpec.1
    refine le_trans (A.mapCost_le_of_realization R_A) (le_trans hMinLe ?_)
    rw [hMaxV] at hSpec
    exact hSpec.2.1
  have hCard : R_A.net.verts.card = 2 * n + 1 := by
    rw [SocketedMultilinearMap.Realization.net, R_A.netWith_verts_card]
    change (Finset.range (n + 1)).card + n = 2 * n + 1
    rw [Finset.card_range]; omega
  exact ⟨hCost, hCard⟩

end PNP.AKK19ParametricMatMulYatesRyserCore
