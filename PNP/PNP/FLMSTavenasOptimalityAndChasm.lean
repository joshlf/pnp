/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FLMSShiftedPDIMMLowerBound

/-!
# Tavenas's Depth-4 Upper Bound for `IMM_{n,d}`, Its Optimality, and the `VP`-vs-Depth-4 Gap

This module pairs the `n^{Ω(d/t)}` depth-4 lower bound of `PNP.FLMSShiftedPDIMMLowerBound`
(Hervé Fournier, Nutan Limaye, Guillaume Malod and Srikanth Srinivasan, *SIAM J. Comput.*
**44**(5):1173–1201, 2015, `doi:10.1137/140990280`) with a matching upper bound for `IMM`. That
upper bound is the `IMM` instance of Sébastien Tavenas's depth-4 reduction (*Improved bounds for
reduction to depth 4 and depth 3*, *MFCS* 2013; *Inf. Comput.* **240**, 2015).

1. **Block grouping (Section 1).** For `d = K · t`, the product of the `d` generic matrices
   equals the product of the `K` block matrices `blockMat β`, each the product of `t`
   consecutive generic matrices (`prod_blockMat`). Every block entry is homogeneous of degree
   exactly `t` (`blockMat_isHomogeneous`).
2. **Tavenas's depth-4 formula for `IMM` (Section 2).** Expanding the `(0, 0)` entry of the
   product of the `K` block matrices over the `K + 1` block-boundary indices gives an explicit
   homogeneous `ΣΠ^{[K]}ΣΠ^{[t]}` circuit `tavenasCircuit` for `IMM_{n, K t}`. Its top fan-in is
   at most `n^{K+1}`, every product gate has exactly `K` factors of degree `≤ t`, and it satisfies
   the degree-sum bound `HasDegSumBounds (K t) t` (`tavenas_imm_depth4_ub`). For `d = t²` this is
   the `n^{O(√d)}` bound with `t = √d` (`tavenas_imm_sqrt_ub`).
3. **Optimality (Section 3).** For `n ≥ 3072²` every degree-sum-bounded `ΣΠΣΠ^{[t]}` circuit for
   `IMM_{n, K t}` has `n^{(Kt - 1)/(2t + 1)} ≤ 2^16 · s^4`, and `(Kt - 1)/(2t + 1) ≥ (K - 2)/3`
   (`flms_tavenas_optimal`). So the optimal top fan-in is `n^{Θ(K)} = n^{Θ(d/t)}`, matching
   Tavenas's construction up to the constant in the exponent.
4. **`VP` versus depth 4 (Section 4).** `IMM_{n,d}` has a layered ABP with `d · n²` edges
   (`PNP.IteratedMatrixMultCore.immABP`), yet every degree-sum-bounded `ΣΠΣΠ^{[⌊√d⌋]}` circuit
   for it has top fan-in at least `n^{(⌊√d⌋ - 2)/12} / 16`
   (`imm_abp_vs_sqrt_depth4_separation`). This is a superpolynomial gap between polynomial-size
   ABPs and depth-4 circuits with bottom degree `√d`.

Scope: Tavenas's general reduction (every polynomial-size circuit has an `n^{O(√d)}` depth-4
circuit) is not formalized; only the explicit `IMM` construction is. The separation in
Section 4 is against `ΣΠΣΠ^{[t]}` circuits with bottom degree `t = ⌊√d⌋` (the regime of
Tavenas's reduction), not against unrestricted homogeneous depth-4 circuits.
-/

namespace PNP.FLMSTavenasOptimalityAndChasm

open scoped BigOperators
open PNP.IteratedMatrixMultCore
open PNP.FLMSShiftedPDIMMLowerBound
open PNP.ShiftedPartialDerivativesCore

/-! ## Section 1: Block grouping of the matrix product -/

/-- The `r`-th layer `β t + r` of block `β` when `d = K · t`. -/
def blockLayer (K t : Nat) (β : Fin K) (r : Fin t) : Fin (K * t) :=
  ⟨β.val * t + r.val, by
    have h1 : (β.val + 1) * t ≤ K * t := Nat.mul_le_mul_right _ β.isLt
    rw [Nat.succ_mul] at h1
    have := r.isLt
    omega⟩

/-- The block matrix `X_{β t} X_{β t + 1} ⋯ X_{β t + t - 1}` of block `β`. -/
noncomputable def blockMat (F : Type) [CommSemiring F] (n K t : Nat) (β : Fin K) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (K * t * (n * n))) F) :=
  (List.ofFn fun r : Fin t => genMat F n (K * t) (blockLayer K t β r)).prod

/-- **Block grouping:** the product of the `K` block matrices is the product of all `K · t`
generic matrices. -/
theorem prod_blockMat (F : Type) [CommSemiring F] (n K t : Nat) :
    (List.ofFn (blockMat F n K t)).prod = (List.ofFn (genMat F n (K * t))).prod := by
  rw [List.ofFn_mul (genMat F n (K * t)), List.prod_flatten, List.map_ofFn]
  rfl

/-- Block-matrix entries have total degree at most `t`. -/
theorem blockMat_totalDegree_le (F : Type) [CommSemiring F] (n K t : Nat) (β : Fin K)
    (i j : Fin n) : (blockMat F n K t β i j).totalDegree ≤ t :=
  list_ofFn_prod_apply_totalDegree_le _ (fun _ => genMat_totalDegree_le F n (K * t) _) i j

/-- Entries of a product of `K` matrices with homogeneous linear entries are homogeneous of
degree `K`. -/
theorem list_ofFn_prod_apply_isHomogeneous {F : Type} [CommSemiring F] {N n : Nat} :
    ∀ {K : Nat} (M : Fin K → Matrix (Fin n) (Fin n) (MvPolynomial (Fin N) F)),
      (∀ p i j, (M p i j).IsHomogeneous 1) → ∀ i j, ((List.ofFn M).prod i j).IsHomogeneous K
  | 0, M, _, i, j => by
      rw [List.ofFn_zero, List.prod_nil, Matrix.one_apply]
      split_ifs
      · exact MvPolynomial.isHomogeneous_one _ _
      · exact MvPolynomial.isHomogeneous_zero _ _ _
  | K + 1, M, hM, i, j => by
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
      have h := (hM 0 i k).mul
        (list_ofFn_prod_apply_isHomogeneous (fun p => M p.succ) (fun p => hM p.succ) k j)
      rwa [Nat.add_comm 1 K] at h

/-- Block-matrix entries are homogeneous of degree exactly `t`. -/
theorem blockMat_isHomogeneous (F : Type) [CommSemiring F] (n K t : Nat) (β : Fin K)
    (i j : Fin n) : (blockMat F n K t β i j).IsHomogeneous t :=
  list_ofFn_prod_apply_isHomogeneous _ (fun _ _ _ => MvPolynomial.isHomogeneous_X _ _) i j

/-! ## Section 2: Tavenas's depth-4 formula for `IMM_{n, K t}` -/

/-- The product gate of a boundary assignment `τ : Fin (K + 1) → Fin n`:
`∏_β (blockMat β)_{τ β, τ (β + 1)}`. -/
noncomputable def tavenasGate (F : Type) [CommSemiring F] (n K t : Nat)
    (τ : Fin (K + 1) → Fin n) : SPSPGate F (K * t * (n * n)) :=
  ⟨1, List.ofFn fun β : Fin K => blockMat F n K t β (τ β.castSucc) (τ β.succ)⟩

/-- **Tavenas's depth-4 circuit for `IMM`:** one product gate for every boundary assignment that
starts and ends at index `0`. -/
noncomputable def tavenasCircuit (F : Type) [CommSemiring F] (n K t : Nat) [NeZero n] :
    SigmaPiSigmaPi F (K * t * (n * n)) :=
  ⟨(Finset.univ.filter fun τ : Fin (K + 1) → Fin n => IsIMMPath τ).toList.map
    (tavenasGate F n K t)⟩

/-- The gate of `τ` computes `∏_β (blockMat β)_{τ β, τ (β + 1)}`. -/
theorem tavenasGate_eval (F : Type) [CommSemiring F] (n K t : Nat) (τ : Fin (K + 1) → Fin n) :
    (tavenasGate F n K t τ).eval =
      ∏ β : Fin K, blockMat F n K t β (τ β.castSucc) (τ β.succ) := by
  rw [SPSPGate.eval, tavenasGate, List.prod_ofFn, MvPolynomial.C_1, one_mul]

/-- **Correctness:** `tavenasCircuit` computes `IMM_{n, K t}`. -/
theorem tavenasCircuit_eval (F : Type) [CommSemiring F] (n K t : Nat) [NeZero n] :
    (tavenasCircuit F n K t).eval = immPoly F n (K * t) := by
  rw [SigmaPiSigmaPi.eval, tavenasCircuit, List.map_map, Finset.sum_map_toList,
    Finset.sum_filter, immPoly, ← prod_blockMat, list_ofFn_prod_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Function.comp, tavenasGate_eval]

/-- The top fan-in of `tavenasCircuit` is at most `n^{K+1}`. -/
theorem tavenasCircuit_size_le (F : Type) [CommSemiring F] (n K t : Nat) [NeZero n] :
    (tavenasCircuit F n K t).size ≤ n ^ (K + 1) := by
  rw [SigmaPiSigmaPi.size, tavenasCircuit, List.length_map, Finset.length_toList]
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Every gate has exactly `K` factors, each of total degree `≤ t`: `HasBounds K t`. -/
theorem tavenasCircuit_hasBounds (F : Type) [CommSemiring F] (n K t : Nat) [NeZero n] :
    (tavenasCircuit F n K t).HasBounds K t := by
  intro G hG
  simp only [tavenasCircuit, List.mem_map] at hG
  obtain ⟨τ, _, rfl⟩ := hG
  refine ⟨by simp [tavenasGate], fun Q hQ => ?_⟩
  simp only [tavenasGate, List.mem_ofFn] at hQ
  obtain ⟨β, rfl⟩ := hQ
  exact blockMat_totalDegree_le F n K t β _ _

/-- Factor degrees sum to at most `K t`: `HasDegSumBounds (K t) t`. -/
theorem tavenasCircuit_hasDegSumBounds (F : Type) [CommSemiring F] (n K t : Nat) [NeZero n] :
    (tavenasCircuit F n K t).HasDegSumBounds (K * t) t := by
  intro G hG
  refine ⟨((tavenasCircuit_hasBounds F n K t) G hG).2, ?_⟩
  simp only [tavenasCircuit, List.mem_map] at hG
  obtain ⟨τ, _, rfl⟩ := hG
  simp only [tavenasGate, List.map_ofFn, List.sum_ofFn, Function.comp]
  calc (∑ β : Fin K, (blockMat F n K t β (τ β.castSucc) (τ β.succ)).totalDegree)
      ≤ ∑ _β : Fin K, t := Finset.sum_le_sum fun β _ => blockMat_totalDegree_le F n K t β _ _
    _ = K * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Every gate of `tavenasCircuit` computes a homogeneous polynomial of degree `K t`. -/
theorem tavenasCircuit_isHomogeneous (F : Type) [CommSemiring F] (n K t : Nat) [NeZero n] :
    (tavenasCircuit F n K t).IsHomogeneous (K * t) := by
  intro G hG
  simp only [tavenasCircuit, List.mem_map] at hG
  obtain ⟨τ, _, rfl⟩ := hG
  rw [tavenasGate_eval]
  have h := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun β : Fin K => blockMat F n K t β (τ β.castSucc) (τ β.succ)) (fun _ => t)
    (fun β _ => blockMat_isHomogeneous F n K t β _ _)
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h

/-- **Tavenas's depth-4 upper bound for `IMM` (`tavenas_imm_depth4_ub`):** over every commutative
semiring, `IMM_{n, K t}` is computed by a homogeneous `ΣΠ^{[K]}ΣΠ^{[t]}` circuit of top fan-in at
most `n^{K+1}` satisfying the degree-sum bound `HasDegSumBounds (K t) t`. -/
theorem tavenas_imm_depth4_ub (F : Type) [CommSemiring F] (n K t : Nat) [NeZero n] :
    ∃ C : SigmaPiSigmaPi F (K * t * (n * n)),
      C.eval = immPoly F n (K * t) ∧ C.size ≤ n ^ (K + 1) ∧ C.HasBounds K t ∧
        C.HasDegSumBounds (K * t) t ∧ C.IsHomogeneous (K * t) :=
  ⟨tavenasCircuit F n K t, tavenasCircuit_eval F n K t, tavenasCircuit_size_le F n K t,
    tavenasCircuit_hasBounds F n K t, tavenasCircuit_hasDegSumBounds F n K t,
    tavenasCircuit_isHomogeneous F n K t⟩

/-- **The `n^{O(√d)}` case:** for `d = t²`, `IMM_{n,d}` has a homogeneous `ΣΠ^{[t]}ΣΠ^{[t]}`
circuit of top fan-in at most `n^{t+1} = n^{√d + 1}`. -/
theorem tavenas_imm_sqrt_ub (F : Type) [CommSemiring F] (n t : Nat) [NeZero n] :
    ∃ C : SigmaPiSigmaPi F (t * t * (n * n)),
      C.eval = immPoly F n (t * t) ∧ C.size ≤ n ^ (t + 1) ∧ C.HasBounds t t ∧
        C.HasDegSumBounds (t * t) t ∧ C.IsHomogeneous (t * t) :=
  tavenas_imm_depth4_ub F n t t

/-! ## Section 3: Optimality of Tavenas's construction for `IMM` -/

/-- The lower-bound exponent is linear in the number of blocks:
`(K - 2)/3 ≤ (K t - 1)/(2t + 1)` whenever `t ≥ 1`. -/
theorem blocks_div_three_le (K t : Nat) (ht : 1 ≤ t) :
    (K - 2) / 3 ≤ (K * t - 1) / (2 * t + 1) := by
  rcases Nat.lt_or_ge K 3 with hK | hK
  · have : (K - 2) / 3 = 0 := by omega
    rw [this]
    exact Nat.zero_le _
  · obtain ⟨K', rfl⟩ : ∃ K', K = K' + 3 := ⟨K - 3, by omega⟩
    rw [Nat.le_div_iff_mul_le (by omega)]
    set a := (K' + 3 - 2) / 3
    have h3 : 3 * a ≤ K' + 1 := by omega
    have hkey : a * (2 * t + 1) + 1 ≤ (K' + 3) * t := by
      nlinarith [Nat.mul_le_mul_right (2 * t + 1) h3, Nat.mul_le_mul_left K' ht]
    omega

/-- **Optimality of Tavenas for `IMM` (`flms_tavenas_optimal`):** for `n ≥ 3072²`, `t ≥ 1` and
`2t + 2 ≤ K t`, (1) `IMM_{n, K t}` has a degree-sum-bounded `ΣΠΣΠ^{[t]}` circuit of top fan-in
`≤ n^{K+1}`; (2) every such circuit has `n^{(Kt - 1)/(2t + 1)} ≤ 2^16 · s^4`; and (3) the
lower-bound exponent is at least `(K - 2)/3`. So the optimal top fan-in is `n^{Θ(K)}`. -/
theorem flms_tavenas_optimal (F : Type) [Field F] {n K t : Nat} [NeZero n]
    (hn : 3072 ^ 2 ≤ n) (ht : 1 ≤ t) (hKt : 2 * t + 2 ≤ K * t) :
    (∃ C : SigmaPiSigmaPi F (K * t * (n * n)),
        C.eval = immPoly F n (K * t) ∧ C.HasDegSumBounds (K * t) t ∧ C.size ≤ n ^ (K + 1)) ∧
      (∀ C : SigmaPiSigmaPi F (K * t * (n * n)), C.HasDegSumBounds (K * t) t →
        C.eval = immPoly F n (K * t) →
          n ^ ((K * t - 1) / (2 * t + 1)) ≤ 2 ^ 16 * C.size ^ 4) ∧
      (K - 2) / 3 ≤ (K * t - 1) / (2 * t + 1) :=
  ⟨⟨tavenasCircuit F n K t, tavenasCircuit_eval F n K t, tavenasCircuit_hasDegSumBounds F n K t,
      tavenasCircuit_size_le F n K t⟩,
    fun C hC heval => flms_imm_degSum_depth4_lb_clean F hn ht hKt C hC heval,
    blocks_div_three_le K t ht⟩

/-- **Linear-exponent form of the lower bound:** every degree-sum-bounded `ΣΠΣΠ^{[t]}` circuit
for `IMM_{n, K t}` (with the hypotheses of `flms_tavenas_optimal`) has
`n^{(K - 2)/3} ≤ 2^16 · s^4`, against Tavenas's `s ≤ n^{K+1}`. -/
theorem flms_imm_blocks_lb (F : Type) [Field F] {n K t : Nat} [NeZero n]
    (hn : 3072 ^ 2 ≤ n) (ht : 1 ≤ t) (hKt : 2 * t + 2 ≤ K * t)
    (C : SigmaPiSigmaPi F (K * t * (n * n))) (hC : C.HasDegSumBounds (K * t) t)
    (heval : C.eval = immPoly F n (K * t)) :
    n ^ ((K - 2) / 3) ≤ 2 ^ 16 * C.size ^ 4 := by
  have hn1 : 1 ≤ n := by nlinarith
  exact (Nat.pow_le_pow_right hn1 (blocks_div_three_le K t ht)).trans
    ((flms_tavenas_optimal F hn ht hKt).2.1 C hC heval)

/-! ## Section 4: Polynomial-size ABPs versus `n^{Ω(√d)}` depth-4 circuits -/

/-- The `√d` lower-bound exponent: `(⌊√d⌋ - 2)/3 ≤ (d - 1)/(2⌊√d⌋ + 1)`. -/
theorem sqrt_exponent_le (d : Nat) :
    (Nat.sqrt d - 2) / 3 ≤ (d - 1) / (2 * Nat.sqrt d + 1) := by
  set s := Nat.sqrt d
  have hs : s * s ≤ d := Nat.sqrt_le d
  rcases Nat.lt_or_ge s 3 with hs3 | hs3
  · have : (s - 2) / 3 = 0 := by omega
    rw [this]
    exact Nat.zero_le _
  · rw [Nat.le_div_iff_mul_le (by omega)]
    set a := (s - 2) / 3
    have h3 : 3 * a ≤ s - 2 := by omega
    obtain ⟨s', hs'⟩ : ∃ s', s = s' + 3 := ⟨s - 3, by omega⟩
    rw [hs'] at h3 hs
    have h3' : 3 * a ≤ s' + 1 := by omega
    have hkey : a * (2 * (s' + 3) + 1) + 1 ≤ (s' + 3) * (s' + 3) := by
      nlinarith [Nat.mul_le_mul_right (2 * (s' + 3) + 1) h3']
    rw [hs']
    omega

/-- **ABP versus `√d`-bottom-degree depth 4 (`imm_abp_vs_sqrt_depth4_separation`):** for
`n ≥ 3072²` and `2⌊√d⌋ + 2 ≤ d`, `IMM_{n,d}` is computed by a layered ABP with `d · n²` edges,
while every degree-sum-bounded `ΣΠΣΠ^{[⌊√d⌋]}` circuit computing it satisfies
`n^{(⌊√d⌋ - 2)/3} ≤ 2^16 · s^4`, so `s ≥ n^{(⌊√d⌋ - 2)/12} / 16`. -/
theorem imm_abp_vs_sqrt_depth4_separation (F : Type) [Field F] {n d : Nat} [NeZero n]
    (hn : 3072 ^ 2 ≤ n) (hd : 2 * Nat.sqrt d + 2 ≤ d) :
    (∃ A : LayeredABP F (d * (n * n)) n d, A.eval 0 0 = immPoly F n d ∧ A.size = d * (n * n)) ∧
      ∀ C : SigmaPiSigmaPi F (d * (n * n)), C.HasDegSumBounds d (Nat.sqrt d) →
        C.eval = immPoly F n d → n ^ ((Nat.sqrt d - 2) / 3) ≤ 2 ^ 16 * C.size ^ 4 := by
  refine ⟨⟨immABP F n d, immABP_eval F n d, immABP_size F n d⟩, fun C hC heval => ?_⟩
  have hs1 : 1 ≤ Nat.sqrt d := Nat.le_sqrt.mpr (by omega)
  have hn1 : 1 ≤ n := by nlinarith
  exact (Nat.pow_le_pow_right hn1 (sqrt_exponent_le d)).trans
    (flms_imm_degSum_depth4_lb_clean F hn hs1 hd C hC heval)

end PNP.FLMSTavenasOptimalityAndChasm
