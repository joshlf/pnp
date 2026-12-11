/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AnalyticRankAndBiasCore
import PNP.AnalyticRankBiasAndNOFCorrelationAtlas
import PNP.BHHKK18SubspaceTensorProbCore
import PNP.EGOWSubadditiveRankMeasureCore
import PNP.HK71BilinearTensorRankCore
import PNP.HK71TwoByTwoRankSevenTheorem
import PNP.LovettAnalyticSubadditivityAndPRBound

/-!
# Bias, Partition Correlation, and Bilinear Tensor Rank Lower Bounds (`BHHKK18 §§3.4, 4.1–4.3`)

This module formalizes Section 3.4 and Sections 4.1–4.3 (excluding Theorem 4.9 / `[MRR+77]`) of
Abhishek Bhrushundi, Prahladh Harsha, Pooya Hatami, Swastik Kopparty, and Mrinal Kumar,
*On Multilinear Forms: Bias, Correlation, and Tensor Rank* (`arXiv:1804.09124v2`; conference
version *APPROX/RANDOM 2020*, `doi:10.4230/LIPIcs.APPROX/RANDOM.2020.29`), completely self-contained
with zero external theorems:

1. **Explicit `d`-Linear Forms & Partition Correlation (`§3.4`, `Fact 3.13`, `Lemma 3.12`):**
   - Instantiates `GF2 k := GaloisField 2 k`, `gf2Trace k`, `gf2Equiv k hk`, and linear-form trace
     duality (`gf2Trace_linearForm_repr`).
   - Proves `bhhkk18_fact_3_13` (`Pr[h(x) = a] ≤ Pr[h(x) = 0]`) and the repaired
     `bhhkk18_lemma_3_12` showing `f(x) = Tr(x₁ ⋯ x_{d-1} · x_d)` has correlation at most
     `(d - 1) · 2^{-k}` with any partition-respecting `(d - 1)`-linear form (fixing the `g_i` ->
     `v_i` notation in eq. (8)).
2. **Small Bias Implies Large Tensor Rank (`§4.1`, `Thm 4.1`, `Lems 4.2–4.3`, `Cors 4.4–4.5`):**
   - Proves `bhhkk18_lemma_4_2` by direct induction on `d ≥ 1` (`Pr[∀ i, M_i x = 0] ≥ (1 - 2^{-d})^t`),
     `bhhkk18_theorem_4_1` (`bias(P) ≥ (1 - 2^{1-d})^t`), `bhhkk18_theorem_4_1_tensorSpace` bridging
     `EGOWSubadditiveRankMeasureCore.HasTensorRankAtMost`, `bhhkk18_lemma_4_3` (random rank-`t`
     expected bias upper bound), `bhhkk18_corollary_4_4` (`d = 2`), and `bhhkk18_corollary_4_5`
     (`d = 3`, bridging `HK71BilinearTensorRankCore.HasBilinearDecomp` and `bilinearRank`).
3. **Trace Tensor Rank Lower Bound (`§4.2`, `Lemma 4.6`, Repaired `Corollary 4.7`):**
   - Defines `traceTensor k hk : Tensor3 (ZMod 2) k k k`, proves `bhhkk18_lemma_4_6`
     (`bias = 2^{1-k} - 2^{-2k}`), and proves repaired `bhhkk18_corollary_4_7` (`(k - 1) log_{4/3} 2 <
     bilinearRank (traceTensor k hk)` for all `k ≥ 1`, universal `2.409 k ≤ bilinearRank` for
     `k ≥ 5649`, symmetric Karatsuba `k(k + 1)/2` witnesses for `k = 1, 2, 3`, and explicit
     threshold falsifiers at `k = 4732` and `k = 5648`).
4. **Matrix Multiplication Rank & Matrix Rank Distribution (`§4.3`, Repaired `Claim 4.12`,
   `Lemma 4.10`, `Theorem 4.11`):**
   - Proves repaired `bhhkk18_claim_4_12` (`Pr[rank(y) = r] ≤ 4 · 2^{-(n-r)^2}` via full-rank
     factorization `A * B`, invertible `r × r` matrix action, and Weierstrass bound
     `∏_{j=1}^r (1 - 2^{-j}) ≥ 1/4 + 2^{-(r+1)}`) plus `n = 2` exact counts `{0: 1, 1: 9, 2: 6}`
     and falsifier (`9/16 > 1/2`).
   - Proves repaired `bhhkk18_lemma_4_10` (`bias(M_n) ≤ (4n + 1) · 2^{-3n^2/4}` + `n = 1` `3/4`
     falsifier) and repaired `bhhkk18_theorem_4_11` (`n = 1, 2` falsifiers atop
     `HK71TwoByTwoRankSevenTheorem.hk71_zmod2_exact_rank_seven`, exact `(4/3)^t` lower bound for
     all `n ≥ 1`, and `1.8 n^2 ≤ bilinearRank (matMulTensor (ZMod 2) n n n)` for all `n ≥ 50`).
-/

set_option autoImplicit false

namespace PNP.BHHKK18TensorRankBiasTheorem

open scoped BigOperators Matrix
open PNP.AnalyticRankAndBiasCore
open PNP.AnalyticRankBiasAndNOFCorrelationAtlas
open PNP.BHHKK18SubspaceTensorProbCore
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.HK71BilinearTensorRankCore
open PNP.HK71TwoByTwoRankSevenTheorem

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def fastPowAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, a, b =>
      if b = 0 then 1 else
        let h := fastPowAux fuel a (b / 2)
        if b % 2 = 0 then h * h else a * (h * h)

private theorem fastPowAux_eq : ∀ fuel a b : Nat, b < 2 ^ fuel → fastPowAux fuel a b = a ^ b
  | 0, a, b, hb => by
      have : b = 0 := by omega
      subst this; rfl
  | fuel + 1, a, b, hb => by
      dsimp only [fastPowAux]
      split_ifs with hb0 hev
      · subst hb0; rfl
      · have ih := fastPowAux_eq fuel a (b / 2) (by rw [pow_succ'] at hb; omega)
        rw [ih, ← pow_add]; congr 1; omega
      · have ih := fastPowAux_eq fuel a (b / 2) (by rw [pow_succ'] at hb; omega)
        rw [ih, ← pow_add, ← pow_succ']; congr 1; omega

private theorem z2Sign_sub (a b : ZMod 2) : z2Sign (a - b) = z2Sign b * z2Sign a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

open Classical in
private theorem sum_z2Sign_linearForm_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [DecidableEq V] (L : V →ₗ[ZMod 2] ZMod 2) :
    (∑ v : V, z2Sign (L v)) = if L = 0 then (Fintype.card V : ℤ) else 0 := by
  by_cases h0 : L = 0
  · subst h0; simp [z2Sign_zero]
  · simp only [h0, ↓reduceIte]
    have hex : ∃ v₀ : V, L v₀ = 1 := by
      by_contra hne
      push Not at hne
      apply h0
      ext v
      rcases zmod2_eq_zero_or_one (L v) with hv0 | hv1
      · exact hv0
      · exact absurd hv1 (hne v)
    obtain ⟨v₀, hv₀⟩ := hex
    have hbij : Finset.univ.filter (fun v : V => L v = 1) =
        (Finset.univ.filter (fun v : V => L v = 0)).image (fun v => v + v₀) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hv
        refine ⟨v - v₀, ?_, sub_add_cancel v v₀⟩
        rw [map_sub, hv, hv₀, sub_self]
      · rintro ⟨w, hw, rfl⟩
        rw [map_add, hw, hv₀, zero_add]
    have hcard : (Finset.univ.filter (fun v : V => L v = 1)).card =
        (Finset.univ.filter (fun v : V => L v = 0)).card := by
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
    have hsplit : (∑ v : V, z2Sign (L v)) =
        (∑ v ∈ Finset.univ.filter (fun v : V => L v = 0), z2Sign (L v)) +
          (∑ v ∈ Finset.univ.filter (fun v : V => L v = 1), z2Sign (L v)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => L v = 0)]
      congr 2; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_eq_zero_or_one (L v) with h | h <;> simp [h]
    rw [hsplit]
    have hs0 : (∑ v ∈ Finset.univ.filter (fun v : V => L v = 0), z2Sign (L v)) =
        ((Finset.univ.filter (fun v : V => L v = 0)).card : ℤ) := by
      rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2, z2Sign_zero]]
      simp
    have hs1 : (∑ v ∈ Finset.univ.filter (fun v : V => L v = 1), z2Sign (L v)) =
        -((Finset.univ.filter (fun v : V => L v = 1)).card : ℤ) := by
      rw [Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2, z2Sign_one]]
      simp
    rw [hs0, hs1, hcard, add_neg_cancel]

private theorem sum_z2Sign_linearForm_nonneg {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [DecidableEq V] (L : V →ₗ[ZMod 2] ZMod 2) :
    0 ≤ ∑ v : V, z2Sign (L v) := by
  rw [sum_z2Sign_linearForm_eq]
  split_ifs <;> positivity

/-! ## Section 1: Finite-Field Trace & Explicit `d`-Linear Partition Correlation (`§3.4`) -/

section Section34Correlation

/-- The finite field `𝔽_{2^k}` realized as `GaloisField 2 k`. -/
abbrev GF2 (k : Nat) : Type := GaloisField 2 k

private theorem ringChar_gf2 (k : Nat) : ringChar (GF2 k) = 2 :=
  ringChar.eq_iff.mpr (inferInstance : CharP (GF2 k) 2)

/-- The `𝔽₂`-linear field trace map `Tr : GF2 k →ₗ[ZMod 2] ZMod 2`. -/
noncomputable def gf2Trace (k : Nat) : GF2 k →ₗ[ZMod 2] ZMod 2 :=
  Algebra.trace (ZMod 2) (GF2 k)

private theorem trace_nondeg_aux (k : Nat) :
    ∀ {p : Nat} [Algebra (ZMod p) (GF2 k)], p = ringChar (GF2 k) →
      ∀ {a : GF2 k}, a ≠ 0 → ∃ b : GF2 k, Algebra.trace (ZMod p) (GF2 k) (a * b) ≠ 0 := by
  intro p _ hp a ha
  subst hp
  exact FiniteField.trace_to_zmod_nondegenerate (GF2 k) ha

/-- Nondegeneracy of the finite-field trace map on `GF2 k`. -/
theorem gf2Trace_nondegenerate {k : Nat} {a : GF2 k} (ha : a ≠ 0) :
    ∃ b : GF2 k, gf2Trace k (a * b) ≠ 0 :=
  trace_nondeg_aux k (ringChar_gf2 k).symm ha

/-- Canonical `𝔽₂`-linear isomorphism `(Fin k → ZMod 2) ≃ₗ[ZMod 2] GF2 k` for `1 ≤ k`. -/
noncomputable def gf2Equiv (k : Nat) (hk : 1 ≤ k) : (Fin k → ZMod 2) ≃ₗ[ZMod 2] GF2 k :=
  LinearEquiv.ofFinrankEq (Fin k → ZMod 2) (GF2 k)
    (by rw [Module.finrank_fin_fun, GaloisField.finrank 2 (by omega)])

/-- Every `𝔽₂`-linear form `ℓ : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2` (`1 ≤ k`) has a unique
trace representation `x ↦ gf2Trace k (u * gf2Equiv k hk x)`. -/
theorem gf2Trace_linearForm_repr (k : Nat) (hk : 1 ≤ k)
    (ℓ : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃! u : GF2 k, ∀ x : Fin k → ZMod 2, ℓ x = gf2Trace k (u * gf2Equiv k hk x) := by
  classical
  let dualMap : GF2 k →ₗ[ZMod 2] ((Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun u =>
        { toFun := fun x => gf2Trace k (u * gf2Equiv k hk x)
          map_add' := fun x y => by rw [map_add, mul_add, map_add]
          map_smul' := fun c x => by
            rw [map_smul, mul_smul_comm, map_smul, RingHom.id_apply] }
      map_add' := fun u v => by ext x; simp [add_mul, map_add]
      map_smul' := fun c u => by ext x; simp [map_smul] }
  have hinj : Function.Injective dualMap := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hu0
    obtain ⟨b, hb⟩ := gf2Trace_nondegenerate hu0
    obtain ⟨x, rfl⟩ := (gf2Equiv k hk).surjective b
    exact hb (LinearMap.congr_fun hu x)
  let _instF : Fintype (GF2 k) := Fintype.ofFinite (GF2 k)
  let dualIso : ((Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2) ≃ (Fin k → ZMod 2) :=
    { toFun := fun f i => f (stdBasisVec i)
      invFun := fun c =>
        { toFun := fun x => ∑ i : Fin k, c i * x i
          map_add' := fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun s x => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring }
      left_inv := fun f => by
        apply LinearMap.ext; intro x
        have hfx : f x = ∑ i : Fin k, f (stdBasisVec i) * x i := by
          have hx : x = ∑ i : Fin k, x i • stdBasisVec i := by
            ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
            · simp [stdBasisVec]
            · intro i _ hne; simp [stdBasisVec, hne.symm]
            · intro h; exact absurd (Finset.mem_univ j) h
          calc f x = f (∑ i : Fin k, x i • stdBasisVec i) := congrArg f hx
            _ = ∑ i : Fin k, f (x i • stdBasisVec i) := map_sum f _ Finset.univ
            _ = ∑ i : Fin k, f (stdBasisVec i) * x i :=
                Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
        exact hfx.symm
      right_inv := fun c => by
        ext i
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i]
        · simp [stdBasisVec]
        · intro j _ hne; simp [stdBasisVec, hne]
        · intro h; exact absurd (Finset.mem_univ i) h }
  let _instL : Fintype ((Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
    Fintype.ofEquiv (Fin k → ZMod 2) dualIso.symm
  have hcard1 : Fintype.card (GF2 k) = 2 ^ k := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := GF2 k)
    rwa [ZMod.card, GaloisField.finrank 2 (by omega)] at hc
  have hcard2 : Fintype.card ((Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2) = 2 ^ k := by
    rw [Fintype.card_congr dualIso]
    simp [ZMod.card]
  have hbij : Function.Bijective dualMap :=
    (Fintype.bijective_iff_injective_and_card dualMap).mpr ⟨hinj, hcard1.trans hcard2.symm⟩
  obtain ⟨u, hu⟩ := hbij.surjective ℓ
  refine ⟨u, fun x => (LinearMap.congr_fun hu x).symm, fun v hv => hinj ?_⟩
  exact LinearMap.ext fun x => (hv x).symm.trans (LinearMap.congr_fun hu x).symm

/-- **BHHKK18 Fact 3.13:**
For any linear map `h : V →ₗ[ZMod 2] W` over a finite vector space and any `a : W`,
`Pr_{x}[h(x) = a] ≤ Pr_{x}[h(x) = 0]`. -/
theorem bhhkk18_fact_3_13 {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [DecidableEq V] [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]
    (h : V →ₗ[ZMod 2] W) (a : W) :
    ((Finset.univ.filter (fun x : V => h x = a)).card : ℚ) / (Fintype.card V : ℚ) ≤
      ((Finset.univ.filter (fun x : V => h x = 0)).card : ℚ) / (Fintype.card V : ℚ) := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  by_cases hne : (Finset.univ.filter (fun x : V => h x = a)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀' : h x₀ = a := (Finset.mem_filter.mp hx₀).2
    refine Finset.card_le_card_of_injOn (fun x => x - x₀) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [map_sub, hx.2, hx₀', sub_self]⟩
    · intro x₁ _ x₂ _ heq
      exact sub_left_injective heq
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Explicit `(d + 1)`-linear form `f(x₀, ..., x_{d-1}, x_d) = Tr((∏ i, φ(x_i)) * φ(x_d))`
on `(Fin k → ZMod 2)^(d + 1)`. -/
noncomputable def traceMultilinearForm (d k : Nat) (hk : 1 ≤ k) :
    MArg (ZMod 2) (fun _ : Fin (d + 1) => k) → ZMod 2 :=
  fun x =>
    gf2Trace k ((∏ i : Fin d, gf2Equiv k hk (x i.castSucc)) * gf2Equiv k hk (x (Fin.last d)))

/-- Explicit `(d + 1)`-tensor over `ZMod 2` whose multilinear evaluation equals
`traceMultilinearForm d k hk`. -/
noncomputable def traceMTensor (d k : Nat) (hk : 1 ≤ k) :
    MTensor (ZMod 2) (fun _ : Fin (d + 1) => k) :=
  fun idx => traceMultilinearForm d k hk (fun m => stdBasisVec (idx m))

private theorem vec_eq_sum_stdBasisVec {k : Nat} (v : Fin k → ZMod 2) :
    v = ∑ j : Fin k, v j • stdBasisVec j := by
  ext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp [stdBasisVec]
  · intro j _ hne; simp [stdBasisVec, hne.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Exact multilinear expansion: `evalMTensor (traceMTensor d k hk) x = traceMultilinearForm d k hk x`. -/
theorem evalMTensor_traceMTensor (d k : Nat) (hk : 1 ≤ k)
    (x : MArg (ZMod 2) (fun _ : Fin (d + 1) => k)) :
    evalMTensor (traceMTensor d k hk) x = traceMultilinearForm d k hk x := by
  let φ := gf2Equiv k hk
  have hx : ∀ m : Fin (d + 1), φ (x m) = ∑ j : Fin k, x m j • φ (stdBasisVec j) := fun m => by
    conv_lhs => rw [vec_eq_sum_stdBasisVec (x m), map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul φ (x m j) (stdBasisVec j)
  have hprod : (∏ m : Fin d, φ (x m.castSucc)) * φ (x (Fin.last d)) =
      ∑ idx : (Fin (d + 1) → Fin k),
        (∏ m : Fin (d + 1), x m (idx m)) •
          ((∏ i : Fin d, φ (stdBasisVec (idx i.castSucc))) *
            φ (stdBasisVec (idx (Fin.last d)))) := by
    have hfull : (∏ m : Fin (d + 1), φ (x m)) =
        ∑ idx : (Fin (d + 1) → Fin k),
          (∏ m : Fin (d + 1), x m (idx m)) • ∏ m : Fin (d + 1), φ (stdBasisVec (idx m)) := by
      calc ∏ m : Fin (d + 1), φ (x m)
          = ∏ m : Fin (d + 1), ∑ j : Fin k, x m j • φ (stdBasisVec j) :=
              Finset.prod_congr rfl fun m _ => hx m
        _ = ∑ idx : (Fin (d + 1) → Fin k),
              ∏ m : Fin (d + 1), (x m (idx m) • φ (stdBasisVec (idx m))) :=
              Fintype.prod_sum fun m j => x m j • φ (stdBasisVec j)
        _ = ∑ idx : (Fin (d + 1) → Fin k),
              (∏ m : Fin (d + 1), x m (idx m)) • ∏ m : Fin (d + 1), φ (stdBasisVec (idx m)) := by
              refine Finset.sum_congr rfl fun idx _ => ?_
              simp only [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
    simpa only [Fin.prod_univ_castSucc] using hfull
  dsimp only [evalMTensor, traceMTensor, traceMultilinearForm]
  conv_rhs => rw [hprod, map_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

open Classical in
private theorem gf2Trace_sum_z2Sign_eq_zero {k : Nat} (hk : 1 ≤ k) {a : GF2 k} (ha : a ≠ 0) :
    (∑ z : Fin k → ZMod 2, z2Sign (gf2Trace k (a * gf2Equiv k hk z))) = 0 := by
  let L : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z => gf2Trace k (a * gf2Equiv k hk z)
      map_add' := fun z₁ z₂ => by rw [map_add, mul_add, map_add]
      map_smul' := fun c z => by rw [map_smul, mul_smul_comm, map_smul, RingHom.id_apply] }
  have hL0 : L ≠ 0 := by
    intro h0
    obtain ⟨b, hb⟩ := gf2Trace_nondegenerate ha
    obtain ⟨z₀, rfl⟩ := (gf2Equiv k hk).surjective b
    exact hb (LinearMap.congr_fun h0 z₀)
  change (∑ z : Fin k → ZMod 2, z2Sign (L z)) = 0
  rw [sum_z2Sign_linearForm_eq, ite_eq_right_iff]
  exact fun h => absurd h hL0

open Classical in
private theorem card_filter_coord_zero {d k : Nat} (i₀ : Fin d) :
    (Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => x i₀ = 0)).card * 2 ^ k =
      2 ^ (d * k) := by
  let splitCoord : (Fin d → Fin k → ZMod 2) ≃
      ({ x : Fin d → Fin k → ZMod 2 // x i₀ = 0 } × (Fin k → ZMod 2)) :=
    { toFun := fun x => (⟨Function.update x i₀ 0, Function.update_self i₀ 0 x⟩, x i₀)
      invFun := fun p => Function.update p.1.1 i₀ p.2
      left_inv := fun x => by
        ext j r
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [hj]
      right_inv := fun ⟨⟨x₀, hx₀⟩, w⟩ => by
        have hupd : Function.update (Function.update x₀ i₀ w) i₀ 0 = x₀ := by
          rw [Function.update_idem, Function.update_eq_self_iff.mpr hx₀.symm]
        exact Prod.ext (Subtype.ext hupd) (by simp) }
  have hcard : (Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => x i₀ = 0)).card =
      Fintype.card { x : Fin d → Fin k → ZMod 2 // x i₀ = 0 } := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have htot := Fintype.card_congr splitCoord
  rw [Fintype.card_prod, ← hcard] at htot
  have hdom : Fintype.card (Fin d → Fin k → ZMod 2) = 2 ^ (d * k) := by
    simp [ZMod.card, ← pow_mul, mul_comm]
  have hk : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by simp [ZMod.card]
  rw [hdom, hk] at htot
  exact htot.symm

open Classical in
private theorem prob_gf2_prod_eq_zero {d k : Nat} (hk : 1 ≤ k) :
    ((Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 =>
        (∏ i : Fin d, gf2Equiv k hk (x i)) = 0)).card : ℚ) /
        ((2 : ℚ) ^ (d * k)) ≤
      (d : ℚ) / ((2 : ℚ) ^ k) := by
  have hsub : Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 =>
        (∏ i : Fin d, gf2Equiv k hk (x i)) = 0) ⊆
      (Finset.univ : Finset (Fin d)).biUnion fun i₀ =>
        Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => x i₀ = 0) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hx.2
    rw [Finset.mem_biUnion]
    refine ⟨i₀, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact (gf2Equiv k hk).injective (hi₀.trans (map_zero _).symm)
  have hcard_i : ∀ i₀ : Fin d,
      (Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => x i₀ = 0)).card =
        2 ^ ((d - 1) * k) := by
    intro i₀
    have hsplit := card_filter_coord_zero (k := k) i₀
    rcases Nat.eq_zero_or_pos d with rfl | _hdpos
    · exact Fin.elim0 i₀
    · have hexp : d * k = (d - 1) * k + k := by
        cases d with | zero => omega | succ m => simp [Nat.succ_mul]
      rw [hexp, pow_add] at hsplit
      exact Nat.mul_right_cancel (pow_pos (by decide : 0 < 2) k) hsplit
  have hle : ((Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 =>
        (∏ i : Fin d, gf2Equiv k hk (x i)) = 0)).card : ℚ) ≤
      (d : ℚ) * ((2 : ℚ) ^ ((d - 1) * k)) := by
    let F0 : Fin d → Finset (Fin d → Fin k → ZMod 2) := fun i₀ =>
      Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => x i₀ = 0)
    have hnat : (Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 =>
        (∏ i : Fin d, gf2Equiv k hk (x i)) = 0)).card ≤ d * 2 ^ ((d - 1) * k) := by
      calc (Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 =>
              (∏ i : Fin d, gf2Equiv k hk (x i)) = 0)).card
          ≤ ((Finset.univ : Finset (Fin d)).biUnion F0).card := Finset.card_le_card hsub
        _ ≤ ∑ i₀ : Fin d, (F0 i₀).card := Finset.card_biUnion_le
        _ = ∑ _i₀ : Fin d, 2 ^ ((d - 1) * k) := Finset.sum_congr rfl fun i₀ _ => hcard_i i₀
        _ = d * 2 ^ ((d - 1) * k) := by simp
    exact_mod_cast hnat
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp only [Nat.zero_mul, pow_zero, div_one, Nat.cast_zero, zero_div]
    have hf : (Finset.univ.filter (fun x : Fin 0 → Fin k → ZMod 2 =>
        (∏ i : Fin 0, gf2Equiv k hk (x i)) = 0)) = ∅ := by
      ext x; simp
    rw [hf, Finset.card_empty]; norm_num
  · have hexp : (2 : ℚ) ^ (d * k) = (2 : ℚ) ^ ((d - 1) * k) * (2 : ℚ) ^ k := by
      rw [← pow_add]; congr 1
      cases d with | zero => omega | succ m => simp [Nat.succ_mul]
    rw [hexp, div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((Finset.univ.filter _).card : ℚ) * (2 : ℚ) ^ k
        ≤ ((d : ℚ) * (2 : ℚ) ^ ((d - 1) * k)) * (2 : ℚ) ^ k :=
            mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (d : ℚ) * ((2 : ℚ) ^ ((d - 1) * k) * (2 : ℚ) ^ k) := by ring

private def vecSnoc {d k : Nat} (xp : Fin d → Fin k → ZMod 2)
    (z : Fin k → ZMod 2) : Fin (d + 1) → Fin k → ZMod 2 :=
  fun m => if h : m.val < d then xp ⟨m.val, h⟩ else z

private theorem vecSnoc_castSucc {d k : Nat} (xp : Fin d → Fin k → ZMod 2)
    (z : Fin k → ZMod 2) (j : Fin d) : vecSnoc xp z j.castSucc = xp j := by
  simp [vecSnoc]

private theorem vecSnoc_last {d k : Nat} (xp : Fin d → Fin k → ZMod 2)
    (z : Fin k → ZMod 2) : vecSnoc xp z (Fin.last d) = z := by
  simp [vecSnoc]

/-- **BHHKK18 Lemma 3.12 (Repaired Partition-Respecting `(d-1)`-Linear Correlation Bound):**
Over `(𝔽_{2^k})^{d+1}`, let `f(x) = Tr((∏_{i < d} x_i) · x_d)` and let
`g(x) = ∑_{i < d} Tr(v_i(x_{[d] \ {i}}) · x_d) + gLast(x_0, ..., x_{d-1})` be any
partition-respecting `d`-linear form (`v_i` independent of coordinate `i` and additive in each
coordinate `j ≠ i`, fixing eq. (8)'s `g_i` -> `v_i` typo).
Then `|fnCorrQ f g| ≤ d * 2^{-k}`. (Here `d` is `d_paper - 1`, so for `d_paper`-linear `f` the
bound reads `(d_paper - 1) * 2^{-k}`.) -/
theorem bhhkk18_lemma_3_12 (d k : Nat) (hk : 1 ≤ k)
    (v : Fin d → (Fin d → Fin k → ZMod 2) → GF2 k)
    (hv_indep : ∀ (i : Fin d) (x : Fin d → Fin k → ZMod 2) (w : Fin k → ZMod 2),
      v i (Function.update x i w) = v i x)
    (hv_add : ∀ (i j : Fin d) (x : Fin d → Fin k → ZMod 2) (w₁ w₂ : Fin k → ZMod 2),
      i ≠ j → v i (Function.update x j (w₁ + w₂)) =
        v i (Function.update x j w₁) + v i (Function.update x j w₂))
    (gLast : (Fin d → Fin k → ZMod 2) → ZMod 2) :
    |fnCorrQ (traceMultilinearForm d k hk)
        (fun x => (∑ i : Fin d,
            gf2Trace k (v i (fun j => x j.castSucc) * gf2Equiv k hk (x (Fin.last d)))) +
          gLast (fun j => x j.castSucc))| ≤
      (d : ℚ) / ((2 : ℚ) ^ k) := by
  classical
  let φ := gf2Equiv k hk
  let diff : (Fin d → Fin k → ZMod 2) → GF2 k := fun x =>
    (∏ i : Fin d, φ (x i)) - ∑ i : Fin d, v i x
  let g : MArg (ZMod 2) (fun _ : Fin (d + 1) => k) → ZMod 2 := fun x =>
    (∑ i : Fin d, gf2Trace k (v i (fun j => x j.castSucc) * φ (x (Fin.last d)))) +
      gLast (fun j => x j.castSucc)
  have hcorr_le : |fnCorrQ (traceMultilinearForm d k hk) g| ≤
      ((Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => diff x = 0)).card : ℚ) /
        ((2 : ℚ) ^ (d * k)) := by
    let split : (Fin (d + 1) → Fin k → ZMod 2) ≃
        (Fin d → Fin k → ZMod 2) × (Fin k → ZMod 2) :=
      { toFun := fun x => (fun j => x j.castSucc, x (Fin.last d))
        invFun := fun p => vecSnoc p.1 p.2
        left_inv := fun x => by
          ext m j
          induction m using Fin.lastCases with
          | last => simp [vecSnoc_last]
          | cast i => simp [vecSnoc_castSucc]
        right_inv := fun ⟨p₁, p₂⟩ => Prod.ext (by ext j r; simp [vecSnoc_castSucc])
          (by ext r; simp [vecSnoc_last]) }
    have hsplit_eval : ∀ (xp : Fin d → Fin k → ZMod 2) (z : Fin k → ZMod 2),
        traceMultilinearForm d k hk (vecSnoc xp z) - g (vecSnoc xp z) =
          gf2Trace k (diff xp * φ z) - gLast xp := by
      intro xp z
      have hs1 : (fun j : Fin d => vecSnoc xp z j.castSucc) = xp := by
        ext j r; simp [vecSnoc_castSucc]
      have hs2 : vecSnoc xp z (Fin.last d) = z := vecSnoc_last xp z
      dsimp only [traceMultilinearForm, g, diff]
      simp only [vecSnoc_castSucc, hs2]
      rw [sub_mul, map_sub, Finset.sum_mul, map_sum, add_comm _ (gLast xp),
        sub_add_eq_sub_sub, sub_right_comm]
    have hsum : (∑ x : MArg (ZMod 2) (fun _ : Fin (d + 1) => k),
          z2Sign (traceMultilinearForm d k hk x - g x)) =
        ∑ xp ∈ Finset.univ.filter (fun xp : Fin d → Fin k → ZMod 2 => diff xp = 0),
          z2Sign (gLast xp) * ((2 : ℤ) ^ k) := by
      change (∑ x : Fin (d + 1) → Fin k → ZMod 2,
          z2Sign (traceMultilinearForm d k hk x - g x)) = _
      rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type]
      have hrewrite : ∀ xp : Fin d → Fin k → ZMod 2,
          (∑ z : Fin k → ZMod 2, z2Sign (traceMultilinearForm d k hk (vecSnoc xp z) -
              g (vecSnoc xp z))) =
            if diff xp = 0 then z2Sign (gLast xp) * ((2 : ℤ) ^ k) else 0 := by
        intro xp
        have hlin : (∑ z : Fin k → ZMod 2, z2Sign (traceMultilinearForm d k hk (vecSnoc xp z) -
              g (vecSnoc xp z))) =
            z2Sign (gLast xp) * ∑ z : Fin k → ZMod 2, z2Sign (gf2Trace k (diff xp * φ z)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [hsplit_eval xp z, z2Sign_sub]
        rw [hlin]
        by_cases hd0 : diff xp = 0
        · simp only [hd0, ↓reduceIte, zero_mul, map_zero, z2Sign_zero, Finset.sum_const,
            Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
            mul_one]
          norm_cast
        · simp only [hd0, ↓reduceIte]
          rw [gf2Trace_sum_z2Sign_eq_zero hk hd0, mul_zero]
      have hsimp : (∑ xp : Fin d → Fin k → ZMod 2, ∑ z : Fin k → ZMod 2,
            z2Sign (traceMultilinearForm d k hk (vecSnoc xp z) - g (vecSnoc xp z))) =
          ∑ xp : Fin d → Fin k → ZMod 2,
            (if diff xp = 0 then z2Sign (gLast xp) * ((2 : ℤ) ^ k) else 0) :=
        Finset.sum_congr rfl fun xp _ => hrewrite xp
      change (∑ xp : Fin d → Fin k → ZMod 2, ∑ z : Fin k → ZMod 2,
          z2Sign (traceMultilinearForm d k hk (vecSnoc xp z) - g (vecSnoc xp z))) = _
      rw [hsimp, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have habs_int : |(∑ x : MArg (ZMod 2) (fun _ : Fin (d + 1) => k),
          z2Sign (traceMultilinearForm d k hk x - g x))| ≤
        ((Finset.univ.filter (fun xp : Fin d → Fin k → ZMod 2 => diff xp = 0)).card : ℤ) *
          ((2 : ℤ) ^ k) := by
      rw [hsum]
      calc |∑ xp ∈ Finset.univ.filter (fun xp : Fin d → Fin k → ZMod 2 => diff xp = 0),
              z2Sign (gLast xp) * ((2 : ℤ) ^ k)|
          ≤ ∑ xp ∈ Finset.univ.filter (fun xp : Fin d → Fin k → ZMod 2 => diff xp = 0),
              |z2Sign (gLast xp) * ((2 : ℤ) ^ k)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _xp ∈ Finset.univ.filter (fun xp : Fin d → Fin k → ZMod 2 => diff xp = 0),
              ((2 : ℤ) ^ k) := Finset.sum_congr rfl fun xp _ => by
                have hz : |z2Sign (gLast xp)| = 1 := by
                  rcases zmod2_eq_zero_or_one (gLast xp) with h | h <;>
                    simp [h, z2Sign_zero, z2Sign_one]
                rw [abs_mul, hz, one_mul, abs_of_pos (by positivity)]
        _ = ((Finset.univ.filter (fun xp : Fin d → Fin k → ZMod 2 => diff xp = 0)).card : ℤ) *
              ((2 : ℤ) ^ k) := by simp
    have hcard_dom : (Fintype.card (MArg (ZMod 2) (fun _ : Fin (d + 1) => k)) : ℚ) =
        (2 : ℚ) ^ (d * k) * (2 : ℚ) ^ k := by
      simp [ZMod.card, ← pow_mul, pow_add, mul_comm]
    dsimp only [fnCorrQ, fnBiasQ]
    rw [abs_div, hcard_dom,
      abs_of_pos (mul_pos (pow_pos (by norm_num : (0 : ℚ) < 2) (d * k))
        (pow_pos (by norm_num : (0 : ℚ) < 2) k))]
    have habs_q : (|(∑ x : MArg (ZMod 2) (fun _ : Fin (d + 1) => k),
          (z2Sign (traceMultilinearForm d k hk x - g x) : ℚ))|) ≤
        ((Finset.univ.filter (fun xp : Fin d → Fin k → ZMod 2 => diff xp = 0)).card : ℚ) *
          ((2 : ℚ) ^ k) := by
      exact_mod_cast habs_int
    calc (|(∑ x : MArg (ZMod 2) (fun _ : Fin (d + 1) => k),
            (z2Sign (traceMultilinearForm d k hk x - g x) : ℚ))|) /
            ((2 : ℚ) ^ (d * k) * (2 : ℚ) ^ k)
        ≤ (((Finset.univ.filter (fun xp : Fin d → Fin k → ZMod 2 => diff xp = 0)).card : ℚ) *
            ((2 : ℚ) ^ k)) / ((2 : ℚ) ^ (d * k) * (2 : ℚ) ^ k) :=
            div_le_div_of_nonneg_right habs_q (by positivity)
      _ = ((Finset.univ.filter (fun xp : Fin d → Fin k → ZMod 2 => diff xp = 0)).card : ℚ) /
            ((2 : ℚ) ^ (d * k)) := by
            field_simp
  let prefDiff : Nat → (Fin d → Fin k → ZMod 2) → GF2 k := fun m x =>
    (∏ i : Fin d, φ (x i)) - ∑ i : Fin d with i.val < m, v i x
  have hstep : ∀ m < d,
      (Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => prefDiff (m + 1) x = 0)).card ≤
        (Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => prefDiff m x = 0)).card := by
    intro m hm
    let i₀ : Fin d := ⟨m, hm⟩
    have hsplit_fun : ∀ x : Fin d → Fin k → ZMod 2,
        prefDiff (m + 1) x = prefDiff m x - v i₀ x := fun x => by
      have hf : (Finset.univ.filter (fun i : Fin d => i.val < m + 1)) =
          insert i₀ (Finset.univ.filter (fun i : Fin d => i.val < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, i₀]
        omega
      have hni : i₀ ∉ Finset.univ.filter (fun i : Fin d => i.val < m) := by
        simp [i₀]
      dsimp only [prefDiff]
      rw [hf, Finset.sum_insert hni, sub_add_eq_sub_sub_swap]
    let splitX : (Fin d → Fin k → ZMod 2) ≃
        { x₀ : Fin d → Fin k → ZMod 2 // x₀ i₀ = 0 } × (Fin k → ZMod 2) :=
      { toFun := fun x => (⟨Function.update x i₀ 0, Function.update_self i₀ 0 x⟩, x i₀)
        invFun := fun p => Function.update p.1.1 i₀ p.2
        left_inv := fun x => by
          ext j r
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj]
        right_inv := fun ⟨⟨x₀, hx₀⟩, w⟩ => by
          refine Prod.ext (Subtype.ext ?_) (by simp)
          have hupd : Function.update (Function.update x₀ i₀ w) i₀ 0 = x₀ := by
            rw [Function.update_idem, Function.update_eq_self_iff.mpr hx₀.symm]
          exact hupd }
    have hcard_eq : ∀ (P : (Fin d → Fin k → ZMod 2) → Prop) [DecidablePred P],
        (Finset.univ.filter P).card =
          ∑ x₀ : { x₀ : Fin d → Fin k → ZMod 2 // x₀ i₀ = 0 },
            (Finset.univ.filter (fun w : Fin k → ZMod 2 => P (Function.update x₀.1 i₀ w))).card := by
      intro P _
      rw [← Finset.card_sigma]
      exact Finset.card_bij (fun x _ => ⟨(splitX x).1, (splitX x).2⟩)
        (fun x hx => by
          refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hupd : Function.update (splitX x).1.1 i₀ (splitX x).2 = x := splitX.left_inv x
          rw [hupd]
          exact (Finset.mem_filter.mp hx).2)
        (fun x₁ _ x₂ _ h => splitX.injective (Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)))
        (fun s hs => ⟨splitX.symm (s.1, s.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩, by simp⟩)
    rw [hcard_eq _, hcard_eq _]
    refine Finset.sum_le_sum fun x₀ _ => ?_
    let hLin : (Fin k → ZMod 2) →ₗ[ZMod 2] GF2 k :=
      { toFun := fun w => prefDiff m (Function.update x₀.1 i₀ w)
        map_add' := fun w₁ w₂ => by
          have hprod_add : (∏ i : Fin d, φ (Function.update x₀.1 i₀ (w₁ + w₂) i)) =
              (∏ i : Fin d, φ (Function.update x₀.1 i₀ w₁ i)) +
                (∏ i : Fin d, φ (Function.update x₀.1 i₀ w₂ i)) := by
            have hf : ∀ w : Fin k → ZMod 2,
                (∏ i : Fin d, φ (Function.update x₀.1 i₀ w i)) =
                  (∏ i ∈ Finset.univ.erase i₀, φ (x₀.1 i)) * φ w := fun w => by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self,
                mul_comm]
              congr 1
              exact Finset.prod_congr rfl fun i hi => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            rw [hf (w₁ + w₂), hf w₁, hf w₂, map_add, mul_add]
          have hsum_add : (∑ i : Fin d with i.val < m, v i (Function.update x₀.1 i₀ (w₁ + w₂))) =
              (∑ i : Fin d with i.val < m, v i (Function.update x₀.1 i₀ w₁)) +
                (∑ i : Fin d with i.val < m, v i (Function.update x₀.1 i₀ w₂)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i ≠ i₀ := Fin.ne_of_lt (Fin.lt_def.mpr (Finset.mem_filter.mp hi).2)
            exact hv_add i i₀ x₀.1 w₁ w₂ hne
          dsimp only [prefDiff]
          rw [hprod_add, hsum_add, sub_add_sub_comm]
        map_smul' := fun c w => by
          rw [RingHom.id_apply]
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simp only [zero_smul]
            have h0p : (∏ i : Fin d, φ (Function.update x₀.1 i₀ 0 i)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [Function.update_self, map_zero])
            have h0v : ∀ i ∈ Finset.univ.filter (fun i : Fin d => i.val < m),
                v i (Function.update x₀.1 i₀ 0) = 0 := fun i hi => by
              have hne : i ≠ i₀ := Fin.ne_of_lt (Fin.lt_def.mpr (Finset.mem_filter.mp hi).2)
              have hadd := hv_add i i₀ x₀.1 0 0 hne
              rw [zero_add] at hadd
              have hsub : v i (Function.update x₀.1 i₀ 0) - v i (Function.update x₀.1 i₀ 0) =
                  v i (Function.update x₀.1 i₀ 0) := by
                nth_rw 1 [hadd]; ring
              simpa using hsub.symm
            dsimp only [prefDiff]
            rw [h0p, Finset.sum_eq_zero h0v, sub_zero]
          · simp }
    have hrew : (Finset.univ.filter (fun w : Fin k → ZMod 2 =>
          prefDiff (m + 1) (Function.update x₀.1 i₀ w) = 0)) =
        Finset.univ.filter (fun w : Fin k → ZMod 2 => hLin w = v i₀ x₀.1) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsplit_fun, hv_indep, hLin,
        LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
    rw [hrew]
    have hfact := bhhkk18_fact_3_13 hLin (v i₀ x₀.1)
    have hpos : (0 : ℚ) < (Fintype.card (Fin k → ZMod 2) : ℚ) := by positivity
    have hle := (div_le_div_iff_of_pos_right hpos).mp hfact
    exact_mod_cast hle
  have hchain : ∀ m ≤ d,
      (Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => prefDiff m x = 0)).card ≤
        (Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => prefDiff 0 x = 0)).card := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ n ih => exact (hstep n hm).trans (ih (Nat.le_of_lt hm))
  have hzero_eq : Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => prefDiff 0 x = 0) =
      Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => (∏ i : Fin d, φ (x i)) = 0) := by
    ext x; simp [prefDiff]
  have hdiff_eq : Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => diff x = 0) =
      Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => prefDiff d x = 0) := by
    ext x; simp [diff, prefDiff]
  have hcard_le : ((Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 => diff x = 0)).card : ℚ) /
        ((2 : ℚ) ^ (d * k)) ≤
      ((Finset.univ.filter (fun x : Fin d → Fin k → ZMod 2 =>
        (∏ i : Fin d, φ (x i)) = 0)).card : ℚ) / ((2 : ℚ) ^ (d * k)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_cast
    rw [hdiff_eq, ← hzero_eq]
    exact hchain d le_rfl
  exact hcorr_le.trans (hcard_le.trans (prob_gf2_prod_eq_zero hk))

end Section34Correlation

/-! ## Section 2: Small Bias Implies Large Tensor Rank (`§4.1`, `Thm 4.1`, `Lems 4.2–4.3`, `Cors 4.4–4.5`) -/

section Section41SmallBiasRank

/-- A rank-1 `d`-linear form over `ZMod 2` on `MArg (ZMod 2) dims`, encoded by its `d` dual
coordinate vectors `coeff m : Fin (dims m) → ZMod 2`. -/
structure RankOneForm {d : Nat} (dims : Fin d → Nat) where
  -- Coordinate linear-form vector in mode `m`.
  coeff : ∀ m : Fin d, Fin (dims m) → ZMod 2

instance {d : Nat} (dims : Fin d → Nat) : Fintype (RankOneForm dims) :=
  Fintype.ofEquiv (∀ m : Fin d, Fin (dims m) → ZMod 2)
    { toFun := fun c => ⟨c⟩
      invFun := fun M => M.coeff
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem card_rankOneForm {d : Nat} (dims : Fin d → Nat) :
    Fintype.card (RankOneForm dims) = 2 ^ (∑ m : Fin d, dims m) := by
  have heq : Fintype.card (RankOneForm dims) =
      Fintype.card (∀ m : Fin d, Fin (dims m) → ZMod 2) :=
    Fintype.card_congr
      { toFun := fun M => M.coeff
        invFun := fun c => ⟨c⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, Fintype.card_pi]
  simp [ZMod.card, Finset.prod_pow_eq_pow_sum]

/-- Evaluate a rank-1 `d`-linear form `M` at `x : MArg (ZMod 2) dims`. -/
def evalRankOneForm {d : Nat} {dims : Fin d → Nat} (M : RankOneForm dims)
    (x : MArg (ZMod 2) dims) : ZMod 2 :=
  ∏ m : Fin d, ∑ j : Fin (dims m), M.coeff m j * x m j

/-- Sum of `t` rank-1 `d`-linear forms at `x : MArg (ZMod 2) dims`. -/
def evalSumRankOne {d t : Nat} {dims : Fin d → Nat} (M : Fin t → RankOneForm dims)
    (x : MArg (ZMod 2) dims) : ZMod 2 :=
  ∑ i : Fin t, evalRankOneForm (M i) x

private def headVec {d' : Nat} {dims : Fin (d' + 2) → Nat} (M : RankOneForm dims) :
    Fin (dims 0) → ZMod 2 :=
  M.coeff 0

private def tailForm {d' : Nat} {dims : Fin (d' + 2) → Nat} (M : RankOneForm dims) :
    RankOneForm (fun m : Fin (d' + 1) => dims m.succ) :=
  ⟨fun m => M.coeff m.succ⟩

private theorem evalRankOneForm_cons {d' : Nat} {dims : Fin (d' + 2) → Nat} (M : RankOneForm dims)
    (x₀ : Fin (dims 0) → ZMod 2) (x' : MArg (ZMod 2) (fun m : Fin (d' + 1) => dims m.succ)) :
    evalRankOneForm M (fun m => Fin.cases x₀ x' m) =
      (∑ j : Fin (dims 0), headVec M j * x₀ j) * evalRankOneForm (tailForm M) x' := by
  dsimp only [evalRankOneForm, headVec, tailForm]
  rw [Fin.prod_univ_succ]
  rfl

private theorem card_mArg_eq {d : Nat} (dims : Fin d → Nat) :
    Fintype.card (MArg (ZMod 2) dims) = 2 ^ (∑ m : Fin d, dims m) := by
  rw [Fintype.card_pi]
  simp [ZMod.card, Finset.prod_pow_eq_pow_sum]

private theorem common_zero_prob_finset {d' : Nat} :
    ∀ (dims : Fin (d' + 1) → Nat) {ι : Type*} (S : Finset ι) (M : ι → RankOneForm dims),
      (1 - (1 / 2 : ℚ) ^ (d' + 1)) ^ S.card ≤
        ((Finset.univ.filter (fun x : MArg (ZMod 2) dims =>
            ∀ i ∈ S, evalRankOneForm (M i) x = 0)).card : ℚ) /
          (Fintype.card (MArg (ZMod 2) dims) : ℚ) := by
  classical
  induction d' with
  | zero =>
      intro dims ι S M
      let dims₀ : Nat := dims 0
      let L : (Fin dims₀ → ZMod 2) →ₗ[ZMod 2] (S → ZMod 2) :=
        { toFun := fun v i => ∑ j : Fin dims₀, (M i.1).coeff 0 j * v j
          map_add' := fun v₁ v₂ => by
            ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring }
      have hdim_range : Module.finrank (ZMod 2) (LinearMap.range L) ≤ S.card := by
        have h1 : Module.finrank (ZMod 2) (LinearMap.range L) ≤
            Module.finrank (ZMod 2) (S → ZMod 2) :=
          Submodule.finrank_le (LinearMap.range L)
        simpa [Module.finrank_fin_fun, Fintype.card_coe] using h1
      have hnull := LinearMap.finrank_range_add_finrank_ker L
      have hdom : Module.finrank (ZMod 2) (Fin dims₀ → ZMod 2) = dims₀ :=
        Module.finrank_fin_fun (ZMod 2)
      have hker_le : dims₀ ≤ Module.finrank (ZMod 2) (LinearMap.ker L) + S.card := by omega
      have hcard_ker : Fintype.card (LinearMap.ker L) =
          2 ^ Module.finrank (ZMod 2) (LinearMap.ker L) := by
        have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L)
        rwa [ZMod.card] at hc
      have hbij : (Finset.univ.filter (fun x : MArg (ZMod 2) dims =>
            ∀ i ∈ S, evalRankOneForm (M i) x = 0)).card =
          Fintype.card (LinearMap.ker L) := by
        refine Finset.card_bij
          (fun x hx => ⟨x 0, LinearMap.mem_ker.mpr (funext fun i => by
            simpa [L, evalRankOneForm] using (Finset.mem_filter.mp hx).2 i.1 i.2)⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ _ x₂ _ h => funext fun m => by
            have hm : m = 0 := Fin.eq_zero m
            subst hm; exact congrArg Subtype.val h)
          (fun k _ => ⟨fun m => (Fin.eq_zero m).symm ▸ k.1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
              have hki := congrFun (LinearMap.mem_ker.mp k.2) ⟨i, hi⟩
              dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk] at hki
              dsimp only [evalRankOneForm]
              rw [Fin.prod_univ_one]
              exact hki⟩,
            Subtype.ext (by simp)⟩)
      have hcard_dom : Fintype.card (MArg (ZMod 2) dims) = 2 ^ dims₀ := by
        rw [card_mArg_eq, Fin.sum_univ_one]
      rw [hbij, hcard_ker, hcard_dom]
      have hpow_le : (2 : ℚ) ^ dims₀ ≤
          (2 : ℚ) ^ Module.finrank (ZMod 2) (LinearMap.ker L) * (2 : ℚ) ^ S.card := by
        have h2 : 2 ^ dims₀ ≤ 2 ^ (Module.finrank (ZMod 2) (LinearMap.ker L) + S.card) :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 2) hker_le
        rw [pow_add] at h2
        exact_mod_cast h2
      have h12 : (1 - (1 / 2 : ℚ) ^ (0 + 1)) ^ S.card = 1 / ((2 : ℚ) ^ S.card) := by
        rw [pow_one, show (1 - (1 / 2 : ℚ)) = 1 / 2 by norm_num, one_div, inv_pow, one_div]
      rw [h12, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      push_cast
      exact hpow_le
  | succ m ih =>
      intro dims ι S M
      let dims' : Fin (m + 1) → Nat := fun j => dims j.succ
      let splitArg : MArg (ZMod 2) dims ≃ (Fin (dims 0) → ZMod 2) × MArg (ZMod 2) dims' :=
        { toFun := fun x => (x 0, fun j => x j.succ)
          invFun := fun p j => Fin.cases p.1 p.2 j
          left_inv := fun x => by
            ext j; induction j using Fin.cases with | zero => rfl | succ _ => rfl
          right_inv := fun ⟨p₁, p₂⟩ => by ext <;> rfl }
      have hcard_dom : (Fintype.card (MArg (ZMod 2) dims) : ℚ) =
          (2 : ℚ) ^ dims 0 * (Fintype.card (MArg (ZMod 2) dims') : ℚ) := by
        rw [card_mArg_eq, card_mArg_eq, Fin.sum_univ_succ, pow_add]
        push_cast; rfl
      have hind_eq : ((Finset.univ.filter (fun x : MArg (ZMod 2) dims =>
            ∀ i ∈ S, evalRankOneForm (M i) x = 0)).card : ℚ) * ((2 : ℚ) ^ S.card) =
          ∑ T ∈ S.powerset, ∑ x : MArg (ZMod 2) dims,
            (z2Sign (∑ i ∈ T, evalRankOneForm (M i) x) : ℚ) := by
        have hprod_id : ∀ x : MArg (ZMod 2) dims,
            (if ∀ i ∈ S, evalRankOneForm (M i) x = 0 then (2 : ℚ) ^ S.card else 0) =
              ∑ T ∈ S.powerset, (z2Sign (∑ i ∈ T, evalRankOneForm (M i) x) : ℚ) := by
          intro x
          have hleft : (∑ T ∈ S.powerset, (z2Sign (∑ i ∈ T, evalRankOneForm (M i) x) : ℚ)) =
              ∏ i ∈ S, (1 + (z2Sign (evalRankOneForm (M i) x) : ℚ)) := by
            have h := Finset.prod_one_add (f := fun i => (z2Sign (evalRankOneForm (M i) x) : ℚ)) (s := S)
            refine (Finset.sum_congr rfl fun T _ => ?_).trans h.symm
            rw [z2Sign_sum]; push_cast; rfl
          rw [hleft]
          split_ifs with hall
          · have hterm : ∀ i ∈ S, (1 + (z2Sign (evalRankOneForm (M i) x) : ℚ)) = 2 := by
              intro i hi; rw [hall i hi, z2Sign_zero]; norm_num
            rw [Finset.prod_congr rfl hterm, Finset.prod_const]
          · push Not at hall
            obtain ⟨i₀, hi₀S, hi₀nz⟩ := hall
            have hi₀1 : evalRankOneForm (M i₀) x = 1 := by
              rcases zmod2_eq_zero_or_one (evalRankOneForm (M i₀) x) with h0 | h1
              · exact absurd h0 hi₀nz
              · exact h1
            have hterm0 : 1 + (z2Sign (evalRankOneForm (M i₀) x) : ℚ) = 0 := by
              rw [hi₀1, z2Sign_one]; norm_num
            exact (Finset.prod_eq_zero
              (f := fun i => 1 + (z2Sign (evalRankOneForm (M i) x) : ℚ)) hi₀S hterm0).symm
        calc ((Finset.univ.filter (fun x : MArg (ZMod 2) dims =>
                ∀ i ∈ S, evalRankOneForm (M i) x = 0)).card : ℚ) * ((2 : ℚ) ^ S.card)
            = ∑ x : MArg (ZMod 2) dims,
                (if ∀ i ∈ S, evalRankOneForm (M i) x = 0 then (2 : ℚ) ^ S.card else 0) := by
                  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                    nsmul_eq_mul]
          _ = ∑ x : MArg (ZMod 2) dims,
                ∑ T ∈ S.powerset, (z2Sign (∑ i ∈ T, evalRankOneForm (M i) x) : ℚ) :=
                  Finset.sum_congr rfl fun x _ => hprod_id x
          _ = ∑ T ∈ S.powerset, ∑ x : MArg (ZMod 2) dims,
                (z2Sign (∑ i ∈ T, evalRankOneForm (M i) x) : ℚ) := Finset.sum_comm
      have hterm_ge : ∀ T ∈ S.powerset,
          (2 : ℚ) ^ dims 0 * ((Finset.univ.filter (fun x' : MArg (ZMod 2) dims' =>
              ∀ i ∈ T, evalRankOneForm (tailForm (M i)) x' = 0)).card : ℚ) ≤
            ∑ x : MArg (ZMod 2) dims, (z2Sign (∑ i ∈ T, evalRankOneForm (M i) x) : ℚ) := by
        intro T _
        rw [← Equiv.sum_comp splitArg.symm, Fintype.sum_prod_type, Finset.sum_comm]
        have hx'_ge : ∀ x' : MArg (ZMod 2) dims',
            (if ∀ i ∈ T, evalRankOneForm (tailForm (M i)) x' = 0 then (2 : ℚ) ^ dims 0 else 0) ≤
              ∑ x₀ : Fin (dims 0) → ZMod 2,
                (z2Sign (∑ i ∈ T, evalRankOneForm (M i) (Fin.cases x₀ x')) : ℚ) := by
          intro x'
          let Lx' : (Fin (dims 0) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
            { toFun := fun x₀ => ∑ i ∈ T, evalRankOneForm (M i) (Fin.cases x₀ x')
              map_add' := fun u₁ u₂ => by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [evalRankOneForm_cons, Pi.add_apply, mul_add, Finset.sum_add_distrib,
                  add_mul]
              map_smul' := fun c u => by
                rw [RingHom.id_apply, Finset.smul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [evalRankOneForm_cons, Pi.smul_apply, smul_eq_mul]
                calc (∑ j, headVec (M i) j * (c * u j)) * evalRankOneForm (tailForm (M i)) x'
                    = (c * ∑ j, headVec (M i) j * u j) * evalRankOneForm (tailForm (M i)) x' := by
                        rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
                  _ = c * ((∑ j, headVec (M i) j * u j) *
                        evalRankOneForm (tailForm (M i)) x') := by ring }
          change (if ∀ i ∈ T, evalRankOneForm (tailForm (M i)) x' = 0 then
              (2 : ℚ) ^ dims 0 else 0) ≤ ∑ x₀ : Fin (dims 0) → ZMod 2, (z2Sign (Lx' x₀) : ℚ)
          split_ifs with hzero
          · have hL0 : ∀ x₀, Lx' x₀ = 0 := fun x₀ =>
              Finset.sum_eq_zero fun i hi => by rw [evalRankOneForm_cons, hzero i hi, mul_zero]
            rw [Finset.sum_congr rfl fun x₀ _ => by rw [hL0 x₀, z2Sign_zero]]
            simp [ZMod.card]
          · exact_mod_cast sum_z2Sign_linearForm_nonneg Lx'
        calc (2 : ℚ) ^ dims 0 * ((Finset.univ.filter (fun x' : MArg (ZMod 2) dims' =>
                ∀ i ∈ T, evalRankOneForm (tailForm (M i)) x' = 0)).card : ℚ)
            = ∑ x' : MArg (ZMod 2) dims',
                (if ∀ i ∈ T, evalRankOneForm (tailForm (M i)) x' = 0 then (2 : ℚ) ^ dims 0 else 0) := by
                  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                    nsmul_eq_mul, mul_comm]
          _ ≤ ∑ x' : MArg (ZMod 2) dims', ∑ x₀ : Fin (dims 0) → ZMod 2,
                (z2Sign (∑ i ∈ T, evalRankOneForm (M i) (Fin.cases x₀ x')) : ℚ) :=
                  Finset.sum_le_sum fun x' _ => hx'_ge x'
      have hcomb : (Fintype.card (MArg (ZMod 2) dims) : ℚ) *
            ((1 - (1 / 2 : ℚ) ^ (m + 1 + 1)) ^ S.card) ≤
          ((Finset.univ.filter (fun x : MArg (ZMod 2) dims =>
              ∀ i ∈ S, evalRankOneForm (M i) x = 0)).card : ℚ) := by
        let q : ℚ := 1 - (1 / 2 : ℚ) ^ (m + 1)
        have hstep_sum :
            ((Fintype.card (MArg (ZMod 2) dims) : ℚ) * (1 + q) ^ S.card) ≤
              ((Finset.univ.filter (fun x : MArg (ZMod 2) dims =>
                  ∀ i ∈ S, evalRankOneForm (M i) x = 0)).card : ℚ) * ((2 : ℚ) ^ S.card) := by
          calc (Fintype.card (MArg (ZMod 2) dims) : ℚ) * (1 + q) ^ S.card
              = (Fintype.card (MArg (ZMod 2) dims) : ℚ) *
                  ∑ T ∈ S.powerset, q ^ T.card := by
                    congr 1
                    have h := Finset.prod_one_add (f := fun _ : ι => q) (s := S)
                    simp_rw [Finset.prod_const] at h
                    exact h
            _ = ∑ T ∈ S.powerset, (2 : ℚ) ^ dims 0 *
                  ((Fintype.card (MArg (ZMod 2) dims') : ℚ) * q ^ T.card) := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun T _ => ?_
                    rw [hcard_dom]; ring
            _ ≤ ∑ T ∈ S.powerset, (2 : ℚ) ^ dims 0 *
                  ((Finset.univ.filter (fun x' : MArg (ZMod 2) dims' =>
                    ∀ i ∈ T, evalRankOneForm (tailForm (M i)) x' = 0)).card : ℚ) := by
                    refine Finset.sum_le_sum fun T _ =>
                      mul_le_mul_of_nonneg_left ?_ (by positivity)
                    have hih := (le_div_iff₀ (by positivity)).mp (ih dims' T (fun i => tailForm (M i)))
                    dsimp only [q]; linarith
            _ ≤ ∑ T ∈ S.powerset, ∑ x : MArg (ZMod 2) dims,
                  (z2Sign (∑ i ∈ T, evalRankOneForm (M i) x) : ℚ) := Finset.sum_le_sum hterm_ge
            _ = _ := hind_eq.symm
        have hq_id : (1 + q) / 2 = 1 - (1 / 2 : ℚ) ^ (m + 1 + 1) := by
          dsimp only [q]; rw [pow_succ]; ring
        have hdiv := div_le_div_of_nonneg_right hstep_sum (by positivity : (0 : ℚ) ≤ 2 ^ S.card)
        calc (Fintype.card (MArg (ZMod 2) dims) : ℚ) * (1 - (1 / 2 : ℚ) ^ (m + 1 + 1)) ^ S.card
            = (Fintype.card (MArg (ZMod 2) dims) : ℚ) * ((1 + q) ^ S.card / 2 ^ S.card) := by
                rw [← div_pow, hq_id]
          _ = ((Fintype.card (MArg (ZMod 2) dims) : ℚ) * (1 + q) ^ S.card) / 2 ^ S.card := by ring
          _ ≤ ((Finset.univ.filter _).card : ℚ) * (2 : ℚ) ^ S.card / (2 : ℚ) ^ S.card := hdiv
          _ = _ := by field_simp
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- **BHHKK18 Lemma 4.2:**
For `1 ≤ d` and any `t` rank-1 `d`-linear forms `M₁, ..., M_t` over `ZMod 2`,
`Pr[∀ i, M_i(x₁, ..., x_d) = 0] ≥ (1 - 2^{-d})^t`. -/
theorem bhhkk18_lemma_4_2 {d t : Nat} (hd : 1 ≤ d) {dims : Fin d → Nat}
    (M : Fin t → RankOneForm dims) :
    (1 - (1 / 2 : ℚ) ^ d) ^ t ≤
      ((Finset.univ.filter (fun x : MArg (ZMod 2) dims =>
          ∀ i : Fin t, evalRankOneForm (M i) x = 0)).card : ℚ) /
        (Fintype.card (MArg (ZMod 2) dims) : ℚ) := by
  classical
  cases d with
  | zero => omega
  | succ d' =>
      have h := common_zero_prob_finset dims (Finset.univ : Finset (Fin t)) M
      simpa using h

/-- **BHHKK18 Theorem 4.1 (Small Bias Implies Large Tensor Rank):**
For `1 ≤ d` and any `d`-linear form `P(x) = ∑ i : Fin t, M_i(x)` of rank at most `t` over `𝔽₂`,
`fnBiasQ (evalSumRankOne M) ≥ (1 - 2^{1 - d})^t`. -/
theorem bhhkk18_theorem_4_1 {d t : Nat} (hd : 1 ≤ d) {dims : Fin d → Nat}
    (M : Fin t → RankOneForm dims) :
    (1 - (1 / 2 : ℚ) ^ (d - 1)) ^ t ≤ fnBiasQ (evalSumRankOne M) := by
  classical
  rcases Nat.eq_or_lt_of_le hd with rfl | hd2
  · simp only [Nat.sub_self, pow_zero, sub_self]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [pow_zero]
      have hz : evalSumRankOne M = fun _ => 0 := by funext x; simp [evalSumRankOne]
      dsimp only [fnBiasQ]
      rw [hz]
      simp only [z2Sign_zero, Int.cast_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
      exact (div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).ge
    · have h0pow : (0 : ℚ) ^ t = 0 := zero_pow ht0
      rw [h0pow]
      let L : MArg (ZMod 2) dims →ₗ[ZMod 2] ZMod 2 :=
        { toFun := evalSumRankOne M
          map_add' := fun u₁ u₂ => by
            dsimp only [evalSumRankOne, evalRankOneForm]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one]
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            dsimp only [evalSumRankOne, evalRankOneForm]
            rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Fin.prod_univ_one, Fin.prod_univ_one, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring }
      have hnn : (0 : ℚ) ≤ ∑ x : MArg (ZMod 2) dims, (z2Sign (L x) : ℚ) := by
        exact_mod_cast sum_z2Sign_linearForm_nonneg L
      exact div_nonneg hnn (Nat.cast_nonneg _)
  · obtain ⟨d', hd_eq⟩ := Nat.exists_eq_add_of_le hd2
    have hdv : d = d' + 2 := by omega
    subst hdv
    rw [show d' + 2 - 1 = d' + 1 by omega]
    let dims' : Fin (d' + 1) → Nat := fun j => dims j.succ
    let splitArg : MArg (ZMod 2) dims ≃ (Fin (dims 0) → ZMod 2) × MArg (ZMod 2) dims' :=
      { toFun := fun x => (x 0, fun j => x j.succ)
        invFun := fun p j => Fin.cases p.1 p.2 j
        left_inv := fun x => by
          ext j; induction j using Fin.cases with | zero => rfl | succ _ => rfl
        right_inv := fun ⟨p₁, p₂⟩ => by ext <;> rfl }
    have hcard_dom : (Fintype.card (MArg (ZMod 2) dims) : ℚ) =
        (2 : ℚ) ^ dims 0 * (Fintype.card (MArg (ZMod 2) dims') : ℚ) := by
      rw [card_mArg_eq, card_mArg_eq, Fin.sum_univ_succ, pow_add]; push_cast; rfl
    have h42 := bhhkk18_lemma_4_2 (d := d' + 1) (t := t) (by omega) (fun i => tailForm (M i))
    have hsum_ge :
        (2 : ℚ) ^ dims 0 * ((Finset.univ.filter (fun x' : MArg (ZMod 2) dims' =>
            ∀ i : Fin t, evalRankOneForm (tailForm (M i)) x' = 0)).card : ℚ) ≤
          ∑ x : MArg (ZMod 2) dims, (z2Sign (evalSumRankOne M x) : ℚ) := by
      rw [← Equiv.sum_comp splitArg.symm, Fintype.sum_prod_type, Finset.sum_comm]
      have hx'_ge : ∀ x' : MArg (ZMod 2) dims',
          (if ∀ i : Fin t, evalRankOneForm (tailForm (M i)) x' = 0 then (2 : ℚ) ^ dims 0 else 0) ≤
            ∑ x₀ : Fin (dims 0) → ZMod 2,
              (z2Sign (evalSumRankOne M (Fin.cases x₀ x')) : ℚ) := by
        intro x'
        let Lx' : (Fin (dims 0) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun x₀ => evalSumRankOne M (Fin.cases x₀ x')
            map_add' := fun u₁ u₂ => by
              dsimp only [evalSumRankOne]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [evalRankOneForm_cons, Pi.add_apply, mul_add, Finset.sum_add_distrib,
                add_mul]
            map_smul' := fun c u => by
              rw [RingHom.id_apply]; dsimp only [evalSumRankOne]; rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [evalRankOneForm_cons, Pi.smul_apply, smul_eq_mul]
              calc (∑ j, headVec (M i) j * (c * u j)) * evalRankOneForm (tailForm (M i)) x'
                  = (c * ∑ j, headVec (M i) j * u j) * evalRankOneForm (tailForm (M i)) x' := by
                      rw [Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
                _ = c * ((∑ j, headVec (M i) j * u j) *
                      evalRankOneForm (tailForm (M i)) x') := by ring }
        split_ifs with hzero
        · have hL0 : ∀ x₀, evalSumRankOne M (Fin.cases x₀ x') = 0 := fun x₀ =>
            Finset.sum_eq_zero fun i _ => by rw [evalRankOneForm_cons, hzero i, mul_zero]
          rw [Finset.sum_congr rfl fun x₀ _ => by rw [hL0 x₀, z2Sign_zero]]
          simp [ZMod.card]
        · exact_mod_cast sum_z2Sign_linearForm_nonneg Lx'
      calc (2 : ℚ) ^ dims 0 * ((Finset.univ.filter (fun x' : MArg (ZMod 2) dims' =>
              ∀ i : Fin t, evalRankOneForm (tailForm (M i)) x' = 0)).card : ℚ)
          = ∑ x' : MArg (ZMod 2) dims',
              (if ∀ i : Fin t, evalRankOneForm (tailForm (M i)) x' = 0 then
                (2 : ℚ) ^ dims 0 else 0) := by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                  nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x' : MArg (ZMod 2) dims', ∑ x₀ : Fin (dims 0) → ZMod 2,
              (z2Sign (evalSumRankOne M (Fin.cases x₀ x')) : ℚ) :=
                Finset.sum_le_sum fun x' _ => hx'_ge x'
    calc (1 - (1 / 2 : ℚ) ^ (d' + 1)) ^ t
        ≤ ((Finset.univ.filter (fun x' : MArg (ZMod 2) dims' =>
              ∀ i : Fin t, evalRankOneForm (tailForm (M i)) x' = 0)).card : ℚ) /
            (Fintype.card (MArg (ZMod 2) dims') : ℚ) := h42
      _ = ((2 : ℚ) ^ dims 0 * ((Finset.univ.filter (fun x' : MArg (ZMod 2) dims' =>
              ∀ i : Fin t, evalRankOneForm (tailForm (M i)) x' = 0)).card : ℚ)) /
            (Fintype.card (MArg (ZMod 2) dims) : ℚ) := by
            rw [hcard_dom]; field_simp
      _ ≤ fnBiasQ (evalSumRankOne M) :=
            div_le_div_of_nonneg_right hsum_ge (by positivity)

/-- Bridge from `EGOWSubadditiveRankMeasureCore.HasTensorRankAtMost` (`TensorSpace (ZMod 2) d n`)
to `bhhkk18_theorem_4_1`: every `d`-tensor of tensor rank at most `t` has `biasQ ≥ (1 - 2^{1-d})^t`. -/
theorem bhhkk18_theorem_4_1_tensorSpace {d' n t : Nat}
    (T : TensorSpace (ZMod 2) (d' + 1) n) (hr : HasTensorRankAtMost T t) :
    (1 - (1 / 2 : ℚ) ^ d') ^ t ≤
      biasQ (dims := fun _ : Fin (d' + 1) => n) (fun idx : (Fin (d' + 1) → Fin n) => T idx) := by
  obtain ⟨u, hsum⟩ := hr
  let M : Fin t → RankOneForm (fun _ : Fin (d' + 1) => n) := fun i => ⟨fun m => u i m⟩
  have heval : evalMTensor (dims := fun _ : Fin (d' + 1) => n)
      (fun idx : (Fin (d' + 1) → Fin n) => T idx) = evalSumRankOne M := by
    funext x
    dsimp only [evalMTensor, evalSumRankOne, evalRankOneForm, M]
    have hT : ∀ idx : Fin (d' + 1) → Fin n,
        T idx = ∑ i : Fin t, ∏ m : Fin (d' + 1), u i m (idx m) := fun idx => by
      have hi := congrFun hsum idx
      simpa [rankOneTensor, Finset.sum_apply] using hi
    simp_rw [hT]
    have hdist : ∀ idx : (Fin (d' + 1) → Fin n),
        (∑ i : Fin t, ∏ m : Fin (d' + 1), u i m (idx m)) * ∏ m : Fin (d' + 1), x m (idx m) =
          ∑ i : Fin t, ∏ m : Fin (d' + 1), u i m (idx m) * x m (idx m) := fun idx => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.prod_mul_distrib).symm
    rw [Finset.sum_congr rfl fun idx _ => hdist idx, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Fintype.prod_sum fun m j => u i m j * x m j).symm
  rw [← fnBiasQ_evalMTensor_eq_biasQ, heval]
  simpa using bhhkk18_theorem_4_1 (d := d' + 1) (by omega) M

/-- **BHHKK18 Lemma 4.3:**
For `1 ≤ d`, `1 ≤ k`, and a uniformly random rank-`t` `d`-linear form over `(𝔽₂^k)^d`,
`𝔼_M [bias(p_M)] ≤ d · 2^{-k} + (1 - 2 / 2^d)^t`. -/
theorem bhhkk18_lemma_4_3 (d k t : Nat) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (∑ M : Fin t → RankOneForm (fun _ : Fin d => k), fnBiasQ (evalSumRankOne M)) /
        (Fintype.card (Fin t → RankOneForm (fun _ : Fin d => k)) : ℚ) ≤
      (d : ℚ) / ((2 : ℚ) ^ k) + (1 - (2 : ℚ) / ((2 : ℚ) ^ d)) ^ t := by
  classical
  let dims : Fin d → Nat := fun _ => k
  have hsingle_allzero : ∀ (x : MArg (ZMod 2) dims), (∃ j : Fin d, x j = 0) →
      (∑ M : RankOneForm dims, (z2Sign (evalRankOneForm M x) : ℚ)) =
        (Fintype.card (RankOneForm dims) : ℚ) := by
    intro x ⟨j, hj⟩
    have h0 : ∀ M : RankOneForm dims, evalRankOneForm M x = 0 := fun M =>
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    simp [h0, z2Sign_zero]
  have hdot_half : ∀ (v : Fin k → ZMod 2), v ≠ 0 →
      (Finset.univ.filter (fun u : Fin k → ZMod 2 => ∑ r : Fin k, u r * v r = 1)).card =
        2 ^ (k - 1) := by
    intro v hv
    have hex : ∃ r₀ : Fin k, v r₀ = 1 := by
      by_contra hne
      push Not at hne
      apply hv; ext r
      rcases zmod2_eq_zero_or_one (v r) with h0 | h1
      · exact h0
      · exact absurd h1 (hne r)
    obtain ⟨r₀, hr₀⟩ := hex
    let e₀ : Fin k → ZMod 2 := fun r => if r = r₀ then 1 else 0
    have hedot : ∑ r : Fin k, e₀ r * v r = 1 := by
      rw [Finset.sum_eq_single r₀]
      · simp [e₀, hr₀]
      · intro r _ hne; simp [e₀, hne]
      · intro h; exact absurd (Finset.mem_univ r₀) h
    have hbij : Finset.univ.filter (fun u : Fin k → ZMod 2 => ∑ r : Fin k, u r * v r = 1) =
        (Finset.univ.filter (fun u : Fin k → ZMod 2 => ∑ r : Fin k, u r * v r = 0)).image
          (fun u => u + e₀) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hu
        refine ⟨u - e₀, ?_, sub_add_cancel u e₀⟩
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hu, hedot, sub_self]
      · rintro ⟨w, hw, rfl⟩
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hw, hedot, zero_add]
    have hcard_eq : (Finset.univ.filter (fun u : Fin k → ZMod 2 =>
          ∑ r : Fin k, u r * v r = 1)).card =
        (Finset.univ.filter (fun u : Fin k → ZMod 2 => ∑ r : Fin k, u r * v r = 0)).card := by
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
    have hsum_tot : (Finset.univ.filter (fun u : Fin k → ZMod 2 =>
          ∑ r : Fin k, u r * v r = 0)).card +
        (Finset.univ.filter (fun u : Fin k → ZMod 2 => ∑ r : Fin k, u r * v r = 1)).card =
        2 ^ k := by
      have hc : (Finset.univ.filter (fun u : Fin k → ZMod 2 => ∑ r, u r * v r = 1)) =
          Finset.univ.filter (fun u : Fin k → ZMod 2 => ¬∑ r, u r * v r = 0) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_eq_zero_or_one (∑ r : Fin k, u r * v r) with h | h <;> simp [h]
      rw [hc, Finset.card_filter_add_card_filter_not]
      simp [Finset.card_univ, ZMod.card]
    have hexp : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with | zero => omega | succ m => simp [pow_succ']
    omega
  have hsingle_nonzero : ∀ (x : MArg (ZMod 2) dims), (∀ j : Fin d, x j ≠ 0) →
      (∑ M : RankOneForm dims, (z2Sign (evalRankOneForm M x) : ℚ)) =
        (Fintype.card (RankOneForm dims) : ℚ) * (1 - (2 : ℚ) / ((2 : ℚ) ^ d)) := by
    intro x hx
    let S₁ : Finset (RankOneForm dims) :=
      Finset.univ.filter (fun M : RankOneForm dims => evalRankOneForm M x = 1)
    let S₀ : Finset (RankOneForm dims) :=
      Finset.univ.filter (fun M : RankOneForm dims => evalRankOneForm M x = 0)
    have hS1_eq : S₁.card = 2 ^ (d * (k - 1)) := by
      have hfil : S₁.card = (Finset.univ.filter (fun c : ∀ _ : Fin d, Fin k → ZMod 2 =>
          ∀ j : Fin d, ∑ r : Fin k, c j r * x j r = 1)).card := by
        refine Finset.card_bij (fun M _ => M.coeff)
          (fun M hM => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => by
            have h1 := (Finset.mem_filter.mp hM).2
            dsimp only [evalRankOneForm] at h1
            rcases zmod2_eq_zero_or_one (∑ r : Fin k, M.coeff j r * x j r) with hj0 | hj1
            · exfalso
              have hp0 : (∏ m : Fin d, ∑ r : Fin k, M.coeff m r * x m r) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ j) hj0
              rw [h1] at hp0; exact one_ne_zero hp0
            · exact hj1⟩)
          (fun a _ b _ h => by cases a; cases b; cases h; rfl)
          (fun c hc => ⟨⟨c⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only [evalRankOneForm]
            exact Finset.prod_eq_one fun j _ => (Finset.mem_filter.mp hc).2 j⟩, rfl⟩)
      have hpi : (Finset.univ.filter (fun c : ∀ _ : Fin d, Fin k → ZMod 2 =>
          ∀ j : Fin d, ∑ r : Fin k, c j r * x j r = 1)).card =
          ∏ j : Fin d, (Finset.univ.filter (fun u : Fin k → ZMod 2 =>
            ∑ r : Fin k, u r * x j r = 1)).card := by
        let P := Finset.univ.filter (fun c : ∀ _ : Fin d, Fin k → ZMod 2 =>
          ∀ j : Fin d, ∑ r : Fin k, c j r * x j r = 1)
        change P.card = _
        rw [← Fintype.card_coe P]
        let e : P ≃ ∀ j : Fin d, { u : Fin k → ZMod 2 // ∑ r : Fin k, u r * x j r = 1 } :=
          { toFun := fun c j => ⟨c.1 j, (Finset.mem_filter.mp c.2).2 j⟩
            invFun := fun f => ⟨fun j => (f j).1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (f j).2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_pi]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun u => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
            invFun := fun u => ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hfil, hpi]
      rw [Finset.prod_congr rfl fun j _ => hdot_half (x j) (hx j), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (k - 1) d]
    have hsplit : (∑ M : RankOneForm dims, (z2Sign (evalRankOneForm M x) : ℚ)) =
        (Fintype.card (RankOneForm dims) : ℚ) - 2 * (S₁.card : ℚ) := by
      have hpart : (∑ M : RankOneForm dims, z2Sign (evalRankOneForm M x)) =
          (∑ M ∈ S₀, z2Sign (evalRankOneForm M x)) + (∑ M ∈ S₁, z2Sign (evalRankOneForm M x)) := by
        have hc : S₁ = Finset.univ.filter (fun M : RankOneForm dims => ¬evalRankOneForm M x = 0) := by
          ext M; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases zmod2_eq_zero_or_one (evalRankOneForm M x) with h | h <;> simp [h]
        rw [hc]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun M : RankOneForm dims => evalRankOneForm M x = 0)
          (fun M => z2Sign (evalRankOneForm M x))).symm
      have hs0 : (∑ M ∈ S₀, z2Sign (evalRankOneForm M x)) = (S₀.card : ℤ) := by
        rw [Finset.sum_congr rfl fun M hM => by rw [(Finset.mem_filter.mp hM).2, z2Sign_zero]]
        simp
      have hs1 : (∑ M ∈ S₁, z2Sign (evalRankOneForm M x)) = -(S₁.card : ℤ) := by
        rw [Finset.sum_congr rfl fun M hM => by rw [(Finset.mem_filter.mp hM).2, z2Sign_one]]
        simp
      have htot : S₀.card + S₁.card = Fintype.card (RankOneForm dims) := by
        have hc : S₁ = Finset.univ.filter (fun M : RankOneForm dims => ¬evalRankOneForm M x = 0) := by
          ext M; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases zmod2_eq_zero_or_one (evalRankOneForm M x) with h | h <;> simp [h]
        rw [hc]
        exact (Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun M : RankOneForm dims => evalRankOneForm M x = 0)).trans Finset.card_univ
      have hint : (∑ M : RankOneForm dims, z2Sign (evalRankOneForm M x)) =
          (Fintype.card (RankOneForm dims) : ℤ) - 2 * (S₁.card : ℤ) := by
        rw [hpart, hs0, hs1]; omega
      exact_mod_cast hint
    have hcardR : (Fintype.card (RankOneForm dims) : ℚ) = (2 : ℚ) ^ (d * k) := by
      rw [card_rankOneForm]; simp [dims]
    have hdk : d * k = d * (k - 1) + d := by
      cases k with | zero => omega | succ m => simp [Nat.mul_succ]
    rw [hsplit, hS1_eq, hcardR, hdk, pow_add]
    push_cast
    field_simp
  have hexp_split :
      (∑ M : Fin t → RankOneForm dims, fnBiasQ (evalSumRankOne M)) /
          (Fintype.card (Fin t → RankOneForm dims) : ℚ) =
        (∑ x : MArg (ZMod 2) dims,
            (∏ _i : Fin t, (∑ M : RankOneForm dims, (z2Sign (evalRankOneForm M x) : ℚ))) /
              ((Fintype.card (RankOneForm dims) : ℚ) ^ t)) /
          (Fintype.card (MArg (ZMod 2) dims) : ℚ) := by
    have hswap : (∑ M : Fin t → RankOneForm dims,
          ∑ x : MArg (ZMod 2) dims, (z2Sign (evalSumRankOne M x) : ℚ)) =
        ∑ x : MArg (ZMod 2) dims,
          ∏ _i : Fin t, (∑ M : RankOneForm dims, (z2Sign (evalRankOneForm M x) : ℚ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hterm : ∀ M : Fin t → RankOneForm dims,
          (z2Sign (evalSumRankOne M x) : ℚ) = ∏ i : Fin t, (z2Sign (evalRankOneForm (M i) x) : ℚ) := by
        intro M; dsimp only [evalSumRankOne]; rw [z2Sign_sum]; push_cast; rfl
      rw [Finset.sum_congr rfl fun M _ => hterm M, Fintype.prod_sum]
    have hcard_t : (Fintype.card (Fin t → RankOneForm dims) : ℚ) =
        (Fintype.card (RankOneForm dims) : ℚ) ^ t := by
      simp
    dsimp only [fnBiasQ]
    rw [← Finset.sum_div, div_div, mul_comm (Fintype.card (MArg (ZMod 2) dims) : ℚ),
      ← div_div, hswap, hcard_t, Finset.sum_div]
  rw [hexp_split]
  let E0 := Finset.univ.filter (fun x : MArg (ZMod 2) dims => ∃ j : Fin d, x j = 0)
  let E1 := Finset.univ.filter (fun x : MArg (ZMod 2) dims => ∀ j : Fin d, x j ≠ 0)
  have hpartE : (∑ x : MArg (ZMod 2) dims,
        (∏ _i : Fin t, (∑ M : RankOneForm dims, (z2Sign (evalRankOneForm M x) : ℚ))) /
          ((Fintype.card (RankOneForm dims) : ℚ) ^ t)) =
      (E0.card : ℚ) + (E1.card : ℚ) * (1 - (2 : ℚ) / ((2 : ℚ) ^ d)) ^ t := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : MArg (ZMod 2) dims =>
        ∃ j : Fin d, x j = 0)]
    have hE1_eq : Finset.univ.filter (fun x : MArg (ZMod 2) dims => ¬∃ j : Fin d, x j = 0) = E1 := by
      ext x; simp [E1]
    rw [hE1_eq]
    have hs0 : (∑ x ∈ E0, (∏ _i : Fin t,
          (∑ M : RankOneForm dims, (z2Sign (evalRankOneForm M x) : ℚ))) /
          ((Fintype.card (RankOneForm dims) : ℚ) ^ t)) = (E0.card : ℚ) := by
      have hterm : ∀ x ∈ E0, (∏ _i : Fin t,
            (∑ M : RankOneForm dims, (z2Sign (evalRankOneForm M x) : ℚ))) /
            ((Fintype.card (RankOneForm dims) : ℚ) ^ t) = 1 := fun x hx => by
        rw [Finset.prod_congr rfl fun _ _ => hsingle_allzero x (Finset.mem_filter.mp hx).2,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact div_self (by rw [show (Fintype.card (RankOneForm dims) : ℚ) = (2 : ℚ) ^ (d * k) by
          rw [card_rankOneForm]; simp [dims]]; positivity)
      rw [Finset.sum_congr rfl hterm]; simp
    have hs1 : (∑ x ∈ E1, (∏ _i : Fin t,
          (∑ M : RankOneForm dims, (z2Sign (evalRankOneForm M x) : ℚ))) /
          ((Fintype.card (RankOneForm dims) : ℚ) ^ t)) =
        (E1.card : ℚ) * (1 - (2 : ℚ) / ((2 : ℚ) ^ d)) ^ t := by
      have hterm : ∀ x ∈ E1, (∏ _i : Fin t,
            (∑ M : RankOneForm dims, (z2Sign (evalRankOneForm M x) : ℚ))) /
            ((Fintype.card (RankOneForm dims) : ℚ) ^ t) =
          (1 - (2 : ℚ) / ((2 : ℚ) ^ d)) ^ t := fun x hx => by
        rw [Finset.prod_congr rfl fun _ _ => hsingle_nonzero x (Finset.mem_filter.mp hx).2,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
          mul_div_cancel_left₀ _ (by rw [show (Fintype.card (RankOneForm dims) : ℚ) =
            (2 : ℚ) ^ (d * k) by rw [card_rankOneForm]; simp [dims]]; positivity)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hs0, hs1]
  have hE0_bnd : (E0.card : ℚ) / (Fintype.card (MArg (ZMod 2) dims) : ℚ) ≤
      (d : ℚ) / ((2 : ℚ) ^ k) := by
    have hE0_sub : E0 ⊆ (Finset.univ : Finset (Fin d)).biUnion fun j =>
        Finset.univ.filter (fun x : MArg (ZMod 2) dims => x j = 0) := by
      intro x hx; obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hj_card : ∀ j : Fin d, (Finset.univ.filter (fun x : MArg (ZMod 2) dims => x j = 0)).card *
        2 ^ k = 2 ^ (d * k) := fun j => by
      convert card_filter_coord_zero j
    have hcard_dom : Fintype.card (MArg (ZMod 2) dims) = 2 ^ (d * k) := by
      rw [card_mArg_eq]; simp [dims]
    have hle_nat : E0.card * 2 ^ k ≤ d * 2 ^ (d * k) := by
      calc E0.card * 2 ^ k
          ≤ ((Finset.univ : Finset (Fin d)).biUnion fun j =>
              Finset.univ.filter (fun x : MArg (ZMod 2) dims => x j = 0)).card * 2 ^ k :=
              Nat.mul_le_mul_right _ (Finset.card_le_card hE0_sub)
        _ ≤ (∑ j : Fin d, (Finset.univ.filter (fun x : MArg (ZMod 2) dims => x j = 0)).card) *
              2 ^ k := Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ j : Fin d, (Finset.univ.filter (fun x : MArg (ZMod 2) dims => x j = 0)).card *
              2 ^ k := Finset.sum_mul _ _ _
        _ = ∑ _j : Fin d, 2 ^ (d * k) := Finset.sum_congr rfl fun j _ => hj_card j
        _ = d * 2 ^ (d * k) := by simp
    rw [hcard_dom, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hle_nat
  have hE1_le1 : (E1.card : ℚ) / (Fintype.card (MArg (ZMod 2) dims) : ℚ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Finset.card_filter_le Finset.univ _
  have hbase_nn : (0 : ℚ) ≤ 1 - (2 : ℚ) / ((2 : ℚ) ^ d) := by
    have h2d : (2 : ℚ) ≤ (2 : ℚ) ^ d := by
      exact_mod_cast (show 2 ^ 1 ≤ 2 ^ d from Nat.pow_le_pow_right (by decide) hd)
    rw [sub_nonneg, div_le_one (by positivity)]
    exact h2d
  rw [hpartE, add_div, ← div_mul_eq_mul_div]
  exact add_le_add hE0_bnd
    (mul_le_of_le_one_left (pow_nonneg hbase_nn t) hE1_le1)

/-- **BHHKK18 Corollary 4.4 (`d = 2`):**
Any sum of `t` rank-1 bilinear forms over `ZMod 2` has `fnBiasQ ≥ (1 / 2)^t`. -/
theorem bhhkk18_corollary_4_4 {t : Nat} {dims : Fin 2 → Nat} (M : Fin t → RankOneForm dims) :
    (1 / 2 : ℚ) ^ t ≤ fnBiasQ (evalSumRankOne M) := by
  have h := bhhkk18_theorem_4_1 (d := 2) (by decide) M
  have h12 : (1 - (1 / 2 : ℚ) ^ (2 - 1)) = 1 / 2 := by norm_num
  rwa [h12] at h

private def bilinearModeVec {a b c : Nat} (l : Fin a → ZMod 2) (m : Fin b → ZMod 2)
    (r : Fin c → ZMod 2) : ∀ k : Fin 3, Fin (threeDims a b c k) → ZMod 2
  | 0 => l
  | 1 => m
  | 2 => r

/-- **BHHKK18 Corollary 4.5 (`d = 3`, Bridged to `HK71BilinearTensorRankCore`):**
Any 3-tensor `T : Tensor3 (ZMod 2) a b c` with `HasBilinearDecomp T t` satisfies
`biasQ (tensor3ToMTensor T) ≥ (3 / 4)^t`, and in particular
`(3 / 4 : ℚ) ^ (bilinearRank T) ≤ biasQ (tensor3ToMTensor T)`. -/
theorem bhhkk18_corollary_4_5 {a b c t : Nat} {T : Tensor3 (ZMod 2) a b c}
    (hD : HasBilinearDecomp T t) :
    (3 / 4 : ℚ) ^ t ≤ biasQ (tensor3ToMTensor T) := by
  obtain ⟨D⟩ := hD
  let dims := threeDims a b c
  let M : Fin t → RankOneForm dims := fun i => ⟨bilinearModeVec (D.left i) (D.mid i) (D.right i)⟩
  have heval : evalMTensor (tensor3ToMTensor T) = evalSumRankOne M := by
    funext x
    dsimp only [evalMTensor, evalSumRankOne, evalRankOneForm, M]
    have hT : ∀ idx : (∀ m : Fin 3, Fin (dims m)),
        tensor3ToMTensor T idx * (∏ m : Fin 3, x m (idx m)) =
          ∑ i : Fin t, (D.left i (idx 0) * x 0 (idx 0)) *
            (D.mid i (idx 1) * x 1 (idx 1)) * (D.right i (idx 2) * x 2 (idx 2)) := by
      intro idx
      dsimp only [tensor3ToMTensor]
      rw [D.decomp (idx 0) (idx 1) (idx 2), Finset.sum_mul, Fin.prod_univ_three]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl fun idx _ => hT idx, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.prod_univ_three]
    have hprod_left :
        (∑ j0 : Fin a, D.left i j0 * x 0 j0) * (∑ j1 : Fin b, D.mid i j1 * x 1 j1) *
          (∑ j2 : Fin c, D.right i j2 * x 2 j2) =
        ∑ idx : (∀ m : Fin 3, Fin (dims m)), (D.left i (idx 0) * x 0 (idx 0)) *
          (D.mid i (idx 1) * x 1 (idx 1)) * (D.right i (idx 2) * x 2 (idx 2)) := by
      have hps : (∏ m : Fin 3, ∑ j : Fin (dims m),
            bilinearModeVec (D.left i) (D.mid i) (D.right i) m j * x m j) =
          ∑ idx : (∀ m : Fin 3, Fin (dims m)), ∏ m : Fin 3,
            bilinearModeVec (D.left i) (D.mid i) (D.right i) m (idx m) * x m (idx m) :=
        Fintype.prod_sum fun (m : Fin 3) j =>
          bilinearModeVec (D.left i) (D.mid i) (D.right i) m j * x m j
      rw [Fin.prod_univ_three] at hps
      refine hps.trans (Finset.sum_congr rfl fun idx _ => ?_)
      rw [Fin.prod_univ_three]
      rfl
    exact hprod_left.symm
  rw [← fnBiasQ_evalMTensor_eq_biasQ, heval]
  have h41 := bhhkk18_theorem_4_1 (d := 3) (by decide) M
  have h34 : (1 - (1 / 2 : ℚ) ^ (3 - 1)) = 3 / 4 := by norm_num
  rwa [h34] at h41

/-- Corollary 4.5 expressed directly in terms of `bilinearRank T`. -/
theorem bhhkk18_corollary_4_5_bilinearRank {a b c : Nat} (T : Tensor3 (ZMod 2) a b c) :
    (3 / 4 : ℚ) ^ (bilinearRank T) ≤ biasQ (tensor3ToMTensor T) :=
  bhhkk18_corollary_4_5 (hasBilinearDecomp_bilinearRank T)

end Section41SmallBiasRank

/-! ## Section 3: Trace Tensor Rank Lower Bound (`§4.2`, `Lemma 4.6`, Repaired `Corollary 4.7`) -/

section Section42TraceTensor

/-- The finite-field multiplication-trace 3-tensor `Tr_{𝔽_{2^k}/𝔽₂}(X Y Z)` encoded as
`Tensor3 (ZMod 2) k k k` via `gf2Equiv k hk`. -/
noncomputable def traceTensor (k : Nat) (hk : 1 ≤ k) : Tensor3 (ZMod 2) k k k :=
  fun i j l =>
    gf2Trace k (gf2Equiv k hk (stdBasisVec i) * gf2Equiv k hk (stdBasisVec j) *
      gf2Equiv k hk (stdBasisVec l))

/-- Exact trilinear evaluation of `traceTensor k hk`:
`evalTrilinear (traceTensor k hk) x y z = Tr(φ(x) φ(y) φ(z))`. -/
theorem evalTrilinear_traceTensor (k : Nat) (hk : 1 ≤ k) (x y z : Fin k → ZMod 2) :
    evalTrilinear (traceTensor k hk) x y z =
      gf2Trace k (gf2Equiv k hk x * gf2Equiv k hk y * gf2Equiv k hk z) := by
  let φ := gf2Equiv k hk
  have hlexp : ∀ u : Fin k → ZMod 2, φ u = ∑ i : Fin k, u i • φ (stdBasisVec i) := fun u => by
    conv_lhs => rw [vec_eq_sum_stdBasisVec u, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul φ (u i) (stdBasisVec i)
  have hprod : φ x * φ y * φ z =
      ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
        (x i * y j * z l) • (φ (stdBasisVec i) * φ (stdBasisVec j) * φ (stdBasisVec l)) := by
    conv_lhs => rw [hlexp x, hlexp y, hlexp z]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Algebra.smul_def, map_mul]
    ring
  rw [hprod, map_sum]
  dsimp only [evalTrilinear, traceTensor]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

/-- **BHHKK18 Lemma 4.6 (`bias(Tr(XYZ)) = 2^{1-k} - 2^{-2k}`):**
Exact bias of the `traceTensor k hk` 3-tensor over `ZMod 2`. -/
theorem bhhkk18_lemma_4_6 (k : Nat) (hk : 1 ≤ k) :
    biasQ (tensor3ToMTensor (traceTensor k hk)) =
      ((2 : ℚ) ^ (k + 1) - 1) / ((2 : ℚ) ^ (2 * k)) := by
  classical
  let φ := gf2Equiv k hk
  have heval : ∀ (arg : MArg (ZMod 2) (threeDims k k k)),
      evalMTensor (tensor3ToMTensor (traceTensor k hk)) arg =
        gf2Trace k (φ (arg 0) * φ (arg 1) * φ (arg 2)) := by
    intro arg
    have htr := evalTrilinear_traceTensor k hk (arg 0) (arg 1) (arg 2)
    rw [← htr]
    dsimp only [evalMTensor, evalTrilinear, tensor3ToMTensor]
    have hidx : (∑ idx : (∀ m : Fin 3, Fin (threeDims k k k m)),
          traceTensor k hk (idx 0) (idx 1) (idx 2) * ∏ m : Fin 3, arg m (idx m)) =
        ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k,
          traceTensor k hk i j l * arg 0 i * arg 1 j * arg 2 l := by
      let e : (∀ m : Fin 3, Fin (threeDims k k k m)) ≃ Fin k × Fin k × Fin k :=
        { toFun := fun idx => (idx 0, idx 1, idx 2)
          invFun := fun p m => match m with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
          left_inv := fun idx => by funext m; fin_cases m <;> rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [← Equiv.sum_comp e.symm]
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => ?_
      rw [Fin.prod_univ_three]
      change traceTensor k hk i j l * (arg 0 i * arg 1 j * arg 2 l) =
        traceTensor k hk i j l * arg 0 i * arg 1 j * arg 2 l
      ring
    exact hidx
  let splitArg : MArg (ZMod 2) (threeDims k k k) ≃
      ((Fin k → ZMod 2) × (Fin k → ZMod 2)) × (Fin k → ZMod 2) :=
    { toFun := fun arg => ((arg 0, arg 1), arg 2)
      invFun := fun p m => match m with | 0 => p.1.1 | 1 => p.1.2 | 2 => p.2
      left_inv := fun arg => by funext m; fin_cases m <;> rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hsum : (∑ arg : MArg (ZMod 2) (threeDims k k k),
        z2Sign (evalMTensor (tensor3ToMTensor (traceTensor k hk)) arg)) =
      ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ k) := by
    rw [← Equiv.sum_comp splitArg.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hxy : ∀ x y : Fin k → ZMod 2,
        (∑ z : Fin k → ZMod 2, z2Sign (evalMTensor (tensor3ToMTensor (traceTensor k hk))
            (splitArg.symm ((x, y), z)))) =
          if x = 0 ∨ y = 0 then (2 : ℤ) ^ k else 0 := by
      intro x y
      have hterm : ∀ z : Fin k → ZMod 2,
          evalMTensor (tensor3ToMTensor (traceTensor k hk)) (splitArg.symm ((x, y), z)) =
            gf2Trace k ((φ x * φ y) * φ z) := fun z => by
        rw [heval]; rfl
      rw [Finset.sum_congr rfl fun z _ => by rw [hterm z]]
      by_cases hxy0 : x = 0 ∨ y = 0
      · simp only [hxy0, ↓reduceIte]
        have hmul0 : φ x * φ y = 0 := by
          rcases hxy0 with rfl | rfl <;> simp [map_zero]
        simp [hmul0, z2Sign_zero, ZMod.card]
      · simp only [hxy0, ↓reduceIte]
        push Not at hxy0
        have hmul_ne : φ x * φ y ≠ 0 := mul_ne_zero
          (fun hx => hxy0.1 (φ.injective (hx.trans (map_zero φ).symm)))
          (fun hy => hxy0.2 (φ.injective (hy.trans (map_zero φ).symm)))
        exact gf2Trace_sum_z2Sign_eq_zero hk hmul_ne
    have hprod_sum : (∑ x : Fin k → ZMod 2, ∑ y : Fin k → ZMod 2,
          (if x = 0 ∨ y = 0 then (2 : ℤ) ^ k else 0)) =
        ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ k) := by
      let S := (Finset.univ : Finset ((Fin k → ZMod 2) × (Fin k → ZMod 2))).filter
        (fun p => p.1 = 0 ∨ p.2 = 0)
      have hS_eq : S.card = 2 ^ (k + 1) - 1 := by
        have hsc : S = (Finset.univ.filter (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) =>
              p.1 = 0)) ∪
            (Finset.univ.filter (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => p.2 = 0)) := by
          ext p; simp [S, Finset.mem_union]
        have h1 : (Finset.univ.filter (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => p.1 = 0)).card =
            2 ^ k := by
          refine (Finset.card_bij (fun p _ => p.2) (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb h => Prod.ext
              ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h)
            (fun y _ => ⟨(0, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans ?_
          simp [ZMod.card]
        have h2 : (Finset.univ.filter (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => p.2 = 0)).card =
            2 ^ k := by
          refine (Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb h => Prod.ext h
              ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
            (fun x _ => ⟨(x, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)).trans ?_
          simp [ZMod.card]
        have h12 : ((Finset.univ.filter (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => p.1 = 0)) ∩
            (Finset.univ.filter (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => p.2 = 0))).card = 1 := by
          have heq : (Finset.univ.filter (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => p.1 = 0)) ∩
              (Finset.univ.filter (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => p.2 = 0)) = {(0, 0)} := by
            ext p; simp [Prod.ext_iff]
          rw [heq, Finset.card_singleton]
        have hiu := Finset.card_union_add_card_inter
          (Finset.univ.filter (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => p.1 = 0))
          (Finset.univ.filter (fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) => p.2 = 0))
        rw [← hsc, h1, h2, h12] at hiu
        rw [pow_succ']
        omega
      calc (∑ x : Fin k → ZMod 2, ∑ y : Fin k → ZMod 2,
              (if x = 0 ∨ y = 0 then (2 : ℤ) ^ k else 0))
          = ∑ p : (Fin k → ZMod 2) × (Fin k → ZMod 2),
              (if p.1 = 0 ∨ p.2 = 0 then (2 : ℤ) ^ k else 0) :=
                (Fintype.sum_prod_type fun p : (Fin k → ZMod 2) × (Fin k → ZMod 2) =>
                  if p.1 = 0 ∨ p.2 = 0 then (2 : ℤ) ^ k else 0).symm
        _ = (S.card : ℤ) * ((2 : ℤ) ^ k) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        _ = ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ k) := by
              rw [hS_eq, Int.ofNat_sub (Nat.one_le_pow (k + 1) 2 (by decide))]; norm_num
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hxy x y]
    exact hprod_sum
  have hcard_dom : (Fintype.card (MArg (ZMod 2) (threeDims k k k)) : ℚ) = (2 : ℚ) ^ (3 * k) := by
    rw [card_mArg_eq, Fin.sum_univ_three]; simp [threeDims]
    rw [show k + k + k = 3 * k by ring]
  rw [← fnBiasQ_evalMTensor_eq_biasQ]
  dsimp only [fnBiasQ]
  rw [hcard_dom]
  have hsum_q : (∑ x : MArg (ZMod 2) (threeDims k k k),
        (z2Sign (evalMTensor (tensor3ToMTensor (traceTensor k hk)) x) : ℚ)) =
      ((2 : ℚ) ^ (k + 1) - 1) * ((2 : ℚ) ^ k) := by exact_mod_cast hsum
  rw [hsum_q]
  have h3k : (2 : ℚ) ^ (3 * k) = (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ k := by
    rw [← pow_add]; congr 1; ring
  rw [h3k]; field_simp

private theorem card_lt_pairs (k : Nat) :
    ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)).card = k * (k - 1) / 2 := by
  have hbij : ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)).card =
      ∑ j : Fin k, j.val := by
    have hfib : ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)).card =
        ∑ j : Fin k, (Finset.univ.filter (fun i : Fin k => i < j)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩)
        (fun p hp => Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Sigma.snd h) (congrArg Sigma.fst h))
        (fun s hs => ⟨(s.2, s.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩, rfl⟩)
    rw [hfib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : Finset.univ.filter (fun i : Fin k => i < j) =
        (Finset.univ : Finset (Fin j.val)).image
          (fun m => (⟨m.val, lt_trans m.isLt j.isLt⟩ : Fin k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨m, hm⟩ => hm ▸ m.isLt⟩
    have hinj : Function.Injective (fun m : Fin j.val => (⟨m.val, lt_trans m.isLt j.isLt⟩ : Fin k)) :=
      fun _ _ h => Fin.ext (congrArg (Fin.val : Fin k → Nat) h)
    rw [hsub, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [hbij]
  clear hbij
  induction k with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin m, i.val) + m = (m + 1) * m / 2
      rw [ih]
      have hev : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
      have hev2 : 2 ∣ (m + 1) * m := Nat.even_mul_pred_self (m + 1) |>.two_dvd
      have h1 := Nat.div_mul_cancel hev
      have h2 := Nat.div_mul_cancel hev2
      have hlin : (m + 1) * m = m * (m - 1) + 2 * m := by
        cases m with | zero => simp | succ m' => simp; ring
      omega

private theorem stdBasisVec_pair_mul {k : Nat} {a b i j : Fin k} (hab : a ≠ b) :
    (stdBasisVec a i + stdBasisVec b i) * (stdBasisVec a j + stdBasisVec b j) =
      if (i = a ∧ j = b) ∨ (i = b ∧ j = a) ∨
          (i = j ∧ (i = a ∨ i = b)) then (1 : ZMod 2) else 0 := by
  dsimp only [stdBasisVec]
  by_cases hia : i = a
  · subst hia
    by_cases hja : j = i
    · subst hja; simp [hab]
    · by_cases hjb : j = b
      · subst hjb; simp [hab, hja]
      · simp [hab, hja, Ne.symm hja, hjb]
  · by_cases hib : i = b
    · subst hib
      by_cases hja : j = a
      · subst hja; simp [hia, hab]
      · by_cases hjb : j = i
        · subst hjb; simp [hia]
        · simp [hia, hja, hjb, Ne.symm hjb]
    · have h0 : (if i = a then (1 : ZMod 2) else 0) + (if i = b then 1 else 0) = 0 := by
        simp [hia, hib]
      rw [h0, zero_mul]
      simp [hia, hib]

/-- Symmetric Karatsuba upper bound on `bilinearRank (traceTensor k hk)` over `ZMod 2`:
for every `k ≥ 1`, `bilinearRank (traceTensor k hk) ≤ k * (k + 1) / 2`. -/
theorem bilinearRank_traceTensor_le_choose_two (k : Nat) (hk : 1 ≤ k) :
    bilinearRank (traceTensor k hk) ≤ k * (k + 1) / 2 := by
  let φ := gf2Equiv k hk
  let E := fun i : Fin k => φ (stdBasisVec i)
  let pairs := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)
  have hpairs_card : pairs.card = k * (k - 1) / 2 := card_lt_pairs k
  have htot_card : k + pairs.card = k * (k + 1) / 2 := by
    cases k with
    | zero => omega
    | succ m =>
        have hp : pairs.card = (m + 1) * m / 2 := by simpa using hpairs_card
        have hev : 2 ∣ (m + 1) * m := Nat.even_mul_pred_self (m + 1) |>.two_dvd
        have hev2 : 2 ∣ (m + 1) * (m + 1 + 1) := by
          rw [mul_comm]
          exact Nat.even_mul_pred_self (m + 1 + 1) |>.two_dvd
        have h1 := Nat.div_mul_cancel hev
        have h2 := Nat.div_mul_cancel hev2
        have hdvd : (m + 1) * (m + 1 + 1) = 2 * (m + 1) + (m + 1) * m := by ring
        omega
  rw [bilinearRank_le_iff, ← htot_card]
  let idxEquiv : Fin (k + pairs.card) ≃ (Fin k ⊕ { p : Fin k × Fin k // p ∈ pairs }) :=
    finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (Fintype.card_coe pairs)).symm)
  let sumE : GF2 k := ∑ j : Fin k, E j
  let leftFn : (Fin k ⊕ { p : Fin k × Fin k // p ∈ pairs }) → Fin k → ZMod 2 :=
    Sum.elim stdBasisVec (fun p => stdBasisVec p.1.1 + stdBasisVec p.1.2)
  let midFn : (Fin k ⊕ { p : Fin k × Fin k // p ∈ pairs }) → Fin k → ZMod 2 :=
    Sum.elim stdBasisVec (fun p => stdBasisVec p.1.1 + stdBasisVec p.1.2)
  let rightFn : (Fin k ⊕ { p : Fin k × Fin k // p ∈ pairs }) → Fin k → ZMod 2 :=
    Sum.elim (fun i l => gf2Trace k (E i * sumE * E l))
      (fun p l => gf2Trace k (E p.1.1 * E p.1.2 * E l))
  refine ⟨⟨fun t => leftFn (idxEquiv t), fun t => midFn (idxEquiv t),
      fun t => rightFn (idxEquiv t), fun i j l => ?_⟩⟩
  rw [Equiv.sum_comp idxEquiv (fun u => leftFn u i * midFn u j * rightFn u l), Fintype.sum_sum_type]
  have hs1 : (∑ t : Fin k, leftFn (Sum.inl t) i * midFn (Sum.inl t) j * rightFn (Sum.inl t) l) =
      if i = j then gf2Trace k (E i * sumE * E l) else 0 := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [Finset.sum_eq_single i]
      · simp [leftFn, midFn, rightFn, stdBasisVec]
      · intro r _ hne; simp [leftFn, stdBasisVec, hne.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hij, ↓reduceIte]; rw [Finset.sum_eq_zero]
      intro r _; by_cases hir : i = r
      · subst hir; simp [leftFn, midFn, stdBasisVec, Ne.symm hij]
      · simp [leftFn, stdBasisVec, hir]
  have hs2 : (∑ p : { p : Fin k × Fin k // p ∈ pairs },
        leftFn (Sum.inr p) i * midFn (Sum.inr p) j * rightFn (Sum.inr p) l) =
      if i = j then ∑ q ∈ Finset.univ.erase i, gf2Trace k (E i * E q * E l)
      else gf2Trace k (E i * E j * E l) := by
    have hcoeff : ∀ (p : Fin k × Fin k), p ∈ pairs →
        (stdBasisVec p.1 i + stdBasisVec p.2 i) * (stdBasisVec p.1 j + stdBasisVec p.2 j) =
          if (i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1) ∨
              (i = j ∧ (i = p.1 ∨ i = p.2)) then (1 : ZMod 2) else 0 := fun p hp =>
      stdBasisVec_pair_mul (ne_of_lt (Finset.mem_filter.mp hp).2)
    have hsum_eq : (∑ p : { p : Fin k × Fin k // p ∈ pairs },
          leftFn (Sum.inr p) i * midFn (Sum.inr p) j * rightFn (Sum.inr p) l) =
        ∑ p ∈ pairs, (stdBasisVec p.1 i + stdBasisVec p.2 i) *
          (stdBasisVec p.1 j + stdBasisVec p.2 j) * gf2Trace k (E p.1 * E p.2 * E l) := by
      dsimp only [leftFn, midFn, rightFn, Sum.elim_inr, Pi.add_apply]
      exact Finset.sum_coe_sort pairs (fun p =>
        (stdBasisVec p.1 i + stdBasisVec p.2 i) *
          (stdBasisVec p.1 j + stdBasisVec p.2 j) * gf2Trace k (E p.1 * E p.2 * E l))
    rw [hsum_eq]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hterm : ∀ p ∈ pairs,
          (stdBasisVec p.1 i + stdBasisVec p.2 i) * (stdBasisVec p.1 i + stdBasisVec p.2 i) *
              gf2Trace k (E p.1 * E p.2 * E l) =
            if p.1 = i ∨ p.2 = i then gf2Trace k (E p.1 * E p.2 * E l) else 0 := fun p hp => by
        rw [hcoeff p hp]
        by_cases h1 : p.1 = i <;> by_cases h2 : p.2 = i
        · simp [h1]
        · simp [h1]
        · simp [h2]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij (fun p _ => if p.1 = i then p.2 else p.1)
        (fun p hp => by
          have hp' := Finset.mem_filter.mp hp
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp'.1).2
          rw [Finset.mem_erase]
          split_ifs with h1
          · exact ⟨h1 ▸ hlt.ne', Finset.mem_univ _⟩
          · exact ⟨fun hq => hp'.2.elim h1 (fun h2 => (hq ▸ hlt.ne) h2.symm), Finset.mem_univ _⟩)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have hp₁' := Finset.mem_filter.mp hp₁
          have hp₂' := Finset.mem_filter.mp hp₂
          have hlt₁ := (Finset.mem_filter.mp hp₁'.1).2
          have hlt₂ := (Finset.mem_filter.mp hp₂'.1).2
          split_ifs at heq with h1 h2 h2
          · exact Prod.ext (h1.trans h2.symm) heq
          · exfalso
            have h2' : p₂.2 = i := hp₂'.2.resolve_left h2
            rw [h1, heq] at hlt₁
            rw [h2'] at hlt₂
            exact (lt_asymm hlt₁ hlt₂).elim
          · exfalso
            have h1' : p₁.2 = i := hp₁'.2.resolve_left h1
            rw [h1'] at hlt₁
            rw [h2, ← heq] at hlt₂
            exact (lt_asymm hlt₁ hlt₂).elim
          · exact Prod.ext heq ((hp₁'.2.resolve_left h1).trans (hp₂'.2.resolve_left h2).symm))
        (fun q hq => by
          have hqne := (Finset.mem_erase.mp hq).1
          rcases lt_or_gt_of_ne hqne with hqi | hiq
          · refine ⟨(q, i), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqi⟩, Or.inr rfl⟩, by simp [hqne]⟩
          · refine ⟨(i, q), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiq⟩, Or.inl rfl⟩, by simp⟩)
        (fun p hp => by
          have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          rcases (Finset.mem_filter.mp hp).2 with h1 | h2
          · simp [h1]
          · have hne : p.1 ≠ i := h2 ▸ hlt.ne
            simp [h2, hne, mul_comm (E i) (E p.1)])
    · simp only [hij, ↓reduceIte]
      rcases lt_or_gt_of_ne hij with hijlt | hjilt
      · have hij_mem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hijlt⟩
        rw [Finset.sum_eq_single (i, j)]
        · simp [stdBasisVec, hij, Ne.symm hij]
        · intro p hp hne
          have h12 : ¬((i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1) ∨
              (i = j ∧ (i = p.1 ∨ i = p.2))) := by
            have hlt := (Finset.mem_filter.mp hp).2
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, _⟩)
            · exact hne rfl
            · exact lt_asymm hijlt hlt
            · exact hij h
          rw [hcoeff p hp]; simp only [h12, ↓reduceIte, zero_mul]
        · intro h; exact absurd hij_mem h
      · have hji_mem : (j, i) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjilt⟩
        rw [Finset.sum_eq_single (j, i)]
        · simp [stdBasisVec, hij, Ne.symm hij, mul_comm (E j) (E i)]
        · intro p hp hne
          have h12 : ¬((i = p.1 ∧ j = p.2) ∨ (i = p.2 ∧ j = p.1) ∨
              (i = j ∧ (i = p.1 ∨ i = p.2))) := by
            have hlt := (Finset.mem_filter.mp hp).2
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, _⟩)
            · exact lt_asymm hjilt hlt
            · exact hne rfl
            · exact hij h
          rw [hcoeff p hp]; simp only [h12, ↓reduceIte, zero_mul]
        · intro h; exact absurd hji_mem h
  rw [hs1, hs2]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hsumE_split : E i * sumE * E l =
        E i * E i * E l + ∑ q ∈ Finset.univ.erase i, E i * E q * E l := by
      dsimp only [sumE]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), mul_add, add_mul,
        Finset.mul_sum, Finset.sum_mul]
    rw [hsumE_split, map_add, map_sum, add_assoc]
    have hself0 : (∑ q ∈ Finset.univ.erase i, gf2Trace k (E i * E q * E l)) +
        (∑ q ∈ Finset.univ.erase i, gf2Trace k (E i * E q * E l)) = 0 := by
      have hz : ∀ x : ZMod 2, x + x = 0 := fun x => by
        rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide
      exact hz _
    rw [hself0, add_zero]
    rfl
  · simp only [hij, ↓reduceIte, zero_add]; rfl

private theorem four_665_lt_three_665_two_276 : 4 ^ 665 < 3 ^ 665 * 2 ^ 276 := by
  rw [← fastPowAux_eq 15 4 665 (by decide), ← fastPowAux_eq 15 3 665 (by decide),
    ← fastPowAux_eq 15 2 276 (by decide)]
  decide

private theorem four_thirds_665_lt_two_276 : (4 / 3 : ℚ) ^ 665 < (2 : ℚ) ^ 276 := by
  have hnat : (4 : ℚ) ^ 665 < (3 : ℚ) ^ 665 * (2 : ℚ) ^ 276 := by
    exact_mod_cast four_665_lt_three_665_two_276
  rw [div_pow, div_lt_iff₀ (by positivity)]
  simpa [mul_comm] using hnat

private theorem bhhkk18_cor_4_7_universal_step (k t : Nat) (hk5649 : 5649 ≤ k)
    (ht_lt : 1000 * t < 2409 * k) :
    276 * t ≤ 665 * (k - 1) := by
  have hk_cases : 5731 ≤ k ∨ 5649 ≤ k ∧ k ≤ 5730 := by omega
  rcases hk_cases with hk_big | ⟨hklo, hkhi⟩
  · omega
  · have hall : (List.range 82).all (fun i =>
        let m := 5649 + i
        decide (276 * ((2409 * m - 1) / 1000) ≤ 665 * (m - 1))) = true := by decide
    have hmem : k - 5649 ∈ List.range 82 := List.mem_range.mpr (by omega)
    have hm := of_decide_eq_true (List.all_eq_true.mp hall (k - 5649) hmem)
    have hmk : 5649 + (k - 5649) = k := by omega
    rw [hmk] at hm
    have ht_ub : t ≤ (2409 * k - 1) / 1000 := by omega
    exact le_trans (Nat.mul_le_mul_left 276 ht_ub) hm

/-- **BHHKK18 Corollary 4.7 (Repaired Trace Tensor Rank Lower Bound):**
1. For EVERY `k ≥ 1`, exact `(2^{2k} / (2^{k+1} - 1)) ≤ (4 / 3)^{bilinearRank (traceTensor k hk)}`
   and strict `(k - 1) · log_{4/3} 2 < bilinearRank (traceTensor k hk)`.
2. Repaired universal threshold: for EVERY `k ≥ 5649`, `2409 * k ≤ 1000 * bilinearRank` (hence
   `2.409 * k ≤ bilinearRank`).
3. Small-`k` falsification witnesses of the un-repaired `2.409 k` bound at `k = 1, 2, 3` via
   `k(k + 1)/2 < 2.409 k`.
4. Exact `Cor 4.5 + Lem 4.6` threshold falsifiers at `k = 4732` (`t = 11399`) and `k = 5648`
   (`t = 13606`), proving `k ≥ 5649` is the exact threshold forced by `Cor 4.5 + Lem 4.6`. -/
theorem bhhkk18_corollary_4_7 :
    (∀ (k : Nat) (hk : 1 ≤ k),
      ((2 : ℚ) ^ (2 * k)) / ((2 : ℚ) ^ (k + 1) - 1) ≤
        (4 / 3 : ℚ) ^ (bilinearRank (traceTensor k hk)) ∧
      ((k : ℝ) - 1) * Real.logb (4 / 3) 2 < (bilinearRank (traceTensor k hk) : ℝ)) ∧
    (∀ (k : Nat) (hk : 5649 ≤ k),
      2409 * k ≤ 1000 * bilinearRank (traceTensor k (by omega)) ∧
      (2.409 : ℝ) * (k : ℝ) ≤ (bilinearRank (traceTensor k (by omega)) : ℝ)) ∧
    (∀ (k : Nat) (hk1 : 1 ≤ k) (_hk3 : k ≤ 3),
      (bilinearRank (traceTensor k hk1) : ℝ) < (2.409 : ℝ) * (k : ℝ)) ∧
    ((3 / 4 : ℚ) ^ 11399 ≤ biasQ (tensor3ToMTensor (traceTensor 4732 (by decide))) ∧
      1000 * 11399 < 2409 * 4732) ∧
    ((3 / 4 : ℚ) ^ 13606 ≤ biasQ (tensor3ToMTensor (traceTensor 5648 (by decide))) ∧
      1000 * 13606 < 2409 * 5648) := by
  have hpart1 : ∀ (k : Nat) (hk : 1 ≤ k),
      ((2 : ℚ) ^ (2 * k)) / ((2 : ℚ) ^ (k + 1) - 1) ≤
        (4 / 3 : ℚ) ^ (bilinearRank (traceTensor k hk)) ∧
      ((k : ℝ) - 1) * Real.logb (4 / 3) 2 < (bilinearRank (traceTensor k hk) : ℝ) := by
    intro k hk
    have h45 := bhhkk18_corollary_4_5_bilinearRank (traceTensor k hk)
    rw [bhhkk18_lemma_4_6 k hk] at h45
    have hnum_pos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) - 1 := by
      have h2k : (2 : ℚ) ≤ (2 : ℚ) ^ (k + 1) := by
        exact_mod_cast (show 2 ^ 1 ≤ 2 ^ (k + 1) from Nat.pow_le_pow_right (by decide) (by omega))
      linarith
    have h43_q : ((2 : ℚ) ^ (2 * k)) / ((2 : ℚ) ^ (k + 1) - 1) ≤
        (4 / 3 : ℚ) ^ (bilinearRank (traceTensor k hk)) := by
      have hmul : (3 / 4 : ℚ) ^ (bilinearRank (traceTensor k hk)) *
            (4 / 3 : ℚ) ^ (bilinearRank (traceTensor k hk)) = 1 := by
        rw [← mul_pow]; norm_num
      have h1 : (2 : ℚ) ^ (2 * k) * (3 / 4 : ℚ) ^ (bilinearRank (traceTensor k hk)) ≤
          (2 : ℚ) ^ (k + 1) - 1 := by
        rw [mul_comm]
        exact (le_div_iff₀ (by positivity)).mp h45
      rw [div_le_iff₀ hnum_pos]
      calc (2 : ℚ) ^ (2 * k) = ((2 : ℚ) ^ (2 * k) *
              (3 / 4 : ℚ) ^ (bilinearRank (traceTensor k hk))) *
              (4 / 3 : ℚ) ^ (bilinearRank (traceTensor k hk)) := by
                rw [mul_assoc, hmul, mul_one]
        _ ≤ ((2 : ℚ) ^ (k + 1) - 1) * (4 / 3 : ℚ) ^ (bilinearRank (traceTensor k hk)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (4 / 3 : ℚ) ^ (bilinearRank (traceTensor k hk)) * ((2 : ℚ) ^ (k + 1) - 1) :=
            mul_comm _ _
    have hlt_pow : (2 : ℝ) ^ ((k - 1 : Nat) : ℝ) <
        ((4 / 3 : ℝ)) ^ (bilinearRank (traceTensor k hk)) := by
      have h2_strict : ((2 : ℚ) ^ (k - 1)) < ((2 : ℚ) ^ (2 * k)) / ((2 : ℚ) ^ (k + 1) - 1) := by
        rw [lt_div_iff₀ hnum_pos]
        have h2k : (2 : ℚ) ^ (k - 1) * ((2 : ℚ) ^ (k + 1) - 1) =
            (2 : ℚ) ^ (2 * k) - (2 : ℚ) ^ (k - 1) := by
          rw [mul_sub, ← pow_add, mul_one]
          congr 2; omega
        rw [h2k]
        linarith [show (0 : ℚ) < (2 : ℚ) ^ (k - 1) by positivity]
      have hq_strict := h2_strict.trans_le h43_q
      have hr_strict : ((2 : ℚ) ^ (k - 1) : ℝ) <
          (((4 / 3 : ℚ) ^ (bilinearRank (traceTensor k hk)) : ℚ) : ℝ) := by
        exact_mod_cast hq_strict
      push_cast at hr_strict
      simpa only [Real.rpow_natCast] using hr_strict
    have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    have hlog_lt := Real.log_lt_log (by positivity) hlt_pow
    rw [Real.log_rpow (by positivity), Real.log_pow, Nat.cast_sub hk, Nat.cast_one] at hlog_lt
    have hdiv_lt : ((k : ℝ) - 1) * (Real.log 2 / Real.log (4 / 3)) <
        (bilinearRank (traceTensor k hk) : ℝ) := by
      have h1 : ((k : ℝ) - 1) * Real.log 2 <
          (bilinearRank (traceTensor k hk) : ℝ) * Real.log (4 / 3) := hlog_lt
      calc ((k : ℝ) - 1) * (Real.log 2 / Real.log (4 / 3))
          = (((k : ℝ) - 1) * Real.log 2) / Real.log (4 / 3) := by ring
        _ < ((bilinearRank (traceTensor k hk) : ℝ) * Real.log (4 / 3)) / Real.log (4 / 3) :=
            div_lt_div_of_pos_right h1 hlog43_pos
        _ = (bilinearRank (traceTensor k hk) : ℝ) := mul_div_cancel_right₀ _ hlog43_pos.ne'
    refine ⟨h43_q, ?_⟩
    simpa [Real.logb, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hdiv_lt
  refine ⟨hpart1, ?_, ?_, ?_, ?_⟩
  · intro k hk5649
    set t := bilinearRank (traceTensor k (by omega))
    have h43_ge := (hpart1 k (by omega)).1
    have hnum_pos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) - 1 := by
      have h2k : (2 : ℚ) ≤ (2 : ℚ) ^ (k + 1) := by
        exact_mod_cast (show 2 ^ 1 ≤ 2 ^ (k + 1) from Nat.pow_le_pow_right (by decide) (by omega))
      linarith
    have h2k_le_43 : (2 : ℚ) ^ (k - 1) ≤ (4 / 3 : ℚ) ^ t := by
      have h1 : (2 : ℚ) ^ (k - 1) ≤ ((2 : ℚ) ^ (2 * k)) / ((2 : ℚ) ^ (k + 1) - 1) := by
        rw [le_div_iff₀ hnum_pos]
        have h2k : (2 : ℚ) ^ (k - 1) * ((2 : ℚ) ^ (k + 1) - 1) =
            (2 : ℚ) ^ (2 * k) - (2 : ℚ) ^ (k - 1) := by
          rw [mul_sub, ← pow_add, mul_one]; congr 2; omega
        rw [h2k]
        linarith [show (0 : ℚ) ≤ (2 : ℚ) ^ (k - 1) by positivity]
      exact h1.trans h43_ge
    have hnat : 2409 * k ≤ 1000 * t := by
      by_contra hlt
      push Not at hlt
      have h276 := bhhkk18_cor_4_7_universal_step k t hk5649 hlt
      have hpow_lt : ((4 / 3 : ℚ) ^ t) ^ 276 < ((2 : ℚ) ^ (k - 1)) ^ 276 := by
        calc ((4 / 3 : ℚ) ^ t) ^ 276
            = (4 / 3 : ℚ) ^ (276 * t) := by rw [← pow_mul, mul_comm t 276]
          _ ≤ (4 / 3 : ℚ) ^ (665 * (k - 1)) := pow_le_pow_right₀ (by norm_num) h276
          _ = ((4 / 3 : ℚ) ^ 665) ^ (k - 1) := by rw [pow_mul]
          _ < ((2 : ℚ) ^ 276) ^ (k - 1) := pow_lt_pow_left₀ four_thirds_665_lt_two_276
                (by positivity) (by omega)
          _ = ((2 : ℚ) ^ (k - 1)) ^ 276 := by rw [← pow_mul, ← pow_mul, mul_comm 276]
      have hpow_ge : ((2 : ℚ) ^ (k - 1)) ^ 276 ≤ ((4 / 3 : ℚ) ^ t) ^ 276 :=
        pow_le_pow_left₀ (by positivity) h2k_le_43 276
      exact not_lt_of_ge hpow_ge hpow_lt
    refine ⟨hnat, ?_⟩
    have hr : (2409 : ℝ) * (k : ℝ) ≤ (1000 : ℝ) * (t : ℝ) := by exact_mod_cast hnat
    linarith
  · intro k hk1 hk3
    have hub : bilinearRank (traceTensor k hk1) ≤ k * (k + 1) / 2 :=
      bilinearRank_traceTensor_le_choose_two k hk1
    interval_cases k
    · have hk_num : bilinearRank (traceTensor 1 hk1) ≤ 1 := by simpa using hub
      have hr : (bilinearRank (traceTensor 1 hk1) : ℝ) ≤ 1 := by exact_mod_cast hk_num
      norm_num; linarith
    · have hk_num : bilinearRank (traceTensor 2 hk1) ≤ 3 := by simpa using hub
      have hr : (bilinearRank (traceTensor 2 hk1) : ℝ) ≤ 3 := by exact_mod_cast hk_num
      norm_num; linarith
    · have hk_num : bilinearRank (traceTensor 3 hk1) ≤ 6 := by simpa using hub
      have hr : (bilinearRank (traceTensor 3 hk1) : ℝ) ≤ 6 := by exact_mod_cast hk_num
      norm_num; linarith
  · refine ⟨?_, by decide⟩
    rw [bhhkk18_lemma_4_6 4732 (by decide)]
    have hdiv : ((3 : ℚ) / 4) ^ 11399 = (3 ^ 11399 : ℚ) / (4 ^ 11399 : ℚ) := by rw [div_pow]
    rw [hdiv, div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : 3 ^ 11399 * 2 ^ (2 * 4732) + 4 ^ 11399 ≤ 2 ^ (4732 + 1) * 4 ^ 11399 := by
      rw [← fastPowAux_eq 15 3 11399 (by decide), ← fastPowAux_eq 15 2 (2 * 4732) (by decide),
        ← fastPowAux_eq 15 4 11399 (by decide), ← fastPowAux_eq 15 2 (4732 + 1) (by decide)]
      decide
    have hq : ((3 ^ 11399 * 2 ^ (2 * 4732) + 4 ^ 11399 : Nat) : ℚ) ≤
        ((2 ^ (4732 + 1) * 4 ^ 11399 : Nat) : ℚ) := Nat.cast_le.mpr hnat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hq
    rw [sub_mul, one_mul, le_sub_iff_add_le]
    exact hq
  · refine ⟨?_, by decide⟩
    rw [bhhkk18_lemma_4_6 5648 (by decide)]
    have hdiv : ((3 : ℚ) / 4) ^ 13606 = (3 ^ 13606 : ℚ) / (4 ^ 13606 : ℚ) := by rw [div_pow]
    rw [hdiv, div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : 3 ^ 13606 * 2 ^ (2 * 5648) + 4 ^ 13606 ≤ 2 ^ (5648 + 1) * 4 ^ 13606 := by
      rw [← fastPowAux_eq 15 3 13606 (by decide), ← fastPowAux_eq 15 2 (2 * 5648) (by decide),
        ← fastPowAux_eq 15 4 13606 (by decide), ← fastPowAux_eq 15 2 (5648 + 1) (by decide)]
      decide
    have hq : ((3 ^ 13606 * 2 ^ (2 * 5648) + 4 ^ 13606 : Nat) : ℚ) ≤
        ((2 ^ (5648 + 1) * 4 ^ 13606 : Nat) : ℚ) := Nat.cast_le.mpr hnat
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hq
    rw [sub_mul, one_mul, le_sub_iff_add_le]
    exact hq

end Section42TraceTensor

/-! ## Section 4: Matrix Rank Distribution & Matrix Multiplication Rank (`§4.3`) -/

section Section43MatrixMultiplication

private theorem linearIndependent_snoc_iff {m r : Nat}
    (v : Fin m → Fin r → ZMod 2) (w : Fin r → ZMod 2) :
    LinearIndependent (ZMod 2) (Fin.snoc v w) ↔
      LinearIndependent (ZMod 2) v ∧ w ∉ Submodule.span (ZMod 2) (Set.range v) := by
  constructor
  · intro hli
    refine ⟨?_, ?_⟩
    · have hv : v = (Fin.snoc v w) ∘ Fin.castSucc := by
        ext i j; simp [Fin.snoc_castSucc]
      rw [hv]
      exact hli.comp Fin.castSucc (Fin.castSucc_injective m)
    · intro hw
      obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod 2) |>.mp hw
      have hzero : (∑ j : Fin (m + 1),
          @Fin.snoc m (fun _ => ZMod 2) c 1 j •
            @Fin.snoc m (fun _ => Fin r → ZMod 2) v w j) = 0 := by
        rw [Fin.sum_univ_castSucc]
        have h1 : (∑ i : Fin m,
            @Fin.snoc m (fun _ => ZMod 2) c 1 i.castSucc •
              @Fin.snoc m (fun _ => Fin r → ZMod 2) v w i.castSucc) =
            ∑ i : Fin m, c i • v i := Finset.sum_congr rfl fun i _ => by
              simp [Fin.snoc_castSucc]
        rw [h1, hc, Fin.snoc_last, one_smul]
        ext k; simp only [Pi.add_apply, Pi.zero_apply]
        rcases zmod2_eq_zero_or_one (w k) with hw0 | hw0 <;>
          simp [hw0, show (1 : ZMod 2) + 1 = 0 by decide]
      have hlast : @Fin.snoc m (fun _ => ZMod 2) c 1 (Fin.last m) = 0 :=
        Fintype.linearIndependent_iff.mp hli (@Fin.snoc m (fun _ => ZMod 2) c 1) hzero (Fin.last m)
      simp [Fin.snoc_last] at hlast
  · rintro ⟨hli, hw⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    rw [Fin.sum_univ_castSucc] at hc
    have hsplit : (∑ i : Fin m, c i.castSucc • v i) + c (Fin.last m) • w = 0 := by
      simpa [Fin.snoc_castSucc, Fin.snoc_last] using hc
    have hclast : c (Fin.last m) = 0 := by
      by_contra hnz
      have h1 : c (Fin.last m) = 1 :=
        (zmod2_eq_zero_or_one (c (Fin.last m))).resolve_left hnz
      rw [h1, one_smul] at hsplit
      have hw_eq : w = -(∑ i : Fin m, c i.castSucc • v i) := eq_neg_of_add_eq_zero_right hsplit
      apply hw
      rw [hw_eq]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    rw [hclast, zero_smul, add_zero] at hsplit
    have hcast : ∀ i : Fin m, c i.castSucc = 0 :=
      Fintype.linearIndependent_iff.mp hli (fun i => c i.castSucc) hsplit
    induction j using Fin.lastCases with
    | last => exact hclast
    | cast i => exact hcast i

open Classical in
private theorem card_linearIndep_fin_fun (r : Nat) : ∀ m ≤ r,
    (Finset.univ.filter (fun v : Fin m → Fin r → ZMod 2 =>
      LinearIndependent (ZMod 2) v)).card =
    ∏ i : Fin m, (2 ^ r - 2 ^ i.val) := by
  intro m hm
  induction m with
  | zero =>
      have heq : (Finset.univ.filter (fun v : Fin 0 → Fin r → ZMod 2 =>
          LinearIndependent (ZMod 2) v)) = Finset.univ :=
        Finset.filter_true_of_mem fun _ _ => linearIndependent_empty_type
      rw [heq, Finset.card_univ, Fin.prod_univ_zero]
      rfl
  | succ m ih =>
      let splitSnoc : (Fin (m + 1) → Fin r → ZMod 2) ≃
          (Fin m → Fin r → ZMod 2) × (Fin r → ZMod 2) :=
        { toFun := fun v => (Fin.init v, v (Fin.last m))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun v => by
            ext j k
            induction j using Fin.lastCases with
            | last => simp [Fin.snoc_last]
            | cast i => simp [Fin.snoc_castSucc, Fin.init_def]
          right_inv := fun ⟨p₁, p₂⟩ => Prod.ext (by ext i k; simp [Fin.init_def, Fin.snoc_castSucc])
            (by simp [Fin.snoc_last]) }
      let S_m := Finset.univ.filter (fun v : Fin m → Fin r → ZMod 2 => LinearIndependent (ZMod 2) v)
      have hcard_fiber : ∀ v₀ ∈ S_m,
          (Finset.univ.filter (fun w : Fin r → ZMod 2 =>
            w ∉ Submodule.span (ZMod 2) (Set.range v₀))).card = 2 ^ r - 2 ^ m := by
        intro v₀ hv₀
        have hli₀ := (Finset.mem_filter.mp hv₀).2
        let U := Submodule.span (ZMod 2) (Set.range v₀)
        have hfr : Module.finrank (ZMod 2) U = m := by
          rw [finrank_span_eq_card hli₀, Fintype.card_fin]
        have hcardU : Fintype.card U = 2 ^ m := by
          have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
          rwa [ZMod.card, hfr] at hc
        have hfil_U : (Finset.univ.filter (fun w : Fin r → ZMod 2 => w ∈ U)).card = 2 ^ m := by
          rw [← hcardU, ← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun w => ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
              invFun := fun u => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have htot : (Finset.univ.filter (fun w : Fin r → ZMod 2 => w ∈ U)).card +
            (Finset.univ.filter (fun w : Fin r → ZMod 2 => w ∉ U)).card = 2 ^ r := by
          rw [Finset.card_filter_add_card_filter_not]
          simp [Finset.card_univ, ZMod.card]
        rw [hfil_U] at htot
        exact Nat.eq_sub_of_add_eq' htot
      have hbij_snoc : (Finset.univ.filter (fun v : Fin (m + 1) → Fin r → ZMod 2 =>
            LinearIndependent (ZMod 2) v)).card =
          ∑ v₀ ∈ S_m, (Finset.univ.filter (fun w : Fin r → ZMod 2 =>
            w ∉ Submodule.span (ZMod 2) (Set.range v₀))).card := by
        rw [← Finset.card_sigma]
        exact Finset.card_bij (fun v _ => ⟨Fin.init v, v (Fin.last m)⟩)
          (fun v hv => by
            have hv' := (Finset.mem_filter.mp hv).2
            have hveq : v = Fin.snoc (Fin.init v) (v (Fin.last m)) := (splitSnoc.left_inv v).symm
            rw [hveq] at hv'
            have hsn := (linearIndependent_snoc_iff _ _).mp hv'
            exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsn.1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsn.2⟩⟩)
          (fun v₁ _ v₂ _ h => splitSnoc.injective (Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)))
          (fun s hs => ⟨Fin.snoc s.1 s.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (linearIndependent_snoc_iff _ _).mpr
              ⟨(Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2,
               (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2⟩⟩,
            by
              have hrt := splitSnoc.right_inv (s.1, s.2)
              dsimp only [splitSnoc, Equiv.coe_fn_mk] at hrt
              exact Sigma.ext (congrArg Prod.fst hrt) (heq_of_eq (congrArg Prod.snd hrt))⟩)
      rw [hbij_snoc, Finset.sum_congr rfl hcard_fiber, Finset.sum_const, nsmul_eq_mul,
        ih (Nat.le_of_lt hm), Fin.prod_univ_castSucc]
      rfl

private noncomputable def invMatCard (r : Nat) : Nat := by
  classical
  exact (Finset.univ.filter (fun g : Matrix (Fin r) (Fin r) (ZMod 2) =>
    LinearIndependent (ZMod 2) (fun j i => g i j))).card

open Classical in
private theorem invMatCard_eq (r : Nat) :
    invMatCard r = ∏ i : Fin r, (2 ^ r - 2 ^ i.val) := by
  dsimp only [invMatCard]
  rw [← card_linearIndep_fin_fun r r le_rfl]
  exact Finset.card_bij (fun (g : Matrix (Fin r) (Fin r) (ZMod 2)) _ j i => g i j)
    (fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩)
    (fun g₁ _ g₂ _ h => by ext i j; exact congrFun (congrFun h j) i)
    (fun v hv => ⟨fun i j => v j i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hv).2⟩, rfl⟩)

private theorem weierstrass_prod_ge : ∀ r : Nat, 1 ≤ r →
    (1 / 4 : ℚ) + (1 / 2 : ℚ) ^ (r + 1) ≤ ∏ j ∈ Finset.range r, (1 - (1 / 2 : ℚ) ^ (j + 1)) := by
  intro r hr
  induction r with
  | zero => omega
  | succ m ih =>
      rcases Nat.eq_or_lt_of_le hr with hm0 | hmpos
      · have hm0' : m = 0 := by omega
        subst hm0'; norm_num
      · have ihm := ih (by omega)
        have hfac : 0 ≤ (1 - (1 / 2 : ℚ) ^ (m + 1)) := by
          have hpow : (1 / 2 : ℚ) ^ (m + 1) ≤ 1 :=
            pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        rw [Finset.prod_range_succ]
        have hmul := mul_le_mul_of_nonneg_right ihm hfac
        have hgap : (1 / 4 : ℚ) + (1 / 2 : ℚ) ^ (m + 2) ≤
            ((1 / 4 : ℚ) + (1 / 2 : ℚ) ^ (m + 1)) * (1 - (1 / 2 : ℚ) ^ (m + 1)) := by
          have hpow_le : (1 / 2 : ℚ) ^ (2 * m + 2) ≤ (1 / 2 : ℚ) ^ (m + 3) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hid : ((1 / 4 : ℚ) + (1 / 2 : ℚ) ^ (m + 1)) * (1 - (1 / 2 : ℚ) ^ (m + 1)) -
              ((1 / 4 : ℚ) + (1 / 2 : ℚ) ^ (m + 2)) =
              (1 / 2 : ℚ) ^ (m + 3) - (1 / 2 : ℚ) ^ (2 * m + 2) := by
            rw [show (m + 2 : Nat) = (m + 1) + 1 by ring,
                show (m + 3 : Nat) = (m + 1) + 2 by ring,
                show (2 * m + 2 : Nat) = (m + 1) + (m + 1) by ring]
            simp only [pow_add]
            ring
          linarith
        exact hgap.trans hmul

private theorem two_pow_sq_le_four_invMatCard (r : Nat) :
    2 ^ (r * r) ≤ 4 * invMatCard r := by
  rw [invMatCard_eq]
  have hprod_q : ((∏ i : Fin r, (2 ^ r - 2 ^ i.val) : Nat) : ℚ) =
      ((2 : ℚ) ^ (r * r)) * ∏ j ∈ Finset.range r, (1 - (1 / 2 : ℚ) ^ (j + 1)) := by
    have hterm : ∀ i : Fin r, ((2 ^ r - 2 ^ i.val : Nat) : ℚ) =
        (2 : ℚ) ^ r * (1 - (1 / 2 : ℚ) ^ (r - i.val)) := fun i => by
      have hle : 2 ^ i.val ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) i.isLt.le
      rw [Nat.cast_sub hle]
      push_cast
      have hsplit : (2 : ℚ) ^ r = (2 : ℚ) ^ i.val * (2 : ℚ) ^ (r - i.val) := by
        rw [← pow_add, Nat.add_sub_cancel' i.isLt.le]
      rw [div_pow, one_pow, mul_sub, mul_one, mul_one_div, hsplit, mul_div_assoc,
        div_self (by positivity : (2 : ℚ) ^ (r - i.val) ≠ 0), mul_one]
    rw [Nat.cast_prod, Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    congr 1
    refine Finset.prod_bij (fun i _ => r - 1 - i.val)
      (fun i _ => Finset.mem_range.mpr (by omega))
      (fun a _ b _ h => Fin.ext (by omega))
      (fun j hj => ⟨⟨r - 1 - j, by have := Finset.mem_range.mp hj; omega⟩,
        Finset.mem_univ _, by have := Finset.mem_range.mp hj; dsimp; omega⟩)
      (fun i _ => by congr 2; omega)
  have hweier : (1 / 4 : ℚ) ≤ ∏ j ∈ Finset.range r, (1 - (1 / 2 : ℚ) ^ (j + 1)) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · norm_num
    · linarith [weierstrass_prod_ge r hr, show (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (r + 1) by positivity]
  have hq : ((2 ^ (r * r) : Nat) : ℚ) ≤ 4 * ((∏ i : Fin r, (2 ^ r - 2 ^ i.val) : Nat) : ℚ) := by
    rw [hprod_q]
    have hmul := mul_le_mul_of_nonneg_left hweier (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ (r * r))
    push_cast; linarith
  exact_mod_cast hq

open Classical in
private noncomputable def colBasis {n r : Nat} (y : Matrix (Fin n) (Fin n) (ZMod 2))
    (hy : y.rank = r) : Module.Basis (Fin r) (ZMod 2) (LinearMap.range y.mulVecLin) :=
  (Module.finBasis (ZMod 2) (LinearMap.range y.mulVecLin)).reindex (finCongr hy)

open Classical in
private noncomputable def factorA {n r : Nat} (y : Matrix (Fin n) (Fin n) (ZMod 2))
    (hy : y.rank = r) : Matrix (Fin n) (Fin r) (ZMod 2) :=
  fun i k => (colBasis y hy k).1 i

open Classical in
private noncomputable def factorB {n r : Nat} (y : Matrix (Fin n) (Fin n) (ZMod 2))
    (hy : y.rank = r) : Matrix (Fin r) (Fin n) (ZMod 2) :=
  fun k j => (colBasis y hy).repr ⟨fun i => y i j, LinearMap.mem_range.mpr ⟨stdBasisVec j, by
    ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, stdBasisVec,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]⟩⟩ k

open Classical in
private noncomputable def invOfMat {r : Nat} [NeZero r] (g : Matrix (Fin r) (Fin r) (ZMod 2))
    (hli : LinearIndependent (ZMod 2) (fun j i => g i j)) : Matrix (Fin r) (Fin r) (ZMod 2) :=
  letI : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne r))
  let bg : Module.Basis (Fin r) (ZMod 2) (Fin r → ZMod 2) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  bg.toMatrix (Pi.basisFun (ZMod 2) (Fin r))

private theorem rank_eq_count_mul_invMatCard_le (n r : Nat) :
    (Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) => y.rank = r)).card *
        invMatCard r ≤ 2 ^ (2 * n * r) := by
  classical
  by_cases hr0 : r = 0
  · subst hr0
    have hr0_iff : ∀ A : Matrix (Fin n) (Fin n) (ZMod 2), A.rank = 0 ↔ A = 0 := fun A => by
      constructor
      · intro hr
        have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
        ext i j
        have hmem : (fun x => A x j) ∈ LinearMap.range A.mulVecLin :=
          ⟨stdBasisVec j, by
            ext x; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, stdBasisVec,
              mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact congrFun hmem i
      · rintro rfl; exact Matrix.rank_zero
    have hcard1 : (Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) =>
        y.rank = 0)).card = 1 := by
      have heq : Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) => y.rank = 0) =
          {0} := by
        ext y; simp [hr0_iff]
      rw [heq, Finset.card_singleton]
    have hinv1 : invMatCard 0 = 1 := by
      rw [invMatCard_eq, Fin.prod_univ_zero]
    rw [hcard1, hinv1]; simp
  · let _instNz : NeZero r := ⟨hr0⟩
    let _instNe : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hr0)
    have hcard_rhs : Fintype.card (Matrix (Fin n) (Fin r) (ZMod 2) ×
        Matrix (Fin r) (Fin n) (ZMod 2)) = 2 ^ (2 * n * r) := by
      rw [Fintype.card_prod]
      have h1 : Fintype.card (Matrix (Fin n) (Fin r) (ZMod 2)) = 2 ^ (n * r) := by
        change Fintype.card (Fin n → Fin r → ZMod 2) = 2 ^ (n * r)
        simp [ZMod.card, ← pow_mul, mul_comm]
      have h2 : Fintype.card (Matrix (Fin r) (Fin n) (ZMod 2)) = 2 ^ (r * n) := by
        change Fintype.card (Fin r → Fin n → ZMod 2) = 2 ^ (r * n)
        simp [ZMod.card, ← pow_mul, mul_comm]
      rw [h1, h2, ← pow_add]; congr 1; ring
    rw [← hcard_rhs, invMatCard, ← Finset.card_product]
    have hAB : ∀ (y : Matrix (Fin n) (Fin n) (ZMod 2)) (hy : y.rank = r),
        factorA y hy * factorB y hy = y := fun y hy => by
      ext i j
      rw [Matrix.mul_apply]
      dsimp only [factorA, factorB]
      let vj : LinearMap.range y.mulVecLin :=
        ⟨fun i => y i j, LinearMap.mem_range.mpr ⟨stdBasisVec j, by
          ext i'; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, stdBasisVec,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]⟩⟩
      have hsum : (∑ k : Fin r, ((colBasis y hy).repr vj k) • colBasis y hy k) = vj :=
        (colBasis y hy).sum_repr vj
      have hcoord := congrFun (congrArg Subtype.val hsum) i
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hcoord
      simpa [mul_comm] using hcoord
    have hA_inj : ∀ (y : Matrix (Fin n) (Fin n) (ZMod 2)) (hy : y.rank = r)
        (g₁ g₂ : Matrix (Fin r) (Fin r) (ZMod 2)),
        factorA y hy * g₁ = factorA y hy * g₂ → g₁ = g₂ := fun y hy g₁ g₂ heq => by
      ext k j
      have hcol : (∑ x : Fin r, (g₁ x j - g₂ x j) • colBasis y hy x) = 0 := by
        apply Subtype.ext
        ext i
        have h1 := congrFun (congrFun heq i) j
        simp only [Matrix.mul_apply, factorA] at h1
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib, sub_eq_zero]
        simpa [mul_comm] using h1
      have h0 := Fintype.linearIndependent_iff.mp (colBasis y hy).linearIndependent
        (fun x => g₁ x j - g₂ x j) hcol k
      exact sub_eq_zero.mp h0
    have hg_inv : ∀ (g : Matrix (Fin r) (Fin r) (ZMod 2))
        (hli : LinearIndependent (ZMod 2) (fun j i => g i j)),
        g * invOfMat g hli = 1 := fun g hli => by
      let bg : Module.Basis (Fin r) (ZMod 2) (Fin r → ZMod 2) :=
        basisOfLinearIndependentOfCardEqFinrank hli (by simp)
      have hmat : (Pi.basisFun (ZMod 2) (Fin r)).toMatrix bg = g := by
        ext i j
        simp only [Module.Basis.toMatrix_apply, Pi.basisFun_repr, bg,
          coe_basisOfLinearIndependentOfCardEqFinrank]
      change g * bg.toMatrix (Pi.basisFun (ZMod 2) (Fin r)) = 1
      rw [← hmat]
      exact Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun (ZMod 2) (Fin r)) bg
    let mapFn : Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin r) (Fin r) (ZMod 2) →
        Matrix (Fin n) (Fin r) (ZMod 2) × Matrix (Fin r) (Fin n) (ZMod 2) :=
      fun p => if hp : p.1.rank = r ∧ LinearIndependent (ZMod 2) (fun j i => p.2 i j) then
        (factorA p.1 hp.1 * p.2, invOfMat p.2 hp.2 * factorB p.1 hp.1)
      else (0, 0)
    have hmap : ∀ (y : Matrix (Fin n) (Fin n) (ZMod 2)) (g : Matrix (Fin r) (Fin r) (ZMod 2))
        (hy : y.rank = r) (hli : LinearIndependent (ZMod 2) (fun j i => g i j)),
        mapFn (y, g) = (factorA y hy * g, invOfMat g hli * factorB y hy) := fun y g hy hli => by
      dsimp only [mapFn]
      split_ifs with h
      · rfl
      · exact False.elim (h ⟨hy, hli⟩)
    refine Finset.card_le_card_of_injOn mapFn
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun ⟨y₁, g₁⟩ hp₁ ⟨y₂, g₂⟩ hp₂ heq => by
        have hp₁' := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
        have hp₂' := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
        have h1 : y₁.rank = r ∧ LinearIndependent (ZMod 2) (fun j i => g₁ i j) :=
          ⟨(Finset.mem_filter.mp hp₁'.1).2, (Finset.mem_filter.mp hp₁'.2).2⟩
        have h2 : y₂.rank = r ∧ LinearIndependent (ZMod 2) (fun j i => g₂ i j) :=
          ⟨(Finset.mem_filter.mp hp₂'.1).2, (Finset.mem_filter.mp hp₂'.2).2⟩
        rw [hmap y₁ g₁ h1.1 h1.2, hmap y₂ g₂ h2.1 h2.2, Prod.mk.injEq] at heq
        have hy_eq : y₁ = y₂ := by
          calc y₁ = factorA y₁ h1.1 * factorB y₁ h1.1 := (hAB y₁ h1.1).symm
            _ = factorA y₁ h1.1 * (g₁ * invOfMat g₁ h1.2) * factorB y₁ h1.1 := by
                rw [hg_inv g₁ h1.2, Matrix.mul_one]
            _ = (factorA y₁ h1.1 * g₁) * (invOfMat g₁ h1.2 * factorB y₁ h1.1) := by
                simp only [Matrix.mul_assoc]
            _ = (factorA y₂ h2.1 * g₂) * (invOfMat g₂ h2.2 * factorB y₂ h2.1) := by
                rw [heq.1, heq.2]
            _ = factorA y₂ h2.1 * (g₂ * invOfMat g₂ h2.2) * factorB y₂ h2.1 := by
                simp only [Matrix.mul_assoc]
            _ = factorA y₂ h2.1 * factorB y₂ h2.1 := by rw [hg_inv g₂ h2.2, Matrix.mul_one]
            _ = y₂ := hAB y₂ h2.1
        subst hy_eq
        exact Prod.ext rfl (hA_inj y₁ h2.1 g₁ g₂ heq.1))

private theorem two_by_two_rank_counts :
    (Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y.rank = 0)).card = 1 ∧
    (Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y.rank = 1)).card = 9 ∧
    (Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y.rank = 2)).card = 6 := by
  have hr0 : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), A.rank = 0 ↔ A = 0 := fun A => by
    constructor
    · intro hr
      have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
      ext i j
      have hmem : (fun x => A x j) ∈ LinearMap.range A.mulVecLin :=
        ⟨stdBasisVec j, by
          ext x; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, stdBasisVec,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact congrFun hmem i
    · rintro rfl; exact Matrix.rank_zero
  have hr2 : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), A.rank = 2 ↔ A.det ≠ 0 := by
    intro A
    constructor
    · intro hr
      have htop : LinearMap.range A.mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank, Module.finrank_fin_fun] using hr)
      have hsurj : Function.Surjective A.mulVecLin := LinearMap.range_eq_top.mp htop
      have hinj : Function.Injective A.mulVecLin :=
        (Finite.injective_iff_surjective).mpr hsurj
      intro hdet
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      exact hv_ne (hinj (by simpa using hv0))
    · intro hdet
      have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
      have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
      have h2 : 2 ≤ A.rank := by
        calc 2 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).rank := by
              rw [Matrix.rank_one]; simp
          _ = (A * A⁻¹).rank := by rw [hmul]
          _ ≤ A.rank := Matrix.rank_mul_le_left A A⁻¹
      have hle : A.rank ≤ 2 := by simpa using Matrix.rank_le_card_height A
      omega
  have hr1 : ∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), A.rank = 1 ↔ A ≠ 0 ∧ A.det = 0 := by
    intro A
    have hle : A.rank ≤ 2 := by simpa using Matrix.rank_le_card_height A
    constructor
    · intro h1
      refine ⟨fun h0 => by rw [← hr0 A] at h0; omega, ?_⟩
      by_contra hnz
      have h2 := (hr2 A).mpr hnz
      omega
    · rintro ⟨h0, hdet⟩
      have hne0 : A.rank ≠ 0 := fun h => h0 ((hr0 A).mp h)
      have hne2 : A.rank ≠ 2 := fun h => ((hr2 A).mp h) hdet
      omega
  have c0 : (Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y.rank = 0)).card = 1 := by
    have hfil : Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y.rank = 0) =
        Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y = 0) := by
      ext y; simp [hr0]
    rw [hfil]; decide
  have c1 : (Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y.rank = 1)).card = 9 := by
    have hfil : Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y.rank = 1) =
        Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y ≠ 0 ∧ y.det = 0) := by
      ext y; simp [hr1]
    rw [hfil]; decide
  have c2 : (Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y.rank = 2)).card = 6 := by
    have hfil : Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y.rank = 2) =
        Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y.det ≠ 0) := by
      ext y; simp [hr2]
    rw [hfil]; decide
  exact ⟨c0, c1, c2⟩

/-- **BHHKK18 Claim 4.12 (Repaired Rank Distribution & `n = 2` Exact Falsifier):**
1. For every `n` and `r ≤ n`, `Pr_{y ∈ 𝔽₂^{n × n}}[rank(y) = r] ≤ 4 · 2^{-(n-r)^2}` (repairing
   the printed `2^{-(n-r)^2}` bound where `1 / ∏_{j=1}^r (1 - 2^{-j}) > 1` was dropped).
2. Explicit `n = 2` falsification of the un-repaired bound: exact rank counts are
   `{0: 1, 1: 9, 2: 6}` (`9 / 16 > 1 / 2 = 2^{-(2-1)^2}`). -/
theorem bhhkk18_claim_4_12 :
    (∀ (n r : Nat), r ≤ n →
      ((Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) => y.rank = r)).card : ℚ) /
          ((2 : ℚ) ^ (n * n)) ≤
        (4 : ℚ) / ((2 : ℚ) ^ ((n - r) ^ 2))) ∧
    ((Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y.rank = 0)).card = 1 ∧
      (Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y.rank = 1)).card = 9 ∧
      (Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) => y.rank = 2)).card = 6 ∧
      (1 / 2 : ℚ) < ((Finset.univ.filter (fun y : Matrix (Fin 2) (Fin 2) (ZMod 2) =>
          y.rank = 1)).card : ℚ) / ((2 : ℚ) ^ (2 * 2))) := by
  refine ⟨?_, ?_⟩
  · classical
    intro n r hr
    let Fnr := Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) => y.rank = r)
    change (Fnr.card : ℚ) / ((2 : ℚ) ^ (n * n)) ≤ (4 : ℚ) / ((2 : ℚ) ^ ((n - r) ^ 2))
    have hmul : Fnr.card * invMatCard r ≤ 2 ^ (2 * n * r) :=
      rank_eq_count_mul_invMatCard_le n r
    have hweier := two_pow_sq_le_four_invMatCard r
    have hchain : Fnr.card * 2 ^ (r * r) ≤ 4 * 2 ^ (2 * n * r) := by
      calc Fnr.card * 2 ^ (r * r) ≤ Fnr.card * (4 * invMatCard r) :=
              Nat.mul_le_mul_left _ hweier
        _ = 4 * (Fnr.card * invMatCard r) := by ring
        _ ≤ 4 * 2 ^ (2 * n * r) := Nat.mul_le_mul_left 4 hmul
    have hpow_id : (n - r) ^ 2 + 2 * n * r = n * n + r * r := by
      zify [hr]; ring
    have hfinal_nat : Fnr.card * 2 ^ ((n - r) ^ 2) ≤ 4 * 2 ^ (n * n) := by
      have h1 : Fnr.card * 2 ^ (r * r) * 2 ^ ((n - r) ^ 2) ≤
          4 * 2 ^ (2 * n * r) * 2 ^ ((n - r) ^ 2) := Nat.mul_le_mul_right _ hchain
      have h2 : Fnr.card * 2 ^ ((n - r) ^ 2) * 2 ^ (r * r) ≤
          4 * 2 ^ (n * n) * 2 ^ (r * r) := by
        calc Fnr.card * 2 ^ ((n - r) ^ 2) * 2 ^ (r * r)
            = Fnr.card * 2 ^ (r * r) * 2 ^ ((n - r) ^ 2) := by ring
          _ ≤ 4 * 2 ^ (2 * n * r) * 2 ^ ((n - r) ^ 2) := h1
          _ = 4 * 2 ^ ((n - r) ^ 2 + 2 * n * r) := by rw [pow_add]; ring
          _ = 4 * 2 ^ (n * n + r * r) := by rw [hpow_id]
          _ = 4 * 2 ^ (n * n) * 2 ^ (r * r) := by rw [pow_add]; ring
      exact Nat.le_of_mul_le_mul_right h2 (pow_pos (by decide) _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hfinal_nat
  · refine ⟨two_by_two_rank_counts.1, two_by_two_rank_counts.2.1,
      two_by_two_rank_counts.2.2, ?_⟩
    rw [two_by_two_rank_counts.2.1]; norm_num

/-- Exact bias formula for `n × n` binary matrix multiplication `matMulTensor (ZMod 2) n n n`:
`biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) n n n)) = (∑ y, 2 ^ (n * (n - y.rank))) / 2 ^ (2 * n * n)`. -/
theorem matMulTensor_biasQ_eq (n : Nat) :
    biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) n n n)) =
      (∑ y : Matrix (Fin n) (Fin n) (ZMod 2), (2 : ℚ) ^ (n * (n - y.rank))) /
        ((2 : ℚ) ^ (2 * n * n)) := by
  classical
  let eMat : (Fin (n * n) → ZMod 2) ≃ Matrix (Fin n) (Fin n) (ZMod 2) :=
    { toFun := unflattenMat
      invFun := flattenMat
      left_inv := flattenMat_unflattenMat
      right_inv := unflattenMat_flattenMat }
  let splitArg : MArg (ZMod 2) (threeDims (n * n) (n * n) (n * n)) ≃
      (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) ×
        Matrix (Fin n) (Fin n) (ZMod 2) :=
    { toFun := fun arg => ((unflattenMat (arg 0), unflattenMat (arg 1)), unflattenMat (arg 2))
      invFun := fun p m => match m with
        | 0 => flattenMat p.1.1
        | 1 => flattenMat p.1.2
        | 2 => flattenMat p.2
      left_inv := fun arg => by
        funext m; fin_cases m <;> dsimp only [threeDims] <;> exact flattenMat_unflattenMat _
      right_inv := fun ⟨⟨_, _⟩, _⟩ =>
        Prod.ext (Prod.ext (unflattenMat_flattenMat _) (unflattenMat_flattenMat _))
          (unflattenMat_flattenMat _) }
  have heval : ∀ (A B C : Matrix (Fin n) (Fin n) (ZMod 2)),
      evalMTensor (tensor3ToMTensor (matMulTensor (ZMod 2) n n n))
        (splitArg.symm ((A, B), C)) = (A * B * Cᵀ).trace := by
    intro A B C
    rw [← evalTrilinear_matMulTensor_eq_trace A B C]
    dsimp only [evalMTensor, evalTrilinear, tensor3ToMTensor, splitArg, Equiv.coe_fn_symm_mk]
    let eIdx : (∀ m : Fin 3, Fin (threeDims (n * n) (n * n) (n * n) m)) ≃
        Fin (n * n) × Fin (n * n) × Fin (n * n) :=
      { toFun := fun idx => (idx 0, idx 1, idx 2)
        invFun := fun p m => match m with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
        left_inv := fun idx => by funext m; fin_cases m <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← Equiv.sum_comp eIdx.symm]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.prod_univ_three]
    dsimp only [eIdx, Equiv.coe_fn_symm_mk]
    ring
  have htrace_lin : ∀ A B : Matrix (Fin n) (Fin n) (ZMod 2),
      (∑ C : Matrix (Fin n) (Fin n) (ZMod 2), z2Sign (A * B * Cᵀ).trace) =
        if A * B = 0 then (2 : ℤ) ^ (n * n) else 0 := by
    intro A B
    let L : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun C => (A * B * Cᵀ).trace
        map_add' := fun C₁ C₂ => by rw [Matrix.transpose_add, Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c C => by
          rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
    have hL0 : L = 0 ↔ A * B = 0 := by
      constructor
      · intro h0
        ext i₀ j₀
        let E0 : Matrix (Fin n) (Fin n) (ZMod 2) :=
          fun i j => if i = i₀ ∧ j = j₀ then 1 else 0
        have hval := congrFun (congrArg DFunLike.coe h0) E0
        have htr : L E0 = (A * B) i₀ j₀ := by
          change (∑ i : Fin n, ((A * B) * E0ᵀ) i i) = (A * B) i₀ j₀
          have hrow : ∀ i : Fin n, ((A * B) * E0ᵀ) i i =
              if i = i₀ then (A * B) i₀ j₀ else 0 := fun i => by
            rw [Matrix.mul_apply]
            by_cases hi : i = i₀
            · subst hi
              rw [Finset.sum_eq_single j₀]
              · dsimp only [Matrix.transpose, E0]; simp
              · intro j _ hne; dsimp only [Matrix.transpose, E0]; simp [hne]
              · intro h; exact absurd (Finset.mem_univ j₀) h
            · simp only [hi, ↓reduceIte]
              refine Finset.sum_eq_zero fun j _ => ?_
              dsimp only [Matrix.transpose, E0]; simp [hi]
          rw [Finset.sum_congr rfl fun i _ => hrow i]
          simp
        simpa [htr] using hval
      · intro h0; ext; simp [L, h0]
    change (∑ C, z2Sign (L C)) = _
    rw [sum_z2Sign_linearForm_eq, hL0]
    have hcardC : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) = 2 ^ (n * n) := by
      change Fintype.card (Fin n → Fin n → ZMod 2) = 2 ^ (n * n)
      simp [ZMod.card, ← pow_mul]
    simp [hcardC]
  have hfib_y : ∀ y : Matrix (Fin n) (Fin n) (ZMod 2),
      (Finset.univ.filter (fun x : Matrix (Fin n) (Fin n) (ZMod 2) => x * y = 0)).card =
        2 ^ (n * (n - y.rank)) := by
    intro y
    have hker : ∀ x : Matrix (Fin n) (Fin n) (ZMod 2),
        x * y = 0 ↔ ∀ i : Fin n, yᵀ.mulVec (x i) = 0 := fun x => by
      constructor
      · intro hxy i
        ext j
        have h1 := congrFun (congrFun hxy i) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h1
      · intro hrow
        ext i j
        have h1 := congrFun (hrow i) j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h1
    have hbij : (Finset.univ.filter (fun x : Matrix (Fin n) (Fin n) (ZMod 2) => x * y = 0)).card =
        Fintype.card (Fin n → LinearMap.ker yᵀ.mulVecLin) := by
      refine Finset.card_bij
        (fun x hx i => ⟨x i, LinearMap.mem_ker.mpr ((hker x).mp (Finset.mem_filter.mp hx).2 i)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => by ext i j; exact congrFun (congrArg Subtype.val (congrFun h i)) j)
        (fun f _ => ⟨fun i => (f i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hker _).mpr fun i => LinearMap.mem_ker.mp (f i).2⟩, rfl⟩)
    have hfr : Module.finrank (ZMod 2) (LinearMap.ker yᵀ.mulVecLin) = n - y.rank := by
      have hnull := LinearMap.finrank_range_add_finrank_ker yᵀ.mulVecLin
      have hdom : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n :=
        Module.finrank_fin_fun (ZMod 2)
      have hr : Module.finrank (ZMod 2) (LinearMap.range yᵀ.mulVecLin) = yᵀ.rank := rfl
      rw [hdom, hr, Matrix.rank_transpose] at hnull
      have hle : y.rank ≤ n := by simpa using Matrix.rank_le_card_height y
      omega
    have hcardK : Fintype.card (LinearMap.ker yᵀ.mulVecLin) = 2 ^ (n - y.rank) := by
      have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker yᵀ.mulVecLin)
      rwa [ZMod.card, hfr] at hc
    rw [hbij, Fintype.card_fun, Fintype.card_fin, hcardK, ← pow_mul, mul_comm (n - y.rank) n]
  have hsum_tot : (∑ arg : MArg (ZMod 2) (threeDims (n * n) (n * n) (n * n)),
        z2Sign (evalMTensor (tensor3ToMTensor (matMulTensor (ZMod 2) n n n)) arg)) =
      (∑ y : Matrix (Fin n) (Fin n) (ZMod 2), (2 : ℤ) ^ (n * (n - y.rank))) *
        ((2 : ℤ) ^ (n * n)) := by
    rw [← Equiv.sum_comp splitArg.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have h1 : (∑ x : Matrix (Fin n) (Fin n) (ZMod 2),
          ∑ y : Matrix (Fin n) (Fin n) (ZMod 2),
          ∑ z : Matrix (Fin n) (Fin n) (ZMod 2),
            z2Sign (evalMTensor (tensor3ToMTensor (matMulTensor (ZMod 2) n n n))
              (splitArg.symm ((x, y), z)))) =
        ∑ y : Matrix (Fin n) (Fin n) (ZMod 2), ∑ x : Matrix (Fin n) (Fin n) (ZMod 2),
          if x * y = 0 then (2 : ℤ) ^ (n * n) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_congr rfl fun z _ => congrArg z2Sign (heval x y z)]
      exact htrace_lin x y
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hfib_y y]
    push_cast; rfl
  have hcard_dom : (Fintype.card (MArg (ZMod 2) (threeDims (n * n) (n * n) (n * n))) : ℚ) =
      (2 : ℚ) ^ (3 * (n * n)) := by
    rw [card_mArg_eq, Fin.sum_univ_three]
    simp [threeDims]
    rw [show n * n + n * n + n * n = 3 * (n * n) by ring]
  rw [← fnBiasQ_evalMTensor_eq_biasQ]
  dsimp only [fnBiasQ]
  rw [hcard_dom]
  have hsum_q : (∑ x : MArg (ZMod 2) (threeDims (n * n) (n * n) (n * n)),
        (z2Sign (evalMTensor (tensor3ToMTensor (matMulTensor (ZMod 2) n n n)) x) : ℚ)) =
      (∑ y : Matrix (Fin n) (Fin n) (ZMod 2), (2 : ℚ) ^ (n * (n - y.rank))) *
        ((2 : ℚ) ^ (n * n)) := by
    exact_mod_cast hsum_tot
  rw [hsum_q]
  have hexp : (2 : ℚ) ^ (3 * (n * n)) = (2 : ℚ) ^ (2 * n * n) * (2 : ℚ) ^ (n * n) := by
    rw [← pow_add]; congr 1; ring
  rw [hexp]; field_simp

/-- **BHHKK18 Lemma 4.10 (Repaired `M_n` Bias Upper Bound & `n = 1` Falsifier):**
1. For every `n ≥ 1`, `biasQ (M_n) ^ 4 * 2^{3 n^2} ≤ (4n + 1)^4` (equivalently
   `bias(M_n) ≤ (4n + 1) · 2^{-3n^2/4}` in `ℝ`), repairing the printed `n · 2^{-3n^2/4}` bound.
2. Explicit `n = 1` falsification of `n · 2^{-3n^2/4}`: `biasQ (M_1) = 3 / 4 > 2^{-3/4}`. -/
theorem bhhkk18_lemma_4_10 :
    (∀ n : Nat, 1 ≤ n →
      (biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) n n n))) ^ 4 * (2 : ℚ) ^ (3 * n * n) ≤
        ((4 * n + 1 : ℚ)) ^ 4 ∧
      (biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) n n n)) : ℝ) ≤
        ((4 * n + 1 : ℝ)) * (2 : ℝ) ^ (-(3 * ((n : ℝ) ^ 2) / 4))) ∧
    (biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) 1 1 1)) = 3 / 4 ∧
      ((1 : ℝ) * (2 : ℝ) ^ (-(3 * ((1 : ℝ) ^ 2) / 4))) <
        (biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) 1 1 1)) : ℝ)) := by
  classical
  have hpart1 : ∀ n : Nat, 1 ≤ n →
      (biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) n n n))) ^ 4 * (2 : ℚ) ^ (3 * n * n) ≤
        ((4 * n + 1 : ℚ)) ^ 4 ∧
      (biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) n n n)) : ℝ) ≤
        ((4 * n + 1 : ℝ)) * (2 : ℝ) ^ (-(3 * ((n : ℝ) ^ 2) / 4)) := by
    intro n _hn
    have hfib : (∑ y : Matrix (Fin n) (Fin n) (ZMod 2), (2 : ℚ) ^ (n * (n - y.rank))) =
        ∑ r ∈ Finset.range (n + 1),
          ((Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) => y.rank = r)).card : ℚ) *
            (2 : ℚ) ^ (n * (n - r)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
        (g := fun y : Matrix (Fin n) (Fin n) (ZMod 2) => y.rank)
        (fun y _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
          simpa using Matrix.rank_le_card_height y)))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2],
        Finset.sum_const, nsmul_eq_mul]
    have hterm_lt : ∀ r ∈ Finset.range n,
        (((Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) =>
            y.rank = r)).card : ℚ) * (2 : ℚ) ^ (n * (n - r))) / ((2 : ℚ) ^ (2 * n * n)) ≤
          4 * ((2 : ℚ) ^ (n * n) / ((2 : ℚ) ^ ((n - r) ^ 2 + n * r))) := by
      intro r hr
      have hrn : r < n := Finset.mem_range.mp hr
      have h412 := bhhkk18_claim_4_12.1 n r hrn.le
      have hexp : (2 : ℚ) ^ (2 * n * n) = (2 : ℚ) ^ (n * n) * (2 : ℚ) ^ (n * n) := by
        rw [← pow_add]; congr 1; ring
      have hexp2 : (2 : ℚ) ^ (n * (n - r)) / (2 : ℚ) ^ (n * n) = 1 / (2 : ℚ) ^ (n * r) := by
        have hnn : n * n = n * (n - r) + n * r := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hrn.le]
        rw [hnn, pow_add]; field_simp
      calc (((Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) =>
              y.rank = r)).card : ℚ) * (2 : ℚ) ^ (n * (n - r))) / ((2 : ℚ) ^ (2 * n * n))
          = (((Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) =>
                y.rank = r)).card : ℚ) / (2 : ℚ) ^ (n * n)) *
              ((2 : ℚ) ^ (n * (n - r)) / (2 : ℚ) ^ (n * n)) := by rw [hexp]; ring
        _ ≤ ((4 : ℚ) / (2 : ℚ) ^ ((n - r) ^ 2)) * (1 / (2 : ℚ) ^ (n * r)) := by
              rw [hexp2]
              exact mul_le_mul_of_nonneg_right h412 (by positivity)
        _ = 4 * (1 / (2 : ℚ) ^ ((n - r) ^ 2 + n * r)) := by rw [pow_add]; ring
        _ ≤ 4 * ((2 : ℚ) ^ (n * n) / ((2 : ℚ) ^ ((n - r) ^ 2 + n * r))) := by
              have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ (n * n) :=
                one_le_pow₀ (by norm_num)
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
                (by simpa [one_mul] using h1)
    have hsplit_r : ∀ r : Nat, r ≤ n →
        (3 * (n * n) ≤ 4 * ((n - r) ^ 2 + n * r)) := fun r hr => by
      zify [hr]
      have hsq : (0 : ℤ) ≤ ((n : ℤ) - 2 * (r : ℤ)) ^ 2 := sq_nonneg _
      nlinarith
    have h4pow : ∀ r ∈ Finset.range n,
        ((((Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) =>
            y.rank = r)).card : ℚ) * (2 : ℚ) ^ (n * (n - r))) / ((2 : ℚ) ^ (2 * n * n))) ^ 4 *
          (2 : ℚ) ^ (3 * n * n) ≤ 4 ^ 4 := by
      intro r hr
      have hrn : r < n := Finset.mem_range.mp hr
      have h412 := bhhkk18_claim_4_12.1 n r hrn.le
      have hratio : ((((Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) =>
              y.rank = r)).card : ℚ) * (2 : ℚ) ^ (n * (n - r))) / ((2 : ℚ) ^ (2 * n * n))) ≤
          (4 : ℚ) / (2 : ℚ) ^ ((n - r) ^ 2 + n * r) := by
        have hexp : (2 : ℚ) ^ (2 * n * n) = (2 : ℚ) ^ (n * n) * (2 : ℚ) ^ (n * n) := by
          rw [← pow_add]; congr 1; ring
        have hnn : n * n = n * (n - r) + n * r := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hrn.le]
        rw [hexp]
        calc (((Finset.univ.filter _).card : ℚ) * (2 : ℚ) ^ (n * (n - r))) /
              ((2 : ℚ) ^ (n * n) * (2 : ℚ) ^ (n * n))
            = (((Finset.univ.filter _).card : ℚ) / (2 : ℚ) ^ (n * n)) *
                ((2 : ℚ) ^ (n * (n - r)) / (2 : ℚ) ^ (n * n)) := by ring
          _ ≤ ((4 : ℚ) / (2 : ℚ) ^ ((n - r) ^ 2)) * ((2 : ℚ) ^ (n * (n - r)) / (2 : ℚ) ^ (n * n)) :=
              mul_le_mul_of_nonneg_right h412 (by positivity)
          _ = (4 : ℚ) / (2 : ℚ) ^ ((n - r) ^ 2 + n * r) := by
              conv_lhs => rw [hnn, pow_add]
              rw [pow_add]; field_simp
      have hp4 : ((((Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) =>
            y.rank = r)).card : ℚ) * (2 : ℚ) ^ (n * (n - r))) / ((2 : ℚ) ^ (2 * n * n))) ^ 4 ≤
          (4 : ℚ) ^ 4 / (2 : ℚ) ^ (4 * ((n - r) ^ 2 + n * r)) := by
        have hp := pow_le_pow_left₀ (by positivity) hratio 4
        simpa [div_pow, ← pow_mul, mul_comm 4] using hp
      have h2le : (2 : ℚ) ^ (3 * n * n) ≤ (2 : ℚ) ^ (4 * ((n - r) ^ 2 + n * r)) := by
        have hnat := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by
          simpa [mul_assoc] using hsplit_r r hrn.le)
        rw [mul_assoc 3 n n]
        exact_mod_cast hnat
      calc _ ≤ ((4 : ℚ) ^ 4 / (2 : ℚ) ^ (4 * ((n - r) ^ 2 + n * r))) * (2 : ℚ) ^ (3 * n * n) :=
              mul_le_mul_of_nonneg_right hp4 (by positivity)
        _ ≤ ((4 : ℚ) ^ 4 / (2 : ℚ) ^ (4 * ((n - r) ^ 2 + n * r))) *
              (2 : ℚ) ^ (4 * ((n - r) ^ 2 + n * r)) :=
            mul_le_mul_of_nonneg_left h2le (by positivity)
        _ = 4 ^ 4 := by field_simp
    have hn_term :
        ((((Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) =>
            y.rank = n)).card : ℚ) * (2 : ℚ) ^ (n * (n - n))) / ((2 : ℚ) ^ (2 * n * n))) ^ 4 *
          (2 : ℚ) ^ (3 * n * n) ≤ 1 := by
      have hle1 : (((Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) =>
            y.rank = n)).card : ℚ) * (2 : ℚ) ^ (n * (n - n))) / ((2 : ℚ) ^ (2 * n * n)) ≤
          1 / (2 : ℚ) ^ (n * n) := by
        have hcard_le : (Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) =>
              y.rank = n)).card ≤ 2 ^ (n * n) := by
          have hc := Finset.card_filter_le (Finset.univ : Finset (Matrix (Fin n) (Fin n) (ZMod 2)))
            (fun y => y.rank = n)
          have hcm : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) = 2 ^ (n * n) := by
            change Fintype.card (Fin n → Fin n → ZMod 2) = 2 ^ (n * n)
            simp [ZMod.card, ← pow_mul]
          simpa [Finset.card_univ, hcm] using hc
        have hq : ((Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) =>
            y.rank = n)).card : ℚ) ≤ (2 : ℚ) ^ (n * n) := by exact_mod_cast hcard_le
        rw [Nat.sub_self, Nat.mul_zero, pow_zero, mul_one]
        have hexp : (2 : ℚ) ^ (2 * n * n) = (2 : ℚ) ^ (n * n) * (2 : ℚ) ^ (n * n) := by
          rw [← pow_add]; congr 1; ring
        rw [hexp, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℚ) ≤ (2 : ℚ) ^ (n * n) by positivity]
      have hp := pow_le_pow_left₀ (by positivity) hle1 4
      have h4le : (1 / (2 : ℚ) ^ (n * n)) ^ 4 * (2 : ℚ) ^ (3 * n * n) ≤ 1 := by
        rw [div_pow, one_pow, ← pow_mul, mul_comm (n * n) 4]
        have hexp_le : 3 * n * n ≤ 4 * (n * n) := by nlinarith
        have h2le : (2 : ℚ) ^ (3 * n * n) ≤ (2 : ℚ) ^ (4 * (n * n)) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp_le
        calc (1 / (2 : ℚ) ^ (4 * (n * n))) * (2 : ℚ) ^ (3 * n * n)
            ≤ (1 / (2 : ℚ) ^ (4 * (n * n))) * (2 : ℚ) ^ (4 * (n * n)) :=
                mul_le_mul_of_nonneg_left h2le (by positivity)
          _ = 1 := by field_simp
      exact le_trans (mul_le_mul_of_nonneg_right hp (by positivity)) h4le
    have hbias_r : (biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) n n n)) : ℝ) ≤
        ((4 * n + 1 : ℝ)) * (2 : ℝ) ^ (-(3 * ((n : ℝ) ^ 2) / 4)) := by
      let b_r := fun r : Nat =>
        (((Finset.univ.filter (fun y : Matrix (Fin n) (Fin n) (ZMod 2) =>
            y.rank = r)).card : ℚ) * (2 : ℚ) ^ (n * (n - r))) / ((2 : ℚ) ^ (2 * n * n))
      have hsum_b : biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) n n n)) =
          ∑ r ∈ Finset.range (n + 1), b_r r := by
        rw [matMulTensor_biasQ_eq, hfib, Finset.sum_div]
      have h3nn : (3 * ((n : ℝ) ^ 2)) = ((3 * n * n : Nat) : ℝ) := by push_cast; ring
      have hterm_r : ∀ r ∈ Finset.range n,
          (b_r r : ℝ) ≤ 4 * (2 : ℝ) ^ (-(3 * ((n : ℝ) ^ 2) / 4)) := fun r hr => by
        have hpq := h4pow r hr
        have hpr : ((b_r r : ℝ) ^ 4) * (2 : ℝ) ^ (3 * ((n : ℝ) ^ 2)) ≤ (4 : ℝ) ^ 4 := by
          have hr_q : ((b_r r : ℝ) ^ 4) * ((2 : ℚ) ^ (3 * n * n) : ℝ) ≤ ((4 : ℚ) ^ 4 : ℝ) := by
            dsimp only [b_r]
            exact_mod_cast hpq
          push_cast at hr_q
          rwa [h3nn, Real.rpow_natCast]
        have hpow4 : (b_r r : ℝ) ^ 4 ≤ (4 * (2 : ℝ) ^ (-(3 * ((n : ℝ) ^ 2) / 4))) ^ 4 := by
          rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
          have hexp_eq : -(3 * (n : ℝ) ^ 2 / 4) * (4 : Nat) = -(3 * (n : ℝ) ^ 2) := by
            push_cast; ring
          rw [hexp_eq, Real.rpow_neg (by positivity)]
          rw [le_mul_inv_iff₀ (by positivity)]
          exact hpr
        by_contra hlt
        push Not at hlt
        have hlt4 := pow_lt_pow_left₀ hlt (by positivity) (by decide : 4 ≠ 0)
        linarith
      have hterm_n : (b_r n : ℝ) ≤ (2 : ℝ) ^ (-(3 * ((n : ℝ) ^ 2) / 4)) := by
        have hpr : ((b_r n : ℝ) ^ 4) * (2 : ℝ) ^ (3 * ((n : ℝ) ^ 2)) ≤ (1 : ℝ) ^ 4 := by
          have hr_q : ((b_r n : ℝ) ^ 4) * ((2 : ℚ) ^ (3 * n * n) : ℝ) ≤ (1 : ℝ) := by
            dsimp only [b_r]
            exact_mod_cast hn_term
          push_cast at hr_q
          rw [h3nn, Real.rpow_natCast]
          simpa using hr_q
        have hpow4 : (b_r n : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (-(3 * ((n : ℝ) ^ 2) / 4))) ^ 4 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
          have hexp_eq : -(3 * (n : ℝ) ^ 2 / 4) * (4 : Nat) = -(3 * (n : ℝ) ^ 2) := by
            push_cast; ring
          rw [hexp_eq, Real.rpow_neg (by positivity), ← one_div, le_div_iff₀ (by positivity)]
          simpa using hpr
        by_contra hlt
        push Not at hlt
        have hlt4 := pow_lt_pow_left₀ hlt (by positivity) (by decide : 4 ≠ 0)
        linarith
      rw [hsum_b]
      push_cast
      rw [Finset.sum_range_succ]
      have hs1 : ∑ r ∈ Finset.range n, (b_r r : ℝ) ≤
          ∑ _r ∈ Finset.range n, 4 * (2 : ℝ) ^ (-(3 * ((n : ℝ) ^ 2) / 4)) :=
        Finset.sum_le_sum hterm_r
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs1
      linarith
    have hbias_q : (biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) n n n))) ^ 4 *
        (2 : ℚ) ^ (3 * n * n) ≤ ((4 * n + 1 : ℚ)) ^ 4 := by
      have hr4 := pow_le_pow_left₀ (by
        have hpos : 0 ≤ biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) n n n)) := by
          rw [matMulTensor_biasQ_eq]
          exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        exact_mod_cast hpos) hbias_r 4
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)] at hr4
      have hexp_eq : -(3 * (n : ℝ) ^ 2 / 4) * (4 : Nat) = -(3 * (n : ℝ) ^ 2) := by
        push_cast; ring
      rw [hexp_eq, Real.rpow_neg (by positivity)] at hr4
      have hr4_mul := mul_le_mul_of_nonneg_right hr4 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * (n : ℝ) ^ 2))
      have hr4' : ((biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) n n n)) : ℝ) ^ 4) *
          (2 : ℝ) ^ (3 * (n : ℝ) ^ 2) ≤ (4 * (n : ℝ) + 1) ^ 4 := by
        calc _ ≤ (4 * (n : ℝ) + 1) ^ 4 * ((2 : ℝ) ^ (3 * (n : ℝ) ^ 2))⁻¹ *
              (2 : ℝ) ^ (3 * (n : ℝ) ^ 2) := hr4_mul
          _ = (4 * (n : ℝ) + 1) ^ 4 := by
              rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      have h3nn : (3 * ((n : ℝ) ^ 2)) = ((3 * n * n : Nat) : ℝ) := by push_cast; ring
      rw [h3nn, Real.rpow_natCast] at hr4'
      have hq_cast : ((biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) n n n)) ^ 4 *
            (2 : ℚ) ^ (3 * n * n) : ℚ) : ℝ) ≤ (((4 * n + 1 : ℚ) ^ 4 : ℚ) : ℝ) := by
        push_cast; exact hr4'
      exact_mod_cast hq_cast
    exact ⟨hbias_q, hbias_r⟩
  refine ⟨hpart1, ?_⟩
  have h1_val : biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) 1 1 1)) = 3 / 4 := by
    rw [matMulTensor_biasQ_eq 1]
    have hsum1 : (∑ y : Matrix (Fin 1) (Fin 1) (ZMod 2), (2 : ℚ) ^ (1 * (1 - y.rank))) = 3 := by
      let y0 : Matrix (Fin 1) (Fin 1) (ZMod 2) := fun _ _ => 0
      let y1 : Matrix (Fin 1) (Fin 1) (ZMod 2) := fun _ _ => 1
      have huniv : (Finset.univ : Finset (Matrix (Fin 1) (Fin 1) (ZMod 2))) = {y0, y1} := by
        ext y; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases zmod2_eq_zero_or_one (y 0 0) with h | h
        · left; ext i j; fin_cases i; fin_cases j; exact h
        · right; ext i j; fin_cases i; fin_cases j; exact h
      have hne : y0 ≠ y1 := fun h => by
        have := congrFun (congrFun h 0) 0; simp [y0, y1] at this
      have hr0 : y0.rank = 0 := Matrix.rank_zero
      have hr1 : y1.rank = 1 := by
        rw [(show y1 = 1 by ext i j; fin_cases i; fin_cases j; rfl), Matrix.rank_one]
        simp
      rw [huniv, Finset.sum_pair hne, hr0, hr1]; norm_num
    rw [hsum1]; norm_num
  refine ⟨h1_val, ?_⟩
  rw [h1_val]
  have hpow : ((2 : ℝ) ^ (-(3 * ((1 : ℝ) ^ 2) / 4))) ^ 4 < ((3 / 4 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
    have hexp : -(3 * ((1 : ℝ) ^ 2) / 4) * (4 : Nat) = (-3 : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg (by norm_num)]
    norm_num
  by_contra hge
  push Not at hge
  have hge4 := pow_le_pow_left₀ (by norm_num) hge 4
  linarith

private theorem matMul_n_ge_49_poly (n : Nat) (hn : 49 ≤ n) : (4 * n + 1) ^ 5 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hk1 : (4 * (k + 1) + 1) ^ 5 ≤ 2 * (4 * k + 1) ^ 5 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        have : 2 * (4 * (49 + m) + 1) ^ 5 = (4 * (49 + m + 1) + 1) ^ 5 +
            (265338160513 + 27600723220 * m + 1147223200 * m ^ 2 + 23818880 * m ^ 3 +
              247040 * m ^ 4 + 1024 * m ^ 5) := by
          ring
        omega
      calc (4 * (k + 1) + 1) ^ 5 ≤ 2 * (4 * k + 1) ^ 5 := hk1
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ']

private theorem pow_mul_pow_lt {a b k e m : Nat} (hm : m ≠ 0)
    (h1 : a ^ k < 2 ^ e) (h2 : e * m ≤ b) :
    a ^ (k * m) < 2 ^ b := by
  calc a ^ (k * m) = (a ^ k) ^ m := pow_mul a k m
    _ < (2 ^ e) ^ m := Nat.pow_lt_pow_left h1 hm
    _ = 2 ^ (e * m) := (pow_mul 2 e m).symm
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h2

private theorem pow_le_pow_mul_lt {a c b k e m : Nat} (hm : m ≠ 0)
    (hac : a ≤ c) (h1 : c ^ k < 2 ^ e) (h2 : e * m ≤ b) :
    a ^ (k * m) < 2 ^ b :=
  lt_of_le_of_lt (Nat.pow_le_pow_left hac (k * m)) (pow_mul_pow_lt hm h1 h2)

private theorem pow_le_mul_pow_lt {a b k e m : Nat}
    (h1 : a ^ k ≤ 2 ^ e) (h2 : e * m < b) :
    a ^ (k * m) < 2 ^ b := by
  calc a ^ (k * m) = (a ^ k) ^ m := pow_mul a k m
    _ ≤ (2 ^ e) ^ m := Nat.pow_le_pow_left h1 m
    _ = 2 ^ (e * m) := (pow_mul 2 e m).symm
    _ < 2 ^ b := Nat.pow_lt_pow_right (by decide : 1 < 2) h2

private theorem bhhkk18_thm_4_11_universal_step (n t : Nat) (hn50 : 50 ≤ n)
    (ht_lt : 5 * t < 9 * n * n) :
    (4 * n + 1 : ℚ) ^ 2660 < (2 : ℚ) ^ (3 * 665 * (n * n) - 4 * 276 * t) := by
  have h9nn : 9 * n * n = 9 * (n * n) := by ring
  rw [h9nn] at ht_lt
  have hnat : (4 * n + 1) ^ 2660 < 2 ^ (3 * 665 * (n * n) - 4 * 276 * t) := by
    have hcases : n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨
        (55 ≤ n ∧ n ≤ 59) ∨ (60 ≤ n ∧ n ≤ 67) ∨ 68 ≤ n := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | ⟨h55, h59⟩ | ⟨h60, h67⟩ | h68
    · have ht50 : t ≤ 4499 := by omega
      rw [show (2660 : Nat) = 20 * 133 by decide]
      exact pow_mul_pow_lt (by decide : 133 ≠ 0)
        (by decide : (4 * 50 + 1) ^ 20 < 2 ^ 154) (by omega)
    · have ht51 : t ≤ 4681 := by omega
      rw [show (2660 : Nat) = 20 * 133 by decide]
      exact pow_mul_pow_lt (by decide : 133 ≠ 0)
        (by decide : (4 * 51 + 1) ^ 20 < 2 ^ 154) (by omega)
    · have ht52 : t ≤ 4867 := by omega
      rw [show (2660 : Nat) = 20 * 133 by decide]
      exact pow_mul_pow_lt (by decide : 133 ≠ 0)
        (by decide : (4 * 52 + 1) ^ 20 < 2 ^ 155) (by omega)
    · have ht53 : t ≤ 5056 := by omega
      rw [show (2660 : Nat) = 20 * 133 by decide]
      exact pow_mul_pow_lt (by decide : 133 ≠ 0)
        (by decide : (4 * 53 + 1) ^ 20 < 2 ^ 155) (by omega)
    · have ht54 : t ≤ 5248 := by omega
      rw [show (2660 : Nat) = 20 * 133 by decide]
      exact pow_mul_pow_lt (by decide : 133 ≠ 0)
        (by decide : (4 * 54 + 1) ^ 20 < 2 ^ 156) (by omega)
    · have hbase : 4 * n + 1 ≤ 4 * 59 + 1 := by omega
      have hn2 : 55 * 55 ≤ n * n := Nat.mul_le_mul h55 h55
      rw [show (2660 : Nat) = 20 * 133 by decide]
      exact pow_le_pow_mul_lt (by decide : 133 ≠ 0) hbase
        (by decide : (4 * 59 + 1) ^ 20 < 2 ^ 158) (by omega)
    · have hbase : 4 * n + 1 ≤ 4 * 67 + 1 := by omega
      have hn2 : 60 * 60 ≤ n * n := Nat.mul_le_mul h60 h60
      rw [show (2660 : Nat) = 20 * 133 by decide]
      exact pow_le_pow_mul_lt (by decide : 133 ≠ 0) hbase
        (by decide : (4 * 67 + 1) ^ 20 < 2 ^ 162) (by omega)
    · have hpow5 := matMul_n_ge_49_poly n (by omega)
      have hexp_strict : n * 532 < 3 * 665 * (n * n) - 4 * 276 * t := by
        have h1 : 2660 * n + 5 ≤ 39 * (n * n) + 1104 := by nlinarith
        omega
      rw [show (2660 : Nat) = 5 * 532 by decide]
      exact pow_le_mul_pow_lt hpow5 hexp_strict
  exact_mod_cast hnat

/-- **BHHKK18 Theorem 4.11 (Repaired Matrix Multiplication Tensor Rank Lower Bound):**
1. For every `n ≥ 1`, letting `t := bilinearRank (matMulTensor (ZMod 2) n n n)`,
   `3^{4t} · 2^{3 n^2} ≤ (4n + 1)^4 · 4^{4t}` and
   `((3/4) n^2 log 2 - log (4n + 1)) / log (4/3) ≤ t`.
2. Repaired universal `1.8 n^2` bound: for every `n ≥ 50`, `9 n^2 ≤ 5 t` (hence `(1.8 : ℝ) n^2 ≤ t`).
3. Explicit small-`n` falsifications of the un-repaired `1.8 n^2` claim at `n = 1` (`1 < 1.8`) and
   `n = 2` (`7 < 7.2` via `HK71TwoByTwoRankSevenTheorem.hk71_zmod2_exact_rank_seven`). -/
theorem bhhkk18_theorem_4_11 :
    (∀ n : Nat, 1 ≤ n →
      3 ^ (4 * bilinearRank (matMulTensor (ZMod 2) n n n)) * 2 ^ (3 * n * n) ≤
        (4 * n + 1) ^ 4 * 4 ^ (4 * bilinearRank (matMulTensor (ZMod 2) n n n)) ∧
      ((3 * ((n : ℝ) ^ 2) * Real.log 2 / 4 - Real.log (4 * n + 1 : ℝ)) / Real.log (4 / 3) ≤
        (bilinearRank (matMulTensor (ZMod 2) n n n) : ℝ))) ∧
    (∀ n : Nat, 50 ≤ n →
      9 * n * n ≤ 5 * bilinearRank (matMulTensor (ZMod 2) n n n) ∧
      (1.8 : ℝ) * ((n : ℝ) ^ 2) ≤ (bilinearRank (matMulTensor (ZMod 2) n n n) : ℝ)) ∧
    (bilinearRank (matMulTensor (ZMod 2) 1 1 1) = 1 ∧
      (bilinearRank (matMulTensor (ZMod 2) 1 1 1) : ℝ) < (1.8 : ℝ) * ((1 : ℝ) ^ 2)) ∧
    (bilinearRank (matMulTensor (ZMod 2) 2 2 2) = 7 ∧
      (bilinearRank (matMulTensor (ZMod 2) 2 2 2) : ℝ) < (1.8 : ℝ) * ((2 : ℝ) ^ 2)) := by
  have hpart1 : ∀ n : Nat, 1 ≤ n →
      3 ^ (4 * bilinearRank (matMulTensor (ZMod 2) n n n)) * 2 ^ (3 * n * n) ≤
        (4 * n + 1) ^ 4 * 4 ^ (4 * bilinearRank (matMulTensor (ZMod 2) n n n)) ∧
      ((3 * ((n : ℝ) ^ 2) * Real.log 2 / 4 - Real.log (4 * n + 1 : ℝ)) / Real.log (4 / 3) ≤
        (bilinearRank (matMulTensor (ZMod 2) n n n) : ℝ)) := by
    intro n hn
    set t := bilinearRank (matMulTensor (ZMod 2) n n n)
    have h45 := bhhkk18_corollary_4_5_bilinearRank (matMulTensor (ZMod 2) n n n)
    have h410 := bhhkk18_lemma_4_10.1 n hn
    have hq_pow : (3 / 4 : ℚ) ^ (4 * t) * (2 : ℚ) ^ (3 * n * n) ≤ ((4 * n + 1 : ℚ)) ^ 4 := by
      have hp4 := pow_le_pow_left₀ (by positivity) h45 4
      rw [← pow_mul, mul_comm t 4] at hp4
      exact le_trans (mul_le_mul_of_nonneg_right hp4 (by positivity)) h410.1
    have hnat : 3 ^ (4 * t) * 2 ^ (3 * n * n) ≤ (4 * n + 1) ^ 4 * 4 ^ (4 * t) := by
      rw [div_pow] at hq_pow
      have hdiv : ((3 : ℚ) ^ (4 * t) * (2 : ℚ) ^ (3 * n * n)) / ((4 : ℚ) ^ (4 * t)) ≤
          ((4 * n + 1 : ℚ)) ^ 4 := by
        simpa [div_mul_eq_mul_div] using hq_pow
      rw [div_le_iff₀ (by positivity)] at hdiv
      exact_mod_cast hdiv
    have hr_ineq : (2 : ℝ) ^ (3 * ((n : ℝ) ^ 2) / 4) ≤
        ((4 * n + 1 : ℝ)) * ((4 / 3 : ℝ) ^ t) := by
      have h1 : (3 / 4 : ℝ) ^ t ≤ ((4 * n + 1 : ℝ)) * (2 : ℝ) ^ (-(3 * ((n : ℝ) ^ 2) / 4)) := by
        have hc : ((3 / 4 : ℚ) ^ t : ℝ) ≤
            (biasQ (tensor3ToMTensor (matMulTensor (ZMod 2) n n n)) : ℝ) := by exact_mod_cast h45
        push_cast at hc
        exact hc.trans h410.2
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ t)
      have h3 : (4 / 3 : ℝ) ^ t * (3 / 4 : ℝ) ^ t = 1 := by rw [← mul_pow]; norm_num
      rw [h3] at h2
      have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 * ((n : ℝ) ^ 2) / 4))
      rw [one_mul, mul_assoc, mul_assoc] at h4
      have h2m : (2 : ℝ) ^ (-(3 * ((n : ℝ) ^ 2) / 4)) * (2 : ℝ) ^ (3 * ((n : ℝ) ^ 2) / 4) = 1 := by
        rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      calc (2 : ℝ) ^ (3 * ((n : ℝ) ^ 2) / 4)
          ≤ (4 / 3 : ℝ) ^ t * ((4 * n + 1 : ℝ) *
              ((2 : ℝ) ^ (-(3 * ((n : ℝ) ^ 2) / 4)) * (2 : ℝ) ^ (3 * ((n : ℝ) ^ 2) / 4))) := h4
        _ = ((4 * n + 1 : ℝ)) * ((4 / 3 : ℝ) ^ t) := by rw [h2m, mul_one, mul_comm]
    have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    have hlog_le := Real.log_le_log (by positivity) hr_ineq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
      Real.log_pow] at hlog_le
    refine ⟨hnat, ?_⟩
    rw [div_le_iff₀ hlog43]
    linarith
  refine ⟨hpart1, ?_, ?_, ?_⟩
  · intro n hn50
    set t := bilinearRank (matMulTensor (ZMod 2) n n n)
    have hnat_ineq := (hpart1 n (by omega)).1
    have h43_q : (2 : ℚ) ^ (3 * n * n) ≤ ((4 * n + 1 : ℚ) ^ 4) * ((4 / 3 : ℚ) ^ (4 * t)) := by
      have hq : (3 : ℚ) ^ (4 * t) * (2 : ℚ) ^ (3 * n * n) ≤
          ((4 * n + 1 : ℚ) ^ 4) * (4 : ℚ) ^ (4 * t) := by exact_mod_cast hnat_ineq
      rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith
    have h9n : 9 * n * n ≤ 5 * t := by
      by_contra hlt
      push Not at hlt
      have hstep := bhhkk18_thm_4_11_universal_step n t hn50 (by simpa [mul_assoc] using hlt)
      have h665 := pow_le_pow_left₀ (by positivity) h43_q 665
      rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at h665
      have h9nn : 9 * n * n = 9 * (n * n) := by ring
      rw [h9nn] at hlt
      have hexp_ge : 4 * 276 * t ≤ 3 * 665 * (n * n) := by omega
      have h_sub : 3 * 665 * (n * n) = (3 * 665 * (n * n) - 4 * 276 * t) + 4 * 276 * t := by omega
      have h43_bnd : ((4 / 3 : ℚ) ^ (4 * t * 665)) < (2 : ℚ) ^ (4 * 276 * t) := by
        have hL : (4 / 3 : ℚ) ^ (4 * t * 665) = ((4 / 3 : ℚ) ^ 665) ^ (4 * t) := by
          rw [← pow_mul]; congr 1; ring
        have hR : (2 : ℚ) ^ (4 * 276 * t) = ((2 : ℚ) ^ 276) ^ (4 * t) := by
          rw [← pow_mul]; congr 1; ring
        rw [hL, hR]
        rcases Nat.eq_zero_or_pos t with ht0 | htpos
        · exfalso
          have h2 : (2 : ℚ) ^ (3 * n * n) ≤ ((4 * n + 1 : ℚ) ^ 4) := by
            simpa [ht0] using h43_q
          have h45 := matMul_n_ge_49_poly n (by omega)
          have h5 : ((4 * n + 1 : ℚ) ^ 4) ≤ (2 : ℚ) ^ n := by
            have hn4 : (4 * n + 1) ^ 4 ≤ (4 * n + 1) ^ 5 :=
              Nat.pow_le_pow_right (by omega) (by decide)
            exact_mod_cast (hn4.trans h45)
          have hbad : 3 * n * n ≤ n := by
            have hq2 := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp (h2.trans h5)
            exact hq2
          nlinarith
        · exact pow_lt_pow_left₀ four_thirds_665_lt_two_276 (by positivity)
            (Nat.mul_ne_zero (by decide : 4 ≠ 0) htpos.ne')
      have hprod_strict : ((4 * n + 1 : ℚ) ^ (4 * 665)) * ((4 / 3 : ℚ) ^ (4 * t * 665)) <
          (2 : ℚ) ^ (3 * n * n * 665) := by
        calc ((4 * n + 1 : ℚ) ^ (4 * 665)) * ((4 / 3 : ℚ) ^ (4 * t * 665))
            < (2 : ℚ) ^ (3 * 665 * (n * n) - 4 * 276 * t) * ((4 / 3 : ℚ) ^ (4 * t * 665)) :=
                mul_lt_mul_of_pos_right (by rw [show 4 * 665 = 2660 by decide]; exact hstep)
                  (by positivity)
          _ < (2 : ℚ) ^ (3 * 665 * (n * n) - 4 * 276 * t) * (2 : ℚ) ^ (4 * 276 * t) :=
                mul_lt_mul_of_pos_left h43_bnd (by positivity)
          _ = (2 : ℚ) ^ (3 * n * n * 665) := by
                rw [← pow_add, ← h_sub]; congr 1; ring
      exact not_lt_of_ge h665 hprod_strict
    refine ⟨h9n, ?_⟩
    have hr : (9 : ℝ) * ((n : ℝ) ^ 2) ≤ (5 : ℝ) * (t : ℝ) := by
      have : ((9 * n * n : Nat) : ℝ) ≤ ((5 * t : Nat) : ℝ) := by exact_mod_cast h9n
      push_cast at this ⊢; linarith
    linarith
  · have h1_eq : bilinearRank (matMulTensor (ZMod 2) 1 1 1) = 1 := by
      have hle : bilinearRank (matMulTensor (ZMod 2) 1 1 1) ≤ 1 := by
        rw [bilinearRank_le_iff]
        refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun i j k => ?_⟩
        fin_cases i; fin_cases j; fin_cases k
        decide
      have hge : 1 ≤ bilinearRank (matMulTensor (ZMod 2) 1 1 1) := by
        by_contra hlt
        have hz : bilinearRank (matMulTensor (ZMod 2) 1 1 1) = 0 := by omega
        have hD := hasBilinearDecomp_bilinearRank (matMulTensor (ZMod 2) 1 1 1)
        rw [hz] at hD
        obtain ⟨D⟩ := hD
        have h00 := D.decomp 0 0 0
        have hm1 : matMulTensor (ZMod 2) 1 1 1 0 0 0 = 1 := by decide
        simp [hm1] at h00
      omega
    refine ⟨h1_eq, ?_⟩
    rw [h1_eq]; norm_num
  · refine ⟨hk71_zmod2_exact_rank_seven.1, ?_⟩
    rw [hk71_zmod2_exact_rank_seven.1]; norm_num

end Section43MatrixMultiplication

end PNP.BHHKK18TensorRankBiasTheorem
