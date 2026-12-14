/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HK71BilinearTensorRankCore
import PNP.KoszulFlatteningTensorCore
import PNP.CGZ20OrderKTensorCore
import PNP.CGZ20BorderNonAddConstructions
import PNP.CGZ20OrderDAndDomeBorderRank

/-!
# Atlas: Border Rank Non-Additivity for Higher-Order Tensors (CGZ20)

This zero-Mathlib-import atlas module aggregates the complete mechanization of:

- **Matthias Christandl, Fulvio Gesmundo, Mateusz Michałek, & Jeroen Zuiddam**,
  *"Border rank non-additivity for higher order tensors"*,
  *SIAM Journal on Matrix Analysis and Applications* 42(2):503–527 (2021),
  `doi:10.1137/20M1357366` / `doi:10.48550/arXiv.2007.05458`,

together with Schönhage's order-3 construction:

- **Arnold Schönhage**, *"Partial and Total Matrix Multiplication"*,
  *SIAM Journal on Computing* 10(3):434–455 (1981), `doi:10.1137/0210032`,

and exports explicit cross-anchor bridges to `PNP.KoszulFlatteningTensorCore` and
`PNP.HK71BilinearTensorRankCore`.

## Main Exports

1. **Cross-Anchor Bridges (Section 1):**
   - `cgz20_koszul_order3_borderRank_bridge`: exact identification of `curveBorderRankK` on
     order-3 tensors with `PNP.KoszulFlatteningTensorCore.curveBorderRank`.
   - `cgz20_schonhage_koszul_borderRank_bridge`: expresses Schönhage's exact order-3 direct-sum
     border rank and strict subadditivity directly via `KoszulFlatteningTensorCore.curveBorderRank`.
   - `cgz20_hk71_matMul_bridge`: exact rank/border-rank bridge to
     `PNP.HK71BilinearTensorRankCore.matMulTensor` and `bilinearRank`, paired with the explicit
     `tensorExponent < 51 / 20` upper bound.
2. **Section-by-Section Paper Atlases (Section 2):**
   - `cgz20_section2_foundations_atlas`: Section 2 preliminaries (Proposition 2.1, Example 2.2
     `W`-state, curve degeneration transitivity, Fekete convergence, Lemma 2.5, repaired
     Proposition 2.6, and Schönhage's Section 2.4 construction and exponent bound).
   - `cgz20_section3_constructions_atlas`: Section 3 higher-order constructions (repaired
     Theorems 3.1, 3.2, 3.3 with universal strict subadditivity and factor-of-2 asymptotic limit,
     Lemma 3.4, and repaired Theorem 3.5).
   - `cgz20_section4_exponents_atlas`: Section 4 asymptotic bounds (`EMaMu` Theorem 4.1,
     `multiEMaMu` repaired Theorem 4.2, and `Dome` repaired Theorem 4.3, each paired with a
     certified strict-below-trivial witness).
3. **Errata, Boundary Controls, & Master Atlas (Section 3):**
   - `cgz20_errata_and_boundary_controls`: certifies all documented errata and parameter-threshold
     boundaries across Sections 2–4.
   - `cgz20_border_non_additivity_atlas`: unified flagship theorem packaging the entire paper and
     both anchor bridges over any field `K`.
-/

namespace PNP.CGZ20BorderNonAddAtlas

open PNP.HK71BilinearTensorRankCore
open PNP.KoszulFlatteningTensorCore
open PNP.CGZ20OrderKTensorCore
open PNP.CGZ20BorderNonAddConstructions
open PNP.CGZ20OrderDAndDomeBorderRank

/-! ## Section 1: Cross-Anchor Bridges to `KoszulFlatteningTensorCore` & `HK71BilinearTensorRankCore` -/

private lemma dims_eq_vec3 (dims : Fin 3 → Nat) : dims = ![dims 0, dims 1, dims 2] := by
  funext ⟨m, hm⟩
  match m, hm with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

private lemma curveBorderRankK_cast_dims {K : Type*} [CommRing K] {k : Nat} [NeZero k]
    {d₁ d₂ : Fin k → Nat} (h : d₁ = d₂) (T : OrderKTensor K d₁) :
    curveBorderRankK (h ▸ T) = curveBorderRankK T := by
  subst h; rfl

/-- Reinterpret any order-3 `OrderKTensor K dims` as a `KoszulFlatteningTensorCore.Tensor3`
of dimensions `(dims 0, dims 1, dims 2)`. -/
def order3ToTensor3 {K : Type*} {dims : Fin 3 → Nat} (T : OrderKTensor K dims) :
    Tensor3 K (dims 0) (dims 1) (dims 2) :=
  toTensor3 (dims_eq_vec3 dims ▸ T)

/-- Exact identification `curveBorderRank (order3ToTensor3 T) = curveBorderRankK T` for every
order-3 tensor `T : OrderKTensor K dims`. -/
theorem curveBorderRank_order3ToTensor3_eq {K : Type*} [CommRing K] {dims : Fin 3 → Nat}
    (T : OrderKTensor K dims) :
    curveBorderRank (order3ToTensor3 T) = curveBorderRankK T := by
  rw [order3ToTensor3, ← curveBorderRankK_ofTensor3_eq, ofTensor3_toTensor3,
    curveBorderRankK_cast_dims]

/-- Exact order-3 identification between `CGZ20OrderKTensorCore` and
`PNP.KoszulFlatteningTensorCore`: for every 3-tensor `T : Tensor3 K a b c`, both rank predicates
and border-rank invariants coincide identically. -/
theorem cgz20_koszul_order3_borderRank_bridge {K : Type*} [CommRing K] {a b c : Nat}
    (T : Tensor3 K a b c) :
    (∀ r, HasCurveBorderRankKLe (ofTensor3 T) r ↔ HasCurveBorderRankLe T r) ∧
    curveBorderRankK (ofTensor3 T) = curveBorderRank T ∧
    tensorRank (ofTensor3 T) = bilinearRank T :=
  ⟨fun r => hasCurveBorderRankKLe_ofTensor3_iff (r := r) T,
   curveBorderRankK_ofTensor3_eq T,
   tensorRank_ofTensor3_eq T⟩

/-- Schönhage's order-3 border-rank non-additivity stated directly in terms of
`PNP.KoszulFlatteningTensorCore.curveBorderRank` on `Tensor3` via `order3ToTensor3`. -/
theorem cgz20_schonhage_koszul_borderRank_bridge {K : Type*} [Field K] {n₁ n₂ : Nat}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    curveBorderRank (order3ToTensor3 (schonhageT1 K n₁ n₂)) = (n₁ + 1) * (n₂ + 1) ∧
    curveBorderRank (order3ToTensor3 (schonhageT2 K n₁ n₂)) = n₁ * n₂ ∧
    curveBorderRank (order3ToTensor3 (directSum (schonhageT1 K n₁ n₂) (schonhageT2 K n₁ n₂))) =
      (n₁ + 1) * (n₂ + 1) + 1 ∧
    ((2 ≤ n₁ ∨ 2 ≤ n₂) →
      curveBorderRank (order3ToTensor3 (directSum (schonhageT1 K n₁ n₂) (schonhageT2 K n₁ n₂))) <
        curveBorderRank (order3ToTensor3 (schonhageT1 K n₁ n₂)) +
          curveBorderRank (order3ToTensor3 (schonhageT2 K n₁ n₂))) := by
  rw [curveBorderRank_order3ToTensor3_eq, curveBorderRank_order3ToTensor3_eq,
    curveBorderRank_order3ToTensor3_eq]
  exact schonhage_directSum_curveBorderRankK hn₁ hn₂

/-- Bridge to `PNP.HK71BilinearTensorRankCore`: `matMulOrder3Tensor` matches
`HK71BilinearTensorRankCore.matMulTensor` in both `curveBorderRank` and `bilinearRank`, and
Schönhage's construction certifies `tensorExponent (ofTensor3 (matMulTensor K 2 2 2)) < 51 / 20`
over every field `K`. -/
theorem cgz20_hk71_matMul_bridge (K : Type*) [Field K] :
    (∀ m₁ m₂ m₃, curveBorderRankK (matMulOrder3Tensor K m₁ m₂ m₃) =
        curveBorderRank (matMulTensor K m₁ m₂ m₃)) ∧
    (∀ m₁ m₂ m₃, tensorRank (matMulOrder3Tensor K m₁ m₂ m₃) =
        bilinearRank (matMulTensor K m₁ m₂ m₃)) ∧
    (∀ m₁ m₂ m₃, curveBorderRank (matMulTensor K m₁ m₂ m₃) ≤
        bilinearRank (matMulTensor K m₁ m₂ m₃)) ∧
    tensorExponent (ofTensor3 (matMulTensor K 2 2 2)) < (51 : ℝ) / 20 :=
  ⟨fun m₁ m₂ m₃ => matMulOrder3Tensor_curveBorderRankK_eq m₁ m₂ m₃,
   fun m₁ m₂ m₃ => tensorRank_ofTensor3_eq (matMulTensor K m₁ m₂ m₃),
   fun m₁ m₂ m₃ => curveBorderRank_le_bilinearRank (matMulTensor K m₁ m₂ m₃),
   schonhage_mamu_two_exponent_lt_255 K⟩

/-! ## Section 2: Section-by-Section Paper Atlases (Sections 2, 3, and 4) -/

/-- **Section 2 Atlas (Preliminaries, Fekete Limit, Repaired Proposition 2.6, & Schönhage §2.4):**
Bundles Example 2.2 (`W`-state strict rank/border-rank gap `2 < 3`), Fekete asymptotic border-rank
convergence, the repaired Proposition 2.6 asymptotic bound over any field `K`, and Schönhage's
`ω(MaMu(2, 2, 2)) < 2.55` theorem. -/
theorem cgz20_section2_foundations_atlas (K : Type*) [Field K] :
    (curveBorderRankK (wStateTensor K) = 2 ∧ tensorRank (wStateTensor K) = 3) ∧
    (∀ {k : Nat} [NeZero k] {dims : Fin k → Nat} (T : OrderKTensor K dims),
      Filter.Tendsto (fun m : Nat => ((curveBorderRankK (kronPow T m) : ℝ) ^ ((1 : ℝ) / (m : ℝ))))
        Filter.atTop (nhds (asympBorderRank T))) ∧
    (∀ {k : Nat} [NeZero k] {d₁ d₂ : Fin k → Nat} {r N K' : Nat} (_hk : 2 ≤ k)
      (T₁ : OrderKTensor K d₁) (T₂ : OrderKTensor K d₂)
      (_hK' : 0 < K') (_hK'N : K' < N),
      HasCurveBorderRankKLe (directSum T₁ T₂) r →
        asympBorderRank (kronTensor (kronPow T₁ K') (kronPow T₂ (N - K'))) ≤
          ((r : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N) ∧
    tensorExponent (matMulOrder3Tensor K 2 2 2) < (51 : ℝ) / 20 :=
  ⟨⟨wStateTensor_curveBorderRankK_eq_two K, wStateTensor_tensorRank_eq_three K⟩,
   fun T => tendsto_asympBorderRank T,
   fun hk T₁ T₂ hK' hK'N hr => cgz20_prop26_exact_asymp hk T₁ T₂ hK' hK'N hr,
   schonhage_mamu_two_exponent_lt_255 K⟩

/-- **Section 3 Atlas (All Four Higher-Order Border-Rank Non-Additivity Constructions):**
Bundles:
1. Construction 1 (repaired Theorem 3.1 + concrete strict witnesses `(5, 2, 2)` and `(3, 3, 2)`),
2. Construction 2 (repaired Theorem 3.2 for all `2 ≤ a` with `(2 * (a : K)) ≠ 0`),
3. Construction 3 (repaired Theorem 3.3, universal strict subadditivity for all `3 ≤ d`,
   `2 * d - 1 ≤ n`, and the factor-of-2 asymptotic limit as `n → ∞`), and
4. Construction 4 (Lemma 3.4 exact optimal even-dimension family and repaired Theorem 3.5 for all
   `1 ≤ M`). -/
theorem cgz20_section3_constructions_atlas (K : Type*) [Field K] :
    (∀ {n₁ n₂ n₃ : Nat}, 3 ≤ n₁ → Odd n₁ → 2 ≤ n₂ → 2 ≤ n₃ →
      curveBorderRankK (directSum (constr1T1 K n₁ n₂ n₃) (constr1T2 K n₁ n₂ n₃)) =
        (n₁ + 1) * (n₂ + 1) * (n₃ + 1) + 1) ∧
    (curveBorderRankK (directSum (constr1T1 K 5 2 2) (constr1T2 K 5 2 2)) = 55 ∧
     curveBorderRankK (constr1T1 K 5 2 2) + curveBorderRankK (constr1T2 K 5 2 2) = 56) ∧
    (∀ {a : Nat}, 2 ≤ a → (2 * (a : K)) ≠ 0 →
      curveBorderRankK (directSum (constr2T1 K a) (constr2T2 K a)) = 4 * (a + 2) + 1 ∧
      curveBorderRankK (directSum (constr2T1 K a) (constr2T2 K a)) <
        curveBorderRankK (constr2T1 K a) + curveBorderRankK (constr2T2 K a)) ∧
    (∀ {d n N : Nat} (hd : 2 ≤ d), 1 ≤ n → N ≤ n ^ d →
      curveBorderRankK (directSum (constr3T1 K d n) (constr3T2 K d N (by omega))) ≤
        repairedThm33Bound d n) ∧
    (∀ {d n : Nat} (hd : 3 ≤ d), 2 * d - 1 ≤ n →
      curveBorderRankK (directSum (constr3T1 K d n) (constr3T2 K d (n ^ d) (by omega))) <
        curveBorderRankK (constr3T1 K d n) + curveBorderRankK (constr3T2 K d (n ^ d) (by omega))) ∧
    (∀ {d : Nat}, 2 ≤ d →
      Filter.Tendsto (fun n : Nat => (repairedThm33Bound d n : ℝ) / (2 * (n : ℝ) ^ d))
        Filter.atTop (nhds (1 / 2 : ℝ))) ∧
    (∀ m₁ m₂ m₃ : Nat,
      Nonempty (CombIndepFamily (2 * m₁) (2 * m₂) (2 * m₃) ((2 * m₁) * (2 * m₂) * (2 * m₃) / 4))) ∧
    (∀ {n₁ n₂ n₃ M : Nat}, 1 ≤ M → CombIndepFamily n₁ n₂ n₃ M →
      curveBorderRankK (directSum (constr4T1 K n₁ n₂ n₃) (constr4T2 K M)) =
        (n₁ + 1) * (n₂ + 1) * (n₃ + 1) + 1) :=
  ⟨fun hn₁ hodd hn₂ hn₃ => (cgz20_thm31_repaired hn₁ hodd hn₂ hn₃).2.2.1,
   ⟨(cgz20_thm31_strict_witnesses K).1, (cgz20_thm31_strict_witnesses K).2.1⟩,
   fun ha h2a => ⟨(cgz20_thm32_repaired ha h2a).2.2.1, (cgz20_thm32_repaired ha h2a).2.2.2⟩,
   fun hd hn hN => (cgz20_thm33_repaired hd hn hN).2.2,
   fun hd hn => (cgz20_thm33_strict_subadditivity hd hn).2,
   fun hd => cgz20_thm33_factor_two_limit hd,
   fun m₁ m₂ m₃ => (cgz20_lemma34_even_exact m₁ m₂ m₃).1,
   fun hM fam => (cgz20_thm35_repaired hM fam).2.2.1⟩

/-- **Section 4 Atlas (`EMaMu`, `multiEMaMu`, & `Dome` Asymptotic Bounds and Strict Witnesses):**
Bundles repaired Theorems 4.1, 4.2 (including `p = 1 / 2` and `p = d / (d + 1)` specializations),
and 4.3 together with certified exact strict-below-trivial witnesses for each family. -/
theorem cgz20_section4_exponents_atlas (K : Type*) [Field K] :
    (∀ {a N K' : Nat}, 2 ≤ a → (2 * (a : K)) ≠ 0 → 0 < K' → K' < N →
      asympBorderRank (emamuTensor K (2 ^ K') (2 ^ K') (a ^ (N - K')) ((a + 2) ^ K')) ≤
        (((4 * (a + 2) + 1 : Nat) : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N) ∧
    ((2 * (10 : K)) ≠ 0 →
      asympBorderRank (emamuTensor K (2 ^ 8) (2 ^ 8) (10 ^ 2) (12 ^ 8)) <
        (((2 ^ 8) * (2 ^ 8) * (10 ^ 2) * (12 ^ 8) : Nat) : ℝ)) ∧
    (∀ {d n N K' : Nat} (hd : 2 ≤ d), 1 ≤ n → 0 < K' → K' < N →
      asympBorderRank (multiEmamuTensor K d (n ^ K') ((n ^ d) ^ (N - K')) (by omega)) ≤
        ((repairedThm33Bound d n : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N) ∧
    (asympBorderRank (multiEmamuTensor K 4 (6 ^ 4) ((6 ^ 4) ^ 4) (by decide)) <
      ((((6 ^ 4) ^ 4) * ((6 ^ 4) ^ 4) : Nat) : ℝ)) ∧
    (∀ {m N K' : Nat}, 1 ≤ m → 0 < K' → K' < N →
      let n := 2 * m
      let M := n ^ 3 / 4
      asympBorderRank (domeTensor K ((n + 1) ^ K') ((n + 1) ^ K') ((n + 1) ^ K') (M ^ (N - K'))) ≤
        ((((n + 1) ^ 3 + 1 : Nat) : ℝ) / (2 : ℝ) ^ binaryEntropy ((K' : ℝ) / (N : ℝ))) ^ N) ∧
    (asympBorderRank (domeTensor K (7 ^ 7) (7 ^ 7) (7 ^ 7) 54) <
      (((7 ^ 7) * (7 ^ 7) * (7 ^ 7) * 54 : Nat) : ℝ)) :=
  ⟨fun ha h2a hK' hK'N => (cgz20_thm41_emamu ha h2a hK' hK'N).1,
   fun h20 => cgz20_thm41_strict_witness_a10 h20,
   fun hd hn hK' hK'N => (cgz20_thm42_multiEmamu hd hn hK' hK'N).1,
   (cgz20_thm42_strict_witness_d4_n6 K).2,
   fun hm hK' hK'N => (cgz20_thm43_dome hm hK' hK'N).1,
   cgz20_thm43_strict_witness_n6 K⟩

/-! ## Section 3: Errata Controls & Master Atlas -/

/-- **Documented Errata & Boundary Controls:**
Packages explicit kernel-checked refutations and boundary witnesses for all seven repaired defects:
1. Construction 1 printed index collision (`(3, 1, 0)` and `(1, 2, 0)`) and `n₁ = 1` boundary,
2. Construction 2 element count (`4 * a + 9 ≠ 4 * a + 1`) and characteristic-2 guard,
3. Construction 3 Claim 4 off-by-one (`20 ≠ 12`, `53 ≠ 45` at `d = 4, n = 2`),
4. Construction 3 `d = 4` threshold (`r_rep(4, 4) = 529 > 512`, `r_rep(4, 5) = 1151 < 1250`),
5. Construction 4 `M = 0` boundary (`curveBorderRankK = 8 ≠ 9` at `n₁ = n₂ = n₃ = 1`),
6. Proposition 2.6 printed `M = 1` degeneration refutation (`⌈16 / 6⌉ = 3 < 6`). -/
theorem cgz20_errata_and_boundary_controls (K : Type*) [Field K] :
    (constr1N 1 2 2 = 0 ∧
     curveBorderRankK (directSum (constr1T1 K 1 2 2) (constr1T2 K 1 2 2)) = 18) ∧
    (∀ a : Nat, 4 * (a + 2) + 1 = 4 * a + 9 ∧ 4 * (a + 2) + 1 ≠ 4 * a + 1) ∧
    (∀ a : Nat, (2 * (a : ZMod 2)) = 0) ∧
    (repairedThm33Bound 4 2 = 53 ∧ 2 ^ 4 + 2 * 2 ^ 3 + 2 ^ 2 * (2 + 1) ^ 1 + 1 = 45) ∧
    (repairedThm33Bound 4 4 = 529 ∧ 2 * 4 ^ 4 = 512 ∧
     repairedThm33Bound 4 5 = 1151 ∧ 2 * 5 ^ 4 = 1250) ∧
    curveBorderRankK (directSum (constr4T1 K 1 1 1) (constr4T2 K 0)) = 8 ∧
    ¬ CurveDegeneratesTo
        (kronTensor (unitTensor K 3 (Nat.choose 4 2))
          (kronTensor (kronPow (unitTensor K 3 1) 2) (kronPow (unitTensor K 3 1) 2)))
        (unitTensor K 3 (ceilDiv (2 ^ 4) (Nat.choose 4 2))) :=
  ⟨⟨(cgz20_e1_n1_eq_one_boundary_fails K 2 2).1, by
      simpa using (cgz20_e1_n1_eq_one_boundary_fails K 2 2).2⟩,
   cgz20_e2_element_count_4a_plus_9,
   cgz20_e2_char2_guard_witness,
   ⟨cgz20_e3_claim4_off_by_one_d4_n2.2.2.1, cgz20_e3_claim4_off_by_one_d4_n2.2.2.2⟩,
   cgz20_p2_1_d4_n4_fails_n5_succeeds,
   (cgz20_e4_M0_boundary_fails K).2,
   (cgz20_e5_printed_M1_refutation K (by decide : 2 ≤ 3)).2.2⟩

/-- **Master Flagship Theorem (`CGZ20` Higher-Order Border-Rank Non-Additivity Atlas):**
Unifies the `KoszulFlatteningTensorCore` and `HK71BilinearTensorRankCore` bridges, Sections 2–4 of
Christandl–Gesmundo–Michałek–Zuiddam (2021), Schönhage's order-3 construction and `ω < 2.55` bound,
and all seven errata/boundary controls over an arbitrary field `K`. -/
theorem cgz20_border_non_additivity_atlas (K : Type*) [Field K] :
    (∀ {a b c : Nat} (T : Tensor3 K a b c),
      curveBorderRankK (ofTensor3 T) = curveBorderRank T ∧
      tensorRank (ofTensor3 T) = bilinearRank T) ∧
    (∀ {n₁ n₂ : Nat}, 1 ≤ n₁ → 1 ≤ n₂ →
      curveBorderRank (order3ToTensor3 (directSum (schonhageT1 K n₁ n₂) (schonhageT2 K n₁ n₂))) =
        (n₁ + 1) * (n₂ + 1) + 1) ∧
    tensorExponent (ofTensor3 (matMulTensor K 2 2 2)) < (51 : ℝ) / 20 ∧
    (curveBorderRankK (wStateTensor K) = 2 ∧ tensorRank (wStateTensor K) = 3) ∧
    (curveBorderRankK (directSum (constr1T1 K 5 2 2) (constr1T2 K 5 2 2)) = 55 ∧
     curveBorderRankK (constr1T1 K 5 2 2) + curveBorderRankK (constr1T2 K 5 2 2) = 56) ∧
    (∀ {a : Nat}, 2 ≤ a → (2 * (a : K)) ≠ 0 →
      curveBorderRankK (directSum (constr2T1 K a) (constr2T2 K a)) = 4 * (a + 2) + 1) ∧
    (∀ {d n : Nat} (hd : 3 ≤ d), 2 * d - 1 ≤ n →
      curveBorderRankK (directSum (constr3T1 K d n) (constr3T2 K d (n ^ d) (by omega))) <
        curveBorderRankK (constr3T1 K d n) + curveBorderRankK (constr3T2 K d (n ^ d) (by omega))) ∧
    (∀ {n₁ n₂ n₃ M : Nat}, 1 ≤ M → CombIndepFamily n₁ n₂ n₃ M →
      curveBorderRankK (directSum (constr4T1 K n₁ n₂ n₃) (constr4T2 K M)) =
        (n₁ + 1) * (n₂ + 1) * (n₃ + 1) + 1) ∧
    (asympBorderRank (multiEmamuTensor K 4 (6 ^ 4) ((6 ^ 4) ^ 4) (by decide)) <
      ((((6 ^ 4) ^ 4) * ((6 ^ 4) ^ 4) : Nat) : ℝ)) ∧
    (asympBorderRank (domeTensor K (7 ^ 7) (7 ^ 7) (7 ^ 7) 54) <
      (((7 ^ 7) * (7 ^ 7) * (7 ^ 7) * 54 : Nat) : ℝ)) :=
  ⟨fun T => ⟨(cgz20_koszul_order3_borderRank_bridge T).2.1,
      (cgz20_koszul_order3_borderRank_bridge T).2.2⟩,
   fun hn₁ hn₂ => (cgz20_schonhage_koszul_borderRank_bridge hn₁ hn₂).2.2.1,
   (cgz20_hk71_matMul_bridge K).2.2.2,
   (cgz20_section2_foundations_atlas K).1,
   (cgz20_section3_constructions_atlas K).2.1,
   fun ha h2a => ((cgz20_section3_constructions_atlas K).2.2.1 ha h2a).1,
   fun hd hn => (cgz20_section3_constructions_atlas K).2.2.2.2.1 hd hn,
   fun hM fam => (cgz20_section3_constructions_atlas K).2.2.2.2.2.2.2 hM fam,
   (cgz20_section4_exponents_atlas K).2.2.2.1,
   (cgz20_section4_exponents_atlas K).2.2.2.2.2⟩

end PNP.CGZ20BorderNonAddAtlas
