/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.YeLim16CohnUmansCore
import PNP.YeLim16StructuredRankCore
import PNP.YeLim16SimultaneousProductsTheorem

/-!
# Ye–Lim (2016) Algebraic Rank Atlas (`0`-Direct-`Mathlib`)

This module serves as the zero-direct-`Mathlib` summary atlas for the Wave 151 promoted theorem
`[W151-A3] YeLim16` (Ke Ye and Lek-Heng Lim, *"Fast Structured Matrix Computations: Tensor Rank
and Cohn–Umans Method"*, `arXiv:1601.00292v2` / *Foundations of Computational Mathematics*, 2018),
unifying:

1. **Foundational Structure Tensors and Generalized Cohn–Umans (`PNP.YeLim16CohnUmansCore`):**
   - Matrix–vector multiplication `bilinearRank (matVecTensor F m n) = m * n` (`Corollary 3.3`),
   - Subalgebra rank monotonicity (`Proposition 4.1`),
   - Field-sensitive bilinear rank separation (`3` vs. `2`, `Section 4`),
   - Generalized Cohn–Umans realizations (`Theorem 5.2`), Triple Product Property (`Theorem 5.1`),
     and DFT-diagonalized cyclic polynomial quotient algebras `F[x]/(x^r - 1)` (`Corollary 5.4`,
     proved inline without black-box Wedderburn theorems).
2. **Structured Matrix Subspaces (`PNP.YeLim16StructuredRankCore`):**
   - Sparse, repaired banded (`[YeLim16-E1]` / `cor6_2_typo_witness`), and upper-triangular
     matrix–vector complexities (`Section 6`),
   - Circulant and `f`-circulant complexities (`Sections 7–8`, including `f = 0` guard),
   - Toeplitz (`2n - 1`), Hankel (`2n - 1`), and triangular Toeplitz (`2n - 1`, `Sections 9–11`),
   - Toeplitz + Hankel exact dimension `4n - 4` and bilinear rank (`[YeLim16-E2]`, `Section 12`),
   - Kronecker rank multiplicativity and BTTB `(2k - 1)(2n - 1)` complexity (`Section 13`),
   - Repaired symmetric matrix–vector rank `n(n + 1)/2` (`[YeLim16-E1]`, `Section 14`, witness `10`
     at `n = 4`).
3. **Koszul Syzygies, `2 × 2` Commutator, Simultaneous Products, and Bridges
   (`PNP.YeLim16SimultaneousProductsTheorem`):**
   - Inline `9 × 9` Koszul lower bound `5 ≤ bilinearRank` and `[YeLim16-E5]` sign-typo witness,
   - `2 × 2` commutator `5 ≤ rank ≤ 6` (`Section 16`) and `[YeLim16-E4]` `-a - d` repair,
   - Simultaneous `2 × 2` products via `F[D₄]` (`rank = 8`) and `F[x]/(x⁸ - 1)` (`rank = 8`), plus
     `[YeLim16-E3]` witnesses (`Proposition 17.3` dim `8 ≠ 4`, `Proposition 17.5` missing `u₀`,
     `Corollary 17.7` `⌊n/2⌋` vs. `n`),
   - Cross-domain bridges to `IQS18` non-commutative rank (`skew3Tuple`) and `Type 0` clocked
     `BinaryMachine.evaluate_actual_transitions`.
-/

set_option autoImplicit false

namespace PNP.YeLim16AlgebraicRankAtlas

open scoped BigOperators
open PNP.HK71BilinearTensorRankCore
open PNP.YeLim16CohnUmansCore
open PNP.YeLim16StructuredRankCore
open PNP.YeLim16SimultaneousProductsTheorem
open PNP.IQSArbitraryCharNonCommRankCore
open PNP.DerksenMakamMatrixSemiInvariantsCore

/-- Unified `[W151-A3]` package assembling every core rank theorem, Cohn–Umans realization,
repaired erratum witness (`[YeLim16-E1..E5]`), and cross-domain bridge from `YeLim16`. -/
structure YeLim16AlgebraicRankPackage : Type where
  -- Section 1–2: Full `m × n` matrix–vector multiplication has exact bilinear rank `m * n`.
  sec2_matVec_rank :
    ∀ (F : Type) [Field F] {m n : Nat}, 1 ≤ m → 1 ≤ n →
      bilinearRank (matVecTensor F m n) = m * n
  -- Section 2: Subalgebra mode-embedding monotonicity (`Proposition 4.1`).
  sec2_subalg_rank_le :
    ∀ (F : Type) [CommSemiring F] {a b : Nat}
      (T_A : Tensor3 F a a a) (T_B : Tensor3 F b b b)
      (J : Matrix (Fin b) (Fin a) F) (Pi : Matrix (Fin a) (Fin b) F),
      T_A = mapModes J.transpose J.transpose Pi T_B →
        bilinearRank T_A ≤ bilinearRank T_B
  -- Section 4: Field-sensitive tensor rank (`3` when `z^2 ≠ -1`, `2` when `i^2 = -1`, `2 ≠ 0`).
  sec4_field_sensitivity :
    (∀ (F : Type) [Field F], (∀ z : F, z ^ 2 ≠ -1) →
      bilinearRank (fieldSensitiveTensor F) = 3) ∧
    (∀ (F : Type) [Field F] (i : F), i ^ 2 = -1 → (2 : F) ≠ 0 →
      bilinearRank (fieldSensitiveTensor F) = 2)
  -- Section 3: Generalized Cohn–Umans bound (`Theorem 5.2`) and Triple Product Property (`Thm 5.1`).
  sec3_cohn_umans_tpp :
    (∀ (F : Type) [CommSemiring F] {a b c a' b' c' : Nat}
      {T : Tensor3 F a b c} {T' : Tensor3 F a' b' c'},
      BilinRealization T T' → bilinearRank T ≤ bilinearRank T') ∧
    (∀ (F : Type) [CommSemiring F] {G : Type} [Group G] [Fintype G] [DecidableEq G]
      {m k n : Nat} (S : Fin m → G) (T : Fin k → G) (U : Fin n → G),
      TripleProductProp S T U →
        bilinearRank (matMulTensor F m k n) ≤ bilinearRank (groupAlgTensor F G))
  -- Section 3: Inline DFT cyclic quotient algebra `F[x]/(x^r - 1)` realization (`Corollary 5.4`).
  sec3_cyclic_poly_rank :
    ∀ (F : Type) [Field F] {n : Nat}, 1 ≤ n → ∀ {ω : F},
      ω ^ n = 1 → (∀ k : Nat, 0 < k → k < n → ω ^ k ≠ 1) → (n : F) ≠ 0 →
        bilinearRank (polyModBinomTensor F n 1) = n
  -- Section 6: Sparse, banded (with typo witness), and upper-triangular matrix–vector ranks.
  sec6_sparse_banded_tri :
    (∀ (F : Type) [Field F] {m n : Nat} (S : Finset (Fin m × Fin n)),
      bilinearRank (subspaceMatVecTensor (sparseBasis (F := F) S)) = S.card) ∧
    (∀ (F : Type) [Field F] (m n k l : Nat),
      bilinearRank (subspaceMatVecTensor (sparseBasis (F := F) (bandedSupport m n k l))) =
        (bandedSupport m n k l).card) ∧
    ((Finset.univ.filter (fun p : Fin 3 × Fin 3 =>
        1 < (p.2.val : Int) - p.1.val ∧ (p.2.val : Int) - p.1.val < 1)).card = 0 ∧
      (bandedSupport 3 3 1 1).card = 7) ∧
    (∀ (F : Type) [Field F] (n : Nat),
      bilinearRank (subspaceMatVecTensor (sparseBasis (F := F) (upperTriSupport n))) =
        n * (n + 1) / 2)
  -- Sections 7–8: Circulant, `f`-circulant, `2 × 2` skew-circulant, and `f = 0` guard.
  sec7_8_circulant :
    (∀ (F : Type) [Field F] {n : Nat}, 1 ≤ n → ∀ {α : F}, α ≠ 0 → ∀ {ω : F},
      ω ^ n = 1 → (∀ k : Nat, 0 < k → k < n → ω ^ k ≠ 1) → (n : F) ≠ 0 →
        bilinearRank (subspaceMatVecTensor (fCircBasis F n (α ^ n))) = n) ∧
    (∀ (F : Type) [Field F], (∀ z : F, z ^ 2 ≠ -1) →
      bilinearRank (subspaceMatVecTensor (fCircBasis F 2 (-1))) = 3) ∧
    (∀ (F : Type) [Field F] (i : F), i ^ 2 = -1 → (2 : F) ≠ 0 →
      bilinearRank (subspaceMatVecTensor (fCircBasis F 2 (-1))) = 2) ∧
    (∀ (F : Type) [Field F], bilinearRank (polyModBinomTensor F 2 0) = 3)
  -- Sections 9–11: Toeplitz, Hankel, and triangular Toeplitz ranks over infinite fields (`2n - 1`).
  sec9_11_toep_hank_tri :
    (∀ (F : Type) [Field F] [Infinite F] {n : Nat}, 1 ≤ n →
      bilinearRank (subspaceMatVecTensor (toepBasis F n)) = 2 * n - 1) ∧
    (∀ (F : Type) [Field F] [Infinite F] {n : Nat}, 1 ≤ n →
      bilinearRank (subspaceMatVecTensor (hankBasis F n)) = 2 * n - 1) ∧
    (∀ (F : Type) [Field F] [Infinite F] {n : Nat}, 1 ≤ n →
      bilinearRank (polyModBinomTensor F n 0) = 2 * n - 1)
  -- Section 12 (`[YeLim16-E2]`): `Toep_n + Hank_n` exact dimension `4n - 4 < 4n - 3` and rank.
  sec12_e2_toepPlusHank :
    (∀ (F : Type) [Field F] {n : Nat}, 2 ≤ n →
      Module.finrank F (Submodule.span F (Set.range (toepBasis F n) ∪ Set.range (hankBasis F n))) =
        4 * n - 4 ∧
      Module.finrank F (Submodule.span F (Set.range (toepBasis F n) ∪ Set.range (hankBasis F n))) <
        4 * n - 3) ∧
    (∀ (F : Type) [Field F] {n : Nat}, 2 ≤ n → ∀ {ω : F},
      ω ^ (2 * n) = 1 → (∀ k : Nat, 0 < k → k < 2 * n → ω ^ k ≠ 1) → ((2 * n : Nat) : F) ≠ 0 →
        bilinearRank (subspaceMatVecTensor (toepPlusHankBasis F n)) = 4 * n - 4)
  -- Section 13: Kronecker rank multiplicativity and BTTB exact rank `(2k - 1)(2n - 1)`.
  sec13_kron_bttb :
    (∀ (F : Type) [Field F] {m₁ n₁ s₁ m₂ n₂ s₂ : Nat}
      (B₁ : Fin s₁ → Matrix (Fin m₁) (Fin n₁) F)
      (B₂ : Fin s₂ → Matrix (Fin m₂) (Fin n₂) F),
      LinearIndependent F B₁ → LinearIndependent F B₂ →
      bilinearRank (subspaceMatVecTensor B₁) = s₁ →
      bilinearRank (subspaceMatVecTensor B₂) = s₂ →
        bilinearRank (subspaceMatVecTensor (kronBasis B₁ B₂)) = s₁ * s₂) ∧
    (∀ (F : Type) [Field F] {k n : Nat}, 1 ≤ k → 1 ≤ n →
      (∃ pts : Fin (2 * k - 1) → F, Function.Injective pts) →
      (∃ pts : Fin (2 * n - 1) → F, Function.Injective pts) →
        bilinearRank (subspaceMatVecTensor (bttbBasis F k n)) = (2 * k - 1) * (2 * n - 1))
  -- Section 14 (`[YeLim16-E1]`): Repaired symmetric matrix–vector rank `n(n + 1)/2` & refutation.
  sec14_e1_symmetric :
    (∀ (F : Type) [Field F] [Infinite F] (n : Nat),
      bilinearRank (subspaceMatVecTensor (symBasis F n)) = n * (n + 1) / 2) ∧
    (∀ (F : Type) [Field F], (∃ pts : Fin 7 → F, Function.Injective pts) →
      bilinearRank (subspaceMatVecTensor (symBasis F 4)) = 10) ∧
    (paperSymRankSum 2 = 2 ∧ 2 * 3 / 2 = 3 ∧ paperSymRankSum 4 = 9 ∧ 4 * 5 / 2 = 10)
  -- Section 16 (`[YeLim16-E4]`, `[YeLim16-E5]`): Inline `9 × 9` Koszul lower bound and `2 × 2` commutator.
  sec16_e4_e5_commutator :
    (∀ (F : Type) [Field F] {T : Tensor3 F 3 3 3}, (koszulMat T).det ≠ 0 → 5 ≤ bilinearRank T) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      5 ≤ bilinearRank (commTensor2 F) ∧ bilinearRank (commTensor2 F) ≤ 6) ∧
    (∀ (F : Type) [CommRing F] (A B : Matrix (Fin 2) (Fin 2) F),
      comm2RepairedEval A B = A * B - B * A) ∧
    (∀ (F : Type) [CommRing F], (2 : F) ≠ 0 →
      (koszulMatBuggy (so3Tensor F)).det = 0 ∧ (koszulMat (so3Tensor F)).det = -2 ∧
      (koszulMatBuggy (sl2CommTensor F)).det = 0 ∧ (koszulMat (sl2CommTensor F)).det = 2)
  -- Section 17 (`[YeLim16-E3]`): Simultaneous `(AB, AB^f)` and `(AB, AB^g)` products & errata.
  sec17_e3_simultaneous :
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      bilinearRank (simulMatMulFTensor F) = 8 ∧
      Module.finrank F (Submodule.span F
        (Set.range (fun (k : Fin 8) (i j : Fin 4) => simulMatMulFTensor F i j k))) = 8) ∧
    (∀ (F : Type) [Field F], (2 : F) ≠ 0 → ∀ n : Nat,
      bilinearRank (simulMatMulFMultiTensor F n) ≤ 8 * n) ∧
    (∀ (F : Type) [Field F] {ω : F},
      ω ^ 8 = 1 → (∀ k : Nat, 0 < k → k < 8 → ω ^ k ≠ 1) → ((8 : Nat) : F) ≠ 0 →
        bilinearRank (simulMatMulGTensor F) = 8) ∧
    (∀ (F : Type) [Field F] {ω : F},
      ω ^ 8 = 1 → (∀ k : Nat, 0 < k → k < 8 → ω ^ k ≠ 1) → ((8 : Nat) : F) ≠ 0 →
        ∀ n : Nat, bilinearRank (simulMatMulGMultiTensor F n) ≤ 8 * n) ∧
    (∀ n : Nat, 1 ≤ n → n / 2 < n ∧ (1 : Nat) / 2 = 0 ∧ (3 : Nat) / 2 = 1)
  -- Cross-domain `IQS18` bridge on `skew3Tuple` (`commRank ≤ 2`, `ncRank = 3`, `5 ≤ bilinearRank ≤ 6`).
  iqs18_bridge :
    ¬ BlowupRegularAt (skew3Tuple (ZMod 3)) 1 ∧
    BlowupRegularAt (skew3Tuple (ZMod 3)) 2 ∧
    IsFullNCRankFR (skew3Tuple (ZMod 3)) ∧
    5 ≤ bilinearRank (subspaceMatVecTensor (skew3Tuple (ZMod 3))) ∧
    bilinearRank (subspaceMatVecTensor (skew3Tuple (ZMod 3))) ≤ 6
  -- Cross-domain `Type 0` clocked `BinaryMachine` bridge (`evaluate_actual_transitions`).
  clocked_tm0_bridge :
    ∀ [Fact (Nat.Prime 17)] (p : PNP.BinaryMachine.Program) (input : PNP.BinaryMachine.Word)
      (fuel : Nat) {b : Bool},
      PNP.BinaryMachine.evaluate p input fuel = some b →
        (∃ t ≤ fuel, ∃ final,
          PNP.ClockedSearch.Executes (Turing.TM0.step (PNP.BinaryMachine.machine p))
            (Turing.TM0.init (List.map some input)) t final ∧
          Turing.TM0.step (PNP.BinaryMachine.machine p) final = none ∧
          final.Tape.head = some b) ∧
        bilinearRank (simulMatMulFTensor (ZMod 3)) = 8 ∧
        bilinearRank (simulMatMulGTensor (ZMod 17)) = 8

/-- Canonical `[W151-A3]` Ye–Lim (2016) algebraic complexity atlas instance, proved cleanly inside
`{propext, Classical.choice, Quot.sound}` without black-box theorems or `Real`/`MeasureTheory`. -/
def yelim16_algebraic_rank_atlas : YeLim16AlgebraicRankPackage where
  sec2_matVec_rank := fun _ [_] {_ _} hm hn => cor3_3_matVec_rank_eq hm hn
  sec2_subalg_rank_le := fun _ [_] {_ _} T_A T_B J Pi h =>
    prop4_1_subalg_rank_le T_A T_B J Pi h
  sec4_field_sensitivity :=
    ⟨fun _ [_] h => fieldSensitiveTensor_rank_eq_three_of_no_sqrt_neg_one h,
     fun _ [_] i hi h2 => fieldSensitiveTensor_rank_eq_two_of_sqrt_neg_one i hi h2⟩
  sec3_cohn_umans_tpp :=
    ⟨fun _ [_] {_ _ _ _ _ _} {_ _} hR => thm5_2_generalized_cohn_umans hR,
     fun F [_] {_} [_] [_] [_] {_ _ _} S T U hTPP => thm5_1_tpp_rank_le F S T U hTPP⟩
  sec3_cyclic_poly_rank := fun _ [_] {_} hn {_} hωn hωp hn0 =>
    bilinearRank_polyModXSubOne hn hωn hωp hn0
  sec6_sparse_banded_tri :=
    ⟨fun _ [_] {_ _} S => prop6_1_sparse_rank S,
     fun _ [_] m n k l => cor6_2_banded_rank m n k l,
     cor6_2_typo_witness,
     fun _ [_] n => cor6_3_upperTriangular_rank n⟩
  sec7_8_circulant :=
    ⟨fun _ [_] {_} hn {_} hα {_} hωn hωp hn0 =>
      prop8_1_fCirculant_rank hn hα hωn hωp hn0,
     fun _ [_] h => prop8_2_skewCirc2_rank_eq_three h,
     fun _ [_] i hi h2 => prop8_2_skewCirc2_rank_eq_two i hi h2,
     fun _ [_] => prop8_1_fZero_rank_three_at_two⟩
  sec9_11_toep_hank_tri :=
    ⟨fun _ [_] [_] {_} hn => thm9_1_toep_rank_eq_of_infinite hn,
     fun _ [_] [_] {_} hn => cor10_1_hank_rank_eq_of_infinite hn,
     fun _ [_] [_] {_} hn => thm11_1_toepTri_rank_eq_of_infinite hn⟩
  sec12_e2_toepPlusHank :=
    ⟨fun _ [_] {_} hn => prop12_2_4n_sub_3_refuted hn,
     fun _ [_] {_} hn {_} hω hωp hn0 => prop12_2_toepPlusHank_rank_eq hn hω hωp hn0⟩
  sec13_kron_bttb :=
    ⟨fun _ [_] {_ _ _ _ _ _} B₁ B₂ h₁ h₂ hr₁ hr₂ =>
      thm13_3_kronBasis_rank_eq B₁ B₂ h₁ h₂ hr₁ hr₂,
     fun _ [_] {_ _} hk hn hp₁ hp₂ => prop13_4_bttb_rank_eq hk hn hp₁ hp₂⟩
  sec14_e1_symmetric :=
    ⟨fun _ [_] [_] n => prop14_1_sym_rank_eq_of_infinite n,
     fun _ [_] hpts => sym4_exact_rank_ten hpts,
     ⟨sym_e1_paper_sum_refuted.1, sym_e1_paper_sum_refuted.2.1,
      sym_e1_paper_sum_refuted.2.2.1, sym_e1_paper_sum_refuted.2.2.2.1⟩⟩
  sec16_e4_e5_commutator :=
    ⟨fun _ [_] {_} hdet => koszulMat_det_ne_zero_lower_bound hdet,
     fun _ [_] h2 => cor16_1_commTensor2_rank_bounds h2,
     fun _ [_] A B => yeLim16_e4_comm2_repaired_eq A B,
     fun F [_] h2 =>
       let hW := yeLim16_e5_koszul_sign_witness (F := F) h2
       ⟨hW.1, hW.2.1, hW.2.2.2.1, hW.2.2.2.2.1⟩⟩
  sec17_e3_simultaneous :=
    ⟨fun _ [_] h2 => prop17_3_simulMatMulF_rank_eq h2,
     fun _ [_] h2 n => cor17_4_simulMatMulF_multi_rank_le h2 n,
     fun _ [_] {_} hω8 hωp h80 => prop17_6_simulMatMulG_rank_eq hω8 hωp h80,
     fun _ [_] {_} hω8 hωp h80 n => cor17_7_simulMatMulG_multi_rank_le hω8 hωp h80 n,
     fun n hn => yeLim16_e3_cor17_7_floor_half_refuted n hn⟩
  iqs18_bridge := iqs18_skew3_yelim16_bridge.2
  clocked_tm0_bridge := fun [_] p input fuel {_} hEval =>
    let hB := binaryMachine_yelim16_clocked_bridge p input fuel hEval
    ⟨hB.1, hB.2.1, hB.2.2.1⟩

/-- Choice-free `decide` verification of finite arithmetic errata counts across `[YeLim16-E1..E3]`
(`bandedSupport` width, Toeplitz+Hankel `4n - 4 < 4n - 3`, repaired symmetric sums `n(n+1)/2`,
and `⌊n/2⌋ < n` swap counts). -/
theorem yelim16_finite_combinatorial_decide_checks :
    (bandedSupport 3 3 1 1).card = 7 ∧
    repairedSymRankSum 2 = 3 ∧
    repairedSymRankSum 4 = 10 ∧
    repairedSymRankSum 6 = 21 ∧
    (4 * 2 - 4 : Nat) < (4 * 2 - 3) ∧
    (1 : Nat) / 2 = 0 ∧
    (3 : Nat) / 2 = 1 := by
  decide

/-- Concrete finite-field witnesses instantiating `YeLim16` separations over `ZMod 3`, `ZMod 5`,
`ZMod 7`, and `ZMod 17`: field-sensitive rank (`3` vs `2`), Toeplitz+Hankel `n = 2` (`4 ≠ 5`),
symmetric `4 × 4` (`10 ≠ 9`), `2 × 2` commutator (`5 ≤ rank ≤ 6`), and simultaneous `2 × 2`
products (`rank = 8`). -/
theorem yelim16_concrete_field_witnesses
    [Fact (Nat.Prime 5)] [Fact (Nat.Prime 7)] [Fact (Nat.Prime 17)] :
    bilinearRank (fieldSensitiveTensor (ZMod 3)) = 3 ∧
    bilinearRank (fieldSensitiveTensor (ZMod 5)) = 2 ∧
    bilinearRank (subspaceMatVecTensor (toepPlusHankBasis (ZMod 5) 2)) = 4 ∧
    bilinearRank (subspaceMatVecTensor (symBasis (ZMod 7) 4)) = 10 ∧
    (5 ≤ bilinearRank (commTensor2 (ZMod 3)) ∧ bilinearRank (commTensor2 (ZMod 3)) ≤ 6) ∧
    bilinearRank (simulMatMulFTensor (ZMod 3)) = 8 ∧
    bilinearRank (simulMatMulGTensor (ZMod 17)) = 8 := by
  have hFS3 : bilinearRank (fieldSensitiveTensor (ZMod 3)) = 3 :=
    fieldSensitiveTensor_rank_eq_three_of_no_sqrt_neg_one (F := ZMod 3)
      (fun z => by fin_cases z <;> decide)
  have hFS5 : bilinearRank (fieldSensitiveTensor (ZMod 5)) = 2 :=
    fieldSensitiveTensor_rank_eq_two_of_sqrt_neg_one (F := ZMod 5) 2
      (by decide +revert) (by decide +revert)
  have hTH5 : bilinearRank (subspaceMatVecTensor (toepPlusHankBasis (ZMod 5) 2)) = 4 :=
    prop12_2_toepPlusHank_n2_rank_eq_four (F := ZMod 5) (ω := 2)
      (by clear hFS5; decide +revert)
      (fun k hk1 hk2 => by clear hFS5; interval_cases k <;> decide +revert)
      (by clear hFS5; decide +revert)
  have hSym7 : bilinearRank (subspaceMatVecTensor (symBasis (ZMod 7) 4)) = 10 :=
    sym4_exact_rank_ten (F := ZMod 7)
      ⟨fun i => (i.val : ZMod 7), fun a b hab => Fin.ext (by
        have ha := a.isLt; have hb := b.isLt
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide +revert))⟩
  have hComm := cor16_1_commTensor2_rank_bounds (F := ZMod 3) (by decide)
  have hSim := simultaneous_products_finite_field_witnesses
  exact ⟨hFS3, hFS5, hTH5, hSym7, hComm, hSim.1, hSim.2⟩

/-- Unified `[W151-A3]` summary theorem bundling the full `YeLim16` atlas package, all finite
combinatorial errata refutations, and the `ZMod 3`/`5`/`7`/`17` certified separations. -/
theorem yelim16_unified_rank_synthesis
    [Fact (Nat.Prime 5)] [Fact (Nat.Prime 7)] [Fact (Nat.Prime 17)] :
    Nonempty YeLim16AlgebraicRankPackage ∧
    ((bandedSupport 3 3 1 1).card = 7 ∧ repairedSymRankSum 4 = 10) ∧
    (bilinearRank (fieldSensitiveTensor (ZMod 3)) = 3 ∧
      bilinearRank (fieldSensitiveTensor (ZMod 5)) = 2 ∧
      bilinearRank (subspaceMatVecTensor (toepPlusHankBasis (ZMod 5) 2)) = 4 ∧
      bilinearRank (subspaceMatVecTensor (symBasis (ZMod 7) 4)) = 10 ∧
      5 ≤ bilinearRank (commTensor2 (ZMod 3)) ∧
      bilinearRank (commTensor2 (ZMod 3)) ≤ 6 ∧
      bilinearRank (simulMatMulFTensor (ZMod 3)) = 8 ∧
      bilinearRank (simulMatMulGTensor (ZMod 17)) = 8) := by
  have hFin := yelim16_finite_combinatorial_decide_checks
  have hWit := yelim16_concrete_field_witnesses
  exact ⟨⟨yelim16_algebraic_rank_atlas⟩, ⟨hFin.1, hFin.2.2.1⟩,
    ⟨hWit.1, hWit.2.1, hWit.2.2.1, hWit.2.2.2.1,
     hWit.2.2.2.2.1.1, hWit.2.2.2.2.1.2, hWit.2.2.2.2.2.1, hWit.2.2.2.2.2.2⟩⟩

end PNP.YeLim16AlgebraicRankAtlas
