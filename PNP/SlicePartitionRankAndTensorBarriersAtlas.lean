/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TensorSliceAndPartitionRankCore
import PNP.CrootLevPachEllenbergGijswijtCapSet
import PNP.NaslundSawinSunflowerAndKRightCorners
import PNP.EGOWSubadditiveRankMeasureCore
import PNP.HK71BilinearTensorRankCore
import PNP.MatrixMulTensorRankHK71Atlas
import PNP.MonotoneKWAndRazborovBarrier
import PNP.AlonBoppanaSunflowerApproxCore
import PNP.RossmanQuasiSunflowersAndBoundedApprox
import PNP.Dvir09FiniteFieldKakeyaCore
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Slice Rank, Partition Rank, and Tensor/Complexity Barriers Atlas

This synthesis atlas imports zero Mathlib modules directly; it unites the slice-rank,
partition-rank, Croot–Lev–Pach, Ellenberg–Gijswijt, Naslund–Sawin, Naslund `k`-right-corner, and
Alon–Shpilka–Umans modules with the repository's live tensor-rank, sunflower, polynomial-method,
and complexity-barrier anchors:

1. **Tensor-Rank Hierarchy & `EGOW` / `HK71` Bridge (`Section 1`):**
   Identifies `tensor3ToKTensor` with `PNP.MatrixMulTensorRankHK71Atlas.tensor3ToEGOW`, proves
   `partitionRank ≤ sliceRank ≤ bilinearRank` for every cubic 3-tensor, and packages the exact
   four-way rank hierarchy on `2 × 2` matrix multiplication `⟨2, 2, 2⟩` over every field `F`:
   `partitionRank = sliceRank = 4 < 7 = bilinearRank` (uniting Strassen (1969),
   `doi:10.1007/bf02165411`, and Hopcroft–Kerr (1971), `doi:10.1137/0120004`, with Tao's slice rank
   and Naslund's partition rank), alongside the `k ≥ 4` strict separation `pr = 1 < 2 = sr` and the
   Efremenko–Garg–Oliveira–Wigderson (2018) linear-rank ceiling (`doi:10.4230/LIPIcs.ITCS.2018.1`).
2. **Sunflower Triad Bridge (`Section 2`):**
   Establishes the formal equivalence between `IsThreeSunflower` and
   `PNP.MonotoneKWAndRazborovBarrier.IsSunflower` on `3`-element families, and synthesizes the
   three sunflower regimes side by side:
   - Erdős–Rado (1960, `doi:10.1112/jlms/s1-35.1.85`) / Alon–Boppana (`ab_erdos_rado_sunflower`,
     small set-size `ℓ` regime `ℓ! · 2^ℓ`),
   - Naslund–Sawin (2017, `doi:10.1017/fms.2017.12`, dense `𝒫(Fin n)` regime
     `3(n + 1)(3 / 2^{2/3})ⁿ` plus exact maxima `2, 3, 5, 8` on `n = 1..4`), and
   - Rossman's probabilistic quasi-sunflower lemma (`rossman_quasi_sunflower_lemma`).
3. **Finite-Field Polynomial-Method Duality Bridge (`Section 3`):**
   Pairs Dvir's (2009) finite-field Kakeya *lower* bound (`dvir09_kakeya_lower_bound`,
   `Nat.choose (n + q - 1) n ≤ |K|`) with Ellenberg–Gijswijt's (2017,
   `doi:10.4007/annals.2017.185.1.8`) exponential cap-set *upper* bound, Croot–Lev–Pach's (2017,
   `doi:10.4007/annals.2017.185.1.7`) `ℤ₄ⁿ` `2`-torsion dichotomy, and Naslund's (2020,
   `doi:10.1016/j.jcta.2019.105190`) polynomial-in-`n` `k`-right-corner *upper* bound.
4. **Complexity-Barrier Synthesis (`Section 4`):**
   Presents the **Peano-free unconditional atlas** (`slice_partition_rank_unconditional_atlas`)
   combining tensor barriers, Alon–Shpilka–Umans (2013, `doi:10.1007/s00037-013-0060-1`, with
   `ω = 2` explicitly OPEN), Razborov–Rudich natural proofs (`razborov_rudich_natural_proofs_barrier`),
   and choice-free constructive separations (`unconditional_constructive_separations_choice_free`),
   followed by the single isolated `[Entailment.Consistent Peano]` capstone
   (`slice_partition_rank_peano_grand_barrier_capstone`) connecting to
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Prior Formalization Credits

Concurrent and related Lean 4 formalizations include `google-deepmind/formal-papers`
(`91adefe6`, 2026-12-05, `SliceRank.lean`, `PartitionRank.lean`, `CrootLevPach.lean`),
`atlas-lean` (`CapSetDimThree`, `CapSetDimFour`), `cslib-frontier` (`SumsetCover`), and `mathlib4`.
This atlas records the non-duplicated cross-domain bridges into `EGOW` `SubadditiveMeasure`, `HK71`
bilinear tensor rank, `AlonBoppana` / `Rossman` sunflowers, `Dvir09` Kakeya, `NaturalProofsBarrier`,
and `GrandBarrierSynthesis`.
-/

set_option autoImplicit false

namespace PNP.SlicePartitionRankAndTensorBarriersAtlas

open PNP.TensorSliceAndPartitionRankCore
open PNP.CrootLevPachEllenbergGijswijtCapSet
open PNP.NaslundSawinSunflowerAndKRightCorners
open PNP.EGOWSubadditiveRankMeasureCore
open PNP.HK71BilinearTensorRankCore
open PNP.MatrixMulTensorRankHK71Atlas
open PNP.AlonBoppanaSunflowerApproxCore
open PNP.RossmanQuasiSunflowersAndBoundedApprox
open PNP.Dvir09FiniteFieldKakeyaCore
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis

/-! ## Section 1: `EGOW` `SubadditiveMeasure` & `HK71` Bilinear Tensor Rank Bridge -/

/-- `tensor3ToKTensor` (from `TensorSliceAndPartitionRankCore`) agrees identically with
`tensor3ToEGOW` (from `MatrixMulTensorRankHK71Atlas`) on every cubic 3-tensor `T : Tensor3 F n n n`. -/
theorem tensor3ToKTensor_eq_tensor3ToEGOW {F : Type*} {n : Nat} (T : Tensor3 F n n n) :
    tensor3ToKTensor T = tensor3ToEGOW T :=
  rfl

/-- **Universal Cubic 3-Tensor Rank Chain (`partitionRank_le_sliceRank_le_bilinearRank`):**
For every cubic 3-tensor `T : Tensor3 F n n n` over any commutative semiring `F`,
`partitionRank (tensor3ToEGOW T) = sliceRank (tensor3ToEGOW T) ≤ bilinearRank T`. -/
theorem partitionRank_eq_sliceRank_le_bilinearRank {F : Type*} [CommSemiring F] {n : Nat}
    (T : Tensor3 F n n n) :
    partitionRank (by omega : 2 ≤ 3) (tensor3ToEGOW T) =
      sliceRank (by omega : 1 ≤ 3) (tensor3ToEGOW T) ∧
    sliceRank (by omega : 1 ≤ 3) (tensor3ToEGOW T) ≤ bilinearRank T := by
  have htr : HasTensorRankAtMost (tensor3ToEGOW T) (bilinearRank T) :=
    (hasBilinearDecomp_iff_egowHasTensorRankAtMost T).mp (hasBilinearDecomp_bilinearRank T)
  exact ⟨partitionRank_eq_sliceRank_three (tensor3ToEGOW T),
    sliceRank_le_of_hasTensorRankAtMost (by omega : 1 ≤ 3) htr⟩

/-- **Exact `2 × 2` Matrix-Multiplication Rank Hierarchy (`matMul2x2_exact_rank_hierarchy`):**
Over every field `F`, the `⟨2, 2, 2⟩` matrix-multiplication tensor satisfies:
- `partitionRank = 4`,
- `sliceRank = 4` (hitting the maximum possible slice rank `N = 4` in `TensorSpace F 3 4`),
- bilinear tensor rank `= 7` (`HasTensorRankAtMost · 7 ∧ ¬ HasTensorRankAtMost · 6`, Strassen '69
  + Hopcroft–Kerr '71),
exhibiting a strict gap `4 < 7` between slice/partition rank and bilinear tensor rank over every
field `F`. -/
theorem matMul2x2_exact_rank_hierarchy (F : Type*) [Field F] :
    partitionRank (by omega : 2 ≤ 3) (tensor3ToEGOW (matMulTensor F 2 2 2)) = 4 ∧
    sliceRank (by omega : 1 ≤ 3) (tensor3ToEGOW (matMulTensor F 2 2 2)) = 4 ∧
    HasTensorRankAtMost (tensor3ToEGOW (matMulTensor F 2 2 2)) 7 ∧
    ¬ HasTensorRankAtMost (tensor3ToEGOW (matMulTensor F 2 2 2)) 6 := by
  have hsr : sliceRank (by omega : 1 ≤ 3) (tensor3ToEGOW (matMulTensor F 2 2 2)) = 4 :=
    (matMul2x2_sliceRank_eq_four F).1
  have hpr : partitionRank (by omega : 2 ≤ 3) (tensor3ToEGOW (matMulTensor F 2 2 2)) = 4 := by
    rw [partitionRank_eq_sliceRank_three, hsr]
  have hhk := hk71_matMul_two_by_two_egow_exact_rank F
  exact ⟨hpr, hsr, hhk.1, hhk.2⟩

/-- **`EGOW` Subadditive-Measure & `k ≥ 4` Strict Separation Bridge:**
Packages (1) the `EGOW` linear-rank ceiling on 3-tensors (`egow_3tensor_rank_ceiling`),
(2) the trivial slice-rank ceiling `sliceRank T ≤ N` (`sliceRank_le_dim`, showing slice rank is a
linear-in-`N` `SubadditiveMeasure` whereas `bilinearRank` can be superlinear), and (3) the strict
`partitionRank < sliceRank` separation (`pr = 1 < 2 = sr`) for all orders `k ≥ 4` over every field. -/
theorem egow_subadditive_measure_and_rank_separation_bridge (F : Type*) [Field F] :
    (∀ {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      {n r : Nat} (M : LinearRankMeasure F (TensorSpace F 3 n) I J),
      (∀ v : Fin 3 → (Fin n → F), M.rank (rankOneTensor v) ≤ r) →
      (Infinite F ∨ ∃ (hFin : Fintype F), r + 2 ≤ @Fintype.card F hFin) →
      ∀ T : TensorSpace F 3 n, M.rank T ≤ (6 * n + 2) * r) ∧
    (∀ {k N : Nat} (hk : 1 ≤ k) (T : TensorSpace F k N),
      (sliceRankMeasure F (Fin N) hk).val T ≤ N) ∧
    (∀ {k : Nat} (hk : 4 ≤ k),
      partitionRank (by omega : 2 ≤ k) (prodIdTensor F hk) = 1 ∧
      sliceRank (by omega : 1 ≤ k) (prodIdTensor F hk) = 2) :=
  ⟨fun M hrank hF T => egow_3tensor_rank_ceiling M hrank hF T,
   fun hk T => sliceRank_le_dim hk T,
   fun hk => ⟨(prodIdTensor_partitionRank_lt_sliceRank F hk).1,
     (prodIdTensor_partitionRank_lt_sliceRank F hk).2.1⟩⟩

/-! ## Section 2: Sunflower Triad Bridge (Erdős–Rado, Naslund–Sawin, Rossman) -/

/-- **Sunflower Predicate Equivalence (`isThreeSunflower_iff_mkwb_isSunflower`):**
Three sets `A, B, C : Finset (Fin n)` form a `3`-sunflower in the sense of `IsThreeSunflower`
if and only if `{A, B, C}` has cardinality `3` and satisfies
`PNP.MonotoneKWAndRazborovBarrier.IsSunflower {A, B, C} core` for some `core`. -/
theorem isThreeSunflower_iff_mkwb_isSunflower {n : Nat} (A B C : Finset (Fin n)) :
    IsThreeSunflower A B C ↔
      ({A, B, C} : Finset (Finset (Fin n))).card = 3 ∧
        ∃ core : Finset (Fin n),
          PNP.MonotoneKWAndRazborovBarrier.IsSunflower ({A, B, C} : Finset (Finset (Fin n))) core := by
  constructor
  · rintro ⟨hab, hac, hbc, h1, h2⟩
    have hcard : ({A, B, C} : Finset (Finset (Fin n))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp [hab, hac]
    refine ⟨hcard, A ∩ B, fun X hX Y hY hXY => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
    · exact absurd rfl hXY
    · rfl
    · exact h1.symm
    · rw [Finset.inter_comm]
    · exact absurd rfl hXY
    · exact h2.symm
    · rw [Finset.inter_comm, h1]
    · rw [Finset.inter_comm, h2]
    · exact absurd rfl hXY
  · rintro ⟨hcard, core, hsun⟩
    have hne : A ≠ B ∧ A ≠ C ∧ B ≠ C := by
      refine ⟨?_, ?_, ?_⟩
      · intro h; subst h
        have hle : ({A, A, C} : Finset (Finset (Fin n))).card ≤ 2 := by
          have : ({A, A, C} : Finset (Finset (Fin n))) = {A, C} := by ext x; simp
          rw [this]; exact Finset.card_le_two
        omega
      · intro h; subst h
        have hle : ({A, B, A} : Finset (Finset (Fin n))).card ≤ 2 := by
          have : ({A, B, A} : Finset (Finset (Fin n))) = {A, B} := by ext x; simp [or_comm]
          rw [this]; exact Finset.card_le_two
        omega
      · intro h; subst h
        have hle : ({A, B, B} : Finset (Finset (Fin n))).card ≤ 2 := by
          have : ({A, B, B} : Finset (Finset (Fin n))) = {A, B} := by ext x; simp
          rw [this]; exact Finset.card_le_two
        omega
    have hAB : A ∩ B = core := hsun A (by simp) B (by simp) hne.1
    have hAC : A ∩ C = core := hsun A (by simp) C (by simp) hne.2.1
    have hBC : B ∩ C = core := hsun B (by simp) C (by simp) hne.2.2
    exact ⟨hne.1, hne.2.1, hne.2.2, hAB.trans hAC.symm, hAB.trans hBC.symm⟩

/-- **Family-Level Sunflower-Free Equivalence (`isThreeSunflowerFree_iff_no_mkwb_three_sunflower`):**
`IsThreeSunflowerFree ℱ` holds if and only if `ℱ` contains no `3`-element subset `S ⊆ ℱ` forming a
`MonotoneKWAndRazborovBarrier.IsSunflower S core`. -/
theorem isThreeSunflowerFree_iff_no_mkwb_three_sunflower {n : Nat}
    (ℱ : Finset (Finset (Fin n))) :
    IsThreeSunflowerFree ℱ ↔
      ∀ S ⊆ ℱ, ∀ core : Finset (Fin n),
        S.card = 3 → ¬ PNP.MonotoneKWAndRazborovBarrier.IsSunflower S core := by
  constructor
  · intro hfree S hSsub core hScard hsun
    obtain ⟨A, B, C, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hScard
    have hA : A ∈ ℱ := hSsub (by simp)
    have hB : B ∈ ℱ := hSsub (by simp)
    have hC : C ∈ ℱ := hSsub (by simp)
    have hcard : ({A, B, C} : Finset (Finset (Fin n))).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
      simp [hab, hac]
    exact hfree A hA B hB C hC
      ((isThreeSunflower_iff_mkwb_isSunflower A B C).mpr ⟨hcard, core, hsun⟩)
  · intro hno A hA B hB C hC hsf
    obtain ⟨hcard, core, hsun⟩ := (isThreeSunflower_iff_mkwb_isSunflower A B C).mp hsf
    have hsub : ({A, B, C} : Finset (Finset (Fin n))) ⊆ ℱ := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl <;> assumption
    exact hno {A, B, C} hsub core hcard hsun

/-- **Dual-Regime `3`-Sunflower-Free Bound (Erdős–Rado vs. Naslund–Sawin):**
Every `3`-sunflower-free family `ℱ ⊆ 𝒫(Fin n)` whose sets have cardinality at most `ℓ` satisfies
*simultaneously*:
1. the Erdős–Rado / Alon–Boppana set-size bound `ℱ.card ≤ ℓ! · 2^ℓ` (tight when `ℓ ≪ n`), and
2. the Naslund–Sawin dense-universe slice-rank bound `ℱ.card ≤ 3(n + 1) · binomSum n (n / 3)`
   (exponentially beating `2ⁿ` when `ℓ ≈ n / 2`). -/
theorem erdos_rado_and_naslund_sawin_dual_bound {n ℓ : Nat}
    (ℱ : Finset (Finset (Fin n)))
    (hfree : IsThreeSunflowerFree ℱ)
    (hcard : ∀ A ∈ ℱ, A.card ≤ ℓ) :
    ℱ.card ≤ ℓ.factorial * 2 ^ ℓ ∧
      ℱ.card ≤ 3 * (n + 1) * binomSum n (n / 3) := by
  refine ⟨?_, naslund_sawin_sunflower_exact ℱ hfree⟩
  by_contra hlt
  have hbig : ℓ.factorial * (3 - 1) ^ ℓ < ℱ.card := by
    change ℓ.factorial * 2 ^ ℓ < ℱ.card
    omega
  obtain ⟨S, hSsub, core, hScard, hsun⟩ :=
    ab_erdos_rado_sunflower ℓ 3 (by omega) ℱ hcard hbig
  exact (isThreeSunflowerFree_iff_no_mkwb_three_sunflower ℱ).mp hfree S hSsub core hScard hsun

/-- **Three-Regime Sunflower Atlas (Erdős–Rado + Naslund–Sawin + Rossman Quasi-Sunflowers):**
Unites the classical Erdős–Rado sunflower lemma, Naslund–Sawin's exponential `3`-sunflower-free
bound (with verified exact `𝒫(Fin 1..4)` maxima `2, 3, 5, 8`), and Rossman's probabilistic
quasi-sunflower lemma in one cross-domain theorem. -/
theorem sunflower_triad_atlas :
    (∀ {n ℓ : Nat} (ℱ : Finset (Finset (Fin n))),
      IsThreeSunflowerFree ℱ → (∀ A ∈ ℱ, A.card ≤ ℓ) →
        ℱ.card ≤ ℓ.factorial * 2 ^ ℓ ∧ ℱ.card ≤ 3 * (n + 1) * binomSum n (n / 3)) ∧
    ((∃ ℱ : Finset (Finset (Fin 4)), IsThreeSunflowerFree ℱ ∧ ℱ.card = 8) ∧
      (∀ ℱ : Finset (Finset (Fin 4)), IsThreeSunflowerFree ℱ → ℱ.card ≤ 8)) ∧
    (∀ {n w : Nat} {p γ : ℝ}, 0 < p → p ≤ 1 → 1 ≤ γ →
      ∀ (F : Finset (Finset (PNP.RossmanThresholdGraphPatternCore.UndirEdge n))),
        (∀ A ∈ F, A.card ≤ w) → (2 ^ (w + 2) * γ) ^ w < thresholdWeight p F →
        ∃ B : Finset (PNP.RossmanThresholdGraphPatternCore.UndirEdge n),
          (∃ A ∈ F, B ⊂ A) ∧ IsQuasiSunflower p γ (F.filter fun A => B ⊆ A) B) :=
  ⟨fun ℱ hfree hcard => erdos_rado_and_naslund_sawin_dual_bound ℱ hfree hcard,
   sunflower3_max_dim4,
   fun hp0 hp1 hγ F hw hheavy => rossman_quasi_sunflower_lemma hp0 hp1 hγ F hw hheavy⟩

/-! ## Section 3: Finite-Field Polynomial-Method Duality Bridge -/

/-- **Finite-Field Polynomial-Method Duality (`polynomial_method_duality_over_finite_field`):**
Over every finite field `F : Type` of cardinality `q`, the same low-degree polynomial vanishing /
dimension-counting engine drives three complementary structural bounds in `Fⁿ`:
1. **Dvir (2009) Kakeya *lower* bound:** every Kakeya set `K ⊆ Fⁿ` (`n ≥ 1`) satisfies
   `Nat.choose (n + q - 1) n ≤ K.card` and `qⁿ ≤ n! · K.card`;
2. **Ellenberg–Gijswijt (2017) cap-set *exponential upper* bound:** when `(2 : F) ≠ 0`, there
   exists `c < q` such that every cap set `A ⊆ Fⁿ` satisfies `(A.card : ℝ) ≤ 3 · cⁿ`;
3. **Naslund (2020) `k`-right-corner *polynomial upper* bound:** for `k ≥ 2` with `(k! : F) ≠ 0`,
   every `k`-right-corner-free `A ⊆ Fⁿ` satisfies
   `A.card ≤ 2^{k(k+1)/2} · Nat.choose (n + k(k-1)(q-1)) (k(k-1)(q-1))`. -/
theorem polynomial_method_duality_over_finite_field (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    (∀ {n : Nat}, 0 < n → ∀ {K : Finset (Fin n → F)}, IsKakeyaSet K →
      Nat.choose (n + Fintype.card F - 1) n ≤ K.card ∧
        (Fintype.card F) ^ n ≤ n.factorial * K.card) ∧
    ((2 : F) ≠ 0 → ∃ c : ℝ, 0 < c ∧ c < (Fintype.card F : ℝ) ∧
      ∀ (n : Nat) (A : Finset (Fin n → F)), IsCapSet A → (A.card : ℝ) ≤ 3 * c ^ n) ∧
    (∀ {k n : Nat}, 2 ≤ k → (k.factorial : F) ≠ 0 →
      ∀ (A : Finset (Fin n → F)), IsKRightCornerFree k A →
        A.card ≤ 2 ^ (k * (k + 1) / 2) *
          Nat.choose (n + k * (k - 1) * (Fintype.card F - 1))
            (k * (k - 1) * (Fintype.card F - 1))) :=
  ⟨fun hn _ hK => ⟨dvir09_kakeya_lower_bound hn hK, dvir09_kakeya_factorial_bound hn hK⟩,
   fun hchar2 => ellenberg_gijswijt_general_q_exp F hchar2,
   fun hk hchar A hfree => naslund_kRightCorner_poly_bound hk hchar A hfree⟩

/-- **Cap-Set & `ℤ₄ⁿ` `2`-Torsion Landmark Summary (`cap_set_and_z4_torsion_summary`):**
Unites the concrete `𝔽₃ⁿ` Ellenberg–Gijswijt exponential bound (`≤ 3 · 2.756ⁿ`), the exact `𝔽₃³`
maximum (`9`), the Croot–Lev–Pach `ℤ₄ⁿ` `2`-torsion dichotomy (sharp `2ⁿ` for `x ≠ y` vs.
`≤ 3 · (3 · 2^{1/3})ⁿ` for pairwise-distinct `x ≠ z`), and the exact `ℤ₄²` separation (`4` vs. `6`). -/
theorem cap_set_and_z4_torsion_summary :
    (∀ (n : Nat) (A : Finset (Fin n → ZMod 3)),
      IsCapSet A → (A.card : ℝ) ≤ 3 * (2.756 : ℝ) ^ n) ∧
    ((∃ A : Finset (Fin 3 → ZMod 3), IsCapSet A ∧ A.card = 9) ∧
      (∀ A : Finset (Fin 3 → ZMod 3), IsCapSet A → A.card ≤ 9)) ∧
    (∀ (n : Nat),
      (∃ A : Finset (Fin n → ZMod 4), IsThreeAPFreeZ4Strong A ∧ A.card = 2 ^ n) ∧
      (∀ A : Finset (Fin n → ZMod 4), IsThreeAPFreeZ4Strong A → A.card ≤ 2 ^ n)) ∧
    (∀ (n : Nat) (A : Finset (Fin n → ZMod 4)),
      IsThreeAPFreeZ4Distinct A →
        (A.card : ℝ) ≤ 3 * (3 * (2 : ℝ) ^ ((1 : ℝ) / 3)) ^ n) ∧
    (((∃ A : Finset (Fin 2 → ZMod 4), IsThreeAPFreeZ4Strong A ∧ A.card = 4) ∧
      (∀ A : Finset (Fin 2 → ZMod 4), IsThreeAPFreeZ4Strong A → A.card ≤ 4)) ∧
     ((∃ A : Finset (Fin 2 → ZMod 4), IsThreeAPFreeZ4Distinct A ∧ A.card = 6) ∧
      (∀ A : Finset (Fin 2 → ZMod 4), IsThreeAPFreeZ4Distinct A → A.card ≤ 6))) :=
  ⟨fun n A hA => (ellenberg_gijswijt_f3_exp n A hA).2.2,
   f3_dim3_max_capSet,
   fun n => ⟨clp_z4_strong_sharp n, fun A hA => clp_z4_strong_card_le_two_pow A hA⟩,
   fun n A hA => (clp_z4_distinct_exp_bound n A hA).2.2,
   z4_dim2_max_strong_vs_distinct⟩

/-! ## Section 4: Unconditional Barrier Atlas & Isolated Peano Grand-Barrier Capstone -/

/-- **Peano-Free Unconditional Tensor & Complexity Barrier Atlas
(`slice_partition_rank_unconditional_atlas`):**
Synthesizes without any Peano-consistency hypothesis:
1. Exact `⟨2, 2, 2⟩` rank hierarchy (`pr = sr = 4 < 7 = R`) over every field `F`;
2. Strict `pr < sr` separation (`1 < 2`) for all orders `k ≥ 4` over every field `F`;
3. `𝔽₃ⁿ` / `ℤ₄ⁿ` cap-set & `2`-torsion bounds (`cap_set_and_z4_torsion_summary`);
4. Three-regime sunflower atlas (`sunflower_triad_atlas`);
5. Alon–Shpilka–Umans (2013) Strong-USP capacity bound, conditional barrier against
   `HasCKSUFullCapacityUSPs`, and unconditional refutation of `HasLargeF3CapSets` (leaving `ω = 2`
   explicitly OPEN);
6. Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`);
7. Choice-free constructive separations (`unconditional_constructive_separations_choice_free`). -/
theorem slice_partition_rank_unconditional_atlas :
    (∀ (F : Type) [Field F],
      partitionRank (by omega : 2 ≤ 3) (tensor3ToEGOW (matMulTensor F 2 2 2)) = 4 ∧
      sliceRank (by omega : 1 ≤ 3) (tensor3ToEGOW (matMulTensor F 2 2 2)) = 4 ∧
      HasTensorRankAtMost (tensor3ToEGOW (matMulTensor F 2 2 2)) 7 ∧
      ¬ HasTensorRankAtMost (tensor3ToEGOW (matMulTensor F 2 2 2)) 6) ∧
    (∀ (F : Type) [Field F] {k : Nat} (hk : 4 ≤ k),
      partitionRank (by omega : 2 ≤ k) (prodIdTensor F hk) = 1 ∧
      sliceRank (by omega : 1 ≤ k) (prodIdTensor F hk) = 2) ∧
    (∀ (k : Nat) (U : Finset (Fin k → Fin 3)),
      IsStrongUSP U → (U.card : ℝ) ≤ 3 * cksuCapacityBase ^ k) ∧
    (∀ c : ℝ, MulticoloredSunflowerConjectureBelow c → ¬ HasCKSUFullCapacityUSPs) ∧
    (¬ HasLargeF3CapSets) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨fun F _ => matMul2x2_exact_rank_hierarchy F,
   fun F _ _ hk => ⟨(prodIdTensor_partitionRank_lt_sliceRank F hk).1,
     (prodIdTensor_partitionRank_lt_sliceRank F hk).2.1⟩,
   asu_barrier_status_summary.1,
   asu_barrier_status_summary.2.1,
   asu_barrier_status_summary.2.2,
   fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
   unconditional_constructive_separations_choice_free.1⟩

/-- **Isolated Peano-Consistency Grand-Barrier Capstone
(`slice_partition_rank_peano_grand_barrier_capstone`):**
The *sole* theorem in this four-module development carrying `[Entailment.Consistent Peano]`,
pairing the unconditional slice/partition-rank and ASU barrier atlas with the repository's
four-barrier synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem slice_partition_rank_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (F : Type) [Field F],
      partitionRank (by omega : 2 ≤ 3) (tensor3ToEGOW (matMulTensor F 2 2 2)) = 4 ∧
      sliceRank (by omega : 1 ≤ 3) (tensor3ToEGOW (matMulTensor F 2 2 2)) = 4 ∧
      HasTensorRankAtMost (tensor3ToEGOW (matMulTensor F 2 2 2)) 7 ∧
      ¬ HasTensorRankAtMost (tensor3ToEGOW (matMulTensor F 2 2 2)) 6) ∧
    (¬ HasLargeF3CapSets) ∧
    (∀ c : ℝ, MulticoloredSunflowerConjectureBelow c → ¬ HasCKSUFullCapacityUSPs) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have h1 := slice_partition_rank_unconditional_atlas
  have h4 := four_barrier_and_escape_route_synthesis
  exact ⟨h1.1, h1.2.2.2.2.1, h1.2.2.2.1,
    ⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.1, h4.1.1.2.2.2.1, h4.1.1.2.2.2.2.1⟩⟩

end PNP.SlicePartitionRankAndTensorBarriersAtlas
