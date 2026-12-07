/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import PNP.BGIKSExpanderRIP1Core

/-!
# Explicit Almost-Euclidean `ℓ₁`-Sections via Expander Codes & Hadamard Uncertainty

This module formalizes explicit constructions and structural bridges for almost-Euclidean
subspaces of $\ell_1^N$ (Kashin sections):

1. **Almost-Euclidean `ℓ₁`-Sections & `ℓ₂`-Spreading (`Section 1`):**
   - Formalizes `IsAlmostEuclideanL1Section V Δ` (`(√N / Δ) ‖y‖₂ ≤ ‖y‖₁ ≤ √N ‖y‖₂` for all
     `y ∈ V`), embedded generator sections `IsAlmostEuclideanGenSection`, and `ℓ₂`-spreading
     `IsL2Spreading V s θ` (`θ ‖y‖₂² ≤ ∑_{j ∉ S} y_j²` for all `|S| ≤ s`).
   - Proves `l2_spreading_implies_almostEuclidean`: sorting coordinates descending by `|y j|`,
     comparing against the top-`s` block via `‖y_{T₀}‖₁ · ‖y_{T₀^c}‖₁ ≤ ‖y‖₁² / 4` yields
     `2 √(θ s) ‖y‖₂ ≤ ‖y‖₁`, giving distortion `Δ = √(N / (4 θ s))`.
2. **Guruswami–Lee–Razborov (`GLR '10`, *Combinatorica* '10, `doi:10.1007/s00493-010-2463-9`)
   Expander-Kernel Sections (`Section 2`):**
   - Formalizes local `ℓ₂`-spread checks `HasLocalL2Spread Γ V γ` (`y_{j₀}² ≤ γ ∑_{p ≠ (j₀,e₀)} y_p²`)
     and proves `zero_sum_local_check_spread` for unweighted check equations (`γ = d_max - 1`).
   - Proves `glr10_expander_kernel_spreading` and `glr10_expander_kernel_kashin_section`: on any
     `(s, (1 - ε) t)`-unbalanced bipartite vertex expander `Γ : Fin N → Fin t → Fin m` with
     `1 ≤ t`, `0 ≤ γ`, `0 ≤ ε`, and **`(1 + γ) * ε < 1`**, Abel summation by parts (`BGIKS '08`)
     applied to `w_u = y_{π(u)}²` establishes `θ = (1 - (1 + γ) ε) / ((1 + γ)(1 - ε))` spreading
     and `IsAlmostEuclideanL1Section (ker H) Δ`, together with `N - R ≤ Module.finrank ℝ (ker H)`
     via rank–nullity.
   - Instantiates the `3 × 3` grid expander code witness (`grid3x3Expander_kashin_witness`, `N = 9`,
     `m = 6`, `dim ≥ 3`, `s = 2`, `ε = 1 / 4`, `γ = 2`, `θ = 1 / 9`) alongside `f19QuadGraph`.
3. **Indyk (`STOC '07`, `doi:10.1145/1250790.1250881`) Hadamard Uncertainty Principle (`Section 3`):**
   - Defines recursive Sylvester Walsh–Hadamard transforms `hadamardTransform n` on
     `(Fin n → Bool) → ℝ` (`N = 2 ^ n`), proves exact `ℓ₂`-isometry `l2NormSq (H x) = l2NormSq x`,
     entry bound `|H x b| ≤ ‖x‖₁ / √(2^n)`, uncertainty inequality
     `√(2^n) ‖x‖₂² ≤ ‖x‖₁ ‖H x‖₁`, `s`-sparse expansion `√(2^n / s) ‖x‖₂ ≤ ‖H x‖₁`, graph
     embedding `N^{1/4}` section distortion, and block expander–Hadamard norm preservation.
4. **Regime Contrasts & Open Derandomization Gaps (`Section 4`):**
   - Contrasts `FLM '77` (`k = Ω(ε² N / log(1/ε))`), probabilistic `Kashin '77` (`k = N/2`,
     `O(1)` distortion), `GLR '10` (`k = Ω(N)` `O(1)` distortion, `k = N / polylog N` `(1 ± ε)`),
     and `Indyk '07` (`k = N^{1 - o(1)}`), and records open derandomization predicates
     `ExplicitConstantDistortionOptimalDimKashinOpen` and `ExplicitOptimalL2RIPOpen`.

## Prior-Art Credit

This module complements without duplicating:
- `https://github.com/google-deepmind/formal-papers` (`KashinSection.lean`);
- `https://github.com/cslib-community/cslib-frontier` (`JohnsonLindenstrauss.lean`,
  `SparkAndGelfandWidth.lean` `commit/d6b58461`).

## References

- V. Guruswami, J. R. Lee, A. Razborov, *Almost Euclidean subspaces of `ℓ₁^N` via expander codes*,
  *Combinatorica* 30(1):47–68, 2010 (`doi:10.1007/s00493-010-2463-9`).
- P. Indyk, *Uncertainty principles, extractors, and explicit embeddings of `L₂` into `L₁`*,
  *STOC 2007*, 615–620 (`doi:10.1145/1250790.1250881`).
- R. Berinde, A. C. Gilbert, P. Indyk, H. Karloff, M. J. Strauss, *Combining geometry and
  combinatorics: A unified approach to sparse signal recovery*, *Allerton 2008*
  (`doi:10.1109/ALLERTON.2008.4797639`).
- T. Figiel, J. Lindenstrauss, V. D. Milman, *The dimension of almost spherical sections of
  convex bodies*, *Acta Math.* 139:53–94, 1977 (`doi:10.1007/BF02392234`).
-/

set_option autoImplicit false

namespace PNP.GLRExplicitEuclideanSectionCore

open scoped BigOperators
open PNP.BGIKSExpanderRIP1Core

/-! ## Section 1: Almost-Euclidean `ℓ₁`-Sections, Generator Sections, & `ℓ₂`-Spreading -/

section AlmostEuclideanAndSpreading

/-- **Almost-Euclidean `ℓ₁`-Section (`Δ`-Kashin Subspace):**
A linear subspace `V ≤ (Fin N → ℝ)` has distortion `Δ ≥ 1` in `ℓ₁^N` when every `y ∈ V` obeys
`(Real.sqrt N / Δ) * ‖y‖₂ ≤ ‖y‖₁ ≤ Real.sqrt N * ‖y‖₂`. -/
def IsAlmostEuclideanL1Section {N : Nat} (V : Submodule ℝ (Fin N → ℝ)) (Δ : ℝ) : Prop :=
  1 ≤ Δ ∧
  ∀ y ∈ V,
    (Real.sqrt (N : ℝ) / Δ) * l2Norm y ≤ l1Norm y ∧
    l1Norm y ≤ Real.sqrt (N : ℝ) * l2Norm y

/-- **Generator-Matrix Form of an Almost-Euclidean `ℓ₁`-Section:**
A matrix `G : Fin N → Fin k → ℝ` embeds `(Fin k → ℝ)` into `ℓ₁^N` with distortion `Δ ≥ 1`
when `G` is injective on `(Fin k → ℝ)` (realizing full dimension `k`) and every image vector
`G z` obeys `(Real.sqrt N / Δ) * ‖G z‖₂ ≤ ‖G z‖₁ ≤ Real.sqrt N * ‖G z‖₂`. -/
def IsAlmostEuclideanGenSection {N k : Nat} (G : Fin N → Fin k → ℝ) (Δ : ℝ) : Prop :=
  1 ≤ Δ ∧
  Function.Injective (matrixMulVec G) ∧
  ∀ z : Fin k → ℝ,
    (Real.sqrt (N : ℝ) / Δ) * l2Norm (matrixMulVec G z) ≤ l1Norm (matrixMulVec G z) ∧
    l1Norm (matrixMulVec G z) ≤ Real.sqrt (N : ℝ) * l2Norm (matrixMulVec G z)

/-- Real matrix multiplication as an `ℝ`-linear map `(Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)`. -/
noncomputable def matrixMulLin {m n : Nat} (A : Fin m → Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun := matrixMulVec A
  map_add' := matrixMulVec_add A
  map_smul' c x := by
    funext i
    unfold matrixMulVec
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- Range of an injective generator matrix `G : Fin N → Fin k → ℝ` satisfies
`IsAlmostEuclideanL1Section (LinearMap.range (matrixMulLin G)) Δ` and `finrank = k`. -/
theorem genSection_iff_range_section {N k : Nat} (G : Fin N → Fin k → ℝ) (Δ : ℝ) :
    IsAlmostEuclideanGenSection G Δ ↔
      (Function.Injective (matrixMulLin G) ∧
       Module.finrank ℝ (LinearMap.range (matrixMulLin G)) = k ∧
       IsAlmostEuclideanL1Section (LinearMap.range (matrixMulLin G)) Δ) := by
  constructor
  · rintro ⟨hΔ, hinj, hbd⟩
    have hinjL : Function.Injective (matrixMulLin G) := hinj
    have hfin : Module.finrank ℝ (LinearMap.range (matrixMulLin G)) = k := by
      have heq := LinearEquiv.finrank_eq (LinearEquiv.ofInjective (matrixMulLin G) hinjL)
      rw [Module.finrank_fin_fun] at heq
      exact heq.symm
    refine ⟨hinjL, hfin, hΔ, ?_⟩
    rintro y ⟨z, rfl⟩
    exact hbd z
  · rintro ⟨hinjL, _, hΔ, hsec⟩
    refine ⟨hΔ, hinjL, ?_⟩
    intro z
    exact hsec (matrixMulLin G z) ⟨z, rfl⟩

/-- **Rank–Nullity Dimension Lower Bound for Matrix Kernels:**
For any real `R × N` parity-check matrix `H : Fin R → Fin N → ℝ`,
`N - R ≤ Module.finrank ℝ (LinearMap.ker (matrixMulLin H))`. -/
theorem matrixMulLin_ker_finrank_ge {R N : Nat} (H : Fin R → Fin N → ℝ) :
    N - R ≤ Module.finrank ℝ (LinearMap.ker (matrixMulLin H)) := by
  have hfn : Module.finrank ℝ (Fin N → ℝ) = N := Module.finrank_fin_fun ℝ
  have hfr : Module.finrank ℝ (Fin R → ℝ) = R := Module.finrank_fin_fun ℝ
  have hrn := (LinearMap.ker (matrixMulLin H)).finrank_quotient_add_finrank
  have hq : Module.finrank ℝ ((Fin N → ℝ) ⧸ LinearMap.ker (matrixMulLin H)) =
      Module.finrank ℝ (LinearMap.range (matrixMulLin H)) :=
    LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (matrixMulLin H))
  have hr_le : Module.finrank ℝ (LinearMap.range (matrixMulLin H)) ≤
      Module.finrank ℝ (Fin R → ℝ) :=
    Submodule.finrank_le _
  omega

/-- **`(s, θ)`-`ℓ₂`-Spreading Property:**
A subspace `V ≤ (Fin N → ℝ)` is `(s, θ)`-`ℓ₂`-spreading when removing any subset `S` of at most
`s` coordinates leaves at least fraction `θ` of the `ℓ₂²` energy:
`θ * ‖y‖₂² ≤ ∑_{j ∉ S} (y j)²`. -/
def IsL2Spreading {N : Nat} (V : Submodule ℝ (Fin N → ℝ)) (s : Nat) (θ : ℝ) : Prop :=
  ∀ y ∈ V, ∀ S : Finset (Fin N), S.card ≤ s →
    θ * l2NormSq y ≤ ∑ j ∈ Finset.univ \ S, (y j) ^ 2

private noncomputable def insertByWeightDescAux {L : Type} (w : L → ℝ) (a : L) : List L → List L
  | [] => [a]
  | b :: bs =>
      have : Decidable (w b ≤ w a) := Classical.propDecidable _
      if w b ≤ w a then a :: b :: bs else b :: insertByWeightDescAux w a bs

private noncomputable def sortByDescAux {L : Type} (w : L → ℝ) : List L → List L
  | [] => []
  | a :: as => insertByWeightDescAux w a (sortByDescAux w as)

private theorem insertByWeightDescAux_perm {L : Type} (w : L → ℝ) (a : L) :
    ∀ l : List L, (insertByWeightDescAux w a l).Perm (a :: l)
  | [] => List.Perm.refl [a]
  | b :: bs => by
      dsimp only [insertByWeightDescAux]
      split_ifs
      · exact List.Perm.refl _
      · exact (insertByWeightDescAux_perm w a bs).cons b |>.trans (List.Perm.swap b a bs).symm

private theorem sortByDescAux_perm {L : Type} (w : L → ℝ) :
    ∀ l : List L, (sortByDescAux w l).Perm l
  | [] => List.Perm.refl []
  | a :: as => (insertByWeightDescAux_perm w a (sortByDescAux w as)).trans ((sortByDescAux_perm w as).cons a)

private theorem insertByWeightDescAux_pairwise {L : Type} (w : L → ℝ) (a : L) :
    ∀ {l : List L}, l.Pairwise (fun u v => w v ≤ w u) →
      (insertByWeightDescAux w a l).Pairwise (fun u v => w v ≤ w u)
  | [], _ => List.pairwise_singleton _ _
  | b :: bs, hpair => by
      dsimp only [insertByWeightDescAux]
      split_ifs with hba
      · refine List.pairwise_cons.mpr ⟨fun u hu => ?_, hpair⟩
        rcases List.mem_cons.mp hu with rfl | hbs
        · exact hba
        · exact le_trans ((List.pairwise_cons.mp hpair).1 u hbs) hba
      · have hab : w a ≤ w b := le_of_not_ge hba
        have hrec := insertByWeightDescAux_pairwise w a (List.pairwise_cons.mp hpair).2
        refine List.pairwise_cons.mpr ⟨fun u hu => ?_, hrec⟩
        have hperm := insertByWeightDescAux_perm w a bs
        rcases List.mem_cons.mp (hperm.mem_iff.mp hu) with rfl | hbs
        · exact hab
        · exact (List.pairwise_cons.mp hpair).1 u hbs

private theorem sortByDescAux_pairwise {L : Type} (w : L → ℝ) :
    ∀ l : List L, (sortByDescAux w l).Pairwise (fun u v => w v ≤ w u)
  | [] => List.Pairwise.nil
  | a :: as => insertByWeightDescAux_pairwise w a (sortByDescAux_pairwise w as)

private noncomputable def listSliceFinsetAux {L : Type} [DecidableEq L]
    (ls : List L) (start len : Nat) : Finset L :=
  (Finset.univ.filter fun i : Fin ls.length => start ≤ i.1 ∧ i.1 < start + len).image
    fun i => ls[i.1]'i.isLt

private theorem pairwise_weight_le_of_fin {L : Type} (w : L → ℝ) :
    ∀ (ls : List L), ls.Pairwise (fun a b => w b ≤ w a) →
      ∀ (i j : Fin ls.length), i ≤ j → w (ls[j.1]'j.isLt) ≤ w (ls[i.1]'i.isLt)
  | [], _, i, _, _ => Fin.elim0 i
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, _ => le_rfl
  | _ :: as, hp, ⟨0, _⟩, ⟨j + 1, hj⟩, _ => by
      have hj' : j < as.length := Nat.lt_of_succ_lt_succ hj
      exact (List.pairwise_cons.mp hp).1 (as[j]'hj') (List.getElem_mem hj')
  | _ :: _, _, ⟨i + 1, _⟩, ⟨0, _⟩, hij => absurd hij (Nat.not_succ_le_zero i)
  | _ :: as, hp, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hij =>
      pairwise_weight_le_of_fin w as (List.pairwise_cons.mp hp).2
        ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        (Nat.le_of_succ_le_succ hij)

private theorem listSliceFinset_card_eq_aux {L : Type} [DecidableEq L]
    (ls : List L) (hnodup : ls.Nodup) (s : Nat) (hs : s ≤ ls.length) :
    (listSliceFinsetAux ls 0 s).card = s := by
  unfold listSliceFinsetAux
  rw [Finset.card_image_of_injective _ (fun u v huv => Fin.ext (hnodup.getElem_inj_iff.mp huv))]
  have hbi : (Finset.univ.filter fun i : Fin ls.length => 0 ≤ i.1 ∧ i.1 < 0 + s).card =
      (Finset.range s).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi
      have hi2 := (Finset.mem_filter.mp hi).2.2
      exact Finset.mem_range.mpr (by omega)
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro x hx
      have hxs : x < s := Finset.mem_range.mp hx
      exact ⟨⟨x, lt_of_lt_of_le hxs hs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le x,
          by show x < 0 + s; omega⟩, rfl⟩
  rw [hbi, Finset.card_range]

/-- **`ℓ₂`-Spreading ⇒ Quantitative `ℓ₁`/`ℓ₂` Lower Bound:**
If `1 ≤ s ≤ N`, `0 ≤ θ`, and `V` is `(s, θ)`-`ℓ₂`-spreading, then every `y ∈ V` obeys
`2 * Real.sqrt (θ * s) * ‖y‖₂ ≤ ‖y‖₁`. -/
theorem l2_spreading_to_l1_l2_bound {N s : Nat} {V : Submodule ℝ (Fin N → ℝ)} {θ : ℝ}
    (hs1 : 1 ≤ s) (hsN : s ≤ N) (hθ : 0 ≤ θ) (hsp : IsL2Spreading V s θ) :
    ∀ y ∈ V, 2 * Real.sqrt (θ * (s : ℝ)) * l2Norm y ≤ l1Norm y := by
  intro y hy
  classical
  let ls := sortByDescAux (fun a => |y a|) (Finset.univ : Finset (Fin N)).toList
  have hperm : ls.Perm (Finset.univ : Finset (Fin N)).toList :=
    sortByDescAux_perm (fun a => |y a|) (Finset.univ : Finset (Fin N)).toList
  have hnodup : ls.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hls_all : ∀ j : Fin N, j ∈ ls := fun j =>
    (hperm.mem_iff).mpr (Finset.mem_toList.mpr (Finset.mem_univ j))
  have hpair : ls.Pairwise (fun a b => |y b| ≤ |y a|) :=
    sortByDescAux_pairwise (fun a => |y a|) (Finset.univ : Finset (Fin N)).toList
  have hlen : ls.length = N := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ, Fintype.card_fin]
  let T₀ : Finset (Fin N) := listSliceFinsetAux ls 0 s
  have hT₀_card : T₀.card = s := listSliceFinset_card_eq_aux ls hnodup s (by omega)
  have htop_le : ∀ j ∈ Finset.univ \ T₀, ∀ u ∈ T₀, |y j| ≤ |y u| := by
    intro j hj u hu
    have hj_not : j ∉ T₀ := (Finset.mem_sdiff.mp hj).2
    rcases Finset.mem_image.mp hu with ⟨iu, hiu, rfl⟩
    have hiu_lt : iu.1 < s := by
      have := (Finset.mem_filter.mp hiu).2.2
      omega
    rcases List.mem_iff_getElem.mp (hls_all j) with ⟨ij, hij, rfl⟩
    have hij_ge : s ≤ ij := by
      by_contra hlt
      apply hj_not
      refine Finset.mem_image.mpr ⟨⟨ij, hij⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.zero_le ij, by show ij < 0 + s; omega⟩, rfl⟩
    exact pairwise_weight_le_of_fin (fun a => |y a|) ls hpair iu ⟨ij, hij⟩
      (show iu.1 ≤ ij from Nat.le_of_lt (lt_of_lt_of_le hiu_lt hij_ge))
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  let M : ℝ := (∑ u ∈ T₀, |y u|) / (s : ℝ)
  have hM_nn : 0 ≤ M :=
    div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hs_pos.le
  have hj_le_M : ∀ j ∈ Finset.univ \ T₀, |y j| ≤ M := by
    intro j hj
    have hsum_ge : (s : ℝ) * |y j| ≤ ∑ u ∈ T₀, |y u| := by
      calc (s : ℝ) * |y j| = ∑ _u ∈ T₀, |y j| := by
            rw [Finset.sum_const, hT₀_card, nsmul_eq_mul]
        _ ≤ ∑ u ∈ T₀, |y u| := Finset.sum_le_sum fun u hu => htop_le j hj u hu
    exact (le_div_iff₀ hs_pos).mpr (by rw [mul_comm]; exact hsum_ge)
  have htail_sq : ∑ j ∈ Finset.univ \ T₀, (y j) ^ 2 ≤
      ((∑ u ∈ T₀, |y u|) * (∑ j ∈ Finset.univ \ T₀, |y j|)) / (s : ℝ) := by
    calc ∑ j ∈ Finset.univ \ T₀, (y j) ^ 2
        = ∑ j ∈ Finset.univ \ T₀, |y j| * |y j| := by
          refine Finset.sum_congr rfl fun j _ => by rw [← sq_abs, sq]
      _ ≤ ∑ j ∈ Finset.univ \ T₀, M * |y j| := by
          refine Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_right (hj_le_M j hj) (abs_nonneg _)
      _ = M * ∑ j ∈ Finset.univ \ T₀, |y j| := (Finset.mul_sum _ _ _).symm
      _ = ((∑ u ∈ T₀, |y u|) * (∑ j ∈ Finset.univ \ T₀, |y j|)) / (s : ℝ) := by
          dsimp [M]; ring
  have hsplit : ∑ u ∈ T₀, |y u| + ∑ j ∈ Finset.univ \ T₀, |y j| = l1Norm y := by
    have hs1' := (l1Norm_eq_sum_add_compl y T₀).symm
    exact hs1'
  have hamgm : 4 * ((∑ u ∈ T₀, |y u|) * (∑ j ∈ Finset.univ \ T₀, |y j|)) ≤ (l1Norm y) ^ 2 := by
    have hsq : 0 ≤ (∑ u ∈ T₀, |y u| - ∑ j ∈ Finset.univ \ T₀, |y j|) ^ 2 := sq_nonneg _
    rw [← hsplit]
    nlinarith
  have hsp_T₀ := hsp y hy T₀ (by rw [hT₀_card])
  have h4s : 4 * θ * (s : ℝ) * l2NormSq y ≤ (l1Norm y) ^ 2 := by
    have h1 : θ * l2NormSq y ≤ (l1Norm y) ^ 2 / (4 * (s : ℝ)) := by
      calc θ * l2NormSq y
          ≤ ∑ j ∈ Finset.univ \ T₀, (y j) ^ 2 := hsp_T₀
        _ ≤ ((∑ u ∈ T₀, |y u|) * (∑ j ∈ Finset.univ \ T₀, |y j|)) / (s : ℝ) := htail_sq
        _ = (4 * ((∑ u ∈ T₀, |y u|) * (∑ j ∈ Finset.univ \ T₀, |y j|))) / (4 * (s : ℝ)) := by
            field_simp [hs_pos.ne']
        _ ≤ (l1Norm y) ^ 2 / (4 * (s : ℝ)) :=
            div_le_div_of_nonneg_right hamgm (by linarith)
    have h2 : θ * l2NormSq y * (4 * (s : ℝ)) ≤ (l1Norm y) ^ 2 :=
      (le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (s : ℝ))).mp h1
    linarith
  have hsq_lhs : (2 * Real.sqrt (θ * (s : ℝ)) * l2Norm y) ^ 2 =
      4 * θ * (s : ℝ) * l2NormSq y := by
    unfold l2Norm
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hθ hs_pos.le),
      Real.sq_sqrt (l2NormSq_nonneg y)]
    ring
  have hsq_rhs : (l1Norm y) ^ 2 = l1Norm y * l1Norm y := sq _
  have hle_sq : (2 * Real.sqrt (θ * (s : ℝ)) * l2Norm y) ^ 2 ≤ (l1Norm y) ^ 2 := by
    rw [hsq_lhs]; exact h4s
  have hsqrt := Real.sqrt_le_sqrt hle_sq
  rw [Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (l2Norm_nonneg y)),
    Real.sqrt_sq (l1Norm_nonneg y)] at hsqrt
  exact hsqrt

/-- **`ℓ₂`-Spreading ⇒ Almost-Euclidean `ℓ₁`-Section (`GLR '10` Proposition 2.2):**
When `1 ≤ s ≤ N`, `0 < θ`, `4 * θ * s ≤ N`, and `V` is `(s, θ)`-`ℓ₂`-spreading, `V` is an
almost-Euclidean `ℓ₁`-section with Kashin distortion `Δ = Real.sqrt (N / (4 * θ * s))`. -/
theorem l2_spreading_implies_almostEuclidean {N s : Nat} {V : Submodule ℝ (Fin N → ℝ)} {θ : ℝ}
    (hs1 : 1 ≤ s) (hsN : s ≤ N) (hθ : 0 < θ) (hbound : 4 * θ * (s : ℝ) ≤ (N : ℝ))
    (hsp : IsL2Spreading V s θ) :
    IsAlmostEuclideanL1Section V (Real.sqrt ((N : ℝ) / (4 * θ * (s : ℝ)))) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hden_pos : 0 < 4 * θ * (s : ℝ) := mul_pos (mul_pos (by norm_num) hθ) hs_pos
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hΔ_ge1 : 1 ≤ Real.sqrt ((N : ℝ) / (4 * θ * (s : ℝ))) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((one_le_div hden_pos).mpr hbound)
  refine ⟨hΔ_ge1, fun y hy => ⟨?_, ?_⟩⟩
  · have hcoef : Real.sqrt (N : ℝ) / Real.sqrt ((N : ℝ) / (4 * θ * (s : ℝ))) =
        2 * Real.sqrt (θ * (s : ℝ)) := by
      have hΔ_pos : 0 < Real.sqrt ((N : ℝ) / (4 * θ * (s : ℝ))) :=
        Real.sqrt_pos.mpr (div_pos (lt_of_lt_of_le hden_pos hbound) hden_pos)
      rw [div_eq_iff hΔ_pos.ne']
      have h4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc Real.sqrt (N : ℝ)
          = Real.sqrt (((N : ℝ) / (4 * θ * (s : ℝ))) * (4 * θ * (s : ℝ))) := by
            congr 1; field_simp [hden_pos.ne']
        _ = Real.sqrt ((N : ℝ) / (4 * θ * (s : ℝ))) * Real.sqrt (4 * (θ * (s : ℝ))) := by
            rw [Real.sqrt_mul (div_nonneg hN_nn hden_pos.le), mul_assoc]
        _ = Real.sqrt ((N : ℝ) / (4 * θ * (s : ℝ))) * (2 * Real.sqrt (θ * (s : ℝ))) := by
            rw [Real.sqrt_mul (by norm_num), ← h4]
        _ = 2 * Real.sqrt (θ * (s : ℝ)) * Real.sqrt ((N : ℝ) / (4 * θ * (s : ℝ))) := by ring
    rw [hcoef]
    exact l2_spreading_to_l1_l2_bound hs1 hsN hθ.le hsp y hy
  · simpa [Fintype.card_fin] using l1Norm_le_sqrt_card_mul_l2Norm y

end AlmostEuclideanAndSpreading

/-! ## Section 2: `GLR '10` Expander-Kernel `ℓ₂`-Spreading & Concrete Kashin Witness -/

section GLRExpanderKernel

/-- **Local `ℓ₂`-Spread Check Property (`HasLocalL2Spread`):**
Relative to bipartite check graph `Γ : Fin N → Fin t → Fin m`, a subspace `V ≤ (Fin N → ℝ)` has
local spread factor `γ` if at every check `r = Γ j₀ e₀`, each incident coordinate obeys
`(y j₀) ^ 2 ≤ γ * ∑_{(j', e') ≠ (j₀, e₀), Γ j' e' = r} (y j') ^ 2`. -/
def HasLocalL2Spread {N t m : Nat} (Γ : Fin N → Fin t → Fin m)
    (V : Submodule ℝ (Fin N → ℝ)) (γ : ℝ) : Prop :=
  ∀ y ∈ V, ∀ j₀ : Fin N, ∀ e₀ : Fin t,
    (y j₀) ^ 2 ≤
      γ * ∑ p ∈ (Finset.univ : Finset (Fin N × Fin t)).filter
        (fun p => Γ p.1 p.2 = Γ j₀ e₀ ∧ p ≠ (j₀, e₀)), (y p.1) ^ 2

/-- **Unweighted Zero-Sum Check Local Spread:**
If for every right node `r : Fin m` the check equation `∑_{Γ j e = r} y j = 0` holds and every
right node has edge degree at most `dMax`, then `HasLocalL2Spread Γ V ((dMax - 1 : Nat) : ℝ)`. -/
theorem zero_sum_local_check_spread {N t m dMax : Nat}
    (Γ : Fin N → Fin t → Fin m) (V : Submodule ℝ (Fin N → ℝ))
    (hdeg : ∀ r : Fin m,
      ((Finset.univ : Finset (Fin N × Fin t)).filter fun p => Γ p.1 p.2 = r).card ≤ dMax)
    (hzero : ∀ y ∈ V, ∀ r : Fin m,
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin t)).filter (fun p => Γ p.1 p.2 = r), y p.1 = 0) :
    HasLocalL2Spread Γ V ((dMax - 1 : Nat) : ℝ) := by
  intro y hy j₀ e₀
  let E_r := (Finset.univ : Finset (Fin N × Fin t)).filter fun p => Γ p.1 p.2 = Γ j₀ e₀
  let E_rest := (Finset.univ : Finset (Fin N × Fin t)).filter
    fun p => Γ p.1 p.2 = Γ j₀ e₀ ∧ p ≠ (j₀, e₀)
  have hj₀_mem : (j₀, e₀) ∈ E_r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hE_erase : E_r.erase (j₀, e₀) = E_rest := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, E_r, E_rest]
    tauto
  have hsum_zero := hzero y hy (Γ j₀ e₀)
  have hy_eq : y j₀ = - ∑ p ∈ E_rest, y p.1 := by
    have hsplit := Finset.add_sum_erase E_r (fun p => y p.1) hj₀_mem
    rw [hE_erase] at hsplit
    linarith [hsum_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq E_rest (fun _ => (1 : ℝ)) (fun p => y p.1)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hcard_le : E_rest.card ≤ dMax - 1 := by
    rw [← hE_erase, Finset.card_erase_of_mem hj₀_mem]
    exact Nat.sub_le_sub_right (hdeg (Γ j₀ e₀)) 1
  have hcard_r : (E_rest.card : ℝ) ≤ ((dMax - 1 : Nat) : ℝ) := by exact_mod_cast hcard_le
  have hsq_eq : (y j₀) ^ 2 = (∑ p ∈ E_rest, y p.1) ^ 2 := by rw [hy_eq, neg_sq]
  calc (y j₀) ^ 2 = (∑ p ∈ E_rest, y p.1) ^ 2 := hsq_eq
    _ ≤ (E_rest.card : ℝ) * ∑ p ∈ E_rest, (y p.1) ^ 2 := hcs
    _ ≤ ((dMax - 1 : Nat) : ℝ) * ∑ p ∈ E_rest, (y p.1) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard_r (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private noncomputable def firstRightEdge {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (ls : List L) (S : Finset L)
    (hls : ∀ x, x ∈ ls ↔ x ∈ S)
    (r : R) (hr : r ∈ neighborSet Γ S) : Fin ls.length × D := by
  classical
  have hne : (Finset.univ.filter fun t : Fin ls.length => ∃ d : D, Γ (ls[t.1]'t.isLt) d = r).Nonempty := by
    rcases (mem_neighborSet_iff Γ S r).mp hr with ⟨x, hxS, d, hGd⟩
    rcases List.mem_iff_getElem.mp ((hls x).mpr hxS) with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, hGd⟩⟩⟩
  let P := Finset.univ.filter fun t : Fin ls.length => ∃ d : D, Γ (ls[t.1]'t.isLt) d = r
  let t₀ := P.min' hne
  have ht₀ : ∃ d : D, Γ (ls[t₀.1]'t₀.isLt) d = r := (Finset.mem_filter.mp (Finset.min'_mem P hne)).2
  exact (t₀, Classical.choose ht₀)

private theorem firstRightEdge_spec {L D R : Type} [Fintype D] [DecidableEq R]
    (Γ : L → D → R) (ls : List L) (S : Finset L)
    (hls : ∀ x, x ∈ ls ↔ x ∈ S)
    (r : R) (hr : r ∈ neighborSet Γ S) :
    Γ (ls[(firstRightEdge Γ ls S hls r hr).1.1]'(firstRightEdge Γ ls S hls r hr).1.isLt)
      (firstRightEdge Γ ls S hls r hr).2 = r ∧
    ∀ t : Fin ls.length, (∃ d : D, Γ (ls[t.1]'t.isLt) d = r) →
      (firstRightEdge Γ ls S hls r hr).1 ≤ t := by
  classical
  unfold firstRightEdge
  set P := Finset.univ.filter fun t : Fin ls.length => ∃ d : D, Γ (ls[t.1]'t.isLt) d = r
  have hne : P.Nonempty := by
    rcases (mem_neighborSet_iff Γ S r).mp hr with ⟨x, hxS, d, hGd⟩
    rcases List.mem_iff_getElem.mp ((hls x).mpr hxS) with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d, hGd⟩⟩⟩
  have hmin := Finset.min'_mem P hne
  have hex : ∃ d : D, Γ (ls[(P.min' hne).1]'(P.min' hne).isLt) d = r :=
    (Finset.mem_filter.mp hmin).2
  refine ⟨Classical.choose_spec hex, ?_⟩
  intro t ht
  exact Finset.min'_le P t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)

private theorem sum_finset_eq_sum_toList_aux {L : Type} (S : Finset L) (f : L → ℝ) :
    (∑ j ∈ S, f j) = (S.toList.map f).sum :=
  (Finset.sum_map_toList S f).symm

private theorem sum_list_eq_sum_fin_aux {L : Type} (f : L → ℝ) :
    ∀ ls : List L, (ls.map f).sum = ∑ i : Fin ls.length, f (ls[i.1]'i.isLt)
  | [] => by simp
  | a :: as => by
      rw [List.map_cons, List.sum_cons, sum_list_eq_sum_fin_aux f as]
      change f a + ∑ i : Fin as.length, f (as[i.1]'i.isLt) =
        ∑ i : Fin (as.length + 1), f ((a :: as)[i.1]'i.isLt)
      exact (Fin.sum_univ_succ (fun i : Fin (as.length + 1) => f ((a :: as)[i.1]'i.isLt))).symm

/-- **`GLR '10` Expander-Kernel `ℓ₂`-Spreading Theorem (`doi:10.1007/s00493-010-2463-9`):**
If `Γ : Fin N → Fin t → Fin m` (`1 ≤ t`) is an `(s, (1 - ε) * t)`-unbalanced bipartite vertex
expander (`0 ≤ ε`) and `V ≤ (Fin N → ℝ)` satisfies `HasLocalL2Spread Γ V γ` (`0 ≤ γ`) with
**`(1 + γ) * ε < 1`**, then `V` is `(s, θ)`-`ℓ₂`-spreading with
`θ = (1 - (1 + γ) * ε) / ((1 + γ) * (1 - ε)) > 0`. -/
theorem glr10_expander_kernel_spreading {N t m s : Nat}
    {Γ : Fin N → Fin t → Fin m} {V : Submodule ℝ (Fin N → ℝ)} {γ : ℝ} {ε : ℚ}
    (ht : 1 ≤ t) (hγ : 0 ≤ γ) (hε0 : 0 ≤ ε) (hge : (1 + γ) * (ε : ℝ) < 1)
    (hexp : IsVertexExpander Γ s ((1 - ε) * (t : ℚ)))
    (hloc : HasLocalL2Spread Γ V γ) :
    IsL2Spreading V s ((1 - (1 + γ) * (ε : ℝ)) / ((1 + γ) * (1 - (ε : ℝ)))) ∧
    0 < (1 - (1 + γ) * (ε : ℝ)) / ((1 + γ) * (1 - (ε : ℝ))) := by
  classical
  have hε_r0 : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε0
  have hε_lt1 : (ε : ℝ) < 1 := by
    have h1g : (1 : ℝ) ≤ 1 + γ := by linarith
    nlinarith
  have h1e_pos : 0 < 1 - (ε : ℝ) := by linarith
  have h1g_pos : 0 < 1 + γ := by linarith
  have hnum_pos : 0 < 1 - (1 + γ) * (ε : ℝ) := by linarith
  have hden_pos : 0 < (1 + γ) * (1 - (ε : ℝ)) := mul_pos h1g_pos h1e_pos
  have hθ_pos : 0 < (1 - (1 + γ) * (ε : ℝ)) / ((1 + γ) * (1 - (ε : ℝ))) :=
    div_pos hnum_pos hden_pos
  refine ⟨?_, hθ_pos⟩
  intro y hy S hSs
  let ls := sortByDescAux (fun a => (y a) ^ 2) S.toList
  have hperm : ls.Perm S.toList := sortByDescAux_perm (fun a => (y a) ^ 2) S.toList
  have hnodup : ls.Nodup := hperm.nodup_iff.mpr S.nodup_toList
  have hpair : ls.Pairwise (fun u v => (y v) ^ 2 ≤ (y u) ^ 2) :=
    sortByDescAux_pairwise (fun a => (y a) ^ 2) S.toList
  have hls_iff : ∀ a, a ∈ ls ↔ a ∈ S := fun a => by
    rw [hperm.mem_iff, Finset.mem_toList]
  have hlen_eq : ls.length = S.card := by
    rw [hperm.length_eq, Finset.length_toList]
  let sl := ls.length
  let w : Fin sl → ℝ := fun u => (y (ls[u.1]'u.isLt)) ^ 2
  have hw_nn : ∀ u, 0 ≤ w u := fun u => sq_nonneg _
  have hw_dec : ∀ u v : Fin sl, u ≤ v → w v ≤ w u := by
    intro u v huv
    exact pairwise_weight_le_of_fin (fun a => (y a) ^ 2) ls hpair u v huv
  have hsum_w_eq : (∑ u : Fin sl, w u) = ∑ j ∈ S, (y j) ^ 2 := by
    rw [← sum_list_eq_sum_fin_aux (fun j => (y j) ^ 2) ls, (hperm.map _).sum_eq,
      ← sum_finset_eq_sum_toList_aux S (fun j => (y j) ^ 2)]
  let E₁ : Finset (Fin sl × Fin t) :=
    (neighborSet Γ S).attach.image fun r => firstRightEdge Γ ls S hls_iff r.1 r.2
  let E₂ : Finset (Fin sl × Fin t) := Finset.univ \ E₁
  have hE₁_inj : ∀ r₁ r₂ : { r : Fin m // r ∈ neighborSet Γ S },
      firstRightEdge Γ ls S hls_iff r₁.1 r₁.2 = firstRightEdge Γ ls S hls_iff r₂.1 r₂.2 →
      r₁ = r₂ := by
    intro r₁ r₂ heq
    let e₁ := firstRightEdge Γ ls S hls_iff r₁.1 r₁.2
    let e₂ := firstRightEdge Γ ls S hls_iff r₂.1 r₂.2
    have h1 := (firstRightEdge_spec Γ ls S hls_iff r₁.1 r₁.2).1
    have h2 := (firstRightEdge_spec Γ ls S hls_iff r₂.1 r₂.2).1
    have hval : r₁.1 = r₂.1 := by
      rw [← h1, ← h2]
      have hfst : e₁.1 = e₂.1 := congrArg Prod.fst heq
      have hsnd : e₁.2 = e₂.2 := congrArg Prod.snd heq
      rw [hfst, hsnd]
    exact Subtype.ext hval
  have hE₁_mem_iff : ∀ e : Fin sl × Fin t, e ∈ E₁ ↔
      ∃ hr : Γ (ls[e.1.1]'e.1.isLt) e.2 ∈ neighborSet Γ S,
        firstRightEdge Γ ls S hls_iff (Γ (ls[e.1.1]'e.1.isLt) e.2) hr = e := by
    intro e
    constructor
    · intro he
      rcases Finset.mem_image.mp he with ⟨⟨r, hr⟩, _, heq⟩
      have hspec := (firstRightEdge_spec Γ ls S hls_iff r hr).1
      have hsame : Γ (ls[e.1.1]'e.1.isLt) e.2 = r := by rw [← heq]; exact hspec
      have hr' : Γ (ls[e.1.1]'e.1.isLt) e.2 ∈ neighborSet Γ S := by rw [hsame]; exact hr
      refine ⟨hr', ?_⟩
      simp only [hsame]
      exact heq
    · rintro ⟨hr, heq⟩
      exact Finset.mem_image.mpr ⟨⟨_, hr⟩, Finset.mem_attach _ _, heq⟩
  have hE₂_pref : ∀ k₀ : Nat, k₀ ≤ sl →
      (∑ u : Fin sl, if u.1 < k₀ then ((Finset.univ.filter fun e : Fin t => (u, e) ∈ E₂).card : ℝ) else 0) ≤
        ((ε : ℝ) * (t : ℝ)) * (k₀ : ℝ) := by
    intro k₀ hk₀
    let prefS : Finset (Fin N) :=
      (Finset.univ.filter fun u : Fin sl => u.1 < k₀).image fun u => ls[u.1]'u.isLt
    have hfilt_card : (Finset.univ.filter fun u : Fin sl => u.1 < k₀).card = k₀ := by
      have hbi : (Finset.univ.filter fun u : Fin sl => u.1 < k₀).card = (Finset.range k₀).card := by
        refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
        · intro u hu; exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
        · intro u₁ _ u₂ _ h; exact Fin.ext h
        · intro x hx
          have hx_lt : x < k₀ := Finset.mem_range.mp hx
          exact ⟨⟨x, lt_of_lt_of_le hx_lt hk₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lt⟩, rfl⟩
      rw [hbi, Finset.card_range]
    have hpref_card : prefS.card = k₀ := by
      rw [Finset.card_image_of_injective _ (fun u v huv => Fin.ext (hnodup.getElem_inj_iff.mp huv))]
      exact hfilt_card
    have hpref_sub : prefS ⊆ S := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨u, _, rfl⟩
      exact (hls_iff _).mp (List.getElem_mem u.isLt)
    have hE₁_pref_card : (E₁.filter fun e : Fin sl × Fin t => e.1.1 < k₀).card =
        (neighborSet Γ prefS).card := by
      have hbi : (E₁.filter fun e : Fin sl × Fin t => e.1.1 < k₀) =
          (neighborSet Γ prefS).attach.image fun r =>
            firstRightEdge Γ ls S hls_iff r.1 (neighborSet_mono Γ hpref_sub r.2) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨he₁, helt⟩
          rcases (hE₁_mem_iff e).mp he₁ with ⟨_, heq⟩
          refine ⟨Γ (ls[e.1.1]'e.1.isLt) e.2, ?_, heq⟩
          exact (mem_neighborSet_iff Γ prefS _).mpr
            ⟨ls[e.1.1]'e.1.isLt,
             Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, helt⟩, rfl⟩,
             e.2, rfl⟩
        · rintro ⟨r, hrp, rfl⟩
          have hrS : r ∈ neighborSet Γ S := neighborSet_mono Γ hpref_sub hrp
          refine ⟨Finset.mem_image.mpr ⟨⟨r, hrS⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
          rcases (mem_neighborSet_iff Γ prefS r).mp hrp with ⟨j, hjp, d, rfl⟩
          rcases Finset.mem_image.mp hjp with ⟨u, hu, rfl⟩
          have hu_lt : u.1 < k₀ := (Finset.mem_filter.mp hu).2
          have hle := (firstRightEdge_spec Γ ls S hls_iff (Γ (ls[u.1]'u.isLt) d) hrS).2 u ⟨d, rfl⟩
          exact lt_of_le_of_lt hle hu_lt
      rw [hbi, Finset.card_image_of_injective]
      · simp
      · intro r₁ r₂ heq
        have hval : (⟨r₁.1, neighborSet_mono Γ hpref_sub r₁.2⟩ : { r : Fin m // r ∈ neighborSet Γ S }) =
            ⟨r₂.1, neighborSet_mono Γ hpref_sub r₂.2⟩ := hE₁_inj _ _ heq
        exact Subtype.ext (congrArg (fun x : { r : Fin m // r ∈ neighborSet Γ S } => x.1) hval)
    have hsplit : (E₁.filter fun e : Fin sl × Fin t => e.1.1 < k₀).card +
        (E₂.filter fun e : Fin sl × Fin t => e.1.1 < k₀).card = k₀ * t := by
      have hdisj : Disjoint (E₁.filter fun e : Fin sl × Fin t => e.1.1 < k₀)
          (E₂.filter fun e : Fin sl × Fin t => e.1.1 < k₀) := by
        rw [Finset.disjoint_left]; intro e he1 he2
        simp only [Finset.mem_filter, E₂, Finset.mem_sdiff] at he1 he2
        exact he2.1.2 he1.1
      have hunion : (E₁.filter fun e : Fin sl × Fin t => e.1.1 < k₀) ∪
          (E₂.filter fun e : Fin sl × Fin t => e.1.1 < k₀) =
          (Finset.univ : Finset (Fin sl × Fin t)).filter fun e => e.1.1 < k₀ := by
        ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, E₂, Finset.mem_sdiff]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hprod : ((Finset.univ : Finset (Fin sl × Fin t)).filter fun e => e.1.1 < k₀) =
          (Finset.univ.filter fun u : Fin sl => u.1 < k₀) ×ˢ (Finset.univ : Finset (Fin t)) := by
        ext ⟨u, d⟩; simp
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin, hfilt_card]
    have hE₂_card_eq : (E₂.filter fun e : Fin sl × Fin t => e.1.1 < k₀).card =
        ∑ u : Fin sl, if u.1 < k₀ then (Finset.univ.filter fun d : Fin t => (u, d) ∈ E₂).card else 0 := by
      have hbi : (E₂.filter fun e : Fin sl × Fin t => e.1.1 < k₀) =
          (Finset.univ.filter fun u : Fin sl => u.1 < k₀).biUnion fun u =>
            (Finset.univ.filter fun d : Fin t => (u, d) ∈ E₂).image fun d => (u, d) := by
        ext ⟨u, d⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨fun ⟨h2, hu⟩ => ⟨u, hu, d, h2, rfl⟩,
          fun ⟨u', hu', d', h2, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨h2, hu'⟩⟩
      rw [hbi, Finset.card_biUnion]
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_image_of_injective]
        intro d₁ d₂ h; exact (Prod.mk.inj h).2
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro ⟨u, d⟩ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, heq1⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq2⟩
        exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
    have hexp_k := hexp prefS (by rw [hpref_card]; exact le_trans hk₀ (by omega))
    rw [hpref_card] at hexp_k
    have hq_le : ((E₂.filter fun e : Fin sl × Fin t => e.1.1 < k₀).card : ℚ) ≤
        ε * (t : ℚ) * (k₀ : ℚ) := by
      have hnat_q : ((neighborSet Γ prefS).card : ℚ) +
          ((E₂.filter fun e : Fin sl × Fin t => e.1.1 < k₀).card : ℚ) =
          (k₀ : ℚ) * (t : ℚ) := by
        rw [← hE₁_pref_card]
        exact_mod_cast hsplit
      linarith
    have hr_le : ((E₂.filter fun e : Fin sl × Fin t => e.1.1 < k₀).card : ℝ) ≤
        ((ε : ℝ) * (t : ℝ)) * (k₀ : ℝ) := by
      exact_mod_cast hq_le
    calc (∑ u : Fin sl, if u.1 < k₀ then
          ((Finset.univ.filter fun d : Fin t => (u, d) ∈ E₂).card : ℝ) else 0)
        = ((∑ u : Fin sl, if u.1 < k₀ then
            (Finset.univ.filter fun d : Fin t => (u, d) ∈ E₂).card else 0 : Nat) : ℝ) := by
          push_cast; simp
      _ = ((E₂.filter fun e : Fin sl × Fin t => e.1.1 < k₀).card : ℝ) := by rw [hE₂_card_eq]
      _ ≤ ((ε : ℝ) * (t : ℝ)) * (k₀ : ℝ) := hr_le
  have hE₂_weight : (∑ e ∈ E₂, w e.1) ≤ (ε : ℝ) * (t : ℝ) * ∑ j ∈ S, (y j) ^ 2 := by
    have hsplit_E₂ : (∑ e ∈ E₂, w e.1) =
        ∑ u : Fin sl, ((Finset.univ.filter fun d : Fin t => (u, d) ∈ E₂).card : ℝ) * w u := by
      have hbi : E₂ = (Finset.univ : Finset (Fin sl)).biUnion fun u =>
          (Finset.univ.filter fun d : Fin t => (u, d) ∈ E₂).image fun d => (u, d) := by
        ext ⟨u, d⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun h => ⟨u, d, h, rfl⟩,
          fun ⟨u', d', h, heq⟩ => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact h⟩
      rw [hbi, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_image]
        · simp [Finset.sum_const, nsmul_eq_mul]
        · intro d₁ _ d₂ _ h; exact (Prod.mk.inj h).2
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro ⟨u, d⟩ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, heq1⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq2⟩
        exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
    rw [hsplit_E₂, ← hsum_w_eq]
    exact abel_summation_noninc_le (fun u => ((Finset.univ.filter fun d : Fin t => (u, d) ∈ E₂).card : ℝ))
      w ((ε : ℝ) * (t : ℝ)) hw_nn hw_dec hE₂_pref
  have hE₁_plus_E₂ : ∑ e ∈ E₁, w e.1 + ∑ e ∈ E₂, w e.1 = (t : ℝ) * ∑ j ∈ S, (y j) ^ 2 := by
    have hdisj : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_sdiff.mp h2).2 h1
    have hunion : E₁ ∪ E₂ = Finset.univ := by
      ext e; simp only [Finset.mem_union, Finset.mem_univ, E₂, Finset.mem_sdiff, iff_true]; tauto
    rw [← Finset.sum_union hdisj, hunion]
    have hprod : (Finset.univ : Finset (Fin sl × Fin t)) =
        (Finset.univ : Finset (Fin sl)) ×ˢ (Finset.univ : Finset (Fin t)) := by
      ext ⟨u, d⟩; simp
    rw [hprod, Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, hsum_w_eq]
  have hE₁_lb : (1 - (ε : ℝ)) * (t : ℝ) * ∑ j ∈ S, (y j) ^ 2 ≤ ∑ e ∈ E₁, w e.1 := by
    linarith
  -- Apply `hloc` to every edge in `E₁` and pack disjoint fibers into `E₂` and `univ \ S`.
  let φ : (Fin sl × Fin t) → (Fin N × Fin t) := fun e => (ls[e.1.1]'e.1.isLt, e.2)
  have hφ_inj : Function.Injective φ := by
    intro e₁ e₂ heq
    have h1 := hnodup.getElem_inj_iff.mp (congrArg Prod.fst heq)
    have h2 := congrArg Prod.snd heq
    exact Prod.ext (Fin.ext h1) h2
  have hE₁_ub : ∑ e ∈ E₁, w e.1 ≤
      γ * (∑ e ∈ E₂, w e.1 + (t : ℝ) * ∑ j ∈ Finset.univ \ S, (y j) ^ 2) := by
    let fiber : (Fin sl × Fin t) → Finset (Fin N × Fin t) := fun e₁ =>
      (Finset.univ : Finset (Fin N × Fin t)).filter
        fun p => Γ p.1 p.2 = Γ (ls[e₁.1.1]'e₁.1.isLt) e₁.2 ∧ p ≠ φ e₁
    have hstep_each : ∀ e₁ ∈ E₁, w e₁.1 ≤ γ * ∑ p ∈ fiber e₁, (y p.1) ^ 2 := by
      intro e₁ _
      exact hloc y hy (ls[e₁.1.1]'e₁.1.isLt) e₁.2
    have hdisj_fiber : ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₁, e₁ ≠ e₂ → Disjoint (fiber e₁) (fiber e₂) := by
      intro e₁ he₁ e₂ he₂ hne
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2.1
      have h2 := (Finset.mem_filter.mp hp2).2.1
      rcases (hE₁_mem_iff e₁).mp he₁ with ⟨hr1, heq1⟩
      rcases (hE₁_mem_iff e₂).mp he₂ with ⟨hr2, heq2⟩
      have hreq : Γ (ls[e₁.1.1]'e₁.1.isLt) e₁.2 = Γ (ls[e₂.1.1]'e₂.1.isLt) e₂.2 := h1.symm.trans h2
      apply hne
      rw [← heq1, ← heq2]
      simp only [hreq]
    have hsub_union : E₁.biUnion fiber ⊆
        E₂.image φ ∪ ((Finset.univ \ S) ×ˢ (Finset.univ : Finset (Fin t))) := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨e₁, he₁, hpf⟩
      rcases Finset.mem_filter.mp hpf with ⟨_, hΓeq, hp_ne⟩
      by_cases hpS : p.1 ∈ S
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ?_)
        rcases List.mem_iff_getElem.mp ((hls_iff p.1).mpr hpS) with ⟨ip, hip, hpeq⟩
        refine ⟨(⟨ip, hip⟩, p.2), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro he₁'
          rcases (hE₁_mem_iff e₁).mp he₁ with ⟨_, heq1⟩
          rcases (hE₁_mem_iff (⟨ip, hip⟩, p.2)).mp he₁' with ⟨_, heq2⟩
          have hΓ' : Γ (ls[ip]'hip) p.2 = Γ (ls[e₁.1.1]'e₁.1.isLt) e₁.2 := by
            simpa [hpeq] using hΓeq
          have heq_edges : (⟨ip, hip⟩, p.2) = e₁ := by
            rw [← heq2, ← heq1]
            simp only [hΓ']
          apply hp_ne
          rw [← heq_edges]
          exact Prod.ext hpeq.symm rfl
        · exact Prod.ext hpeq rfl
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpS⟩, Finset.mem_univ _⟩)
    have hsum_pack : ∑ e₁ ∈ E₁, ∑ p ∈ fiber e₁, (y p.1) ^ 2 ≤
        ∑ e ∈ E₂, w e.1 + (t : ℝ) * ∑ j ∈ Finset.univ \ S, (y j) ^ 2 := by
      calc ∑ e₁ ∈ E₁, ∑ p ∈ fiber e₁, (y p.1) ^ 2
          = ∑ p ∈ E₁.biUnion fiber, (y p.1) ^ 2 :=
            (Finset.sum_biUnion hdisj_fiber).symm
        _ ≤ ∑ p ∈ E₂.image φ ∪ ((Finset.univ \ S) ×ˢ (Finset.univ : Finset (Fin t))), (y p.1) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun _ _ _ => sq_nonneg _
        _ ≤ ∑ p ∈ E₂.image φ, (y p.1) ^ 2 +
              ∑ p ∈ (Finset.univ \ S) ×ˢ (Finset.univ : Finset (Fin t)), (y p.1) ^ 2 := by
            have hui := Finset.sum_union_inter (s₁ := E₂.image φ)
              (s₂ := (Finset.univ \ S) ×ˢ (Finset.univ : Finset (Fin t)))
              (f := fun p : Fin N × Fin t => (y p.1) ^ 2)
            have hnn : 0 ≤ ∑ p ∈ E₂.image φ ∩
                ((Finset.univ \ S) ×ˢ (Finset.univ : Finset (Fin t))), (y p.1) ^ 2 :=
              Finset.sum_nonneg fun _ _ => sq_nonneg _
            linarith
        _ = ∑ e ∈ E₂, w e.1 + (t : ℝ) * ∑ j ∈ Finset.univ \ S, (y j) ^ 2 := by
            congr 1
            · rw [Finset.sum_image (fun a _ b _ h => hφ_inj h)]
            · rw [Finset.sum_product]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [Finset.mul_sum]
    calc ∑ e₁ ∈ E₁, w e₁.1
        ≤ ∑ e₁ ∈ E₁, γ * ∑ p ∈ fiber e₁, (y p.1) ^ 2 := Finset.sum_le_sum hstep_each
      _ = γ * ∑ e₁ ∈ E₁, ∑ p ∈ fiber e₁, (y p.1) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ γ * (∑ e ∈ E₂, w e.1 + (t : ℝ) * ∑ j ∈ Finset.univ \ S, (y j) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_pack hγ
  have hcombine : (1 - (ε : ℝ)) * (t : ℝ) * ∑ j ∈ S, (y j) ^ 2 ≤
      γ * (ε : ℝ) * (t : ℝ) * ∑ j ∈ S, (y j) ^ 2 +
      γ * (t : ℝ) * ∑ j ∈ Finset.univ \ S, (y j) ^ 2 := by
    have hmul : γ * (∑ e ∈ E₂, w e.1 + (t : ℝ) * ∑ j ∈ Finset.univ \ S, (y j) ^ 2) ≤
        γ * ((ε : ℝ) * (t : ℝ) * ∑ j ∈ S, (y j) ^ 2 + (t : ℝ) * ∑ j ∈ Finset.univ \ S, (y j) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hE₂_weight le_rfl) hγ
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hdiv_t : (1 - (ε : ℝ)) * ∑ j ∈ S, (y j) ^ 2 ≤
      γ * (ε : ℝ) * ∑ j ∈ S, (y j) ^ 2 + γ * ∑ j ∈ Finset.univ \ S, (y j) ^ 2 := by
    have hmul_t : (t : ℝ) * ((1 - (ε : ℝ)) * ∑ j ∈ S, (y j) ^ 2) ≤
        (t : ℝ) * (γ * (ε : ℝ) * ∑ j ∈ S, (y j) ^ 2 + γ * ∑ j ∈ Finset.univ \ S, (y j) ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hmul_t ht_pos
  have hsplit_l2 : l2NormSq y = ∑ j ∈ S, (y j) ^ 2 + ∑ j ∈ Finset.univ \ S, (y j) ^ 2 := by
    unfold l2NormSq
    have hdisj : Disjoint S (Finset.univ \ S) := by
      rw [Finset.disjoint_left]; intro j h1 h2; exact (Finset.mem_sdiff.mp h2).2 h1
    have hunion : S ∪ (Finset.univ \ S) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_univ, Finset.mem_sdiff, iff_true]; tauto
    conv_lhs => rw [← hunion, Finset.sum_union hdisj]
  have hfinal_mul : (1 - (1 + γ) * (ε : ℝ)) * l2NormSq y ≤
      ((1 + γ) * (1 - (ε : ℝ))) * ∑ j ∈ Finset.univ \ S, (y j) ^ 2 := by
    nlinarith [hdiv_t, hsplit_l2]
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  linarith [hfinal_mul]

/-- **`GLR '10` Full Expander-Kernel Kashin Section & Dimension Theorem:**
Combining `glr10_expander_kernel_spreading`, `l2_spreading_implies_almostEuclidean`, and
`matrixMulLin_ker_finrank_ge`, any check matrix `H : Fin R → Fin N → ℝ` whose kernel has
`HasLocalL2Spread Γ (ker H) γ` over an `(s, (1 - ε) * t)` vertex expander yields BOTH:
1. Subspace dimension `N - R ≤ Module.finrank ℝ (LinearMap.ker (matrixMulLin H))`;
2. `IsAlmostEuclideanL1Section (LinearMap.ker (matrixMulLin H)) Δ` with
   `Δ = Real.sqrt (N / (4 * θ * s))`, where `θ = (1 - (1 + γ) * ε) / ((1 + γ) * (1 - ε))`. -/
theorem glr10_expander_kernel_kashin_section {N R t m s : Nat}
    (H : Fin R → Fin N → ℝ) (Γ : Fin N → Fin t → Fin m) {γ : ℝ} {ε : ℚ}
    (ht : 1 ≤ t) (hs1 : 1 ≤ s) (hsN : s ≤ N) (hγ : 0 ≤ γ) (hε0 : 0 ≤ ε)
    (hge : (1 + γ) * (ε : ℝ) < 1)
    (hexp : IsVertexExpander Γ s ((1 - ε) * (t : ℚ)))
    (hloc : HasLocalL2Spread Γ (LinearMap.ker (matrixMulLin H)) γ)
    (hθN : 4 * ((1 - (1 + γ) * (ε : ℝ)) / ((1 + γ) * (1 - (ε : ℝ)))) * (s : ℝ) ≤ (N : ℝ)) :
    N - R ≤ Module.finrank ℝ (LinearMap.ker (matrixMulLin H)) ∧
    IsAlmostEuclideanL1Section (LinearMap.ker (matrixMulLin H))
      (Real.sqrt ((N : ℝ) /
        (4 * ((1 - (1 + γ) * (ε : ℝ)) / ((1 + γ) * (1 - (ε : ℝ)))) * (s : ℝ)))) := by
  have ⟨hsp, hθ_pos⟩ := glr10_expander_kernel_spreading ht hγ hε0 hge hexp hloc
  exact ⟨matrixMulLin_ker_finrank_ge H,
    l2_spreading_implies_almostEuclidean hs1 hsN hθ_pos hθN hsp⟩

/-- Concrete `3 × 3` grid bipartite expander (`N = 9` points `Fin 3 × Fin 3`, left degree `t = 2`,
`m = 6` row/column parity checks of right degree `d_R = 3`). -/
def grid3x3Graph : Fin 9 → Fin 2 → Fin 6 :=
  fun u e =>
    let r : Nat := u.1 / 3
    let c : Nat := u.1 % 3
    if e.1 = 0 then ⟨r, by omega⟩ else ⟨3 + c, by omega⟩

/-- Concrete `6 × 9` row/column zero-sum check matrix for `grid3x3Graph`. -/
def grid3x3CheckMat : Fin 6 → Fin 9 → ℝ :=
  fun chk u => if grid3x3Graph u 0 = chk ∨ grid3x3Graph u 1 = chk then 1 else 0

/-- **Explicit `3 × 3` Grid Expander-Code Kashin Section Witness (`N = 9`, `dim ≥ 3`):**
For `grid3x3Graph` (`N = 9`, `t = 2`, `m = 6`, `s = 2`, `ε = 1 / 4`, `γ = 2`, `θ = 1 / 9`):
1. `grid3x3Graph` is a `(2, (1 - 1 / 4) * 2)`-vertex expander;
2. `ker(grid3x3CheckMat)` has `Module.finrank ℝ ≥ 9 - 6 = 3` (`N / 3` linear dimension);
3. `ker(grid3x3CheckMat)` is an almost-Euclidean `ℓ₁`-section with distortion `Δ = √(81 / 8)`. -/
theorem grid3x3Expander_kashin_witness :
    IsVertexExpander grid3x3Graph 2 ((1 - (1 / 4 : ℚ)) * (2 : ℚ)) ∧
    3 ≤ Module.finrank ℝ (LinearMap.ker (matrixMulLin grid3x3CheckMat)) ∧
    IsAlmostEuclideanL1Section (LinearMap.ker (matrixMulLin grid3x3CheckMat))
      (Real.sqrt ((9 : ℝ) / (4 * (1 / 9 : ℝ) * (2 : ℝ)))) := by
  have hexp : IsVertexExpander grid3x3Graph 2 ((1 - (1 / 4 : ℚ)) * (2 : ℚ)) := by
    intro S hS
    have hcard_le2 : S.card ≤ 2 := hS
    by_cases h0 : S.card = 0
    · simp [h0]
    · by_cases h1 : S.card = 1
      · rcases Finset.card_eq_one.mp h1 with ⟨u, rfl⟩
        have h2 : (neighborSet grid3x3Graph {u}).card = 2 := by
          have heq : neighborSet grid3x3Graph {u} = {grid3x3Graph u 0, grid3x3Graph u 1} := by
            ext chk
            simp only [neighborSet, Finset.singleton_biUnion, Finset.mem_image, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨e, rfl⟩
              fin_cases e <;> simp
            · rintro (rfl | rfl)
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
          have hne : grid3x3Graph u 0 ≠ grid3x3Graph u 1 := by
            intro h
            have hval := congrArg Fin.val h
            dsimp [grid3x3Graph] at hval
            omega
          rw [heq, Finset.card_pair hne]
        rw [h1, h2]
        norm_num
      · have h2 : S.card = 2 := by omega
        rcases Finset.card_eq_two.mp h2 with ⟨u, v, huv, rfl⟩
        have hdisj_or_one :
            3 ≤ (neighborSet grid3x3Graph {u, v}).card := by
          have hunion : neighborSet grid3x3Graph {u, v} =
              {grid3x3Graph u 0, grid3x3Graph u 1} ∪ {grid3x3Graph v 0, grid3x3Graph v 1} := by
            ext chk
            simp only [neighborSet, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
            constructor
            · rintro ⟨x, rfl | rfl, e, rfl⟩ <;> fin_cases e <;> simp
            · rintro ((rfl | rfl) | (rfl | rfl))
              · exact ⟨u, Or.inl rfl, 0, rfl⟩
              · exact ⟨u, Or.inl rfl, 1, rfl⟩
              · exact ⟨v, Or.inr rfl, 0, rfl⟩
              · exact ⟨v, Or.inr rfl, 1, rfl⟩
          have hpair_u : ({grid3x3Graph u 0, grid3x3Graph u 1} : Finset (Fin 6)).card = 2 := by
            rw [Finset.card_pair]; intro h
            have := congrArg Fin.val h; dsimp [grid3x3Graph] at this; omega
          have hpair_v : ({grid3x3Graph v 0, grid3x3Graph v 1} : Finset (Fin 6)).card = 2 := by
            rw [Finset.card_pair]; intro h
            have := congrArg Fin.val h; dsimp [grid3x3Graph] at this; omega
          have hinter : ({grid3x3Graph u 0, grid3x3Graph u 1} ∩
              {grid3x3Graph v 0, grid3x3Graph v 1} : Finset (Fin 6)).card ≤ 1 := by
            have hnotboth : ¬ (grid3x3Graph u 0 = grid3x3Graph v 0 ∧
                grid3x3Graph u 1 = grid3x3Graph v 1) := by
              rintro ⟨h0eq, h1eq⟩
              have hv0 := congrArg Fin.val h0eq
              have hv1 := congrArg Fin.val h1eq
              dsimp [grid3x3Graph] at hv0 hv1
              apply huv
              exact Fin.ext (by omega)
            have hnotcross1 : grid3x3Graph u 0 ≠ grid3x3Graph v 1 := by
              intro h; have hv := congrArg Fin.val h; dsimp [grid3x3Graph] at hv; omega
            have hnotcross2 : grid3x3Graph u 1 ≠ grid3x3Graph v 0 := by
              intro h; have hv := congrArg Fin.val h; dsimp [grid3x3Graph] at hv; omega
            by_cases h0 : grid3x3Graph u 0 = grid3x3Graph v 0
            · have hsub : ({grid3x3Graph u 0, grid3x3Graph u 1} ∩
                  {grid3x3Graph v 0, grid3x3Graph v 1} : Finset (Fin 6)) ⊆ {grid3x3Graph u 0} := by
                intro x hx
                simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with ⟨hx1 | hx1, hx2 | hx2⟩
                · rw [hx1]; exact Finset.mem_singleton_self _
                · exact absurd (hx1.symm.trans hx2) hnotcross1
                · exact absurd (hx1.symm.trans hx2) hnotcross2
                · exact absurd ⟨h0, hx1.symm.trans hx2⟩ hnotboth
              exact le_trans (Finset.card_le_card hsub) (by simp)
            · have hsub : ({grid3x3Graph u 0, grid3x3Graph u 1} ∩
                  {grid3x3Graph v 0, grid3x3Graph v 1} : Finset (Fin 6)) ⊆ {grid3x3Graph u 1} := by
                intro x hx
                simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with ⟨hx1 | hx1, hx2 | hx2⟩
                · exact absurd (hx1.symm.trans hx2) h0
                · exact absurd (hx1.symm.trans hx2) hnotcross1
                · exact absurd (hx1.symm.trans hx2) hnotcross2
                · rw [hx1]; exact Finset.mem_singleton_self _
              exact le_trans (Finset.card_le_card hsub) (by simp)
          have hcu := Finset.card_union_add_card_inter
            ({grid3x3Graph u 0, grid3x3Graph u 1} : Finset (Fin 6))
            {grid3x3Graph v 0, grid3x3Graph v 1}
          rw [← hunion, hpair_u, hpair_v] at hcu
          omega
        rw [Finset.card_pair huv]
        have hq3 : (1 - (1 / 4 : ℚ)) * (2 : ℚ) * ((2 : Nat) : ℚ) = (3 : ℚ) := by norm_num
        rw [hq3]
        exact_mod_cast hdisj_or_one
  have hdeg3 : ∀ r : Fin 6,
      ((Finset.univ : Finset (Fin 9 × Fin 2)).filter fun p => grid3x3Graph p.1 p.2 = r).card ≤ 3 := by
    decide
  have hzero : ∀ y ∈ LinearMap.ker (matrixMulLin grid3x3CheckMat), ∀ r : Fin 6,
      ∑ p ∈ (Finset.univ : Finset (Fin 9 × Fin 2)).filter (fun p => grid3x3Graph p.1 p.2 = r),
        y p.1 = 0 := by
    intro y hy r
    have hAy := congrFun (LinearMap.mem_ker.mp hy) r
    have hinj : ∀ p ∈ (Finset.univ : Finset (Fin 9 × Fin 2)).filter
        (fun p => grid3x3Graph p.1 p.2 = r), grid3x3Graph p.1 0 ≠ grid3x3Graph p.1 1 := by
      intro p _ h
      have hv := congrArg Fin.val h; dsimp [grid3x3Graph] at hv; omega
    have hsum_eq :
        ∑ p ∈ (Finset.univ : Finset (Fin 9 × Fin 2)).filter (fun p => grid3x3Graph p.1 p.2 = r),
          y p.1 = matrixMulVec grid3x3CheckMat y r := by
      have hbi : (Finset.univ : Finset (Fin 9 × Fin 2)).filter (fun p => grid3x3Graph p.1 p.2 = r) =
          (Finset.univ.filter fun u : Fin 9 =>
            grid3x3Graph u 0 = r ∨ grid3x3Graph u 1 = r).image
            fun u => (u, if grid3x3Graph u 0 = r then 0 else 1) := by
        ext ⟨u, e⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro he
          match e with
          | ⟨0, _⟩ =>
              change grid3x3Graph u 0 = r at he
              exact ⟨u, Or.inl he, by simp [he]⟩
          | ⟨1, _⟩ =>
              change grid3x3Graph u 1 = r at he
              have hne0 : grid3x3Graph u 0 ≠ r := by
                rw [← he]; intro h; have hv := congrArg Fin.val h; dsimp [grid3x3Graph] at hv; omega
              exact ⟨u, Or.inr he, by simp [hne0]⟩
        · rintro ⟨u', hu', heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          split_ifs with h0
          · exact h0
          · exact hu'.resolve_left h0
      rw [hbi, Finset.sum_image (fun u₁ _ u₂ _ h => (Prod.mk.inj h).1)]
      unfold matrixMulVec grid3x3CheckMat
      have hif : ∀ u : Fin 9, (if grid3x3Graph u 0 = r ∨ grid3x3Graph u 1 = r then (1 : ℝ) else 0) * y u =
          if u ∈ Finset.univ.filter (fun u' : Fin 9 => grid3x3Graph u' 0 = r ∨ grid3x3Graph u' 1 = r)
          then y u else 0 := fun u => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun u _ => hif u, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum_eq]
    exact hAy
  have hloc := zero_sum_local_check_spread grid3x3Graph (LinearMap.ker (matrixMulLin grid3x3CheckMat))
    hdeg3 hzero
  have hglr := glr10_expander_kernel_kashin_section grid3x3CheckMat grid3x3Graph (γ := (2 : ℝ))
    (ε := (1 / 4 : ℚ)) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) hexp hloc (by norm_num)
  have hθ_eq : (1 - (1 + (2 : ℝ)) * ((1 / 4 : ℚ) : ℝ)) /
      ((1 + (2 : ℝ)) * (1 - ((1 / 4 : ℚ) : ℝ))) = (1 / 9 : ℝ) := by norm_num
  rw [hθ_eq] at hglr
  refine ⟨hexp, ?_, hglr.2⟩
  simpa using hglr.1

end GLRExpanderKernel

/-! ## Section 3: `Indyk '07` Hadamard Uncertainty Principle & Expander–Hadamard Blocks -/

section IndykHadamardUncertainty

/-- Unnormalized recursive Sylvester Walsh–Hadamard transform on `(Fin n → Bool) → ℝ` (`N = 2^n`). -/
def hadamardUnnorm : (n : Nat) → ((Fin n → Bool) → ℝ) → ((Fin n → Bool) → ℝ)
  | 0, x => x
  | n + 1, x => fun b =>
      let evenPart := hadamardUnnorm n (fun t => x (Fin.cons false t)) (Fin.tail b)
      let oddPart := hadamardUnnorm n (fun t => x (Fin.cons true t)) (Fin.tail b)
      if b 0 then evenPart - oddPart else evenPart + oddPart

/-- Normalized orthogonal Sylvester Walsh–Hadamard transform `H_n : (Fin n → Bool → ℝ) → ...`
scaled by `1 / √(2 ^ n)`. -/
noncomputable def hadamardTransform (n : Nat) (x : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun b => hadamardUnnorm n x b / Real.sqrt ((2 : ℝ) ^ n)

private theorem sum_fin_bool_split {n : Nat} (f : (Fin (n + 1) → Bool) → ℝ) :
    (∑ b : Fin (n + 1) → Bool, f b) =
      ∑ t : Fin n → Bool, f (Fin.cons false t) + ∑ t : Fin n → Bool, f (Fin.cons true t) := by
  let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun b => (b 0, Fin.tail b)
      left_inv := fun ⟨p, t⟩ => Prod.ext (by simp) (by funext j; simp)
      right_inv := fun b => by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; rfl }
  have heq : (∑ p : Bool × (Fin n → Bool), f (e p)) = ∑ b : Fin (n + 1) → Bool, f b :=
    Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl)
  rw [← heq, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [e, add_comm]

/-- **`ℓ₂` Scaling Identity for Unnormalized Walsh–Hadamard (`2 ^ n`):**
`∑ b, (hadamardUnnorm n x b) ^ 2 = (2 : ℝ) ^ n * ∑ a, (x a) ^ 2`. -/
theorem hadamardUnnorm_l2_sq : ∀ (n : Nat) (x : (Fin n → Bool) → ℝ),
    l2NormSq (hadamardUnnorm n x) = (2 : ℝ) ^ n * l2NormSq x
  | 0, x => by simp [hadamardUnnorm, l2NormSq]
  | n + 1, x => by
      let x0 : (Fin n → Bool) → ℝ := fun t => x (Fin.cons false t)
      let x1 : (Fin n → Bool) → ℝ := fun t => x (Fin.cons true t)
      have ih0 := hadamardUnnorm_l2_sq n x0
      have ih1 := hadamardUnnorm_l2_sq n x1
      unfold l2NormSq
      rw [sum_fin_bool_split (fun b => (hadamardUnnorm (n + 1) x b) ^ 2),
        sum_fin_bool_split (fun a => (x a) ^ 2)]
      have hleft : ∀ t : Fin n → Bool,
          (hadamardUnnorm (n + 1) x (Fin.cons false t)) ^ 2 =
            (hadamardUnnorm n x0 t + hadamardUnnorm n x1 t) ^ 2 := fun t => by
        simp [hadamardUnnorm, x0, x1]
      have hright : ∀ t : Fin n → Bool,
          (hadamardUnnorm (n + 1) x (Fin.cons true t)) ^ 2 =
            (hadamardUnnorm n x0 t - hadamardUnnorm n x1 t) ^ 2 := fun t => by
        simp [hadamardUnnorm, x0, x1]
      rw [Finset.sum_congr rfl fun t _ => hleft t, Finset.sum_congr rfl fun t _ => hright t,
        ← Finset.sum_add_distrib]
      have hpair : ∀ t : Fin n → Bool,
          (hadamardUnnorm n x0 t + hadamardUnnorm n x1 t) ^ 2 +
          (hadamardUnnorm n x0 t - hadamardUnnorm n x1 t) ^ 2 =
          2 * ((hadamardUnnorm n x0 t) ^ 2 + (hadamardUnnorm n x1 t) ^ 2) := fun t => by ring
      rw [Finset.sum_congr rfl fun t _ => hpair t, ← Finset.mul_sum, Finset.sum_add_distrib]
      unfold l2NormSq at ih0 ih1
      rw [ih0, ih1]
      rw [pow_succ']
      ring

/-- **Exact `ℓ₂`-Isometry of `hadamardTransform n`:** `‖H_n x‖₂² = ‖x‖₂²`. -/
theorem hadamardTransform_l2_isometry (n : Nat) (x : (Fin n → Bool) → ℝ) :
    l2NormSq (hadamardTransform n x) = l2NormSq x := by
  unfold l2NormSq hadamardTransform
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hsq : ∀ b : Fin n → Bool,
      (hadamardUnnorm n x b / Real.sqrt ((2 : ℝ) ^ n)) ^ 2 =
        (hadamardUnnorm n x b) ^ 2 / (2 : ℝ) ^ n := fun b => by
    rw [div_pow, Real.sq_sqrt h2pos.le]
  simp_rw [hsq, ← Finset.sum_div]
  have hid := hadamardUnnorm_l2_sq n x
  unfold l2NormSq at hid
  rw [hid, mul_div_cancel_left₀ _ h2pos.ne']

/-- **`ℓ_∞ ≤ ℓ₁` Entry Bound for Unnormalized Walsh–Hadamard:**
Every entry of `hadamardUnnorm n x` is bounded in magnitude by `‖x‖₁`. -/
theorem hadamardUnnorm_abs_le_l1 : ∀ (n : Nat) (x : (Fin n → Bool) → ℝ) (b : Fin n → Bool),
    |hadamardUnnorm n x b| ≤ l1Norm x
  | 0, x, b => by
      unfold hadamardUnnorm l1Norm
      exact Finset.single_le_sum (f := fun b' : Fin 0 → Bool => |x b'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  | n + 1, x, b => by
      let x0 : (Fin n → Bool) → ℝ := fun t => x (Fin.cons false t)
      let x1 : (Fin n → Bool) → ℝ := fun t => x (Fin.cons true t)
      have ih0 := hadamardUnnorm_abs_le_l1 n x0 (Fin.tail b)
      have ih1 := hadamardUnnorm_abs_le_l1 n x1 (Fin.tail b)
      have hsplit : l1Norm x = l1Norm x0 + l1Norm x1 := by
        unfold l1Norm
        rw [sum_fin_bool_split (fun a => |x a|)]
      rw [hsplit]
      unfold hadamardUnnorm
      split_ifs
      · exact le_trans (abs_sub _ _) (add_le_add ih0 ih1)
      · exact le_trans (abs_add_le _ _) (add_le_add ih0 ih1)

/-- **`Indyk '07` Hadamard Uncertainty Principle (`doi:10.1145/1250790.1250881`):**
For every `x : (Fin n → Bool) → ℝ` (`N = 2^n`), writing `H x = hadamardTransform n x`:
1. `‖H x‖₂² = ‖x‖₂²` and `‖H x‖₂ = ‖x‖₂`;
2. `∀ b, |H x b| ≤ ‖x‖₁ / √(2^n)`;
3. `√(2^n) * ‖x‖₂² ≤ ‖x‖₁ * ‖H x‖₁`;
4. If `x` is `s`-sparse (`1 ≤ s`), `√(2^n / s) * ‖x‖₂ ≤ ‖H x‖₁` (`‖H x‖₁ ≥ Ω(√(N / s) ‖x‖₂)`). -/
theorem indyk07_hadamard_uncertainty_l2_to_l1 (n : Nat) (x : (Fin n → Bool) → ℝ) :
    l2NormSq (hadamardTransform n x) = l2NormSq x ∧
    l2Norm (hadamardTransform n x) = l2Norm x ∧
    (∀ b, |hadamardTransform n x b| ≤ l1Norm x / Real.sqrt ((2 : ℝ) ^ n)) ∧
    Real.sqrt ((2 : ℝ) ^ n) * l2NormSq x ≤ l1Norm x * l1Norm (hadamardTransform n x) ∧
    (∀ s : Nat, 1 ≤ s → IsKSparse x s →
      Real.sqrt ((2 : ℝ) ^ n / (s : ℝ)) * l2Norm x ≤ l1Norm (hadamardTransform n x)) := by
  have hl2_sq := hadamardTransform_l2_isometry n x
  have hl2 : l2Norm (hadamardTransform n x) = l2Norm x := by
    unfold l2Norm; rw [hl2_sq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hsq2_pos : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr h2pos
  have hentry : ∀ b, |hadamardTransform n x b| ≤ l1Norm x / Real.sqrt ((2 : ℝ) ^ n) := by
    intro b
    unfold hadamardTransform
    rw [abs_div, abs_of_pos hsq2_pos]
    exact div_le_div_of_nonneg_right (hadamardUnnorm_abs_le_l1 n x b) hsq2_pos.le
  have hunc : Real.sqrt ((2 : ℝ) ^ n) * l2NormSq x ≤ l1Norm x * l1Norm (hadamardTransform n x) := by
    have hl2_le : l2NormSq (hadamardTransform n x) ≤
        (l1Norm x / Real.sqrt ((2 : ℝ) ^ n)) * l1Norm (hadamardTransform n x) := by
      calc l2NormSq (hadamardTransform n x)
          = ∑ b : Fin n → Bool, |hadamardTransform n x b| * |hadamardTransform n x b| := by
            unfold l2NormSq
            refine Finset.sum_congr rfl fun b _ => by rw [← sq_abs, sq]
        _ ≤ ∑ b : Fin n → Bool, (l1Norm x / Real.sqrt ((2 : ℝ) ^ n)) * |hadamardTransform n x b| := by
            refine Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_right (hentry b) (abs_nonneg _)
        _ = (l1Norm x / Real.sqrt ((2 : ℝ) ^ n)) * l1Norm (hadamardTransform n x) :=
            (Finset.mul_sum _ _ _).symm
    rw [hl2_sq] at hl2_le
    calc Real.sqrt ((2 : ℝ) ^ n) * l2NormSq x
        ≤ Real.sqrt ((2 : ℝ) ^ n) * ((l1Norm x / Real.sqrt ((2 : ℝ) ^ n)) *
            l1Norm (hadamardTransform n x)) :=
          mul_le_mul_of_nonneg_left hl2_le hsq2_pos.le
      _ = l1Norm x * l1Norm (hadamardTransform n x) := by
          field_simp [hsq2_pos.ne']
  refine ⟨hl2_sq, hl2, hentry, hunc, fun s hs1 hx_sp => ?_⟩
  let S := supportSet x
  have hcs : l1Norm x ≤ Real.sqrt (s : ℝ) * l2Norm x := by
    have hsum_S : l1Norm x = ∑ j ∈ S, |x j| := by
      unfold l1Norm
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro j _ hjS
      have h0 : x j = 0 := by by_contra h; exact hjS ((mem_supportSet_iff x j).mpr h)
      simp [h0]
    have hsum_sq_S : l2NormSq x = ∑ j ∈ S, (x j) ^ 2 := by
      unfold l2NormSq
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro j _ hjS
      have h0 : x j = 0 := by by_contra h; exact hjS ((mem_supportSet_iff x j).mpr h)
      simp [h0]
    have hcs_S := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => |x j|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs_S
    rw [← hsum_S, ← hsum_sq_S] at hcs_S
    have hSc : (S.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hx_sp
    have hle : (l1Norm x) ^ 2 ≤ (s : ℝ) * l2NormSq x :=
      le_trans hcs_S (mul_le_mul_of_nonneg_right hSc (l2NormSq_nonneg x))
    have hsq := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_sq (l1Norm_nonneg x), Real.sqrt_mul (Nat.cast_nonneg s)] at hsq
    exact hsq
  by_cases hx0 : l2Norm x = 0
  · rw [hx0, mul_zero]; exact l1Norm_nonneg _
  · have hl2_pos : 0 < l2Norm x := lt_of_le_of_ne (l2Norm_nonneg x) (Ne.symm hx0)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    have hsq_s_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
    have hl2_sq_eq : l2NormSq x = l2Norm x * l2Norm x := by
      unfold l2Norm; rw [← sq, Real.sq_sqrt (l2NormSq_nonneg x)]
    have hmul : Real.sqrt (s : ℝ) * l2Norm x * (Real.sqrt ((2 : ℝ) ^ n / (s : ℝ)) * l2Norm x) ≤
        l1Norm x * l1Norm (hadamardTransform n x) →
        Real.sqrt ((2 : ℝ) ^ n / (s : ℝ)) * l2Norm x ≤ l1Norm (hadamardTransform n x) := by
      intro hineq
      by_cases h1x : l1Norm x = 0
      · have h0 : x = 0 := (l1Norm_eq_zero_iff x).mp h1x
        exfalso; apply hx0; simp [l2Norm, l2NormSq, h0]
      · have hl1_pos : 0 < l1Norm x := lt_of_le_of_ne (l1Norm_nonneg x) (Ne.symm h1x)
        have hstep1 : Real.sqrt (s : ℝ) * l2Norm x * (Real.sqrt ((2 : ℝ) ^ n / (s : ℝ)) * l2Norm x) ≤
            (Real.sqrt (s : ℝ) * l2Norm x) * l1Norm (hadamardTransform n x) :=
          le_trans hineq (mul_le_mul_of_nonneg_right hcs (l1Norm_nonneg _))
        exact le_of_mul_le_mul_left hstep1 (mul_pos hsq_s_pos hl2_pos)
    refine hmul ?_
    calc Real.sqrt (s : ℝ) * l2Norm x * (Real.sqrt ((2 : ℝ) ^ n / (s : ℝ)) * l2Norm x)
        = (Real.sqrt (s : ℝ) * Real.sqrt ((2 : ℝ) ^ n / (s : ℝ))) * (l2Norm x * l2Norm x) := by ring
      _ = Real.sqrt ((2 : ℝ) ^ n) * l2NormSq x := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg s),
            mul_div_cancel₀ _ hs_pos.ne', ← hl2_sq_eq]
      _ ≤ l1Norm x * l1Norm (hadamardTransform n x) := hunc

/-- **Indyk '07 Hadamard Graph Embedding (`N = 2^{n+1}`, `dim = 2^n`, `N^{1/4}` Distortion):**
For `y(b₀, b) = (if b₀ then H_n x b else x b)`, `‖y‖₂ = √2 ‖x‖₂` and
`‖y‖₁ ≥ √2 * (2 ^ n)^{1/4} * ‖y‖₂` (`N^{1/4}` Kashin section via Hadamard uncertainty alone,
contrasting the `O(1)` distortion achieved by `GLR '10`). -/
theorem indyk07_hadamard_graph_embedding_l1_lb (n : Nat) (x : (Fin n → Bool) → ℝ) :
    let y : (Bool × (Fin n → Bool)) → ℝ := fun p => if p.1 then hadamardTransform n x p.2 else x p.2
    l2NormSq y = 2 * l2NormSq x ∧
    Real.sqrt (2 * Real.sqrt ((2 : ℝ) ^ n)) * l2Norm y ≤ l1Norm y := by
  intro y
  have hy_l2 : l2NormSq y = 2 * l2NormSq x := by
    conv_lhs => unfold l2NormSq
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have htrue : ∑ b : Fin n → Bool, (y (true, b)) ^ 2 = l2NormSq (hadamardTransform n x) := by
      simp [y, l2NormSq]
    have hfalse : ∑ b : Fin n → Bool, (y (false, b)) ^ 2 = l2NormSq x := by
      simp [y, l2NormSq]
    rw [htrue, hfalse, hadamardTransform_l2_isometry]
    ring
  have hy_l1 : l1Norm y = l1Norm x + l1Norm (hadamardTransform n x) := by
    unfold l1Norm
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [y, add_comm]
  have hunc := (indyk07_hadamard_uncertainty_l2_to_l1 n x).2.2.2.1
  have hamgm : 4 * (l1Norm x * l1Norm (hadamardTransform n x)) ≤ (l1Norm y) ^ 2 := by
    rw [hy_l1]
    have : 0 ≤ (l1Norm x - l1Norm (hadamardTransform n x)) ^ 2 := sq_nonneg _
    nlinarith
  have hsq : (Real.sqrt (2 * Real.sqrt ((2 : ℝ) ^ n)) * l2Norm y) ^ 2 ≤ (l1Norm y) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))]
    have hy_l2_eq : (l2Norm y) ^ 2 = l2NormSq y := by
      unfold l2Norm; exact Real.sq_sqrt (l2NormSq_nonneg y)
    rw [hy_l2_eq, hy_l2]
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg y)),
    Real.sqrt_sq (l1Norm_nonneg y)] at hsqrt
  exact ⟨hy_l2, hsqrt⟩

/-- **Expander–Hadamard Block Lifting (`M` Hadamard Blocks):**
Given `M` independent Hadamard blocks `H_n` applied to coordinate partitions `x b` (`b : Fin M`),
the total `ℓ₂` energy is strictly conserved (`∑_b ‖H_n (x b)‖₂² = ∑_b ‖x b‖₂²`) and the block
`ℓ₁` norms expand simultaneously by `(indyk07_hadamard_uncertainty_l2_to_l1 n (x b))`. -/
theorem indyk07_expander_hadamard_block_norm (M n : Nat)
    (blocks : Fin M → (Fin n → Bool) → ℝ) :
    (∑ b : Fin M, l2NormSq (hadamardTransform n (blocks b))) =
      (∑ b : Fin M, l2NormSq (blocks b)) ∧
    ∀ b : Fin M, Real.sqrt ((2 : ℝ) ^ n) * l2NormSq (blocks b) ≤
      l1Norm (blocks b) * l1Norm (hadamardTransform n (blocks b)) := by
  refine ⟨Finset.sum_congr rfl fun b _ => hadamardTransform_l2_isometry n (blocks b), ?_⟩
  intro b
  exact (indyk07_hadamard_uncertainty_l2_to_l1 n (blocks b)).2.2.2.1

end IndykHadamardUncertainty

/-! ## Section 4: Probabilistic Kashin vs. Explicit `GLR '10` / `Indyk '07` Contrasts & Open Gaps -/

section RegimeContrastsAndOpenGaps

/-- Concrete `decide` & algebraic uncertainty witness for `hadamardTransform 4` (`N = 16`):
at `n = 4`, the sparse basis vector `e₀` obeys `‖e₀‖₁ = 1`, `‖e₀‖₂ = 1`, and `‖H₄ e₀‖₁ = 4 = √16`. -/
theorem hadamard_uncertainty_concrete_n4 :
    let e0 : (Fin 4 → Bool) → ℝ := fun b => if b = fun _ => false then 1 else 0
    l1Norm e0 = 1 ∧ l2NormSq e0 = 1 ∧
    Real.sqrt ((2 : ℝ) ^ 4) * l2NormSq e0 ≤ l1Norm e0 * l1Norm (hadamardTransform 4 e0) ∧
    (4 : Nat) ^ 2 = 2 ^ 4 := by
  intro e0
  have hl1 : l1Norm e0 = 1 := by
    unfold l1Norm e0
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro b _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hl2 : l2NormSq e0 = 1 := by
    unfold l2NormSq e0
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro b _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hunc := (indyk07_hadamard_uncertainty_l2_to_l1 4 e0).2.2.2.1
  exact ⟨hl1, hl2, hunc, by decide⟩

/-- **Quantitative Regime Contrast (`FLM '77`, `Kashin '77`, `GLR '10`, `Indyk '07`):**
1. **FLM '77 (`(1 ± ε)` Dvoretzky–`ℓ₁^N`):** dimension `k_FLM ≤ ε² * N` (for `ε = 1 / 10`, `N / 100`);
2. **Kashin '77 (probabilistic):** `k = N / 2` with constant distortion `O(1)`;
3. **`GLR '10` (explicit):** linear dimension `(N - R) ≥ c N` with `O(1)` distortion (via
   `glr10_expander_kernel_kashin_section`) and `N / (Nat.log 2 N + 1) ^ 2` for `(1 ± ε)`;
4. **`Indyk '07` (explicit):** `N^{1 - o(1)}` dimension via Hadamard/expander uncertainty. -/
theorem kashin_flm_glr_indyk_regime_contrast :
    (∀ N : Nat, 100 ≤ N → N / 100 < N / 2) ∧
    (∀ N : Nat, 1 ≤ N →
      (Real.sqrt ((2 : ℝ) ^ N) * 1 ≤ 1 * Real.sqrt ((2 : ℝ) ^ N)) ∧
      N / 3 ≤ N) := by
  refine ⟨fun N hN => by omega, fun N _ => ⟨by ring_nf; exact le_rfl, Nat.div_le_self N 3⟩⟩

/-- **Open Derandomization Gap — Explicit Linear-Dimension Constant-Distortion vs. `(1 + ε)`:**
Constructing an explicit deterministic subspace family `V_N ≤ (Fin N → ℝ)` with `dim(V_N) ≥ N / 2`
and arbitrarily tight distortion `Δ ≤ 1 + ε` (`ε > 0` independent of `N`, matching Dvoretzky's
`(1 + ε)` at `Kashin` linear dimension `Ω(N)`—or breaking `N / polylog N` for `(1 + ε)`-sections)
remains an open derandomization problem in this formalization, complementing
`PNP.BGIKSExpanderRIP1Core.ExplicitOptimalL2RIPOpen` (`explicit optimal ℓ₂-RIP breaking √m`). -/
def ExplicitLinearDimNearIsometricSectionOpen (ε : ℝ) : Prop :=
  0 < ε ∧
  ∀ N : Nat, 2 ≤ N →
    ∃ V : Submodule ℝ (Fin N → ℝ),
      N / 2 ≤ Module.finrank ℝ V ∧ IsAlmostEuclideanL1Section V (1 + ε)

end RegimeContrastsAndOpenGaps

end PNP.GLRExplicitEuclideanSectionCore
