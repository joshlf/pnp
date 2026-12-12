/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DCM20DDNNFRectangleCoverCore

/-!
# Exponential `d-DNNF` Lower Bounds for Weak `ε`-Approximation via `𝔽₂` Bilinear Forms (`dCM20` Thm 2)

This module proves **Theorem 2** of Alexis de Colnet and Stefan Mengel, *"Lower Bounds for
Approximate Knowledge Compilation"*, *IJCAI* '20 (`doi:10.24963/ijcai.2020/254`; full version
`arXiv:2011.13721v1`, `doi:10.48550/arXiv.2011.13721`), establishing an unconditional
`2^{Ω(n)}` lower bound on the size of any `d-DNNF` weakly `ε`-approximating an explicit class of
`𝔽₂` bilinear forms `f_A(x, y) = xᵀ A y` for every `0 ≤ ε < 1/2`, with **zero external
black-boxes** and all manuscript errata explicitly refuted and repaired:

1. **Zero-Black-Box Random-Matrix Submatrix-Rank Existence (`[dCM20-E6]`):**
   - Replaces the external Ajtai (`2005`) citation completely with a self-contained elementary
     counting proof over uniform `n × n` matrices over `ZMod 2`: for every `n ≥ 73` (and via a
     one-line crude bound for `n ≥ 85`), there exists `A ∈ 𝔽₂^{n × n}` whose every
     `⌈n/3⌉ × ⌈n/3⌉` submatrix has rank `≥ ⌊⌈n/3⌉ / 2⌋ + 1`
     (`exists_submatrix_rank_matrix_ge73`, `exists_submatrix_rank_matrix_ge85`).
2. **Exact Bilinear Model Count (`Claim 5`) & Lindsey's Discrepancy Bound (`Lemma 7`):**
   - Proves `2 · |f_A⁻¹(1)| = 2ⁿ · (2ⁿ - 2^{n - rk(A)})` (`bilinearFn_modelCount`,
     `claim5_bilinear_modelCount_lb`) and the square-root-free integer discrepancy bound
     `alignedDiscInt(f_A, ρ₁ ∧ ρ₂)² · 2^{rk(A)} ≤ 2^{4s}` (`lemma7_bilinear_aligned_disc_int`,
     `lemma7_bilinear_aligned_disc_rat`).
3. **Repaired `Lemma 8` (`[dCM20-E1]` / `[dCM20-E1b]`), `Lemma 9`, `Lemma 10`, & Repaired
   `Claim 6` (`[dCM20-E2]`):**
   - Refutes both the printed `δ = 2/3` threshold (`dcm20_e1_printed_delta_refutation`) and the
     unsharpened `⌈n/3⌉ ≤ |X₁| ≤ 2n - ⌈n/3⌉` bound (`dcm20_e1b_scout1_bound_refutation`), proving
     the exact sharp `2n`-variable balanced-rectangle conditioning lemma at `s = ⌈n/3⌉` with
     complement conditioning `S = (X ∪ Y) \ (C ∪ R)` (`lemma8_balanced_rect_conditioning`).
   - Proves conditioning discrepancy averaging (`lemma9_conditioning_disc_sq`) and the
     `(s + 1) × (s + 1)` affine-to-bilinear homogenization lift preserving rank
     (`lemma10_conditioned_bilinear_lift`).
   - Refutes the printed factor-`1/4` inversion in `Claim 6` on a rank-`1` bilinear form
     (`dcm20_e2_printed_claim6_refutation`: `1/16 > 1/32`) and proves the repaired sharp bound
     `Disc(f_A, r)² ≤ 16 · 2^{-rk}` (`claim6_bilinear_balanced_rect_disc`).
4. **Main Theorem (`Theorem 2`):**
   - Combines `Theorem 1`, `Lemma 1`, `Claim 5`, repaired `Claim 6`, and `[dCM20-E6]` to prove
     that for every `0 ≤ ε < 1/2`, there exists `n₀ ≥ 73` such that for all `n ≥ n₀`, there is
     a bilinear form `f_A` on `2n` variables whose every `DM02.IsDDNNF` weak `ε`-approximator `D`
     satisfies `((1/2 - ε) / 8) · 2^{n / 12} ≤ D.edgeSize`
     (`theorem2_weak_approx_ddnnf_exp_lb`).
-/

set_option autoImplicit false

namespace PNP.DCM20BilinearWeakApproxLBTheorem

open PNP.DM02KnowledgeCompilationMapCore
open PNP.DCM20DDNNFRectangleCoverCore

/-! ## Section 1: `𝔽₂` Linear Algebra, Submodule Cardinality, & Integer Cauchy–Schwarz -/

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

/-- Canonical map `Bool → ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def b2z (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Canonical map `ZMod 2 → Bool` (`0 ↦ false`, `1 ↦ true`). -/
def z2b (c : ZMod 2) : Bool :=
  decide (c = 1)

/-- `z2b` is a left inverse to `b2z`. -/
theorem z2b_b2z (b : Bool) : z2b (b2z b) = b := by
  cases b <;> decide

/-- `b2z` is a left inverse to `z2b`. -/
theorem b2z_z2b (c : ZMod 2) : b2z (z2b c) = c := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> decide

/-- Bijection `Bool ≃ ZMod 2`. -/
def boolZMod2Equiv : Bool ≃ ZMod 2 where
  toFun := b2z
  invFun := z2b
  left_inv := z2b_b2z
  right_inv := b2z_z2b

/-- Bijection `(α → Bool) ≃ (α → ZMod 2)` induced pointwise by `boolZMod2Equiv`. -/
def vecBoolZMod2Equiv (α : Type*) : (α → Bool) ≃ (α → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl α) boolZMod2Equiv

/-- Cardinality of any finite-dimensional `ZMod 2` vector space equals `2 ^ finrank`. -/
theorem card_eq_two_pow_finrank {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] :
    Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
  classical
  have : Module.Finite (ZMod 2) V := ⟨⟨Finset.univ, by simp⟩⟩
  let e : V ≃ (Fin (Module.finrank (ZMod 2) V) → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun.toEquiv
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp [ZMod.card]

/-- Cardinality of the kernel of `A.mulVecLin : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)`
equals `2 ^ (k - A.rank)`. -/
theorem card_ker_mulVec {m k : Nat} (A : Matrix (Fin m) (Fin k) (ZMod 2)) :
    (Finset.univ.filter fun y : Fin k → ZMod 2 => A.mulVec y = 0).card = 2 ^ (k - A.rank) := by
  classical
  let K := LinearMap.ker A.mulVecLin
  have hcard : (Finset.univ.filter fun y : Fin k → ZMod 2 => A.mulVec y = 0).card =
      Fintype.card K := by
    rw [Fintype.card_subtype]
    congr 1; ext y; simp [K, LinearMap.mem_ker]
  rw [hcard, card_eq_two_pow_finrank]
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hdom : Module.finrank (ZMod 2) (Fin k → ZMod 2) = k := by simp
  rw [hdom] at hrn
  change 2 ^ Module.finrank (ZMod 2) K = 2 ^ (k - A.rank)
  have hrkEq : A.rank + Module.finrank (ZMod 2) K = k := hrn
  congr 1
  omega

/-- For any nonzero vector `v : Fin k → ZMod 2`, the signed character sum
`∑ x, (if dotProduct x v = 1 then 1 else -1)` vanishes identically. -/
theorem sum_char_dotProduct_eq_zero {k : Nat} {v : Fin k → ZMod 2} (hv : v ≠ 0) :
    (∑ x : Fin k → ZMod 2, if dotProduct x v = 1 then (1 : Int) else -1) = 0 := by
  classical
  have hex : ∃ i : Fin k, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  rcases hex with ⟨i0, hi0⟩
  have hvi0 : v i0 = 1 := by
    rcases zmod2_eq_zero_or_one (v i0) with h0 | h1
    · exact absurd h0 hi0
    · exact h1
  let e : (Fin k → ZMod 2) ≃ (Fin k → ZMod 2) :=
    { toFun := fun x => Function.update x i0 (x i0 + 1)
      invFun := fun x => Function.update x i0 (x i0 + 1)
      left_inv := fun x => by
        ext j; by_cases hj : j = i0
        · subst hj; simp only [Function.update_self]
          rcases zmod2_eq_zero_or_one (x j) with h | h <;> rw [h] <;> decide
        · simp [Function.update_of_ne hj]
      right_inv := fun x => by
        ext j; by_cases hj : j = i0
        · subst hj; simp only [Function.update_self]
          rcases zmod2_eq_zero_or_one (x j) with h | h <;> rw [h] <;> decide
        · simp [Function.update_of_ne hj] }
  have hflip : ∀ x : Fin k → ZMod 2, dotProduct (e x) v = dotProduct x v + 1 := by
    intro x
    unfold dotProduct
    have hsplit : ∀ f : Fin k → ZMod 2,
        (∑ j : Fin k, f j) = f i0 + ∑ j ∈ Finset.univ.erase i0, f j :=
      fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0)).symm
    rw [hsplit (fun j => e x j * v j), hsplit (fun j => x j * v j)]
    have hrest : (∑ j ∈ Finset.univ.erase i0, e x j * v j) =
        ∑ j ∈ Finset.univ.erase i0, x j * v j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [e, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]
    simp only [e, Equiv.coe_fn_mk, Function.update_self, hvi0, mul_one]
    ring
  have hsum_neg :
      (∑ x : Fin k → ZMod 2, if dotProduct x v = 1 then (1 : Int) else -1) =
      -(∑ x : Fin k → ZMod 2, if dotProduct x v = 1 then (1 : Int) else -1) := by
    conv_lhs => rw [← Equiv.sum_comp e]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hflip x]
    rcases zmod2_eq_zero_or_one (dotProduct x v) with h | h <;> rw [h] <;> decide
  omega

/-- For any nonzero vector `v : Fin k → ZMod 2`, exactly half of all vectors `x : Fin k → ZMod 2`
satisfy `dotProduct x v = 1`. -/
theorem two_mul_card_dotProduct_eq_one {k : Nat} {v : Fin k → ZMod 2} (hv : v ≠ 0) :
    2 * (Finset.univ.filter fun x : Fin k → ZMod 2 => dotProduct x v = 1).card = 2 ^ k := by
  classical
  have hzero := sum_char_dotProduct_eq_zero hv
  have hcard_univ : (Finset.univ : Finset (Fin k → ZMod 2)).card = 2 ^ k := by
    simp [Fintype.card_pi, ZMod.card]
  have hsum_card :
      (∑ x : Fin k → ZMod 2, if dotProduct x v = 1 then (1 : Int) else -1) =
        2 * ((Finset.univ.filter fun x : Fin k → ZMod 2 => dotProduct x v = 1).card : Int) -
          (2 ^ k : Int) := by
    have hrew : ∀ x : Fin k → ZMod 2,
        (if dotProduct x v = 1 then (1 : Int) else -1) =
          (if dotProduct x v = 1 then (2 : Int) else 0) - 1 := by
      intro x; split_ifs <;> norm_num
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, hcard_univ]
    push_cast
    ring
  rw [hsum_card] at hzero
  have hint : (2 : Int) * ((Finset.univ.filter fun x : Fin k → ZMod 2 =>
      dotProduct x v = 1).card : Int) = (2 ^ k : Int) := by omega
  exact_mod_cast hint

/-- Elementary integer Cauchy–Schwarz inequality over any finite set `s`:
`(∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, (f i) ^ 2) * (∑ i ∈ s, (g i) ^ 2)`. -/
theorem int_cauchy_schwarz {α : Type*} (s : Finset α) (f g : α → Int) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, (f i) ^ 2) * (∑ i ∈ s, (g i) ^ 2) := by
  have hnonneg :
      (0 : Int) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand :
      (∑ i ∈ s, ∑ j ∈ s, (f i * g j - f j * g i) ^ 2) =
        2 * ((∑ i ∈ s, (f i) ^ 2) * (∑ j ∈ s, (g j) ^ 2) - (∑ i ∈ s, f i * g i) ^ 2) := by
    have hterm : ∀ i j,
        (f i * g j - f j * g i) ^ 2 =
          (f i) ^ 2 * (g j) ^ 2 + (f j) ^ 2 * (g i) ^ 2 - 2 * ((f i * g i) * (f j * g j)) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

/-! ## Section 2: Zero-Black-Box `𝔽₂` Random-Matrix Submatrix-Rank Existence (`[dCM20-E6]`) -/

/-- A matrix `A : Matrix (Fin n) (Fin n) (ZMod 2)` has the `(s, rk)` submatrix-rank property if
every `s × s` submatrix of `A` has rank at least `rk`. -/
def HasSubmatrixRank {n : Nat} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (s rk : Nat) : Prop :=
  ∀ R C : Finset (Fin n), R.card = s → C.card = s →
    rk ≤ (A.submatrix (fun i : R => i.val) (fun j : C => j.val)).rank

/-- If `HasSubmatrixRank A s rk` holds with `s ≤ n`, then the full matrix `A` also has rank `≥ rk`. -/
theorem HasSubmatrixRank.rank_ge {n s rk : Nat} {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h : HasSubmatrixRank A s rk) (hsn : s ≤ n) : rk ≤ A.rank := by
  have hcard : s ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hsn
  rcases Finset.exists_subset_card_eq hcard with ⟨S, _, hScard⟩
  have hsub := h S S hScard hScard
  let P : Matrix S (Fin n) (ZMod 2) := fun i j => if i.val = j then 1 else 0
  let Q : Matrix (Fin n) S (ZMod 2) := fun i j => if i = j.val then 1 else 0
  have hfac : A.submatrix (fun i : S => i.val) (fun j : S => j.val) = P * A * Q := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, P, Q]
    rw [Finset.sum_eq_single j.val]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single i.val]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i.val) hi
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j.val) hj
  rw [hfac] at hsub
  exact hsub.trans ((Matrix.rank_mul_le_left (P * A) Q).trans (Matrix.rank_mul_le_right P A))

/-- Row-span characterization of low-rank matrices over `ZMod 2`: if `M : Matrix R C (ZMod 2)` has
`M.rank ≤ r` and `r ≤ R.card`, then there exists an `r`-subset `I ⊆ R` whose rows span every row of
`M`. -/
private theorem exists_spanning_rows_of_rank_le {n r s : Nat} {R C : Finset (Fin n)}
    (hR : R.card = s) (hrs : r ≤ s) (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (hrk : (A.submatrix (fun i : R => i.val) (fun j : C => j.val)).rank ≤ r) :
    ∃ I : Finset (Fin n), I ⊆ R ∧ I.card = r ∧
      ∀ i ∈ R \ I,
        (fun j : C => A i j.val) ∈
          Submodule.span (ZMod 2) ((fun i' : Fin n => fun j : C => A i' j.val) '' (I : Set (Fin n))) := by
  classical
  set M : Matrix R C (ZMod 2) := A.submatrix (fun i : R => i.val) (fun j : C => j.val)
  set rowFn : R → (C → ZMod 2) := fun i j => M i j
  have hrange : LinearMap.range M.transpose.mulVecLin =
      Submodule.span (ZMod 2) (Set.range rowFn) := by
    apply le_antisymm
    · rintro v ⟨x, rfl⟩
      have hv : M.transpose.mulVecLin x = ∑ i : R, x i • rowFn i := by
        ext j
        simp [Matrix.mulVec, dotProduct, rowFn, M, mul_comm]
      rw [hv]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      simp [rowFn]
  rcases exists_linearIndependent (ZMod 2) (Set.range rowFn) with ⟨S, hSsub, hSspan, hSli⟩
  have hSfin : S.Finite := Set.toFinite S
  let _ : Fintype S := hSfin.fintype
  have hScard_le : Fintype.card S ≤ r := by
    have h1 : Fintype.card S ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) S) := by
      have hliW : LinearIndependent (ZMod 2) (fun v : S => (⟨v.val, Submodule.subset_span v.prop⟩ :
          Submodule.span (ZMod 2) S)) := by
        rw [linearIndependent_iff'] at hSli ⊢
        intro t g hsum i hi
        apply hSli t g _ i hi
        have hval := congrArg Subtype.val hsum
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] using hval
      have : Module.Finite (ZMod 2) (Submodule.span (ZMod 2) S) := ⟨⟨Finset.univ, by simp⟩⟩
      exact hliW.fintype_card_le_finrank
    have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) S) = M.rank := by
      rw [hSspan, ← hrange]
      exact Matrix.rank_transpose M
    omega
  have hpre : ∀ v : S, ∃ i : R, rowFn i = v.val := fun v => hSsub v.prop
  choose idx hidx using hpre
  let I0 : Finset (Fin n) := Finset.univ.image (fun v : S => (idx v).val)
  have hI0sub : I0 ⊆ R := by
    intro x hx; rcases Finset.mem_image.1 hx with ⟨v, _, rfl⟩; exact (idx v).prop
  have hI0card : I0.card ≤ r := (Finset.card_image_le).trans (by simpa using hScard_le)
  have hrem : r - I0.card ≤ (R \ I0).card := by
    rw [Finset.card_sdiff_of_subset hI0sub, hR]; omega
  rcases Finset.exists_subset_card_eq hrem with ⟨T, hTsub, hTcard⟩
  have hdisj : Disjoint I0 T := Finset.disjoint_sdiff.mono_right hTsub
  refine ⟨I0 ∪ T, Finset.union_subset hI0sub (hTsub.trans Finset.sdiff_subset), ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
  · intro i hi
    have hiR : i ∈ R := (Finset.mem_sdiff.1 hi).1
    have hmemW : rowFn ⟨i, hiR⟩ ∈ Submodule.span (ZMod 2) S := by
      rw [hSspan]; exact Submodule.subset_span ⟨⟨i, hiR⟩, rfl⟩
    refine Submodule.span_mono ?_ hmemW
    intro v hvS
    refine ⟨(idx ⟨v, hvS⟩).val, Finset.mem_coe.2 (Finset.mem_union_left T
      (Finset.mem_image.2 ⟨⟨v, hvS⟩, Finset.mem_univ _, rfl⟩)), ?_⟩
    exact hidx ⟨v, hvS⟩

/-- Counting bad matrices for a fixed triple `(R, C, I)` (`|R| = |C| = s`, `I ⊆ R`, `|I| = r`):
the number of `n × n` matrices over `ZMod 2` whose `(R \ I) × C` rows all lie in the span of the
`I × C` rows satisfies `card * 2 ^ ((s - r) ^ 2) ≤ 2 ^ (n * n)`. -/
private theorem card_bad_matrices_for_triple {n s r : Nat} (R C I : Finset (Fin n))
    (hR : R.card = s) (hC : C.card = s) (hIR : I ⊆ R) (hI : I.card = r)
    [DecidablePred fun A : Matrix (Fin n) (Fin n) (ZMod 2) =>
      ∀ i ∈ R \ I,
        (fun j : C => A i j.val) ∈
          Submodule.span (ZMod 2) ((fun i' : Fin n => fun j : C => A i' j.val) '' (I : Set (Fin n)))] :
    let bad := Finset.univ.filter fun A : Matrix (Fin n) (Fin n) (ZMod 2) =>
      ∀ i ∈ R \ I,
        (fun j : C => A i j.val) ∈
          Submodule.span (ZMod 2) ((fun i' : Fin n => fun j : C => A i' j.val) '' (I : Set (Fin n)))
    bad.card * 2 ^ ((s - r) ^ 2) ≤ 2 ^ (n * n) := by
  classical
  have hrs : r ≤ s := by rw [← hI, ← hR]; exact Finset.card_le_card hIR
  set RI : Finset (Fin n) := R \ I
  set Dep : Finset (Fin n × Fin n) := RI ×ˢ C
  set Free : Finset (Fin n × Fin n) := Finset.univ \ Dep
  have hDepCard : Dep.card = (s - r) * s := by
    rw [Finset.card_product, Finset.card_sdiff_of_subset hIR, hR, hI, hC]
  have hFreeCard : Free.card + Dep.card = n * n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Dep)
    simpa [Free] using this
  let splitEquiv : Matrix (Fin n) (Fin n) (ZMod 2) ≃
      (Free → ZMod 2) × (RI → (C → ZMod 2)) :=
    { toFun := fun A =>
        (fun p => A p.val.1 p.val.2, fun i j => A i.val j.val)
      invFun := fun fg i j =>
        if h : (i, j) ∈ Dep then
          fg.2 ⟨i, (Finset.mem_product.1 h).1⟩ ⟨j, (Finset.mem_product.1 h).2⟩
        else
          fg.1 ⟨(i, j), Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun A => by
        ext i j; dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨f, g⟩ => by
        refine Prod.ext ?_ ?_
        · ext p
          have hp : p.val ∉ Dep := (Finset.mem_sdiff.1 p.prop).2
          simp [hp]
        · ext i j
          have hij : (i.val, j.val) ∈ Dep := Finset.mem_product.2 ⟨i.prop, j.prop⟩
          simp [hij] }
  have hI_free : ∀ (i' : I) (j : C), (i'.val, j.val) ∈ Free := by
    intro i' j
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hmem => ?_⟩
    exact (Finset.mem_sdiff.1 (Finset.mem_product.1 hmem).1).2 i'.prop
  let rowSpan (f : Free → ZMod 2) : Submodule (ZMod 2) (C → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range fun i' : I => fun j : C => f ⟨(i'.val, j.val), hI_free i' j⟩)
  have hSpanCard : ∀ f : Free → ZMod 2, Fintype.card (rowSpan f) ≤ 2 ^ r := by
    intro f
    rw [card_eq_two_pow_finrank]
    apply Nat.pow_le_pow_right (by omega)
    let gen : I → (C → ZMod 2) := fun i' j => f ⟨(i'.val, j.val), hI_free i' j⟩
    have htoFin : (Set.range gen).toFinset = Finset.univ.image gen := by
      ext w; simp
    calc Module.finrank (ZMod 2) (rowSpan f)
        ≤ (Set.range gen).toFinset.card := finrank_span_le_card (Set.range gen)
      _ = (Finset.univ.image gen).card := by rw [htoFin]
      _ ≤ (Finset.univ : Finset I).card := Finset.card_image_le
      _ = r := by rw [Finset.card_univ, Fintype.card_coe, hI]
  set bad := Finset.univ.filter fun A : Matrix (Fin n) (Fin n) (ZMod 2) =>
    ∀ i ∈ RI,
      (fun j : C => A i j.val) ∈
        Submodule.span (ZMod 2) ((fun i' : Fin n => fun j : C => A i' j.val) '' (I : Set (Fin n)))
  let badPairs : Finset ((Free → ZMod 2) × (RI → (C → ZMod 2))) :=
    Finset.univ.filter fun fg => ∀ i : RI, fg.2 i ∈ rowSpan fg.1
  have hbad_eq : bad.card = badPairs.card := by
    refine Finset.card_bij (fun A _ => splitEquiv A) ?_ ?_ ?_
    · intro A hA
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hA
      simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have hi := hA i.val i.prop
      have hset : ((fun i' : Fin n => fun j : C => A i' j.val) '' (I : Set (Fin n))) =
          Set.range (fun i' : I => fun j : C => (splitEquiv A).1 ⟨(i'.val, j.val), hI_free i' j⟩) := by
        ext w; constructor
        · rintro ⟨i', hi', rfl⟩; exact ⟨⟨i', hi'⟩, rfl⟩
        · rintro ⟨⟨i', hi'⟩, rfl⟩; exact ⟨i', hi', rfl⟩
      change (fun j : C => A i.val j.val) ∈
        Submodule.span (ZMod 2)
          (Set.range fun i' : I => fun j : C => (splitEquiv A).1 ⟨(i'.val, j.val), hI_free i' j⟩)
      rw [← hset]; exact hi
    · intro A₁ _ A₂ _ h; exact splitEquiv.injective h
    · intro fg hfg
      refine ⟨splitEquiv.symm fg, ?_, splitEquiv.apply_symm_apply fg⟩
      simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hfg
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      have hfg_i := hfg ⟨i, hi⟩
      have heq1 : (fun j : C => splitEquiv.symm fg i j.val) = fg.2 ⟨i, hi⟩ := by
        ext j
        have hij : (i, j.val) ∈ Dep := Finset.mem_product.2 ⟨hi, j.prop⟩
        change (if h : (i, j.val) ∈ Dep then
            fg.2 ⟨i, (Finset.mem_product.1 h).1⟩ ⟨j.val, (Finset.mem_product.1 h).2⟩
          else _) = fg.2 ⟨i, hi⟩ j
        simp only [hij, ↓reduceDIte]
      have heq2 : ((fun i' : Fin n => fun j : C => splitEquiv.symm fg i' j.val) '' (I : Set (Fin n))) =
          Set.range (fun i' : I => fun j : C => fg.1 ⟨(i'.val, j.val), hI_free i' j⟩) := by
        ext w; simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists]
        constructor
        · rintro ⟨i', hi', rfl⟩
          refine ⟨i', hi', ?_⟩
          ext j
          have hni : (i', j.val) ∉ Dep := (Finset.mem_sdiff.1 (hI_free ⟨i', hi'⟩ j)).2
          change fg.1 ⟨(i', j.val), hI_free ⟨i', hi'⟩ j⟩ =
            if h : (i', j.val) ∈ Dep then _ else fg.1 ⟨(i', j.val), Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩⟩
          simp only [hni, ↓reduceDIte]
        · rintro ⟨i', hi', rfl⟩
          refine ⟨i', hi', ?_⟩
          ext j
          have hni : (i', j.val) ∉ Dep := (Finset.mem_sdiff.1 (hI_free ⟨i', hi'⟩ j)).2
          change (if h : (i', j.val) ∈ Dep then _
            else fg.1 ⟨(i', j.val), Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩⟩) =
            fg.1 ⟨(i', j.val), hI_free ⟨i', hi'⟩ j⟩
          simp only [hni, ↓reduceDIte]
      rw [heq1, heq2]; exact hfg_i
  have hPairsCard : badPairs.card ≤ 2 ^ Free.card * (2 ^ r) ^ (s - r) := by
    have hsigma : badPairs.card =
        ∑ f : Free → ZMod 2,
          (Finset.univ.filter fun g : RI → (C → ZMod 2) => ∀ i : RI, g i ∈ rowSpan f).card := by
      have hrew : badPairs =
          (Finset.univ : Finset (Free → ZMod 2)).biUnion fun f =>
            (Finset.univ.filter fun g : RI → (C → ZMod 2) =>
              ∀ i : RI, g i ∈ rowSpan f).map
              ⟨fun g => (f, g), fun _ _ h => (Prod.mk.inj h).2⟩ := by
        ext ⟨f, g⟩
        constructor
        · intro h
          exact Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
            Finset.mem_map.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩, rfl⟩⟩
        · intro h
          rcases Finset.mem_biUnion.1 h with ⟨f', _, h2⟩
          rcases Finset.mem_map.1 h2 with ⟨g', hg', heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hg').2⟩
      rw [hrew, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun f _ => Finset.card_map _
      · intro f₁ _ f₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        rcases hx1 with ⟨g₁, _, rfl⟩
        rcases hx2 with ⟨g₂, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
    rw [hsigma]
    have hfiber : ∀ f : Free → ZMod 2,
        (Finset.univ.filter fun g : RI → (C → ZMod 2) => ∀ i : RI, g i ∈ rowSpan f).card ≤
          (2 ^ r) ^ (s - r) := by
      intro f
      have hcardEq :
          (Finset.univ.filter fun g : RI → (C → ZMod 2) => ∀ i : RI, g i ∈ rowSpan f).card =
            Fintype.card (RI → rowSpan f) := by
        refine Finset.card_bij (fun g hg => fun i => ⟨g i, (Finset.mem_filter.1 hg).2 i⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro g₁ _ g₂ _ h; funext i; exact congrArg Subtype.val (congrFun h i)
        · intro h _
          refine ⟨fun i => (h i).val, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => (h i).prop⟩, ?_⟩
          ext i; rfl
      rw [hcardEq, Fintype.card_fun, Fintype.card_coe, Finset.card_sdiff_of_subset hIR, hR, hI]
      exact Nat.pow_le_pow_left (hSpanCard f) (s - r)
    calc (∑ f : Free → ZMod 2,
            (Finset.univ.filter fun g : RI → (C → ZMod 2) => ∀ i : RI, g i ∈ rowSpan f).card)
        ≤ ∑ _f : Free → ZMod 2, (2 ^ r) ^ (s - r) := Finset.sum_le_sum fun f _ => hfiber f
      _ = 2 ^ Free.card * (2 ^ r) ^ (s - r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, smul_eq_mul]
          simp [ZMod.card]
  dsimp only
  have hbad_goal :
      ∀ (inst : DecidablePred fun A : Matrix (Fin n) (Fin n) (ZMod 2) =>
        ∀ i ∈ R \ I,
          (fun j : C => A i j.val) ∈
            Submodule.span (ZMod 2) ((fun i' : Fin n => fun j : C => A i' j.val) '' (I : Set (Fin n)))),
        (@Finset.filter _ _ inst Finset.univ).card = bad.card := by
    intro inst
    congr 1; ext A; simp [bad, RI]
  rw [hbad_goal, hbad_eq]
  calc badPairs.card * 2 ^ ((s - r) ^ 2)
      ≤ (2 ^ Free.card * (2 ^ r) ^ (s - r)) * 2 ^ ((s - r) ^ 2) :=
        Nat.mul_le_mul_right _ hPairsCard
    _ = 2 ^ (Free.card + (r * (s - r) + (s - r) ^ 2)) := by
        rw [← Nat.pow_mul, mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    _ = 2 ^ (n * n) := by
        congr 1
        have hsq : r * (s - r) + (s - r) ^ 2 = (s - r) * s := by
          have : (s - r) ^ 2 = (s - r) * (s - r) := Nat.pow_two _
          rw [this, mul_comm r (s - r), ← Nat.mul_add, Nat.add_sub_of_le hrs]
        rw [hsq, ← hDepCard, hFreeCard]

/-- **General 0-BB Random-Matrix Submatrix-Rank Existence (`[dCM20-E6]`):**
if `r ≤ s ≤ n` and `choose(n, s)² · choose(s, r) < 2 ^ ((s - r)²)`, then there exists an
`n × n` matrix `A` over `ZMod 2` whose every `s × s` submatrix has rank `≥ r + 1`. -/
theorem exists_matrix_submatrix_rank_of_choose_lt {n s r : Nat} (hrs : r ≤ s) (_hsn : s ≤ n)
    (hchoose : Nat.choose n s * Nat.choose n s * Nat.choose s r < 2 ^ ((s - r) ^ 2)) :
    ∃ A : Matrix (Fin n) (Fin n) (ZMod 2), HasSubmatrixRank A s (r + 1) := by
  classical
  let triples : Finset (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :=
    ((Finset.univ.powersetCard s) ×ˢ (Finset.univ.powersetCard s)).biUnion fun RC =>
      (RC.1.powersetCard r).map
        ⟨fun I => (RC.1, RC.2, I), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  let badAt (t : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) :
      Finset (Matrix (Fin n) (Fin n) (ZMod 2)) :=
    Finset.univ.filter fun A =>
      ∀ i ∈ t.1 \ t.2.2,
        (fun j : t.2.1 => A i j.val) ∈
          Submodule.span (ZMod 2)
            ((fun i' : Fin n => fun j : t.2.1 => A i' j.val) '' (t.2.2 : Set (Fin n)))
  let badAll : Finset (Matrix (Fin n) (Fin n) (ZMod 2)) := triples.biUnion badAt
  have hTriplesCard : triples.card ≤ Nat.choose n s * Nat.choose n s * Nat.choose s r := by
    calc triples.card
        ≤ ∑ RC ∈ (Finset.univ.powersetCard s) ×ˢ (Finset.univ.powersetCard s),
            ((RC.1.powersetCard r).map _).card := Finset.card_biUnion_le
      _ = ∑ RC ∈ (Finset.univ.powersetCard s) ×ˢ (Finset.univ.powersetCard s),
            Nat.choose s r := by
          refine Finset.sum_congr rfl fun RC hRC => ?_
          rw [Finset.card_map, Finset.card_powersetCard,
            (Finset.mem_powersetCard.1 (Finset.mem_product.1 hRC).1).2]
      _ = Nat.choose n s * Nat.choose n s * Nat.choose s r := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hEachBad : ∀ t ∈ triples, (badAt t).card * 2 ^ ((s - r) ^ 2) ≤ 2 ^ (n * n) := by
    intro t ht
    rcases Finset.mem_biUnion.1 ht with ⟨RC, hRC, hIt⟩
    rcases Finset.mem_map.1 hIt with ⟨I, hI, rfl⟩
    rcases Finset.mem_product.1 hRC with ⟨hR, hC⟩
    exact card_bad_matrices_for_triple RC.1 RC.2 I
      (Finset.mem_powersetCard.1 hR).2 (Finset.mem_powersetCard.1 hC).2
      (Finset.mem_powersetCard.1 hI).1 (Finset.mem_powersetCard.1 hI).2
  have hBadAll : badAll.card * 2 ^ ((s - r) ^ 2) < 2 ^ (n * n) * 2 ^ ((s - r) ^ 2) := by
    calc badAll.card * 2 ^ ((s - r) ^ 2)
        ≤ (∑ t ∈ triples, (badAt t).card) * 2 ^ ((s - r) ^ 2) :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ t ∈ triples, (badAt t).card * 2 ^ ((s - r) ^ 2) := Finset.sum_mul ..
      _ ≤ ∑ _t ∈ triples, 2 ^ (n * n) := Finset.sum_le_sum hEachBad
      _ = triples.card * 2 ^ (n * n) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Nat.choose n s * Nat.choose n s * Nat.choose s r) * 2 ^ (n * n) :=
          Nat.mul_le_mul_right _ hTriplesCard
      _ < 2 ^ ((s - r) ^ 2) * 2 ^ (n * n) :=
          Nat.mul_lt_mul_of_pos_right hchoose (Nat.pow_pos (by omega))
      _ = 2 ^ (n * n) * 2 ^ ((s - r) ^ 2) := Nat.mul_comm _ _
  have hBadLt : badAll.card < (Finset.univ : Finset (Matrix (Fin n) (Fin n) (ZMod 2))).card := by
    have hlt := Nat.lt_of_mul_lt_mul_right hBadAll
    have huniv : (Finset.univ : Finset (Matrix (Fin n) (Fin n) (ZMod 2))).card = 2 ^ (n * n) := by
      rw [Finset.card_univ]
      change Fintype.card (Fin n → Fin n → ZMod 2) = 2 ^ (n * n)
      simp [Fintype.card_pi, ZMod.card, ← Nat.pow_mul]
    rwa [huniv]
  have hne : (Finset.univ \ badAll).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    omega
  rcases hne with ⟨A, hA⟩
  have hAnotBad : A ∉ badAll := (Finset.mem_sdiff.1 hA).2
  refine ⟨A, fun R C hR hC => ?_⟩
  by_contra hlt
  have hle : (A.submatrix (fun i : R => i.val) (fun j : C => j.val)).rank ≤ r := by omega
  rcases exists_spanning_rows_of_rank_le hR hrs A hle with ⟨I, hIR, hIcard, hspan⟩
  apply hAnotBad
  refine Finset.mem_biUnion.2 ⟨(R, C, I), ?_, ?_⟩
  · refine Finset.mem_biUnion.2 ⟨(R, C),
      Finset.mem_product.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hR⟩,
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hC⟩⟩,
      Finset.mem_map.2 ⟨I, Finset.mem_powersetCard.2 ⟨hIR, hIcard⟩, rfl⟩⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hspan⟩

/-- **`[dCM20-E6]` One-Line Crude Bound (`n ≥ 85`):**
for all `n ≥ 85`, with `s = ⌈n/3⌉ = (n + 2) / 3` and `r = s / 2`, we have `2n + s < (s - r)²`,
hence `choose(n, s)² · choose(s, r) < 2 ^ ((s - r)²)`. -/
theorem dcm20_e6_crude_bound_ge85 (n : Nat) (hn : 85 ≤ n) :
    let s := (n + 2) / 3
    let r := s / 2
    2 * n + s < (s - r) ^ 2 ∧
    Nat.choose n s * Nat.choose n s * Nat.choose s r < 2 ^ ((s - r) ^ 2) := by
  dsimp only
  set s := (n + 2) / 3
  set r := s / 2
  have hs_ge : 29 ≤ s := by omega
  have hn_le : n ≤ 3 * s := by omega
  have hsr : 2 * (s - r) ≥ s := by omega
  have hsr_ge : 15 ≤ s - r := by omega
  have hcrude : 2 * n + s < (s - r) ^ 2 := by
    have h1 : 2 * n + s ≤ 7 * s := by omega
    have h2 : 7 * s ≤ 14 * (s - r) := by omega
    have h3 : 14 * (s - r) < (s - r) ^ 2 := by nlinarith
    omega
  refine ⟨hcrude, ?_⟩
  have hcn : Nat.choose n s ≤ 2 ^ n := by
    calc Nat.choose n s ≤ ∑ k ∈ Finset.range (n + 1), Nat.choose n k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      _ = 2 ^ n := Nat.sum_range_choose n
  have hcs : Nat.choose s r ≤ 2 ^ s := by
    calc Nat.choose s r ≤ ∑ k ∈ Finset.range (s + 1), Nat.choose s k :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      _ = 2 ^ s := Nat.sum_range_choose s
  have hmul : Nat.choose n s * Nat.choose n s * Nat.choose s r ≤ 2 ^ (2 * n + s) := by
    calc Nat.choose n s * Nat.choose n s * Nat.choose s r
        ≤ 2 ^ n * 2 ^ n * 2 ^ s := Nat.mul_le_mul (Nat.mul_le_mul hcn hcn) hcs
      _ = 2 ^ (2 * n + s) := by rw [← Nat.pow_add, ← Nat.pow_add]; ring_nf
  exact lt_of_le_of_lt hmul (Nat.pow_lt_pow_right (by omega) hcrude)

/-- **`[dCM20-E6]` Sharp Exact Binomial Bound (`n ≥ 73`) & `n = 72` Threshold Witness:**
`choose(n, ⌈n/3⌉)² · choose(⌈n/3⌉, ⌊⌈n/3⌉/2⌋) < 2 ^ ((⌈n/3⌉ - ⌊⌈n/3⌉/2⌋)²)` holds for EVERY
`n ≥ 73` (and fails at `n = 72`, confirming `73` is sharp). -/
theorem dcm20_e6_exact_bound_ge73 (n : Nat) (hn : 73 ≤ n) :
    let s := (n + 2) / 3
    let r := s / 2
    Nat.choose n s * Nat.choose n s * Nat.choose s r < 2 ^ ((s - r) ^ 2) := by
  dsimp only
  by_cases h85 : 85 ≤ n
  · exact (dcm20_e6_crude_bound_ge85 n h85).2
  · have hcheck : ∀ m : Fin 12,
        let k := m.val + 73
        let s := (k + 2) / 3
        let r := s / 2
        Nat.choose k s * Nat.choose k s * Nat.choose s r < 2 ^ ((s - r) ^ 2) := by decide
    have hidx := hcheck ⟨n - 73, by omega⟩
    have hkeq : n - 73 + 73 = n := by omega
    simpa only [hkeq] using hidx

/-- **`[dCM20-E6]` Zero-Black-Box Submatrix-Rank Existence (`n ≥ 85`, Crude Bound):**
for every `n ≥ 85`, there exists `A ∈ 𝔽₂^{n × n}` whose every `⌈n/3⌉ × ⌈n/3⌉` submatrix has rank
`≥ ⌊⌈n/3⌉ / 2⌋ + 1`. -/
theorem exists_submatrix_rank_matrix_ge85 (n : Nat) (hn : 85 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) (ZMod 2),
      HasSubmatrixRank A ((n + 2) / 3) (((n + 2) / 3) / 2 + 1) :=
  exists_matrix_submatrix_rank_of_choose_lt (by omega) (by omega)
    (dcm20_e6_crude_bound_ge85 n hn).2

/-- **`[dCM20-E6]` Zero-Black-Box Submatrix-Rank Existence (`n ≥ 73`, Sharp Threshold):**
for every `n ≥ 73`, there exists `A ∈ 𝔽₂^{n × n}` whose every `⌈n/3⌉ × ⌈n/3⌉` submatrix has rank
`≥ ⌊⌈n/3⌉ / 2⌋ + 1` (completely eliminating the external Ajtai 2005 black box). -/
theorem exists_submatrix_rank_matrix_ge73 (n : Nat) (hn : 73 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) (ZMod 2),
      HasSubmatrixRank A ((n + 2) / 3) (((n + 2) / 3) / 2 + 1) :=
  exists_matrix_submatrix_rank_of_choose_lt (by omega) (by omega)
    (dcm20_e6_exact_bound_ge73 n hn)

/-! ## Section 3: Bilinear Forms, `Claim 5`, & Lindsey's Lemma (`Lemma 7`) -/

/-- Left half `x : Fin n → Bool` of a `2n`-variable assignment `z : Fin (2 * n) → Bool`. -/
def splitLeft {n : Nat} (z : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun i => z ⟨i.val, by omega⟩

/-- Right half `y : Fin n → Bool` of a `2n`-variable assignment `z : Fin (2 * n) → Bool`. -/
def splitRight {n : Nat} (z : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun j => z ⟨n + j.val, by omega⟩

/-- Joins `x, y : Fin n → Bool` into a `2n`-variable assignment `Fin (2 * n) → Bool`. -/
def joinAssign {n : Nat} (x y : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun k => if h : k.val < n then x ⟨k.val, h⟩ else y ⟨k.val - n, by omega⟩

/-- Bijection `(Fin (2 * n) → Bool) ≃ ((Fin n → Bool) × (Fin n → Bool))`. -/
def splitJoinEquiv (n : Nat) : (Fin (2 * n) → Bool) ≃ ((Fin n → Bool) × (Fin n → Bool)) where
  toFun := fun z => (splitLeft z, splitRight z)
  invFun := fun xy => joinAssign xy.1 xy.2
  left_inv := fun z => by
    ext k; simp only [joinAssign, splitLeft, splitRight]
    split_ifs with h
    · rfl
    · congr 1; exact Fin.ext (Nat.add_sub_cancel' (not_lt.mp h))
  right_inv := fun ⟨x, y⟩ => by
    ext i
    · simp [splitLeft, joinAssign, i.isLt]
    · simp only [splitRight, joinAssign]
      have hnot : ¬(n + i.val < n) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (Nat.add_sub_cancel_left n i.val)

/-- Bilinear form on a pair of Boolean vectors `(x, y) ↦ xᵀ A y` over `ZMod 2`. -/
def bilinearPair {s : Nat} (A : Matrix (Fin s) (Fin s) (ZMod 2))
    (x y : Fin s → Bool) : Bool :=
  z2b (dotProduct (fun i => b2z (x i)) (A.mulVec (fun j => b2z (y j))))

/-- Bilinear form as a `2n`-variable Boolean function `f_A(z) = (splitLeft z)ᵀ A (splitRight z)`. -/
def bilinearFn {n : Nat} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (z : Fin (2 * n) → Bool) : Bool :=
  bilinearPair A (splitLeft z) (splitRight z)

/-- Exact model count of `bilinearFn A`: `2 · |f_A⁻¹(1)| = 2ⁿ · (2ⁿ - 2^{n - rk(A)})`. -/
theorem bilinearFn_modelCount {n : Nat} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    2 * modelCount (bilinearFn A) = 2 ^ n * (2 ^ n - 2 ^ (n - A.rank)) := by
  classical
  let e := (splitJoinEquiv n).trans (Equiv.prodCongr (vecBoolZMod2Equiv (Fin n))
    (vecBoolZMod2Equiv (Fin n)))
  have hbij : modelCount (bilinearFn A) =
      (Finset.univ.filter fun xy : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
        dotProduct xy.1 (A.mulVec xy.2) = 1).card := by
    unfold modelCount modelSet
    refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bilinearFn, bilinearPair, z2b,
        decide_eq_true_eq] at hz ⊢
      exact hz
    · intro z₁ _ z₂ _ h; exact e.injective h
    · intro xy hxy
      refine ⟨e.symm xy, ?_, e.apply_symm_apply xy⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      have h1 : e (e.symm xy) = xy := e.apply_symm_apply xy
      have hL : (fun i => b2z (splitLeft (e.symm xy) i)) = xy.1 := congrArg Prod.fst h1
      have hR : (fun j => b2z (splitRight (e.symm xy) j)) = xy.2 := congrArg Prod.snd h1
      simp only [bilinearFn, bilinearPair, z2b, decide_eq_true_eq, hL, hR]
      exact hxy
  rw [hbij]
  have hsum :
      (Finset.univ.filter fun xy : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
        dotProduct xy.1 (A.mulVec xy.2) = 1).card =
      ∑ y : Fin n → ZMod 2,
        (Finset.univ.filter fun x : Fin n → ZMod 2 => dotProduct x (A.mulVec y) = 1).card := by
    have hrew : (Finset.univ.filter fun xy : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
          dotProduct xy.1 (A.mulVec xy.2) = 1) =
        (Finset.univ : Finset (Fin n → ZMod 2)).biUnion fun y =>
          (Finset.univ.filter fun x : Fin n → ZMod 2 => dotProduct x (A.mulVec y) = 1).map
            ⟨fun x => (x, y), fun _ _ h => (Prod.mk.inj h).1⟩ := by
      ext ⟨x, y⟩
      constructor
      · intro h
        exact Finset.mem_biUnion.2 ⟨y, Finset.mem_univ _,
          Finset.mem_map.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩, rfl⟩⟩
      · intro h
        rcases Finset.mem_biUnion.1 h with ⟨y', _, h2⟩
        rcases Finset.mem_map.1 h2 with ⟨x', hx', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx').2⟩
    rw [hrew, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun y _ => Finset.card_map _
    · intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with ⟨x₁, _, rfl⟩
      rcases hp2 with ⟨x₂, _, hEq⟩
      exact hne (Prod.mk.inj hEq).2.symm
  rw [hsum, Finset.mul_sum]
  have hterm : ∀ y : Fin n → ZMod 2,
      2 * (Finset.univ.filter fun x : Fin n → ZMod 2 => dotProduct x (A.mulVec y) = 1).card =
        if A.mulVec y = 0 then 0 else 2 ^ n := by
    intro y
    by_cases hy : A.mulVec y = 0
    · simp only [hy, ↓reduceIte, dotProduct_zero]
      have hne : (0 : ZMod 2) ≠ 1 := by decide
      simp [hne]
    · simp only [hy, ↓reduceIte]
      exact two_mul_card_dotProduct_eq_one hy
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  have hnz : (Finset.univ.filter fun y : Fin n → ZMod 2 => ¬A.mulVec y = 0).card =
      2 ^ n - 2 ^ (n - A.rank) := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → ZMod 2)))
      (p := fun y : Fin n → ZMod 2 => A.mulVec y = 0)
    have huniv : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
      simp [Fintype.card_pi, ZMod.card]
    rw [card_ker_mulVec A, huniv] at hcomp
    omega
  rw [hnz, Nat.mul_comm]

/-- **`Claim 5` (`dCM20` — Bilinear Form Model Count Lower Bound):**
if `rk ≤ A.rank`, then `|f_A⁻¹(1)| / 2^{2n} ≥ (1 - 2^{-rk}) / 2`. -/
theorem claim5_bilinear_modelCount_lb {n rk : Nat} {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hrk : rk ≤ A.rank) :
    (1 - (2 : ℚ)⁻¹ ^ rk) / 2 ≤ (modelCount (bilinearFn A) : ℚ) / (2 ^ (2 * n) : ℚ) := by
  have hrkLeN : A.rank ≤ n := by
    have := Matrix.rank_le_width A
    simpa using this
  have hcnt := bilinearFn_modelCount A
  have hle_pow : 2 ^ (n - A.rank) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  have hq : (2 : ℚ) * (modelCount (bilinearFn A) : ℚ) =
      (2 ^ n : ℚ) * ((2 ^ n : ℚ) - (2 ^ (n - A.rank) : ℚ)) := by
    have h1 : ((2 * modelCount (bilinearFn A) : Nat) : ℚ) =
        ((2 ^ n * (2 ^ n - 2 ^ (n - A.rank)) : Nat) : ℚ) := congrArg Nat.cast hcnt
    push_cast [Nat.cast_sub hle_pow] at h1
    exact h1
  have h2pos : (0 : ℚ) < (2 ^ (2 * n) : ℚ) := pow_pos (by norm_num) (2 * n)
  have h2n_eq : (2 ^ (2 * n) : ℚ) = (2 ^ n : ℚ) * (2 ^ n : ℚ) := by
    rw [two_mul, pow_add]
  have hrank_pow : (2 ^ (n - A.rank) : ℚ) / (2 ^ n : ℚ) = (2 : ℚ)⁻¹ ^ A.rank := by
    have hsplit : (2 ^ n : ℚ) = (2 ^ (n - A.rank) : ℚ) * (2 ^ A.rank : ℚ) := by
      rw [← pow_add, Nat.sub_add_cancel hrkLeN]
    have hne : (2 ^ (n - A.rank) : ℚ) ≠ 0 := ne_of_gt (pow_pos (by norm_num) _)
    rw [hsplit, div_mul_eq_div_div, div_self hne, one_div, inv_pow]
  have hmono : (2 : ℚ)⁻¹ ^ A.rank ≤ (2 : ℚ)⁻¹ ^ rk :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hrk
  have hexact : (modelCount (bilinearFn A) : ℚ) / (2 ^ (2 * n) : ℚ) =
      (1 - (2 : ℚ)⁻¹ ^ A.rank) / 2 := by
    have h2npos : (2 ^ n : ℚ) ≠ 0 := ne_of_gt (pow_pos (by norm_num) n)
    rw [h2n_eq, ← hrank_pow]
    field_simp [h2npos]
    linarith
  rw [hexact]
  linarith

/-- Unnormalized signed discrepancy of a pair function `f` on an aligned rectangle `ρ₁(x) ∧ ρ₂(y)`. -/
def alignedDiscInt {s : Nat} (f : (Fin s → Bool) → (Fin s → Bool) → Bool)
    (rho1 rho2 : (Fin s → Bool) → Bool) : Int :=
  ∑ x : Fin s → Bool, ∑ y : Fin s → Bool,
    (if rho1 x && rho2 y then (if f x y then (1 : Int) else -1) else 0)

/-- **`Lemma 7` (`dCM20` / Lindsey's Lemma — Pure-`Int` Square-Root-Free Form):**
for any `A : Matrix (Fin s) (Fin s) (ZMod 2)` and any aligned rectangle `ρ₁(x) ∧ ρ₂(y)`,
`(alignedDiscInt (bilinearPair A) ρ₁ ρ₂)² · 2^{rk(A)} ≤ 2^{4s}`. -/
theorem lemma7_bilinear_aligned_disc_int {s : Nat} (A : Matrix (Fin s) (Fin s) (ZMod 2))
    (rho1 rho2 : (Fin s → Bool) → Bool) :
    (alignedDiscInt (bilinearPair A) rho1 rho2) ^ 2 * (2 ^ A.rank : Int) ≤ (2 ^ (4 * s) : Int) := by
  classical
  let g : (Fin s → ZMod 2) → (Fin s → ZMod 2) → Int :=
    fun x y => if dotProduct x (A.mulVec y) = 1 then 1 else -1
  let p1 : (Fin s → ZMod 2) → Int := fun x => if rho1 (fun i => z2b (x i)) then 1 else 0
  let p2 : (Fin s → ZMod 2) → Int := fun y => if rho2 (fun j => z2b (y j)) then 1 else 0
  have hD : alignedDiscInt (bilinearPair A) rho1 rho2 =
      ∑ x : Fin s → ZMod 2, p1 x * (∑ y : Fin s → ZMod 2, g x y * p2 y) := by
    unfold alignedDiscInt
    rw [← Equiv.sum_comp (vecBoolZMod2Equiv (Fin s)).symm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (vecBoolZMod2Equiv (Fin s)).symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hx : (fun i => b2z ((vecBoolZMod2Equiv (Fin s)).symm x i)) = x := by
      ext i; exact b2z_z2b (x i)
    have hy : (fun j => b2z ((vecBoolZMod2Equiv (Fin s)).symm y j)) = y := by
      ext j; exact b2z_z2b (y j)
    simp only [bilinearPair, hx, hy, p1, p2, g]
    change (if rho1 (fun i => z2b (x i)) && rho2 (fun j => z2b (y j)) then
        (if z2b (dotProduct x (A.mulVec y)) then (1 : Int) else -1) else 0) = _
    cases h1 : rho1 (fun i => z2b (x i)) <;>
      cases h2 : rho2 (fun j => z2b (y j)) <;>
      simp [z2b]
  have hCS := int_cauchy_schwarz Finset.univ p1 (fun x => ∑ y : Fin s → ZMod 2, g x y * p2 y)
  rw [← hD] at hCS
  have hp1_le : (∑ x : Fin s → ZMod 2, (p1 x) ^ 2) ≤ (2 ^ s : Int) := by
    have h1 : ∀ x, (p1 x) ^ 2 ≤ (1 : Int) := fun x => by
      dsimp only [p1]; split_ifs <;> norm_num
    calc (∑ x : Fin s → ZMod 2, (p1 x) ^ 2)
        ≤ ∑ _x : Fin s → ZMod 2, (1 : Int) := Finset.sum_le_sum fun x _ => h1 x
      _ = (2 ^ s : Int) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul, mul_one]
          simp [ZMod.card]
  have hinner_eq :
      (∑ x : Fin s → ZMod 2, (∑ y : Fin s → ZMod 2, g x y * p2 y) ^ 2) =
      ∑ y : Fin s → ZMod 2, ∑ y' : Fin s → ZMod 2,
        p2 y * p2 y' * (∑ x : Fin s → ZMod 2, g x y * g x y') := by
    have hsq : ∀ x, (∑ y : Fin s → ZMod 2, g x y * p2 y) ^ 2 =
        ∑ y : Fin s → ZMod 2, ∑ y' : Fin s → ZMod 2, (p2 y * p2 y') * (g x y * g x y') := by
      intro x
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.mul_sum]
  have hchar : ∀ y y' : Fin s → ZMod 2,
      (∑ x : Fin s → ZMod 2, g x y * g x y') =
        if A.mulVec (y - y') = 0 then (2 ^ s : Int) else 0 := by
    intro y y'
    have hprod : ∀ x, g x y * g x y' =
        if dotProduct x (A.mulVec (y - y')) = 1 then (-1 : Int) else 1 := by
      intro x
      have hlin : dotProduct x (A.mulVec (y - y')) =
          dotProduct x (A.mulVec y) - dotProduct x (A.mulVec y') := by
        rw [Matrix.mulVec_sub, dotProduct_sub]
      rw [hlin]
      dsimp only [g]
      rcases zmod2_eq_zero_or_one (dotProduct x (A.mulVec y)) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (dotProduct x (A.mulVec y')) with hb | hb <;>
        rw [ha, hb] <;> decide
    simp_rw [hprod]
    by_cases h0 : A.mulVec (y - y') = 0
    · simp only [h0, ↓reduceIte, dotProduct_zero]
      have hne : (0 : ZMod 2) ≠ 1 := by decide
      simp only [hne, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul,
        mul_one, ZMod.card, Finset.prod_const, Fintype.card_fin]
      norm_cast
    · simp only [h0, ↓reduceIte]
      have hneg := sum_char_dotProduct_eq_zero h0
      have hsw : (∑ x : Fin s → ZMod 2, if dotProduct x (A.mulVec (y - y')) = 1 then (-1 : Int) else 1) =
          -(∑ x : Fin s → ZMod 2, if dotProduct x (A.mulVec (y - y')) = 1 then (1 : Int) else -1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> norm_num
      rw [hsw, hneg]; norm_num
  have hinner_le :
      (∑ x : Fin s → ZMod 2, (∑ y : Fin s → ZMod 2, g x y * p2 y) ^ 2) ≤
        (2 ^ s : Int) * ((2 ^ s : Int) * (2 ^ (s - A.rank) : Int)) := by
    rw [hinner_eq]
    have hstep1 :
        (∑ y : Fin s → ZMod 2, ∑ y' : Fin s → ZMod 2,
          p2 y * p2 y' * (∑ x : Fin s → ZMod 2, g x y * g x y')) ≤
        ∑ y : Fin s → ZMod 2, ∑ y' : Fin s → ZMod 2,
          if A.mulVec (y - y') = 0 then (2 ^ s : Int) else 0 := by
      refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => ?_
      rw [hchar y y']
      have hp_le : p2 y * p2 y' ≤ 1 := by dsimp only [p2]; split_ifs <;> norm_num
      by_cases h0 : A.mulVec (y - y') = 0
      · simp only [h0, ↓reduceIte]
        nlinarith [pow_nonneg (by norm_num : (0 : Int) ≤ 2) s]
      · simp [h0]
    have hcount :
        (∑ y : Fin s → ZMod 2, ∑ y' : Fin s → ZMod 2,
          if A.mulVec (y - y') = 0 then (2 ^ s : Int) else 0) =
        (2 ^ s : Int) * ((2 ^ s : Int) * (2 ^ (s - A.rank) : Int)) := by
      have hrow : ∀ y : Fin s → ZMod 2,
          (∑ y' : Fin s → ZMod 2, if A.mulVec (y - y') = 0 then (2 ^ s : Int) else 0) =
            (2 ^ (s - A.rank) : Int) * (2 ^ s : Int) := by
        intro y
        let shift : (Fin s → ZMod 2) ≃ (Fin s → ZMod 2) := Equiv.subLeft y
        have hrew : (∑ y' : Fin s → ZMod 2, if A.mulVec (y - y') = 0 then (2 ^ s : Int) else 0) =
            ∑ d : Fin s → ZMod 2, if A.mulVec d = 0 then (2 ^ s : Int) else 0 := by
          exact Equiv.sum_comp shift (fun d => if A.mulVec d = 0 then (2 ^ s : Int) else 0)
        rw [hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          card_ker_mulVec A]
        norm_cast
      simp_rw [hrow]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
      simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      ring
    exact hstep1.trans_eq hcount
  have hinner_nonneg :
      (0 : Int) ≤ ∑ x : Fin s → ZMod 2, (∑ y : Fin s → ZMod 2, g x y * p2 y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hDsq : (alignedDiscInt (bilinearPair A) rho1 rho2) ^ 2 ≤
      (2 ^ s : Int) * ((2 ^ s : Int) * ((2 ^ s : Int) * (2 ^ (s - A.rank) : Int))) := by
    calc (alignedDiscInt (bilinearPair A) rho1 rho2) ^ 2
        ≤ (∑ x : Fin s → ZMod 2, (p1 x) ^ 2) *
            (∑ x : Fin s → ZMod 2, (∑ y : Fin s → ZMod 2, g x y * p2 y) ^ 2) := hCS
      _ ≤ (2 ^ s : Int) * (∑ x : Fin s → ZMod 2, (∑ y : Fin s → ZMod 2, g x y * p2 y) ^ 2) :=
          mul_le_mul_of_nonneg_right hp1_le hinner_nonneg
      _ ≤ (2 ^ s : Int) * ((2 ^ s : Int) * ((2 ^ s : Int) * (2 ^ (s - A.rank) : Int))) :=
          mul_le_mul_of_nonneg_left hinner_le (pow_nonneg (by norm_num) s)
  have hrkLe : A.rank ≤ s := by simpa using Matrix.rank_le_width A
  calc (alignedDiscInt (bilinearPair A) rho1 rho2) ^ 2 * (2 ^ A.rank : Int)
      ≤ ((2 ^ s : Int) * ((2 ^ s : Int) * ((2 ^ s : Int) * (2 ^ (s - A.rank) : Int)))) *
          (2 ^ A.rank : Int) :=
        mul_le_mul_of_nonneg_right hDsq (pow_nonneg (by norm_num) _)
    _ = (2 ^ (s + s + s + (s - A.rank + A.rank)) : Int) := by
        simp only [pow_add]; ring
    _ = (2 ^ (4 * s) : Int) := by
        congr 1; omega

/-- **`Lemma 7` (`dCM20` — Rational Squared Form):**
`(alignedDiscInt (bilinearPair A) ρ₁ ρ₂ / 2^{2s})² ≤ 2^{-rk(A)}`. -/
theorem lemma7_bilinear_aligned_disc_rat {s : Nat} (A : Matrix (Fin s) (Fin s) (ZMod 2))
    (rho1 rho2 : (Fin s → Bool) → Bool) :
    ((alignedDiscInt (bilinearPair A) rho1 rho2 : ℚ) / (2 ^ (2 * s) : ℚ)) ^ 2 ≤
      (2 : ℚ)⁻¹ ^ A.rank := by
  have hint : ((alignedDiscInt (bilinearPair A) rho1 rho2 : ℚ) ^ 2) * (2 ^ A.rank : ℚ) ≤
      (2 ^ (4 * s) : ℚ) := by
    exact_mod_cast lemma7_bilinear_aligned_disc_int A rho1 rho2
  have hpos1 : (0 : ℚ) < (2 ^ (4 * s) : ℚ) := pow_pos (by norm_num) _
  have hpos2 : (0 : ℚ) < (2 ^ A.rank : ℚ) := pow_pos (by norm_num) _
  rw [div_pow, ← pow_mul, show 2 * s * 2 = 4 * s by omega, inv_pow, inv_eq_one_div,
    div_le_div_iff₀ hpos1 hpos2]
  linarith

/-! ## Section 4: Repaired `Lemma 8` (`[dCM20-E1/E1b]`), `Lemmas 9–10`, & `Claim 6` (`[dCM20-E2]`) -/

/-- **`[dCM20-E1]` Refutation of Printed `δ = 2/3` Threshold in `Lemma 8`:**
for `n = 3`, a balanced `2n`-variable partition with `|X₁ ∩ X| = 2, |X₁ ∩ Y| = 2, |X₂ ∩ X| = 1,
|X₂ ∩ Y| = 1` satisfies `2n ≤ 3|X₁| ≤ 4n` (`6 ≤ 12 ≤ 12`), yet `max(min 2 1, min 1 2) = 1 < 2 =
(2/3) · 3`, refuting `δ = 2/3`. -/
theorem dcm20_e1_printed_delta_refutation :
    let n := 3
    let a := 2
    let b := 2
    2 * n ≤ 3 * (a + b) ∧ 3 * (a + b) ≤ 4 * n ∧
    max (min a (n - b)) (min (n - a) b) < 2 := by
  decide

/-- **`[dCM20-E1b]` Refutation of Unsharpened `⌈n/3⌉ ≤ |X₁| ≤ 2n - ⌈n/3⌉` Bound:**
at `n = 6` (`⌈n/3⌉ = 2`), `a = |X₁ ∩ X| = 5`, `b = |X₁ ∩ Y| = 5` satisfies `2 ≤ a + b ≤ 10`
(`10 ≤ 10`), yet `max(min 5 1, min 1 5) = 1 < 2 = ⌈n/3⌉`. The true `2n`-variable balance bound
`2n ≤ 3|X₁| ≤ 4n` (`4 ≤ |X₁| ≤ 8`) rules out `a + b = 10` and guarantees `≥ ⌈n/3⌉`. -/
theorem dcm20_e1b_scout1_bound_refutation :
    let n := 6
    let a := 5
    let b := 5
    (n + 2) / 3 ≤ a + b ∧ a + b ≤ 2 * n - (n + 2) / 3 ∧
    ¬(3 * (a + b) ≤ 4 * n) ∧
    max (min a (n - b)) (min (n - a) b) < (n + 2) / 3 := by
  decide

/-- Left coordinate embedding `Fin n ↪ Fin (2 * n)` (`i ↦ i`). -/
def leftEmb (n : Nat) : Fin n ↪ Fin (2 * n) where
  toFun := fun i => ⟨i.val, by omega⟩
  inj' := fun i j h => Fin.ext (by simpa using congrArg Fin.val h)

/-- Right coordinate embedding `Fin n ↪ Fin (2 * n)` (`j ↦ n + j`). -/
def rightEmb (n : Nat) : Fin n ↪ Fin (2 * n) where
  toFun := fun j => ⟨n + j.val, by omega⟩
  inj' := fun i j h => Fin.ext (by
    have := congrArg Fin.val h; dsimp only at this; omega)

/-- Coordinate value of `leftEmb n i`. -/
@[simp] theorem leftEmb_val (n : Nat) (i : Fin n) : (leftEmb n i).val = i.val := rfl

/-- Coordinate value of `rightEmb n j`. -/
@[simp] theorem rightEmb_val (n : Nat) (j : Fin n) : (rightEmb n j).val = n + j.val := rfl

/-- `leftEmb n i` and `rightEmb n j` are always distinct. -/
theorem leftEmb_ne_rightEmb (n : Nat) (i j : Fin n) : leftEmb n i ≠ rightEmb n j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [leftEmb_val, rightEmb_val] at hv
  have := i.isLt
  omega

/-- Patching a base assignment `a : Fin (2 * n) → Bool` at selected left coordinates `ιC` with `x`
and selected right coordinates `ιR` with `y`. -/
noncomputable def patchCR {n s : Nat} (ιC ιR : Fin s ↪ Fin n)
    (a : Fin (2 * n) → Bool) (x y : Fin s → Bool) : Fin (2 * n) → Bool :=
  fun k =>
    if h1 : ∃ i : Fin s, leftEmb n (ιC i) = k then x (Classical.choose h1)
    else if h2 : ∃ j : Fin s, rightEmb n (ιR j) = k then y (Classical.choose h2)
    else a k

/-- `patchCR` reads `x i` at `leftEmb n (ιC i)`. -/
theorem patchCR_left {n s : Nat} (ιC ιR : Fin s ↪ Fin n) (a : Fin (2 * n) → Bool)
    (x y : Fin s → Bool) (i : Fin s) :
    patchCR ιC ιR a x y (leftEmb n (ιC i)) = x i := by
  unfold patchCR
  have h1 : ∃ i' : Fin s, leftEmb n (ιC i') = leftEmb n (ιC i) := ⟨i, rfl⟩
  simp only [h1, ↓reduceDIte]
  exact congrArg x (ιC.injective ((leftEmb n).injective (Classical.choose_spec h1)))

/-- `patchCR` reads `y j` at `rightEmb n (ιR j)`. -/
theorem patchCR_right {n s : Nat} (ιC ιR : Fin s ↪ Fin n) (a : Fin (2 * n) → Bool)
    (x y : Fin s → Bool) (j : Fin s) :
    patchCR ιC ιR a x y (rightEmb n (ιR j)) = y j := by
  unfold patchCR
  have hnot1 : ¬∃ i' : Fin s, leftEmb n (ιC i') = rightEmb n (ιR j) := by
    rintro ⟨i', hi'⟩
    exact leftEmb_ne_rightEmb n (ιC i') (ιR j) hi'
  have h2 : ∃ j' : Fin s, rightEmb n (ιR j') = rightEmb n (ιR j) := ⟨j, rfl⟩
  simp only [hnot1, ↓reduceDIte, h2]
  exact congrArg y (ιR.injective ((rightEmb n).injective (Classical.choose_spec h2)))

/-- `patchCR` reads `a k` outside `image (leftEmb ∘ ιC) ∪ image (rightEmb ∘ ιR)`. -/
theorem patchCR_outside {n s : Nat} (ιC ιR : Fin s ↪ Fin n) (a : Fin (2 * n) → Bool)
    (x y : Fin s → Bool) {k : Fin (2 * n)}
    (hk1 : ∀ i : Fin s, leftEmb n (ιC i) ≠ k)
    (hk2 : ∀ j : Fin s, rightEmb n (ιR j) ≠ k) :
    patchCR ιC ιR a x y k = a k := by
  unfold patchCR
  have h1 : ¬∃ i : Fin s, leftEmb n (ιC i) = k := fun ⟨i, hi⟩ => hk1 i hi
  have h2 : ¬∃ j : Fin s, rightEmb n (ιR j) = k := fun ⟨j, hj⟩ => hk2 j hj
  simp [h1, h2]

/-- **`Lemma 8` (`dCM20`, Repaired `[dCM20-E1]` & `[dCM20-E1b]`):**
for every `n ≥ 1` and every balanced rectangle `r : CombRect (2 * n)` (`2n ≤ 3|X₁| ≤ 4n`), with
`s = ⌈n/3⌉ = (n + 2) / 3`, there exist injections `ιC, ιR : Fin s ↪ Fin n` such that for every
conditioning assignment `a : Fin (2 * n) → Bool` on the complement `S = univ \ (C ∪ R)`, there
exist factors `ρ₁, ρ₂ : (Fin s → Bool) → Bool` with
`r.eval (patchCR ιC ιR a x y) = (ρ₁ x && ρ₂ y)` for all `x, y : Fin s → Bool`. -/
theorem lemma8_balanced_rect_conditioning {n : Nat} (r : CombRect (2 * n)) (hbal : r.IsBalanced) :
    let s := (n + 2) / 3
    ∃ (ιC ιR : Fin s ↪ Fin n),
      ∀ a : Fin (2 * n) → Bool,
        ∃ rho1 rho2 : (Fin s → Bool) → Bool,
          ∀ x y : Fin s → Bool, r.eval (patchCR ιC ιR a x y) = (rho1 x && rho2 y) := by
  dsimp only
  set s := (n + 2) / 3
  let X1L : Finset (Fin n) := Finset.univ.filter fun i => leftEmb n i ∈ r.X1
  let X1R : Finset (Fin n) := Finset.univ.filter fun j => rightEmb n j ∈ r.X1
  let X2L : Finset (Fin n) := Finset.univ.filter fun i => leftEmb n i ∈ r.X2
  let X2R : Finset (Fin n) := Finset.univ.filter fun j => rightEmb n j ∈ r.X2
  have hsumL : X1L.card + X2L.card = n := by
    rw [← Finset.card_union_of_disjoint]
    · have hun : X1L ∪ X2L = Finset.univ := by
        ext i; simp only [X1L, X2L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have hm : leftEmb n i ∈ r.X1 ∪ r.X2 := by rw [r.union_eq]; exact Finset.mem_univ _
        simpa using Finset.mem_union.1 hm
      rw [hun, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]; intro i h1 h2
      exact Finset.disjoint_left.1 r.disj (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have hsumR : X1R.card + X2R.card = n := by
    rw [← Finset.card_union_of_disjoint]
    · have hun : X1R ∪ X2R = Finset.univ := by
        ext j; simp only [X1R, X2R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have hm : rightEmb n j ∈ r.X1 ∪ r.X2 := by rw [r.union_eq]; exact Finset.mem_univ _
        simpa using Finset.mem_union.1 hm
      rw [hun, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.disjoint_left]; intro j h1 h2
      exact Finset.disjoint_left.1 r.disj (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have hX1card : r.X1.card = X1L.card + X1R.card := by
    have hdisj : Disjoint (X1L.map (leftEmb n)) (X1R.map (rightEmb n)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rcases Finset.mem_map.1 hk1 with ⟨i, _, rfl⟩
      rcases Finset.mem_map.1 hk2 with ⟨j, _, hj⟩
      exact leftEmb_ne_rightEmb n i j hj.symm
    have heq : r.X1 = X1L.map (leftEmb n) ∪ X1R.map (rightEmb n) := by
      ext k; simp only [Finset.mem_union, Finset.mem_map, X1L, X1R, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hk
        by_cases hlt : k.val < n
        · left
          refine ⟨⟨k.val, hlt⟩, ?_, Fin.ext rfl⟩
          have hkeq : leftEmb n ⟨k.val, hlt⟩ = k := Fin.ext rfl
          rwa [hkeq]
        · right
          have hklt : k.val < 2 * n := k.isLt
          have hkeq : rightEmb n ⟨k.val - n, by omega⟩ = k :=
            Fin.ext (by simp only [rightEmb_val]; omega)
          refine ⟨⟨k.val - n, by omega⟩, ?_, hkeq⟩
          rwa [hkeq]
      · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  rcases hbal with ⟨hb1, hb2⟩
  rw [hX1card] at hb1 hb2
  have hcase : (s ≤ X1L.card ∧ s ≤ X2R.card) ∨ (s ≤ X2L.card ∧ s ≤ X1R.card) := by
    omega
  have extractEmb : ∀ {T : Finset (Fin n)}, s ≤ T.card →
      ∃ ι : Fin s ↪ Fin n, ∀ i : Fin s, ι i ∈ T := by
    intro T hT
    rcases Finset.exists_subset_card_eq hT with ⟨U, hUT, hUcard⟩
    let e : Fin s ≃ U := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hUcard])).symm
    exact ⟨⟨fun i => (e i).val, fun i j h => e.injective (Subtype.ext h)⟩,
      fun i => hUT (e i).prop⟩
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases extractEmb h1 with ⟨ιC, hιC⟩
    rcases extractEmb h2 with ⟨ιR, hιR⟩
    refine ⟨ιC, ιR, fun a =>
      ⟨fun x => r.rho1 (patchCR ιC ιR a x (fun _ => false)),
       fun y => r.rho2 (patchCR ιC ιR a (fun _ => false) y), fun x y => ?_⟩⟩
    unfold CombRect.eval
    congr 1
    · apply r.dep1; intro v hv
      by_cases h1v : ∃ i : Fin s, leftEmb n (ιC i) = v
      · rcases h1v with ⟨i, rfl⟩; rw [patchCR_left, patchCR_left]
      · have h2v : ∀ j : Fin s, rightEmb n (ιR j) ≠ v := by
          intro j hj; subst hj
          exact Finset.disjoint_left.1 r.disj hv (Finset.mem_filter.1 (hιR j)).2
        rw [patchCR_outside ιC ιR a x y (fun i hi => h1v ⟨i, hi⟩) h2v,
          patchCR_outside ιC ιR a x (fun _ => false) (fun i hi => h1v ⟨i, hi⟩) h2v]
    · apply r.dep2; intro v hv
      have h1v : ∀ i : Fin s, leftEmb n (ιC i) ≠ v := by
        intro i hi; subst hi
        exact Finset.disjoint_left.1 r.disj (Finset.mem_filter.1 (hιC i)).2 hv
      by_cases h2v : ∃ j : Fin s, rightEmb n (ιR j) = v
      · rcases h2v with ⟨j, rfl⟩; rw [patchCR_right, patchCR_right]
      · rw [patchCR_outside ιC ιR a x y h1v (fun j hj => h2v ⟨j, hj⟩),
          patchCR_outside ιC ιR a (fun _ => false) y h1v (fun j hj => h2v ⟨j, hj⟩)]
  · rcases extractEmb h1 with ⟨ιC, hιC⟩
    rcases extractEmb h2 with ⟨ιR, hιR⟩
    refine ⟨ιC, ιR, fun a =>
      ⟨fun x => r.rho2 (patchCR ιC ιR a x (fun _ => false)),
       fun y => r.rho1 (patchCR ιC ιR a (fun _ => false) y), fun x y => ?_⟩⟩
    unfold CombRect.eval
    rw [Bool.and_comm]
    congr 1
    · apply r.dep2; intro v hv
      by_cases h1v : ∃ i : Fin s, leftEmb n (ιC i) = v
      · rcases h1v with ⟨i, rfl⟩; rw [patchCR_left, patchCR_left]
      · have h2v : ∀ j : Fin s, rightEmb n (ιR j) ≠ v := by
          intro j hj; subst hj
          exact Finset.disjoint_left.1 r.disj (Finset.mem_filter.1 (hιR j)).2 hv
        rw [patchCR_outside ιC ιR a x y (fun i hi => h1v ⟨i, hi⟩) h2v,
          patchCR_outside ιC ιR a x (fun _ => false) (fun i hi => h1v ⟨i, hi⟩) h2v]
    · apply r.dep1; intro v hv
      have h1v : ∀ i : Fin s, leftEmb n (ιC i) ≠ v := by
        intro i hi; subst hi
        exact Finset.disjoint_left.1 r.disj hv (Finset.mem_filter.1 (hιC i)).2
      by_cases h2v : ∃ j : Fin s, rightEmb n (ιR j) = v
      · rcases h2v with ⟨j, rfl⟩; rw [patchCR_right, patchCR_right]
      · rw [patchCR_outside ιC ιR a x y h1v (fun j hj => h2v ⟨j, hj⟩),
          patchCR_outside ιC ιR a (fun _ => false) y h1v (fun j hj => h2v ⟨j, hj⟩)]

/-- **`Lemma 9` (`dCM20` — Conditioning Discrepancy Averaging, Pure-`Int` Squared Form):**
given injections `ιC, ιR : Fin s ↪ Fin n` (`s ≤ n`) and `f : (Fin (2 * n) → Bool) → Bool`, if for
every base assignment `a` the conditioned rectangle `r_a` is aligned with factors `ρ₁_a, ρ₂_a`
satisfying `(alignedDiscInt f_a ρ₁_a ρ₂_a)² · 2^{rk} ≤ M · 2^{4s}`, then
`(signedDiscInt f r)² · 2^{rk} ≤ M · 2^{4n}`. -/
theorem lemma9_conditioning_disc_sq {n s rk : Nat} {M : Int} (_hM : 0 ≤ M)
    (ιC ιR : Fin s ↪ Fin n) (f : (Fin (2 * n) → Bool) → Bool) (r : CombRect (2 * n))
    (hcond : ∀ a : Fin (2 * n) → Bool,
      ∃ rho1 rho2 : (Fin s → Bool) → Bool,
        (∀ x y : Fin s → Bool, r.eval (patchCR ιC ιR a x y) = (rho1 x && rho2 y)) ∧
        (alignedDiscInt (fun x y => f (patchCR ιC ιR a x y)) rho1 rho2) ^ 2 * (2 ^ rk : Int) ≤
          M * (2 ^ (4 * s) : Int)) :
    (signedDiscInt f r) ^ 2 * (2 ^ rk : Int) ≤ M * (2 ^ (4 * n) : Int) := by
  classical
  let CR : Finset (Fin (2 * n)) :=
    Finset.univ.image (fun i : Fin s => leftEmb n (ιC i)) ∪
    Finset.univ.image (fun j : Fin s => rightEmb n (ιR j))
  let S : Finset (Fin (2 * n)) := Finset.univ \ CR
  have hCR_disj : Disjoint
      (Finset.univ.image fun i : Fin s => leftEmb n (ιC i))
      (Finset.univ.image fun j : Fin s => rightEmb n (ιR j)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rcases Finset.mem_image.1 hk1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.1 hk2 with ⟨j, _, hj⟩
    exact leftEmb_ne_rightEmb n (ιC i) (ιR j) hj.symm
  have hCR_card : CR.card = 2 * s := by
    rw [Finset.card_union_of_disjoint hCR_disj,
      Finset.card_image_of_injective _ (fun _ _ h => ιC.injective ((leftEmb n).injective h)),
      Finset.card_image_of_injective _ (fun _ _ h => ιR.injective ((rightEmb n).injective h)),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hS_add : S.card + 2 * s = 2 * n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ CR)
    rw [hCR_card, Finset.card_univ, Fintype.card_fin] at this
    exact this
  let extS : (S → Bool) → (Fin (2 * n) → Bool) :=
    fun a k => if h : k ∈ S then a ⟨k, h⟩ else false
  let decomp : (Fin (2 * n) → Bool) ≃ (S → Bool) × ((Fin s → Bool) × (Fin s → Bool)) :=
    { toFun := fun z =>
        (fun k => z k.val, (fun i => z (leftEmb n (ιC i)), fun j => z (rightEmb n (ιR j))))
      invFun := fun axy => patchCR ιC ιR (extS axy.1) axy.2.1 axy.2.2
      left_inv := fun z => by
        ext k; dsimp only
        by_cases h1 : ∃ i : Fin s, leftEmb n (ιC i) = k
        · rcases h1 with ⟨i, rfl⟩; rw [patchCR_left]
        · by_cases h2 : ∃ j : Fin s, rightEmb n (ιR j) = k
          · rcases h2 with ⟨j, rfl⟩; rw [patchCR_right]
          · rw [patchCR_outside ιC ιR _ _ _ (fun i hi => h1 ⟨i, hi⟩) (fun j hj => h2 ⟨j, hj⟩)]
            have hkS : k ∈ S := by
              refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hkCR => ?_⟩
              rcases Finset.mem_union.1 hkCR with hL | hR
              · rcases Finset.mem_image.1 hL with ⟨i, _, hi⟩; exact h1 ⟨i, hi⟩
              · rcases Finset.mem_image.1 hR with ⟨j, _, hj⟩; exact h2 ⟨j, hj⟩
            simp [extS, hkS]
      right_inv := fun ⟨a, x, y⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext ⟨k, hkS⟩; dsimp only
          have hkNotCR : k ∉ CR := (Finset.mem_sdiff.1 hkS).2
          have h1 : ∀ i : Fin s, leftEmb n (ιC i) ≠ k := fun i hi =>
            hkNotCR (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩))
          have h2 : ∀ j : Fin s, rightEmb n (ιR j) ≠ k := fun j hj =>
            hkNotCR (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩))
          rw [patchCR_outside ιC ιR _ _ _ h1 h2]
          simp [extS, hkS]
        · ext i; exact patchCR_left ιC ιR _ _ _ i
        · ext j; exact patchCR_right ιC ιR _ _ _ j }
  have hsd_sum : signedDiscInt f r =
      ∑ z : Fin (2 * n) → Bool, if r.eval z then (if f z then (1 : Int) else -1) else 0 := by
    unfold signedDiscInt tpCount fpCount
    have hterm : ∀ z : Fin (2 * n) → Bool,
        (if r.eval z then (if f z then (1 : Int) else -1) else 0) =
          (if r.eval z = true ∧ f z = true then (1 : Int) else 0) -
          (if r.eval z = true ∧ f z = false then (1 : Int) else 0) := by
      intro z; cases r.eval z <;> cases f z <;> simp
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  let fiberDisc (a : S → Bool) : Int :=
    ∑ x : Fin s → Bool, ∑ y : Fin s → Bool,
      if r.eval (patchCR ιC ιR (extS a) x y) then
        (if f (patchCR ιC ιR (extS a) x y) then (1 : Int) else -1)
      else 0
  have hsd_eq : signedDiscInt f r = ∑ a : S → Bool, fiberDisc a := by
    rw [hsd_sum, ← Equiv.sum_comp decomp.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  have hfiber_sq : ∀ a : S → Bool, (fiberDisc a) ^ 2 * (2 ^ rk : Int) ≤ M * (2 ^ (4 * s) : Int) := by
    intro a
    rcases hcond (extS a) with ⟨rho1, rho2, hev, hbd⟩
    have heq : fiberDisc a = alignedDiscInt (fun x y => f (patchCR ιC ιR (extS a) x y)) rho1 rho2 := by
      unfold fiberDisc alignedDiscInt
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hev x y]
    rwa [heq]
  have hCS := int_cauchy_schwarz Finset.univ (fun _ : S → Bool => (1 : Int)) fiberDisc
  have h1sum : (∑ _a : S → Bool, (1 : Int) ^ 2) = (2 ^ S.card : Int) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi]
    simp [Fintype.card_bool]
  have hLHS : (∑ a : S → Bool, (1 : Int) * fiberDisc a) = signedDiscInt f r := by
    simp [hsd_eq]
  rw [hLHS, h1sum] at hCS
  have hsum_sq :
      (∑ a : S → Bool, (fiberDisc a) ^ 2) * (2 ^ rk : Int) ≤
        (2 ^ S.card : Int) * (M * (2 ^ (4 * s) : Int)) := by
    rw [Finset.sum_mul]
    calc (∑ a : S → Bool, (fiberDisc a) ^ 2 * (2 ^ rk : Int))
        ≤ ∑ _a : S → Bool, M * (2 ^ (4 * s) : Int) := Finset.sum_le_sum fun a _ => hfiber_sq a
      _ = (2 ^ S.card : Int) * (M * (2 ^ (4 * s) : Int)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
          simp [Fintype.card_bool]
  calc (signedDiscInt f r) ^ 2 * (2 ^ rk : Int)
      ≤ ((2 ^ S.card : Int) * (∑ a : S → Bool, (fiberDisc a) ^ 2)) * (2 ^ rk : Int) :=
        mul_le_mul_of_nonneg_right hCS (pow_nonneg (by norm_num) _)
    _ = (2 ^ S.card : Int) * ((∑ a : S → Bool, (fiberDisc a) ^ 2) * (2 ^ rk : Int)) := by ring
    _ ≤ (2 ^ S.card : Int) * ((2 ^ S.card : Int) * (M * (2 ^ (4 * s) : Int))) :=
        mul_le_mul_of_nonneg_left hsum_sq (pow_nonneg (by norm_num) _)
    _ = M * (2 ^ (S.card + S.card + 4 * s) : Int) := by
        simp only [pow_add]; ring
    _ = M * (2 ^ (4 * n) : Int) := by
        have h4 : S.card + S.card + 4 * s = 4 * n := by omega
        rw [h4]

/-- Homogenizing `(s + 1) × (s + 1)` matrix for `Lemma 10`: index `0` holds the constant/linear
terms `(λ, u, v)` and indices `Fin.succ` hold the `s × s` submatrix `B`. -/
def liftAffineMatrix {s : Nat} (B : Matrix (Fin s) (Fin s) (ZMod 2))
    (v u : Fin s → ZMod 2) (lam : ZMod 2) : Matrix (Fin (s + 1)) (Fin (s + 1)) (ZMod 2) :=
  fun i j =>
    Fin.cases
      (Fin.cases lam u j)
      (fun i' => Fin.cases (v i') (fun j' => B i' j') j)
      i

/-- `Lemma 10` (Rank Preservation): the `(s + 1) × (s + 1)` homogenized matrix `liftAffineMatrix B v u lam`
has rank at least `B.rank`. -/
theorem rank_le_liftAffineMatrix {s : Nat} (B : Matrix (Fin s) (Fin s) (ZMod 2))
    (v u : Fin s → ZMod 2) (lam : ZMod 2) :
    B.rank ≤ (liftAffineMatrix B v u lam).rank := by
  let P : Matrix (Fin s) (Fin (s + 1)) (ZMod 2) := fun i j => if i.succ = j then 1 else 0
  let Q : Matrix (Fin (s + 1)) (Fin s) (ZMod 2) := fun i j => if i = j.succ then 1 else 0
  have hfac : B = P * liftAffineMatrix B v u lam * Q := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, P, Q]
    rw [Finset.sum_eq_single j.succ]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single i.succ]
      · simp [liftAffineMatrix]
      · intro k _ hki; simp [Ne.symm hki]
      · intro hi; exact absurd (Finset.mem_univ i.succ) hi
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j.succ) hj
  conv_lhs => rw [hfac]
  exact (Matrix.rank_mul_le_left (P * liftAffineMatrix B v u lam) Q).trans
    (Matrix.rank_mul_le_right P (liftAffineMatrix B v u lam))

/-- **`Lemma 10` (`dCM20` — Affine-to-Bilinear Lift After Conditioning):**
conditioning `bilinearFn A` on any assignment `a` outside `(ιC, ιR)` yields an affine quadratic
form lifted to a `(s + 1) × (s + 1)` bilinear form `A_hat` of rank `≥ (A.submatrix ιC ιR).rank`,
such that extending any aligned rectangle `(ρ₁, ρ₂)` by `e₁ = true ∧ e₂ = true` preserves
`alignedDiscInt` identically. -/
theorem lemma10_conditioned_bilinear_lift {n s : Nat}
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (ιC ιR : Fin s ↪ Fin n)
    (a : Fin (2 * n) → Bool) (rho1 rho2 : (Fin s → Bool) → Bool) :
    ∃ (A_hat : Matrix (Fin (s + 1)) (Fin (s + 1)) (ZMod 2))
      (rho1_hat rho2_hat : (Fin (s + 1) → Bool) → Bool),
      (A.submatrix ιC ιR).rank ≤ A_hat.rank ∧
      alignedDiscInt (fun x y => bilinearFn A (patchCR ιC ιR a x y)) rho1 rho2 =
        alignedDiscInt (bilinearPair A_hat) rho1_hat rho2_hat := by
  classical
  let aL : Fin n → ZMod 2 := fun i =>
    if ∃ p : Fin s, ιC p = i then 0 else b2z (a (leftEmb n i))
  let aR : Fin n → ZMod 2 := fun j =>
    if ∃ q : Fin s, ιR q = j then 0 else b2z (a (rightEmb n j))
  let B : Matrix (Fin s) (Fin s) (ZMod 2) := A.submatrix ιC ιR
  let v : Fin s → ZMod 2 := fun p => dotProduct (A (ιC p)) aR
  let u : Fin s → ZMod 2 := fun q => dotProduct aL (fun i => A i (ιR q))
  let lam : ZMod 2 := dotProduct aL (A.mulVec aR)
  let A_hat := liftAffineMatrix B v u lam
  let rho1_hat : (Fin (s + 1) → Bool) → Bool := fun x' => x' 0 && rho1 (Fin.tail x')
  let rho2_hat : (Fin (s + 1) → Bool) → Bool := fun y' => y' 0 && rho2 (Fin.tail y')
  have hval : ∀ x y : Fin s → Bool,
      bilinearFn A (patchCR ιC ιR a x y) =
        bilinearPair A_hat (Fin.cons true x) (Fin.cons true y) := by
    intro x y
    unfold bilinearFn bilinearPair
    congr 1
    let xFull : Fin n → ZMod 2 := fun i => b2z (splitLeft (patchCR ιC ιR a x y) i)
    let yFull : Fin n → ZMod 2 := fun j => b2z (splitRight (patchCR ιC ιR a x y) j)
    let xEmb : Fin n → ZMod 2 := fun i =>
      if h : ∃ p : Fin s, ιC p = i then b2z (x (Classical.choose h)) else 0
    let yEmb : Fin n → ZMod 2 := fun j =>
      if h : ∃ q : Fin s, ιR q = j then b2z (y (Classical.choose h)) else 0
    have hxSplit : xFull = xEmb + aL := by
      ext i
      simp only [xFull, xEmb, aL, Pi.add_apply, splitLeft]
      by_cases h : ∃ p : Fin s, ιC p = i
      · rcases h with ⟨p, rfl⟩
        have hch : Classical.choose (⟨p, rfl⟩ : ∃ p', ιC p' = ιC p) = p :=
          ιC.injective (Classical.choose_spec (⟨p, rfl⟩ : ∃ p', ιC p' = ιC p))
        have hleft := patchCR_left ιC ιR a x y p
        simp only [leftEmb] at hleft
        simp only [show ∃ p', ιC p' = ιC p from ⟨p, rfl⟩, ↓reduceDIte, ↓reduceIte, hch, add_zero]
        exact congrArg b2z hleft
      · have hk1 : ∀ p : Fin s, leftEmb n (ιC p) ≠ leftEmb n i := fun p hp =>
          h ⟨p, (leftEmb n).injective hp⟩
        have hk2 : ∀ q : Fin s, rightEmb n (ιR q) ≠ leftEmb n i := fun q hq =>
          leftEmb_ne_rightEmb n i (ιR q) hq.symm
        have hout := patchCR_outside ιC ιR a x y hk1 hk2
        simp only [leftEmb] at hout
        simp only [h, ↓reduceDIte, ↓reduceIte, zero_add]
        exact congrArg b2z hout
    have hySplit : yFull = yEmb + aR := by
      ext j
      simp only [yFull, yEmb, aR, Pi.add_apply, splitRight]
      by_cases h : ∃ q : Fin s, ιR q = j
      · rcases h with ⟨q, rfl⟩
        have hch : Classical.choose (⟨q, rfl⟩ : ∃ q', ιR q' = ιR q) = q :=
          ιR.injective (Classical.choose_spec (⟨q, rfl⟩ : ∃ q', ιR q' = ιR q))
        have hright := patchCR_right ιC ιR a x y q
        simp only [rightEmb] at hright
        simp only [show ∃ q', ιR q' = ιR q from ⟨q, rfl⟩, ↓reduceDIte, ↓reduceIte, hch, add_zero]
        exact congrArg b2z hright
      · have hk1 : ∀ p : Fin s, leftEmb n (ιC p) ≠ rightEmb n j := fun p hp =>
          leftEmb_ne_rightEmb n (ιC p) j hp
        have hk2 : ∀ q : Fin s, rightEmb n (ιR q) ≠ rightEmb n j := fun q hq =>
          h ⟨q, (rightEmb n).injective hq⟩
        have hout := patchCR_outside ιC ιR a x y hk1 hk2
        simp only [rightEmb] at hout
        simp only [h, ↓reduceDIte, ↓reduceIte, zero_add]
        exact congrArg b2z hout
    have hsumC : ∀ g : Fin n → ZMod 2,
        dotProduct xEmb g = ∑ p : Fin s, b2z (x p) * g (ιC p) := by
      intro g; unfold dotProduct
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ιC))]
      · rw [Finset.sum_image (fun _ _ _ _ h => ιC.injective h)]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hch : Classical.choose (⟨p, rfl⟩ : ∃ p', ιC p' = ιC p) = p :=
          ιC.injective (Classical.choose_spec (⟨p, rfl⟩ : ∃ p', ιC p' = ιC p))
        have hex : ∃ p' : Fin s, ιC p' = ιC p := ⟨p, rfl⟩
        simp only [xEmb, hex, ↓reduceDIte, hch]
      · intro i _ hi
        have hni : ¬∃ p : Fin s, ιC p = i := fun ⟨p, hp⟩ =>
          hi (Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩)
        simp [xEmb, hni]
    have hsumR : ∀ g : Fin n → ZMod 2,
        dotProduct g yEmb = ∑ q : Fin s, g (ιR q) * b2z (y q) := by
      intro g; unfold dotProduct
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ιR))]
      · rw [Finset.sum_image (fun _ _ _ _ h => ιR.injective h)]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hch : Classical.choose (⟨q, rfl⟩ : ∃ q', ιR q' = ιR q) = q :=
          ιR.injective (Classical.choose_spec (⟨q, rfl⟩ : ∃ q', ιR q' = ιR q))
        have hex : ∃ q' : Fin s, ιR q' = ιR q := ⟨q, rfl⟩
        simp only [yEmb, hex, ↓reduceDIte, hch]
      · intro j _ hj
        have hnj : ¬∃ q : Fin s, ιR q = j := fun ⟨q, hq⟩ =>
          hj (Finset.mem_image.2 ⟨q, Finset.mem_univ _, hq⟩)
        simp [yEmb, hnj]
    have hLHS : dotProduct xFull (A.mulVec yFull) =
        lam + (∑ q : Fin s, u q * b2z (y q)) +
          (∑ p : Fin s, b2z (x p) * v p) +
          (∑ p : Fin s, b2z (x p) * ∑ q : Fin s, B p q * b2z (y q)) := by
      rw [hxSplit, hySplit, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
      have t1 : dotProduct xEmb (A.mulVec yEmb) =
          ∑ p : Fin s, b2z (x p) * ∑ q : Fin s, B p q * b2z (y q) := by
        rw [hsumC]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        exact hsumR (A (ιC p))
      have t2 : dotProduct xEmb (A.mulVec aR) = ∑ p : Fin s, b2z (x p) * v p := hsumC _
      have t3 : dotProduct aL (A.mulVec yEmb) = ∑ q : Fin s, u q * b2z (y q) := by
        calc dotProduct aL (A.mulVec yEmb)
            = ∑ i : Fin n, aL i * ∑ j : Fin n, A i j * yEmb j := rfl
          _ = ∑ i : Fin n, ∑ j : Fin n, (aL i * A i j) * yEmb j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : Fin n, (∑ i : Fin n, aL i * A i j) * yEmb j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
          _ = dotProduct (fun j => dotProduct aL (fun i => A i j)) yEmb := rfl
          _ = ∑ q : Fin s, u q * b2z (y q) := hsumR _
      rw [t1, t2, t3]
      change _ = lam + _ + _ + _
      ring
    have hRHS :
        dotProduct (fun i => b2z (Fin.cons (α := fun _ => Bool) true x i))
          (A_hat.mulVec (fun j => b2z (Fin.cons (α := fun _ => Bool) true y j))) =
        lam + (∑ q : Fin s, u q * b2z (y q)) +
          (∑ p : Fin s, b2z (x p) * v p) +
          (∑ p : Fin s, b2z (x p) * ∑ q : Fin s, B p q * b2z (y q)) := by
      have hb2zT : b2z true = 1 := rfl
      unfold dotProduct Matrix.mulVec
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hb2zT, one_mul]
      have h0 : dotProduct (A_hat 0) (fun j => b2z (Fin.cons (α := fun _ => Bool) true y j)) =
          lam + ∑ q : Fin s, u q * b2z (y q) := by
        change ∑ j : Fin (s + 1), A_hat 0 j * b2z (Fin.cons (α := fun _ => Bool) true y j) = _
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hb2zT, mul_one]
        have h00 : A_hat 0 0 = lam := rfl
        have h0s : ∀ q : Fin s, A_hat 0 q.succ = u q := fun _ => rfl
        simp_rw [h00, h0s]
      have hsucc : ∀ p : Fin s,
          dotProduct (A_hat p.succ) (fun j => b2z (Fin.cons (α := fun _ => Bool) true y j)) =
            v p + ∑ q : Fin s, B p q * b2z (y q) := by
        intro p
        change ∑ j : Fin (s + 1), A_hat p.succ j * b2z (Fin.cons (α := fun _ => Bool) true y j) = _
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hb2zT, mul_one]
        have hp0 : A_hat p.succ 0 = v p := rfl
        have hps : ∀ q : Fin s, A_hat p.succ q.succ = B p q := fun _ => rfl
        simp_rw [hp0, hps]
      simp_rw [h0, hsucc, mul_add, Finset.sum_add_distrib]
      ring
    exact hLHS.trans hRHS.symm
  refine ⟨A_hat, rho1_hat, rho2_hat, rank_le_liftAffineMatrix B v u lam, ?_⟩
  unfold alignedDiscInt
  let splitCons : (Fin (s + 1) → Bool) ≃ Bool × (Fin s → Bool) :=
    { toFun := fun w => (w 0, Fin.tail w)
      invFun := fun bw => Fin.cons bw.1 bw.2
      left_inv := fun w => by ext i; refine Fin.cases rfl (fun _ => rfl) i
      right_inv := fun ⟨_, _⟩ => rfl }
  symm
  rw [← Equiv.sum_comp splitCons.symm, Fintype.sum_prod_type]
  have hhead : ∀ b : Bool,
      (∑ x : Fin s → Bool, ∑ y' : Fin (s + 1) → Bool,
        if rho1_hat (Fin.cons b x) && rho2_hat y' then
          (if bilinearPair A_hat (Fin.cons b x) y' then (1 : Int) else -1)
        else 0) =
      if b then
        ∑ x : Fin s → Bool, ∑ y : Fin s → Bool,
          if rho1 x && rho2 y then
            (if bilinearFn A (patchCR ιC ιR a x y) then (1 : Int) else -1)
          else 0
      else 0 := by
    intro b
    cases b
    · simp [rho1_hat]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp splitCons.symm, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, splitCons, Equiv.coe_fn_symm_mk]
      have hf : (∑ y : Fin s → Bool,
          if rho1_hat (Fin.cons true x) && rho2_hat (Fin.cons false y) then
            (if bilinearPair A_hat (Fin.cons true x) (Fin.cons false y) then (1 : Int) else -1)
          else 0) = 0 := by simp [rho2_hat]
      rw [hf, add_zero]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [rho1_hat, rho2_hat, Fin.cons_zero, Fin.tail_cons, Bool.true_and, hval x y]
  simp only [splitCons, Equiv.coe_fn_symm_mk]
  simp_rw [hhead]
  simp

/-- **`Claim 6` (`dCM20`, Repaired `[dCM20-E2]`):**
if every `⌈n/3⌉ × ⌈n/3⌉` submatrix of `A : Matrix (Fin n) (Fin n) (ZMod 2)` has rank `≥ rk`,
then for EVERY balanced rectangle `r : CombRect (2 * n)`:
1. `(signedDiscInt (bilinearFn A) r)² · 2^{rk} ≤ 16 · 2^{4n}`,
2. `(Disc (bilinearFn A) r)² ≤ 16 · 2^{-rk}`, and
3. `Disc (bilinearFn A) r ≤ 4 · 2^{-(rk / 2)}`. -/
theorem claim6_bilinear_balanced_rect_disc {n rk : Nat}
    {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : HasSubmatrixRank A ((n + 2) / 3) rk)
    (r : CombRect (2 * n)) (hbal : r.IsBalanced) :
    (signedDiscInt (bilinearFn A) r) ^ 2 * (2 ^ rk : Int) ≤ 16 * (2 ^ (4 * n) : Int) ∧
    (Disc (bilinearFn A) r) ^ 2 ≤ 16 * (2 : ℚ)⁻¹ ^ rk ∧
    Disc (bilinearFn A) r ≤ 4 * (2 : ℚ)⁻¹ ^ (rk / 2) := by
  set s := (n + 2) / 3
  rcases lemma8_balanced_rect_conditioning r hbal with ⟨ιC, ιR, hcond8⟩
  have hsubRk : rk ≤ (A.submatrix ιC ιR).rank := by
    let Cset : Finset (Fin n) := Finset.univ.image ιC
    let Rset : Finset (Fin n) := Finset.univ.image ιR
    have hCcard : Cset.card = s := by
      rw [Finset.card_image_of_injective _ ιC.injective, Finset.card_univ, Fintype.card_fin]
    have hRcard : Rset.card = s := by
      rw [Finset.card_image_of_injective _ ιR.injective, Finset.card_univ, Fintype.card_fin]
    have hS := hA Cset Rset hCcard hRcard
    let eC : Fin s ≃ Cset :=
      { toFun := fun i => ⟨ιC i, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
        invFun := fun x => Classical.choose (Finset.mem_image.1 x.prop)
        left_inv := fun i => ιC.injective (Classical.choose_spec
          (Finset.mem_image.1 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))).2
        right_inv := fun x => Subtype.ext (Classical.choose_spec (Finset.mem_image.1 x.prop)).2 }
    let eR : Fin s ≃ Rset :=
      { toFun := fun j => ⟨ιR j, Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩⟩
        invFun := fun y => Classical.choose (Finset.mem_image.1 y.prop)
        left_inv := fun j => ιR.injective (Classical.choose_spec
          (Finset.mem_image.1 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))).2
        right_inv := fun y => Subtype.ext (Classical.choose_spec (Finset.mem_image.1 y.prop)).2 }
    let P : Matrix Cset (Fin s) (ZMod 2) := fun i p => if i = eC p then 1 else 0
    let Q : Matrix (Fin s) Rset (ZMod 2) := fun q j => if eR q = j then 1 else 0
    have hfac : A.submatrix (fun i : Cset => i.val) (fun j : Rset => j.val) =
        P * A.submatrix ιC ιR * Q := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.submatrix_apply, P, Q]
      rw [Finset.sum_eq_single (eR.symm j)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (eC.symm i)]
        · have hi : (eC (eC.symm i)).val = i.val := congrArg Subtype.val (eC.apply_symm_apply i)
          have hj : (eR (eR.symm j)).val = j.val := congrArg Subtype.val (eR.apply_symm_apply j)
          simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
          exact congrArg₂ A hi.symm hj.symm
        · intro k _ hk
          have hne : i ≠ eC k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
          simp [hne]
        · intro hi; exact absurd (Finset.mem_univ _) hi
      · intro k _ hk
        have hne : eR k ≠ j := fun h => hk (by rw [← h, Equiv.symm_apply_apply])
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ _) hj
    rw [hfac] at hS
    exact hS.trans ((Matrix.rank_mul_le_left (P * A.submatrix ιC ιR) Q).trans
      (Matrix.rank_mul_le_right P (A.submatrix ιC ιR)))
  have hint : (signedDiscInt (bilinearFn A) r) ^ 2 * (2 ^ rk : Int) ≤ 16 * (2 ^ (4 * n) : Int) := by
    apply lemma9_conditioning_disc_sq (by norm_num) ιC ιR (bilinearFn A) r
    intro a
    rcases hcond8 a with ⟨rho1, rho2, hev⟩
    rcases lemma10_conditioned_bilinear_lift A ιC ιR a rho1 rho2 with
      ⟨A_hat, rho1_hat, rho2_hat, hrkHat, hdiscEq⟩
    refine ⟨rho1, rho2, hev, ?_⟩
    rw [hdiscEq]
    have h7 := lemma7_bilinear_aligned_disc_int A_hat rho1_hat rho2_hat
    have hpow_le : (2 ^ rk : Int) ≤ (2 ^ A_hat.rank : Int) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (hsubRk.trans hrkHat)
    calc (alignedDiscInt (bilinearPair A_hat) rho1_hat rho2_hat) ^ 2 * (2 ^ rk : Int)
        ≤ (alignedDiscInt (bilinearPair A_hat) rho1_hat rho2_hat) ^ 2 * (2 ^ A_hat.rank : Int) :=
          mul_le_mul_of_nonneg_left hpow_le (sq_nonneg _)
      _ ≤ (2 ^ (4 * (s + 1)) : Int) := h7
      _ = 16 * (2 ^ (4 * s) : Int) := by
          rw [show 4 * (s + 1) = 4 + 4 * s by omega, pow_add]; norm_num
  have hsq : (Disc (bilinearFn A) r) ^ 2 ≤ 16 * (2 : ℚ)⁻¹ ^ rk := by
    rw [Disc_sq_eq_sDisc_sq]
    unfold sDisc
    have hq : ((signedDiscInt (bilinearFn A) r : ℚ) ^ 2) * (2 ^ rk : ℚ) ≤
        16 * (2 ^ (4 * n) : ℚ) := by exact_mod_cast hint
    have hpos1 : (0 : ℚ) < (2 ^ (4 * n) : ℚ) := pow_pos (by norm_num) _
    have hpos2 : (0 : ℚ) < (2 ^ rk : ℚ) := pow_pos (by norm_num) _
    rw [div_pow, ← pow_mul, show 2 * n * 2 = 4 * n by omega, inv_pow, inv_eq_one_div,
      mul_one_div, div_le_div_iff₀ hpos1 hpos2]
    linarith
  have hlin : Disc (bilinearFn A) r ≤ 4 * (2 : ℚ)⁻¹ ^ (rk / 2) := by
    have hsq2 : (Disc (bilinearFn A) r) ^ 2 ≤ (4 * (2 : ℚ)⁻¹ ^ (rk / 2)) ^ 2 := by
      have hpow : (2 : ℚ)⁻¹ ^ rk ≤ (2 : ℚ)⁻¹ ^ (2 * (rk / 2)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc (Disc (bilinearFn A) r) ^ 2
          ≤ 16 * (2 : ℚ)⁻¹ ^ rk := hsq
        _ ≤ 16 * (2 : ℚ)⁻¹ ^ (2 * (rk / 2)) := mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ = (4 * (2 : ℚ)⁻¹ ^ (rk / 2)) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm (rk / 2) 2]; norm_num
    have hnonneg : (0 : ℚ) ≤ 4 * (2 : ℚ)⁻¹ ^ (rk / 2) := by positivity
    nlinarith [Disc_nonneg (bilinearFn A) r]
  exact ⟨hint, hsq, hlin⟩

/-- **`[dCM20-E2]` Refutation of Printed Factor-`1/4` Inversion in `Claim 6`:**
for the `1 × 1` rank-`1` matrix `A = !![1]` (`f(x₀, y₀) = x₀ ∧ y₀`) and balanced rectangle
`r = e3WitnessRect` (`x₀ ∧ y₀`), `Disc(f, r) = 1/4`, so `Disc(f, r)² = 1/16 > 1/32 = (2^{-1/2}/4)²`,
refuting printed `Claim 6` (off by factor `16`), whereas repaired `Claim 6` (`1/16 ≤ 16 · 2⁻¹ = 8`)
holds cleanly. -/
theorem dcm20_e2_printed_claim6_refutation :
    let A : Matrix (Fin 1) (Fin 1) (ZMod 2) := fun _ _ => 1
    e3WitnessRect.IsBalanced ∧
    Disc (bilinearFn A) e3WitnessRect = 1 / 4 ∧
    (1 : ℚ) / 16 * (2 : ℚ)⁻¹ ^ 1 < (Disc (bilinearFn A) e3WitnessRect) ^ 2 ∧
    (Disc (bilinearFn A) e3WitnessRect) ^ 2 ≤ 16 * (2 : ℚ)⁻¹ ^ 1 := by
  dsimp only
  have hbal : e3WitnessRect.IsBalanced := by
    unfold CombRect.IsBalanced e3WitnessRect; decide
  have htp : tpCount (bilinearFn (fun (_ _ : Fin 1) => (1 : ZMod 2))) e3WitnessRect = 1 := by
    decide
  have hfp : fpCount (bilinearFn (fun (_ _ : Fin 1) => (1 : ZMod 2))) e3WitnessRect = 0 := by
    decide
  have hdisc : Disc (bilinearFn (fun (_ _ : Fin 1) => (1 : ZMod 2))) e3WitnessRect = 1 / 4 := by
    unfold Disc unsignedDiscInt signedDiscInt
    rw [htp, hfp]; norm_num
  refine ⟨hbal, hdisc, ?_, ?_⟩
  · rw [hdisc]; norm_num
  · rw [hdisc]; norm_num

/-! ## Section 5: `Theorem 2` — Weak `ε`-Approximation `d-DNNF` Exponential Lower Bound -/

/-- **Explicit Effective `Theorem 2` (`dCM20`, `n ≥ 73`, All `0 ≤ ε < 1/2`):**
for every `n ≥ 73`, there exists a matrix `A ∈ 𝔽₂^{n × n}` such that for every `0 ≤ ε < 1/2` and
every `DM02.IsDDNNF` `D` on `2n` variables weakly `ε`-approximating `bilinearFn A`, with
`rk = ⌊⌈n/3⌉ / 2⌋ + 1`:
`((1/2 - 2^{-(rk + 1)} - ε) · 2^{rk / 2}) / 4 ≤ D.edgeSize`. -/
theorem theorem2_weak_approx_ddnnf_lb_explicit (n : Nat) (hn : 73 ≤ n) :
    let rk := ((n + 2) / 3) / 2 + 1
    ∃ A : Matrix (Fin n) (Fin n) (ZMod 2),
      ∀ (ε : ℚ) (D : NNF (2 * n)),
        IsDDNNF D → IsWeakApprox (bilinearFn A) (evalNNF D) ε →
          (1 / 2 - (2 : ℚ)⁻¹ ^ (rk + 1) - ε) * (2 ^ (rk / 2) : ℚ) / 4 ≤ (D.edgeSize : ℚ) := by
  dsimp only
  set s := (n + 2) / 3
  set rk := s / 2 + 1
  rcases exists_submatrix_rank_matrix_ge73 n hn with ⟨A, hA⟩
  refine ⟨A, fun ε D hD hweak => ?_⟩
  have hArk : rk ≤ A.rank := hA.rank_ge (by omega)
  have hmc := claim5_bilinear_modelCount_lb hArk
  have hβ : (0 : ℚ) ≤ 4 * (2 : ℚ)⁻¹ ^ (rk / 2) := by positivity
  have hlb := ddnnf_weak_approx_lb_of_sDisc (by omega) hD hβ hweak fun r hr =>
    (sDisc_le_Disc (bilinearFn A) r).trans (claim6_bilinear_balanced_rect_disc hA r hr).2.2
  have hgap : (1 / 2 - (2 : ℚ)⁻¹ ^ (rk + 1) - ε) ≤
      (modelCount (bilinearFn A) : ℚ) / (2 ^ (2 * n) : ℚ) - ε := by
    have hpow : (2 : ℚ)⁻¹ ^ (rk + 1) = (2 : ℚ)⁻¹ ^ rk / 2 := by
      rw [pow_succ]; ring
    linarith
  have hcomb : 1 / 2 - (2 : ℚ)⁻¹ ^ (rk + 1) - ε ≤
      (D.edgeSize : ℚ) * (4 * (2 : ℚ)⁻¹ ^ (rk / 2)) := hgap.trans hlb
  have h2pos : (0 : ℚ) < (2 ^ (rk / 2) : ℚ) := pow_pos (by norm_num) _
  have hcancel : (4 * (2 : ℚ)⁻¹ ^ (rk / 2)) * (2 ^ (rk / 2) : ℚ) / 4 = 1 := by
    rw [inv_pow, mul_assoc, inv_mul_cancel₀ (ne_of_gt h2pos)]; norm_num
  have hmul := mul_le_mul_of_nonneg_right hcomb (div_nonneg (le_of_lt h2pos) (by norm_num : (0 : ℚ) ≤ 4))
  calc (1 / 2 - (2 : ℚ)⁻¹ ^ (rk + 1) - ε) * (2 ^ (rk / 2) : ℚ) / 4
      = (1 / 2 - (2 : ℚ)⁻¹ ^ (rk + 1) - ε) * ((2 ^ (rk / 2) : ℚ) / 4) := by ring
    _ ≤ (D.edgeSize : ℚ) * (4 * (2 : ℚ)⁻¹ ^ (rk / 2)) * ((2 ^ (rk / 2) : ℚ) / 4) := hmul
    _ = (D.edgeSize : ℚ) * ((4 * (2 : ℚ)⁻¹ ^ (rk / 2)) * (2 ^ (rk / 2) : ℚ) / 4) := by ring
    _ = (D.edgeSize : ℚ) := by rw [hcancel, mul_one]

/-- Archimedean power-of-two helper in `ℚ`: for every `δ > 0`, there exists `k : Nat` with
`(2 : ℚ)⁻¹ ^ k ≤ δ`. -/
theorem exists_inv_two_pow_le {δ : ℚ} (hδ : 0 < δ) :
    ∃ k : Nat, (2 : ℚ)⁻¹ ^ k ≤ δ := by
  refine ⟨δ.den, ?_⟩
  have hnum_pos : (1 : Int) ≤ δ.num := by
    have : (0 : Int) < δ.num := Rat.num_pos.2 hδ
    omega
  have hnum_q : (1 : ℚ) ≤ (δ.num : ℚ) := by exact_mod_cast hnum_pos
  have hden_pos : (0 : ℚ) < (δ.den : ℚ) := by exact_mod_cast δ.pos
  have hpow : (δ.den : ℚ) ≤ (2 ^ δ.den : ℚ) := by
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := δ.den))
  have h2pos : (0 : ℚ) < (2 ^ δ.den : ℚ) := pow_pos (by norm_num) _
  rw [inv_pow, inv_eq_one_div]
  conv_rhs => rw [← Rat.num_div_den δ]
  rw [div_le_div_iff₀ h2pos hden_pos]
  nlinarith

/-- **Flagship `Theorem 2` (`dCM20` — Exponential `d-DNNF` Weak-Approximation Lower Bound):**
for every `ε : ℚ` with `0 ≤ ε < 1/2`, there exists `n₀ ≥ 73` such that for every `n ≥ n₀`,
there exists a Boolean function `f : (Fin (2 * n) → Bool) → Bool` (a `2n`-variable `𝔽₂` bilinear
form) whose every `DM02.IsDDNNF` weak `ε`-approximator `D` has size
`((1/2 - ε) / 8) · 2^{n / 12} ≤ D.edgeSize` (and for arity-`≤ 2` `d-DNNF`, the same bound holds
for `D.size`). -/
theorem theorem2_weak_approx_ddnnf_exp_lb (ε : ℚ) (_hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    ∃ n0 : Nat, 73 ≤ n0 ∧
      ∀ n ≥ n0, ∃ f : (Fin (2 * n) → Bool) → Bool,
        ∀ D : NNF (2 * n), IsDDNNF D → IsWeakApprox f (evalNNF D) ε →
          ((1 / 2 - ε) / 8) * (2 ^ (n / 12) : ℚ) ≤ (D.edgeSize : ℚ) := by
  have hδ : (0 : ℚ) < (1 / 2 - ε) / 2 := by linarith
  rcases exists_inv_two_pow_le hδ with ⟨k, hk⟩
  refine ⟨max 73 (6 * k), le_max_left _ _, fun n hn => ?_⟩
  have hn73 : 73 ≤ n := le_trans (le_max_left _ _) hn
  have hnk : 6 * k ≤ n := le_trans (le_max_right _ _) hn
  rcases theorem2_weak_approx_ddnnf_lb_explicit n hn73 with ⟨A, hA⟩
  refine ⟨bilinearFn A, fun D hD hweak => ?_⟩
  have hexp := hA ε D hD hweak
  set rk := ((n + 2) / 3) / 2 + 1
  have hk_le_rk : k ≤ rk + 1 := by omega
  have hpow_rk : (2 : ℚ)⁻¹ ^ (rk + 1) ≤ (1 / 2 - ε) / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_le_rk).trans hk
  have hmargin : (1 / 2 - ε) / 2 ≤ 1 / 2 - (2 : ℚ)⁻¹ ^ (rk + 1) - ε := by linarith
  have hn12 : n / 12 ≤ rk / 2 := by omega
  have hpow_n12 : (2 ^ (n / 12) : ℚ) ≤ (2 ^ (rk / 2) : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) hn12
  have hnonneg : (0 : ℚ) ≤ (1 / 2 - ε) / 2 := by linarith
  have hnonneg_pow : (0 : ℚ) ≤ (2 ^ (rk / 2) : ℚ) := pow_nonneg (by norm_num) _
  calc ((1 / 2 - ε) / 8) * (2 ^ (n / 12) : ℚ)
      = ((1 / 2 - ε) / 2) * (2 ^ (n / 12) : ℚ) / 4 := by ring
    _ ≤ ((1 / 2 - ε) / 2) * (2 ^ (rk / 2) : ℚ) / 4 := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hpow_n12 hnonneg
        · norm_num
    _ ≤ (1 / 2 - (2 : ℚ)⁻¹ ^ (rk + 1) - ε) * (2 ^ (rk / 2) : ℚ) / 4 := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_right hmargin hnonneg_pow
        · norm_num
    _ ≤ (D.edgeSize : ℚ) := hexp

end PNP.DCM20BilinearWeakApproxLBTheorem
