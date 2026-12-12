/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.DCM20DDNNFRectangleCoverCore
import PNP.DCM20BilinearWeakApproxLBTheorem

/-!
# Linear Codes, Strong-Approximation `d-DNNF` Lower Bounds, and Weak-vs.-Strong Separation (`dCM20`)

Self-contained, zero-black-box formalization of Section 5 and the Appendix of
Alexis de Colnet and Stefan Mengel, *Lower Bounds for Approximate Knowledge Compilation*
(*IJCAI '20*, `doi:10.24963/ijcai.2020/254`; `arXiv:2011.13721v1`,
`doi:10.48550/arXiv.2011.13721`).

## Main Results

1. **Linear Codes & `s`-Good Parity-Check Matrices (Section 1):**
   `codeFn H`, exact model count `codeFn_modelCount` (`2 ^ (n - H.rank)`), `IsSGood H s`, and
   affine-fiber cardinality bounds over `ZMod 2`.
2. **Trivial Weak Approximability & Non-Vacuity Guards (Section 2, `Lemma 2` & `[dCM20-E5b]`):**
   `lemma2_const_zero_weak_approx` and `lemma2_linear_code_trivial_weak_approx` prove that the
   `1`-node constant-`false` `DM02.IsDDNNF` (`NNF.constDAG n false`) weakly `ε`-approximates every
   `(m - 1)`-good linear code once `n ≥ max 300 (100 * (k₀ + 1))`, alongside an explicit small-`n`
   vacuity witness at `n = 99` (`[dCM20-E5b]`).
3. **Pure-`Nat` MGF Existence of `(m - 1)`-Good Codes (Section 3, `Lemma 4` & `[dCM20-E5]`):**
   Fixes the printed transpose typo (`H_I x = 0ⁿ` -> `H_Iᵀ u = 0`) and proves
   `lemma4_exists_good_parity_matrix` plus exponential concentration
   `lemma4_random_matrix_concentration_nat` via a pure-`Nat` `t = 3/2` MGF Markov inequality
   (`128 * 243 ^ 100 < 256 ^ 100`), with zero logarithms or real-analytic Hoeffding bounds.
4. **Entailing Rectangles & Exact `d-DNNF` Lower Bound (Section 4, `Lemma 5` & `Theorem 3`):**
   `lemma5_balanced_rect_entailing_code` (`|r⁻¹(1)| ≤ 2 ^ (n - 2s)`),
   `theorem3_exact_ddnnf_code_lb` (`2 ^ (n / 100) ≤ 4 * D.edgeSize`), and
   `theorem3_exists_hard_exact_code` (for all `n ≥ 300`).
5. **Iterative Core Extraction & `2×` Stronger Pure-`Nat` AM-GM (Section 5, `Defs 3–4`, `Claims 1–4`,
   `Lemma 6`, & `[dCM20-E4]`):**
   Formalizes `IsCoreRect`, `CoreExtractionOp`, `exists_coreExtractionOp`, `claim1_coreOp_gives_coreRect`,
   `claim2_core_off_blocks_false_positives`, `iterCores`, `claim3_false_positive_bands_disjoint`,
   `claim4_cores_disjoint_cover_inter`, and `lemma6_linear_code_rect_disc` (with explicit `l = 0`
   empty-core handling and pure-`Nat` squared AM-GM yielding
   `2 * (tpCount (codeFn H) r - modelCount r_core.eval) ≤ fpCount (codeFn H) r`), plus sharp
   kernel-checked `l = 0` and `l = 2` core-extraction witnesses on `4`-bit even parity.
6. **Strong-Approximation `d-DNNF` Lower Bound & Weak-vs.-Strong Separation (Section 6, `Theorem 4`):**
   `theorem4_strong_approx_ddnnf_lb` and `theorem4_weak_vs_strong_ddnnf_separation`.
-/

namespace PNP.DCM20LinearCodeStrongApproxLBTheorem

open scoped BigOperators
open PNP.DM02KnowledgeCompilationMapCore
open PNP.DCM20DDNNFRectangleCoverCore
open PNP.DCM20BilinearWeakApproxLBTheorem

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: Linear Codes, `ZMod 2` Affine Fibers, and `s`-Good Matrices -/

/-- Characteristic Boolean function `f(x) = 1 ↔ H x = 0` of the binary linear code with
parity-check matrix `H : Matrix (Fin m) (Fin n) (ZMod 2)`. -/
def codeFn {m n : Nat} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (x : Fin n → Bool) : Bool :=
  decide (H.mulVec (fun j => b2z (x j)) = 0)

/-- Exact characterization of models of `codeFn H`. -/
theorem codeFn_eq_true_iff {m n : Nat} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    codeFn H x = true ↔ H.mulVec (fun j => b2z (x j)) = 0 := by
  simp [codeFn]

/-- Exact characterization of non-models of `codeFn H`. -/
theorem codeFn_eq_false_iff {m n : Nat} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (x : Fin n → Bool) :
    codeFn H x = false ↔ H.mulVec (fun j => b2z (x j)) ≠ 0 := by
  simp [codeFn]

/-- In `ZMod 2`, `x + y = 0` iff `x = y`. -/
theorem zmod2_vec_add_eq_zero_iff {α : Type*} (u v : α → ZMod 2) :
    u + v = 0 ↔ u = v := by
  constructor
  · intro h
    funext i
    have hi : u i + v i = 0 := congrFun h i
    rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
      rcases zmod2_eq_zero_or_one (v i) with hv | hv <;>
      simp [hu, hv] at hi ⊢
  · rintro rfl
    funext i
    rcases zmod2_eq_zero_or_one (u i) with hu | hu
    · simp [hu]
    · change u i + u i = 0; rw [hu]; decide

/-- General kernel-size formula for a matrix `A : Matrix α β (ZMod 2)` over finite index types:
`#{y : β → ZMod 2 | A.mulVec y = 0} = 2 ^ (Fintype.card β - A.rank)`. -/
theorem card_ker_mulVec_fintype {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β (ZMod 2)) :
    (Finset.univ.filter fun y : β → ZMod 2 => A.mulVec y = 0).card =
      2 ^ (Fintype.card β - A.rank) := by
  classical
  let K := LinearMap.ker A.mulVecLin
  have hcard : (Finset.univ.filter fun y : β → ZMod 2 => A.mulVec y = 0).card =
      Fintype.card K := by
    rw [Fintype.card_subtype]
    congr 1; ext y; simp [K, LinearMap.mem_ker]
  rw [hcard, card_eq_two_pow_finrank]
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hdom : Module.finrank (ZMod 2) (β → ZMod 2) = Fintype.card β := by simp
  rw [hdom] at hrn
  have hrkEq : A.rank + Module.finrank (ZMod 2) K = Fintype.card β := hrn
  congr 1
  omega

/-- Every affine fiber `{y : β → ZMod 2 | A.mulVec y = w}` has cardinality at most
`2 ^ (Fintype.card β - A.rank)`. -/
theorem card_fiber_mulVec_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β (ZMod 2)) (w : α → ZMod 2) :
    (Finset.univ.filter fun y : β → ZMod 2 => A.mulVec y = w).card ≤
      2 ^ (Fintype.card β - A.rank) := by
  classical
  by_cases hne : (Finset.univ.filter fun y : β → ZMod 2 => A.mulVec y = w).Nonempty
  · rcases hne with ⟨y0, hy0⟩
    have hy0' : A.mulVec y0 = w := (Finset.mem_filter.1 hy0).2
    have hz0 : y0 + y0 = 0 := (zmod2_vec_add_eq_zero_iff y0 y0).2 rfl
    have hbij :
        (Finset.univ.filter fun y : β → ZMod 2 => A.mulVec y = w).card =
          (Finset.univ.filter fun y : β → ZMod 2 => A.mulVec y = 0).card := by
      refine Finset.card_bij (fun y _ => y + y0) ?_ ?_ ?_
      · intro y hy
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [Matrix.mulVec_add, (Finset.mem_filter.1 hy).2, hy0']; exact (zmod2_vec_add_eq_zero_iff w w).2 rfl
      · intro y₁ _ y₂ _ h
        simpa [add_assoc, hz0] using congrArg (· + y0) h
      · intro z hz
        refine ⟨z + y0, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp [add_assoc, hz0]⟩
        rw [Matrix.mulVec_add, (Finset.mem_filter.1 hz).2, hy0', zero_add]
    rw [hbij, card_ker_mulVec_fintype]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; exact Nat.zero_le _

/-- Exact model count of `codeFn H`: `|f⁻¹(1)| = 2 ^ (n - H.rank)`. -/
theorem codeFn_modelCount {m n : Nat} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    modelCount (codeFn H) = 2 ^ (n - H.rank) := by
  classical
  have hbij : modelCount (codeFn H) =
      (Finset.univ.filter fun y : Fin n → ZMod 2 => H.mulVec y = 0).card := by
    unfold modelCount modelSet
    refine Finset.card_bij (fun x _ j => b2z (x j))
      (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (codeFn_eq_true_iff H x).1 (Finset.mem_filter.1 hx).2⟩)
      (fun _ _ _ _ h => funext fun j => by simpa [z2b_b2z] using congrArg z2b (congrFun h j)) ?_
    intro y hy
    have hfun : (fun j => b2z (z2b (y j))) = y := funext fun j => b2z_z2b (y j)
    exact ⟨fun j => z2b (y j), Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (codeFn_eq_true_iff H _).2 (by rw [hfun]; exact (Finset.mem_filter.1 hy).2)⟩, hfun⟩
  rw [hbij, card_ker_mulVec]

/-- The rank of an `m × n` matrix is at most `m`. -/
theorem matrix_rank_le_rows {m n : Nat} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    H.rank ≤ m := by
  change Module.finrank (ZMod 2) (LinearMap.range H.mulVecLin) ≤ m
  exact (Submodule.finrank_le (LinearMap.range H.mulVecLin)).trans (by simp)

/-- The rank of a matrix `A : Matrix α β (ZMod 2)` is at most `Fintype.card β`. -/
theorem matrix_rank_le_cols {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α β (ZMod 2)) :
    A.rank ≤ Fintype.card β := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hdom : Module.finrank (ZMod 2) (β → ZMod 2) = Fintype.card β := by simp
  rw [hdom] at hrn
  change A.rank + Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = Fintype.card β at hrn
  omega

/-- Lower bound on the model count of any `m × n` parity-check linear code:
`2 ^ (n - m) ≤ modelCount (codeFn H)`. -/
theorem codeFn_modelCount_ge {m n : Nat} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    2 ^ (n - m) ≤ modelCount (codeFn H) := by
  rw [codeFn_modelCount]
  have hrk : H.rank ≤ m := matrix_rank_le_rows H
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- **`s`-Good Parity-Check Matrix (`dCM20` §5 / Duriš et al. 2004):**
a matrix `H : Matrix (Fin m) (Fin n) (ZMod 2)` is `s`-good iff every column subset `I ⊆ Fin n`
of size `|I| ≥ n / 3` (encoded without division as `n ≤ 3 * I.card`) has column-submatrix rank
at least `s`. -/
def IsSGood {m n : Nat} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (s : Nat) : Prop :=
  ∀ I : Finset (Fin n), n ≤ 3 * I.card →
    s ≤ (H.submatrix id (fun j : I => j.val)).rank

/-- Every `s`-good matrix on `n ≥ 1` columns has full matrix rank at least `s`. -/
theorem IsSGood.rank_ge {m n s : Nat} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hgood : IsSGood H s) : s ≤ H.rank := by
  have hsub := hgood Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  let e : (Finset.univ : Finset (Fin n)) ≃ Fin n :=
    ⟨fun j => j.val, fun j => ⟨j, Finset.mem_univ j⟩, fun _ => rfl, fun _ => rfl⟩
  have hrange :
      LinearMap.range (H.submatrix id (fun j : (Finset.univ : Finset (Fin n)) => j.val)).mulVecLin =
        LinearMap.range H.mulVecLin := by
    ext w; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]; constructor
    · rintro ⟨v, hv⟩
      exact ⟨fun j => v ⟨j, Finset.mem_univ j⟩, by
        rw [← hv]; ext i; exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm⟩
    · rintro ⟨v, hv⟩
      exact ⟨fun j => v j.val, by rw [← hv]; ext i; exact Fintype.sum_equiv e _ _ fun _ => rfl⟩
  have hrkEq : (H.submatrix id (fun j : (Finset.univ : Finset (Fin n)) => j.val)).rank = H.rank := by
    change Module.finrank (ZMod 2) (LinearMap.range _) = Module.finrank (ZMod 2) (LinearMap.range _)
    rw [hrange]
  omega

/-- Upper bound on the model count of an `s`-good linear code: `modelCount (codeFn H) ≤ 2 ^ (n - s)`. -/
theorem IsSGood.codeFn_modelCount_le {m n s : Nat} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hgood : IsSGood H s) : modelCount (codeFn H) ≤ 2 ^ (n - s) := by
  rw [codeFn_modelCount]
  exact Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left hgood.rank_ge n)

/-! ## Section 2: Trivial Weak Approximability (`Lemma 2`) & `[dCM20-E5b]` Non-Vacuity Guards -/

/-- The `1`-node constant `NNF.constDAG n b` is a valid `DM02.IsDDNNF` of `size = 1` and
`edgeSize = 1` evaluating identically to `b`. -/
theorem constDAG_isDDNNF (n : Nat) (b : Bool) :
    IsDDNNF (NNF.constDAG n b) ∧
    (NNF.constDAG n b).size = 1 ∧
    (NNF.constDAG n b).edgeSize = 1 ∧
    ∀ x : Fin n → Bool, evalNNF (NNF.constDAG n b) x = b := by
  have hwf : WellFormed (NNF.constDAG n b) := by
    refine ⟨by simp [NNF.constDAG], fun i nd hnd c hc => ?_⟩
    cases i with
    | zero => simp [NNF.constDAG] at hnd; subst hnd; simp [NNFNode.children] at hc
    | succ k => simp [NNF.constDAG] at hnd
  have hdec : IsDecomposable (NNF.constDAG n b) := by
    intro i ks hnd
    cases i with
    | zero => simp [NNF.constDAG] at hnd
    | succ k => simp [NNF.constDAG] at hnd
  have hdet : IsDeterministic (NNF.constDAG n b) := by
    intro i ks hnd
    cases i with
    | zero => simp [NNF.constDAG] at hnd
    | succ k => simp [NNF.constDAG] at hnd
  have hev : ∀ x : Fin n → Bool, evalNNF (NNF.constDAG n b) x = b := fun x =>
    evalAt_const [.const b] x (by rfl)
  exact ⟨⟨hwf, hdec, hdet⟩, rfl, rfl, hev⟩

/-- Disagreement with the constant-`false` function equals `modelCount f`. -/
theorem diffCount_const_false {n : Nat} (f : (Fin n → Bool) → Bool) :
    diffCount f (fun _ => false) = modelCount f := by
  unfold diffCount modelCount modelSet
  congr 1; ext x; simp

/-- **`Lemma 2` (`dCM20` — Trivial Constant-`0` Weak Approximability of Sparse Functions):**
if `modelCount f ≤ 2 ^ (n - k)` (with `k ≤ n`) and `(2 : ℚ)⁻¹ ^ k ≤ ε`, then the `1`-node
constant-`false` `d-DNNF` `NNF.constDAG n false` weakly `ε`-approximates `f`. -/
theorem lemma2_const_zero_weak_approx {n k : Nat} (hkn : k ≤ n)
    {f : (Fin n → Bool) → Bool} (hsparse : modelCount f ≤ 2 ^ (n - k))
    {ε : ℚ} (hε : (2 : ℚ)⁻¹ ^ k ≤ ε) :
    IsDDNNF (NNF.constDAG n false) ∧
    (NNF.constDAG n false).size = 1 ∧
    (NNF.constDAG n false).edgeSize = 1 ∧
    IsWeakApprox f (evalNNF (NNF.constDAG n false)) ε := by
  rcases constDAG_isDDNNF n false with ⟨hD, hsz, hed, hev⟩
  refine ⟨hD, hsz, hed, ?_⟩
  unfold IsWeakApprox
  have hfn : evalNNF (NNF.constDAG n false) = fun _ => false := funext hev
  rw [hfn, diffCount_const_false]
  have hpow : ((2 ^ (n - k) : Nat) : ℚ) = (2 : ℚ)⁻¹ ^ k * (2 ^ n : ℚ) := by
    have hsplit : n = (n - k) + k := by omega
    conv_rhs => rw [hsplit]
    rw [pow_add]
    have hne : (2 : ℚ) ^ k ≠ 0 := by positivity
    rw [inv_pow]; field_simp [hne]; norm_cast
  calc (modelCount f : ℚ) ≤ ((2 ^ (n - k) : Nat) : ℚ) := by exact_mod_cast hsparse
    _ = (2 : ℚ)⁻¹ ^ k * (2 ^ n : ℚ) := hpow
    _ ≤ ε * (2 ^ n : ℚ) := mul_le_mul_of_nonneg_right hε (pow_nonneg (by norm_num) n)

/-- **`Lemma 2` Applied to `(n / 100 - 1)`-Good Linear Codes (with `[dCM20-E5b]` Guards):**
for every `0 < ε`, there exists an explicit threshold `n₀ ≥ 300` (ensuring `m = n / 100 ≥ 3`,
`m - 1 ≥ 2`, and `2 ^ (m - 2) ≥ 2`) such that for every `n ≥ n₀` and every `(n / 100 - 1)`-good
parity-check matrix `H : Matrix (Fin (n / 100)) (Fin n) (ZMod 2)`, `NNF.constDAG n false`
weakly `ε`-approximates `codeFn H`. -/
theorem lemma2_linear_code_trivial_weak_approx {ε : ℚ} (hε : 0 < ε) :
    ∃ n₀ : Nat, 300 ≤ n₀ ∧
      ∀ n : Nat, n₀ ≤ n →
        ∀ H : Matrix (Fin (n / 100)) (Fin n) (ZMod 2),
          IsSGood H (n / 100 - 1) →
          IsDDNNF (NNF.constDAG n false) ∧
          (NNF.constDAG n false).size = 1 ∧
          (NNF.constDAG n false).edgeSize = 1 ∧
          IsWeakApprox (codeFn H) (evalNNF (NNF.constDAG n false)) ε := by
  rcases exists_inv_two_pow_le hε with ⟨k0, hk0⟩
  refine ⟨max 300 (100 * (k0 + 1)), le_max_left _ _, fun n hn H hgood => ?_⟩
  have hn300 : 300 ≤ n := (le_max_left _ _).trans hn
  have hnk0 : 100 * (k0 + 1) ≤ n := (le_max_right _ _).trans hn
  have hk0le : k0 ≤ n / 100 - 1 := by omega
  have hle_n : n / 100 - 1 ≤ n := by omega
  have hpow_le : (2 : ℚ)⁻¹ ^ (n / 100 - 1) ≤ ε := by
    have hmono : (2 : ℚ)⁻¹ ^ (n / 100 - 1) ≤ (2 : ℚ)⁻¹ ^ k0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk0le
    exact hmono.trans hk0
  exact lemma2_const_zero_weak_approx hle_n hgood.codeFn_modelCount_le hpow_le

/-- **`[dCM20-E5b]` Small-`n` Vacuity Witness:**
at `n = 99`, `m = n / 100 = 0`, so every `0 × 99` parity-check matrix is trivially `(m - 1)`-good
yet defines the all-`true` function (`modelCount = 2 ^ 99`), for which `NNF.constDAG 99 false`
fails to weakly `(1 / 2)`-approximate `codeFn H`. This justifies the explicit `n ≥ 100` /
`n ≥ 300` non-vacuity guards in `Lemma 2` and `Theorem 4`. -/
theorem dcm20_e5b_small_n_vacuity_witness :
    ∃ H : Matrix (Fin (99 / 100)) (Fin 99) (ZMod 2),
      IsSGood H (99 / 100 - 1) ∧
      modelCount (codeFn H) = 2 ^ 99 ∧
      ¬ IsWeakApprox (codeFn H) (evalNNF (NNF.constDAG 99 false)) (1 / 2) := by
  let H : Matrix (Fin (99 / 100)) (Fin 99) (ZMod 2) := fun i _ => Fin.elim0 i
  refine ⟨H, fun _ _ => Nat.zero_le _, ?_, ?_⟩
  · have hrk : H.rank = 0 := Nat.eq_zero_of_le_zero (matrix_rank_le_rows H)
    rw [codeFn_modelCount, hrk]
  · intro hweak
    have hfn : evalNNF (NNF.constDAG 99 false) = fun _ => false :=
      funext (constDAG_isDDNNF 99 false).2.2.2
    have hrk : H.rank = 0 := Nat.eq_zero_of_le_zero (matrix_rank_le_rows H)
    have hmc : modelCount (codeFn H) = 2 ^ 99 := by rw [codeFn_modelCount, hrk]
    unfold IsWeakApprox at hweak
    rw [hfn, diffCount_const_false, hmc] at hweak
    have hpos : (0 : ℚ) < (2 : ℚ) ^ 99 := pow_pos (by norm_num) 99
    have hcast : ((2 ^ 99 : Nat) : ℚ) = (2 ^ 99 : ℚ) := by norm_cast
    rw [hcast] at hweak
    linarith

/-! ## Section 3: Pure-`Nat` MGF Existence of `(m - 1)`-Good Codes (`Lemma 4`, `[dCM20-E5]`) -/

/-- Number of columns `j : Fin n` of `H` simultaneously orthogonal to `u` and `v` over `ZMod 2`. -/
def orthColsCount {m n : Nat} (u v : Fin m → ZMod 2)
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) : Nat :=
  (Finset.univ.filter fun j : Fin n =>
    dotProduct u (fun i => H i j) = 0 ∧ dotProduct v (fun i => H i j) = 0).card

/-- **`[dCM20-E5]` Repaired Transpose Equivalence for `¬ IsSGood H (m - 1)`:**
for `2 ≤ m`, a matrix `H : Matrix (Fin m) (Fin n) (ZMod 2)` fails to be `(m - 1)`-good iff
there exist two distinct nonzero vectors `u, v : Fin m → ZMod 2` orthogonal to at least `n / 3`
columns of `H` (fixing the printed `H_I x = 0ⁿ` transpose typo to `ker(H_Iᵀ)`). -/
theorem not_isSGood_imp_exists_orth_pair {m n : Nat} (hm : 2 ≤ m)
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (hbad : ¬ IsSGood H (m - 1)) :
    ∃ u v : Fin m → ZMod 2, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ n ≤ 3 * orthColsCount u v H := by
  classical
  unfold IsSGood at hbad; push Not at hbad
  rcases hbad with ⟨I, hIcard, hrkLt⟩
  set HI : Matrix (Fin m) I (ZMod 2) := H.submatrix id (fun j : I => j.val)
  let Kset : Finset (Fin m → ZMod 2) := Finset.univ.filter fun u => HI.transpose.mulVec u = 0
  have hKcard : Kset.card = 2 ^ (m - HI.rank) := by
    rw [← Matrix.rank_transpose HI]; simpa [Kset] using card_ker_mulVec_fintype HI.transpose
  have hKge4 : 4 ≤ Kset.card := by
    rw [hKcard]; exact (by decide : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hEraseCard : 1 < (Kset.erase 0).card := by
    by_cases h0 : (0 : Fin m → ZMod 2) ∈ Kset
    · have := Finset.card_erase_of_mem h0; omega
    · rw [Finset.erase_eq_of_notMem h0]; omega
  rcases Finset.one_lt_card.1 hEraseCard with ⟨u, hu, v, hv, huv⟩
  have huK : HI.transpose.mulVec u = 0 := (Finset.mem_filter.1 (Finset.mem_erase.1 hu).2).2
  have hvK : HI.transpose.mulVec v = 0 := (Finset.mem_filter.1 (Finset.mem_erase.1 hv).2).2
  have hsub : I ⊆ Finset.univ.filter (fun j : Fin n =>
      dotProduct u (fun i => H i j) = 0 ∧ dotProduct v (fun i => H i j) = 0) := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ j,
      by rw [dotProduct_comm]; exact congrFun huK ⟨j, hj⟩,
      by rw [dotProduct_comm]; exact congrFun hvK ⟨j, hj⟩⟩
  have hle : I.card ≤ orthColsCount u v H := Finset.card_le_card hsub
  exact ⟨u, v, (Finset.mem_erase.1 hu).1, (Finset.mem_erase.1 hv).1, huv, by omega⟩

/-- For any two distinct nonzero vectors `u, v : Fin m → ZMod 2` (`m ≥ 2`), exactly `2 ^ (m - 2)`
vectors `c : Fin m → ZMod 2` satisfy `u · c = 0 ∧ v · c = 0`. -/
theorem card_orth_two_distinct {m : Nat} (_hm : 2 ≤ m) {u v : Fin m → ZMod 2}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    (Finset.univ.filter fun c : Fin m → ZMod 2 =>
      dotProduct u c = 0 ∧ dotProduct v c = 0).card = 2 ^ (m - 2) := by
  classical
  let M : Matrix (Fin 2) (Fin m) (ZMod 2) := Matrix.of fun i j => if i = 0 then u j else v j
  have hMrank : M.rank = 2 := by
    have hkerT : LinearMap.ker M.transpose.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      have hlin : x 0 • u + x 1 • v = 0 := by
        funext j
        have hj : dotProduct (M.transpose j) x = 0 := congrFun hx j
        change ∑ i : Fin 2, M.transpose j i * x i = 0 at hj
        rw [Fin.sum_univ_two] at hj
        simp only [Matrix.transpose_apply, M, Matrix.of_apply, ↓reduceIte,
          Fin.one_eq_zero_iff, Nat.reduceEqDiff, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hj ⊢
        simpa [mul_comm] using hj
      rcases zmod2_eq_zero_or_one (x 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (x 1) with h1 | h1
      · ext i; fin_cases i <;> simp [h0, h1]
      · simp [h0, h1] at hlin; exact absurd hlin hv
      · simp [h0, h1] at hlin; exact absurd hlin hu
      · simp [h0, h1] at hlin
        exact absurd ((zmod2_vec_add_eq_zero_iff u v).1 hlin) huv
    have hrn := LinearMap.finrank_range_add_finrank_ker M.transpose.mulVecLin
    have hdom : Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := by simp
    rw [hdom, hkerT, finrank_bot, add_zero] at hrn
    have hrkT : M.transpose.rank = 2 := hrn
    rw [Matrix.rank_transpose] at hrkT
    exact hrkT
  have hfilt :
      (Finset.univ.filter fun c : Fin m → ZMod 2 => dotProduct u c = 0 ∧ dotProduct v c = 0) =
        (Finset.univ.filter fun c : Fin m → ZMod 2 => M.mulVec c = 0) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      ext i
      fin_cases i
      · exact h1
      · exact h2
    · intro h
      refine ⟨?_, ?_⟩
      · exact congrFun h 0
      · exact congrFun h 1
  rw [hfilt, card_ker_mulVec, hMrank]

/-- Exact column-factored `t = 3/2` MGF sum over all `H : Matrix (Fin m) (Fin n) (ZMod 2)`:
`∑ H, 3^(orthColsCount u v H) * 2^(n - orthColsCount u v H) = (9 * 2^(m - 2))^n`. -/
theorem mgf_sum_exact {m n : Nat} (hm : 2 ≤ m) {u v : Fin m → ZMod 2}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    (∑ H : Matrix (Fin m) (Fin n) (ZMod 2),
      3 ^ orthColsCount u v H * 2 ^ (n - orthColsCount u v H)) =
      (9 * 2 ^ (m - 2)) ^ n := by
  classical
  let w : (Fin m → ZMod 2) → Nat := fun c =>
    if dotProduct u c = 0 ∧ dotProduct v c = 0 then 3 else 2
  have hcolSum : (∑ c : Fin m → ZMod 2, w c) = 9 * 2 ^ (m - 2) := by
    let S : Finset (Fin m → ZMod 2) :=
      Finset.univ.filter fun c => dotProduct u c = 0 ∧ dotProduct v c = 0
    have hScard : S.card = 2 ^ (m - 2) := card_orth_two_distinct hm hu hv huv
    have hcompl : Sᶜ.card = 3 * 2 ^ (m - 2) := by
      have htot := Finset.card_add_card_compl S
      have hcardAll : Fintype.card (Fin m → ZMod 2) = 4 * 2 ^ (m - 2) := by
        rw [Fintype.card_pi]; simp only [ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hm2 : m = (m - 2) + 2 := by omega
        conv_lhs => rw [hm2, pow_add]
        ring
      omega
    rw [← Finset.union_compl S, Finset.sum_union disjoint_compl_right]
    have h1 : (∑ c ∈ S, w c) = 3 * S.card := by
      rw [Finset.sum_congr rfl (g := fun _ => 3) fun c hc => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc; simp [w, hc],
        Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : (∑ c ∈ Sᶜ, w c) = 2 * Sᶜ.card := by
      rw [Finset.sum_congr rfl (g := fun _ => 2) fun c hc => by
        simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp [w, hc], Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1, h2, hScard, hcompl]; ring
  have hprodEq : ∀ H : Matrix (Fin m) (Fin n) (ZMod 2),
      (∏ j : Fin n, w (fun i => H i j)) =
        3 ^ orthColsCount u v H * 2 ^ (n - orthColsCount u v H) := by
    intro H
    let J : Finset (Fin n) := Finset.univ.filter fun j =>
      dotProduct u (fun i => H i j) = 0 ∧ dotProduct v (fun i => H i j) = 0
    have hJ : J.card = orthColsCount u v H := rfl
    have hJc : Jᶜ.card = n - orthColsCount u v H := by
      have htot := Finset.card_add_card_compl J; simp only [Fintype.card_fin] at htot; omega
    rw [← Finset.union_compl J, Finset.prod_union disjoint_compl_right]
    have h1 : (∏ j ∈ J, w (fun i => H i j)) = 3 ^ J.card := by
      rw [Finset.prod_congr rfl (g := fun _ => 3) fun j hj => by
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [w, hj],
        Finset.prod_const]
    have h2 : (∏ j ∈ Jᶜ, w (fun i => H i j)) = 2 ^ Jᶜ.card := by
      rw [Finset.prod_congr rfl (g := fun _ => 2) fun j hj => by
        simp only [Finset.mem_compl, J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp [w, hj], Finset.prod_const]
    rw [h1, h2, hJ, hJc]
  let colEquiv : Matrix (Fin m) (Fin n) (ZMod 2) ≃ (Fin n → (Fin m → ZMod 2)) :=
    { toFun := fun H j i => H i j
      invFun := fun C i j => C j i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc (∑ H : Matrix (Fin m) (Fin n) (ZMod 2),
          3 ^ orthColsCount u v H * 2 ^ (n - orthColsCount u v H))
      = ∑ H : Matrix (Fin m) (Fin n) (ZMod 2), ∏ j : Fin n, w (fun i => H i j) :=
          Finset.sum_congr rfl fun H _ => (hprodEq H).symm
    _ = ∑ C : Fin n → (Fin m → ZMod 2), ∏ j : Fin n, w (C j) :=
          Fintype.sum_equiv colEquiv _ _ fun _ => rfl
    _ = ∏ _j : Fin n, ∑ c : Fin m → ZMod 2, w c := (Fintype.prod_sum fun _ c => w c).symm
    _ = (9 * 2 ^ (m - 2)) ^ n := by
          simp [hcolSum]

/-- Cubed pure-`Nat` MGF Markov bound for a fixed distinct nonzero pair `(u, v)`:
`B_{u,v} ^ 3 * 256 ^ n ≤ 243 ^ n * (2 ^ (m * n)) ^ 3`. -/
theorem mgf_markov_pair_bound {m n : Nat} (hm : 2 ≤ m) {u v : Fin m → ZMod 2}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    (Finset.univ.filter fun H : Matrix (Fin m) (Fin n) (ZMod 2) =>
      n ≤ 3 * orthColsCount u v H).card ^ 3 * 256 ^ n ≤
      243 ^ n * (2 ^ (m * n)) ^ 3 := by
  classical
  set B := Finset.univ.filter fun H : Matrix (Fin m) (Fin n) (ZMod 2) =>
    n ≤ 3 * orthColsCount u v H
  let W : Matrix (Fin m) (Fin n) (ZMod 2) → Nat :=
    fun H => 3 ^ orthColsCount u v H * 2 ^ (n - orthColsCount u v H)
  by_cases hne : B.Nonempty
  · rcases Finset.exists_min_image B W hne with ⟨H0, hH0B, hH0min⟩
    have hH0cond : n ≤ 3 * orthColsCount u v H0 := (Finset.mem_filter.1 hH0B).2
    have hkLe : orthColsCount u v H0 ≤ n := by
      unfold orthColsCount
      exact (Finset.card_le_univ _).trans (by simp)
    have hW0cube : 12 ^ n ≤ (W H0) ^ 3 := by
      set k := orthColsCount u v H0; set d := 3 * k - n
      have h3k : 3 * k = n + d := by omega
      have h3nk : 3 * (n - k) = 2 * n - d := by omega
      have hd2n : d ≤ 2 * n := by omega
      have hstep : (W H0) ^ 3 = 3 ^ (3 * k) * 2 ^ (3 * (n - k)) := by
        dsimp only [W]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 3, mul_comm (n - k) 3]
      rw [hstep, h3k, h3nk, pow_add]
      calc 12 ^ n = 3 ^ n * 2 ^ (2 * n) := by rw [pow_mul, ← mul_pow]; norm_num
        _ = (3 ^ n * 2 ^ d) * 2 ^ (2 * n - d) := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hd2n]
        _ ≤ (3 ^ n * 3 ^ d) * 2 ^ (2 * n - d) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d))
    have hsumLe : B.card * W H0 ≤ (9 * 2 ^ (m - 2)) ^ n :=
      (by rw [Finset.sum_const, smul_eq_mul] : B.card * W H0 = ∑ _H ∈ B, W H0).trans_le
        ((Finset.sum_le_sum fun H hH => hH0min H hH).trans
          ((Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans_eq (mgf_sum_exact hm hu hv huv)))
    have hcube : B.card ^ 3 * 12 ^ n ≤ ((9 * 2 ^ (m - 2)) ^ n) ^ 3 :=
      (Nat.mul_le_mul_left _ hW0cube).trans ((mul_pow _ _ _).symm.trans_le (Nat.pow_le_pow_left hsumLe 3))
    have hmul64 := Nat.mul_le_mul_right (64 ^ n) hcube
    have hLHS : B.card ^ 3 * 12 ^ n * 64 ^ n = 3 ^ n * (B.card ^ 3 * 256 ^ n) := by
      have h12 : 12 ^ n * 64 ^ n = 3 ^ n * 256 ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
      calc B.card ^ 3 * 12 ^ n * 64 ^ n = B.card ^ 3 * (12 ^ n * 64 ^ n) := by ring
        _ = 3 ^ n * (B.card ^ 3 * 256 ^ n) := by rw [h12]; ring
    have hRHS : ((9 * 2 ^ (m - 2)) ^ n) ^ 3 * 64 ^ n = 3 ^ n * (243 ^ n * (2 ^ (m * n)) ^ 3) := by
      have hpow2 : (2 ^ (m - 2)) ^ 3 * 64 = 2 ^ (3 * m) := by
        rw [← pow_mul, mul_comm (m - 2) 3]
        change 2 ^ (3 * (m - 2)) * 2 ^ 6 = 2 ^ (3 * m)
        rw [← pow_add]; congr 1; omega
      calc ((9 * 2 ^ (m - 2)) ^ n) ^ 3 * 64 ^ n
          = ((9 * 2 ^ (m - 2)) ^ 3 * 64) ^ n := by rw [← pow_mul, mul_comm n 3, pow_mul, ← mul_pow]
        _ = ((3 * 243) * 2 ^ (3 * m)) ^ n := by congr 1; rw [mul_pow, mul_assoc, hpow2]; norm_num
        _ = 3 ^ n * (243 ^ n * (2 ^ (m * n)) ^ 3) := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
              have : 3 * m * n = m * n * 3 := by ring
              rw [this]; ring
    rw [hLHS, hRHS] at hmul64
    exact Nat.le_of_mul_le_mul_left hmul64 (Nat.pow_pos (by omega))
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; simp

/-- Kernel-checked pure-`Nat` base inequalities driving `[dCM20-E5]`:
`128 * 243 ^ 100 < 256 ^ 100` (giving both existence and `2 ^ (-(n / 300))` concentration). -/
theorem dcm20_e5_nat_base_ineq :
    2 ^ 6 * 243 ^ 100 < 256 ^ 100 ∧ 128 * 243 ^ 100 < 256 ^ 100 := by
  decide

/-- Pure-`Nat` exponential inequality for all `n : Nat`:
`2 ^ (7 * (n / 100)) * 243 ^ n ≤ 256 ^ n`, and strict `<` whenever `100 ≤ n`. -/
theorem dcm20_e5_pow_ineq (n : Nat) :
    2 ^ (7 * (n / 100)) * 243 ^ n ≤ 256 ^ n := by
  set m := n / 100
  set r := n % 100
  have hnr : n = 100 * m + r := (Nat.div_add_mod n 100).symm
  have hbase : 128 * 243 ^ 100 ≤ 256 ^ 100 := Nat.le_of_lt dcm20_e5_nat_base_ineq.2
  calc 2 ^ (7 * m) * 243 ^ n
      = (2 ^ 7) ^ m * (243 ^ (100 * m) * 243 ^ r) := by
          conv_lhs => rw [hnr]
          rw [pow_mul, pow_add]
    _ = (128 * 243 ^ 100) ^ m * 243 ^ r := by
          have h27 : (2 : Nat) ^ 7 = 128 := by decide
          rw [h27, pow_mul, mul_pow]; ring
    _ ≤ (256 ^ 100) ^ m * 256 ^ r :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hbase m) (Nat.pow_le_pow_left (by omega) r)
    _ = 256 ^ n := by
          conv_rhs => rw [hnr]
          rw [← pow_mul, ← pow_add]

open Classical in
/-- **Quantitative Exponential Concentration for Random Parity-Check Matrices (`Lemma 4`, Pure-`Nat`):**
for EVERY `n : Nat` with `m = n / 100`, the number `B_all` of `m × n` matrices over `ZMod 2` that
fail to be `(m - 1)`-good satisfies `B_all ^ 3 * 2 ^ (n / 100) ≤ (2 ^ (m * n)) ^ 3`, and in fact
strictly `B_all < 2 ^ (m * n)`. -/
theorem lemma4_random_matrix_concentration_nat (n : Nat) :
    let m := n / 100
    (Finset.univ.filter fun H : Matrix (Fin m) (Fin n) (ZMod 2) =>
      ¬ IsSGood H (m - 1)).card ^ 3 * 2 ^ m ≤ (2 ^ (m * n)) ^ 3 ∧
    (Finset.univ.filter fun H : Matrix (Fin m) (Fin n) (ZMod 2) =>
      ¬ IsSGood H (m - 1)).card < 2 ^ (m * n) := by
  classical
  dsimp only
  set m := n / 100
  set BadAll := Finset.univ.filter fun H : Matrix (Fin m) (Fin n) (ZMod 2) => ¬ IsSGood H (m - 1)
  by_cases hm : 2 ≤ m
  · let Pairs : Finset ((Fin m → ZMod 2) × (Fin m → ZMod 2)) :=
      Finset.univ.filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2
    let BadPair : (Fin m → ZMod 2) × (Fin m → ZMod 2) → Finset (Matrix (Fin m) (Fin n) (ZMod 2)) :=
      fun p => Finset.univ.filter fun H => n ≤ 3 * orthColsCount p.1 p.2 H
    have hcover : BadAll ⊆ Pairs.biUnion BadPair := fun H hH => by
      rcases not_isSGood_imp_exists_orth_pair hm (Finset.mem_filter.1 hH).2 with ⟨u, v, hu, hv, huv, hc⟩
      exact Finset.mem_biUnion.2 ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, hu, hv, huv⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩⟩
    have hPairsCard : Pairs.card ≤ 2 ^ (2 * m) := by
      calc Pairs.card ≤ (Finset.univ : Finset ((Fin m → ZMod 2) × (Fin m → ZMod 2))).card :=
            Finset.card_le_univ _
        _ = 2 ^ m * 2 ^ m := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi]; simp [ZMod.card]
        _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
    have hconc : BadAll.card ^ 3 * 2 ^ m ≤ (2 ^ (m * n)) ^ 3 := by
      by_cases hPne : Pairs.Nonempty
      · rcases Finset.exists_max_image Pairs (fun p => (BadPair p).card) hPne with ⟨p0, hp0, hp0max⟩
        have hBadLe : BadAll.card ≤ 2 ^ (2 * m) * (BadPair p0).card :=
          (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans
            ((Finset.sum_le_sum fun p hp => hp0max p hp).trans (by
              rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hPairsCard)))
        have hp0s := (Finset.mem_filter.1 hp0).2
        have hpairBd := mgf_markov_pair_bound (n := n) hm hp0s.1 hp0s.2.1 hp0s.2.2
        have hmul256 : BadAll.card ^ 3 * 2 ^ m * 256 ^ n ≤ 256 ^ n * (2 ^ (m * n)) ^ 3 := by
          calc BadAll.card ^ 3 * 2 ^ m * 256 ^ n
              ≤ (2 ^ (2 * m) * (BadPair p0).card) ^ 3 * 2 ^ m * 256 ^ n :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBadLe 3))
            _ = 2 ^ (7 * m) * ((BadPair p0).card ^ 3 * 256 ^ n) := by
                  rw [mul_pow, ← pow_mul]
                  have h61 : 2 ^ (2 * m * 3) * 2 ^ m = 2 ^ (7 * m) := by rw [← pow_add]; congr 1; ring
                  calc 2 ^ (2 * m * 3) * (BadPair p0).card ^ 3 * 2 ^ m * 256 ^ n
                      = (2 ^ (2 * m * 3) * 2 ^ m) * ((BadPair p0).card ^ 3 * 256 ^ n) := by ring
                    _ = 2 ^ (7 * m) * ((BadPair p0).card ^ 3 * 256 ^ n) := by rw [h61]
            _ ≤ 2 ^ (7 * m) * (243 ^ n * (2 ^ (m * n)) ^ 3) := Nat.mul_le_mul_left _ hpairBd
            _ = (2 ^ (7 * m) * 243 ^ n) * (2 ^ (m * n)) ^ 3 := by ring
            _ ≤ 256 ^ n * (2 ^ (m * n)) ^ 3 := Nat.mul_le_mul_right _ (dcm20_e5_pow_ineq n)
        have hmul256' : 256 ^ n * (BadAll.card ^ 3 * 2 ^ m) ≤ 256 ^ n * (2 ^ (m * n)) ^ 3 := by
          rw [mul_comm (256 ^ n)]; exact hmul256
        exact Nat.le_of_mul_le_mul_left hmul256' (Nat.pow_pos (by omega))
      · rw [Finset.not_nonempty_iff_eq_empty.1 hPne, Finset.biUnion_empty] at hcover
        simp [Finset.subset_empty.1 hcover]
    refine ⟨hconc, ?_⟩
    by_contra hge; push Not at hge
    have h2m : 2 ≤ 2 ^ m := (by decide : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have hpos : 0 < (2 ^ (m * n)) ^ 3 := Nat.pow_pos (Nat.pow_pos (by omega))
    have hstrict : (2 ^ (m * n)) ^ 3 < BadAll.card ^ 3 * 2 ^ m :=
      (by omega : (2 ^ (m * n)) ^ 3 < (2 ^ (m * n)) ^ 3 * 2).trans_le
        (Nat.mul_le_mul (Nat.pow_le_pow_left hge 3) h2m)
    omega
  · have hBemp : BadAll = ∅ := by
      ext H; simp only [BadAll, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_not]
      have htriv : m - 1 = 0 := by omega
      rw [htriv]; intro _ _; exact Nat.zero_le _
    rw [hBemp, Finset.card_empty]
    exact ⟨by simp, Nat.pow_pos (by omega)⟩

open Classical in
/-- **Rational Failure-Probability Corollary of `Lemma 4`:**
the cubed failure fraction of a uniformly random `m × n` parity-check matrix (`m = n / 100`)
is at most `(2 : ℚ)⁻¹ ^ (n / 100)`. -/
theorem lemma4_failure_prob_cubed_le (n : Nat) :
    let m := n / 100
    (((Finset.univ.filter fun H : Matrix (Fin m) (Fin n) (ZMod 2) =>
        ¬ IsSGood H (m - 1)).card : ℚ) / (2 ^ (m * n) : ℚ)) ^ 3 ≤ (2 : ℚ)⁻¹ ^ m := by
  classical
  dsimp only
  set m := n / 100
  have hnat := (lemma4_random_matrix_concentration_nat n).1
  have hq :
      (((Finset.univ.filter fun H : Matrix (Fin m) (Fin n) (ZMod 2) =>
          ¬ IsSGood H (m - 1)).card : ℚ) ^ 3) * (2 ^ m : ℚ) ≤ ((2 ^ (m * n) : ℚ)) ^ 3 := by
    exact_mod_cast hnat
  have hden : (0 : ℚ) < ((2 ^ (m * n) : ℚ)) ^ 3 := by positivity
  have h2m : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  rw [div_pow, inv_pow, div_le_iff₀ hden, mul_comm (2 ^ m : ℚ)⁻¹, ← div_eq_mul_inv, le_div_iff₀ h2m]
  exact hq

/-- **`Lemma 4` (`dCM20` / Duriš et al. 2004 — Existence of `(n / 100 - 1)`-Good Parity Matrices):**
for EVERY `n : Nat`, there exists a parity-check matrix `H : Matrix (Fin (n / 100)) (Fin n) (ZMod 2)`
that is `(n / 100 - 1)`-good. -/
theorem lemma4_exists_good_parity_matrix (n : Nat) :
    ∃ H : Matrix (Fin (n / 100)) (Fin n) (ZMod 2), IsSGood H (n / 100 - 1) := by
  classical
  set m := n / 100
  have hlt := (lemma4_random_matrix_concentration_nat n).2
  have htot : (Finset.univ : Finset (Matrix (Fin m) (Fin n) (ZMod 2))).card = 2 ^ (m * n) := by
    rw [Finset.card_univ]
    change Fintype.card (Fin m → Fin n → ZMod 2) = 2 ^ (m * n)
    rw [Fintype.card_pi]
    simp [Fintype.card_pi, ZMod.card, ← pow_mul, mul_comm]
  by_contra hall
  push Not at hall
  have hEq : (Finset.univ.filter fun H : Matrix (Fin m) (Fin n) (ZMod 2) => ¬ IsSGood H (m - 1)) =
      Finset.univ := by
    ext H; simp [hall H]
  rw [hEq, htot] at hlt
  exact Nat.lt_irrefl _ hlt

/-! ## Section 4: Partition Splitting, `Lemma 5`, and Exact `d-DNNF` Lower Bound (`Theorem 3`) -/

/-- Membership in `r.X2` whenever an index is outside `r.X1`. -/
theorem mem_X2_of_not_mem_X1 {n : Nat} (r : CombRect n) {k : Fin n} (hk : k ∉ r.X1) :
    k ∈ r.X2 := by
  have huniv : k ∈ r.X1 ∪ r.X2 := by rw [r.union_eq]; exact Finset.mem_univ k
  rcases Finset.mem_union.1 huniv with h1 | h2
  · exact absurd h1 hk
  · exact h2

/-- Bijection `(Fin n → Bool) ≃ (r.X1 → Bool) × (r.X2 → Bool)` induced by a rectangle's partition. -/
def combSplitEquiv {n : Nat} (r : CombRect n) :
    (Fin n → Bool) ≃ (r.X1 → Bool) × (r.X2 → Bool) where
  toFun x := (fun i => x i.val, fun j => x j.val)
  invFun ab k := if h : k ∈ r.X1 then ab.1 ⟨k, h⟩ else ab.2 ⟨k, mem_X2_of_not_mem_X1 r h⟩
  left_inv x := by
    funext k
    by_cases h : k ∈ r.X1 <;> simp [h]
  right_inv ab := by
    rcases ab with ⟨a, b⟩
    ext i
    · simp [i.prop]
    · have hni : i.val ∉ r.X1 := Finset.disjoint_right.1 r.disj i.prop
      simp [hni]

/-- Recombine assignments `a : r.X1 → Bool` and `b : r.X2 → Bool` into a full assignment
`Fin n → Bool`. -/
def mergeRect {n : Nat} (r : CombRect n) (a : r.X1 → Bool) (b : r.X2 → Bool) : Fin n → Bool :=
  (combSplitEquiv r).symm (a, b)

/-- Restricting `mergeRect r a b` to `r.X1` recovers `a`. -/
theorem mergeRect_X1 {n : Nat} (r : CombRect n) (a : r.X1 → Bool) (b : r.X2 → Bool) (i : r.X1) :
    mergeRect r a b i.val = a i := by
  simp [mergeRect, combSplitEquiv, i.prop]

/-- Restricting `mergeRect r a b` to `r.X2` recovers `b`. -/
theorem mergeRect_X2 {n : Nat} (r : CombRect n) (a : r.X1 → Bool) (b : r.X2 → Bool) (j : r.X2) :
    mergeRect r a b j.val = b j := by
  have hnj : j.val ∉ r.X1 := Finset.disjoint_right.1 r.disj j.prop
  simp [mergeRect, combSplitEquiv, hnj]

/-- Induced `X1`-factor predicate of `r` on `r.X1 → Bool`. -/
def rho1Sub {n : Nat} (r : CombRect n) (a : r.X1 → Bool) : Bool :=
  r.rho1 (mergeRect r a (fun _ => false))

/-- Induced `X2`-factor predicate of `r` on `r.X2 → Bool`. -/
def rho2Sub {n : Nat} (r : CombRect n) (b : r.X2 → Bool) : Bool :=
  r.rho2 (mergeRect r (fun _ => false) b)

/-- `r.rho1 (mergeRect r a b) = rho1Sub r a` (independent of `b`). -/
theorem rho1_mergeRect {n : Nat} (r : CombRect n) (a : r.X1 → Bool) (b : r.X2 → Bool) :
    r.rho1 (mergeRect r a b) = rho1Sub r a := by
  apply r.dep1
  intro k hk
  rw [mergeRect_X1 r a b ⟨k, hk⟩, mergeRect_X1 r a (fun _ => false) ⟨k, hk⟩]

/-- `r.rho2 (mergeRect r a b) = rho2Sub r b` (independent of `a`). -/
theorem rho2_mergeRect {n : Nat} (r : CombRect n) (a : r.X1 → Bool) (b : r.X2 → Bool) :
    r.rho2 (mergeRect r a b) = rho2Sub r b := by
  apply r.dep2
  intro k hk
  rw [mergeRect_X2 r a b ⟨k, hk⟩, mergeRect_X2 r (fun _ => false) b ⟨k, hk⟩]

/-- Left satisfying set `A₀(r) = ρ₁⁻¹(1) ⊆ (r.X1 → Bool)`. -/
def rectA0 {n : Nat} (r : CombRect n) : Finset (r.X1 → Bool) :=
  Finset.univ.filter fun a => rho1Sub r a = true

/-- Right satisfying set `B₀(r) = ρ₂⁻¹(1) ⊆ (r.X2 → Bool)`. -/
def rectB0 {n : Nat} (r : CombRect n) : Finset (r.X2 → Bool) :=
  Finset.univ.filter fun b => rho2Sub r b = true

/-- Exact product characterization of `r.eval (mergeRect r a b)`. -/
theorem rect_eval_mergeRect_iff {n : Nat} (r : CombRect n) (a : r.X1 → Bool) (b : r.X2 → Bool) :
    r.eval (mergeRect r a b) = true ↔ a ∈ rectA0 r ∧ b ∈ rectB0 r := by
  simp [CombRect.eval, rho1_mergeRect, rho2_mergeRect, rectA0, rectB0]

/-- Exact model count of any combinatorial rectangle `r`: `|r⁻¹(1)| = |A₀(r)| · |B₀(r)|`. -/
theorem rect_modelCount_eq_mul {n : Nat} (r : CombRect n) :
    modelCount r.eval = (rectA0 r).card * (rectB0 r).card := by
  unfold modelCount modelSet
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => combSplitEquiv r x) ?_ ?_ ?_
  · intro x hx
    have hx' : r.eval x = true := (Finset.mem_filter.1 hx).2
    have hmerge : mergeRect r (combSplitEquiv r x).1 (combSplitEquiv r x).2 = x :=
      (combSplitEquiv r).symm_apply_apply x
    rw [← hmerge] at hx'
    exact Finset.mem_product.2 ((rect_eval_mergeRect_iff r _ _).1 hx')
  · intro x₁ _ x₂ _ h; exact (combSplitEquiv r).injective h
  · intro ab hab
    rcases Finset.mem_product.1 hab with ⟨ha, hb⟩
    refine ⟨mergeRect r ab.1 ab.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (rect_eval_mergeRect_iff r ab.1 ab.2).2 ⟨ha, hb⟩
    · exact (combSplitEquiv r).apply_symm_apply ab

/-- Construct the sub-rectangle `1_A ∧ 1_B` sharing `r`'s partition `(r.X1, r.X2)`. -/
def mkSubRect {n : Nat} (r : CombRect n) (A : Finset (r.X1 → Bool))
    (B : Finset (r.X2 → Bool)) : CombRect n where
  X1 := r.X1
  X2 := r.X2
  disj := r.disj
  union_eq := r.union_eq
  rho1 := fun x => decide ((fun i : r.X1 => x i.val) ∈ A)
  rho2 := fun x => decide ((fun j : r.X2 => x j.val) ∈ B)
  dep1 := fun x y hxy => by
    dsimp only
    have hfun : (fun i : r.X1 => x i.val) = (fun i : r.X1 => y i.val) :=
      funext fun i => hxy i.val i.prop
    rw [hfun]
  dep2 := fun x y hxy => by
    dsimp only
    have hfun : (fun j : r.X2 => x j.val) = (fun j : r.X2 => y j.val) :=
      funext fun j => hxy j.val j.prop
    rw [hfun]

/-- Exact evaluation of `mkSubRect r A B` on `mergeRect r a b`. -/
theorem mkSubRect_eval_mergeRect_iff {n : Nat} (r : CombRect n)
    (A : Finset (r.X1 → Bool)) (B : Finset (r.X2 → Bool))
    (a : r.X1 → Bool) (b : r.X2 → Bool) :
    (mkSubRect r A B).eval (mergeRect r a b) = true ↔ a ∈ A ∧ b ∈ B := by
  have h1 : (fun i : r.X1 => mergeRect r a b i.val) = a := funext fun i => mergeRect_X1 r a b i
  have h2 : (fun j : r.X2 => mergeRect r a b j.val) = b := funext fun j => mergeRect_X2 r a b j
  simp [mkSubRect, CombRect.eval, h1, h2]

/-- Exact model count of `mkSubRect r A B`: `|A| · |B|`. -/
theorem mkSubRect_modelCount {n : Nat} (r : CombRect n)
    (A : Finset (r.X1 → Bool)) (B : Finset (r.X2 → Bool)) :
    modelCount (mkSubRect r A B).eval = A.card * B.card := by
  unfold modelCount modelSet
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => combSplitEquiv r x) ?_ ?_ ?_
  · intro x hx
    have hx' : (mkSubRect r A B).eval x = true := (Finset.mem_filter.1 hx).2
    have hmerge : mergeRect r (combSplitEquiv r x).1 (combSplitEquiv r x).2 = x :=
      (combSplitEquiv r).symm_apply_apply x
    rw [← hmerge] at hx'
    exact Finset.mem_product.2 ((mkSubRect_eval_mergeRect_iff r A B _ _).1 hx')
  · intro x₁ _ x₂ _ h; exact (combSplitEquiv r).injective h
  · intro ab hab
    rcases Finset.mem_product.1 hab with ⟨ha, hb⟩
    refine ⟨mergeRect r ab.1 ab.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (mkSubRect_eval_mergeRect_iff r A B ab.1 ab.2).2 ⟨ha, hb⟩
    · exact (combSplitEquiv r).apply_symm_apply ab

/-- `mkSubRect r A B` inherits balance from `r`. -/
theorem mkSubRect_isBalanced {n : Nat} {r : CombRect n} (hb : r.IsBalanced)
    (A : Finset (r.X1 → Bool)) (B : Finset (r.X2 → Bool)) :
    (mkSubRect r A B).IsBalanced := hb

/-- Column-submatrix `H₁` of `H` indexed by `r.X1`. -/
def leftSubmatrix {m n : Nat} (r : CombRect n)
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) : Matrix (Fin m) r.X1 (ZMod 2) :=
  H.submatrix id (fun i => i.val)

/-- Column-submatrix `H₂` of `H` indexed by `r.X2`. -/
def rightSubmatrix {m n : Nat} (r : CombRect n)
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) : Matrix (Fin m) r.X2 (ZMod 2) :=
  H.submatrix id (fun j => j.val)

/-- Partition splitting of matrix-vector multiplication:
`H (mergeRect r a b) = H₁ a + H₂ b`. -/
theorem mulVec_mergeRect_eq_add {m n : Nat} (r : CombRect n)
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (a : r.X1 → Bool) (b : r.X2 → Bool) :
    H.mulVec (fun k => b2z (mergeRect r a b k)) =
      (leftSubmatrix r H).mulVec (fun i => b2z (a i)) +
        (rightSubmatrix r H).mulVec (fun j => b2z (b j)) := by
  ext p
  change (∑ k : Fin n, H p k * b2z (mergeRect r a b k)) =
    (∑ i : r.X1, H p i.val * b2z (a i)) + (∑ j : r.X2, H p j.val * b2z (b j))
  have hsum : (∑ k : Fin n, H p k * b2z (mergeRect r a b k)) =
      (∑ k ∈ r.X1, H p k * b2z (mergeRect r a b k)) +
        (∑ k ∈ r.X2, H p k * b2z (mergeRect r a b k)) := by
    rw [← Finset.sum_union r.disj, r.union_eq]
  rw [hsum]
  congr 1
  · rw [← Finset.sum_attach r.X1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mergeRect_X1 r a b i]
  · rw [← Finset.sum_attach r.X2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mergeRect_X2 r a b j]

/-- Exact characterization of `codeFn H (mergeRect r a b) = true` as syndrome equality `H₁ a = H₂ b`. -/
theorem codeFn_mergeRect_iff {m n : Nat} (r : CombRect n)
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (a : r.X1 → Bool) (b : r.X2 → Bool) :
    codeFn H (mergeRect r a b) = true ↔
      (leftSubmatrix r H).mulVec (fun i => b2z (a i)) =
        (rightSubmatrix r H).mulVec (fun j => b2z (b j)) := by
  rw [codeFn_eq_true_iff, mulVec_mergeRect_eq_add, zmod2_vec_add_eq_zero_iff]

/-- Auxiliary cardinality bound for a Boolean set mapped into a single affine fiber of `A`. -/
private theorem card_le_two_pow_sub_of_const_mulVec {m : Nat} {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix (Fin m) α (ZMod 2)) (S : Finset (α → Bool)) (w : Fin m → ZMod 2) {s : Nat}
    (hs : s ≤ A.rank) (hconst : ∀ a ∈ S, A.mulVec (fun i => b2z (a i)) = w) :
    S.card ≤ 2 ^ (Fintype.card α - s) := by
  classical
  have hinj : S.card ≤ (Finset.univ.filter fun y : α → ZMod 2 => A.mulVec y = w).card := by
    refine Finset.card_le_card_of_injOn (fun a i => b2z (a i))
      (fun a ha => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hconst a ha⟩))
      (fun a₁ _ a₂ _ h => funext fun i => by simpa [z2b_b2z] using congrArg z2b (congrFun h i))
  exact hinj.trans ((card_fiber_mulVec_le A w).trans
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left hs _)))

/-- **`Lemma 5` (`dCM20` / Duriš et al. 2004 — Balanced Entailing Rectangles of `s`-Good Codes):**
if `H` is `s`-good, `r` is balanced, and `r ≤ codeFn H`, then `modelCount r.eval ≤ 2 ^ (n - 2 * s)`. -/
theorem lemma5_balanced_rect_entailing_code {m n s : Nat}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (hgood : IsSGood H s)
    {r : CombRect n} (hbal : r.IsBalanced)
    (hent : ∀ x : Fin n → Bool, r.eval x = true → codeFn H x = true) :
    modelCount r.eval ≤ 2 ^ (n - 2 * s) := by
  rw [rect_modelCount_eq_mul]
  by_cases hne : (rectA0 r).Nonempty ∧ (rectB0 r).Nonempty
  · rcases hne with ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩
    have hrk1 : s ≤ (leftSubmatrix r H).rank := hgood r.X1 hbal.1
    have hrk2 : s ≤ (rightSubmatrix r H).rank := hgood r.X2 (r.isBalanced_X2 hbal).1
    have hs1 : s ≤ r.X1.card := hrk1.trans (by simpa using matrix_rank_le_cols (leftSubmatrix r H))
    have hs2 : s ≤ r.X2.card := hrk2.trans (by simpa using matrix_rank_le_cols (rightSubmatrix r H))
    have hAcard : (rectA0 r).card ≤ 2 ^ (r.X1.card - s) := by
      simpa using card_le_two_pow_sub_of_const_mulVec (leftSubmatrix r H) (rectA0 r)
        ((rightSubmatrix r H).mulVec fun j => b2z (b0 j)) hrk1 fun a ha =>
          (codeFn_mergeRect_iff r H a b0).1 (hent _ ((rect_eval_mergeRect_iff r a b0).2 ⟨ha, hb0⟩))
    have hBcard : (rectB0 r).card ≤ 2 ^ (r.X2.card - s) := by
      simpa using card_le_two_pow_sub_of_const_mulVec (rightSubmatrix r H) (rectB0 r)
        ((leftSubmatrix r H).mulVec fun i => b2z (a0 i)) hrk2 fun b hb =>
          ((codeFn_mergeRect_iff r H a0 b).1 (hent _ ((rect_eval_mergeRect_iff r a0 b).2 ⟨ha0, hb⟩))).symm
    calc (rectA0 r).card * (rectB0 r).card
        ≤ 2 ^ (r.X1.card - s) * 2 ^ (r.X2.card - s) := Nat.mul_le_mul hAcard hBcard
      _ = 2 ^ ((r.X1.card - s) + (r.X2.card - s)) := (pow_add _ _ _).symm
      _ = 2 ^ (n - 2 * s) := by congr 1; have := r.card_X1_add_X2; omega
  · rcases not_and_or.1 hne with hA | hB
    · rw [Finset.not_nonempty_iff_eq_empty.1 hA]; simp
    · rw [Finset.not_nonempty_iff_eq_empty.1 hB]; simp

/-- Auxiliary exponent inequality relating `2 ^ (n - 2 * (m - 1)) * 2 ^ m` to `4 * 2 ^ (n - m)`
for `m = n / 100`. -/
theorem code_exp_cancel_le (n : Nat) :
    let m := n / 100
    2 ^ (n - 2 * (m - 1)) * 2 ^ m ≤ 4 * 2 ^ (n - m) := by
  dsimp only
  set m := n / 100
  have h4 : (4 : Nat) * 2 ^ (n - m) = 2 ^ (n - m + 2) := by
    rw [pow_add]; ring
  rw [← pow_add, h4]
  apply Nat.pow_le_pow_right (by omega)
  omega

/-- **`Theorem 3` (`dCM20` / Exact `d-DNNF` Lower Bound for `(n / 100 - 1)`-Good Linear Codes):**
for every `n ≥ 2` and every `(n / 100 - 1)`-good parity-check matrix
`H : Matrix (Fin (n / 100)) (Fin n) (ZMod 2)`, every `DM02.IsDDNNF` `D` computing `codeFn H`
satisfies `2 ^ (n / 100) ≤ 4 * D.edgeSize`. -/
theorem theorem3_exact_ddnnf_code_lb {n : Nat} (hn : 2 ≤ n)
    {H : Matrix (Fin (n / 100)) (Fin n) (ZMod 2)} (hgood : IsSGood H (n / 100 - 1))
    {D : NNF n} (hD : IsDDNNF D) (heq : ∀ x : Fin n → Bool, evalNNF D x = codeFn H x) :
    2 ^ (n / 100) ≤ 4 * D.edgeSize := by
  let m := n / 100
  rcases theorem1_ddnnf_rect_cover hn hD with ⟨R, hcov, hlen⟩
  have hstrong0 : IsStrongApprox (codeFn H) (evalNNF D) 0 := by
    unfold IsStrongApprox
    have hdiff0 : diffCount (codeFn H) (evalNNF D) = 0 := by
      unfold diffCount; rw [Finset.card_eq_zero]; ext x; simp [heq x]
    simp [hdiff0]
  have hdisc : ∀ r ∈ R, signedDiscInt (codeFn H) r ≤ (2 ^ (n - 2 * (m - 1)) : Int) := by
    intro r hr
    have hent : ∀ x, r.eval x = true → codeFn H x = true := fun x hrx => by
      rw [← heq x, hcov.1.1 x]; exact List.any_eq_true.2 ⟨r, hr, hrx⟩
    have hfp0 : fpCount (codeFn H) r = 0 := by
      unfold fpCount; rw [Finset.card_eq_zero]; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro hrx hfx; simp [hent x hrx] at hfx
    have htpEq : tpCount (codeFn H) r = modelCount r.eval := by
      unfold tpCount modelCount modelSet; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]; exact hent x
    unfold signedDiscInt; rw [hfp0, htpEq]
    have h5I : (modelCount r.eval : Int) ≤ (2 ^ (n - 2 * (m - 1)) : Int) := by
      exact_mod_cast lemma5_balanced_rect_entailing_code hgood (hcov.2 r hr) hent
    omega
  have h3 := lemma3_strong_approx_cover_lb hstrong0 hcov.1 hdisc
  have hnat : modelCount (codeFn H) ≤ R.length * 2 ^ (n - 2 * (m - 1)) := by
    have hq : (modelCount (codeFn H) : ℚ) ≤ (R.length : ℚ) * (2 ^ (n - 2 * (m - 1)) : ℚ) := by
      simpa using h3
    exact_mod_cast hq
  have htot : 2 ^ (n - m) ≤ D.edgeSize * 2 ^ (n - 2 * (m - 1)) :=
    (codeFn_modelCount_ge H).trans (hnat.trans (Nat.mul_le_mul_right _ hlen))
  have hcancel : 2 ^ (n - 2 * (m - 1)) * 2 ^ m ≤ 2 ^ (n - 2 * (m - 1)) * (4 * D.edgeSize) := by
    calc 2 ^ (n - 2 * (m - 1)) * 2 ^ m ≤ 4 * 2 ^ (n - m) := code_exp_cancel_le n
      _ ≤ 4 * (D.edgeSize * 2 ^ (n - 2 * (m - 1))) := Nat.mul_le_mul_left 4 htot
      _ = 2 ^ (n - 2 * (m - 1)) * (4 * D.edgeSize) := by ring
  exact Nat.le_of_mul_le_mul_left hcancel (Nat.pow_pos (by omega))

/-- **Existential Form of `Theorem 3` (with `[dCM20-E5b]` Non-Vacuity Guard `n ≥ 300`):**
for every `n ≥ 300`, there exists a linear-code characteristic function `f` whose every exact
`DM02.IsDDNNF` `D` satisfies `2 ^ (n / 100) ≤ 4 * D.edgeSize` (where `2 ^ (n / 100) / 4 ≥ 2`). -/
theorem theorem3_exists_hard_exact_code {n : Nat} (hn : 300 ≤ n) :
    ∃ f : (Fin n → Bool) → Bool,
      2 ≤ 2 ^ (n / 100 - 2) ∧
      ∀ D : NNF n, IsDDNNF D → (∀ x, evalNNF D x = f x) → 2 ^ (n / 100) ≤ 4 * D.edgeSize := by
  rcases lemma4_exists_good_parity_matrix n with ⟨H, hgood⟩
  refine ⟨codeFn H, ?_, fun D hD heq => theorem3_exact_ddnnf_code_lb (by omega) hgood hD heq⟩
  calc 2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ (n / 100 - 2) := Nat.pow_le_pow_right (by omega) (by omega)

/-! ## Section 5: Iterative Core Extraction (`Defs 3–4`, `Claims 1–4`) & 2× Stronger `Lemma 6` -/

/-- **Definition 3 (`dCM20` — Core Rectangle of `r` w.r.t. `f`):**
`rCore` is a core rectangle of `r` w.r.t. `f` if it shares `r`'s partition `(r.X1, r.X2)`,
satisfies `rCore ≤ r ∧ rCore ≤ f`, and maximizes `modelCount rCore.eval` among all such
same-partition rectangles. -/
def IsCoreRect {n : Nat} (f : (Fin n → Bool) → Bool) (r rCore : CombRect n) : Prop :=
  rCore.X1 = r.X1 ∧
  rCore.X2 = r.X2 ∧
  (∀ x : Fin n → Bool, rCore.eval x = true → r.eval x = true ∧ f x = true) ∧
  ∀ r' : CombRect n,
    r'.X1 = r.X1 → r'.X2 = r.X2 →
    (∀ x : Fin n → Bool, r'.eval x = true → r.eval x = true ∧ f x = true) →
    modelCount r'.eval ≤ modelCount rCore.eval

/-- Validity of a candidate core pair `(A, B)` inside `S1 × S2` for `f` on `r`'s partition. -/
def IsValidCorePair {n : Nat} (r : CombRect n) (f : (Fin n → Bool) → Bool)
    (S1 : Finset (r.X1 → Bool)) (S2 : Finset (r.X2 → Bool))
    (A : Finset (r.X1 → Bool)) (B : Finset (r.X2 → Bool)) : Prop :=
  A ⊆ S1 ∧ B ⊆ S2 ∧ ∀ a ∈ A, ∀ b ∈ B, f (mergeRect r a b) = true

/-- **Definition 4 (`dCM20` — Core Extraction Operator `C_f`):**
maps every `(S1, S2)` on `(r.X1, r.X2)` to a maximum-area valid core `(A, B) ⊆ S1 × S2`,
returning `(∅, ∅)` when `S1 × S2` contains no model of `f`. -/
structure CoreExtractionOp {n : Nat} (r : CombRect n) (f : (Fin n → Bool) → Bool) where
  -- Extraction map `(S1, S2) ↦ (S1', S2')`.
  extract : Finset (r.X1 → Bool) → Finset (r.X2 → Bool) →
    Finset (r.X1 → Bool) × Finset (r.X2 → Bool)
  -- Properties (a) and (b): subset inclusion and model entailment.
  valid : ∀ S1 S2, IsValidCorePair r f S1 S2 (extract S1 S2).1 (extract S1 S2).2
  -- Property (c): returns `(∅, ∅)` whenever `S1 × S2` contains no model of `f`.
  empty_of_no_model : ∀ S1 S2,
    (∀ a ∈ S1, ∀ b ∈ S2, f (mergeRect r a b) = false) → extract S1 S2 = (∅, ∅)
  -- Property (d): area maximality among all valid core pairs in `S1 × S2`.
  maximal : ∀ S1 S2 A' B',
    IsValidCorePair r f S1 S2 A' B' →
    A'.card * B'.card ≤ (extract S1 S2).1.card * (extract S1 S2).2.card

/-- Existence of a `CoreExtractionOp r f` for any rectangle `r` and Boolean function `f`. -/
theorem exists_coreExtractionOp {n : Nat} (r : CombRect n) (f : (Fin n → Bool) → Bool) :
    Nonempty (CoreExtractionOp r f) := by
  classical
  have hex : ∀ p : Finset (r.X1 → Bool) × Finset (r.X2 → Bool),
      ∃ q : Finset (r.X1 → Bool) × Finset (r.X2 → Bool),
        IsValidCorePair r f p.1 p.2 q.1 q.2 ∧
        ((∀ a ∈ p.1, ∀ b ∈ p.2, f (mergeRect r a b) = false) → q = (∅, ∅)) ∧
        (∀ A' B', IsValidCorePair r f p.1 p.2 A' B' → A'.card * B'.card ≤ q.1.card * q.2.card) := by
    intro ⟨S1, S2⟩
    by_cases hnone : ∀ a ∈ S1, ∀ b ∈ S2, f (mergeRect r a b) = false
    · refine ⟨(∅, ∅), ⟨Finset.empty_subset _, Finset.empty_subset _, fun _ ha => by simp at ha⟩,
        fun _ => rfl, ?_⟩
      intro A' B' ⟨hA', hB', hAB⟩
      by_cases hA : A'.Nonempty
      · rcases hA with ⟨a, ha⟩
        by_cases hB : B'.Nonempty
        · rcases hB with ⟨b, hb⟩
          have ht := hAB a ha b hb
          have hf := hnone a (hA' ha) b (hB' hb)
          simp [ht] at hf
        · rw [Finset.not_nonempty_iff_eq_empty.1 hB]; simp
      · rw [Finset.not_nonempty_iff_eq_empty.1 hA]; simp
    · let cands : Finset (Finset (r.X1 → Bool) × Finset (r.X2 → Bool)) :=
        (S1.powerset ×ˢ S2.powerset).filter fun q =>
          ∀ a ∈ q.1, ∀ b ∈ q.2, f (mergeRect r a b) = true
      have hne : cands.Nonempty := by
        refine ⟨(∅, ∅), Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨Finset.empty_mem_powerset _, Finset.empty_mem_powerset _⟩, fun _ ha => by simp at ha⟩⟩
      rcases Finset.exists_max_image cands (fun q => q.1.card * q.2.card) hne with ⟨q, hq, hqmax⟩
      rcases Finset.mem_filter.1 hq with ⟨hqprod, hqmod⟩
      rcases Finset.mem_product.1 hqprod with ⟨hq1, hq2⟩
      refine ⟨q, ⟨Finset.mem_powerset.1 hq1, Finset.mem_powerset.1 hq2, hqmod⟩,
        fun h => absurd h hnone, ?_⟩
      intro A' B' ⟨hA', hB', hAB⟩
      have hmem : (A', B') ∈ cands :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨Finset.mem_powerset.2 hA', Finset.mem_powerset.2 hB'⟩, hAB⟩
      exact hqmax (A', B') hmem
  choose g hg using hex
  exact ⟨{
    extract := fun S1 S2 => g (S1, S2)
    valid := fun S1 S2 => (hg (S1, S2)).1
    empty_of_no_model := fun S1 S2 => (hg (S1, S2)).2.1
    maximal := fun S1 S2 => (hg (S1, S2)).2.2
  }⟩

/-- If `op.extract S1 S2 = (A, B)` has `A = ∅` or `B = ∅`, then `S1 × S2` contains NO model of `f`
(and hence `A = ∅ ∧ B = ∅`). -/
theorem CoreExtractionOp.no_model_of_not_nonempty {n : Nat} {r : CombRect n}
    {f : (Fin n → Bool) → Bool} (op : CoreExtractionOp r f)
    {S1 : Finset (r.X1 → Bool)} {S2 : Finset (r.X2 → Bool)}
    (hnot : ¬ ((op.extract S1 S2).1.Nonempty ∧ (op.extract S1 S2).2.Nonempty)) :
    ∀ a ∈ S1, ∀ b ∈ S2, f (mergeRect r a b) = false := by
  intro a ha b hb
  cases hval : f (mergeRect r a b) with
  | false => rfl
  | true =>
    have hvalid : IsValidCorePair r f S1 S2 {a} {b} :=
      ⟨Finset.singleton_subset_iff.2 ha, Finset.singleton_subset_iff.2 hb,
        fun a' ha' b' hb' => by
          rw [Finset.mem_singleton.1 ha', Finset.mem_singleton.1 hb']; exact hval⟩
    have h1 : 1 ≤ (op.extract S1 S2).1.card * (op.extract S1 S2).2.card := by
      simpa using op.maximal S1 S2 {a} {b} hvalid
    rcases not_and_or.1 hnot with h1e | h2e
    · rw [Finset.not_nonempty_iff_eq_empty.1 h1e] at h1; simp at h1
    · rw [Finset.not_nonempty_iff_eq_empty.1 h2e] at h1; simp at h1

/-- **`Claim 1` (`dCM20` — Core Extraction Yields a Core Rectangle):**
for any `op : CoreExtractionOp r f`, letting `(A, B) := op.extract (rectA0 r) (rectB0 r)`,
`mkSubRect r A B` is a core rectangle of `r` w.r.t. `f`. -/
theorem claim1_coreOp_gives_coreRect {n : Nat} {r : CombRect n} {f : (Fin n → Bool) → Bool}
    (op : CoreExtractionOp r f) :
    let p := op.extract (rectA0 r) (rectB0 r)
    IsCoreRect f r (mkSubRect r p.1 p.2) := by
  dsimp only
  set p := op.extract (rectA0 r) (rectB0 r)
  rcases op.valid (rectA0 r) (rectB0 r) with ⟨hAsub, hBsub, hABmod⟩
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro x hx
    have hmerge : mergeRect r (combSplitEquiv r x).1 (combSplitEquiv r x).2 = x :=
      (combSplitEquiv r).symm_apply_apply x
    rw [← hmerge] at hx ⊢
    rcases (mkSubRect_eval_mergeRect_iff r p.1 p.2 _ _).1 hx with ⟨ha, hb⟩
    exact ⟨(rect_eval_mergeRect_iff r _ _).2 ⟨hAsub ha, hBsub hb⟩, hABmod _ ha _ hb⟩
  · intro r' hX1 hX2 hr'
    let A' : Finset (r.X1 → Bool) :=
      Finset.univ.filter fun a => r'.rho1 (mergeRect r a (fun _ => false)) = true
    let B' : Finset (r.X2 → Bool) :=
      Finset.univ.filter fun b => r'.rho2 (mergeRect r (fun _ => false) b) = true
    have hr'1 : ∀ a b, r'.rho1 (mergeRect r a b) = r'.rho1 (mergeRect r a (fun _ => false)) :=
      fun a b => r'.dep1 _ _ fun k hk => by
        rw [hX1] at hk; rw [mergeRect_X1 r a b ⟨k, hk⟩, mergeRect_X1 r a (fun _ => false) ⟨k, hk⟩]
    have hr'2 : ∀ a b, r'.rho2 (mergeRect r a b) = r'.rho2 (mergeRect r (fun _ => false) b) :=
      fun a b => r'.dep2 _ _ fun k hk => by
        rw [hX2] at hk; rw [mergeRect_X2 r a b ⟨k, hk⟩, mergeRect_X2 r (fun _ => false) b ⟨k, hk⟩]
    have hr'ev : ∀ a b, r'.eval (mergeRect r a b) = true ↔ a ∈ A' ∧ b ∈ B' := fun a b => by
      simp [CombRect.eval, hr'1 a b, hr'2 a b, A', B']
    have hcnt' : modelCount r'.eval = A'.card * B'.card := by
      unfold modelCount modelSet; rw [← Finset.card_product]
      refine Finset.card_bij (fun x _ => combSplitEquiv r x) ?_ (fun _ _ _ _ h => (combSplitEquiv r).injective h) ?_
      · intro x hx
        have hx' : r'.eval x = true := (Finset.mem_filter.1 hx).2
        rw [← (combSplitEquiv r).symm_apply_apply x] at hx'
        exact Finset.mem_product.2 ((hr'ev _ _).1 hx')
      · intro ab hab
        rcases Finset.mem_product.1 hab with ⟨ha, hb⟩
        exact ⟨mergeRect r ab.1 ab.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hr'ev _ _).2 ⟨ha, hb⟩⟩,
          (combSplitEquiv r).apply_symm_apply ab⟩
    rw [hcnt', mkSubRect_modelCount]
    by_cases hne : A'.Nonempty ∧ B'.Nonempty
    · rcases hne with ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩
      exact op.maximal (rectA0 r) (rectB0 r) A' B'
        ⟨fun a ha => ((rect_eval_mergeRect_iff r a b0).1 (hr' _ ((hr'ev a b0).2 ⟨ha, hb0⟩)).1).1,
         fun b hb => ((rect_eval_mergeRect_iff r a0 b).1 (hr' _ ((hr'ev a0 b).2 ⟨ha0, hb⟩)).1).2,
         fun a ha b hb => (hr' _ ((hr'ev a b).2 ⟨ha, hb⟩)).2⟩
    · rcases not_and_or.1 hne with hA | hB
      · rw [Finset.not_nonempty_iff_eq_empty.1 hA]; simp
      · rw [Finset.not_nonempty_iff_eq_empty.1 hB]; simp

/-- **`Claim 2` (`dCM20` — Off-Diagonal Quadrants Around a Maximal Linear-Code Core Are Pure
False Positives):**
for a linear code `codeFn H`, if `(A, B) = op.extract S1 S2` with `A.Nonempty ∧ B.Nonempty`,
then EVERY assignment in `(S1 \ A) × B` and EVERY assignment in `A × (S2 \ B)` evaluates
`codeFn H` to `false`. -/
theorem claim2_core_off_blocks_false_positives {m n : Nat} {r : CombRect n}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (op : CoreExtractionOp r (codeFn H))
    {S1 : Finset (r.X1 → Bool)} {S2 : Finset (r.X2 → Bool)}
    (hAne : (op.extract S1 S2).1.Nonempty) (hBne : (op.extract S1 S2).2.Nonempty) :
    (∀ a' ∈ S1 \ (op.extract S1 S2).1, ∀ b ∈ (op.extract S1 S2).2,
      codeFn H (mergeRect r a' b) = false) ∧
    (∀ a ∈ (op.extract S1 S2).1, ∀ b' ∈ S2 \ (op.extract S1 S2).2,
      codeFn H (mergeRect r a b') = false) := by
  classical
  set A := (op.extract S1 S2).1
  set B := (op.extract S1 S2).2
  rcases op.valid S1 S2 with ⟨hAsub, hBsub, hABmod⟩
  constructor
  · intro a' ha' b hb
    rcases Finset.mem_sdiff.1 ha' with ⟨ha'S, ha'nA⟩
    cases hev : codeFn H (mergeRect r a' b) with
    | false => rfl
    | true =>
      exfalso
      rcases hAne with ⟨a0, ha0⟩
      have h_a'b := (codeFn_mergeRect_iff r H a' b).1 hev
      have h_a0b := (codeFn_mergeRect_iff r H a0 b).1 (hABmod a0 ha0 b hb)
      have hvalidIns : IsValidCorePair r (codeFn H) S1 S2 (insert a' A) B := by
        refine ⟨Finset.insert_subset ha'S hAsub, hBsub, ?_⟩
        intro a ha b' hb'
        rcases Finset.mem_insert.1 ha with rfl | haA
        · have h_a0b' := (codeFn_mergeRect_iff r H a0 b').1 (hABmod a0 ha0 b' hb')
          exact (codeFn_mergeRect_iff r H a b').2 (h_a'b.trans (h_a0b.symm.trans h_a0b'))
        · exact hABmod a haA b' hb'
      have hmax := op.maximal S1 S2 (insert a' A) B hvalidIns
      rw [Finset.card_insert_of_notMem ha'nA] at hmax
      have hBpos : 0 < B.card := Finset.card_pos.2 hBne
      nlinarith
  · intro a ha b' hb'
    rcases Finset.mem_sdiff.1 hb' with ⟨hb'S, hb'nB⟩
    cases hev : codeFn H (mergeRect r a b') with
    | false => rfl
    | true =>
      exfalso
      rcases hBne with ⟨b0, hb0⟩
      have h_ab' := (codeFn_mergeRect_iff r H a b').1 hev
      have h_ab0 := (codeFn_mergeRect_iff r H a b0).1 (hABmod a ha b0 hb0)
      have hvalidIns : IsValidCorePair r (codeFn H) S1 S2 A (insert b' B) := by
        refine ⟨hAsub, Finset.insert_subset hb'S hBsub, ?_⟩
        intro a' ha' b hb
        rcases Finset.mem_insert.1 hb with rfl | hbB
        · have h_a'b0 := (codeFn_mergeRect_iff r H a' b0).1 (hABmod a' ha' b0 hb0)
          exact (codeFn_mergeRect_iff r H a' b).2 (h_a'b0.trans (h_ab0.symm.trans h_ab'))
        · exact hABmod a' ha' b hbB
      have hmax := op.maximal S1 S2 A (insert b' B) hvalidIns
      rw [Finset.card_insert_of_notMem hb'nB] at hmax
      have hApos : 0 < A.card := Finset.card_pos.2 hAne
      nlinarith

/-- Strict cardinality decrease `(S1 \ A).card + (S2 \ B).card < S1.card + S2.card` when `A ⊆ S1`
is nonempty. -/
private theorem card_sdiff_add_lt {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S1 A : Finset α} {S2 B : Finset β} (hA : A ⊆ S1) (hAne : A.Nonempty) :
    (S1 \ A).card + (S2 \ B).card < S1.card + S2.card := by
  have h1 : (S1 \ A).card < S1.card := by
    rw [Finset.card_sdiff_of_subset hA]
    have hpos := Finset.card_pos.2 hAne; have hle := Finset.card_le_card hA; omega
  have h2 : (S2 \ B).card ≤ S2.card := Finset.card_le_card Finset.sdiff_subset
  omega

/-- Iterative maximal core extraction sequence `((A₁, B₁), …, (A_l, B_l))` starting from `(S1, S2)`,
terminating cleanly by strict decrease of `S1.card + S2.card`. -/
def iterCores {n : Nat} {r : CombRect n} {f : (Fin n → Bool) → Bool}
    (op : CoreExtractionOp r f) (S1 : Finset (r.X1 → Bool)) (S2 : Finset (r.X2 → Bool)) :
    List (Finset (r.X1 → Bool) × Finset (r.X2 → Bool)) :=
  let p := op.extract S1 S2
  if h : p.1.Nonempty ∧ p.2.Nonempty then
    have _hlt : (S1 \ p.1).card + (S2 \ p.2).card < S1.card + S2.card :=
      card_sdiff_add_lt (op.valid S1 S2).1 h.1
    p :: iterCores op (S1 \ p.1) (S2 \ p.2)
  else
    []
termination_by S1.card + S2.card

/-- True positives of `f` inside product subset `S1 × S2`. -/
def subTP {n : Nat} (r : CombRect n) (f : (Fin n → Bool) → Bool)
    (S1 : Finset (r.X1 → Bool)) (S2 : Finset (r.X2 → Bool)) : Nat :=
  ((S1 ×ˢ S2).filter fun ab => f (mergeRect r ab.1 ab.2) = true).card

/-- False positives of `f` inside product subset `S1 × S2`. -/
def subFP {n : Nat} (r : CombRect n) (f : (Fin n → Bool) → Bool)
    (S1 : Finset (r.X1 → Bool)) (S2 : Finset (r.X2 → Bool)) : Nat :=
  ((S1 ×ˢ S2).filter fun ab => f (mergeRect r ab.1 ab.2) = false).card

/-- Exact correspondence between `subTP r f (rectA0 r) (rectB0 r)` and `tpCount f r`. -/
theorem subTP_eq_tpCount {n : Nat} (r : CombRect n) (f : (Fin n → Bool) → Bool) :
    subTP r f (rectA0 r) (rectB0 r) = tpCount f r := by
  unfold subTP tpCount
  refine Finset.card_bij (fun ab _ => mergeRect r ab.1 ab.2) ?_ ?_ ?_
  · intro ab hab
    rcases Finset.mem_filter.1 hab with ⟨hprod, hf⟩
    rcases Finset.mem_product.1 hprod with ⟨ha, hb⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (rect_eval_mergeRect_iff r ab.1 ab.2).2 ⟨ha, hb⟩, hf⟩
  · intro ab₁ _ ab₂ _ h; exact (combSplitEquiv r).symm.injective h
  · intro x hx
    rcases Finset.mem_filter.1 hx with ⟨_, hr, hf⟩
    have hmerge : mergeRect r (combSplitEquiv r x).1 (combSplitEquiv r x).2 = x :=
      (combSplitEquiv r).symm_apply_apply x
    rw [← hmerge] at hr hf
    rcases (rect_eval_mergeRect_iff r _ _).1 hr with ⟨ha, hb⟩
    exact ⟨combSplitEquiv r x, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hf⟩, hmerge⟩

/-- Exact correspondence between `subFP r f (rectA0 r) (rectB0 r)` and `fpCount f r`. -/
theorem subFP_eq_fpCount {n : Nat} (r : CombRect n) (f : (Fin n → Bool) → Bool) :
    subFP r f (rectA0 r) (rectB0 r) = fpCount f r := by
  unfold subFP fpCount
  refine Finset.card_bij (fun ab _ => mergeRect r ab.1 ab.2) ?_ ?_ ?_
  · intro ab hab
    rcases Finset.mem_filter.1 hab with ⟨hprod, hf⟩
    rcases Finset.mem_product.1 hprod with ⟨ha, hb⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (rect_eval_mergeRect_iff r ab.1 ab.2).2 ⟨ha, hb⟩, hf⟩
  · intro ab₁ _ ab₂ _ h; exact (combSplitEquiv r).symm.injective h
  · intro x hx
    rcases Finset.mem_filter.1 hx with ⟨_, hr, hf⟩
    have hmerge : mergeRect r (combSplitEquiv r x).1 (combSplitEquiv r x).2 = x :=
      (combSplitEquiv r).symm_apply_apply x
    rw [← hmerge] at hr hf
    rcases (rect_eval_mergeRect_iff r _ _).1 hr with ⟨ha, hb⟩
    exact ⟨combSplitEquiv r x, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hf⟩, hmerge⟩

/-- Four-quadrant partition of `S1 ×ˢ S2` around `(A, B) ⊆ (S1, S2)`. -/
private theorem product_four_quadrants {α β : Type*} [DecidableEq α] [DecidableEq β]
    {S1 A : Finset α} {S2 B : Finset β} (hA : A ⊆ S1) (hB : B ⊆ S2) :
    S1 ×ˢ S2 = ((A ×ˢ B) ∪ (A ×ˢ (S2 \ B))) ∪ (((S1 \ A) ×ˢ B) ∪ ((S1 \ A) ×ˢ (S2 \ B))) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_product, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨ha, hb⟩
    by_cases haA : a ∈ A <;> by_cases hbB : b ∈ B <;> simp [ha, hb, haA, hbB]
  · intro h
    rcases h with (⟨ha, hb⟩ | ⟨ha, hb, _⟩) | (⟨⟨ha, _⟩, hb⟩ | ⟨⟨ha, _⟩, ⟨hb, _⟩⟩)
    · exact ⟨hA ha, hB hb⟩
    · exact ⟨hA ha, hb⟩
    · exact ⟨ha, hB hb⟩
    · exact ⟨ha, hb⟩

/-- One-step true-positive and false-positive quadrant recurrences for `codeFn H`. -/
private theorem subTP_subFP_step {m n : Nat} {r : CombRect n}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (op : CoreExtractionOp r (codeFn H))
    {S1 : Finset (r.X1 → Bool)} {S2 : Finset (r.X2 → Bool)}
    (hAne : (op.extract S1 S2).1.Nonempty) (hBne : (op.extract S1 S2).2.Nonempty) :
    subTP r (codeFn H) S1 S2 =
      (op.extract S1 S2).1.card * (op.extract S1 S2).2.card +
        subTP r (codeFn H) (S1 \ (op.extract S1 S2).1) (S2 \ (op.extract S1 S2).2) ∧
    subFP r (codeFn H) S1 S2 =
      (op.extract S1 S2).1.card * (S2 \ (op.extract S1 S2).2).card +
        (S1 \ (op.extract S1 S2).1).card * (op.extract S1 S2).2.card +
        subFP r (codeFn H) (S1 \ (op.extract S1 S2).1) (S2 \ (op.extract S1 S2).2) := by
  set A := (op.extract S1 S2).1
  set B := (op.extract S1 S2).2
  rcases op.valid S1 S2 with ⟨hAsub, hBsub, hABmod⟩
  rcases claim2_core_off_blocks_false_positives op hAne hBne with ⟨hoff1, hoff2⟩
  have hpart := product_four_quadrants hAsub hBsub
  have hd12 : Disjoint (A ×ˢ B) (A ×ˢ (S2 \ B)) := Finset.disjoint_left.2 fun _ h1 h2 =>
    (Finset.mem_sdiff.1 (Finset.mem_product.1 h2).2).2 (Finset.mem_product.1 h1).2
  have hd34 : Disjoint ((S1 \ A) ×ˢ B) ((S1 \ A) ×ˢ (S2 \ B)) := Finset.disjoint_left.2 fun _ h1 h2 =>
    (Finset.mem_sdiff.1 (Finset.mem_product.1 h2).2).2 (Finset.mem_product.1 h1).2
  have hd12_34 : Disjoint ((A ×ˢ B) ∪ (A ×ˢ (S2 \ B))) (((S1 \ A) ×ˢ B) ∪ ((S1 \ A) ×ˢ (S2 \ B))) :=
    Finset.disjoint_left.2 fun p h1 h2 => by
      have ha : p.1 ∈ A := by rcases Finset.mem_union.1 h1 with h | h <;> exact (Finset.mem_product.1 h).1
      rcases Finset.mem_union.1 h2 with h | h <;>
        exact (Finset.mem_sdiff.1 (Finset.mem_product.1 h).1).2 ha
  have hfu : ∀ (P : (r.X1 → Bool) × (r.X2 → Bool) → Bool)
      (U V : Finset ((r.X1 → Bool) × (r.X2 → Bool))), Disjoint U V →
      ((U ∪ V).filter fun p => P p = true).card =
        (U.filter fun p => P p = true).card + (V.filter fun p => P p = true).card := fun _ _ _ hUV => by
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hUV.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  constructor
  · unfold subTP
    rw [hpart, hfu _ _ _ hd12_34, hfu _ _ _ hd12, hfu _ _ _ hd34]
    have hAB : ((A ×ˢ B).filter fun ab => codeFn H (mergeRect r ab.1 ab.2) = true) = A ×ˢ B := by
      ext ab; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hab; rcases Finset.mem_product.1 hab with ⟨ha, hb⟩; exact hABmod ab.1 ha ab.2 hb
    have h12 : ((A ×ˢ (S2 \ B)).filter fun ab => codeFn H (mergeRect r ab.1 ab.2) = true) = ∅ := by
      ext ab; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hab ht; rcases Finset.mem_product.1 hab with ⟨ha, hb⟩; simp [hoff2 ab.1 ha ab.2 hb] at ht
    have h3 : (((S1 \ A) ×ˢ B).filter fun ab => codeFn H (mergeRect r ab.1 ab.2) = true) = ∅ := by
      ext ab; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hab ht; rcases Finset.mem_product.1 hab with ⟨ha, hb⟩; simp [hoff1 ab.1 ha ab.2 hb] at ht
    rw [hAB, h12, h3, Finset.card_product, Finset.card_empty]; omega
  · unfold subFP
    have hrew : ∀ (U : Finset ((r.X1 → Bool) × (r.X2 → Bool))),
        (U.filter fun ab => codeFn H (mergeRect r ab.1 ab.2) = false) =
          (U.filter fun ab => (!codeFn H (mergeRect r ab.1 ab.2)) = true) := fun _ => by ext _; simp
    rw [hrew, hpart, hfu _ _ _ hd12_34, hfu _ _ _ hd12, hfu _ _ _ hd34, ← hrew ((S1 \ A) ×ˢ (S2 \ B))]
    have hAB : ((A ×ˢ B).filter fun ab => (!codeFn H (mergeRect r ab.1 ab.2)) = true) = ∅ := by
      ext ab; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hab hf; rcases Finset.mem_product.1 hab with ⟨ha, hb⟩; simp [hABmod ab.1 ha ab.2 hb] at hf
    have h12 : ((A ×ˢ (S2 \ B)).filter fun ab => (!codeFn H (mergeRect r ab.1 ab.2)) = true) =
        A ×ˢ (S2 \ B) := by
      ext ab; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hab; rcases Finset.mem_product.1 hab with ⟨ha, hb⟩; simp [hoff2 ab.1 ha ab.2 hb]
    have h3 : (((S1 \ A) ×ˢ B).filter fun ab => (!codeFn H (mergeRect r ab.1 ab.2)) = true) =
        (S1 \ A) ×ˢ B := by
      ext ab; simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hab; rcases Finset.mem_product.1 hab with ⟨ha, hb⟩; simp [hoff1 ab.1 ha ab.2 hb]
    rw [hAB, h12, h3, Finset.card_empty, Finset.card_product, Finset.card_product]; omega

/-- Unfolding equation for `iterCores` in the nonempty step case. -/
private theorem iterCores_eq_cons {n : Nat} {r : CombRect n} {f : (Fin n → Bool) → Bool}
    (op : CoreExtractionOp r f) {S1 : Finset (r.X1 → Bool)} {S2 : Finset (r.X2 → Bool)}
    (h : (op.extract S1 S2).1.Nonempty ∧ (op.extract S1 S2).2.Nonempty) :
    iterCores op S1 S2 =
      op.extract S1 S2 :: iterCores op (S1 \ (op.extract S1 S2).1) (S2 \ (op.extract S1 S2).2) := by
  rw [iterCores]; split_ifs; rfl

/-- Unfolding equation for `iterCores` in the empty termination case. -/
private theorem iterCores_eq_nil {n : Nat} {r : CombRect n} {f : (Fin n → Bool) → Bool}
    (op : CoreExtractionOp r f) {S1 : Finset (r.X1 → Bool)} {S2 : Finset (r.X2 → Bool)}
    (h : ¬ ((op.extract S1 S2).1.Nonempty ∧ (op.extract S1 S2).2.Nonempty)) :
    iterCores op S1 S2 = [] := by
  rw [iterCores]; split_ifs; rfl

/-- Auxiliary lemma: every extracted core `(A, B) ∈ iterCores op S1 S2` lies inside `(S1, S2)`,
entails `codeFn H`, and the extracted cores form a pairwise-disjoint exact cover of all models
of `codeFn H` in `S1 × S2`. -/
private theorem iterCores_cover_aux {m n : Nat} {r : CombRect n}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (op : CoreExtractionOp r (codeFn H)) :
    ∀ (k : Nat) (S1 : Finset (r.X1 → Bool)) (S2 : Finset (r.X2 → Bool)),
      S1.card + S2.card ≤ k →
      (∀ p ∈ iterCores op S1 S2, p.1 ⊆ S1 ∧ p.2 ⊆ S2 ∧
        ∀ a ∈ p.1, ∀ b ∈ p.2, codeFn H (mergeRect r a b) = true) ∧
      (∀ a b, (a ∈ S1 ∧ b ∈ S2 ∧ codeFn H (mergeRect r a b) = true) ↔
        ∃ p ∈ iterCores op S1 S2, a ∈ p.1 ∧ b ∈ p.2) ∧
      (∀ (i j : Nat) (hi : i < (iterCores op S1 S2).length) (hj : j < (iterCores op S1 S2).length),
        i < j →
        Disjoint ((iterCores op S1 S2)[i].1) ((iterCores op S1 S2)[j].1) ∧
        Disjoint ((iterCores op S1 S2)[i].2) ((iterCores op S1 S2)[j].2)) := by
  intro k
  induction k with
  | zero =>
    intro S1 S2 hk
    have h1 : S1 = ∅ := Finset.card_eq_zero.1 (by omega)
    have h2 : S2 = ∅ := Finset.card_eq_zero.1 (by omega)
    subst h1; subst h2
    have hnil : iterCores op ∅ ∅ = [] :=
      iterCores_eq_nil op (by simp [op.empty_of_no_model ∅ ∅ (fun _ ha => by simp at ha)])
    generalize hL : iterCores op ∅ ∅ = L
    rw [hnil] at hL; subst hL
    exact ⟨fun _ h => by simp at h, fun a b => by simp, fun _ _ hi => by simp at hi⟩
  | succ k ih =>
    intro S1 S2 hk
    generalize hL : iterCores op S1 S2 = L
    let p := op.extract S1 S2
    by_cases hne : p.1.Nonempty ∧ p.2.Nonempty
    · have hcons : L = p :: iterCores op (S1 \ p.1) (S2 \ p.2) := hL.symm.trans (iterCores_eq_cons op hne)
      subst hcons
      rcases op.valid S1 S2 with ⟨h1sub, h2sub, hmod⟩
      have hlt : (S1 \ p.1).card + (S2 \ p.2).card ≤ k :=
        Nat.le_of_lt_succ ((card_sdiff_add_lt h1sub hne.1).trans_le hk)
      rcases ih (S1 \ p.1) (S2 \ p.2) hlt with ⟨hsubTail, hcovTail, hdisjTail⟩
      rcases claim2_core_off_blocks_false_positives op hne.1 hne.2 with ⟨hoff1, hoff2⟩
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq'
        · exact ⟨h1sub, h2sub, hmod⟩
        · rcases hsubTail q hq' with ⟨hs1, hs2, hm⟩
          exact ⟨hs1.trans Finset.sdiff_subset, hs2.trans Finset.sdiff_subset, hm⟩
      · intro a b; constructor
        · rintro ⟨ha, hb, hcf⟩
          by_cases ha1 : a ∈ p.1
          · by_cases hb1 : b ∈ p.2
            · exact ⟨p, List.mem_cons_self, ha1, hb1⟩
            · have hf := hoff2 a ha1 b (Finset.mem_sdiff.2 ⟨hb, hb1⟩); simp [hcf] at hf
          · by_cases hb1 : b ∈ p.2
            · have hf := hoff1 a (Finset.mem_sdiff.2 ⟨ha, ha1⟩) b hb1; simp [hcf] at hf
            · rcases (hcovTail a b).1 ⟨Finset.mem_sdiff.2 ⟨ha, ha1⟩,
                Finset.mem_sdiff.2 ⟨hb, hb1⟩, hcf⟩ with ⟨q, hq, hqa, hqb⟩
              exact ⟨q, List.mem_cons_of_mem p hq, hqa, hqb⟩
        · rintro ⟨q, hq, hqa, hqb⟩
          rcases List.mem_cons.1 hq with rfl | hq'
          · exact ⟨h1sub hqa, h2sub hqb, hmod a hqa b hqb⟩
          · rcases (hcovTail a b).2 ⟨q, hq', hqa, hqb⟩ with ⟨ha, hb, hcf⟩
            exact ⟨(Finset.mem_sdiff.1 ha).1, (Finset.mem_sdiff.1 hb).1, hcf⟩
      · intro iv jv hiv hjv hij
        cases iv with
        | zero =>
          cases jv with
          | zero => omega
          | succ jv' =>
            rcases hsubTail _ (List.getElem_mem (l := iterCores op (S1 \ p.1) (S2 \ p.2))
              (n := jv') (by simpa using hjv)) with ⟨hs1, hs2, _⟩
            exact ⟨Finset.disjoint_sdiff.mono_right hs1, Finset.disjoint_sdiff.mono_right hs2⟩
        | succ iv' =>
          cases jv with
          | zero => omega
          | succ jv' =>
            exact hdisjTail iv' jv' (by simpa using hiv) (by simpa using hjv) (by omega)
    · have hnil : L = [] := hL.symm.trans (iterCores_eq_nil op hne)
      subst hnil
      have hnone := op.no_model_of_not_nonempty hne
      refine ⟨fun _ h => by simp at h, fun a b => ?_, fun _ _ hi => by simp at hi⟩
      simp only [List.not_mem_nil, false_and, exists_false, iff_false, not_and]
      intro ha hb hcf; have hf := hnone a ha b hb; simp [hcf] at hf

/-- False-positive bands `F_i = (A_i × (S2_i \ B_i)) ∪ ((S1_i \ A_i) × B_i)` collected along
`iterCores op S1 S2`. -/
def iterFPBands {n : Nat} {r : CombRect n} {f : (Fin n → Bool) → Bool}
    (op : CoreExtractionOp r f) (S1 : Finset (r.X1 → Bool)) (S2 : Finset (r.X2 → Bool)) :
    List (Finset ((r.X1 → Bool) × (r.X2 → Bool))) :=
  let p := op.extract S1 S2
  if h : p.1.Nonempty ∧ p.2.Nonempty then
    have _hlt : (S1 \ p.1).card + (S2 \ p.2).card < S1.card + S2.card :=
      card_sdiff_add_lt (op.valid S1 S2).1 h.1
    ((p.1 ×ˢ (S2 \ p.2)) ∪ ((S1 \ p.1) ×ˢ p.2)) :: iterFPBands op (S1 \ p.1) (S2 \ p.2)
  else
    []
termination_by S1.card + S2.card

/-- Unfolding equation for `iterFPBands` in the nonempty step case. -/
private theorem iterFPBands_eq_cons {n : Nat} {r : CombRect n} {f : (Fin n → Bool) → Bool}
    (op : CoreExtractionOp r f) {S1 : Finset (r.X1 → Bool)} {S2 : Finset (r.X2 → Bool)}
    (h : (op.extract S1 S2).1.Nonempty ∧ (op.extract S1 S2).2.Nonempty) :
    iterFPBands op S1 S2 =
      (((op.extract S1 S2).1 ×ˢ (S2 \ (op.extract S1 S2).2)) ∪
        ((S1 \ (op.extract S1 S2).1) ×ˢ (op.extract S1 S2).2)) ::
      iterFPBands op (S1 \ (op.extract S1 S2).1) (S2 \ (op.extract S1 S2).2) := by
  rw [iterFPBands]; split_ifs; rfl

/-- Unfolding equation for `iterFPBands` in the empty termination case. -/
private theorem iterFPBands_eq_nil {n : Nat} {r : CombRect n} {f : (Fin n → Bool) → Bool}
    (op : CoreExtractionOp r f) {S1 : Finset (r.X1 → Bool)} {S2 : Finset (r.X2 → Bool)}
    (h : ¬ ((op.extract S1 S2).1.Nonempty ∧ (op.extract S1 S2).2.Nonempty)) :
    iterFPBands op S1 S2 = [] := by
  rw [iterFPBands]; split_ifs; rfl

/-- Auxiliary induction for **`Claim 3`** (`iterFPBands` are pairwise-disjoint sets of false positives). -/
private theorem iterFPBands_spec_aux {m n : Nat} {r : CombRect n}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (op : CoreExtractionOp r (codeFn H)) :
    ∀ (k : Nat) (S1 : Finset (r.X1 → Bool)) (S2 : Finset (r.X2 → Bool)),
      S1.card + S2.card ≤ k →
      (∀ F ∈ iterFPBands op S1 S2,
        ∀ ab ∈ F, ab.1 ∈ S1 ∧ ab.2 ∈ S2 ∧ codeFn H (mergeRect r ab.1 ab.2) = false) ∧
      (∀ (i j : Nat) (hi : i < (iterFPBands op S1 S2).length) (hj : j < (iterFPBands op S1 S2).length),
        i < j → Disjoint ((iterFPBands op S1 S2)[i]) ((iterFPBands op S1 S2)[j])) := by
  intro k
  induction k with
  | zero =>
    intro S1 S2 hk
    have h1 : S1 = ∅ := Finset.card_eq_zero.1 (by omega)
    have h2 : S2 = ∅ := Finset.card_eq_zero.1 (by omega)
    subst h1; subst h2
    have hnil : iterFPBands op ∅ ∅ = [] :=
      iterFPBands_eq_nil op (by simp [op.empty_of_no_model ∅ ∅ (fun _ ha => by simp at ha)])
    generalize hL : iterFPBands op ∅ ∅ = L
    rw [hnil] at hL; subst hL
    exact ⟨fun _ h => by simp at h, fun _ _ hi => by simp at hi⟩
  | succ k ih =>
    intro S1 S2 hk
    generalize hL : iterFPBands op S1 S2 = L
    let p := op.extract S1 S2
    by_cases hne : p.1.Nonempty ∧ p.2.Nonempty
    · have hcons : L = ((p.1 ×ˢ (S2 \ p.2)) ∪ ((S1 \ p.1) ×ˢ p.2)) ::
          iterFPBands op (S1 \ p.1) (S2 \ p.2) := hL.symm.trans (iterFPBands_eq_cons op hne)
      subst hcons
      rcases op.valid S1 S2 with ⟨h1sub, h2sub, _⟩
      have hlt : (S1 \ p.1).card + (S2 \ p.2).card ≤ k :=
        Nat.le_of_lt_succ ((card_sdiff_add_lt h1sub hne.1).trans_le hk)
      rcases ih (S1 \ p.1) (S2 \ p.2) hlt with ⟨hfpTail, hdisjTail⟩
      rcases claim2_core_off_blocks_false_positives op hne.1 hne.2 with ⟨hoff1, hoff2⟩
      refine ⟨?_, ?_⟩
      · intro F hF ab hab
        rcases List.mem_cons.1 hF with rfl | hF'
        · rcases Finset.mem_union.1 hab with h1 | h2
          · rcases Finset.mem_product.1 h1 with ⟨ha, hb⟩
            exact ⟨h1sub ha, (Finset.mem_sdiff.1 hb).1, hoff2 ab.1 ha ab.2 hb⟩
          · rcases Finset.mem_product.1 h2 with ⟨ha, hb⟩
            exact ⟨(Finset.mem_sdiff.1 ha).1, h2sub hb, hoff1 ab.1 ha ab.2 hb⟩
        · rcases hfpTail F hF' ab hab with ⟨ha, hb, hcf⟩
          exact ⟨(Finset.mem_sdiff.1 ha).1, (Finset.mem_sdiff.1 hb).1, hcf⟩
      · intro iv jv hiv hjv hij
        cases iv with
        | zero =>
          cases jv with
          | zero => omega
          | succ jv' =>
            rw [Finset.disjoint_left]
            intro ab hab0 habj
            rcases hfpTail _ (List.getElem_mem (l := iterFPBands op (S1 \ p.1) (S2 \ p.2))
              (n := jv') (by simpa using hjv)) ab habj with ⟨ha', hb', _⟩
            rcases Finset.mem_union.1 hab0 with h1 | h2
            · exact (Finset.mem_sdiff.1 ha').2 (Finset.mem_product.1 h1).1
            · exact (Finset.mem_sdiff.1 hb').2 (Finset.mem_product.1 h2).2
        | succ iv' =>
          cases jv with
          | zero => omega
          | succ jv' =>
            exact hdisjTail iv' jv' (by simpa using hiv) (by simpa using hjv) (by omega)
    · have hnil : L = [] := hL.symm.trans (iterFPBands_eq_nil op hne)
      subst hnil
      exact ⟨fun _ h => by simp at h, fun _ _ hi => by simp at hi⟩

/-- **`Claim 3` (`dCM20` — Pairwise-Disjoint False-Positive Bands):**
every band `F_i` extracted by `iterFPBands op (rectA0 r) (rectB0 r)` consists exclusively of
false positives of `r` on `codeFn H`, and distinct bands `F_i, F_j` (`i < j`) are disjoint. -/
theorem claim3_false_positive_bands_disjoint {m n : Nat} {r : CombRect n}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (op : CoreExtractionOp r (codeFn H)) :
    (∀ F ∈ iterFPBands op (rectA0 r) (rectB0 r),
      ∀ ab ∈ F, r.eval (mergeRect r ab.1 ab.2) = true ∧
        codeFn H (mergeRect r ab.1 ab.2) = false) ∧
    (∀ i j : Fin (iterFPBands op (rectA0 r) (rectB0 r)).length, i.val < j.val →
      Disjoint ((iterFPBands op (rectA0 r) (rectB0 r))[i])
        ((iterFPBands op (rectA0 r) (rectB0 r))[j])) := by
  rcases iterFPBands_spec_aux op ((rectA0 r).card + (rectB0 r).card) (rectA0 r) (rectB0 r)
      (Nat.le_refl _) with ⟨hfp, hdisj⟩
  refine ⟨fun F hF ab hab => ?_, fun i j hij => hdisj i.val j.val i.isLt j.isLt hij⟩
  rcases hfp F hF ab hab with ⟨ha, hb, hcf⟩
  exact ⟨(rect_eval_mergeRect_iff r ab.1 ab.2).2 ⟨ha, hb⟩, hcf⟩

/-- **`Claim 4` (`dCM20` — Disjoint Core Cover of `r ∧ f`):**
the rectangles `mkSubRect r A_i B_i` produced by `iterCores op (rectA0 r) (rectB0 r)` form a
disjoint rectangle cover of `fun x => r.eval x && codeFn H x`, and preserve balance when `r` is
balanced. -/
theorem claim4_cores_disjoint_cover_inter {m n : Nat} {r : CombRect n}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (op : CoreExtractionOp r (codeFn H)) :
    let cores := (iterCores op (rectA0 r) (rectB0 r)).map (fun p => mkSubRect r p.1 p.2)
    IsDisjointCover (fun x => r.eval x && codeFn H x) cores ∧
    (r.IsBalanced → ∀ c ∈ cores, c.IsBalanced) := by
  dsimp only
  set L := iterCores op (rectA0 r) (rectB0 r)
  set cores := L.map (fun p => mkSubRect r p.1 p.2)
  rcases iterCores_cover_aux op ((rectA0 r).card + (rectB0 r).card) (rectA0 r) (rectB0 r)
      (Nat.le_refl _) with ⟨_, hcov, hdisj⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x
    have hmerge : mergeRect r (combSplitEquiv r x).1 (combSplitEquiv r x).2 = x :=
      (combSplitEquiv r).symm_apply_apply x
    apply Bool.eq_iff_iff.2
    rw [← hmerge, Bool.and_eq_true, rect_eval_mergeRect_iff, List.any_eq_true]
    constructor
    · rintro ⟨⟨ha, hb⟩, hcf⟩
      rcases (hcov _ _).1 ⟨ha, hb, hcf⟩ with ⟨p, hp, hpa, hpb⟩
      exact ⟨mkSubRect r p.1 p.2, List.mem_map.2 ⟨p, hp, rfl⟩,
        (mkSubRect_eval_mergeRect_iff r p.1 p.2 _ _).2 ⟨hpa, hpb⟩⟩
    · rintro ⟨c, hc, hce⟩
      rcases List.mem_map.1 hc with ⟨p, hp, rfl⟩
      rcases (mkSubRect_eval_mergeRect_iff r p.1 p.2 _ _).1 hce with ⟨hpa, hpb⟩
      rcases (hcov _ _).2 ⟨p, hp, hpa, hpb⟩ with ⟨ha, hb, hcf⟩
      exact ⟨⟨ha, hb⟩, hcf⟩
  · intro i j hij x ⟨hi, hj⟩
    have hmerge : mergeRect r (combSplitEquiv r x).1 (combSplitEquiv r x).2 = x :=
      (combSplitEquiv r).symm_apply_apply x
    rw [← hmerge] at hi hj
    have hi' : (mkSubRect r (L[i.val]'(by simpa [cores] using i.isLt)).1
        (L[i.val]'(by simpa [cores] using i.isLt)).2).eval
          (mergeRect r (combSplitEquiv r x).1 (combSplitEquiv r x).2) = true := by
      simpa [cores] using hi
    have hj' : (mkSubRect r (L[j.val]'(by simpa [cores] using j.isLt)).1
        (L[j.val]'(by simpa [cores] using j.isLt)).2).eval
          (mergeRect r (combSplitEquiv r x).1 (combSplitEquiv r x).2) = true := by
      simpa [cores] using hj
    have ha1 := ((mkSubRect_eval_mergeRect_iff r _ _ _ _).1 hi').1
    have ha2 := ((mkSubRect_eval_mergeRect_iff r _ _ _ _).1 hj').1
    have hd := (hdisj i.val j.val (by simpa [cores] using i.isLt)
      (by simpa [cores] using j.isLt) hij).1
    exact Finset.disjoint_left.1 hd ha1 ha2
  · intro hbal c hc
    rcases List.mem_map.1 hc with ⟨p, _, rfl⟩
    exact mkSubRect_isBalanced hbal p.1 p.2

/-- **Pure-`Nat` Squared AM-GM (`[dCM20-E4]`):**
if `c * d ≤ a * b` in `ℕ`, then `2 * (c * d) ≤ a * d + c * b`, avoiding all real square roots
and giving a `2×` stronger false-positive bound than the paper's `|A_i||B_{i+1}| + |A_{i+1}||B_i| ≥
|A_{i+1}||B_{i+1}|`. -/
theorem nat_am_gm_core {a b c d : Nat} (h : c * d ≤ a * b) :
    2 * (c * d) ≤ a * d + c * b := by
  have hsq : (2 * (c * d)) ^ 2 ≤ (a * d + c * b) ^ 2 := by
    have hq : ((2 * (c * d) : Nat) : Int) ^ 2 ≤ ((a * d + c * b : Nat) : Int) ^ 2 := by
      have hI : ((c : Int) * d) ≤ (a : Int) * b := by exact_mod_cast h
      have hdiff : 0 ≤ ((a : Int) * d - (c : Int) * b) ^ 2 := sq_nonneg _
      have hcd : 0 ≤ (c : Int) * d := by positivity
      push_cast
      nlinarith
    exact_mod_cast hq
  by_contra hlt
  push Not at hlt
  have hstrict : (a * d + c * b) ^ 2 < (2 * (c * d)) ^ 2 :=
    Nat.pow_lt_pow_left hlt (by omega)
  omega

/-- Auxiliary induction for **`Lemma 6` (`[dCM20-E4]`):**
for every `(S1, S2)`, letting `(A1, B1) := op.extract S1 S2`, we have
`A1.card * B1.card ≤ subTP r (codeFn H) S1 S2` and
`2 * (subTP r (codeFn H) S1 S2 - A1.card * B1.card) ≤ subFP r (codeFn H) S1 S2`. -/
private theorem lemma6_sub_aux {m n : Nat} {r : CombRect n}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (op : CoreExtractionOp r (codeFn H)) :
    ∀ (k : Nat) (S1 : Finset (r.X1 → Bool)) (S2 : Finset (r.X2 → Bool)),
      S1.card + S2.card ≤ k →
      (op.extract S1 S2).1.card * (op.extract S1 S2).2.card ≤ subTP r (codeFn H) S1 S2 ∧
      2 * (subTP r (codeFn H) S1 S2 - (op.extract S1 S2).1.card * (op.extract S1 S2).2.card) ≤
        subFP r (codeFn H) S1 S2 := by
  intro k
  induction k with
  | zero =>
    intro S1 S2 hk
    have h1 : S1 = ∅ := Finset.card_eq_zero.1 (by omega)
    have h2 : S2 = ∅ := Finset.card_eq_zero.1 (by omega)
    subst h1; subst h2
    have hemp := op.empty_of_no_model ∅ ∅ (fun _ ha => by simp at ha)
    simp [hemp, subTP]
  | succ k ih =>
    intro S1 S2 hk
    let A1 := (op.extract S1 S2).1
    let B1 := (op.extract S1 S2).2
    by_cases hne1 : A1.Nonempty ∧ B1.Nonempty
    · rcases op.valid S1 S2 with ⟨h1sub, h2sub, _⟩
      rcases subTP_subFP_step op hne1.1 hne1.2 with ⟨hTPstep, hFPstep⟩
      have hTP : subTP r (codeFn H) S1 S2 = A1.card * B1.card + subTP r (codeFn H) (S1 \ A1) (S2 \ B1) :=
        hTPstep
      have hFP : subFP r (codeFn H) S1 S2 =
          A1.card * (S2 \ B1).card + (S1 \ A1).card * B1.card + subFP r (codeFn H) (S1 \ A1) (S2 \ B1) :=
        hFPstep
      have hlt : (S1 \ A1).card + (S2 \ B1).card ≤ k :=
        Nat.le_of_lt_succ ((card_sdiff_add_lt h1sub hne1.1).trans_le hk)
      rcases ih (S1 \ A1) (S2 \ B1) hlt with ⟨hA2leTP, hIH⟩
      let A2 := (op.extract (S1 \ A1) (S2 \ B1)).1
      let B2 := (op.extract (S1 \ A1) (S2 \ B1)).2
      have hA2le : A2.card * B2.card ≤ subTP r (codeFn H) (S1 \ A1) (S2 \ B1) := hA2leTP
      have hIH' : 2 * (subTP r (codeFn H) (S1 \ A1) (S2 \ B1) - A2.card * B2.card) ≤
          subFP r (codeFn H) (S1 \ A1) (S2 \ B1) := hIH
      rcases op.valid (S1 \ A1) (S2 \ B1) with ⟨hA2sub, hB2sub, hA2B2mod⟩
      have hmax : A2.card * B2.card ≤ A1.card * B1.card :=
        op.maximal S1 S2 A2 B2 ⟨hA2sub.trans Finset.sdiff_subset, hB2sub.trans Finset.sdiff_subset, hA2B2mod⟩
      have hband : 2 * (A2.card * B2.card) ≤ A1.card * (S2 \ B1).card + (S1 \ A1).card * B1.card :=
        (nat_am_gm_core hmax).trans (Nat.add_le_add
          (Nat.mul_le_mul_left _ (Finset.card_le_card hB2sub))
          (Nat.mul_le_mul_right _ (Finset.card_le_card hA2sub)))
      exact ⟨by change A1.card * B1.card ≤ _; omega, by change 2 * (_ - A1.card * B1.card) ≤ _; omega⟩
    · have hnone := op.no_model_of_not_nonempty hne1
      have hemp := op.empty_of_no_model S1 S2 hnone
      have hTP0 : subTP r (codeFn H) S1 S2 = 0 := by
        unfold subTP; rw [Finset.card_eq_zero]; ext ab
        simp only [Finset.mem_filter, Finset.mem_product, Finset.notMem_empty, iff_false, not_and]
        intro ⟨ha, hb⟩ hcf; simp [hnone ab.1 ha ab.2 hb] at hcf
      simp [hemp, hTP0]

/-- **`Lemma 6` (`dCM20` — Repaired `2×` Stronger Pure-`Nat` Core Discrepancy Bound, `[dCM20-E4]`):**
for any parity-check matrix `H` and ANY combinatorial rectangle `r` (including `l = 0` empty-core
rectangles and negative-discrepancy rectangles), there exists a core rectangle `rCore` of `r`
w.r.t. `codeFn H` such that:
1. `rCore.IsBalanced` whenever `r.IsBalanced`,
2. `2 * (tpCount (codeFn H) r - modelCount rCore.eval) ≤ fpCount (codeFn H) r`,
3. `signedDiscInt (codeFn H) r ≤ (modelCount rCore.eval : Int)` unconditionally, and
4. when `fpCount (codeFn H) r ≤ tpCount (codeFn H) r`,
   `Disc (codeFn H) r ≤ (modelCount rCore.eval : ℚ) / (2 ^ n : ℚ)`. -/
theorem lemma6_linear_code_rect_disc {m n : Nat} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (r : CombRect n) :
    ∃ rCore : CombRect n,
      IsCoreRect (codeFn H) r rCore ∧
      (r.IsBalanced → rCore.IsBalanced) ∧
      modelCount rCore.eval ≤ tpCount (codeFn H) r ∧
      2 * (tpCount (codeFn H) r - modelCount rCore.eval) ≤ fpCount (codeFn H) r ∧
      signedDiscInt (codeFn H) r ≤ (modelCount rCore.eval : Int) ∧
      (fpCount (codeFn H) r ≤ tpCount (codeFn H) r →
        Disc (codeFn H) r ≤ (modelCount rCore.eval : ℚ) / (2 ^ n : ℚ)) := by
  rcases exists_coreExtractionOp r (codeFn H) with ⟨op⟩
  set p := op.extract (rectA0 r) (rectB0 r)
  let rCore := mkSubRect r p.1 p.2
  have hcore : IsCoreRect (codeFn H) r rCore := claim1_coreOp_gives_coreRect op
  rcases lemma6_sub_aux op ((rectA0 r).card + (rectB0 r).card) (rectA0 r) (rectB0 r)
      (Nat.le_refl _) with ⟨hcle, h2⟩
  rw [subTP_eq_tpCount] at hcle h2
  rw [subFP_eq_fpCount] at h2
  have hmc : modelCount rCore.eval = p.1.card * p.2.card := mkSubRect_modelCount r p.1 p.2
  rw [← hmc] at hcle h2
  have hsigned : signedDiscInt (codeFn H) r ≤ (modelCount rCore.eval : Int) := by
    unfold signedDiscInt
    omega
  refine ⟨rCore, hcore, fun hb => mkSubRect_isBalanced hb p.1 p.2, hcle, h2, hsigned, ?_⟩
  intro hfple
  unfold Disc unsignedDiscInt
  have hnatAbs : ((signedDiscInt (codeFn H) r).natAbs : Int) = signedDiscInt (codeFn H) r := by
    unfold signedDiscInt
    have hnn : 0 ≤ (tpCount (codeFn H) r : Int) - (fpCount (codeFn H) r : Int) := by omega
    exact Int.natAbs_of_nonneg hnn
  have hleNat : (signedDiscInt (codeFn H) r).natAbs ≤ modelCount rCore.eval := by omega
  apply div_le_div_of_nonneg_right
  · exact_mod_cast hleNat
  · exact pow_nonneg (by norm_num) n

/-- Combined `Lemma 5` + `Lemma 6` discrepancy ceiling for balanced rectangles on `s`-good codes:
`signedDiscInt (codeFn H) r ≤ 2 ^ (n - 2 * s)`. -/
theorem balanced_rect_signedDiscInt_code_le {m n s : Nat}
    {H : Matrix (Fin m) (Fin n) (ZMod 2)} (hgood : IsSGood H s)
    {r : CombRect n} (hbal : r.IsBalanced) :
    signedDiscInt (codeFn H) r ≤ (2 ^ (n - 2 * s) : Int) := by
  rcases lemma6_linear_code_rect_disc H r with ⟨rCore, hcore, hbalCore, _, _, hsigned, _⟩
  have h5 := lemma5_balanced_rect_entailing_code hgood (hbalCore hbal) fun x hx => (hcore.2.2.1 x hx).2
  have h5I : (modelCount rCore.eval : Int) ≤ (2 ^ (n - 2 * s) : Int) := by exact_mod_cast h5
  exact hsigned.trans h5I

/-! ### Concrete Kernel-Checked `l = 0` and `l = 2` Core-Extraction Witnesses (`4`-Bit Parity) -/

private abbrev w4_0 : Fin 4 := 0
private abbrev w4_1 : Fin 4 := 1
private abbrev w4_2 : Fin 4 := 2
private abbrev w4_3 : Fin 4 := 3

/-- `1 × 4` even-parity check matrix `H = [1, 1, 1, 1]` over `ZMod 2`. -/
def parityCheck4 : Matrix (Fin 1) (Fin 4) (ZMod 2) := Matrix.of fun _ _ => 1

/-- Full balanced rectangle on `n = 4` (`X1 = {0, 1}`, `X2 = {2, 3}`, `ρ₁ = ρ₂ = true`), where
`codeFn parityCheck4` has two disjoint `2 × 2` cores (`l = 2`) and `2 * (tp - c) = fp = 8`. -/
def parityWitnessRectL2 : CombRect 4 where
  X1 := {w4_0, w4_1}
  X2 := {w4_2, w4_3}
  disj := by decide
  union_eq := by decide
  rho1 := fun _ => true
  rho2 := fun _ => true
  dep1 := fun _ _ _ => rfl
  dep2 := fun _ _ _ => rfl

/-- Empty-core balanced rectangle on `n = 4` (`X1 = {0, 1}`, `X2 = {2, 3}`, `x₀ = x₁`, `x₂ ≠ x₃`),
having `l = 0` cores (`tp = 0`, `fp = 4`, `signedDiscInt = -4`). -/
def parityWitnessRectL0 : CombRect 4 where
  X1 := {w4_0, w4_1}
  X2 := {w4_2, w4_3}
  disj := by decide
  union_eq := by decide
  rho1 := fun x => x w4_0 == x w4_1
  rho2 := fun x => x w4_2 != x w4_3
  dep1 := fun x y hxy => by
    dsimp only; rw [hxy w4_0 (by decide), hxy w4_1 (by decide)]
  dep2 := fun x y hxy => by
    dsimp only; rw [hxy w4_2 (by decide), hxy w4_3 (by decide)]

/-- Kernel-checked `l = 0` and `l = 2` witnesses for `[dCM20-E4]`:
on `parityCheck4`, `parityWitnessRectL0` has `l = 0` (`tp = 0, fp = 4, signedDiscInt = -4`),
while `parityWitnessRectL2` has `l = 2` (`tp = 8, fp = 8`, core size `4`, saturating the
`2×` stronger pure-`Nat` AM-GM inequality `2 * (8 - 4) = 8`). -/
theorem witness_core_extraction_l0_l2 :
    parityWitnessRectL0.IsBalanced ∧
    tpCount (codeFn parityCheck4) parityWitnessRectL0 = 0 ∧
    fpCount (codeFn parityCheck4) parityWitnessRectL0 = 4 ∧
    signedDiscInt (codeFn parityCheck4) parityWitnessRectL0 = -4 ∧
    (∀ op : CoreExtractionOp parityWitnessRectL0 (codeFn parityCheck4),
      (iterCores op (rectA0 parityWitnessRectL0) (rectB0 parityWitnessRectL0)).length = 0) ∧
    parityWitnessRectL2.IsBalanced ∧
    tpCount (codeFn parityCheck4) parityWitnessRectL2 = 8 ∧
    fpCount (codeFn parityCheck4) parityWitnessRectL2 = 8 ∧
    (∃ rCore : CombRect 4,
      IsCoreRect (codeFn parityCheck4) parityWitnessRectL2 rCore ∧
      modelCount rCore.eval = 4 ∧
      2 * (tpCount (codeFn parityCheck4) parityWitnessRectL2 - modelCount rCore.eval) =
        fpCount (codeFn parityCheck4) parityWitnessRectL2) ∧
    (∀ op : CoreExtractionOp parityWitnessRectL2 (codeFn parityCheck4),
      (iterCores op (rectA0 parityWitnessRectL2) (rectB0 parityWitnessRectL2)).length = 2) := by
  have hcode : ∀ x : Fin 4 → Bool,
      codeFn parityCheck4 x = !(xor (xor (x w4_0) (x w4_1)) (xor (x w4_2) (x w4_3))) := by
    intro x
    have hdot : (parityCheck4.mulVec (fun j => b2z (x j)) = 0) ↔
        b2z (x w4_0) + b2z (x w4_1) + b2z (x w4_2) + b2z (x w4_3) = 0 := by
      constructor
      · intro h
        have h0 : ∑ j : Fin 4, (1 : ZMod 2) * b2z (x j) = 0 := congrFun h 0
        simpa [Fin.sum_univ_four, add_assoc] using h0
      · intro h; ext i; fin_cases i
        change ∑ j : Fin 4, (1 : ZMod 2) * b2z (x j) = 0
        simpa [Fin.sum_univ_four, add_assoc] using h
    apply Bool.eq_iff_iff.2
    rw [codeFn_eq_true_iff, hdot]
    cases x w4_0 <;> cases x w4_1 <;> cases x w4_2 <;> cases x w4_3 <;> decide
  have htp0 : tpCount (codeFn parityCheck4) parityWitnessRectL0 = 0 := by
    unfold tpCount
    have heq : (Finset.univ.filter fun x : Fin 4 → Bool =>
        parityWitnessRectL0.eval x = true ∧ codeFn parityCheck4 x = true) =
        (Finset.univ.filter fun x : Fin 4 → Bool =>
          ((x 0 == x 1) && (x 2 != x 3)) = true ∧ (!(xor (xor (x 0) (x 1)) (xor (x 2) (x 3)))) = true) := by
      ext x; simp [parityWitnessRectL0, CombRect.eval, hcode x]
    rw [heq]; decide
  have hfp0 : fpCount (codeFn parityCheck4) parityWitnessRectL0 = 4 := by
    unfold fpCount
    have heq : (Finset.univ.filter fun x : Fin 4 → Bool =>
        parityWitnessRectL0.eval x = true ∧ codeFn parityCheck4 x = false) =
        (Finset.univ.filter fun x : Fin 4 → Bool =>
          ((x 0 == x 1) && (x 2 != x 3)) = true ∧ (!(xor (xor (x 0) (x 1)) (xor (x 2) (x 3)))) = false) := by
      ext x; simp [parityWitnessRectL0, CombRect.eval, hcode x]
    rw [heq]; decide
  have htp2 : tpCount (codeFn parityCheck4) parityWitnessRectL2 = 8 := by
    unfold tpCount
    have heq : (Finset.univ.filter fun x : Fin 4 → Bool =>
        parityWitnessRectL2.eval x = true ∧ codeFn parityCheck4 x = true) =
        (Finset.univ.filter fun x : Fin 4 → Bool => (!(xor (xor (x 0) (x 1)) (xor (x 2) (x 3)))) = true) := by
      ext x; simp [parityWitnessRectL2, CombRect.eval, hcode x]
    rw [heq]; decide
  have hfp2 : fpCount (codeFn parityCheck4) parityWitnessRectL2 = 8 := by
    unfold fpCount
    have heq : (Finset.univ.filter fun x : Fin 4 → Bool =>
        parityWitnessRectL2.eval x = true ∧ codeFn parityCheck4 x = false) =
        (Finset.univ.filter fun x : Fin 4 → Bool => (!(xor (xor (x 0) (x 1)) (xor (x 2) (x 3)))) = false) := by
      ext x; simp [parityWitnessRectL2, CombRect.eval, hcode x]
    rw [heq]; decide
  have hlen0 : ∀ op : CoreExtractionOp parityWitnessRectL0 (codeFn parityCheck4),
      (iterCores op (rectA0 parityWitnessRectL0) (rectB0 parityWitnessRectL0)).length = 0 := by
    intro op
    have hnone : ∀ a ∈ rectA0 parityWitnessRectL0, ∀ b ∈ rectB0 parityWitnessRectL0,
        codeFn parityCheck4 (mergeRect parityWitnessRectL0 a b) = false := by
      intro a ha b hb
      cases hc : codeFn parityCheck4 (mergeRect parityWitnessRectL0 a b) with
      | false => rfl
      | true =>
        have hpos : 0 < tpCount (codeFn parityCheck4) parityWitnessRectL0 :=
          Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (rect_eval_mergeRect_iff parityWitnessRectL0 a b).2 ⟨ha, hb⟩, hc⟩⟩
        omega
    rw [iterCores_eq_nil op (by simp [op.empty_of_no_model _ _ hnone])]; rfl
  have h1good : IsSGood parityCheck4 1 := by
    intro I hI
    rcases Finset.card_pos.1 (by omega : 0 < I.card) with ⟨j0, hj0⟩
    set M := parityCheck4.submatrix id (fun j : I => j.val)
    have hne0 : M.mulVecLin (fun j : I => if j = ⟨j0, hj0⟩ then (1 : ZMod 2) else 0) ≠ 0 := by
      intro h0
      have hrow : ∑ j : I, (1 : ZMod 2) * (if j = ⟨j0, hj0⟩ then 1 else 0) = 0 := congrFun h0 0
      simp at hrow
    by_contra h0
    have hrk0 : Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) = 0 := by
      change M.rank = 0; omega
    have hcard1 : Fintype.card (LinearMap.range M.mulVecLin) = 1 := by
      rw [card_eq_two_pow_finrank, hrk0]; rfl
    have hsub : Subsingleton (LinearMap.range M.mulVecLin) := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have hEq : (⟨M.mulVecLin (fun j : I => if j = ⟨j0, hj0⟩ then 1 else 0),
        LinearMap.mem_range_self _ _⟩ : LinearMap.range M.mulVecLin) = ⟨0, Submodule.zero_mem _⟩ :=
      Subsingleton.elim _ _
    exact hne0 (congrArg Subtype.val hEq)
  have hbal0 : parityWitnessRectL0.IsBalanced := by unfold CombRect.IsBalanced; decide
  have hbal2 : parityWitnessRectL2.IsBalanced := by unfold CombRect.IsBalanced; decide
  let m0 : parityWitnessRectL2.X1 := ⟨w4_0, by decide⟩
  let m1 : parityWitnessRectL2.X1 := ⟨w4_1, by decide⟩
  let m2 : parityWitnessRectL2.X2 := ⟨w4_2, by decide⟩
  let m3 : parityWitnessRectL2.X2 := ⟨w4_3, by decide⟩
  have hcore4 : ∀ op : CoreExtractionOp parityWitnessRectL2 (codeFn parityCheck4),
      (op.extract (rectA0 parityWitnessRectL2) (rectB0 parityWitnessRectL2)).1.card *
      (op.extract (rectA0 parityWitnessRectL2) (rectB0 parityWitnessRectL2)).2.card = 4 := by
    intro op
    let p := op.extract (rectA0 parityWitnessRectL2) (rectB0 parityWitnessRectL2)
    have hcore := claim1_coreOp_gives_coreRect op
    have hle4 : p.1.card * p.2.card ≤ 4 := by
      rw [← mkSubRect_modelCount parityWitnessRectL2 p.1 p.2]
      simpa using lemma5_balanced_rect_entailing_code h1good
        (mkSubRect_isBalanced hbal2 p.1 p.2) fun x hx => (hcore.2.2.1 x hx).2
    let even1 : Finset (parityWitnessRectL2.X1 → Bool) := Finset.univ.filter fun a => a m0 == a m1
    let even2 : Finset (parityWitnessRectL2.X2 → Bool) := Finset.univ.filter fun b => b m2 == b m3
    have hvalidEven : IsValidCorePair parityWitnessRectL2 (codeFn parityCheck4)
        (rectA0 parityWitnessRectL2) (rectB0 parityWitnessRectL2) even1 even2 := by
      refine ⟨fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩,
        fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, ?_⟩
      intro a ha b hb
      have ha' := (Finset.mem_filter.1 ha).2; have hb' := (Finset.mem_filter.1 hb).2
      rw [hcode, mergeRect_X1 parityWitnessRectL2 a b m0, mergeRect_X1 parityWitnessRectL2 a b m1,
        mergeRect_X2 parityWitnessRectL2 a b m2, mergeRect_X2 parityWitnessRectL2 a b m3]
      revert ha' hb'
      cases a m0 <;> cases a m1 <;> cases b m2 <;> cases b m3 <;> decide
    have hge4 : 4 ≤ p.1.card * p.2.card := by
      have hm := op.maximal _ _ even1 even2 hvalidEven
      have he1 : even1.card = 2 := by decide
      have he2 : even2.card = 2 := by decide
      rw [he1, he2] at hm; exact hm
    exact le_antisymm hle4 hge4
  have hlen2 : ∀ op : CoreExtractionOp parityWitnessRectL2 (codeFn parityCheck4),
      (iterCores op (rectA0 parityWitnessRectL2) (rectB0 parityWitnessRectL2)).length = 2 := by
    intro op
    let A0 := rectA0 parityWitnessRectL2; let B0 := rectB0 parityWitnessRectL2
    let p1 := op.extract A0 B0
    have h4 : p1.1.card * p1.2.card = 4 := hcore4 op
    have hp1ne : p1.1.Nonempty ∧ p1.2.Nonempty := by
      constructor <;> rw [Finset.nonempty_iff_ne_empty] <;> intro h <;> simp [h] at h4
    have hstep1 := subTP_subFP_step op hp1ne.1 hp1ne.2
    have hTPstep : subTP parityWitnessRectL2 (codeFn parityCheck4) A0 B0 =
        p1.1.card * p1.2.card + subTP parityWitnessRectL2 (codeFn parityCheck4) (A0 \ p1.1) (B0 \ p1.2) :=
      hstep1.1
    have hFPstep : subFP parityWitnessRectL2 (codeFn parityCheck4) A0 B0 =
        p1.1.card * (B0 \ p1.2).card + (A0 \ p1.1).card * p1.2.card +
          subFP parityWitnessRectL2 (codeFn parityCheck4) (A0 \ p1.1) (B0 \ p1.2) :=
      hstep1.2
    have hTP0 : subTP parityWitnessRectL2 (codeFn parityCheck4) A0 B0 = 8 := by
      rw [subTP_eq_tpCount]; exact htp2
    have hFP0 : subFP parityWitnessRectL2 (codeFn parityCheck4) A0 B0 = 8 := by
      rw [subFP_eq_fpCount]; exact hfp2
    have hA0c : A0.card = 4 := by decide
    have hB0c : B0.card = 4 := by decide
    have hs1 : (A0 \ p1.1).card = 4 - p1.1.card := by
      rw [Finset.card_sdiff_of_subset (op.valid A0 B0).1, hA0c]
    have hs2 : (B0 \ p1.2).card = 4 - p1.2.card := by
      rw [Finset.card_sdiff_of_subset (op.valid A0 B0).2.1, hB0c]
    have hp1le : p1.1.card ≤ 4 ∧ p1.2.card ≤ 4 :=
      ⟨(Finset.card_le_card (op.valid A0 B0).1).trans (by omega),
       (Finset.card_le_card (op.valid A0 B0).2.1).trans (by omega)⟩
    have hcardp1 : p1.1.card = 2 ∧ p1.2.card = 2 := by
      have hle8 : p1.1.card * (4 - p1.2.card) + (4 - p1.1.card) * p1.2.card ≤ 8 := by
        rw [← hs1, ← hs2]; omega
      match h1 : p1.1.card with
      | 0 | 1 | 2 | 3 | 4 | _ + 5 => rw [h1] at h4 hle8 hp1le; omega
    have hA1c : (A0 \ p1.1).card = 2 := by omega
    have hB1c : (B0 \ p1.2).card = 2 := by omega
    have hall2 : ∀ a ∈ A0 \ p1.1, ∀ b ∈ B0 \ p1.2,
        codeFn parityCheck4 (mergeRect parityWitnessRectL2 a b) = true := by
      have hsubEq : (((A0 \ p1.1) ×ˢ (B0 \ p1.2)).filter fun ab =>
          codeFn parityCheck4 (mergeRect parityWitnessRectL2 ab.1 ab.2) = true) =
          (A0 \ p1.1) ×ˢ (B0 \ p1.2) := by
        apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        rw [Finset.card_product, hA1c, hB1c]; change 4 ≤ subTP _ _ _ _; omega
      intro a ha b hb
      have hm : (a, b) ∈ (((A0 \ p1.1) ×ˢ (B0 \ p1.2)).filter fun ab =>
          codeFn parityCheck4 (mergeRect parityWitnessRectL2 ab.1 ab.2) = true) := by
        rw [hsubEq]; exact Finset.mem_product.2 ⟨ha, hb⟩
      exact (Finset.mem_filter.1 hm).2
    let p2 := op.extract (A0 \ p1.1) (B0 \ p1.2)
    have hp2eq : p2.1 = A0 \ p1.1 ∧ p2.2 = B0 \ p1.2 := by
      have hge : 4 ≤ p2.1.card * p2.2.card := by
        simpa [hA1c, hB1c] using op.maximal _ _ (A0 \ p1.1) (B0 \ p1.2) ⟨Finset.Subset.rfl, Finset.Subset.rfl, hall2⟩
      have h1 : p2.1.card ≤ 2 := (Finset.card_le_card (op.valid _ _).1).trans (by omega)
      have h2 : p2.2.card ≤ 2 := (Finset.card_le_card (op.valid _ _).2.1).trans (by omega)
      exact ⟨Finset.eq_of_subset_of_card_le (op.valid _ _).1 (by nlinarith),
        Finset.eq_of_subset_of_card_le (op.valid _ _).2.1 (by nlinarith)⟩
    have hp2ne : p2.1.Nonempty ∧ p2.2.Nonempty := by
      rw [hp2eq.1, hp2eq.2]; exact ⟨Finset.card_pos.1 (by omega), Finset.card_pos.1 (by omega)⟩
    rw [iterCores_eq_cons op hp1ne, iterCores_eq_cons op hp2ne]
    have hemp1 : (A0 \ p1.1) \ p2.1 = ∅ := by rw [hp2eq.1, Finset.sdiff_self]
    have hemp2 : (B0 \ p1.2) \ p2.2 = ∅ := by rw [hp2eq.2, Finset.sdiff_self]
    rw [hemp1, hemp2, iterCores_eq_nil op (by simp [op.empty_of_no_model ∅ ∅ (fun _ ha => by simp at ha)])]
    rfl
  rcases exists_coreExtractionOp parityWitnessRectL2 (codeFn parityCheck4) with ⟨op2⟩
  refine ⟨hbal0, htp0, hfp0, by unfold signedDiscInt; rw [htp0, hfp0]; rfl, hlen0,
    hbal2, htp2, hfp2, ?_, hlen2⟩
  let p := op2.extract (rectA0 parityWitnessRectL2) (rectB0 parityWitnessRectL2)
  have hmc : modelCount (mkSubRect parityWitnessRectL2 p.1 p.2).eval = 4 := by
    rw [mkSubRect_modelCount]; exact hcore4 op2
  exact ⟨mkSubRect parityWitnessRectL2 p.1 p.2, claim1_coreOp_gives_coreRect op2, hmc, by omega⟩

/-! ## Section 6: Strong-Approximation `d-DNNF` Lower Bound & Separation (`Theorem 4`) -/

/-- **`Theorem 4` (`dCM20` — Explicit Strong `ε`-Approximation `d-DNNF` Lower Bound):**
for every `n ≥ 2`, every `(n / 100 - 1)`-good parity-check matrix
`H : Matrix (Fin (n / 100)) (Fin n) (ZMod 2)`, every `ε ≤ 1`, and every `DM02.IsDDNNF` `D`
strongly `ε`-approximating `codeFn H`,
`(1 - ε) · 2 ^ (n / 100) ≤ 4 · D.edgeSize`. -/
theorem theorem4_strong_approx_ddnnf_lb {n : Nat} (hn : 2 ≤ n)
    {H : Matrix (Fin (n / 100)) (Fin n) (ZMod 2)} (hgood : IsSGood H (n / 100 - 1))
    {D : NNF n} (hD : IsDDNNF D) {ε : ℚ} (hε1 : ε ≤ 1)
    (hstrong : IsStrongApprox (codeFn H) (evalNNF D) ε) :
    (1 - ε) * (2 ^ (n / 100) : ℚ) ≤ 4 * (D.edgeSize : ℚ) := by
  let m := n / 100
  have hlb := ddnnf_strong_approx_lb_of_signedDiscInt hn hD
    (Δ := (2 ^ (n - 2 * (m - 1)) : Int)) (by positivity) hstrong
    (fun r hr => balanced_rect_signedDiscInt_code_le hgood hr)
  have hmc : (2 ^ (n - m) : ℚ) ≤ (modelCount (codeFn H) : ℚ) := by
    exact_mod_cast codeFn_modelCount_ge H
  have hcancel : (2 ^ (n - 2 * (m - 1)) : ℚ) * (2 ^ m : ℚ) ≤ 4 * (2 ^ (n - m) : ℚ) := by
    exact_mod_cast code_exp_cancel_le n
  have hpos : (0 : ℚ) < (2 ^ (n - 2 * (m - 1)) : ℚ) := by positivity
  have h1e : 0 ≤ 1 - ε := by linarith
  have hstep :
      (2 ^ (n - 2 * (m - 1)) : ℚ) * ((1 - ε) * (2 ^ m : ℚ)) ≤
        (2 ^ (n - 2 * (m - 1)) : ℚ) * (4 * (D.edgeSize : ℚ)) := by
    calc (2 ^ (n - 2 * (m - 1)) : ℚ) * ((1 - ε) * (2 ^ m : ℚ))
        = (1 - ε) * ((2 ^ (n - 2 * (m - 1)) : ℚ) * (2 ^ m : ℚ)) := by ring
      _ ≤ (1 - ε) * (4 * (2 ^ (n - m) : ℚ)) := mul_le_mul_of_nonneg_left hcancel h1e
      _ = 4 * ((1 - ε) * (2 ^ (n - m) : ℚ)) := by ring
      _ ≤ 4 * ((1 - ε) * (modelCount (codeFn H) : ℚ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmc h1e) (by norm_num)
      _ ≤ 4 * ((D.edgeSize : ℚ) * ((2 ^ (n - 2 * (m - 1)) : Int) : ℚ)) :=
            mul_le_mul_of_nonneg_left hlb (by norm_num)
      _ = (2 ^ (n - 2 * (m - 1)) : ℚ) * (4 * (D.edgeSize : ℚ)) := by
            push_cast; ring
  exact le_of_mul_le_mul_left hstep hpos

/-- **`Theorem 4` (`dCM20` — Exponential Weak-vs.-Strong `d-DNNF` Approximation Separation):**
for every `0 < ε < 1`, there exists an explicit threshold `n₀ ≥ 300` (enforcing `[dCM20-E5b]`
non-vacuity) such that for EVERY `n ≥ n₀`, there exists a Boolean function `f : (Fin n → Bool) → Bool`
(a linear code) which is:
1. **Trivially weakly `ε`-approximable** by the `1`-node constant-`false` `DM02.IsDDNNF`
   `NNF.constDAG n false` (`size = 1`, `edgeSize = 1`), yet
2. **Exponentially hard to strongly `ε`-approximate:** every `DM02.IsDDNNF` `D` strongly
   `ε`-approximating `f` satisfies `(1 - ε) · 2 ^ (n / 100) ≤ 4 · D.edgeSize` (and strictly
   positive lower bound since `0 < 1 - ε`). -/
theorem theorem4_weak_vs_strong_ddnnf_separation {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ n₀ : Nat, 300 ≤ n₀ ∧
      ∀ n : Nat, n₀ ≤ n →
        ∃ f : (Fin n → Bool) → Bool,
          IsDDNNF (NNF.constDAG n false) ∧
          (NNF.constDAG n false).size = 1 ∧
          (NNF.constDAG n false).edgeSize = 1 ∧
          IsWeakApprox f (evalNNF (NNF.constDAG n false)) ε ∧
          (∀ D : NNF n, IsDDNNF D → IsStrongApprox f (evalNNF D) ε →
            (1 - ε) * (2 ^ (n / 100) : ℚ) ≤ 4 * (D.edgeSize : ℚ)) := by
  rcases lemma2_linear_code_trivial_weak_approx hε0 with ⟨n₀, hn₀, hweakAll⟩
  refine ⟨n₀, hn₀, fun n hn => ?_⟩
  rcases lemma4_exists_good_parity_matrix n with ⟨H, hgood⟩
  rcases hweakAll n hn H hgood with ⟨hconstD, hsz, hed, hweak⟩
  refine ⟨codeFn H, hconstD, hsz, hed, hweak, ?_⟩
  intro D hD hstrong
  exact theorem4_strong_approx_ddnnf_lb (by omega) hgood hD (le_of_lt hε1) hstrong

/-- **Optimality of `ε < 1` in `Theorem 4`:**
at `ε = 1`, the `1`-node constant-`false` `d-DNNF` `NNF.constDAG n false` trivially strongly
`1`-approximates EVERY Boolean function `f` on `n` variables. -/
theorem theorem4_eps_eq_one_trivial_strong_approx (n : Nat) (f : (Fin n → Bool) → Bool) :
    IsDDNNF (NNF.constDAG n false) ∧
    (NNF.constDAG n false).size = 1 ∧
    (NNF.constDAG n false).edgeSize = 1 ∧
    IsStrongApprox f (evalNNF (NNF.constDAG n false)) 1 := by
  rcases constDAG_isDDNNF n false with ⟨hD, hsz, hed, hev⟩
  refine ⟨hD, hsz, hed, ?_⟩
  unfold IsStrongApprox
  have hdiff : diffCount f (evalNNF (NNF.constDAG n false)) = modelCount f := by
    unfold diffCount modelCount modelSet
    congr 1; ext x; simp [hev x]
  rw [hdiff, one_mul]

end PNP.DCM20LinearCodeStrongApproxLBTheorem
