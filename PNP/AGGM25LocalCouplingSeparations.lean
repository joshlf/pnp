/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import PNP.AGGM25LocalCouplingCore
import PNP.AGGM25RandomDNFRefutationCore
import PNP.Boppana97AC0AvgSensTheorem

/-!
# Depth-3 Surjectivity vs. Local Couplings & Semi-Coupling Lower Bounds (`AGGM25LocalCouplingSeparations`)

This module completes Sections 3.2 and 3.3 of Alekseev, Göös, Guan, Maystre, Riazanov, Sokolov,
and Yuan (*CCC 2025*, `doi:10.4230/LIPIcs.CCC.2025.29`), isolating the positive-separation and
counterexample halves of the local-coupling characterization:

1. **Aaronson's Surjectivity Depth-3 Separation & Local Coupling (`Section 1`):**
   - Formalizes `surjBlocks m := m * 2^m`, `surjSize m := surjBlocks m * m` (`Def 15`), the
     explicit convex-averaged block coupling `surjJoint m hm`, and `surjDist m hm`.
   - Proves `IsLocalCoupling (surjJoint m hm) ((1 / 2 : ℝ) ^ m)` (`Lemma 17`), fooling every
     width-`k` decision list, DNF, and CNF via `Theorem 3` (`aggm25_thm3_local_coupling_fools_*`),
     and certifies the exact rate-precision witness `(m^2 / n) = 2^{-m}` vs. `log₂ n / n` at
     `m = 4, n = 256` (`aggm25_lemma17_rate_precision_witness`).
   - Proves `Theorem 16` (`aggm25_thm16_surj_indep_and_depth3`): multiplicative
     `(k * 2^{-(m-1)}, k)`-wise independence for all `k ≤ 2^{m-1}` together with a constructive
     well-formed depth-3 `DeMorganAC0` circuit `surjCircuit m hm` of `≤ 4 * n^2` gates achieving
     `Pr_D = 0` and `Pr_U ≥ 1 / 2` for all `4 ≤ m`.
2. **Semi-Couplings Fail to Fool DNFs (`Section 2`, `Lemma 18` `[AGGM25-E7..E7b]` / `[P2-AGGM25-E8](b)`,
   `Theorem 19`):**
   - Defines `semiBitLen` with the restored `2 * m` factor (`[AGGM25-E7]`), explicitly refutes
     Lemma 18 line 895's `1 / r_{2m} ≤ 2^{-2m}` for `m = 1..5` (`[AGGM25-E7b]`), and certifies BOTH
     sharp Cold-P2 thresholds (`[P2-AGGM25-E8](b)`): `m = 19` fails vs. `∀ m ≥ 20` pass under
     `⌈0.7 · 2^m⌉`/`⌊0.693 · 2^m⌋`, and `m = 21` fails vs. `∀ m ≥ 22` pass under `r_k ≤ 2^k`.
   - Constructs `semiJoint h hh` (`1 ≤ h`, `m = 2 * h`) and `semiDNF h` (`(h + 3) * (2 * h)`-width
     positive DNF), proving `IsSemiCoupling (semiJoint h hh) ((tribesCols (2 * m) : ℝ)⁻¹)`,
     one-sided asymmetry `semiJoint_not_two_sided_semicoupling`, `1 / (16 * √h)` distinguishing
     advantage, and universal `Theorem 19` (`aggm25_thm19_semicoupling_fails_dnf` for `∀ N ≥ 2^200`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AGGM25LocalCouplingSeparations

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.AGGM25LocalCouplingCore
open PNP.AGGM25RandomDNFRefutationCore
open PNP.Boppana97AC0AvgSensTheorem
open PNP.Boppana97DNFInfluenceBoundCore

/-! ## Section 1: Aaronson's Surjectivity Distribution (`Def 15`, `Thm 16`, `Lem 17`) -/

section SurjectivitySection

/-- Number of `m`-bit blocks `N = m * 2^m` in Aaronson's Surjectivity distribution (`Def 15`). -/
abbrev surjBlocks (m : ℕ) : ℕ :=
  m * 2 ^ m

/-- Input bit-length `n = m^2 * 2^m` of Aaronson's Surjectivity distribution (`Def 15`). -/
abbrev surjSize (m : ℕ) : ℕ :=
  surjBlocks m * m

private theorem mapProbDist_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (g : β → γ) (f : α → β) (P : ProbDist α) :
    mapProbDist g (mapProbDist f P) = mapProbDist (g ∘ f) P := by
  ext c; unfold mapProbDist; simp only [Function.comp_def]
  have hpush : ∀ x : β,
      (if g x = c then ∑ ω : α, if f ω = x then P.p ω else 0 else 0) =
        ∑ ω : α, if g x = c ∧ f ω = x then P.p ω else 0 := fun x => by
    by_cases hx : g x = c <;> simp [hx]
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : g (f a) = c
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single (f a) (fun b _ hne => by simp [hne.symm])
      (fun h' => absurd (Finset.mem_univ _) h')]
    simp [h]
  · simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun b _ => by by_cases hfb : f a = b <;> simp_all

private theorem local_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private theorem two_pow_ge_two {m : ℕ} (hm : 1 ≤ m) : 2 ≤ 2 ^ m := by
  calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm

private theorem prodJointBoolDist_p (t n : ℕ) (μ : JointDist (Fin n → Bool) (Fin n → Bool))
    (x y : Fin (t * n) → Bool) :
    (prodJointBoolDist t n μ).p (x, y) =
      ∏ b : Fin t, μ.p ((flattenFunEquiv t n).symm x b, (flattenFunEquiv t n).symm y b) := by
  let xs := (flattenFunEquiv t n).symm x
  let ys := (flattenFunEquiv t n).symm y
  have hx_eq : x = flattenFunEquiv t n xs := ((flattenFunEquiv t n).apply_symm_apply x).symm
  have hy_eq : y = flattenFunEquiv t n ys := ((flattenFunEquiv t n).apply_symm_apply y).symm
  let splitEquiv : (Fin t → (Fin n → Bool) × (Fin n → Bool)) ≃
      (Fin t → Fin n → Bool) × (Fin t → Fin n → Bool) :=
    { toFun := fun f => (fun b => (f b).1, fun b => (f b).2)
      invFun := fun xy b => (xy.1 b, xy.2 b)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  unfold prodJointBoolDist mapProbDist
  dsimp only
  have huniq : ∀ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
      ((flattenFunEquiv t n (fun c => (f c).1), flattenFunEquiv t n (fun c => (f c).2)) =
        (x, y)) ↔ f = splitEquiv.symm (xs, ys) := by
    intro f
    constructor
    · intro h
      have h1' := (flattenFunEquiv t n).injective ((congrArg Prod.fst h).trans hx_eq)
      have h2' := (flattenFunEquiv t n).injective ((congrArg Prod.snd h).trans hy_eq)
      funext b
      exact Prod.ext (congrFun h1' b) (congrFun h2' b)
    · intro h; subst h; ext <;> simp [splitEquiv, hx_eq, hy_eq]
  have hsum :
      (∑ f : Fin t → (Fin n → Bool) × (Fin n → Bool),
        if (flattenFunEquiv t n (fun c => (f c).1), flattenFunEquiv t n (fun c => (f c).2)) =
          (x, y)
        then (BassilySmithShuffleSeparationCore.prodSeqProbDist
          ((Fin n → Bool) × (Fin n → Bool)) t (fun _ => μ)).p f
        else 0) =
        (BassilySmithShuffleSeparationCore.prodSeqProbDist
          ((Fin n → Bool) × (Fin n → Bool)) t (fun _ => μ)).p (splitEquiv.symm (xs, ys)) := by
    have h1 : ∀ f,
        (if (flattenFunEquiv t n (fun c => (f c).1),
              flattenFunEquiv t n (fun c => (f c).2)) = (x, y)
          then (BassilySmithShuffleSeparationCore.prodSeqProbDist
            ((Fin n → Bool) × (Fin n → Bool)) t (fun _ => μ)).p f else 0) =
          if f = splitEquiv.symm (xs, ys)
          then (BassilySmithShuffleSeparationCore.prodSeqProbDist
            ((Fin n → Bool) × (Fin n → Bool)) t (fun _ => μ)).p f else 0 := fun f => by
      simp [huniq f]
    simp_rw [h1]
    simp
  rw [hsum, prodSeqProbDist_p]
  rfl

private theorem prod_one_sub_ge_one_sub_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a t)
      have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a t)
      have ih' := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
      have h1a : 0 ≤ 1 - f a := sub_nonneg.mpr ha1
      have hmul : (1 - f a) * (1 - ∑ i ∈ t, f i) ≤ (1 - f a) * ∏ i ∈ t, (1 - f i) :=
        mul_le_mul_of_nonneg_left ih' h1a
      have hrem : 0 ≤ f a * ∑ i ∈ t, f i :=
        mul_nonneg ha0 (Finset.sum_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      nlinarith

private theorem surjBlockJoint_col_sum (m : ℕ) (hm : 1 ≤ m) (y x' : Fin m → Bool) :
    (∑ z : Fin m → Bool,
      if x' = y then if z = y then (0 : ℝ) else ((2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1))⁻¹
      else if z = x' then ((2 ^ m : ℝ))⁻¹ else 0) = ((2 ^ m : ℝ))⁻¹ := by
  have h2 : (2 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast two_pow_ge_two hm
  have hden1 : (2 ^ m : ℝ) - 1 ≠ 0 := by linarith
  have hden2 : (2 ^ m : ℝ) ≠ 0 := by linarith
  by_cases hxy : x' = y
  · simp only [hxy, ↓reduceIte]
    have hsum : (∑ z : Fin m → Bool,
        if z = y then (0 : ℝ) else ((2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1))⁻¹) =
        ∑ _z ∈ Finset.univ.erase y, ((2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1))⁻¹ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun z hz => by simp [(Finset.mem_erase.mp hz).1]
    have hcard_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast [hcard_pos]; field_simp [hden1, hden2]
  · simp only [hxy, ↓reduceIte]
    rw [Finset.sum_eq_single x' (fun z _ hz => by simp [hz]) (fun h => absurd (Finset.mem_univ _) h)]
    simp

/-- Single-block coupling `surjBlockJoint m hm y` for omitted block `y : Fin m → Bool`:
uniform `x' ~ {0, 1}^m`, and when `x' = y` resample `z` uniformly from `{0, 1}^m \ {y}`,
otherwise `z = x'`. -/
noncomputable def surjBlockJoint (m : ℕ) (hm : 1 ≤ m) (y : Fin m → Bool) :
    JointDist (Fin m → Bool) (Fin m → Bool) where
  p p' :=
    if p'.2 = y then
      if p'.1 = y then 0 else ((2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1))⁻¹
    else
      if p'.1 = p'.2 then ((2 ^ m : ℝ))⁻¹ else 0
  nonneg p' := by
    have h2 : (2 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast two_pow_ge_two hm
    have h1 : (0 : ℝ) < (2 ^ m : ℝ) - 1 := by linarith
    split_ifs <;> positivity
  sum_one := by
    have hden2 : (2 ^ m : ℝ) ≠ 0 := by positivity
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [surjBlockJoint_col_sum m hm y, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast; exact mul_inv_cancel₀ hden2

/-- `sndMargin (surjBlockJoint m hm y) = unifProbDist (Fin m → Bool)` for every `y`. -/
theorem sndMargin_surjBlockJoint (m : ℕ) (hm : 1 ≤ m) (y : Fin m → Bool) :
    sndMargin (surjBlockJoint m hm y) = unifProbDist (Fin m → Bool) := by
  ext x'
  rw [sndMargin_p]; dsimp only [surjBlockJoint]
  rw [surjBlockJoint_col_sum m hm y]; unfold unifProbDist
  simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- Pointwise mass formula for `fstMargin (surjBlockJoint m hm y)`. -/
theorem fstMargin_surjBlockJoint_p (m : ℕ) (hm : 1 ≤ m) (y z : Fin m → Bool) :
    (fstMargin (surjBlockJoint m hm y)).p z =
      if z = y then 0 else ((2 ^ m : ℝ) - 1)⁻¹ := by
  have h2 : (2 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast two_pow_ge_two hm
  have hden1 : (2 ^ m : ℝ) - 1 ≠ 0 := by linarith
  have hden2 : (2 ^ m : ℝ) ≠ 0 := by linarith
  rw [fstMargin_p]
  dsimp only [surjBlockJoint]
  by_cases hzy : z = y
  · simp only [hzy, ↓reduceIte]
    refine Finset.sum_eq_zero fun x' _ => ?_
    split_ifs with hxy <;> simp_all
  · simp only [hzy, ↓reduceIte]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
    have hy_term : (if y = y then ((2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1))⁻¹
        else if z = y then ((2 ^ m : ℝ))⁻¹ else 0) =
        ((2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1))⁻¹ := by simp
    have hrest : (∑ x' ∈ Finset.univ.erase y,
        (if x' = y then ((2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1))⁻¹
        else if z = x' then ((2 ^ m : ℝ))⁻¹ else 0)) = ((2 ^ m : ℝ))⁻¹ := by
      have hz_mem : z ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hzy, Finset.mem_univ z⟩
      rw [← Finset.add_sum_erase _ _ hz_mem]
      have hz_term : (if z = y then ((2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1))⁻¹
          else if z = z then ((2 ^ m : ℝ))⁻¹ else 0) = ((2 ^ m : ℝ))⁻¹ := by simp [hzy]
      have hother : (∑ x' ∈ (Finset.univ.erase y).erase z,
          (if x' = y then ((2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1))⁻¹
          else if z = x' then ((2 ^ m : ℝ))⁻¹ else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x' hx' => ?_
        have hxz : x' ≠ z := (Finset.mem_erase.mp hx').1
        have hxy : x' ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hx').2).1
        simp [hxy, hxz.symm]
      rw [hz_term, hother, add_zero]
    rw [hy_term, hrest]
    field_simp [hden1, hden2]
    ring

/-- **Full Joint Coupling for Aaronson's Surjectivity Distribution (`Def 15`, `Lem 17`):**
Uniform average over `y : Fin m → Bool` of `N`-fold independent block couplings
`prodJointBoolDist (surjBlocks m) m (surjBlockJoint m hm y)`. -/
noncomputable def surjJoint (m : ℕ) (hm : 1 ≤ m) :
    JointDist (Fin (surjSize m) → Bool) (Fin (surjSize m) → Bool) where
  p xy := ((2 ^ m : ℝ))⁻¹ *
    ∑ y : Fin m → Bool, (prodJointBoolDist (surjBlocks m) m (surjBlockJoint m hm y)).p xy
  nonneg xy := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun y _ => (prodJointBoolDist _ _ _).nonneg xy)
  sum_one := by
    have hden2 : (2 ^ m : ℝ) ≠ 0 := by positivity
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ y : Fin m → Bool,
        (∑ xy : (Fin (surjSize m) → Bool) × (Fin (surjSize m) → Bool),
          (prodJointBoolDist (surjBlocks m) m (surjBlockJoint m hm y)).p xy) = 1 :=
      fun y => (prodJointBoolDist (surjBlocks m) m (surjBlockJoint m hm y)).sum_one
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one]
    push_cast
    exact inv_mul_cancel₀ hden2

/-- Aaronson's Surjectivity distribution `surjDist m hm` as the first marginal of `surjJoint`. -/
noncomputable def surjDist (m : ℕ) (hm : 1 ≤ m) : ProbDist (Fin (surjSize m) → Bool) :=
  fstMargin (surjJoint m hm)

/-- Explicit point-mass formula for `surjDist m hm`. -/
theorem surjDist_p (m : ℕ) (hm : 1 ≤ m) (x : Fin (surjSize m) → Bool) :
    (surjDist m hm).p x = ((2 ^ m : ℝ))⁻¹ *
      ∑ y : Fin m → Bool,
        (prodBoolDist (surjBlocks m) m (fstMargin (surjBlockJoint m hm y))).p x := by
  unfold surjDist
  rw [fstMargin_p]
  dsimp only [surjJoint]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← fstMargin_p, (margins_prodJointBoolDist (surjBlocks m) m (surjBlockJoint m hm y)).1]

/-- `sndMargin (surjJoint m hm) = unifProbDist (Fin (surjSize m) → Bool)`. -/
theorem sndMargin_surjJoint (m : ℕ) (hm : 1 ≤ m) :
    sndMargin (surjJoint m hm) = unifProbDist (Fin (surjSize m) → Bool) := by
  have hden2 : (2 ^ m : ℝ) ≠ 0 := by positivity
  ext x'
  rw [sndMargin_p]
  dsimp only [surjJoint]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hy : ∀ y : Fin m → Bool,
      (∑ x : Fin (surjSize m) → Bool,
        (prodJointBoolDist (surjBlocks m) m (surjBlockJoint m hm y)).p (x, x')) =
        (unifProbDist (Fin (surjSize m) → Bool)).p x' := by
    intro y
    rw [← sndMargin_p, (margins_prodJointBoolDist (surjBlocks m) m (surjBlockJoint m hm y)).2,
      sndMargin_surjBlockJoint]
    unfold prodBoolDist
    rw [← unifProbDist_fin_eq_prodSeq (Fin m → Bool) (surjBlocks m),
      mapProbDist_equiv_unif (flattenFunEquiv (surjBlocks m) m)]
  simp_rw [hy, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, ← mul_assoc]
  push_cast
  rw [inv_mul_cancel₀ hden2, one_mul]

/-- **Lemma 17 Local Coupling (`surjJoint_isLocalCoupling`):**
`surjJoint m hm` is a two-sided `(1 / 2) ^ m`-local coupling between `surjDist m hm` and
the uniform distribution `unifProbDist (Fin (surjSize m) → Bool)`. -/
theorem surjJoint_isLocalCoupling (m : ℕ) (hm : 1 ≤ m) :
    IsLocalCoupling (surjJoint m hm) ((1 / 2 : ℝ) ^ m) := by
  have hε_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  have h2 : (2 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast two_pow_ge_two hm
  have hden1 : (2 ^ m : ℝ) - 1 ≠ 0 := by linarith
  have hden2 : (2 ^ m : ℝ) ≠ 0 := by linarith
  have hpow_inv : (1 / 2 : ℝ) ^ m = ((2 ^ m : ℝ))⁻¹ := by rw [one_div, inv_pow]
  have h1 : IsSemiCoupling (surjJoint m hm) ((1 / 2 : ℝ) ^ m) := by
    rw [isSemiCoupling_iff_mul _ hε_nn]
    intro x' k
    rw [sndMargin_surjJoint]
    let b₀ := (finProdFinEquiv.symm k).1
    let j₀ := (finProdFinEquiv.symm k).2
    let x's := (flattenFunEquiv (surjBlocks m) m).symm x'
    have hk_eq : k = finProdFinEquiv (b₀, j₀) := (finProdFinEquiv.apply_symm_apply k).symm
    have hy_term : ∀ y : Fin m → Bool,
        (∑ x : Fin (surjSize m) → Bool,
          if x k ≠ x' k then (prodJointBoolDist (surjBlocks m) m (surjBlockJoint m hm y)).p (x, x') else 0) ≤
          if x's b₀ = y then (unifProbDist (Fin (surjSize m) → Bool)).p x' else 0 := by
      intro y
      rw [Fintype.sum_equiv (flattenFunEquiv (surjBlocks m) m).symm _
        (fun xs => if xs b₀ j₀ ≠ x's b₀ j₀
          then ∏ b : Fin (surjBlocks m), (surjBlockJoint m hm y).p (xs b, x's b) else 0)
        (fun x => by
          have hxk : x k = ((flattenFunEquiv (surjBlocks m) m).symm x) b₀ j₀ := by
            change x k = x (finProdFinEquiv (b₀, j₀)); rw [← hk_eq]
          have hx'k : x' k = x's b₀ j₀ := by
            change x' k = x' (finProdFinEquiv (b₀, j₀)); rw [← hk_eq]
          rw [prodJointBoolDist_p, hxk, hx'k])]
      have hfactor :
          (∑ xs : Fin (surjBlocks m) → Fin m → Bool,
              if xs b₀ j₀ ≠ x's b₀ j₀
              then ∏ b : Fin (surjBlocks m), (surjBlockJoint m hm y).p (xs b, x's b) else 0) =
            ∏ b : Fin (surjBlocks m),
              ∑ z : Fin m → Bool,
                (if b = b₀ then (if z j₀ ≠ x's b j₀ then (surjBlockJoint m hm y).p (z, x's b) else 0)
                  else (surjBlockJoint m hm y).p (z, x's b)) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun xs _ => ?_
        conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
        conv_lhs =>
          arg 2
          rw [← Finset.mul_prod_erase Finset.univ (fun b => (surjBlockJoint m hm y).p (xs b, x's b))
            (Finset.mem_univ b₀)]
        have hr : (∏ b ∈ Finset.univ.erase b₀,
            (if b = b₀ then (if xs b j₀ ≠ x's b j₀ then (surjBlockJoint m hm y).p (xs b, x's b) else 0)
              else (surjBlockJoint m hm y).p (xs b, x's b))) =
            ∏ b ∈ Finset.univ.erase b₀, (surjBlockJoint m hm y).p (xs b, x's b) :=
          Finset.prod_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
        rw [hr]
        simp only [↓reduceIte]
        split_ifs <;> ring
      rw [hfactor]
      have hother : ∀ b : Fin (surjBlocks m),
          (∑ z : Fin m → Bool, (surjBlockJoint m hm y).p (z, x's b)) = ((2 ^ m : ℝ))⁻¹ := by
        intro b
        rw [← sndMargin_p, sndMargin_surjBlockJoint]
        unfold unifProbDist; simp [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
      have hrest_eq : (∏ b ∈ Finset.univ.erase b₀, ∑ z : Fin m → Bool,
          (if b = b₀ then (if z j₀ ≠ x's b j₀ then (surjBlockJoint m hm y).p (z, x's b) else 0)
            else (surjBlockJoint m hm y).p (z, x's b))) =
          ((2 ^ m : ℝ))⁻¹ ^ (surjBlocks m - 1) := by
        have hpt : ∀ b ∈ Finset.univ.erase b₀,
            (∑ z : Fin m → Bool,
              if b = b₀ then (if z j₀ ≠ x's b j₀ then (surjBlockJoint m hm y).p (z, x's b) else 0)
              else (surjBlockJoint m hm y).p (z, x's b)) = ((2 ^ m : ℝ))⁻¹ := fun b hb => by
          have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
          simp only [hne, ↓reduceIte]
          exact hother b
        rw [Finset.prod_congr rfl hpt, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ, Fintype.card_fin]
      rw [hrest_eq]
      simp only [↓reduceIte]
      have hunif_p : (unifProbDist (Fin (surjSize m) → Bool)).p x' =
          ((2 ^ m : ℝ))⁻¹ ^ (surjBlocks m) := by
        change ((Fintype.card (Fin (surjSize m) → Bool) : ℝ))⁻¹ = _
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        push_cast
        rw [show surjSize m = m * surjBlocks m by unfold surjSize; ring, inv_pow, pow_mul]
      rw [hunif_p]
      have hb₀_pos : 1 ≤ surjBlocks m := by
        have := b₀.isLt; omega
      by_cases hxy : x's b₀ = y
      · simp only [hxy, ↓reduceIte]
        have hle1 : (∑ z : Fin m → Bool,
            if z j₀ ≠ y j₀ then (surjBlockJoint m hm y).p (z, y) else 0) ≤
            ∑ z : Fin m → Bool, (surjBlockJoint m hm y).p (z, y) :=
          Finset.sum_le_sum fun z _ => by split_ifs <;> simp [(surjBlockJoint m hm y).nonneg _]
        have htot : (∑ z : Fin m → Bool, (surjBlockJoint m hm y).p (z, y)) = ((2 ^ m : ℝ))⁻¹ :=
          hxy ▸ hother b₀
        have hpow_eq : ((2 ^ m : ℝ))⁻¹ * ((2 ^ m : ℝ))⁻¹ ^ (surjBlocks m - 1) =
            ((2 ^ m : ℝ))⁻¹ ^ (surjBlocks m) := by
          conv_rhs => rw [show surjBlocks m = (surjBlocks m - 1) + 1 by omega, pow_succ']
        calc
          (∑ z : Fin m → Bool,
              if z j₀ ≠ y j₀ then (surjBlockJoint m hm y).p (z, y) else 0) *
              ((2 ^ m : ℝ))⁻¹ ^ (surjBlocks m - 1)
              ≤ ((2 ^ m : ℝ))⁻¹ * ((2 ^ m : ℝ))⁻¹ ^ (surjBlocks m - 1) :=
                mul_le_mul_of_nonneg_right (hle1.trans htot.le) (by positivity)
          _ = ((2 ^ m : ℝ))⁻¹ ^ (surjBlocks m) := hpow_eq
      · simp only [hxy, ↓reduceIte]
        have hzero : (∑ z : Fin m → Bool,
            if z j₀ ≠ x's b₀ j₀ then (surjBlockJoint m hm y).p (z, x's b₀) else 0) = 0 := by
          refine Finset.sum_eq_zero fun z _ => ?_
          dsimp only [surjBlockJoint]
          simp only [hxy, ↓reduceIte]
          by_cases hzx : z = x's b₀
          · subst hzx; simp
          · simp [hzx]
        rw [hzero, zero_mul]
    calc
      (∑ x : Fin (surjSize m) → Bool, if x k ≠ x' k then (surjJoint m hm).p (x, x') else 0)
          = ((2 ^ m : ℝ))⁻¹ * ∑ y : Fin m → Bool, ∑ x : Fin (surjSize m) → Bool,
              if x k ≠ x' k then (prodJointBoolDist (surjBlocks m) m (surjBlockJoint m hm y)).p (x, x')
              else 0 := by
            dsimp only [surjJoint]
            have hpush : ∀ x : Fin (surjSize m) → Bool,
                (if x k ≠ x' k then ((2 ^ m : ℝ))⁻¹ * ∑ y : Fin m → Bool,
                    (prodJointBoolDist (surjBlocks m) m (surjBlockJoint m hm y)).p (x, x') else 0) =
                  ∑ y : Fin m → Bool, ((2 ^ m : ℝ))⁻¹ * if x k ≠ x' k then
                    (prodJointBoolDist (surjBlocks m) m (surjBlockJoint m hm y)).p (x, x') else 0 :=
              fun x => by by_cases hx : x k ≠ x' k <;> simp [hx, Finset.mul_sum]
            simp_rw [hpush]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
      _ ≤ ((2 ^ m : ℝ))⁻¹ * ∑ y : Fin m → Bool,
            (if x's b₀ = y then (unifProbDist (Fin (surjSize m) → Bool)).p x' else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hy_term y) (by positivity)
      _ = (1 / 2 : ℝ) ^ m * (unifProbDist (Fin (surjSize m) → Bool)).p x' := by
          have hsum_single : (∑ y : Fin m → Bool,
              if x's b₀ = y then (unifProbDist (Fin (surjSize m) → Bool)).p x' else 0) =
              (unifProbDist (Fin (surjSize m) → Bool)).p x' := by
            rw [Finset.sum_eq_single (x's b₀) (fun y _ hy => by simp [hy.symm])
              (fun h => absurd (Finset.mem_univ _) h)]
            simp
          rw [hsum_single, hpow_inv]
  have h2_semi : IsSemiCoupling (swapJoint (surjJoint m hm)) ((1 / 2 : ℝ) ^ m) := by
    rw [isSemiCoupling_iff_mul _ hε_nn]
    intro x k
    rw [sndMargin_swapJoint]
    let b₀ := (finProdFinEquiv.symm k).1
    let j₀ := (finProdFinEquiv.symm k).2
    let xs := (flattenFunEquiv (surjBlocks m) m).symm x
    have hk_eq : k = finProdFinEquiv (b₀, j₀) := (finProdFinEquiv.apply_symm_apply k).symm
    have hpt_y : ∀ y : Fin m → Bool,
        (∑ x' : Fin (surjSize m) → Bool,
          if x' k ≠ x k then (prodJointBoolDist (surjBlocks m) m (surjBlockJoint m hm y)).p (x, x') else 0) ≤
          (1 / 2 : ℝ) ^ m * (prodBoolDist (surjBlocks m) m (fstMargin (surjBlockJoint m hm y))).p x := by
      intro y
      rw [Fintype.sum_equiv (flattenFunEquiv (surjBlocks m) m).symm _
        (fun x's => if x's b₀ j₀ ≠ xs b₀ j₀
          then ∏ b : Fin (surjBlocks m), (surjBlockJoint m hm y).p (xs b, x's b) else 0)
        (fun x' => by
          have hx'k : x' k = ((flattenFunEquiv (surjBlocks m) m).symm x') b₀ j₀ := by
            change x' k = x' (finProdFinEquiv (b₀, j₀)); rw [← hk_eq]
          have hxk : x k = xs b₀ j₀ := by
            change x k = x (finProdFinEquiv (b₀, j₀)); rw [← hk_eq]
          rw [prodJointBoolDist_p, hx'k, hxk])]
      have hfactor :
          (∑ x's : Fin (surjBlocks m) → Fin m → Bool,
              if x's b₀ j₀ ≠ xs b₀ j₀
              then ∏ b : Fin (surjBlocks m), (surjBlockJoint m hm y).p (xs b, x's b) else 0) =
            ∏ b : Fin (surjBlocks m),
              ∑ z : Fin m → Bool,
                (if b = b₀ then (if z j₀ ≠ xs b j₀ then (surjBlockJoint m hm y).p (xs b, z) else 0)
                  else (surjBlockJoint m hm y).p (xs b, z)) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun x's _ => ?_
        conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
        conv_lhs =>
          arg 2
          rw [← Finset.mul_prod_erase Finset.univ (fun b => (surjBlockJoint m hm y).p (xs b, x's b))
            (Finset.mem_univ b₀)]
        have hr : (∏ b ∈ Finset.univ.erase b₀,
            (if b = b₀ then (if x's b j₀ ≠ xs b j₀ then (surjBlockJoint m hm y).p (xs b, x's b) else 0)
              else (surjBlockJoint m hm y).p (xs b, x's b))) =
            ∏ b ∈ Finset.univ.erase b₀, (surjBlockJoint m hm y).p (xs b, x's b) :=
          Finset.prod_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
        rw [hr]
        simp only [↓reduceIte]
        split_ifs <;> ring
      have hprod_p :
          (prodBoolDist (surjBlocks m) m (fstMargin (surjBlockJoint m hm y))).p x =
            ∏ b : Fin (surjBlocks m), (fstMargin (surjBlockJoint m hm y)).p (xs b) := by
        unfold prodBoolDist mapProbDist
        dsimp only
        have hx_eq : x = flattenFunEquiv (surjBlocks m) m xs :=
          ((flattenFunEquiv (surjBlocks m) m).apply_symm_apply x).symm
        have huniq : ∀ xs' : Fin (surjBlocks m) → Fin m → Bool,
            flattenFunEquiv (surjBlocks m) m xs' = x ↔ xs' = xs := by
          intro xs'
          constructor
          · intro h; exact (flattenFunEquiv (surjBlocks m) m).injective (h.trans hx_eq)
          · intro h; subst h; exact hx_eq.symm
        have hs1 : (∑ xs' : Fin (surjBlocks m) → Fin m → Bool,
            if flattenFunEquiv (surjBlocks m) m xs' = x
            then (BassilySmithShuffleSeparationCore.prodSeqProbDist
              (Fin m → Bool) (surjBlocks m) (fun _ => fstMargin (surjBlockJoint m hm y))).p xs'
            else 0) =
            (BassilySmithShuffleSeparationCore.prodSeqProbDist
              (Fin m → Bool) (surjBlocks m) (fun _ => fstMargin (surjBlockJoint m hm y))).p xs := by
          have h1' : ∀ xs',
              (if flattenFunEquiv (surjBlocks m) m xs' = x
                then (BassilySmithShuffleSeparationCore.prodSeqProbDist
                  (Fin m → Bool) (surjBlocks m) (fun _ => fstMargin (surjBlockJoint m hm y))).p xs'
                else 0) =
                if xs' = xs
                then (BassilySmithShuffleSeparationCore.prodSeqProbDist
                  (Fin m → Bool) (surjBlocks m) (fun _ => fstMargin (surjBlockJoint m hm y))).p xs'
                else 0 := fun xs' => by simp [huniq xs']
          simp_rw [h1']; simp
        rw [hs1, prodSeqProbDist_p]
      rw [hfactor, hprod_p, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀),
        ← Finset.mul_prod_erase Finset.univ (fun b => (fstMargin (surjBlockJoint m hm y)).p (xs b))
          (Finset.mem_univ b₀)]
      have hrest : (∏ b ∈ Finset.univ.erase b₀, ∑ z : Fin m → Bool,
          (if b = b₀ then (if z j₀ ≠ xs b j₀ then (surjBlockJoint m hm y).p (xs b, z) else 0)
            else (surjBlockJoint m hm y).p (xs b, z))) =
          ∏ b ∈ Finset.univ.erase b₀, (fstMargin (surjBlockJoint m hm y)).p (xs b) := by
        refine Finset.prod_congr rfl fun b hb => ?_
        have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
        simp only [hne, ↓reduceIte]
        exact (fstMargin_p _ _).symm
      rw [hrest, ← mul_assoc]
      have hrest_nn : 0 ≤ ∏ b ∈ Finset.univ.erase b₀, (fstMargin (surjBlockJoint m hm y)).p (xs b) :=
        Finset.prod_nonneg fun b _ => (fstMargin _).nonneg _
      refine mul_le_mul_of_nonneg_right ?_ hrest_nn
      simp only [↓reduceIte]
      have hhead : (∑ z : Fin m → Bool,
          if z j₀ ≠ xs b₀ j₀ then (surjBlockJoint m hm y).p (xs b₀, z) else 0) ≤
          (1 / 2 : ℝ) ^ m * (fstMargin (surjBlockJoint m hm y)).p (xs b₀) := by
        rw [fstMargin_surjBlockJoint_p]
        by_cases hxy : xs b₀ = y
        · simp only [hxy, ↓reduceIte, mul_zero]
          have h0 : (∑ z : Fin m → Bool,
              if z j₀ ≠ y j₀ then (surjBlockJoint m hm y).p (y, z) else 0) = 0 :=
            Finset.sum_eq_zero fun z _ => by
              dsimp only [surjBlockJoint]; split_ifs with hzy hzne <;> simp_all
          simpa [hxy] using h0.le
        · simp only [hxy, ↓reduceIte]
          have hle_y : (∑ z : Fin m → Bool,
              if z j₀ ≠ xs b₀ j₀ then (surjBlockJoint m hm y).p (xs b₀, z) else 0) ≤
              (surjBlockJoint m hm y).p (xs b₀, y) := by
            have hpt : ∀ z : Fin m → Bool,
                (if z j₀ ≠ xs b₀ j₀ then (surjBlockJoint m hm y).p (xs b₀, z) else 0) ≤
                  if z = y then (surjBlockJoint m hm y).p (xs b₀, y) else 0 := fun z => by
              by_cases hzy : z = y
              · simp only [hzy, ↓reduceIte]
                split_ifs <;> simp [(surjBlockJoint m hm y).nonneg _]
              · have h0 : (surjBlockJoint m hm y).p (xs b₀, z) = 0 ∨ z = xs b₀ := by
                  dsimp only [surjBlockJoint]
                  simp only [hzy, ↓reduceIte]
                  by_cases heq : xs b₀ = z
                  · exact Or.inr heq.symm
                  · left; simp [heq]
                rcases h0 with hp0 | rfl
                · split_ifs <;> simp [hp0, hzy]
                · simp [hzy]
            calc
              _ ≤ ∑ z : Fin m → Bool, if z = y then (surjBlockJoint m hm y).p (xs b₀, y) else 0 :=
                  Finset.sum_le_sum fun z _ => hpt z
              _ = (surjBlockJoint m hm y).p (xs b₀, y) := by simp
          have hy_val : (surjBlockJoint m hm y).p (xs b₀, y) =
              (1 / 2 : ℝ) ^ m * ((2 ^ m : ℝ) - 1)⁻¹ := by
            dsimp only [surjBlockJoint]
            simp only [↓reduceIte, hxy, hpow_inv]
            rw [mul_inv]
          exact hle_y.trans hy_val.le
      exact hhead
    calc
      (∑ x' : Fin (surjSize m) → Bool,
          if x' k ≠ x k then (swapJoint (surjJoint m hm)).p (x', x) else 0)
          = ((2 ^ m : ℝ))⁻¹ * ∑ y : Fin m → Bool, ∑ x' : Fin (surjSize m) → Bool,
              if x' k ≠ x k then (prodJointBoolDist (surjBlocks m) m (surjBlockJoint m hm y)).p (x, x')
              else 0 := by
            have hswap : ∀ x', (swapJoint (surjJoint m hm)).p (x', x) = (surjJoint m hm).p (x, x') :=
              fun x' => swapJoint_p _ _ _
            simp_rw [hswap]
            dsimp only [surjJoint]
            have hpush : ∀ x' : Fin (surjSize m) → Bool,
                (if x' k ≠ x k then ((2 ^ m : ℝ))⁻¹ * ∑ y : Fin m → Bool,
                    (prodJointBoolDist (surjBlocks m) m (surjBlockJoint m hm y)).p (x, x') else 0) =
                  ∑ y : Fin m → Bool, ((2 ^ m : ℝ))⁻¹ * if x' k ≠ x k then
                    (prodJointBoolDist (surjBlocks m) m (surjBlockJoint m hm y)).p (x, x') else 0 :=
              fun x' => by by_cases hx' : x' k ≠ x k <;> simp [hx', Finset.mul_sum]
            simp_rw [hpush]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
      _ ≤ ((2 ^ m : ℝ))⁻¹ * ∑ y : Fin m → Bool,
            ((1 / 2 : ℝ) ^ m * (prodBoolDist (surjBlocks m) m (fstMargin (surjBlockJoint m hm y))).p x) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt_y y) (by positivity)
      _ = (1 / 2 : ℝ) ^ m * (surjDist m hm).p x := by
          rw [← Finset.mul_sum, surjDist_p m hm x]
          ring
  exact ⟨h1, h2_semi⟩

/-- **Lemma 17 (`aggm25_lemma17_surj_local_coupling`):**
Via `Theorem 3` (`aggm25_thm3_local_coupling_fools_*`) and `surjJoint_isLocalCoupling`,
`surjDist m hm` fools every width-`k` decision list, DNF, and CNF with error at most
`2 * k * 2^{-m} = 2 * k * (m^2 / surjSize m)`. -/
theorem aggm25_lemma17_surj_local_coupling (m k : ℕ) (hm : 1 ≤ m) :
    ((1 / 2 : ℝ) ^ m = (m ^ 2 : ℝ) / (surjSize m : ℝ)) ∧
    (∀ L : TermDL (surjSize m), L.hasWidth k →
      |probEvent (surjDist m hm) (fun x => L.eval x = true) -
        probEvent (unifProbDist (Fin (surjSize m) → Bool)) (fun u => L.eval u = true)| ≤
        2 * (k : ℝ) * ((1 / 2 : ℝ) ^ m)) ∧
    (∀ F : DNF (surjSize m), F.hasWidth k →
      |probEvent (surjDist m hm) (fun x => F.eval x = true) -
        probEvent (unifProbDist (Fin (surjSize m) → Bool)) (fun u => F.eval u = true)| ≤
        2 * (k : ℝ) * ((1 / 2 : ℝ) ^ m)) ∧
    (∀ C : CNF (surjSize m), C.hasWidth k →
      |probEvent (surjDist m hm) (fun x => C.eval x = true) -
        probEvent (unifProbDist (Fin (surjSize m) → Bool)) (fun u => C.eval u = true)| ≤
        2 * (k : ℝ) * ((1 / 2 : ℝ) ^ m)) := by
  have hlc := surjJoint_isLocalCoupling m hm
  have hε : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hrate : (1 / 2 : ℝ) ^ m = (m ^ 2 : ℝ) / (surjSize m : ℝ) := by
    unfold surjSize surjBlocks
    push_cast
    rw [one_div, inv_pow]
    have h2pos : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hm_pos.ne', h2pos]
  have hdl : ∀ L : TermDL (surjSize m), L.hasWidth k →
      |probEvent (surjDist m hm) (fun x => L.eval x = true) -
        probEvent (unifProbDist (Fin (surjSize m) → Bool)) (fun u => L.eval u = true)| ≤
        2 * (k : ℝ) * ((1 / 2 : ℝ) ^ m) := fun L hk => by
    have ht := (aggm25_thm3_local_coupling_fools_decision_list hε hlc L hk).2.2
    rwa [sndMargin_surjJoint] at ht
  have hdnf : ∀ F : DNF (surjSize m), F.hasWidth k →
      |probEvent (surjDist m hm) (fun x => F.eval x = true) -
        probEvent (unifProbDist (Fin (surjSize m) → Bool)) (fun u => F.eval u = true)| ≤
        2 * (k : ℝ) * ((1 / 2 : ℝ) ^ m) := fun F hk => by
    have ht := (aggm25_thm3_local_coupling_fools_dnf hε hlc F hk).2
    rwa [sndMargin_surjJoint] at ht
  have hcnf : ∀ C : CNF (surjSize m), C.hasWidth k →
      |probEvent (surjDist m hm) (fun x => C.eval x = true) -
        probEvent (unifProbDist (Fin (surjSize m) → Bool)) (fun u => C.eval u = true)| ≤
        2 * (k : ℝ) * ((1 / 2 : ℝ) ^ m) := fun C hk => by
    have ht := (aggm25_thm3_local_coupling_fools_cnf hε hlc C hk).2
    rwa [sndMargin_surjJoint] at ht
  exact ⟨hrate, hdl, hdnf, hcnf⟩

/-- **Lemma 17 Rate-Precision Witness:**
At `m = 4` (`n = surjSize 4 = 256`), `log₂ n / n = 8 / 256 = 1 / 32` strictly understates the
true `surjJoint` coupling parameter `2^{-m} = m^2 / n = 1 / 16` by a factor of `2` (while
`(log₂ n)^2 / n = 1 / 4` gives the valid upper bound). -/
theorem aggm25_lemma17_rate_precision_witness :
    surjSize 4 = 256 ∧
      ((Nat.log 2 (surjSize 4) : ℝ) / (surjSize 4 : ℝ) = 1 / 32) ∧
      ((1 / 2 : ℝ) ^ 4 = 1 / 16) ∧
      (Nat.log 2 (surjSize 4) : ℝ) / (surjSize 4 : ℝ) < (1 / 2 : ℝ) ^ 4 := by
  have hsz : surjSize 4 = 256 := by decide
  have hlog : Nat.log 2 256 = 8 := by decide
  rw [hsz, hlog]
  norm_num

/-- Explicit depth-3 `DeMorganAC0` circuit `surjCircuit m hm` computing `Surj_m`:
outputs `true` iff every `y : Fin m → Bool` appears as at least one `m`-bit block of `x`. -/
def surjCircuit (m : ℕ) : DeMorganAC0 (surjSize m) :=
  let N := surjBlocks m
  let n := surjSize m
  let L0 := 2 * n
  let L1 := N * 2 ^ m
  let L2 := 2 ^ m
  let litGates : List (DMGate n) :=
    (List.finRange n).flatMap fun u => [.lit ⟨u, true⟩, .lit ⟨u, false⟩]
  let blockEqGates : List (DMGate n) :=
    (List.finRange (N * 2 ^ m)).map fun q =>
      let p := finProdFinEquiv.symm q
      let y := (bitAddrEquiv m).symm p.2
      .andGate ((List.finRange m).map fun j =>
        2 * (finProdFinEquiv (p.1, j)).val + if y j then 0 else 1)
  let hitYGates : List (DMGate n) :=
    (List.finRange (2 ^ m)).map fun yk =>
      .orGate ((List.finRange N).map fun b => L0 + (finProdFinEquiv (b, yk)).val)
  let topGate : DMGate n := .andGate ((List.finRange L2).map fun yk => L0 + L1 + yk.val)
  { gates := litGates ++ blockEqGates ++ hitYGates ++ [topGate]
    output := L0 + L1 + L2 }

private theorem surjCircuit_eval_wellFormed (m : ℕ) :
    (surjCircuit m).WellFormed ∧
      (surjCircuit m).depth ≤ 3 ∧
      (surjCircuit m).gates.length = 2 * surjSize m + surjBlocks m * 2 ^ m + 2 ^ m + 1 ∧
      ∀ x : Fin (surjSize m) → Bool,
        (surjCircuit m).eval x = true ↔
          ∀ y : Fin m → Bool, ∃ b : Fin (surjBlocks m),
            (fun j : Fin m => x (finProdFinEquiv (b, j))) = y := by
  let N := surjBlocks m
  let n := surjSize m
  let L0 := 2 * n
  let L1 := N * 2 ^ m
  let L2 := 2 ^ m
  let litGates : List (DMGate n) :=
    (List.finRange n).flatMap fun u => [.lit ⟨u, true⟩, .lit ⟨u, false⟩]
  let blockEqGates : List (DMGate n) :=
    (List.finRange L1).map fun q =>
      let p := finProdFinEquiv.symm q
      let y := (bitAddrEquiv m).symm p.2
      .andGate ((List.finRange m).map fun j =>
        2 * (finProdFinEquiv (p.1, j)).val + if y j then 0 else 1)
  let hitYGates : List (DMGate n) :=
    (List.finRange L2).map fun yk =>
      .orGate ((List.finRange N).map fun b => L0 + (finProdFinEquiv (b, yk)).val)
  let topGate : DMGate n := .andGate ((List.finRange L2).map fun yk => L0 + L1 + yk.val)
  let g12 := litGates ++ blockEqGates
  let g123 := g12 ++ hitYGates
  let gAll := g123 ++ [topGate]
  let gs := (surjCircuit m).gates
  have hlit_len : litGates.length = L0 := by
    have hlen_flat : ∀ l : List (Fin n),
        (l.flatMap fun u => [DMGate.lit ⟨u, true⟩, DMGate.lit ⟨u, false⟩]).length =
          2 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons u us ih => simp [List.flatMap_cons, ih]; omega
    rw [show litGates.length = _ from hlen_flat (List.finRange n), List.length_finRange]
  have hb_len : blockEqGates.length = L1 := by simp [blockEqGates, L1]
  have hh_len : hitYGates.length = L2 := by simp [hitYGates, L2]
  have hg12_len : g12.length = L0 + L1 := by simp only [g12, List.length_append, hlit_len, hb_len]
  have hg123_len : g123.length = L0 + L1 + L2 := by
    simp only [g123, List.length_append, hg12_len, hh_len]
  have hgAll_len : gAll.length = L0 + L1 + L2 + 1 := by
    simp only [gAll, List.length_append, hg123_len, List.length_singleton]
  have hgs_eq : gs = gAll := rfl
  have hgs_len : gs.length = L0 + L1 + L2 + 1 := hgAll_len
  have hwf : (surjCircuit m).WellFormed := by
    refine ⟨by change L0 + L1 + L2 < gs.length; rw [hgs_len]; omega, fun ⟨i, hi⟩ => ?_⟩
    have hi_tot : i < L0 + L1 + L2 + 1 := by rw [← hgs_len]; exact hi
    by_cases hi0 : i < L0
    · have hi' : i < litGates.length := hlit_len.symm ▸ hi0
      have hi1 : i < g12.length := by rw [hg12_len]; omega
      have hi2 : i < g123.length := by rw [hg123_len]; omega
      have hget : gs[i]'hi = litGates[i]'hi' := by
        change gAll[i]'(hgAll_len.symm ▸ hi_tot) = _
        rw [List.getElem_append_left hi2, List.getElem_append_left hi1, List.getElem_append_left hi']
      rw [hget]
      have hmem : litGates[i]'hi' ∈ litGates := List.getElem_mem hi'
      simp only [litGates, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.mem_nil_iff, or_false] at hmem
      rcases hmem with ⟨u, h | h⟩ <;> · dsimp only [litGates]; rw [h]; rfl
    · by_cases hi1 : i < L0 + L1
      · have hk : i - L0 < blockEqGates.length := by rw [hb_len]; omega
        have hi1' : i < g12.length := by rw [hg12_len]; omega
        have hi2 : i < g123.length := by rw [hg123_len]; omega
        have hget : gs[i]'hi = blockEqGates[i - L0]'hk := by
          change gAll[i]'(hgAll_len.symm ▸ hi_tot) = _
          rw [List.getElem_append_left hi2, List.getElem_append_left hi1',
            List.getElem_append_right (by rw [hlit_len]; omega)]
          simp [hlit_len]
        rw [hget]
        simp only [blockEqGates, List.getElem_map, List.getElem_finRange, DMGate.valid,
          List.all_eq_true, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
        rintro idx ⟨j, rfl⟩
        have hlt_sub : ∀ (a : ℕ) (b : Fin N), (finProdFinEquiv (b, j)).val < n →
            a ≤ 1 → 2 * (finProdFinEquiv (b, j)).val + a < 2 * n := fun _ _ hb ha => by omega
        refine Nat.lt_of_lt_of_le (hlt_sub _ _ (Fin.isLt _) ?_) (by dsimp only [L0] at hi0; omega)
        split_ifs <;> omega
      · by_cases hi2 : i < L0 + L1 + L2
        · have hk : i - (L0 + L1) < hitYGates.length := by rw [hh_len]; omega
          have hi2' : i < g123.length := by rw [hg123_len]; omega
          have hge : g12.length ≤ i := by rw [hg12_len]; omega
          have hget : gs[i]'hi = hitYGates[i - (L0 + L1)]'hk := by
            change gAll[i]'(hgAll_len.symm ▸ hi_tot) = _
            rw [List.getElem_append_left hi2', List.getElem_append_right hge]
            simp [hg12_len]
          rw [hget]
          simp only [hitYGates, List.getElem_map, List.getElem_finRange, DMGate.valid,
            List.all_eq_true, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
          rintro idx ⟨b, rfl⟩
          have hlt_q := (finProdFinEquiv (b, (⟨i - (L0 + L1), by dsimp only [L2]; omega⟩ : Fin L2))).isLt
          dsimp only [L1, L2] at hlt_q ⊢
          omega
        · have hi_top : i = L0 + L1 + L2 := by omega
          have hget : gs[i]'hi = topGate := by
            subst hi_top
            change gAll[L0 + L1 + L2]'(hgAll_len.symm ▸ hi_tot) = _
            rw [List.getElem_append_right (by rw [hg123_len])]
            simp only [hg123_len, Nat.sub_self, List.getElem_singleton]
          rw [hget]
          simp only [topGate, DMGate.valid, List.all_eq_true, List.mem_map, List.mem_finRange,
            true_and, decide_eq_true_eq]
          rintro idx ⟨yk, rfl⟩
          omega
  have hm_eval_len : ∀ (x : Fin n → Bool) (gs' : List (DMGate n)) (prev : List Bool),
      (dmEvalGates x gs' prev).length = prev.length + gs'.length := by
    intro x gs'
    induction gs' with
    | nil => intro prev; simp [dmEvalGates]
    | cons g rest ih =>
        intro prev
        simp only [dmEvalGates, List.foldl_cons] at ih ⊢
        rw [ih]; simp; omega
  have hm_eval_prev : ∀ (x : Fin n → Bool) (gs' : List (DMGate n)) (prev : List Bool) {k : ℕ},
      k < prev.length → (dmEvalGates x gs' prev).getD k false = prev.getD k false := by
    intro x gs'
    induction gs' with
    | nil => intro prev k _; rfl
    | cons g rest ih =>
        intro prev k hk
        simp only [dmEvalGates, List.foldl_cons] at ih ⊢
        rw [ih _ (by simp; omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  have hm_eval_getD : ∀ (x : Fin n → Bool) {k : ℕ} (hk : k < gs.length),
      (dmEvalGates x gs []).getD k false =
        (gs[k]'hk).eval x (dmEvalGates x gs []) := by
    intro x k hk
    have htake : gs = gs.take k ++ [gs[k]'hk] ++ gs.drop (k + 1) := by
      rw [List.take_append_getElem hk]
      exact (List.take_append_drop (k + 1) gs).symm
    have hlen_take : (dmEvalGates x (gs.take k) []).length = k := by
      rw [hm_eval_len, List.length_nil, zero_add, List.length_take, Nat.min_eq_left hk.le]
    have hdm_app : ∀ (a b : List (DMGate n)) (prev : List Bool),
        dmEvalGates x (a ++ b) prev = dmEvalGates x b (dmEvalGates x a prev) :=
      fun _ _ _ => List.foldl_append
    have hres : (dmEvalGates x gs []).getD k false =
        (gs[k]'hk).eval x (dmEvalGates x (gs.take k) []) := by
      conv_lhs => rw [htake]
      rw [hdm_app, hdm_app, hm_eval_prev x (gs.drop (k + 1)) _ (by
        rw [show dmEvalGates x [gs[k]'hk] (dmEvalGates x (gs.take k) []) =
          dmEvalGates x (gs.take k) [] ++ [(gs[k]'hk).eval x (dmEvalGates x (gs.take k) [])] from rfl]
        simp [hlen_take])]
      change (dmEvalGates x (gs.take k) [] ++
        [(gs[k]'hk).eval x (dmEvalGates x (gs.take k) [])]).getD k false = _
      simp [List.getD_eq_getElem?_getD, hlen_take]
    rw [hres]
    have hvalid_k : (gs[k]'hk).valid k = true := hwf.2 ⟨k, hk⟩
    have hpref_agree : ∀ j < k, (dmEvalGates x gs []).getD j false =
        (dmEvalGates x (gs.take k) []).getD j false := fun j hj => by
      have hsp : gs = gs.take k ++ gs.drop k := (List.take_append_drop k gs).symm
      conv_lhs => rw [hsp, hdm_app]
      exact hm_eval_prev x (gs.drop k) (dmEvalGates x (gs.take k) []) (by rw [hlen_take]; exact hj)
    have hlist_congr : ∀ (cs : List ℕ) (p q : ℕ → Bool), (∀ j ∈ cs, p j = q j) →
        cs.all p = cs.all q ∧ cs.any p = cs.any q := fun cs p q hpq => by
      induction cs with
      | nil => exact ⟨rfl, rfl⟩
      | cons j rest ih =>
          obtain ⟨h1, h2⟩ := ih fun j' hj' => hpq j' (List.mem_cons_of_mem _ hj')
          simp only [List.all_cons, List.any_cons, hpq j List.mem_cons_self, h1, h2, and_self]
    generalize hg : gs[k]'hk = g at hvalid_k ⊢
    cases g
    · rfl
    · rfl
    · rename_i cs
      simp only [DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hvalid_k
      simp only [DMGate.eval]
      exact (hlist_congr cs _ _ fun j hj => (hpref_agree j (hvalid_k j hj)).symm).1
    · rename_i cs
      simp only [DMGate.valid, List.all_eq_true, decide_eq_true_eq] at hvalid_k
      simp only [DMGate.eval]
      exact (hlist_congr cs _ _ fun j hj => (hpref_agree j (hvalid_k j hj)).symm).2
  have hdepth_foldl_max : ∀ (ds : List ℕ) (cs : List ℕ) (M init : ℕ),
      init ≤ M → (∀ j ∈ cs, ds.getD j 0 ≤ M) →
      cs.foldl (fun acc j => max acc (ds.getD j 0)) init ≤ M := by
    intro ds cs M
    induction cs with
    | nil => intro init hi _; exact hi
    | cons j rest ih =>
        intro init hi hj
        simp only [List.foldl_cons]
        exact ih (max init (ds.getD j 0)) (max_le hi (hj j List.mem_cons_self))
          (fun j' hj' => hj j' (List.mem_cons_of_mem _ hj'))
  have hds_len : ∀ (gs' : List (DMGate n)) (ds : List ℕ),
      (gs'.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds).length = ds.length + gs'.length := by
    intro gs'
    induction gs' with
    | nil => intro ds; simp
    | cons g rest ih => intro ds; simp only [List.foldl_cons]; rw [ih]; simp; omega
  have hds_prev : ∀ (gs' : List (DMGate n)) (ds : List ℕ) {k : ℕ}, k < ds.length →
      (gs'.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds).getD k 0 = ds.getD k 0 := by
    intro gs'
    induction gs' with
    | nil => intro ds k _; rfl
    | cons g rest ih =>
        intro ds k hk
        simp only [List.foldl_cons]
        rw [ih _ (by simp; omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  have hdepth_le3 : (surjCircuit m).depth ≤ 3 := by
    have hlayer0 : ∀ ds0 : List ℕ, ds0.length = 0 →
        ∀ k < (litGates.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds0).length,
          (litGates.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds0).getD k 0 = 0 := by
      have hlit_all : ∀ g ∈ litGates, ∃ l, g = DMGate.lit l := fun g hg => by
        simp only [litGates, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
          List.mem_nil_iff, or_false] at hg
        rcases hg with ⟨u, rfl | rfl⟩ <;> exact ⟨_, rfl⟩
      have hgen : ∀ (gs' : List (DMGate n)) (ds : List ℕ),
          (∀ g ∈ gs', ∃ l, g = DMGate.lit l) →
          (∀ k < ds.length, ds.getD k 0 = 0) →
          ∀ k < (gs'.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds).length,
            (gs'.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds).getD k 0 = 0 := by
        intro gs'
        induction gs' with
        | nil => intro ds _ hds k hk; exact hds k hk
        | cons g rest ih =>
            intro ds hgs' hds k hk
            simp only [List.foldl_cons] at hk ⊢
            obtain ⟨l, rfl⟩ := hgs' g List.mem_cons_self
            refine ih (ds ++ [0]) (fun g' hg' => hgs' g' (List.mem_cons_of_mem _ hg')) ?_ k hk
            intro k' hk'
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hk')) with hlt | heq
            · have h1 := hds k' hlt
              simp only [List.getD_eq_getElem?_getD] at h1 ⊢
              rw [List.getElem?_append_left hlt]; exact h1
            · subst heq; simp [List.getD_eq_getElem?_getD]
      intro ds0 hlen0
      obtain rfl := List.eq_nil_of_length_eq_zero hlen0
      exact hgen litGates [] hlit_all (fun _ h => by simp at h)
    have hstep_gen : ∀ (gs' : List (DMGate n)) (M : ℕ) (ds : List ℕ),
        (∀ k < ds.length, ds.getD k 0 ≤ M) →
        (∀ g ∈ gs', match g with
          | .lit _ | .const _ => True
          | .andGate cs | .orGate cs => 1 ≤ M ∧ ∀ j ∈ cs, j < ds.length ∧ ds.getD j 0 ≤ M - 1) →
        ∀ k < (gs'.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds).length,
          (gs'.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds).getD k 0 ≤ M := by
      intro gs' M
      induction gs' with
      | nil => intro ds hds _ k hk; exact hds k hk
      | cons g rest ih =>
          intro ds hds hg k hk
          simp only [List.foldl_cons] at hk ⊢
          have hg0 := hg g List.mem_cons_self
          have hnew_le : dmGateDepth ds g ≤ M := by
            cases g
            · simp [dmGateDepth]
            · simp [dmGateDepth]
            · rename_i cs
              have hfl := hdepth_foldl_max ds cs (M - 1) 0 (Nat.zero_le _) (fun j hj => (hg0.2 j hj).2)
              simp only [dmGateDepth]; omega
            · rename_i cs
              have hfl := hdepth_foldl_max ds cs (M - 1) 0 (Nat.zero_le _) (fun j hj => (hg0.2 j hj).2)
              simp only [dmGateDepth]; omega
          refine ih (ds ++ [dmGateDepth ds g]) ?_ ?_ k hk
          · intro k' hk'
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hk')) with hlt | heq
            · simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using hds k' hlt
            · subst heq; simpa [List.getD_eq_getElem?_getD] using hnew_le
          · intro g' hg'
            have h1 := hg g' (List.mem_cons_of_mem _ hg')
            cases g'
            · trivial
            · trivial
            · rename_i cs'
              refine ⟨h1.1, fun j hj => ⟨?_, ?_⟩⟩
              · rw [List.length_append, List.length_singleton]
                exact Nat.lt_succ_of_lt (h1.2 j hj).1
              · have hjlt := (h1.2 j hj).1
                simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt] using (h1.2 j hj).2
            · rename_i cs'
              refine ⟨h1.1, fun j hj => ⟨?_, ?_⟩⟩
              · rw [List.length_append, List.length_singleton]
                exact Nat.lt_succ_of_lt (h1.2 j hj).1
              · have hjlt := (h1.2 j hj).1
                simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt] using (h1.2 j hj).2
    let ds0 := litGates.foldl (fun acc g => acc ++ [dmGateDepth acc g]) []
    let ds1 := blockEqGates.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds0
    let ds2 := hitYGates.foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds1
    let ds3 := [topGate].foldl (fun acc g => acc ++ [dmGateDepth acc g]) ds2
    have hds0_len : ds0.length = L0 := by simp [ds0, hds_len, hlit_len]
    have hds1_len : ds1.length = L0 + L1 := by simp [ds1, hds_len, hb_len, hds0_len]
    have hds2_len : ds2.length = L0 + L1 + L2 := by simp [ds2, hds_len, hh_len, hds1_len]
    have hds1_le : ∀ k < ds1.length, ds1.getD k 0 ≤ 1 := hstep_gen blockEqGates 1 ds0
      (fun k hk => by rw [hlayer0 [] rfl k (by simpa [ds0] using hk)]; omega)
      (fun g hg => by
        simp only [blockEqGates, List.mem_map, List.mem_finRange, true_and] at hg
        obtain ⟨q, rfl⟩ := hg
        refine ⟨le_rfl, fun j hj => ?_⟩
        simp only [List.mem_map, List.mem_finRange, true_and] at hj
        obtain ⟨j', rfl⟩ := hj
        have hlt : 2 * (finProdFinEquiv ((finProdFinEquiv.symm q).1, j')).val +
            (if ((bitAddrEquiv m).symm (finProdFinEquiv.symm q).2) j' then 0 else 1) < L0 := by
          have hq2 : (finProdFinEquiv ((finProdFinEquiv.symm q).1, j')).val < n :=
            (finProdFinEquiv _).isLt
          dsimp only [L0]; split_ifs <;> omega
        refine ⟨hds0_len ▸ hlt, ?_⟩
        rw [hlayer0 [] rfl _ (by simpa [ds0, hds_len, hlit_len] using hlt)])
    have hds2_le : ∀ k < ds2.length, ds2.getD k 0 ≤ 2 := hstep_gen hitYGates 2 ds1
      (fun k hk => (hds1_le k hk).trans (by omega))
      (fun g hg => by
        simp only [hitYGates, List.mem_map, List.mem_finRange, true_and] at hg
        obtain ⟨yk, rfl⟩ := hg
        refine ⟨by omega, fun j hj => ?_⟩
        simp only [List.mem_map, List.mem_finRange, true_and] at hj
        obtain ⟨b, rfl⟩ := hj
        have hlt : L0 + (finProdFinEquiv (b, yk)).val < L0 + L1 := by
          have hq := (finProdFinEquiv (b, yk)).isLt
          dsimp only [L2] at hq; dsimp only [L1]; omega
        exact ⟨hds1_len ▸ hlt, (hds1_le _ (hds1_len ▸ hlt)).trans (by omega)⟩)
    have hds3_le : ∀ k < ds3.length, ds3.getD k 0 ≤ 3 := hstep_gen [topGate] 3 ds2
      (fun k hk => (hds2_le k hk).trans (by omega))
      (fun g hg => by
        simp only [List.mem_singleton] at hg
        subst hg
        refine ⟨by omega, fun j hj => ?_⟩
        simp only [List.mem_map, List.mem_finRange, true_and] at hj
        obtain ⟨yk, rfl⟩ := hj
        have hlt : L0 + L1 + yk.val < L0 + L1 + L2 := by have := yk.isLt; omega
        exact ⟨hds2_len ▸ hlt, hds2_le _ (hds2_len ▸ hlt)⟩)
    have hfold_eq : dmDepths (surjCircuit m).gates = ds3 := by
      unfold dmDepths
      change (litGates ++ blockEqGates ++ hitYGates ++ [topGate]).foldl _ [] = ds3
      rw [List.foldl_append, List.foldl_append, List.foldl_append]
    have hfold_max : ∀ (l : List ℕ) (init : ℕ), init ≤ 3 → (∀ a ∈ l, a ≤ 3) →
        l.foldl max init ≤ 3 := by
      intro l
      induction l with
      | nil => intro init hi _; exact hi
      | cons a rest ih =>
          intro init hi ha
          simp only [List.foldl_cons]
          exact ih (max init a) (max_le hi (ha a List.mem_cons_self))
            (fun a' ha' => ha a' (List.mem_cons_of_mem _ ha'))
    unfold DeMorganAC0.depth
    rw [hfold_eq]
    refine hfold_max ds3 0 (by omega) fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using hds3_le k hk
  refine ⟨hwf, hdepth_le3, by simpa [n, N, L0, L1, L2] using hgs_len, fun x => ?_⟩
  have hlit_ev : ∀ (u : Fin n) (b : Bool),
      (dmEvalGates x gs []).getD (2 * u.val + if b then 0 else 1) false = decide (x u = b) := by
    intro u b
    have hk : 2 * u.val + (if b then 0 else 1) < gs.length := by
      have hu := u.isLt; rw [hgs_len]; dsimp only [L0]; split_ifs <;> omega
    rw [hm_eval_getD x hk]
    have hlt0 : 2 * u.val + (if b then 0 else 1) < L0 := by
      have hu := u.isLt; dsimp only [L0]; split_ifs <;> omega
    have h1 : 2 * u.val + (if b then 0 else 1) < g123.length := by rw [hg123_len]; omega
    have h2 : 2 * u.val + (if b then 0 else 1) < g12.length := by rw [hg12_len]; omega
    have hget : gs[2 * u.val + (if b then 0 else 1)]'hk =
        litGates[2 * u.val + (if b then 0 else 1)]'(hlit_len ▸ hlt0) := by
      change gAll[2 * u.val + (if b then 0 else 1)]'(hgAll_len.symm ▸ hgs_len ▸ hk) = _
      rw [List.getElem_append_left h1, List.getElem_append_left h2,
        List.getElem_append_left (hlit_len ▸ hlt0)]
    have hlit_get : ∀ i (hi : i < n),
        litGates[2 * i]'(by rw [hlit_len]; dsimp only [L0]; omega) =
          DMGate.lit ⟨⟨i, hi⟩, true⟩ ∧
        litGates[2 * i + 1]'(by rw [hlit_len]; dsimp only [L0]; omega) =
          DMGate.lit ⟨⟨i, hi⟩, false⟩ := by
      intro i hi
      have hev_base : ∀ (k : ℕ) (l : List (Fin n)) (hk : k < l.length),
          let xs := l.flatMap fun u => [DMGate.lit ⟨u, true⟩, DMGate.lit ⟨u, false⟩]
          xs[2 * k]? = some (.lit ⟨l[k]'hk, true⟩) ∧ xs[2 * k + 1]? = some (.lit ⟨l[k]'hk, false⟩) := by
        intro k l
        induction l generalizing k with
        | nil => intro h; simp at h
        | cons a rest ih =>
            intro hk'
            cases k with
            | zero => simp
            | succ k' =>
                have ih' := ih k' (by simpa using hk')
                dsimp only at ih' ⊢
                simp only [List.flatMap_cons, List.cons_append, List.nil_append]
                have h2k : 2 * (k' + 1) = (2 * k') + 1 + 1 := by omega
                have h2k1 : 2 * (k' + 1) + 1 = (2 * k' + 1) + 1 + 1 := by omega
                rw [h2k1, h2k]
                simp only [List.getElem?_cons_succ]
                exact ih'
      have hpair := hev_base i (List.finRange n) (by simp [hi])
      dsimp only at hpair
      simp only [List.getElem_finRange, Fin.cast_mk] at hpair
      refine ⟨?_, ?_⟩
      · have h0 := hpair.1
        rw [List.getElem?_eq_getElem (by rw [hlit_len]; dsimp only [L0]; omega)] at h0
        exact Option.some.inj h0
      · have h1' := hpair.2
        rw [List.getElem?_eq_getElem (by rw [hlit_len]; dsimp only [L0]; omega)] at h1'
        exact Option.some.inj h1'
    have hp := hlit_get u.val u.isLt
    rw [hget]
    cases b
    · have hu1 := hp.2
      simp only [Bool.false_eq_true, ↓reduceIte, Fin.eta] at hu1 ⊢
      rw [hu1]; simp [DMGate.eval, Lit.eval]
    · have hu0 := hp.1
      simp only [↓reduceIte, add_zero, Fin.eta] at hu0 ⊢
      rw [hu0]; simp [DMGate.eval, Lit.eval]
  have hb_ev : ∀ q : Fin L1,
      (dmEvalGates x gs []).getD (L0 + q.val) false =
        decide ((fun j : Fin m => x (finProdFinEquiv ((finProdFinEquiv.symm q).1, j))) =
          (bitAddrEquiv m).symm (finProdFinEquiv.symm q).2) := by
    intro q
    have hk : L0 + q.val < gs.length := by rw [hgs_len]; omega
    rw [hm_eval_getD x hk]
    have h2 : L0 + q.val < g123.length := by rw [hg123_len]; omega
    have h1 : L0 + q.val < g12.length := by rw [hg12_len]; omega
    have hge : litGates.length ≤ L0 + q.val := by rw [hlit_len]; omega
    have hget : gs[L0 + q.val]'hk = blockEqGates[q.val]'(by rw [hb_len]; exact q.isLt) := by
      change gAll[L0 + q.val]'(hgAll_len.symm ▸ hgs_len ▸ hk) = _
      rw [List.getElem_append_left h2, List.getElem_append_left h1, List.getElem_append_right hge]
      simp [hlit_len]
    rw [hget]
    simp only [blockEqGates, List.getElem_map, List.getElem_finRange, DMGate.eval, List.all_map]
    simp_rw [Function.comp_def, hlit_ev]
    by_cases heq : (fun j : Fin m => x (finProdFinEquiv ((finProdFinEquiv.symm q).1, j))) =
        (bitAddrEquiv m).symm (finProdFinEquiv.symm q).2
    · simp only [heq, decide_true, Fin.eta]
      rw [List.all_eq_true]
      intro j _
      exact decide_eq_true (congrFun heq j)
    · simp only [heq, decide_false, Bool.false_eq_true, Fin.eta]
      by_contra hall
      have hall' : List.all (List.finRange m) (fun j =>
          decide (x (finProdFinEquiv ((finProdFinEquiv.symm q).1, j)) =
            (bitAddrEquiv m).symm (finProdFinEquiv.symm q).2 j)) = true := by
        simpa using hall
      rw [List.all_eq_true] at hall'
      apply heq
      funext j
      exact of_decide_eq_true (hall' j (List.mem_finRange j))
  have hh_ev : ∀ yk : Fin L2,
      (dmEvalGates x gs []).getD (L0 + L1 + yk.val) false =
        decide (∃ b : Fin N,
          (fun j : Fin m => x (finProdFinEquiv (b, j))) = (bitAddrEquiv m).symm yk) := by
    intro yk
    have hk : L0 + L1 + yk.val < gs.length := by rw [hgs_len]; omega
    rw [hm_eval_getD x hk]
    have h2 : L0 + L1 + yk.val < g123.length := by rw [hg123_len]; omega
    have hge : g12.length ≤ L0 + L1 + yk.val := by rw [hg12_len]; omega
    have hget : gs[L0 + L1 + yk.val]'hk = hitYGates[yk.val]'(by rw [hh_len]; exact yk.isLt) := by
      change gAll[L0 + L1 + yk.val]'(hgAll_len.symm ▸ hgs_len ▸ hk) = _
      rw [List.getElem_append_left h2, List.getElem_append_right hge]
      simp [hg12_len]
    rw [hget]
    simp only [hitYGates, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta,
      DMGate.eval, List.any_map]
    have hpt : ∀ b : Fin N,
        (dmEvalGates x gs []).getD (L0 + (finProdFinEquiv (b, yk)).val) false =
          decide ((fun j : Fin m => x (finProdFinEquiv (b, j))) = (bitAddrEquiv m).symm yk) := fun b => by
      have hq := hb_ev (finProdFinEquiv (b, yk))
      simpa [finProdFinEquiv.symm_apply_apply] using hq
    simp_rw [Function.comp_def, hpt]
    by_cases hex : ∃ b : Fin N,
        (fun j : Fin m => x (finProdFinEquiv (b, j))) = (bitAddrEquiv m).symm yk
    · simp only [hex, decide_true, Fin.eta]
      obtain ⟨b, hb⟩ := hex
      exact List.any_eq_true.mpr ⟨b, List.mem_finRange b, decide_eq_true hb⟩
    · simp only [hex, decide_false, Bool.false_eq_true, Fin.eta]
      by_contra hany
      have hany' : List.any (List.finRange N) (fun b =>
          decide ((fun j : Fin m => x (finProdFinEquiv (b, j))) = (bitAddrEquiv m).symm yk)) = true := by
        simpa using hany
      obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hany'
      exact hex ⟨b, of_decide_eq_true hb⟩
  have htop_hk : L0 + L1 + L2 < gs.length := by rw [hgs_len]; omega
  have htop_get : gs[L0 + L1 + L2]'htop_hk = topGate := by
    change gAll[L0 + L1 + L2]'(hgAll_len.symm ▸ hgs_len ▸ htop_hk) = _
    rw [List.getElem_append_right (by rw [hg123_len])]
    simp only [hg123_len, Nat.sub_self, List.getElem_cons_zero]
  unfold DeMorganAC0.eval
  change (dmEvalGates x gs []).getD (L0 + L1 + L2) false = true ↔ _
  rw [hm_eval_getD x htop_hk, htop_get]
  simp only [topGate, DMGate.eval, List.all_map, Function.comp_def]
  simp_rw [hh_ev]
  constructor
  · intro hall y
    rw [List.all_eq_true] at hall
    have h1 := hall (bitAddrEquiv m y) (List.mem_finRange _)
    simpa [Equiv.symm_apply_apply] using of_decide_eq_true h1
  · intro hall
    rw [List.all_eq_true]
    intro yk _
    exact decide_eq_true (hall ((bitAddrEquiv m).symm yk))

private theorem eqOn_finset_card {m : ℕ} (K : Finset (Fin m)) (g : Fin m → Bool) :
    (Finset.univ.filter fun z : Fin m → Bool => ∀ j ∈ K, z j = g j).card = 2 ^ (m - K.card) := by
  let S : Finset (Fin m → Bool) := Finset.univ.filter fun z : Fin m → Bool => ∀ j ∈ K, z j = g j
  let rest := (Finset.univ : Finset (Fin m)) \ K
  have hrest_card : rest.card = m - K.card := by rw [Finset.card_sdiff]; simp
  let eS : { z : Fin m → Bool // z ∈ S } ≃ (rest → Bool) :=
    { toFun := fun ⟨z, _⟩ j => z j.1
      invFun := fun f =>
        ⟨fun j => if hj : j ∈ K then g j else f ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by simp [hj]⟩⟩
      left_inv := fun ⟨z, hz⟩ => by
        apply Subtype.ext; funext j
        by_cases hj : j ∈ K
        · simp [hj, (Finset.mem_filter.mp hz).2 j hj]
        · simp [hj]
      right_inv := fun f => by
        funext ⟨j, hj⟩
        simp [(Finset.mem_sdiff.mp hj).2] }
  have hcc := Fintype.card_congr eS
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, hrest_card] at hcc
  simpa [S] using hcc

/-- **Theorem 16 (`aggm25_thm16_surj_indep_and_depth3`):**
For every `1 ≤ m` and `k ≤ 2 ^ (m - 1)`:
1. `surjDist m hm` is multiplicative `(k * (1 / 2) ^ (m - 1), k)`-independent;
2. `surjCircuit m hm` is a well-formed depth-`≤ 3` `DeMorganAC0` circuit of size
   `≤ 4 * (surjSize m) ^ 2` with `Pr_{surjDist}[C = 1] = 0`, while for every `4 ≤ m`,
   `1 / 2 ≤ Pr_U[C = 1]`. -/
theorem aggm25_thm16_surj_indep_and_depth3 {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ 2 ^ (m - 1)) :
    IsMultEpsKIndep (surjDist m hm) ((k : ℝ) * (1 / 2 : ℝ) ^ (m - 1)) k ∧
    (surjCircuit m).WellFormed ∧
    (surjCircuit m).depth ≤ 3 ∧
    (surjCircuit m).gates.length ≤ 4 * (surjSize m) ^ 2 ∧
    probEvent (surjDist m hm) (fun x => (surjCircuit m).eval x = true) = 0 ∧
    (4 ≤ m → (1 / 2 : ℝ) ≤
      probEvent (unifProbDist (Fin (surjSize m) → Bool)) (fun u => (surjCircuit m).eval u = true)) := by
  have hindep : IsMultEpsKIndep (surjDist m hm) ((k : ℝ) * (1 / 2 : ℝ) ^ (m - 1)) k := by
    classical
    intro I hI α
    let I_b : Fin (surjBlocks m) → Finset (Fin m) := fun b =>
      Finset.univ.filter fun j : Fin m => finProdFinEquiv (b, j) ∈ I
    have hcard_sum : ∑ b : Fin (surjBlocks m), (I_b b).card = I.card := by
      let eI : { u : Fin (surjSize m) // u ∈ I } ≃
          Σ b : Fin (surjBlocks m), { j : Fin m // j ∈ I_b b } :=
        { toFun := fun ⟨u, hu⟩ =>
            ⟨(finProdFinEquiv.symm u).1, ⟨(finProdFinEquiv.symm u).2,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rwa [finProdFinEquiv.apply_symm_apply u]⟩⟩⟩
          invFun := fun ⟨b, ⟨j, hj⟩⟩ => ⟨finProdFinEquiv (b, j), (Finset.mem_filter.mp hj).2⟩
          left_inv := fun ⟨u, _⟩ => Subtype.ext (finProdFinEquiv.apply_symm_apply u)
          right_inv := fun ⟨b, ⟨j, _⟩⟩ => by
            ext1
            · simp [finProdFinEquiv.symm_apply_apply]
            · simp [finProdFinEquiv.symm_apply_apply] }
      have hcc := Fintype.card_congr eI
      rw [Fintype.card_subtype, Fintype.card_sigma] at hcc
      simp only [Fintype.card_subtype] at hcc
      simpa using hcc.symm
    let B : Finset (Fin (surjBlocks m)) := Finset.univ.filter fun b => 0 < (I_b b).card
    have hB_card : B.card ≤ k := by
      have hle_sum : B.card ≤ ∑ b ∈ B, (I_b b).card := by
        calc
          B.card = ∑ _b ∈ B, 1 := by simp
          _ ≤ ∑ b ∈ B, (I_b b).card := Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
      exact (hle_sum.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _))).trans
        (by rw [hcard_sum]; exact hI)
    have hprob_sum : probEvent (surjDist m hm) (fun x => ∀ u ∈ I, x u = α u) =
        ((2 ^ m : ℝ))⁻¹ * ∑ y : Fin m → Bool,
          ∏ b : Fin (surjBlocks m),
            probEvent (fstMargin (surjBlockJoint m hm y))
              (fun z => ∀ j ∈ I_b b, z j = α (finProdFinEquiv (b, j))) := by
      have havg : probEvent (surjDist m hm) (fun x => ∀ u ∈ I, x u = α u) =
          ((2 ^ m : ℝ))⁻¹ * ∑ y : Fin m → Bool,
            probEvent (prodBoolDist (surjBlocks m) m (fstMargin (surjBlockJoint m hm y)))
              (fun x => ∀ u ∈ I, x u = α u) := by
        unfold probEvent
        simp_rw [surjDist_p m hm]
        have hpush : ∀ x : Fin (surjSize m) → Bool,
            (if ∀ u ∈ I, x u = α u then ((2 ^ m : ℝ))⁻¹ * ∑ y : Fin m → Bool,
                (prodBoolDist (surjBlocks m) m (fstMargin (surjBlockJoint m hm y))).p x else 0) =
              ∑ y : Fin m → Bool, ((2 ^ m : ℝ))⁻¹ * if ∀ u ∈ I, x u = α u then
                (prodBoolDist (surjBlocks m) m (fstMargin (surjBlockJoint m hm y))).p x else 0 :=
          fun x => by by_cases hx : ∀ u ∈ I, x u = α u <;> simp [hx, Finset.mul_sum]
        simp_rw [hpush]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
      rw [havg]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold prodBoolDist
      rw [probEvent_mapProbDist]
      have hcong : probEvent (BassilySmithShuffleSeparationCore.prodSeqProbDist (Fin m → Bool)
            (surjBlocks m) (fun _ => fstMargin (surjBlockJoint m hm y)))
            (fun xs => ∀ u ∈ I, flattenFunEquiv (surjBlocks m) m xs u = α u) =
          probEvent (BassilySmithShuffleSeparationCore.prodSeqProbDist (Fin m → Bool)
            (surjBlocks m) (fun _ => fstMargin (surjBlockJoint m hm y)))
            (fun xs => ∀ b : Fin (surjBlocks m), ∀ j ∈ I_b b, xs b j = α (finProdFinEquiv (b, j))) := by
        unfold probEvent
        refine Finset.sum_congr rfl fun xs _ => ?_
        have hiff : (∀ u ∈ I, flattenFunEquiv (surjBlocks m) m xs u = α u) ↔
            (∀ b : Fin (surjBlocks m), ∀ j ∈ I_b b, xs b j = α (finProdFinEquiv (b, j))) := by
          constructor
          · intro h b j hj
            have hu := h (finProdFinEquiv (b, j)) (Finset.mem_filter.mp hj).2
            have hfl : flattenFunEquiv (surjBlocks m) m xs (finProdFinEquiv (b, j)) = xs b j := by
              change xs (finProdFinEquiv.symm (finProdFinEquiv (b, j))).1
                (finProdFinEquiv.symm (finProdFinEquiv (b, j))).2 = xs b j
              rw [finProdFinEquiv.symm_apply_apply]
            rwa [hfl] at hu
          · intro h u hu
            have hj : (finProdFinEquiv.symm u).2 ∈ I_b (finProdFinEquiv.symm u).1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [finProdFinEquiv.apply_symm_apply u]⟩
            have h1 := h (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 hj
            rw [finProdFinEquiv.apply_symm_apply u] at h1
            exact h1
        by_cases hc : ∀ u ∈ I, flattenFunEquiv (surjBlocks m) m xs u = α u
        · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
        · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
      rw [hcong]
      exact probEvent_prodSeq_forall (surjBlocks m)
        (fun _ => fstMargin (surjBlockJoint m hm y))
        (fun b z => ∀ j ∈ I_b b, z j = α (finProdFinEquiv (b, j)))
    have h2m_ge : (2 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast two_pow_ge_two hm
    have hden1 : (0 : ℝ) < (2 ^ m : ℝ) - 1 := by linarith
    have hblock_exact : ∀ (y : Fin m → Bool) (b : Fin (surjBlocks m)),
        probEvent (fstMargin (surjBlockJoint m hm y))
          (fun z => ∀ j ∈ I_b b, z j = α (finProdFinEquiv (b, j))) =
          if (I_b b).card = 0 then 1
          else
            (((2 ^ (m - (I_b b).card) : ℕ) : ℝ) -
                if (∀ j ∈ I_b b, y j = α (finProdFinEquiv (b, j))) then 1 else 0) /
              ((2 ^ m : ℝ) - 1) := by
      intro y b
      by_cases hb0 : (I_b b).card = 0
      · simp only [hb0, ↓reduceIte]
        have hIb : I_b b = ∅ := Finset.card_eq_zero.mp hb0
        unfold probEvent
        simp [hIb, (fstMargin (surjBlockJoint m hm y)).sum_one]
      · simp only [hb0, ↓reduceIte]
        unfold probEvent
        simp_rw [fstMargin_surjBlockJoint_p m hm y]
        let S : Finset (Fin m → Bool) :=
          Finset.univ.filter fun z : Fin m → Bool => ∀ j ∈ I_b b, z j = α (finProdFinEquiv (b, j))
        have hS_card : S.card = 2 ^ (m - (I_b b).card) :=
          eqOn_finset_card (I_b b) (fun j => α (finProdFinEquiv (b, j)))
        have hsum_S : (∑ z : Fin m → Bool,
            if ∀ j ∈ I_b b, z j = α (finProdFinEquiv (b, j))
            then (if z = y then (0 : ℝ) else ((2 ^ m : ℝ) - 1)⁻¹) else 0) =
            ∑ z ∈ S, (if z = y then (0 : ℝ) else ((2 ^ m : ℝ) - 1)⁻¹) := by
          rw [← Finset.sum_filter]
        rw [hsum_S]
        by_cases hyS : ∀ j ∈ I_b b, y j = α (finProdFinEquiv (b, j))
        · have hy_mem : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS⟩
          rw [← Finset.add_sum_erase _ _ hy_mem]
          simp only [↓reduceIte, zero_add]
          have hconst : (∑ z ∈ S.erase y, if z = y then (0 : ℝ) else ((2 ^ m : ℝ) - 1)⁻¹) =
              ∑ _z ∈ S.erase y, ((2 ^ m : ℝ) - 1)⁻¹ :=
            Finset.sum_congr rfl fun z hz => by simp [(Finset.mem_erase.mp hz).1]
          rw [hconst, Finset.sum_const, Finset.card_erase_of_mem hy_mem, hS_card, nsmul_eq_mul]
          have hpos : 1 ≤ 2 ^ (m - (I_b b).card) := Nat.one_le_pow _ 2 (by omega)
          rw [Nat.cast_sub hpos]
          push_cast
          simp only [eq_true hyS, ↓reduceIte, Nat.cast_one, div_eq_mul_inv]
        · have hy_not : y ∉ S := fun hm' => hyS (Finset.mem_filter.mp hm').2
          have hconst : (∑ z ∈ S, if z = y then (0 : ℝ) else ((2 ^ m : ℝ) - 1)⁻¹) =
              ∑ _z ∈ S, ((2 ^ m : ℝ) - 1)⁻¹ :=
            Finset.sum_congr rfl fun z hz => by simp [show z ≠ y from fun h => hy_not (h ▸ hz)]
          rw [hconst, Finset.sum_const, hS_card, nsmul_eq_mul]
          simp only [eq_false hyS, ↓reduceIte, sub_zero, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
    have hprod_B : ∀ y : Fin m → Bool,
        (∏ b : Fin (surjBlocks m),
            probEvent (fstMargin (surjBlockJoint m hm y))
              (fun z => ∀ j ∈ I_b b, z j = α (finProdFinEquiv (b, j)))) =
          ∏ b ∈ B, probEvent (fstMargin (surjBlockJoint m hm y))
            (fun z => ∀ j ∈ I_b b, z j = α (finProdFinEquiv (b, j))) := fun y =>
      (Finset.prod_subset (Finset.subset_univ B) fun b _ hb => by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hb
        simp [hblock_exact y b, hb]).symm
    have hpow_I : (∏ b ∈ B, (1 / 2 : ℝ) ^ (I_b b).card) = (1 / 2 : ℝ) ^ I.card := by
      rw [Finset.prod_pow_eq_pow_sum]
      have hsumB : ∑ b ∈ B, (I_b b).card = I.card := by
        rw [← hcard_sum]
        exact Finset.sum_subset (Finset.subset_univ B) fun b _ hb => by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hb
          exact hb
      rw [hsumB]
    have hfactor_upper : ∀ (y : Fin m → Bool), ∀ b ∈ B,
        probEvent (fstMargin (surjBlockJoint m hm y))
          (fun z => ∀ j ∈ I_b b, z j = α (finProdFinEquiv (b, j))) ≤
          ((2 ^ m : ℝ) / ((2 ^ m : ℝ) - 1)) * (1 / 2 : ℝ) ^ (I_b b).card := by
      intro y b hb
      have hb0 : (I_b b).card ≠ 0 := by have := (Finset.mem_filter.mp hb).2; omega
      rw [hblock_exact y b]
      simp only [hb0, ↓reduceIte]
      have hm_sub : (I_b b).card + (m - (I_b b).card) = m :=
        Nat.add_sub_cancel' (Finset.card_le_univ _ |>.trans (by simp))
      have h2m_split : ((2 ^ (m - (I_b b).card) : ℕ) : ℝ) / (2 ^ m : ℝ) =
          (1 / 2 : ℝ) ^ (I_b b).card := by
        push_cast
        have h1 : (2 : ℝ) ^ m = (2 : ℝ) ^ (I_b b).card * (2 : ℝ) ^ (m - (I_b b).card) := by
          rw [← pow_add, hm_sub]
        rw [h1, one_div, inv_pow]
        have hne : (2 : ℝ) ^ (m - (I_b b).card) ≠ 0 := by positivity
        field_simp [hne]
      have hle_num : ((2 ^ (m - (I_b b).card) : ℕ) : ℝ) -
          (if ∀ j ∈ I_b b, y j = α (finProdFinEquiv (b, j)) then 1 else 0) ≤
          ((2 ^ (m - (I_b b).card) : ℕ) : ℝ) := by split_ifs <;> linarith
      calc
        _ ≤ ((2 ^ (m - (I_b b).card) : ℕ) : ℝ) / ((2 ^ m : ℝ) - 1) :=
            div_le_div_of_nonneg_right hle_num hden1.le
        _ = ((2 ^ m : ℝ) / ((2 ^ m : ℝ) - 1)) *
              (((2 ^ (m - (I_b b).card) : ℕ) : ℝ) / (2 ^ m : ℝ)) := by
            have h2ne : (2 ^ m : ℝ) ≠ 0 := by positivity
            field_simp [h2ne, hden1.ne']
        _ = ((2 ^ m : ℝ) / ((2 ^ m : ℝ) - 1)) * (1 / 2 : ℝ) ^ (I_b b).card := by rw [h2m_split]
    have hB_half : (B.card : ℝ) * (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
      have hle2m : (B.card : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by exact_mod_cast hB_card.trans hk
      have hmul : ((2 ^ (m - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m = 1 / 2 := by
        have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
        conv_rhs => rw [← one_mul (1 / 2 : ℝ)]
        calc
          ((2 ^ (m - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m
              = (2 : ℝ) ^ (m - 1) * (1 / 2 : ℝ) ^ ((m - 1) + 1) := by push_cast; rw [← hm1]
          _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (m - 1) * (1 / 2 : ℝ) := by rw [pow_succ, mul_pow]; ring
          _ = 1 * (1 / 2 : ℝ) := by norm_num
      calc
        (B.card : ℝ) * (1 / 2 : ℝ) ^ m ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hle2m (by positivity)
        _ = 1 / 2 := hmul
    have hupper_fac : ((2 ^ m : ℝ) / ((2 ^ m : ℝ) - 1)) ^ B.card ≤
        1 + (k : ℝ) * (1 / 2 : ℝ) ^ (m - 1) := by
      have hbase_inv : (((2 ^ m : ℝ) / ((2 ^ m : ℝ) - 1)))⁻¹ = 1 - (1 / 2 : ℝ) ^ m := by
        rw [inv_div, one_div, inv_pow]
        have h2ne : (2 ^ m : ℝ) ≠ 0 := by positivity
        field_simp [h2ne, hden1.ne']
      have hbern : 1 - (B.card : ℝ) * (1 / 2 : ℝ) ^ m ≤ (1 - (1 / 2 : ℝ) ^ m) ^ B.card :=
        real_one_sub_pow_ge (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) B.card
      have hprod_ge : 1 - (B.card : ℝ) * (1 / 2 : ℝ) ^ m ≤
          (((2 ^ m : ℝ) / ((2 ^ m : ℝ) - 1)) ^ B.card)⁻¹ := by
        rwa [← inv_pow, hbase_inv]
      have hden_pos : 0 < 1 - (B.card : ℝ) * (1 / 2 : ℝ) ^ m := by linarith
      have hinv1 : ((2 ^ m : ℝ) / ((2 ^ m : ℝ) - 1)) ^ B.card ≤
          (1 - (B.card : ℝ) * (1 / 2 : ℝ) ^ m)⁻¹ := by
        rw [← inv_inv (((2 ^ m : ℝ) / ((2 ^ m : ℝ) - 1)) ^ B.card)]
        exact inv_anti₀ hden_pos hprod_ge
      have hx_nn : 0 ≤ (B.card : ℝ) * (1 / 2 : ℝ) ^ m := by positivity
      have hrecip : (1 - (B.card : ℝ) * (1 / 2 : ℝ) ^ m)⁻¹ ≤
          1 + 2 * ((B.card : ℝ) * (1 / 2 : ℝ) ^ m) := by
        rw [inv_le_iff_one_le_mul₀' hden_pos]
        nlinarith
      have hpow_m1 : 2 * (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ (m - 1) := by
        have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
        conv_lhs => rw [hm1, pow_succ']; ring_nf
      have hBk : (B.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hB_card
      calc
        ((2 ^ m : ℝ) / ((2 ^ m : ℝ) - 1)) ^ B.card
            ≤ 1 + 2 * ((B.card : ℝ) * (1 / 2 : ℝ) ^ m) := hinv1.trans hrecip
        _ = 1 + (B.card : ℝ) * (1 / 2 : ℝ) ^ (m - 1) := by rw [← hpow_m1]; ring
        _ ≤ 1 + (k : ℝ) * (1 / 2 : ℝ) ^ (m - 1) := by gcongr
    have hup_all : probEvent (surjDist m hm) (fun x => ∀ u ∈ I, x u = α u) ≤
        (1 + (k : ℝ) * (1 / 2 : ℝ) ^ (m - 1)) * (1 / 2 : ℝ) ^ I.card := by
      rw [hprob_sum]
      simp_rw [hprod_B]
      have hpt : ∀ y : Fin m → Bool,
          (∏ b ∈ B, probEvent (fstMargin (surjBlockJoint m hm y))
            (fun z => ∀ j ∈ I_b b, z j = α (finProdFinEquiv (b, j)))) ≤
          ((2 ^ m : ℝ) / ((2 ^ m : ℝ) - 1)) ^ B.card * (1 / 2 : ℝ) ^ I.card := by
        intro y
        have hle := local_prod_le_prod B _ _ (fun b _ => probEvent_nonneg _ _)
          (fun b hb => hfactor_upper y b hb)
        rw [Finset.prod_mul_distrib, Finset.prod_const, hpow_I] at hle
        exact hle
      have h2m_ne : (2 ^ m : ℝ) ≠ 0 := by positivity
      calc
        ((2 ^ m : ℝ))⁻¹ * ∑ y : Fin m → Bool, _
            ≤ ((2 ^ m : ℝ))⁻¹ * ∑ _y : Fin m → Bool,
                (((2 ^ m : ℝ) / ((2 ^ m : ℝ) - 1)) ^ B.card * (1 / 2 : ℝ) ^ I.card) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt y) (by positivity)
        _ = ((2 ^ m : ℝ) / ((2 ^ m : ℝ) - 1)) ^ B.card * (1 / 2 : ℝ) ^ I.card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul, ← mul_assoc]
            push_cast
            rw [inv_mul_cancel₀ h2m_ne, one_mul]
        _ ≤ (1 + (k : ℝ) * (1 / 2 : ℝ) ^ (m - 1)) * (1 / 2 : ℝ) ^ I.card :=
            mul_le_mul_of_nonneg_right hupper_fac (by positivity)
    have hlo_all : (1 - (k : ℝ) * (1 / 2 : ℝ) ^ (m - 1)) * (1 / 2 : ℝ) ^ I.card ≤
        probEvent (surjDist m hm) (fun x => ∀ u ∈ I, x u = α u) := by
      let δ : (Fin m → Bool) → Fin (surjBlocks m) → ℝ := fun y b =>
        if (∀ j ∈ I_b b, y j = α (finProdFinEquiv (b, j))) then (1 / 2 : ℝ) ^ (m - (I_b b).card) else 0
      have hpt_lo : ∀ y : Fin m → Bool,
          (1 - ∑ b ∈ B, δ y b) * (1 / 2 : ℝ) ^ I.card ≤
            ∏ b ∈ B, probEvent (fstMargin (surjBlockJoint m hm y))
              (fun z => ∀ j ∈ I_b b, z j = α (finProdFinEquiv (b, j))) := by
        intro y
        have hfac_lo : ∀ b ∈ B,
            (1 - δ y b) * (1 / 2 : ℝ) ^ (I_b b).card ≤
              probEvent (fstMargin (surjBlockJoint m hm y))
                (fun z => ∀ j ∈ I_b b, z j = α (finProdFinEquiv (b, j))) := by
          intro b hb
          have hb0 : (I_b b).card ≠ 0 := by have := (Finset.mem_filter.mp hb).2; omega
          rw [hblock_exact y b]
          simp only [hb0, ↓reduceIte]
          have hm_sub : (I_b b).card + (m - (I_b b).card) = m :=
            Nat.add_sub_cancel' (Finset.card_le_univ _ |>.trans (by simp))
          have h2m_split : ((2 ^ (m - (I_b b).card) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m =
              (1 / 2 : ℝ) ^ (I_b b).card := by
            push_cast
            have h1 : (2 : ℝ) ^ m = (2 : ℝ) ^ (I_b b).card * (2 : ℝ) ^ (m - (I_b b).card) := by
              rw [← pow_add, hm_sub]
            rw [one_div, inv_pow, h1]
            have hne : (2 : ℝ) ^ (m - (I_b b).card) ≠ 0 := by positivity
            field_simp [hne]
            rw [← mul_pow]; norm_num
          have h2m_sub_split : (1 / 2 : ℝ) ^ (m - (I_b b).card) * (1 / 2 : ℝ) ^ (I_b b).card =
              (1 / 2 : ℝ) ^ m := by
            rw [← pow_add]; congr 1; omega
          have hnum_eq : (1 - δ y b) * (1 / 2 : ℝ) ^ (I_b b).card =
              (((2 ^ (m - (I_b b).card) : ℕ) : ℝ) -
                if ∀ j ∈ I_b b, y j = α (finProdFinEquiv (b, j)) then 1 else 0) / (2 ^ m : ℝ) := by
            dsimp only [δ]
            split_ifs
            · rw [sub_mul, one_mul, h2m_sub_split, ← h2m_split]
              have h2p : (2 : ℝ) ^ m ≠ 0 := by positivity
              simp only [one_div, inv_pow, mul_inv_rev]
              field_simp [h2p]
            · rw [sub_zero, one_mul, ← h2m_split]
              simp only [one_div, one_mul, inv_pow, sub_zero, div_eq_mul_inv]
          rw [hnum_eq]
          have hnum_nn : 0 ≤ ((2 ^ (m - (I_b b).card) : ℕ) : ℝ) -
              if ∀ j ∈ I_b b, y j = α (finProdFinEquiv (b, j)) then 1 else 0 := by
            have : (1 : ℝ) ≤ ((2 ^ (m - (I_b b).card) : ℕ) : ℝ) := by
              exact_mod_cast Nat.one_le_pow _ 2 (by omega)
            split_ifs <;> linarith
          exact div_le_div_of_nonneg_left hnum_nn hden1 (by linarith)
        have hδ0 : ∀ b ∈ B, 0 ≤ δ y b := fun b _ => by dsimp only [δ]; split_ifs <;> positivity
        have hδ1 : ∀ b ∈ B, δ y b ≤ 1 := fun b _ => by
          dsimp only [δ]; split_ifs
          · exact pow_le_one₀ (by norm_num) (by norm_num)
          · norm_num
        have h1δ_nn : ∀ b ∈ B, 0 ≤ (1 - δ y b) * (1 / 2 : ℝ) ^ (I_b b).card := fun b hb =>
          mul_nonneg (sub_nonneg.mpr (hδ1 b hb)) (by positivity)
        have hprod1 := local_prod_le_prod B _ _ h1δ_nn hfac_lo
        rw [Finset.prod_mul_distrib, hpow_I] at hprod1
        have hbern := prod_one_sub_ge_one_sub_sum B (δ y) hδ0 hδ1
        exact (mul_le_mul_of_nonneg_right hbern (by positivity)).trans hprod1
      have hδ_avg : ∀ b ∈ B,
          ((2 ^ m : ℝ))⁻¹ * ∑ y : Fin m → Bool, δ y b = (1 / 2 : ℝ) ^ m := by
        intro b _
        let S_y : Finset (Fin m → Bool) :=
          Finset.univ.filter fun y => ∀ j ∈ I_b b, y j = α (finProdFinEquiv (b, j))
        have hS_y_card : S_y.card = 2 ^ (m - (I_b b).card) :=
          eqOn_finset_card (I_b b) (fun j => α (finProdFinEquiv (b, j)))
        have hsum_y : ∑ y : Fin m → Bool, δ y b =
            (S_y.card : ℝ) * (1 / 2 : ℝ) ^ (m - (I_b b).card) := by
          dsimp only [δ]
          have hcong : ∀ y,
              (if ∀ j ∈ I_b b, y j = α (finProdFinEquiv (b, j)) then (1 / 2 : ℝ) ^ (m - (I_b b).card) else 0) =
                if y ∈ S_y then (1 / 2 : ℝ) ^ (m - (I_b b).card) else 0 := fun y => by
            simp [S_y]
          simp_rw [hcong]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        rw [hsum_y, hS_y_card]
        push_cast
        have hcancel : (2 : ℝ) ^ (m - (I_b b).card) * (1 / 2 : ℝ) ^ (m - (I_b b).card) = 1 := by
          rw [← mul_pow]; norm_num
        rw [hcancel, mul_one, one_div, inv_pow]
      have havg_lo : 1 - (B.card : ℝ) * (1 / 2 : ℝ) ^ m ≤
          ((2 ^ m : ℝ))⁻¹ * ∑ y : Fin m → Bool, (1 - ∑ b ∈ B, δ y b) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one, mul_sub]
        have h2ne : (2 ^ m : ℝ) ≠ 0 := by positivity
        push_cast
        rw [inv_mul_cancel₀ h2ne, Finset.sum_comm, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun b hb => hδ_avg b hb, Finset.sum_const, nsmul_eq_mul]
      have hpow_le : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (m - 1) := by
        apply pow_le_pow_of_le_one (by norm_num) (by norm_num); omega
      have hBk : (B.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hB_card
      have hlo_fac : 1 - (k : ℝ) * (1 / 2 : ℝ) ^ (m - 1) ≤ 1 - (B.card : ℝ) * (1 / 2 : ℝ) ^ m := by
        have h1 : (B.card : ℝ) * (1 / 2 : ℝ) ^ m ≤ (k : ℝ) * (1 / 2 : ℝ) ^ (m - 1) :=
          mul_le_mul hBk hpow_le (by positivity) (Nat.cast_nonneg _)
        linarith
      rw [hprob_sum]
      simp_rw [hprod_B]
      calc
        (1 - (k : ℝ) * (1 / 2 : ℝ) ^ (m - 1)) * (1 / 2 : ℝ) ^ I.card
            ≤ (1 - (B.card : ℝ) * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ I.card :=
              mul_le_mul_of_nonneg_right hlo_fac (by positivity)
        _ ≤ (((2 ^ m : ℝ))⁻¹ * ∑ y : Fin m → Bool, (1 - ∑ b ∈ B, δ y b)) * (1 / 2 : ℝ) ^ I.card :=
            mul_le_mul_of_nonneg_right havg_lo (by positivity)
        _ = ((2 ^ m : ℝ))⁻¹ * ∑ y : Fin m → Bool, (1 - ∑ b ∈ B, δ y b) * (1 / 2 : ℝ) ^ I.card := by
            rw [mul_assoc, Finset.sum_mul]
        _ ≤ ((2 ^ m : ℝ))⁻¹ * ∑ y : Fin m → Bool,
              ∏ b ∈ B, probEvent (fstMargin (surjBlockJoint m hm y))
                (fun z => ∀ j ∈ I_b b, z j = α (finProdFinEquiv (b, j))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpt_lo y) (by positivity)
    exact ⟨hlo_all, hup_all⟩
  obtain ⟨hwf, hdep, hlen, heval⟩ := surjCircuit_eval_wellFormed m
  have hsz_le : (surjCircuit m).gates.length ≤ 4 * (surjSize m) ^ 2 := by
    rw [hlen]
    have hm1 : 1 ≤ m := hm
    have h2m : 2 ≤ 2 ^ m := two_pow_ge_two hm
    have hn_ge : 2 ≤ surjSize m := by
      unfold surjSize surjBlocks
      calc 2 = 1 * 2 * 1 := by ring
        _ ≤ m * 2 ^ m * m := by gcongr
    have hN_le : surjBlocks m ≤ surjSize m := by
      unfold surjSize; exact Nat.le_mul_of_pos_right _ hm1
    have hpow_le : 2 ^ m ≤ surjSize m := by
      unfold surjSize surjBlocks
      calc 2 ^ m = 1 * 2 ^ m * 1 := by ring
        _ ≤ m * 2 ^ m * m := by gcongr
    have h1 : 2 * surjSize m ≤ (surjSize m) ^ 2 := by nlinarith
    have h2 : surjBlocks m * 2 ^ m ≤ (surjSize m) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hN_le hpow_le
    have h3 : 2 ^ m + 1 ≤ 2 * (surjSize m) ^ 2 := by nlinarith
    omega
  have hD_zero : probEvent (surjDist m hm) (fun x => (surjCircuit m).eval x = true) = 0 := by
    unfold probEvent
    rw [Finset.sum_eq_zero]
    intro x _
    by_cases hx : (surjCircuit m).eval x = true
    · simp only [hx, ↓reduceIte]
      have hsurj := (heval x).mp hx
      rw [surjDist_p m hm x]
      have hsum0 : (∑ y : Fin m → Bool,
          (prodBoolDist (surjBlocks m) m (fstMargin (surjBlockJoint m hm y))).p x) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        obtain ⟨b, hb⟩ := hsurj y
        unfold prodBoolDist mapProbDist
        dsimp only
        refine Finset.sum_eq_zero fun xs _ => ?_
        by_cases hfl : flattenFunEquiv (surjBlocks m) m xs = x
        · simp only [hfl, ↓reduceIte]
          have hxsb : xs b = y := by
            funext j
            have h1 := congrFun hfl (finProdFinEquiv (b, j))
            have h2 : flattenFunEquiv (surjBlocks m) m xs (finProdFinEquiv (b, j)) = xs b j := by
              change xs (finProdFinEquiv.symm (finProdFinEquiv (b, j))).1
                (finProdFinEquiv.symm (finProdFinEquiv (b, j))).2 = xs b j
              rw [finProdFinEquiv.symm_apply_apply]
            rw [h2] at h1
            exact h1.trans (congrFun hb j)
          rw [prodSeqProbDist_p, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
            fstMargin_surjBlockJoint_p, hxsb]
          simp
        · simp [hfl]
      rw [hsum0, mul_zero]
    · simp [hx]
  have hU_half : 4 ≤ m → (1 / 2 : ℝ) ≤
      probEvent (unifProbDist (Fin (surjSize m) → Bool)) (fun u => (surjCircuit m).eval u = true) := by
    intro hm4
    have hfail : probEvent (unifProbDist (Fin (surjSize m) → Bool))
        (fun u => ¬ (surjCircuit m).eval u = true) ≤ (1 / 2 : ℝ) := by
      have hsub : probEvent (unifProbDist (Fin (surjSize m) → Bool))
            (fun u => ¬ (surjCircuit m).eval u = true) ≤
          ∑ y : Fin m → Bool,
            probEvent (unifProbDist (Fin (surjSize m) → Bool))
              (fun u => ∀ b : Fin (surjBlocks m),
                (fun j : Fin m => u (finProdFinEquiv (b, j))) ≠ y) := by
        unfold probEvent
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu : ¬ (surjCircuit m).eval u = true
        · simp only [hu, ↓reduceIte]
          have hnot : ∃ y : Fin m → Bool, ∀ b : Fin (surjBlocks m),
              (fun j : Fin m => u (finProdFinEquiv (b, j))) ≠ y := by
            by_contra hall
            push Not at hall
            exact hu ((heval u).mpr hall)
          obtain ⟨y₀, hy₀⟩ := hnot
          have hle := Finset.single_le_sum (f := fun y : Fin m → Bool =>
              if ∀ b : Fin (surjBlocks m), (fun j : Fin m => u (finProdFinEquiv (b, j))) ≠ y
              then (unifProbDist (Fin (surjSize m) → Bool)).p u else 0)
            (fun _ _ => by split_ifs; exact (unifProbDist _).nonneg _; exact le_rfl)
            (Finset.mem_univ y₀)
          simpa [hy₀] using hle
        · simp only [hu, ↓reduceIte]
          exact Finset.sum_nonneg fun _ _ => by
            split_ifs; exact (unifProbDist _).nonneg _; exact le_rfl
      have hterm_y : ∀ y : Fin m → Bool,
          probEvent (unifProbDist (Fin (surjSize m) → Bool))
            (fun u => ∀ b : Fin (surjBlocks m),
              (fun j : Fin m => u (finProdFinEquiv (b, j))) ≠ y) =
            (1 - (1 / 2 : ℝ) ^ m) ^ surjBlocks m := by
        intro y
        rw [← mapProbDist_equiv_unif (flattenFunEquiv (surjBlocks m) m), probEvent_mapProbDist]
        have hcong : probEvent (unifProbDist (Fin (surjBlocks m) → Fin m → Bool))
              (fun us => ∀ b : Fin (surjBlocks m),
                (fun j : Fin m => flattenFunEquiv (surjBlocks m) m us (finProdFinEquiv (b, j))) ≠ y) =
            probEvent (unifProbDist (Fin (surjBlocks m) → Fin m → Bool))
              (fun us => ∀ b : Fin (surjBlocks m), us b ≠ y) := by
          unfold probEvent
          refine Finset.sum_congr rfl fun us _ => ?_
          have hiff : (∀ b : Fin (surjBlocks m),
              (fun j : Fin m => flattenFunEquiv (surjBlocks m) m us (finProdFinEquiv (b, j))) ≠ y) ↔
              (∀ b : Fin (surjBlocks m), us b ≠ y) := by
            have hfl : ∀ b : Fin (surjBlocks m),
                (fun j : Fin m => flattenFunEquiv (surjBlocks m) m us (finProdFinEquiv (b, j))) =
                  us b := fun b => by
              funext j
              change us (finProdFinEquiv.symm (finProdFinEquiv (b, j))).1
                (finProdFinEquiv.symm (finProdFinEquiv (b, j))).2 = us b j
              rw [finProdFinEquiv.symm_apply_apply]
            constructor
            · intro h b; rw [← hfl b]; exact h b
            · intro h b; rw [hfl b]; exact h b
          by_cases hc : ∀ b : Fin (surjBlocks m),
              (fun j : Fin m => flattenFunEquiv (surjBlocks m) m us (finProdFinEquiv (b, j))) ≠ y
          · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
          · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
        rw [hcong, unifProbDist_fin_eq_prodSeq, probEvent_prodSeq_forall (surjBlocks m)
          (fun _ => unifProbDist (Fin m → Bool)) (fun _ z => z ≠ y)]
        have hsingle : probEvent (unifProbDist (Fin m → Bool)) (fun z => z ≠ y) =
            1 - (1 / 2 : ℝ) ^ m := by
          have hnot := probEvent_not (unifProbDist (Fin m → Bool)) (fun z => z = y)
          have hp_y : probEvent (unifProbDist (Fin m → Bool)) (fun z => z = y) = (1 / 2 : ℝ) ^ m := by
            unfold probEvent unifProbDist
            rw [Finset.sum_eq_single y (fun z _ hz => by simp [hz]) (fun h => absurd (Finset.mem_univ _) h)]
            simp only [↓reduceIte, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
            push_cast
            rw [one_div, inv_pow]
          exact hnot.trans (by rw [hp_y])
        simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hunion_bound :
          (2 ^ m : ℝ) * (1 - (1 / 2 : ℝ) ^ m) ^ surjBlocks m ≤ (1 / 2 : ℝ) := by
        have h1x_nn : 0 ≤ 1 - (1 / 2 : ℝ) ^ m := by
          have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        have hexp1 : 1 - (1 / 2 : ℝ) ^ m ≤ Real.exp (-((1 / 2 : ℝ) ^ m)) := by
          linarith [Real.add_one_le_exp (-((1 / 2 : ℝ) ^ m))]
        have hpow_exp : (1 - (1 / 2 : ℝ) ^ m) ^ surjBlocks m ≤
            Real.exp (-(m : ℝ)) := by
          have hmul : (surjBlocks m : ℝ) * (1 / 2 : ℝ) ^ m = (m : ℝ) := by
            unfold surjBlocks
            push_cast
            rw [one_div, inv_pow]
            have h2pos : (2 : ℝ) ^ m ≠ 0 := by positivity
            field_simp [h2pos]
          calc
            (1 - (1 / 2 : ℝ) ^ m) ^ surjBlocks m
                ≤ (Real.exp (-((1 / 2 : ℝ) ^ m))) ^ surjBlocks m :=
                  pow_le_pow_left₀ h1x_nn hexp1 _
            _ = Real.exp (-((surjBlocks m : ℝ) * (1 / 2 : ℝ) ^ m)) := by
                  rw [← Real.exp_nat_mul]; congr 1; ring
            _ = Real.exp (-(m : ℝ)) := by rw [hmul]
        have hbase : (2 : ℝ) * Real.exp (-1 : ℝ) ≤ 3 / 4 := by
          have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 1)]; linarith
        have hm_pow : (2 : ℝ) ^ m * Real.exp (-(m : ℝ)) = ((2 : ℝ) * Real.exp (-1 : ℝ)) ^ m := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        have hpow_le4 : ((2 : ℝ) * Real.exp (-1 : ℝ)) ^ m ≤ (3 / 4 : ℝ) ^ 4 :=
          (pow_le_pow_left₀ (by positivity) hbase m).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm4)
        calc (2 ^ m : ℝ) * (1 - (1 / 2 : ℝ) ^ m) ^ surjBlocks m
            ≤ (2 ^ m : ℝ) * Real.exp (-(m : ℝ)) := mul_le_mul_of_nonneg_left hpow_exp (by positivity)
          _ = ((2 : ℝ) * Real.exp (-1 : ℝ)) ^ m := hm_pow
          _ ≤ (3 / 4 : ℝ) ^ 4 := hpow_le4
          _ ≤ 1 / 2 := by norm_num
      calc
        probEvent (unifProbDist (Fin (surjSize m) → Bool))
            (fun u => ¬ (surjCircuit m).eval u = true)
            ≤ ∑ y : Fin m → Bool, _ := hsub
        _ = (2 ^ m : ℝ) * (1 - (1 / 2 : ℝ) ^ m) ^ surjBlocks m := by
            simp_rw [hterm_y, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
            push_cast; rfl
        _ ≤ 1 / 2 := hunion_bound
    have hnot := probEvent_not (unifProbDist (Fin (surjSize m) → Bool))
      (fun u => (surjCircuit m).eval u = true)
    linarith
  exact ⟨hindep, hwf, hdep, hsz_le, hD_zero, hU_half⟩

end SurjectivitySection

/-! ## Section 2: Semi-Couplings Fail to Fool DNFs (`Lemma 18 [AGGM25-E7..E7b]`, `[P2-AGGM25-E8](b)`, `Thm 19`) -/

section SemiCouplingFailureSection

/-- Total bit-length of Lemma 18 at scale `m`: `m^2 * r_m + 2 * m * 2^m * r_{2m}` (with
the `2 * m` factor restored `[AGGM25-E7]`). -/
noncomputable def semiBitLen (m : ℕ) : ℕ :=
  m ^ 2 * tribesCols m + 2 * m * 2 ^ m * tribesCols (2 * m)

/-- Elementary `2^k` upper envelope `m^2 * 2^m + 2 * m * 2^(3*m)` for `semiBitLen m`. -/
def semiBitLenElem (m : ℕ) : ℕ :=
  m ^ 2 * 2 ^ m + 2 * m * 2 ^ (3 * m)

/-- **`[AGGM25-E7b]` Concrete Refutation of Lemma 18 Line 895 (`1 / r_{2m} ≤ 2^{-2m}`):**
For every `m ∈ {1, 2, 3, 4, 5}`, `tribesCols (2 * m) < 2 ^ (2 * m)` (`tribesCols (2 * m) ≤ 2 ^ (2 * m) - 1`),
so `1 / r_{2m} > 2^{-2m}`. -/
theorem aggm25_lemma18_l895_refutation :
    ∀ m ∈ ([1, 2, 3, 4, 5] : List ℕ),
      tribesCols (2 * m) < 2 ^ (2 * m) ∧
        ((1 / 2 : ℝ) ^ (2 * m) < ((tribesCols (2 * m) : ℝ))⁻¹) := by
  intro m hm
  have hm1 : 1 ≤ m := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
  have h07 := tribesCols_le_zero_seven (m := 2 * m) (by omega)
  have h4 : 4 ≤ 2 ^ (2 * m) := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlt : tribesCols (2 * m) < 2 ^ (2 * m) := by omega
  refine ⟨hlt, ?_⟩
  rw [one_div, inv_pow]
  exact inv_strictAnti₀ (by exact_mod_cast tribesCols_pos (2 * m)) (by exact_mod_cast hlt)

/-- **`[P2-AGGM25-E8](b)` Sharp Thresholds for Lemma 18 (`32 * N^3 ≤ 2^{10 * m}` / `2^{10m} = (2^{2m})^5`):**
1. Under `0.693 ≤ r_k / 2^k ≤ 0.7`, **`m = 19` FAILS** (`2^{190} < 32 * (semiBitLen 19)^3`), while
   **every `m ≥ 20` PASSES** (`32 * (semiBitLen m)^3 ≤ 2^{10 * m}`), certifying `1 / r_{2m} ≤ N^{-0.6}`;
2. Under the elementary `r_k ≤ 2^k` bound (`semiBitLenElem m`), **`m = 21` FAILS**, while
   **every `m ≥ 22` PASSES**. -/
theorem aggm25_lemma18_sharp_thresholds :
    (2 ^ (10 * 19) < 32 * (semiBitLen 19) ^ 3) ∧
    (∀ m : ℕ, 20 ≤ m → 32 * (semiBitLen m) ^ 3 ≤ 2 ^ (10 * m) ∧
      ((tribesCols (2 * m) : ℝ))⁻¹ ≤ (semiBitLen m : ℝ) ^ (-(3 / 5 : ℝ))) ∧
    (2 ^ (10 * 21) < 32 * (semiBitLenElem 21) ^ 3) ∧
    (∀ m : ℕ, 22 ≤ m → 32 * (semiBitLenElem m) ^ 3 ≤ 2 ^ (10 * m)) := by
  have hfail19 : 2 ^ (10 * 19) < 32 * (semiBitLen 19) ^ 3 := by
    have hr19 := tribesCols_ge_0693 (m := 19) (by omega)
    have hr38 := tribesCols_ge_0693 (m := 38) (by omega)
    have hs_ge : (19 ^ 2 * ((693 * 2 ^ 19) / 1000) +
        2 * 19 * 2 ^ 19 * ((693 * 2 ^ 38) / 1000)) ≤ semiBitLen 19 := by
      unfold semiBitLen
      gcongr
    have hnum : 2 ^ (10 * 19) < 32 * (19 ^ 2 * ((693 * 2 ^ 19) / 1000) +
        2 * 19 * 2 ^ 19 * ((693 * 2 ^ 38) / 1000)) ^ 3 := by decide
    have hcube : 32 * (19 ^ 2 * ((693 * 2 ^ 19) / 1000) +
        2 * 19 * 2 ^ 19 * ((693 * 2 ^ 38) / 1000)) ^ 3 ≤ 32 * (semiBitLen 19) ^ 3 := by gcongr
    exact hnum.trans_le hcube
  have hm2_2m_20 : ∀ k : ℕ, 20 ≤ k → 16 * k ^ 2 ≤ 2 ^ (2 * k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
        have hsq : (u + 1) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
        rw [show 2 * (u + 1) = 2 * u + 2 by ring, pow_add]
        nlinarith
  have hc20 : ∀ k : ℕ, 20 ≤ k → 32 * (7 * k + 1) ^ 3 ≤ 125 * 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
        have hstep : 10 * (7 * (u + 1) + 1) ≤ 11 * (7 * u + 1) := by omega
        have hpow := Nat.pow_le_pow_left hstep 3
        rw [mul_pow, mul_pow] at hpow
        have h1331 : 11 ^ 3 ≤ 2 * 10 ^ 3 := by decide
        have hcube : (7 * (u + 1) + 1) ^ 3 ≤ 2 * (7 * u + 1) ^ 3 := by
          have : 10 ^ 3 * (7 * (u + 1) + 1) ^ 3 ≤ 10 ^ 3 * (2 * (7 * u + 1) ^ 3) := by
            calc 10 ^ 3 * (7 * (u + 1) + 1) ^ 3 ≤ 11 ^ 3 * (7 * u + 1) ^ 3 := hpow
              _ ≤ (2 * 10 ^ 3) * (7 * u + 1) ^ 3 := Nat.mul_le_mul_right _ h1331
              _ = 10 ^ 3 * (2 * (7 * u + 1) ^ 3) := by ring
          exact Nat.le_of_mul_le_mul_left this (by positivity)
        rw [pow_succ' 2 u]
        calc
          32 * (7 * (u + 1) + 1) ^ 3 ≤ 32 * (2 * (7 * u + 1) ^ 3) := Nat.mul_le_mul_left 32 hcube
          _ = 2 * (32 * (7 * u + 1) ^ 3) := by ring
          _ ≤ 2 * (125 * 2 ^ u) := Nat.mul_le_mul_left 2 ih
          _ = 125 * (2 * 2 ^ u) := by ring
  have hpass20 : ∀ m : ℕ, 20 ≤ m → 32 * (semiBitLen m) ^ 3 ≤ 2 ^ (10 * m) := by
    intro m hm
    have hle_07 : semiBitLen m ≤
        m ^ 2 * ((7 * 2 ^ m + 9) / 10) + 2 * m * 2 ^ m * ((7 * 2 ^ (2 * m) + 9) / 10) := by
      unfold semiBitLen
      gcongr
      · exact tribesCols_le_zero_seven (by omega)
      · exact tribesCols_le_zero_seven (by omega)
    have hr_bound : m ^ 2 * ((7 * 2 ^ m + 9) / 10) +
        2 * m * 2 ^ m * ((7 * 2 ^ (2 * m) + 9) / 10) ≤
        ((7 * m + 1) * 2 ^ (3 * m)) / 5 := by
      have ha := Nat.mul_div_le (7 * 2 ^ (2 * m) + 9) 10
      have hb := Nat.mul_div_le (7 * 2 ^ m + 9) 10
      have h9 : 9 ≤ 2 ^ m := (by decide : 9 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2m_split : 2 ^ (3 * m) = 2 ^ m * 2 ^ (2 * m) := by rw [← pow_add]; congr 1; omega
      have h2m_split2 : 2 ^ (3 * m) = 2 ^ (2 * m) * 2 ^ m := by rw [← pow_add]; congr 1; omega
      have hm2_2m := hm2_2m_20 m hm
      have hrem : m ^ 2 * (7 * 2 ^ m + 9) + 18 * m * 2 ^ m ≤ 2 * 2 ^ (3 * m) := by
        have h1 : m ^ 2 * (7 * 2 ^ m + 9) ≤ 8 * m ^ 2 * 2 ^ m := by nlinarith
        have h2 : 18 * m * 2 ^ m ≤ m ^ 2 * 2 ^ m := Nat.mul_le_mul_right _ (by nlinarith)
        nlinarith [h2m_split2]
      have hc1 : 10 * (2 * m * 2 ^ m * ((7 * 2 ^ (2 * m) + 9) / 10)) ≤
          2 * m * 2 ^ m * (7 * 2 ^ (2 * m) + 9) :=
        calc 10 * (2 * m * 2 ^ m * ((7 * 2 ^ (2 * m) + 9) / 10))
            = 2 * m * 2 ^ m * (10 * ((7 * 2 ^ (2 * m) + 9) / 10)) := by ring
          _ ≤ 2 * m * 2 ^ m * (7 * 2 ^ (2 * m) + 9) := Nat.mul_le_mul_left _ ha
      have hd1 : 10 * (m ^ 2 * ((7 * 2 ^ m + 9) / 10)) ≤ m ^ 2 * (7 * 2 ^ m + 9) :=
        calc 10 * (m ^ 2 * ((7 * 2 ^ m + 9) / 10))
            = m ^ 2 * (10 * ((7 * 2 ^ m + 9) / 10)) := by ring
          _ ≤ m ^ 2 * (7 * 2 ^ m + 9) := Nat.mul_le_mul_left _ hb
      have htot : 10 * (m ^ 2 * ((7 * 2 ^ m + 9) / 10) +
          2 * m * 2 ^ m * ((7 * 2 ^ (2 * m) + 9) / 10)) ≤
          2 * ((7 * m + 1) * 2 ^ (3 * m)) :=
        calc 10 * (m ^ 2 * ((7 * 2 ^ m + 9) / 10) + 2 * m * 2 ^ m * ((7 * 2 ^ (2 * m) + 9) / 10))
            = 10 * (m ^ 2 * ((7 * 2 ^ m + 9) / 10)) +
                10 * (2 * m * 2 ^ m * ((7 * 2 ^ (2 * m) + 9) / 10)) := by ring
          _ ≤ m ^ 2 * (7 * 2 ^ m + 9) + 2 * m * 2 ^ m * (7 * 2 ^ (2 * m) + 9) := Nat.add_le_add hd1 hc1
          _ = 14 * m * (2 ^ m * 2 ^ (2 * m)) + (m ^ 2 * (7 * 2 ^ m + 9) + 18 * m * 2 ^ m) := by ring
          _ ≤ 14 * m * 2 ^ (3 * m) + 2 * 2 ^ (3 * m) := by rw [← h2m_split]; exact Nat.add_le_add_left hrem _
          _ = 2 * ((7 * m + 1) * 2 ^ (3 * m)) := by ring
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hpoly : 32 * (((7 * m + 1) * 2 ^ (3 * m)) / 5) ^ 3 ≤ 2 ^ (10 * m) := by
      have hc := hc20 m hm
      have hcube : 125 * (((7 * m + 1) * 2 ^ (3 * m)) / 5) ^ 3 ≤
          ((7 * m + 1) * 2 ^ (3 * m)) ^ 3 := by
        simpa [mul_pow] using Nat.pow_le_pow_left (Nat.mul_div_le ((7 * m + 1) * 2 ^ (3 * m)) 5) 3
      have h2m_split : 2 ^ (10 * m) = 2 ^ m * (2 ^ (3 * m)) ^ 3 := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      have hmul : 125 * (32 * (((7 * m + 1) * 2 ^ (3 * m)) / 5) ^ 3) ≤ 125 * 2 ^ (10 * m) := by
        calc 125 * (32 * (((7 * m + 1) * 2 ^ (3 * m)) / 5) ^ 3)
            = 32 * (125 * (((7 * m + 1) * 2 ^ (3 * m)) / 5) ^ 3) := by ring
          _ ≤ 32 * ((7 * m + 1) * 2 ^ (3 * m)) ^ 3 := Nat.mul_le_mul_left _ hcube
          _ = (32 * (7 * m + 1) ^ 3) * (2 ^ (3 * m)) ^ 3 := by ring
          _ ≤ (125 * 2 ^ m) * (2 ^ (3 * m)) ^ 3 := Nat.mul_le_mul_right _ hc
          _ = 125 * 2 ^ (10 * m) := by rw [h2m_split]; ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    exact (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (hle_07.trans hr_bound) 3)).trans hpoly
  have hr_inv_le : ∀ m : ℕ, 20 ≤ m →
      ((tribesCols (2 * m) : ℝ))⁻¹ ≤ (semiBitLen m : ℝ) ^ (-(3 / 5 : ℝ)) := by
    intro m hm
    have hpass := hpass20 m hm
    have hr_ge : 2 ^ (2 * m - 1) ≤ tribesCols (2 * m) := two_pow_pred_le_tribesCols (by omega)
    have hr_pos : (0 : ℝ) < (tribesCols (2 * m) : ℝ) := by exact_mod_cast tribesCols_pos (2 * m)
    have hs_pos : 1 ≤ semiBitLen m := by
      unfold semiBitLen
      have h1 : 0 < 2 * m * 2 ^ m * tribesCols (2 * m) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by norm_num))) (tribesCols_pos (2 * m))
      omega
    have hsub := div_le_rpow_neg_of_pow_mul_le (num := 1) (den := (tribesCols (2 * m) : ℝ))
      (p := 5) (w := 3) (by omega) hs_pos (by norm_num) hr_pos (by
        have h5 : (2 ^ (10 * m) : ℕ) ≤ 32 * (tribesCols (2 * m)) ^ 5 := by
          calc
            2 ^ (10 * m) = 32 * (2 ^ (2 * m - 1)) ^ 5 := by
              rw [← pow_mul, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]
              congr 1; omega
            _ ≤ 32 * (tribesCols (2 * m)) ^ 5 := by gcongr
        have hnat : (semiBitLen m) ^ 3 ≤ (tribesCols (2 * m)) ^ 5 :=
          Nat.le_of_mul_le_mul_left (hpass.trans h5) (by omega)
        have hR : ((semiBitLen m : ℝ) ^ 3) ≤ (tribesCols (2 * m) : ℝ) ^ 5 := by exact_mod_cast hnat
        rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        exact hR)
    simpa [one_div, neg_div] using hsub
  have hfail21 : 2 ^ (10 * 21) < 32 * (semiBitLenElem 21) ^ 3 := by decide
  have hm2_22 : ∀ k : ℕ, 22 ≤ k → k ^ 2 ≤ 2 ^ (2 * k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
        rw [show 2 * (u + 1) = 2 * u + 2 by ring, pow_add]
        nlinarith
  have hc22 : ∀ k : ℕ, 22 ≤ k → 32 * (2 * k + 1) ^ 3 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
        have hstep : 4 * (2 * (u + 1) + 1) ≤ 5 * (2 * u + 1) := by omega
        have hpow := Nat.pow_le_pow_left hstep 3
        rw [mul_pow, mul_pow] at hpow
        have h53 : 5 ^ 3 ≤ 2 * 4 ^ 3 := by decide
        have h12 : (2 * (u + 1) + 1) ^ 3 ≤ 2 * (2 * u + 1) ^ 3 := by
          have : (4 : ℕ) ^ 3 * (2 * (u + 1) + 1) ^ 3 ≤ (4 : ℕ) ^ 3 * (2 * (2 * u + 1) ^ 3) := by
            calc 4 ^ 3 * (2 * (u + 1) + 1) ^ 3 ≤ 5 ^ 3 * (2 * u + 1) ^ 3 := hpow
              _ ≤ (2 * 4 ^ 3) * (2 * u + 1) ^ 3 := Nat.mul_le_mul_right _ h53
              _ = 4 ^ 3 * (2 * (2 * u + 1) ^ 3) := by ring
          exact Nat.le_of_mul_le_mul_left this (by positivity)
        rw [pow_succ' 2 u]
        calc
          32 * (2 * (u + 1) + 1) ^ 3 ≤ 32 * (2 * (2 * u + 1) ^ 3) := Nat.mul_le_mul_left _ h12
          _ = 2 * (32 * (2 * u + 1) ^ 3) := by ring
          _ ≤ 2 * 2 ^ u := Nat.mul_le_mul_left 2 ih
  have hpass22 : ∀ m : ℕ, 22 ≤ m → 32 * (semiBitLenElem m) ^ 3 ≤ 2 ^ (10 * m) := by
    intro m hm
    have hle : semiBitLenElem m ≤ (2 * m + 1) * 2 ^ (3 * m) := by
      unfold semiBitLenElem
      have h1 : m ^ 2 * 2 ^ m ≤ 2 ^ (3 * m) := by
        have h23 : 2 ^ (3 * m) = 2 ^ (2 * m) * 2 ^ m := by rw [← pow_add]; congr 1; omega
        rw [h23]; exact Nat.mul_le_mul_right _ (hm2_22 m hm)
      nlinarith
    have h2m_split : 2 ^ (10 * m) = 2 ^ m * (2 ^ (3 * m)) ^ 3 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    calc
      32 * (semiBitLenElem m) ^ 3 ≤ 32 * ((2 * m + 1) * 2 ^ (3 * m)) ^ 3 := by gcongr
      _ = (32 * (2 * m + 1) ^ 3) * (2 ^ (3 * m)) ^ 3 := by ring
      _ ≤ 2 ^ m * (2 ^ (3 * m)) ^ 3 := Nat.mul_le_mul_right _ (hc22 m hm)
      _ = 2 ^ (10 * m) := h2m_split.symm
  exact ⟨hfail19, fun m hm => ⟨hpass20 m hm, hr_inv_le m hm⟩, hfail21, hpass22⟩

/-- Input size of Lemma 18 for parameter `h ≥ 1` (`m = 2 * h`): equals `semiBitLen (2 * h)`. -/
noncomputable def semiSize (h : ℕ) : ℕ :=
  semiBitLen (2 * h)

private theorem semiSize_eq (h : ℕ) :
    semiSize h = (2 * h) * ((2 * h) * tribesCols (2 * h)) +
      2 ^ (2 * h) * ((4 * h) * tribesCols (4 * h)) := by
  unfold semiSize semiBitLen
  rw [show 2 * (2 * h) = 4 * h by ring]
  ring

/-- Structured input `(A, P)` for Lemma 18: `2*h` Tribes instances of size `(2*h) × r_{2h}`
followed by `2^{2h}` Tribes instances of size `(4*h) × r_{4h}`. -/
abbrev SemiInput (h : ℕ) :=
  (Fin (2 * h) → Fin (2 * h) → Fin (tribesCols (2 * h)) → Bool) ×
    ((Fin (2 * h) → Bool) → Fin (4 * h) → Fin (tribesCols (4 * h)) → Bool)

/-- Flattening bijection `SemiInput h ≃ (Fin (semiSize h) → Bool)`. -/
noncomputable def semiInputEquiv (h : ℕ) : SemiInput h ≃ (Fin (semiSize h) → Bool) :=
  let m := 2 * h
  let r := tribesCols m
  let R := tribesCols (4 * h)
  let e1 : (Fin m → Fin m → Fin r → Bool) ≃ (Fin (m ^ 2 * r) → Bool) :=
    { toFun := fun A u => (matTupleEquiv m r A) ⟨u.val, by have := u.isLt; nlinarith⟩
      invFun := fun v => (matTupleEquiv m r).symm fun u => v ⟨u.val, by have := u.isLt; nlinarith⟩
      left_inv := fun A => by
        dsimp only
        have h : (fun u => (matTupleEquiv m r A) ⟨u.val, by have := u.isLt; nlinarith⟩) =
            matTupleEquiv m r A := funext fun u => congrArg _ (Fin.ext rfl)
        rw [h, Equiv.symm_apply_apply]
      right_inv := fun v => by
        funext u
        have h := (matTupleEquiv m r).apply_symm_apply fun u' =>
          v ⟨u'.val, by have := u'.isLt; nlinarith⟩
        exact congrFun h _ }
  let e2 : ((Fin m → Bool) → Fin (4 * h) → Fin R → Bool) ≃
      (Fin (4 * h * 2 ^ m * R) → Bool) :=
    let f1 : ((Fin m → Bool) → Fin (4 * h) → Fin R → Bool) ≃
        (Fin (2 ^ m) → (Fin (4 * h * R) → Bool)) :=
      { toFun := fun P k u =>
          let kj := finProdFinEquiv.symm u
          P ((bitAddrEquiv m).symm k) kj.1 kj.2
        invFun := fun v a k j => v (bitAddrEquiv m a) (finProdFinEquiv (k, j))
        left_inv := fun P => by funext a k j; simp [finProdFinEquiv.symm_apply_apply]
        right_inv := fun v => by
          funext k u
          dsimp only
          rw [Equiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply] }
    let g := f1.trans (flattenFunEquiv (2 ^ m) (4 * h * R))
    have hcard : 4 * h * 2 ^ m * R = 2 ^ m * (4 * h * R) := by ring
    { toFun := fun P u => (g P) ⟨u.val, by have := u.isLt; omega⟩
      invFun := fun v => g.symm fun u => v ⟨u.val, by have := u.isLt; omega⟩
      left_inv := fun P => by
        dsimp only
        have h : (fun u => (g P) ⟨u.val, by have := u.isLt; omega⟩) = g P :=
          funext fun u => congrArg _ (Fin.ext rfl)
        rw [h, Equiv.symm_apply_apply]
      right_inv := fun v => by
        funext u
        have h := g.apply_symm_apply fun u' => v ⟨u'.val, by have := u'.isLt; omega⟩
        exact congrFun h _ }
  let castTot : (Fin (m ^ 2 * r + 4 * h * 2 ^ m * R) → Bool) ≃ (Fin (semiSize h) → Bool) :=
    Equiv.piCongrLeft (fun _ => Bool) (finCongr (by
      rw [semiSize_eq]; dsimp only [m, r, R]; ring))
  ((Equiv.prodCongr e1 e2).trans (padBitsEquiv _ _)).trans castTot

/-- Index in `Fin (semiSize h)` for matrix bit `A i k j`. -/
noncomputable def semiMatIdx (h : ℕ) (i k : Fin (2 * h)) (j : Fin (tribesCols (2 * h))) :
    Fin (semiSize h) :=
  let u := finProdFinEquiv (i, finProdFinEquiv (k, j))
  ⟨u.val, by
    have h1 := u.isLt
    rw [semiSize_eq]
    have : 2 * h * (2 * h * tribesCols (2 * h)) = (2 * h) ^ 2 * tribesCols (2 * h) := by ring
    omega⟩

/-- Index in `Fin (semiSize h)` for `P a`'s entry `(k, j)`. -/
noncomputable def semiColIdx (h : ℕ) (a : Fin (2 * h) → Bool) (k : Fin (4 * h))
    (j : Fin (tribesCols (4 * h))) : Fin (semiSize h) :=
  let m := 2 * h
  let r := tribesCols m
  let R := tribesCols (4 * h)
  let base := m ^ 2 * r
  let off := finProdFinEquiv (bitAddrEquiv m a, finProdFinEquiv (k, j))
  ⟨base + off.val, by
    have hlt := off.isLt
    dsimp only [m, R] at hlt
    rw [semiSize_eq]
    have : m ^ 2 * r = 2 * h * (2 * h * tribesCols (2 * h)) := by dsimp only [m, r]; ring
    omega⟩

@[simp]
private theorem semiInputEquiv_semiMatIdx (h : ℕ)
    (A : Fin (2 * h) → Fin (2 * h) → Fin (tribesCols (2 * h)) → Bool)
    (P : (Fin (2 * h) → Bool) → Fin (4 * h) → Fin (tribesCols (4 * h)) → Bool)
    (i k : Fin (2 * h)) (j : Fin (tribesCols (2 * h))) :
    semiInputEquiv h (A, P) (semiMatIdx h i k j) = A i k j := by
  let u := finProdFinEquiv (i, finProdFinEquiv (k, j))
  have hlt : u.val < (2 * h) ^ 2 * tribesCols (2 * h) := by
    have := u.isLt; linarith [show (2 * h) ^ 2 * tribesCols (2 * h) =
      2 * h * (2 * h * tribesCols (2 * h)) by ring]
  have hlt2 : u.val < (2 * h) ^ 2 * tribesCols (2 * h) +
      4 * h * 2 ^ (2 * h) * tribesCols (4 * h) := hlt.trans_le (Nat.le_add_right _ _)
  change (padBitsEquiv ((2 * h) ^ 2 * tribesCols (2 * h))
    (4 * h * 2 ^ (2 * h) * tribesCols (4 * h)) _) ⟨u.val, hlt2⟩ = A i k j
  simp only [padBitsEquiv, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map_apply, hlt, ↓reduceDIte]
  have hid : (⟨u.val, by have := u.isLt; nlinarith⟩ :
      Fin (2 * h * (2 * h * tribesCols (2 * h)))) = u := Fin.ext rfl
  rw [hid]
  simp only [u, matTupleEquiv, Equiv.coe_fn_mk, finProdFinEquiv.symm_apply_apply]

@[simp]
private theorem semiInputEquiv_semiColIdx (h : ℕ)
    (A : Fin (2 * h) → Fin (2 * h) → Fin (tribesCols (2 * h)) → Bool)
    (P : (Fin (2 * h) → Bool) → Fin (4 * h) → Fin (tribesCols (4 * h)) → Bool)
    (a : Fin (2 * h) → Bool) (k : Fin (4 * h)) (j : Fin (tribesCols (4 * h))) :
    semiInputEquiv h (A, P) (semiColIdx h a k j) = P a k j := by
  let m := 2 * h
  let r := tribesCols m
  let R := tribesCols (4 * h)
  let base := m ^ 2 * r
  let off := finProdFinEquiv (bitAddrEquiv m a, finProdFinEquiv (k, j))
  have hlt := off.isLt
  have hlt' : off.val < 4 * h * 2 ^ m * R := by
    dsimp only [R]; linarith [hlt, show 2 ^ m * (4 * h * tribesCols (4 * h)) =
      4 * h * 2 ^ m * tribesCols (4 * h) by ring]
  change (padBitsEquiv base (4 * h * 2 ^ m * R) _)
    ⟨base + off.val, by omega⟩ = P a k j
  have hnlt : ¬ base + off.val < base := by omega
  simp only [padBitsEquiv, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map_apply, hnlt, ↓reduceDIte]
  have hid : (⟨base + off.val - base, by dsimp only [R]; omega⟩ : Fin (2 ^ m * (4 * h * R))) = off :=
    Fin.ext (Nat.add_sub_cancel_left _ _)
  rw [hid]
  simp only [off, m, flattenFunEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
    finProdFinEquiv.symm_apply_apply, Equiv.symm_apply_apply]

private noncomputable def semiStep (h : ℕ) (Ap : SemiInput h)
    (j₀ : Fin (tribesCols (4 * h))) : SemiInput h :=
  let _ : Nonempty (Fin (tribesCols (2 * h))) := ⟨⟨0, tribesCols_pos (2 * h)⟩⟩
  let a : Fin (2 * h) → Bool := fun i => tribesBool (2 * h) (tribesCols (2 * h)) (Ap.1 i)
  (Ap.1, if hammingWeight a = h then
    Function.update Ap.2 a (fun k' j => if j = j₀ then true else Ap.2 a k' j) else Ap.2)

/-- **Lemma 18 Construction (`semiJoint h hh`):**
Samples `(A, P) ~ Unif` and `j₀ : Fin (tribesCols (4 * h))` uniformly; when `|Tribes(A)| = h`,
forces column `j₀` of `P (Tribes A)` to all `true`, outputting `((A, Q), (A, P))`. -/
noncomputable def semiJoint (h : ℕ) (_hh : 1 ≤ h) :
    JointDist (Fin (semiSize h) → Bool) (Fin (semiSize h) → Bool) :=
  let _ : Nonempty (Fin (tribesCols (4 * h))) := ⟨⟨0, tribesCols_pos (4 * h)⟩⟩
  mapProbDist
    (fun Apj : SemiInput h × Fin (tribesCols (4 * h)) =>
      (semiInputEquiv h (semiStep h Apj.1 Apj.2), semiInputEquiv h Apj.1))
    (unifProbDist (SemiInput h × Fin (tribesCols (4 * h))))

/-- `sndMargin (semiJoint h hh) = unifProbDist (Fin (semiSize h) → Bool)`. -/
theorem sndMargin_semiJoint (h : ℕ) (hh : 1 ≤ h) :
    sndMargin (semiJoint h hh) = unifProbDist (Fin (semiSize h) → Bool) := by
  let _ : Nonempty (Fin (tribesCols (4 * h))) := ⟨⟨0, tribesCols_pos (4 * h)⟩⟩
  unfold sndMargin semiJoint
  rw [mapProbDist_comp]
  have hcomp : (Prod.snd ∘ fun Apj : SemiInput h × Fin (tribesCols (4 * h)) =>
      (semiInputEquiv h (semiStep h Apj.1 Apj.2), semiInputEquiv h Apj.1)) =
      fun Apj => semiInputEquiv h Apj.1 := rfl
  rw [hcomp, unifProbDist_prod_eq_prodJoint]
  have heq_map : mapProbDist (fun Apj : SemiInput h × Fin (tribesCols (4 * h)) =>
      semiInputEquiv h Apj.1)
      (prodJoint (unifProbDist (SemiInput h)) (unifProbDist (Fin (tribesCols (4 * h))))) =
      mapProbDist (semiInputEquiv h) (unifProbDist (SemiInput h)) := by
    rw [show (fun Apj : SemiInput h × Fin (tribesCols (4 * h)) => semiInputEquiv h Apj.1) =
        (semiInputEquiv h ∘ Prod.fst) from rfl, ← mapProbDist_comp, ← fstMargin,
      fstMargin_prodJoint]
  rw [heq_map, mapProbDist_equiv_unif]

/-- `semiJoint h hh` is a `1 / tribesCols (4 * h)`-semi-coupling. -/
theorem semiJoint_isSemiCoupling (h : ℕ) (hh : 1 ≤ h) :
    IsSemiCoupling (semiJoint h hh) ((tribesCols (4 * h) : ℝ))⁻¹ := by
  let _ : Nonempty (Fin (tribesCols (4 * h))) := ⟨⟨0, tribesCols_pos (4 * h)⟩⟩
  have hR_pos : (0 : ℝ) < (tribesCols (4 * h) : ℝ) := by exact_mod_cast tribesCols_pos (4 * h)
  rw [isSemiCoupling_iff_mul _ (by positivity)]
  intro y k
  rw [sndMargin_semiJoint]
  set AP := (semiInputEquiv h).symm y
  have hy_eq : y = semiInputEquiv h AP := ((semiInputEquiv h).apply_symm_apply y).symm
  let A := AP.1
  let P := AP.2
  let a : Fin (2 * h) → Bool := fun i => tribesBool (2 * h) (tribesCols (2 * h)) (A i)
  have hunif_y : (unifProbDist (Fin (semiSize h) → Bool)).p y =
      ((Fintype.card (SemiInput h) : ℝ))⁻¹ := by
    unfold unifProbDist
    rw [Fintype.card_congr (semiInputEquiv h)]
  rw [hunif_y]
  unfold semiJoint mapProbDist
  dsimp only
  have hpt : ∀ x : Fin (semiSize h) → Bool,
      (if x k ≠ y k then
        ∑ Apj : SemiInput h × Fin (tribesCols (4 * h)),
          if (semiInputEquiv h (semiStep h Apj.1 Apj.2), semiInputEquiv h Apj.1) = (x, y)
          then (unifProbDist (SemiInput h × Fin (tribesCols (4 * h)))).p Apj else 0
      else 0) =
      ((Fintype.card (SemiInput h) : ℝ))⁻¹ * ((tribesCols (4 * h) : ℝ))⁻¹ *
        ∑ j₀ : Fin (tribesCols (4 * h)),
          if x k ≠ y k ∧ semiInputEquiv h (semiStep h (A, P) j₀) = x then (1 : ℝ) else 0 := by
    intro x
    rw [Fintype.sum_prod_type]
    have huniq : ∀ Ap : SemiInput h, ∀ j₀ : Fin (tribesCols (4 * h)),
        ((semiInputEquiv h (semiStep h Ap j₀), semiInputEquiv h Ap) = (x, y)) ↔
        Ap = (A, P) ∧ semiInputEquiv h (semiStep h (A, P) j₀) = x := by
      intro Ap j₀
      constructor
      · intro hpair
        have hAp : Ap = (A, P) := (semiInputEquiv h).injective ((congrArg Prod.snd hpair).trans hy_eq)
        have hx1 := congrArg Prod.fst hpair
        rw [hAp] at hx1
        exact ⟨hAp, hx1⟩
      · rintro ⟨rfl, hx1⟩
        exact Prod.ext hx1 hy_eq.symm
    have hsum_ap : (∑ Ap : SemiInput h, ∑ j₀ : Fin (tribesCols (4 * h)),
        if (semiInputEquiv h (semiStep h Ap j₀), semiInputEquiv h Ap) = (x, y)
        then (unifProbDist (SemiInput h × Fin (tribesCols (4 * h)))).p (Ap, j₀) else 0) =
        ∑ j₀ : Fin (tribesCols (4 * h)),
          if semiInputEquiv h (semiStep h (A, P) j₀) = x
          then ((Fintype.card (SemiInput h) : ℝ))⁻¹ * ((tribesCols (4 * h) : ℝ))⁻¹ else 0 := by
      have hterm_ap : ∀ Ap : SemiInput h,
          (∑ j₀ : Fin (tribesCols (4 * h)),
            if (semiInputEquiv h (semiStep h Ap j₀), semiInputEquiv h Ap) = (x, y)
            then (unifProbDist (SemiInput h × Fin (tribesCols (4 * h)))).p (Ap, j₀) else 0) =
          if Ap = (A, P) then
            ∑ j₀ : Fin (tribesCols (4 * h)),
              if semiInputEquiv h (semiStep h (A, P) j₀) = x
              then ((Fintype.card (SemiInput h) : ℝ))⁻¹ * ((tribesCols (4 * h) : ℝ))⁻¹ else 0
          else 0 := fun Ap => by
        by_cases hAp : Ap = (A, P)
        · subst hAp
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun j₀ _ => ?_
          have hiff := huniq (A, P) j₀
          simp only [true_and] at hiff
          have hp_unif : (unifProbDist (SemiInput h × Fin (tribesCols (4 * h)))).p ((A, P), j₀) =
              ((Fintype.card (SemiInput h) : ℝ))⁻¹ * ((tribesCols (4 * h) : ℝ))⁻¹ := by
            change ((Fintype.card (SemiInput h × Fin (tribesCols (4 * h))) : ℝ))⁻¹ = _
            rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
          by_cases hc : (semiInputEquiv h (semiStep h (A, P) j₀), semiInputEquiv h (A, P)) = (x, y)
          · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true, hp_unif]
          · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
        · simp only [hAp, ↓reduceIte]
          refine Finset.sum_eq_zero fun j₀ _ => ?_
          have hiff := mt (huniq Ap j₀).mp
          simp only [hAp, false_and, not_false_eq_true, forall_true_left] at hiff
          simp [hiff]
      simp_rw [hterm_ap]
      rw [Finset.sum_eq_single (A, P) (fun Ap _ hne => by simp [hne])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
    rw [hsum_ap]
    by_cases hxk : x k ≠ y k
    · simp only [eq_true hxk, ite_true, true_and]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₀ _ => ?_
      split_ifs <;> ring
    · simp only [eq_false hxk, ite_false, false_and, Finset.sum_const_zero, mul_zero]
  simp_rw [hpt]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum_j₀ : ∀ j₀ : Fin (tribesCols (4 * h)),
      (∑ x : Fin (semiSize h) → Bool,
        if x k ≠ y k ∧ semiInputEquiv h (semiStep h (A, P) j₀) = x then (1 : ℝ) else 0) ≤
      if k.val ≥ (2 * h) ^ 2 * tribesCols (2 * h) ∧
          ∃ k' : Fin (4 * h), k = semiColIdx h a k' j₀ then (1 : ℝ) else 0 := by
    intro j₀
    rw [Finset.sum_eq_single (semiInputEquiv h (semiStep h (A, P) j₀))
      (fun x _ hne => by simp only [eq_false hne.symm, and_false, ite_false])
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hxk : (semiInputEquiv h (semiStep h (A, P) j₀)) k ≠ y k
    · have hcoord : (2 * h) ^ 2 * tribesCols (2 * h) ≤ k.val ∧
          ∃ k' : Fin (4 * h), k = semiColIdx h a k' j₀ := by
        by_cases hlt : k.val < (2 * h) ^ 2 * tribesCols (2 * h)
        · exfalso
          have h1 : k.val < 2 * h * (2 * h * tribesCols (2 * h)) := by
            linarith [show (2 * h) ^ 2 * tribesCols (2 * h) = 2 * h * (2 * h * tribesCols (2 * h)) by ring]
          let p1 := finProdFinEquiv.symm ⟨k.val, h1⟩
          let p2 := finProdFinEquiv.symm p1.2
          have hk_mat : k = semiMatIdx h p1.1 p2.1 p2.2 := by
            ext; dsimp only [semiMatIdx]
            have hp2 : finProdFinEquiv p2 = p1.2 := finProdFinEquiv.apply_symm_apply p1.2
            have hp1 : finProdFinEquiv (p1.1, p1.2) = ⟨k.val, h1⟩ := by
              simpa only [Prod.mk.eta] using finProdFinEquiv.apply_symm_apply ⟨k.val, h1⟩
            have htot : finProdFinEquiv (p1.1, finProdFinEquiv p2) = ⟨k.val, h1⟩ := by
              rw [hp2]; exact hp1
            exact (congrArg Fin.val htot).symm
          change (semiInputEquiv h (A, (semiStep h (A, P) j₀).2)) k ≠ y k at hxk
          rw [hk_mat, hy_eq, semiInputEquiv_semiMatIdx, semiInputEquiv_semiMatIdx] at hxk
          exact hxk rfl
        · have hge : (2 * h) ^ 2 * tribesCols (2 * h) ≤ k.val := Nat.le_of_not_lt hlt
          refine ⟨hge, ?_⟩
          have hk_lt : k.val < semiSize h := k.isLt
          have htot : k.val < (2 * h) ^ 2 * tribesCols (2 * h) + 2 ^ (2 * h) * (4 * h * tribesCols (4 * h)) :=
            lt_of_lt_of_eq hk_lt (by rw [semiSize_eq]; ring)
          let q := finProdFinEquiv.symm (⟨k.val - (2 * h) ^ 2 * tribesCols (2 * h), by omega⟩ :
            Fin (2 ^ (2 * h) * (4 * h * tribesCols (4 * h))))
          let a₀ := (bitAddrEquiv (2 * h)).symm q.1
          let kj := finProdFinEquiv.symm q.2
          have hk_col : k = semiColIdx h a₀ kj.1 kj.2 := by
            ext; dsimp only [semiColIdx]
            have h1 := finProdFinEquiv.apply_symm_apply q.2
            have h2 : finProdFinEquiv (bitAddrEquiv (2 * h) a₀, finProdFinEquiv kj) =
                ⟨k.val - (2 * h) ^ 2 * tribesCols (2 * h), by omega⟩ := by
              dsimp only [a₀, kj]
              rw [Equiv.apply_symm_apply, finProdFinEquiv.apply_symm_apply, Prod.mk.eta,
                finProdFinEquiv.apply_symm_apply]
            have h2v := congrArg Fin.val h2
            dsimp only at h2v
            rw [h2v]; omega
          change (semiInputEquiv h (A, (semiStep h (A, P) j₀).2)) k ≠ y k at hxk
          rw [hk_col, hy_eq, semiInputEquiv_semiColIdx, semiInputEquiv_semiColIdx] at hxk
          change (if hammingWeight a = h then Function.update P a
            (fun k' j => if j = j₀ then true else P a k' j) else P) a₀ kj.1 kj.2 ≠ P a₀ kj.1 kj.2 at hxk
          have ha_eq : a₀ = a ∧ kj.2 = j₀ := by
            by_cases hwt : hammingWeight a = h
            · simp only [eq_true hwt, ite_true] at hxk
              by_cases ha0 : a₀ = a
              · rw [ha0, Function.update_self] at hxk
                by_cases hj : kj.2 = j₀
                · exact ⟨ha0, hj⟩
                · simp [hj] at hxk
              · simp [Function.update_of_ne ha0] at hxk
            · simp only [eq_false hwt, ite_false] at hxk; exact absurd rfl hxk
          exact ⟨kj.1, by rw [hk_col, ha_eq.1, ha_eq.2]⟩
      simp only [hxk, hcoord, ne_eq, not_false_eq_true, and_self, ↓reduceIte, le_rfl]
    · simp only [hxk, false_and, ↓reduceIte]; split_ifs <;> norm_num
  have hsum_j_le : (∑ j₀ : Fin (tribesCols (4 * h)),
      if k.val ≥ (2 * h) ^ 2 * tribesCols (2 * h) ∧
          ∃ k' : Fin (4 * h), k = semiColIdx h a k' j₀ then (1 : ℝ) else 0) ≤ 1 := by
    by_cases hex : ∃ j₀ : Fin (tribesCols (4 * h)),
        k.val ≥ (2 * h) ^ 2 * tribesCols (2 * h) ∧
          ∃ k' : Fin (4 * h), k = semiColIdx h a k' j₀
    · obtain ⟨j₁, hj₁⟩ := hex
      have huniq_j : ∀ j₀ : Fin (tribesCols (4 * h)),
          (k.val ≥ (2 * h) ^ 2 * tribesCols (2 * h) ∧
            ∃ k' : Fin (4 * h), k = semiColIdx h a k' j₀) → j₀ = j₁ := by
        rintro j₀ ⟨_, k₀, hk₀⟩
        obtain ⟨_, k₁, hk₁⟩ := hj₁
        have heq := hk₀.symm.trans hk₁
        have hval : (finProdFinEquiv (bitAddrEquiv (2 * h) a, finProdFinEquiv (k₀, j₀))).val =
            (finProdFinEquiv (bitAddrEquiv (2 * h) a, finProdFinEquiv (k₁, j₁))).val := by
          have := congrArg Fin.val heq
          dsimp only [semiColIdx] at this
          omega
        have hpr := finProdFinEquiv.injective (Fin.ext hval)
        have hkj := finProdFinEquiv.injective (congrArg Prod.snd hpr)
        exact congrArg Prod.snd hkj
      rw [Finset.sum_eq_single j₁ (fun j₀ _ hne => by simp [mt (huniq_j j₀) hne])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [hj₁]
    · have h0 : ∀ j₀ : Fin (tribesCols (4 * h)),
          ¬ (k.val ≥ (2 * h) ^ 2 * tribesCols (2 * h) ∧
            ∃ k' : Fin (4 * h), k = semiColIdx h a k' j₀) := fun j₀ h => hex ⟨j₀, h⟩
      simp_rw [h0]
      simp
  calc
    ((Fintype.card (SemiInput h) : ℝ))⁻¹ * ((tribesCols (4 * h) : ℝ))⁻¹ *
        ∑ j₀ : Fin (tribesCols (4 * h)), ∑ x : Fin (semiSize h) → Bool,
          (if x k ≠ y k ∧ semiInputEquiv h (semiStep h (A, P) j₀) = x then (1 : ℝ) else 0)
        ≤ ((Fintype.card (SemiInput h) : ℝ))⁻¹ * ((tribesCols (4 * h) : ℝ))⁻¹ *
          ∑ j₀ : Fin (tribesCols (4 * h)),
            (if k.val ≥ (2 * h) ^ 2 * tribesCols (2 * h) ∧
                ∃ k' : Fin (4 * h), k = semiColIdx h a k' j₀ then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₀ _ => hsum_j₀ j₀) (by positivity)
    _ ≤ ((Fintype.card (SemiInput h) : ℝ))⁻¹ * ((tribesCols (4 * h) : ℝ))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hsum_j_le (by positivity)
    _ = ((tribesCols (4 * h) : ℝ))⁻¹ * ((Fintype.card (SemiInput h) : ℝ))⁻¹ := by ring

/-- **One-Sided Coupling Asymmetry (`semiJoint_not_two_sided_semicoupling`):**
While `(x, u) ~ semiJoint h hh` is a `(tribesCols (4 * h))⁻¹`-semi-coupling, its reverse
`swapJoint (semiJoint h hh)` fails `IsSemiCoupling` for every `ε < 1 / 2` (conditioning on
`Q` having column `0` all-`true` leaves bit `(0, 0)` of `P` uniform, disagreeing with `true`
with conditional probability `1 / 2`). -/
theorem semiJoint_not_two_sided_semicoupling (h : ℕ) (hh : 1 ≤ h) {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ IsSemiCoupling (swapJoint (semiJoint h hh)) ε := by
  intro hsemi
  let m := 2 * h
  let r := tribesCols m
  let R := tribesCols (4 * h)
  let _ : Nonempty (Fin r) := ⟨⟨0, tribesCols_pos m⟩⟩
  let _ : Nonempty (Fin R) := ⟨⟨0, tribesCols_pos (4 * h)⟩⟩
  let A : Fin m → Fin m → Fin r → Bool := fun i _ _ => if i.val < h then true else false
  have ha_wt : hammingWeight (fun i : Fin m => tribesBool m r (A i)) = h := by
    have ha_eq : ∀ i : Fin m, tribesBool m r (A i) = decide (i.val < h) := fun i => by
      by_cases hi : i.val < h
      · simp [tribesBool, A, hi]
      · simp only [tribesBool, A, hi, ↓reduceIte]
        exact decide_eq_false (fun ⟨_, hj⟩ => Bool.false_ne_true (hj ⟨0, by omega⟩))
    let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.val < h
    have hS_card : S.card = h := by
      let e : { i : Fin m // i ∈ S } ≃ Fin h :=
        { toFun := fun ⟨i, hi⟩ => ⟨i.val, (Finset.mem_filter.mp hi).2⟩
          invFun := fun k => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun _ => rfl }
      simpa [Fintype.card_coe] using Fintype.card_congr e
    unfold hammingWeight
    have hfilt : Finset.univ.filter (fun i : Fin m => tribesBool m r (A i) = true) = S := by
      ext i; simp [S, ha_eq]
    rw [hfilt, hS_card]
  let a : Fin m → Bool := fun i => tribesBool m r (A i)
  let Q₀ : (Fin m → Bool) → Fin (4 * h) → Fin R → Bool := fun b k j =>
    if b = a ∧ j.val = 0 then true else false
  let x := semiInputEquiv h (A, Q₀)
  let coord : Fin (semiSize h) := semiColIdx h a ⟨0, by omega⟩ ⟨0, tribesCols_pos (4 * h)⟩
  have hQ₀_j : ∀ j₀ : Fin R, ∀ P : (Fin m → Bool) → Fin (4 * h) → Fin R → Bool,
      Function.update P a (fun k' j => if j = j₀ then true else P a k' j) = Q₀ ↔
        j₀ = ⟨0, tribesCols_pos (4 * h)⟩ ∧
          (∀ b k' j, b ≠ a → P b k' j = Q₀ b k' j) ∧
          (∀ k' j, j ≠ ⟨0, tribesCols_pos (4 * h)⟩ → P a k' j = false) := by
    intro j₀ P
    constructor
    · intro hup
      have hj0 : j₀ = ⟨0, tribesCols_pos (4 * h)⟩ := by
        by_contra hne
        have hk0 : (Function.update P a (fun k' j => if j = j₀ then true else P a k' j)) a
            ⟨0, by omega⟩ j₀ = true := by simp
        rw [hup] at hk0
        have hne0 : j₀.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [Q₀, hne0] at hk0
      refine ⟨hj0, fun b k' j hb => ?_, fun k' j hj => ?_⟩
      · have h1 := congrFun (congrFun (congrFun hup b) k') j
        simpa [Function.update_of_ne hb] using h1
      · have h1 := congrFun (congrFun (congrFun hup a) k') j
        have hne_j0 : j ≠ j₀ := fun h => hj (h.trans hj0)
        have hne0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simpa [Q₀, hne_j0, hne0] using h1
    · rintro ⟨rfl, hrest1, hrest2⟩
      funext b k' j
      by_cases hb : b = a
      · subst hb
        simp only [Function.update_self, Q₀, true_and]
        by_cases hj : j = ⟨0, tribesCols_pos (4 * h)⟩
        · subst hj; simp
        · have hne0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
          simp only [hj, ↓reduceIte, hne0]
          exact hrest2 k' j hj
      · rw [Function.update_of_ne hb]
        exact hrest1 b k' j hb
  have hx_supp : 0 < (sndMargin (swapJoint (semiJoint h hh))).p x := by
    rw [sndMargin_swapJoint, fstMargin_p]
    refine Finset.sum_pos' (fun y _ => (semiJoint h hh).nonneg (x, y)) ⟨x, Finset.mem_univ x, ?_⟩
    unfold semiJoint mapProbDist
    dsimp only
    refine Finset.sum_pos' (fun Apj _ => by
        split_ifs <;> first | exact (unifProbDist _).nonneg _ | exact le_rfl)
      ⟨((A, Q₀), ⟨0, tribesCols_pos (4 * h)⟩), Finset.mem_univ _, ?_⟩
    have hupd_eq : Function.update Q₀ a (fun k' j => if j = ⟨0, tribesCols_pos (4 * h)⟩ then true
        else Q₀ a k' j) = Q₀ := by
      funext b k' j
      by_cases hb : b = a
      · subst hb; simp only [Function.update_self, Q₀, true_and]
        by_cases hj : j.val = 0 <;> simp [hj, Fin.ext_iff]
      · simp [Function.update_of_ne hb]
    have hpair : (semiInputEquiv h (semiStep h (A, Q₀) ⟨0, tribesCols_pos (4 * h)⟩),
        semiInputEquiv h (A, Q₀)) = (x, x) := by
      have hst : semiStep h (A, Q₀) ⟨0, tribesCols_pos (4 * h)⟩ = (A, Q₀) := by
        dsimp only [semiStep]
        exact Prod.ext rfl (by
          change (if hammingWeight a = h then Function.update Q₀ a
            (fun k j => if j = ⟨0, tribesCols_pos (4 * h)⟩ then true else Q₀ a k j) else Q₀) = Q₀
          simp only [hupd_eq, ite_self])
      rw [hst]
    simp only [eq_true hpair, ite_true]
    change 0 < ((Fintype.card (SemiInput h × Fin (tribesCols (4 * h))) : ℝ))⁻¹
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have h12_eq := hsemi x hx_supp coord
  have hcoord_x : x coord = true := by
    dsimp only [x, coord]; rw [semiInputEquiv_semiColIdx]; simp [Q₀]
  have hratio_eq :
      (∑ y : Fin (semiSize h) → Bool, if y coord ≠ x coord
          then (swapJoint (semiJoint h hh)).p (y, x) else 0) /
        (sndMargin (swapJoint (semiJoint h hh))).p x = 1 / 2 := by
    let invC : ℝ := ((Fintype.card (SemiInput h) : ℝ) * (R : ℝ))⁻¹
    have hinvC_pos : 0 < invC := by
      have : (0 : ℝ) < (Fintype.card (SemiInput h) : ℝ) := by exact_mod_cast Fintype.card_pos
      have : (0 : ℝ) < (R : ℝ) := by exact_mod_cast tribesCols_pos (4 * h)
      positivity
    let P_set : Finset ((Fin m → Bool) → Fin (4 * h) → Fin R → Bool) :=
      Finset.univ.filter fun P =>
        (∀ b k' j, b ≠ a → P b k' j = Q₀ b k' j) ∧
        ∀ k' j, j ≠ ⟨0, tribesCols_pos (4 * h)⟩ → P a k' j = false
    have hcard_P : P_set.card = 2 ^ (4 * h) := by
      let eP : { P // P ∈ P_set } ≃ (Fin (4 * h) → Bool) :=
        { toFun := fun ⟨P, _⟩ k' => P a k' ⟨0, tribesCols_pos (4 * h)⟩
          invFun := fun f =>
            ⟨fun b k' j => if b = a ∧ j = ⟨0, tribesCols_pos (4 * h)⟩ then f k' else Q₀ b k' j,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨fun b k' j hb => by simp [hb],
                 fun k' j hj => by
                   have hne0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
                   simp [hj, Q₀, hne0]⟩⟩⟩
          left_inv := fun ⟨P, hP⟩ => by
            apply Subtype.ext; funext b k' j
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hP).2
            by_cases hb : b = a
            · subst hb
              by_cases hj : j = ⟨0, tribesCols_pos (4 * h)⟩
              · subst hj; simp
              · have hne0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
                simp [hj, Q₀, hne0, h2 k' j hj]
            · simp [hb, h1 b k' j hb]
          right_inv := fun f => by funext k'; simp }
      have hcc := Fintype.card_congr eP
      simpa [Fintype.card_subtype, Fintype.card_bool, Fintype.card_fin] using hcc
    let P_set0 : Finset ((Fin m → Bool) → Fin (4 * h) → Fin R → Bool) :=
      P_set.filter fun P => P a ⟨0, by omega⟩ ⟨0, tribesCols_pos (4 * h)⟩ = false
    have hcard_P0 : P_set0.card = 2 ^ (4 * h - 1) := by
      let eP0 : { P // P ∈ P_set0 } ≃ { f : Fin (4 * h) → Bool // f ⟨0, by omega⟩ = false } :=
        { toFun := fun ⟨P, hP⟩ => ⟨fun k' => P a k' ⟨0, tribesCols_pos (4 * h)⟩,
            (Finset.mem_filter.mp hP).2⟩
          invFun := fun ⟨f, hf⟩ =>
            ⟨fun b k' j => if b = a ∧ j = ⟨0, tribesCols_pos (4 * h)⟩ then f k' else Q₀ b k' j,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨fun b k' j hb => by simp [hb],
                 fun k' j hj => by
                   have hne0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
                   simp [hj, Q₀, hne0]⟩⟩,
                by simpa using hf⟩⟩
          left_inv := fun ⟨P, hP⟩ => by
            apply Subtype.ext; funext b k' j
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2
            by_cases hb : b = a
            · subst hb
              by_cases hj : j = ⟨0, tribesCols_pos (4 * h)⟩
              · subst hj; simp
              · have hne0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
                simp [hj, Q₀, hne0, h2 k' j hj]
            · simp [hb, h1 b k' j hb]
          right_inv := fun ⟨f, hf⟩ => by apply Subtype.ext; funext k'; simp }
      let eTail : { f : Fin (4 * h) → Bool // f ⟨0, by omega⟩ = false } ≃
          (Fin (4 * h - 1) → Bool) :=
        { toFun := fun ⟨f, _⟩ k => f ⟨k.val + 1, by omega⟩
          invFun := fun g => ⟨fun k => if hk : k.val = 0 then false else g ⟨k.val - 1, by omega⟩,
            by simp⟩
          left_inv := fun ⟨f, hf⟩ => by
            apply Subtype.ext; funext k
            by_cases hk : k.val = 0
            · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
              rw [hk0]; simp [hf]
            · simp only [hk, ↓reduceDIte]
              congr 1; exact Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk))
          right_inv := fun g => by funext k; simp }
      have hcc := Fintype.card_congr (eP0.trans eTail)
      simpa [Fintype.card_subtype, Fintype.card_bool, Fintype.card_fin] using hcc
    have hsum_y : ∀ P : (Fin m → Bool) → Fin (4 * h) → Fin R → Bool,
        (semiJoint h hh).p (x, semiInputEquiv h (A, P)) =
          if P ∈ P_set then invC else 0 := by
      intro P
      unfold semiJoint mapProbDist
      dsimp only
      have huniq : ∀ Apj : SemiInput h × Fin R,
          ((semiInputEquiv h (semiStep h Apj.1 Apj.2), semiInputEquiv h Apj.1) =
            (x, semiInputEquiv h (A, P))) ↔
          (Apj = ((A, P), ⟨0, tribesCols_pos (4 * h)⟩) ∧ P ∈ P_set) := by
        intro ⟨⟨A', P'⟩, j₀⟩
        constructor
        · intro hp
          have hAp : (A', P') = (A, P) := (semiInputEquiv h).injective (congrArg Prod.snd hp)
          have hQ0 : (semiStep h (A', P') j₀).2 = Q₀ :=
            congrArg Prod.snd ((semiInputEquiv h).injective (congrArg Prod.fst hp))
          rw [hAp] at hQ0
          dsimp only [semiStep] at hQ0
          change (if hammingWeight a = h then Function.update P a
            (fun k' j => if j = j₀ then true else P a k' j) else P) = Q₀ at hQ0
          have hwt_a : hammingWeight a = h := ha_wt
          simp only [eq_true hwt_a, ite_true] at hQ0
          have hcond : ∀ b k' j, b ≠ a → P b k' j = Q₀ b k' j := fun b k' j hb => by
            have := congrFun (congrFun (congrFun hQ0 b) k') j
            simpa [Function.update_of_ne hb] using this
          have hj0 : j₀ = ⟨0, tribesCols_pos (4 * h)⟩ := by
            by_contra hne
            have h1 := congrFun (congrFun (congrFun hQ0 a) ⟨0, by omega⟩) j₀
            have hne0 : j₀.val ≠ 0 := fun h => hne (Fin.ext h)
            simp [Function.update_self, Q₀, hne0] at h1
          have hrest : ∀ k' j, j ≠ ⟨0, tribesCols_pos (4 * h)⟩ → P a k' j = false := fun k' j hj => by
            have h1 := congrFun (congrFun (congrFun hQ0 a) k') j
            have hne0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
            have hnj : j ≠ j₀ := fun h => hj (h.trans hj0)
            simpa [Function.update_self, hnj, Q₀, hne0] using h1
          refine ⟨by rw [hAp, hj0], Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond, hrest⟩⟩
        · rintro ⟨hApj, hPm⟩
          rw [hApj]
          have hcond := (Finset.mem_filter.mp hPm).2
          refine Prod.ext (congrArg (semiInputEquiv h) (Prod.ext rfl ?_)) rfl
          dsimp only [semiStep]
          change (if hammingWeight a = h then Function.update P a
            (fun k' j => if j = ⟨0, tribesCols_pos (4 * h)⟩ then true else P a k' j) else P) = Q₀
          have hwt_a : hammingWeight a = h := ha_wt
          simp only [eq_true hwt_a, ite_true]
          funext b k' j
          by_cases hb : b = a
          · subst hb
            simp only [Function.update_self, Q₀, true_and]
            by_cases hj : j = ⟨0, tribesCols_pos (4 * h)⟩
            · subst hj; simp
            · have hne0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
              simp [hj, hne0, hcond.2 k' j hj]
          · simp [Function.update_of_ne hb, hcond.1 b k' j hb]
      by_cases hPm : P ∈ P_set
      · simp only [hPm, ↓reduceIte]
        rw [Finset.sum_eq_single ((A, P), ⟨0, tribesCols_pos (4 * h)⟩)
          (fun Apj _ hne => by simp only [eq_false (mt (fun h' => ((huniq Apj).mp h').1) hne), ite_false])
          (fun h => absurd (Finset.mem_univ _) h)]
        have hp_c := (huniq ((A, P), ⟨0, tribesCols_pos (4 * h)⟩)).mpr ⟨rfl, hPm⟩
        simp only [eq_true hp_c, ite_true]
        change ((Fintype.card (SemiInput h × Fin (tribesCols (4 * h))) : ℝ))⁻¹ = _
        rw [Fintype.card_prod, Fintype.card_fin]; push_cast; rfl
      · simp only [hPm, ↓reduceIte]
        refine Finset.sum_eq_zero fun Apj _ => ?_
        have hfalse : ¬ (semiInputEquiv h (semiStep h Apj.1 Apj.2), semiInputEquiv h Apj.1) =
            (x, semiInputEquiv h (A, P)) := fun hc => hPm ((huniq Apj).mp hc).2
        simp only [eq_false hfalse, ite_false]
    have hzero_y : ∀ A' P, A' ≠ A → (semiJoint h hh).p (x, semiInputEquiv h (A', P)) = 0 := by
      intro A' P hne
      unfold semiJoint mapProbDist
      dsimp only
      refine Finset.sum_eq_zero fun Apj _ => ?_
      by_cases hc : (semiInputEquiv h (semiStep h Apj.1 Apj.2), semiInputEquiv h Apj.1) =
          (x, semiInputEquiv h (A', P))
      · exfalso
        have h1 : Apj.1 = (A', P) := (semiInputEquiv h).injective (congrArg Prod.snd hc)
        have hA : Apj.1.1 = A' := congrArg Prod.fst h1
        have hQ : Apj.1.1 = A := congrArg Prod.fst ((semiInputEquiv h).injective (congrArg Prod.fst hc))
        exact hne (hA.symm.trans hQ)
      · simp [hc]
    have hsnd_eq : (sndMargin (swapJoint (semiJoint h hh))).p x = 2 ^ (4 * h) * invC := by
      rw [sndMargin_swapJoint, fstMargin_p]
      rw [Fintype.sum_equiv (semiInputEquiv h).symm _
        (fun AP => (semiJoint h hh).p (x, semiInputEquiv h AP))
        (fun y => by simp [(semiInputEquiv h).apply_symm_apply y])]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single A (fun A' _ hne => Finset.sum_eq_zero fun P _ => hzero_y A' P hne)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp_rw [hsum_y, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hf : (Finset.univ.filter fun P => P ∈ P_set) = P_set := by ext P; simp
      rw [hf, hcard_P]
      push_cast; rfl
    have hnum_eq : (∑ y : Fin (semiSize h) → Bool,
        if y coord ≠ x coord then (swapJoint (semiJoint h hh)).p (y, x) else 0) =
        2 ^ (4 * h - 1) * invC := by
      rw [Fintype.sum_equiv (semiInputEquiv h).symm _
        (fun AP => if semiInputEquiv h AP coord ≠ x coord
          then (semiJoint h hh).p (x, semiInputEquiv h AP) else 0)
        (fun y => by simp [swapJoint_p, (semiInputEquiv h).apply_symm_apply y])]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single A
        (fun A' _ hne => Finset.sum_eq_zero fun P _ => by split_ifs <;> simp [hzero_y A' P hne])
        (fun h => absurd (Finset.mem_univ _) h)]
      have hterm : ∀ P, (if semiInputEquiv h (A, P) coord ≠ x coord
            then (semiJoint h hh).p (x, semiInputEquiv h (A, P)) else 0) =
          if P ∈ P_set0 then invC else 0 := fun P => by
        have hpc : semiInputEquiv h (A, P) coord = P a ⟨0, by omega⟩ ⟨0, tribesCols_pos (4 * h)⟩ := by
          dsimp only [coord]; rw [semiInputEquiv_semiColIdx]
        rw [hpc, hcoord_x, hsum_y]
        by_cases hP : P ∈ P_set
        · by_cases h0 : P a ⟨0, by omega⟩ ⟨0, tribesCols_pos (4 * h)⟩ = false
          · have hmem : P ∈ P_set0 := Finset.mem_filter.mpr ⟨hP, h0⟩
            simp [hP, h0, hmem]
          · have hnot : P ∉ P_set0 := fun hm => h0 (Finset.mem_filter.mp hm).2
            have ht : P a ⟨0, by omega⟩ ⟨0, tribesCols_pos (4 * h)⟩ = true :=
              Bool.eq_true_of_not_eq_false h0
            simp [hP, ht, hnot]
        · have hnot : P ∉ P_set0 := fun hm => hP (Finset.mem_filter.mp hm).1
          simp [hP, hnot]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hf : (Finset.univ.filter fun P => P ∈ P_set0) = P_set0 := by ext P; simp
      rw [hf, hcard_P0]
      push_cast; rfl
    rw [hnum_eq, hsnd_eq]
    have hm1 : 4 * h = (4 * h - 1) + 1 := by omega
    have h2eq : (2 : ℝ) ^ (4 * h) = (2 : ℝ) ^ (4 * h - 1) * 2 := by conv_lhs => rw [hm1, pow_succ]
    rw [h2eq]
    have h2ne : (2 : ℝ) ^ (4 * h - 1) ≠ 0 := by positivity
    field_simp [hinvC_pos.ne', h2ne]
  linarith

private noncomputable def semiLiftTerm (h : ℕ) :
    Term (aggmSize (2 * h) (tribesCols (2 * h))) → Term (semiSize h) :=
  let m := 2 * h
  let r := tribesCols m
  List.filterMap fun l =>
    if _hlt : l.var.val < m * (m * r) then
      some ⟨⟨l.var.val, by
        rw [semiSize_eq]
        have : m * (m * r) = 2 * h * (2 * h * tribesCols (2 * h)) := rfl
        omega⟩, l.pos⟩
    else none

/-- Positive DNF `semiDNF h` for Lemma 18: replaces the single pointer literal in `aggmDNF h`
with an existential column witness `∃ j : Fin (tribesCols (4 * h)), col_j(P a) = 1^m'` of width
`≤ (h + 3) * (2 * h)`. -/
noncomputable def semiDNF (h : ℕ) : DNF (semiSize h) :=
  let m := 2 * h
  let r := tribesCols m
  let R := tribesCols (4 * h)
  let colChoiceTerms (H : List (Fin m)) : List (Term (semiSize h)) :=
    (colChoices m r H).map (semiLiftTerm h)
  let gtTerms := (sublistsOfLen (h + 1) (List.finRange m)).flatMap colChoiceTerms
  let eqTerms := ((allVecs m).filter (fun a => decide (hammingWeight a = h))).flatMap fun a =>
    let H := (List.finRange m).filter (fun i => a i)
    (colChoiceTerms H).flatMap fun t =>
      (List.finRange R).map fun j =>
        ((List.finRange (4 * h)).map fun k => ⟨semiColIdx h a k j, true⟩) ++ t
  gtTerms ++ eqTerms

/-- Evaluation function `semiF h` computed by `semiDNF h`. -/
noncomputable def semiF (h : ℕ) (z : Fin (semiSize h) → Bool) : Bool :=
  let AP := (semiInputEquiv h).symm z
  let a : Fin (2 * h) → Bool := fun i => tribesBool (2 * h) (tribesCols (2 * h)) (AP.1 i)
  if hammingWeight a < h then false
  else if hammingWeight a = h then tribesBool (4 * h) (tribesCols (4 * h)) (AP.2 a)
  else true

/-- **Lemma 18 Distinguishability & Width (`aggm25_lemma18_semicoupling_dnf`):**
For every `h ≥ 1`, `semiDNF h` computes `semiF h` using only positive literals of width at most
`(h + 3) * (2 * h)`, and distinguishes `semiJoint h hh` from uniform with advantage at least
`1 / (16 * √h)`. -/
theorem aggm25_lemma18_semicoupling_dnf {h : ℕ} (hh : 1 ≤ h) :
    (∀ z, (semiDNF h).eval z = semiF h z) ∧
    (semiDNF h).hasWidth ((h + 3) * (2 * h)) ∧
    (∀ T ∈ semiDNF h, ∀ l ∈ T, l.pos = true) ∧
    1 / (16 * Real.sqrt (h : ℝ)) ≤
      probEvent (semiJoint h hh) (fun xy => (semiDNF h).eval xy.1 = true) -
        probEvent (unifProbDist (Fin (semiSize h) → Bool)) (fun u => (semiDNF h).eval u = true) := by
  let m := 2 * h
  let r := tribesCols m
  let R := tribesCols (4 * h)
  let _ : Nonempty (Fin r) := ⟨⟨0, tribesCols_pos m⟩⟩
  let _ : Nonempty (Fin R) := ⟨⟨0, tribesCols_pos (4 * h)⟩⟩
  have hcol_ev : ∀ (H : List (Fin m)) (z : Fin (semiSize h) → Bool),
      let A := ((semiInputEquiv h).symm z).1
      (∀ t ∈ (colChoices m r H).map (semiLiftTerm h), t.length = H.length * m ∧ ∀ l ∈ t, l.pos = true) ∧
      ((∃ t ∈ (colChoices m r H).map (semiLiftTerm h), t.eval z = true) ↔
        ∀ i ∈ H, tribesBool m r (A i) = true) := by
    intro H z A
    let Ap_dummy : (Fin m → Bool) → Bool := fun _ => false
    let x := aggmInputEquiv m r (A, Ap_dummy)
    have hzx_mat : ∀ i k : Fin m, ∀ j : Fin r,
        z (semiMatIdx h i k j) = x (matCoordIdx m r i k j) := fun i k j => by
      have hz : (semiInputEquiv h) ((semiInputEquiv h).symm z) = z :=
        (semiInputEquiv h).apply_symm_apply z
      conv_lhs => rw [← hz]
      dsimp only [x]
      rw [semiInputEquiv_semiMatIdx, aggmInputEquiv_matCoordIdx]
    have hspec := colChoices_spec m r H x
    have hlift_term : ∀ t₀ ∈ colChoices m r H,
        let t := semiLiftTerm h t₀
        t.length = t₀.length ∧ (∀ l ∈ t, l.pos = true) ∧ t.eval z = t₀.eval x := by
      intro t₀ ht₀
      have hsub := (hspec.1 t₀ ht₀).2
      have hin_lt : ∀ l ∈ t₀, l.var.val < m * (m * r) := by
        intro l hl
        clear hsub hzx_mat hspec
        induction H generalizing t₀ with
        | nil => simp [colChoices] at ht₀; subst ht₀; cases hl
        | cons i rest ih =>
            simp only [colChoices, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at ht₀
            obtain ⟨j, t', ht', rfl⟩ := ht₀
            rcases List.mem_append.mp hl with hc | hr
            · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
              exact (finProdFinEquiv (i, finProdFinEquiv (k, j))).isLt
            · exact ih t' ht' hr
      have hrec : ∀ ts : Term (aggmSize m r),
          (∀ l ∈ ts, l.var.val < m * (m * r)) → (∀ l ∈ ts, l.pos = true) →
          (semiLiftTerm h ts).length = ts.length ∧
          (∀ l ∈ semiLiftTerm h ts, l.pos = true) ∧
          Term.eval z (semiLiftTerm h ts) = Term.eval x ts := by
        intro ts hts hps
        induction ts with
        | nil => simp [semiLiftTerm, Term.eval]
        | cons l ls ih =>
            have hl_lt := hts l List.mem_cons_self
            have hl_pos := hps l List.mem_cons_self
            have hlt_s : l.var.val < semiSize h := by
              rw [semiSize_eq]
              have : m * (m * r) = 2 * h * (2 * h * tribesCols (2 * h)) := rfl
              omega
            have ih' := ih (fun l' hl' => hts l' (List.mem_cons_of_mem _ hl'))
              (fun l' hl' => hps l' (List.mem_cons_of_mem _ hl'))
            have hcons : semiLiftTerm h (l :: ls) =
                ⟨⟨l.var.val, hlt_s⟩, l.pos⟩ :: semiLiftTerm h ls := by
              rw [semiLiftTerm, List.filterMap_cons]
              have hl_lt' : l.var.val < 2 * h * (2 * h * tribesCols (2 * h)) := hl_lt
              simp only [hl_lt', ↓reduceDIte]
            rw [hcons, List.length_cons, ih'.1]
            refine ⟨rfl, fun l' hl' => ?_, ?_⟩
            · rcases List.mem_cons.mp hl' with rfl | hl''
              · exact hl_pos
              · exact ih'.2.1 l' hl''
            · have hl_ev : (Lit.mk ⟨l.var.val, hlt_s⟩ l.pos).eval z = l.eval x := by
                let p1 := finProdFinEquiv.symm ⟨l.var.val, hl_lt⟩
                let p2 := finProdFinEquiv.symm p1.2
                have hv_eq : l.var = matCoordIdx m r p1.1 p2.1 p2.2 := by
                  ext; dsimp only [matCoordIdx]
                  have he1 : finProdFinEquiv p2 = p1.2 := finProdFinEquiv.apply_symm_apply p1.2
                  have he2 : finProdFinEquiv (p1.1, p1.2) = ⟨l.var.val, hl_lt⟩ := by
                    simpa only [Prod.mk.eta] using finProdFinEquiv.apply_symm_apply ⟨l.var.val, hl_lt⟩
                  have htot : finProdFinEquiv (p1.1, finProdFinEquiv p2) = ⟨l.var.val, hl_lt⟩ := by
                    rw [he1]; exact he2
                  exact (congrArg Fin.val htot).symm
                have hz_x : z ⟨l.var.val, hlt_s⟩ = x l.var := by
                  have hm_eq : (⟨l.var.val, hlt_s⟩ : Fin (semiSize h)) =
                      semiMatIdx h p1.1 p2.1 p2.2 := by
                    ext; dsimp only [semiMatIdx]; exact (congrArg Fin.val hv_eq).trans rfl
                  rw [hm_eq, hzx_mat, ← hv_eq]
                simp [Lit.eval, hz_x]
              have htail : (semiLiftTerm h ls).all (Lit.eval z) = ls.all (Lit.eval x) := ih'.2.2
              rw [Term.eval, Term.eval, List.all_cons, List.all_cons, hl_ev, htail]
      exact hrec t₀ (fun l hl => hin_lt l hl) hsub
    refine ⟨fun t ht => ?_, ?_⟩
    · simp only [List.mem_map] at ht
      obtain ⟨t₀, ht₀, rfl⟩ := ht
      have hr1 := hlift_term t₀ ht₀
      have hr2 := hspec.1 t₀ ht₀
      exact ⟨hr1.1.trans hr2.1, hr1.2.1⟩
    · constructor
      · rintro ⟨t, ht, htev⟩ i hi
        simp only [List.mem_map] at ht
        obtain ⟨t₀, ht₀, rfl⟩ := ht
        rw [(hlift_term t₀ ht₀).2.2] at htev
        have hcols := hspec.2.mp ⟨t₀, ht₀, htev⟩ i hi
        simp only [tribesBool, decide_eq_true_eq]
        obtain ⟨j, hj⟩ := hcols
        exact ⟨j, fun k => by dsimp only [x] at hj; have := hj k; rwa [aggmInputEquiv_matCoordIdx] at this⟩
      · intro hall
        have hall' : ∀ i ∈ H, ∃ j : Fin r, ∀ k : Fin m, x (matCoordIdx m r i k j) = true := by
          intro i hi
          have hti := hall i hi
          simp only [tribesBool, decide_eq_true_eq] at hti
          obtain ⟨j, hj⟩ := hti
          exact ⟨j, fun k => by dsimp only [x]; rw [aggmInputEquiv_matCoordIdx]; exact hj k⟩
        obtain ⟨t₀, ht₀, ht₀_ev⟩ := hspec.2.mpr hall'
        refine ⟨_, List.mem_map.mpr ⟨t₀, ht₀, rfl⟩, ?_⟩
        rw [(hlift_term t₀ ht₀).2.2]
        exact ht₀_ev
  have hwp : (semiDNF h).hasWidth ((h + 3) * (2 * h)) ∧
      ∀ T ∈ semiDNF h, ∀ l ∈ T, l.pos = true := by
    have h1 : ∀ T ∈ semiDNF h, T.length ≤ (h + 3) * (2 * h) ∧ ∀ l ∈ T, l.pos = true := by
      intro T hT
      unfold semiDNF at hT
      dsimp only at hT
      rcases List.mem_append.mp hT with hgt | heq
      · simp only [List.mem_flatMap] at hgt
        obtain ⟨H, hH, hTc⟩ := hgt
        have hHlen := (sublistsOfLen_spec (h + 1) (List.finRange m) H hH).1
        obtain ⟨hTlen, hTpos⟩ := (hcol_ev H (fun _ => false)).1 T hTc
        exact ⟨by rw [hTlen, hHlen]; dsimp only [m]; nlinarith, hTpos⟩
      · simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at heq
        obtain ⟨a, ⟨_, ha_wt⟩, t, ht, hj_mem⟩ := heq
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj_mem
        set H := (List.finRange m).filter (fun i => a i)
        have hHlen : H.length = h := by
          have hnd : H.Nodup := (List.nodup_finRange m).filter _
          have hto : H.toFinset = Finset.univ.filter fun i : Fin m => a i = true := by
            ext i; simp [H]
          rw [← List.toFinset_card_of_nodup hnd, hto]
          exact ha_wt
        obtain ⟨htlen, htpos⟩ := (hcol_ev H (fun _ => false)).1 t ht
        refine ⟨?_, ?_⟩
        · rw [List.length_append, List.length_map, List.length_finRange, htlen, hHlen]
          dsimp only [m]
          linarith
        · intro l hl
          rcases List.mem_append.mp hl with hl1 | hl2
          · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl1; rfl
          · exact htpos l hl2
    exact ⟨fun T hT => (h1 T hT).1, fun T hT => (h1 T hT).2⟩
  have heval_eq : ∀ z, (semiDNF h).eval z = semiF h z := by
    intro z
    set AP := (semiInputEquiv h).symm z
    let a : Fin m → Bool := fun i => tribesBool m r (AP.1 i)
    have hiff : (semiDNF h).eval z = true ↔ semiF h z = true := by
      constructor
      · intro hd
        unfold semiDNF DNF.eval at hd
        rw [List.any_eq_true] at hd
        obtain ⟨T, hT, hTev⟩ := hd
        rcases List.mem_append.mp hT with hgt | heq
        · simp only [List.mem_flatMap] at hgt
          obtain ⟨H, hH, hTc⟩ := hgt
          have hHlen := (sublistsOfLen_spec (h + 1) (List.finRange m) H hH).1
          have hHnd : H.Nodup := (sublistsOfLen_spec (h + 1) (List.finRange m) H hH).2.nodup
            (List.nodup_finRange m)
          have hcols := (hcol_ev H z).2.mp ⟨T, hTc, hTev⟩
          have hsub : H.toFinset ⊆ Finset.univ.filter fun i : Fin m => a i = true := by
            intro i hi
            rw [List.mem_toFinset] at hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcols i hi⟩
          have hwt : h + 1 ≤ hammingWeight a := by
            unfold hammingWeight
            calc
              h + 1 = H.length := hHlen.symm
              _ = H.toFinset.card := (List.toFinset_card_of_nodup hHnd).symm
              _ ≤ _ := Finset.card_le_card hsub
          unfold semiF
          change (if hammingWeight a < h then false else if hammingWeight a = h then _ else true) = true
          split_ifs <;> first | omega | rfl
        · simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at heq
          obtain ⟨a₀, ⟨_, ha₀_wt⟩, t, ht, hj_mem⟩ := heq
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hj_mem
          set H := (List.finRange m).filter (fun i => a₀ i)
          have hsep : Term.eval z (List.map (fun k : Fin (4 * h) => ⟨semiColIdx h a₀ k j, true⟩)
                (List.finRange (4 * h))) = true ∧ Term.eval z t = true := by
            simpa [Term.eval] using hTev
          have hcols := (hcol_ev H z).2.mp ⟨t, ht, hsep.2⟩
          have hsub : (Finset.univ.filter fun i : Fin m => a₀ i = true) ⊆
              Finset.univ.filter fun i : Fin m => a i = true := by
            intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hcols i (List.mem_filter.mpr ⟨List.mem_finRange i, (Finset.mem_filter.mp hi).2⟩)⟩
          have hwt_ge : h ≤ hammingWeight a := ha₀_wt ▸ Finset.card_le_card hsub
          unfold semiF
          change (if hammingWeight a < h then false else if hammingWeight a = h then
            tribesBool (4 * h) (tribesCols (4 * h)) (AP.2 a) else true) = true
          by_cases hwt_eq : hammingWeight a = h
          · have hset_eq : (Finset.univ.filter fun i : Fin m => a₀ i = true) =
                Finset.univ.filter fun i : Fin m => a i = true :=
              Finset.eq_of_subset_of_card_le hsub (by change hammingWeight a ≤ hammingWeight a₀; omega)
            have ha_eq : a = a₀ := by
              funext i
              have hm1 : i ∈ (Finset.univ.filter fun i => a i = true) ↔
                  i ∈ (Finset.univ.filter fun i => a₀ i = true) := by rw [hset_eq]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1
              cases ha1 : a i <;> cases ha2 : a₀ i <;> simp_all
            have hnlt : ¬ hammingWeight a < h := by omega
            have htribes : tribesBool (4 * h) (tribesCols (4 * h)) (AP.2 a₀) = true := by
              unfold tribesBool
              exact decide_eq_true ⟨j, fun k => by
                have h1 := List.all_eq_true.mp hsep.1 ⟨semiColIdx h a₀ k j, true⟩
                  (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
                have hz := (semiInputEquiv h).apply_symm_apply z
                simp only [Lit.eval] at h1
                rw [← hz, semiInputEquiv_semiColIdx] at h1
                exact h1⟩
            rw [ha_eq, htribes]; split_ifs <;> first | omega | rfl
          · have hgt : h < hammingWeight a := by omega
            have hnlt : ¬ hammingWeight a < h := by omega
            simp only [eq_false hnlt, eq_false hwt_eq, ite_false]
      · intro hf
        unfold semiF at hf
        change (if hammingWeight a < h then false else if hammingWeight a = h then
          tribesBool (4 * h) (tribesCols (4 * h)) (AP.2 a) else true) = true at hf
        unfold semiDNF DNF.eval
        rw [List.any_eq_true]
        by_cases hlt : hammingWeight a < h
        · simp [hlt] at hf
        · by_cases heq : hammingWeight a = h
          · simp only [hlt, ↓reduceIte] at hf
            simp only [heq, ↓reduceIte] at hf
            simp only [tribesBool, decide_eq_true_eq] at hf
            obtain ⟨j, hj⟩ := hf
            set H := (List.finRange m).filter (fun i => a i)
            have hcols : ∀ i ∈ H, tribesBool m r (AP.1 i) = true := fun i hi => by
              simpa [a, H] using (List.mem_filter.mp hi).2
            obtain ⟨t, ht, htev⟩ := (hcol_ev H z).2.mpr hcols
            refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,
              List.mem_filter.mpr ⟨mem_allVecs a, decide_eq_true heq⟩,
              List.mem_flatMap.mpr ⟨t, ht, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩⟩), ?_⟩
            unfold Term.eval at htev
            simp only [Term.eval, List.all_append, List.all_map, Function.comp_def, htev, Bool.and_true,
              List.all_eq_true]
            intro k _
            have hz := (semiInputEquiv h).apply_symm_apply z
            simp only [Lit.eval]
            rw [← hz, semiInputEquiv_semiColIdx]
            exact hj k
          · have hgt : h + 1 ≤ hammingWeight a := by omega
            let L_true := (List.finRange m).filter (fun i => a i = true)
            have hL_nd : L_true.Nodup := (List.nodup_finRange m).filter _
            have hL_len : h + 1 ≤ L_true.length := by
              have hto : L_true.toFinset = Finset.univ.filter fun i : Fin m => a i = true := by
                ext i; simp [L_true]
              rw [← List.toFinset_card_of_nodup hL_nd, hto]; exact hgt
            let H := L_true.take (h + 1)
            have hH_sub : H.Sublist (List.finRange m) :=
              (List.take_sublist _ _).trans List.filter_sublist
            have hH_len : H.length = h + 1 := by simp [H, List.length_take, Nat.min_eq_left hL_len]
            have hH_mem : H ∈ sublistsOfLen (h + 1) (List.finRange m) :=
              mem_sublistsOfLen_of_sublist hH_sub hH_len
            have hcols : ∀ i ∈ H, tribesBool m r (AP.1 i) = true := fun i hi => by
              have := List.mem_of_mem_take hi
              simpa [a, L_true] using (List.mem_filter.mp this).2
            obtain ⟨t, ht, htev⟩ := (hcol_ev H z).2.mpr hcols
            exact ⟨t, List.mem_append_left _ (List.mem_flatMap.mpr ⟨H, hH_mem, ht⟩), htev⟩
    cases hL : (semiDNF h).eval z <;> cases hR : semiF h z
    · rfl
    · exact absurd (hiff.mpr hR) (by simp [hL])
    · exact absurd (hiff.mp hL) (by simp [hR])
    · rfl
  have hadv : 1 / (16 * Real.sqrt (h : ℝ)) ≤
      probEvent (semiJoint h hh) (fun xy => (semiDNF h).eval xy.1 = true) -
        probEvent (unifProbDist (Fin (semiSize h) → Bool)) (fun u => (semiDNF h).eval u = true) := by
    have hD_eval : probEvent (semiJoint h hh) (fun xy => (semiDNF h).eval xy.1 = true) =
        probEvent (unifProbDist (SemiInput h)) (fun AP =>
          let a : Fin m → Bool := fun i => tribesBool m r (AP.1 i)
          (if hammingWeight a < h then false else true) = true) := by
      unfold semiJoint
      rw [probEvent_mapProbDist]
      have hcong : probEvent (unifProbDist (SemiInput h × Fin R)) (fun Apj =>
            (semiDNF h).eval (semiInputEquiv h (semiStep h Apj.1 Apj.2)) = true) =
          probEvent (unifProbDist (SemiInput h × Fin R)) (fun Apj =>
            let a : Fin m → Bool := fun i => tribesBool m r (Apj.1.1 i)
            (if hammingWeight a < h then false else true) = true) := by
        unfold probEvent
        refine Finset.sum_congr rfl fun ⟨⟨A, P⟩, j₀⟩ _ => ?_
        have hval : (semiDNF h).eval (semiInputEquiv h (semiStep h (A, P) j₀)) =
            if hammingWeight (fun i => tribesBool m r (A i)) < h then false else true := by
          rw [heval_eq]
          unfold semiF
          rw [(semiInputEquiv h).symm_apply_apply]
          dsimp only [semiStep, m, r]
          by_cases hlt : hammingWeight (fun i => tribesBool (2 * h) (tribesCols (2 * h)) (A i)) < h
          · simp only [eq_true hlt, ↓reduceIte]
          · by_cases heq : hammingWeight (fun i => tribesBool (2 * h) (tribesCols (2 * h)) (A i)) = h
            · have htb : tribesBool (4 * h) (tribesCols (4 * h)) (fun k' j =>
                  if j = j₀ then true
                  else P (fun i => tribesBool (2 * h) (tribesCols (2 * h)) (A i)) k' j) = true := by
                unfold tribesBool
                exact decide_eq_true ⟨j₀, fun k' => by simp⟩
              simp only [eq_false hlt, eq_true heq, ↓reduceIte, Function.update_self, htb]
            · simp only [eq_false hlt, eq_false heq, ↓reduceIte]
        dsimp only; simp only [hval]; split_ifs <;> rfl
      rw [hcong, unifProbDist_prod_eq_prodJoint, ← probEvent_fstMargin _ (fun AP : SemiInput h =>
          (if hammingWeight (fun i => tribesBool m r (AP.1 i)) < h then false else true) = true),
        fstMargin_prodJoint]
    have hU_eval : probEvent (unifProbDist (Fin (semiSize h) → Bool))
        (fun u => (semiDNF h).eval u = true) =
        probEvent (unifProbDist (SemiInput h)) (fun AP =>
          let a : Fin m → Bool := fun i => tribesBool m r (AP.1 i)
          if hammingWeight a < h then false
          else if hammingWeight a = h then tribesBool (4 * h) R (AP.2 a)
          else true) := by
      rw [← mapProbDist_equiv_unif (semiInputEquiv h), probEvent_mapProbDist]
      unfold probEvent
      refine Finset.sum_congr rfl fun AP _ => ?_
      have hval : (semiDNF h).eval (semiInputEquiv h AP) =
          if hammingWeight (fun i => tribesBool m r (AP.1 i)) < h then false
          else if hammingWeight (fun i => tribesBool m r (AP.1 i)) = h then
            tribesBool (4 * h) R (AP.2 fun i => tribesBool m r (AP.1 i))
          else true := by
        rw [heval_eq]
        unfold semiF
        rw [(semiInputEquiv h).symm_apply_apply]
      dsimp only; simp only [hval]; split_ifs <;> rfl
    rw [hD_eval, hU_eval, unifProbDist_prod_eq_prodJoint]
    unfold probEvent prodJoint
    dsimp only
    rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    dsimp only
    have hpt_A : ∀ A : Fin (2 * h) → Fin (2 * h) → Fin (tribesCols (2 * h)) → Bool,
        (∑ P : (Fin (2 * h) → Bool) → Fin (4 * h) → Fin (tribesCols (4 * h)) → Bool,
          ((if (if hammingWeight (fun i => tribesBool m r (A i)) < h then false else true) = true
            then (unifProbDist _).p A * (unifProbDist _).p P else 0) -
           (if (if hammingWeight (fun i => tribesBool m r (A i)) < h then false
                else if hammingWeight (fun i => tribesBool m r (A i)) = h then
                  tribesBool (4 * h) R (P (fun i => tribesBool m r (A i)))
                else true) = true
            then (unifProbDist _).p A * (unifProbDist _).p P else 0))) =
        (unifProbDist (Fin (2 * h) → Fin (2 * h) → Fin (tribesCols (2 * h)) → Bool)).p A *
          if hammingWeight (fun i => tribesBool m r (A i)) = h then
            probEvent (unifProbDist (Fin (4 * h) → Fin R → Bool))
              (fun M => tribesBool (4 * h) R M = false)
          else 0 := by
      intro A
      let a : Fin (2 * h) → Bool := fun i => tribesBool m r (A i)
      by_cases hwt : hammingWeight a = h
      · have hnlt : ¬ hammingWeight a < h := by omega
        have h1 : ((if hammingWeight (fun i => tribesBool m r (A i)) < h then false else true) = true) := by
          change (if hammingWeight a < h then false else true) = true
          simp only [eq_false hnlt, ite_false]
        have h2 : ∀ P : (Fin (2 * h) → Bool) → Fin (4 * h) → Fin R → Bool,
            (if hammingWeight (fun i => tribesBool m r (A i)) < h then false
              else if hammingWeight (fun i => tribesBool m r (A i)) = h then
                tribesBool (4 * h) R (P (fun i => tribesBool m r (A i))) else true) =
              tribesBool (4 * h) R (P a) := fun P => by
          change (if hammingWeight a < h then false
            else if hammingWeight a = h then tribesBool (4 * h) R (P a) else true) = _
          simp only [eq_false hnlt, eq_true hwt, ite_false, ite_true]
        simp only [h1, ite_true, h2]
        let eP : ((Fin (2 * h) → Bool) → Fin (4 * h) → Fin R → Bool) ≃
            (Fin (4 * h) → Fin R → Bool) ×
              ({ b : Fin (2 * h) → Bool // b ≠ a } → Fin (4 * h) → Fin R → Bool) :=
          { toFun := fun P => (P a, fun b => P b.1)
            invFun := fun qr b => if hb : b = a then qr.1 else qr.2 ⟨b, hb⟩
            left_inv := fun P => by funext b k j; dsimp only; split_ifs with hb <;> simp [hb]
            right_inv := fun ⟨q, r'⟩ => Prod.ext (by funext k j; simp)
              (by funext ⟨b, hb⟩ k j; simp [hb]) }
        have hP_sum : (∑ P : (Fin (2 * h) → Bool) → Fin (4 * h) → Fin R → Bool,
            if tribesBool (4 * h) R (P a) = true then (unifProbDist _).p P else 0) =
            probEvent (unifProbDist (Fin (4 * h) → Fin R → Bool))
              (fun M => tribesBool (4 * h) R M = true) := by
          change probEvent (unifProbDist ((Fin (2 * h) → Bool) → Fin (4 * h) → Fin R → Bool))
            (fun P => tribesBool (4 * h) R (P a) = true) = _
          rw [← mapProbDist_equiv_unif eP.symm, probEvent_mapProbDist, unifProbDist_prod_eq_prodJoint]
          have hcong : probEvent (prodJoint (unifProbDist (Fin (4 * h) → Fin R → Bool))
                (unifProbDist ({ b : Fin (2 * h) → Bool // b ≠ a } → Fin (4 * h) → Fin R → Bool)))
                (fun qr => tribesBool (4 * h) R (eP.symm qr a) = true) =
              probEvent (prodJoint (unifProbDist (Fin (4 * h) → Fin R → Bool))
                (unifProbDist ({ b : Fin (2 * h) → Bool // b ≠ a } → Fin (4 * h) → Fin R → Bool)))
                (fun qr => tribesBool (4 * h) R qr.1 = true) := by
            unfold probEvent; refine Finset.sum_congr rfl fun ⟨q, r'⟩ _ => by simp [eP]
          rw [hcong, ← probEvent_fstMargin _ (fun M => tribesBool (4 * h) R M = true),
            fstMargin_prodJoint]
        have hP_sub : ∀ P : (Fin (2 * h) → Bool) → Fin (4 * h) → Fin R → Bool,
            ((unifProbDist _).p A * (unifProbDist _).p P -
              (if tribesBool (4 * h) R (P a) = true then (unifProbDist _).p A * (unifProbDist _).p P else 0)) =
            (unifProbDist _).p A * (if tribesBool (4 * h) R (P a) = false then (unifProbDist _).p P else 0) :=
          fun P => by cases htb : tribesBool (4 * h) R (P a) <;> simp [htb]
        have hP_false : (∑ P : (Fin (2 * h) → Bool) → Fin (4 * h) → Fin R → Bool,
            if tribesBool (4 * h) R (P a) = false then (unifProbDist _).p P else 0) =
            probEvent (unifProbDist (Fin (4 * h) → Fin R → Bool))
              (fun M => tribesBool (4 * h) R M = false) := by
          have hnot := probEvent_not (unifProbDist (Fin (4 * h) → Fin R → Bool))
            (fun M => tribesBool (4 * h) R M = true)
          have hnotP := probEvent_not (unifProbDist ((Fin (2 * h) → Bool) → Fin (4 * h) → Fin R → Bool))
            (fun P => tribesBool (4 * h) R (P a) = true)
          have hl : probEvent (unifProbDist ((Fin (2 * h) → Bool) → Fin (4 * h) → Fin R → Bool))
                (fun P => ¬ tribesBool (4 * h) R (P a) = true) =
              ∑ P : (Fin (2 * h) → Bool) → Fin (4 * h) → Fin R → Bool,
                if tribesBool (4 * h) R (P a) = false then (unifProbDist _).p P else 0 := by
            unfold probEvent
            refine Finset.sum_congr rfl fun P _ => by cases htb : tribesBool (4 * h) R (P a) <;> simp [htb]
          have hr : probEvent (unifProbDist (Fin (4 * h) → Fin R → Bool))
                (fun M => ¬ tribesBool (4 * h) R M = true) =
              probEvent (unifProbDist (Fin (4 * h) → Fin R → Bool))
                (fun M => tribesBool (4 * h) R M = false) := by
            unfold probEvent
            refine Finset.sum_congr rfl fun M _ => by cases htb : tribesBool (4 * h) R M <;> simp [htb]
          rw [← hl, ← hr, hnot, hnotP]; exact congrArg (1 - ·) hP_sum
        calc _ = ∑ P : (Fin (2 * h) → Bool) → Fin (4 * h) → Fin R → Bool, (unifProbDist _).p A *
              (if tribesBool (4 * h) R (P a) = false then (unifProbDist _).p P else 0) :=
            Finset.sum_congr rfl fun P _ => hP_sub P
          _ = (unifProbDist _).p A * ∑ P : (Fin (2 * h) → Bool) → Fin (4 * h) → Fin R → Bool,
              (if tribesBool (4 * h) R (P a) = false then (unifProbDist _).p P else 0) :=
            (Finset.mul_sum _ _ _).symm
          _ = _ := by
            rw [hP_false]
            change _ = (unifProbDist _).p A * if hammingWeight a = h then _ else 0
            simp only [eq_true hwt, ↓reduceIte]
      · have h1 : (if hammingWeight (fun i => tribesBool m r (A i)) = h then
            probEvent (unifProbDist (Fin (4 * h) → Fin R → Bool)) (fun M => tribesBool (4 * h) R M = false)
            else 0) = 0 := by
          change (if hammingWeight a = h then _ else 0) = 0
          simp only [eq_false hwt, ↓reduceIte]
        rw [h1, mul_zero]
        refine Finset.sum_eq_zero fun P _ => ?_
        change (if (if hammingWeight a < h then false else true) = true then _ else 0) -
          (if (if hammingWeight a < h then false
            else if hammingWeight a = h then tribesBool (4 * h) R (P a) else true) = true then _ else 0) = 0
        by_cases hlt : hammingWeight a < h
        · simp only [eq_true hlt, ↓reduceIte, sub_self]
        · simp only [eq_false hlt, eq_false hwt, ↓reduceIte, sub_self]
    refine le_trans ?_ (Finset.sum_le_sum fun A _ => (hpt_A A).symm.le)
    have hsplit_sum : (∑ A : Fin m → Fin m → Fin r → Bool,
        (unifProbDist (Fin m → Fin m → Fin r → Bool)).p A *
          if hammingWeight (fun i => tribesBool m r (A i)) = h then
            probEvent (unifProbDist (Fin (4 * h) → Fin R → Bool)) (fun M => tribesBool (4 * h) R M = false)
          else 0) =
        probEvent (unifProbDist (Fin (4 * h) → Fin R → Bool)) (fun M => tribesBool (4 * h) R M = false) *
          probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
            (fun A => hammingWeight (fun i => tribesBool m r (A i)) = h) := by
      unfold probEvent
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases hc : hammingWeight (fun i => tribesBool m r (A i)) = h
      · simp only [eq_true hc, ↓reduceIte, mul_comm]
      · simp only [eq_false hc, ↓reduceIte, mul_zero, zero_mul]
    rw [hsplit_sum]
    have hm1 : 1 ≤ m := by omega
    have hm2 : 1 ≤ 4 * h := by omega
    have htb_f : (1 / 4 : ℝ) ≤ probEvent (unifProbDist (Fin (4 * h) → Fin R → Bool))
        (fun M => tribesBool (4 * h) R M = false) := by
      obtain ⟨_, ht_hi, _⟩ := tribesBool_prob_bounds hm2
      have hnot := probEvent_not (unifProbDist (Fin (4 * h) → Fin R → Bool))
        (fun M => tribesBool (4 * h) R M = true)
      have heq : probEvent (unifProbDist (Fin (4 * h) → Fin R → Bool))
            (fun M => ¬ tribesBool (4 * h) R M = true) =
          probEvent (unifProbDist (Fin (4 * h) → Fin R → Bool))
            (fun M => tribesBool (4 * h) R M = false) := by
        unfold probEvent; refine Finset.sum_congr rfl fun M _ => by cases tribesBool (4 * h) R M <;> simp
      have hpow : (1 / 2 : ℝ) ^ (4 * h + 1) ≤ (1 / 4 : ℝ) := by
        calc
          (1 / 2 : ℝ) ^ (4 * h + 1) ≤ (1 / 2 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ ≤ 1 / 4 := by norm_num
      linarith [heq ▸ hnot]
    have hwt_lb : 1 / (4 * Real.sqrt (h : ℝ)) ≤
        probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
          (fun A => hammingWeight (fun i => tribesBool m r (A i)) = h) := by
      have h7 := aggm25_lemma7 hh
      rw [aggm25_advantage_eq_half_prob_halfWeight] at h7
      dsimp only [m, r]
      have hmul : 1 / (4 * Real.sqrt (h : ℝ)) = 2 * (1 / (8 * Real.sqrt (h : ℝ))) := by ring
      linarith [hmul]
    have hsqrt_pos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hh)
    have htb_nn : (0 : ℝ) ≤ probEvent (unifProbDist (Fin (4 * h) → Fin R → Bool))
        (fun M => tribesBool (4 * h) R M = false) := le_trans (by norm_num) htb_f
    have hwt_nn : (0 : ℝ) ≤ 1 / (4 * Real.sqrt (h : ℝ)) := by positivity
    calc
      1 / (16 * Real.sqrt (h : ℝ)) = (1 / 4 : ℝ) * (1 / (4 * Real.sqrt (h : ℝ))) := by ring
      _ ≤ probEvent (unifProbDist (Fin (4 * h) → Fin R → Bool))
              (fun M => tribesBool (4 * h) R M = false) *
            probEvent (unifProbDist (Fin m → Fin m → Fin r → Bool))
              (fun A => hammingWeight (fun i => tribesBool m r (A i)) = h) :=
          mul_le_mul htb_f hwt_lb hwt_nn htb_nn
  exact ⟨heval_eq, hwp.1, hwp.2, hadv⟩

/-- Parametric size upper envelope for `Theorem 19` (`2048 * h * semiSize h`). -/
def blockSemiBound (h : ℕ) : ℕ :=
  2048 * h * (2 * h * (2 * h * 2 ^ (2 * h)) + 4 * h * 2 ^ (2 * h) * 2 ^ (4 * h))

private theorem semiSize_bounds {h : ℕ} (hh : 1 ≤ h) :
    2 ^ (6 * h) ≤ semiSize h ∧ (2048 * h) * semiSize h ≤ blockSemiBound h := by
  have hrm : tribesCols (2 * h) ≤ 2 ^ (2 * h) := tribesCols_le_two_pow (2 * h)
  have hr2m : tribesCols (4 * h) ≤ 2 ^ (4 * h) := tribesCols_le_two_pow (4 * h)
  have h2m_lb : 2 ^ (4 * h - 1) ≤ tribesCols (4 * h) := two_pow_pred_le_tribesCols (by omega)
  have hs_lb : 2 ^ (6 * h) ≤ semiSize h := by
    rw [semiSize_eq]
    have h4h : 2 ≤ 4 * h := by omega
    have h1 : 2 ^ (6 * h) = 2 ^ (2 * h) * (2 * 2 ^ (4 * h - 1)) := by
      rw [← pow_succ' 2 (4 * h - 1), show 4 * h - 1 + 1 = 4 * h by omega, ← pow_add]
      congr 1; omega
    calc
      2 ^ (6 * h) ≤ 2 ^ (2 * h) * ((4 * h) * tribesCols (4 * h)) := by
          rw [h1]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h4h h2m_lb)
      _ ≤ _ := Nat.le_add_left _ _
  have hs_ub : semiSize h ≤ 2 * h * (2 * h * 2 ^ (2 * h)) + 4 * h * 2 ^ (2 * h) * 2 ^ (4 * h) := by
    rw [semiSize_eq]
    have h1 : 2 * h * (2 * h * tribesCols (2 * h)) ≤ 2 * h * (2 * h * 2 ^ (2 * h)) := by gcongr
    have h2 : 2 ^ (2 * h) * (4 * h * tribesCols (4 * h)) ≤ 4 * h * 2 ^ (2 * h) * 2 ^ (4 * h) := by
      calc
        2 ^ (2 * h) * (4 * h * tribesCols (4 * h))
            = 4 * h * 2 ^ (2 * h) * tribesCols (4 * h) := by ring
        _ ≤ 4 * h * 2 ^ (2 * h) * 2 ^ (4 * h) := Nat.mul_le_mul_left _ hr2m
    omega
  exact ⟨hs_lb, Nat.mul_le_mul_left _ hs_ub⟩

private noncomputable def padPrefixJoint {n₀ N : ℕ} (hle : n₀ ≤ N)
    (μ : JointDist (Fin n₀ → Bool) (Fin n₀ → Bool)) :
    JointDist (Fin N → Bool) (Fin N → Bool) :=
  mapProbDist (Prod.map (padMapEquiv hle) (padMapEquiv hle)) (padUniformCoupling n₀ (N - n₀) μ)

private theorem padPrefixJoint_spec {n₀ N : ℕ} (hle : n₀ ≤ N)
    {μ : JointDist (Fin n₀ → Bool) (Fin n₀ → Bool)} {ε : ℝ}
    (hε : 0 ≤ ε) (hμ : IsSemiCoupling μ ε) :
    fstMargin (padPrefixJoint hle μ) = padPrefixDist hle (fstMargin μ) ∧
      sndMargin (padPrefixJoint hle μ) = padPrefixDist hle (sndMargin μ) ∧
      IsSemiCoupling (padPrefixJoint hle μ) ε := by
  have hpad := @padUniformCoupling_spec n₀ (N - n₀) μ ε hε hμ
  have hfst : fstMargin (padPrefixJoint hle μ) = padPrefixDist hle (fstMargin μ) := by
    change mapProbDist Prod.fst (mapProbDist (Prod.map (padMapEquiv hle) (padMapEquiv hle))
      (padUniformCoupling n₀ (N - n₀) μ)) = mapProbDist (padMapEquiv hle) (padUniformDist n₀ (N - n₀) (fstMargin μ))
    have hcomp : Prod.fst ∘ Prod.map (padMapEquiv hle) (padMapEquiv hle) =
        padMapEquiv hle ∘ Prod.fst := rfl
    rw [mapProbDist_comp, hcomp, ← mapProbDist_comp]
    change mapProbDist (padMapEquiv hle) (fstMargin (padUniformCoupling n₀ (N - n₀) μ)) = _
    rw [hpad.1]
  have hsnd : sndMargin (padPrefixJoint hle μ) = padPrefixDist hle (sndMargin μ) := by
    change mapProbDist Prod.snd (mapProbDist (Prod.map (padMapEquiv hle) (padMapEquiv hle))
      (padUniformCoupling n₀ (N - n₀) μ)) = mapProbDist (padMapEquiv hle) (padUniformDist n₀ (N - n₀) (sndMargin μ))
    have hcomp : Prod.snd ∘ Prod.map (padMapEquiv hle) (padMapEquiv hle) =
        padMapEquiv hle ∘ Prod.snd := rfl
    rw [mapProbDist_comp, hcomp, ← mapProbDist_comp]
    change mapProbDist (padMapEquiv hle) (sndMargin (padUniformCoupling n₀ (N - n₀) μ)) = _
    rw [hpad.2.1]
  have hsemi : IsSemiCoupling (padPrefixJoint hle μ) ε := by
    rw [isSemiCoupling_iff_mul _ hε]
    have hmul := (isSemiCoupling_iff_mul _ hε).mp hpad.2.2
    let idxEq : Fin (n₀ + (N - n₀)) ≃ Fin N := finCongr (Nat.add_sub_of_le hle)
    let e := padMapEquiv hle
    intro y k
    have hp_eq : ∀ x : Fin N → Bool,
        (padPrefixJoint hle μ).p (x, y) =
          (padUniformCoupling n₀ (N - n₀) μ).p (e.symm x, e.symm y) := by
      intro x
      unfold padPrefixJoint mapProbDist
      dsimp only
      have huniq : ∀ p : (Fin (n₀ + (N - n₀)) → Bool) × (Fin (n₀ + (N - n₀)) → Bool),
          Prod.map (padMapEquiv hle) (padMapEquiv hle) p = (x, y) ↔ p = (e.symm x, e.symm y) := by
        intro p
        constructor
        · intro hp
          exact Prod.ext (e.eq_symm_apply.mpr (congrArg Prod.fst hp))
            (e.eq_symm_apply.mpr (congrArg Prod.snd hp))
        · intro hp; subst hp; ext <;> simp [e]
      rw [Finset.sum_eq_single (e.symm x, e.symm y)
        (fun p _ hne => by simp only [eq_false (mt (huniq p).mp hne), ite_false])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [eq_true ((huniq (e.symm x, e.symm y)).mpr rfl), ite_true]
    have hsnd_eq : (sndMargin (padPrefixJoint hle μ)).p y =
        (sndMargin (padUniformCoupling n₀ (N - n₀) μ)).p (e.symm y) := by
      rw [sndMargin_p, sndMargin_p]
      refine Fintype.sum_equiv e.symm _ _ fun x => hp_eq x
    rw [hsnd_eq]
    have hcoord : ∀ x : Fin N → Bool,
        (x k ≠ y k) ↔ ((e.symm x) (idxEq.symm k) ≠ (e.symm y) (idxEq.symm k)) := by
      intro x
      have hx : e.symm x (idxEq.symm k) = x k := congrFun (e.apply_symm_apply x) k
      have hy : e.symm y (idxEq.symm k) = y k := congrFun (e.apply_symm_apply y) k
      rw [hx, hy]
    rw [Fintype.sum_equiv e.symm
      (fun x => if x k ≠ y k then (padPrefixJoint hle μ).p (x, y) else 0)
      (fun x' => if x' (idxEq.symm k) ≠ (e.symm y) (idxEq.symm k)
        then (padUniformCoupling n₀ (N - n₀) μ).p (x', e.symm y) else 0)
      (fun x => by
        rw [hp_eq x]
        by_cases hc : x k ≠ y k
        · simp [hc, (hcoord x).mp hc]
        · simp [hc, mt (hcoord x).mpr hc])]
    exact hmul (e.symm y) (idxEq.symm k)
  exact ⟨hfst, hsnd, hsemi⟩

private theorem isMultEpsKIndep_triv {n : ℕ} (D : ProbDist (Fin n → Bool)) :
    IsMultEpsKIndep D 0 0 := fun I hI α => by
  have hI0 : I = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hI)
  subst hI0
  have heq : probEvent D (fun x => ∀ u ∈ (∅ : Finset (Fin n)), x u = α u) = 1 := by
    unfold probEvent; simp [D.sum_one]
  simp only [Finset.card_empty, pow_zero, sub_zero, add_zero, mul_one, heq]
  exact ⟨le_rfl, le_rfl⟩

private theorem blockSemiBound_20_le : blockSemiBound 20 ≤ 2 ^ 200 := by
  have h1 : 2048 * 20 * (2 * 20 * (2 * 20) + 4 * 20) ≤ 2 ^ 28 := by decide
  have hp1 : 2 ^ (2 * 20) ≤ 2 ^ (6 * 20) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2 : 2 ^ (2 * 20) * 2 ^ (4 * 20) = 2 ^ (6 * 20) := by rw [← pow_add]
  have hs : 2 * 20 * (2 * 20 * 2 ^ (2 * 20)) + 4 * 20 * 2 ^ (2 * 20) * 2 ^ (4 * 20) ≤
      (2 * 20 * (2 * 20) + 4 * 20) * 2 ^ (6 * 20) := by rw [mul_assoc (4 * 20), hp2]; nlinarith
  have h200 : 2 ^ 28 * 2 ^ (6 * 20) ≤ 2 ^ 200 := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc blockSemiBound 20
      = 2048 * 20 * (2 * 20 * (2 * 20 * 2 ^ (2 * 20)) + 4 * 20 * 2 ^ (2 * 20) * 2 ^ (4 * 20)) := rfl
    _ ≤ 2048 * 20 * ((2 * 20 * (2 * 20) + 4 * 20) * 2 ^ (6 * 20)) := Nat.mul_le_mul_left _ hs
    _ = (2048 * 20 * (2 * 20 * (2 * 20) + 4 * 20)) * 2 ^ (6 * 20) := by ring
    _ ≤ 2 ^ 28 * 2 ^ (6 * 20) := Nat.mul_le_mul_right _ h1
    _ ≤ 2 ^ 200 := h200

private theorem thm19_poly_bounds {h : ℕ} (hh : 20 ≤ h) :
    blockSemiBound (h + 1) ≤ 2 ^ (8 * h - 2) := by
  have h2 : 2 ^ 22 * (h + 1) ^ 3 ≤ 2 ^ (2 * h) := by
    induction h, hh using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
        have hpow := Nat.pow_le_pow_left (show 20 * (u + 2) ≤ 21 * (u + 1) by omega) 3
        rw [mul_pow, mul_pow] at hpow
        have hcube : (u + 2) ^ 3 ≤ 4 * (u + 1) ^ 3 := Nat.le_of_mul_le_mul_left
          (hpow.trans (by nlinarith [show 21 ^ 3 ≤ 4 * 20 ^ 3 by decide])) (by positivity)
        rw [show 2 * (u + 1) = 2 * u + 2 by ring, pow_add]
        calc 2 ^ 22 * (u + 1 + 1) ^ 3 = 2 ^ 22 * (u + 2) ^ 3 := by ring_nf
          _ ≤ 4 * (2 ^ 22 * (u + 1) ^ 3) := by nlinarith
          _ ≤ 2 ^ (2 * u) * 2 ^ 2 := by nlinarith
  have h1 : blockSemiBound (h + 1) ≤ 2 ^ 20 * (h + 1) ^ 3 * 2 ^ (6 * h) := by
    unfold blockSemiBound
    have hp1 : 2 ^ (2 * (h + 1)) ≤ 2 ^ (6 * (h + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp2 : 2 ^ (2 * (h + 1)) * 2 ^ (4 * (h + 1)) = 2 ^ (6 * (h + 1)) := by
      rw [← pow_add]; congr 1; omega
    have hsq : h + 1 ≤ (h + 1) ^ 2 := Nat.le_self_pow (by omega) (h + 1)
    have h4h : 4 * (h + 1) * 2 ^ (2 * (h + 1)) * 2 ^ (4 * (h + 1)) ≤
        4 * (h + 1) ^ 2 * 2 ^ (6 * (h + 1)) := by
      rw [mul_assoc (4 * (h + 1)), hp2]; gcongr
    have h6s : 2 ^ (6 * (h + 1)) = 64 * 2 ^ (6 * h) := by
      rw [show 6 * (h + 1) = 6 * h + 6 by ring, pow_add]; ring
    have hsum : 2 * (h + 1) * (2 * (h + 1) * 2 ^ (2 * (h + 1))) +
        4 * (h + 1) * 2 ^ (2 * (h + 1)) * 2 ^ (4 * (h + 1)) ≤
        512 * (h + 1) ^ 2 * 2 ^ (6 * h) := by
      have h2h : 2 * (h + 1) * (2 * (h + 1) * 2 ^ (2 * (h + 1))) ≤
          4 * (h + 1) ^ 2 * 2 ^ (6 * (h + 1)) := by nlinarith
      calc _ ≤ 8 * (h + 1) ^ 2 * 2 ^ (6 * (h + 1)) := by linarith
        _ = 512 * (h + 1) ^ 2 * 2 ^ (6 * h) := by rw [h6s]; ring
    calc 2048 * (h + 1) * _ ≤ 2048 * (h + 1) * (512 * (h + 1) ^ 2 * 2 ^ (6 * h)) :=
          Nat.mul_le_mul_left _ hsum
      _ = 2 ^ 20 * (h + 1) ^ 3 * 2 ^ (6 * h) := by ring
  have h4 : 4 * blockSemiBound (h + 1) ≤ 4 * 2 ^ (8 * h - 2) := by
    have hpow : 4 * 2 ^ (8 * h - 2) = 2 ^ (2 * h) * 2 ^ (6 * h) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
    calc 4 * blockSemiBound (h + 1) ≤ (2 ^ 22 * (h + 1) ^ 3) * 2 ^ (6 * h) := by nlinarith
      _ ≤ 2 ^ (2 * h) * 2 ^ (6 * h) := Nat.mul_le_mul_right _ h2
      _ = 4 * 2 ^ (8 * h - 2) := hpow.symm
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

/-- **Universal `Theorem 19` (`aggm25_thm19_semicoupling_fails_dnf`):**
For every `N ≥ 2 ^ 200`, there explicitly exists a joint distribution `μ` on `{0, 1}^N × {0, 1}^N`
with uniform second marginal (`sndMargin μ = unifProbDist`) that is a `N^{-1/2}`-semi-coupling,
yet an explicit positive-literal DNF `F` of width at most `8192 * (Nat.log 2 N) ^ 3` distinguishes
`fstMargin μ` from uniform with advantage `≥ 3 / 4`. -/
theorem aggm25_thm19_semicoupling_fails_dnf :
    ∀ N : ℕ, 2 ^ 200 ≤ N →
      ∃ (μ : JointDist (Fin N → Bool) (Fin N → Bool)) (F : DNF N),
        sndMargin μ = unifProbDist (Fin N → Bool) ∧
        IsSemiCoupling μ ((N : ℝ) ^ (-(1 / 2 : ℝ))) ∧
        F.hasWidth (8192 * (Nat.log 2 N) ^ 3) ∧
        (∀ T ∈ F, ∀ l ∈ T, l.pos = true) ∧
        (3 / 4 : ℝ) ≤
          probEvent (fstMargin μ) (fun x => F.eval x = true) -
            probEvent (unifProbDist (Fin N → Bool)) (fun u => F.eval u = true) := by
  intro N hN
  have hex : ∃ h : ℕ, N < blockSemiBound (h + 1) := by
    refine ⟨N, ?_⟩
    have hpow : N < 2 ^ (2 * (N + 1)) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num) (show N ≤ 2 * (N + 1) by omega))
    unfold blockSemiBound
    have hc1 : 1 ≤ 2048 * (N + 1) := by omega
    have hc2 : 1 ≤ 2 * (N + 1) * (2 * (N + 1)) := by nlinarith
    have hterm : 2 ^ (2 * (N + 1)) ≤ 2 * (N + 1) * (2 * (N + 1) * 2 ^ (2 * (N + 1))) := by
      nlinarith
    have hsum : 2 ^ (2 * (N + 1)) ≤ 2 * (N + 1) * (2 * (N + 1) * 2 ^ (2 * (N + 1))) +
        4 * (N + 1) * 2 ^ (2 * (N + 1)) * 2 ^ (4 * (N + 1)) := hterm.trans (Nat.le_add_right _ _)
    exact hpow.trans_le ((Nat.le_mul_of_pos_left _ hc1).trans (Nat.mul_le_mul_left _ hsum))
  let h : ℕ := @Nat.find (fun h => N < blockSemiBound (h + 1)) (Classical.decPred _) hex
  have hN_lt : N < blockSemiBound (h + 1) :=
    @Nat.find_spec (fun h => N < blockSemiBound (h + 1)) (Classical.decPred _) hex
  have hh_ge : 20 ≤ h := by
    by_contra hlt; push Not at hlt
    have hmono : blockSemiBound (h + 1) ≤ blockSemiBound 20 := by
      unfold blockSemiBound
      have h1 : h + 1 ≤ 20 := by omega
      have h2p : 2 ^ (2 * (h + 1)) ≤ 2 ^ (2 * 20) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4p : 2 ^ (4 * (h + 1)) ≤ 2 ^ (4 * 20) := Nat.pow_le_pow_right (by norm_num) (by omega)
      refine Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (Nat.add_le_add ?_ ?_)
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2p)
      · exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2p) h4p
    have hbad := hN_lt.trans_le (hmono.trans blockSemiBound_20_le); omega
  have hh1 : 1 ≤ h := by omega
  have hmin := @Nat.find_min (fun h => N < blockSemiBound (h + 1)) (Classical.decPred _) hex (h - 1) (by omega)
  have hbound_le : blockSemiBound h ≤ N := by
    have : ¬ N < blockSemiBound (h - 1 + 1) := hmin
    rw [show h - 1 + 1 = h by omega] at this; omega
  let t := 2048 * h
  let n := semiSize h
  have ht1 : 1 ≤ t := by dsimp only [t]; omega
  obtain ⟨hs_lb, hblock_ub⟩ := semiSize_bounds hh1
  have hle : t * n ≤ N := hblock_ub.trans hbound_le
  have h6h_le : 6 * h ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by omega)
    (hs_lb.trans (le_trans (by simpa using Nat.mul_le_mul_right n ht1) hle))
  let _ : Nonempty (Fin (tribesCols (4 * h))) := ⟨⟨0, tribesCols_pos (4 * h)⟩⟩
  let μ₀ := prodJointBoolDist t n (semiJoint h hh1)
  let μ := padPrefixJoint hle μ₀
  have hR_pos : (0 : ℝ) < (tribesCols (4 * h) : ℝ) := by exact_mod_cast tribesCols_pos (4 * h)
  have hsemi_μ₀ : IsSemiCoupling μ₀ ((tribesCols (4 * h) : ℝ))⁻¹ :=
    semiCoupling_prodJointBoolDist (by positivity) (semiJoint_isSemiCoupling h hh1)
  obtain ⟨hμ_fst, hμ_snd, hμ_semi⟩ := padPrefixJoint_spec hle (by positivity) hsemi_μ₀
  have hsnd_μ₀ : sndMargin μ₀ = unifProbDist (Fin (t * n) → Bool) := by
    rw [(margins_prodJointBoolDist t n (semiJoint h hh1)).2, sndMargin_semiJoint h hh1]
    unfold prodBoolDist
    rw [← unifProbDist_fin_eq_prodSeq (Fin n → Bool) t, mapProbDist_equiv_unif (flattenFunEquiv t n)]
  have hsnd_μ : sndMargin μ = unifProbDist (Fin N → Bool) := by
    rw [hμ_snd, hsnd_μ₀]; unfold padPrefixDist padUniformDist
    rw [← unifProbDist_prod_eq_prodJoint, mapProbDist_equiv_unif (padBitsEquiv (t * n) (N - t * n)),
      mapProbDist_equiv_unif (padMapEquiv hle)]
  have hN_pos : 1 ≤ N := (Nat.one_le_pow 200 2 (by omega)).trans hN
  have heps_le : ((tribesCols (4 * h) : ℝ))⁻¹ ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h2m_lb : 2 ^ (4 * h - 1) ≤ tribesCols (4 * h) := two_pow_pred_le_tribesCols (by omega)
    have h8h : 2 ^ (8 * h - 2) = (2 ^ (4 * h - 1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
    have hN_sq : N ≤ (tribesCols (4 * h)) ^ 2 :=
      (hN_lt.le.trans (thm19_poly_bounds hh_ge)).trans (h8h ▸ Nat.pow_le_pow_left h2m_lb 2)
    have hsub := div_le_rpow_neg_of_pow_mul_le (num := 1) (den := (tribesCols (4 * h) : ℝ))
      (p := 2) (w := 1) (by omega) hN_pos (by norm_num) hR_pos (by
        rw [pow_one, div_pow, one_pow, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        exact_mod_cast hN_sq)
    simpa [one_div, neg_div] using hsub
  have hsemi_final : IsSemiCoupling μ ((N : ℝ) ^ (-(1 / 2 : ℝ))) := hμ_semi.mono heps_le
  obtain ⟨_, hsem_w, hsem_pos, hsem_adv⟩ := aggm25_lemma18_semicoupling_dnf hh1
  let D_blk := fstMargin (semiJoint h hh1)
  let α : ℝ := (probEvent D_blk (fun x => (semiDNF h).eval x = true) +
    probEvent (unifProbDist (Fin n → Bool)) (fun u => (semiDNF h).eval u = true)) / 2
  let F₀ := compDNF t n (threshBool t α) (semiDNF h)
  let F := liftPrefixDNF hle F₀
  obtain ⟨hF₀_ev, hF₀_w, hF₀_pos⟩ :=
    aggm25_lemma12_compDNF t n ((h + 3) * (2 * h)) (threshBool t α) (semiDNF h)
      (fun _ _ hle' h1 => threshBool_monotone t α hle' h1) hsem_w hsem_pos
  obtain ⟨hF_w, hF_pos, _⟩ := liftPrefixDNF_spec hle F₀ (t * ((h + 3) * (2 * h))) hF₀_w hF₀_pos
  have hw_le : t * ((h + 3) * (2 * h)) ≤ 8192 * (Nat.log 2 N) ^ 3 := by
    have hh3 : h + 3 ≤ 2 * h := by omega
    have hlog : h ≤ Nat.log 2 N := le_trans (by omega) h6h_le
    calc t * ((h + 3) * (2 * h)) = (2048 * h) * ((h + 3) * (2 * h)) := rfl
      _ ≤ (2048 * h) * ((2 * h) * (2 * h)) := by gcongr
      _ = 8192 * h ^ 3 := by ring
      _ ≤ 8192 * (Nat.log 2 N) ^ 3 := by gcongr
  have hF_w' : F.hasWidth (8192 * (Nat.log 2 N) ^ 3) := fun T hT => (hF_w T hT).trans hw_le
  obtain ⟨_, hD_prob, hU_prob⟩ := padPrefixDist_spec hle (isMultEpsKIndep_triv (fstMargin μ₀)) F₀
  have hamp : (3 / 4 : ℝ) ≤
      probEvent (fstMargin μ₀) (fun x => F₀.eval x = true) -
        probEvent (unifProbDist (Fin (t * n) → Bool)) (fun u => F₀.eval u = true) := by
    have hδ_pos : (0 : ℝ) < 1 / (16 * Real.sqrt (h : ℝ)) := by positivity
    have hadv : 1 / (16 * Real.sqrt (h : ℝ)) ≤
        probEvent D_blk (fun x => (semiDNF h).eval x = true) -
          probEvent (unifProbDist (Fin n → Bool)) (fun u => (semiDNF h).eval u = true) := by
      dsimp only [D_blk]; rw [probEvent_fstMargin]; exact hsem_adv
    have ht_ge : (8 : ℝ) ≤ (t : ℝ) * (1 / (16 * Real.sqrt (h : ℝ))) ^ 2 := by
      have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hh_pos.le]
      have heq : (t : ℝ) * (1 / (16 ^ 2 * (h : ℝ))) = 8 := by
        dsimp only [t]; push_cast; field_simp [hh_pos.ne']; ring
      linarith
    have hcheb := aggm25_lemma11_rational_chebyshev_amp D_blk (unifProbDist (Fin n → Bool))
      (fun x => (semiDNF h).eval x) hδ_pos hadv ht1 ht_ge
    dsimp only at hcheb
    have hmap_prod : ∀ P : ProbDist (Fin n → Bool),
        probEvent (prodBoolDist t n P) (fun x => F₀.eval x = true) =
          probEvent (BassilySmithShuffleSeparationCore.prodSeqProbDist (Fin n → Bool) t (fun _ => P))
            (fun xs => (t : ℝ) * α ≤ ∑ b : Fin t, boolInd ((semiDNF h).eval (xs b))) := fun P => by
      unfold prodBoolDist; rw [probEvent_mapProbDist]; unfold probEvent
      refine Finset.sum_congr rfl fun xs _ => ?_
      have hiff : F₀.eval (flattenFunEquiv t n xs) = true ↔
          (t : ℝ) * α ≤ ∑ b : Fin t, boolInd ((semiDNF h).eval (xs b)) := by
        rw [hF₀_ev xs]; unfold threshBool; rw [decide_eq_true_eq]
      by_cases hc : F₀.eval (flattenFunEquiv t n xs) = true
      · simp only [eq_true hc, eq_true (hiff.mp hc), ite_true]
      · simp only [eq_false hc, eq_false (mt hiff.mpr hc), ite_false]
    have hU_flat : prodBoolDist t n (unifProbDist (Fin n → Bool)) = unifProbDist (Fin (t * n) → Bool) := by
      unfold prodBoolDist; rw [← unifProbDist_fin_eq_prodSeq (Fin n → Bool) t, mapProbDist_equiv_unif]
    rw [(margins_prodJointBoolDist t n (semiJoint h hh1)).1, hmap_prod D_blk, ← hU_flat, hmap_prod]
    exact hcheb
  exact ⟨μ, F, hsnd_μ, hsemi_final, hF_w', hF_pos, by dsimp only [F]; rw [hμ_fst, hD_prob, hU_prob]; exact hamp⟩

end SemiCouplingFailureSection

end PNP.AGGM25LocalCouplingSeparations
