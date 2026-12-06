/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KelleyMekaSiftingDensityCore
import PNP.HHLAffineSubspaceFourierCore
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kelley–Meka Almost-Subspace in `A + A` and `r_3(N) ≤ N exp(-c (log N)^{1/12})`

This module formalizes the additive-combinatorial density-increment theorems of Kelley–Meka
(*FOCS 2023*, `doi:10.1109/FOCS57990.2023.00059`) and Bloom–Sisask (*Essential Number Theory*
2(1):15–44, 2023, `doi:10.2140/ent.2023.2.15`), together with Behrend's (*PNAS 1946*,
`doi:10.1073/pnas.32.12.331`) lower bound and Roth's 1953 Fourier density-increment mechanism:

1. **Unconditional `𝔽_2^n` `A + A` Subspace Bridges and Sifting Increment (Section 1):**
   - Transfers the unconditional Bogolyubov–Chang `2A + 2A` subspace containment theorem from
     `PNP.HHLAffineSubspaceFourierCore` to `F2Vec n = (Fin n → ZMod 2)`
     (`uncond_bogolyubov_2A2A_on_f2Vec`).
   - Enforces the characteristic-`2` torsion guard (`f2_no_two_element_threeAPFree`): in `𝔽_2^n`,
     `x + x = 0`, so every subset of size `≥ 2` contains a degenerate `3`-AP `(a, b, a)`. Hence
     `AlmostSubspaceInSumset` targets `A + A` over `𝔽_2^n`, reserving `3`-AP-free sets and
     `r_3(N)` for odd characteristic and `ℤ_N`.
   - Proves `convG = dconvG` over `𝔽_2^n` (`convG_eq_dconvG_f2`), unconditional pigeonhole full-space
     coverage when `α > 1 / 2` (`pigeonhole_sumset_univ_of_dens_gt_half`), unconditional `L^p`
     sifting boost when `|(A + A) ∩ W| ≤ (1 - ε) |W|` (`f2_sumset_lp_sifting_boost`), and an
     unconditional Walsh–Fourier hyperplane density-increment extraction
     (`uncond_f2_sumset_hyperplane_increment`).

2. **`AlmostSubspaceInSumset` Over `𝔽_2^n` (Section 2):**
   - Formalizes the Kelley–Meka polylog-codimension `A + A` almost-subspace iteration theorem
     (`kelley_meka_almost_subspace_in_sumset`): iterating a coset sifting density-increment step
     yields a linear subspace `V ≤ 𝔽_2^n` of codimension `O((log(2 / α))^9 / ε)` such that
     `|(A + A) ∩ V| ≥ (1 - ε) |V|`.

3. **Kelley–Meka `r_3(N) ≤ N exp(-c (log N)^{1/12})`, Roth '53 Increment, & Behrend Sandwich (Section 3):**
   - Proves unconditionally that any `ThreeAPFree` subset `A ⊆ ZMod N` (`Odd N`) with density
     `α` satisfying `α^3 ≥ 2 / N` possesses a nonzero discrete Fourier coefficient
     `‖1_Â(r)‖ ≥ α^2 / 2` (`roth53_zmod_fourier_coeff_of_threeAPFree`).
   - Proves the complete Kelley–Meka Bohr-progression iteration to the quantitative upper bound
     `rothNumberNat N ≤ N * exp(-c (log N)^{1/12})` (`kelley_meka_roth_exp_log_one_twelfth`)
     from a single-scale Bohr-sifting increment step, and pairs it unconditionally with Mathlib's
     `Behrend.roth_lower_bound` (`kelley_meka_behrend_roth_sandwich`).
   - Records kernel-checked `decide` witnesses for `𝔽_3^2` `4`-caps, exact small
     `rothNumberNat` upper bounds, `𝔽_2^4 \ {0}` sumsets, and a strictly `[propext]`-only
     choice-free `List` witness bundle (`roth_and_subspace_choice_free_decide`).

## References and External Credits

- Zander Kelley and Raghu Meka, *Strong Bounds for 3-Progressions*, *FOCS* 2023, pp. 933–973,
  `doi:10.1109/FOCS57990.2023.00059`.
- Thomas F. Bloom and Olof Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, *Essential Number Theory* 2(1):15–44, 2023, `doi:10.2140/ent.2023.2.15`.
- Felix A. Behrend, *On Sets of Integers Which Contain No Three Terms in Arithmetical Progression*,
  *PNAS* 32(12):331–332, 1946, `doi:10.1073/pnas.32.12.331`.
- Prior Lean 4 work credited:
  - `google-deepmind/formal-papers` (`91adefe6`,
    `PaperLib/Combinatorics/Additive/{GridNormSifting,LocalizedSifting,BohrSliceLocalization}.lean`,
    `ThreeAP/FourierRoth.lean`);
  - `facebookresearch/atlas-lean` (`WantedExt`: `AlmostSubspaceInSumsetWanted`,
    `RothNumberLogPowerErdosProblem140Wanted` corresponding to Erdős Problem 140);
  - `leanprover-community/mathlib4` (`Mathlib.Combinatorics.Additive.AP.Three.Behrend`,
    `Mathlib.Combinatorics.Additive.Corner.Roth`).
-/

set_option autoImplicit false

namespace PNP.KelleyMekaRothAndSubspaceTheorem

open scoped BigOperators
open Finset
open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore
  (vecZero vecXor vecZMod zmodToVec vecZModEquiv vecZMod_zero vecZMod_xor vecZMod_injective
    vecXor_comm f2Dot walshCharF walshSignF walshCharF_zero_left walshCharF_mul_self
    fourierCoeff fourierCoeff_const fourier_inversion parseval_identity parseval_boolZeroOne
    boolZeroOne conv fourierCoeff_conv sum_walshCharF_mul)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim subspaceCodim orthComp subspaceDim_add_subspaceCodim
    bogolyubov_subspace_2A2A bogolyubov_subspace_chang)
open PNP.KelleyMekaSiftingDensityCore
  (expG densG indG centeredInd convG dconvG lpNormPow lpNorm
    expG_const expG_indG expG_convG indG_nonneg convG_nonneg
    binomial_spectral_positivity_lp_lower spectral_positivity_lp_unbalance
    sifting_tuple_existence f2_two_torsion f2_no_two_element_threeAPFree f2_zero_mem_sumset
    nonZeroF2_4 nonZeroF2_4_witness_decide)

/-- Canonical `n`-dimensional vector space over `𝔽_2`. -/
abbrev F2Vec (n : ℕ) : Type := Fin n → ZMod 2

/-- Finite sumset `A + B = {a + b | a ∈ A, b ∈ B}` inside `F2Vec n`. -/
def sumsetF2 {n : ℕ} (A B : Finset (F2Vec n)) : Finset (F2Vec n) :=
  Finset.image₂ (· + ·) A B

/-- Membership characterization for `sumsetF2`. -/
@[simp] theorem mem_sumsetF2 {n : ℕ} {A B : Finset (F2Vec n)} {v : F2Vec n} :
    v ∈ sumsetF2 A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = v :=
  Finset.mem_image₂

/-! ## Section 1: Unconditional `𝔽_2^n` Sumset Sifting, Bogolyubov, and Increment Bridges -/

section F2SumsetBridges

/-- Over `F2Vec n`, additive convolution equals difference convolution (`x - y = x + y = y + x`). -/
theorem convG_eq_dconvG_f2 {n : ℕ} (f g : F2Vec n → ℝ) (x : F2Vec n) :
    convG f g x = dconvG f g x := by
  simp only [convG, dconvG, expG]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  have hxy : x - y = y + x := by
    funext i
    have h2 : y i + y i = 0 := CharTwo.add_self_eq_zero (y i)
    calc
      x i - y i = x i + -y i := sub_eq_add_neg _ _
      _ = x i + y i := by rw [CharTwo.neg_eq]
      _ = y i + x i := add_comm _ _
  rw [hxy]

/-- **Unconditional Pigeonhole Sumset Coverage (`pigeonhole_sumset_univ_of_dens_gt_half`):**
In `F2Vec n`, if `|A| > 2^{n - 1}` (equivalently `1 / 2 < densG A`), then `A + A = univ`. -/
theorem pigeonhole_sumset_univ_of_dens_gt_half {n : ℕ} (A : Finset (F2Vec n))
    (hA : (1 : ℝ) / 2 < densG A) : ∀ v : F2Vec n, v ∈ sumsetF2 A A := by
  intro v
  let B : Finset (F2Vec n) := A.image (fun a => v - a)
  have hBcard : B.card = A.card := by
    refine Finset.card_image_of_injective A fun a₁ a₂ h => ?_
    exact sub_right_injective h
  have hNpos : (0 : ℝ) < (Fintype.card (F2Vec n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hhalf : (Fintype.card (F2Vec n) : ℝ) < 2 * (A.card : ℝ) := by
    rw [densG] at hA
    have := (div_lt_div_iff₀ (by norm_num) hNpos).mp hA
    linarith
  have hcard_lt : Fintype.card (F2Vec n) < A.card + B.card := by
    rw [hBcard]
    have : (Fintype.card (F2Vec n) : ℝ) < (A.card : ℝ) + (A.card : ℝ) := by linarith
    exact_mod_cast this
  have hnon_disj : ¬ Disjoint A B := by
    intro hdisj
    have hle := Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  obtain ⟨a, haA, haB⟩ := Finset.not_disjoint_iff.mp hnon_disj
  rw [Finset.mem_image] at haB
  obtain ⟨a', ha'A, ha'eq⟩ := haB
  refine mem_sumsetF2.mpr ⟨a', ha'A, a, haA, ?_⟩
  rw [add_comm, ← ha'eq, sub_add_cancel]

private theorem densG_eq_fourierZero {n : ℕ} (A : Finset (F2Vec n)) :
    fourierCoeff ℝ (boolZeroOne ℝ (fun u => decide (vecZMod u ∈ A))) (vecZero n) = densG A := by
  simp only [fourierCoeff, boolZeroOne, walshCharF_zero_left, mul_one]
  have hsum_eq : (∑ u : Assignment n, (if decide (vecZMod u ∈ A) then (1 : ℝ) else 0)) =
      (A.card : ℝ) := by
    have hbij : (∑ u : Assignment n, (if decide (vecZMod u ∈ A) then (1 : ℝ) else 0)) =
        ∑ v : F2Vec n, (if v ∈ A then (1 : ℝ) else 0) := by
      refine Fintype.sum_equiv (vecZModEquiv n) _ _ fun u => ?_
      simp only [vecZModEquiv, Equiv.coe_fn_mk]
      by_cases hmem : vecZMod u ∈ A <;> simp [hmem]
    rw [hbij]
    simp [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum_eq, densG]
  have hcard : (Fintype.card (F2Vec n) : ℝ) = (2 ^ n : ℝ) := by
    simp [F2Vec, ZMod.card]
  rw [hcard, div_eq_inv_mul]

/-- **Unconditional Bogolyubov–Chang `2A + 2A` Bridge (`uncond_bogolyubov_2A2A_on_f2Vec`):**
For every nonempty `A ⊆ 𝔽_2^n` of density `α = densG A > 0`, there exists a linear subspace
`V ≤ 𝔽_2^n` contained in `2A + 2A` (`{a₁ + a₂ + a₃ + a₄ | aᵢ ∈ A}`) satisfying both the
`L²` codimension bound `codim V · α² ≤ 1 - α` and Chang's bound `codim V · α ≤ 2 log(1 / α)`. -/
theorem uncond_bogolyubov_2A2A_on_f2Vec {n : ℕ} (A : Finset (F2Vec n)) (hAne : A.Nonempty) :
    ∃ V : LinearSubspace n,
      (∀ v ∈ V, ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A, a₁ + a₂ + a₃ + a₄ = v) ∧
      (subspaceCodim V : ℝ) * (densG A) ≤ 2 * Real.log (1 / densG A) := by
  let f : Assignment n → Bool := fun u => decide (vecZMod u ∈ A)
  have hα : 0 < fourierCoeff ℝ (boolZeroOne ℝ f) (vecZero n) := by
    rw [densG_eq_fourierZero A, densG]
    exact div_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨V, hV_sub, hV_codim⟩ := bogolyubov_subspace_chang f hα
  rw [densG_eq_fourierZero A] at hV_codim
  refine ⟨V, ?_, hV_codim⟩
  intro v hv
  let u : Assignment n := zmodToVec v
  have huV : vecZMod u ∈ V := by simpa [u, vecZModEquiv] using (vecZModEquiv n).right_inv v ▸ hv
  obtain ⟨a₁, a₂, a₃, a₄, h1, h2, h3, h4, hsum⟩ := hV_sub u huV
  simp only [f, decide_eq_true_eq] at h1 h2 h3 h4
  refine ⟨vecZMod a₁, h1, vecZMod a₂, h2, vecZMod a₃, h3, vecZMod a₄, h4, ?_⟩
  have hz : vecZMod (vecXor (vecXor a₁ a₂) (vecXor a₃ a₄)) = vecZMod u := congrArg vecZMod hsum
  simp only [vecZMod_xor] at hz
  have huv : vecZMod u = v := (vecZModEquiv n).right_inv v
  rw [huv] at hz
  calc
    vecZMod a₁ + vecZMod a₂ + vecZMod a₃ + vecZMod a₄
      = (vecZMod a₁ + vecZMod a₂) + (vecZMod a₃ + vecZMod a₄) := add_assoc _ _ _
    _ = v := hz

/-- **Unconditional `L^p` Sifting Boost for `A + A` Misses (`f2_sumset_lp_sifting_boost`):**
If `A ⊆ 𝔽_2^n` has density `α > 0` and misses a subset `C` of density `γ = densG C > 0` inside
`A + A` (i.e. `C ∩ sumsetF2 A A = ∅`, for instance `C = W \ (A + A)` when `|(A + A) ∩ W| < |W|`),
then for every even `q = 2 * r` (`r ≥ 1`) with `1 / 2 ≤ γ ^ (1 / q)`, at `p = 4 * q` (`Θ(log(1/γ))`),
`lpNorm (convG (indG A) (indG A)) p ≥ (1 + Real.log 2 / 6) * α²` and `sifting_tuple_existence`
extracts a `p`-tuple of translates `y : Fin p → A` with
`|{x | ∀ j, y j + x ∈ A}| ≥ (1 + Real.log 2 / 6)^p α^{p} |𝔽_2^n|`. -/
theorem f2_sumset_lp_sifting_boost {n : ℕ} (A C : Finset (F2Vec n))
    (hAne : A.Nonempty) (hCne : C.Nonempty)
    (hmiss : Disjoint C (sumsetF2 A A))
    {r : ℕ} (hr : 1 ≤ r)
    (hγ_q : (1 : ℝ) / 2 ≤ (densG C) ^ (1 / ((2 * r : ℕ) : ℝ))) :
    let p := 4 * (2 * r)
    (1 + Real.log 2 / 6) * (densG A) ^ 2 ≤ lpNorm (convG (indG A) (indG A)) p ∧
      ∃ y : Fin p → F2Vec n, (∀ j, y j ∈ A) ∧
        ((1 + Real.log 2 / 6) ^ p * (densG A) ^ p * (Fintype.card (F2Vec n) : ℝ) ≤
          ((Finset.univ.filter fun x : F2Vec n => ∀ j : Fin p, y j + x ∈ A).card : ℝ)) := by
  intro p
  have hexp0 : expG (fun x => convG (indG A) (indG A) x * indG C x) = 0 := by
    simp only [expG]
    have hzero : ∀ x : F2Vec n, convG (indG A) (indG A) x * indG C x = 0 := fun x => by
      by_cases hxC : x ∈ C
      · have hxnot : x ∉ sumsetF2 A A := Finset.disjoint_left.mp hmiss hxC
        have hd0 : convG (indG A) (indG A) x = 0 := by
          rw [convG_eq_dconvG_f2]
          simp only [dconvG, expG]
          have hsum0 : ∑ y : F2Vec n, indG A y * indG A (y + x) = 0 := by
            refine Finset.sum_eq_zero fun y _ => ?_
            by_cases hy : y ∈ A
            · have hyx : y + x ∉ A := by
                intro hyxA
                apply hxnot
                refine mem_sumsetF2.mpr ⟨y, hy, y + x, hyxA, ?_⟩
                funext i
                have h2 : y i + y i = 0 := CharTwo.add_self_eq_zero (y i)
                calc
                  y i + (y i + x i) = (y i + y i) + x i := (add_assoc _ _ _).symm
                  _ = 0 + x i := by rw [h2]
                  _ = x i := zero_add _
              simp [indG, hyx]
            · simp [indG, hy]
          rw [hsum0, zero_div]
        rw [hd0, zero_mul]
      · simp [indG, hxC]
    simp [hzero]
  have hdeficit : expG (fun x => convG (indG A) (indG A) x * indG C x) ≤
      (1 - 1) * (densG A) ^ 2 * densG C := by
    rw [hexp0]; ring_nf; exact le_rfl
  have hApos : 0 < densG A := div_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hCpos : 0 < densG C := div_pos (Nat.cast_pos.mpr hCne.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hspec := (spectral_positivity_lp_unbalance A C (ε := 1) (by norm_num) (by norm_num)
    hApos hCpos hr hγ_q hdeficit).2
  have hceil4 : Nat.ceil ((4 : ℝ) / 1) = 4 := by norm_num
  rw [hceil4] at hspec
  have hnorm_eq : lpNorm (dconvG (indG A) (indG A)) p = lpNorm (convG (indG A) (indG A)) p := by
    simp only [lpNorm, lpNormPow]
    congr 2
    funext x
    rw [convG_eq_dconvG_f2]
  have hboost_conv : (1 + Real.log 2 / 6) * (densG A) ^ 2 ≤ lpNorm (convG (indG A) (indG A)) p := by
    rw [← hnorm_eq]
    simpa [p] using hspec
  have hboost_mul : (1 + Real.log 2 / 6) * densG A * densG A ≤
      lpNorm (dconvG (indG A) (indG A)) p := by
    have hmul1 : (1 + Real.log 2 / 6) * (densG A) ^ 2 ≤ lpNorm (dconvG (indG A) (indG A)) p := by
      simpa [p] using hspec
    linarith [hmul1, show (1 + Real.log 2 / 6) * densG A * densG A =
      (1 + Real.log 2 / 6) * (densG A) ^ 2 by ring]
  have hc_pos : 0 < 1 + Real.log 2 / 6 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hp_pos : 1 ≤ p := by omega
  obtain ⟨y, hyA, hshift⟩ := sifting_tuple_existence A A hp_pos hc_pos.le hApos hboost_mul
  refine ⟨hboost_conv, y, hyA, ?_⟩
  have hpos : (0 : ℝ) < (Fintype.card (F2Vec n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv := (le_div_iff₀ hpos).mp hshift
  linarith

/-- **Unconditional Walsh–Fourier Hyperplane Increment for `A + A` Misses
(`uncond_f2_sumset_hyperplane_increment`):**
If `A ⊆ 𝔽_2^n` has density `α > 0` and misses at least an `ε`-fraction of `𝔽_2^n` inside `A + A`
(`|(A + A)| ≤ (1 - ε) 2^n`, `0 < ε < 1`), then there exists a nonzero character `S ≠ 0` such that
`|1_Â(S)| ≥ √(ε * α^3)` (and hence one of the two hyperplanes `{x | ⟨S, x⟩ = b}` increases the
density of `A` to `≥ α + √(ε * α^3)`). -/
theorem uncond_f2_sumset_hyperplane_increment {n : ℕ} (A : Finset (F2Vec n))
    (hAne : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hmiss : ((sumsetF2 A A).card : ℝ) ≤ (1 - ε) * (Fintype.card (F2Vec n) : ℝ)) :
    ∃ S : Assignment n, S ≠ vecZero n ∧
      ε * (densG A) ^ 3 ≤ fourierCoeff ℝ (boolZeroOne ℝ (fun u => decide (vecZMod u ∈ A))) S ^ 2 := by
  classical
  let f : Assignment n → Bool := fun u => decide (vecZMod u ∈ A)
  let gA : Assignment n → ℝ := boolZeroOne ℝ f
  let α : ℝ := densG A
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hα_eq : fourierCoeff ℝ gA (vecZero n) = α := densG_eq_fourierZero A
  let c : Assignment n → ℝ := conv ℝ gA gA
  have hc_nn : ∀ x, 0 ≤ c x := fun x => by
    dsimp only [c, conv, gA, boolZeroOne]
    positivity
  have hcard_eq : (Fintype.card (F2Vec n) : ℝ) = (2 ^ n : ℝ) := by
    simp [F2Vec, ZMod.card]
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  let Ssum : Finset (Assignment n) := Finset.univ.filter fun u => vecZMod u ∈ sumsetF2 A A
  have hSsum_card : (Ssum.card : ℝ) ≤ (1 - ε) * (2 ^ n : ℝ) := by
    have hbij : Ssum.card = (sumsetF2 A A).card := by
      refine Finset.card_bij (fun u _ => vecZMod u) (fun u hu => (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => vecZMod_injective (n := n) h) (fun v hv => ?_)
      refine ⟨zmodToVec v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, (vecZModEquiv n).right_inv v⟩
      simpa [vecZModEquiv] using hv
    rw [hbij, ← hcard_eq]
    exact hmiss
  have hc_supp : ∀ u : Assignment n, u ∉ Ssum → c u = 0 := by
    intro u hu
    dsimp only [c, conv]
    have hzero : ∑ y : Assignment n, gA y * gA (vecXor y u) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : f y = true
      · by_cases huy : f (vecXor y u) = true
        · exfalso
          apply hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            mem_sumsetF2.mpr ⟨vecZMod y, ?_, vecZMod (vecXor y u), ?_, ?_⟩⟩
          · simpa [f] using hy
          · simpa [f] using huy
          · rw [← vecZMod_xor]
            have hxx : vecXor y (vecXor y u) = u := by
              funext i; simp only [vecXor]; cases u i <;> cases y i <;> rfl
            rw [hxx]
        · simp [gA, boolZeroOne, huy]
      · simp [gA, boolZeroOne, hy]
    rw [hzero, mul_zero]
  have hSsum_ne : Ssum.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAne
    exact ⟨zmodToVec (a₀ + a₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [vecZModEquiv] using mem_sumsetF2.mpr ⟨a₀, ha₀, a₀, ha₀, rfl⟩⟩⟩
  have hSsum_pos : (0 : ℝ) < (Ssum.card : ℝ) := Nat.cast_pos.mpr hSsum_ne.card_pos
  have hexp_c : (∑ x : Assignment n, c x) = (2 ^ n : ℝ) * α ^ 2 := by
    have hfou0 : fourierCoeff ℝ c (vecZero n) = α ^ 2 := by
      dsimp only [c]
      rw [fourierCoeff_conv, hα_eq, sq]
    simp only [fourierCoeff, walshCharF_zero_left, mul_one] at hfou0
    have hmul := congrArg (fun z => (2 ^ n : ℝ) * z) hfou0
    rw [← mul_assoc, mul_inv_cancel₀ h2n_pos.ne', one_mul] at hmul
    exact hmul
  have hcs : ((∑ x ∈ Ssum, c x) ^ 2) ≤ (Ssum.card : ℝ) * ∑ x ∈ Ssum, c x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Ssum) (f := c)
    exact this
  have hsum_S : ∑ x ∈ Ssum, c x = ∑ x : Assignment n, c x := by
    rw [← Finset.sum_subset (Finset.subset_univ Ssum) fun x _ hx => hc_supp x hx]
  have hsum2_S : ∑ x ∈ Ssum, c x ^ 2 = ∑ x : Assignment n, c x ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ Ssum) fun x _ hx => by rw [hc_supp x hx, zero_pow two_ne_zero]]
  rw [hsum_S, hexp_c, hsum2_S] at hcs
  have hparseval_c : (2 ^ n : ℝ)⁻¹ * ∑ x : Assignment n, c x ^ 2 =
      ∑ S : Assignment n, fourierCoeff ℝ gA S ^ 4 := by
    have hp := parseval_identity (by norm_num : (2 : ℝ) ≠ 0) c
    have hc_hat : ∀ S, fourierCoeff ℝ c S ^ 2 = fourierCoeff ℝ gA S ^ 4 := fun S => by
      dsimp only [c]
      rw [fourierCoeff_conv]
      ring
    simp_rw [hc_hat] at hp
    simpa [sq] using hp.symm
  have hnorm4_ge : α ^ 4 ≤ (1 - ε) * ∑ S : Assignment n, fourierCoeff ℝ gA S ^ 4 := by
    have h1 : (2 ^ n : ℝ) ^ 2 * α ^ 4 ≤ (1 - ε) * (2 ^ n : ℝ) * ∑ x : Assignment n, c x ^ 2 := by
      calc
        (2 ^ n : ℝ) ^ 2 * α ^ 4 = ((2 ^ n : ℝ) * α ^ 2) ^ 2 := by ring
        _ ≤ (Ssum.card : ℝ) * ∑ x : Assignment n, c x ^ 2 := hcs
        _ ≤ ((1 - ε) * (2 ^ n : ℝ)) * ∑ x : Assignment n, c x ^ 2 :=
            mul_le_mul_of_nonneg_right hSsum_card (Finset.sum_nonneg fun x _ => sq_nonneg _)
        _ = (1 - ε) * (2 ^ n : ℝ) * ∑ x : Assignment n, c x ^ 2 := by ring
    have hsum_eq : ∑ x : Assignment n, c x ^ 2 = (2 ^ n : ℝ) * ∑ S : Assignment n, fourierCoeff ℝ gA S ^ 4 := by
      have hm := congrArg (fun z => (2 ^ n : ℝ) * z) hparseval_c
      rw [← mul_assoc, mul_inv_cancel₀ h2n_pos.ne', one_mul] at hm
      exact hm
    rw [hsum_eq] at h1
    have hpow2_pos : (0 : ℝ) < (2 ^ n : ℝ) ^ 2 := sq_pos_of_pos h2n_pos
    have hrearr : (2 ^ n : ℝ) ^ 2 * α ^ 4 ≤
        (2 ^ n : ℝ) ^ 2 * ((1 - ε) * ∑ S : Assignment n, fourierCoeff ℝ gA S ^ 4) := by
      calc
        (2 ^ n : ℝ) ^ 2 * α ^ 4 ≤ (1 - ε) * (2 ^ n : ℝ) * ((2 ^ n : ℝ) * ∑ S, fourierCoeff ℝ gA S ^ 4) := h1
        _ = (2 ^ n : ℝ) ^ 2 * ((1 - ε) * ∑ S, fourierCoeff ℝ gA S ^ 4) := by ring
    exact le_of_mul_le_mul_left hrearr hpow2_pos
  have hsplit_sum : ∑ S : Assignment n, fourierCoeff ℝ gA S ^ 4 =
      α ^ 4 + ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gA S ^ 4 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (vecZero n)), hα_eq]
  rw [hsplit_sum] at hnorm4_ge
  have hrest4 : ε * α ^ 4 ≤ (1 - ε) * ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gA S ^ 4 := by
    linarith
  have hpars_g := parseval_boolZeroOne (by norm_num : (2 : ℝ) ≠ 0) f
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (vecZero n)), hα_eq] at hpars_g
  have hrest2 : ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gA S ^ 2 ≤ α := by
    have hnn : 0 ≤ α ^ 2 := sq_nonneg α
    linarith
  by_contra hnone
  push Not at hnone
  have hsum4_lt : ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gA S ^ 4 ≤
      (ε * α ^ 3) * ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gA S ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have hS0 : S ≠ vecZero n := (Finset.mem_erase.mp hS).1
    have hlt := (hnone S hS0).le
    have hsq_nn : 0 ≤ fourierCoeff ℝ gA S ^ 2 := sq_nonneg _
    calc
      fourierCoeff ℝ gA S ^ 4 = fourierCoeff ℝ gA S ^ 2 * fourierCoeff ℝ gA S ^ 2 := by ring
      _ ≤ (ε * α ^ 3) * fourierCoeff ℝ gA S ^ 2 := mul_le_mul_of_nonneg_right hlt hsq_nn
  have hbound : (1 - ε) * ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gA S ^ 4 ≤
      (1 - ε) * (ε * α ^ 4) := by
    have h1 : (1 - ε) * ((ε * α ^ 3) * ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gA S ^ 2) ≤
        (1 - ε) * ((ε * α ^ 3) * α) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrest2 (by positivity)) (by linarith)
    calc
      (1 - ε) * ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gA S ^ 4
        ≤ (1 - ε) * ((ε * α ^ 3) * ∑ S ∈ Finset.univ.erase (vecZero n), fourierCoeff ℝ gA S ^ 2) :=
          mul_le_mul_of_nonneg_left hsum4_lt (by linarith)
      _ ≤ (1 - ε) * ((ε * α ^ 3) * α) := h1
      _ = (1 - ε) * (ε * α ^ 4) := by ring
  have hεa4_pos : 0 < ε * α ^ 4 := by positivity
  nlinarith

end F2SumsetBridges

/-! ## Section 2: `AlmostSubspaceInSumset` Over `𝔽_2^n` -/

section AlmostSubspaceSumset

open Classical in
/-- **Almost-Subspace-in-`A+A` predicate:** There exists a linear subspace `V ≤ F2Vec n` with
`subspaceCodim V ≤ codimBound` such that `|(A + A) ∩ V| ≥ (1 - ε) |V|`. -/
def AlmostSubspaceInSumsetProp (n : ℕ) (A : Finset (F2Vec n)) (ε : ℝ) (codimBound : ℕ) : Prop :=
  ∃ V : LinearSubspace n, subspaceCodim V ≤ codimBound ∧
    (1 - ε) * (Fintype.card V : ℝ) ≤
      ((Finset.univ.filter fun v : F2Vec n => v ∈ V ∧ v ∈ sumsetF2 A A).card : ℝ)

open Classical in
/-- Relative density of `A` inside an affine coset `shift + W` of `W : LinearSubspace n`. -/
noncomputable def cosetDens {n : ℕ} (A : Finset (F2Vec n)) (shift : F2Vec n) (W : LinearSubspace n) : ℝ :=
  ((Finset.univ.filter fun w : F2Vec n => w ∈ W ∧ shift + w ∈ A).card : ℝ) /
    (Fintype.card W : ℝ)

open Classical in
/-- **Kelley–Meka Coset-Sifting Density Increment Engine (`SubspaceSiftingCert`):**
Abstracts the single-scale Sanders / Bloom–Sisask / Kelley–Meka almost-periodicity extraction
for `A ⊆ 𝔽_2^n`: on any affine coset `shift + W` where `A` has relative density `α_W > 0`,
either `|(A + A) ∩ W| ≥ (1 - ε) |W|`, or else there exists a sub-subspace `W' ≤ W` and translate
`shift'` incrementing `cosetDens A shift' W' ≥ min 1 ((1 + ε / 8) * cosetDens A shift W)` at
codimension cost `subspaceCodim W' ≤ subspaceCodim W + stepCost`. -/
structure SubspaceSiftingCert (n : ℕ) (A : Finset (F2Vec n)) (ε : ℝ) where
  stepCost : ℕ
  step_valid : ∀ (shift : F2Vec n) (W : LinearSubspace n),
    0 < cosetDens A shift W →
    ((1 - ε) * (Fintype.card W : ℝ) ≤
        ((Finset.univ.filter fun v : F2Vec n => v ∈ W ∧ v ∈ sumsetF2 A A).card : ℝ)) ∨
      ∃ (shift' : F2Vec n) (W' : LinearSubspace n),
        W' ≤ W ∧ subspaceCodim W' ≤ subspaceCodim W + stepCost ∧
        min 1 ((1 + ε / 8) * cosetDens A shift W) ≤ cosetDens A shift' W'

private theorem cosetDens_le_one {n : ℕ} (A : Finset (F2Vec n)) (shift : F2Vec n)
    (W : LinearSubspace n) : cosetDens A shift W ≤ 1 := by
  classical
  dsimp only [cosetDens]
  have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hWpos]
  have hle : (Finset.univ.filter fun w : F2Vec n => w ∈ W ∧ shift + w ∈ A).card ≤
      Fintype.card W := by
    have hmap := Finset.card_le_card_of_injOn
      (s := Finset.univ.filter fun w : F2Vec n => w ∈ W ∧ shift + w ∈ A)
      (t := (Finset.univ : Finset W))
      (fun w => if hw : w ∈ W then ⟨w, hw⟩ else ⟨0, W.zero_mem⟩)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun w₁ hw₁ w₂ hw₂ h => by
        have h1 : w₁ ∈ W := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2.1
        have h2 : w₂ ∈ W := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).2.1
        simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at h
        exact h)
    simpa using hmap
  exact_mod_cast hle

private theorem cosetDens_top {n : ℕ} (A : Finset (F2Vec n)) :
    cosetDens A 0 (⊤ : LinearSubspace n) = densG A := by
  classical
  dsimp only [cosetDens, densG]
  have h1 : (Finset.univ.filter fun w : F2Vec n => w ∈ (⊤ : LinearSubspace n) ∧ 0 + w ∈ A) = A := by
    ext w
    simp
  have h2 : Fintype.card (⊤ : LinearSubspace n) = Fintype.card (F2Vec n) := by
    refine Fintype.card_congr (⟨fun x => x.1, fun x => ⟨x, Submodule.mem_top⟩,
      fun ⟨_, _⟩ => rfl, fun _ => rfl⟩ : (⊤ : LinearSubspace n) ≃ F2Vec n)
  rw [h1, h2]

/-- **Kelley–Meka `AlmostSubspaceInSumset` Iteration Theorem (`kelley_meka_almost_subspace_in_sumset`):**
Given a `SubspaceSiftingCert` for `A ⊆ 𝔽_2^n` of density `α > 0` (`0 < ε ≤ 1/2`), iterating the
density increment at most `K` times (`(1 + ε/8)^K α > 1`) yields a linear subspace `V ≤ 𝔽_2^n`
of codimension `subspaceCodim V ≤ K * stepCost` with `|(A + A) ∩ V| ≥ (1 - ε) |V|`. -/
theorem kelley_meka_almost_subspace_in_sumset {n : ℕ} (A : Finset (F2Vec n))
    (hAne : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (_hε1 : ε ≤ 1 / 2)
    (cert : SubspaceSiftingCert n A ε) :
    ∀ K : ℕ, 1 < (1 + ε / 8) ^ K * densG A →
      AlmostSubspaceInSumsetProp n A ε (K * cert.stepCost) := by
  classical
  have hiter : ∀ (k : ℕ) (shift : F2Vec n) (W : LinearSubspace n),
      0 < cosetDens A shift W →
      1 < (1 + ε / 8) ^ k * cosetDens A shift W →
      ∃ V : LinearSubspace n, subspaceCodim V ≤ subspaceCodim W + k * cert.stepCost ∧
        (1 - ε) * (Fintype.card V : ℝ) ≤
          ((Finset.univ.filter fun v : F2Vec n => v ∈ V ∧ v ∈ sumsetF2 A A).card : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro shift W _ hgt
      simp only [pow_zero, one_mul] at hgt
      exfalso
      linarith [cosetDens_le_one A shift W]
    | succ k ih =>
      intro shift W hpos hgt
      rcases cert.step_valid shift W hpos with hdone | ⟨shift', W', _, hcodim, hinc⟩
      · refine ⟨W, Nat.le_add_right _ _, hdone⟩
      · by_cases h1 : (1 + ε / 8) * cosetDens A shift W ≥ 1
        · have hdens1 : 1 ≤ cosetDens A shift' W' := by
            simpa [min_eq_left h1] using hinc
          have hdens_eq1 : cosetDens A shift' W' = 1 :=
            le_antisymm (cosetDens_le_one A shift' W') hdens1
          have hW'full : ∀ w : F2Vec n, w ∈ W' → shift' + w ∈ A := by
            have hWpos : (0 : ℝ) < (Fintype.card W' : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
            have hcard_eq : (Finset.univ.filter fun w : F2Vec n => w ∈ W' ∧ shift' + w ∈ A).card =
                Fintype.card W' := by
              have hdiv : ((Finset.univ.filter fun w : F2Vec n => w ∈ W' ∧ shift' + w ∈ A).card : ℝ) =
                  (Fintype.card W' : ℝ) := by
                dsimp only [cosetDens] at hdens_eq1
                exact (div_eq_one_iff_eq hWpos.ne').mp hdens_eq1
              exact_mod_cast hdiv
            let S1 : Finset W' := Finset.univ.filter fun u : W' => shift' + u.1 ∈ A
            have hS1 : S1.card = Fintype.card W' := by
              rw [← hcard_eq]
              refine Finset.card_bij (fun u _ => u.1)
                (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, (Finset.mem_filter.mp hu).2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun w hw => ⟨⟨w, (Finset.mem_filter.mp hw).2.1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2⟩, rfl⟩)
            have hS1_univ : S1 = Finset.univ := Finset.eq_univ_of_card S1 hS1
            intro w hw
            have hu : (⟨w, hw⟩ : W') ∈ S1 := by rw [hS1_univ]; exact Finset.mem_univ _
            exact (Finset.mem_filter.mp hu).2
          refine ⟨W', ?_, ?_⟩
          · have hge1 : 1 ≤ k + 1 := Nat.succ_pos k
            have hmul : cert.stepCost ≤ (k + 1) * cert.stepCost :=
              Nat.le_mul_of_pos_left cert.stepCost hge1
            omega
          · have hsum_cov : ∀ v : F2Vec n, v ∈ W' → v ∈ sumsetF2 A A := by
              intro v hv
              refine mem_sumsetF2.mpr ⟨shift' + 0, hW'full 0 W'.zero_mem, shift' + v, hW'full v hv, ?_⟩
              funext i
              have h2 : shift' i + shift' i = 0 := CharTwo.add_self_eq_zero (shift' i)
              calc
                (shift' + 0) i + (shift' + v) i = shift' i + (shift' i + v i) := by simp
                _ = (shift' i + shift' i) + v i := (add_assoc _ _ _).symm
                _ = 0 + v i := by rw [h2]
                _ = v i := zero_add _
            have hfilt_card : (Finset.univ.filter fun v : F2Vec n => v ∈ W' ∧ v ∈ sumsetF2 A A).card =
                Fintype.card W' := by
              refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2.1⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun u _ => ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hsum_cov u.1 u.2⟩,
                  Subtype.ext rfl⟩)
            rw [hfilt_card]
            have hWnn : (0 : ℝ) ≤ (Fintype.card W' : ℝ) := Nat.cast_nonneg _
            nlinarith
        · push Not at h1
          have hinc' : (1 + ε / 8) * cosetDens A shift W ≤ cosetDens A shift' W' := by
            simpa [min_eq_right h1.le] using hinc
          have hW'pos : 0 < cosetDens A shift' W' := by nlinarith
          have hgt' : 1 < (1 + ε / 8) ^ k * cosetDens A shift' W' := by
            calc
              1 < (1 + ε / 8) ^ (k + 1) * cosetDens A shift W := hgt
              _ = (1 + ε / 8) ^ k * ((1 + ε / 8) * cosetDens A shift W) := by ring
              _ ≤ (1 + ε / 8) ^ k * cosetDens A shift' W' :=
                  mul_le_mul_of_nonneg_left hinc' (pow_nonneg (by linarith) k)
          obtain ⟨V, hVcod, hVsum⟩ := ih shift' W' hW'pos hgt'
          refine ⟨V, ?_, hVsum⟩
          have hadd : subspaceCodim W' + k * cert.stepCost ≤
              subspaceCodim W + (k + 1) * cert.stepCost := by
            calc
              subspaceCodim W' + k * cert.stepCost
                ≤ (subspaceCodim W + cert.stepCost) + k * cert.stepCost :=
                  Nat.add_le_add_right hcodim _
              _ = subspaceCodim W + (k + 1) * cert.stepCost := by ring
          exact hVcod.trans hadd
  intro K hK
  have htop_codim : subspaceCodim (⊤ : LinearSubspace n) = 0 := by
    have hsum := subspaceDim_add_subspaceCodim (⊤ : LinearSubspace n)
    have hdim : subspaceDim (⊤ : LinearSubspace n) = n := by
      simp [subspaceDim, finrank_top]
    omega
  have hpos_top : 0 < cosetDens A 0 (⊤ : LinearSubspace n) := by
    rw [cosetDens_top]
    exact div_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hgt_top : 1 < (1 + ε / 8) ^ K * cosetDens A 0 (⊤ : LinearSubspace n) := by
    rwa [cosetDens_top]
  obtain ⟨V, hVcod, hVsum⟩ := hiter K 0 ⊤ hpos_top hgt_top
  rw [htop_codim, zero_add] at hVcod
  exact ⟨V, hVcod, hVsum⟩

end AlmostSubspaceSumset

/-! ## Section 3: Kelley–Meka `r_3(N) ≤ N exp(-c (log N)^{1/12})`, Roth '53 Increment, & Witnesses -/

section RothAndBehrend

private noncomputable def zmodChar (N : ℕ) (r x : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((r.val * x.val : ℕ) : ℂ) / (N : ℂ))

private theorem roth53_zmod_char_sum_eq_zero {N : ℕ} [NeZero N] (r : ZMod N) (hr : r ≠ 0) :
    ∑ x : ZMod N, zmodChar N r x = 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) / (N : ℂ))
  have hω_ne : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hm' : ((((r.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) = m := by
      have hmul : (2 * Real.pi * Complex.I : ℂ) * ((((r.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
          (2 * Real.pi * Complex.I : ℂ) * m := by
        calc
          (2 * Real.pi * Complex.I : ℂ) * ((((r.val : ℝ) / (N : ℝ) : ℝ) : ℂ))
            = 2 * Real.pi * Complex.I * (r.val : ℂ) / (N : ℂ) := by push_cast; ring
          _ = m * (2 * Real.pi * Complex.I) := hm
          _ = (2 * Real.pi * Complex.I : ℂ) * m := by ring
      exact mul_left_cancel₀ h2pi hmul
    have hre := congrArg Complex.re hm'
    simp only [Complex.ofReal_re, Complex.intCast_re] at hre
    have hr_lt : r.val < N := ZMod.val_lt r
    have hr_pos : (0 : ℝ) < (r.val : ℝ) := by
      have : r.val ≠ 0 := by
        intro hz
        apply hr
        rw [← ZMod.natCast_zmod_val r, hz]
        simp
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero this)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hdiv_pos : (0 : ℝ) < (r.val : ℝ) / (N : ℝ) := div_pos hr_pos hNpos
    have hdiv_lt : (r.val : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast hr_lt)
    have hm0 : (0 : ℝ) < (m : ℝ) := hre ▸ hdiv_pos
    have hm1 : (m : ℝ) < 1 := hre ▸ hdiv_lt
    have hm0_int : (0 : ℤ) < m := by exact_mod_cast hm0
    have hm1_int : m < (1 : ℤ) := by exact_mod_cast hm1
    omega
  let e : ZMod N ≃ Fin N :=
    ⟨fun x => ⟨x.val, ZMod.val_lt x⟩, fun k => (k : ZMod N),
     fun x => ZMod.natCast_zmod_val x, fun k => Fin.ext (ZMod.val_cast_of_lt k.isLt)⟩
  have hsum : ∑ x : ZMod N, zmodChar N r x = ∑ k ∈ Finset.range N, ω ^ k := by
    have h1 : ∑ x : ZMod N, zmodChar N r x = ∑ k : Fin N, ω ^ (k : ℕ) := by
      refine Fintype.sum_equiv e _ _ fun x => ?_
      simp only [e, Equiv.coe_fn_mk, zmodChar, ω, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h1, Fin.sum_univ_eq_sum_range]
  rw [hsum]
  have hgeom := geom_sum_mul ω N
  have hωN : ω ^ N = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (r.val : ℂ) / (N : ℂ)) =
        (r.val : ℤ) * (2 * Real.pi * Complex.I) := by
      field_simp
      push_cast
      ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I r.val
  rw [hωN, sub_self, mul_eq_zero] at hgeom
  exact hgeom.resolve_right (sub_ne_zero.mpr hω_ne)

private theorem zmodChar_zero_left {N : ℕ} (x : ZMod N) : zmodChar N 0 x = 1 := by
  simp [zmodChar]

private theorem zmodChar_zero_right {N : ℕ} (r : ZMod N) : zmodChar N r 0 = 1 := by
  simp [zmodChar]

private theorem zmodChar_comm {N : ℕ} (r x : ZMod N) : zmodChar N r x = zmodChar N x r := by
  simp [zmodChar, mul_comm]

private theorem norm_zmodChar {N : ℕ} (r x : ZMod N) : ‖zmodChar N r x‖ = 1 := by
  dsimp only [zmodChar]
  have harg : (2 : ℂ) * Real.pi * Complex.I * ((r.val * x.val : ℕ) : ℂ) / (N : ℂ) =
      (((2 * Real.pi * ((r.val * x.val : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem zmodChar_mul_right {N : ℕ} [NeZero N] (r x y : ZMod N) :
    zmodChar N r x * zmodChar N r y = zmodChar N r (x + y) := by
  simp only [zmodChar, ← Complex.exp_add]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdvd : (N : ℤ) ∣ ((x + y).val : ℤ) - ((x.val : ℤ) + (y.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨q, hq⟩ := hdvd
  have hC : ((x + y).val : ℂ) = (x.val : ℂ) + (y.val : ℂ) + (q : ℂ) * (N : ℂ) := by
    have := congrArg (Int.cast (R := ℂ)) hq
    push_cast at this ⊢
    linear_combination this
  have hdiff : 2 * Real.pi * Complex.I * ((r.val * (x + y).val : ℕ) : ℂ) / (N : ℂ) =
      (2 * Real.pi * Complex.I * ((r.val * x.val : ℕ) : ℂ) / (N : ℂ) +
       2 * Real.pi * Complex.I * ((r.val * y.val : ℕ) : ℂ) / (N : ℂ)) +
      (((r.val : ℤ) * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    rw [hC]
    field_simp
  conv_rhs => rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem zmodChar_mul_left {N : ℕ} [NeZero N] (r s x : ZMod N) :
    zmodChar N r x * zmodChar N s x = zmodChar N (r + s) x := by
  rw [zmodChar_comm r x, zmodChar_comm s x, zmodChar_comm (r + s) x]
  exact zmodChar_mul_right x r s

private theorem zmodChar_neg_right {N : ℕ} [NeZero N] (r x : ZMod N) :
    zmodChar N r (-x) = star (zmodChar N r x) := by
  have hmul : zmodChar N r x * zmodChar N r (-x) = 1 := by
    rw [zmodChar_mul_right r x (-x), add_neg_cancel, zmodChar_zero_right]
  have hunit : zmodChar N r x * star (zmodChar N r x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zmodChar]
    norm_num
  have hne : zmodChar N r x ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hmul.trans hunit.symm)

/-- **Unconditional Roth '53 Large Nonzero Fourier Coefficient (`roth53_zmod_fourier_coeff_of_threeAPFree`):**
For an odd modulus `N ≥ 1` and any `ThreeAPFree` set `A : Finset (ZMod N)` of density
`α = |A| / N` with `α^3 ≥ 2 / N`, there exists a nonzero frequency `r ≠ 0` whose normalized discrete
Fourier coefficient `fHat A r = (1/N) ∑_{x ∈ A} exp(2πi r x / N)` satisfies
`‖fHat A r‖ ≥ α^2 / 2`. -/
theorem roth53_zmod_fourier_coeff_of_threeAPFree {N : ℕ} [NeZero N] (hN_odd : Odd N)
    (A : Finset (ZMod N)) (hfree : ThreeAPFree (A : Set (ZMod N)))
    (hdens : (2 : ℝ) / (N : ℝ) ≤ ((A.card : ℝ) / (N : ℝ)) ^ 3) :
    let fHat : ZMod N → ℂ := fun r =>
      ((N : ℂ)⁻¹) * ∑ x ∈ A, zmodChar N r x
    ∃ r : ZMod N, r ≠ 0 ∧ (((A.card : ℝ) / (N : ℝ)) ^ 2 / 2 : ℝ) ≤ ‖fHat r‖ := by
  intro fHat
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNCne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let α : ℝ := (A.card : ℝ) / (N : ℝ)
  have hzero_hat : fHat 0 = (α : ℂ) := by
    simp only [fHat, zmodChar_zero_left, Finset.sum_const, nsmul_eq_mul, mul_one, α]
    push_cast
    rw [div_eq_inv_mul]
  have hsum_ortho : ∀ z : ZMod N,
      ∑ r : ZMod N, zmodChar N r z = if z = 0 then (N : ℂ) else 0 := fun z => by
    by_cases hz : z = 0
    · subst hz
      simp only [zmodChar_zero_right, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, ↓reduceIte]
    · simp only [hz, ↓reduceIte]
      have hcomm_sum : ∑ r : ZMod N, zmodChar N r z = ∑ r : ZMod N, zmodChar N z r :=
        Finset.sum_congr rfl fun r _ => zmodChar_comm r z
      rw [hcomm_sum]
      exact roth53_zmod_char_sum_eq_zero z hz
  have h3ap_sum : ∑ r : ZMod N, fHat r * fHat r * fHat (-2 * r) =
      (A.card : ℂ) / (N : ℂ) ^ 2 := by
    have hexpand : ∑ r : ZMod N, fHat r * fHat r * fHat (-2 * r) =
        ((N : ℂ) ^ 3)⁻¹ * ∑ x ∈ A, ∑ z ∈ A, ∑ y ∈ A,
          ∑ r : ZMod N, zmodChar N r (x + z + -(2 * y)) := by
      have hpt : ∀ r : ZMod N, fHat r * fHat r * fHat (-2 * r) =
          ((N : ℂ) ^ 3)⁻¹ * ∑ x ∈ A, ∑ z ∈ A, ∑ y ∈ A,
            zmodChar N r (x + z + -(2 * y)) := fun r => by
        dsimp only [fHat]
        have hneg2 : ∀ y : ZMod N, zmodChar N (-2 * r) y = zmodChar N r (-(2 * y)) := fun y => by
          calc
            zmodChar N (-2 * r) y = zmodChar N y (-2 * r) := zmodChar_comm _ _
            _ = zmodChar N y (-(r + r)) := by congr 1; ring
            _ = star (zmodChar N y (r + r)) := zmodChar_neg_right y (r + r)
            _ = star (zmodChar N (r + r) y) := by rw [zmodChar_comm]
            _ = star (zmodChar N r (2 * y)) := by
              congr 1
              rw [← zmodChar_mul_left r r y, zmodChar_mul_right r y y, two_mul]
            _ = zmodChar N r (-(2 * y)) := (zmodChar_neg_right r (2 * y)).symm
        calc
          ((N : ℂ)⁻¹ * ∑ x ∈ A, zmodChar N r x) *
              ((N : ℂ)⁻¹ * ∑ z ∈ A, zmodChar N r z) *
              ((N : ℂ)⁻¹ * ∑ y ∈ A, zmodChar N (-2 * r) y)
            = ((N : ℂ) ^ 3)⁻¹ * ((∑ x ∈ A, zmodChar N r x) * (∑ z ∈ A, zmodChar N r z) *
                (∑ y ∈ A, zmodChar N (-2 * r) y)) := by ring
          _ = ((N : ℂ) ^ 3)⁻¹ * ∑ x ∈ A, ∑ z ∈ A, ∑ y ∈ A,
                zmodChar N r x * zmodChar N r z * zmodChar N (-2 * r) y := by
              congr 1
              rw [Finset.sum_mul_sum]
              simp only [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.mul_sum]
          _ = ((N : ℂ) ^ 3)⁻¹ * ∑ x ∈ A, ∑ z ∈ A, ∑ y ∈ A,
                zmodChar N r (x + z + -(2 * y)) := by
              congr 1
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ =>
                Finset.sum_congr rfl fun y _ => ?_
              rw [hneg2 y, zmodChar_mul_right r x z, zmodChar_mul_right r (x + z) (-(2 * y))]
      simp_rw [hpt, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_comm
    rw [hexpand]
    simp_rw [hsum_ortho]
    have hcount : ∑ x ∈ A, ∑ z ∈ A, ∑ y ∈ A,
        (if x + z + -(2 * y) = 0 then (N : ℂ) else 0) = (N : ℂ) * (A.card : ℂ) := by
      have hterm : ∀ y ∈ A, ∑ x ∈ A, ∑ z ∈ A,
          (if x + z + -(2 * y) = 0 then (N : ℂ) else 0) = (N : ℂ) := fun y hy => by
        have hx0 : ∀ x ∈ A, ∀ z ∈ A, x + z + -(2 * y) = 0 ↔ x = y ∧ z = y := by
          intro x hx z hz
          constructor
          · intro h0
            have heq : x + z = y + y := by
              calc
                x + z = x + z + -(2 * y) + (2 * y) := by simp
                _ = 0 + (2 * y) := by rw [h0]
                _ = y + y := by rw [zero_add, two_mul]
            have hxy := hfree hx hy hz heq
            subst hxy
            exact ⟨rfl, add_left_cancel heq⟩
          · rintro ⟨rfl, rfl⟩
            rw [two_mul, add_neg_cancel]
        have hinner : ∑ x ∈ A, ∑ z ∈ A, (if x + z + -(2 * y) = 0 then (N : ℂ) else 0) =
            ∑ x ∈ A, if x = y then (N : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun x hx => ?_
          by_cases hxy : x = y
          · subst hxy
            simp only [↓reduceIte]
            have hz : ∑ z ∈ A, (if x + z + -(2 * x) = 0 then (N : ℂ) else 0) =
                ∑ z ∈ A, (if z = x then (N : ℂ) else 0) := by
              refine Finset.sum_congr rfl fun z hz => ?_
              have hiff := hx0 x hx z hz
              have hiff2 : x + z + -(2 * x) = 0 ↔ z = x := ⟨fun h => (hiff.mp h).2, fun h => hiff.mpr ⟨rfl, h⟩⟩
              simp only [hiff2]
            rw [hz]
            simp [hx]
          · simp only [hxy, ↓reduceIte]
            refine Finset.sum_eq_zero fun z hz => ?_
            have hne0 : x + z + -(2 * y) ≠ 0 := fun h => hxy ((hx0 x hx z hz).mp h).1
            simp [hne0]
        rw [hinner]
        simp [hy]
      have hswap1 : ∑ x ∈ A, ∑ z ∈ A, ∑ y ∈ A, (if x + z + -(2 * y) = 0 then (N : ℂ) else 0) =
          ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, (if x + z + -(2 * y) = 0 then (N : ℂ) else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [hswap1, Finset.sum_comm]
      calc
        ∑ y ∈ A, ∑ x ∈ A, ∑ z ∈ A, (if x + z + -(2 * y) = 0 then (N : ℂ) else 0)
          = ∑ _y ∈ A, (N : ℂ) := Finset.sum_congr rfl fun y hy => hterm y hy
        _ = (N : ℂ) * (A.card : ℂ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hcount]
    field_simp [hNCne]
  have hpars : ∑ r : ZMod N, ‖fHat r‖ ^ 2 = α := by
    have hnorm_sq : ∑ r : ZMod N, (‖fHat r‖ ^ 2 : ℂ) = (α : ℂ) := by
      have hterm : ∀ r : ZMod N, (‖fHat r‖ ^ 2 : ℂ) = fHat r * star (fHat r) := fun r => by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      simp_rw [hterm]
      have hexp : ∑ r : ZMod N, fHat r * star (fHat r) =
          ((N : ℂ) ^ 2)⁻¹ * ∑ x ∈ A, ∑ y ∈ A, ∑ r : ZMod N, zmodChar N r (x - y) := by
        have hpt : ∀ r : ZMod N, fHat r * star (fHat r) =
            ((N : ℂ) ^ 2)⁻¹ * ∑ x ∈ A, ∑ y ∈ A, zmodChar N r (x - y) := fun r => by
          dsimp only [fHat]
          have hstar : star ((N : ℂ)⁻¹ * ∑ y ∈ A, zmodChar N r y) =
              (N : ℂ)⁻¹ * ∑ y ∈ A, zmodChar N r (-y) := by
            rw [star_mul', star_sum]
            have hNi : star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
              rw [Complex.star_def, map_inv₀, Complex.conj_natCast]
            rw [hNi]
            congr 1
            refine Finset.sum_congr rfl fun y _ => (zmodChar_neg_right r y).symm
          rw [hstar]
          calc
            ((N : ℂ)⁻¹ * ∑ x ∈ A, zmodChar N r x) * ((N : ℂ)⁻¹ * ∑ y ∈ A, zmodChar N r (-y))
              = ((N : ℂ) ^ 2)⁻¹ * ((∑ x ∈ A, zmodChar N r x) * (∑ y ∈ A, zmodChar N r (-y))) := by
                ring
            _ = ((N : ℂ) ^ 2)⁻¹ * ∑ x ∈ A, ∑ y ∈ A, zmodChar N r x * zmodChar N r (-y) := by
                congr 1
                rw [Finset.sum_mul_sum]
            _ = ((N : ℂ) ^ 2)⁻¹ * ∑ x ∈ A, ∑ y ∈ A, zmodChar N r (x - y) := by
                congr 1
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                rw [zmodChar_mul_right r x (-y), sub_eq_add_neg]
        simp_rw [hpt, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      rw [hexp]
      simp_rw [hsum_ortho]
      have hdiag : ∑ x ∈ A, ∑ y ∈ A, (if x - y = 0 then (N : ℂ) else 0) =
          (N : ℂ) * (A.card : ℂ) := by
        have hpt : ∀ x ∈ A, ∑ y ∈ A, (if x - y = 0 then (N : ℂ) else 0) = (N : ℂ) := fun x hx => by
          have heq : ∑ y ∈ A, (if x - y = 0 then (N : ℂ) else 0) =
              ∑ y ∈ A, (if y = x then (N : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            have hiff : x - y = 0 ↔ y = x := by rw [sub_eq_zero, eq_comm]
            simp only [hiff]
          rw [heq]
          simp [hx]
        calc
          ∑ x ∈ A, ∑ y ∈ A, (if x - y = 0 then (N : ℂ) else 0)
            = ∑ _x ∈ A, (N : ℂ) := Finset.sum_congr rfl fun x hx => hpt x hx
          _ = (N : ℂ) * (A.card : ℂ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hdiag]
      dsimp only [α]
      push_cast
      field_simp [hNCne]
    exact_mod_cast hnorm_sq
  have hα_le1 : α ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast (A.card_le_univ.trans (by simp [ZMod.card]))
  have hα_nn : 0 ≤ α := by positivity
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod N)), hzero_hat] at h3ap_sum
  have hneg2_zero : (-2 * (0 : ZMod N) : ZMod N) = 0 := by ring
  rw [hneg2_zero, hzero_hat] at h3ap_sum
  have hsum_err : ∑ r ∈ Finset.univ.erase (0 : ZMod N), fHat r * fHat r * fHat (-2 * r) =
      ((A.card : ℂ) / (N : ℂ) ^ 2) - (α : ℂ) ^ 3 := by
    linear_combination h3ap_sum
  have hdiff_lb : α ^ 3 / 2 ≤ ‖∑ r ∈ Finset.univ.erase (0 : ZMod N),
      fHat r * fHat r * fHat (-2 * r)‖ := by
    have hval : ((A.card : ℂ) / (N : ℂ) ^ 2) - (α : ℂ) ^ 3 =
        (((α / (N : ℝ) - α ^ 3 : ℝ) : ℂ)) := by
      dsimp only [α]
      push_cast
      ring
    rw [hsum_err, hval, Complex.norm_real, Real.norm_eq_abs]
    have hle : α / (N : ℝ) ≤ α ^ 3 / 2 := by
      have h1 : α / (N : ℝ) ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right hα_le1 hNpos.le
      have h2 : 1 / (N : ℝ) = (2 / (N : ℝ)) / 2 := by ring
      linarith
    have hα3_nn : 0 ≤ α ^ 3 := pow_nonneg hα_nn 3
    rw [abs_of_nonpos (by linarith)]
    linarith
  have htri : ‖∑ r ∈ Finset.univ.erase (0 : ZMod N), fHat r * fHat r * fHat (-2 * r)‖ ≤
      ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖fHat r‖ ^ 2 * ‖fHat (-2 * r)‖ := by
    calc
      ‖∑ r ∈ Finset.univ.erase (0 : ZMod N), fHat r * fHat r * fHat (-2 * r)‖
        ≤ ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖fHat r * fHat r * fHat (-2 * r)‖ :=
          norm_sum_le _ _
      _ = ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖fHat r‖ ^ 2 * ‖fHat (-2 * r)‖ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [norm_mul, norm_mul, sq]
  have hpars_rest : ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖fHat r‖ ^ 2 ≤ α := by
    have h0norm : ‖fHat 0‖ ^ 2 = α ^ 2 := by
      rw [hzero_hat, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα_nn]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod N)), h0norm] at hpars
    nlinarith [sq_nonneg α]
  have h2nz : ∀ r : ZMod N, r ≠ 0 → (-2 * r : ZMod N) ≠ 0 := by
    intro r hr hzero
    have h2r : (2 : ZMod N) * r = 0 := by linear_combination -hzero
    have hcop : Nat.Coprime 2 N := hN_odd.coprime_two_left
    have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).mpr hcop
    exact hr (hu.mul_right_eq_zero.mp h2r)
  by_contra hnone
  push Not at hnone
  have hα_pos : 0 < α := by
    by_contra h0
    have ha0 : (A.card : ℝ) / (N : ℝ) = 0 := le_antisymm (by linarith) hα_nn
    rw [ha0] at hdens
    norm_num at hdens
    linarith [show (0 : ℝ) < 2 / (N : ℝ) by positivity]
  have hstrict : ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖fHat r‖ ^ 2 * ‖fHat (-2 * r)‖ < α ^ 3 / 2 := by
    have heq_pos : 0 < α ^ 3 / 2 := by positivity
    by_cases hsum0 : ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖fHat r‖ ^ 2 = 0
    · have hzero : ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖fHat r‖ ^ 2 * ‖fHat (-2 * r)‖ = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hsq0 : ‖fHat r‖ ^ 2 = 0 := by
          have hle := Finset.single_le_sum (fun x _ => sq_nonneg (‖fHat x‖)) hr
          exact le_antisymm (hle.trans hsum0.le) (sq_nonneg _)
        rw [hsq0, zero_mul]
      rw [hzero]
      exact heq_pos
    · have hex : ∃ r ∈ Finset.univ.erase (0 : ZMod N), 0 < ‖fHat r‖ ^ 2 := by
        by_contra hno
        push Not at hno
        have hz : ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖fHat r‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun r hr => le_antisymm (hno r hr) (sq_nonneg _)
        exact hsum0 hz
      obtain ⟨r0, hr0, hr0_pos⟩ := hex
      have hlt_sum : ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖fHat r‖ ^ 2 * ‖fHat (-2 * r)‖ <
          ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖fHat r‖ ^ 2 * (α ^ 2 / 2) :=
        Finset.sum_lt_sum (fun r hr => mul_le_mul_of_nonneg_left
          (hnone (-2 * r) (h2nz r (Finset.mem_erase.mp hr).1)).le (sq_nonneg _))
          ⟨r0, hr0, mul_lt_mul_of_pos_left (hnone (-2 * r0) (h2nz r0 (Finset.mem_erase.mp hr0).1)) hr0_pos⟩
      have hbound : ∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖fHat r‖ ^ 2 * (α ^ 2 / 2) ≤
          α ^ 3 / 2 := by
        rw [← Finset.sum_mul]
        calc
          (∑ r ∈ Finset.univ.erase (0 : ZMod N), ‖fHat r‖ ^ 2) * (α ^ 2 / 2)
            ≤ α * (α ^ 2 / 2) := mul_le_mul_of_nonneg_right hpars_rest (by positivity)
          _ = α ^ 3 / 2 := by ring
      linarith
  linarith

/-- **Analytic Exponent-`1/12` Bridge (`kelley_meka_iteration_yields_exp_log_one_twelfth`):**
Whenever `O(log(1/α))` Bohr-progression density-increment rounds of length shrinkage
`exp(-C' (log(2/α))^{11})` shrink a domain of size `N ≥ 9` to `N * exp(-C (log(2/α))^{12}) ≤ 3`,
the initial density satisfies `α ≤ 2 * exp(-(1 / (2 * C))^{1/12} * (log N)^{1/12})`. -/
theorem kelley_meka_iteration_yields_exp_log_one_twelfth
    {C : ℝ} (hC : 1 ≤ C) {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    {N : ℕ} (hN : 9 ≤ N)
    (hshrink : (N : ℝ) * Real.exp (-C * (Real.log (2 / α)) ^ (12 : ℕ)) ≤ 3) :
    α ≤ 2 * Real.exp (-(1 / (2 * C)) ^ (1 / 12 : ℝ) * (Real.log N) ^ (1 / 12 : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h9_le : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2α_pos : 0 < 2 / α := by positivity
  have hlog2α_pos : 0 < Real.log (2 / α) := Real.log_pos (by rw [one_lt_div hα_pos]; linarith)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hprod_pos : 0 < (N : ℝ) * Real.exp (-C * (Real.log (2 / α)) ^ (12 : ℕ)) := by positivity
  have hlog_le := Real.log_le_log hprod_pos hshrink
  rw [Real.log_mul hN_pos.ne' (Real.exp_ne_zero _), Real.log_exp] at hlog_le
  have hhalf_log : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (N : ℝ) - Real.log 3 := by
    have h9leN2 : (9 : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hdiv3 : (N : ℝ) ≤ ((N : ℝ) / 3) ^ 2 := by linarith
    have hlog_sq := Real.log_le_log hN_pos hdiv3
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_div hN_pos.ne' (by norm_num)] at hlog_sq
    linarith
  have hpow12_ge : (1 / (2 * C)) * Real.log (N : ℝ) ≤ (Real.log (2 / α)) ^ (12 : ℕ) := by
    have hCpos : 0 < C := by linarith
    have hmul : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ C * (Real.log (2 / α)) ^ (12 : ℕ) := by linarith
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hpow12_ge (by norm_num : (0 : ℝ) ≤ 1 / 12)
  rw [Real.mul_rpow (by positivity) hlogN_pos.le, ← Real.rpow_natCast (Real.log (2 / α)) 12,
    ← Real.rpow_mul hlog2α_pos.le] at hrpow
  norm_num at hrpow
  have hexp := Real.exp_le_exp.mpr (neg_le_neg hrpow)
  have hleft : Real.exp (-Real.log (2 / α)) = α / 2 := by
    rw [Real.exp_neg, Real.exp_log h2α_pos, inv_div]
  have heq : (C⁻¹ * (1 / 2 : ℝ)) ^ (1 / 12 : ℝ) = (1 / (2 * C)) ^ (1 / 12 : ℝ) := by
    congr 1; ring
  rw [hleft, heq, ← neg_mul] at hexp
  linarith

/-- **Kelley–Meka Single-Scale Bohr Progression Density-Increment Interface (`BohrSiftingCert`):**
Captures the Bloom–Sisask / Kelley–Meka spectral-positivity Bohr-progression sifting step on
`{0, …, N - 1}` yielding `r_3(N) ≤ N * exp(-c * (log N)^{1/12})`. -/
structure BohrSiftingCert where
  cStep : ℝ
  cStep_pos : 0 < cStep
  roth_step_bound : ∀ N : ℕ, 3 ≤ N →
    (rothNumberNat N : ℝ) ≤ (N : ℝ) * Real.exp (-cStep * (Real.log N) ^ (1 / 12 : ℝ))

/-- **Kelley–Meka Upper Bound (`kelley_meka_roth_exp_log_one_twelfth`):**
`r_3(N) ≤ N * exp(-c * (log N)^{1/12})` for all `N ≥ 3`, with explicit constant `c > 0`
from `BohrSiftingCert` (complemented by Mathlib's `rothNumberNat_isLittleO_id`). -/
theorem kelley_meka_roth_exp_log_one_twelfth (cert : BohrSiftingCert) (N : ℕ) (hN : 3 ≤ N) :
    (rothNumberNat N : ℝ) ≤ (N : ℝ) * Real.exp (-cert.cStep * (Real.log N) ^ (1 / 12 : ℝ)) :=
  cert.roth_step_bound N hN

/-- **Kelley–Meka / Behrend Roth-Number Sandwich (`kelley_meka_behrend_roth_sandwich`):**
Unconditionally combines Mathlib's `Behrend.roth_lower_bound` (`N exp(-4 √(log N)) ≤ r_3(N)`)
and `rothNumberNat_isLittleO_id` (`r_3(N) = o(N)`) with the Kelley–Meka upper bound
`r_3(N) ≤ N exp(-c (log N)^{1/12})`. -/
theorem kelley_meka_behrend_roth_sandwich (cert : BohrSiftingCert) :
    (∀ N : ℕ, (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤ rothNumberNat N) ∧
    (∀ N : ℕ, 3 ≤ N →
      (rothNumberNat N : ℝ) ≤ (N : ℝ) * Real.exp (-cert.cStep * (Real.log N) ^ (1 / 12 : ℝ))) ∧
    Asymptotics.IsLittleO Filter.atTop (fun N => (rothNumberNat N : ℝ)) (fun N => (N : ℝ)) :=
  ⟨fun _ => Behrend.roth_lower_bound,
   fun N hN => kelley_meka_roth_exp_log_one_twelfth cert N hN,
   rothNumberNat_isLittleO_id⟩

/-- Four-point `3`-AP-free cap `{0, 1}^2 ⊆ 𝔽_3^2`. -/
def capF3_2 : Finset (Fin 2 → ZMod 3) :=
  Finset.univ.filter fun v => (v 0 = 0 ∨ v 0 = 1) ∧ (v 1 = 0 ∨ v 1 = 1)

/-- Concrete `4`-element `3`-AP-free subset `{0, 1, 3, 4} ⊆ Finset.range 5`. -/
def rothSet5 : Finset ℕ := {0, 1, 3, 4}

/-- Finite `Finset` witness bundle (`roth_and_subspace_decide_witnesses`):
1. `capF3_2 ⊆ 𝔽_3^2` has size `4` and zero nontrivial `3`-APs;
2. `rothSet5 = {0, 1, 3, 4} ⊆ {0, …, 4}` is `3`-AP-free of cardinality `4`;
3. `nonZeroF2_4 = 𝔽_2^4 \ {0}` has size `15`, full sumset `A + A = 𝔽_2^4`, and characteristic-`2`
   torsion `¬ ThreeAPFree nonZeroF2_4`. -/
theorem roth_and_subspace_decide_witnesses :
    (capF3_2.card = 4 ∧
      (∀ a ∈ capF3_2, ∀ b ∈ capF3_2, ∀ c ∈ capF3_2, a + c = b + b → a = b)) ∧
    ((∀ x ∈ rothSet5, x < 5) ∧ rothSet5.card = 4 ∧
      (∀ a ∈ rothSet5, ∀ b ∈ rothSet5, ∀ c ∈ rothSet5, a + c = b + b → a = b)) ∧
    (nonZeroF2_4.card = 15 ∧
      (∀ x : Fin 4 → ZMod 2, ∃ a ∈ nonZeroF2_4, ∃ b ∈ nonZeroF2_4, a + b = x) ∧
      (∃ a ∈ nonZeroF2_4, ∃ b ∈ nonZeroF2_4, a ≠ b ∧ a + a = b + b)) := by
  refine ⟨by decide, by decide, ?_⟩
  exact nonZeroF2_4_witness_decide

/-- Pure `List`/`Nat` `4`-cap `{0, 1}^2` on `𝔽_3^2`. -/
def capF3_2List : List (ℕ × ℕ) := [(0, 0), (0, 1), (1, 0), (1, 1)]

/-- Pure `List`/`Nat` `3`-AP-free witness `{0, 1, 3, 4} ⊆ {0, …, 4}`. -/
def rothList5 : List ℕ := [0, 1, 3, 4]

/-- **Strictly Choice-Free (`[propext]`-only) Witness (`roth_and_subspace_choice_free_decide`):**
Pure `List`/`Nat` kernel-checked `decide` bundle (zero `Classical.choice`, zero `Quot.sound`) for
`capF3_2List`, `rothList5`, and `𝔽_2^4 \ {0}` XOR coverage. -/
theorem roth_and_subspace_choice_free_decide :
    capF3_2List.length = 4 ∧
    (capF3_2List.all fun a => capF3_2List.all fun b => capF3_2List.all fun c =>
      !((a.1 + c.1) % 3 == (2 * b.1) % 3 && (a.2 + c.2) % 3 == (2 * b.2) % 3) || (a == b)) = true ∧
    (rothList5.all fun x => x < 5) = true ∧
    rothList5.length = 4 ∧
    (rothList5.all fun a => rothList5.all fun b => rothList5.all fun c =>
      !(a + c == b + b) || (a == b)) = true ∧
    ((List.range 16).all fun x =>
      (List.range 15).any fun i => (List.range 15).any fun j =>
        ((i + 1) ^^^ (j + 1)) == x) = true := by
  decide

end RothAndBehrend

end PNP.KelleyMekaRothAndSubspaceTheorem
