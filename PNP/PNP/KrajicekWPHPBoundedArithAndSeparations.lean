/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekRLogWPHPUpperBounds
import PNP.WeakPigeonholeResolutionAtlas
import PNP.RelativizedWPHPDNFAtlas
import PNP.SmallRestrictionSwitchingAtlas
import PNP.RelativizedT12VsT22Separation
import PNP.ParisWilkieAC0FregeIndependence

/-!
# Krajíček's `WPHP` Proof-Complexity Separations, Switching Barriers, & Bounded-Arithmetic Bridge

This module establishes the full separation, barrier, and bounded-arithmetic bridge surrounding
Jan Krajíček's (*Fundamenta Mathematicae* 170(1–2):123–140, 2001, `doi:10.4064/fm170-1-8`) study
of weak pigeonhole principles and `R(log)`:

1. **Section 1 — Exponential `R(log)` Lower Bounds on Strict `PHP^{n+1}_n` / Strict `relWPHP`
   and `R(log) ⊊_{qp} TC⁰-Frege`:**
   - Because `resK_php_exp_lower_bound` and `amo_strictRelWPHP_resK_all_k_exp_lb` hold uniformly
     for *every* conjunction width `k : Nat`, every `RLogSizeProof c`, `RLogVarProof c`, and
     `RPolylogVarProof c d` refutation of `strictPhpCNF n` (`PHP^{n+1}_n`) requires symbol size
     `≥ 2 ^ (natRoot 125 n / 8)` (`strict_php_rLog_exp_lb`), beating every quasipolynomial
     (`strict_php_rLog_beats_quasipoly`), and similarly for strict relativized
     `relWPHPCNF (n + 1) r n` (`strict_relWPHP_rLog_exp_lb`).
   - Combining with the polynomial `TC⁰`-Frege refutation of `PHP^{n+1}_n` yields the unconditional
     strict quasipolynomial separations `R(log) ⊊_{qp} TC⁰-Frege`
     (`rLogSize_strictly_qp_below_tc0Frege`, `rLogVar_strictly_qp_below_tc0Frege`).
2. **Section 2 — Krajíček `k`-Evaluation / Random-Restriction Barriers & Unrelativized vs.
   Relativized `WPHP` Dichotomy:**
   - Contrasts unrelativized `WPHP^{n²}_n` / `WPHP^{2n}_n` (quasipolynomial in `R(log)`) against
     relativized `relWPHPCNF (2 * n) r n` (exponential in `Res(k)` for growing
     `k = Ω(√(log n / log log n))`), strict `PHP^{n+1}_n` / `relWPHPCNF (n + 1) r n` (exponential
     in `R(log)` for all widths `k`), and small-restriction `Res(k)` switching barriers
     (`SmallRestrictionSwitchingAtlas`).
   - Assembles the unconditional strict quasipolynomial separation chain
     `DAGRes ⊊_{qp} R(log) ⊊_{qp} TC⁰-Frege`, `Res(k) ⊊_{qp} R(log)`, and
     `TreeRes ⊊_{qp} Res(⌈log₂ n⌉ + 2)` alongside the conditional `DAGRes ⊊_{qp} Res(⌈log₂ n⌉ + 2)`
     separation on `WPHP^{n²}_n` under `RazborovCoreBound c`.
3. **Section 3 — Bounded Arithmetic (`V⁰`, `S¹₂(α)`, `T¹₂(α)`, `S²₂(α)`, `T²₂(α)`) & Scoped
   Paris–Wilkie Translation Bridge:**
   - Unites the unconditional syntactic bounded-arithmetic theorems (`S¹₂(α) ⊬ {PHP(α), WPHP(α)}`,
     `V⁰ ⊬ PHP` via `paris_wilkie_v0_proof_to_ac0_frege`, and the five-level relativized hierarchy
     `V⁰(α) ⊊ PV₁(α) ⊊ S¹₂(α) ⊊ T¹₂(α) ⊊ T²₂(α)` with `T¹₂(α) ⊆ S²₂(α) ⊆ T²₂(α)`).
   - Formalizes explicit, transparently scoped Paris–Wilkie translation hypotheses
     (`PWConstResKTranslation`, `PWRLogStrictPHPTranslation`, `PWRLogStrictRelWPHPTranslation`,
     `PWGrowingKRelWPHP2nTranslation`) and proves unconditionally that any bounded-arithmetic
     theory admitting such a translation cannot prove the corresponding pigeonhole principle, while
     contrasting this with the constructive quasipolynomial `R(log)` / `AC⁰`-Frege witnesses for
     unrelativized `WPHP^{n²}_n` and `WPHP^{2n}_n`.

## Scope Notes

- All propositional upper bounds, lower bounds, and strict quasipolynomial separations
  `DAGRes ⊊_{qp} R(log) ⊊_{qp} TC⁰-Frege`, `Res(k) ⊊_{qp} R(log)`, and
  `TreeRes ⊊_{qp} Res(⌈log₂ n⌉ + 2)`, as well as `V⁰ ⊬ PHP`, `S¹₂(α) ⊬ {PHP(α), WPHP(α)}`, and
  the five-level relativized bounded-arithmetic hierarchy, are **unconditional**.
- The direct `DAGRes` size lower bound on `WPHP^{n²}_n` is parameterized by `RazborovCoreBound c`
  (imported from `PNP.RazRazborovWPHPDAGResLB`).
- First-order syntactic Paris–Wilkie compilers from `T¹₂(α)`, `S²₂(α)`, or `T²₂(α)` into
  `R(log)` / `Res(k)` and a syntactic `T²₂(α) ⊢ WPHP(α)` derivation are **not** formalized here;
  instead, Section 3 isolates those translation statements as explicit hypotheses
  (`PWConstResKTranslation`, `PWRLogStrictPHPTranslation`, `PWRLogStrictRelWPHPTranslation`,
  `PWGrowingKRelWPHP2nTranslation`) and proves their unprovability consequences unconditionally.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrajicekWPHPBoundedArithAndSeparations

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize cnfSize_le PSimulates treeResSystem)
open PNP.BussPudlakLiarGame (ceilLog2 le_two_pow_ceilLog2 two_pow_ceilLog2_le ceilLog2_mono
  ceilLog2_two_pow)
open PNP.AC0FregePHPLowerBound (natRoot natRoot_ge_of_pow_le v0_cannot_prove_php phpSigmaB0Form)
open PNP.ParisWilkieAC0FregeIndependence (V0Proof AC0FregeRefutation ac0PKFregeSystem
  paris_wilkie_v0_proof_to_ac0_frege pwSequent SigmaB0Form AC0FregeDerivation)
open PNP.TC0Frege (tc0PKFregeSystem tc0_frege_p_simulates_ac0_frege tc0_frege_proves_php_poly_size
  PKTRefutation PSimulates.trans)
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingAndSeparations (resK_php_exp_lower_bound e3OrdXorCNF)
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM
open PNP.QuasiPolyAC0FregeAndResPolylogWPHP
open PNP.RazRazborovWPHPDAGResLB
open PNP.WeakPigeonholeResolutionAtlas
open PNP.RelativizedWPHPResting
open PNP.AMORelWPHPDNFRefutationLB
open PNP.RelativizedWPHPDNFAtlas
open PNP.SBISmallRestrictionCore
open PNP.SBISmallRestrictionSwitchingLemma
open PNP.SBIKDNFResolutionLowerBounds
open PNP.SmallRestrictionSwitchingAtlas
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.RelativizedBoundedArithmetic
open PNP.RelativizedS22AndT22Calculi
open PNP.RelativizedT12VsT22Separation
open PNP.KrajicekRLogAndWPHPCore
open PNP.KrajicekRLogWPHPUpperBounds

/-! ## Section 1: Exponential `R(log)` Lower Bounds on Strict `PHP` & `R(log) ⊊_{qp} TC⁰-Frege` -/

/-- **Unconditional Exponential `R(log)` Lower Bound on Strict `PHP^{n+1}_n`
(`strict_php_rLog_exp_lb`):**
For every `c, d : Nat` and every `n ≥ (2 ^ 17) ^ 125`, every refutation of `strictPhpCNF n` in
`RLogSizeProof c`, `RLogVarProof c`, or `RPolylogVarProof c d` has symbol size at least
`2 ^ (natRoot 125 n / 8)`. -/
theorem strict_php_rLog_exp_lb (c d n : Nat) (hn : (2 ^ 17) ^ 125 ≤ n) :
    (∀ π : RLogSizeProof c (strictPhpCNF n), 2 ^ (natRoot 125 n / 8) ≤ π.symbolSize) ∧
    (∀ π : RLogVarProof c (strictPhpCNF n), 2 ^ (natRoot 125 n / 8) ≤ π.symbolSize) ∧
    (∀ π : RPolylogVarProof c d (strictPhpCNF n), 2 ^ (natRoot 125 n / 8) ≤ π.symbolSize) :=
  ⟨fun π => resK_php_exp_lower_bound π.width n hn π.proof,
   fun π => resK_php_exp_lower_bound (c * (ceilLog2 ((n + 1) * n) + 2)) n hn π,
   fun π => resK_php_exp_lower_bound (c * (ceilLog2 ((n + 1) * n) + 2) ^ d) n hn π⟩

private theorem exists_quasipoly_lt_root125 (C A deg : Nat) :
    ∃ N₀ : Nat, (2 ^ 17) ^ 125 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      C * 2 ^ (A * (ceilLog2 n + 2) ^ deg) < 2 ^ (natRoot 125 n / 8) := by
  let M : Nat := (C + A + 1) * (132 ^ deg) + 1
  obtain ⟨Q₀, hQ₀, hpoly⟩ :=
    PNP.KrajicekResKWPHPExpanderCore.kr_exists_poly_le_two_pow_forall M deg
  let Q₁ : Nat := max Q₀ 20
  let N₀ : Nat := max ((2 ^ 17) ^ 125) (2 ^ (125 * Q₁ + 1))
  refine ⟨N₀, Nat.le_max_left _ _, fun n hn => ?_⟩
  have hn125 : (2 ^ 17) ^ 125 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hnpow : 2 ^ (125 * Q₁ + 1) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hcl_ge : 125 * Q₁ + 1 ≤ ceilLog2 n := by
    have hm := ceilLog2_mono (2 ^ (125 * Q₁ + 1)) n hnpow
    rwa [ceilLog2_two_pow] at hm
  let q : Nat := (ceilLog2 n - 1) / 125
  have hq_ge1 : Q₁ ≤ q := by
    dsimp only [q]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 125)).mpr (by rw [Nat.mul_comm]; omega)
  have hq_ge : Q₀ ≤ q := Nat.le_trans (Nat.le_max_left _ _) hq_ge1
  have hq20 : 20 ≤ q := Nat.le_trans (Nat.le_max_right _ _) hq_ge1
  have h2q_root : 2 ^ q ≤ natRoot 125 n := by
    apply natRoot_ge_of_pow_le (by decide : 1 ≤ 125)
    rw [← Nat.pow_mul]
    have hmul : q * 125 ≤ ceilLog2 n - 1 := Nat.div_mul_le_self (ceilLog2 n - 1) 125
    have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ (2 ^ 17) ^ 125) hn125
    have hlt_n : 2 ^ (ceilLog2 n - 1) < n :=
      PNP.KrajicekResKWPHPExpanderCore.kr_two_pow_ceilLog2_pred_lt n hn2
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hmul) hlt_n)
  have hdiv8 : 2 ^ (q - 3) ≤ natRoot 125 n / 8 := by
    have h8 : 8 * 2 ^ (q - 3) = 2 ^ q := by
      have heq : q = (q - 3) + 3 := by omega
      calc 8 * 2 ^ (q - 3) = 2 ^ (q - 3) * 2 ^ 3 := by rw [Nat.mul_comm]
        _ = 2 ^ ((q - 3) + 3) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ q := congrArg (2 ^ ·) heq.symm
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr (by rw [Nat.mul_comm]; omega)
  have hcl_le : ceilLog2 n + 2 ≤ 132 * q := by
    have hdiv : ceilLog2 n - 1 < q * 125 + 125 := by
      dsimp only [q]
      have hlt := Nat.lt_div_mul_add (a := ceilLog2 n - 1) (b := 125) (by decide : 0 < 125)
      simpa [Nat.add_mul, Nat.one_mul] using hlt
    omega
  have hpow_le : (ceilLog2 n + 2) ^ deg ≤ 132 ^ deg * q ^ deg := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hcl_le deg
  have hCpow : C ≤ 2 ^ C := by
    have : ∀ k : Nat, k ≤ 2 ^ k := fun k => by
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := k); omega
    exact this C
  have hexp_lt : C + A * (ceilLog2 n + 2) ^ deg < 2 ^ (q - 3) := by
    have hqpos : 1 ≤ q ^ deg := Nat.one_le_pow deg q (by omega)
    have h132pos : 1 ≤ 132 ^ deg := Nat.one_le_pow deg 132 (by decide)
    have hC_le : C ≤ C * 132 ^ deg * q ^ deg := by
      have h1 : 1 ≤ 132 ^ deg * q ^ deg := Nat.mul_pos h132pos hqpos
      calc C = C * 1 := (Nat.mul_one C).symm
        _ ≤ C * (132 ^ deg * q ^ deg) := Nat.mul_le_mul_left C h1
        _ = C * 132 ^ deg * q ^ deg := (Nat.mul_assoc _ _ _).symm
    have hA_le : A * (ceilLog2 n + 2) ^ deg ≤ A * 132 ^ deg * q ^ deg := by
      calc A * (ceilLog2 n + 2) ^ deg ≤ A * (132 ^ deg * q ^ deg) := Nat.mul_le_mul_left A hpow_le
        _ = A * 132 ^ deg * q ^ deg := (Nat.mul_assoc _ _ _).symm
    have hsum : C + A * (ceilLog2 n + 2) ^ deg < M * q ^ deg := by
      have hCA : (C + A) * 132 ^ deg * q ^ deg =
          C * 132 ^ deg * q ^ deg + A * 132 ^ deg * q ^ deg := by ring
      have hM : (C + A) * 132 ^ deg < M := by
        dsimp only [M]
        have : (C + A) * 132 ^ deg + 132 ^ deg = (C + A + 1) * 132 ^ deg := by ring
        omega
      have hMmul : (C + A) * 132 ^ deg * q ^ deg < M * q ^ deg :=
        Nat.mul_lt_mul_of_pos_right hM hqpos
      omega
    have hbig : 4 * (C + A * (ceilLog2 n + 2) ^ deg) < (800 * M * q ^ deg) ^ 2 := by
      have h1 : 4 * (C + A * (ceilLog2 n + 2) ^ deg) < 800 * M * q ^ deg := by
        have h800 : 800 * M * q ^ deg = 800 * (M * q ^ deg) := Nat.mul_assoc 800 M (q ^ deg)
        omega
      have h2 : 800 * M * q ^ deg ≤ (800 * M * q ^ deg) ^ 2 := Nat.le_self_pow (by omega) _
      omega
    have hp := hpoly q hq_ge
    have h4 : 4 * 2 ^ (q - 3) = 2 ^ (q - 1) := by
      have heq : q - 1 = (q - 3) + 2 := by omega
      calc 4 * 2 ^ (q - 3) = 2 ^ (q - 3) * 2 ^ 2 := by rw [Nat.mul_comm]
        _ = 2 ^ ((q - 3) + 2) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (q - 1) := congrArg (2 ^ ·) heq.symm
    omega
  have hexp_final : C + A * (ceilLog2 n + 2) ^ deg < natRoot 125 n / 8 :=
    Nat.lt_of_lt_of_le hexp_lt hdiv8
  calc C * 2 ^ (A * (ceilLog2 n + 2) ^ deg)
      ≤ 2 ^ C * 2 ^ (A * (ceilLog2 n + 2) ^ deg) := Nat.mul_le_mul_right _ hCpow
    _ = 2 ^ (C + A * (ceilLog2 n + 2) ^ deg) := (Nat.pow_add 2 _ _).symm
    _ < 2 ^ (natRoot 125 n / 8) := Nat.pow_lt_pow_right (by decide) hexp_final

/-- **Super-Quasipolynomial `R(log)` Lower Bound on Strict `PHP^{n+1}_n`
(`strict_php_rLog_beats_quasipoly`):**
For every `c, d, C, A, deg : Nat`, every `RLogSizeProof c`, `RLogVarProof c`, and
`RPolylogVarProof c d` refutation of `strictPhpCNF n` eventually exceeds
`C * 2 ^ (A * (⌈log₂ n⌉ + 2) ^ deg)`. -/
theorem strict_php_rLog_beats_quasipoly (c d C A deg : Nat) :
    ∃ N₀ : Nat, (2 ^ 17) ^ 125 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      (∀ π : RLogSizeProof c (strictPhpCNF n),
        C * 2 ^ (A * (ceilLog2 n + 2) ^ deg) < π.symbolSize) ∧
      (∀ π : RLogVarProof c (strictPhpCNF n),
        C * 2 ^ (A * (ceilLog2 n + 2) ^ deg) < π.symbolSize) ∧
      (∀ π : RPolylogVarProof c d (strictPhpCNF n),
        C * 2 ^ (A * (ceilLog2 n + 2) ^ deg) < π.symbolSize) := by
  obtain ⟨N₀, hN₀, hdom⟩ := exists_quasipoly_lt_root125 C A deg
  refine ⟨N₀, hN₀, fun n hn => ?_⟩
  have h125 : (2 ^ 17) ^ 125 ≤ n := Nat.le_trans hN₀ hn
  obtain ⟨hS, hV, hP⟩ := strict_php_rLog_exp_lb c d n h125
  have hlt := hdom n hn
  exact ⟨fun π => Nat.lt_of_lt_of_le hlt (hS π),
    fun π => Nat.lt_of_lt_of_le hlt (hV π),
    fun π => Nat.lt_of_lt_of_le hlt (hP π)⟩

/-- **Unconditional Exponential & Super-Quasipolynomial `R(log)` Lower Bound on Strict
Relativized `relWPHPCNF (n + 1) r n` (`strict_relWPHP_rLog_exp_lb`):**
For every `c : Nat`, `n ≥ (2 ^ 17) ^ 125`, and resting universe `r ≥ n + 1`, every
`RLogSizeProof c (relWPHPCNF (n + 1) r n)` satisfies
`2 ^ (natRoot 125 n / 8) ≤ (2 * max n 2 + 2) * π.symbolSize`, beating every quasipolynomial
`C * 2 ^ (A * (⌈log₂ n⌉ + 2) ^ deg)` for large `n`. -/
theorem strict_relWPHP_rLog_exp_lb (c : Nat) :
    (∀ n r : Nat, (2 ^ 17) ^ 125 ≤ n → n + 1 ≤ r →
      ∀ π : RLogSizeProof c (relWPHPCNF (n + 1) r n),
        2 ^ (natRoot 125 n / 8) ≤ (2 * max n 2 + 2) * π.symbolSize) ∧
    (∀ C A deg : Nat, ∃ N₀ : Nat, (2 ^ 17) ^ 125 ≤ N₀ ∧
      ∀ n r : Nat, N₀ ≤ n → n + 1 ≤ r →
        ∀ π : RLogSizeProof c (relWPHPCNF (n + 1) r n),
          C * 2 ^ (A * (ceilLog2 n + 2) ^ deg) < π.symbolSize) := by
  refine ⟨fun n r hn hr π => amo_strictRelWPHP_resK_all_k_exp_lb π.width n r hn hr π.proof,
    fun C A deg => ?_⟩
  let deg' : Nat := max deg 1
  obtain ⟨N₀, hN₀, hdom⟩ := exists_quasipoly_lt_root125 (6 * C + 1) (A + 2) deg'
  refine ⟨N₀, hN₀, fun n r hn hr π => ?_⟩
  have h125 : (2 ^ 17) ^ 125 ≤ n := Nat.le_trans hN₀ hn
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ (2 ^ 17) ^ 125) h125
  have hlb := amo_strictRelWPHP_resK_all_k_exp_lb π.width n r h125 hr π.proof
  have hfac : 2 * max n 2 + 2 ≤ 6 * 2 ^ (ceilLog2 n + 2) := by
    have hmax : max n 2 = n := Nat.max_eq_left hn2
    rw [hmax]
    have hnr : n ≤ 2 ^ ceilLog2 n := le_two_pow_ceilLog2 n (by omega)
    have hp : 2 ^ (ceilLog2 n + 2) = 4 * 2 ^ ceilLog2 n := by rw [Nat.pow_add, Nat.mul_comm]
    have h1 : 1 ≤ 2 ^ ceilLog2 n := Nat.one_le_two_pow
    omega
  have hdeg_le : (ceilLog2 n + 2) ^ deg ≤ (ceilLog2 n + 2) ^ deg' :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_left deg 1)
  have h1_le : ceilLog2 n + 2 ≤ (ceilLog2 n + 2) ^ deg' :=
    Nat.le_self_pow (by dsimp only [deg']; omega) _
  have hmul_le : (2 * max n 2 + 2) * (C * 2 ^ (A * (ceilLog2 n + 2) ^ deg)) ≤
      (6 * C + 1) * 2 ^ ((A + 2) * (ceilLog2 n + 2) ^ deg') := by
    calc (2 * max n 2 + 2) * (C * 2 ^ (A * (ceilLog2 n + 2) ^ deg))
        ≤ (6 * 2 ^ (ceilLog2 n + 2)) * (C * 2 ^ (A * (ceilLog2 n + 2) ^ deg')) :=
            Nat.mul_le_mul hfac (Nat.mul_le_mul_left C
              (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left A hdeg_le)))
      _ = (6 * C) * (2 ^ (ceilLog2 n + 2) * 2 ^ (A * (ceilLog2 n + 2) ^ deg')) := by ring
      _ = (6 * C) * 2 ^ ((ceilLog2 n + 2) + A * (ceilLog2 n + 2) ^ deg') := by rw [← Nat.pow_add]
      _ ≤ (6 * C + 1) * 2 ^ ((A + 2) * (ceilLog2 n + 2) ^ deg') := by
            refine Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) ?_)
            have : (A + 2) * (ceilLog2 n + 2) ^ deg' =
                A * (ceilLog2 n + 2) ^ deg' + 2 * (ceilLog2 n + 2) ^ deg' := by ring
            omega
  have hstrict : (2 * max n 2 + 2) * (C * 2 ^ (A * (ceilLog2 n + 2) ^ deg)) <
      (2 * max n 2 + 2) * π.symbolSize :=
    Nat.lt_of_le_of_lt hmul_le (Nat.lt_of_lt_of_le (hdom n hn) hlb)
  exact Nat.lt_of_mul_lt_mul_left hstrict

private theorem php_tc0_input_bound (n : Nat) (hn : 2 ≤ n) :
    1000000 * (n + 2) ^ 11 + cnfSize (strictPhpCNF n) + (n + 1) * n + 2 ≤
      2 ^ (22 * (ceilLog2 n + 2)) := by
  let r := ceilLog2 n
  have hr1 : 1 ≤ r := by
    have h := ceilLog2_mono 2 n hn
    have h2 : ceilLog2 2 = 1 := ceilLog2_two_pow 1
    omega
  have hnr : n ≤ 2 ^ r := le_two_pow_ceilLog2 n (by omega)
  have hn2 : n + 2 ≤ 2 ^ (r + 1) := by
    have h1 : 2 ≤ 2 ^ r := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hr1)
    have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  have hpow11 : (n + 2) ^ 11 ≤ 2 ^ (11 * (r + 1)) := by
    calc (n + 2) ^ 11 ≤ (2 ^ (r + 1)) ^ 11 := Nat.pow_le_pow_left hn2 11
      _ = 2 ^ (11 * (r + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have h1M : 1000000 * (n + 2) ^ 11 ≤ 2 ^ (11 * r + 31) := by
    calc 1000000 * (n + 2) ^ 11 ≤ 2 ^ 20 * 2 ^ (11 * (r + 1)) :=
          Nat.mul_le_mul (by decide) hpow11
      _ = 2 ^ (20 + 11 * (r + 1)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (11 * r + 31) := by congr 1; omega
  have hcnf := cnfSize_wphpSurplusCNF_le (n + 1) n
  have hcnf_le : cnfSize (strictPhpCNF n) ≤ 2 ^ (11 * r + 31) := by
    have h1 : n + 1 + (n + 1) * (n + 1) * n ≤ 2 * (n + 2) ^ 3 := by
      have : n + 1 ≤ n + 2 := by omega
      have : n ≤ n + 2 := by omega
      have h3 : (n + 1) * (n + 1) * n ≤ (n + 2) ^ 3 := by
        calc (n + 1) * (n + 1) * n ≤ (n + 2) * (n + 2) * (n + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
          _ = (n + 2) ^ 3 := by ring
      have h4 : n + 1 ≤ (n + 2) ^ 3 := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) _)
      omega
    have h2 : (n + 1 + (n + 1) * (n + 1) * n) * (n + 3) ≤ 4 * (n + 2) ^ 4 := by
      have hn3 : n + 3 ≤ 2 * (n + 2) := by omega
      calc (n + 1 + (n + 1) * (n + 1) * n) * (n + 3)
          ≤ (2 * (n + 2) ^ 3) * (2 * (n + 2)) := Nat.mul_le_mul h1 hn3
        _ = 4 * (n + 2) ^ 4 := by ring
    have h3 : 4 * (n + 2) ^ 4 ≤ 1000000 * (n + 2) ^ 11 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
    exact Nat.le_trans hcnf (Nat.le_trans h2 (Nat.le_trans h3 h1M))
  have hvars_le : (n + 1) * n + 2 ≤ 2 ^ (11 * r + 31) := by
    have h1 : (n + 1) * n + 2 ≤ 2 * (n + 2) ^ 2 := by nlinarith
    have h2 : 2 * (n + 2) ^ 2 ≤ 1000000 * (n + 2) ^ 11 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
    exact Nat.le_trans h1 (Nat.le_trans h2 h1M)
  have hsum : 1000000 * (n + 2) ^ 11 + cnfSize (strictPhpCNF n) + (n + 1) * n + 2 ≤
      4 * 2 ^ (11 * r + 31) := by omega
  have h4pow : 4 * 2 ^ (11 * r + 31) = 2 ^ (11 * r + 33) := by
    calc 4 * 2 ^ (11 * r + 31) = 2 ^ 2 * 2 ^ (11 * r + 31) := rfl
      _ = 2 ^ (2 + (11 * r + 31)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (11 * r + 33) := by congr 1; omega
  have hexp : 11 * r + 33 ≤ 22 * (r + 2) := by omega
  have hle : 2 ^ (11 * r + 33) ≤ 2 ^ (22 * (r + 2)) :=
    Nat.pow_le_pow_right (by decide) hexp
  change 1000000 * (n + 2) ^ 11 + cnfSize (strictPhpCNF n) + (n + 1) * n + 2 ≤ 2 ^ (22 * (r + 2))
  omega

/-- **Unconditional Separation `R(log) ⊊_{qp} TC⁰-Frege` (`rLogSize_strictly_qp_below_tc0Frege`):**
For every `c ≥ 0` and every `d ≥ 1`, depth-`d` `TC⁰`-Frege polynomially simulates
`rLogSizeSystem c`, while `rLogSizeSystem c` cannot quasipolynomially simulate `tc0PKFregeSystem d`,
witnessed unconditionally by `PHP^{n+1}_n` (`strictPhpCNF n`). -/
theorem rLogSize_strictly_qp_below_tc0Frege (c d : Nat) (hd : 1 ≤ d) :
    StrictQPSimulates (tc0PKFregeSystem d) (rLogSizeSystem c) := by
  refine ⟨qpsimulates_of_psimulates
    (PSimulates.trans (tc0_frege_p_simulates_ac0_frege d) (ac0Frege_p_simulates_rLogSize c d hd)),
    ?_⟩
  rintro ⟨C, A, deg, hdeg, hsim⟩
  let A' : Nat := A * 24 ^ deg
  obtain ⟨N₀, hN₀, hLB⟩ := strict_php_rLog_beats_quasipoly c 1 C A' deg
  let n : Nat := N₀
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ (2 ^ 17) ^ 125) hN₀
  obtain ⟨πT₀, hπT₀⟩ := tc0_frege_proves_php_poly_size n hd
  let πT : (tc0PKFregeSystem d).Proof (strictPhpCNF n) := πT₀
  have hπT : (tc0PKFregeSystem d).size πT ≤ 1000000 * (n + 2) ^ 11 := hπT₀
  obtain ⟨πR, hπR⟩ := hsim πT
  have hinp := php_tc0_input_bound n hn2
  have hZ : (tc0PKFregeSystem d).size πT + cnfSize (strictPhpCNF n) + (n + 1) * n + 2 ≤
      2 ^ (22 * (ceilLog2 n + 2)) := by omega
  have hclZ : ceilLog2 ((tc0PKFregeSystem d).size πT + cnfSize (strictPhpCNF n) + (n + 1) * n + 2) + 2 ≤
      24 * (ceilLog2 n + 2) := by
    have hm := ceilLog2_mono _ _ hZ
    rw [ceilLog2_two_pow] at hm
    omega
  have hpow_deg : (ceilLog2 ((tc0PKFregeSystem d).size πT + cnfSize (strictPhpCNF n) +
      (n + 1) * n + 2) + 2) ^ deg ≤ 24 ^ deg * (ceilLog2 n + 2) ^ deg := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hclZ deg
  have hupper : πR.symbolSize ≤ C * 2 ^ (A' * (ceilLog2 n + 2) ^ deg) := by
    refine Nat.le_trans hπR (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) ?_))
    calc A * (ceilLog2 ((tc0PKFregeSystem d).size πT + cnfSize (strictPhpCNF n) +
          (n + 1) * n + 2) + 2) ^ deg
        ≤ A * (24 ^ deg * (ceilLog2 n + 2) ^ deg) := Nat.mul_le_mul_left A hpow_deg
      _ = A' * (ceilLog2 n + 2) ^ deg := by dsimp only [A']; ring
  have hlower := (hLB n (le_refl n)).1 πR
  exact Nat.not_le_of_lt hlower hupper

/-- **Unconditional Separation `R(c · log N) ⊊_{qp} TC⁰-Frege`
(`rLogVar_strictly_qp_below_tc0Frege`):**
Variable-relative `rLogVarSystem c` is also strictly below depth-`d` `TC⁰`-Frege (`d ≥ 1`) under
quasipolynomial simulation, witnessed unconditionally by `PHP^{n+1}_n`. -/
theorem rLogVar_strictly_qp_below_tc0Frege (c d : Nat) (hd : 1 ≤ d) :
    StrictQPSimulates (tc0PKFregeSystem d) (rLogVarSystem c) := by
  refine ⟨qpsimulates_of_psimulates
    (PSimulates.trans (tc0_frege_p_simulates_ac0_frege d) (ac0Frege_p_simulates_rLogVar c d hd)),
    ?_⟩
  rintro ⟨C, A, deg, hdeg, hsim⟩
  let A' : Nat := A * 24 ^ deg
  obtain ⟨N₀, hN₀, hLB⟩ := strict_php_rLog_beats_quasipoly c 1 C A' deg
  let n : Nat := N₀
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ (2 ^ 17) ^ 125) hN₀
  obtain ⟨πT₀, hπT₀⟩ := tc0_frege_proves_php_poly_size n hd
  let πT : (tc0PKFregeSystem d).Proof (strictPhpCNF n) := πT₀
  have hπT : (tc0PKFregeSystem d).size πT ≤ 1000000 * (n + 2) ^ 11 := hπT₀
  obtain ⟨πR, hπR⟩ := hsim πT
  have hinp := php_tc0_input_bound n hn2
  have hZ : (tc0PKFregeSystem d).size πT + cnfSize (strictPhpCNF n) + (n + 1) * n + 2 ≤
      2 ^ (22 * (ceilLog2 n + 2)) := by omega
  have hclZ : ceilLog2 ((tc0PKFregeSystem d).size πT + cnfSize (strictPhpCNF n) + (n + 1) * n + 2) + 2 ≤
      24 * (ceilLog2 n + 2) := by
    have hm := ceilLog2_mono _ _ hZ
    rw [ceilLog2_two_pow] at hm
    omega
  have hpow_deg : (ceilLog2 ((tc0PKFregeSystem d).size πT + cnfSize (strictPhpCNF n) +
      (n + 1) * n + 2) + 2) ^ deg ≤ 24 ^ deg * (ceilLog2 n + 2) ^ deg := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hclZ deg
  have hupper : πR.symbolSize ≤ C * 2 ^ (A' * (ceilLog2 n + 2) ^ deg) := by
    refine Nat.le_trans hπR (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) ?_))
    calc A * (ceilLog2 ((tc0PKFregeSystem d).size πT + cnfSize (strictPhpCNF n) +
          (n + 1) * n + 2) + 2) ^ deg
        ≤ A * (24 ^ deg * (ceilLog2 n + 2) ^ deg) := Nat.mul_le_mul_left A hpow_deg
      _ = A' * (ceilLog2 n + 2) ^ deg := by dsimp only [A']; ring
  have hlower := (hLB n (le_refl n)).2.1 πR
  exact Nat.not_le_of_lt hlower hupper

/-! ## Section 2: `k`-Evaluation / Switching Barriers & Unrelativized vs. Relativized Dichotomy -/

/-- **Krajíček Width-Threshold & Relativization Dichotomy
(`krajicek_width_and_relativization_dichotomy`):**
Places side-by-side:
1. Unrelativized `WPHP^{n²}_n` collapsing to `n ^ O(log n)` in `R(log)` (`Res(⌈log₂ n⌉ + 2)`),
2. Unrelativized `WPHP^{2n}_n` collapsing to `2 ^ O((log n)³)` in size-relative `R(log)`
   (`RLogSizeProof 1`) while requiring `> 2 ^ ⌊√n⌋` in constant-width `Res(k)` and `DAGRes`,
3. Relativized `relWPHPCNF (2 * n) r n` (`r ≥ 2n`) requiring `> 2 ^ ⌊n^{1/4}⌋` even for growing
   `k` with `64 * (max k 1) ^ 2 * ⌈log₂ ⌈log₂ n⌉⌉ ≤ ⌈log₂ n⌉`,
4. Strict `PHP^{n+1}_n` and strict relativized `relWPHPCNF (n + 1) r n` requiring exponential
   `2 ^ (⌊n^{1/125}⌋ / 8)` even in `R(log)` (`RLogSizeProof c`, `RLogVarProof c`), and
5. Small-restriction `k`-DNF switching barriers (`sbi_resK_lifted_ord_exp_lb_sqrt`). -/
theorem krajicek_width_and_relativization_dichotomy :
    (∀ n : Nat, 2 ≤ n →
      ∃ π : RLogVarProof 1 (squareWphpCNF n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) ∧
        π.symbolSize ≤ n ^ (104 * (ceilLog2 n + 2))) ∧
    (∀ n : Nat, 2 ≤ n →
      ∃ π : RLogSizeProof 1 (doubleWphpCNF n),
        π.symbolSize ≤ 2 ^ (33 * (ceilLog2 n + 2) ^ 3)) ∧
    (∀ k : Nat, ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      ∀ π : ResKProof k (doubleWphpCNF n), 2 ^ (natRoot 2 n) < π.symbolSize) ∧
    (∀ n r k : Nat, 2 ^ 20 ≤ n → 2 * n ≤ r →
      64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n →
      ∀ π : ResKProof k (relWPHPCNF (2 * n) r n), 2 ^ (natRoot 4 n) < π.symbolSize) ∧
    (∀ c n : Nat, (2 ^ 17) ^ 125 ≤ n →
      ∀ π : RLogSizeProof c (strictPhpCNF n), 2 ^ (natRoot 125 n / 8) ≤ π.symbolSize) ∧
    (∀ c n r : Nat, (2 ^ 17) ^ 125 ≤ n → n + 1 ≤ r →
      ∀ π : RLogSizeProof c (relWPHPCNF (n + 1) r n),
        2 ^ (natRoot 125 n / 8) ≤ (2 * max n 2 + 2) * π.symbolSize) ∧
    (∀ k R : Nat, 18 * (sbiLiftConst k + 4 * k ^ 2 + 10) ≤ R →
      ∀ π : ResKProof k (e3OrdXorCNF (R ^ (2 * (k ^ 2 + 1))) (4 * (k ^ 2 + 1) + 4)),
        2 ^ (Nat.sqrt (R ^ (2 * (k ^ 2 + 1))) - 2) < π.symbolSize) :=
  ⟨krajicek_wphpSq_rLogVar_ub,
   fun n hn => (krajicek_wphp2n_rLogSize_ub n hn).1,
   krajicek_resK_wphp_lower_bound,
   fun _ _ _ hn hr hk π => amo_relWPHP_resK_exp_lb hn hr hk π,
   fun c n hn => (strict_php_rLog_exp_lb c 1 n hn).1,
   fun c => (strict_relWPHP_rLog_exp_lb c).1,
   fun k R hR π => sbi_resK_lifted_ord_exp_lb_sqrt k R hR π⟩

/-- **Full Unconditional Strict Quasipolynomial Separation Chain
(`full_rLog_qp_separation_chain`):**
1. `DAGRes ⊊_{qp} R(log)` (`rLogSizeSystem 1`), witnessed unconditionally by `WPHP^{2n}_n`,
2. `Res(k) ⊊_{qp} R(log)` for every constant `k : Nat`, witnessed unconditionally by `WPHP^{2n}_n`,
3. `TreeRes ⊊_{qp} Res(⌈log₂ N⌉ + 2)` (`rLogVarSystem 1`), witnessed unconditionally by
   `WPHP^{n²}_n`,
4. `R(log) ⊊_{qp} TC⁰-Frege` (`d ≥ 1`) for both `rLogSizeSystem c` and `rLogVarSystem c`,
   witnessed unconditionally by `PHP^{n+1}_n`. -/
theorem full_rLog_qp_separation_chain :
    StrictQPSimulates (rLogSizeSystem 1) dagResSystem ∧
    (∀ k : Nat, StrictQPSimulates (rLogSizeSystem 1) (resKSystem k)) ∧
    StrictQPSimulates (rLogVarSystem 1) treeResSystem ∧
    (∀ c d : Nat, 1 ≤ d →
      StrictQPSimulates (tc0PKFregeSystem d) (rLogSizeSystem c) ∧
      StrictQPSimulates (tc0PKFregeSystem d) (rLogVarSystem c)) :=
  ⟨dagRes_strictly_qp_below_rLogSize,
   resK_strictly_qp_below_rLogSize,
   treeRes_strictly_qp_below_rLogVar_on_wphpSq,
   fun c d hd => ⟨rLogSize_strictly_qp_below_tc0Frege c d hd,
     rLogVar_strictly_qp_below_tc0Frege c d hd⟩⟩

/-! ## Section 3: Bounded Arithmetic & Scoped Paris–Wilkie Translation Bridge -/

/-- **Unconditional Syntactic Bounded-Arithmetic Foundation
(`ba_unconditional_wphp_and_hierarchy_bridge`):**
Bundles the library's unconditional syntactic bounded-arithmetic results over `V⁰`, `PV₁(α)`,
`S¹₂(α)`, `T¹₂(α)`, `S²₂(α)`, and `T²₂(α)`:
1. `S¹₂(α) ⊬ PHP(α)` and `S¹₂(α) ⊬ WPHP(α)`,
2. Paris–Wilkie `V⁰ → AC⁰`-Frege translation (`paris_wilkie_v0_proof_to_ac0_frege`) and
   unconditional `V⁰ ⊬ PHP`,
3. Strict five-level relativized hierarchy `V⁰(α) ⊊ PV₁(α) ⊊ S¹₂(α) ⊊ T¹₂(α) ⊊ T²₂(α)` with
   `T¹₂(α) ⊆ S²₂(α) ⊆ T²₂(α)`. -/
theorem ba_unconditional_wphp_and_hierarchy_bridge :
    (¬ Nonempty (S12AlphaProof 1 [] [phpForm]) ∧
      ¬ Nonempty (S12AlphaProof 1 [] [wphpForm])) ∧
    ((∀ {Γ Δ : List SigmaB0Form}, V0Proof Γ Δ →
      ∃ d k : Nat, ∀ n : Nat,
        ∃ D : AC0FregeDerivation ([] : CNF n) d (pwSequent n (fun _ => 0) Γ Δ),
          D.symbolSize ≤ (n + 2) ^ k) ∧
      IsEmpty (V0Proof [] [phpSigmaB0Form])) ∧
    ((∀ {ctx Γ Δ}, Nonempty (S12AlphaProof ctx Γ Δ) → Nonempty (T12AlphaProof ctx Γ Δ)) ∧
      (∀ {ctx Γ Δ}, Nonempty (T12AlphaProof ctx Γ Δ) → Nonempty (RelS22AlphaProof ctx Γ Δ)) ∧
      (∀ {ctx Γ Δ}, Nonempty (RelS22AlphaProof ctx Γ Δ) → Nonempty (RelT22AlphaProof ctx Γ Δ)) ∧
      Nonempty (RelT22AlphaProof 1 [] [relCplsForm]) ∧
      ¬ Nonempty (T12AlphaProof 1 [] [relCplsForm])) := by
  obtain ⟨_, _, hS12T12, hMid, hT12T22⟩ := five_level_relativized_ba_strict_chain
  exact ⟨⟨php_unprovable_in_s12Alpha, wphp_unprovable_in_s12Alpha⟩,
    ⟨fun h => paris_wilkie_v0_proof_to_ac0_frege h, v0_cannot_prove_php⟩,
    ⟨hS12T12.1, hMid.1, hMid.2.1, hT12T22.2.1, hT12T22.2.2⟩⟩

/-- **Scoped Paris–Wilkie Hypothesis: Constant-Width `Res(k)` Translation of `WPHP^{2n}_n`.**
States that if a bounded-arithmetic theory proves `WPHP^{2n}_n`, then there exist constants
`k, C, A, deg` yielding `Res(k)` refutations of `doubleWphpCNF n` of quasipolynomial symbol size
`≤ C * 2 ^ (A * (⌈log₂ n⌉ + 2) ^ deg)` for all `n ≥ 2`. (Not derived syntactically here.) -/
structure PWConstResKTranslation (TheoryProvesWPHP2n : Prop) : Prop where
  -- Translation from a first-order proof to quasipolynomial fixed-`k` `Res(k)` refutations.
  translate : TheoryProvesWPHP2n →
    ∃ k C A deg : Nat, ∀ n : Nat, 2 ≤ n →
      ∃ π : ResKProof k (doubleWphpCNF n),
        π.symbolSize ≤ C * 2 ^ (A * (ceilLog2 n + 2) ^ deg)

/-- **Unconditional Unprovability Transfer for Constant-Width `Res(k)` Translations
(`pw_constResK_translation_implies_wphp2n_unprovable`):**
Any theory admitting a `PWConstResKTranslation` cannot prove `WPHP^{2n}_n`. -/
theorem pw_constResK_translation_implies_wphp2n_unprovable {P : Prop}
    (hT : PWConstResKTranslation P) : ¬ P := by
  intro hp
  obtain ⟨k, C, A, deg, htr⟩ := hT.translate hp
  obtain ⟨N₀, hN₀, hLB⟩ := krajicek_resK_wphp_beats_exp_polylog k C A deg
  have hn2 : 2 ≤ N₀ := Nat.le_trans (by decide : 2 ≤ 2 ^ 20) hN₀
  obtain ⟨π, hπ⟩ := htr N₀ hn2
  exact Nat.not_le_of_lt (hLB N₀ (le_refl N₀) π) hπ

/-- **Scoped Paris–Wilkie Hypothesis: Quasipolynomial `R(log)` Translation of Strict
`PHP^{n+1}_n`.**
Captures the standard Paris–Wilkie translation of bounded-arithmetic theories (such as `T¹₂(α)`,
`S²₂(α)`, or `T²₂(α)`) into quasipolynomial-size `R(log)` refutations of `strictPhpCNF n`.
(Not derived syntactically here.) -/
structure PWRLogStrictPHPTranslation (TheoryProvesStrictPHP : Prop) : Prop where
  -- Translation from a first-order proof to quasipolynomial `RLogSizeProof c` refutations.
  translate : TheoryProvesStrictPHP →
    ∃ c C A deg : Nat, ∀ n : Nat, 2 ≤ n →
      ∃ π : RLogSizeProof c (strictPhpCNF n),
        π.symbolSize ≤ C * 2 ^ (A * (ceilLog2 n + 2) ^ deg)

/-- **Unconditional Unprovability Transfer for `R(log)` Translations on Strict `PHP^{n+1}_n`
(`pw_rLog_translation_implies_strict_php_unprovable`):**
Any theory whose proofs of `PHP^{n+1}_n` translate into quasipolynomial-size `R(log)` refutations
cannot prove `PHP^{n+1}_n`. -/
theorem pw_rLog_translation_implies_strict_php_unprovable {P : Prop}
    (hT : PWRLogStrictPHPTranslation P) : ¬ P := by
  intro hp
  obtain ⟨c, C, A, deg, htr⟩ := hT.translate hp
  obtain ⟨N₀, hN₀, hLB⟩ := strict_php_rLog_beats_quasipoly c 1 C A deg
  have hn2 : 2 ≤ N₀ := Nat.le_trans (by decide : 2 ≤ (2 ^ 17) ^ 125) hN₀
  obtain ⟨π, hπ⟩ := htr N₀ hn2
  exact Nat.not_le_of_lt ((hLB N₀ (le_refl N₀)).1 π) hπ

/-- **Scoped Paris–Wilkie Hypothesis: Quasipolynomial `R(log)` Translation of Strict Relativized
`relWPHPCNF (n + 1) r n`.** -/
structure PWRLogStrictRelWPHPTranslation (TheoryProvesStrictRelWPHP : Prop) : Prop where
  -- Translation from a first-order proof to quasipolynomial `RLogSizeProof c` refutations.
  translate : TheoryProvesStrictRelWPHP →
    ∃ c C A deg : Nat, ∀ n r : Nat, 2 ≤ n → n + 1 ≤ r →
      ∃ π : RLogSizeProof c (relWPHPCNF (n + 1) r n),
        π.symbolSize ≤ C * 2 ^ (A * (ceilLog2 n + 2) ^ deg)

/-- **Unconditional Unprovability Transfer for `R(log)` Translations on Strict Relativized
`relWPHPCNF (n + 1) r n` (`pw_rLog_translation_implies_strict_relWPHP_unprovable`).** -/
theorem pw_rLog_translation_implies_strict_relWPHP_unprovable {P : Prop}
    (hT : PWRLogStrictRelWPHPTranslation P) : ¬ P := by
  intro hp
  obtain ⟨c, C, A, deg, htr⟩ := hT.translate hp
  obtain ⟨N₀, hN₀, hLB⟩ := (strict_relWPHP_rLog_exp_lb c).2 C A deg
  have hn2 : 2 ≤ N₀ := Nat.le_trans (by decide : 2 ≤ (2 ^ 17) ^ 125) hN₀
  obtain ⟨π, hπ⟩ := htr N₀ (N₀ + 1) hn2 (le_refl _)
  exact Nat.not_le_of_lt (hLB N₀ (N₀ + 1) (le_refl N₀) (le_refl _) π) hπ

/-- **Scoped Paris–Wilkie Hypothesis: Growing-`k` `Res(k)` Translation of Relativized
`relWPHPCNF (2 * n) r n`.** -/
structure PWGrowingKRelWPHP2nTranslation (TheoryProvesRelWPHP2n : Prop) : Prop where
  -- Translation yielding `Res(k)` refutations within the AMO growing-`k` threshold and size `≤ 2 ^ ⌊n^{1/4}⌋`.
  translate : TheoryProvesRelWPHP2n →
    ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧ ∀ n r : Nat, N₀ ≤ n → 2 * n ≤ r →
      ∃ k : Nat, 64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n ∧
        ∃ π : ResKProof k (relWPHPCNF (2 * n) r n), π.symbolSize ≤ 2 ^ (natRoot 4 n)

/-- **Unconditional Unprovability Transfer for Growing-`k` `Res(k)` Translations on Relativized
`relWPHPCNF (2 * n) r n` (`pw_growingK_translation_implies_relWPHP2n_unprovable`).** -/
theorem pw_growingK_translation_implies_relWPHP2n_unprovable {P : Prop}
    (hT : PWGrowingKRelWPHP2nTranslation P) : ¬ P := by
  intro hp
  obtain ⟨N₀, hN₀, htr⟩ := hT.translate hp
  obtain ⟨k, hk, π, hπ⟩ := htr N₀ (2 * N₀) (le_refl N₀) (le_refl _)
  have hlb := amo_relWPHP_resK_exp_lb hN₀ (le_refl (2 * N₀)) hk π
  exact Nat.not_le_of_lt hlb hπ

/-- **Quasipolynomial `R(log)` / `AC⁰`-Frege Compatibility of Unrelativized `WPHP`
(`pw_wphp_quasipoly_rLog_compatibility`):**
In contrast with the unprovability barriers above, the propositional translations of unrelativized
`WPHP^{n²}_n` and `WPHP^{2n}_n` constructively admit quasipolynomial `R(log)` and constant-depth
`AC⁰`-Frege refutations (compatible with `WPHP` provability in `T²₂(α)` / `S²₂(α)`). -/
theorem pw_wphp_quasipoly_rLog_compatibility (n : Nat) (hn : 2 ≤ n) :
    (∃ π : RLogVarProof 1 (squareWphpCNF n),
      π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
    (∃ π : RLogSizeProof 1 (doubleWphpCNF n),
      π.symbolSize ≤ 2 ^ (33 * (ceilLog2 n + 2) ^ 3)) ∧
    (∃ π : AC0FregeRefutation (doubleWphpCNF n) 4,
      π.symbolSize ≤ 2 ^ (124 * (ceilLog2 n + 2) ^ 2)) :=
  ⟨⟨(krajicek_wphpSq_rLogVar_ub n hn).choose, (krajicek_wphpSq_rLogVar_ub n hn).choose_spec.1⟩,
   (krajicek_wphp2n_rLogSize_ub n hn).1,
   (krajicek_wphp2n_rLogSize_ub n hn).2.2⟩

end PNP.KrajicekWPHPBoundedArithAndSeparations
