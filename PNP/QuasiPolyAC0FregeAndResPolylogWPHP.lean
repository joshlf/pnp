/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuasiPolyAC0FregeAndResPolylogWPHPCore
import PNP.KrajicekResKWPHPSwitchCore
import PNP.AC0FregeTseitinSeparations

/-!
# Quasi-Polynomial `AC⁰`-Frege & `Res(polylog n)` Upper Bounds vs. Exponential `Res(k)` Lower Bounds

This module synthesizes the weak pigeonhole phase transition for bounded-depth Frege and
`k`-DNF resolution (`Res(k)`):

- **Maciel–Pitassi–Woods (`JCSS` 2002) & Paris–Wilkie–Woods (`1988`) Upper Bounds:**
  The `2n → n` weak pigeonhole principle `wphpSurplusCNF (2 * n) n` admits explicit
  quasi-polynomial `2^{O((log n)²)}` refutations in depth-`4` `AC⁰`-Frege
  (`mpw_wphp2n_quasipoly_ac0Frege`) and `2^{O((log n)³)}` refutations in `Res((⌈log₂ n⌉ + 2)²)`
  (`mpw_wphp2n_quasipoly_resPolylog`, packaged inside `resPolylogSystem`), routed through
  `n² → n` compression (`mpw_wphpSq_resLog` and `mpw_wphpSq_quasipoly_ac0Frege`).
- **Krajíček (`2001`) Subexponential Lower Bound & Strict Separation:**
  For every constant `k : Nat`, every `Res(k)` refutation of `wphpSurplusCNF (2 * n) n` requires
  symbol size `> 2 ^ ⌊√n⌋` for all sufficiently large `n` (`krajicek_resK_wphp_lower_bound`),
  beating every quasipolynomial `C * 2 ^ ((⌈log₂ n⌉ + 2) ^ deg)`
  (`krajicek_resK_wphp_super_quasipoly`) and yielding the unconditional strict `p`-simulation
  separation `Res(k) ⊊_p Res(polylog n)` (`resK_const_strictly_p_dominated_by_resPolylog`).

## External Prior-Art Attribution

- External Lean 4 formalizations such as `cslib-community/cslib-frontier`
  (`CslibFrontier/Logics/Propositional/Pigeonhole/Variants.lean`,
  `CslibFrontier/Logics/Propositional/Algebraic/FunctionalPigeonhole.lean`) and
  `open-goat/pequalnp-proofs` (`ProofComplexity/Helpers/WeakPhpBase.lean`,
  `ProofComplexity/Helpers/SmallPhpLin.lean`) formalize base propositional and algebraic `PHP`
  variants and small linear/semantic bounds.
- This file integrates the full constructive compilers and switching lower-bound pipeline developed
  across `PNP.WeakPigeonholeCompositionCore`, `PNP.ParisWilkieWoodsHalvingCompiler`,
  `PNP.QuasiPolyAC0FregeAndResPolylogWPHPCore`, and `PNP.KrajicekResKWPHPSwitchCore`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QuasiPolyAC0FregeAndResPolylogWPHP

open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BussPudlakLiarGame
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC0FregePHPLowerBound
open PNP.ResKCoreAndHierarchy
open PNP.WeakPigeonholeComposition
open PNP.ParisWilkieWoodsHalvingCompiler
open PNP.QuasiPolyAC0FregeAndResPolylogWPHPCore
open PNP.KrajicekResKWPHPExpanderCore
open PNP.KrajicekResKWPHPSwitchCore
open PNP.AC0FregeTseitinSeparations

/-! ## Section 1: Proof Systems & Quasi-Polynomial `WPHP` Upper Bounds -/

/-- `Res(polylog n)` packaged as a `CNFProofSystem` using conjunction width bound
`(ceilLog2 n + 2) ^ 2` (for `n` propositional variables) and symbol size `ResKProof.symbolSize`. -/
def resPolylogSystem : CNFProofSystem where
  Proof := fun {n} cnf => ResKProof ((ceilLog2 n + 2) ^ 2) cnf
  size := fun π => π.symbolSize
  sound := fun π => resK_sound π

/-- `Res(log n)` packaged as a `CNFProofSystem` using conjunction width bound `ceilLog2 n + 2`
(for `n` propositional variables) and symbol size `ResKProof.symbolSize`. -/
def resLogSystem : CNFProofSystem where
  Proof := fun {n} cnf => ResKProof (ceilLog2 n + 2) cnf
  size := fun π => π.symbolSize
  sound := fun π => resK_sound π

/-- Symbol-size-preserving depth monotonicity for `AC0FregeRefutation`: any valid refutation at
depth `d₁` embeds unchanged into depth `d₂ ≥ d₁`. -/
def ac0FregeRefutation_depth_mono {n d₁ d₂ : Nat} {cnf : CNF n} (hd : d₁ ≤ d₂)
    (π : AC0FregeRefutation cnf d₁) :
    { π' : AC0FregeRefutation cnf d₂ // π'.symbolSize = π.symbolSize } :=
  ⟨{ steps := π.steps
     valid := π.valid
     nonempty := π.nonempty
     last_eq := π.last_eq
     depth_le := Nat.le_trans π.depth_le hd
     no_xor := π.no_xor }, rfl⟩

/-- **Maciel–Pitassi–Woods (`JCSS` 2002) Quasi-Polynomial Depth-`4` `AC⁰`-Frege `WPHP_{2n, n}`
Upper Bound (`mpw_wphp2n_quasipoly_ac0Frege`, `[propext, Quot.sound]`):**
For every `n ≥ 2`, `wphpSurplusCNF (2 * n) n` admits a depth-`4` `AC⁰`-Frege refutation of symbol
size at most `2 ^ (124 * (ceilLog2 n + 2) ^ 2)`. -/
theorem mpw_wphp2n_quasipoly_ac0Frege (n : Nat) (hn : 2 ≤ n) :
    ∃ π : AC0FregeRefutation (wphpSurplusCNF (2 * n) n) 4,
      π.symbolSize ≤ 2 ^ (124 * (ceilLog2 n + 2) ^ 2) :=
  pww_wphp2n_quasipoly_ac0Frege n hn

/-- Depth-`d` (`d ≥ 4`) `ac0PKFregeSystem` form of `mpw_wphp2n_quasipoly_ac0Frege`. -/
theorem mpw_wphp2n_quasipoly_ac0PKSystem (d n : Nat) (hd : 4 ≤ d) (hn : 2 ≤ n) :
    ∃ π : (ac0PKFregeSystem d).Proof (wphpSurplusCNF (2 * n) n),
      (ac0PKFregeSystem d).size π ≤ 2 ^ (124 * (ceilLog2 n + 2) ^ 2) := by
  obtain ⟨π₀, hπ₀⟩ := mpw_wphp2n_quasipoly_ac0Frege n hn
  obtain ⟨π, hsz⟩ := ac0FregeRefutation_depth_mono hd π₀
  refine ⟨π, ?_⟩
  change π.symbolSize ≤ _
  rw [hsz]
  exact hπ₀

/-- **Paris–Wilkie–Woods (`1988`) Depth-`1` `AC⁰`-Frege Quasi-Polynomial `WPHP_{n², n}` Upper Bound
(`mpw_wphpSq_quasipoly_ac0Frege`, `[propext, Quot.sound]`):**
For every `n ≥ 2`, `wphpSurplusCNF (n * n) n` admits a depth-`1` `AC⁰`-Frege refutation of symbol
size at most `2 ^ (108 * (ceilLog2 n + 2) ^ 2)`. -/
theorem mpw_wphpSq_quasipoly_ac0Frege (n : Nat) (hn : 2 ≤ n) :
    ∃ π : AC0FregeRefutation (wphpSurplusCNF (n * n) n) 1,
      π.symbolSize ≤ 2 ^ (108 * (ceilLog2 n + 2) ^ 2) :=
  pww_wphpSq_depth1 n hn

/-- Depth-`d` (`d ≥ 1`) `ac0PKFregeSystem` form of `mpw_wphpSq_quasipoly_ac0Frege`. -/
theorem mpw_wphpSq_quasipoly_ac0PKSystem (d n : Nat) (hd : 1 ≤ d) (hn : 2 ≤ n) :
    ∃ π : (ac0PKFregeSystem d).Proof (wphpSurplusCNF (n * n) n),
      (ac0PKFregeSystem d).size π ≤ 2 ^ (108 * (ceilLog2 n + 2) ^ 2) := by
  obtain ⟨π₀, hπ₀⟩ := mpw_wphpSq_quasipoly_ac0Frege n hn
  obtain ⟨π, hsz⟩ := ac0FregeRefutation_depth_mono hd π₀
  refine ⟨π, ?_⟩
  change π.symbolSize ≤ _
  rw [hsz]
  exact hπ₀

/-- **Maciel–Pitassi–Woods (`JCSS` 2002) Quasi-Polynomial `Res(polylog n)` `WPHP_{2n, n}` Upper
Bound (`mpw_wphp2n_quasipoly_resPolylog`, `[propext, Quot.sound]`):**
For every `n ≥ 2`, `wphpSurplusCNF (2 * n) n` admits a `Res((ceilLog2 n + 2) ^ 2)` refutation of
symbol size at most `2 ^ (32 * (ceilLog2 n + 2) ^ 3)`. -/
theorem mpw_wphp2n_quasipoly_resPolylog (n : Nat) (hn : 2 ≤ n) :
    ∃ π : ResKProof ((ceilLog2 n + 2) ^ 2) (wphpSurplusCNF (2 * n) n),
      π.symbolSize ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3) :=
  wphp2n_resPolylog_refutation n hn

/-- `resPolylogSystem`-packaged version of `mpw_wphp2n_quasipoly_resPolylog` (`N = 2 * n * n`
variables satisfy `(ceilLog2 n + 2) ^ 2 ≤ (ceilLog2 N + 2) ^ 2`). -/
theorem mpw_wphp2n_resPolylogSystem (n : Nat) (hn : 2 ≤ n) :
    ∃ π : resPolylogSystem.Proof (wphpSurplusCNF (2 * n) n),
      resPolylogSystem.size π ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3) := by
  obtain ⟨π₀, hπ₀⟩ := mpw_wphp2n_quasipoly_resPolylog n hn
  have hle_vars : n ≤ 2 * n * n := by
    have h1 : n ≤ n * n := Nat.le_mul_self n
    nlinarith
  have hlog : ceilLog2 n ≤ ceilLog2 (2 * n * n) := ceilLog2_mono n (2 * n * n) hle_vars
  have hsq : (ceilLog2 n + 2) ^ 2 ≤ (ceilLog2 (2 * n * n) + 2) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  refine ⟨resK_embed_le hsq π₀, ?_⟩
  change (resK_embed_le hsq π₀).symbolSize ≤ _
  rw [(resK_embed_le_size hsq π₀).2]
  exact hπ₀

/-- **Paris–Wilkie–Woods (`1988`) `Res(⌈log₂ n⌉ + 2)` `WPHP_{n², n}` Upper Bound
(`mpw_wphpSq_resLog`, `[propext, Quot.sound]`):**
For every `n ≥ 2`, `wphpSurplusCNF (n * n) n` admits a `Res(ceilLog2 n + 2)` refutation of
symbol size at most `2 ^ (26 * (ceilLog2 n + 2) ^ 2)`. -/
theorem mpw_wphpSq_resLog (n : Nat) (hn : 2 ≤ n) :
    ∃ π : ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n),
      π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) :=
  pww_wphpSq_resLog n hn

/-- `resLogSystem`-packaged version of `mpw_wphpSq_resLog` (`N = n * n * n` variables satisfy
`ceilLog2 n + 2 ≤ ceilLog2 N + 2`). -/
theorem mpw_wphpSq_resLogSystem (n : Nat) (hn : 2 ≤ n) :
    ∃ π : resLogSystem.Proof (wphpSurplusCNF (n * n) n),
      resLogSystem.size π ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2) := by
  obtain ⟨π₀, hπ₀⟩ := mpw_wphpSq_resLog n hn
  have hle_vars : n ≤ n * n * n := by
    have h1 : n ≤ n * n := Nat.le_mul_self n
    nlinarith
  have hlog : ceilLog2 n ≤ ceilLog2 (n * n * n) := ceilLog2_mono n (n * n * n) hle_vars
  have hle : ceilLog2 n + 2 ≤ ceilLog2 (n * n * n) + 2 := by omega
  refine ⟨resK_embed_le hle π₀, ?_⟩
  change (resK_embed_le hle π₀).symbolSize ≤ _
  rw [(resK_embed_le_size hle π₀).2]
  exact hπ₀

/-! ## Section 2: Krajíček's Subexponential `Res(k)` Lower Bound on `WPHP(2n, n)` -/

/-- **Krajíček (`2001`) Subexponential Constant-Width `Res(k)` Lower Bound on `WPHP(2n, n)`
(`krajicek_resK_wphp_lower_bound`, `[propext, Quot.sound, Classical.choice]`):**
For every fixed `k : Nat`, there exists a threshold `N₀ ≥ 2 ^ 20` such that for all `n ≥ N₀`,
every `ResKProof k (wphpSurplusCNF (2 * n) n)` has symbol size strictly greater than
`2 ^ (natRoot 2 n)` (`2 ^ ⌊√n⌋`). -/
theorem krajicek_resK_wphp_lower_bound (k : Nat) :
    ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧ ∀ (n : Nat), N₀ ≤ n →
      ∀ (π : ResKProof k (wphpSurplusCNF (2 * n) n)), 2 ^ (natRoot 2 n) < π.symbolSize :=
  krajicek_resK_wphp_lower_bound_core k

/-- Subexponential `2 ^ ⌊√n⌋` beat any `C * 2 ^ (A * (ceilLog2 n + 2) ^ deg)` quasipolynomial
for sufficiently large `n`. -/
theorem krajicek_resK_wphp_beats_exp_polylog (k C A deg : Nat) :
    ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧ ∀ (n : Nat), N₀ ≤ n →
      ∀ (π : ResKProof k (wphpSurplusCNF (2 * n) n)),
        C * 2 ^ (A * (ceilLog2 n + 2) ^ deg) < π.symbolSize := by
  obtain ⟨N_lb, hN_lb, hLB⟩ := krajicek_resK_wphp_lower_bound k
  let M : Nat := (C + A) * 4 ^ deg + 1
  obtain ⟨Q₀, hQ₀, hpoly⟩ := kr_exists_poly_le_two_pow_forall M deg
  let N₀ : Nat := max N_lb (2 ^ (2 * Q₀ + 2))
  refine ⟨N₀, Nat.le_trans hN_lb (Nat.le_max_left _ _), fun n hn π => ?_⟩
  have hn_lb : N_lb ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn_pow : 2 ^ (2 * Q₀ + 2) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hn20 : 2 ^ 20 ≤ n := Nat.le_trans hN_lb hn_lb
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 2 ^ 20) hn20
  let r : Nat := ceilLog2 n
  have hr_ge : 2 * Q₀ + 2 ≤ r := by
    have hcm := ceilLog2_mono (2 ^ (2 * Q₀ + 2)) n hn_pow
    rwa [ceilLog2_two_pow] at hcm
  let q : Nat := (r - 1) / 2
  have hq_ge_Q0 : Q₀ ≤ q := by dsimp only [q]; omega
  have hq20 : 20 ≤ q := Nat.le_trans hQ₀ hq_ge_Q0
  have hq_sq : (2 ^ q) ^ 2 < n := by
    have hpred : 2 ^ (r - 1) < n := kr_two_pow_ceilLog2_pred_lt n hn2
    have h2q : 2 * q ≤ r - 1 := by dsimp only [q]; omega
    have hp : (2 ^ q) ^ 2 = 2 ^ (2 * q) := by rw [← Nat.pow_mul, Nat.mul_comm]
    rw [hp]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) h2q) hpred
  have hroot : 2 ^ q ≤ natRoot 2 n :=
    natRoot_ge_of_pow_le (e := 2) (by decide) (Nat.le_of_lt hq_sq)
  have hr_le_4q : r + 2 ≤ 4 * q := by
    have hr_le : r - 1 ≤ 2 * q + 1 := by dsimp only [q]; omega
    omega
  have hr_pow : (r + 2) ^ deg ≤ 4 ^ deg * q ^ deg := by
    calc (r + 2) ^ deg ≤ (4 * q) ^ deg := Nat.pow_le_pow_left hr_le_4q deg
      _ = 4 ^ deg * q ^ deg := Nat.mul_pow 4 q deg
  have hq_pow_pos : 1 ≤ q ^ deg := Nat.one_le_pow deg q (by omega)
  have h4_pos : 1 ≤ 4 ^ deg := Nat.one_le_pow deg 4 (by decide)
  have hC_le : C ≤ C * 4 ^ deg * q ^ deg := by
    have h1 : 1 ≤ 4 ^ deg * q ^ deg := Nat.mul_pos h4_pos hq_pow_pos
    calc C = C * 1 := (Nat.mul_one C).symm
      _ ≤ C * (4 ^ deg * q ^ deg) := Nat.mul_le_mul_left C h1
      _ = C * 4 ^ deg * q ^ deg := (Nat.mul_assoc _ _ _).symm
  have hlin : C + A * (r + 2) ^ deg ≤ 800 * M * q ^ deg := by
    have hA_le : A * (r + 2) ^ deg ≤ A * (4 ^ deg * q ^ deg) := Nat.mul_le_mul_left A hr_pow
    have hsum : C + A * (r + 2) ^ deg ≤ (C + A) * 4 ^ deg * q ^ deg := by
      calc C + A * (r + 2) ^ deg
          ≤ C * 4 ^ deg * q ^ deg + A * (4 ^ deg * q ^ deg) := Nat.add_le_add hC_le hA_le
        _ = (C + A) * 4 ^ deg * q ^ deg := by ring
    have hM_le : (C + A) * 4 ^ deg * q ^ deg ≤ M * q ^ deg :=
      Nat.mul_le_mul_right _ (by dsimp only [M]; omega)
    have h800 : M * q ^ deg ≤ 800 * M * q ^ deg := by
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by decide)
    exact Nat.le_trans hsum (Nat.le_trans hM_le h800)
  have hsq : 800 * M * q ^ deg ≤ (800 * M * q ^ deg) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_self _
  have hpoly_q : (800 * M * q ^ deg) ^ 2 ≤ 2 ^ (q - 1) := hpoly q hq_ge_Q0
  have h2q_le : 2 ^ (q - 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hexp_le : C + A * (r + 2) ^ deg ≤ natRoot 2 n :=
    Nat.le_trans hlin (Nat.le_trans hsq (Nat.le_trans hpoly_q (Nat.le_trans h2q_le hroot)))
  have hC_two : C ≤ 2 ^ C := by
    have haux : ∀ x : Nat, x ≤ 2 ^ x := fun x => by
      induction x with
      | zero => decide
      | succ x ih =>
          have hpos : 1 ≤ 2 ^ x := Nat.one_le_two_pow
          rw [Nat.pow_succ]; omega
    exact haux C
  have hbound : C * 2 ^ (A * (r + 2) ^ deg) ≤ 2 ^ (natRoot 2 n) := by
    calc C * 2 ^ (A * (r + 2) ^ deg)
        ≤ 2 ^ C * 2 ^ (A * (r + 2) ^ deg) := Nat.mul_le_mul_right _ hC_two
      _ = 2 ^ (C + A * (r + 2) ^ deg) := (Nat.pow_add 2 C _).symm
      _ ≤ 2 ^ (natRoot 2 n) := Nat.pow_le_pow_right (by decide : 0 < 2) hexp_le
  exact Nat.lt_of_le_of_lt hbound (hLB n hn_lb π)

/-- **Super-Quasipolynomial `Res(k)` Lower Bound on `WPHP(2n, n)`
(`krajicek_resK_wphp_super_quasipoly`, `[propext, Quot.sound, Classical.choice]`):**
For every fixed conjunction width `k : Nat`, constant `C : Nat`, and polylog exponent `deg : Nat`,
every `Res(k)` refutation of `wphpSurplusCNF (2 * n) n` exceeds `C * 2 ^ ((ceilLog2 n + 2) ^ deg)`
for all sufficiently large `n`. -/
theorem krajicek_resK_wphp_super_quasipoly (k C deg : Nat) :
    ∃ N₀ : Nat, 2 ≤ N₀ ∧ ∀ (n : Nat), N₀ ≤ n →
      ∀ (π : ResKProof k (wphpSurplusCNF (2 * n) n)),
        C * 2 ^ ((ceilLog2 n + 2) ^ deg) < π.symbolSize := by
  obtain ⟨N₀, hN₀, h⟩ := krajicek_resK_wphp_beats_exp_polylog k C 1 deg
  refine ⟨N₀, Nat.le_trans (by decide : 2 ≤ 2 ^ 20) hN₀, fun n hn π => ?_⟩
  have h' := h n hn π
  rwa [Nat.one_mul] at h'

/-! ## Section 3: Strict Polynomial-Simulation Separation `Res(k) ⊊_p Res(polylog n)` -/

/-- Exhaustive DPLL refutation tree built over variables `k, ..., m - 1` for bounded variable
counts. -/
private def completeDPLL {m : Nat} (cnf : CNF m) : Nat → PartialAssign m → DPLLTree m
  | k, ρ =>
      if hk : k < m then
        let v : Fin m := ⟨k, hk⟩
        if (ρ v).isNone then
          .branch v (completeDPLL cnf (k + 1) (assignSet ρ v false))
            (completeDPLL cnf (k + 1) (assignSet ρ v true))
        else completeDPLL cnf (k + 1) ρ
      else
        match cnf.find? (Clause.falsifiedBy ρ) with
        | some c => .falsified c
        | none => .falsified []
termination_by k _ => m - k
decreasing_by all_goals omega

private theorem completeDPLL_size_le {m : Nat} (cnf : CNF m) :
    ∀ d k (ρ : PartialAssign m), m - k = d → (completeDPLL cnf k ρ).size ≤ 2 ^ (d + 1) - 1
  | 0, k, ρ, hd => by
      have hk : ¬ k < m := by omega
      unfold completeDPLL
      simp only [hk, ↓reduceDIte]
      cases hfind : cnf.find? (Clause.falsifiedBy ρ) <;> simp [DPLLTree.size]
  | d + 1, k, ρ, hd => by
      have hk : k < m := by omega
      unfold completeDPLL
      simp only [hk, ↓reduceDIte]
      have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
      have h2 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hnone : (ρ ⟨k, hk⟩).isNone = true
      · simp only [hnone, ↓reduceIte, DPLLTree.size]
        have ihL := completeDPLL_size_le cnf d (k + 1) (assignSet ρ ⟨k, hk⟩ false) (by omega)
        have ihR := completeDPLL_size_le cnf d (k + 1) (assignSet ρ ⟨k, hk⟩ true) (by omega)
        omega
      · simp only [hnone, ↓reduceIte]
        have ih := completeDPLL_size_le cnf d (k + 1) ρ (by omega)
        have hpow : 2 ^ (d + 1) ≤ 2 ^ (d + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        exact Nat.le_trans ih (Nat.sub_le_sub_right hpow 1)

private theorem completeDPLL_valid {m : Nat} (cnf : CNF m) (hunsat : cnf.Unsatisfiable) :
    ∀ d k (ρ : PartialAssign m), m - k = d →
      (∀ v : Fin m, v.val < k → (ρ v).isSome = true) →
      (completeDPLL cnf k ρ).isValid cnf ρ = true
  | 0, k, ρ, hd, hdone => by
      have hk : ¬ k < m := by omega
      unfold completeDPLL
      simp only [hk, ↓reduceDIte]
      have htot : ∀ v : Fin m, ∃ b : Bool, ρ v = some b := fun v => by
        have hs := hdone v (by omega)
        cases hrv : ρ v with
        | none => rw [hrv] at hs; cases hs
        | some b => exact ⟨b, rfl⟩
      let a : Fin m → Bool := fun v => (ρ v).getD false
      have heval_eq : ∀ v : Fin m, ρ v = some (a v) := fun v => by
        obtain ⟨b, hb⟩ := htot v
        dsimp only [a]; rw [hb]; rfl
      have hfalse : cnf.eval a = false := hunsat a
      have hex_c : ∃ c ∈ cnf, c.falsifiedBy ρ = true := by
        cases hc : cnf.all (fun c => c.eval a) with
        | true =>
            have hc' : cnf.eval a = true := hc
            rw [hc'] at hfalse; cases hfalse
        | false =>
            have hex : ∃ c ∈ cnf, Clause.eval c a = false := by
              by_contra hnone
              have hall : ∀ c ∈ cnf, Clause.eval c a = true := fun c hmem => by
                cases hce : Clause.eval c a with
                | true => rfl
                | false => exfalso; exact hnone ⟨c, hmem, hce⟩
              have ht := List.all_eq_true.mpr hall
              change CNF.eval cnf a = true at ht
              rw [ht] at hfalse; cases hfalse
            obtain ⟨c, hc_mem, hc_f⟩ := hex
            refine ⟨c, hc_mem, (Clause.falsifiedBy_iff ρ c).mpr fun l hl => ?_⟩
            have hl_f : l.eval a = false := by
              cases hle : l.eval a with
              | false => rfl
              | true =>
                  have hct : c.eval a = true := (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, hle⟩
                  rw [hct] at hc_f; cases hc_f
            have hav : a l.var = !l.sign := by
              cases hs : l.sign <;> cases ha : a l.var <;>
                simp only [Lit.eval, hs, ha] at hl_f ⊢ <;> first | rfl | cases hl_f
            rw [heval_eq l.var, hav]
      have hfind_isSome : (cnf.find? (Clause.falsifiedBy ρ)).isSome = true := by
        obtain ⟨c, hc_mem, hc_f⟩ := hex_c
        exact List.find?_isSome.mpr ⟨c, hc_mem, hc_f⟩
      cases hfind : cnf.find? (Clause.falsifiedBy ρ) with
      | none => rw [hfind] at hfind_isSome; cases hfind_isSome
      | some c =>
          dsimp only [DPLLTree.isValid]
          rw [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨List.mem_of_find?_eq_some hfind, List.find?_some hfind⟩
  | d + 1, k, ρ, hd, hdone => by
      have hk : k < m := by omega
      unfold completeDPLL
      simp only [hk, ↓reduceDIte]
      let v : Fin m := ⟨k, hk⟩
      by_cases hnone : (ρ v).isNone = true
      · simp only [v, hnone, ↓reduceIte, DPLLTree.isValid, Bool.and_eq_true, Bool.true_and]
        constructor
        · refine completeDPLL_valid cnf hunsat d (k + 1) (assignSet ρ v false) (by omega)
            fun w hw => ?_
          by_cases hwk : w.val = k
          · have hwe : w = v := Fin.ext hwk
            rw [hwe, assignSet_self]; rfl
          · rw [assignSet_ne ρ (fun heq => hwk (congrArg Fin.val heq))]
            exact hdone w (by omega)
        · refine completeDPLL_valid cnf hunsat d (k + 1) (assignSet ρ v true) (by omega)
            fun w hw => ?_
          by_cases hwk : w.val = k
          · have hwe : w = v := Fin.ext hwk
            rw [hwe, assignSet_self]; rfl
          · rw [assignSet_ne ρ (fun heq => hwk (congrArg Fin.val heq))]
            exact hdone w (by omega)
      · simp only [v, hnone, ↓reduceIte]
        refine completeDPLL_valid cnf hunsat d (k + 1) ρ (by omega) fun w hw => ?_
        by_cases hwk : w.val = k
        · have hwe : w = v := Fin.ext hwk
          rw [hwe]
          cases hrv : ρ v with
          | none =>
              exfalso
              have htrue : (ρ v).isNone = true := by rw [hrv]; rfl
              exact hnone htrue
          | some _ => rfl
        · exact hdone w (by omega)

private theorem dpllToTreeRes_size_le {n : Nat} :
    ∀ (d : DPLLTree n) (ρ : PartialAssign n), (dpllToTreeRes d ρ).size ≤ d.size
  | .falsified c, _ => by simp [dpllToTreeRes, TreeResTree.size, DPLLTree.size]
  | .branch v l r, ρ => by
      dsimp only [dpllToTreeRes, DPLLTree.size]
      have ihL := dpllToTreeRes_size_le l (assignSet ρ v false)
      have ihR := dpllToTreeRes_size_le r (assignSet ρ v true)
      split_ifs
      · omega
      · omega
      · simp only [TreeResTree.size]; omega

private theorem res1_of_unsat_small {m : Nat} (cnf : CNF m) (hunsat : cnf.Unsatisfiable) :
    ∃ π : ResKProof 1 cnf, π.symbolSize ≤ 10 * (2 ^ (m + 1) + cnfSize cnf + m + 2) ^ 2 := by
  let dTree : DPLLTree m := completeDPLL cnf 0 (emptyAssign m)
  have hval : dTree.isValid cnf (emptyAssign m) = true :=
    completeDPLL_valid cnf hunsat m 0 (emptyAssign m) (Nat.sub_zero m) fun v hv => by cases hv
  let tRef : TreeResProof cnf :=
    DPLLRefutation.toTreeRes ⟨dTree, hval⟩
  let δ : DAGResProof cnf := treeResToDAGRes tRef
  have hδ_sz : δ.size ≤ 2 ^ (m + 1) := by
    have h1eq : δ.size = tRef.tree.size := by
      dsimp only [δ, DAGResProof.size, treeResToDAGRes]
      exact treeResToDAGSteps_length tRef.tree
    have h2 : tRef.tree.size ≤ dTree.size := dpllToTreeRes_size_le dTree (emptyAssign m)
    have h3 : dTree.size ≤ 2 ^ (m + 1) - 1 :=
      completeDPLL_size_le cnf m 0 (emptyAssign m) (Nat.sub_zero m)
    have hpow : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    omega
  let pi1 : ResKProof 1 cnf := dagRes_to_res1_poly δ
  have hsz := dagRes_to_res1_poly_symbolSize δ
  let Z : Nat := 2 ^ (m + 1) + cnfSize cnf + m + 2
  have hZ1 : δ.size ≤ Z := by dsimp only [Z]; omega
  have hZ2 : 2 * cnfSize cnf + 8 * m + 2 ≤ 8 * Z := by dsimp only [Z]; omega
  have hprod : δ.size * (2 * cnfSize cnf + 8 * m + 2) ≤ Z * (8 * Z) := Nat.mul_le_mul hZ1 hZ2
  have h8sq : Z * (8 * Z) = 8 * Z ^ 2 := by
    rw [Nat.pow_two]; simp only [Nat.mul_assoc, Nat.mul_left_comm]
  have h1sq : 1 ≤ Z ^ 2 := by
    have hZpos : 1 ≤ Z := by dsimp only [Z]; omega
    rw [Nat.pow_two]; exact Nat.mul_le_mul hZpos hZpos
  refine ⟨pi1, ?_⟩
  change (dagRes_to_res1_poly δ).symbolSize ≤ 10 * Z ^ 2
  rw [h8sq] at hprod
  omega

/-- **`Res(polylog n)` Polynomially Simulates `Res(k)` for Every Constant `k`
(`resK_p_simulated_by_resPolylog`, `[propext, Quot.sound]`):**
For `n ≥ 2 ^ k`, `k ≤ (ceilLog2 n + 2) ^ 2` so `Res(k)` embeds directly; for the finitely many
small variable counts `n < 2 ^ k`, complete DPLL + `res1_p_simulates_dagRes` gives a `Res(1)`
refutation absorbed into the constant factor `10 * (2 ^ (2 ^ k + 1)) ^ 2`. -/
theorem resK_p_simulated_by_resPolylog (k : Nat) :
    PSimulates resPolylogSystem (resKSystem k) := by
  let N_sw : Nat := 2 ^ k
  let C_sim : Nat := 10 * (2 ^ (N_sw + 1)) ^ 2
  refine ⟨C_sim, 2, fun {n cnf} π => ?_⟩
  have hlog_ge_1 : 1 ≤ (ceilLog2 n + 2) ^ 2 := by
    have h1 : 1 ≤ ceilLog2 n + 2 := by omega
    rw [Nat.pow_two]; exact Nat.mul_le_mul h1 h1
  by_cases hbig : N_sw ≤ n
  · have hk_le : k ≤ (ceilLog2 n + 2) ^ 2 := by
      have h1 : k ≤ ceilLog2 n := by
        have hm := ceilLog2_mono (2 ^ k) n hbig
        rwa [ceilLog2_two_pow] at hm
      have h2 : ceilLog2 n ≤ (ceilLog2 n + 2) ^ 2 := by
        have hs : ceilLog2 n ≤ ceilLog2 n + 2 := by omega
        have hp : ceilLog2 n + 2 ≤ (ceilLog2 n + 2) ^ 2 := by
          rw [Nat.pow_two]
          exact Nat.le_mul_of_pos_right _ (by omega)
        exact Nat.le_trans hs hp
      exact Nat.le_trans h1 h2
    refine ⟨resK_embed_le hk_le π, ?_⟩
    change (resK_embed_le hk_le π).symbolSize ≤ _
    rw [(resK_embed_le_size hk_le π).2]
    let Z : Nat := (resKSystem k).size π + cnfSize cnf + n + 2
    have hZ : 1 ≤ Z := by dsimp only [Z]; omega
    have hZsq : Z ≤ Z ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right Z hZ
    have hCpos : 1 ≤ C_sim := by
      have h2pos : 0 < 2 ^ (N_sw + 1) := Nat.pow_pos (by decide)
      have hp : 1 ≤ (2 ^ (N_sw + 1)) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_pos h2pos h2pos
      dsimp only [C_sim]; omega
    have hπ_le : π.symbolSize ≤ Z := by
      change π.symbolSize ≤ π.symbolSize + cnfSize cnf + n + 2
      omega
    exact Nat.le_trans hπ_le (Nat.le_trans hZsq (Nat.le_mul_of_pos_left _ hCpos))
  · have hlt : n < N_sw := Nat.lt_of_not_le hbig
    obtain ⟨pi1, hpi1⟩ := res1_of_unsat_small cnf (resK_sound π)
    refine ⟨resK_embed_le hlog_ge_1 pi1, ?_⟩
    change (resK_embed_le hlog_ge_1 pi1).symbolSize ≤ _
    rw [(resK_embed_le_size hlog_ge_1 pi1).2]
    let Z : Nat := (resKSystem k).size π + cnfSize cnf + n + 2
    have hpow_le : 2 ^ (n + 1) + 2 ≤ 2 ^ (N_sw + 1) := by
      have h1 : 2 ^ (n + 1) ≤ 2 ^ N_sw :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hN1 : 1 ≤ N_sw := by dsimp only [N_sw]; exact Nat.one_le_two_pow
      have h2 : 2 ≤ 2 ^ N_sw := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ N_sw := Nat.pow_le_pow_right (by decide : 0 < 2) hN1
      have hmul : 2 ^ (N_sw + 1) = 2 ^ N_sw * 2 := Nat.pow_succ 2 N_sw
      omega
    have hZ_tight : 2 ^ (n + 1) + cnfSize cnf + n + 2 ≤ 2 ^ (N_sw + 1) * Z := by
      have h1 : 1 ≤ 2 ^ (N_sw + 1) := Nat.one_le_two_pow
      have hZ_ge_2 : 2 ≤ Z := by dsimp only [Z]; omega
      have hZ_sub : cnfSize cnf + n ≤ Z - 2 := by dsimp only [Z]; omega
      calc 2 ^ (n + 1) + cnfSize cnf + n + 2
          = (2 ^ (n + 1) + 2) + (cnfSize cnf + n) := by omega
        _ ≤ 2 ^ (N_sw + 1) + (Z - 2) := Nat.add_le_add hpow_le hZ_sub
        _ ≤ 2 ^ (N_sw + 1) + 2 ^ (N_sw + 1) * (Z - 2) :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_left _ h1) _
        _ = 2 ^ (N_sw + 1) * (1 + (Z - 2)) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 2 ^ (N_sw + 1) * Z := Nat.mul_le_mul_left _ (by omega)
    have hsq := Nat.pow_le_pow_left hZ_tight 2
    rw [Nat.mul_pow] at hsq
    exact Nat.le_trans hpi1 (by
      calc 10 * (2 ^ (n + 1) + cnfSize cnf + n + 2) ^ 2
          ≤ 10 * ((2 ^ (N_sw + 1)) ^ 2 * Z ^ 2) := Nat.mul_le_mul_left 10 hsq
        _ = C_sim * Z ^ 2 := by dsimp only [C_sim]; rw [Nat.mul_assoc])

/-- **`Res(k)` Cannot `p`-Simulate `Res(polylog n)` (`resK_not_p_simulates_resPolylog`,
`[propext, Quot.sound, Classical.choice]`):**
If `Res(k)` polynomially simulated `resPolylogSystem`, then `mpw_wphp2n_resPolylogSystem` would
yield `Res(k)` refutations of `wphpSurplusCNF (2 * n) n` of size `2^{O((log n)³)}`, contradicting
`krajicek_resK_wphp_beats_exp_polylog`. -/
theorem resK_not_p_simulates_resPolylog (k : Nat) :
    ¬ PSimulates (resKSystem k) resPolylogSystem := by
  intro hsim
  obtain ⟨c, deg, hconv⟩ := hsim
  obtain ⟨N₀, hN₀, hLB⟩ :=
    krajicek_resK_wphp_beats_exp_polylog k (c * 4 ^ deg) (32 * deg) 3
  let n : Nat := N₀
  have hn20 : 2 ^ 20 ≤ n := hN₀
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 2 ^ 20) hn20
  obtain ⟨πP, hπP⟩ := mpw_wphp2n_resPolylogSystem n hn2
  obtain ⟨πK, hπK⟩ := hconv πP
  let r : Nat := ceilLog2 n
  have hr20 : 20 ≤ r := by
    have hm := ceilLog2_mono (2 ^ 20) n hn20
    rwa [ceilLog2_two_pow] at hm
  have hnr : n ≤ 2 ^ r := le_two_pow_ceilLog2 n (by omega)
  have hr3_cube : (r + 2) ^ 3 = (r + 2) * (r + 2) * (r + 2) := by ring
  have htwo_pow_big : ∀ a : Nat, a ≤ 32 * (r + 2) ^ 3 → 2 ^ a ≤ 2 ^ (32 * (r + 2) ^ 3) :=
    fun _ ha => Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hcnf_sz : cnfSize (wphpSurplusCNF (2 * n) n) ≤ 2 ^ (32 * (r + 2) ^ 3) := by
    have h1 := cnfSize_wphpSurplusCNF_le (2 * n) n
    have h2 : (2 * n + 2 * n * (2 * n) * n) * (n + 3) ≤ 2 ^ (4 * r + 7) := by
      have hn_sum : 2 * n + 2 * n * (2 * n) * n ≤ 2 ^ (3 * r + 4) := by
        have h3 : 2 * n * (2 * n) * n = 4 * (n * n * n) := by ring
        have hp3 : n * n * n ≤ 2 ^ (3 * r) := by
          calc n * n * n ≤ 2 ^ r * 2 ^ r * 2 ^ r :=
                Nat.mul_le_mul (Nat.mul_le_mul hnr hnr) hnr
            _ = 2 ^ (3 * r) := by
                rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have hn_le : 2 * n ≤ 2 ^ (3 * r + 1) := by
          calc 2 * n ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 hnr
            _ = 2 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
            _ ≤ 2 ^ (3 * r + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have h4hp : 4 * (n * n * n) ≤ 2 ^ (3 * r + 2) := by
          calc 4 * (n * n * n) ≤ 2 ^ 2 * 2 ^ (3 * r) := Nat.mul_le_mul_left 4 hp3
            _ = 2 ^ (3 * r + 2) := by rw [← Nat.pow_add]; congr 1; omega
        have hp_le1 : 2 ^ (3 * r + 1) ≤ 2 ^ (3 * r + 2) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hp_sum : 2 ^ (3 * r + 2) + 2 ^ (3 * r + 2) ≤ 2 ^ (3 * r + 4) := by
          have h22 : 2 * 2 ^ (3 * r + 2) = 2 ^ (3 * r + 3) := by
            calc 2 * 2 ^ (3 * r + 2) = 2 ^ 1 * 2 ^ (3 * r + 2) := by rw [Nat.pow_one]
              _ = 2 ^ (1 + (3 * r + 2)) := (Nat.pow_add 2 1 (3 * r + 2)).symm
              _ = 2 ^ (3 * r + 3) := by congr 1; omega
          have h34 : 2 ^ (3 * r + 3) ≤ 2 ^ (3 * r + 4) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
          omega
        omega
      have hn3 : n + 3 ≤ 2 ^ (r + 3) := by
        have h3r : 3 ≤ 2 ^ r := Nat.le_trans (by decide : 3 ≤ 2 ^ 20) (Nat.pow_le_pow_right (by decide) hr20)
        have hp : 2 ^ (r + 3) = 8 * 2 ^ r := by
          rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add]; congr 1; omega
        omega
      calc (2 * n + 2 * n * (2 * n) * n) * (n + 3)
          ≤ 2 ^ (3 * r + 4) * 2 ^ (r + 3) := Nat.mul_le_mul hn_sum hn3
        _ = 2 ^ (4 * r + 7) := by rw [← Nat.pow_add]; congr 1; omega
    have hexp : 4 * r + 7 ≤ 32 * (r + 2) ^ 3 := by
      have hge : r + 2 ≤ (r + 2) ^ 3 := by
        rw [hr3_cube]
        have h1 : 1 ≤ r + 2 := by omega
        have h2 : 1 ≤ (r + 2) * (r + 2) := Nat.mul_pos h1 h1
        exact Nat.le_mul_of_pos_left (r + 2) h2
      omega
    exact Nat.le_trans h1 (Nat.le_trans h2 (htwo_pow_big _ hexp))
  have hvars : 2 * n * n ≤ 2 ^ (32 * (r + 2) ^ 3) := by
    have h1 : 2 * n * n ≤ 2 ^ (2 * r + 1) := by
      calc 2 * n * n ≤ 2 * 2 ^ r * 2 ^ r := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnr) hnr
        _ = 2 * (2 ^ r * 2 ^ r) := by ring
        _ = 2 * 2 ^ (2 * r) := by rw [← Nat.pow_add, show r + r = 2 * r by omega]
        _ = 2 ^ (2 * r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hexp : 2 * r + 1 ≤ 32 * (r + 2) ^ 3 := by
      have hge : r + 2 ≤ (r + 2) ^ 3 := by
        rw [hr3_cube]
        exact Nat.le_mul_of_pos_left (r + 2) (Nat.mul_pos (by omega) (by omega))
      omega
    exact Nat.le_trans h1 (htwo_pow_big _ hexp)
  have h2_le : 2 ≤ 2 ^ (32 * (r + 2) ^ 3) := by
    have hpos : 1 ≤ 32 * (r + 2) ^ 3 := by
      rw [hr3_cube]
      have h1 : 1 ≤ (r + 2) * (r + 2) * (r + 2) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      omega
    exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hpos)
  have hbase : resPolylogSystem.size πP + cnfSize (wphpSurplusCNF (2 * n) n) + 2 * n * n + 2 ≤
      4 * 2 ^ (32 * (r + 2) ^ 3) := by
    have hP : resPolylogSystem.size πP ≤ 2 ^ (32 * (r + 2) ^ 3) := hπP
    omega
  have hpow : (resPolylogSystem.size πP + cnfSize (wphpSurplusCNF (2 * n) n) + 2 * n * n + 2) ^ deg ≤
      4 ^ deg * 2 ^ (32 * deg * (r + 2) ^ 3) := by
    have h1 := Nat.pow_le_pow_left hbase deg
    rw [Nat.mul_pow, ← Nat.pow_mul] at h1
    have h2 : (32 * (r + 2) ^ 3) * deg = 32 * deg * (r + 2) ^ 3 := by ring
    rwa [h2] at h1
  have hupper : (resKSystem k).size πK ≤
      (c * 4 ^ deg) * 2 ^ (32 * deg * (r + 2) ^ 3) := by
    have hm := Nat.mul_le_mul_left c hpow
    rw [← Nat.mul_assoc] at hm
    exact Nat.le_trans hπK hm
  have hlower : (c * 4 ^ deg) * 2 ^ (32 * deg * (r + 2) ^ 3) < πK.symbolSize :=
    hLB n (le_refl n) πK
  exact absurd hupper (Nat.not_le_of_lt hlower)

/-- **Strict Polynomial-Simulation Hierarchy Separation `Res(k) ⊊_p Res(polylog n)`
(`resK_const_strictly_p_dominated_by_resPolylog`, `[propext, Quot.sound, Classical.choice]`):**
For every fixed `k : Nat`, `resPolylogSystem` polynomially simulates `resKSystem k`, whereas
`resKSystem k` cannot polynomially simulate `resPolylogSystem` (separated unconditionally by
`wphpSurplusCNF (2 * n) n`). -/
theorem resK_const_strictly_p_dominated_by_resPolylog (k : Nat) :
    StrictPSimulates resPolylogSystem (resKSystem k) :=
  ⟨resK_p_simulated_by_resPolylog k, resK_not_p_simulates_resPolylog k⟩

end PNP.QuasiPolyAC0FregeAndResPolylogWPHP
