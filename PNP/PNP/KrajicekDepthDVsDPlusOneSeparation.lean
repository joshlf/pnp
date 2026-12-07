/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekSipserAndDepthHierarchyCore
import PNP.AC0FregeDepthHierarchyLB
import PNP.RazRazborovWPHPDAGResLB
import PNP.RelativizedBussSi2VsTi2Separation
import PNP.RelativizedBussTi2VsSiSuccSeparation

/-!
# Krajíček (1994) Exponential `LK_d` Lower Bounds, Strict Depth Hierarchy, & Bounded-Arithmetic Bridges

This module establishes the core lower-bound, strict depth-hierarchy, and bounded-arithmetic
separation theorems for Jan Krajíček's bounded-depth propositional sequent calculus `LK_d`
(*Lower Bounds to the Size of Constant-Depth Propositional Proofs*, J. Symbolic Logic 59(1):73–86,
1994, `doi:10.2307/2275250`).

## Main Components

1. **Section 1 (Unconditional Exponential & Superpolynomial `LK_d` Lower Bounds):**
   - `lk_php_exponential_lower_bound`: for EVERY depth `d : Nat` (including `d = 0`) and all
     `n ≥ 4 ^ (5 ^ (max d 1 + 2))`, every `LKRefutation (phpCNF n) d` satisfies
     `2 ^ natRoot (5 ^ (max d 1 + 2)) n ≤ (24 * (cnfSize (phpCNF n) + (n + 1) * n + 2) ^ 2 + 1) * π.symbolSize`.
   - `lk_php_superpoly_lower_bound`: unconditional superpolynomial lower bound on `phpCNF n` for
     every fixed depth `d`.
   - `lk0_e3OrdXor_exponential_lower_bound`: exponential `LK_0` lower bound on the `2`-XOR-lifted
     ordering 3-CNF `krajicekLevel0CNF m`.
   - `lk0_wphp2n_subexp_lower_bound`: unconditional `2 ^ Ω(√n)` lower bound on `LK_0` refutations
     of `wphpCNF m n` (`m ≤ 2 * n`).

2. **Section 2 (Unconditional Strict Depth Hierarchy & Infinitely Many Exact `+1` Transitions):**
   - `lk0_strictly_below_lk1`: exact base-level separation `StrictPSimulates (lkSystem 1) (lkSystem 0)`
     on 3-CNFs (via `krajicekLevel0CNF` / `Res(1) ⊊_p Res(2)`).
   - `lk_strict_depth_separation`: for every `d : Nat`,
     `StrictPSimulates (lkSystem (sepTargetDepth d)) (lkSystem d) ∧ d < sepTargetDepth d`.
   - `lk_depthSepCNF_superpoly_lb`: explicit witness separation on the unsatisfiable CNF family
     `krajicekDepthCNF d N` (polynomial `LK_{sepTargetDepth d}` upper bound vs superpolynomial
     `LK_d` lower bound).
   - `lk_infinite_strict_depth_chain`, `lk_strictly_increasing_hierarchy`, and
     `no_fixed_depth_simulates_lk`: no fixed constant depth `d₀` polynomially simulates all `LK_d`.
   - `exists_consecutive_strict_of_gap`, `lk_infinitely_many_exact_d_vs_d_plus_one`, and
     `ac0Frege_infinitely_many_exact_d_vs_d_plus_one`: unconditional proof that for every `d : Nat`,
     there exists an exact consecutive step `r` with `d ≤ r < sepTargetDepth d` where
     `StrictPSimulates (lkSystem (r + 1)) (lkSystem r)` (and similarly for `ac0PKFregeSystem`).

3. **Section 3 (Bounded-Arithmetic Paris–Wilkie Bridges & Exact-Level Witnessing Hierarchy):**
   - `v0_unprovability_of_php_and_lk_lb`: packages the unconditional Paris–Wilkie translation
     `V⁰ → poly AC⁰-Frege` together with `IsEmpty (V0Proof [] [phpSigmaB0Form])` and the
     unconditional superpolynomial `LK_d` lower bound on `phpCNF n`.
   - `relativized_buss_exact_level_hierarchy`: exact level-by-level relativized bounded-arithmetic
     separation `S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)` for EVERY `i ≥ 1` (combining
     `RelativizedBussSi2VsTi2Separation` and `RelativizedBussTi2VsSiSuccSeparation`).
   - `ParisWilkieQuasipolyLKBridge` & `exp_lk_lb_implies_unprovable_under_pw_bridge`: explicit typed
     interface for quasipolynomial Paris–Wilkie compilation from a bounded-arithmetic theory into
     constant-depth `LK_d`, proving unconditionally that any theory admitting such a bridge on
     `phpCNF n` cannot prove PHP.

## Transparent Scope Notes

- **Unconditional vs. open `LK_d` vs `LK_{d+1}` on CNFs:** This module proves unconditionally:
  (i) exact `d = 0` vs `d = 1` separation on 3-CNFs (`lk0_strictly_below_lk1`);
  (ii) constructive separation `LK_d ⊊_p LK_{sepTargetDepth d}` for every `d : Nat` on explicit
  unsatisfiable CNFs (`lk_strict_depth_separation`, `lk_depthSepCNF_superpoly_lb`);
  (iii) infinitely many exact consecutive `+1` CNF separations `LK_r ⊊_p LK_{r+1}`
  (`lk_infinitely_many_exact_d_vs_d_plus_one`); and
  (iv) exact level-by-level separation `S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)` for every `i ≥ 1`
  (`relativized_buss_exact_level_hierarchy`).
  Establishing `StrictPSimulates (lkSystem (d + 1)) (lkSystem d)` on CNF tautologies for **every**
  individual `d ≥ 1` remains an open problem in propositional proof complexity and is not claimed.
- **Unconditional vs. interface-conditional arithmetic bridges:** The `V⁰` independence of PHP
  and the relativized `S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)` hierarchy are unconditional. The
  general quasipolynomial `S^i_2`/`T^i_2 → LK_d` unprovability transfer
  (`exp_lk_lb_implies_unprovable_under_pw_bridge`) is explicitly parameterized by
  `ParisWilkieQuasipolyLKBridge`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrajicekDepthDVsDPlusOneSeparation

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.BoundedDepthSequentLKCore
open PNP.SipserDepthTautologies
open PNP.SipserDepthPHPUpperBound
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore
open PNP.ResKSwitchingAndSeparations
open PNP.WeakPigeonholeResArbitraryM
open PNP.QuasiPolyAC0FregeAndResPolylogWPHP
open PNP.WeakPigeonholeComposition
open PNP.ParisWilkieWoodsHalvingCompiler
open PNP.TC0Frege
open PNP.BussPudlakLiarGame
open PNP.AC0FregePHPLowerBound
open PNP.AC0FregeDepthHierarchyLB
open PNP.AC0FregeTseitinSeparations
open PNP.RazRazborovWPHPDAGResLB
open PNP.KrajicekSipserAndDepthHierarchyCore

/-! ## Section 1: Unconditional Exponential & Superpolynomial `LK_d` Lower Bounds -/

private theorem php_lk_to_ac0_overhead_le (n : Nat) :
    24 * (cnfSize (phpCNF n) + (n + 1) * n + 2) ^ 2 + 1 ≤ 865 * (n + 2) ^ 6 := by
  have hcnf := cnfSize_phpCNF_le n
  have hvar : (n + 1) * n ≤ (n + 2) ^ 3 := by
    have h1 : (n + 1) * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (n + 2) * (n + 2) ≤ (n + 2) * (n + 2) * (n + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h3 : (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) := by
      rw [Nat.pow_succ, Nat.pow_two]
    omega
  have h2le : 2 ≤ (n + 2) ^ 3 := by
    have : 2 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hsum : cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 6 * (n + 2) ^ 3 := by omega
  have hsq : (cnfSize (phpCNF n) + (n + 1) * n + 2) ^ 2 ≤ (6 * (n + 2) ^ 3) ^ 2 :=
    Nat.pow_le_pow_left hsum 2
  have hexp : (6 * (n + 2) ^ 3) ^ 2 = 36 * (n + 2) ^ 6 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have h1le : 1 ≤ (n + 2) ^ 6 := Nat.one_le_pow 6 (n + 2) (by omega)
  omega

/-- **Unconditional Exponential `LK_d` Lower Bound for `phpCNF n`
(`lk_php_exponential_lower_bound`):**
for EVERY constant depth `d : Nat` (including `d = 0`), setting `d' := max d 1`,
`E := 5 ^ (d' + 2)`, and `N₀ := 4 ^ E`, every `LK_d` refutation `π` of `phpCNF n` for `n ≥ N₀`
satisfies `2 ^ (natRoot E n) ≤ (24 * (cnfSize (phpCNF n) + (n + 1) * n + 2) ^ 2 + 1) * π.symbolSize`
(hence `2 ^ Ω(n ^ (1 / 5 ^ (max d 1 + 2)))` symbol size). -/
theorem lk_php_exponential_lower_bound (d : Nat) :
    let d' := max d 1
    let E := 5 ^ (d' + 2)
    let N₀ := 4 ^ E
    ∀ (n : Nat), N₀ ≤ n → ∀ (π : LKRefutation (phpCNF n) d),
      4 ≤ natRoot E n ∧
      2 ^ (natRoot E n) ≤
        (24 * (cnfSize (phpCNF n) + (n + 1) * n + 2) ^ 2 + 1) * π.symbolSize := by
  intro d' E N₀ n hn π
  let πw : LKRefutation (phpCNF n) d' := lkRefutation_widen_depth (Nat.le_max_left d 1) π
  obtain ⟨πA, hπA⟩ := lk_to_ac0Frege_poly (Nat.le_max_right d 1) πw
  obtain ⟨h4, hlb⟩ := ac0_frege_php_exponential_lower_bound d' n hn πA
  exact ⟨h4, Nat.le_trans hlb hπA⟩

/-- **Unconditional Superpolynomial `LK_d` Lower Bound for `phpCNF n`
(`lk_php_superpoly_lower_bound`):**
for every fixed depth `d`, degree `k`, and constant `C`, there exists `n ≥ 2` such that every
depth-`d` `LK` refutation of `phpCNF n` has symbol size strictly greater than `C * (n + 2) ^ k`. -/
theorem lk_php_superpoly_lower_bound (d k C : Nat) :
    ∃ n : Nat, 2 ≤ n ∧ ∀ (π : LKRefutation (phpCNF n) d),
      C * (n + 2) ^ k < π.symbolSize := by
  let d' := max d 1
  obtain ⟨n, hn2, hlb⟩ := ac0_frege_php_superpoly_lower_bound d' (k + 6) (865 * (C + 1))
  refine ⟨n, hn2, fun π => ?_⟩
  let πw : LKRefutation (phpCNF n) d' := lkRefutation_widen_depth (Nat.le_max_left d 1) π
  obtain ⟨πA, hπA⟩ := lk_to_ac0Frege_poly (Nat.le_max_right d 1) πw
  have hgt := hlb πA
  have hov := php_lk_to_ac0_overhead_le n
  have hmul : πA.symbolSize ≤ 865 * (n + 2) ^ 6 * π.symbolSize :=
    Nat.le_trans hπA (Nat.mul_le_mul_right π.symbolSize hov)
  have hpow_eq : (n + 2) ^ (k + 6) = (n + 2) ^ 6 * (n + 2) ^ k := by
    rw [Nat.pow_add, Nat.mul_comm]
  have hstrict : 865 * (n + 2) ^ 6 * (C * (n + 2) ^ k) < 865 * (n + 2) ^ 6 * π.symbolSize := by
    have h1 : 865 * (n + 2) ^ 6 * (C * (n + 2) ^ k) ≤
        865 * (C + 1) * (n + 2) ^ (k + 6) := by
      rw [hpow_eq]
      have hC : C ≤ C + 1 := Nat.le_succ C
      calc 865 * (n + 2) ^ 6 * (C * (n + 2) ^ k)
          = 865 * C * ((n + 2) ^ 6 * (n + 2) ^ k) := by ac_rfl
        _ ≤ 865 * (C + 1) * ((n + 2) ^ 6 * (n + 2) ^ k) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 865 hC)
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le hgt hmul)
  exact Nat.lt_of_mul_lt_mul_left hstrict

/-- **Unconditional Exponential `LK_0` Lower Bound on `krajicekLevel0CNF m`
(`lk0_e3OrdXor_exponential_lower_bound`):**
for all `m ≥ 24 * (resKSwitchConst 1 1 + 1)`, every depth-`0` `LK` refutation `π` of
`krajicekLevel0CNF m` satisfies an exponential lower bound via `LK_0 → DAGRes → Res(1)`. -/
theorem lk0_e3OrdXor_exponential_lower_bound (m : Nat)
    (hm : 24 * (resKSwitchConst 1 1 + 1) ≤ m)
    (π : LKRefutation (krajicekLevel0CNF m) 0) :
    2 ^ (m / (24 * (resKSwitchConst 1 1 + 1))) <
      (2 * π.symbolSize) *
        (2 * cnfSize (krajicekLevel0CNF m) + 8 * (ordVarCount m * 2) + 2) + 1 := by
  obtain ⟨δ, _, hδ⟩ := lk0_to_dagRes_poly π
  let ρ : ResKProof 1 (e3OrdXorCNF m 1) := dagRes_to_res1_poly δ
  have hρ := dagRes_to_res1_poly_symbolSize δ
  have hlb := resK_lifted_pebbling_exp_lb 1 m hm ρ
  have hmul : δ.size * (2 * cnfSize (krajicekLevel0CNF m) + 8 * (ordVarCount m * 2) + 2) ≤
      (2 * π.symbolSize) * (2 * cnfSize (krajicekLevel0CNF m) + 8 * (ordVarCount m * 2) + 2) :=
    Nat.mul_le_mul_right _ hδ
  change ρ.symbolSize ≤
    δ.size * (2 * cnfSize (krajicekLevel0CNF m) + 8 * (ordVarCount m * 2) + 2) + 1 at hρ
  omega

/-- **Unconditional Subexponential `LK_0` Lower Bound on `WPHP(m, n)` (`m ≤ 2 * n`)
(`lk0_wphp2n_subexp_lower_bound`):**
for all sufficiently large `n` and all `m ≤ 2 * n`, every depth-`0` `LK` refutation of
`wphpCNF m n` satisfies `2 ^ ⌊√n⌋ < 110 * (n + 1) ^ 4 * π.symbolSize`. -/
theorem lk0_wphp2n_subexp_lower_bound :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ m : Nat, m ≤ 2 * n →
      ∀ π : LKRefutation (wphpCNF m n) 0,
        2 ^ natRoot 2 n < 110 * (n + 1) ^ 4 * π.symbolSize := by
  obtain ⟨N₀, hN₀⟩ := wphp_dagRes_subexp_lb_le2n
  refine ⟨N₀, fun n hn m hm π => ?_⟩
  obtain ⟨δ, _, hδ⟩ := lk0_to_dagRes_poly π
  have hlb := hN₀ n hn m hm δ
  have hmul : 55 * (n + 1) ^ 4 * δ.size ≤ 110 * (n + 1) ^ 4 * π.symbolSize := by
    have h1 := Nat.mul_le_mul_left (55 * (n + 1) ^ 4) hδ
    have heq : 55 * (n + 1) ^ 4 * (2 * π.symbolSize) = 110 * (n + 1) ^ 4 * π.symbolSize := by
      have h110 : 55 * 2 = 110 := by decide
      calc 55 * (n + 1) ^ 4 * (2 * π.symbolSize)
          = (55 * 2) * (n + 1) ^ 4 * π.symbolSize := by ac_rfl
        _ = 110 * (n + 1) ^ 4 * π.symbolSize := by rw [h110]
    omega
  omega

/-! ## Section 2: Strict `LK_d` Depth Hierarchy & Infinitely Many Exact `+1` Transitions -/

/-- **Unconditional Exact Base-Level Separation `LK_0 ⊊_p LK_1` (`lk0_strictly_below_lk1`):**
depth-`1` `LK` strictly `p`-simulates depth-`0` `LK` on unsatisfiable 3-CNFs (`krajicekLevel0CNF`). -/
theorem lk0_strictly_below_lk1 : StrictPSimulates (lkSystem 1) (lkSystem 0) := by
  refine ⟨lkSystem_p_simulates_of_le (Nat.zero_le 1), fun hsim => ?_⟩
  have h1 : PSimulates (resKSystem 1) (lkSystem 0) :=
    PSimulates.trans res1_p_simulates_dagRes dagRes_p_simulates_lk0
  have h2 : PSimulates (resKSystem 1) (lkSystem 1) := PSimulates.trans h1 hsim
  have h3 : PSimulates (resKSystem 1) (resKSystem 2) :=
    PSimulates.trans h2 (lk_p_simulates_resK 2 1 (Nat.le_refl 1))
  exact resK_not_p_simulates_succ 1 h3

/-- **Unconditional Arbitrary-Depth Strict Separation `LK_d ⊊_p LK_{sepTargetDepth d}`
(`lk_strict_depth_separation`):**
for EVERY depth `d : Nat`, `LK_{sepTargetDepth d}` strictly polynomially simulates `LK_d`
with `d < sepTargetDepth d = 4 * 5 ^ (d + 2) + 1`. -/
theorem lk_strict_depth_separation (d : Nat) :
    StrictPSimulates (lkSystem (sepTargetDepth d)) (lkSystem d) ∧ d < sepTargetDepth d := by
  have hlt := (lt_sepTargetDepth d).1
  have h101 := (lt_sepTargetDepth d).2
  refine ⟨⟨lkSystem_p_simulates_of_le (Nat.le_of_lt hlt), fun hsim => ?_⟩, hlt⟩
  cases d with
  | zero =>
      have h01 : PSimulates (lkSystem 0) (lkSystem 1) :=
        PSimulates.trans hsim (lkSystem_p_simulates_of_le (by omega))
      exact lk0_strictly_below_lk1.2 h01
  | succ d₀ =>
      have hd1 : 1 ≤ d₀ + 1 := Nat.succ_le_succ (Nat.zero_le d₀)
      have ht1 : 1 ≤ sepTargetDepth (d₀ + 1) := by omega
      have hA : PSimulates (ac0PKFregeSystem (d₀ + 1)) (lkSystem (d₀ + 1)) :=
        (lk_p_equiv_ac0PKFrege (d₀ + 1) hd1).2
      have hB : PSimulates (lkSystem (sepTargetDepth (d₀ + 1)))
          (ac0PKFregeSystem (sepTargetDepth (d₀ + 1))) :=
        (lk_p_equiv_ac0PKFrege (sepTargetDepth (d₀ + 1)) ht1).1
      have hAC0 : PSimulates (ac0PKFregeSystem (d₀ + 1))
          (ac0PKFregeSystem (sepTargetDepth (d₀ + 1))) :=
        PSimulates.trans (PSimulates.trans hA hsim) hB
      exact (ac0Frege_strict_depth_separation (d₀ + 1)).1.2 hAC0

private theorem poly_lt_two_pow_all (d A : Nat) :
    ∃ s₀ : Nat, ∀ s ≥ s₀, A * (s + 2) ^ d < 2 ^ s := by
  induction d generalizing A with
  | zero =>
      refine ⟨A + 1, fun s hs => ?_⟩
      rw [Nat.pow_zero, Nat.mul_one]
      have := Nat.lt_two_pow_self (n := s)
      omega
  | succ d ih =>
      obtain ⟨s₁, hs₁⟩ := ih (A * 2 ^ (d + 1) + 1)
      refine ⟨max (2 * s₁ + 8) 16, fun s hs => ?_⟩
      let h := s / 2
      have hh1 : s₁ ≤ h := by omega
      have hh2 : s + 2 ≤ 2 * (h + 2) := by omega
      have hpow_d : (s + 2) ^ d ≤ 2 ^ d * (h + 2) ^ d := by
        calc (s + 2) ^ d ≤ (2 * (h + 2)) ^ d := Nat.pow_le_pow_left hh2 d
          _ = 2 ^ d * (h + 2) ^ d := Nat.mul_pow 2 (h + 2) d
      have hlin : s + 2 ≤ 2 ^ h := by
        have hgrow : ∀ q : Nat, 4 ≤ q → 2 * q + 3 ≤ 2 ^ q := by
          intro q hq
          induction q with
          | zero => omega
          | succ q ihq =>
              by_cases hq4 : 4 ≤ q
              · have := ihq hq4; rw [Nat.pow_succ]; omega
              · have hq3 : q = 3 := by omega
                subst hq3; decide
        have := hgrow h (by omega); omega
      have hih := hs₁ h hh1
      have hmul1 : A * (s + 2) ^ (d + 1) ≤ (A * 2 ^ (d + 1) + 1) * (h + 2) ^ d * (s + 2) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]
        apply Nat.mul_le_mul_right (s + 2)
        calc A * (s + 2) ^ d ≤ A * (2 ^ d * (h + 2) ^ d) := Nat.mul_le_mul_left A hpow_d
          _ = (A * 2 ^ d) * (h + 2) ^ d := by rw [Nat.mul_assoc]
          _ ≤ (A * 2 ^ (d + 1) + 1) * (h + 2) ^ d := by
              apply Nat.mul_le_mul_right
              have : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ d)
              have := Nat.mul_le_mul_left A this
              omega
      have hmul2 : (A * 2 ^ (d + 1) + 1) * (h + 2) ^ d * (s + 2) < 2 ^ h * 2 ^ h :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hih (by omega))
          (Nat.mul_le_mul_left (2 ^ h) hlin)
      have h2h : 2 ^ h * 2 ^ h ≤ 2 ^ s := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.lt_of_le_of_lt hmul1 (Nat.lt_of_lt_of_le hmul2 h2h)

private theorem lk0_ub_poly_collapse (m R csz vsz sz : Nat)
    (hcnf : csz ≤ 1024 * (m + 2) ^ 3)
    (hvar : vsz ≤ 4 * (m + 2) ^ 2)
    (hsz : sz ≤
      (24 * (1024 * (m + 2) ^ 3 + 4 * (m + 2) ^ 2 + 2) ^ 2 + 1) *
      (200 * (R * (m + 2) ^ 5 + 1024 * (m + 2) ^ 3 + 2) ^ 4)) :
    sz + csz + vsz + 2 ≤ (25461601 * (200 * (R + 1026) ^ 4) + 1030) * (m + 2) ^ 26 := by
  have hm2 : 1 ≤ m + 2 := by omega
  have hpow : ∀ a b : Nat, a ≤ b → (m + 2) ^ a ≤ (m + 2) ^ b := fun _ _ h =>
    Nat.pow_le_pow_right hm2 h
  have h1 : 1024 * (m + 2) ^ 3 + 4 * (m + 2) ^ 2 + 2 ≤ 1030 * (m + 2) ^ 3 := by
    have ha := hpow 2 3 (by decide)
    have hb : 1 ≤ (m + 2) ^ 3 := Nat.one_le_pow 3 (m + 2) hm2
    omega
  have h1sq : 24 * (1024 * (m + 2) ^ 3 + 4 * (m + 2) ^ 2 + 2) ^ 2 + 1 ≤
      25461601 * (m + 2) ^ 6 := by
    have hp := Nat.pow_le_pow_left h1 2
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    have h1030 : (1030 : Nat) ^ 2 = 1060900 := by decide
    have h32 : 3 * 2 = 6 := by decide
    rw [h1030, h32] at hp
    have hb : 1 ≤ (m + 2) ^ 6 := Nat.one_le_pow 6 (m + 2) hm2
    omega
  have h2 : R * (m + 2) ^ 5 + 1024 * (m + 2) ^ 3 + 2 ≤ (R + 1026) * (m + 2) ^ 5 := by
    have ha := hpow 3 5 (by decide)
    have hb : 1 ≤ (m + 2) ^ 5 := Nat.one_le_pow 5 (m + 2) hm2
    rw [Nat.add_mul]; omega
  have h2q : 200 * (R * (m + 2) ^ 5 + 1024 * (m + 2) ^ 3 + 2) ^ 4 ≤
      200 * (R + 1026) ^ 4 * (m + 2) ^ 20 := by
    have hp := Nat.pow_le_pow_left h2 4
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    have h54 : 5 * 4 = 20 := by decide
    rw [h54] at hp
    have hmul200 := Nat.mul_le_mul_left 200 hp
    rwa [← Nat.mul_assoc] at hmul200
  have hprod : sz ≤ 25461601 * (200 * (R + 1026) ^ 4) * (m + 2) ^ 26 := by
    have hmul := Nat.mul_le_mul h1sq h2q
    have hr : 25461601 * (m + 2) ^ 6 * (200 * (R + 1026) ^ 4 * (m + 2) ^ 20) =
        25461601 * (200 * (R + 1026) ^ 4) * (m + 2) ^ 26 := by
      rw [Nat.mul_assoc 25461601, ← Nat.mul_assoc ((m + 2) ^ 6),
          Nat.mul_comm ((m + 2) ^ 6) (200 * (R + 1026) ^ 4),
          Nat.mul_assoc (200 * (R + 1026) ^ 4), ← Nat.mul_assoc 25461601,
          ← Nat.pow_add]
    rw [hr] at hmul
    exact Nat.le_trans hsz hmul
  have h3 : csz + vsz + 2 ≤ 1030 * (m + 2) ^ 26 := by
    have ha := hpow 3 26 (by decide)
    have hb := hpow 2 26 (by decide)
    have hc : 1 ≤ (m + 2) ^ 26 := Nat.one_le_pow 26 (m + 2) hm2
    omega
  rw [Nat.add_mul]
  omega

private theorem lk0_level0CNF_superpoly_lb_param (k C R B : Nat) (hB1 : 1 ≤ B)
    (hUB : ∀ m : Nat, 1 ≤ m →
      ∃ π : LKRefutation (krajicekLevel0CNF m) 1,
        π.symbolSize ≤
          (24 * (1024 * (m + 2) ^ 3 + 4 * (m + 2) ^ 2 + 2) ^ 2 + 1) *
          (200 * (R * (m + 2) ^ 5 + 1024 * (m + 2) ^ 3 + 2) ^ 4))
    (hLB : ∀ m : Nat, B ≤ m → ∀ π : LKRefutation (krajicekLevel0CNF m) 0,
      2 ^ (m / B) <
        (2 * π.symbolSize) *
          (2 * cnfSize (krajicekLevel0CNF m) + 8 * (ordVarCount m * 2) + 2) + 1) :
    ∃ m : Nat, 1 ≤ m ∧
      (krajicekLevel0CNF m).Unsatisfiable ∧
      ∃ πub : (lkSystem 1).Proof (krajicekLevel0CNF m),
        ∀ πlb : (lkSystem 0).Proof (krajicekLevel0CNF m),
          C * ((lkSystem 1).size πub + cnfSize (krajicekLevel0CNF m) +
            ordVarCount m * 2 + 2) ^ k < (lkSystem 0).size πlb := by
  let A_ub := 25461601 * (200 * (R + 1026) ^ 4) + 1030
  let A_ov := 2082
  let Kdeg := 26 * k + 3
  let C_eff := 2 * (C + 1) * A_ub ^ k * (A_ov + 1) * (B + 1) ^ Kdeg + 2
  obtain ⟨s₀, hs₀⟩ := poly_lt_two_pow_all Kdeg C_eff
  let s := max s₀ 1
  let m := B * s
  have hm1 : 1 ≤ m := Nat.mul_pos hB1 (by dsimp only [s]; omega)
  have hmB : B ≤ m := Nat.le_mul_of_pos_right B (by dsimp only [s]; omega)
  obtain ⟨πub, hπub⟩ := hUB m hm1
  refine ⟨m, hm1, krajicekLevel0CNF_unsat m hm1, πub, fun πlb => ?_⟩
  have hlb := hLB m hmB πlb
  have hdiv : m / B = s := Nat.mul_div_right s (by omega)
  rw [hdiv] at hlb
  have hub_le : (lkSystem 1).size πub + cnfSize (krajicekLevel0CNF m) + ordVarCount m * 2 + 2 ≤
      A_ub * (m + 2) ^ 26 :=
    lk0_ub_poly_collapse m R (cnfSize (krajicekLevel0CNF m)) (ordVarCount m * 2)
      ((lkSystem 1).size πub) (krajicekLevel0CNF_size_le m) (krajicekLevel0CNF_vars_le m) hπub
  have hov_le : 2 * cnfSize (krajicekLevel0CNF m) + 8 * (ordVarCount m * 2) + 2 ≤
      A_ov * (m + 2) ^ 3 := by
    have hcnf := krajicekLevel0CNF_size_le m
    have hvar := krajicekLevel0CNF_vars_le m
    have hm2_pos : 1 ≤ m + 2 := by omega
    have ha : (m + 2) ^ 2 ≤ (m + 2) ^ 3 := Nat.pow_le_pow_right hm2_pos (by decide)
    have hb : 1 ≤ (m + 2) ^ 3 := Nat.one_le_pow 3 (m + 2) hm2_pos
    dsimp only [A_ov]; omega
  by_contra hge
  have hle_lb : (lkSystem 0).size πlb ≤
      C * ((lkSystem 1).size πub + cnfSize (krajicekLevel0CNF m) + ordVarCount m * 2 + 2) ^ k := by
    omega
  have hpow_ub : ((lkSystem 1).size πub + cnfSize (krajicekLevel0CNF m) +
      ordVarCount m * 2 + 2) ^ k ≤ A_ub ^ k * (m + 2) ^ (26 * k) := by
    calc _ ≤ (A_ub * (m + 2) ^ 26) ^ k := Nat.pow_le_pow_left hub_le k
      _ = A_ub ^ k * ((m + 2) ^ 26) ^ k := Nat.mul_pow _ _ _
      _ = A_ub ^ k * (m + 2) ^ (26 * k) := by rw [← Nat.pow_mul]
  have hstep1 : (2 * πlb.symbolSize) *
      (2 * cnfSize (krajicekLevel0CNF m) + 8 * (ordVarCount m * 2) + 2) + 1 ≤
      2 * (C + 1) * A_ub ^ k * (A_ov + 1) * (m + 2) ^ Kdeg + 1 := by
    have h1 : 2 * πlb.symbolSize ≤ 2 * (C + 1) * A_ub ^ k * (m + 2) ^ (26 * k) := by
      have h0 : πlb.symbolSize ≤ (C + 1) * (A_ub ^ k * (m + 2) ^ (26 * k)) :=
        Nat.le_trans hle_lb (Nat.mul_le_mul (Nat.le_succ C) hpow_ub)
      have h2 := Nat.mul_le_mul_left 2 h0
      calc 2 * πlb.symbolSize ≤ 2 * ((C + 1) * (A_ub ^ k * (m + 2) ^ (26 * k))) := h2
        _ = 2 * (C + 1) * A_ub ^ k * (m + 2) ^ (26 * k) := by ac_rfl
    have h2 : 2 * cnfSize (krajicekLevel0CNF m) + 8 * (ordVarCount m * 2) + 2 ≤
        (A_ov + 1) * (m + 2) ^ 3 := by
      have := Nat.mul_le_mul_right ((m + 2) ^ 3) (Nat.le_succ A_ov)
      omega
    have hmul := Nat.mul_le_mul h1 h2
    have hr : 2 * (C + 1) * A_ub ^ k * (m + 2) ^ (26 * k) * ((A_ov + 1) * (m + 2) ^ 3) =
        2 * (C + 1) * A_ub ^ k * (A_ov + 1) * (m + 2) ^ Kdeg := by
      dsimp only [Kdeg]
      calc _ = 2 * (C + 1) * A_ub ^ k * (A_ov + 1) * ((m + 2) ^ (26 * k) * (m + 2) ^ 3) := by
            ac_rfl
        _ = _ := by rw [← Nat.pow_add]
    omega
  have hm_s : (m + 2) ^ Kdeg ≤ (B + 1) ^ Kdeg * (s + 2) ^ Kdeg := by
    have hms : m + 2 ≤ (B + 1) * (s + 2) := by
      dsimp only [m]
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
    calc (m + 2) ^ Kdeg ≤ ((B + 1) * (s + 2)) ^ Kdeg := Nat.pow_le_pow_left hms Kdeg
      _ = (B + 1) ^ Kdeg * (s + 2) ^ Kdeg := Nat.mul_pow _ _ _
  have hstep2 : 2 * (C + 1) * A_ub ^ k * (A_ov + 1) * (m + 2) ^ Kdeg + 1 ≤
      C_eff * (s + 2) ^ Kdeg := by
    have hmul := Nat.mul_le_mul_left (2 * (C + 1) * A_ub ^ k * (A_ov + 1)) hm_s
    have hpos : 1 ≤ (s + 2) ^ Kdeg := Nat.one_le_pow Kdeg (s + 2) (by omega)
    have hC : C_eff * (s + 2) ^ Kdeg =
        2 * (C + 1) * A_ub ^ k * (A_ov + 1) * (B + 1) ^ Kdeg * (s + 2) ^ Kdeg +
          2 * (s + 2) ^ Kdeg := by
      dsimp only [C_eff]; rw [Nat.add_mul]
    rw [← Nat.mul_assoc] at hmul
    omega
  have hs_dom : C_eff * (s + 2) ^ Kdeg < 2 ^ s := hs₀ s (Nat.le_max_left _ _)
  omega

/-- **Explicit Witness Family Separation on `krajicekLevel0CNF m` (`LK_0` vs `LK_1`)
(`lk0_level0CNF_superpoly_lb`):**
for every polynomial degree `k` and constant `C`, there exists `m ≥ 1` such that
`krajicekLevel0CNF m` is genuinely unsatisfiable, admits a polynomial-size `LK_1` refutation
`πub`, and every depth-`0` `LK` refutation `πlb` satisfies
`C * ((lkSystem 1).size πub + cnfSize (krajicekLevel0CNF m) + ordVarCount m * 2 + 2) ^ k < (lkSystem 0).size πlb`. -/
theorem lk0_level0CNF_superpoly_lb (k C : Nat) :
    ∃ m : Nat, 1 ≤ m ∧
      (krajicekLevel0CNF m).Unsatisfiable ∧
      ∃ πub : (lkSystem 1).Proof (krajicekLevel0CNF m),
        ∀ πlb : (lkSystem 0).Proof (krajicekLevel0CNF m),
          C * ((lkSystem 1).size πub + cnfSize (krajicekLevel0CNF m) +
            ordVarCount m * 2 + 2) ^ k < (lkSystem 0).size πlb :=
  lk0_level0CNF_superpoly_lb_param k C (resKSuccRefutConst 1) (24 * (resKSwitchConst 1 1 + 1))
    (by omega) krajicekLevel0CNF_lk1_poly_ub lk0_e3OrdXor_exponential_lower_bound

/-- **Explicit Witness Family Separation on `krajicekDepthCNF d N` (`d ≥ 1`)
(`lk_depthSepCNF_superpoly_lb`):**
for every depth `d ≥ 1`, degree `k`, and constant `C`, there exists `N` such that
`krajicekDepthCNF d N` is unsatisfiable, admits a depth-`sepTargetDepth d` `LK` refutation of
polynomial size `≤ 2 ^ 80 * (N + 2) ^ 3`, and every depth-`d` `LK` refutation has size strictly
exceeding `C * (size πub + cnfSize + varCount + 2) ^ k`. -/
theorem lk_depthSepCNF_superpoly_lb (d : Nat) (hd1 : 1 ≤ d) (k C : Nat) :
    ∃ N : Nat,
      (krajicekDepthCNF d N).Unsatisfiable ∧
      ∃ πub : (lkSystem (sepTargetDepth d)).Proof (krajicekDepthCNF d N),
        (lkSystem (sepTargetDepth d)).size πub ≤ 2 ^ 80 * (N + 2) ^ 3 ∧
        ∀ πlb : (lkSystem d).Proof (krajicekDepthCNF d N),
          C * ((lkSystem (sepTargetDepth d)).size πub +
            cnfSize (krajicekDepthCNF d N) + depthSepVarCount d N + 2) ^ k <
            (lkSystem d).size πlb := by
  let K' := 3 * k + 2
  let C' := 2 ^ (81 * k + 13) * (C + 1)
  obtain ⟨N, hunsat, πAub, hAub, hAlb⟩ := ac0Frege_depthSepCNF_superpoly_lb d K' C'
  obtain ⟨πub, hπub⟩ := krajicekDepthCNF_lkSystem_poly_ub d N
  refine ⟨N, hunsat, πub, hπub, fun πlb => ?_⟩
  obtain ⟨πAlb, hπAlb⟩ := lk_to_ac0Frege_poly hd1 πlb
  have hgt := hAlb πAlb
  obtain ⟨hc, hv⟩ := depthSepCNF_size_poly d N
  have hN2 : 1 ≤ N + 2 := by omega
  have hsum_ub : (lkSystem (sepTargetDepth d)).size πub + cnfSize (krajicekDepthCNF d N) +
      depthSepVarCount d N + 2 ≤ 2 ^ 81 * (N + 2) ^ 3 := by
    have h1 : 5 * N + 29 ≤ 15 * (N + 2) := by omega
    have h2 : (N + 2) ≤ (N + 2) ^ 3 := by
      calc N + 2 = (N + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (N + 2) ^ 3 := Nat.pow_le_pow_right hN2 (by decide)
    have h81 : 2 ^ 81 = 2 ^ 80 + 2 ^ 80 := by decide
    have h15 : 15 ≤ 2 ^ 80 := by decide
    have h15p : 15 * (N + 2) ≤ 2 ^ 80 * (N + 2) ^ 3 := Nat.mul_le_mul h15 h2
    change (lkSystem (sepTargetDepth d)).size πub + cnfSize (depthSepCNF d N) +
      depthSepVarCount d N + 2 ≤ 2 ^ 81 * (N + 2) ^ 3
    omega
  have hpow_ub : ((lkSystem (sepTargetDepth d)).size πub + cnfSize (krajicekDepthCNF d N) +
      depthSepVarCount d N + 2) ^ k ≤ 2 ^ (81 * k) * (N + 2) ^ (3 * k) := by
    calc _ ≤ (2 ^ 81 * (N + 2) ^ 3) ^ k := Nat.pow_le_pow_left hsum_ub k
      _ = (2 ^ 81) ^ k * ((N + 2) ^ 3) ^ k := Nat.mul_pow _ _ _
      _ = 2 ^ (81 * k) * (N + 2) ^ (3 * k) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
  have hov_lb : 24 * (cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2) ^ 2 + 1 ≤
      2 ^ 13 * (N + 2) ^ 2 := by
    have h1 : cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2 ≤ 15 * (N + 2) := by omega
    have h2 : (cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2) ^ 2 ≤
        (15 * (N + 2)) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (15 * (N + 2)) ^ 2 = 225 * (N + 2) ^ 2 := by rw [Nat.mul_pow]
    have hsq1 : 1 ≤ (N + 2) ^ 2 := Nat.one_le_pow 2 (N + 2) hN2
    omega
  have hAlb_le : (ac0PKFregeSystem d).size πAlb ≤ 2 ^ 13 * (N + 2) ^ 2 * (lkSystem d).size πlb :=
    Nat.le_trans hπAlb (Nat.mul_le_mul_right _ hov_lb)
  have hbase_ge : N + 2 ≤ (ac0PKFregeSystem (sepTargetDepth d)).size πAub +
      cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2 := by
    have hvar_ge : N ≤ depthSepVarCount d N := by dsimp only [depthSepVarCount]; omega
    omega
  have hpow_ge : (N + 2) ^ K' ≤ ((ac0PKFregeSystem (sepTargetDepth d)).size πAub +
      cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2) ^ K' :=
    Nat.pow_le_pow_left hbase_ge K'
  have hmul_lt : 2 ^ 13 * (N + 2) ^ 2 *
      (C * ((lkSystem (sepTargetDepth d)).size πub + cnfSize (krajicekDepthCNF d N) +
        depthSepVarCount d N + 2) ^ k) <
      2 ^ 13 * (N + 2) ^ 2 * (lkSystem d).size πlb := by
    have hstep1 : 2 ^ 13 * (N + 2) ^ 2 *
        (C * ((lkSystem (sepTargetDepth d)).size πub + cnfSize (krajicekDepthCNF d N) +
          depthSepVarCount d N + 2) ^ k) ≤ C' * (N + 2) ^ K' := by
      have hle1 : C * ((lkSystem (sepTargetDepth d)).size πub + cnfSize (krajicekDepthCNF d N) +
          depthSepVarCount d N + 2) ^ k ≤
          (C + 1) * (2 ^ (81 * k) * (N + 2) ^ (3 * k)) :=
        Nat.mul_le_mul (Nat.le_succ C) hpow_ub
      have hle2 := Nat.mul_le_mul_left (2 ^ 13 * (N + 2) ^ 2) hle1
      have heq : 2 ^ 13 * (N + 2) ^ 2 * ((C + 1) * (2 ^ (81 * k) * (N + 2) ^ (3 * k))) =
          C' * (N + 2) ^ K' := by
        dsimp only [C', K']
        calc 2 ^ 13 * (N + 2) ^ 2 * ((C + 1) * (2 ^ (81 * k) * (N + 2) ^ (3 * k)))
            = (2 ^ (81 * k) * 2 ^ 13) * (C + 1) * ((N + 2) ^ (3 * k) * (N + 2) ^ 2) := by ac_rfl
          _ = 2 ^ (81 * k + 13) * (C + 1) * (N + 2) ^ (3 * k + 2) := by
              rw [← Nat.pow_add, ← Nat.pow_add]
      omega
    have hstep2 : C' * (N + 2) ^ K' ≤ C' * ((ac0PKFregeSystem (sepTargetDepth d)).size πAub +
        cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2) ^ K' :=
      Nat.mul_le_mul_left C' hpow_ge
    exact Nat.lt_of_le_of_lt (Nat.le_trans hstep1 hstep2) (Nat.lt_of_lt_of_le hgt hAlb_le)
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-- **Infinite Strictly Increasing `LK_d` Depth Chain (`lk_infinite_strict_depth_chain`):**
at every index `i : Nat`, `LK_{depthChain (i + 1)}` strictly polynomially simulates
`LK_{depthChain i}`. -/
theorem lk_infinite_strict_depth_chain (i : Nat) :
    StrictPSimulates (lkSystem (depthChain (i + 1))) (lkSystem (depthChain i)) ∧
    depthChain i < depthChain (i + 1) :=
  lk_strict_depth_separation (depthChain i)

/-- **Strict Transitive Ordering of `LK_{depthChain i}` (`lk_strictly_increasing_hierarchy`):**
for all `i < j`, `LK_{depthChain j}` strictly polynomially simulates `LK_{depthChain i}`. -/
theorem lk_strictly_increasing_hierarchy {i j : Nat} (hij : i < j) :
    StrictPSimulates (lkSystem (depthChain j)) (lkSystem (depthChain i)) := by
  have hlt : depthChain i < depthChain j := depthChain_strictMono hij
  refine ⟨lkSystem_p_simulates_of_le (Nat.le_of_lt hlt), fun hsim => ?_⟩
  have hstep : depthChain (i + 1) ≤ depthChain j := by
    by_cases heq : i + 1 = j
    · subst heq; exact Nat.le_refl _
    · exact Nat.le_of_lt (depthChain_strictMono (by omega))
  have hcontra : PSimulates (lkSystem (depthChain i)) (lkSystem (depthChain (i + 1))) :=
    PSimulates.trans hsim (lkSystem_p_simulates_of_le hstep)
  exact (lk_infinite_strict_depth_chain i).1.2 hcontra

/-- **No Fixed Constant Depth `d₀` Polynomially Simulates All `LK_d`
(`no_fixed_depth_simulates_lk`):**
for every depth `d` there exists `d' > d` with `LK_d ⊊_p LK_{d'}`, and consequently no single
bounded-depth sequent calculus `LK_{d₀}` polynomially simulates the union `⋃_d LK_d`. -/
theorem no_fixed_depth_simulates_lk :
    (∀ d : Nat, ∃ d' : Nat, d < d' ∧ StrictPSimulates (lkSystem d') (lkSystem d)) ∧
    ¬ ∃ d₀ : Nat, ∀ d : Nat, PSimulates (lkSystem d₀) (lkSystem d) := by
  refine ⟨fun d => ⟨sepTargetDepth d, (lk_strict_depth_separation d).2,
    (lk_strict_depth_separation d).1⟩, ?_⟩
  rintro ⟨d₀, hall⟩
  exact (lk_strict_depth_separation d₀).1.2 (hall (sepTargetDepth d₀))

/-- Reflexivity of `PSimulates` on any `CNFProofSystem`. -/
theorem pSimulates_refl_loc (S : CNFProofSystem) : PSimulates S S :=
  ⟨1, 1, fun {n cnf} π => ⟨π, by
    rw [Nat.one_mul, Nat.pow_one]
    omega⟩⟩

/-- **Finite-Interval Consecutive Separation Lemma (`exists_consecutive_strict_of_gap`):**
for any monotone sequence of proof systems `S : Nat → CNFProofSystem` (`a ≤ b → S a ≤_p S b`),
if `d < d'` and `¬ PSimulates (S d) (S d')`, then there exists an exact consecutive step `r`
with `d ≤ r < d'` such that `StrictPSimulates (S (r + 1)) (S r)`. -/
theorem exists_consecutive_strict_of_gap (S : Nat → CNFProofSystem)
    (hmono : ∀ a b : Nat, a ≤ b → PSimulates (S b) (S a))
    {d d' : Nat} (hlt : d < d') (hnot : ¬ PSimulates (S d) (S d')) :
    ∃ r : Nat, d ≤ r ∧ r < d' ∧ StrictPSimulates (S (r + 1)) (S r) := by
  by_contra hno
  have hall : ∀ r : Nat, d ≤ r → r < d' → PSimulates (S r) (S (r + 1)) := by
    intro r hdr hrd
    by_contra hnr
    exact hno ⟨r, hdr, hrd, hmono r (r + 1) (Nat.le_succ r), hnr⟩
  have hchain : ∀ m : Nat, d + m ≤ d' → PSimulates (S d) (S (d + m)) := by
    intro m
    induction m with
    | zero => intro _; simpa using pSimulates_refl_loc (S d)
    | succ m ih =>
        intro hm
        have h1 : PSimulates (S d) (S (d + m)) := ih (by omega)
        have h2 : PSimulates (S (d + m)) (S (d + m + 1)) := hall (d + m) (by omega) (by omega)
        simpa [Nat.add_assoc] using PSimulates.trans h1 h2
  have hsim : PSimulates (S d) (S d') := by
    have h := hchain (d' - d) (by omega)
    rwa [show d + (d' - d) = d' by omega] at h
  exact hnot hsim

/-- **Infinitely Many Exact Consecutive `LK_r ⊊_p LK_{r+1}` Separations on CNFs
(`lk_infinitely_many_exact_d_vs_d_plus_one`):**
for every depth `d : Nat`, there exists an exact consecutive level `r` in `[d, sepTargetDepth d)`
such that `StrictPSimulates (lkSystem (r + 1)) (lkSystem r)`. -/
theorem lk_infinitely_many_exact_d_vs_d_plus_one (d : Nat) :
    ∃ r : Nat, d ≤ r ∧ r < sepTargetDepth d ∧
      StrictPSimulates (lkSystem (r + 1)) (lkSystem r) :=
  exists_consecutive_strict_of_gap lkSystem (fun _ _ h => lkSystem_p_simulates_of_le h)
    (lk_strict_depth_separation d).2 (lk_strict_depth_separation d).1.2

/-- **Infinitely Many Exact Consecutive `AC⁰_r`-Frege `⊊_p AC⁰_{r+1}`-Frege Separations on CNFs
(`ac0Frege_infinitely_many_exact_d_vs_d_plus_one`):**
for every depth `d : Nat`, there exists an exact consecutive level `r` in `[d, sepTargetDepth d)`
such that `StrictPSimulates (ac0PKFregeSystem (r + 1)) (ac0PKFregeSystem r)`. -/
theorem ac0Frege_infinitely_many_exact_d_vs_d_plus_one (d : Nat) :
    ∃ r : Nat, d ≤ r ∧ r < sepTargetDepth d ∧
      StrictPSimulates (ac0PKFregeSystem (r + 1)) (ac0PKFregeSystem r) :=
  exists_consecutive_strict_of_gap ac0PKFregeSystem
    (fun _ _ h => ⟨1, 1, fun π =>
      ⟨{ π with depth_le := Nat.le_trans π.depth_le h }, by
        dsimp only [ac0PKFregeSystem, AC0FregeDerivation.symbolSize]
        rw [Nat.one_mul, Nat.pow_one]; omega⟩⟩)
    (ac0Frege_strict_depth_separation d).2 (ac0Frege_strict_depth_separation d).1.2

/-! ## Section 3: Bounded-Arithmetic Paris–Wilkie Bridges & Exact-Level Witnessing Hierarchy -/

/-- **Unconditional `V⁰` Independence of PHP Paired with `LK_d` Superpolynomial Lower Bounds
(`v0_unprovability_of_php_and_lk_lb`):**
packages the unconditional Paris–Wilkie translation `V⁰ → poly AC⁰-Frege`, the unconditional
unprovability `IsEmpty (V0Proof [] [phpSigmaB0Form])`, and the unconditional superpolynomial
`LK_d` lower bound on `phpCNF n`. -/
theorem v0_unprovability_of_php_and_lk_lb :
    (∀ {Γ Δ : List SigmaB0Form}, V0Proof Γ Δ →
      ∃ d k : Nat, ∀ n : Nat,
        ∃ D : AC0FregeDerivation ([] : PigeonholeTreeResolution.CNF n) d
            (pwSequent n (fun _ => 0) Γ Δ),
          D.symbolSize ≤ (n + 2) ^ k) ∧
    IsEmpty (V0Proof [] [phpSigmaB0Form]) ∧
    (∀ d k C : Nat, ∃ n : Nat, 2 ≤ n ∧ ∀ π : LKRefutation (phpCNF n) d,
      C * (n + 2) ^ k < π.symbolSize) :=
  ⟨fun π => paris_wilkie_v0_proof_to_ac0_frege π,
   v0_cannot_prove_php,
   fun d k C => lk_php_superpoly_lower_bound d k C⟩

/-- **Unconditional Exact-Level Relativized Bounded-Arithmetic Separation
(`relativized_buss_exact_level_hierarchy`):**
for EVERY level `i ≥ 1`, combines `RelativizedBussSi2VsTi2Separation` and
`RelativizedBussTi2VsSiSuccSeparation` to establish the exact strict separation
`S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)` via the relativized Sipser witnessing formulas
`maxSipserForm i` and `bbPiSipserForm i`. -/
theorem relativized_buss_exact_level_hierarchy {i : Nat} (hi : 1 ≤ i) :
    ((∀ {ctx : Nat} {Γ Δ : List (PNP.RelativizedBoundedArithmetic.RelBussForm ctx)},
        Nonempty (PNP.BussHierarchyArbitraryLevel.FullS2iProof i Γ Δ) →
        Nonempty (PNP.BussHierarchyArbitraryLevel.FullT2iProof i Γ Δ)) ∧
      Nonempty (PNP.BussHierarchyArbitraryLevel.FullT2iProof i []
        [PNP.RelativizedSipserCollapseCore.maxSipserForm i]) ∧
      ¬ Nonempty (PNP.BussHierarchyArbitraryLevel.FullS2iProof i []
        [PNP.RelativizedSipserCollapseCore.maxSipserForm i])) ∧
    ((∀ {ctx : Nat} {Γ Δ : List (PNP.RelativizedBoundedArithmetic.RelBussForm ctx)},
        Nonempty (PNP.BussHierarchyArbitraryLevel.FullT2iProof i Γ Δ) →
        Nonempty (PNP.BussHierarchyArbitraryLevel.FullS2iProof (i + 1) Γ Δ)) ∧
      Nonempty (PNP.BussHierarchyArbitraryLevel.FullS2iProof (i + 1) []
        [PNP.RelativizedSipserCollapseCore.bbPiSipserForm i]) ∧
      ¬ Nonempty (PNP.BussHierarchyArbitraryLevel.FullT2iProof i []
        [PNP.RelativizedSipserCollapseCore.bbPiSipserForm i])) :=
  ⟨RelativizedBussSi2VsTi2Separation.s2i_strictly_below_t2i_alpha hi,
   RelativizedBussTi2VsSiSuccSeparation.t2i_strictly_below_s2i_succ_alpha hi⟩

/-- **Explicit Paris–Wilkie Quasipolynomial `LK_d` Translation Interface
(`ParisWilkieQuasipolyLKBridge`):**
packages the hypothesis that a proof `TheoryProof` in a bounded-arithmetic theory (such as
`S^i_2(α)` or `T^i_2(α)`) translates into constant-depth `LK_depth` refutations of the CNF family
`F n` having quasipolynomial symbol size `≤ 2 ^ (coeff * (ceilLog2 n + 2) ^ deg)` for all
`n ≥ threshold`. Kept as an explicit typed structure so conditional arithmetic transfers are
strictly separated from unconditional theorems. -/
structure ParisWilkieQuasipolyLKBridge (TheoryProof : Prop)
    (varCount : Nat → Nat) (F : ∀ n, CNF (varCount n)) : Type where
  -- Constant logical depth `d` of the translated `LK_d` refutations.
  depth : Nat
  -- Leading multiplicative constant in the quasipolynomial exponent.
  coeff : Nat
  -- Polylogarithmic exponent degree `deg` in `2 ^ (coeff * (ceilLog2 n + 2) ^ deg)`.
  deg : Nat
  -- Threshold scale `n₀` above which the translation bound holds.
  threshold : Nat
  -- Translation map producing quasipolynomial-size `LK_depth` refutations from `TheoryProof`.
  translate : TheoryProof → ∀ n : Nat, threshold ≤ n →
    ∃ π : LKRefutation (F n) depth,
      π.symbolSize ≤ 2 ^ (coeff * (ceilLog2 n + 2) ^ deg)

private theorem poly_lt_two_pow_eventually (C deg : Nat) :
    ∃ s : Nat, 4 ≤ s ∧ C * (s + 2) ^ deg < 2 ^ s := by
  obtain ⟨s₀, hs₀⟩ := poly_lt_two_pow_all deg C
  exact ⟨max s₀ 4, Nat.le_max_right _ _, hs₀ (max s₀ 4) (Nat.le_max_left _ _)⟩

/-- **Unconditional Independence Transfer Under `ParisWilkieQuasipolyLKBridge`
(`exp_lk_lb_implies_unprovable_under_pw_bridge`):**
if a bounded-arithmetic theory admits a `ParisWilkieQuasipolyLKBridge` translating its proofs of
PHP into constant-depth quasipolynomial-size `LK_d` refutations of `phpCNF n`, then PHP is
unprovable in that theory (`¬ TheoryProof`). -/
theorem exp_lk_lb_implies_unprovable_under_pw_bridge {TheoryProof : Prop}
    (bridge : ParisWilkieQuasipolyLKBridge TheoryProof (fun n => (n + 1) * n) phpCNF) :
    ¬ TheoryProof := by
  intro hT
  let d' := max bridge.depth 1
  let E := 5 ^ (d' + 2)
  have hE1 : 1 ≤ E := Nat.pow_pos (show 0 < 5 by decide)
  let Ctot := 6 * E + 22 + bridge.coeff * E ^ bridge.deg + 1
  let Cbig := Ctot + bridge.threshold
  obtain ⟨t, ht4, htdom⟩ := poly_lt_two_pow_eventually Cbig (bridge.deg + 1)
  let n := 2 ^ (E * t)
  have hn_pow : (2 ^ t) ^ E = n := by
    dsimp only [n]; rw [← Nat.pow_mul, Nat.mul_comm]
  have hroot_ge : 2 ^ t ≤ natRoot E n :=
    natRoot_ge_of_pow_le hE1 (Nat.le_of_eq hn_pow)
  have hN0_le : 4 ^ E ≤ n := by
    have h4 : 4 ≤ 2 ^ t := by
      have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [← hn_pow]
    exact Nat.pow_le_pow_left h4 E
  have hthr_le : bridge.threshold ≤ n := by
    have h1 : bridge.threshold ≤ Cbig := by dsimp only [Cbig]; omega
    have h2 : Cbig ≤ Cbig * (t + 2) ^ (bridge.deg + 1) :=
      Nat.le_mul_of_pos_right Cbig (Nat.pow_pos (by omega))
    have h3 : 2 ^ t ≤ 2 ^ (E * t) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left t hE1)
    dsimp only [n]; omega
  obtain ⟨π, hπ_ub⟩ := bridge.translate hT n hthr_le
  obtain ⟨_, hlb⟩ := lk_php_exponential_lower_bound bridge.depth n hN0_le π
  have hov := php_lk_to_ac0_overhead_le n
  have hov2 : 865 * (n + 2) ^ 6 ≤ 2 ^ (6 * E * t + 22) := by
    have hn1 : 1 ≤ n := Nat.one_le_pow _ 2 (by decide)
    have hn2 : n + 2 ≤ 4 * n := by omega
    have h6 : (n + 2) ^ 6 ≤ (4 * n) ^ 6 := Nat.pow_le_pow_left hn2 6
    have h46 : (4 * n) ^ 6 = 4096 * n ^ 6 := by rw [Nat.mul_pow]
    have h865 : 865 * 4096 ≤ 2 ^ 22 := by decide
    have hn6 : n ^ 6 = 2 ^ (6 * E * t) := by
      dsimp only [n]
      rw [← Nat.pow_mul]
      congr 1; ac_rfl
    calc 865 * (n + 2) ^ 6
        ≤ 865 * (4096 * n ^ 6) := by rw [← h46]; exact Nat.mul_le_mul_left 865 h6
      _ = (865 * 4096) * 2 ^ (6 * E * t) := by rw [← Nat.mul_assoc, hn6]
      _ ≤ 2 ^ 22 * 2 ^ (6 * E * t) := Nat.mul_le_mul_right _ h865
      _ = 2 ^ (6 * E * t + 22) := by rw [← Nat.pow_add, Nat.add_comm]
  have hcl : ceilLog2 n = E * t := ceilLog2_two_pow (E * t)
  have hprod : (24 * (cnfSize (phpCNF n) + (n + 1) * n + 2) ^ 2 + 1) * π.symbolSize ≤
      2 ^ (6 * E * t + 22 + bridge.coeff * (E * t + 2) ^ bridge.deg) := by
    have h1 := Nat.mul_le_mul (Nat.le_trans hov hov2) hπ_ub
    rw [hcl, ← Nat.pow_add] at h1
    exact h1
  have hexp_lt : 6 * E * t + 22 + bridge.coeff * (E * t + 2) ^ bridge.deg < 2 ^ t := by
    have hEt : E * t + 2 ≤ E * (t + 2) := by
      rw [Nat.mul_add]; omega
    have hpowE : (E * t + 2) ^ bridge.deg ≤ E ^ bridge.deg * (t + 2) ^ bridge.deg := by
      calc (E * t + 2) ^ bridge.deg ≤ (E * (t + 2)) ^ bridge.deg := Nat.pow_le_pow_left hEt _
        _ = E ^ bridge.deg * (t + 2) ^ bridge.deg := Nat.mul_pow E (t + 2) _
    have htd : (t + 2) ^ bridge.deg ≤ (t + 2) ^ (bridge.deg + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have ht1 : t ≤ (t + 2) ^ (bridge.deg + 1) := by
      calc t ≤ (t + 2) ^ 1 := by rw [Nat.pow_one]; omega
        _ ≤ (t + 2) ^ (bridge.deg + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1pow : 1 ≤ (t + 2) ^ (bridge.deg + 1) := Nat.one_le_pow _ _ (by omega)
    have hpart1 : 6 * E * t + 22 ≤ (6 * E + 22) * (t + 2) ^ (bridge.deg + 1) := by
      have ha : 6 * E * t ≤ (6 * E) * (t + 2) ^ (bridge.deg + 1) :=
        Nat.mul_le_mul_left (6 * E) ht1
      have hb : 22 ≤ 22 * (t + 2) ^ (bridge.deg + 1) := by omega
      rw [Nat.add_mul]; omega
    have hpart2 : bridge.coeff * (E * t + 2) ^ bridge.deg ≤
        (bridge.coeff * E ^ bridge.deg) * (t + 2) ^ (bridge.deg + 1) := by
      calc bridge.coeff * (E * t + 2) ^ bridge.deg
          ≤ bridge.coeff * (E ^ bridge.deg * (t + 2) ^ bridge.deg) :=
              Nat.mul_le_mul_left _ hpowE
        _ = (bridge.coeff * E ^ bridge.deg) * (t + 2) ^ bridge.deg := by rw [Nat.mul_assoc]
        _ ≤ (bridge.coeff * E ^ bridge.deg) * (t + 2) ^ (bridge.deg + 1) :=
              Nat.mul_le_mul_left _ htd
    have hsum_le : 6 * E * t + 22 + bridge.coeff * (E * t + 2) ^ bridge.deg ≤
        Cbig * (t + 2) ^ (bridge.deg + 1) := by
      have hC : 6 * E + 22 + bridge.coeff * E ^ bridge.deg ≤ Cbig := by
        dsimp only [Cbig, Ctot]; omega
      have := Nat.mul_le_mul_right ((t + 2) ^ (bridge.deg + 1)) hC
      rw [Nat.add_mul] at this
      omega
    exact Nat.lt_of_le_of_lt hsum_le htdom
  have h2lt : 2 ^ (6 * E * t + 22 + bridge.coeff * (E * t + 2) ^ bridge.deg) < 2 ^ (2 ^ t) :=
    Nat.pow_lt_pow_right (by decide) hexp_lt
  have h2le : 2 ^ (2 ^ t) ≤ 2 ^ natRoot E n :=
    Nat.pow_le_pow_right (by decide) hroot_ge
  have hlb' : 2 ^ natRoot E n ≤ (24 * (cnfSize (phpCNF n) + (n + 1) * n + 2) ^ 2 + 1) * π.symbolSize := hlb
  omega

end PNP.KrajicekDepthDVsDPlusOneSeparation
