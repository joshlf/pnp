/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.AC0FregeDepthHierarchyLB
import PNP.ResKSwitchingAndSeparations
import PNP.ModularFregeHierarchy
import PNP.FregeTreeAndLogDepthEquiv
import PNP.BussPudlakFregeGameEquiv
import PNP.ParisWilkieAC0FregeIndependence

/-!
# Complete `AC⁰`-Frege Strict Depth-by-Depth Hierarchy, Prover–Liar, & `V⁰` Atlas

Unites the unconditional strict infinite depth-by-depth hierarchy inside `AC⁰`-Frege
(`PNP.AC0FregeDepthHierarchyLB`: Krajíček 1994; Impagliazzo–Krajíček 2002;
Pitassi–Rossman–Servedio–Tan *STOC* 2016 / *SIAM J. Comput.*; Håstad *JACM* 2020) with:
- the complete constant-depth propositional proof-complexity ladder
  (`Res(k) ⊊_p Res(k + 1) ⊊_p AC⁰_{d_0}-Frege ⊊_p AC⁰_{d_1}-Frege ⊊_p ⋯ ⊊_p AC⁰[2]-Frege` and
  `AC⁰_d-Frege ⊊_p PK` + `DAGRes ⊊_p AC⁰_d-Frege` + `NC¹`-Frege compilation of `Frege`),
- bounded-depth Buss–Pudlák Prover–Liar round/query-depth separation on `depthSepCNF d N`
  (`PNP.BussPudlakLiarGame`), and
- Paris–Wilkie (`1985`) / Cook–Nguyen (`2010`) bounded-arithmetic calibration showing that every `V⁰`
  proof lands at a single finite depth `d` strictly below `sepTargetDepth d` while `V⁰ ⊬ PHP` and
  `V⁰ ⊊ V⁰[2]`.

Prior-art attribution:
- `cslib-frontier` (`Boolean/Hastad.lean` for circuit switching, `Logics/Propositional/Frege.lean`,
  `Logics/Propositional/ParitySystem/Tseitin.lean`).
- `open-goat/pequalnp-proofs` (`Defs/ProofComplexityLin.lean`).

## Main Results

1. **Prover–Liar Depth Calibration on `depthSepCNF` (`Section 1`):**
   - `depthSepCNF_prover_liar_depth_separation`: on `depthSepCNF d N`, Prover wins at query depth
     `sepTargetDepth d + 2` in `O(log N)` rounds with `O(N)` query size, whereas for every fixed
     query depth `d₀ ≤ d` (`1 ≤ d`), every polynomial query size, and every `O(log N)` round bound,
     Prover fails and Liar survives on `depthSepCNF d N` for a suitable `N`.
2. **`V⁰` Paris–Wilkie Depth Calibration & Independence (`Section 2`):**
   - `v0_paris_wilkie_depth_calibration`: every `V⁰` proof compiles to a fixed finite level
     `ac0PKFregeSystem d` strictly weaker than `ac0PKFregeSystem (sepTargetDepth d)`, no fixed
     depth `d₀` captures all `AC⁰`-Frege, and `V⁰` cannot prove relational `PHP` or parity
     comprehension (`V⁰ ⊊ V⁰[2]`).
3. **Grand Synthesis (`Section 3`):**
   - `ac0Frege_depth_hierarchy_grand_atlas`: packages the infinite depth hierarchy, `Res(k)` /
     `DAGRes` / `AC⁰[2]` / `NC¹` / `PK` ladder, Prover–Liar depth separation, and `V⁰` depth
     calibration into a single unified theorem.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AC0FregeDepthHierarchyAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP hiding BForm
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC0FregePHPLowerBound
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingAndSeparations
open PNP.ModularFregeCore
open PNP.ModularFregeHierarchy
open PNP.FregeTreeAndDepth
open PNP.SpiraFormulaBalancing
open PNP.FregeTreeAndLogDepth
open PNP.BussPudlakLiarGame
open PNP.SipserDepthTautologies
open PNP.SipserDepthPHPUpperBound
open PNP.AC0FregeMultiSwitchingCore
open PNP.AC0FregeDepthHierarchyLB

/-! ## Section 1: Prover–Liar Query-Depth Calibration on `depthSepCNF d N` -/

private theorem maxClauseLen_le_cnfSize {n : Nat} : ∀ cnf : CNF n, maxClauseLen cnf ≤ cnfSize cnf
  | [] => Nat.le_refl 0
  | c :: cs => by
      dsimp only [maxClauseLen, cnfSize]
      have ih := maxClauseLen_le_cnfSize cs
      omega

private theorem two_pow_linear_log_poly_loc (C_r N : Nat) :
    2 ^ (C_r * ceilLog2 (N + 2) + C_r) ≤ 4 ^ C_r * (N + 2) ^ C_r := by
  rw [Nat.pow_add, Nat.mul_comm C_r, Nat.pow_mul, Nat.mul_comm _ (2 ^ C_r)]
  have h1 := two_pow_ceilLog2_le (N + 2) (by omega)
  have h2 := Nat.pow_le_pow_left h1 C_r
  rw [Nat.mul_pow] at h2
  calc 2 ^ C_r * (2 ^ ceilLog2 (N + 2)) ^ C_r
      ≤ 2 ^ C_r * (2 ^ C_r * (N + 2) ^ C_r) := Nat.mul_le_mul_left _ h2
    _ = (2 * 2) ^ C_r * (N + 2) ^ C_r := by rw [← Nat.mul_assoc, ← Nat.mul_pow]
    _ = 4 ^ C_r * (N + 2) ^ C_r := rfl

/-- Explicit query-size and round weakening for `ProverWinsDepthBounded`. -/
private theorem proverWinsDepthBounded_weaken {d S S' r r' : Nat} {τ : LiarState}
    (hS : S ≤ S') (hr : r ≤ r') (h : ProverWinsDepthBounded d S r τ) :
    ProverWinsDepthBounded d S' r' τ := by
  obtain ⟨T, hTr, hTq, hTw⟩ := h
  refine ⟨T, Nat.le_trans hTr hr, ?_, hTw⟩
  clear hTr hTw
  induction T with
  | leaf => trivial
  | query θ t₀ t₁ ih₀ ih₁ =>
      exact ⟨⟨hTq.1.1, Nat.le_trans hTq.1.2 hS⟩, ih₀ hTq.2.1, ih₁ hTq.2.2⟩

/-- **Prover–Liar Query-Depth Calibration on `depthSepCNF d N`
(`depthSepCNF_prover_liar_depth_separation`):**
For every `d : Nat`:
1. **Upper bound (`sepTargetDepth d + 2`):** for every `N : Nat`, Prover wins the bounded-depth
   Buss–Pudlák Prover–Liar game on `cnfInitState (depthSepCNF d N)` using alternation-depth
   `≤ sepTargetDepth d + 2` queries of size `≤ 2 ^ 69 * (N + 2)` in at most
   `10 * ceilLog2 (N + 2) + 670` rounds.
2. **Lower bound (`d₀ ≤ d`, `1 ≤ d`):** for every fixed query depth `d₀ ≤ d` (`1 ≤ d`), polynomial
   query size `C_s * (N + 2) ^ k_s`, and round bound `C_r * ceilLog2 (N + 2) + C_r`, there exists
   `N : Nat` such that Prover cannot win `DepthBoundedLiarGame d₀` on `depthSepCNF d N` and Liar
   explicitly survives all `C_r * ceilLog2 (N + 2) + C_r` rounds. -/
theorem depthSepCNF_prover_liar_depth_separation :
    (∀ d N : Nat,
      ProverWinsDepthBounded (sepTargetDepth d + 2) (2 ^ 69 * (N + 2))
        (10 * ceilLog2 (N + 2) + 670) (cnfInitState (depthSepCNF d N))) ∧
    (∀ (d d₀ C_r C_s k_s : Nat), 1 ≤ d → d₀ ≤ d →
      ∃ N : Nat,
        ¬ ProverWinsDepthBounded d₀ (C_s * (N + 2) ^ k_s)
          (C_r * ceilLog2 (N + 2) + C_r) (cnfInitState (depthSepCNF d N)) ∧
        LiarSurvivesDepthBounded d₀ (C_s * (N + 2) ^ k_s)
          (C_r * ceilLog2 (N + 2) + C_r) (cnfInitState (depthSepCNF d N))) := by
  constructor
  · intro d N
    obtain ⟨π, hπ⟩ := ac0Frege_depthSepCNF_pk_ub d N
    have hwin := ac0Frege_to_log_prover_rounds π
    have hSz : 6 * π.symbolSize + 4 ≤ 2 ^ 69 * (N + 2) := by
      have h1 : π.symbolSize ≤ 2 ^ 66 * (N + 2) := hπ
      have h269 : 2 ^ 69 * (N + 2) = 8 * (2 ^ 66 * (N + 2)) := by
        rw [show (69 : Nat) = 66 + 3 by rfl, Nat.pow_add, Nat.mul_comm (2 ^ 66) (2 ^ 3),
          show (2 ^ 3 : Nat) = 8 from rfl, Nat.mul_assoc]
      have hN2 : 2 ≤ N + 2 := by omega
      have hge1 : 4 ≤ 2 * (2 ^ 66 * (N + 2)) := by
        have hp : 1 ≤ 2 ^ 66 := Nat.one_le_pow 66 2 (by omega)
        have hm : 2 ≤ 2 ^ 66 * (N + 2) := by
          calc 2 ≤ 1 * (N + 2) := by omega
            _ ≤ 2 ^ 66 * (N + 2) := Nat.mul_le_mul_right (N + 2) hp
        omega
      omega
    have hRd : 10 * ceilLog2 π.symbolSize + 10 ≤ 10 * ceilLog2 (N + 2) + 670 := by
      have h1 : ceilLog2 π.symbolSize ≤ 66 + ceilLog2 (N + 2) := by
        have hm := ceilLog2_mono π.symbolSize (2 ^ 66 * (N + 2)) hπ
        have hmul := ceilLog2_mul_le (2 ^ 66) (N + 2)
        have h66 : ceilLog2 (2 ^ 66) = 66 := ceilLog2_two_pow 66
        omega
      omega
    exact proverWinsDepthBounded_weaken hSz hRd hwin
  · intro d d₀ C_r C_s k_s hd hd0
    let C_m := 77 + C_s + 10
    let K := max 1 k_s
    let C_out := 64 * 4 ^ C_r * (C_r + C_r + 4) * C_m ^ 2
    let k_out := C_r + 1 + 2 * K
    obtain ⟨N, _, πub, _, hlb⟩ := ac0Frege_depthSepCNF_superpoly_lb d k_out C_out
    let S := C_s * (N + 2) ^ k_s
    let r := C_r * ceilLog2 (N + 2) + C_r
    have hnw : ¬ ProverWinsDepthBounded d₀ S r (cnfInitState (depthSepCNF d N)) := by
      rintro ⟨T, hTr, hTq, hTw⟩
      obtain ⟨π₀, hπ₀⟩ := proverTree_to_ac0Frege_refutation (depthSepCNF d N) d₀ S T hTq hTw
      have hdeple : max d₀ 1 ≤ d := by omega
      let π := ac0Frege_widen_depth hdeple π₀
      have hpos : 1 ≤ N + 2 := by omega
      have hL : T.leaves ≤ 4 ^ C_r * (N + 2) ^ C_r :=
        Nat.le_trans T.leaves_le_two_pow_rounds
          (Nat.le_trans (Nat.pow_le_pow_right (by omega) hTr) (two_pow_linear_log_poly_loc C_r N))
      have hR : T.rounds + 4 ≤ (C_r + C_r + 4) * (N + 2) := by
        have hcl := ceilLog2_le_self (N + 2)
        have hm := Nat.mul_le_mul_left C_r hcl
        have hcr : C_r ≤ C_r * (N + 2) := Nat.le_mul_of_pos_right C_r hpos
        simp only [Nat.add_mul]; omega
      have hsz := (depthSepCNF_size_poly d N).1
      have hmcl : maxClauseLen (depthSepCNF d N) ≤ 25 * (N + 2) := by
        have h1 := maxClauseLen_le_cnfSize (depthSepCNF d N)
        omega
      have hM : max S (3 * maxClauseLen (depthSepCNF d N) + 2) + 8 ≤ C_m * (N + 2) ^ K := by
        have hK1 : 1 ≤ K := Nat.le_max_left 1 k_s
        have hK2 : k_s ≤ K := Nat.le_max_right 1 k_s
        have h3 : 1 ≤ (N + 2) ^ K := Nat.one_le_pow K (N + 2) hpos
        have h1 : 3 * maxClauseLen (depthSepCNF d N) + 2 ≤ 77 * (N + 2) ^ K := by
          have hpow1 : N + 2 ≤ (N + 2) ^ K := by
            calc N + 2 = (N + 2) ^ 1 := (Nat.pow_one _).symm
              _ ≤ (N + 2) ^ K := Nat.pow_le_pow_right hpos hK1
          have := Nat.mul_le_mul_left 75 hpow1
          rw [Nat.add_mul 75 2 ((N + 2) ^ K)]
          omega
        have h2 : S ≤ C_s * (N + 2) ^ K :=
          Nat.mul_le_mul_left C_s (Nat.pow_le_pow_right hpos hK2)
        have hm : max S (3 * maxClauseLen (depthSepCNF d N) + 2) ≤
            (77 + C_s) * (N + 2) ^ K := by
          apply Nat.max_le.mpr
          constructor
          · rw [Nat.add_mul]; omega
          · rw [Nat.add_mul]; omega
        dsimp only [C_m]
        rw [Nat.add_mul (77 + C_s) 10]
        have h10 : 8 ≤ 10 * (N + 2) ^ K := by omega
        omega
      have hM2 : (max S (3 * maxClauseLen (depthSepCNF d N) + 2) + 8) ^ 2 ≤
          C_m ^ 2 * (N + 2) ^ (2 * K) := by
        calc _ ≤ (C_m * (N + 2) ^ K) ^ 2 := Nat.pow_le_pow_left hM 2
          _ = C_m ^ 2 * ((N + 2) ^ K) ^ 2 := Nat.mul_pow _ _ 2
          _ = C_m ^ 2 * (N + 2) ^ (2 * K) := by rw [← Nat.pow_mul, Nat.mul_comm K 2]
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 64 hL) hR) hM2
      have hπ_le : (ac0PKFregeSystem d).size π ≤ C_out * (N + 2) ^ k_out := by
        change π₀.symbolSize ≤ C_out * (N + 2) ^ k_out
        refine Nat.le_trans hπ₀ (Nat.le_trans hmul ?_)
        have hpow : (N + 2) ^ C_r * (N + 2) * (N + 2) ^ (2 * K) = (N + 2) ^ k_out := by
          dsimp only [k_out]
          rw [← Nat.pow_succ, ← Nat.pow_add]
        exact Nat.le_of_eq (by
          calc _ = C_out * ((N + 2) ^ C_r * (N + 2) * (N + 2) ^ (2 * K)) := by
                  dsimp only [C_out]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
            _ = C_out * (N + 2) ^ k_out := by rw [hpow])
      have hpoly_le : C_out * (N + 2) ^ k_out ≤
          C_out * ((ac0PKFregeSystem (sepTargetDepth d)).size πub +
            cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2) ^ k_out := by
        refine Nat.mul_le_mul_left C_out (Nat.pow_le_pow_left ?_ k_out)
        have hN_le : N ≤ depthSepVarCount d N := by
          dsimp only [depthSepVarCount]; omega
        omega
      exact Nat.not_lt_of_ge (Nat.le_trans hπ_le hpoly_le) (hlb π)
    refine ⟨N, hnw, ?_⟩
    cases hb : proverWinsAllowedBool (boundedForms (depthSepVarCount d N) d₀ S) r
        (cnfInitState (depthSepCNF d N)) with
    | false =>
        have hsurv := liarSurvivesAllowed_of_bool_false
          (boundedForms (depthSepVarCount d N) d₀ S) r (cnfInitState (depthSepCNF d N)) hb
        refine liarSurvivesAllowed_clamp_shadow (depthSepVarCount d N) d₀ S r _ ?_
        rw [clampState_eq_self_of_varsBounded (varsBoundedState_cnfInitState (depthSepCNF d N))]
        exact hsurv
    | true =>
        exfalso; apply hnw
        exact (proverWinsDepthBounded_iff_allowed_boundedForms
          (varsBoundedState_cnfInitState (depthSepCNF d N))).mpr
          ⟨extractProverStrategyAllowed _ _ _ hb⟩

/-! ## Section 2: `V⁰` Paris–Wilkie Depth Calibration & Independence -/

/-- **Bounded-Arithmetic `V⁰` Depth Calibration & Independence
(`v0_paris_wilkie_depth_calibration`):**
1. **Paris–Wilkie Constant-Depth Collapse:** every `V0Proof Γ Δ` compiles to a single fixed depth
   `d` and polynomial degree `k` inside `ac0PKFregeSystem d`, and strictly above that depth `d` sits
   `ac0PKFregeSystem (sepTargetDepth d)` (`StrictPSimulates`), while no fixed finite depth `d₀`
   captures all of `AC⁰`-Frege.
2. **Unconditional `V⁰` Unprovability of `PHP` & `V⁰ ⊊ V⁰[2]`:** `V⁰` cannot prove the relational
   pigeonhole principle (`phpSigmaB0Form`) or parity-prefix comprehension (`isParityPrefixForm`),
   whereas `V⁰[2]` defines parity and witnesses `isParityPrefixForm`. -/
theorem v0_paris_wilkie_depth_calibration :
    (∀ {Γ Δ : List SigmaB0Form}, V0Proof Γ Δ →
      ∃ d k : Nat,
        StrictPSimulates (ac0PKFregeSystem (sepTargetDepth d)) (ac0PKFregeSystem d) ∧
        ∀ n : Nat,
          ∃ D : AC0FregeDerivation ([] : PigeonholeTreeResolution.CNF n) d
              (pwSequent n (fun _ => 0) Γ Δ),
            D.symbolSize ≤ (n + 2) ^ k) ∧
    (¬ ∃ d₀ : Nat, ∀ d : Nat, PSimulates (ac0PKFregeSystem d₀) (ac0PKFregeSystem d)) ∧
    IsEmpty (V0Proof [] [phpSigmaB0Form]) ∧
    (IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      ∀ w : PNP.ParisWilkieAC0FregeIndependence.Word,
        let y : PNP.ParisWilkieAC0FregeIndependence.Word := (List.range w.length).map fun i =>
          satSigmaB0Mod2 (updateEnv (fun _ => 0) 2 i) (singleStr w) parityPrefixBitMod2Form
        y.length = w.length ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) isParityPrefixForm = true) := by
  refine ⟨fun π => ?_, no_fixed_depth_simulates_ac0Frege.2, v0_cannot_prove_php,
    v0_strictly_weaker_than_v0_mod2.2.2.2⟩
  obtain ⟨d, k, hD⟩ := paris_wilkie_v0_proof_to_ac0_frege π
  exact ⟨d, k, (ac0Frege_strict_depth_separation d).1, hD⟩

/-! ## Section 3: Unified Grand Atlas of the `AC⁰`-Frege Depth Hierarchy -/

/-- **Grand Synthesis (`ac0Frege_depth_hierarchy_grand_atlas`):**
Unites the entire strict infinite depth-by-depth hierarchy inside `AC⁰`-Frege together with its
neighboring propositional proof systems, Buss–Pudlák Prover–Liar game calibration, and `V⁰`
bounded-arithmetic reflection:
1. **Strict Infinite `AC⁰`-Frege Depth Hierarchy (`∀ i, AC⁰_{d_i}-Frege ⊊_p AC⁰_{d_{i+1}}-Frege`):**
   `depthChain_strictMono`, single-step `ac0Frege_infinite_strict_depth_chain`, arbitrary-pair
   `ac0Frege_strictly_increasing_hierarchy`, `depthSepCNF` witnessing, unpadded `phpCNF` witnessing,
   and `no_fixed_depth_simulates_ac0Frege`.
2. **Complete Constant-Depth & Weak-to-Strong Proof-Complexity Ladder:**
   `Res(k) ⊊_p Res(k + 1) ⊊_p AC⁰_d-Frege` (`k ≥ 1, d ≥ 1`), `DAGRes ⊊_p AC⁰_d-Frege` (`d ≥ 6`),
   `AC⁰_d-Frege ⊊_p AC⁰[2]-Frege` (`d ≥ 1`), `AC⁰_d-Frege ⊊_p PK`, and `NC¹`-Frege compilation of
   every `Frege` refutation.
3. **Prover–Liar Query-Depth Calibration:** both on `depthSepCNF d N` (`O(log N)` rounds at
   depth `sepTargetDepth d + 2` vs Liar survival at depth `d₀ ≤ d`) and `phpCNF n`.
4. **`V⁰` Paris–Wilkie Depth Calibration & `V⁰ ⊊ V⁰[2]` Independence.** -/
theorem ac0Frege_depth_hierarchy_grand_atlas :
    (∀ {i j : Nat}, i < j →
      depthChain i < depthChain j ∧
      StrictPSimulates (ac0PKFregeSystem (depthChain j)) (ac0PKFregeSystem (depthChain i))) ∧
    (∀ d k C : Nat,
      ∃ N : Nat,
        (depthSepCNF d N).Unsatisfiable ∧
        ∃ πub : (ac0PKFregeSystem (sepTargetDepth d)).Proof (depthSepCNF d N),
          (ac0PKFregeSystem (sepTargetDepth d)).size πub ≤ 2 ^ 66 * (N + 2) ∧
          ∀ πlb : (ac0PKFregeSystem d).Proof (depthSepCNF d N),
            C * ((ac0PKFregeSystem (sepTargetDepth d)).size πub +
              cnfSize (depthSepCNF d N) + depthSepVarCount d N + 2) ^ k <
              (ac0PKFregeSystem d).size πlb) ∧
    (∀ d k C : Nat,
      ∃ m : Nat, ∃ πub : (ac0PKFregeSystem (sepTargetDepth d)).Proof (phpCNF m),
        ∀ πlb : (ac0PKFregeSystem d).Proof (phpCNF m),
          C * ((ac0PKFregeSystem (sepTargetDepth d)).size πub +
            cnfSize (phpCNF m) + (m + 1) * m + 2) ^ k <
            (ac0PKFregeSystem d).size πlb) ∧
    (∀ k : Nat, 1 ≤ k →
      PSimulates (resKSystem (k + 1)) (resKSystem k) ∧
      ¬ PSimulates (resKSystem k) (resKSystem (k + 1))) ∧
    (∀ k d : Nat, 1 ≤ k → 1 ≤ d →
      PSimulates (ac0PKFregeSystem d) (resKSystem k) ∧
      ¬ PSimulates (resKSystem k) (ac0PKFregeSystem d)) ∧
    (∀ d : Nat, 6 ≤ d → StrictPSimulates (ac0PKFregeSystem d) dagResSystem) ∧
    (∀ d : Nat, 1 ≤ d →
      StrictPSimulates (ac0ModPFregeSystem 2 d Nat.zero_lt_two) (ac0PKFregeSystem d)) ∧
    (∀ d : Nat, StrictPSimulates pkFregeSystem (ac0PKFregeSystem d)) ∧
    (∀ {φ : BForm} (π : DAGFregeProof φ),
      (∃ π' : DAGFregeProof (spiraBalance φ),
        π'.dagSize ≤ 2 * 10 ^ 115 * (π.dagSize + 1) ^ 40 ∧
        π'.dagMaxDepth ≤ 60 * Nat.log2 (π.dagSize + 2) + 820) ∧
      (∃ τ' : TreeFregeProof (spiraBalance φ),
        τ'.treeSize ≤ (10 ^ 120) ^ 3 * (π.dagSize + 1) ^ 120 ∧
        τ'.treeMaxDepth ≤ 145 * Nat.log2 (π.dagSize + 2) + 1700)) ∧
    ((∀ d N : Nat,
        ProverWinsDepthBounded (sepTargetDepth d + 2) (2 ^ 69 * (N + 2))
          (10 * ceilLog2 (N + 2) + 670) (cnfInitState (depthSepCNF d N))) ∧
      (∀ (d d₀ C_r C_s k_s : Nat), 1 ≤ d → d₀ ≤ d →
        ∃ N : Nat,
          ¬ ProverWinsDepthBounded d₀ (C_s * (N + 2) ^ k_s)
            (C_r * ceilLog2 (N + 2) + C_r) (cnfInitState (depthSepCNF d N)) ∧
          LiarSurvivesDepthBounded d₀ (C_s * (N + 2) ^ k_s)
            (C_r * ceilLog2 (N + 2) + C_r) (cnfInitState (depthSepCNF d N)))) ∧
    ((∀ {Γ Δ : List SigmaB0Form}, V0Proof Γ Δ →
        ∃ d k : Nat,
          StrictPSimulates (ac0PKFregeSystem (sepTargetDepth d)) (ac0PKFregeSystem d) ∧
          ∀ n : Nat,
            ∃ D : AC0FregeDerivation ([] : PigeonholeTreeResolution.CNF n) d
                (pwSequent n (fun _ => 0) Γ Δ),
              D.symbolSize ≤ (n + 2) ^ k) ∧
      (¬ ∃ d₀ : Nat, ∀ d : Nat, PSimulates (ac0PKFregeSystem d₀) (ac0PKFregeSystem d)) ∧
      IsEmpty (V0Proof [] [phpSigmaB0Form]) ∧
      (IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
        ∀ w : PNP.ParisWilkieAC0FregeIndependence.Word,
          let y : PNP.ParisWilkieAC0FregeIndependence.Word := (List.range w.length).map fun i =>
            satSigmaB0Mod2 (updateEnv (fun _ => 0) 2 i) (singleStr w) parityPrefixBitMod2Form
          y.length = w.length ∧
          satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) isParityPrefixForm = true)) :=
  ⟨fun hij => ⟨depthChain_strictMono hij, ac0Frege_strictly_increasing_hierarchy hij⟩,
   ac0Frege_depthSepCNF_superpoly_lb,
   ac0Frege_php_not_p_simulates_higher_depth,
   resK_strictly_p_dominated_by_succ,
   resK_strictly_p_dominated_by_ac0Frege,
   ac0PKFrege_strictly_p_dominates_dagRes,
   ac0ModP2_strictly_p_dominates_ac0PKFrege,
   pkFrege_strictly_p_dominates_ac0PKFrege,
   fun π => let h := logDepthFrege_p_simulates_frege π; ⟨h.1, h.2.1⟩,
   depthSepCNF_prover_liar_depth_separation,
   v0_paris_wilkie_depth_calibration⟩

end PNP.AC0FregeDepthHierarchyAtlas
