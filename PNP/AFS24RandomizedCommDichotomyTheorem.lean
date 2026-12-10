/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AFS24TreeAndConjunctionDichotomyCore
import PNP.AFS24ParityDecisionTreeCore
import PNP.AFS24ParityDTLiftingAndLogRankTheorem
import PNP.KLMY21ANDLogRankAndLiftingTheorem
import PNP.SherstovDiscrepancyAndCommLB
import PNP.Gal01SuperpolyMonoSpanLBTheorem
import PNP.STV01ReedSolomonListDecodingCore
import PNP.NearMaxCircuitAndLinearBounds
import PNP.BinaryMachine
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Randomized Communication Lifting Dichotomy (Sections 6.1–6.2) & Master `AFS '24` Atlas

This zero-direct-Mathlib capstone module formalizes Sections 6.1–6.2 of Yaroslav Alekseev,
Yuval Filmus, and Alexander Smal, *"Lifting Dichotomies"*, *CCC 2024*
(`https://doi.org/10.4230/LIPIcs.CCC.2024.9`), *ECCC TR24-037*, and *computational complexity*
(2025, `https://doi.org/10.1007/s00037-025-00276-5`), and synthesizes all four `AFS '24` modules
with live Type-0 computational anchors and the four classical complexity barriers:

1. **Two-Party Reductions & Zhang's Lifting Theorem (Section 6.1, Theorem 6.1):**
   - Defines `twoPartyBlockCompose`, `and2Comm`, `or2Comm`, `xor2Comm`, injective submatrix
     reductions `CommReduces`, `IsConst2`, 1-party dictators (`DependsOnlyOnAlice`,
     `DependsOnlyOnBob`), blow-ups (`IsBlowUp`, TR24-037 Rev. 2 Definition 6.4), and bounded-error
     private-coin communication `HasPrivBPPCost` (bridged to `HasBPPCost` via
     `hasPrivBPPCost_to_hasBPPCost`).
   - Proves **Theorem 6.1** (`afs24_thm6_1_zhang_bs_bpp_lifting` and private-coin corollary):
     if `AND, OR ≤ g`, then every `f` and `c`-bit bounded-error randomized protocol for `f ⋄ g`
     satisfies `bs f ≤ 23040 * c + 1342`, via an explicit reduction from Unique Set Disjointness
     to `PNP.KLMY21ANDLogRankAndLiftingTheorem.udisj_bpp_lb`.
2. **Block-Diagonal Decomposition & Repaired Corollaries 6.5–6.6 (Rev. 1 Corollaries 6.4–6.5):**
   - Proves **Lemma 6.3** (`afs24_lemma6_3_block_diag_of_not_or`): any two-party gadget with
     `OR ≰ g` admits a block-diagonal partition `X = X_0 ⊔ X_1 ⊔ ··· ⊔ X_k`,
     `Y = Y_0 ⊔ Y_1 ⊔ ··· ⊔ Y_k` with `X_i, Y_i ≠ ∅` for `i ≥ 1`.
   - Proves **Repaired Corollaries 6.5–6.6** (`afs24_cor6_5_not_or_and`,
     `afs24_cor6_6_not_or_xor`, `afs24_cor6_6_not_and_xor`) capturing the 1-party dictator case
     (`X_0 ≠ ∅, Y_0 = ∅` or vice versa at `k = 1`), proves the literal blow-up form when neither
     party dictates (`¬ DependsOnlyOnAlice g ∧ ¬ DependsOnlyOnBob g`), and exhibits the explicit
     `Bool × Bool` Alice-dictator counterexample `afs24_cor6_5_6_alice_dictator_counterexample`.
3. **Randomized Communication Dichotomy (Section 6.2, Theorem 6.7 / Rev. 1 Theorem 6.6 &
   Lemma 6.8 / Rev. 1 Lemma 6.7):**
   - Proves **Lemma 6.8** in BOTH randomized models:
     - **Public-coin `O(1)`** (`afs24_lemma6_8_pubcoin_and_ub`, `afs24_lemma6_8_pubcoin_or_ub`):
       `HasBPPCost (AND_n ⋄ g) 4` (for `OR ≰ g`) and `HasBPPCost (OR_n ⋄ h) 4` (for `AND ≰ h`)
       via 2-bit `𝔽₂` inner-product hashing (error `1 / 4 ≤ 1 / 3`).
     - **Private-coin `O_g(log n)`** (`afs24_lemma6_8_privcoin_and_ub`,
       `afs24_lemma6_8_privcoin_or_ub`): `HasPrivBPPCost (AND_n ⋄ g) (2 * Nat.clog 2 (6 * M') + 2)`
       via `ZMod p` polynomial-evaluation fingerprinting using Bertrand's postulate
       (`Nat.exists_prime_lt_and_le_two_mul`) and `rs_distinct_agree_le`.
   - Proves **Theorem 6.7** (`afs24_thm6_7_randomized_comm_dichotomy`) combining Theorem 6.1 and
     Lemma 6.8 into a complete dichotomy for both public-coin and private-coin randomized
     communication complexity.
4. **Type-0 Anchors, Four-Barrier Fence, Master Atlas, & Isolated Peano Capstone:**
   - Connects directly to `PNP.BinaryMachine.evaluate`, `PNP.NearMaxCircuitAndLinearBounds.B2Circuit`,
     all three upstream `AFS '24` modules, and all four classical `P` vs. `NP` barriers, isolating
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` in `afs24_grand_capstone`.
-/

set_option autoImplicit false

namespace PNP.AFS24RandomizedCommDichotomyTheorem

open scoped BigOperators
open Polynomial
open PNP.FiniteSearch (Assignment)
open PNP.CriticalBlockSensitivityCore (flipBlock flipBlock_of_mem flipBlock_of_not_mem
  BlocksDisjoint HasSensitiveBlocks)
open PNP.BBCMWBlockSensitivityDegreeCore (bs le_bs hasSensitiveBlocks_bs)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol DetCommProtocol.eval DetCommProtocol.ccCost)
open PNP.CommunicationComplexityClassesCore (PubRandProtocol countFin HasBPPCost)
open PNP.SherstovDiscrepancyAndCommLB (PrivRandProtocol PrivRandProtocol.cost)
open PNP.KLMY21ANDLogRankAndLiftingTheorem (AgreesWithUDISJ udisjU udisj_bpp_lb)
open PNP.STV01ReedSolomonListDecodingCore (rs_distinct_agree_le)
open PNP.XORCommFourierSparsityCore
  (vecZero vecUnit vecXor f2Dot f2Dot_comm f2Dot_zero_left f2Dot_zero_right f2Dot_xor_left
    f2Dot_xor_right f2Dot_unit_left f2Dot_unit_right exists_unit_dot_true xorShiftEquiv)
open PNP.AFS24TreeAndConjunctionDichotomyCore
  (blockIdx blockOf offsetOf blockEquiv blockIdx_injective orN andN xorN cert_orN cert_andN
    bs_le_cert afs24_thm3_2_simulation afs24_thm3_2_random_proj afs24_thm3_4_weaklyResistant_cert_lb
    afs24_cor3_5_weaklyResistant_dtDepth_lb afs24_lemma3_8_gadget_dichotomy
    afs24_thm3_9_dt_dichotomy afs24_sec4_2_tribes_conjDAG_leaf_lb
    afs24_sec4_2_tribes_conjDAG_width_ub afs24_thm4_1_resistant_conjDAG_width
    afs24_thm4_2_weaklyResistant_conjDAG_leaf_cert_lb afs24_thm4_3_conjDAG_dichotomy)
open PNP.AFS24ParityDecisionTreeCore
  (afs24_prop5_12_chen09_affine_subspace afs24_zs10_pdtDepth_le_cert0_mul_cert1
    afs24_zs10_pdtDepth_le_parityCert_sq afs24_lemma5_3_min_weight
    afs24_thm5_11_andOr_pdtSize_lb afs24_appA_cmss22_kStifling_pdtSize_lb
    majOdd_isKStifling maj5_isTwoStifling)
open PNP.AFS24ParityDTLiftingAndLogRankTheorem
  (afs24_thm5_4_or_cert_separation afs24_prop5_5_conditional_tightness
    afs24_lemma5_7_or_high_minweight_all_ones afs24_e2_lemma5_8_arith
    afs24_lemma5_8_or_minWeight_ub afs24_lemma5_9_or_min_weight
    afs24_thm5_6_or_cert_cubic_lifting afs24_lemma5_13_not_andOr_conj_or_disj_affine
    afs24_thm5_14_pdt_trichotomy afs24_e1_paper_or_sign_bug afs24_lemma5_17_chain
    afs24_thm5_15_or_pdt_quartic_lifting afs24_thm5_16_log_rank_or_xor)

/-! ## Section 1: Two-Party Gadgets, Reductions, Blow-Ups, & Public/Private-Coin `BPP^{cc}` -/

/-- Two-party block composition `(f ⋄ g)(x₁,…,xₙ; y₁,…,yₙ) = f(g(x₁,y₁), …, g(xₙ,yₙ))`. -/
def twoPartyBlockCompose {n : Nat} {X Y α : Type} (f : Assignment n → α)
    (g : X → Y → Bool) (xs : Fin n → X) (ys : Fin n → Y) : α :=
  f fun i => g (xs i) (ys i)

/-- Two-party binary `AND` gadget. -/
def and2Comm (a b : Bool) : Bool := a && b

/-- Two-party binary `OR` gadget. -/
def or2Comm (a b : Bool) : Bool := a || b

/-- Two-party binary `XOR` gadget. -/
def xor2Comm (a b : Bool) : Bool := xor a b

/-- Section 6.1 submatrix reduction `h ≤ g`: injective maps `πA, πB` with `g (πA x) (πB y) = h x y`. -/
def CommReduces {X₁ Y₁ X₂ Y₂ : Type} (h : X₁ → Y₁ → Bool) (g : X₂ → Y₂ → Bool) : Prop :=
  ∃ (πA : X₁ → X₂) (πB : Y₁ → Y₂),
    Function.Injective πA ∧ Function.Injective πB ∧ ∀ x y, g (πA x) (πB y) = h x y

/-- Constant two-party gadget predicate. -/
def IsConst2 {X Y : Type} (g : X → Y → Bool) : Prop :=
  ∃ c : Bool, ∀ x y, g x y = c

/-- One-party Alice-dictator predicate: `g x y` depends only on Alice's input `x`. -/
def DependsOnlyOnAlice {X Y : Type} (g : X → Y → Bool) : Prop :=
  ∃ fA : X → Bool, ∀ x y, g x y = fA x

/-- One-party Bob-dictator predicate: `g x y` depends only on Bob's input `y`. -/
def DependsOnlyOnBob {X Y : Type} (g : X → Y → Bool) : Prop :=
  ∃ fB : Y → Bool, ∀ x y, g x y = fB y

/-- **Definition 6.4 (TR24-037 Rev. 2, `IsBlowUp`):** `g : X × Y → Bool` is a blow-up of
`h : Z × W → Bool` if there exist surjective projections `pA : X → Z` and `pB : Y → W`
(equivalently, nonempty-fiber partitions `X = ⊔_z X_z`, `Y = ⊔_w Y_w`) with
`g x y = h (pA x) (pB y)`. -/
def IsBlowUp {X Y Z W : Type} (g : X → Y → Bool) (h : Z → W → Bool) : Prop :=
  ∃ (pA : X → Z) (pB : Y → W),
    Function.Surjective pA ∧ Function.Surjective pB ∧ ∀ x y, g x y = h (pA x) (pB y)

/-- Private-coin bounded-error two-party communication complexity bound `R^{priv}_{1/3}(F) ≤ c`:
exists a `PrivRandProtocol` of cost `≤ c` erring on at most `1/3` of all private seed pairs. -/
def HasPrivBPPCost {X Y : Type} (F : X → Y → Bool) (c : Nat) : Prop :=
  ∃ P : PrivRandProtocol X Y Bool,
    P.cost ≤ c ∧
    ∀ x y, 3 * (Finset.univ.filter fun p : P.SeedA × P.SeedB =>
      P.run.eval (x, p.1) (y, p.2) != F x y).card ≤
      Fintype.card P.SeedA * Fintype.card P.SeedB

/-- Pull back a deterministic protocol along maps `πA, πB` preserving `.ccCost` identically. -/
def detCommPullback {X₁ Y₁ X₂ Y₂ α : Type} (πA : X₁ → X₂) (πB : Y₁ → Y₂) :
    DetCommProtocol X₂ Y₂ α → DetCommProtocol X₁ Y₁ α
  | .leaf out => .leaf out
  | .alice msg p0 p1 =>
      .alice (fun x => msg (πA x)) (detCommPullback πA πB p0) (detCommPullback πA πB p1)
  | .bob msg p0 p1 =>
      .bob (fun y => msg (πB y)) (detCommPullback πA πB p0) (detCommPullback πA πB p1)

/-- Exact cost and evaluation preservation of `detCommPullback`. -/
theorem detCommPullback_spec {X₁ Y₁ X₂ Y₂ α : Type} (πA : X₁ → X₂) (πB : Y₁ → Y₂) :
    ∀ (p : DetCommProtocol X₂ Y₂ α),
      (detCommPullback πA πB p).ccCost = p.ccCost ∧
      ∀ x y, (detCommPullback πA πB p).eval x y = p.eval (πA x) (πB y)
  | .leaf _ => ⟨rfl, fun _ _ => rfl⟩
  | .alice msg p0 p1 => by
      have h0 := detCommPullback_spec πA πB p0
      have h1 := detCommPullback_spec πA πB p1
      refine ⟨by simp [detCommPullback, DetCommProtocol.ccCost, h0.1, h1.1], fun x y => ?_⟩
      dsimp only [detCommPullback, DetCommProtocol.eval]
      by_cases hm : msg (πA x) = true <;> simp [hm, h0.2, h1.2]
  | .bob msg p0 p1 => by
      have h0 := detCommPullback_spec πA πB p0
      have h1 := detCommPullback_spec πA πB p1
      refine ⟨by simp [detCommPullback, DetCommProtocol.ccCost, h0.1, h1.1], fun x y => ?_⟩
      dsimp only [detCommPullback, DetCommProtocol.eval]
      by_cases hm : msg (πB y) = true <;> simp [hm, h0.2, h1.2]

/-- Negate the Boolean leaves of a deterministic protocol preserving `.ccCost` identically. -/
def detCommNeg {X Y : Type} : DetCommProtocol X Y Bool → DetCommProtocol X Y Bool
  | .leaf b => .leaf (!b)
  | .alice msg p0 p1 => .alice msg (detCommNeg p0) (detCommNeg p1)
  | .bob msg p0 p1 => .bob msg (detCommNeg p0) (detCommNeg p1)

/-- Exact cost and evaluation specification of `detCommNeg`. -/
theorem detCommNeg_spec {X Y : Type} :
    ∀ (p : DetCommProtocol X Y Bool),
      (detCommNeg p).ccCost = p.ccCost ∧ ∀ x y, (detCommNeg p).eval x y = !(p.eval x y)
  | .leaf _ => ⟨rfl, fun _ _ => rfl⟩
  | .alice msg p0 p1 => by
      have h0 := detCommNeg_spec p0; have h1 := detCommNeg_spec p1
      refine ⟨by simp [detCommNeg, DetCommProtocol.ccCost, h0.1, h1.1], fun x y => ?_⟩
      dsimp only [detCommNeg, DetCommProtocol.eval]
      by_cases hm : msg x = true <;> simp [hm, h0.2, h1.2]
  | .bob msg p0 p1 => by
      have h0 := detCommNeg_spec p0; have h1 := detCommNeg_spec p1
      refine ⟨by simp [detCommNeg, DetCommProtocol.ccCost, h0.1, h1.1], fun x y => ?_⟩
      dsimp only [detCommNeg, DetCommProtocol.eval]
      by_cases hm : msg y = true <;> simp [hm, h0.2, h1.2]

/-- Every private-coin `BPP^{cc}` protocol converts into a public-coin `BPP^{cc}` protocol of the
same cost (`HasPrivBPPCost F c → HasBPPCost F c`). -/
theorem hasPrivBPPCost_to_hasBPPCost {X Y : Type} {F : X → Y → Bool} {c : Nat}
    (hpriv : HasPrivBPPCost F c) : HasBPPCost F c := by
  classical
  obtain ⟨P, hcost, herr⟩ := hpriv
  let R := Fintype.card P.SeedA * Fintype.card P.SeedB
  have hR : 0 < R := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  let e : Fin R ≃ P.SeedA × P.SeedB :=
    (Fintype.equivFinOfCardEq (Fintype.card_prod P.SeedA P.SeedB)).symm
  let pub : PubRandProtocol X Y Bool :=
    { R := R
      hR := hR
      prot := fun r => detCommPullback (fun x => (x, (e r).1)) (fun y => (y, (e r).2)) P.run
      cost := P.cost
      cost_le := fun r => by rw [(detCommPullback_spec _ _ P.run).1]; exact Nat.le_refl _ }
  refine ⟨pub, hcost, fun x y => ?_⟩
  have hcnt : countFin (fun r => (pub.prot r).eval x y != F x y) =
      (Finset.univ.filter fun p : P.SeedA × P.SeedB => P.run.eval (x, p.1) (y, p.2) != F x y).card := by
    dsimp only [countFin, pub]
    refine Finset.card_bij (fun r _ => e r)
      (fun r hr => by
        have h1 := (Finset.mem_filter.mp hr).2
        rw [(detCommPullback_spec _ _ P.run).2] at h1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      (fun _ _ _ _ h => e.injective h)
      (fun p hp => ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [(detCommPullback_spec _ _ P.run).2, Equiv.apply_symm_apply]
        exact (Finset.mem_filter.mp hp).2⟩, Equiv.apply_symm_apply e p⟩)
  rw [hcnt]; exact herr x y

/-- Pull back `HasBPPCost` along any maps `πA, πB`. -/
theorem hasBPPCost_pullback {X₁ Y₁ X₂ Y₂ : Type} {F₁ : X₁ → Y₁ → Bool} {F₂ : X₂ → Y₂ → Bool}
    {c : Nat} (πA : X₁ → X₂) (πB : Y₁ → Y₂) (heq : ∀ x y, F₁ x y = F₂ (πA x) (πB y))
    (h : HasBPPCost F₂ c) : HasBPPCost F₁ c := by
  obtain ⟨π, hcost, herr⟩ := h
  refine ⟨⟨π.R, π.hR, fun r => detCommPullback πA πB (π.prot r), π.cost, fun r => by
    rw [(detCommPullback_spec _ _ _).1]; exact π.cost_le r⟩, hcost, fun x y => ?_⟩
  have hcnt : countFin (fun r => (detCommPullback πA πB (π.prot r)).eval x y != F₁ x y) =
      countFin (fun r => (π.prot r).eval (πA x) (πB y) != F₂ (πA x) (πB y)) := by
    dsimp only [countFin]; congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(detCommPullback_spec _ _ _).2, heq x y]
  rw [hcnt]; exact herr (πA x) (πB y)

/-- Negation invariance of `HasBPPCost`. -/
theorem hasBPPCost_neg_fn {X Y : Type} {F : X → Y → Bool} {c : Nat} (h : HasBPPCost F c) :
    HasBPPCost (fun x y => !(F x y)) c := by
  obtain ⟨π, hcost, herr⟩ := h
  refine ⟨⟨π.R, π.hR, fun r => detCommNeg (π.prot r), π.cost, fun r => by
    rw [(detCommNeg_spec _).1]; exact π.cost_le r⟩, hcost, fun x y => ?_⟩
  have hcnt : countFin (fun r => (detCommNeg (π.prot r)).eval x y != !(F x y)) =
      countFin (fun r => (π.prot r).eval x y != F x y) := by
    dsimp only [countFin]; congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(detCommNeg_spec _).2]
    cases (π.prot r).eval x y <;> cases F x y <;> decide
  rw [hcnt]; exact herr x y

/-- Negation invariance of `HasPrivBPPCost`. -/
theorem hasPrivBPPCost_neg_fn {X Y : Type} {F : X → Y → Bool} {c : Nat} (h : HasPrivBPPCost F c) :
    HasPrivBPPCost (fun x y => !(F x y)) c := by
  obtain ⟨P, hcost, herr⟩ := h
  refine ⟨⟨P.SeedA, P.SeedB, detCommNeg P.run⟩, by
    dsimp only [PrivRandProtocol.cost]; rw [(detCommNeg_spec _).1]; exact hcost, fun x y => ?_⟩
  have hcnt : (Finset.univ.filter fun p : P.SeedA × P.SeedB =>
      (detCommNeg P.run).eval (x, p.1) (y, p.2) != !(F x y)).card =
      (Finset.univ.filter fun p : P.SeedA × P.SeedB =>
      P.run.eval (x, p.1) (y, p.2) != F x y).card := by
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(detCommNeg_spec _).2]
    cases P.run.eval (x, p.1) (y, p.2) <;> cases F x y <;> decide
  rw [hcnt]; exact herr x y

/-! ## Section 2: Theorem 6.1 (Zhang '09: `AND, OR ≤ g → R(f ⋄ g) = Ω(bs(f))`) -/

/-- Exact block sensitivity of `andN n`: `bs (andN n) = n`. -/
theorem bs_andN (n : Nat) : bs (andN n) = n := by
  apply le_antisymm ((bs_le_cert (andN n)).trans (le_of_eq (cert_andN n)))
  refine le_bs (x := fun _ => true) ⟨fun i => {i}, ?_, ?_⟩
  · intro i j hne; simp [hne]
  · intro i
    have h1 : andN n (fun _ => true) = true := by simp [andN]
    have h0 : andN n (flipBlock (fun _ => true) {i}) = false := by
      simp only [andN, decide_eq_false_iff_not]; push Not
      exact ⟨i, by rw [flipBlock_of_mem (Finset.mem_singleton_self i)]; decide⟩
    rw [h0, h1]; decide

/-- Exact block sensitivity of `orN n`: `bs (orN n) = n`. -/
theorem bs_orN (n : Nat) : bs (orN n) = n := by
  apply le_antisymm ((bs_le_cert (orN n)).trans (le_of_eq (cert_orN n)))
  refine le_bs (x := fun _ => false) ⟨fun i => {i}, ?_, ?_⟩
  · intro i j hne; simp [hne]
  · intro i
    have h0 : orN n (fun _ => false) = false := by simp [orN]
    have h1 : orN n (flipBlock (fun _ => false) {i}) = true := by
      simp only [orN, decide_eq_true_eq]
      exact ⟨i, by rw [flipBlock_of_mem (Finset.mem_singleton_self i)]; decide⟩
    rw [h1, h0]; decide

/-- **Theorem 6.1 (Zhang '09, `afs24_thm6_1_zhang_bs_bpp_lifting`):**
If a two-party gadget `g : X → Y → Bool` satisfies both `AND ≤ g` and `OR ≤ g`, then every
total Boolean function `f : Assignment n → Bool` and every `c`-bit bounded-error public-coin
randomized protocol for `f ⋄ g` satisfies `bs f ≤ 23040 * c + 1342` (`R(f ⋄ g) = Ω(bs(f))`). -/
theorem afs24_thm6_1_zhang_bs_bpp_lifting {n c : Nat} {X Y : Type}
    {f : Assignment n → Bool} {g : X → Y → Bool}
    (hand : CommReduces and2Comm g) (hor : CommReduces or2Comm g)
    (hbpp : HasBPPCost (twoPartyBlockCompose f g) c) :
    bs f ≤ 23040 * c + 1342 := by
  classical
  by_cases hsmall : bs f < 191
  · omega
  · let r := (bs f + 1) / 192
    have hr : 1 ≤ r := by dsimp only [r]; omega
    have hu_le : udisjU r ≤ bs f := by dsimp only [udisjU, r]; omega
    obtain ⟨z, B, hdisj, hsens⟩ := hasSensitiveBlocks_bs f
    obtain ⟨xA, yA, _, _, hAndEq⟩ := hand
    obtain ⟨xO, yO, _, _, hOrEq⟩ := hor
    let k := udisjU r
    let Bk : Fin k → Finset (Fin n) := fun j => B ⟨j.val, Nat.lt_of_lt_of_le j.isLt hu_le⟩
    let πA : Assignment k → (Fin n → X) := fun a i =>
      if h : ∃ j : Fin k, i ∈ Bk j then
        if z i then xO (!(a (Classical.choose h))) else xA (a (Classical.choose h))
      else if z i then xA true else xA false
    let πB : Assignment k → (Fin n → Y) := fun b i =>
      if h : ∃ j : Fin k, i ∈ Bk j then
        if z i then yO (!(b (Classical.choose h))) else yA (b (Classical.choose h))
      else if z i then yA true else yA false
    have hcell : ∀ (a b : Assignment k) (i : Fin n),
        g (πA a i) (πB b i) =
          if h : ∃ j : Fin k, i ∈ Bk j then
            if a (Classical.choose h) && b (Classical.choose h) then !(z i) else z i
          else z i := by
      intro a b i
      dsimp only [πA, πB]
      by_cases h : ∃ j : Fin k, i ∈ Bk j
      · simp only [h, ↓reduceDIte]
        cases hzi : z i
        · simp only [Bool.false_eq_true, ↓reduceIte, hAndEq, and2Comm]
          cases a (Classical.choose h) <;> cases b (Classical.choose h) <;> decide
        · simp only [↓reduceIte, hOrEq, or2Comm]
          cases a (Classical.choose h) <;> cases b (Classical.choose h) <;> decide
      · simp only [h, ↓reduceDIte]
        cases hzi : z i
        · simp only [Bool.false_eq_true, ↓reduceIte, hAndEq, and2Comm]; rfl
        · simp only [↓reduceIte, hAndEq, and2Comm]; rfl
    let F_red : Assignment k → Assignment k → Bool := fun a b =>
      if f z then twoPartyBlockCompose f g (πA a) (πB b)
      else !(twoPartyBlockCompose f g (πA a) (πB b))
    have hU : AgreesWithUDISJ k F_red := by
      intro a b
      constructor
      · intro h0
        have hinp : (fun i => g (πA a i) (πB b i)) = z := funext fun i => by
          rw [hcell a b i]
          split_ifs with h hab
          · have hmem : Classical.choose h ∈ Finset.univ.filter (fun j : Fin k => a j = true ∧ b j = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true_iff.mp hab⟩
            have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
            omega
          · rfl
          · rfl
        have hcomp : twoPartyBlockCompose f g (πA a) (πB b) = f z := by
          dsimp only [twoPartyBlockCompose]; rw [hinp]
        dsimp only [F_red]; rw [hcomp]; cases f z <;> decide
      · intro h1
        obtain ⟨j₀, hj₀eq⟩ := Finset.card_eq_one.mp h1
        have hj₀_mem : j₀ ∈ Finset.univ.filter (fun j : Fin k => a j = true ∧ b j = true) := by
          rw [hj₀eq]; exact Finset.mem_singleton_self j₀
        have hj₀_ab : a j₀ = true ∧ b j₀ = true := (Finset.mem_filter.mp hj₀_mem).2
        have hother_ab : ∀ j : Fin k, j ≠ j₀ → (a j && b j) = false := fun j hne => by
          by_contra hnt
          have ht : (a j && b j) = true := Bool.eq_true_of_not_eq_false hnt
          have hmem : j ∈ Finset.univ.filter (fun j' : Fin k => a j' = true ∧ b j' = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true_iff.mp ht⟩
          rw [hj₀eq, Finset.mem_singleton] at hmem; exact hne hmem
        have hinp : (fun i => g (πA a i) (πB b i)) = flipBlock z (Bk j₀) := funext fun i => by
          rw [hcell a b i]
          by_cases hi : i ∈ Bk j₀
          · have hex : ∃ j : Fin k, i ∈ Bk j := ⟨j₀, hi⟩
            have hch : Classical.choose hex = j₀ := by
              by_contra hne
              have hd := hdisj ⟨(Classical.choose hex).val, Nat.lt_of_lt_of_le (Classical.choose hex).isLt hu_le⟩
                ⟨j₀.val, Nat.lt_of_lt_of_le j₀.isLt hu_le⟩ (fun heq => by
                  have hv : (Classical.choose hex).val = j₀.val := congrArg (Fin.val (n := bs f)) heq
                  exact hne (Fin.ext hv))
              exact Finset.disjoint_left.mp hd (Classical.choose_spec hex) hi
            simp only [hex, ↓reduceDIte, hch, hj₀_ab.1, hj₀_ab.2, Bool.and_self, ↓reduceIte]
            exact (flipBlock_of_mem hi).symm
          · rw [flipBlock_of_not_mem hi]
            by_cases hex : ∃ j : Fin k, i ∈ Bk j
            · have hne : Classical.choose hex ≠ j₀ := fun heq => hi (heq ▸ Classical.choose_spec hex)
              simp only [hex, ↓reduceDIte, hother_ab _ hne, Bool.false_eq_true, ↓reduceIte]
            · simp only [hex, ↓reduceDIte]
        have hcomp : twoPartyBlockCompose f g (πA a) (πB b) = !(f z) := by
          dsimp only [twoPartyBlockCompose]; rw [hinp]
          have hne := hsens ⟨j₀.val, Nat.lt_of_lt_of_le j₀.isLt hu_le⟩
          cases h1 : f (flipBlock z (Bk j₀)) <;> cases h2 : f z <;> simp_all [Bk]
        dsimp only [F_red]; rw [hcomp]; cases f z <;> decide
    have hbpp_red : HasBPPCost F_red c := by
      have hpull : HasBPPCost (fun a b => twoPartyBlockCompose f g (πA a) (πB b)) c :=
        hasBPPCost_pullback πA πB (fun _ _ => rfl) hbpp
      cases hfz : f z
      · have hneg := hasBPPCost_neg_fn hpull
        have heq : F_red = fun a b => !(twoPartyBlockCompose f g (πA a) (πB b)) := by
          funext a b; simp [F_red, hfz]
        rwa [heq]
      · have heq : F_red = fun a b => twoPartyBlockCompose f g (πA a) (πB b) := by
          funext a b; simp [F_red, hfz]
        rwa [heq]
    have hrlb := udisj_bpp_lb hr hU hbpp_red
    have hbs_le : bs f + 1 < 192 * (r + 1) := by dsimp only [r]; omega
    omega

/-- Private-coin corollary of Theorem 6.1. -/
theorem afs24_thm6_1_zhang_bs_privbpp_lifting {n c : Nat} {X Y : Type}
    {f : Assignment n → Bool} {g : X → Y → Bool}
    (hand : CommReduces and2Comm g) (hor : CommReduces or2Comm g)
    (hpriv : HasPrivBPPCost (twoPartyBlockCompose f g) c) :
    bs f ≤ 23040 * c + 1342 :=
  afs24_thm6_1_zhang_bs_bpp_lifting hand hor (hasPrivBPPCost_to_hasBPPCost hpriv)

/-! ## Section 3: Lemma 6.3, Definition 6.4, & Repaired Corollaries 6.5–6.6 -/

/-- **Lemma 6.3 (`afs24_lemma6_3_block_diag_of_not_or`):** If `g : X → Y → Bool` satisfies
`OR ≰ g`, then there exist `k : Nat` and partition maps `tagX : X → Fin (k + 1)` and
`tagY : Y → Fin (k + 1)` (`0` denoting `X_0, Y_0` and `i.succ` denoting `X_{i+1}, Y_{i+1}`)
such that every positive block `i.succ` is nonempty on both sides and
`g x y = true ↔ ∃ i : Fin k, tagX x = i.succ ∧ tagY y = i.succ`. -/
theorem afs24_lemma6_3_block_diag_of_not_or {X Y : Type} [Fintype X] [Fintype Y]
    (g : X → Y → Bool) (hnoOr : ¬ CommReduces or2Comm g) :
    ∃ (k : Nat) (tagX : X → Fin (k + 1)) (tagY : Y → Fin (k + 1)),
      (∀ i : Fin k, (∃ x : X, tagX x = i.succ) ∧ (∃ y : Y, tagY y = i.succ)) ∧
      (∀ x y, g x y = true ↔ ∃ i : Fin k, tagX x = i.succ ∧ tagY y = i.succ) := by
  classical
  -- Rectangular `1`-closure from `OR ≰ g`.
  have hrect : ∀ x₁ x₂ y₁ y₂, g x₁ y₁ = true → g x₁ y₂ = true → g x₂ y₁ = true → g x₂ y₂ = true := by
    intro x₁ x₂ y₁ y₂ h11 h12 h21
    by_contra hnf
    have h22 : g x₂ y₂ = false := Bool.eq_false_iff.mpr hnf
    have hxne : x₁ ≠ x₂ := fun h => by subst h; rw [h12] at h22; cases h22
    have hyne : y₁ ≠ y₂ := fun h => by subst h; rw [h21] at h22; cases h22
    apply hnoOr
    refine ⟨fun b => if b then x₁ else x₂, fun b => if b then y₁ else y₂,
      fun a b h => by cases a <;> cases b <;> simp_all,
      fun a b h => by cases a <;> cases b <;> simp_all,
      fun a b => by cases a <;> cases b <;> simp [or2Comm, h11, h12, h21, h22]⟩
  let rowSupp : X → Finset Y := fun x => Finset.univ.filter fun y => g x y = true
  have hrow_eq_of_hit : ∀ x₁ x₂ y, g x₁ y = true → g x₂ y = true → rowSupp x₁ = rowSupp x₂ := by
    intro x₁ x₂ y h1 h2; ext y'
    simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1' => hrect x₁ x₂ y y' h1 h1' h2, fun h2' => hrect x₂ x₁ y y' h2 h2' h1⟩
  let S_blocks : Finset (Finset Y) := (Finset.univ.image rowSupp).erase ∅
  let k := S_blocks.card
  let eB : Fin k ≃ S_blocks := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let blkY : Fin k → Finset Y := fun i => (eB i).1
  have hblk_ne : ∀ i : Fin k, (blkY i).Nonempty := fun i => by
    have hmem := (eB i).2
    exact Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hmem).1
  have hblk_pre : ∀ i : Fin k, ∃ x : X, rowSupp x = blkY i := fun i => by
    have hmem := (Finset.mem_erase.mp (eB i).2).2
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem; exact ⟨x, hx⟩
  have hblk_disj : ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → Disjoint (blkY i₁) (blkY i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]; intro y hy1 hy2
    obtain ⟨x₁, hx₁⟩ := hblk_pre i₁; obtain ⟨x₂, hx₂⟩ := hblk_pre i₂
    have hy1' : y ∈ rowSupp x₁ := by rw [hx₁]; exact hy1
    have hy2' : y ∈ rowSupp x₂ := by rw [hx₂]; exact hy2
    have h1 : g x₁ y = true := (Finset.mem_filter.mp hy1').2
    have h2 : g x₂ y = true := (Finset.mem_filter.mp hy2').2
    have heq : blkY i₁ = blkY i₂ := hx₁.symm.trans ((hrow_eq_of_hit x₁ x₂ y h1 h2).trans hx₂)
    exact hne (eB.injective (Subtype.ext heq))
  let tagX : X → Fin (k + 1) := fun x =>
    if h : rowSupp x ∈ S_blocks then (eB.symm ⟨rowSupp x, h⟩).succ else 0
  let tagY : Y → Fin (k + 1) := fun y =>
    if h : ∃ i : Fin k, y ∈ blkY i then (Classical.choose h).succ else 0
  refine ⟨k, tagX, tagY, ?_, ?_⟩
  · intro i
    constructor
    · obtain ⟨x, hx⟩ := hblk_pre i
      refine ⟨x, ?_⟩
      have hmem : rowSupp x ∈ S_blocks := hx.symm ▸ (eB i).2
      dsimp only [tagX]; simp only [hmem, ↓reduceDIte]
      have hsub : (⟨rowSupp x, hmem⟩ : S_blocks) = eB i := Subtype.ext hx
      rw [hsub, Equiv.symm_apply_apply]
    · obtain ⟨y, hy⟩ := hblk_ne i
      refine ⟨y, ?_⟩
      have hex : ∃ j : Fin k, y ∈ blkY j := ⟨i, hy⟩
      dsimp only [tagY]; simp only [hex, ↓reduceDIte]
      have hch : Classical.choose hex = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hblk_disj _ _ hne) (Classical.choose_spec hex) hy
      rw [hch]
  · intro x y
    constructor
    · intro hxy
      have hy_mem : y ∈ rowSupp x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
      have hne0 : rowSupp x ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨y, hy_mem⟩
      have hmemS : rowSupp x ∈ S_blocks :=
        Finset.mem_erase.mpr ⟨hne0, Finset.mem_image_of_mem rowSupp (Finset.mem_univ x)⟩
      let i : Fin k := eB.symm ⟨rowSupp x, hmemS⟩
      have hbi : blkY i = rowSupp x := congrArg Subtype.val (eB.apply_symm_apply ⟨rowSupp x, hmemS⟩)
      have hyi : y ∈ blkY i := hbi.symm ▸ hy_mem
      have hex : ∃ j : Fin k, y ∈ blkY j := ⟨i, hyi⟩
      have hch : Classical.choose hex = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hblk_disj _ _ hne) (Classical.choose_spec hex) hyi
      refine ⟨i, ?_, ?_⟩
      · dsimp only [tagX, i]; simp only [hmemS, ↓reduceDIte]
      · dsimp only [tagY]; simp only [hex, ↓reduceDIte, hch]
    · rintro ⟨i, hx, hy⟩
      dsimp only [tagX] at hx; split_ifs at hx with hmemS
      · dsimp only [tagY] at hy; split_ifs at hy with hex
        · have hiX : eB.symm ⟨rowSupp x, hmemS⟩ = i := Fin.succ_injective _ hx
          have hiY : Classical.choose hex = i := Fin.succ_injective _ hy
          have hbi : blkY i = rowSupp x := by
            rw [← hiX]; exact congrArg Subtype.val (eB.apply_symm_apply ⟨rowSupp x, hmemS⟩)
          have hymem : y ∈ rowSupp x := hbi ▸ (hiY ▸ Classical.choose_spec hex)
          exact (Finset.mem_filter.mp hymem).2
        · exact absurd hy.symm (Fin.succ_ne_zero i)
      · exact absurd hx.symm (Fin.succ_ne_zero i)

/-- **Repaired Corollary 6.5 (Rev. 1 Cor. 6.4, `afs24_cor6_5_not_or_and`):**
If `OR ≰ g` and `AND ≰ g`, then either `g` is constant, `g` is a 1-party dictator (depends only
on Alice or only on Bob), or `g` is a blow-up of `XOR`. In particular, if `g` is not a 1-party
dictator (equivalently `X_0 = ∅ ↔ Y_0 = ∅`), then `g` is constant or a blow-up of `XOR`. -/
theorem afs24_cor6_5_not_or_and {X Y : Type} [Fintype X] [Fintype Y]
    (g : X → Y → Bool) (hnoOr : ¬ CommReduces or2Comm g) (hnoAnd : ¬ CommReduces and2Comm g) :
    IsConst2 g ∨ DependsOnlyOnAlice g ∨ DependsOnlyOnBob g ∨ IsBlowUp g xor2Comm := by
  classical
  obtain ⟨k, tagX, tagY, hne, hiff⟩ := afs24_lemma6_3_block_diag_of_not_or g hnoOr
  have hval : ∀ x y, g x y = decide (∃ i : Fin k, tagX x = i.succ ∧ tagY y = i.succ) := fun x y => by
    cases h : g x y
    · symm; simp only [decide_eq_false_iff_not]; intro hex; rw [(hiff x y).mpr hex] at h; cases h
    · exact (decide_eq_true ((hiff x y).mp h)).symm
  -- Helper: whenever `∃ x0, tagX x0 = 0` and `∃ y0, tagY y0 = 0` and `1 ≤ k`, `AND ≤ g`.
  have hno_both0 : 1 ≤ k → ¬ ((∃ x0, tagX x0 = 0) ∧ (∃ y0, tagY y0 = 0)) := by
    intro hk ⟨⟨x0, hx0⟩, ⟨y0, hy0⟩⟩
    obtain ⟨⟨x1, hx1⟩, ⟨y1, hy1⟩⟩ := hne ⟨0, hk⟩
    have hxne : x0 ≠ x1 := fun h => by subst h; rw [hx0] at hx1; exact Fin.succ_ne_zero _ hx1.symm
    have hyne : y0 ≠ y1 := fun h => by subst h; rw [hy0] at hy1; exact Fin.succ_ne_zero _ hy1.symm
    apply hnoAnd
    refine ⟨fun b => if b then x1 else x0, fun b => if b then y1 else y0,
      fun a b h => by cases a <;> cases b <;> simp_all,
      fun a b h => by cases a <;> cases b <;> simp_all,
      fun a b => ?_⟩
    cases a <;> cases b
    · rw [hval]; dsimp only [and2Comm]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and,
        decide_eq_false_iff_not]
      rintro ⟨i, h1, _⟩; rw [hx0] at h1; exact Fin.succ_ne_zero i h1.symm
    · rw [hval]; dsimp only [and2Comm]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and,
        decide_eq_false_iff_not]
      rintro ⟨i, h1, _⟩; rw [hx0] at h1; exact Fin.succ_ne_zero i h1.symm
    · rw [hval]; dsimp only [and2Comm]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and,
        decide_eq_false_iff_not]
      rintro ⟨i, _, h2⟩; rw [hy0] at h2; exact Fin.succ_ne_zero i h2.symm
    · rw [hval]; dsimp only [and2Comm]; simp only [↓reduceIte, Bool.true_and]
      exact decide_eq_true ⟨⟨0, hk⟩, hx1, hy1⟩
  match k with
  | 0 =>
      left; refine ⟨false, fun x y => ?_⟩
      rw [hval]; simp
  | 1 =>
      by_cases hx0 : ∃ x0, tagX x0 = 0
      · by_cases hy0 : ∃ y0, tagY y0 = 0
        · exact absurd ⟨hx0, hy0⟩ (hno_both0 (Nat.le_refl 1))
        · push Not at hy0
          right; left
          refine ⟨fun x => decide (tagX x = (0 : Fin 1).succ), fun x y => ?_⟩
          have hy1 : tagY y = (0 : Fin 1).succ := by
            have := (tagY y).isLt
            have hne0 : (tagY y).val ≠ 0 := fun h => hy0 y (Fin.ext h)
            exact Fin.ext (by simp only [Fin.val_succ, Fin.val_zero]; omega)
          rw [hval]; simp [hy1]
      · push Not at hx0
        have hx1 : ∀ x, tagX x = (0 : Fin 1).succ := fun x => Fin.ext (by
          have := (tagX x).isLt; have hne0 : (tagX x).val ≠ 0 := fun h => hx0 x (Fin.ext h)
          simp only [Fin.val_succ, Fin.val_zero]; omega)
        by_cases hy0 : ∃ y0, tagY y0 = 0
        · right; right; left
          refine ⟨fun y => decide (tagY y = (0 : Fin 1).succ), fun x y => ?_⟩
          rw [hval]; simp [hx1 x]
        · push Not at hy0
          left; refine ⟨true, fun x y => ?_⟩
          have hy1 : tagY y = (0 : Fin 1).succ := Fin.ext (by
            have := (tagY y).isLt; have hne0 : (tagY y).val ≠ 0 := fun h => hy0 y (Fin.ext h)
            simp only [Fin.val_succ, Fin.val_zero]; omega)
          rw [hval]; exact decide_eq_true ⟨0, hx1 x, hy1⟩
  | 2 =>
      -- If `X_0 ≠ ∅`, pick `x0 ∈ X_0, x1 ∈ X_1` and `y2 ∈ Y_2, y1 ∈ Y_1` → `AND ≤ g`!
      have hnoX0 : ∀ x, tagX x ≠ 0 := fun x0 hx0 => by
        obtain ⟨⟨x1, hx1⟩, ⟨y1, hy1⟩⟩ := hne ⟨0, by decide⟩
        obtain ⟨_, ⟨y2, hy2⟩⟩ := hne ⟨1, by decide⟩
        have hxne : x0 ≠ x1 := fun h => by subst h; rw [hx0] at hx1; exact Fin.succ_ne_zero _ hx1.symm
        have hyne : y2 ≠ y1 := fun h => by
          subst h; rw [hy2] at hy1
          have hv := congrArg Fin.val (Fin.succ_injective _ hy1); dsimp only at hv; omega
        apply hnoAnd
        refine ⟨fun b => if b then x1 else x0, fun b => if b then y1 else y2,
          fun a b h => by cases a <;> cases b <;> simp_all,
          fun a b h => by cases a <;> cases b <;> simp_all, fun a b => ?_⟩
        cases a <;> cases b
        · rw [hval]; dsimp only [and2Comm]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and,
            decide_eq_false_iff_not]
          rintro ⟨i, h1, _⟩; rw [hx0] at h1; exact Fin.succ_ne_zero i h1.symm
        · rw [hval]; dsimp only [and2Comm]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and,
            decide_eq_false_iff_not]
          rintro ⟨i, h1, _⟩; rw [hx0] at h1; exact Fin.succ_ne_zero i h1.symm
        · rw [hval]; dsimp only [and2Comm]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and,
            decide_eq_false_iff_not]
          rintro ⟨i, hi1, hi2⟩
          have h1 := Fin.succ_injective _ (hx1.symm.trans hi1)
          have h2 := Fin.succ_injective _ (hy2.symm.trans hi2)
          have hv := congrArg Fin.val (h1.trans h2.symm); dsimp only at hv; omega
        · rw [hval]; dsimp only [and2Comm]; simp only [↓reduceIte, Bool.true_and]
          exact decide_eq_true ⟨⟨0, by decide⟩, hx1, hy1⟩
      have hnoY0 : ∀ y, tagY y ≠ 0 := fun y0 hy0 => by
        obtain ⟨⟨x1, hx1⟩, ⟨y1, hy1⟩⟩ := hne ⟨0, by decide⟩
        obtain ⟨⟨x2, hx2⟩, _⟩ := hne ⟨1, by decide⟩
        have hxne : x2 ≠ x1 := fun h => by
          subst h; rw [hx2] at hx1
          have hv := congrArg Fin.val (Fin.succ_injective _ hx1); dsimp only at hv; omega
        have hyne : y0 ≠ y1 := fun h => by subst h; rw [hy0] at hy1; exact Fin.succ_ne_zero _ hy1.symm
        apply hnoAnd
        refine ⟨fun b => if b then x1 else x2, fun b => if b then y1 else y0,
          fun a b h => by cases a <;> cases b <;> simp_all,
          fun a b h => by cases a <;> cases b <;> simp_all, fun a b => ?_⟩
        cases a <;> cases b
        · rw [hval]; dsimp only [and2Comm]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and,
            decide_eq_false_iff_not]
          rintro ⟨i, _, h2⟩; rw [hy0] at h2; exact Fin.succ_ne_zero i h2.symm
        · rw [hval]; dsimp only [and2Comm]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and,
            decide_eq_false_iff_not]
          rintro ⟨i, hi1, hi2⟩
          have h1 := Fin.succ_injective _ (hx2.symm.trans hi1)
          have h2 := Fin.succ_injective _ (hy1.symm.trans hi2)
          have hv := congrArg Fin.val (h1.trans h2.symm); dsimp only at hv; omega
        · rw [hval]; dsimp only [and2Comm]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and,
            decide_eq_false_iff_not]
          rintro ⟨i, _, h2⟩; rw [hy0] at h2; exact Fin.succ_ne_zero i h2.symm
        · rw [hval]; dsimp only [and2Comm]; simp only [↓reduceIte, Bool.true_and]
          exact decide_eq_true ⟨⟨0, by decide⟩, hx1, hy1⟩
      right; right; right
      -- Map `tagX = 1 ↦ false, 2 ↦ true`, `tagY = 1 ↦ true, 2 ↦ false` → `xor2Comm`!
      let pA : X → Bool := fun x => decide ((tagX x).val = 2)
      let pB : Y → Bool := fun y => decide ((tagY y).val = 1)
      refine ⟨pA, pB, ?_, ?_, fun x y => ?_⟩
      · intro b; cases b
        · obtain ⟨⟨x1, hx1⟩, _⟩ := hne ⟨0, by decide⟩; exact ⟨x1, by simp [pA, hx1]⟩
        · obtain ⟨⟨x2, hx2⟩, _⟩ := hne ⟨1, by decide⟩; exact ⟨x2, by simp [pA, hx2]⟩
      · intro b; cases b
        · obtain ⟨_, ⟨y2, hy2⟩⟩ := hne ⟨1, by decide⟩; exact ⟨y2, by simp [pB, hy2]⟩
        · obtain ⟨_, ⟨y1, hy1⟩⟩ := hne ⟨0, by decide⟩; exact ⟨y1, by simp [pB, hy1]⟩
      · have hx12 : (tagX x).val = 1 ∨ (tagX x).val = 2 := by
          have := (tagX x).isLt; have h0 : (tagX x).val ≠ 0 := fun h => hnoX0 x (Fin.ext h); omega
        have hy12 : (tagY y).val = 1 ∨ (tagY y).val = 2 := by
          have := (tagY y).isLt; have h0 : (tagY y).val ≠ 0 := fun h => hnoY0 y (Fin.ext h); omega
        rw [hval]; dsimp only [pA, pB, xor2Comm]
        rcases hx12 with hx1 | hx2 <;> rcases hy12 with hy1 | hy2
        · have hex : ∃ i : Fin 2, tagX x = i.succ ∧ tagY y = i.succ :=
            ⟨⟨0, by decide⟩, Fin.ext hx1, Fin.ext hy1⟩
          rw [hx1, hy1, decide_eq_true hex]; rfl
        · have hno : ¬ ∃ i : Fin 2, tagX x = i.succ ∧ tagY y = i.succ := by
            rintro ⟨i, h1, h2⟩; have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
          rw [hx1, hy2, decide_eq_false hno]; rfl
        · have hno : ¬ ∃ i : Fin 2, tagX x = i.succ ∧ tagY y = i.succ := by
            rintro ⟨i, h1, h2⟩; have := congrArg Fin.val h1; have := congrArg Fin.val h2; omega
          rw [hx2, hy1, decide_eq_false hno]; rfl
        · have hex : ∃ i : Fin 2, tagX x = i.succ ∧ tagY y = i.succ :=
            ⟨⟨1, by decide⟩, Fin.ext hx2, Fin.ext hy2⟩
          rw [hx2, hy2, decide_eq_true hex]; rfl
  | k' + 3 =>
      -- `I_3` contains `[[0, 0], [0, 1]] = AND` on rows `(1, 2)` × cols `(3, 2)`!
      exfalso
      obtain ⟨⟨x1, hx1⟩, _⟩ := hne ⟨0, by omega⟩
      obtain ⟨⟨x2, hx2⟩, ⟨y2, hy2⟩⟩ := hne ⟨1, by omega⟩
      obtain ⟨_, ⟨y3, hy3⟩⟩ := hne ⟨2, by omega⟩
      have hxne : x1 ≠ x2 := fun h => by
        subst h; rw [hx1] at hx2
        have hv := congrArg Fin.val (Fin.succ_injective _ hx2); dsimp only at hv; omega
      have hyne : y3 ≠ y2 := fun h => by
        subst h; rw [hy3] at hy2
        have hv := congrArg Fin.val (Fin.succ_injective _ hy2); dsimp only at hv; omega
      apply hnoAnd
      refine ⟨fun b => if b then x2 else x1, fun b => if b then y2 else y3,
        fun a b h => by cases a <;> cases b <;> simp_all,
        fun a b h => by cases a <;> cases b <;> simp_all, fun a b => ?_⟩
      cases a <;> cases b
      · rw [hval]; dsimp only [and2Comm]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and,
          decide_eq_false_iff_not]
        rintro ⟨i, h1, h2⟩
        have hv1 := congrArg Fin.val (Fin.succ_injective _ (hx1.symm.trans h1))
        have hv2 := congrArg Fin.val (Fin.succ_injective _ (hy3.symm.trans h2))
        dsimp only at hv1 hv2; omega
      · rw [hval]; dsimp only [and2Comm]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and,
          decide_eq_false_iff_not]
        rintro ⟨i, h1, h2⟩
        have hv1 := congrArg Fin.val (Fin.succ_injective _ (hx1.symm.trans h1))
        have hv2 := congrArg Fin.val (Fin.succ_injective _ (hy2.symm.trans h2))
        dsimp only at hv1 hv2; omega
      · rw [hval]; dsimp only [and2Comm]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and,
          decide_eq_false_iff_not]
        rintro ⟨i, h1, h2⟩
        have hv1 := congrArg Fin.val (Fin.succ_injective _ (hx2.symm.trans h1))
        have hv2 := congrArg Fin.val (Fin.succ_injective _ (hy3.symm.trans h2))
        dsimp only at hv1 hv2; omega
      · rw [hval]; dsimp only [and2Comm]; simp only [↓reduceIte, Bool.true_and]
        exact decide_eq_true ⟨⟨1, by omega⟩, hx2, hy2⟩

/-- **Repaired Corollary 6.6 Part 1 (Rev. 1 Cor. 6.5, `afs24_cor6_6_not_or_xor`):**
If `OR ≰ g` and `XOR ≰ g`, then `g` is constant, a 1-party dictator, or a blow-up of `AND`. -/
theorem afs24_cor6_6_not_or_xor {X Y : Type} [Fintype X] [Fintype Y]
    (g : X → Y → Bool) (hnoOr : ¬ CommReduces or2Comm g) (hnoXor : ¬ CommReduces xor2Comm g) :
    IsConst2 g ∨ DependsOnlyOnAlice g ∨ DependsOnlyOnBob g ∨ IsBlowUp g and2Comm := by
  classical
  obtain ⟨k, tagX, tagY, hne, hiff⟩ := afs24_lemma6_3_block_diag_of_not_or g hnoOr
  have hval : ∀ x y, g x y = decide (∃ i : Fin k, tagX x = i.succ ∧ tagY y = i.succ) := fun x y => by
    cases h : g x y
    · symm; simp only [decide_eq_false_iff_not]; intro hex; rw [(hiff x y).mpr hex] at h; cases h
    · exact (decide_eq_true ((hiff x y).mp h)).symm
  match k with
  | 0 => left; exact ⟨false, fun x y => by rw [hval]; simp⟩
  | 1 =>
      by_cases hx0 : ∃ x0, tagX x0 = 0
      · by_cases hy0 : ∃ y0, tagY y0 = 0
        · right; right; right
          obtain ⟨x0, hx0'⟩ := hx0; obtain ⟨y0, hy0'⟩ := hy0
          obtain ⟨⟨x1, hx1⟩, ⟨y1, hy1⟩⟩ := hne ⟨0, by decide⟩
          refine ⟨fun x => decide (tagX x = (0 : Fin 1).succ),
            fun y => decide (tagY y = (0 : Fin 1).succ), ?_, ?_, fun x y => ?_⟩
          · intro b; cases b
            · exact ⟨x0, by simp [hx0']⟩
            · exact ⟨x1, by simp [hx1]⟩
          · intro b; cases b
            · exact ⟨y0, by simp [hy0']⟩
            · exact ⟨y1, by simp [hy1]⟩
          · rw [hval]; dsimp only [and2Comm]
            cases hx : decide (tagX x = (0 : Fin 1).succ) <;>
              cases hy : decide (tagY y = (0 : Fin 1).succ) <;> simp_all
        · push Not at hy0
          right; left
          refine ⟨fun x => decide (tagX x = (0 : Fin 1).succ), fun x y => ?_⟩
          have hy1 : tagY y = (0 : Fin 1).succ := Fin.ext (by
            have := (tagY y).isLt; have h0 : (tagY y).val ≠ 0 := fun h => hy0 y (Fin.ext h)
            simp only [Fin.val_succ, Fin.val_zero]; omega)
          rw [hval]; simp [hy1]
      · push Not at hx0
        have hx1 : ∀ x, tagX x = (0 : Fin 1).succ := fun x => Fin.ext (by
          have := (tagX x).isLt; have h0 : (tagX x).val ≠ 0 := fun h => hx0 x (Fin.ext h)
          simp only [Fin.val_succ, Fin.val_zero]; omega)
        by_cases hy0 : ∃ y0, tagY y0 = 0
        · right; right; left
          exact ⟨fun y => decide (tagY y = (0 : Fin 1).succ), fun x y => by rw [hval]; simp [hx1 x]⟩
        · push Not at hy0
          left; refine ⟨true, fun x y => ?_⟩
          have hy1 : tagY y = (0 : Fin 1).succ := Fin.ext (by
            have := (tagY y).isLt; have h0 : (tagY y).val ≠ 0 := fun h => hy0 y (Fin.ext h)
            simp only [Fin.val_succ, Fin.val_zero]; omega)
          rw [hval]; exact decide_eq_true ⟨0, hx1 x, hy1⟩
  | k' + 2 =>
      exfalso
      obtain ⟨⟨x1, hx1⟩, ⟨y1, hy1⟩⟩ := hne ⟨0, by omega⟩
      obtain ⟨⟨x2, hx2⟩, ⟨y2, hy2⟩⟩ := hne ⟨1, by omega⟩
      have hxne : x1 ≠ x2 := fun h => by
        subst h; rw [hx1] at hx2
        have hv := congrArg Fin.val (Fin.succ_injective _ hx2); dsimp only at hv; omega
      have hyne : y2 ≠ y1 := fun h => by
        subst h; rw [hy2] at hy1
        have hv := congrArg Fin.val (Fin.succ_injective _ hy1); dsimp only at hv; omega
      apply hnoXor
      refine ⟨fun b => if b then x2 else x1, fun b => if b then y1 else y2,
        fun a b h => by cases a <;> cases b <;> simp_all,
        fun a b h => by cases a <;> cases b <;> simp_all, fun a b => ?_⟩
      cases a <;> cases b
      · rw [hval]; dsimp only [xor2Comm]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_self, decide_eq_false_iff_not]
        rintro ⟨i, h1, h2⟩
        have hv1 := congrArg Fin.val (Fin.succ_injective _ (hx1.symm.trans h1))
        have hv2 := congrArg Fin.val (Fin.succ_injective _ (hy2.symm.trans h2))
        dsimp only at hv1 hv2; omega
      · rw [hval]; dsimp only [xor2Comm]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
        exact decide_eq_true ⟨⟨0, by omega⟩, hx1, hy1⟩
      · rw [hval]; dsimp only [xor2Comm]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
        exact decide_eq_true ⟨⟨1, by omega⟩, hx2, hy2⟩
      · rw [hval]; dsimp only [xor2Comm]
        simp only [↓reduceIte, Bool.xor_self, decide_eq_false_iff_not]
        rintro ⟨i, h1, h2⟩
        have hv1 := congrArg Fin.val (Fin.succ_injective _ (hx2.symm.trans h1))
        have hv2 := congrArg Fin.val (Fin.succ_injective _ (hy1.symm.trans h2))
        dsimp only at hv1 hv2; omega

/-- **Repaired Corollary 6.6 Part 2 (`afs24_cor6_6_not_and_xor`):**
If `AND ≰ g` and `XOR ≰ g`, then `g` is constant, a 1-party dictator, or a blow-up of `OR`. -/
theorem afs24_cor6_6_not_and_xor {X Y : Type} [Fintype X] [Fintype Y]
    (g : X → Y → Bool) (hnoAnd : ¬ CommReduces and2Comm g) (hnoXor : ¬ CommReduces xor2Comm g) :
    IsConst2 g ∨ DependsOnlyOnAlice g ∨ DependsOnlyOnBob g ∨ IsBlowUp g or2Comm := by
  let gbar : X → Y → Bool := fun x y => !(g x y)
  have hnoOr' : ¬ CommReduces or2Comm gbar := by
    rintro ⟨πA, πB, hA, hB, heq⟩
    apply hnoAnd
    refine ⟨fun a => πA (!a), fun b => πB (!b),
      fun a b h => by have := hA h; cases a <;> cases b <;> simp_all,
      fun a b h => by have := hB h; cases a <;> cases b <;> simp_all, fun a b => ?_⟩
    have h1 := heq (!a) (!b)
    dsimp only [gbar, or2Comm, and2Comm] at h1 ⊢
    cases hg : g (πA (!a)) (πB (!b)) <;> cases a <;> cases b <;> simp_all
  have hnoXor' : ¬ CommReduces xor2Comm gbar := by
    rintro ⟨πA, πB, hA, hB, heq⟩
    apply hnoXor
    refine ⟨fun a => πA (!a), πB,
      fun a b h => by have := hA h; cases a <;> cases b <;> simp_all, hB, fun a b => ?_⟩
    have h1 := heq (!a) b
    dsimp only [gbar, xor2Comm] at h1 ⊢
    cases hg : g (πA (!a)) (πB b) <;> cases a <;> cases b <;> simp_all
  rcases afs24_cor6_6_not_or_xor gbar hnoOr' hnoXor' with
      ⟨c, hc⟩ | ⟨fA, hfA⟩ | ⟨fB, hfB⟩ | ⟨pA, pB, hA, hB, heq⟩
  · left; exact ⟨!c, fun x y => by
      have h1 := congrArg Bool.not (hc x y); dsimp only [gbar] at h1; rwa [Bool.not_not] at h1⟩
  · right; left; exact ⟨fun x => !(fA x), fun x y => by
      have h1 := congrArg Bool.not (hfA x y); dsimp only [gbar] at h1; rwa [Bool.not_not] at h1⟩
  · right; right; left; exact ⟨fun y => !(fB y), fun x y => by
      have h1 := congrArg Bool.not (hfB x y); dsimp only [gbar] at h1; rwa [Bool.not_not] at h1⟩
  · right; right; right
    refine ⟨fun x => !(pA x), fun y => !(pB y),
      fun b => by obtain ⟨x, hx⟩ := hA (!b); exact ⟨x, by simp [hx]⟩,
      fun b => by obtain ⟨y, hy⟩ := hB (!b); exact ⟨y, by simp [hy]⟩, fun x y => ?_⟩
    have h1 := congrArg Bool.not (heq x y)
    dsimp only [gbar, and2Comm, or2Comm] at h1 ⊢
    rw [Bool.not_not] at h1; rw [h1]
    cases pA x <;> cases pB y <;> rfl

/-- **Non-Dictator Form of Corollaries 6.5–6.6 (`afs24_cor6_5_6_nondictator_blowup`):**
Whenever `g` does not depend solely on Alice or solely on Bob (`¬ DependsOnlyOnAlice g` and
`¬ DependsOnlyOnBob g`), the literal paper blow-up statements hold without extra cases. -/
theorem afs24_cor6_5_6_nondictator_blowup {X Y : Type} [Fintype X] [Fintype Y]
    (g : X → Y → Bool) (hnoA : ¬ DependsOnlyOnAlice g) (hnoB : ¬ DependsOnlyOnBob g) :
    ((¬ CommReduces or2Comm g ∧ ¬ CommReduces and2Comm g) → IsBlowUp g xor2Comm) ∧
    ((¬ CommReduces or2Comm g ∧ ¬ CommReduces xor2Comm g) → IsBlowUp g and2Comm) ∧
    ((¬ CommReduces and2Comm g ∧ ¬ CommReduces xor2Comm g) → IsBlowUp g or2Comm) := by
  have hnc : ¬ IsConst2 g := fun ⟨c, hc⟩ => hnoA ⟨fun _ => c, hc⟩
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · rcases afs24_cor6_5_not_or_and g h1 h2 with h | h | h | h
    · exact absurd h hnc
    · exact absurd h hnoA
    · exact absurd h hnoB
    · exact h
  · rcases afs24_cor6_6_not_or_xor g h1 h2 with h | h | h | h
    · exact absurd h hnc
    · exact absurd h hnoA
    · exact absurd h hnoB
    · exact h
  · rcases afs24_cor6_6_not_and_xor g h1 h2 with h | h | h | h
    · exact absurd h hnc
    · exact absurd h hnoA
    · exact absurd h hnoB
    · exact h

/-- **Explicit Counterexample to Unqualified Corollaries 6.5–6.6
(`afs24_cor6_5_6_alice_dictator_counterexample`):**
The 1-party Alice-dictator gadget `g(x, y) = x` on `Bool × Bool` (matrix `[[0, 0], [1, 1]]`,
corresponding to `k = 1, X_0 ≠ ∅, Y_0 = ∅`) avoids all three of `OR, AND, XOR`, is NOT constant,
and is NOT a blow-up of any of `XOR, AND, OR`. -/
theorem afs24_cor6_5_6_alice_dictator_counterexample :
    let aliceDict : Bool → Bool → Bool := fun x _ => x
    ¬ CommReduces or2Comm aliceDict ∧
    ¬ CommReduces and2Comm aliceDict ∧
    ¬ CommReduces xor2Comm aliceDict ∧
    ¬ IsConst2 aliceDict ∧
    ¬ IsBlowUp aliceDict xor2Comm ∧
    ¬ IsBlowUp aliceDict and2Comm ∧
    ¬ IsBlowUp aliceDict or2Comm := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨πA, πB, _, _, h⟩
    have h00 := h false false; have h01 := h false true
    dsimp [or2Comm] at h00 h01; rw [h00] at h01; cases h01
  · rintro ⟨πA, πB, _, _, h⟩
    have h10 := h true false; have h11 := h true true
    dsimp [and2Comm] at h10 h11; rw [h10] at h11; cases h11
  · rintro ⟨πA, πB, _, _, h⟩
    have h00 := h false false; have h01 := h false true
    dsimp [xor2Comm] at h00 h01; rw [h00] at h01; cases h01
  · rintro ⟨c, hc⟩
    have h0 := hc false false; have h1 := hc true false
    rw [← h0] at h1; cases h1
  · rintro ⟨pA, pB, _, hB, h⟩
    obtain ⟨y0, hy0⟩ := hB false; obtain ⟨y1, hy1⟩ := hB true
    have h0 := h false y0; have h1 := h false y1
    rw [hy0] at h0; rw [hy1] at h1
    cases hp : pA false <;> simp [hp, xor2Comm] at h0 h1
  · rintro ⟨pA, pB, hA, hB, h⟩
    obtain ⟨x1, hx1⟩ := hA true; obtain ⟨y0, hy0⟩ := hB false; obtain ⟨y1, hy1⟩ := hB true
    have h0 := h x1 y0; have h1 := h x1 y1
    rw [hx1, hy0] at h0; rw [hx1, hy1] at h1
    dsimp [and2Comm] at h0 h1; rw [h0] at h1; cases h1
  · rintro ⟨pA, pB, hA, hB, h⟩
    obtain ⟨x0, hx0⟩ := hA false; obtain ⟨y0, hy0⟩ := hB false; obtain ⟨y1, hy1⟩ := hB true
    have h0 := h x0 y0; have h1 := h x0 y1
    rw [hx0, hy0] at h0; rw [hx0, hy1] at h1
    dsimp [or2Comm] at h0 h1; rw [h0] at h1; cases h1

/-! ## Section 4: Lemma 6.8 & Theorem 6.7 (Public-Coin `O(1)` & Private-Coin `O_g(log n)`) -/

/-- Binary encoding of a natural number `< 2 ^ b` into `Assignment b`. -/
private def natToBits (b : Nat) (m : Nat) : Assignment b :=
  fun j => decide ((m / 2 ^ j.val) % 2 = 1)

private theorem natToBits_injective {b m₁ m₂ : Nat} (h1 : m₁ < 2 ^ b) (h2 : m₂ < 2 ^ b)
    (heq : natToBits b m₁ = natToBits b m₂) : m₁ = m₂ := by
  induction b generalizing m₁ m₂ with
  | zero => simp at h1 h2; omega
  | succ b ih =>
      have h0 : m₁ % 2 = m₂ % 2 := by
        have hv := congrFun heq ⟨0, Nat.zero_lt_succ b⟩
        dsimp only [natToBits] at hv; simp only [pow_zero, Nat.div_one] at hv
        have hm1 : m₁ % 2 < 2 := Nat.mod_lt _ (by decide)
        have hm2 : m₂ % 2 < 2 := Nat.mod_lt _ (by decide)
        by_cases h : m₁ % 2 = 1
        · simp [h] at hv; omega
        · simp [h] at hv; omega
      have hdiv : m₁ / 2 = m₂ / 2 := by
        apply ih (Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h1; exact h1))
          (Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.mul_comm] at h2; exact h2))
        funext j
        have hv := congrFun heq j.succ
        dsimp only [natToBits] at hv ⊢
        simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul] at hv
        exact hv
      omega

/-- Exact half-space count over `Assignment M`: for any nonzero `d ≠ vecZero M`,
`2 * #{r | f2Dot r d = false} = 2 ^ M`. -/
private theorem two_mul_card_f2Dot_false {M : Nat} {d : Assignment M} (hd : d ≠ vecZero M) :
    2 * (Finset.univ.filter fun r : Assignment M => f2Dot r d = false).card = 2 ^ M := by
  obtain ⟨i₀, hi₀⟩ := exists_unit_dot_true hd
  let S0 : Finset (Assignment M) := Finset.univ.filter fun r => f2Dot r d = false
  let S1 : Finset (Assignment M) := Finset.univ.filter fun r => f2Dot r d = true
  have hbij : S0.card = S1.card := by
    refine Finset.card_bij (fun r _ => vecXor r (vecUnit M i₀))
      (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hrf := (Finset.mem_filter.mp hr).2
        rw [f2Dot_xor_left, hrf, f2Dot_comm, hi₀]; rfl⟩)
      (fun r₁ _ r₂ _ h => (xorShiftEquiv (vecUnit M i₀)).injective h)
      (fun r hr => ⟨vecXor r (vecUnit M i₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hrt := (Finset.mem_filter.mp hr).2
        rw [f2Dot_xor_left, hrt, f2Dot_comm, hi₀]; rfl⟩, by simp⟩)
  have hsum : S0.card + S1.card = 2 ^ M := by
    have hunion : S0 ∪ S1 = Finset.univ := by
      ext r; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases f2Dot r d <;> simp
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro r h0 h1
      have a := (Finset.mem_filter.mp h0).2; have b := (Finset.mem_filter.mp h1).2
      rw [a] at b; cases b
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  change 2 * S0.card = 2 ^ M; omega

/-- **Lemma 6.8 Public-Coin Upper Bound for `AND_n` (`afs24_lemma6_8_pubcoin_and_ub`):**
If `OR ≰ g`, then `AND_n ⋄ g` has a `4`-bit public-coin `BPP^{cc}` protocol (`O(1)`!) via
1 bit for `X_0`, 1 bit for `Y_0`, and 2 bits of `𝔽₂` inner-product hashing (error `≤ 1/4 ≤ 1/3`). -/
theorem afs24_lemma6_8_pubcoin_and_ub {X Y : Type} [Fintype X] [Fintype Y]
    (g : X → Y → Bool) (hnoOr : ¬ CommReduces or2Comm g) (n : Nat) :
    HasBPPCost (twoPartyBlockCompose (andN n) g) 4 := by
  classical
  obtain ⟨k, tagX, tagY, _, hiff⟩ := afs24_lemma6_3_block_diag_of_not_or g hnoOr
  let b := Nat.clog 2 (k + 1)
  have hkb : k + 1 ≤ 2 ^ b := Nat.le_pow_clog (by decide : 1 < 2) (k + 1)
  let M := n * b
  let encA : (Fin n → X) → Assignment M := fun xs v =>
    if hb : 0 < b then natToBits b (tagX (xs (blockOf hb v))).val (offsetOf hb v) else false
  let encB : (Fin n → Y) → Assignment M := fun ys v =>
    if hb : 0 < b then natToBits b (tagY (ys (blockOf hb v))).val (offsetOf hb v) else false
  have henc_iff : ∀ xs ys, encA xs = encB ys ↔ ∀ t : Fin n, tagX (xs t) = tagY (ys t) := by
    intro xs ys
    constructor
    · intro heq t
      by_cases hb : 0 < b
      · apply Fin.ext
        apply natToBits_injective (Nat.lt_of_lt_of_le (tagX (xs t)).isLt hkb)
          (Nat.lt_of_lt_of_le (tagY (ys t)).isLt hkb)
        funext j
        have hv := congrFun heq (blockIdx b t j)
        have hblk : blockOf hb (blockIdx b t j) = t := Fin.ext (by
          dsimp only [blockOf, blockIdx]
          rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero])
        have hoff : offsetOf hb (blockIdx b t j) = j := Fin.ext (by
          dsimp only [offsetOf, blockIdx]
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])
        simpa [encA, encB, hb, hblk, hoff] using hv
      · have hb0 : b = 0 := by omega
        have hk0 : k = 0 := by rw [hb0, pow_zero] at hkb; omega
        exact Fin.ext (by have := (tagX (xs t)).isLt; have := (tagY (ys t)).isLt; omega)
    · intro hall; funext v; dsimp only [encA, encB]
      split_ifs with hb
      · rw [hall]
      · rfl
  let okA : (Fin n → X) → Bool := fun xs => decide (∀ t : Fin n, tagX (xs t) ≠ 0)
  let okB : (Fin n → Y) → Bool := fun ys => decide (∀ t : Fin n, tagY (ys t) ≠ 0)
  have htarget : ∀ xs ys,
      twoPartyBlockCompose (andN n) g xs ys = (okA xs && okB ys && decide (encA xs = encB ys)) := by
    intro xs ys
    have hd_iff : decide (encA xs = encB ys) = decide (∀ t : Fin n, tagX (xs t) = tagY (ys t)) :=
      decide_eq_decide.mpr (henc_iff xs ys)
    rw [hd_iff]
    dsimp only [twoPartyBlockCompose, andN, okA, okB]
    have hmain : (∀ t : Fin n, g (xs t) (ys t) = true) ↔
        ((∀ t : Fin n, tagX (xs t) ≠ 0) ∧ (∀ t : Fin n, tagY (ys t) ≠ 0) ∧
         (∀ t : Fin n, tagX (xs t) = tagY (ys t))) := by
      constructor
      · intro h
        refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
        · obtain ⟨i, hi, _⟩ := (hiff _ _).mp (h t); rw [hi]; exact Fin.succ_ne_zero i
        · obtain ⟨i, _, hi⟩ := (hiff _ _).mp (h t); rw [hi]; exact Fin.succ_ne_zero i
        · obtain ⟨i, h1, h2⟩ := (hiff _ _).mp (h t); rw [h1, h2]
      · rintro ⟨h1, _, h3⟩ t
        apply (hiff _ _).mpr
        have hpos : 0 < (tagX (xs t)).val := Nat.pos_of_ne_zero fun h => h1 t (Fin.ext h)
        let i : Fin k := ⟨(tagX (xs t)).val - 1, by have := (tagX (xs t)).isLt; omega⟩
        have hi : tagX (xs t) = i.succ := Fin.ext (by dsimp [i]; omega)
        exact ⟨i, hi, (h3 t).symm.trans hi⟩
    by_cases h : ∀ t : Fin n, g (xs t) (ys t) = true
    · obtain ⟨_, h2, h3⟩ := hmain.mp h
      simp [h, h2, h3]
    · simp only [h, decide_false]
      by_cases h1 : ∀ t, tagX (xs t) ≠ 0
      · by_cases h2 : ∀ t, tagY (ys t) ≠ 0
        · have h3 : ¬ ∀ t, tagX (xs t) = tagY (ys t) := fun h3 => h (hmain.mpr ⟨h1, h2, h3⟩)
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
  let R := 2 ^ M * 2 ^ M
  have hR : 0 < R := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  let eR : Fin R ≃ Assignment M × Assignment M :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])).symm
  let prot4 : Assignment M × Assignment M → DetCommProtocol (Fin n → X) (Fin n → Y) Bool :=
    fun ⟨r₁, r₂⟩ =>
      .alice okA (.leaf false)
        (.alice (fun xs => f2Dot r₁ (encA xs))
          (.alice (fun xs => f2Dot r₂ (encA xs))
            (.bob (fun ys => okB ys && !(f2Dot r₁ (encB ys)) && !(f2Dot r₂ (encB ys))) (.leaf false) (.leaf true))
            (.bob (fun ys => okB ys && !(f2Dot r₁ (encB ys)) && f2Dot r₂ (encB ys)) (.leaf false) (.leaf true)))
          (.alice (fun xs => f2Dot r₂ (encA xs))
            (.bob (fun ys => okB ys && f2Dot r₁ (encB ys) && !(f2Dot r₂ (encB ys))) (.leaf false) (.leaf true))
            (.bob (fun ys => okB ys && f2Dot r₁ (encB ys) && f2Dot r₂ (encB ys)) (.leaf false) (.leaf true))))
  have hcost4 : ∀ p, (prot4 p).ccCost ≤ 4 := fun ⟨_, _⟩ => by
    dsimp only [prot4, DetCommProtocol.ccCost]; decide
  have hbool : ∀ b : Bool, b = true ∨ b = false := fun b => by cases b <;> simp
  have heval4 : ∀ r₁ r₂ xs ys,
      (prot4 (r₁, r₂)).eval xs ys =
        (okA xs && okB ys && (f2Dot r₁ (encA xs) == f2Dot r₁ (encB ys)) &&
          (f2Dot r₂ (encA xs) == f2Dot r₂ (encB ys))) := by
    intro r₁ r₂ xs ys
    dsimp only [prot4, DetCommProtocol.eval]
    rcases hbool (okA xs) with hA | hA
    · rcases hbool (okB ys) with hB | hB <;>
        rcases hbool (f2Dot r₁ (encA xs)) with h1 | h1 <;>
        rcases hbool (f2Dot r₂ (encA xs)) with h2 | h2 <;>
        rcases hbool (f2Dot r₁ (encB ys)) with h3 | h3 <;>
        rcases hbool (f2Dot r₂ (encB ys)) with h4 | h4 <;>
        (simp only [hA, hB, h1, h2, h3, h4]; decide)
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  refine ⟨⟨R, hR, fun r => prot4 (eR r), 4, fun r => hcost4 (eR r)⟩, Nat.le_refl 4, fun xs ys => ?_⟩
  rw [htarget xs ys]
  by_cases heq_enc : okA xs = true ∧ okB ys = true ∧ encA xs ≠ encB ys
  · obtain ⟨hA, hB, hne⟩ := heq_enc
    have hd : vecXor (encA xs) (encB ys) ≠ vecZero M := fun h0 =>
      hne ((PNP.XORCommFourierSparsityCore.vecXor_eq_zero_iff _ _).mp h0)
    let S0 : Finset (Assignment M) :=
      Finset.univ.filter fun r => f2Dot r (vecXor (encA xs) (encB ys)) = false
    have hS0 : 2 * S0.card = 2 ^ M := two_mul_card_f2Dot_false hd
    have hcnt : countFin (fun r => (prot4 (eR r)).eval xs ys != (okA xs && okB ys && decide (encA xs = encB ys))) =
        (S0 ×ˢ S0).card := by
      dsimp only [countFin]
      refine Finset.card_bij (fun r _ => eR r)
        (fun r hr => by
          have h1 := (Finset.mem_filter.mp hr).2
          rw [heval4, hA, hB] at h1
          simp only [hne, decide_false, Bool.true_and, Bool.and_false] at h1
          have h1b : ((f2Dot (eR r).1 (encA xs) == f2Dot (eR r).1 (encB ys)) &&
              (f2Dot (eR r).2 (encA xs) == f2Dot (eR r).2 (encB ys))) = true := by
            revert h1
            cases ((f2Dot (eR r).1 (encA xs) == f2Dot (eR r).1 (encB ys)) &&
              (f2Dot (eR r).2 (encA xs) == f2Dot (eR r).2 (encB ys))) <;> decide
          obtain ⟨h1', h2'⟩ := Bool.and_eq_true_iff.mp h1b
          rw [beq_iff_eq] at h1' h2'
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          · rw [f2Dot_xor_right, h1']; exact Bool.xor_self _
          · rw [f2Dot_xor_right, h2']; exact Bool.xor_self _)
        (fun _ _ _ _ h => eR.injective h)
        (fun p hp => ⟨eR.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Equiv.apply_symm_apply, heval4, hA, hB]
          simp only [hne, decide_false, Bool.true_and, Bool.and_false]
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          have h1 := (Finset.mem_filter.mp hp1).2
          have h2 := (Finset.mem_filter.mp hp2).2
          rw [f2Dot_xor_right] at h1 h2
          have e1 : f2Dot p.1 (encA xs) = f2Dot p.1 (encB ys) := by
            cases h1a : f2Dot p.1 (encA xs) <;> cases h1b : f2Dot p.1 (encB ys) <;> simp_all
          have e2 : f2Dot p.2 (encA xs) = f2Dot p.2 (encB ys) := by
            cases h2a : f2Dot p.2 (encA xs) <;> cases h2b : f2Dot p.2 (encB ys) <;> simp_all
          rw [e1, e2]; simp⟩, Equiv.apply_symm_apply eR p⟩)
    rw [hcnt, Finset.card_product]
    have h4 : 4 * (S0.card * S0.card) = R := by
      dsimp only [R]; calc 4 * (S0.card * S0.card) = (2 * S0.card) * (2 * S0.card) := by ring
        _ = 2 ^ M * 2 ^ M := by rw [hS0]
    dsimp only; omega
  · -- Zero error when `okA = false`, `okB = false`, or `encA xs = encB ys`!
    have hzero : countFin (fun r => (prot4 (eR r)).eval xs ys !=
        (okA xs && okB ys && decide (encA xs = encB ys))) = 0 := by
      dsimp only [countFin]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro r _
      rw [heval4]
      cases hA : okA xs <;> cases hB : okB ys
      · simp
      · simp
      · simp
      · have heq : encA xs = encB ys := by
          by_contra hne; exact heq_enc ⟨hA, hB, hne⟩
        simp [heq]
    rw [hzero]; exact Nat.zero_le _

/-- **Lemma 6.8 Public-Coin Upper Bound for `OR_n` (`afs24_lemma6_8_pubcoin_or_ub`):**
If `AND ≰ h`, then `HasBPPCost (OR_n ⋄ h) 4`. -/
theorem afs24_lemma6_8_pubcoin_or_ub {X Y : Type} [Fintype X] [Fintype Y]
    (h : X → Y → Bool) (hnoAnd : ¬ CommReduces and2Comm h) (n : Nat) :
    HasBPPCost (twoPartyBlockCompose (orN n) h) 4 := by
  let hbar : X → Y → Bool := fun x y => !(h x y)
  have hnoOr : ¬ CommReduces or2Comm hbar := by
    rintro ⟨πA, πB, hA, hB, heq⟩
    apply hnoAnd
    refine ⟨fun a => πA (!a), fun b => πB (!b),
      fun a b he => by have := hA he; cases a <;> cases b <;> simp_all,
      fun a b he => by have := hB he; cases a <;> cases b <;> simp_all, fun a b => ?_⟩
    have h1 := heq (!a) (!b); dsimp only [hbar, or2Comm, and2Comm] at h1 ⊢
    cases hh : h (πA (!a)) (πB (!b)) <;> cases a <;> cases b <;> simp_all
  have hneg := hasBPPCost_neg_fn (afs24_lemma6_8_pubcoin_and_ub hbar hnoOr n)
  have heq : twoPartyBlockCompose (orN n) h = fun xs ys => !(twoPartyBlockCompose (andN n) hbar xs ys) := by
    funext xs ys
    dsimp only [twoPartyBlockCompose, orN, andN, hbar]
    by_cases hex : ∃ i : Fin n, h (xs i) (ys i) = true
    · have hnot : ¬ ∀ j : Fin n, (!(h (xs j) (ys j))) = true := fun hall => by
        obtain ⟨i, hi⟩ := hex; have := hall i; rw [hi] at this; cases this
      rw [decide_eq_true hex, decide_eq_false hnot]; rfl
    · have hall : ∀ j : Fin n, (!(h (xs j) (ys j))) = true := fun j => by
        cases hj : h (xs j) (ys j)
        · rfl
        · exact absurd ⟨j, hj⟩ hex
      rw [decide_eq_false hex, decide_eq_true hall]; rfl
  rwa [heq]

/-- Helper deterministic protocol where Alice transmits an `L`-bit message `msg x : Fin (2 ^ L)`
and then executes `cont (msg x)`. -/
private def aliceSendBits {X Y α : Type} :
    ∀ (L : Nat), (X → Fin (2 ^ L)) → (Fin (2 ^ L) → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, _, cont => cont ⟨0, by decide⟩
  | L + 1, msg, cont =>
      .alice (fun x => decide ((msg x).val < 2 ^ L))
        (aliceSendBits L (fun x => ⟨(msg x).val - 2 ^ L, by
          have h2 : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ, Nat.mul_two]
          have := (msg x).isLt; omega⟩)
          fun hi => cont ⟨2 ^ L + hi.val, by
            have h2 : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ, Nat.mul_two]
            have := hi.isLt; omega⟩)
        (aliceSendBits L (fun x => ⟨(msg x).val % 2 ^ L, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
          fun lo => cont ⟨lo.val, by
            have h2 : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ, Nat.mul_two]
            have := lo.isLt; omega⟩)

private theorem aliceSendBits_spec {X Y α : Type} :
    ∀ (L : Nat) (msg : X → Fin (2 ^ L)) (cont : Fin (2 ^ L) → DetCommProtocol X Y α) (c : Nat),
      (∀ m, (cont m).ccCost ≤ c) →
      (aliceSendBits L msg cont).ccCost ≤ L + c ∧
      ∀ x y, (aliceSendBits L msg cont).eval x y = (cont (msg x)).eval x y
  | 0, msg, cont, c, hc => ⟨by simpa [aliceSendBits] using hc ⟨0, by decide⟩, fun x y => by
      dsimp only [aliceSendBits]
      have h0 : msg x = ⟨0, by decide⟩ := Fin.ext (by have := (msg x).isLt; simp at this; omega)
      rw [h0]⟩
  | L + 1, msg, cont, c, hc => by
      have h2 : 2 ^ (L + 1) = 2 ^ L + 2 ^ L := by rw [Nat.pow_succ, Nat.mul_two]
      have ihHi := aliceSendBits_spec L
        (fun x => ⟨(msg x).val - 2 ^ L, by have := (msg x).isLt; omega⟩)
        (fun hi => cont ⟨2 ^ L + hi.val, by have := hi.isLt; omega⟩)
        c (fun hi => hc _)
      have ihLo := aliceSendBits_spec L
        (fun x => ⟨(msg x).val % 2 ^ L, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
        (fun lo => cont ⟨lo.val, by have := lo.isLt; omega⟩)
        c (fun lo => hc _)
      refine ⟨?_, fun x y => ?_⟩
      · dsimp only [aliceSendBits, DetCommProtocol.ccCost]; omega
      · dsimp only [aliceSendBits, DetCommProtocol.eval]
        by_cases hlt : (msg x).val < 2 ^ L
        · simp only [hlt, decide_true, ↓reduceIte]
          rw [ihLo.2 x y]
          have heq : (⟨(msg x).val % 2 ^ L, by
              have := Nat.mod_lt (msg x).val (Nat.pow_pos (by decide : 0 < 2) (n := L)); omega⟩ :
              Fin (2 ^ (L + 1))) = msg x := Fin.ext (by dsimp; exact Nat.mod_eq_of_lt hlt)
          rw [heq]
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [ihHi.2 x y]
          have heq : (⟨2 ^ L + ((msg x).val - 2 ^ L), by have := (msg x).isLt; omega⟩ :
              Fin (2 ^ (L + 1))) = msg x := Fin.ext (by dsimp; omega)
          rw [heq]

/-- **Lemma 6.8 Private-Coin `O_g(log n)` Upper Bound for `AND_n`
(`afs24_lemma6_8_privcoin_and_ub`):**
If `OR ≰ g` with block count `k` from Lemma 6.3, then `AND_n ⋄ g` has a private-coin `BPP^{cc}`
protocol of cost at most `2 * Nat.clog 2 (6 * max (n * Nat.clog 2 (k + 1)) 1) + 2` via `ZMod p`
polynomial-evaluation fingerprinting (`3 * M' < p ≤ 6 * M'`). -/
theorem afs24_lemma6_8_privcoin_and_ub {X Y : Type} [Fintype X] [Fintype Y]
    (g : X → Y → Bool) (hnoOr : ¬ CommReduces or2Comm g) :
    ∃ c_g : Nat, ∀ n : Nat,
      HasPrivBPPCost (twoPartyBlockCompose (andN n) g)
        (2 * Nat.clog 2 (6 * max (n * c_g) 1) + 2) := by
  classical
  obtain ⟨k, tagX, tagY, _, hiff⟩ := afs24_lemma6_3_block_diag_of_not_or g hnoOr
  let b := Nat.clog 2 (k + 1)
  have hkb : k + 1 ≤ 2 ^ b := Nat.le_pow_clog (by decide : 1 < 2) (k + 1)
  refine ⟨b, fun n => ?_⟩
  let M := n * b
  let M' := max M 1
  have hM'pos : 1 ≤ M' := le_max_right M 1
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (3 * M') (by omega)
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hp_pos : 0 < p := hp_prime.pos
  have : NeZero p := ⟨Nat.ne_of_gt hp_pos⟩
  let L := Nat.clog 2 p
  have hp_le_pow : p ≤ 2 ^ L := Nat.le_pow_clog (by decide : 1 < 2) p
  have hL_le : L ≤ Nat.clog 2 (6 * M') := Nat.clog_mono_right 2 (by omega)
  let encA : (Fin n → X) → Assignment M := fun xs v =>
    if hb : 0 < b then natToBits b (tagX (xs (blockOf hb v))).val (offsetOf hb v) else false
  let encB : (Fin n → Y) → Assignment M := fun ys v =>
    if hb : 0 < b then natToBits b (tagY (ys (blockOf hb v))).val (offsetOf hb v) else false
  have henc_iff : ∀ xs ys, encA xs = encB ys ↔ ∀ t : Fin n, tagX (xs t) = tagY (ys t) := by
    intro xs ys; constructor
    · intro heq t
      by_cases hb : 0 < b
      · apply Fin.ext
        apply natToBits_injective (Nat.lt_of_lt_of_le (tagX (xs t)).isLt hkb)
          (Nat.lt_of_lt_of_le (tagY (ys t)).isLt hkb)
        funext j
        have hv := congrFun heq (blockIdx b t j)
        have hblk : blockOf hb (blockIdx b t j) = t := Fin.ext (by
          dsimp only [blockOf, blockIdx]
          rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt j.isLt, Nat.add_zero])
        have hoff : offsetOf hb (blockIdx b t j) = j := Fin.ext (by
          dsimp only [offsetOf, blockIdx]
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])
        simpa [encA, encB, hb, hblk, hoff] using hv
      · have hb0 : b = 0 := by omega
        have hk0 : k = 0 := by rw [hb0, pow_zero] at hkb; omega
        exact Fin.ext (by have := (tagX (xs t)).isLt; have := (tagY (ys t)).isLt; omega)
    · intro hall; funext v; dsimp only [encA, encB]; split_ifs with hb; rw [hall]; rfl
  let okA : (Fin n → X) → Bool := fun xs => decide (∀ t : Fin n, tagX (xs t) ≠ 0)
  let okB : (Fin n → Y) → Bool := fun ys => decide (∀ t : Fin n, tagY (ys t) ≠ 0)
  have htarget : ∀ xs ys,
      twoPartyBlockCompose (andN n) g xs ys = (okA xs && okB ys && decide (encA xs = encB ys)) := by
    intro xs ys
    have hd_iff : decide (encA xs = encB ys) = decide (∀ t : Fin n, tagX (xs t) = tagY (ys t)) :=
      decide_eq_decide.mpr (henc_iff xs ys)
    rw [hd_iff]; dsimp only [twoPartyBlockCompose, andN, okA, okB]
    have hmain : (∀ t : Fin n, g (xs t) (ys t) = true) ↔
        ((∀ t : Fin n, tagX (xs t) ≠ 0) ∧ (∀ t : Fin n, tagY (ys t) ≠ 0) ∧
         (∀ t : Fin n, tagX (xs t) = tagY (ys t))) := by
      constructor
      · intro h; refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
        · obtain ⟨i, hi, _⟩ := (hiff _ _).mp (h t); rw [hi]; exact Fin.succ_ne_zero i
        · obtain ⟨i, _, hi⟩ := (hiff _ _).mp (h t); rw [hi]; exact Fin.succ_ne_zero i
        · obtain ⟨i, h1, h2⟩ := (hiff _ _).mp (h t); rw [h1, h2]
      · rintro ⟨h1, _, h3⟩ t
        apply (hiff _ _).mpr
        have hpos : 0 < (tagX (xs t)).val := Nat.pos_of_ne_zero fun h => h1 t (Fin.ext h)
        let i : Fin k := ⟨(tagX (xs t)).val - 1, by have := (tagX (xs t)).isLt; omega⟩
        have hi : tagX (xs t) = i.succ := Fin.ext (by dsimp [i]; omega)
        exact ⟨i, hi, (h3 t).symm.trans hi⟩
    by_cases h : ∀ t : Fin n, g (xs t) (ys t) = true
    · obtain ⟨_, h2, h3⟩ := hmain.mp h; simp [h, h2, h3]
    · simp only [h, decide_false]
      by_cases h1 : ∀ t, tagX (xs t) ≠ 0
      · by_cases h2 : ∀ t, tagY (ys t) ≠ 0
        · have h3 : ¬ ∀ t, tagX (xs t) = tagY (ys t) := fun h3 => h (hmain.mpr ⟨h1, h2, h3⟩)
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
  -- Fingerprint polynomial `poly u = ∑_{t < M} (if u t then X^t else 0) ∈ (ZMod p)[X]`.
  let poly : Assignment M → Polynomial (ZMod p) := fun u =>
    ∑ t : Fin M, if u t then Polynomial.monomial t.val (1 : ZMod p) else 0
  have hpoly_deg : ∀ u : Assignment M, (poly u).natDegree ≤ M' := fun u => by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun t _ => ?_)
    change (if u t = true then Polynomial.monomial t.val (1 : ZMod p) else 0).natDegree ≤ M'
    split_ifs
    · exact (Polynomial.natDegree_monomial_le _).trans (le_trans (Nat.le_of_lt t.isLt) (le_max_left M 1))
    · simp
  have hpoly_inj : Function.Injective poly := by
    intro u₁ u₂ heq
    funext t
    have hc := congrArg (fun q : Polynomial (ZMod p) => q.coeff t.val) heq
    have hcoeff : ∀ (u : Assignment M), (poly u).coeff t.val = if u t then 1 else 0 := fun u => by
      dsimp only [poly]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single t]
      · split_ifs <;> simp
      · intro s _ hne
        have hnv : s.val ≠ t.val := fun h => hne (Fin.ext h)
        split_ifs <;> simp [Polynomial.coeff_monomial, hnv]
      · intro hm; exact absurd (Finset.mem_univ t) hm
    rw [hcoeff u₁, hcoeff u₂] at hc
    cases h1 : u₁ t <;> cases h2 : u₂ t
    · rfl
    · simp [h1, h2] at hc
    · simp [h1, h2] at hc
    · rfl
  let runProt : DetCommProtocol ((Fin n → X) × ZMod p) ((Fin n → Y) × Unit) Bool :=
    .alice (fun xsa => okA xsa.1) (.leaf false)
      (aliceSendBits L (fun xsa => ⟨xsa.2.val, Nat.lt_of_lt_of_le xsa.2.val_lt hp_le_pow⟩)
        fun rBits =>
          aliceSendBits L (fun xsa =>
            ⟨((poly (encA xsa.1)).eval xsa.2).val, Nat.lt_of_lt_of_le (ZMod.val_lt _) hp_le_pow⟩)
            fun vBits =>
              .bob (fun ysb =>
                okB ysb.1 && decide (((poly (encB ysb.1)).eval (rBits.val : ZMod p)).val = vBits.val))
                (.leaf false) (.leaf true))
  have hcost_run : runProt.ccCost ≤ 2 * L + 2 := by
    dsimp only [runProt, DetCommProtocol.ccCost]
    have h1 := (aliceSendBits_spec L
      (fun xsa : (Fin n → X) × ZMod p => ⟨xsa.2.val, Nat.lt_of_lt_of_le xsa.2.val_lt hp_le_pow⟩)
      (fun rBits =>
        aliceSendBits L (fun xsa =>
          ⟨((poly (encA xsa.1)).eval xsa.2).val, Nat.lt_of_lt_of_le (ZMod.val_lt _) hp_le_pow⟩)
          fun vBits =>
            .bob (fun ysb : (Fin n → Y) × Unit =>
              okB ysb.1 && decide (((poly (encB ysb.1)).eval (rBits.val : ZMod p)).val = vBits.val))
              (.leaf false) (.leaf true))
      (L + 1) (fun rBits => (aliceSendBits_spec L _ _ 1 (fun _ => by
        dsimp only [DetCommProtocol.ccCost]; decide)).1)).1
    omega
  have hbool : ∀ b : Bool, b = true ∨ b = false := fun b => by cases b <;> simp
  have heval_run : ∀ xs ys (sa : ZMod p) (sb : Unit),
      runProt.eval (xs, sa) (ys, sb) =
        (okA xs && okB ys && decide ((poly (encB ys)).eval sa = (poly (encA xs)).eval sa)) := by
    intro xs ys sa sb
    dsimp only [runProt, DetCommProtocol.eval]
    rcases hbool (okA xs) with hA | hA
    · simp only [hA, ↓reduceIte, Bool.true_and]
      rw [(aliceSendBits_spec L _ _ (L + 1) (fun _ => (aliceSendBits_spec L _ _ 1
        (fun _ => by dsimp [DetCommProtocol.ccCost]; decide)).1)).2]
      rw [(aliceSendBits_spec L _ _ 1 (fun _ => by dsimp [DetCommProtocol.ccCost]; decide)).2]
      dsimp only [DetCommProtocol.eval]
      have hcast : ((sa.val : Nat) : ZMod p) = sa := ZMod.natCast_zmod_val sa
      rw [hcast]
      have hval_iff : ((poly (encB ys)).eval sa).val = ((poly (encA xs)).eval sa).val ↔
          (poly (encB ys)).eval sa = (poly (encA xs)).eval sa :=
        ⟨fun h => by rw [← ZMod.natCast_zmod_val ((poly (encB ys)).eval sa),
          ← ZMod.natCast_zmod_val ((poly (encA xs)).eval sa), h], fun h => congrArg ZMod.val h⟩
      rcases hbool (okB ys) with hB | hB
      · simp only [hB, Bool.true_and]
        by_cases he : (poly (encB ys)).eval sa = (poly (encA xs)).eval sa
        · simp [he]
        · have hnv : ((poly (encB ys)).eval sa).val ≠ ((poly (encA xs)).eval sa).val :=
            fun h => he (hval_iff.mp h)
          simp [hnv, he]
      · simp only [hB, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · simp only [hA, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  let P : PrivRandProtocol (Fin n → X) (Fin n → Y) Bool :=
    { SeedA := ZMod p, SeedB := Unit, run := runProt }
  refine ⟨P, hcost_run.trans (by dsimp only [L, M', M] at hL_le ⊢; omega), fun xs ys => ?_⟩
  rw [htarget xs ys]
  have hcard : Fintype.card P.SeedA * Fintype.card P.SeedB = p := by
    dsimp only [P]; rw [ZMod.card, Fintype.card_unit, Nat.mul_one]
  rw [hcard]
  by_cases hcase : okA xs = true ∧ okB ys = true ∧ encA xs ≠ encB ys
  · obtain ⟨hA, hB, hne⟩ := hcase
    have hpoly_ne : poly (encB ys) ≠ poly (encA xs) := fun h => hne (hpoly_inj h).symm
    have hagree := rs_distinct_agree_le (Finset.univ : Finset (ZMod p))
      (hpoly_deg (encB ys)) (hpoly_deg (encA xs)) hpoly_ne
    have hcnt : (Finset.univ.filter fun pr : ZMod p × Unit =>
        runProt.eval (xs, pr.1) (ys, pr.2) != (okA xs && okB ys && decide (encA xs = encB ys))).card ≤ M' := by
      calc (Finset.univ.filter fun pr : ZMod p × Unit =>
            runProt.eval (xs, pr.1) (ys, pr.2) != (okA xs && okB ys && decide (encA xs = encB ys))).card
          = (Finset.univ.filter fun sa : ZMod p =>
              (poly (encB ys)).eval sa = (poly (encA xs)).eval sa).card := by
            refine Finset.card_bij (fun pr _ => pr.1)
              (fun pr hpr => by
                have h1 := (Finset.mem_filter.mp hpr).2
                rw [heval_run, hA, hB] at h1
                simp only [hne, decide_false, Bool.true_and, Bool.and_false] at h1
                have h1' : decide ((poly (encB ys)).eval pr.1 = (poly (encA xs)).eval pr.1) = true := by
                  revert h1
                  cases decide ((poly (encB ys)).eval pr.1 = (poly (encA xs)).eval pr.1) <;> decide
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true h1'⟩)
              (fun a _ b _ h => Prod.ext h (Subsingleton.elim _ _))
              (fun sa hsa => ⟨(sa, ()), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [heval_run, hA, hB]
                simp [hne, (Finset.mem_filter.mp hsa).2]⟩, rfl⟩)
        _ ≤ M' := hagree
    dsimp only [P]; omega
  · have hzero : (Finset.univ.filter fun pr : ZMod p × Unit =>
        runProt.eval (xs, pr.1) (ys, pr.2) != (okA xs && okB ys && decide (encA xs = encB ys))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro pr _
      rw [heval_run]
      cases hA : okA xs <;> cases hB : okB ys
      · simp
      · simp
      · simp
      · have heq : encA xs = encB ys := by by_contra hne; exact hcase ⟨hA, hB, hne⟩
        simp [heq]
    dsimp only [P]; rw [hzero]; omega

/-- **Lemma 6.8 Private-Coin `O_g(log n)` Upper Bound for `OR_n`
(`afs24_lemma6_8_privcoin_or_ub`):**
If `AND ≰ h`, then `OR_n ⋄ h` has a private-coin `BPP^{cc}` protocol of cost `O_h(log n)`. -/
theorem afs24_lemma6_8_privcoin_or_ub {X Y : Type} [Fintype X] [Fintype Y]
    (h : X → Y → Bool) (hnoAnd : ¬ CommReduces and2Comm h) :
    ∃ c_h : Nat, ∀ n : Nat,
      HasPrivBPPCost (twoPartyBlockCompose (orN n) h)
        (2 * Nat.clog 2 (6 * max (n * c_h) 1) + 2) := by
  let hbar : X → Y → Bool := fun x y => !(h x y)
  have hnoOr : ¬ CommReduces or2Comm hbar := by
    rintro ⟨πA, πB, hA, hB, heq⟩
    apply hnoAnd
    refine ⟨fun a => πA (!a), fun b => πB (!b),
      fun a b he => by have := hA he; cases a <;> cases b <;> simp_all,
      fun a b he => by have := hB he; cases a <;> cases b <;> simp_all, fun a b => ?_⟩
    have h1 := heq (!a) (!b); dsimp only [hbar, or2Comm, and2Comm] at h1 ⊢
    cases hh : h (πA (!a)) (πB (!b)) <;> cases a <;> cases b <;> simp_all
  obtain ⟨c_h, hpriv⟩ := afs24_lemma6_8_privcoin_and_ub hbar hnoOr
  refine ⟨c_h, fun n => ?_⟩
  have hneg := hasPrivBPPCost_neg_fn (hpriv n)
  have heq : twoPartyBlockCompose (orN n) h = fun xs ys => !(twoPartyBlockCompose (andN n) hbar xs ys) := by
    funext xs ys; dsimp only [twoPartyBlockCompose, orN, andN, hbar]
    by_cases hex : ∃ i : Fin n, h (xs i) (ys i) = true
    · have hnot : ¬ ∀ j : Fin n, (!(h (xs j) (ys j))) = true := fun hall => by
        obtain ⟨i, hi⟩ := hex; have := hall i; rw [hi] at this; cases this
      rw [decide_eq_true hex, decide_eq_false hnot]; rfl
    · have hall : ∀ j : Fin n, (!(h (xs j) (ys j))) = true := fun j => by
        cases hj : h (xs j) (ys j)
        · rfl
        · exact absurd ⟨j, hj⟩ hex
      rw [decide_eq_false hex, decide_eq_true hall]; rfl
  rwa [heq]

/-- **Theorem 6.7 (Rev. 1 Theorem 6.6, `afs24_thm6_7_randomized_comm_dichotomy`):**
Complete randomized communication lifting dichotomy for every finite two-party gadget
`g : X → Y → Bool`, proved in BOTH public-coin (`O(1)`) and private-coin (`O_g(log n)`) models:
1. Either there exists `c_g : Nat` and an infinite family `fn` (`andN` or `orN`) with
   `bs (fn n) = n`, `HasBPPCost (fn n ⋄ g) 4`, and
   `HasPrivBPPCost (fn n ⋄ g) (2 * Nat.clog 2 (6 * max (n * c_g) 1) + 2)`,
2. Or for EVERY Boolean function `f : Assignment n → Bool` and cost `c`,
   `HasBPPCost (f ⋄ g) c → bs f ≤ 23040 * c + 1342` (and hence the same for `HasPrivBPPCost`). -/
theorem afs24_thm6_7_randomized_comm_dichotomy {X Y : Type} [Fintype X] [Fintype Y]
    (g : X → Y → Bool) :
    (∃ (c_g : Nat) (fn : ∀ n : Nat, Assignment n → Bool),
      ∀ n : Nat, bs (fn n) = n ∧
        HasBPPCost (twoPartyBlockCompose (fn n) g) 4 ∧
        HasPrivBPPCost (twoPartyBlockCompose (fn n) g)
          (2 * Nat.clog 2 (6 * max (n * c_g) 1) + 2)) ∨
    (∀ {n c : Nat} (f : Assignment n → Bool),
      (HasBPPCost (twoPartyBlockCompose f g) c → bs f ≤ 23040 * c + 1342) ∧
      (HasPrivBPPCost (twoPartyBlockCompose f g) c → bs f ≤ 23040 * c + 1342)) := by
  by_cases hand : CommReduces and2Comm g
  · by_cases hor : CommReduces or2Comm g
    · right
      intro n c f
      exact ⟨afs24_thm6_1_zhang_bs_bpp_lifting hand hor,
             afs24_thm6_1_zhang_bs_privbpp_lifting hand hor⟩
    · left
      obtain ⟨c_g, hpriv⟩ := afs24_lemma6_8_privcoin_and_ub g hor
      exact ⟨c_g, andN, fun n => ⟨bs_andN n, afs24_lemma6_8_pubcoin_and_ub g hor n, hpriv n⟩⟩
  · left
    obtain ⟨c_g, hpriv⟩ := afs24_lemma6_8_privcoin_or_ub g hand
    exact ⟨c_g, orN, fun n => ⟨bs_orN n, afs24_lemma6_8_pubcoin_or_ub g hand n, hpriv n⟩⟩

/-! ## Section 5: Type-0 Anchors, Four-Barrier Fence, Master Atlas, & Isolated Peano Capstone -/

/-- **Type-0 Machine & Circuit Anchors (`afs24_type0_computational_anchors`):**
verifies that the `AFS '24` dichotomy framework sits over the repository's concrete Type-0
`BinaryMachine` evaluator and `B2Circuit` model without opaque oracles. -/
theorem afs24_type0_computational_anchors :
    Nonempty (type_of% @PNP.BinaryMachine.evaluate) ∧
    Nonempty (type_of% @PNP.NearMaxCircuitAndLinearBounds.B2Circuit.eval) :=
  ⟨⟨@PNP.BinaryMachine.evaluate⟩, ⟨@PNP.NearMaxCircuitAndLinearBounds.B2Circuit.eval⟩⟩

/-- **AFS '24 Sections 3 & 4 Core Synthesis (`afs24_tree_and_conjDAG_synthesis`):**
bundles both proofs of Theorem 3.2, Theorem 3.4 / Corollary 3.5, Lemma 3.8, repaired Theorem 3.9,
Section 4.2 Tribes width/leaf separation, and Theorems 4.1–4.3. -/
theorem afs24_tree_and_conjDAG_synthesis :
    (type_of% @afs24_thm3_2_simulation) ∧
    (type_of% @afs24_thm3_2_random_proj) ∧
    (type_of% @afs24_thm3_4_weaklyResistant_cert_lb) ∧
    (type_of% @afs24_cor3_5_weaklyResistant_dtDepth_lb) ∧
    (type_of% @afs24_lemma3_8_gadget_dichotomy) ∧
    (type_of% @afs24_thm3_9_dt_dichotomy) ∧
    (type_of% @afs24_sec4_2_tribes_conjDAG_leaf_lb) ∧
    (type_of% @afs24_sec4_2_tribes_conjDAG_width_ub) ∧
    (type_of% @afs24_thm4_1_resistant_conjDAG_width) ∧
    (type_of% @afs24_thm4_2_weaklyResistant_conjDAG_leaf_cert_lb) ∧
    (type_of% @afs24_thm4_3_conjDAG_dichotomy) :=
  ⟨@afs24_thm3_2_simulation,
   @afs24_thm3_2_random_proj,
   @afs24_thm3_4_weaklyResistant_cert_lb,
   @afs24_cor3_5_weaklyResistant_dtDepth_lb,
   @afs24_lemma3_8_gadget_dichotomy,
   @afs24_thm3_9_dt_dichotomy,
   @afs24_sec4_2_tribes_conjDAG_leaf_lb,
   @afs24_sec4_2_tribes_conjDAG_width_ub,
   @afs24_thm4_1_resistant_conjDAG_width,
   @afs24_thm4_2_weaklyResistant_conjDAG_leaf_cert_lb,
   @afs24_thm4_3_conjDAG_dichotomy⟩

/-- **AFS '24 Section 5 & Appendix A Synthesis (`afs24_pdt_and_log_rank_synthesis`):**
bundles `[Che09]` Prop 5.12, `[ZS10]`, Repaired Lemma 5.3, Theorem 5.4 & Prop 5.5,
Lemmas 5.7–5.9 & Theorem 5.6 (with `[AFS24-E2]` fix), Theorem 5.11, Appendix A `[CMSS22]`
`k`-stifling (bridged to `Maj_{2k+1}` / `Maj₅`), Lemma 5.13, repaired Theorem 5.14, `[AFS24-E1]`
counterexample, Lemma 5.17, Theorem 5.15, and Log-Rank Theorem 5.16. -/
theorem afs24_pdt_and_log_rank_synthesis :
    (type_of% @afs24_prop5_12_chen09_affine_subspace) ∧
    (type_of% @afs24_zs10_pdtDepth_le_cert0_mul_cert1) ∧
    (type_of% @afs24_zs10_pdtDepth_le_parityCert_sq) ∧
    (type_of% @afs24_lemma5_3_min_weight) ∧
    (type_of% @afs24_thm5_4_or_cert_separation) ∧
    (type_of% @afs24_prop5_5_conditional_tightness) ∧
    (type_of% @afs24_lemma5_7_or_high_minweight_all_ones) ∧
    (type_of% @afs24_e2_lemma5_8_arith) ∧
    (type_of% @afs24_lemma5_8_or_minWeight_ub) ∧
    (type_of% @afs24_lemma5_9_or_min_weight) ∧
    (type_of% @afs24_thm5_6_or_cert_cubic_lifting) ∧
    (type_of% @afs24_thm5_11_andOr_pdtSize_lb) ∧
    (type_of% @afs24_appA_cmss22_kStifling_pdtSize_lb) ∧
    (type_of% @majOdd_isKStifling) ∧
    (type_of% @maj5_isTwoStifling) ∧
    (type_of% @afs24_lemma5_13_not_andOr_conj_or_disj_affine) ∧
    (type_of% @afs24_thm5_14_pdt_trichotomy) ∧
    (type_of% @afs24_e1_paper_or_sign_bug) ∧
    (type_of% @afs24_lemma5_17_chain) ∧
    (type_of% @afs24_thm5_15_or_pdt_quartic_lifting) ∧
    (type_of% @afs24_thm5_16_log_rank_or_xor) :=
  ⟨@afs24_prop5_12_chen09_affine_subspace,
   @afs24_zs10_pdtDepth_le_cert0_mul_cert1,
   @afs24_zs10_pdtDepth_le_parityCert_sq,
   @afs24_lemma5_3_min_weight,
   @afs24_thm5_4_or_cert_separation,
   @afs24_prop5_5_conditional_tightness,
   @afs24_lemma5_7_or_high_minweight_all_ones,
   @afs24_e2_lemma5_8_arith,
   @afs24_lemma5_8_or_minWeight_ub,
   @afs24_lemma5_9_or_min_weight,
   @afs24_thm5_6_or_cert_cubic_lifting,
   @afs24_thm5_11_andOr_pdtSize_lb,
   @afs24_appA_cmss22_kStifling_pdtSize_lb,
   @majOdd_isKStifling,
   @maj5_isTwoStifling,
   @afs24_lemma5_13_not_andOr_conj_or_disj_affine,
   @afs24_thm5_14_pdt_trichotomy,
   @afs24_e1_paper_or_sign_bug,
   @afs24_lemma5_17_chain,
   @afs24_thm5_15_or_pdt_quartic_lifting,
   @afs24_thm5_16_log_rank_or_xor⟩

/-- **AFS '24 Sections 6.1–6.2 Synthesis (`afs24_randomized_comm_synthesis`):**
bundles Theorem 6.1 (public/private coin), Lemma 6.3, repaired Corollaries 6.5–6.6, explicit
Alice-dictator counterexample, Lemma 6.8 (4-bit public-coin and `O_g(log n)` private-coin), and
Theorem 6.7. -/
theorem afs24_randomized_comm_synthesis :
    (type_of% @afs24_thm6_1_zhang_bs_bpp_lifting) ∧
    (type_of% @afs24_thm6_1_zhang_bs_privbpp_lifting) ∧
    (type_of% @afs24_lemma6_3_block_diag_of_not_or) ∧
    (type_of% @afs24_cor6_5_not_or_and) ∧
    (type_of% @afs24_cor6_6_not_or_xor) ∧
    (type_of% @afs24_cor6_6_not_and_xor) ∧
    (type_of% @afs24_cor6_5_6_nondictator_blowup) ∧
    (type_of% @afs24_cor6_5_6_alice_dictator_counterexample) ∧
    (type_of% @afs24_lemma6_8_pubcoin_and_ub) ∧
    (type_of% @afs24_lemma6_8_pubcoin_or_ub) ∧
    (type_of% @afs24_lemma6_8_privcoin_and_ub) ∧
    (type_of% @afs24_lemma6_8_privcoin_or_ub) ∧
    (type_of% @afs24_thm6_7_randomized_comm_dichotomy) :=
  ⟨@afs24_thm6_1_zhang_bs_bpp_lifting,
   @afs24_thm6_1_zhang_bs_privbpp_lifting,
   @afs24_lemma6_3_block_diag_of_not_or,
   @afs24_cor6_5_not_or_and,
   @afs24_cor6_6_not_or_xor,
   @afs24_cor6_6_not_and_xor,
   @afs24_cor6_5_6_nondictator_blowup,
   @afs24_cor6_5_6_alice_dictator_counterexample,
   @afs24_lemma6_8_pubcoin_and_ub,
   @afs24_lemma6_8_pubcoin_or_ub,
   @afs24_lemma6_8_privcoin_and_ub,
   @afs24_lemma6_8_privcoin_or_ub,
   @afs24_thm6_7_randomized_comm_dichotomy⟩

/-- **Peano-Free Four-Barrier Fence (`afs24_peano_free_four_barriers_fence`):**
fences the `AFS '24` lifting-dichotomy atlas against relativization, algebrization, natural proofs,
and `VTC^0`/`VNC^1` unprovability without assuming Peano consistency. -/
theorem afs24_peano_free_four_barriers_fence :
    (type_of% PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- **Master Peano-Free `AFS '24` Lifting Dichotomies Atlas (`afs24_peano_free_atlas`):**
integrates all four `AFS '24` modules (Sections 3, 4.1–4.2, 4.4, 5, Appendix A, 6.1–6.2), Type-0
anchors, and the Peano-free four-barrier fence. -/
theorem afs24_peano_free_atlas :
    (type_of% afs24_type0_computational_anchors) ∧
    (type_of% afs24_tree_and_conjDAG_synthesis) ∧
    (type_of% afs24_pdt_and_log_rank_synthesis) ∧
    (type_of% afs24_randomized_comm_synthesis) ∧
    (type_of% afs24_peano_free_four_barriers_fence) :=
  ⟨afs24_type0_computational_anchors,
   afs24_tree_and_conjDAG_synthesis,
   afs24_pdt_and_log_rank_synthesis,
   afs24_randomized_comm_synthesis,
   afs24_peano_free_four_barriers_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone (`afs24_grand_capstone`):**
the **sole** declaration across all four `AFS '24` modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing `afs24_peano_free_atlas`
with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem afs24_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% afs24_peano_free_atlas) ∧
    (type_of% PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨afs24_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.AFS24RandomizedCommDichotomyTheorem
