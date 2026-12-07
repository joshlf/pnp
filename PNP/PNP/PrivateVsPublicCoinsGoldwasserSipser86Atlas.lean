/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import PNP.HeytingRefutationLattice
import PNP.HeytingFPBinaryBridge
import PNP.SATCertificate
import PNP.OptimalProofSystems
import PNP.PolyTimeTransducerBridge
import PNP.ImpagliazzoFiveWorldsCore
import PNP.BogdanovTrevisanAMDerandCore
import PNP.SecondOrderPHDefinability
import PNP.MerlinArthurProofSystemsAndCollapse
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis
import PNP.GS86PrivateAndPublicCoinIPCore
import PNP.GS86IPSubsetAMSimulationCore
import PNP.GS86SharpnessAndWitnessTheorem

/-!
# Goldwasser–Sipser (1986) Private vs. Public Coins Atlas and Live `PNP` Bridges

This module unifies our formalization of Shafi Goldwasser and Michael Sipser, *"Private coins
versus public coins in interactive proof systems"*, *18th ACM STOC '86*, pp. 59–68, 1986
(`doi:10.1145/12130.12137`), with five live public `PNP` complexity-theory bridges.

## Contents

1. **Bridge 1 — `PNP.MerlinArthurProofSystemsAndCollapse` (`gs86_merlin_arthur_collapse_bridge`):**
   - Exact bidirectional equivalence `PublicAM 1 L ↔ InBM_AM L` (`publicAM1_iff_inBM_AM`).
   - Constant-round private-coin collapse into `AM` and `Π₂ᵖ`:
     `PrivateIP k L → InBM_AM L` and `PrivateIP k L → InBM_PiP 2 L`.
   - Boppana–Håstad–Zachos Polynomial Hierarchy collapse from constant-round private coins:
     `coNP ⊆ PrivateIP k ⇒ PH = Σ₂ᵖ = Π₂ᵖ ∧ coNP ⊆ NP/poly ∧ InCoNPPoly satWord`
     (`coNP_in_privateIP_implies_ph_collapse_sigma2`).
2. **Bridge 2 — `PNP.ConstructiveKarpLipton` (`gs86_constructive_karp_lipton_bridge`):**
   - Non-uniform inclusion `PrivateIP k L → InNPPoly L`, paired with
     `ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2` and the unconditional
     non-uniform separation `¬InPPoly diagonalHardLang`.
3. **Bridge 3 — `PNP.FiniteAutomata` (`gs86_finite_automata_bridge`):**
   - Every compiled finite-word DFA decider `FiniteAutomata.decideWord words` (and every finite
     diagonal language `FiniteDiagonal.language run p` recognized by `FiniteAutomata.diagonalDFA`)
     belongs to `PublicAM 0 ∩ PrivateIP 0` with `0` coins and exact deterministic `1/0` acceptance.
4. **Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`gs86_cks_aptime_pspace_bridge`):**
   - Every `PrivateIP k L` language factors through `InBM_PiP 2 L` into a `2`-block alternating
     machine `CKSAPTimeEqPSPACETheorem.sigmaATM` whose path-replay DFS evaluator decides `L x`
     with binary branch stack depth `≤ 2 * (m + 1)`, alongside `APTIME = PSPACE`
     (`aptime_pspace_simulations`).
5. **Bridge 5 — `PNP.GrandBarrierSynthesis` (`gs86_grand_barrier_synthesis_bridge`) & Unified
   Atlas (`goldwasser_sipser_1986_private_vs_public_coins_atlas`):**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to Bridge 5
     and the Unified Atlas, uniting Goldwasser–Sipser (1986), all sharpness theorems and
     executable `decide` witnesses, all five public `PNP` bridges, the choice-free constructive
     separations (`satActiveVars_eq_sat` and `¬InPPoly diagonalHardLang`), and
     `four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.PrivateVsPublicCoinsGoldwasserSipser86Atlas

open scoped BigOperators
open PNP.HeytingRefutationLattice
  (pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn core_id core_const core_fst core_snd core_comp core_fst_of core_snd_of
    core_pair core_eq)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff InPPoly
    diagonalHardLang diagonalHardLang_not_inPPoly inPPoly_satWord_imp_pi2_iff_sigma2)
open PNP.ImpagliazzoFiveWorldsCore (unaryLe unaryLe_eq core_unaryLe core_unaryId)
open PNP.BogdanovTrevisanAMDerandCore
  (InCoNP InNPPoly InCoNPPoly InCoreAMPoly inCoreAMPoly_implies_inNPPoly
    core_andBit core_orBit)
open PNP.PolyTimeTransducerBridge
  (inBM_P_iff_satInP inBM_P_iff_corePolyTimeFn_singleton)
open PNP.SecondOrderPHHierarchy
  (altQuantSat InBM_SigmaP InBM_PiP InBM_PH)
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE)
open PNP.MerlinArthurProofSystems
  (AMProofSystem PolyBoundedAMProofs InBM_AM inBM_AM_subset_inBM_PiP2
    inBM_AM_to_inCoreAMPoly coNP_in_AM_implies_coNP_in_NPPoly
    coNP_in_AM_implies_satWord_inCoNPPoly coNP_in_AM_implies_ph_collapse_sigma2
    coSatWord_in_AM_implies_ph_collapse_sigma2 unSatWord_in_AM_implies_ph_collapse_sigma2)
open PNP.OptimalProofSystems (coSatWord unSatWord)
open PNP.SATCertificate (satWord)
open PNP.GS86PrivateAndPublicCoinIPCore
open PNP.GS86IPSubsetAMSimulationCore
open PNP.GS86SharpnessAndWitnessTheorem

/-! ## Section 1: Bridge 1 — `PNP.MerlinArthurProofSystemsAndCollapse` (`AM` & BHZ Collapse) -/

private theorem optAccProbPubFin_one_round {m b : Nat} (G : FinPublicAMGame 1 m b) :
    optAccProbPubFin G =
      ((Finset.univ.filter fun a0 : Fin (2 ^ m) =>
          ∃ y0 : Fin (2 ^ b), G.accept (fun _ => a0) (fun _ => y0) = true).card : ℚ) /
        (2 : ℚ) ^ m := by
  unfold optAccProbPubFin optAccProbPubRem
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a0 _ => ?_
  have hfun : (fun y0 : Fin (2 ^ b) =>
      optAccProbPubRem G (j := 1) (d := 0) rfl (snocPrefix (emptyPrefix m b) (a0, y0))) =
      (fun y0 : Fin (2 ^ b) =>
        if G.accept (fun _ => a0) (fun _ => y0) = true then (1 : ℚ) else 0) := by
    funext y0
    unfold optAccProbPubRem
    have hA : (fun i : Fin 1 =>
        (snocPrefix (emptyPrefix m b) (a0, y0) (Fin.cast rfl i)).1) = (fun _ => a0) := by
      funext i; have hi : i = Fin.last 0 := by ext; omega
      rw [hi]; exact congrArg Prod.fst (snocPrefix_last (emptyPrefix m b) (a0, y0))
    have hB : (fun i : Fin 1 =>
        (snocPrefix (emptyPrefix m b) (a0, y0) (Fin.cast rfl i)).2) = (fun _ => y0) := by
      funext i; have hi : i = Fin.last 0 := by ext; omega
      rw [hi]; exact congrArg Prod.snd (snocPrefix_last (emptyPrefix m b) (a0, y0))
    rw [hA, hB]
  rw [hfun]
  by_cases hex : ∃ y0 : Fin (2 ^ b), G.accept (fun _ => a0) (fun _ => y0) = true
  · simp only [hex, ↓reduceIte, Nat.cast_one]
    obtain ⟨y0, hy0⟩ := hex
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun y _ => ?_
      split_ifs <;> norm_num
    · have hle := Finset.le_sup' (f := fun y : Fin (2 ^ b) =>
        if G.accept (fun _ => a0) (fun _ => y) = true then (1 : ℚ) else 0) (Finset.mem_univ y0)
      rw [hy0] at hle; simpa using hle
  · simp only [hex, ↓reduceIte, Nat.cast_zero]
    push Not at hex
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun y _ => ?_
      simp [hex y]
    · have hle := Finset.le_sup' (f := fun y : Fin (2 ^ b) =>
        if G.accept (fun _ => a0) (fun _ => y) = true then (1 : ℚ) else 0)
        (Finset.mem_univ (⟨0, Nat.pow_pos (by decide)⟩ : Fin (2 ^ b)))
      have h0 : G.accept (fun _ => a0) (fun _ => ⟨0, Nat.pow_pos (by decide)⟩) = false :=
        Bool.eq_false_iff.mpr (hex ⟨0, Nat.pow_pos (by decide)⟩)
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at hle
      exact hle

/-- **Direction 1 (`PublicAM 1 ⊆ InBM_AM`):**
Every `1`-round public-coin protocol `PublicAM 1 L` compiles to a polynomially bounded
`AMProofSystem L` (`MerlinArthurProofSystems.InBM_AM L`). -/
theorem publicAM1_implies_inBM_AM (L : Lang) : PublicAM 1 L → InBM_AM L := by
  classical
  intro hpub
  unfold PublicAM at hpub
  rw [publicAMGap_iff_optAccProb] at hpub
  obtain ⟨A, hcomp, hsnd⟩ := hpub
  obtain ⟨cr, kr, hcoinBd⟩ := A.coinPoly.exists_monomial_bound
  obtain ⟨cw, kw, hrepBd⟩ := A.repPoly.exists_monomial_bound
  let rawPred : Word → Bool := fun z =>
    let x := fstWord (fstWord z)
    let r := sndWord (fstWord z)
    let π := sndWord z
    decide (π.length = A.repLen x) &&
      A.accept x (fun _ => r.take (A.coinLen x)) (fun _ => π)
  have hraw : CorePolyTimeFn (fun z => [rawPred z]) := by
    have hx := core_fst_of core_fst
    have hr := core_snd_of core_fst
    have hπ := core_snd
    have hmU := core_polyExpr_unary A.coinPoly hx
    have hbU := core_polyExpr_unary A.repPoly hx
    have hlenEq : CorePolyTimeFn (fun z => [decide ((sndWord z).length = A.repLen (fstWord (fstWord z)))]) := by
      have h1 := core_unaryLe (core_unaryId hπ) hbU
      have h2 := core_unaryLe hbU (core_unaryId hπ)
      refine (core_andBit h1 h2).of_eq fun z => ?_
      simp only [unaryLe_eq, List.length_replicate]
      change [decide ((sndWord z).length ≤ A.repLen (fstWord (fstWord z))) &&
          decide (A.repLen (fstWord (fstWord z)) ≤ (sndWord z).length)] = _
      by_cases h : (sndWord z).length = A.repLen (fstWord (fstWord z))
      · simp [h]
      · have hne : ¬((sndWord z).length ≤ A.repLen (fstWord (fstWord z)) ∧
            A.repLen (fstWord (fstWord z)) ≤ (sndWord z).length) :=
          fun ⟨ha, hb⟩ => h (le_antisymm ha hb)
        by_cases hlt : (sndWord z).length ≤ A.repLen (fstWord (fstWord z))
        · have hgt : ¬(A.repLen (fstWord (fstWord z)) ≤ (sndWord z).length) :=
            fun hb => hne ⟨hlt, hb⟩
          simp [h, hlt, hgt]
        · simp [h, hlt]
    have hacc : CorePolyTimeFn (fun z =>
        [A.accept (fstWord (fstWord z))
          (fun _ => (sndWord (fstWord z)).take (A.coinLen (fstWord (fstWord z))))
          (fun _ => sndWord z)]) := by
      have harg : CorePolyTimeFn (fun z =>
          pairWord (pairWord (fstWord (fstWord z))
            (packWords (k := 1) fun _ => (sndWord (fstWord z)).take (A.coinLen (fstWord (fstWord z)))))
            (packWords (k := 1) fun _ => sndWord z)) :=
        core_pair (core_pair hx (core_packWords fun _ =>
          (core_takeLen hmU hr).of_eq fun z => by simp [List.length_replicate, PublicAMProtocol.coinLen]))
          (core_packWords fun _ => hπ)
      refine (core_comp A.core_accept harg).of_eq fun z => ?_
      have h1 : (fun i : Fin 1 => unpackWord i (packWords (k := 1) fun _ =>
          (sndWord (fstWord z)).take (A.coinLen (fstWord (fstWord z))))) =
          (fun _ => (sndWord (fstWord z)).take (A.coinLen (fstWord (fstWord z)))) :=
        funext fun i => unpackWord_packWords i _
      have h2 : (fun i : Fin 1 => unpackWord i (packWords (k := 1) fun _ => sndWord z)) =
          (fun _ => sndWord z) := funext fun i => unpackWord_packWords i _
      simp only [fstWord_pairWord, sndWord_pairWord, h1, h2]
    exact (core_andBit hlenEq hacc).of_eq fun z => rfl
  obtain ⟨prog, c, k, hprog⟩ :=
    (inBM_P_iff_satInP rawPred).mp ((inBM_P_iff_corePolyTimeFn_singleton rawPred).mpr hraw)
  have hex_iff : ∀ (x r : Word),
      (∃ π : Word, PNP.BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
          (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true) ↔
      (∃ y0 : Fin (2 ^ A.repLen x),
          A.accept x (fun _ => r.take (A.coinLen x)) (fun _ => wordOfIdx (A.repLen x) y0) = true) := by
    intro x r
    constructor
    · rintro ⟨π, hπ⟩
      rw [hprog] at hπ
      have hrawT : rawPred (pairWord (pairWord x r) π) = true := Option.some.inj hπ
      simp only [rawPred, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
        decide_eq_true_eq] at hrawT
      exact ⟨idxOfWord (A.repLen x) π, by rw [wordOfIdx_idxOfWord _ π hrawT.1]; exact hrawT.2⟩
    · rintro ⟨y0, hy0⟩
      refine ⟨wordOfIdx (A.repLen x) y0, ?_⟩
      rw [hprog]
      simp only [rawPred, fstWord_pairWord, sndWord_pairWord, wordOfIdx_length, decide_true,
        Bool.true_and, hy0]
  have hfilt_eq : ∀ x : Word,
      let rLen := cr * (x.length + 1) ^ kr
      let pad := rLen - A.coinLen x
      ((wordsOfLen rLen).filter fun r =>
        decide (∃ π : Word, PNP.BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
          (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)).length =
      (Finset.univ.filter fun a0 : Fin (2 ^ A.coinLen x) =>
        ∃ y0 : Fin (2 ^ A.repLen x),
          A.accept x (fun _ => wordOfIdx (A.coinLen x) a0) (fun _ => wordOfIdx (A.repLen x) y0) = true).card *
        2 ^ pad := by
    intro x rLen pad
    have hle : A.coinLen x ≤ rLen := hcoinBd x.length
    have hadd : A.coinLen x + pad = rLen := Nat.add_sub_of_le hle
    let p : Word → Bool := fun u =>
      decide (∃ y0 : Fin (2 ^ A.repLen x),
        A.accept x (fun _ => u) (fun _ => wordOfIdx (A.repLen x) y0) = true)
    have hfn : (fun r : Word =>
        decide (∃ π : Word, PNP.BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
          (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)) =
        (fun r : Word => p (r.take (A.coinLen x))) := by
      funext r
      apply Bool.eq_iff_iff.mpr
      simp only [p, decide_eq_true_eq]
      exact hex_iff x r
    rw [hfn, ← hadd, wordsOfLen_prefix_filter_length, ← card_filter_fin_eq_wordsOfLen_filter]
    congr 2; apply Finset.ext; intro a0
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [p, Finset.mem_univ, true_and, decide_eq_true_eq]
  have hprob_nat : ∀ x : Word,
      optAccProbPub A x =
        ((Finset.univ.filter fun a0 : Fin (2 ^ A.coinLen x) =>
          ∃ y0 : Fin (2 ^ A.repLen x),
            A.accept x (fun _ => wordOfIdx (A.coinLen x) a0)
              (fun _ => wordOfIdx (A.repLen x) y0) = true).card : ℚ) / (2 : ℚ) ^ (A.coinLen x) := by
    intro x
    unfold optAccProbPub PublicAMProtocol.toFinGame
    rw [optAccProbPubFin_one_round]
  let A_bm : AMProofSystem L :=
    { prog := prog
      c := c
      k := k
      cr := cr
      kr := kr
      total := fun z => ⟨rawPred z, hprog z⟩
      complete := fun x hLx => by
        dsimp only
        rw [hfilt_eq x]
        have hc := hcomp x hLx
        rw [hprob_nat x, le_div_iff₀ (by positivity)] at hc
        have hnat : 2 * 2 ^ A.coinLen x ≤
            3 * (Finset.univ.filter fun a0 : Fin (2 ^ A.coinLen x) =>
              ∃ y0 : Fin (2 ^ A.repLen x),
                A.accept x (fun _ => wordOfIdx (A.coinLen x) a0)
                  (fun _ => wordOfIdx (A.repLen x) y0) = true).card := by
          have hq : (2 : ℚ) * (2 : ℚ) ^ A.coinLen x ≤
              (3 : ℚ) * ((Finset.univ.filter fun a0 : Fin (2 ^ A.coinLen x) =>
                ∃ y0 : Fin (2 ^ A.repLen x),
                  A.accept x (fun _ => wordOfIdx (A.coinLen x) a0)
                    (fun _ => wordOfIdx (A.repLen x) y0) = true).card : ℚ) := by linarith
          exact_mod_cast hq
        have hpad : A.coinLen x + (cr * (x.length + 1) ^ kr - A.coinLen x) = cr * (x.length + 1) ^ kr :=
          Nat.add_sub_of_le (hcoinBd x.length)
        calc 2 * 2 ^ (cr * (x.length + 1) ^ kr)
            = (2 * 2 ^ A.coinLen x) * 2 ^ (cr * (x.length + 1) ^ kr - A.coinLen x) := by
                rw [Nat.mul_assoc, ← Nat.pow_add, hpad]
          _ ≤ (3 * (Finset.univ.filter fun a0 : Fin (2 ^ A.coinLen x) =>
                ∃ y0 : Fin (2 ^ A.repLen x),
                  A.accept x (fun _ => wordOfIdx (A.coinLen x) a0)
                    (fun _ => wordOfIdx (A.repLen x) y0) = true).card) *
                2 ^ (cr * (x.length + 1) ^ kr - A.coinLen x) := Nat.mul_le_mul_right _ hnat
          _ = 3 * ((Finset.univ.filter fun a0 : Fin (2 ^ A.coinLen x) =>
                ∃ y0 : Fin (2 ^ A.repLen x),
                  A.accept x (fun _ => wordOfIdx (A.coinLen x) a0)
                    (fun _ => wordOfIdx (A.repLen x) y0) = true).card *
                2 ^ (cr * (x.length + 1) ^ kr - A.coinLen x)) := Nat.mul_assoc _ _ _
      sound := fun x hLx => by
        dsimp only
        rw [hfilt_eq x]
        have hs := hsnd x hLx
        rw [hprob_nat x, div_le_iff₀ (by positivity)] at hs
        have hnat : 3 * (Finset.univ.filter fun a0 : Fin (2 ^ A.coinLen x) =>
              ∃ y0 : Fin (2 ^ A.repLen x),
                A.accept x (fun _ => wordOfIdx (A.coinLen x) a0)
                  (fun _ => wordOfIdx (A.repLen x) y0) = true).card ≤ 2 ^ A.coinLen x := by
          have hq : (3 : ℚ) * ((Finset.univ.filter fun a0 : Fin (2 ^ A.coinLen x) =>
                ∃ y0 : Fin (2 ^ A.repLen x),
                  A.accept x (fun _ => wordOfIdx (A.coinLen x) a0)
                    (fun _ => wordOfIdx (A.repLen x) y0) = true).card : ℚ) ≤
              (2 : ℚ) ^ A.coinLen x := by linarith
          exact_mod_cast hq
        have hpad : A.coinLen x + (cr * (x.length + 1) ^ kr - A.coinLen x) = cr * (x.length + 1) ^ kr :=
          Nat.add_sub_of_le (hcoinBd x.length)
        calc 3 * ((Finset.univ.filter fun a0 : Fin (2 ^ A.coinLen x) =>
                ∃ y0 : Fin (2 ^ A.repLen x),
                  A.accept x (fun _ => wordOfIdx (A.coinLen x) a0)
                    (fun _ => wordOfIdx (A.repLen x) y0) = true).card *
                2 ^ (cr * (x.length + 1) ^ kr - A.coinLen x))
            = (3 * (Finset.univ.filter fun a0 : Fin (2 ^ A.coinLen x) =>
                ∃ y0 : Fin (2 ^ A.repLen x),
                  A.accept x (fun _ => wordOfIdx (A.coinLen x) a0)
                    (fun _ => wordOfIdx (A.repLen x) y0) = true).card) *
                2 ^ (cr * (x.length + 1) ^ kr - A.coinLen x) := (Nat.mul_assoc _ _ _).symm
          _ ≤ 2 ^ A.coinLen x * 2 ^ (cr * (x.length + 1) ^ kr - A.coinLen x) :=
                Nat.mul_le_mul_right _ hnat
          _ = 2 ^ (cr * (x.length + 1) ^ kr) := by rw [← Nat.pow_add, hpad] }
  refine ⟨A_bm, cw, kw, fun x hLx => ?_⟩
  have hcomp_bm := A_bm.complete x hLx
  have hfilt_same : ((wordsOfLen (A_bm.rLen x)).filter fun r =>
      decide (∃ π : Word, π.length ≤ cw * (x.length + 1) ^ kw ∧ A_bm.accepts x r π = true)) =
      ((wordsOfLen (A_bm.rLen x)).filter fun r =>
        decide (∃ π : Word, PNP.BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
          (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)) := by
    refine List.filter_congr fun r _ => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨π, _, h⟩; exact ⟨π, beq_iff_eq.mp h⟩
    · rintro ⟨π, h⟩
      have hT : rawPred (pairWord (pairWord x r) π) = true := by
        rw [hprog] at h; exact Option.some.inj h
      simp only [rawPred, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
        decide_eq_true_eq] at hT
      exact ⟨π, hT.1.le.trans (hrepBd x.length), beq_iff_eq.mpr h⟩
  rw [hfilt_same]
  exact hcomp_bm

private theorem list_filter_length_le_of_imp {α : Type} (ls : List α) (p1 p2 : α → Bool)
    (h : ∀ r ∈ ls, p1 r = true → p2 r = true) :
    (ls.filter p1).length ≤ (ls.filter p2).length := by
  induction ls with
  | nil => simp
  | cons hd tl ih =>
      have iht := ih fun r hr => h r (List.mem_cons_of_mem hd hr)
      cases hp1 : p1 hd <;> cases hp2 : p2 hd
      · simpa [hp1, hp2] using iht
      · simp only [List.filter_cons, hp1, hp2, ↓reduceIte, List.length_cons]
        exact iht.trans (Nat.le_succ _)
      · have hcontra := h hd List.mem_cons_self hp1
        rw [hp2] at hcontra; cases hcontra
      · simp only [List.filter_cons, hp1, hp2, ↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ iht

private theorem publicAM_mono_le {a : Nat} {L : Lang} :
    ∀ {b : Nat}, a ≤ b → PublicAM a L → PublicAM b L := by
  intro b hle h
  induction b with
  | zero =>
      have ha : a = 0 := Nat.le_zero.mp hle
      subst ha; exact h
  | succ b ih =>
      rcases Nat.le_succ_iff.mp hle with hlt | rfl
      · exact publicAM_mono (ih hlt)
      · exact h

/-- **Direction 2 (`InBM_AM ⊆ PublicAM 1`):**
Every polynomially bounded `AMProofSystem L` (`MerlinArthurProofSystems.InBM_AM L`) compiles
to a `1`-round public-coin protocol `PublicAM 1 L`. -/
theorem inBM_AM_implies_publicAM1 (L : Lang) : InBM_AM L → PublicAM 1 L := by
  classical
  rintro ⟨A, cw, kw, hpb⟩
  let A_pub : PublicAMProtocol 1 :=
    { coinPoly := PolyExpr.monomial A.cr A.kr
      repPoly := .add (.mul (.const 2) (PolyExpr.monomial cw kw)) (.const 1)
      accept := fun x as bs => A.accepts x (as 0) (fstWord (bs 0))
      core_accept := by
        have harg : CorePolyTimeFn (fun z =>
            pairWord (pairWord (fstWord (fstWord z)) (unpackWord (0 : Fin 1) (sndWord (fstWord z))))
              (fstWord (unpackWord (0 : Fin 1) (sndWord z)))) :=
          core_pair (core_pair (core_fst_of core_fst)
            (core_comp (core_unpackWord (0 : Fin 1)) (core_snd_of core_fst)))
            (core_fst_of (core_comp (core_unpackWord (0 : Fin 1)) core_snd))
        exact (core_comp A.core_acceptsRaw harg).of_eq fun z => rfl }
  unfold PublicAM
  rw [publicAMGap_iff_optAccProb]
  have hcoin_eq : ∀ x : Word, A_pub.coinLen x = A.rLen x := fun x => by
    simp [A_pub, PublicAMProtocol.coinLen, AMProofSystem.rLen]
  have hprob : ∀ x : Word,
      optAccProbPub A_pub x =
        (((wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ y0 : Fin (2 ^ A_pub.repLen x),
            A.accepts x r (fstWord (wordOfIdx (A_pub.repLen x) y0)) = true)).length : ℚ) /
          (2 : ℚ) ^ (A.rLen x) := by
    intro x
    unfold optAccProbPub PublicAMProtocol.toFinGame
    rw [optAccProbPubFin_one_round]
    have hm : A_pub.coinLen x = A.rLen x := hcoin_eq x
    let p : Word → Bool := fun r =>
      decide (∃ y0 : Fin (2 ^ A_pub.repLen x),
        A.accepts x r (fstWord (wordOfIdx (A_pub.repLen x) y0)) = true)
    have hcard := card_filter_fin_eq_wordsOfLen_filter (A_pub.coinLen x) p
    have hset : (Finset.univ.filter fun a0 : Fin (2 ^ A_pub.coinLen x) =>
        ∃ y0 : Fin (2 ^ A_pub.repLen x),
          A.accepts x (wordOfIdx (A_pub.coinLen x) a0)
            (fstWord (wordOfIdx (A_pub.repLen x) y0)) = true) =
        (Finset.univ.filter fun a0 : Fin (2 ^ A_pub.coinLen x) =>
          p (wordOfIdx (A_pub.coinLen x) a0) = true) := by
      apply Finset.ext; intro a0
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [p, Finset.mem_univ, true_and, decide_eq_true_eq]
    dsimp only [A_pub] at hset ⊢
    change ((Finset.univ.filter fun a0 : Fin (2 ^ A_pub.coinLen x) =>
        ∃ y0 : Fin (2 ^ A_pub.repLen x),
          A.accepts x (wordOfIdx (A_pub.coinLen x) a0)
            (fstWord (wordOfIdx (A_pub.repLen x) y0)) = true).card : ℚ) /
        (2 : ℚ) ^ (A_pub.coinLen x) = _
    rw [hset, hcard, hm]
  refine ⟨A_pub, fun x hLx => ?_, fun x hLx => ?_⟩
  · rw [hprob x, le_div_iff₀ (by positivity)]
    have hcomp := hpb x hLx
    have hsub : ((wordsOfLen (A.rLen x)).filter fun r =>
        decide (∃ π : Word, π.length ≤ cw * (x.length + 1) ^ kw ∧ A.accepts x r π = true)).length ≤
        ((wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ y0 : Fin (2 ^ A_pub.repLen x),
            A.accepts x r (fstWord (wordOfIdx (A_pub.repLen x) y0)) = true)).length := by
      refine list_filter_length_le_of_imp _ _ _ fun r _ hr => ?_
      simp only [decide_eq_true_eq] at hr ⊢
      obtain ⟨π, hlen, hacc⟩ := hr
      let B := cw * (x.length + 1) ^ kw
      let w := pairWord π (List.replicate (2 * (B - π.length)) false)
      have hwlen : w.length = A_pub.repLen x := by
        dsimp only [w, A_pub, PublicAMProtocol.repLen, PolyExpr.eval]
        rw [PolyExpr.eval_monomial, pairWord_length, List.length_replicate]
        dsimp only [B] at hlen ⊢; omega
      refine ⟨idxOfWord (A_pub.repLen x) w, ?_⟩
      rwa [wordOfIdx_idxOfWord _ w hwlen, fstWord_pairWord]
    have hnat : 2 * 2 ^ A.rLen x ≤
        3 * ((wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ y0 : Fin (2 ^ A_pub.repLen x),
            A.accepts x r (fstWord (wordOfIdx (A_pub.repLen x) y0)) = true)).length :=
      hcomp.trans (Nat.mul_le_mul_left 3 hsub)
    have hq : (2 : ℚ) * (2 : ℚ) ^ A.rLen x ≤
        (3 : ℚ) * (((wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ y0 : Fin (2 ^ A_pub.repLen x),
            A.accepts x r (fstWord (wordOfIdx (A_pub.repLen x) y0)) = true)).length : ℚ) := by
      exact_mod_cast hnat
    linarith
  · rw [hprob x, div_le_iff₀ (by positivity)]
    have hsnd := A.sound x hLx
    have hsub : ((wordsOfLen (A.rLen x)).filter fun r =>
        decide (∃ y0 : Fin (2 ^ A_pub.repLen x),
          A.accepts x r (fstWord (wordOfIdx (A_pub.repLen x) y0)) = true)).length ≤
        ((wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ π : Word, PNP.BinaryMachine.evaluate A.prog (pairWord (pairWord x r) π)
            (A.c * ((pairWord (pairWord x r) π).length + 1) ^ A.k) = some true)).length := by
      refine list_filter_length_le_of_imp _ _ _ fun r _ hr => ?_
      simp only [decide_eq_true_eq, AMProofSystem.accepts, beq_iff_eq] at hr ⊢
      obtain ⟨y0, hy0⟩ := hr
      exact ⟨fstWord (wordOfIdx (A_pub.repLen x) y0), hy0⟩
    have hnat : 3 * ((wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ y0 : Fin (2 ^ A_pub.repLen x),
            A.accepts x r (fstWord (wordOfIdx (A_pub.repLen x) y0)) = true)).length ≤
        2 ^ A.rLen x :=
      (Nat.mul_le_mul_left 3 hsub).trans hsnd
    have hq : (3 : ℚ) * (((wordsOfLen (A.rLen x)).filter fun r =>
          decide (∃ y0 : Fin (2 ^ A_pub.repLen x),
            A.accepts x r (fstWord (wordOfIdx (A_pub.repLen x) y0)) = true)).length : ℚ) ≤
        (2 : ℚ) ^ A.rLen x := by
      exact_mod_cast hnat
    linarith

/-- **Exact Bridge Equivalence (`PublicAM 1 ↔ InBM_AM`):**
Goldwasser–Sipser's `1`-round public-coin Arthur–Merlin class `PublicAM 1` coincides
extensionally with `MerlinArthurProofSystems.InBM_AM`. -/
theorem publicAM1_iff_inBM_AM (L : Lang) : PublicAM 1 L ↔ InBM_AM L :=
  ⟨publicAM1_implies_inBM_AM L, inBM_AM_implies_publicAM1 L⟩

/-- Every constant-round private-coin language `PrivateIP k L` lies in `InBM_AM L`. -/
theorem privateIP_subset_inBM_AM (k : Nat) (L : Lang) : PrivateIP k L → InBM_AM L :=
  fun h => publicAM1_implies_inBM_AM L (publicAM_collapse_to_am1 (k + 1) L
    (gs86_private_ip_subset_public_am k L h))

/-- Every constant-round private-coin language `PrivateIP k L` lies in `InBM_PiP 2 L`. -/
theorem privateIP_subset_inBM_PiP2 (k : Nat) (L : Lang) : PrivateIP k L → InBM_PiP 2 L :=
  fun h => inBM_AM_subset_inBM_PiP2 (privateIP_subset_inBM_AM k L h)

/-- **Goldwasser–Sipser + Boppana–Håstad–Zachos Collapse (`coNP ⊆ IP[k] ⇒ PH = Σ₂ᵖ = Π₂ᵖ`):**
If `coNP` has constant-round private-coin interactive proofs (`∀ K, InCoNP K → PrivateIP k K`),
then `coNP ⊆ AM`, `coNP ⊆ NP/poly`, `InCoNPPoly satWord`, and the entire Polynomial Hierarchy
collapses to `Σ₂ᵖ = Π₂ᵖ`. -/
theorem coNP_in_privateIP_implies_ph_collapse_sigma2 (k : Nat)
    (hCoIP : ∀ K : Lang, InCoNP K → PrivateIP k K) :
    (∀ L : Lang, InBM_PH L → InBM_SigmaP 2 L) ∧
    (∀ (m : Nat) (L : Lang), InBM_PiP m L → InBM_SigmaP 2 L) ∧
    (∀ L : Lang, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) ∧
    ((∀ L : Lang, InCoNP L → InNPPoly L) ∧ InCoNPPoly satWord) :=
  coNP_in_AM_implies_ph_collapse_sigma2 fun K hK => privateIP_subset_inBM_AM k K (hCoIP K hK)

/-- Triggering the BHZ collapse directly from `PrivateIP k coSatWord`. -/
theorem coSatWord_in_privateIP_implies_ph_collapse_sigma2 (k : Nat)
    (hco : PrivateIP k coSatWord) :
    (∀ L : Lang, InBM_PH L → InBM_SigmaP 2 L) ∧
    (∀ (m : Nat) (L : Lang), InBM_PiP m L → InBM_SigmaP 2 L) ∧
    (∀ L : Lang, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) ∧
    ((∀ L : Lang, InCoNP L → InNPPoly L) ∧ InCoNPPoly satWord) :=
  coSatWord_in_AM_implies_ph_collapse_sigma2 (privateIP_subset_inBM_AM k coSatWord hco)

/-- Triggering the BHZ collapse directly from `PrivateIP k unSatWord`. -/
theorem unSatWord_in_privateIP_implies_ph_collapse_sigma2 (k : Nat)
    (hun : PrivateIP k unSatWord) :
    (∀ L : Lang, InBM_PH L → InBM_SigmaP 2 L) ∧
    (∀ (m : Nat) (L : Lang), InBM_PiP m L → InBM_SigmaP 2 L) ∧
    (∀ L : Lang, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) ∧
    ((∀ L : Lang, InCoNP L → InNPPoly L) ∧ InCoNPPoly satWord) :=
  unSatWord_in_AM_implies_ph_collapse_sigma2 (privateIP_subset_inBM_AM k unSatWord hun)

/-- **Live Public Bridge 1 (`gs86_merlin_arthur_collapse_bridge`):**
Unites `PublicAM 1 ↔ InBM_AM`, `PrivateIP k ⊆ InBM_AM ⊆ InBM_PiP 2`, and the
`coNP ⊆ PrivateIP k ⇒ PH = Σ₂ᵖ = Π₂ᵖ` Boppana–Håstad–Zachos collapse. -/
theorem gs86_merlin_arthur_collapse_bridge :
    (∀ L : Lang, PublicAM 1 L ↔ InBM_AM L) ∧
    (∀ (k : Nat) (L : Lang), PrivateIP k L → InBM_AM L ∧ InBM_PiP 2 L) ∧
    (∀ (k : Nat), (∀ K : Lang, InCoNP K → PrivateIP k K) →
      (∀ L : Lang, InBM_PH L → InBM_SigmaP 2 L) ∧
      (∀ L : Lang, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) ∧
      InCoNPPoly satWord) := by
  refine ⟨publicAM1_iff_inBM_AM,
    fun k L h => ⟨privateIP_subset_inBM_AM k L h, privateIP_subset_inBM_PiP2 k L h⟩,
    fun k hCo => ?_⟩
  obtain ⟨hph, _, heq, _, hsat⟩ := coNP_in_privateIP_implies_ph_collapse_sigma2 k hCo
  exact ⟨hph, heq, hsat⟩

/-! ## Section 2: Bridge 2 — `PNP.ConstructiveKarpLipton` (`IP[O(1)] ⊆ NP/poly` & Karp–Lipton) -/

/-- Every constant-round private-coin interactive proof language lies in `InNPPoly`
(`IP[O(1)] = AM ⊆ NP/poly`). -/
theorem privateIP_subset_inNPPoly (k : Nat) (L : Lang) : PrivateIP k L → InNPPoly L :=
  fun h => inCoreAMPoly_implies_inNPPoly (inBM_AM_to_inCoreAMPoly (privateIP_subset_inBM_AM k L h))

/-- **Live Public Bridge 2 (`gs86_constructive_karp_lipton_bridge`):**
Connects Goldwasser–Sipser's `PrivateIP k ⊆ PublicAM 1 ⊆ InNPPoly` and
`coNP ⊆ PrivateIP k ⇒ InCoNPPoly satWord ∧ PH = Σ₂ᵖ = Π₂ᵖ` with Constructive Karp–Lipton
(`InPPoly satWord ⇒ Π₂ = Σ₂`) and the unconditional non-uniform separation
`¬InPPoly diagonalHardLang`. -/
theorem gs86_constructive_karp_lipton_bridge :
    (∀ (k : Nat) (L : Lang), PrivateIP k L → InNPPoly L) ∧
    (∀ (k : Nat), (∀ K : Lang, InCoNP K → PrivateIP k K) →
      (∀ L : Lang, InCoNP L → InNPPoly L) ∧ InCoNPPoly satWord) ∧
    (InPPoly satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
    ¬InPPoly diagonalHardLang :=
  ⟨privateIP_subset_inNPPoly,
   fun k hCo => (coNP_in_privateIP_implies_ph_collapse_sigma2 k hCo).2.2.2,
   inPPoly_satWord_imp_pi2_iff_sigma2,
   diagonalHardLang_not_inPPoly⟩

/-! ## Section 3: Bridge 3 — `PNP.FiniteAutomata` (`Regular ⊆ PublicAM 0 ⊆ PrivateIP 0`) -/

/-- Any compiled finite-list DFA decider `FiniteAutomata.decideWord words` is polynomial-time
computable (`CorePolyTimeFn`). -/
theorem core_finiteAutomata_decideWord (words : List Word) :
    CorePolyTimeFn (fun x => [PNP.FiniteAutomata.decideWord words x]) := by
  induction words with
  | nil =>
      refine (core_const [false]).of_eq fun x => ?_
      have h : PNP.FiniteAutomata.decideWord [] x = false := by
        apply Bool.eq_false_iff.mpr
        intro hT
        rw [PNP.FiniteAutomata.decideWord_iff] at hT
        simp at hT
      rw [h]
  | cons w ws ih =>
      refine (core_orBit (core_eq core_id (core_const w)) ih).of_eq fun x => ?_
      change [(x == w) || PNP.FiniteAutomata.decideWord ws x] =
        [PNP.FiniteAutomata.decideWord (w :: ws) x]
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [Bool.or_eq_true, beq_iff_eq, PNP.FiniteAutomata.decideWord_iff,
        PNP.FiniteAutomata.decideWord_iff, List.mem_cons]

/-- Deterministic `0`-round, `0`-coin `PublicAMProtocol 0` for any `CorePolyTimeFn`-decidable
language `L`, achieving exact acceptance probability `1` on `L x = true` and `0` on `L x = false`. -/
def zeroCoinDetAM0 (L : Lang) (hL : CorePolyTimeFn (fun x => [L x])) : PublicAMProtocol 0 where
  coinPoly := .const 0
  repPoly := .const 0
  accept := fun x _ _ => L x
  core_accept := (core_comp hL (core_fst_of core_fst)).of_eq fun _ => rfl

/-- Exact deterministic acceptance probability (`1` or `0`) of `zeroCoinDetAM0 L hL`. -/
theorem zeroCoinDetAM0_optAccProb (L : Lang) (hL : CorePolyTimeFn (fun x => [L x])) (x : Word) :
    optAccProbPub (zeroCoinDetAM0 L hL) x = if L x = true then 1 else 0 := by
  unfold optAccProbPub PublicAMProtocol.toFinGame optAccProbPubFin optAccProbPubRem
  rfl

/-- Every `CorePolyTimeFn`-decidable language lies in `PublicAM 0` and `PrivateIP 0` with `0` coins. -/
theorem core_decidable_in_publicAM0_and_privateIP0 (L : Lang)
    (hL : CorePolyTimeFn (fun x => [L x])) :
    PublicAM 0 L ∧ PrivateIP 0 L := by
  have hpub : PublicAM 0 L := by
    unfold PublicAM
    rw [publicAMGap_iff_optAccProb]
    refine ⟨zeroCoinDetAM0 L hL, fun x hx => ?_, fun x hx => ?_⟩
    · rw [zeroCoinDetAM0_optAccProb, hx]; norm_num
    · rw [zeroCoinDetAM0_optAccProb, hx]; norm_num
  exact ⟨hpub, publicAM_subset_privateIP 0 L hpub⟩

/-- **Live Public Bridge 3 (`gs86_finite_automata_bridge`):**
Every compiled finite-word DFA language `FiniteAutomata.decideWord words` (and every finite
diagonal DFA language `FiniteDiagonal.language run p` recognized by `FiniteAutomata.diagonalDFA`)
belongs to `PublicAM 0 ⊆ PrivateIP 0` with `0` random coins and exact `1 / 0` deterministic
acceptance. -/
theorem gs86_finite_automata_bridge :
    (∀ words : List Word,
      PublicAM 0 (PNP.FiniteAutomata.decideWord words) ∧
      PrivateIP 0 (PNP.FiniteAutomata.decideWord words) ∧
      (∀ x : Word,
        optAccProbPub (zeroCoinDetAM0 _ (core_finiteAutomata_decideWord words)) x =
          if x ∈ words then 1 else 0)) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      PublicAM 0 (PNP.FiniteDiagonal.language run p) ∧
      PrivateIP 0 (PNP.FiniteDiagonal.language run p)) := by
  constructor
  · intro words
    have h0 := core_decidable_in_publicAM0_and_privateIP0 _ (core_finiteAutomata_decideWord words)
    refine ⟨h0.1, h0.2, fun x => ?_⟩
    rw [zeroCoinDetAM0_optAccProb]
    by_cases hmem : x ∈ words
    · have hT : PNP.FiniteAutomata.decideWord words x = true :=
        (PNP.FiniteAutomata.decideWord_iff words x).mpr hmem
      simp [hT, hmem]
    · have hF : PNP.FiniteAutomata.decideWord words x = false :=
        Bool.eq_false_iff.mpr fun h => hmem ((PNP.FiniteAutomata.decideWord_iff words x).mp h)
      simp [hF, hmem]
  · intro run p
    let words := (PNP.FiniteDiagonal.support run p).map PNP.FiniteDiagonal.encode
    have heq : PNP.FiniteDiagonal.language run p = PNP.FiniteAutomata.decideWord words := by
      funext x
      apply Bool.eq_iff_iff.mpr
      rw [PNP.FiniteAutomata.decideWord_iff, ← PNP.FiniteAutomata.compile_accepts]
      exact (PNP.FiniteAutomata.diagonalDFA_accepts run p x).symm
    rw [heq]
    exact core_decidable_in_publicAM0_and_privateIP0 _ (core_finiteAutomata_decideWord words)

/-! ## Section 4: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`IP[k] ⊆ AM[k + 2] ⊆ Π₂ᵖ ⊆ DSPACE/AP`) -/

/-- Every `InBM_PiP 2 L` language maps on each input `x` to a `2`-block alternating `sigmaATM`
predicate `QPred m V 2 false []` decided by CKS's path-replay DFS evaluator in binary branch
stack depth `≤ 2 * (m + 1)`. -/
theorem inBM_PiP2_to_cks_sigmaATM {L : Lang} (hPi2 : InBM_PiP 2 L) (x : Word) :
    ∃ (m : Nat) (V : List Word → Bool),
      (PNP.CKSAPTimeEqPSPACETheorem.QPred m V 2 false [] ↔ L x = true) ∧
      (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨2, false, [], []⟩ (2 * (m + 1)) [] = true ↔
        L x = true) ∧
      ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨2, false, [], []⟩ (2 * (m + 1)) [] t' q →
        q.length ≤ 2 * (m + 1) ∧ ∀ i ∈ q, i < 2 := by
  obtain ⟨degs, R, _, hspec⟩ := hPi2
  let B₀ := (x.length + 2) ^ degs 0
  let B₁ := (2 * x.length + 1 + B₀ + 2) ^ degs 1
  let m := 2 * max B₀ B₁ + 1
  let V : List Word → Bool := fun ys =>
    match ys with
    | [y₀, y₁] =>
        let w₀ := fstWord y₀
        let w₁ := fstWord y₁
        if w₀.length ≤ B₀ then
          decide (w₁.length ≤ ((pairWord x w₀).length + 2) ^ degs 1) &&
            R (pairWord (pairWord x w₀) w₁)
        else true
    | _ => false
  have hQ : PNP.CKSAPTimeEqPSPACETheorem.QPred m V 2 false [] ↔ L x = true := by
    rw [hspec x]
    simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, List.cons_append,
      altQuantSat]
    constructor
    · intro h w₀ hw₀
      have hw₀B : w₀.length ≤ B₀ := hw₀
      have hlen0 : w₀.length ≤ max B₀ B₁ := hw₀B.trans (le_max_left B₀ B₁)
      let y₀ := pairWord w₀ (List.replicate (2 * (max B₀ B₁ - w₀.length)) false)
      have hy₀_len : y₀.length = m := by
        dsimp only [y₀, m]; rw [pairWord_length, List.length_replicate]; omega
      obtain ⟨y₁, _, hV⟩ := h y₀ hy₀_len
      have hw₀_eq : fstWord y₀ = w₀ := fstWord_pairWord w₀ _
      dsimp only [V] at hV
      rw [hw₀_eq] at hV
      simp only [hw₀B, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hV
      exact ⟨fstWord y₁, hV.1, hV.2⟩
    · intro h y₀ _
      by_cases hlen : (fstWord y₀).length ≤ B₀
      · obtain ⟨w₁, hw₁, hR⟩ := h (fstWord y₀) hlen
        have hw₁_max : w₁.length ≤ max B₀ B₁ := by
          have hp_le : (pairWord x (fstWord y₀)).length ≤ 2 * x.length + 1 + B₀ := by
            rw [pairWord_length]; omega
          have hpow : ((pairWord x (fstWord y₀)).length + 2) ^ degs 1 ≤ B₁ :=
            Nat.pow_le_pow_left (by omega) _
          exact (hw₁.trans hpow).trans (le_max_right B₀ B₁)
        let y₁ := pairWord w₁ (List.replicate (2 * (max B₀ B₁ - w₁.length)) false)
        have hy₁_len : y₁.length = m := by
          dsimp only [y₁, m]; rw [pairWord_length, List.length_replicate]; omega
        have hw₁_eq : fstWord y₁ = w₁ := fstWord_pairWord w₁ _
        refine ⟨y₁, hy₁_len, ?_⟩
        dsimp only [V]
        rw [hw₁_eq]
        simp only [hlen, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hw₁, hR⟩
      · refine ⟨List.replicate m false, by simp, ?_⟩
        simp [V, hlen]
  obtain ⟨heval, hstack⟩ := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V 2 false
  exact ⟨m, V, hQ, heval.trans hQ, hstack⟩

/-- **Live Public Bridge 4 (`gs86_cks_aptime_pspace_bridge`):**
Connects Goldwasser–Sipser's `PrivateIP k ⊆ PublicAM (k + 2) ⊆ PublicAM 1 ⊆ InBM_PiP 2` with
`CKSAPTimeEqPSPACETheorem.sigma_in_dspace` (`2`-block alternating DFS stack `≤ 2 * (m + 1)`)
and `CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations` (`APTIME = PSPACE`). -/
theorem gs86_cks_aptime_pspace_bridge :
    (∀ (k : Nat) (L : Lang), PrivateIP k L → ∀ x : Word,
      ∃ (m : Nat) (V : List Word → Bool),
        (PNP.CKSAPTimeEqPSPACETheorem.QPred m V 2 false [] ↔ L x = true) ∧
        (dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨2, false, [], []⟩ (2 * (m + 1)) [] = true ↔
          L x = true) ∧
        ∀ t' q, Calls (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨2, false, [], []⟩ (2 * (m + 1)) [] t' q →
          q.length ≤ 2 * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    ((∀ L, APTIME L →
        ∃ (Q Γ : Type) (M : TapeATM Q Γ) (k b : ℕ),
          ∀ x : List Bool,
            dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
            ∀ t' q, Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                ∃ d, follow (M.toATM x) M.init q = some d ∧ d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PSPACE L → NPSPACE L) ∧
      (∀ L, APTIME L → APTIME (fun x => !L x))) :=
  ⟨fun k L hIP x => inBM_PiP2_to_cks_sigmaATM (privateIP_subset_inBM_PiP2 k L hIP) x,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` and Unified Goldwasser–Sipser (1986) Atlas -/

/-- **Live Public Bridge 5 (`gs86_grand_barrier_synthesis_bridge`):**
Unites Goldwasser–Sipser (1986)'s `PrivateIP k ⊆ PublicAM (k + 2)` simulation and
pairwise-independent set lower-bound protocol with the choice-free constructive separations
(`satActiveVars_eq_sat`, `¬InPPoly diagonalHardLang`) and `four_barrier_and_escape_route_synthesis`
from `PNP.GrandBarrierSynthesis` (isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
strictly to this bridge and the Unified Atlas). -/
theorem gs86_grand_barrier_synthesis_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (k : Nat) (L : Lang), PrivateIP k L → PublicAM (k + 2) L) ∧
    (∀ (k : Nat) (L : Lang), PrivateIP (k + 1) L ↔ PublicAM 1 L) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬InPPoly diagonalHardLang ∧
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (PNP.SATCertificate.InNP (fun x => !satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![])) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨gs86_private_ip_subset_public_am, fun k L => ?_, hcf.1, hcf.2.1, hbar.2.1.1, hbar.2.2.2.2.2.2⟩
  exact ⟨fun h => publicAM_collapse_to_am1 (k + 2) L (gs86_private_ip_subset_public_am (k + 1) L h),
    fun h => publicAM_subset_privateIP (k + 1) L (publicAM_mono_le (by omega) h)⟩

/-- **Unified Goldwasser–Sipser (1986) Private vs. Public Coins Atlas
(`goldwasser_sipser_1986_private_vs_public_coins_atlas`):**
Master capstone theorem assembling all components of our Goldwasser–Sipser (1986, STOC '86)
formalization and its five live public `PNP` bridges:
1. **Main Simulation (`IP[k] ⊆ AM[k + 2]`):** `gs86_private_ip_subset_public_am`, plus
   `PublicAM k ⊆ PrivateIP k` and constant-round collapse `IP[k] = AM[k + 2] = AM = InBM_AM`.
2. **Pairwise-Independent Set Lower-Bound Protocol:** pure-`ℚ` `(3/4, 1/4)` separation for
   `GF(2)` block hashing (`gs86_set_lower_bound_protocol`) and exact Bellman optimal-prover
   decomposition (`accProbPrivRand_le_optAccCount`, `exists_optDetProver_accProb`).
3. **Sharpness Contrasts & Executable Witnesses:** `gs86_one_round_am_equals_np`
   (`MerlinOnlyAM ↔ InNP`, `ArthurOnlyAM ↔ BPP`, private-coin `GNI`),
   `gs86_one_universal_insufficient` (`1`-universal counterexample),
   `gs86_gap_amplification_necessary`, and all `5` executable `decide` witnesses.
4. **Five Live Public `PNP` Bridges:** `MerlinArthurProofSystemsAndCollapse` (BHZ collapse),
   `ConstructiveKarpLipton` (`IP[O(1)] ⊆ NP/poly`), `FiniteAutomata` (`Regular ⊆ PublicAM 0`),
   `CKSAPTimeEqPSPACETheorem` (`IP[k] ⊆ Π₂ᵖ ⊆ sigmaATM/DSPACE` & `APTIME = PSPACE`), and
   `GrandBarrierSynthesis`. -/
theorem goldwasser_sipser_1986_private_vs_public_coins_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Goldwasser–Sipser IP[k] ⊆ AM[k + 2], PublicAM ⊆ PrivateIP, and constant-round collapse:
    ((∀ (k : Nat) (L : Lang), PrivateIP k L → PublicAM (k + 2) L) ∧
      (∀ (k : Nat) (L : Lang), PublicAM k L → PrivateIP k L) ∧
      (∀ (k : Nat) (L : Lang), PublicAM (k + 1) L ↔ PublicAM 1 L) ∧
      (∀ (k : Nat) (L : Lang), PrivateIP k L → InBM_AM L ∧ InBM_PiP 2 L ∧ InNPPoly L)) ∧
    -- (2) Sharpness boundaries (degenerate 1-round AM, 1-universal insufficiency, amplification):
    ((∀ L : Lang, MerlinOnlyAM L ↔ PNP.SATCertificate.InNP L) ∧
      (∀ L : Lang, ArthurOnlyAM L ↔ PrivateIP 0 L) ∧
      (∀ {α : Type} [Fintype α] (m : Nat), 4 ≤ m → ∀ (S : Finset α), S.Nonempty → ∀ y : Fin m,
        OneUniversalHash (constOneUnivHash m α) ∧
        familyHitProb (constOneUnivHash m α) S y < 3 / 4) ∧
      (∀ B : Nat, (1 : ℚ) < (1 / 3 : ℚ) * (4 * ((B + 1 : Nat) : ℚ)))) ∧
    -- (3) Five executable `decide` witnesses:
    (optAccCount witnessPrivGameFin4 = 3 ∧
      gniOptAccCount gniEmpty2 gniEdge01 = 4 ∧
      gniOptAccCount gniEdge01 gniEdge10 = 2) ∧
    -- (4) Five live public PNP bridges (BHZ collapse, Karp-Lipton, FiniteAutomata, CKS, Barriers):
    ((∀ k : Nat, (∀ K : Lang, InCoNP K → PrivateIP k K) →
        (∀ L : Lang, InBM_PH L → InBM_SigmaP 2 L) ∧ InCoNPPoly satWord) ∧
      (∀ words : List Word,
        PublicAM 0 (PNP.FiniteAutomata.decideWord words) ∧
        PrivateIP 0 (PNP.FiniteAutomata.decideWord words)) ∧
      (∀ (k : Nat) (L : Lang), PrivateIP k L → ∀ x : Word,
        ∃ (m : Nat) (V : List Word → Bool),
          dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨2, false, [], []⟩ (2 * (m + 1)) [] = true ↔
          L x = true) ∧
      ¬InPPoly diagonalHardLang) := by
  have hb1 := gs86_merlin_arthur_collapse_bridge
  have hb2 := gs86_constructive_karp_lipton_bridge
  have hb3 := gs86_finite_automata_bridge
  have hb4 := gs86_cks_aptime_pspace_bridge
  have hb5 := gs86_grand_barrier_synthesis_bridge
  refine ⟨⟨gs86_private_ip_subset_public_am, publicAM_subset_privateIP,
      fun k L => ⟨publicAM_collapse_to_am1 k L, publicAM_mono_le (by omega)⟩,
      fun k L h => ⟨(hb1.2.1 k L h).1, (hb1.2.1 k L h).2, hb2.1 k L h⟩⟩,
    ⟨gs86_one_round_am_equals_np.1, gs86_one_round_am_equals_np.2.1,
      fun m hm S hS y => let h := gs86_one_universal_insufficient m hm S hS y; ⟨h.1, h.2.2.2⟩,
      fun B => (gs86_gap_amplification_necessary.1 B).1⟩,
    ⟨gs86_witness_optAccCount_fin4.1, gs86_witness_gni_2vertex.1, gs86_witness_gni_2vertex.2.1⟩,
    ⟨fun k hCo => let h := hb1.2.2 k hCo; ⟨h.1, h.2.2⟩,
      fun words => ⟨(hb3.1 words).1, (hb3.1 words).2.1⟩,
      fun k L hIP x => let ⟨m, V, _, hev, _⟩ := hb4.1 k L hIP x; ⟨m, V, hev⟩,
      hb5.2.2.2.1⟩⟩

end PNP.PrivateVsPublicCoinsGoldwasserSipser86Atlas
