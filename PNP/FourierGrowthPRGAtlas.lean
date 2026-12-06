/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PolarizingRandomWalkCore
import PNP.SecondFourierLevelPRGTheorem
import PNP.UnorderedROBPFourierGrowthCore
import PNP.RazTalAC0FourierTailCore
import PNP.DFKO07BoundedFourierTailCore
import PNP.GMRTV12IteratedRestrictionPRGCore
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.Nisan91AC0UnconditionalPRGTheorem
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Fourier Growth & Polarizing-Walk PRG Synthesis Atlas

This synthesis module unites the polarizing-walk PRG framework (`CHHL '19`, `CHLT '19`) and
unordered `ROBP` Fourier-growth PRG framework (`CHRT '18`, `FK '18`) with the live Fourier-tail,
iterated-restriction, ordered-`ROBP`, `AC⁰`, and barrier modules in `PNP`—**without any direct
`import Mathlib.*` dependencies**:

1. **Polarizing-Walk & Fourier-Tail Panorama (`Section 1`):**
   - Connects `PNP.PolarizingRandomWalkCore` (`CHHL '19` unconditional `L_{1, k} ≤ A · t^k`
     polarizing-walk PRG) and `PNP.SecondFourierLevelPRGTheorem` (`CHLT '19` Hessian-restriction
     bridge, unconditional fractional-to-Boolean lifting, unconditional `AC⁰` small-step walk, and
     explicit open `AC⁰[⊕]` frontier) directly to `PNP.RazTalAC0FourierTailCore` (`AC⁰` level-2
     tail & Forrelation separation) and `PNP.DFKO07BoundedFourierTailCore` (bounded-degree variance
     & conditional-expectation Fourier tail invariance).
2. **Ordered vs Unordered `ROBP` & `AC⁰`/`ROCNF` PRG Panorama (`Section 2`):**
   - Connects `PNP.UnorderedROBPFourierGrowthCore` (unconditional `W ≤ 2` `PermROBP` Fourier growth
     `L_{1, k} ≤ 2^k` and `O(log²(n / ε))` polarizing-walk PRG, `CHRT '18` `W`-width growth spec,
     and `FK '18` `O(log³(n · W / ε))` damped PRG) directly to
     `PNP.INW94ROBPAndNetworkFoolingTheorem` (ordered layered `ROBP` `O(log² n)` PRG),
     `PNP.GMRTV12IteratedRestrictionPRGCore` (`ROCNF` iterated restriction), and
     `PNP.Nisan91AC0UnconditionalPRGTheorem` (Nisan `AC⁰` PRG and its `MOD_2` parity distinguisher).
3. **Barrier & Consistency Synthesis + Concrete Witnesses (`Section 3`):**
   - Packages the constructive `Classical.choice`-free separations and Razborov–Rudich natural proofs
     barrier separately from the single final `FFL.Entailment.Consistent Peano`-indexed grand
     synthesis capstone `fourier_growth_prg_grand_synthesis`.
-/

set_option autoImplicit false

namespace PNP.FourierGrowthPRGAtlas

open PNP.PolarizingRandomWalkCore
open PNP.SecondFourierLevelPRGTheorem
open PNP.UnorderedROBPFourierGrowthCore
open PNP.RazTalAC0FourierTailCore
open PNP.DFKO07BoundedFourierTailCore
open PNP.GMRTV12IteratedRestrictionPRGCore
open PNP.INW94ROBPAndNetworkFoolingTheorem
open PNP.Nisan91AC0UnconditionalPRGTheorem
open PNP.NaturalProofsBarrier
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Polarizing-Walk & Fourier-Tail Panorama -/

section PolarizingAndFourierTail

/-- **Polarizing-Walk & Fourier-Tail Unconditional Panorama:**
Unites `CHHL '19` polarizing-walk fooling from `L_{1, k}` bounds, unconditional `RazTal` small-step
polarization from `L_{1, 2}`, unconditional `AC⁰` polarizing-walk fooling, Raz–Tal Forrelation
pseudorandomness & counterexample separation, and `DFKO '07` bounded-degree/junta tail laws. -/
theorem polarizing_walk_fourier_prg_panorama :
    -- (1) `CHHL '19` unconditional polarizing-walk PRG (`L_{1, k} ≤ A · t^k`):
    (∀ {n A_nat tNat invEps : Nat} (_hn : 1 ≤ n) (_hA : 1 ≤ A_nat) (_ht : 1 ≤ tNat)
        (_heps : 1 ≤ invEps) {f : (Fin n → Bool) → ℝ} (_hf : ∀ z, |f z| ≤ 1)
        (_hL1 : ∀ (ρ : Fin n → Option Bool) (k : Nat), 1 ≤ k →
          PNP.RazTalAC0FourierTailCore.fourierL1Level (restrictFn f ρ) k ≤
            (A_nat : ℝ) * (tNat : ℝ) ^ k),
      |distExpectR (PNP.NisanZuckermanExtractorCore.unifDist
            (Fin (chhlSeedLen n A_nat tNat invEps) → Bool))
          (fun seed => f (chhlPRG n A_nat tNat invEps seed)) -
        PNP.ForrelationQuantumQueryCore.uniformExpect f| ≤ (1 : ℝ) / (invEps : ℝ)) ∧
    -- (2) Unconditional small-step `L_{1, 2}` polarizing-walk PRG:
    (∀ {n bNat invEps : Nat} (_hb : 1 ≤ bNat) (_heps : 1 ≤ invEps)
        {f : (Fin n → Bool) → ℝ} (_hf : ∀ z, |f z| ≤ 1)
        (_hL2 : ∀ ρ : Fin n → Option Bool,
          PNP.RazTalAC0FourierTailCore.fourierL1Level (restrictFn f ρ) 2 ≤ (bNat : ℝ)),
      |distExpectR (PNP.NisanZuckermanExtractorCore.unifDist
            (Fin (slowWalkSteps n invEps * (2 * slowWalkStepD n bNat invEps)) → Bool))
          (fun seed => f (slowLevel2PRG n bNat invEps seed)) -
        PNP.ForrelationQuantumQueryCore.uniformExpect f| ≤ (1 : ℝ) / (invEps : ℝ)) ∧
    -- (3) Unconditional `AC⁰` polarizing-walk PRG directly from `ac0_fourier_l1_level2_bound`:
    (∀ {m d w S invEps : Nat} (_heps : 1 ≤ invEps) (C : AC0Formula m),
      C.depth ≤ d → C.bottomWidth ≤ w → C.gateCount ≤ S →
      4 * (32 * switchingDepthParam d w S m) ^ d ≤ m →
      |distExpectR (PNP.NisanZuckermanExtractorCore.unifDist (Fin (slowWalkSteps m invEps *
            (2 * slowWalkStepD m (ac0L1Level2Nat d w S m) invEps)) → Bool))
            (fun seed =>
              boolToReal (C.eval (slowLevel2PRG m (ac0L1Level2Nat d w S m) invEps seed))) -
          PNP.ForrelationQuantumQueryCore.uniformExpect (fun x => boolToReal (C.eval x))| ≤
        (1 : ℝ) / (invEps : ℝ)) ∧
    -- (4) Raz–Tal `AC⁰` Forrelation fooling & promise counterexample:
    ((∀ {n d w S : Nat}, 2 ≤ n → ∀ C : AC0Formula (2 * 2 ^ n),
        C.depth ≤ d → C.bottomWidth ≤ w → C.gateCount ≤ S →
        4 * (32 * switchingDepthParam d w S (2 * 2 ^ n)) ^ d ≤ 2 * 2 ^ n →
        |(∑ fg : PNP.ForrelationQuantumQueryCore.ForrCoord n → Bool,
              PNP.ForrelationQuantumQueryCore.forrPMF n fg * boolToReal (evalAC0OnForr C fg)) -
            PNP.ForrelationQuantumQueryCore.uniformExpect
              (fun fg : PNP.ForrelationQuantumQueryCore.ForrCoord n → Bool =>
                boolToReal (evalAC0OnForr C fg))| ≤
          8 * PNP.ForrelationQuantumQueryCore.rtEps n * ac0L1Level2Bound d w S (2 * 2 ^ n) /
              Real.sqrt (2 ^ n : ℝ) +
            1 / (8 * Real.sqrt (2 ^ n : ℝ))) ∧
      (∀ {n d w S : Nat}, 2 ≤ n → ∀ C : AC0Formula (2 * 2 ^ n),
        C.depth ≤ d → C.bottomWidth ≤ w → C.gateCount ≤ S →
        4 * (32 * switchingDepthParam d w S (2 * 2 ^ n)) ^ d ≤ 2 * 2 ^ n →
        8 * PNP.ForrelationQuantumQueryCore.rtEps n * ac0L1Level2Bound d w S (2 * 2 ^ n) /
              Real.sqrt (2 ^ n : ℝ) +
            1 / (8 * Real.sqrt (2 ^ n : ℝ)) +
            256 / ((2 ^ n : ℝ) * PNP.ForrelationQuantumQueryCore.rtEps n ^ 2) <
          PNP.ForrelationQuantumQueryCore.rtEps n / 8 →
        ∃ fg : PNP.ForrelationQuantumQueryCore.ForrCoord n → Bool,
          (PNP.ForrelationQuantumQueryCore.rtEps n / 8 ≤
              PNP.ForrelationQuantumQueryCore.forrelationSlice n fg ∧
            evalAC0OnForr C fg = false) ∨
          (|PNP.ForrelationQuantumQueryCore.forrelationSlice n fg| ≤
              PNP.ForrelationQuantumQueryCore.rtEps n / 16 ∧
            evalAC0OnForr C fg = true))) ∧
    -- (5) `DFKO '07` bounded-degree total influence & conditional-expectation Fourier tail bounds:
    ((∀ {n k : Nat} {f : (Fin n → Bool) → ℝ}, HasDegreeLe k f →
        totalInf f ≤ (k : ℝ) * variance f) ∧
      (∀ {n : Nat} (J : Finset (Fin n)) (k : Nat) (f : (Fin n → Bool) → ℝ),
        fourierTail k (condExpect J f) ≤ fourierTail k f)) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro n A_nat tNat invEps hn hA ht heps f hf hL1
    exact (chhl19_polarizing_walk_prg_theorem hn hA ht heps hf hL1).1
  · intro n bNat invEps hb heps f hf hL2
    exact raztal_small_step_polarizing_walk_unconditional hb heps hf hL2
  · intro m d w S invEps heps C hd hw hS hm
    exact ac0_raztal_polarizing_walk_unconditional heps C hd hw hS hm
  · intro n d w S hn C hd hw hS hm
    exact raztal_ac0_fooling_forrelation hn C hd hw hS hm
  · intro n d w S hn C hd hw hS hm hmargin
    exact exists_forrelation_promise_counterexample hn C hd hw hS hm hmargin
  · intro n k f hf
    exact totalInf_le_deg_mul_variance hf
  · intro n J k f
    exact fourierTail_condExpect_le J k f

/-- **`CHLT '19` Second-Level Fourier Bridge (`AC⁰` + Open `AC⁰[⊕]` Frontier):**
Combines the unconditional Hessian-restriction bound `hessian_l1_le_of_restrict_l12` and
unconditional Theorem 2.2 lifting `chlt19_fractional_to_boolean_prg` with the polylog-seed `AC⁰` PRG
(`ac0_chlt19_prg_theorem`) and the conditional `AC⁰[⊕]` PRG (`ac0_parity_prg_of_second_fourier_conjecture`). -/
theorem chlt19_second_level_ac0_conditional_bridge :
    (∀ {n : Nat} {f : (Fin n → Bool) → ℝ} {b : ℝ},
      (∀ ρ : Fin n → Option Bool,
        PNP.RazTalAC0FourierTailCore.fourierL1Level (restrictFn f ρ) 2 ≤ b) →
      ∀ {x : Fin n → ℝ}, (∀ i, |x i| ≤ 1 / 2) →
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = 2),
          |partialDerivS f x S| ≤ 4 * b) ∧
    (∀ {m d w S invEps : Nat}, 1 ≤ invEps →
      CHLTFractionalPRGSpec m (ac0L1Level2Nat d w S m) invEps →
      ∃ prg : (Fin (chltSeedLen m (ac0L1Level2Nat d w S m) invEps) → Bool) → Fin m → Bool,
        chltSeedLen m (ac0L1Level2Nat d w S m) invEps ≤
          512 * (ac0L1Level2Nat d w S m) ^ 2 * invEps ^ 2 *
            (Nat.clog 2 (4 * m * invEps + 2) + 4) ^ 3 ∧
        ∀ C : AC0Formula m, C.depth ≤ d → C.bottomWidth ≤ w → C.gateCount ≤ S →
          4 * (32 * switchingDepthParam d w S m) ^ d ≤ m →
          |distExpectR (PNP.NisanZuckermanExtractorCore.unifDist
                (Fin (chltSeedLen m (ac0L1Level2Nat d w S m) invEps) → Bool))
                (fun seed => boolToReal (C.eval (prg seed))) -
              PNP.ForrelationQuantumQueryCore.uniformExpect (fun x => boolToReal (C.eval x))| ≤
            (1 : ℝ) / (invEps : ℝ)) ∧
    (∀ {d m S invEps : Nat} {b : Nat → Nat → Nat},
      AC0ParitySecondFourierConjecture d b → 1 ≤ invEps →
      CHLTFractionalPRGSpec m (b m S) invEps →
      ∃ prg : (Fin (chltSeedLen m (b m S) invEps) → Bool) → Fin m → Bool,
        ∀ F : AC0ParityFormula m, F.depth ≤ d → F.gateCount ≤ S →
          |distExpectR (PNP.NisanZuckermanExtractorCore.unifDist
                (Fin (chltSeedLen m (b m S) invEps) → Bool))
                (fun seed => boolToReal (F.eval (prg seed))) -
              PNP.ForrelationQuantumQueryCore.uniformExpect (fun x => boolToReal (F.eval x))| ≤
            (1 : ℝ) / (invEps : ℝ)) := by
  refine ⟨fun hL2 _ hx => hessian_l1_le_of_restrict_l12 hL2 hx, ?_, ?_⟩
  · intro m d w S invEps heps hSpec
    exact ac0_chlt19_prg_theorem heps hSpec
  · intro d m S invEps b hConj heps hSpec
    obtain ⟨prg, _, hfool⟩ := ac0_parity_prg_of_second_fourier_conjecture hConj heps hSpec
    exact ⟨prg, hfool⟩

end PolarizingAndFourierTail

/-! ## Section 2: Ordered vs Unordered `ROBP` & `AC⁰`/`ROCNF` PRG Panorama -/

section ROBPAndPRGComparisons

/-- **Ordered vs Unordered `ROBP` & `AC⁰`/`ROCNF` PRG Panorama:**
Unites:
1. Unconditional width-`≤ 2` unordered `ROBP` `CHRT '18` Fourier growth & `O(log²(n/ε))` PRG.
2. General-width `CHRT '18` unordered `ROBP` PRG (`Õ((log n)^{2W+2})`) & `FK '18` `O(log³(nW/ε))` PRG.
3. Ordered layered `ROBP` `INW '94` `O(log² n)` PRG (`inw94_fools_robp_explicit`).
4. `GMRTV '12` `ROCNF` iterated restriction (`gmrtv12_expectation_preservation`).
5. `Nisan '91` `AC⁰` `O(log^{2d+2} m)` PRG vs its explicit `MOD_2` distinguisher. -/
theorem unordered_vs_ordered_robp_prg_panorama :
    -- (1) Unconditional `W ≤ 2` unordered `ROBP` Fourier growth + `O(log²(n/ε))` PRG:
    ((∀ {W n : Nat}, W ≤ 2 → ∀ (B : PNP.GMRTV12PseudorandomRestrictCore.PermROBP W n) (k : Nat),
        1 ≤ k →
        PNP.RazTalAC0FourierTailCore.fourierL1Level (fun x => boolToReal (B.eval x)) k ≤
          (2 : ℝ) ^ k) ∧
      (∀ {n W invEps : Nat}, 1 ≤ n → W ≤ 2 → 1 ≤ invEps →
        ∀ B : PNP.GMRTV12PseudorandomRestrictCore.PermROBP W n,
        |distExpectR (PNP.NisanZuckermanExtractorCore.unifDist (Fin (chhlSeedLen n 1 2 invEps) → Bool))
              (fun seed => boolToReal (B.eval (chhlPRG n 1 2 invEps seed))) -
            PNP.ForrelationQuantumQueryCore.uniformExpect (fun x => boolToReal (B.eval x))| ≤
          (1 : ℝ) / (invEps : ℝ))) ∧
    -- (2) `CHRT '18` unconditional discharge (`W ≤ 2`) + general-width PRG + `FK '18` PRG:
    ((∀ {W : Nat}, W ≤ 2 → CHRT18WidthGrowthSpec 1 W) ∧
      (∀ {C_chrt W n invEps : Nat}, CHRT18WidthGrowthSpec C_chrt W → 1 ≤ n → 1 ≤ invEps →
        ∀ B : PNP.GMRTV12PseudorandomRestrictCore.PermROBP W n,
        |distExpectR (PNP.NisanZuckermanExtractorCore.unifDist
              (Fin (chhlSeedLen n 1 (chrtStepBase C_chrt W n) invEps) → Bool))
              (fun seed => boolToReal (B.eval (chhlPRG n 1 (chrtStepBase C_chrt W n) invEps seed))) -
            PNP.ForrelationQuantumQueryCore.uniformExpect (fun x => boolToReal (B.eval x))| ≤
          (1 : ℝ) / (invEps : ℝ)) ∧
      (∀ {W n invEps : Nat}, FK18DampedPRGSpec W invEps → 1 ≤ n →
        ∃ prg : (Fin (fk18SeedLen n W invEps) → Bool) → Fin n → Bool,
          fk18SeedLen n W invEps ≤ (Nat.clog 2 (n + W * invEps + 2) + 4) ^ 3 ∧
          ∀ B : PNP.GMRTV12PseudorandomRestrictCore.PermROBP W n,
            |distExpectR (PNP.NisanZuckermanExtractorCore.unifDist
                  (Fin (fk18SeedLen n W invEps) → Bool))
                  (fun seed => boolToReal (B.eval (prg seed))) -
                PNP.ForrelationQuantumQueryCore.uniformExpect (fun x => boolToReal (B.eval x))| ≤
              (1 : ℝ) / (invEps : ℝ))) ∧
    -- (3) Ordered layered `ROBP` `INW '94` explicit `O(log² n)` PRG:
    ((∀ b k c e w : Nat, w ≤ 2 ^ c →
        ∀ (P : PNP.INW94RecursiveGeneratorCore.Prog w
            (INW94ROBPAndNetworkFoolingTheorem.Block b) k)
          (s : Fin w) (acc : Finset (Fin w)),
        |INW94ROBPAndNetworkFoolingTheorem.genAccept
              (INW94ROBPAndNetworkFoolingTheorem.concreteTower b
                (INW94ROBPAndNetworkFoolingTheorem.inwEll_ne_zero b k c e)) k P s acc -
            INW94ROBPAndNetworkFoolingTheorem.uniAccept P s acc| ≤ 1 / 2 ^ e) ∧
      (∀ C b k c e : Nat, b ≤ C * (k + 1) → c ≤ C * (k + 1) → e ≤ C * (k + 1) →
        INW94ROBPAndNetworkFoolingTheorem.inwSeedBits b k c e ≤ (25 * C + 30) * (k + 1) ^ 2)) ∧
    -- (4) `GMRTV '12` `ROCNF` expectation preservation:
    (∀ {n W₀ t_tail : Nat}
        {D_T D_y : PNP.NisanZuckermanExtractorCore.Dist (Fin n → Bool)} {δ_T δ_y γ : ℚ},
      PNP.GMRTV12PseudorandomRestrictCore.IsEpsBiased D_T δ_T → 0 ≤ δ_T →
      PNP.GMRTV12PseudorandomRestrictCore.IsEpsBiased D_y δ_y → 0 ≤ δ_y →
      0 < γ → γ ≤ 1 →
      ∀ f : PNP.GMRTV12PseudorandomRestrictCore.ROCNF n,
      let BNat := 2 * t_tail + 1
      |PNP.NisanZuckermanExtractorCore.expect
            (PNP.NisanZuckermanExtractorCore.prodDist D_T D_y)
            (fun p => PNP.GMRTV12IteratedRestrictionPRGCore.restrictExpect f p.1 p.2) -
          PNP.NisanZuckermanExtractorCore.expect
            (PNP.NisanZuckermanExtractorCore.unifDist (Fin n → Bool)) f.evalQ| ≤
        (4 : ℚ) / (2 : ℚ) ^ t_tail +
        3 * γ * PNP.GMRTV12IteratedRestrictionPRGCore.taylorCap (BNat + 1) +
        δ_y * ((BNat * 2 ^ W₀ + 1 : Nat) : ℚ) ^ (4 * BNat + t_tail + 2) +
        (2 / γ ^ 2) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) +
        (1 / γ ^ 2) * (((n : ℚ) ^ 2 + 2 * (BNat : ℚ) * (n : ℚ)) * δ_y) +
        (2 / γ) * (((3 / 4 : ℚ) ^ W₀ + δ_T) * (BNat : ℚ)) +
        (1 / γ) * ((n : ℚ) * δ_y)) ∧
    -- (5) `Nisan '91` `AC⁰` polylog PRG vs explicit `MOD_2` distinguisher:
    ((∀ d m : Nat, 2 ≤ m →
        ∃ (t : Nat) (G : (Fin t → Bool) → (Fin m → Bool)),
          t ≤ 4 * (32 ^ d * (2 * d + 9) ^ (d + 1)) ^ 2 * (Nat.log 2 m + 2) ^ (2 * d + 2) ∧
          ∀ C : PNP.Nisan91ParityHardnessPRGCore.AC0Circuit m,
            C.WellFormed → C.depth ≤ d → C.size ≤ m →
            PNP.Nisan91AC0DesignCore.distAdv G C.eval ≤ (1 : ℚ) / (m : ℚ)) ∧
      (∀ {m t ℓ a : Nat} (D : PNP.Nisan91AC0DesignCore.NisanDesign m t ℓ a), t < m →
        ∃ K : Finset (Fin m), K.Nonempty ∧
          (∀ z : Fin t → Bool,
            PNP.Nisan91AC0DesignCore.parityOnSet K
              (PNP.Nisan91AC0DesignCore.nisanAC0PRG D z) = false) ∧
          PNP.Nisan91AC0DesignCore.genProb
            (PNP.Nisan91AC0DesignCore.nisanAC0PRG D)
            (PNP.Nisan91AC0DesignCore.parityOnSet K) = 0 ∧
          PNP.Nisan91AC0DesignCore.unifProb
            (PNP.Nisan91AC0DesignCore.parityOnSet K) = (1 : ℚ) / 2)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro W n hW B k hk
    exact permROBP_width_le_two_fourierL1Level_le hW B k hk
  · intro n W invEps hn hW heps B
    exact (permROBP_width2_unconditional_prg hn hW heps B).1
  · intro W hW
    exact chrt18_width_le_two_unconditional hW
  · intro C_chrt W n invEps hSpec hn heps B
    exact (chrt18_unordered_robp_prg hSpec hn heps B).1
  · intro W n invEps hSpec hn
    exact fk18_unordered_robp_prg_theorem hSpec hn
  · intro b k c e w hw P s acc
    exact (inw94_fools_robp_explicit b k c e w hw P s acc).1
  · intro C b k c e hb hc he
    exact inwSeedBits_le_sq C b k c e hb hc he
  · intro n W₀ t_tail D_T D_y δ_T δ_y γ hT hδT hy hδy hγ0 hγ1 f
    exact gmrtv12_expectation_preservation hT hδT hy hδy hγ0 hγ1 f
  · intro d m hm
    exact nisan91_unconditional_ac0_prg_polylog_m d m hm
  · intro m t ℓ a D hstretch
    rcases ac0_mod2_breaks_nisanAC0PRG D hstretch with ⟨K, hKne, hall, hgen, hunif, _⟩
    exact ⟨K, hKne, hall, hgen, hunif⟩

end ROBPAndPRGComparisons

/-! ## Section 3: Barrier & Consistency Synthesis + Concrete Witnesses -/

section BarrierSynthesisAndWitnesses

/-- **Choice-Free & Consistency-Free Fourier-Growth / Barrier Panorama:**
Packages our unconditional polarizing-walk & `W ≤ 2` `ROBP` PRG theorems alongside
`unconditional_constructive_separations_choice_free` and `razborov_rudich_natural_proofs_barrier`
without requiring `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem fourier_growth_prg_choice_free_panorama :
    (∀ {n A_nat tNat invEps : Nat}, 1 ≤ n → 1 ≤ A_nat → 1 ≤ tNat → 1 ≤ invEps →
      ∀ {f : (Fin n → Bool) → ℝ}, (∀ z, |f z| ≤ 1) →
      (∀ (ρ : Fin n → Option Bool) (k : Nat), 1 ≤ k →
        PNP.RazTalAC0FourierTailCore.fourierL1Level (restrictFn f ρ) k ≤
          (A_nat : ℝ) * (tNat : ℝ) ^ k) →
      |distExpectR (PNP.NisanZuckermanExtractorCore.unifDist
            (Fin (chhlSeedLen n A_nat tNat invEps) → Bool))
          (fun seed => f (chhlPRG n A_nat tNat invEps seed)) -
        PNP.ForrelationQuantumQueryCore.uniformExpect f| ≤ (1 : ℝ) / (invEps : ℝ)) ∧
    (∀ {n W invEps : Nat}, 1 ≤ n → W ≤ 2 → 1 ≤ invEps →
      ∀ B : PNP.GMRTV12PseudorandomRestrictCore.PermROBP W n,
      |distExpectR (PNP.NisanZuckermanExtractorCore.unifDist (Fin (chhlSeedLen n 1 2 invEps) → Bool))
            (fun seed => boolToReal (B.eval (chhlPRG n 1 2 invEps seed))) -
          PNP.ForrelationQuantumQueryCore.uniformExpect (fun x => boolToReal (B.eval x))| ≤
        (1 : ℝ) / (invEps : ℝ)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n A_nat tNat invEps hn hA ht heps f hf hL1
    exact (chhl19_polarizing_walk_prg_theorem hn hA ht heps hf hL1).1
  · intro n W invEps hn hW heps B
    exact (permROBP_width2_unconditional_prg hn hW heps B).1
  · intro S invDenom F hSec P
    exact razborov_rudich_natural_proofs_barrier F hSec P
  · exact unconditional_constructive_separations_choice_free.1

/-- **Capstone Grand Synthesis (`fourier_growth_prg_grand_synthesis`):**
The sole theorem in this atlas requiring `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
uniting the polarizing-walk / `AC⁰` / `Forrelation` / `DFKO '07` panorama, the `CHRT '18` / `FK '18` /
`INW '94` / `GMRTV '12` / `Nisan '91` `ROBP`/`AC⁰` panorama, the second-level `CHLT '19` bridge, and
the `PA` unprovability & four-barrier synthesis from `PNP.GrandBarrierSynthesis`. -/
theorem fourier_growth_prg_grand_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n A_nat tNat invEps : Nat}, 1 ≤ n → 1 ≤ A_nat → 1 ≤ tNat → 1 ≤ invEps →
      ∀ {f : (Fin n → Bool) → ℝ}, (∀ z, |f z| ≤ 1) →
      (∀ (ρ : Fin n → Option Bool) (k : Nat), 1 ≤ k →
        PNP.RazTalAC0FourierTailCore.fourierL1Level (restrictFn f ρ) k ≤
          (A_nat : ℝ) * (tNat : ℝ) ^ k) →
      |distExpectR (PNP.NisanZuckermanExtractorCore.unifDist
            (Fin (chhlSeedLen n A_nat tNat invEps) → Bool))
          (fun seed => f (chhlPRG n A_nat tNat invEps seed)) -
        PNP.ForrelationQuantumQueryCore.uniformExpect f| ≤ (1 : ℝ) / (invEps : ℝ)) ∧
    (∀ {W n : Nat}, W ≤ 2 → ∀ (B : PNP.GMRTV12PseudorandomRestrictCore.PermROBP W n) (k : Nat),
      1 ≤ k →
      PNP.RazTalAC0FourierTailCore.fourierL1Level (fun x => boolToReal (B.eval x)) k ≤
        (2 : ℝ) ^ k) ∧
    (∀ {d m S invEps : Nat} {b : Nat → Nat → Nat},
      AC0ParitySecondFourierConjecture d b → 1 ≤ invEps →
      CHLTFractionalPRGSpec m (b m S) invEps →
      ∃ prg : (Fin (chltSeedLen m (b m S) invEps) → Bool) → Fin m → Bool,
        ∀ F : AC0ParityFormula m, F.depth ≤ d → F.gateCount ≤ S →
          |distExpectR (PNP.NisanZuckermanExtractorCore.unifDist
                (Fin (chltSeedLen m (b m S) invEps) → Bool))
                (fun seed => boolToReal (F.eval (prg seed))) -
              PNP.ForrelationQuantumQueryCore.uniformExpect (fun x => boolToReal (F.eval x))| ≤
            (1 : ℝ) / (invEps : ℝ)) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬ switchedGuardASTSentence) ∧
    (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) := by
  refine ⟨polarizing_walk_fourier_prg_panorama.1,
    unordered_vs_ordered_robp_prg_panorama.1.1,
    chlt19_second_level_ac0_conditional_bridge.2.2,
    pa_cannot_prove_no_contradiction_trigger.2.1,
    unconditional_proved_separations_and_conservativity_panorama.1.1.1,
    four_barrier_and_escape_route_synthesis.1.1.1⟩

/-- Cross-module concrete `decide` witness certifying `fracRadicalWitness`, 3-bit XOR `AC0ParityFormula`,
`width2Xor3ROBP`, and `fk18SeedLen`. -/
theorem fourier_growth_atlas_concrete_decide_witness :
    (∀ k : Fin 9, fracRadicalWitness (k.1 - 4 : Int) 4 = true) ∧
    (let f3 : AC0ParityFormula 3 :=
      .parity [.lit ⟨0, by decide⟩ false, .lit ⟨1, by decide⟩ false, .lit ⟨2, by decide⟩ false]
     f3.depth = 1 ∧ f3.gateCount = 1 ∧
     f3.eval (fun i => decide (i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2)) = true) ∧
    (PNP.NisanZuckermanBlockSourcePRG.robpEval width2Xor3ROBP
      (fun i => decide (i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2)) = true) ∧
    (chrtStepBase 1 2 6 = 25 ∧ fk18SeedLen 6 4 4 = 9 ^ 3) := by
  decide

end BarrierSynthesisAndWitnesses

end PNP.FourierGrowthPRGAtlas
