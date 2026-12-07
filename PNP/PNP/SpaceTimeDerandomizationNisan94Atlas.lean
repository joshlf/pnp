/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NisanStochasticMatrixPowerCore
import PNP.NisanHashAveragingApproximationCore
import PNP.NisanRLInSCTheorem
import PNP.VLAndVNLWitnessingCore
import PNP.VNLToVNC2Savitch
import PNP.ConsFreeLogSpaceSimulation
import PNP.ConsFreeLogSpaceMachine

/-!
# Nisan (1994) Space–Time Derandomization Atlas (`RL ⊆ BPL ⊆ SC²` and Log-Space Bridges)

This atlas unifies the three-module formalization of Noam Nisan's *RL ⊆ SC*
(*Computational Complexity* 4(1):1–11, 1994; *STOC* 1992, pp. 619–623) with the repository's
bounded-arithmetic (`VL`, `VNL`, `VNC²`) and `CONS`-free logspace developments:

1. **Matrix-Squaring & Toeplitz Averaging Core (`nisan94_matrix_and_hash_core`):**
   Exposes the `L₁` operator-norm error telescope for `k`-level approximate matrix squaring
   (`nisan_matrix_squaring_telescope`, `nisan_subset_accept_error_le`) and explicit `O(r)`-bit
   Toeplitz pairwise-independent hash averaging (`toeplitzPairwiseIndep`,
   `exists_good_nisan_hash`, `findGoodToeplitzHash_spec`, `nisan_est_error_lt_one_sixth`,
   `nisan_sc_sim_correct`).
2. **Simultaneous `poly(n)` Time & `O(log² n)` Space Inclusions (`nisan94_sc2_inclusions`):**
   Records `InL ⊆ InRL ⊆ InBPL ⊆ InSC2` together with the explicit deterministic simulator
   `nisanSCMachine M` for any well-formed `RLMachine M` deciding `L` with bounded error.
3. **Log-Space Witnessing, Circuit, & `CONS`-Free Corollaries
   (`nisan94_logspace_witnessing_and_circuit_corollaries`, `nisan94_vnl_sub_vnc2`):**
   Connects `InRL` with `InUniformNC1 ⊆ InL`, `InNL = coNL`, `InNC2`, `InNC2Circuit`, and
   `InBM_P` alongside the syntactic translation `VNL ⊆ VNC²` (`vnl_sub_vnc2`), Cook–Nguyen
   proof-system equivalences (`VL ↔ L`, `VNL ↔ NL`, `VNC² ↔ InNC2`), and Jones's `CONS`-free
   tail-recursive logspace characterization (`InConsFreeTailRec ↔ InBM_L ⊆ P ∩ PSPACE`).
4. **Master Synthesis (`nisan94_space_time_derandomization_atlas`):**
   Bundles all inclusion chains, the explicit `SC²` simulation theorem, the strict quasipolynomial
   separation contrasting Savitch's `n^{O(log n)}` simulation with Nisan's `poly(n)`-time `SC²`
   algorithm (`quasipolynomial_dominates_polynomial`), and the cross-model bridges.
-/

namespace PNP.NisanRLInSC

open PNP.VLVNLSecondOrder
open PNP.ConsFreePrograms

/-- **Syntactic Proof Translation Bridge (`VNL ⊆ VNC²`):**
Re-exports `VNLToVNC2Savitch`'s constructive proof compiler translating any `VNLProof` into a
`VNC2Proof` via Savitch-style reachability axioms. -/
def nisan94_vnl_sub_vnc2 {L Γ Δ} (π : VNLProof L Γ Δ) : VNC2Proof L Γ Δ :=
  vnl_sub_vnc2 π

/-- **Matrix-Squaring & Toeplitz Hash Averaging Summary:**
Bundles the `L₁` operator-norm telescoping bound (`nisan_matrix_squaring_telescope`,
`nisan_subset_accept_error_le`) with explicit `3r`-bit Toeplitz pairwise-independent hash
existence (`exists_good_nisan_hash`), additive approximation `< 1/6`
(`nisan_est_error_lt_one_sixth`), and deterministic simulation correctness
(`nisan_sc_sim_correct`). -/
theorem nisan94_matrix_and_hash_core :
    (∀ {N : Nat} (M₀ : StochMat N) (M : Nat → StochMat N), M 0 = M₀ → ∀ δ : ℚ, 0 ≤ δ →
      ∀ k : Nat, (∀ i < k, rowL1Norm ((M (i + 1)).mat - (M i).mat * (M i).mat) ≤ δ) →
      rowL1Norm ((M k).mat - M₀.mat ^ (2 ^ k)) ≤ ((2 ^ k - 1 : Nat) : ℚ) * δ) ∧
    (∀ {N : Nat} (M₀ : StochMat N) (M : Nat → StochMat N), M 0 = M₀ → ∀ δ : ℚ, 0 ≤ δ →
      ∀ k : Nat, (∀ i < k, rowL1Norm ((M (i + 1)).mat - (M i).mat * (M i).mat) ≤ δ) →
      ∀ (S : Finset (Fin N)) (u : Fin N),
      |∑ v ∈ S, (M k).mat u v - ∑ v ∈ S, (M₀.mat ^ (2 ^ k)) u v| ≤
        ((2 ^ k - 1 : Nat) : ℚ) * δ) ∧
    (∀ {N D K : Nat} (H : PairwiseIndepHash D K), 0 < N → ∀ (hD : 0 < D), 0 < K →
      ∀ (f : Fin N → Fin D → Fin N) (δ : ℚ), 0 < δ → 2 * (N : ℚ) ^ 4 ≤ (D : ℚ) * δ ^ 2 →
      ∃ k : Fin K,
        (∀ u w : Fin N,
          |hashSqMat H hD f k u w - ((transMat f hD).mat * (transMat f hD).mat) u w| ≤
            δ / (N : ℚ)) ∧
        rowL1Norm (hashSqMat H hD f k - (transMat f hD).mat * (transMat f hD).mat) ≤ δ) ∧
    (∀ {N : Nat} (_ : 0 < N) (r k : Nat) (step1 : Fin N → Bool → Fin N) (u0 : Fin N)
      (acc : Fin N → Bool), 2 * N ^ 4 * (6 * 2 ^ k) ^ 2 ≤ 2 ^ r →
      |nisanEstProb r k step1 u0 acc - walkAcceptProb step1 u0 (2 ^ k) acc| < (1 : ℚ) / 6) ∧
    (∀ {N : Nat} (_ : 0 < N) (r k T : Nat) (step1 : Fin N → Bool → Fin N) (u0 : Fin N)
      (isHalted acc : Fin N → Bool),
      (∀ w : Fin N, isHalted w = true → ∀ b : Bool, step1 w b = w) → T ≤ 2 ^ k →
      (∀ xs : Fin T → Fin 2, isHalted (walkStep (boolStepToFin2 step1) u0 T xs) = true) →
      2 * N ^ 4 * (6 * 2 ^ k) ^ 2 ≤ 2 ^ r →
      ((2 : ℚ) / 3 ≤ walkAcceptProb step1 u0 T acc → nisanSCSim r k step1 u0 acc = true) ∧
      (walkAcceptProb step1 u0 T acc ≤ (1 : ℚ) / 3 → nisanSCSim r k step1 u0 acc = false)) :=
  ⟨fun M₀ M h0 δ hδ k hstep => nisan_matrix_squaring_telescope M₀ M h0 δ hδ k hstep,
   fun M₀ M h0 δ hδ k hstep S u =>
     nisan_subset_accept_error_le M₀ M h0 δ hδ k hstep S u,
   fun H hN hD hK f δ hδ hND => exists_good_nisan_hash H hN hD hK f δ hδ hND,
   fun hN r k step1 u0 acc hD_ge => nisan_est_error_lt_one_sixth hN r k step1 u0 acc hD_ge,
   fun hN r k T step1 u0 isHalted acc habs hT hHalt hD_ge =>
     nisan_sc_sim_correct hN r k T step1 u0 isHalted acc habs hT hHalt hD_ge⟩

/-- **Simultaneous `poly(n)` Time & `O(log² n)` Space Inclusions (`L ⊆ RL ⊆ BPL ⊆ SC²`):**
Records `InL ⊆ InRL ⊆ InBPL ⊆ InSC2`, `InRL ⊆ InSC2`, and well-formedness of the explicit
`SCMachine` simulator `nisanSCMachine M` for any well-formed `RLMachine M`. -/
theorem nisan94_sc2_inclusions :
    (∀ L : Word → Bool, InL L → InRL L) ∧
    (∀ L : Word → Bool, InRL L → InBPL L) ∧
    (∀ L : Word → Bool, InBPL L → InSC2 L) ∧
    (∀ L : Word → Bool, InRL L → InSC2 L) ∧
    (∀ M : RLMachine, M.WellFormed → (nisanSCMachine M).WellFormed) :=
  ⟨inL_subset_inRL, inRL_subset_inBPL, nisan_1994_bpl_and_rl_subset_sc2.1,
   nisan_1994_bpl_and_rl_subset_sc2.2, fun _ hM => nisanSCMachine_wf hM⟩

/-- **Witnessing, Circuit, & `CONS`-Free Log-Space Corollaries of `RL ⊆ BPL ⊆ SC²`:**
Links `InRL` with `InUniformNC1 ⊆ InL ⊆ InNL = coNL ⊆ InNC2 ⊆ InNC2Circuit ⊆ InBM_P`, syntactic
proof translation `VNL ⊆ VNC²`, Cook–Nguyen equivalences (`VL ↔ L`, `VNL ↔ NL`, `VNC² ↔ InNC2`),
and Jones's `CONS`-free logspace chain (`InConsFreeTailRec ↔ InBM_L ⊆ P ∩ PSPACE`). -/
theorem nisan94_logspace_witnessing_and_circuit_corollaries :
    (∀ L : Word → Bool, SecondOrderBoundedArith.InUniformNC1 L → InRL L) ∧
    (∀ L : Word → Bool, InRL L → InNL L) ∧
    (∀ L : Word → Bool, InNL L ↔ InNL (fun x => !L x)) ∧
    (∀ L : Word → Bool, InRL L → InNC2 L) ∧
    (∀ L : Word → Bool, InRL L → InNC2Circuit L) ∧
    (∀ L : Word → Bool, InRL L → SecondOrderBoundedArith.InBM_P L) ∧
    (∀ {L Γ Δ}, VNLProof L Γ Δ → Nonempty (VNC2Proof L Γ Δ)) ∧
    (∀ L : Word → Bool, InL L ↔ ProvablyDefinesLangCN .vl L) ∧
    (∀ L : Word → Bool, InNL L ↔ ProvablyDefinesLangCN .vnl L) ∧
    (∀ L : Word → Bool, InNC2 L ↔ ProvablyDefinesLangCN .vnc2 L) ∧
    (∀ L : Word → Bool, InConsFreeTailRec L ↔ InBM_L L) ∧
    (∀ {L : Word → Bool}, InBM_L L → ClockedAlternationCore.InBM_P L) ∧
    (∀ {L : Word → Bool}, InBM_L L → LeivantMarionTieredPSpace.InBM_PSPACE L) :=
  ⟨fun L hU => inL_subset_inRL L (inUniformNC1_subset_inL L hU),
   inRL_subset_inNL,
   inNL_eq_coNL,
   fun L hR => inNL_subset_inNC2 L (inRL_subset_inNL L hR),
   fun L hR => inNC2_subset_inNC2Circuit L (inNL_subset_inNC2 L (inRL_subset_inNL L hR)),
   fun L hR => inNC2_subset_inBM_P L (inNL_subset_inNC2 L (inRL_subset_inNL L hR)),
   fun h => ⟨vnl_sub_vnc2 h⟩,
   vl_characterizes_L,
   vnl_characterizes_NL,
   vnc2_defines_iff_inNC2,
   tailCF_iff_inBM_L,
   inBM_L_implies_inBM_P,
   inBM_L_implies_inBM_PSPACE⟩

/-- **Master Space–Time Derandomization Atlas (Nisan 1994):**
Synthesizes the full `RL ⊆ BPL ⊆ SC²` formalization:
1. Simultaneous `poly(n)`-time / `O(log² n)`-space simulation (`nisan94_sc2_inclusions`),
2. Stochastic matrix-squaring error telescoping and explicit Toeplitz `O(log n)`-bit pairwise-
   independent hash averaging (`nisan94_matrix_and_hash_core`),
3. Strict quasipolynomial vs. polynomial separation contrasting Savitch (`n^{O(log n)}` time) with
   Nisan (`poly(n)` time, `O(log² n)` space) (`quasipolynomial_dominates_polynomial`),
4. Bounded-arithmetic (`VL`/`VNL`/`VNC²`), uniform circuit (`NC¹`/`NC²`), and `CONS`-free
   logspace bridges (`nisan94_logspace_witnessing_and_circuit_corollaries`). -/
theorem nisan94_space_time_derandomization_atlas :
    ((∀ L : Word → Bool, InL L → InRL L) ∧
     (∀ L : Word → Bool, InRL L → InBPL L) ∧
     (∀ L : Word → Bool, InBPL L → InSC2 L) ∧
     (∀ L : Word → Bool, InRL L → InSC2 L) ∧
     (∀ M : RLMachine, M.WellFormed → (nisanSCMachine M).WellFormed)) ∧
    (∀ C k : Nat, ∃ N₀ : Nat, ∀ n ≥ N₀, C * (n + 2) ^ k < (n + 2) ^ (Nat.log2 (n + 2))) ∧
    ((∀ L : Word → Bool, SecondOrderBoundedArith.InUniformNC1 L → InRL L) ∧
     (∀ L : Word → Bool, InRL L → InNL L) ∧
     (∀ L : Word → Bool, InNL L ↔ InNL (fun x => !L x)) ∧
     (∀ L : Word → Bool, InRL L → InNC2 L) ∧
     (∀ L : Word → Bool, InRL L → InNC2Circuit L) ∧
     (∀ L : Word → Bool, InRL L → SecondOrderBoundedArith.InBM_P L) ∧
     (∀ {L Γ Δ}, VNLProof L Γ Δ → Nonempty (VNC2Proof L Γ Δ)) ∧
     (∀ L : Word → Bool, InL L ↔ ProvablyDefinesLangCN .vl L) ∧
     (∀ L : Word → Bool, InNL L ↔ ProvablyDefinesLangCN .vnl L) ∧
     (∀ L : Word → Bool, InNC2 L ↔ ProvablyDefinesLangCN .vnc2 L) ∧
     (∀ L : Word → Bool, InConsFreeTailRec L ↔ InBM_L L) ∧
     (∀ {L : Word → Bool}, InBM_L L → ClockedAlternationCore.InBM_P L) ∧
     (∀ {L : Word → Bool}, InBM_L L → LeivantMarionTieredPSpace.InBM_PSPACE L)) :=
  ⟨nisan94_sc2_inclusions, quasipolynomial_dominates_polynomial,
   nisan94_logspace_witnessing_and_circuit_corollaries⟩

end PNP.NisanRLInSC
