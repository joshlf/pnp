/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MYZ25GadgetlessLiftingTheorem
import PNP.GPWBlockMinEntropyDensityRestore
import PNP.CommunicationLiftingGrandAtlas
import PNP.HiddenPointerChasingMultipassLBCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Gadgetless Pointer-Chasing Lower-Bound Atlas & Cross-Domain Unification (`MYZ '25`)

Top-level atlas integrating the four-module `MYZ '25` gadgetless lifting stack for pointer chasing
`PC_k` (Xinyu Mao, Guangxu Yang, and Jiapeng Zhang, *Gadgetless Lifting Beats Round Elimination:
Improved Lower Bounds for Pointer Chasing*, *16th ITCS*, LIPIcs Vol. 325, pp. 75:1–75:14, 2025,
`https://doi.org/10.4230/LIPIcs.ITCS.2025.75`) with the rest of the repository:

1. **Full `MYZ '25` Theorem Atlas (`MYZ25GadgetlessLiftingAtlasPackage`):**
   Unites the density-restoring partition (`Lemma 8`, `E4` `57`-point `[8]^2` counterexample and
   static-`origJ` repair), entropy-increment repair (`E1` `Eq. (4)` `m = 6` refutation and `3/2`
   bound via `e² < 8`), odd-`n` parity density guard (`E3`), exact `(k - 1)`-round protocol
   padding and `PC_{20}` counterexample (`CATCH-2`), `DS(Π)` decomposition with explicit
   `aliveA, aliveB` vs. `fixedA, fixedB` and leaf-arrival trigger (`E2`, `CATCH-1`, `Lemma 11`),
   good-leaf accuracy ceiling on `n = 2 ∨ 4 ≤ n` with the `n = 3` `26`-element refutation
   (`Claim 13`, `CATCH-3`), bad-leaf probability (`Claim 14`), global accuracy (`Lemma 12`),
   potential-based average fixed-coordinate bound (`35 · CC(Π)`, `Lemma 15`), and the uniform
   distributional and randomized lower bounds (`Theorem 2`, `Corollary 3`).
2. **GPW Block Min-Entropy & Lifting Atlas Bridge (`myz25_vs_gpw_density_bridge`):**
   Connects `MYZDense` to `BlockMinEntropyDense`, `MDense`, `gpw_dense_pieces_universal_projection`,
   `gpw_trivial_cc_upper_bound_fn`, `log2_rectPartition_le_ccCost`, and the complete
   `CommunicationLiftingGrandAtlasPackage`.
3. **Multi-Pass Streaming Pointer-Chasing Bridge (`myz25_vs_multipass_hpc_bridge`):**
   Contrasts multi-pass `O(log((r + 1) · n))`-bit streaming reachability (`pcStreamAlgo_correct`)
   and `1`-pass `Ω(n)` reachability (`onePass_reachability_omega_n_lb`) with exact `(k - 1)`-round
   gadgetless `Ω(n / k + k)` pointer chasing (`myz25_cor3_randomized_pc_lb`) and the parameterized
   `AKSY '20` / `Assadi '22` / `AS '23` multi-pass streaming tradeoffs.
4. **Barrier Fence & Grand Capstone (`myz25_four_barrier_fence_peano_free`,
   `myz25_gadgetless_lifting_grand_capstone`):**
   Separates the Peano-free unconditional and barrier stack (including the `[propext, Quot.sound]`
   constructive core `unconditional_constructive_separations_choice_free` and Razborov–Rudich
   `razborov_rudich_natural_proofs_barrier`) from the sole theorem carrying
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## References

- Xinyu Mao, Guangxu Yang, and Jiapeng Zhang (2025), *Gadgetless Lifting Beats Round Elimination:
  Improved Lower Bounds for Pointer Chasing*, *16th ITCS*, LIPIcs Vol. 325, pp. 75:1–75:14,
  `https://doi.org/10.4230/LIPIcs.ITCS.2025.75`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2015 / 2018), *Deterministic communication vs.
  partition number*, *SIAM J. Comput.* 47(6):2435–2459, `doi:10.1137/16M1082007`.
- Sepehr Assadi, Gillat Kol, Raghuvansh R. Saxena, and Huacheng Yu (2020), *Multi-pass graph
  streaming lower bounds for cycle counting, MAX-CUT, matching size, and other problems*,
  *61st IEEE FOCS*, `doi:10.1109/FOCS46700.2020.00041`.
- Sepehr Assadi and Janani Sundaresan (2023), *Hidden permutations to the rescue: Multi-pass
  streaming lower bounds for approximate matching*, *64th IEEE FOCS*,
  `doi:10.1109/FOCS57990.2023.00058`.
-/

set_option autoImplicit false

namespace PNP.MYZ25GadgetlessPointerChasingAtlas

open scoped BigOperators
open scoped FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.TreeCPDensityCore (XDom YDom allXDom)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost MonoRectPartition liftedFn
  gpw_trivial_cc_upper_bound_fn log2_rectPartition_le_ccCost)
open PNP.MNSW98AsymmetricCommCore (Turn AsymDetProto)
open PNP.CommunicationComplexityClassesCore (PubRandProtocol countFin)
open PNP.MYZ25DensityRestoringCore
open PNP.MYZ25PointerChasingProtocolCore
open PNP.MYZ25GadgetlessLiftingTheorem

/-! ## Section 1: Complete `MYZ '25` Theorem & Errata Atlas -/

/-- Master theorem package assembling Pillars 1–3 of `MYZ '25` together with all four paper
errata repairs (`[MYZ25-E1..E4]`) and all three structural catches (`[P2-MYZ25-CATCH-1..3]`). -/
structure MYZ25GadgetlessLiftingAtlasPackage : Prop where
  -- Odd-`n` parity density guard for `n ≥ 2` (`[MYZ25-E3]`).
  e3_odd_n_guard : ∀ {n : Nat}, 2 ≤ n → ((n + 1) / 2) ^ 10 * 2 < n ^ 10
  -- Boundary failure witness at `n = 1` (`[MYZ25-E3]`).
  e3_n1_failure : 1 ^ 10 < ((1 + 1) / 2) ^ 10 * 2
  -- Impossibility of fixing parity on an active coordinate of a `MYZDense` set (`n ≥ 2`).
  e3_parity_impossible :
    ∀ {N n : Nat}, 2 ≤ n → ∀ {A : List (XDom N n)} {J : List (Fin N)},
      A ≠ [] → MYZDense A J → ∀ {v : Fin N}, v ∈ J → ∀ b : Bool,
        (∀ x ∈ A, decide ((x v).val % 2 = 1) = b) → False
  -- Repaired `Lemma 8` greedy density-restoring partition with static `origJ` (`[MYZ25-E4]`).
  lemma8_partition :
    ∀ {N n : Nat} (X : List (XDom N n)) (J : List (Fin N)),
      X.Nodup → J.Nodup →
      let pieces := myzDensityPartition X J
      (pieces.flatMap MYZCarvedPiece.elems).Nodup ∧
      (∀ x, x ∈ pieces.flatMap MYZCarvedPiece.elems ↔ x ∈ X) ∧
      (pieces.flatMap MYZCarvedPiece.elems).length = X.length ∧
      (∀ p ∈ pieces,
        0 < p.elems.length ∧ p.elems.Nodup ∧ p.I.Nodup ∧ (∀ v ∈ p.I, v ∈ J) ∧
        (∀ x ∈ p.elems, x ∈ X) ∧ (∀ x ∈ p.elems, ∀ v ∈ p.I, x v = p.β v) ∧
        MYZDense p.elems (J.filter fun v => decide (v ∉ p.I)) ∧
        0 < p.remLen ∧ p.remLen ≤ X.length ∧
        (p.elems.length * n ^ p.I.length) ^ 10 ≥ p.remLen ^ 10 * 2 ^ p.I.length) ∧
      (∀ i (hi : i < pieces.length),
        (pieces[i]'hi).remLen = ((pieces.drop i).flatMap MYZCarvedPiece.elems).length)
  -- Explicit `57`-point `[8]^2` counterexample refuting `buggyAlg2` vs. `myzDensityPartition`.
  e4_buggy_alg2_57pt :
    let J0 : List (Fin 2) := [⟨0, by decide⟩, ⟨1, by decide⟩]
    (∃ p ∈ buggyAlg2 57 witnessX57 J0,
      ¬ MYZDense p.elems (J0.filter fun v => decide (v ∉ p.I))) ∧
    (∀ p ∈ myzDensityPartition witnessX57 J0,
      MYZDense p.elems (J0.filter fun v => decide (v ∉ p.I)))
  -- Explicit `m = 6` refutation of printed `Eq. (4)` (`≤ 1`) (`[MYZ25-E1]`).
  e1_eq4_m6 :
    1 < 1 / Real.log 2 ∧
    2 ^ 6 * Nat.factorial 6 < 6 ^ 6 ∧
    (1 : ℝ) < (1 / 6 : ℝ) * ∑ j ∈ Finset.range 6, Real.logb 2 ((6 : ℝ) / (6 - j : ℕ))
  -- Repaired `Eq. (4)` telescoping suffix entropy bound (`≤ 3 / 2` via `e² < 8`).
  e1_suffix_entropy_le :
    ∀ ws : List Nat, 0 < ws.sum →
      suffixEntropyLn ws ws.sum ≤ 1 ∧ suffixEntropyLog2 ws ws.sum ≤ 3 / 2
  -- Tightened rational constants (`(27/25)^10 > 2`, `81/125 < 2/3`, `19/5670 > 1/300`).
  e1_constants :
    (2 : ℝ) < ((27 : ℝ) / 25) ^ 10 ∧
    (1 : ℝ) / 300 < 19 / 5670 ∧
    (81 : ℝ) / 125 < 2 / 3 ∧
    (2 / 3 - (27 : ℝ) / 50) / ((27 / 25) * 35) = 19 / 5670 ∧
    (2 / 3 - (81 : ℝ) / 125) / ((27 / 25) * 35) = 1 / 2025
  -- Exact `r`-round protocols have communication cost `r ≤ π.ccCost`.
  e2_exact_rounds_cc_ge :
    ∀ {X Y α : Type} (turn : Turn) (r : Nat) (π : DetCommProtocol X Y α),
      HasExactRounds turn r π → r ≤ π.ccCost
  -- `PC_{20}` at `n = 3`: `1`-round `5`-bit / `2`-round `6`-bit refutation of `< k - 1` (`CATCH-2`).
  p2_catch2_pc20_n3 :
    (∃ P : AsymDetProto (XDom 3 3) (XDom 3 3) Bool 5 0 1 .alice,
      5 < 20 - 1 ∧
      ∀ fA fB, P.eval fA fB = pcFn (by decide : 0 < 3) 20 fA fB) ∧
    (∃ π : DetCommProtocol (XDom 3 3) (XDom 3 3) Bool,
      roundsUsed .alice π ≤ 20 - 1 ∧ π.ccCost = 6 ∧ π.ccCost < 20 - 1 ∧
      ∀ fA fB, π.eval fA fB = pcFn (by decide : 0 < 3) 20 fA fB)
  -- `Lemma 11`: complete `(♦, ♣, ♥, ♠)` invariants across `runDS` (`[MYZ25-E2]`, `CATCH-1`).
  lemma11_ds_inv :
    ∀ {n k : Nat} (hn : 2 ≤ n) (hk : 2 ≤ k)
      (π : DetCommProtocol (XDom n n) (XDom n n) Bool),
      HasExactRounds .alice (k - 1) π →
      ∀ lo ∈ (runDS (by omega) π).leaves, DSLeafInv hn k π lo.1 lo.2
  -- `Claim 13`: leaf accuracy ceiling `81/125 < 2/3` (`27/50` when even or `n = 2`) (`CATCH-3`).
  claim13_leaf_accuracy :
    ∀ {n k : Nat} (hn : n = 2 ∨ 4 ≤ n) (_hk : 2 ≤ k)
      (π : DetCommProtocol (XDom n n) (XDom n n) Bool) {L : DSState n} {out : Bool},
      DSLeafInv (by rcases hn with rfl | h <;> omega) k π L out →
      L.bad = false →
      (rectCount (fun x y => decide (π.eval x y == pcFn (by omega) k x y)) L.X L.Y : ℝ) ≤
          (81 / 125 : ℝ) * ((L.X.length * L.Y.length : Nat) : ℝ) ∧
        ((n % 2 = 0 ∨ n = 2) →
          (rectCount (fun x y => decide (π.eval x y == pcFn (by omega) k x y)) L.X L.Y : ℝ) ≤
            (27 / 50 : ℝ) * ((L.X.length * L.Y.length : Nat) : ℝ))
  -- Explicit `26`-element `MYZDense` counterexample refuting `Claim 13` (`≤ 2/3`) at `n = 3`.
  p2_catch3_n3_refutation :
    ((2 : ℝ) / 3 < (((3 + 1) / 2 : Nat) : ℝ) / (3 : ℝ) * (27 / 25 : ℝ)) ∧
    witnessN3_26.Nodup ∧ witnessN3_26.length = 26 ∧
    MYZDense witnessN3_26 (List.finRange 3) ∧
    2 * witnessN3_26.length <
      3 * (witnessN3_26.filter fun x => decide ((x ⟨0, by decide⟩).val % 2 = 0)).length ∧
    2 * (witnessN3_26.length * (allXDom 3 3).length) <
      3 * rectCount (fun x y => decide (false == pcFn (by decide : 0 < 3) 1 x y))
        witnessN3_26 (allXDom 3 3)
  -- `Claim 14`: total bad-leaf weight across `(k - 1)` rounds.
  claim14_bad_prob :
    ∀ {n k : Nat} (hn : 2 ≤ n) (hk : 2 ≤ k)
      (π : DetCommProtocol (XDom n n) (XDom n n) Bool),
      HasExactRounds .alice (k - 1) π →
      (dsBadLeafWeight (@dsInitState n (by omega)) π : ℝ) ≤
        (27 / 25 : ℝ) / (n : ℝ) * ((k - 1 : Nat) : ℝ) *
          (dsLeafFixedWeightSum (@dsInitState n (by omega)) π : ℝ)
  -- `Lemma 12`: global uniform accuracy bound vs. average fixed coordinates.
  lemma12_accuracy :
    ∀ {n k : Nat} (hn : 2 ≤ n) (hk : 2 ≤ k)
      (π : DetCommProtocol (XDom n n) (XDom n n) Bool),
      HasExactRounds .alice (k - 1) π →
      (rectCount (fun x y => decide (π.eval x y == pcFn (by omega) k x y))
          (allXDom n n) (allXDom n n) : ℝ) ≤
        (((n + 1) / 2 : Nat) : ℝ) / (n : ℝ) * (27 / 25 : ℝ) * ((n ^ (2 * n) : Nat) : ℝ) +
          (27 / 25 : ℝ) / (n : ℝ) * ((k - 1 : Nat) : ℝ) *
            (dsLeafFixedWeightSum (@dsInitState n (by omega)) π : ℝ)
  -- `Lemma 15`: average fixed-coordinate bound `≤ 35 · CC(Π)`.
  lemma15_avg_fixed :
    ∀ {n : Nat} (hn : 2 ≤ n) (π : DetCommProtocol (XDom n n) (XDom n n) Bool),
      (dsLeafFixedWeightSum (@dsInitState n (by omega)) π : ℝ) ≤
        35 * (π.ccCost : ℝ) * ((n ^ (2 * n) : Nat) : ℝ)
  -- `Theorem 2` (exact `(k - 1)` rounds): uniform `1 / 3`-error distributional lower bound.
  thm2_uniform_exact :
    ∀ {n k : Nat} (hn : n = 2 ∨ 4 ≤ n) (_hk : 2 ≤ k)
      (π : DetCommProtocol (XDom n n) (XDom n n) Bool),
      HasExactRounds .alice (k - 1) π →
      2 * n ^ (2 * n) ≤
        3 * rectCount (fun x y => decide (π.eval x y == pcFn (by rcases hn with rfl | h4 <;> omega) k x y))
          (allXDom n n) (allXDom n n) →
      (n : ℝ) / (2025 * ((k - 1 : Nat) : ℝ)) ≤ (π.ccCost : ℝ) ∧
      (k - 1 ≤ π.ccCost) ∧
      (n : ℝ) / (4050 * ((k - 1 : Nat) : ℝ)) + ((k - 1 : Nat) : ℝ) / 2 ≤ (π.ccCost : ℝ) ∧
      ((n % 2 = 0 ∨ n = 2) →
        (19 / 5670 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) ≤ (π.ccCost : ℝ) ∧
        (19 / 11340 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) + ((k - 1 : Nat) : ℝ) / 2 ≤ (π.ccCost : ℝ))
  -- `Theorem 2` (`≤ k - 1` rounds via `padToExactRounds`).
  thm2_uniform_at_most :
    ∀ {n k : Nat} (hn : n = 2 ∨ 4 ≤ n) (_hk : 2 ≤ k)
      (π : DetCommProtocol (XDom n n) (XDom n n) Bool),
      roundsUsed .alice π ≤ k - 1 →
      2 * n ^ (2 * n) ≤
        3 * rectCount (fun x y => decide (π.eval x y == pcFn (by rcases hn with rfl | h4 <;> omega) k x y))
          (allXDom n n) (allXDom n n) →
      (n : ℝ) / (2025 * ((k - 1 : Nat) : ℝ)) ≤ (π.ccCost : ℝ) + ((k - 1 : Nat) : ℝ) ∧
      (n : ℝ) / (4050 * ((k - 1 : Nat) : ℝ)) ≤ max (π.ccCost : ℝ) ((k - 1 : Nat) : ℝ) ∧
      ((n % 2 = 0 ∨ n = 2) →
        (19 / 5670 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) ≤ (π.ccCost : ℝ) + ((k - 1 : Nat) : ℝ))
  -- `Corollary 3`: public-coin randomized `PC_k` lower bound via `PubRandProtocol`.
  cor3_randomized_lb :
    ∀ {n k : Nat} (hn : n = 2 ∨ 4 ≤ n) (_hk : 2 ≤ k)
      (π : PubRandProtocol (XDom n n) (XDom n n) Bool),
      (∀ x y : XDom n n,
        3 * countFin (fun r => (π.prot r).eval x y != pcFn (by rcases hn with rfl | h4 <;> omega) k x y) ≤
          π.R) →
      ((∀ r, HasExactRounds .alice (k - 1) (π.prot r)) →
        (n : ℝ) / (2025 * ((k - 1 : Nat) : ℝ)) ≤ (π.cost : ℝ) ∧ (k - 1 ≤ π.cost) ∧
        (n : ℝ) / (4050 * ((k - 1 : Nat) : ℝ)) + ((k - 1 : Nat) : ℝ) / 2 ≤ (π.cost : ℝ) ∧
        ((n % 2 = 0 ∨ n = 2) → (19 / 5670 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) ≤ (π.cost : ℝ))) ∧
      ((∀ r, roundsUsed .alice (π.prot r) ≤ k - 1) →
        (n : ℝ) / (2025 * ((k - 1 : Nat) : ℝ)) ≤ (π.cost : ℝ) + ((k - 1 : Nat) : ℝ) ∧
        ((n % 2 = 0 ∨ n = 2) →
          (19 / 5670 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) ≤ (π.cost : ℝ) + ((k - 1 : Nat) : ℝ)))
  -- `Corollary 3`: general finite-mixture Yao minimax randomized lower bound.
  cor3_weighted_lb :
    ∀ {n k R C : Nat} (hn : n = 2 ∨ 4 ≤ n) (_hk : 2 ≤ k)
      (w : Fin R → ℝ), (∀ r, 0 ≤ w r) → (∑ r : Fin R, w r = 1) →
      ∀ (prot : Fin R → DetCommProtocol (XDom n n) (XDom n n) Bool),
        (∀ r, (prot r).ccCost ≤ C) →
        (∀ r, HasExactRounds .alice (k - 1) (prot r)) →
        (∀ x y : XDom n n,
          (2 : ℝ) / 3 ≤ ∑ r : Fin R, if (prot r).eval x y =
            pcFn (by rcases hn with rfl | h4 <;> omega) k x y then w r else 0) →
        (n : ℝ) / (2025 * ((k - 1 : Nat) : ℝ)) ≤ (C : ℝ) ∧ (k - 1 ≤ C) ∧
        (n : ℝ) / (4050 * ((k - 1 : Nat) : ℝ)) + ((k - 1 : Nat) : ℝ) / 2 ≤ (C : ℝ) ∧
        ((n % 2 = 0 ∨ n = 2) → (19 / 5670 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) ≤ (C : ℝ))

/-- **Constructive Instantiation (`myz25_gadgetless_lifting_atlas`):**
packages every theorem of Pillars 1–3, `[MYZ25-E1..E4]`, and `[P2-MYZ25-CATCH-1..3]` into
`MYZ25GadgetlessLiftingAtlasPackage`. -/
theorem myz25_gadgetless_lifting_atlas : MYZ25GadgetlessLiftingAtlasPackage where
  e3_odd_n_guard := fun hn => odd_n_parity_density_impossible hn
  e3_n1_failure := myz25_e3_n1_failure_witness
  e3_parity_impossible := by
    intro _ _ hn _ _ hAne hD _ hv b hpar
    exact myzDense_parity_impossible hn hAne hD hv b hpar
  lemma8_partition := fun X J hXnd hJnd =>
    myz25_lemma8_density_restoring_partition X J hXnd hJnd
  e4_buggy_alg2_57pt := myz25_e4_buggy_alg2_57pt_counterexample
  e1_eq4_m6 := myz25_e1_eq4_m6_counterexample
  e1_suffix_entropy_le := fun ws hws => myz25_e1_suffix_entropy_sum_le ws hws
  e1_constants := myz25_e1_constants
  e2_exact_rounds_cc_ge := fun turn r π hπ => hasExactRounds_ccCost_ge turn r π hπ
  p2_catch2_pc20_n3 := pc20_n3_oneRound_fiveBit_counterexample
  lemma11_ds_inv := fun hn hk π hπ => myz25_lemma11_loop_invariant hn hk π hπ
  claim13_leaf_accuracy := by
    intro _ _ hn hk π _ _ hinv hbad
    exact myz25_claim13_leaf_accuracy hn hk π hinv hbad
  p2_catch3_n3_refutation := myz25_p2_catch3_n3_claim13_refutation
  claim14_bad_prob := fun hn hk π hπ => myz25_claim14_bad_prob hn hk π hπ
  lemma12_accuracy := fun hn hk π hπ => myz25_lemma12_accuracy_vs_fixed hn hk π hπ
  lemma15_avg_fixed := fun hn π => myz25_lemma15_avg_fixed_le hn π
  thm2_uniform_exact := fun hn hk π hπ hacc =>
    myz25_thm2_uniform_distributional_lb_exact hn hk π hπ hacc
  thm2_uniform_at_most := fun hn hk π hrnd hacc =>
    myz25_thm2_uniform_distributional_lb_at_most hn hk π hrnd hacc
  cor3_randomized_lb := fun hn hk π herr => myz25_cor3_randomized_pc_lb hn hk π herr
  cor3_weighted_lb := fun hn hk w hwn hws prot hc hr hco =>
    myz25_cor3_randomized_pc_lb_weighted hn hk w hwn hws prot hc hr hco

/-! ## Section 2: GPW Block Min-Entropy & Communication Lifting Atlas Bridge -/

/-- Package uniting GPW block min-entropy density (`MDense` / `BlockMinEntropyDense`), universal
projection over `Ind_{M^5}^n`, trivial query-lifting upper bounds, `CommunicationLiftingGrandAtlas`,
and `MYZ '25` gadgetless pointer chasing on `[n]^n × [n]^n`. -/
structure MYZ25GPWDensityBridgePackage : Prop where
  -- `MYZDense` (`n ≥ 2`) implies GPW `BlockMinEntropyDense 9 10`.
  myz_implies_gpw_blockMinEntropy :
    ∀ {N n : Nat}, 2 ≤ n → ∀ {A : List (XDom N n)} {J : List (Fin N)},
      MYZDense A J → PNP.GPWBlockMinEntropyDensityRestore.BlockMinEntropyDense 9 10 A J
  -- `MYZDense` (`n = M^5`, `2 ≤ M`) implies `MDense`.
  myz_implies_mDense :
    ∀ {N M : Nat}, 2 ≤ M → ∀ {A : List (XDom N (M ^ 5))} {J : List (Fin N)},
      MYZDense A J → PNP.TreeCPDensityCore.MDense A J M
  -- Exact equivalence `MDense A J M ↔ BlockMinEntropyDense 4 5 A J`.
  mDense_equiv_blockMinEntropy :
    ∀ {N M : Nat} (A : List (XDom N (M ^ 5))) (J : List (Fin N)),
      PNP.TreeCPDensityCore.MDense A J M ↔
        PNP.GPWBlockMinEntropyDensityRestore.BlockMinEntropyDense 4 5 A J
  -- Universal fiber projection across all query branches `ρ' : Fin N → Bool`.
  gpw_universal_projection :
    ∀ {N M t : Nat} (I J : List (Fin N)) (α : XDom N (M ^ 5)) (ρ : Fin N → Bool)
      (A : List (XDom N (M ^ 5))) (B1 : List (YDom N (M ^ 5)))
      (pieces : List (PNP.TreeCPDensityCore.CarvedPiece N (M ^ 5))),
      1 ≤ N → 256 * N ≤ M → t ≤ N * Nat.log 2 M →
      I.Nodup → (∀ v ∈ J, v ∉ I) →
      PNP.TreeCPDensityCore.MDense A J M → A ≠ [] →
      B1.Nodup → (∀ y ∈ B1, y ∈ PNP.TreeCPDensityCore.yFiber I α ρ) →
      (PNP.TreeCPDensityCore.yFiber I α ρ).length ≤ B1.length * 2 ^ (2 * t + 1) →
      (∀ p ∈ pieces, p.K ≠ [] ∧ p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
        (∀ x ∈ p.elems, x ∈ A) ∧ (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v)) →
      (pieces.flatMap PNP.TreeCPDensityCore.CarvedPiece.elems).Nodup →
      A.length ≤ 8 * (pieces.flatMap PNP.TreeCPDensityCore.CarvedPiece.elems).length →
      ∃ p : PNP.TreeCPDensityCore.CarvedPiece N (M ^ 5),
        PNP.GPWBlockMinEntropyDensityRestore.findThickPiece? B1 pieces = some p ∧
        p ∈ pieces ∧
        ∀ ρ' : Fin N → Bool,
          B1.length ≤ 2 * 2 ^ p.K.length *
            (B1.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length
  -- Trivial query-to-communication upper bound `DT(f) · (log₂ m + 2)` and `log₂ χ ≤ CC`.
  gpw_upper_and_partition :
    (∀ {n m d : Nat} {α : Type}, 0 < m →
      ∀ {f : PNP.FiniteSearch.Assignment n → α},
        PNP.DeterministicQueryLiftingCore.HasDTDepth f d →
        HasCCCost (liftedFn f m) (d * (Nat.log 2 m + 2))) ∧
    (∀ {X Y α : Type} {F : X → Y → α} (π : DetCommProtocol X Y α),
      π.ComputesFn F → ∃ P : MonoRectPartition F, Nat.log 2 P.size ≤ π.ccCost)
  -- Complete repository `CommunicationLiftingGrandAtlasPackage`.
  lifting_grand_atlas : PNP.CommunicationLiftingGrandAtlas.CommunicationLiftingGrandAtlasPackage
  -- Gadgetless `MYZ '25` `Theorem 2` uniform lower bound directly on `[n]^n × [n]^n`.
  myz25_gadgetless_lb :
    ∀ {n k : Nat} (hn : n = 2 ∨ 4 ≤ n) (_hk : 2 ≤ k)
      (π : DetCommProtocol (XDom n n) (XDom n n) Bool),
      HasExactRounds .alice (k - 1) π →
      2 * n ^ (2 * n) ≤
        3 * rectCount (fun x y => decide (π.eval x y == pcFn (by rcases hn with rfl | h4 <;> omega) k x y))
          (allXDom n n) (allXDom n n) →
      (n : ℝ) / (4050 * ((k - 1 : Nat) : ℝ)) + ((k - 1 : Nat) : ℝ) / 2 ≤ (π.ccCost : ℝ)

/-- **GPW Density & Lifting Atlas Bridge (`myz25_vs_gpw_density_bridge`):**
unifies `MYZDense` density restoration with GPW block min-entropy, universal fiber projection,
`CommunicationLiftingGrandAtlas`, and gadgetless `PC_k` lower bounds. -/
theorem myz25_vs_gpw_density_bridge : MYZ25GPWDensityBridgePackage where
  myz_implies_gpw_blockMinEntropy := by
    intro _ _ hn _ _ hD
    exact myzDense_to_blockMinEntropyDense hn hD
  myz_implies_mDense := by
    intro _ _ hM _ _ hD
    exact myzDense_to_mDense hM hD
  mDense_equiv_blockMinEntropy := fun A J =>
    PNP.GPWBlockMinEntropyDensityRestore.mDense_iff_blockMinEntropyDense A J
  gpw_universal_projection := fun I J α ρ A B1 pieces hN hM ht hInd hJd hAd hAne hBnd hBs hBb
      hpall hfl hfb =>
    PNP.GPWBlockMinEntropyDensityRestore.gpw_dense_pieces_universal_projection
      I J α ρ A B1 pieces hN hM ht hInd hJd hAd hAne hBnd hBs hBb hpall hfl hfb
  gpw_upper_and_partition :=
    ⟨by intro _ _ _ _ hm _ hdt; exact gpw_trivial_cc_upper_bound_fn hm hdt,
     fun π hF => log2_rectPartition_le_ccCost π hF⟩
  lifting_grand_atlas := PNP.CommunicationLiftingGrandAtlas.communication_lifting_grand_atlas
  myz25_gadgetless_lb := fun hn hk π hπ hacc =>
    (myz25_thm2_uniform_distributional_lb_exact hn hk π hπ hacc).2.2.1

/-! ## Section 3: Multi-Pass Graph Streaming Pointer-Chasing Bridge -/

/-- Package contrasting multi-pass streaming upper bounds (`pcStreamAlgo_correct`) and `1`-pass
`Ω(n)` reachability (`onePass_reachability_omega_n_lb`) with exact `(k - 1)`-round gadgetless
`PC_k` randomized lower bounds (`myz25_cor3_randomized_pc_lb`) and parameterized `AKSY '20`,
`Assadi '22`, and `AS '23` streaming tradeoffs. -/
structure MYZ25MultiPassHPCBridgePackage (c d α β c₀ : ℝ) : Prop where
  -- `O(log((r + 1) · n))`-bit `r`-pass pointer-chasing & layered `s-t` reachability upper bound.
  multipass_pc_upper :
    ∀ {r n : ℕ} (hn : 0 < n) (target : Fin n)
      (P : PNP.HiddenPointerChasingMultipassLBCore.PCInstance r n),
      ((PNP.HiddenPointerChasingMultipassLBCore.pcStreamAlgo r n hn target).evalPasses r
          (PNP.HiddenPointerChasingMultipassLBCore.pcEdgeStream P) = true ↔
        PNP.HiddenPointerChasingMultipassLBCore.pcChase P r ⟨0, hn⟩ = target) ∧
      ((PNP.HiddenPointerChasingMultipassLBCore.pcEdgeStream P).toFinset =
        (PNP.HiddenPointerChasingMultipassLBCore.pcGraph P).edges)
  -- Unconditional `1`-pass `2 · n ≤ 9 · S` lower bound for `2`-hop `s-t` reachability.
  one_pass_reachability_lb :
    ∀ {n S : ℕ} (hn : 0 < n)
      (A : PNP.HiddenPointerChasingMultipassLBCore.RandMultiPassStreamAlgo
        (Sym2 (PNP.HiddenPointerChasingMultipassLBCore.PCVert 2 (2 * n))) Bool S),
      (∀ (x : Fin n → Bool) (i : Fin n),
        1 - (1 / 6 : ℝ) ≤ A.successProb 1
          (PNP.HiddenPointerChasingMultipassLBCore.indexReachAliceStream x ++
            PNP.HiddenPointerChasingMultipassLBCore.indexReachBobStream hn i) (x i)) →
      2 * n ≤ 9 * S
  -- Gadgetless `MYZ '25` `Corollary 3` public-coin randomized `Ω(n / k + k)` lower bound.
  myz25_pc_randomized_lb :
    ∀ {n k : Nat} (hn : n = 2 ∨ 4 ≤ n) (_hk : 2 ≤ k)
      (π : PubRandProtocol (XDom n n) (XDom n n) Bool),
      (∀ x y : XDom n n,
        3 * countFin (fun r => (π.prot r).eval x y != pcFn (by rcases hn with rfl | h4 <;> omega) k x y) ≤
          π.R) →
      ((∀ r, HasExactRounds .alice (k - 1) (π.prot r)) →
        (n : ℝ) / (4050 * ((k - 1 : Nat) : ℝ)) + ((k - 1 : Nat) : ℝ) / 2 ≤ (π.cost : ℝ) ∧
        ((n % 2 = 0 ∨ n = 2) → (19 / 5670 : ℝ) * (n : ℝ) / ((k - 1 : Nat) : ℝ) ≤ (π.cost : ℝ))) ∧
      ((∀ r, roundsUsed .alice (π.prot r) ≤ k - 1) →
        (n : ℝ) / (2025 * ((k - 1 : Nat) : ℝ)) ≤ (π.cost : ℝ) + ((k - 1 : Nat) : ℝ))
  -- Parameterized `AKSY '20`, `Assadi '22`, `AS '23`, and `passDoublingExp` collapse synthesis.
  multipass_hpc_tradeoff :
    (∀ p : ℕ, 1 ≤ p →
      2 * PNP.HiddenPointerChasingMultipassLBCore.passDoublingExp (p + 1) <
        PNP.HiddenPointerChasingMultipassLBCore.passDoublingExp p) ∧
    (∀ n p : ℕ, 2 ≤ n → Nat.clog 2 (Nat.clog 2 n + 1) ≤ p →
      (n : ℝ) ^ PNP.HiddenPointerChasingMultipassLBCore.passDoublingExp p ≤ 2) ∧
    (0 < c ∧ 0 < d) ∧
    (∃ n₀ : ℕ, ∀ (n S : ℕ), n₀ ≤ n →
      ∀ (A : PNP.HiddenPointerChasingMultipassLBCore.RandMultiPassStreamAlgo
        (Sym2 (Fin (2 * n))) ℕ S),
      (∀ (G : PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.UndirGraph (Fin (2 * n)))
        (es : List (Sym2 (Fin (2 * n)))),
        es.toFinset = G.edges →
        (∑ r, if ((1 - α) * (PNP.RuzsaSzemerediEdgeArrivalMatchingCore.maxMatchingSize G : ℝ) ≤
            ((A.algo r).evalPasses 2 es : ℝ) ∧
            ((A.algo r).evalPasses 2 es : ℝ) ≤
              PNP.RuzsaSzemerediEdgeArrivalMatchingCore.maxMatchingSize G)
          then A.μ r else 0) ≥ 2 / 3) →
      (n : ℝ) ^ (1 + α) ≤ (S : ℝ)) ∧
    (0 < c₀ ∧ ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ∀ (C k : ℕ), ∃ n₀ : ℕ, ∀ (n p S : ℕ), n₀ ≤ n → 1 ≤ p →
        (S : ℝ) ≤ (C : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ k →
        ∀ (A : PNP.HiddenPointerChasingMultipassLBCore.RandMultiPassStreamAlgo
          (Sym2 (Fin (2 * n))) ℕ S),
        (∀ (G : PNP.BooleanHiddenHypermatchingAndMaxCutLBCore.UndirGraph (Fin (2 * n)))
          (es : List (Sym2 (Fin (2 * n)))),
          es.toFinset = G.edges →
          (∑ r, if ((1 - ε) * (PNP.RuzsaSzemerediEdgeArrivalMatchingCore.maxMatchingSize G : ℝ) ≤
              ((A.algo r).evalPasses p es : ℝ) ∧
              ((A.algo r).evalPasses p es : ℝ) ≤
                PNP.RuzsaSzemerediEdgeArrivalMatchingCore.maxMatchingSize G)
            then A.μ r else 0) ≥ 2 / 3) →
        c₀ * (Real.log (1 / ε) / Real.log (1 / β)) ≤ (p : ℝ))

/-- **Multi-Pass Streaming Pointer-Chasing Bridge (`myz25_vs_multipass_hpc_bridge`):**
unifies streaming upper/lower pointer-chasing bounds, gadgetless `PC_k` lower bounds, and
parameterized multi-pass `AKSY '20` / `Assadi '22` / `AS '23` space-pass tradeoffs without adding
any axioms. -/
theorem myz25_vs_multipass_hpc_bridge {c d α β c₀ : ℝ}
    (hAKSY : PNP.HiddenPointerChasingMultipassLBCore.AKSY20MultiPassCycleCountingHypothesis c d)
    (hA22 : PNP.HiddenPointerChasingMultipassLBCore.Assadi22TwoPassMatchingLBHypothesis α)
    (hα : 0 < α)
    (hAS23 : PNP.HiddenPointerChasingMultipassLBCore.AssadiSundaresan23HiddenPermLBHypothesis β c₀)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    MYZ25MultiPassHPCBridgePackage c d α β c₀ :=
  let hs := PNP.HiddenPointerChasingMultipassLBCore.multipass_hpc_hidden_perm_tradeoff_synthesis
    hAKSY hA22 hα hAS23 hβ0 hβ1
  { multipass_pc_upper := fun hn target P =>
      PNP.HiddenPointerChasingMultipassLBCore.pcStreamAlgo_correct hn target P
    one_pass_reachability_lb := fun hn A hA =>
      PNP.HiddenPointerChasingMultipassLBCore.onePass_reachability_omega_n_lb hn A hA
    myz25_pc_randomized_lb := fun hn hk π herr =>
      let hc := myz25_cor3_randomized_pc_lb hn hk π herr
      ⟨fun hex => ⟨(hc.1 hex).2.2.1, (hc.1 hex).2.2.2⟩, fun hrnd => (hc.2 hrnd).1⟩
    multipass_hpc_tradeoff := hs.2.2 }

/-! ## Section 4: Peano-Free Barrier Fence & Sole Peano-Consistent Grand Capstone -/

/-- Package assembling the Peano-free unconditional constructive core (`[propext, Quot.sound]`)
and classical/bounded-arithmetic barriers (Algebrization, Razborov–Rudich Natural Proofs, and
`V⁰`/`VTC⁰`/`VNC¹` witnessing barriers) without assuming `Entailment.Consistent Peano`. -/
structure MYZ25BarrierFencePeanoFreePackage : Prop where
  -- Constructive `[propext, Quot.sound]` lower-bound core (active-var SAT, Shannon, Kannan).
  constructive_choice_free_core :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
      ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
        (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) ∧
    (∀ c k N₀ : Nat,
      let n := PNP.KannanTheorem.constructiveKannanIoWitness c k N₀
      N₀ ≤ n ∧ n ≤ PNP.KannanTheorem.kannanWindowTop c k N₀ ∧
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.singleKannanLang c k) n (c * (n + 1) ^ k))
  -- Aaronson–Wigderson bidirectional algebrization barrier.
  algebrization_barrier :
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
      PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.SelfReduciblePSPACE.bstarQBF)
        (PNP.SelfReduciblePSPACE.qbfOracleSatBool PNP.SelfReduciblePSPACE.bstarQBF)) ∧
    ((PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬PNP.OracleComplexityClasses.InPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle)) ∧
     (PNP.OracleComplexityClasses.InNPA
        (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
        (PNP.CircuitClosureOracle.satBool
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)) ∧
      ¬PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)))) ∧
    (∀ {p n d : Nat}, 1 ≤ p →
      ∀ (T : PNP.AlgebrizationBarrier.AlgQueryTree (n + 1) p), T.depth ≤ d →
      (∀ X Y, T.eval (PNP.AlgebrizationBarrier.mleExt p
        (PNP.AlgebrizationBarrier.pairOracle X Y)) =
        PNP.AlgebrizationBarrier.disjPred X Y) → 2 ^ (2 ^ n) ≤ p ^ (2 * d)) ∧
    (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PNP.AlgebrizationBarrier.PolyTower p n),
      ((∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
        PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.andBool b)) ∨
       (∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
        PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.orBool b))) →
      n ≤ P.totalDeg)
  -- Razborov–Rudich natural proofs barrier (`Classical.choice`-free) & `firstHardTable` evasion.
  natural_proofs_barrier :
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1) ∧
      (∀ invDenom : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
        ¬PNP.NaturalProofsBarrier.LargeDensity (PNP.NaturalProofsBarrier.isFirstHardProp S) invDenom))
  -- Bounded-arithmetic `V⁰ ⊊ VTC⁰ ⊆ VNC¹` witnessing & unprovability barriers.
  bounded_arithmetic_contrast :
    ((∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.V0CalcProof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (PNP.SecondOrderBoundedArith.VNC1Proof L Γ Δ) →
        Nonempty (PNP.SecondOrderBoundedArith.V1Proof L Γ Δ)) ∧
     Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
       [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
     Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
       [.s0 (.neg PNP.SecondOrderBoundedArith.phpSigmaB0Form)]) ∧
     IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
       [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm) fBit,
      (∀ n : Nat,
        let N := n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
        n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0)
          (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) ∧
    (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm) fBit,
      PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)] →
      ∀ (L : List Bool → Bool) (P_A P_k : Nat), 1 ≤ P_A →
        ∀ (B : Nat → PNP.SecondOrderBoundedArith.BoolCircuitDAG),
          (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
          (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
          (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
          (∀ n, n + (B n).gates.length ≤
            lenTerm.evalLen (fun _ => 0)
              (PNP.ParisWilkieAC0FregeIndependence.singleLen
                (n + (B n).gates.length + 2 +
                  PNP.SecondOrderBoundedArith.circuitEncLen n (B n).gates.length))) →
          PNP.ThresholdAndNaturalProofsFrontier.InTC0 L) ∧
    (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm) fBit,
      PNP.SecondOrderBoundedArith.VNC1Proof [] []
        [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)] →
      ∀ (L : List Bool → Bool) (P_A P_k : Nat), 1 ≤ P_A →
        ∀ (B : Nat → PNP.SecondOrderBoundedArith.BoolCircuitDAG),
          (∀ n, (B n).WellFormed) → (∀ n, (B n).varCount = n) →
          (∀ n, (B n).gates.length ≤ P_A * (n + 2) ^ P_k) →
          (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (B n).eval x = L x) →
          (∀ n, n + (B n).gates.length ≤
            lenTerm.evalLen (fun _ => 0)
              (PNP.ParisWilkieAC0FregeIndependence.singleLen
                (n + (B n).gates.length + 2 +
                  PNP.SecondOrderBoundedArith.circuitEncLen n (B n).gates.length))) →
          PNP.SecondOrderBoundedArith.InNC1 L)

/-- **Peano-Free Barrier Fence (`myz25_four_barrier_fence_peano_free`):**
combines the `[propext, Quot.sound]` constructive lower-bound core, bidirectional algebrization,
`Classical.choice`-free Razborov–Rudich natural proofs, and `V⁰`/`VTC⁰`/`VNC¹` witnessing
barriers without any arithmetic consistency hypothesis. -/
theorem myz25_four_barrier_fence_peano_free : MYZ25BarrierFencePeanoFreePackage where
  constructive_choice_free_core :=
    let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
    ⟨hc.1, hc.2.1, fun c k => (hc.2.2.1 c k).2, fun c k => (hc.2.2.2 c k).2⟩
  algebrization_barrier := PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np
  natural_proofs_barrier :=
    ⟨PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
     PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large⟩
  bounded_arithmetic_contrast :=
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast

/-- **Grand Capstone (`myz25_gadgetless_lifting_grand_capstone`):**
sole theorem in the `MYZ '25` formalization carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the complete `MYZ '25`
gadgetless lifting atlas, GPW block min-entropy & `CommunicationLiftingGrandAtlas`, the Peano-free
barrier fence, and the full four-barrier & escape-route synthesis
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem myz25_gadgetless_lifting_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    MYZ25GadgetlessLiftingAtlasPackage ∧
    PNP.CommunicationLiftingGrandAtlas.CommunicationLiftingGrandAtlasPackage ∧
    MYZ25GPWDensityBridgePackage ∧
    MYZ25BarrierFencePeanoFreePackage ∧
    (((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : List Bool,
        PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : List Bool) (m T : Nat) (w : List Bool), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : List Bool) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) ∧
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n →
          PNP.NaturalProofsBarrier.uniformHits
            (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1))) ∧
    ((∀ (p : BinaryMachine.Program) (x : List Bool) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬(D ^ 2 * c * (c + ε) < 2) ∧ ¬(D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    ((∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
      (∀ {M : Nat} (f : PNP.FiniteSearch.Formula M) (n : Nat),
        PNP.WhiteBoxTableauDiagonal.evalOverVarsCount
          (PNP.WhiteBoxTableauDiagonal.activeVarsList f) < 2 ^ n ↔
          (PNP.WhiteBoxTableauDiagonal.usedVars f).card < n) ∧
      (∀ n S : Nat, S + 1 ≤ 2 ^ n →
        PNP.WindowCollapseAndMetaComplexity.TimeBoundedIncompressible S n
          (PNP.ConstructiveKarpLipton.firstHardTable n S)) ∧
      (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
        PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]))) :=
  ⟨myz25_gadgetless_lifting_atlas,
   PNP.CommunicationLiftingGrandAtlas.communication_lifting_grand_atlas,
   myz25_vs_gpw_density_bridge,
   myz25_four_barrier_fence_peano_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.MYZ25GadgetlessPointerChasingAtlas
