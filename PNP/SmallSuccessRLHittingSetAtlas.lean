/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HZ18ROBPProgressSetCore
import PNP.HZ18HitterComposedHSGTheorem
import PNP.HZ18SmallSuccessRLSpaceCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.NisanZuckermanRLVsSpacePRG
import PNP.AKS87ExpanderWalkHittingCore
import PNP.Hoza21SubSaksZhouAndPyneVadhan
import PNP.WeightedPRGSpaceDerandAtlas
import PNP.Borodin77SavitchMatrixSquareCore
import PNP.Borodin77SpaceDepthEquivTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Small-Success `RL` Hitting Sets, `RL → NL` Compression, & Space-Derandomization Atlas

This synthesis atlas imports **zero** Mathlib modules directly; it unites the complete
formalization of William M. Hoza and David Zuckerman (*Simple Optimal Hitting Sets for
Small-Success RL*, *FOCS* 2018, `doi:10.1109/focs.2018.00015`; *SIAM Journal on Computing*
49(4):811–820, 2020, `doi:10.1137/19m1268707`) across `PNP.HZ18ROBPProgressSetCore`,
`PNP.HZ18HitterComposedHSGTheorem`, and `PNP.HZ18SmallSuccessRLSpaceCore` with the repository's
live space-bounded derandomization, spectral expander, Savitch matrix-squaring, and complexity
barrier anchors:

1. **Progress Sets & Hitter-Composed Optimal `ε`-HSG Pillar (`Section 1`):**
   - Lemma 2.1 structural progress sets (`hz18_lemma2_1_progress_set`,
     `hz18_lemma2_1_unique_accept`), explicit `α = 0` witness (`alpha_zero_progress_branch_witness`),
     and `r ≤ 4` / widened-band tightness counterexamples.
   - Claim 2.2 hitter-composed `ε`-HSG (`hz18_claim2_2_hsg_correct`) and Theorem 2.3 generic
     `O(m + log(w r / ε))` seed bound (`hz18_generic_hsg_theorem`), paired with live endpoint
     adapters to Ajtai–Komlós–Szemerédi (`1987`, `doi:10.1145/28395.28410`,
     `aks87CubeWalkHitter_isHitter`), Bellare–Goldreich–Goldwasser (`1993`,
     `doi:10.1007/BF01275487`, `bggTwoStageHitter_isHitter`), Nisan (`1992`,
     `doi:10.1007/BF01305237`, `hz18_nisan_endpoint_hsg`), Nisan–Zuckerman (`1996`,
     `doi:10.1006/jcss.1996.0004`, `hz18_nz_optimal_polylog_hsg`), and Armoni (`1998`,
     `doi:10.1007/3-540-49543-6_5`, `hz18_thm2_3_armoni_interpolation`).
2. **Small-Success `RL` Compression, `DSPACE` Interpolation, & Space-Hierarchy Pillar (`Section 2`):**
   - Corollary 3.2 `RL → NL` `O(r / log^c n)` nondeterministic-bit compression with the explicit
     `r < ⌈log^{c+1} n⌉` zero-nondeterminism deterministic enumeration branch
     (`cor3_2_block_hsg_simulation`, `cor3_2_nd_bit_bound`, `inBitBudgetedNL_implies_inNL`).
   - Corollary 4.1 `RL_ε ⊆ DSPACE(log^{3/2} n + log n log log(1 / ε))` compiled constructively via
     Borodin (`1977`, `doi:10.1137/0206054`, `Borodin77SavitchMatrixSquareCore.emitBoolMatIterSq`)
     into `InDSPACE` (`cor4_1_small_success_rl_in_dspace`), with explicit `w ≥ 8` and
     `max 1 ⌈log₂(1 / ε)⌉` boundary guards, Saks–Zhou (`1999`, `doi:10.1006/jcss.1998.1616`) to
     Savitch (`1970`, `doi:10.1016/S0022-0000(70)80006-X`) interpolation, exponential improvement
     over Saks–Zhou at `ε = 2^{-2^{√log n}}`, and bridge to Hoza (`2021`,
     `doi:10.4230/LIPIcs.APPROX/RANDOM.2021.28`) / `WeightedPRGSpaceDerandAtlas`.
3. **Peano-Free Complexity-Barriers Synthesis (`Section 3`):**
   - Unites the unconditional small-success `RL` hitting-set and space-derandomization pillar with
     all four Peano-free complexity barriers: Baker–Gill–Solovay relativization & Aaronson–Wigderson
     algebrization (`AlgebrizationBarrier`), Razborov–Rudich natural proofs (`NaturalProofsBarrier`),
     Pich `V⁰`/`VTC⁰`/`VNC¹` bounded-arithmetic unprovability (`PichVTC0AndVNC1Unprovability`), and
     choice-free constructive separations (`unconditional_constructive_separations_choice_free`).
4. **Isolated `Peano`-Consistency Grand-Barrier Capstone (`Section 4`):**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to the single standalone
     capstone theorem `hz18_small_success_rl_peano_grand_barrier_capstone` connecting directly to
     `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.

## Prior Formalization Credits

Related Lean 4 formalizations include `https://github.com/cslib-community/cslib-frontier`
(`SaksZhou/*` for Saks–Zhou 1999 and `LogSpace/Randomized/{ChengHoza,HittingSet}.lean` for
Cheng–Hoza 2020) and `https://github.com/google-deepmind/formal-papers`
(`BranchingProgramMatrix.lean`). None formalize Hoza–Zuckerman (`2018`/`2020`) Lemma 2.1 progress
sets, hitter-composed `ε`-HSGs, `RL → NL` bit compression, or the `O(log^{3/2} n + log n log log(1/ε))`
small-success `RL` space simulation.
-/

set_option autoImplicit false

namespace PNP.SmallSuccessRLHittingSetAtlas

open PNP.NisanZuckermanExtractorCore
open PNP.NisanZuckermanBlockSourcePRG
open PNP.NisanZuckermanRLVsSpacePRG
open PNP.AKS87ExpanderWalkHittingCore
open PNP.Hoza21SubSaksZhouAndPyneVadhan
open PNP.WeightedPRGSpaceDerandAtlas
open PNP.Borodin77DepthSpaceCore
open PNP.Borodin77SavitchMatrixSquareCore
open PNP.Borodin77SpaceDepthEquivTheorem
open PNP.HZ18ROBPProgressSetCore
open PNP.HZ18HitterComposedHSGTheorem
open PNP.HZ18SmallSuccessRLSpaceCore
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability
open PNP.SecondOrderBoundedArith
open PNP.GrandBarrierSynthesis

/-! ## Section 1: Progress Sets, Hitter-Composed Optimal `ε`-HSGs, & Live Adapters -/

/-- **Hoza–Zuckerman (`2018`/`2020`) Progress-Set & Optimal `ε`-HSG Pillar
(`hz18_progress_sets_and_optimal_hsg_pillar`):**
packages:
1. Lemma 2.1 structural progress sets (`hz18_lemma2_1_progress_set`), explicit `α = 0` branch
   witness (`alpha_zero_progress_branch_witness`), and `r ≤ 4` / widened-band boundary theorems;
2. Generic black-box Theorem 2.3 (`hz18_generic_hsg_theorem`: `O(m + log(w r / ε))` seed length
   from any `(1 / r²)`-PRG and `(1 / r², 1 / (2 w r))`-hitter);
3. Unconditional zero-hypothesis `AKS87` cube-walk hitter adapter (`aks87CubeWalkHitter_isHitter`)
   and live `AKS87` `aks87_cube_walk_hitting` anchor;
4. Unconditional live Nisan–Zuckerman (`1996`) optimal `O(log w + log(1 / ε))` HSG at
   `r = (log w) ^ k` (`hz18_nz_optimal_polylog_hsg`), paired with live Nisan (`1992`)
   `O(log(w r) log r + log(1 / ε))` endpoint (`nisanPRG_as_invSq_prg`). -/
theorem hz18_progress_sets_and_optimal_hsg_pillar :
    -- (1) Lemma 2.1 structural progress sets & explicit `α = 0` / `r ≤ 4` / band-tightness guards
    ((∀ {W r : Nat} (M : ROBP W r), 4 < r → ∀ (i : Nat) (hi : i < r) (v : Fin W),
        ∃ (h : Nat) (_hh : 1 ≤ h) (hih : i + h ≤ r) (Λ : Finset (Fin W)),
          Λ.Nonempty ∧
          2 / (r : ℚ) ^ 2 ≤ reachSetProb M i (i + h) (by omega) hih v Λ ∧
          ((i + h = r ∧ Λ = acceptSet M) ∨
            ∀ u ∈ Λ, acceptProbFrom M i (Nat.le_of_lt hi) v * ((r : ℚ) / 4) ≤
              acceptProbFrom M (i + h) hih u)) ∧
     (acceptProbFrom allRejectWidth2Len5ROBP 0 (by omega) allRejectWidth2Len5ROBP.start = 0) ∧
     (∀ r : Nat, r ≤ 4 → (r : ℚ) / 4 ≤ 1)) ∧
    -- (2) Generic Theorem 2.3 black-box composition
    (∀ {Z : Type} [Fintype Z] [Nonempty Z]
        {W r ℓ d invEps C_d : Nat} (hW : 0 < W) (hr : 8 ≤ r) (hinv : 1 ≤ invEps)
        (_hd : d ≤ C_d * Nat.clog 2 r)
        {BaseGen : Z → (Fin r → Bool)}
        (_hBase : robpFools W r BaseGen (1 / (r : ℚ) ^ 2))
        {Hit : (Fin ℓ → Bool) → (Fin d → Bool) → Z}
        (_hHit : IsHitter Hit (1 / (r : ℚ) ^ 2) (1 / (2 * (W : ℚ) * (r : ℚ)))),
      hzSeedBits ℓ d r (hzStepBound r invEps) ≤
        ℓ + (4 * C_d + 5) * Nat.clog 2 invEps + (C_d + 1) * Nat.clog 2 r + 1 ∧
      IsHSG W r
        (hzBitGen (by omega) (hzStepBound_pos r invEps) BaseGen Hit)
        (1 / (invEps : ℚ))) ∧
    -- (3) Live `AKS87` cube-walk hitter adapter & spectral walk hitting anchor
    ((∀ (m s n : Nat) {θ δ : ℚ}, θ ≤ 1 →
        (1 - (θ : ℝ)) * ((1 - (θ : ℝ)) + (1 / (2 : ℝ) ^ s) * (θ : ℝ)) ^ n ≤ (δ : ℝ) →
        IsHitter
          (fun (p : Cube m × (Fin n → GF2 (labelBits m s) × GF2 (labelBits m s)))
               (i : Fin (n + 1)) =>
            (boolVecEquivCube m).symm (walkPath (cubeExpander m (labelBits m s)) n p.1 p.2 i))
          θ δ) ∧
     (∀ (m s n : Nat) (B : Finset (Cube m)),
        walkProb (cubeExpander m (labelBits m s)) n (fun _ => B) ≤
          density B * (density B + 1 / 2 ^ s * (1 - density B)) ^ n)) ∧
    -- (4) Live Nisan–Zuckerman (`1996`) optimal `O(log w + log(1 / ε))` HSG & Nisan (`1992`) endpoint
    ((∀ k C_H : Nat, 1 ≤ k →
        ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ (S invEps ℓ d : Nat) (hS : max S₀ 8 ≤ S), 1 ≤ invEps →
          ℓ ≤ C_H * (nzPRGSeedLen (2 * k) S + S + Nat.clog 2 (S ^ k)) →
          d ≤ C_H * Nat.clog 2 (S ^ k) →
          ∀ (Hit : (Fin ℓ → Bool) → (Fin d → Bool) → (Fin (nzPRGSeedLen (2 * k) S) → Bool)),
            IsHitter Hit (1 / ((S ^ k : Nat) : ℚ) ^ 2)
              (1 / (2 * ((2 ^ S : Nat) : ℚ) * ((S ^ k : Nat) : ℚ))) →
            hzSeedBits ℓ d (S ^ k) (hzStepBound (S ^ k) invEps) ≤
              (C_H * (C + k + 1) + k * (C_H + 1) + 1) * S + (4 * C_H + 5) * Nat.clog 2 invEps ∧
            IsHSG (2 ^ S) (S ^ k)
              (hzBitGen
                (Nat.pow_pos (by have := le_trans (le_max_right S₀ 8) hS; omega : 0 < S))
                (hzStepBound_pos (S ^ k) invEps)
                (fun seed => takePrefixBits
                  (Nat.pow_le_pow_right (by have := le_trans (le_max_right S₀ 8) hS; omega : 1 ≤ S)
                    (by omega : k ≤ 2 * k))
                  (nzPRG (2 * k) S seed))
                Hit)
              (1 / (invEps : ℚ))) ∧
     (∀ W r : Nat, 1 ≤ r →
        let S := Nat.clog 2 W
        let d := Nat.clog 2 r
        let k := 7 * S + 3 * d + 3 * (2 * d) + 8
        let G : (Fin (nisanSeedLen k d) → Bool) → (Fin r → Bool) := fun seed =>
          takePrefixBits (Nat.le_pow_clog (by decide : 1 < 2) r)
            (takePrefixBits (Nat.le_mul_of_pos_right (2 ^ d) (by omega : 0 < k))
              (nisanPRG k d seed))
        robpFools W r G (1 / (r : ℚ) ^ 2))) :=
  ⟨⟨fun M hr i hi v =>
      let ⟨h, hh, hih, Λ, hne, hreach, hprog, _⟩ := hz18_lemma2_1_progress_set M hr i hi v
      ⟨h, hh, hih, Λ, hne, hreach, hprog⟩,
    alpha_zero_progress_branch_witness.1,
    fun r hr => (r_le_four_no_progress_counterexample r hr).1⟩,
   (by
      intro Z _ _ W r ℓ d invEps C_d hW hr hinv hd BaseGen hBase Hit hHit
      exact hz18_generic_hsg_theorem hW hr hinv hd hBase hHit),
   ⟨fun m s n _ _ hθ1 hbound => (aks87CubeWalkHitter_isHitter m s n hθ1 hbound).1,
    fun m s n B => (aks87_cube_walk_hitting m s n B).1⟩,
   ⟨fun k C_H hk => hz18_nz_optimal_polylog_hsg k C_H hk,
    fun W r hr => (nisanPRG_as_invSq_prg W r hr).2⟩⟩

/-! ## Section 2: Small-Success `RL` Compression, `DSPACE` Interpolation, & Space-Hierarchy Bridge -/

/-- **Small-Success `RL` Compression & `DSPACE` Space-Hierarchy Pillar
(`hz18_small_success_rl_space_pillar`):**
unites:
1. Corollary 3.2 `RL → NL` `O(r / log^c n)` nondeterministic-bit compression (`cor3_2_nd_bit_bound`)
   and bit-budgeted `NL` compilation (`inBitBudgetedNL_implies_inNL`);
2. Corollary 4.1 guarded threshold-digraph path theorem (`cor4_1_threshold_digraph_path_iff`),
   boundary guards (`cor4_1_eps_one_zero_steps_fails`, `cor4_1_w_seven_no_doubling`), and
   constructive Savitch matrix-squaring compilation into `InDSPACE`
   (`cor4_1_small_success_rl_in_dspace`);
3. Exact Saks–Zhou to Savitch interpolation (`hz18_matches_saks_zhou_at_double_exp_eps`,
   `hz18_recovers_savitch_at_exp_eps`) and exponential improvement over Saks–Zhou at
   `ε = 2^{-2^{√log n}}` (`hz18_exponentially_beats_saks_zhou`);
4. Live space-hierarchy anchors: Borodin (`1977`) circuit-theoretic Savitch
   (`borodin77_savitch_machine_spec`, `borodin77_savitch_from_space_depth`), Hoza (`2021`)
   always-halting sub-Saks–Zhou `BPSPACE(S) ⊆ DSPACE(S^{3/2} / √log S)`
   (`hoza21_sub_saks_zhou_in_dspace`, `hoza21_strictly_beats_saks_zhou`), and one-sided HSG vs.
   two-sided `WeightedPRG` contrast (`hz18_one_sided_hsg_vs_wprg_contrast`). -/
theorem hz18_small_success_rl_space_pillar :
    -- (1) Corollary 3.2 `RL → NL` bit compression & `InBitBudgetedNL → InNL`
    ((∀ c C_s L r s : Nat, 1 ≤ L → s ≤ C_s * L →
        (if r < L ^ (c + 1) then 0 else (r / L ^ (c + 1) + 1) * s) ≤
          2 * C_s * (r / L ^ c) + 2 * C_s) ∧
     (∀ {ndBits : Nat → Nat} {f : (n : Nat) → (Fin n → Bool) → Bool},
        InBitBudgetedNL ndBits f → InNL f)) ∧
    -- (2) Corollary 4.1 constructive `InDSPACE` compilation & boundary guards (`ε = 1`, `W ≤ 7`)
    ((∀ {invEps : Nat → Nat} {f : (n : Nat) → (Fin n → Bool) → Bool} {d_SZ : Nat → Nat}
        (sched : HZ18SmallSuccessRLSchedule invEps f d_SZ),
        InAlwaysHaltingRLWithSuccess (fun n => 1 / ((invEps n : Nat) : ℚ))
          (fun n => (sched.machine n).timeSteps) f ∧
        InDSPACE
          (fun n =>
            2 * (d_SZ n +
              hz18SavitchRounds (invEps n) * (2 * (sched.machine n).space + 2)) + 3) f) ∧
     (∀ {W r : Nat}, 0 < r → ∀ (E : Fin ((r + 1) * W) → Fin ((r + 1) * W) → Bool) (s t : Fin W),
        Nat.clog 2 1 = 0 ∧ hzPathLenBound 1 = 1 ∧
        ¬ WalkLe E 0 (layerIdx ⟨0, by omega⟩ s) (layerIdx ⟨r, by omega⟩ t)) ∧
     (∀ W : Nat, W ≤ 7 → (W : ℚ) / 4 < 2)) ∧
    -- (3) Saks–Zhou to Savitch interpolation & exponential improvement over Saks–Zhou
    ((∀ c_sz c_s n invEps : Nat, Nat.clog 2 invEps ≤ 2 ^ Nat.sqrt (hz18LogN n) →
        hz18SpaceBound c_sz c_s n invEps ≤
          (c_sz + c_s) * hz18LogN n * (Nat.sqrt (hz18LogN n) + 1)) ∧
     (∀ c_sz c_s k n invEps : Nat, Nat.clog 2 invEps ≤ (n + 2) ^ k →
        hz18SpaceBound c_sz c_s n invEps ≤
          (c_sz + c_s * k + c_s) * (hz18LogN n) ^ 2 + (c_sz + c_s) * hz18LogN n) ∧
     (∀ c_sz c_s K : Nat, ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        let invEps := 2 ^ (2 ^ Nat.sqrt (hz18LogN n))
        K * hz18SpaceBound c_sz c_s n invEps < saksZhouSmallSuccessSpace n invEps)) ∧
    -- (4) Borodin '77 Savitch, Hoza '21 sub-Saks–Zhou, & one-sided HSG vs. two-sided WPRG
    ((∀ {n : Nat} (M : NSpaceMachine n),
        (borodin77_savitch_machine M).space ≤ 2 * (M.space + 1) ^ 2 + 3 ∧
        ∀ x : Fin n → Bool, (borodin77_savitch_machine M).accepts x ↔ M.accepts x) ∧
     (∀ {S : Nat → Nat} {f : (n : Nat) → (Fin n → Bool) → Bool} {c c₀ C_w : Nat},
        HozaUmansWPRGSchedule S f c c₀ C_w →
        InAlwaysHaltingBPSPACE S f ∧
        InDSPACE (fun n => 2 * hoza21SpaceBound c c₀ C_w (S n) + 3) f) ∧
     (∀ {Seed : Type} [Fintype Seed] [Nonempty Seed] {W r : Nat}
        {G : Seed → (Fin r → Bool)} {ε : ℚ},
        0 < ε → robpFools W r G ε → IsHSG W r G (2 * ε))) :=
  ⟨⟨cor3_2_nd_bit_bound, fun h => inBitBudgetedNL_implies_inNL h⟩,
   ⟨fun sched => cor4_1_small_success_rl_in_dspace sched,
    fun hr E s t => cor4_1_eps_one_zero_steps_fails hr E s t,
    cor4_1_w_seven_no_doubling⟩,
   ⟨hz18_matches_saks_zhou_at_double_exp_eps,
    hz18_recovers_savitch_at_exp_eps,
    hz18_exponentially_beats_saks_zhou⟩,
   ⟨fun M => borodin77_savitch_machine_spec M,
    fun sched => space_derand_hierarchy_bridge.2.2.2.1 sched,
    hz18_one_sided_hsg_vs_wprg_contrast.1⟩⟩

/-! ## Section 3: Peano-Free Four-Barrier Complexity Atlas -/

/-- **Peano-Free Unconditional Small-Success `RL` & Four-Barrier Atlas
(`hz18_small_success_rl_unconditional_barriers_atlas`):**
combines without any Peano consistency assumption:
1. Hoza–Zuckerman (`2018`/`2020`) unconditional small-success `RL` hitting sets (`O(log w + log(1/ε))`),
   `RL → NL` `O(r / log^c n)` bit compression, and `RL_ε ⊆ DSPACE(log^{3/2} n + log n log log(1/ε))`;
2. Baker–Gill–Solovay relativization & Aaronson–Wigderson algebrization
   (`algebrization_prevents_p_eq_np_and_p_neq_np`);
3. Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`);
4. Pich `V⁰`/`VTC⁰`/`VNC¹` bounded-arithmetic unprovability contrast
   (`v0_vtc0_vnc1_unconditional_witnessing_contrast`);
5. Choice-free constructive separations (`unconditional_constructive_separations_choice_free`). -/
theorem hz18_small_success_rl_unconditional_barriers_atlas :
    -- (1) Hoza–Zuckerman optimal `r ≤ polylog w` HSG, `RL → NL` compression, & `RL_ε` space bound
    ((∀ c C_s L r s : Nat, 1 ≤ L → s ≤ C_s * L →
        (if r < L ^ (c + 1) then 0 else (r / L ^ (c + 1) + 1) * s) ≤
          2 * C_s * (r / L ^ c) + 2 * C_s) ∧
     (∀ c_sz c_s K : Nat, ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        let invEps := 2 ^ (2 ^ Nat.sqrt (hz18LogN n))
        K * hz18SpaceBound c_sz c_s n invEps < saksZhouSmallSuccessSpace n invEps) ∧
     (∀ {invEps : Nat → Nat} {f : (n : Nat) → (Fin n → Bool) → Bool} {d_SZ : Nat → Nat}
        (sched : HZ18SmallSuccessRLSchedule invEps f d_SZ),
        InDSPACE
          (fun n =>
            2 * (d_SZ n +
              hz18SavitchRounds (invEps n) * (2 * (sched.machine n).space + 2)) + 3) f)) ∧
    -- (2) Relativization & Algebrization collapse and separation
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA (algExtOracle algFixOracle) L →
        PNP.OracleComplexityClasses.InPA (algExtOracle algFixOracle) L) ∧
     (PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
        (PNP.CircuitClosureOracle.satBool sepOracle))) ∧
    -- (3) Razborov–Rudich natural proofs barrier
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
      PRFSecure F invDenom → ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    -- (4) Bounded arithmetic `V⁰` / `VTC⁰` / `VNC¹` witnessing hierarchy separation
    (Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
     IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
    -- (5) Choice-free constructive SAT active-variable equivalence
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨⟨cor3_2_nd_bit_bound,
    hz18_exponentially_beats_saks_zhou,
    fun sched => (cor4_1_small_success_rl_in_dspace sched).2⟩,
   ⟨algebrization_prevents_p_eq_np_and_p_neq_np.1.1,
    algebrization_prevents_p_eq_np_and_p_neq_np.2.1.1⟩,
   fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
   ⟨v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
   unconditional_constructive_separations_choice_free.1⟩

/-! ## Section 4: Isolated `Peano`-Consistency Grand-Barrier Capstone -/

/-- **Isolated `Peano`-Consistency Grand-Barrier Capstone
(`hz18_small_success_rl_peano_grand_barrier_capstone`):**
the *sole* theorem in this four-module development carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the unconditional
Hoza–Zuckerman (`2018`/`2020`) small-success `RL` hitting-set and space-derandomization pillar with
the repository's unified four-barrier synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem hz18_small_success_rl_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Hoza–Zuckerman unconditional small-success `RL` derandomization & `Hoza '21` frontier
    ((∀ c_sz c_s K : Nat, ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        let invEps := 2 ^ (2 ^ Nat.sqrt (hz18LogN n))
        K * hz18SpaceBound c_sz c_s n invEps < saksZhouSmallSuccessSpace n invEps) ∧
     (∀ (c c₀ C_w : Nat) (α : ℝ), 0 < α →
        ∃ S₀ : Nat, ∀ S : Nat, S₀ ≤ S →
          (hoza21SpaceBound c c₀ C_w S : ℝ) < α * ((S : ℝ) * Real.sqrt (S : ℝ)))) ∧
    -- (2) GrandBarrierSynthesis Peano-independence, Razborov–Rudich, & oracle counterexample
    ((FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom → ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
     (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
         (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
       ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
       ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
       ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
       ¬ PNP.OracleCounterexample.RelativizedQ4)) := by
  have hG := four_barrier_and_escape_route_synthesis
  exact ⟨⟨hz18_exponentially_beats_saks_zhou, hoza21_strictly_beats_saks_zhou⟩,
    ⟨hG.1.1.2.2.2.2.2.2,
     hG.2.1.1,
     ⟨hG.1.1.1, hG.1.1.2.1, hG.1.1.2.2.1, hG.1.1.2.2.2.1, hG.1.1.2.2.2.2.1⟩⟩⟩

end PNP.SmallSuccessRLHittingSetAtlas
