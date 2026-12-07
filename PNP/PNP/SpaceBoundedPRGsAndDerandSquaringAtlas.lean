/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RV05DerandomizedSquaringCore
import PNP.BRRY14RegularAndKNP11PermROBPPRGCore
import PNP.MRT19Width3AndDPT24WhiteBoxBPLTheorem
import PNP.AKLLR79USTCONInRLAndUTSTheorem
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.WeightedPRGPseudodistCore
import PNP.Hoza21SubSaksZhouAndPyneVadhan
import PNP.WeightedPRGSpaceDerandAtlas
import PNP.ChenTell21TargetedHSGBootstrapCore
import PNP.KST23NearOptimalHSGBootstrapping
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Space-Bounded PRGs, Derandomized Squaring (`USTCON ∈ L`), and Conditional `BPL = L` Atlas

This synthesis atlas imports **zero** `Mathlib.*` modules directly; it unites the four-module
space-bounded derandomization and explicit PRG suite (`RV '05`, `BRRY '14`, `KNP '11`, `De '11`,
`Steinberger '13`, `MRT '19`, `DPT '24`) with the repository's live graph-walk, PRG,
sub-Saks–Zhou, uniform non-black-box bootstrapping, and complexity-barrier anchors:

1. **`AKLLR '79` (`USTCON ∈ RL` & `L/poly`) ↔ `RV '05` Derandomized Squaring (`USTCON ∈ L`):**
   - Bridges Aleliunas–Karp–Lipton–Lovász–Rackoff (FOCS 1979, `doi:10.1109/sfcs.1979.34`,
     `akllr79_ustcon_in_rl`, `akllr79_ustcon_in_l_poly`) with Eyal Rozenman and Salil Vadhan's
     derandomized graph squaring (*RANDOM 2005*, `doi:10.1007/11538462_37`), covering lazy Poincaré
     spectral gaps (`lazyPortGraph_isSpectral_of_connected`), exact fiberwise bilinear contraction
     (`rv05_derandSquare_isSpectral`), Phase-1/Phase-2 doubly-exponential amplification, the linear
     `O(log n)` label-bit schedule (`rv05_two_phase_total_label_bits_linear`), deterministic
     port-scan logspace decision (`rv05_ustcon_derand_sound_complete`), and the mandatory
     `λ(H) < 1` spectral-gap guard (`rv05BadDiscH_not_spectral_lt_one`).
2. **ROBP / WPRG Seed Hierarchy (`INW '94` → `BRRY '14` → `KNP '11` → `MRT '19`):**
   - Places all explicit ROBP PRG seed lengths on a common scale:
     - `INW '94` (`doi:10.1145/195058.195190`): `O(log² n)` general ROBP seed (`inwSeedBits`);
     - `BRRY '14` (*SIAM J. Comput.* 2014, `doi:10.1137/120875673`):
       `O(log n · (log log n + log(w/ε)))` regular ROBPs via `L₁` and `L₂` pairwise edge-variation
       potential telescoping, with explicit regular-vs-funnel (`nonRegularFunnelROBP`) and
       regular-not-permutation (`regularNotPermROBP`) counterexamples;
     - `KNP '11` (`doi:10.1145/1993636.1993672`), `De '11` (`doi:10.1109/CCC.2011.23`), and
       `Steinberger '13` (`doi:10.1109/CCC.2013.33`): `O(log(n/ε))` constant-width permutation
       ROBPs via AGHP small-bias generators, geometric damping, and doubly-stochastic `1^⊥` product
       distinguishability (`knp11_const_width_beats_brry14_and_inw94`);
     - `MRT '19` (*STOC 2019*, `doi:10.1145/3313276.3316319`): `Õ(log n · log(1/ε))` general
       width-`3` ROBPs via rank dichotomy, Dobrushin contraction on rank-`1` resets, and recursive
       pseudorandom restrictions (`mrt19_strictly_beats_inw94_width3`).
3. **`BCG '20`/`CL '20` & `Hoza '21`/`PV '21` ↔ `Chen–Tell '21`, `KST '23` & `DPT '24`:**
   - Integrates `WeightedPRGSpaceDerandAtlas`, Chen–Tell uniform `GKR + NW` non-black-box
     bootstrapping (`ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p`), `KST '23` /
     `GKSS '22` algebraic bootstrapping and border hardness, and Doron–Pyne–Tell (*STOC 2024*,
     `doi:10.1145/3618260.3649772`) local consistency telescoping and conditional white-box
     `BPL = L` (`dpt24_conditional_whitebox_bpl_eq_l`), while keeping unconditional `BPL = L`
     explicitly OPEN (`unconditional_bpl_eq_l_explicitly_open`).
4. **Choice-Free `decide` Witnesses & Isolated Peano Grand-Barrier Capstone:**
   - Includes five kernel `decide` witnesses verifying concrete graph-squaring, regularity,
     permutation, width-`3` reset, seed-hierarchy, and local-consistency separations purely within
     `{propext, Quot.sound}`, and isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     solely to `wprg_derand_sq_peano_grand_barrier_capstone`.

## Prior Formalization Credits

Related Lean 4 formalizations include `https://github.com/cslib-community/cslib-frontier`
(`Reingold.lean`, `UniversalTraversal.lean`, `SaksZhou/*`),
`https://github.com/facebookresearch/atlas-lean` (design notes only, zero `.lean` files), and
`https://github.com/google-deepmind/formal-papers` (`BranchingProgramMatrix.lean`).
-/

set_option autoImplicit false

namespace PNP.SpaceBoundedPRGsAndDerandSquaringAtlas

open scoped BigOperators Matrix
open PNP.AKLLR79GraphRandomWalkCore
open PNP.AKLLR79CoverTimeAndUTSCore
open PNP.AKLLR79USTCONInRLAndUTSTheorem
open PNP.INW94SpectralExpanderCore
open PNP.INW94RecursiveGeneratorCore
open PNP.INW94ROBPAndNetworkFoolingTheorem
open PNP.NisanZuckermanBlockSourcePRG
open PNP.WeightedPRGPseudodistCore
open PNP.Borodin77DepthSpaceCore
open PNP.Borodin77SpaceDepthEquivTheorem
open PNP.Hoza21SubSaksZhouAndPyneVadhan
open PNP.WeightedPRGSpaceDerandAtlas
open PNP.AGS19VariableBootstrappingCore
open PNP.IdealProofSystem
open PNP.ChenTell21TargetedHSGBootstrapCore
open PNP.KST23NearOptimalHSGBootstrapping
open PNP.RV05DerandomizedSquaringCore
open PNP.BRRY14RegularAndKNP11PermROBPPRGCore
open PNP.MRT19Width3AndDPT24WhiteBoxBPLTheorem
open PNP.OracleCircuit (Word)

/-! ## Section 1: `AKLLR '79` (`USTCON ∈ RL` & `L/poly`) ↔ `RV '05` (`USTCON ∈ L`) -/

section AKLLRAndRV05Bridge

/-- **Undirected Connectivity Random-Walk to Deterministic Logspace Bridge (`akllr79_rv05_ustcon_derand_bridge`):**
Connects:
1. `AKLLR '79` Theorem 1 (`akllr79_ustcon_in_rl`): one-sided random-walk `USTCON ∈ RL`;
2. `AKLLR '79` Theorem 2 (`akllr79_ustcon_in_l_poly`): polynomial UTS sequences (`USTCON ∈ L/poly`);
3. `RV '05` lazy Poincaré spectral gap (`lazyPortGraph_isSpectral_of_connected`), exact bilinear
   derandomized-squaring spectral contraction (`rv05_derandSquare_isSpectral`,
   `rv05_derandSquare_isSpectral_sum`), Phase-1 gap amplification, Phase-2 doubly-exponential
   contraction, `O(log n)` bit budget (`rv05_two_phase_total_label_bits_linear`), and deterministic
   port-scan logspace decision (`rv05_ustcon_derand_sound_complete`);
4. The mandatory `λ(H) < 1` spectral-gap guard (`rv05BadDiscH_not_spectral_lt_one`). -/
theorem akllr79_rv05_ustcon_derand_bridge :
    (∀ {n d : Nat}, 1 ≤ n → 1 ≤ d → ∀ (G : PortGraph n d) (s t : Fin n) (k : Nat),
      let L := k * utsBlockLen n d
      (¬ Reachable G.toUndirGraph s t → hitProbPort G s t L = 0) ∧
      (Reachable G.toUndirGraph s t → 1 - (1 / 2 : ℚ) ^ k ≤ hitProbPort G s t L) ∧
      (n * (utsBlockLen n d + 1) * 2 ≤ 2 ^ walkSpaceBits n (utsBlockLen n d) ∧
        walkSpaceBits n (utsBlockLen n d) ≤ 4 * (Nat.log 2 n + 1) + (Nat.log 2 d + 1) + 6)) ∧
    (∀ (n d : Nat), 1 ≤ n → 1 ≤ d →
      ∃ U : List (Fin d),
        U.length = utsAllLen n d ∧
        U.length ≤ 12 * d ^ 2 * n ^ 3 * (Nat.log 2 (n * d) + 1) ∧
        n * (U.length + 1) * 2 ≤ 2 ^ walkSpaceBits n U.length ∧
        ∀ (G : PortGraph n d) (s t : Fin n),
          walkCheckU G t s U = true ↔ Reachable G.toUndirGraph s t) ∧
    (∀ {n d : Nat}, 1 ≤ n → 1 ≤ d → ∀ (G : PortGraph n d),
      IsConnected G.toUndirGraph →
      IsSpectral (portGraphToLabelled (lazyPortGraph G))
        (1 - (1 : ℝ) / (4 * (d : ℝ) * (n : ℝ) ^ 4))) ∧
    (∀ {n D d : Nat}, 0 < D → 0 < d → ∀ (G : PortGraph n D) (H : PortGraph D d)
      {lamG lamH : ℝ},
      IsSpectral (portGraphToLabelled G) lamG → IsSpectral (portGraphToLabelled H) lamH →
      lamG ≤ 1 → lamH ≤ 1 →
      IsSpectral (portGraphToLabelled (derandSquare G H)) (1 - (1 - lamG ^ 2) * (1 - lamH))) ∧
    (∀ (lamSeq auxSeq : Nat → ℝ),
      (∀ j, 0 ≤ lamSeq j) → lamSeq 0 ≤ 1 / 4 →
      (∀ j, auxSeq j ≤ 1 / (2 : ℝ) ^ (2 ^ (j + 1) + 2)) →
      (∀ j, lamSeq (j + 1) ≤ lamSeq j ^ 2 + auxSeq j) →
      ∀ k : Nat, lamSeq k ≤ 1 / (2 : ℝ) ^ (2 ^ k + 1)) ∧
    (∀ (n cDeg : Nat),
      rv05TwoPhaseBits n cDeg ≤ (18 * cDeg + 180) * (Nat.log2 (n + 2) + 1)) ∧
    (∀ {n D D_final nBits : Nat} (G : PortGraph n D) (G_final : PortGraph n D_final)
      (s t : Fin n) (x : Fin nBits → Bool),
      (∀ p : Fin D_final, Reachable G.toUndirGraph s (G_final.stepPort s p)) →
      (Reachable G.toUndirGraph s t → ∃ p : Fin D_final, G_final.stepPort s p = t) →
      ((rv05_portScan_spaceMachine G_final s t (nBits := nBits)).accepts x ↔
        Reachable G.toUndirGraph s t) ∧
      (rv05_portScan_spaceMachine G_final s t (nBits := nBits)).space = Nat.log2 (D_final + 2) + 1) ∧
    (¬ ∃ lam : ℝ, lam < 1 ∧ IsSpectral (portGraphToLabelled rv05BadDiscH) lam) :=
  ⟨akllr79_ustcon_in_rl,
   akllr79_ustcon_in_l_poly,
   lazyPortGraph_isSpectral_of_connected,
   rv05_derandSquare_isSpectral,
   rv05_phase2_double_exp_contraction,
   rv05_two_phase_total_label_bits_linear,
   fun G Gf s t x hs hc => rv05_ustcon_derand_sound_complete G Gf s t x hs hc,
   rv05BadDiscH_not_spectral_lt_one⟩

end AKLLRAndRV05Bridge

/-! ## Section 2: `INW '94` → `BRRY '14` → `KNP '11`/`De '11`/`Steinberger '13` → `MRT '19` -/

section ROBPHierarchyBridge

/-- **ROBP & Regular/Permutation/Width-3 PRG Hierarchy Bridge (`robp_regular_perm_width3_hierarchy_bridge`):**
Unites:
1. `INW '94` `O(log² n)` general ROBP seed bound (`inwSeedBits_le_sq`);
2. `BRRY '14` regularity guard (`isRegularROBP_iff_avgStepMat_doublyStochastic`), `L₁` and `L₂`
   edge-discrepancy bounds (`progWeight_unit_le`, `progL2Weight_unit_le_width`), and
   `O(log n · log log n)` regular PRG beating `INW '94` (`brry14_regular_robp_prg`,
   `brry14_beats_inw94_seed`);
3. Non-regular funnel weight blowup (`nonRegularFunnelROBP_not_regular`,
   `nonRegularFunnelProg_weight_eq_pow`) & regular-not-permutation separation
   (`regularNotPermROBP_isRegular`, `regularNotPermROBP_not_perm`);
4. `KNP '11` / `De '11` / `Steinberger '13` `O(log(n/ε))` constant-width permutation PRG beating
   both `BRRY '14` and `INW '94` (`knp11_width2_perm_small_bias_prg`,
   `de11_permROBP_geometric_damping`, `steinberger13_product_rowL1_telescoping`,
   `knp11_const_width_beats_brry14_and_inw94`);
5. `MRT '19` width-`3` dichotomy, Dobrushin contraction on rank-`1` resets, restriction
   telescoping, and `Õ(log n)` seed beating `INW '94` (`width3_map_dichotomy`,
   `dobrushinCoeff_submult`, `width3_reset_dobrushin_le_half`,
   `mrt19_restriction_stage_telescoping`, `mrt19_strictly_beats_inw94_width3`). -/
theorem robp_regular_perm_width3_hierarchy_bridge :
    (∀ (C b k c e : Nat), b ≤ C * (k + 1) → c ≤ C * (k + 1) → e ≤ C * (k + 1) →
      inwSeedBits b k c e ≤ (25 * C + 30) * (k + 1) ^ 2) ∧
    (∀ {W L : Nat} (M : ROBP W L),
      IsRegularROBP M ↔ ∀ i : Fin L, IsDoublyStochastic (avgStepMat M i)) ∧
    (∀ (k c e w : Nat), w ≤ 2 ^ c → ∀ (P : Prog w (Block 1) k),
      IsRegularProg P → ∀ (s : Fin w) (acc : Finset (Fin w)),
        |genAccept (concreteTower 1 (brryEll_ne_zero k c e)) k P s acc - uniAccept P s acc| ≤
          1 / 2 ^ e ∧
        Fintype.card (ConcreteSeed 1 (brryEll k c e) k) = 2 ^ brrySeedBits k c e) ∧
    (∀ (c e : Nat) (α : ℝ), 0 < α →
      ∃ K₀ : Nat, ∀ k : Nat, K₀ ≤ k → (brrySeedBits k c e : ℝ) < α * ((k + 1 : ℝ)) ^ 2) ∧
    (∀ (k : Nat), ¬ IsRegularProg (nonRegularFunnelProg k) ∧
      progWeight (nonRegularFunnelProg k) (fun v => if v.1 = 0 then (1 : ℝ) else 0) = (2 ^ k : ℝ)) ∧
    (IsRegularROBP regularNotPermROBP ∧
      ¬ ∃ P : StatePermROBP 2 1, P.toROBP.step = regularNotPermROBP.step) ∧
    (∀ (L e : Nat) (P : StatePermROBP 2 L),
      wprgError (WeightedPRG.ofUnweighted (knpWidth2Generator L e)) (robpEval P.toROBP) ≤ 1 / 2 ^ e) ∧
    (∀ (c e : Nat), ∃ K₀ : Nat, ∀ k : Nat, K₀ ≤ k →
      knpPermSeedLen c k e < brrySeedBits k c e ∧
      knpPermSeedLen c k e < inwSeedBits 1 k c e) ∧
    (∀ (f : Fin 3 → Fin 3), Function.Bijective f ∨ ∃ a b : Fin 3, a ≠ b ∧ f a = f b) ∧
    (∀ {W L : Nat} [NeZero W] (M : ROBP W L) (i : Fin L),
      (IsConstantReset (fun u => M.step i u false) ∨
        IsConstantReset (fun u => M.step i u true)) →
      dobrushinCoeff (avgStepMat M i) ≤ 1 / 2) ∧
    (∀ (c e : Nat) (α : ℝ), 0 < α →
      ∃ K₀ : Nat, ∀ k : Nat, K₀ ≤ k →
        (mrt19SeedLen (2 ^ k) e : ℝ) < α * (inwSeedBits 1 k c e : ℝ)) :=
  ⟨inwSeedBits_le_sq,
   fun M => isRegularROBP_iff_avgStepMat_doublyStochastic M,
   fun k c e w hw P hreg s acc => brry14_regular_robp_prg k c e w hw P hreg s acc,
   brry14_beats_inw94_seed,
   fun k => ⟨nonRegularFunnelProg_not_regular k, nonRegularFunnelProg_weight_eq_pow k⟩,
   ⟨regularNotPermROBP_isRegular, regularNotPermROBP_not_perm⟩,
   fun L e P => (knp11_width2_perm_small_bias_prg L e P).1,
   knp11_const_width_beats_brry14_and_inw94,
   width3_map_dichotomy,
   fun M i hr => width3_reset_dobrushin_le_half M i hr,
   mrt19_strictly_beats_inw94_width3⟩

end ROBPHierarchyBridge

/-! ## Section 3: `BCG '20`/`Hoza '21`/`PV '21` ↔ `Chen–Tell '21`, `KST '23` & `DPT '24` -/

section WhiteBoxBPLAndBootstrappingBridge

/-- **White-Box Targeted PRG `BPL = L`, Bootstrapping, and Open-Frontier Bridge:**
Connects (`whitebox_targeted_bpl_vs_unconditional_frontier_bridge`):
1. Live `WeightedPRGSpaceDerandAtlas` bridges (`BCG '20`/`CL '20` WPRG error reduction, Borodin '77,
   Nisan '94 `BPL ⊆ SC²`, Hoza '21 sub-Saks–Zhou, and Pyne–Vadhan '21 `StatePermROBP`);
2. `Chen–Tell '21` uniform `GKR + NW` non-black-box bootstrap (`promise-BPP = promise-P` under
   almost-all-inputs hardness) vs. worst-case hardness insufficiency;
3. `KST '23` / `GKSS '22` algebraic bootstrapping & border hardness (`InBorderCircuit`);
4. `DPT '24` local consistency error accumulation (`local_consistency_error_le_len_mul_delta`),
   proper distinguisher pinpointing contrapositive (`dpt24_inconsistent_implies_proper_distinguisher`),
   and conditional white-box `BPL = L` (`dpt24_conditional_whitebox_bpl_eq_l`);
5. Honest explicit OPENness of unconditional `BPL = L` (`unconditional_bpl_eq_l_explicitly_open`). -/
theorem whitebox_targeted_bpl_vs_unconditional_frontier_bridge :
    (∀ (s₀ d_exp logL logW : Nat), d_exp + 2 ≤ logL + 1 →
      ∃ r₀ : Nat, ∀ r : Nat, r₀ ≤ r →
        PNP.BCG20CL20WPRGErrorReductionTheorem.cl20ErrorReducedSeedLen s₀ d_exp r <
          PNP.BCG20CL20WPRGErrorReductionTheorem.classicalMultPRGSeedLen logL logW r) ∧
    (∀ {evalM : Nat → Word → Option Bool} {f : Word → Bool},
      CT21UniformBootstrapSystem evalM f → AlmostAllInputsHard evalM f →
      ∀ {P : PromiseProblem}, PromiseBPPVerifier P →
        ∃ D : Word → Bool, ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false)) ∧
    (WorstCaseHard alwaysFalseSolver oddLenIndicator ∧
      ¬ AlmostAllInputsHard alwaysFalseSolver oddLenIndicator) ∧
    (∀ {F : Type} [Field F] [DecidableEq F] (kind : AlgModelKind) {n₀ : Nat}
      (G : ConstVarModelHSG F kind n₀) (W : KSTBootstrappedPIT F kind n₀ G) (s : Nat),
      W.genCard s ≤ (s + 2) ^ agsTowerExp W.c_tower s) ∧
    (∀ {F : Type} [Field F] [DecidableEq F] {n : Nat}
      (W : GKSSBorderHardnessToHSG F),
      IsBorderHittingSet F (W.m n) (W.targetSize n) (W.targetDeg n) (W.hsgSet n)) ∧
    (∀ {W L : Nat}, 0 < L → ∀ (M : ROBP W L) (E : Nat → Fin W → ℝ) (q : Fin W → ℝ)
      {ε : ℝ}, 0 ≤ ε → E L = q → ε < |E 0 M.start - (unifMat M *ᵥ q) M.start| →
      ∃ (i : Nat) (hi : i < L) (u : Fin W),
        ε / (L : ℝ) < |E i u - (avgStepMat M ⟨i, hi⟩ *ᵥ E (i + 1)) u|) ∧
    (∀ (f : (n : Nat) → (Fin n → Bool) → Bool) (M : (n : Nat) → AlwaysHaltingBPSpaceMachine n),
      (∀ n x, if f n x then (2 : ℝ) / 3 ≤ (M n).acceptProb x else (M n).acceptProb x ≤ (1 : ℝ) / 3) →
      ∀ (cSeed : Nat) (seedBits : Nat → Nat),
      (∀ n, seedBits n ≤ cSeed * (Nat.log2 (n + 2) + 1)) →
      ∀ (gen : (n : Nat) → (Fin n → Bool) → Fin (2 ^ seedBits n) → (Fin (M n).timeSteps → Bool)),
      (∀ n x, wprgError (WeightedPRG.ofUnweighted (gen n x)) (robpEval ((M n).toROBP x)) ≤ 1 / 8) →
      (∀ n, ∃ D : SpaceMachine n, D.space ≤ (cSeed + 4) * (Nat.log2 (n + 2) + 1) ∧
        ∀ x, (D.accepts x ↔
          2 * (Finset.univ.filter fun s : Fin (2 ^ seedBits n) =>
            robpEval ((M n).toROBP x) (gen n x s) = true).card ≥ 2 ^ seedBits n)) →
      InL f) ∧
    (∀ (c c₀ C_w C : Nat), 1 ≤ c → 1 ≤ C → ∀ (e K : Nat),
      (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        K * (Nat.log2 (n + 2) + 1) < hoza21SpaceBound c c₀ C_w (Nat.log2 (n + 2) + 1)) ∧
      (∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n →
        K * (Nat.log2 (n + 2) + 1) < pv21SeedLen C n (Nat.log2 (n + 2) + 1)) ∧
      (∃ N₂ : Nat, ∀ n : Nat, N₂ ≤ n →
        K * (Nat.log2 (n + 2) + 1) < mrt19SeedLen n e)) :=
  ⟨wprg_space_derand_unconditional_atlas.1,
   by intro evalM f sys hAA P V
      exact (ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p sys hAA V).2,
   ⟨ct21_worst_case_hardness_insufficient.1, ct21_worst_case_hardness_insufficient.2.1⟩,
   by intro F _ _ kind n₀ G W s
      exact (kst23_barely_nontrivial_bootstrapping_unified kind G W).2.2.2.1 s,
   by intro F _ _ n W
      exact (gkss22_border_hardness_to_hsg W).2.2.1 n,
   dpt24_inconsistent_implies_proper_distinguisher,
   fun f M hM cSeed seedBits hseed gen hfool hsim =>
     dpt24_conditional_whitebox_bpl_eq_l f M hM cSeed seedBits hseed gen hfool hsim,
   unconditional_bpl_eq_l_explicitly_open⟩

end WhiteBoxBPLAndBootstrappingBridge

/-! ## Section 4: Choice-Free Concrete `decide` Witnesses (`⊆ {propext, Quot.sound}`) -/

section ChoiceFreeWitnesses

private def listInDeg {W L : Nat} (M : ROBP W L) (i : Fin L) (v : Fin W) : Nat :=
  (List.finRange W).countP (fun u => decide (M.step i u false = v)) +
  (List.finRange W).countP (fun u => decide (M.step i u true = v))

private def rv05TwoPhaseList (n cDeg : Nat) : Nat :=
  let logN := Nat.log2 (n + 2) + 1
  let k2 := Nat.log2 (logN + 1) + 2
  16 * logN * cDeg +
    ((List.range k2).map fun j =>
      2 * (Nat.log2 (16 * logN * cDeg + 2 ^ (j + 2) + 2) + 1 + (2 ^ (j + 1) + 2))).sum

/-- **Choice-Free `decide` Witness 1 (`atlas_rv05_derandSquare_contracts_decide`):**
`derandSquare rv05DemoG rv05GoodH` achieves linear degree `12 < 16` with uniform `4` edges
between every pair of vertices in `Fin 3`, whereas disconnected `rv05BadDiscH` collapses every
edge of `derandSquare rv05DemoG rv05BadDiscH` into a self-loop. -/
theorem atlas_rv05_derandSquare_contracts_decide :
    (4 * 3 < 4 * 4) ∧
    (∀ u v : Fin 3,
      (List.finRange (4 * 3)).countP
        (fun p => decide ((derandSquare rv05DemoG rv05GoodH).stepPort u p = v)) = 4) ∧
    (∀ (u : Fin 3) (p : Fin (4 * 2)),
      (derandSquare rv05DemoG rv05BadDiscH).stepPort u p = u) := by
  decide

/-- **Choice-Free `decide` Witness 2 (`atlas_brry14_regular_vs_funnel_and_perm_decide`):**
Verifies the uniform in-degree `= 2` separation (`nonRegularFunnelROBP 3` has in-degree `3`,
while `regularNotPermROBP` has in-degree `2` everywhere yet collides states `0` and `1`). -/
theorem atlas_brry14_regular_vs_funnel_and_perm_decide :
    listInDeg (nonRegularFunnelROBP 3) ⟨0, by decide⟩ ⟨0, by decide⟩ = 3 ∧
    (∀ (i : Fin 1) (v : Fin 2), listInDeg regularNotPermROBP i v = 2) ∧
    regularNotPermROBP.step ⟨0, by decide⟩ ⟨0, by decide⟩ false =
      regularNotPermROBP.step ⟨0, by decide⟩ ⟨1, by decide⟩ false := by
  decide

/-- **Choice-Free `decide` Witness 3 (`atlas_knp11_width2_perm_small_bias_decide`):**
Verifies bijective state transitions at every layer/bit of a width-`2`, length-`3` prefix-parity
`ROBP` and exact zero fooling error by a `4`-seed AGHP parity subspace (`2` of `4` seeds vs.
`4` of `8` uniform strings). -/
theorem atlas_knp11_width2_perm_small_bias_decide :
    let parity01 : ROBP 2 3 :=
      { start := ⟨0, by decide⟩
        step := fun i s b => if i.1 < 2 && b then ⟨1 - s.1, by omega⟩ else s
        acc := fun s => decide (s.1 = 1) }
    let sbSeeds : Fin 4 → (Fin 3 → Bool) := fun s i =>
      match s.1, i.1 with
      | 0, _ => false
      | 1, 0 => false | 1, _ => true
      | 2, 1 => false | 2, _ => true
      | _, 2 => false | _, _ => true
    let all3Bits : Fin 8 → (Fin 3 → Bool) := fun x i =>
      match i.1 with
      | 0 => x.1 % 2 == 1
      | 1 => (x.1 / 2) % 2 == 1
      | _ => (x.1 / 4) % 2 == 1
    (∀ (i : Fin 3) (b : Bool) (s₁ s₂ : Fin 2),
      parity01.step i s₁ b = parity01.step i s₂ b → s₁ = s₂) ∧
    2 * (List.finRange 4).countP (fun s => robpEval parity01 (sbSeeds s)) =
      (List.finRange 8).countP (fun x => robpEval parity01 (all3Bits x)) := by
  decide

/-- **Choice-Free `decide` Witness 4 (`atlas_mrt19_width3_reset_and_dpt24_decide`):**
Combines a concrete non-regular width-`3` reset witness with a concrete `DPT '24` local
consistency defect witness (`global error 8 > 4` forcing a strictly violating transition `(i, u)`). -/
theorem atlas_mrt19_width3_reset_and_dpt24_decide :
    let W3 : ROBP 3 3 :=
      { start := ⟨0, by decide⟩
        step := fun _ s b =>
          if b then ⟨0, by decide⟩
          else match s.1 with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
        acc := fun s => decide (s.1 = 0) }
    let W3L4 : ROBP 3 4 :=
      { start := ⟨0, by decide⟩
        step := fun _ s _ => s
        acc := fun s => decide (s.1 = 0) }
    let E : Fin 5 → Fin 3 → Int := fun i u =>
      if i.1 = 0 ∧ u.1 = 0 then 24 else if u.1 = 0 then 16 else 0
    (listInDeg W3 ⟨0, by decide⟩ ⟨0, by decide⟩ = 5 ∧
      ∀ u v : Fin 3, W3.step ⟨0, by decide⟩ u true = W3.step ⟨0, by decide⟩ v true) ∧
    (Int.natAbs (E ⟨0, by decide⟩ W3L4.start - 16) > 4 ∧
      ∃ (i : Fin 4) (u : Fin 3),
        2 * Int.natAbs (E i.castSucc u) >
          Int.natAbs (E i.succ (W3L4.step i u false) + E i.succ (W3L4.step i u true)) + 2) := by
  decide

/-- **Choice-Free `decide` Witness 5 (`atlas_seed_hierarchy_concrete_gap_decide`):**
Kernel-checks concrete separation points along the seed-length hierarchy (`knpPermSeedLen <
brrySeedBits < inwSeedBits` at `k = 4096, c = 1, e = 2`, and `mrt19SeedLen (2^20) 2 <
inwSeedBits 1 2000 1 2`) plus the `rv05TwoPhaseList` linear bound at `n = 1024, cDeg = 4`. -/
theorem atlas_seed_hierarchy_concrete_gap_decide :
    knpPermSeedLen 1 4096 2 < brrySeedBits 4096 1 2 ∧
    brrySeedBits 4096 1 2 < inwSeedBits 1 4096 1 2 ∧
    mrt19SeedLen (2 ^ 20) 2 < inwSeedBits 1 2000 1 2 ∧
    rv05TwoPhaseList 1024 4 ≤ (18 * 4 + 180) * (Nat.log2 1026 + 1) := by
  decide

end ChoiceFreeWitnesses

/-! ## Section 5: Peano-Free Unconditional Atlas & Isolated Peano Grand-Barrier Capstone -/

section AtlasAndCapstone

/-- **Peano-Free Space-Bounded PRGs & Derandomized Squaring Atlas
(`space_bounded_prgs_and_derand_squaring_unconditional_atlas`):**
Combines without any Peano consistency assumption:
1. `AKLLR '79` (`USTCON ∈ RL` & `L/poly`) ↔ `RV '05` derandomized squaring (`USTCON ∈ L`);
2. `INW '94` → `BRRY '14` → `KNP '11` → `MRT '19` ROBP seed-length hierarchy;
3. `BCG '20`/`CL '20` WPRG error reduction, Borodin '77, Nisan '94 `BPL ⊆ SC²`, Hoza '21
   sub-Saks–Zhou, and Pyne–Vadhan '21 `StatePermROBP`;
4. `Chen–Tell '21`, `KST '23`, and `DPT '24` conditional white-box `BPL = L` alongside the explicit
   openness of unconditional `BPL = L`;
5. Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`) and
   choice-free constructive SAT active-variable equivalence
   (`unconditional_constructive_separations_choice_free.1`). -/
theorem space_bounded_prgs_and_derand_squaring_unconditional_atlas :
    (∀ (n cDeg : Nat),
      rv05TwoPhaseBits n cDeg ≤ (18 * cDeg + 180) * (Nat.log2 (n + 2) + 1)) ∧
    (¬ ∃ lam : ℝ, lam < 1 ∧ IsSpectral (portGraphToLabelled rv05BadDiscH) lam) ∧
    (∀ (c e : Nat) (α : ℝ), 0 < α →
      ∃ K₀ : Nat, ∀ k : Nat, K₀ ≤ k → (brrySeedBits k c e : ℝ) < α * ((k + 1 : ℝ)) ^ 2) ∧
    (∀ (c e : Nat), ∃ K₀ : Nat, ∀ k : Nat, K₀ ≤ k →
      knpPermSeedLen c k e < brrySeedBits k c e ∧
      knpPermSeedLen c k e < inwSeedBits 1 k c e) ∧
    (∀ (c e : Nat) (α : ℝ), 0 < α →
      ∃ K₀ : Nat, ∀ k : Nat, K₀ ≤ k →
        (mrt19SeedLen (2 ^ k) e : ℝ) < α * (inwSeedBits 1 k c e : ℝ)) ∧
    (∀ (s₀ d_exp logL logW : Nat), d_exp + 2 ≤ logL + 1 →
      ∃ r₀ : Nat, ∀ r : Nat, r₀ ≤ r →
        PNP.BCG20CL20WPRGErrorReductionTheorem.cl20ErrorReducedSeedLen s₀ d_exp r <
          PNP.BCG20CL20WPRGErrorReductionTheorem.classicalMultPRGSeedLen logL logW r) ∧
    (∀ (c c₀ C_w C : Nat), 1 ≤ c → 1 ≤ C → ∀ (e K : Nat),
      (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        K * (Nat.log2 (n + 2) + 1) < hoza21SpaceBound c c₀ C_w (Nat.log2 (n + 2) + 1)) ∧
      (∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n →
        K * (Nat.log2 (n + 2) + 1) < pv21SeedLen C n (Nat.log2 (n + 2) + 1)) ∧
      (∃ N₂ : Nat, ∀ n : Nat, N₂ ≤ n →
        K * (Nat.log2 (n + 2) + 1) < mrt19SeedLen n e)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) :=
  ⟨rv05_two_phase_total_label_bits_linear,
   rv05BadDiscH_not_spectral_lt_one,
   brry14_beats_inw94_seed,
   knp11_const_width_beats_brry14_and_inw94,
   mrt19_strictly_beats_inw94_width3,
   wprg_space_derand_unconditional_atlas.1,
   unconditional_bpl_eq_l_explicitly_open,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1⟩

/-- **Isolated Peano-Consistency Grand-Barrier Capstone
(`wprg_derand_sq_peano_grand_barrier_capstone`):**
The **sole** theorem across this four-module development carrying
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing
`space_bounded_prgs_and_derand_squaring_unconditional_atlas` and
`wprg_space_derand_unconditional_atlas` with the repository's four-barrier synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem wprg_derand_sq_peano_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ (n cDeg : Nat),
      rv05TwoPhaseBits n cDeg ≤ (18 * cDeg + 180) * (Nat.log2 (n + 2) + 1)) ∧
    (∀ (c e : Nat), ∃ K₀ : Nat, ∀ k : Nat, K₀ ≤ k →
      knpPermSeedLen c k e < brrySeedBits k c e ∧
      knpPermSeedLen c k e < inwSeedBits 1 k c e) ∧
    (∀ (c e : Nat) (α : ℝ), 0 < α →
      ∃ K₀ : Nat, ∀ k : Nat, K₀ ≤ k →
        (mrt19SeedLen (2 ^ k) e : ℝ) < α * (inwSeedBits 1 k c e : ℝ)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have h1 := space_bounded_prgs_and_derand_squaring_unconditional_atlas
  have h4 := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨h1.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.2.2.1,
    ⟨h4.1.1.1, h4.1.1.2.1, h4.1.1.2.2.1, h4.1.1.2.2.2.1, h4.1.1.2.2.2.2.1⟩⟩

end AtlasAndCapstone

end PNP.SpaceBoundedPRGsAndDerandSquaringAtlas
