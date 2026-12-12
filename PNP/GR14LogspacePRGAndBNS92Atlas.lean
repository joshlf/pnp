/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GR14UnicastAndComposedExtractorCore
import PNP.GR14SpacePRGSeedSqTheorem
import PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore
import PNP.MultipartyNOFAndPRGBNS92Atlas
import PNP.NisanZuckermanRLVsSpacePRG
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.BCP83RLBPLInNC2AndWellEndowedTheorem
import PNP.HeytingFPBinaryBridgeCore
import PNP.HeytingFPBinaryBridge
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Ganor–Raz (`2014`) Space PRG from Communication Lower Bounds (`GR14`)

This atlas synthesizes the three-module formalization of Anat Ganor and Ran Raz,
*"Space Pseudorandom Generators by Communication Complexity Lower Bounds"*
(*APPROX-RANDOM 2014*, LIPIcs 28, pp. 692–703,
`https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.692`), including the self-contained inline
formalization of the Goldreich–Wigderson strong extractor used in Corollary 20 (Oded Goldreich
and Avi Wigderson, *"Tiny Families of Functions with Random Properties: A Quality–Size Trade-off
for Hashing"*, ECCC TR94-002, `https://eccc.weizmann.ac.il/report/1994/002/`). All results are
verified in Lean 4 using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero direct `Mathlib` imports in this synthesis layer.

## Architecture

1. `PNP.GR14UnicastAndComposedExtractorCore`: formalizes composed functions `composedFn` /
   `composedExt`, conservative one-way unicast protocols (`ConservativeUnicastProtocol`),
   average conditional min-entropy (`avgMaxProb`, `HasAvgMinEntropyRat`), the chain rule
   (`gr14_lemma12_avgMinEntropy_chain`), strong-to-average-strong extractor conversion
   (`gr14_lemma14_strong_to_avgStrong`), rational expander smoothing (`gw97_expander_smoothing_sq`),
   the inline Goldreich–Wigderson strong extractor (`gw97ExtractCore`, `gw97PaddedExt`,
   `gw97_core_strong_extractor`, `gw97_padded_strong_extractor`), and the explicit Corollary 20
   parameter regime (`gr14BaseExt`, `gr14_cor20_baseExt_isStrongExtractor`, `gr14_seedH_eq_m`).
2. `PNP.GR14SpacePRGSeedSqTheorem`: proves the PCSE hybrid induction (`gr14_lemma16_pcse_hybrid`),
   the conservative one-way unicast lower bound `L(P) > n - t - k - log₂(1 / δ) - 2`
   (`gr14_theorem17_pcse_unicast_lb_rat`, `gr14_theorem17_pcse_unicast_lb_log`), the
   anti-lexicographic (`colex`) order on `DecKTuple t k` and its equivalence with `max(A Δ B) ∈ B`
   (`colexLt_iff_symmDiff_max_mem`), upward prefix-invariance (`colex_prefix_invariance`), the
   BNS92 subset simulation (`gr14_lemma18_bns_subset_prg`), the conservative unicast PRG bridge
   (`gr14_lemma19_conservative_unicast_prg`), Yao hybrid lifting to `MultiPassBitBP` and `ROBP`
   (`nextBitPRG_implies_distAdvFin_le`, `nextBitPRG_implies_robpFools`), and the explicit
   `O(log² N)`-seed `N^{-c}` space PRG (`gr14PRG`, `gr14_cor20_nextbit_space_prg`,
   `gr14_cor20_strict_stretch`, `gr14_cor20_robp_distinguisher_prg`,
   `gr14_deterministic_logspace_sim`).
3. `PNP.GR14LogspacePRGAndBNS92Atlas` (this module): verifies concrete kernel `decide` witnesses,
   bundles all `GR14` + inline `GW97` theorems with direct repository anchors to `BNS92`, `Nisan92`
   / `NZ96`, `INW94`, and `BCP83` (`GR14LogspacePRGAndBNS92AtlasPackage`), constructs a `Type 0`
   clocked `CorePolyTimeFn` / `BMPolyTimeFn` witness via `corePolyTimeFn_iff_bmPolyTimeFn`, bridges
   Peano-freely to all four complexity barriers, and isolates
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` in the single final capstone
   `gr14_grand_barrier_and_escape_capstone`.
-/

set_option autoImplicit false

namespace PNP.GR14LogspacePRGAndBNS92Atlas

open PNP.GR14UnicastAndComposedExtractorCore
open PNP.GR14SpacePRGSeedSqTheorem
open PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore
open PNP.MultipartyNOFAndPRGBNS92Atlas
open PNP.NisanZuckermanRLVsSpacePRG
open PNP.INW94ROBPAndNetworkFoolingTheorem
open PNP.BCP83RLBPLInNC2AndWellEndowedTheorem

/-! ## Section 1: Concrete Kernel Witnesses & Master GR14 + BNS92/Space-PRG Atlas Package -/

/-- Concrete nonlinear `2`-bit step function used for kernel `decide` witnesses and the `Type 0`
clocked `BinaryMachine` witness of `composedExt`. -/
def gr14ConcreteExtStep (a : Fin 2 → Bool) (x : Fin 1 → Bool) : Fin 2 → Bool :=
  fun i =>
    if i.val = 0 then
      Bool.xor (a ⟨1, by decide⟩) (Bool.and (a ⟨0, by decide⟩) (x ⟨0, by decide⟩))
    else
      Bool.xor (a ⟨0, by decide⟩) (x ⟨0, by decide⟩)

/-- Concrete `1`-bit conservative one-way unicast protocol for `composedExt gr14ConcreteExtStep 2`
where player `0` forwards the suffix bit `xs 1 0` across stage `0 → 1` and player `1` evaluates
`firstBit (pf [msg 0])`, computing `firstBit (composedExt gr14ConcreteExtStep 2 a₀ xs)` exactly. -/
def gr14ConcreteUnicastProto :
    ConservativeUnicastProtocol 2 (Fin 2 → Bool) (Fin 1 → Bool) Bool
      (composedExt gr14ConcreteExtStep 2) where
  msgLen := 1
  send := fun i suf _ _ => fun _ =>
    if h : 0 < 2 - (i.val + 1) then suf ⟨0, h⟩ ⟨0, by decide⟩ else false
  output := fun msg pf =>
    firstBit (by decide : 0 < 2) (pf fun _ _ => msg ⟨0, by decide⟩)

/-- Concrete strictly decreasing `2`-tuple `(2, 1)` in `DecKTuple 4 2`. -/
def concreteTuple21 : DecKTuple 4 2 :=
  ⟨fun i => if i.val = 0 then ⟨2, by decide⟩ else ⟨1, by decide⟩, by decide⟩

/-- Concrete strictly decreasing `2`-tuple `(3, 0)` in `DecKTuple 4 2`. -/
def concreteTuple30 : DecKTuple 4 2 :=
  ⟨fun i => if i.val = 0 then ⟨3, by decide⟩ else ⟨0, by decide⟩, by decide⟩

/-- Concrete strictly decreasing `2`-tuple `(3, 1)` in `DecKTuple 4 2`. -/
def concreteTuple31 : DecKTuple 4 2 :=
  ⟨fun i => if i.val = 0 then ⟨3, by decide⟩ else ⟨1, by decide⟩, by decide⟩

/-- **Concrete Kernel-Checked Witnesses (`concrete_gr14_witnesses`):**
Verifies exact evaluations of:
1. `composedExt gr14ConcreteExtStep 2` and `firstBit` on concrete `2`-party inputs;
2. `gr14ConcreteUnicastProto.eval` agreeing with `firstBit (composedExt ...)` on concrete inputs;
3. Anti-lexicographic (`colex`) ordering `colexLt (2, 1) (3, 0)` and `colexLt (3, 0) (3, 1)` on
   `DecKTuple 4 2`, illustrating why `colex` differs from standard lexicographic order;
4. Explicit `GR14 Corollary 20` parameter identities and strict stretch at `(b, c, c') = (12, 1, 2)`:
   `gr14M 12 1 = 465`, `gr14R 12 1 = 702`, `gr14T0 12 1 = 664`,
   `gr14DiffD 12 1 + 4 * gr14Ell 12 1 = gr14M 12 1`, and
   `gr14PRGSeedLen 12 1 2 = 34161 < 2 ^ 24`. -/
theorem concrete_gr14_witnesses :
    firstBit (by decide : 0 < 2)
      (composedExt gr14ConcreteExtStep 2
        (fun i => if i.val = 0 then true else false)
        (fun j _ => if j.val = 0 then true else true)) = true ∧
    firstBit (by decide : 0 < 2)
      (composedExt gr14ConcreteExtStep 2
        (fun i => if i.val = 0 then true else false)
        (fun j _ => if j.val = 0 then false else true)) = true ∧
    gr14ConcreteUnicastProto.eval (by decide : 0 < 2)
      (fun i => if i.val = 0 then true else false)
      (fun j _ => if j.val = 0 then true else false) =
      firstBit (by decide : 0 < 2)
        (composedExt gr14ConcreteExtStep 2
          (fun i => if i.val = 0 then true else false)
          (fun j _ => if j.val = 0 then true else false)) ∧
    colexLt concreteTuple21 concreteTuple30 ∧
    colexLt concreteTuple30 concreteTuple31 ∧
    gr14M 12 1 = 465 ∧
    gr14R 12 1 = 702 ∧
    gr14T0 12 1 = 664 ∧
    gr14DiffD 12 1 + 4 * gr14Ell 12 1 = gr14M 12 1 ∧
    gr14PRGSeedLen 12 1 2 = 34161 ∧
    gr14PRGSeedLen 12 1 2 < 2 ^ (2 * 12) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Master theorem bundle covering all `GR14` + inline `GW97 §4.2` definitions, lemmas, and main
theorems (`https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2014.692`;
`https://eccc.weizmann.ac.il/report/1994/002/`) anchored directly to the repository's `BNS92`,
`Nisan92`/`NZ96`, `INW94`, and `BCP83` space-bounded pseudorandomness and derandomization modules. -/
structure GR14LogspacePRGAndBNS92AtlasPackage : Prop where
  -- Composed function partial-evaluation identity (`composedFn_partialFnAt_eq`).
  composed_partial_eval : type_of% @composedFn_partialFnAt_eq
  -- Average conditional min-entropy chain rule (`GR14 Lemma 12`).
  avg_min_entropy_chain : type_of% @gr14_lemma12_avgMinEntropy_chain
  -- Strong extractor to average-case strong extractor conversion (`GR14 Lemma 14`).
  strong_to_avg_strong : type_of% @gr14_lemma14_strong_to_avgStrong
  -- Dyadic specialization of `GR14 Lemma 14`.
  strong_to_avg_strong_dyadic : type_of% @gr14_lemma14_dyadic
  -- Rational expander smoothing lemma over `ℚ` (`GW97` / `GZ97` spectral walk).
  expander_smoothing_sq : type_of% @gw97_expander_smoothing_sq
  -- Core inline `GW97` strong extractor (`AGHP` expander step + Toeplitz hash).
  gw97_core_extractor : type_of% @gw97_core_strong_extractor
  -- Padded-seed `GW97` strong extractor (`s_H ≤ m` matching `GR14 Cor 20`).
  gw97_padded_extractor : type_of% @gw97_padded_strong_extractor
  -- Exact Toeplitz seed-length match `d + 4 * ℓ = m` for `GR14 Cor 20`.
  cor20_seed_match : type_of% @gr14_seedH_eq_m
  -- Explicit `GR14 Cor 20` base strong extractor (`gr14BaseExt`).
  cor20_base_extractor : type_of% @gr14_cor20_baseExt_isStrongExtractor
  -- PCSE hybrid induction bound (`GR14 Lemma 16`).
  pcse_hybrid_lemma16 : type_of% @gr14_lemma16_pcse_hybrid
  -- Rational conservative one-way unicast lower bound (`GR14 Theorem 17`).
  unicast_lb_rat_thm17 : type_of% @gr14_theorem17_pcse_unicast_lb_rat
  -- Logarithmic conservative one-way unicast lower bound `L(P) > n - t - k - log₂(1/δ) - 2`.
  unicast_lb_log_thm17 : type_of% @gr14_theorem17_pcse_unicast_lb_log
  -- Exact equivalence of `colexLt` with symmetric-difference maximum membership `max(A Δ B) ∈ B`.
  colex_symmDiff_equiv : type_of% @colexLt_iff_symmDiff_max_mem
  -- Upward prefix invariance of anti-lexicographic (`colex`) order (`GR14 §4`).
  colex_prefix_inv : type_of% @colex_prefix_invariance
  -- BNS92 subset-PRG NOF-to-space simulation (`GR14 Lemma 18`, `Appendix A`).
  bns_subset_prg_lemma18 : type_of% @gr14_lemma18_bns_subset_prg
  -- Conservative one-way unicast to Definition-8 next-bit space PRG (`GR14 Lemma 19`).
  conservative_unicast_prg_lemma19 : type_of% @gr14_lemma19_conservative_unicast_prg
  -- Definition-8 next-bit space PRG lifts to `MultiPassBitBP` distinguishing advantage.
  nextbit_to_distAdvFin : type_of% @nextBitPRG_implies_distAdvFin_le
  -- Definition-8 next-bit space PRG lifts to `ROBP` fooling (`robpFools`).
  nextbit_to_robpFools : type_of% @nextBitPRG_implies_robpFools
  -- Explicit `O(log² N)`-seed `N^{-c}` Definition-8 next-bit space PRG (`GR14 Corollary 20`).
  cor20_nextbit_space_prg : type_of% @gr14_cor20_nextbit_space_prg
  -- Verified strict polynomial stretch `gr14PRGSeedLen < N^{c'} ≤ gr14PRGOutLen` (`b ≥ 12`).
  cor20_strict_stretch : type_of% @gr14_cor20_strict_stretch
  -- Explicit Definition-7 `ROBP` / `MultiPassBitBP` distinguishing security (`gr14TruncPRG`).
  cor20_robp_distinguisher_prg : type_of% @gr14_cor20_robp_distinguisher_prg
  -- Deterministic `O(log² N)`-space derandomization via `gr14TruncPRG` seed enumeration.
  cor20_deterministic_logspace_sim : type_of% @gr14_deterministic_logspace_sim
  -- Anchor: `BNS92` `ObliviousBP` time-space trade-off (`bns_bp_timespace_lower_bound`).
  bns92_oblivious_bp_lb : type_of% @bns_bp_timespace_lower_bound
  -- Anchor: `BNS92` `bnsPRG` `t`-pass fooling bound (`bns92_prg_fools_t_pass_bp`).
  bns92_t_pass_prg : type_of% @bns92_prg_fools_t_pass_bp
  -- Anchor: `BNS92` `bnsPRG` nontrivial stretch existence (`bns92_prg_nontrivial_stretch_exists`).
  bns92_nontrivial_stretch : type_of% @bns92_prg_nontrivial_stretch_exists
  -- Anchor: `BNS92` PRG in `Nisan91AC0DesignCore.distAdv`.
  bns92_nisan_distAdv : type_of% @bns92_prg_fools_t_pass_bp_in_nisan_distAdv
  -- Anchor: `BNS92` + `CKS81` alternation time-space bridge.
  bns92_cks_bridge : type_of% @bns92_cks_alternation_timespace_bridge
  -- Anchor: `Nisan92` explicit `O(S log R)`-seed `nisanPRG` parameterization.
  nisan92_explicit_prg : type_of% @nisanPRG_explicit_param
  -- Anchor: `Nisan–Zuckerman96` linear-seed polynomial-stretch `nzPRG`.
  nz96_poly_stretch_prg : type_of% @nzPRG_poly_stretch
  -- Anchor: `Nisan92` deterministic `O((S + log R) log R)`-space simulation.
  nisan92_det_space_sim : type_of% @nisan_deterministic_space_sim
  -- Anchor: `INW94` explicit `ROBP` fooling with `inwSeedBits`.
  inw94_explicit_robp : type_of% @inw94_fools_robp_explicit
  -- Anchor: `INW94` `O(log² n)` seed-length bound (`inwSeedBits_le_sq`).
  inw94_seed_sq : type_of% @inwSeedBits_le_sq
  -- Anchor: `BCP83` `L ⊆ RL ⊆ BPL ⊆ PL ⊆ NC²` inclusion chain.
  bcp83_space_nc2_chain : type_of% @bcp83_rl_bpl_pl_in_nc2

/-- Canonical inhabited witness of `GR14LogspacePRGAndBNS92AtlasPackage` verified using only
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem gr14_logspace_prg_grand_atlas : GR14LogspacePRGAndBNS92AtlasPackage where
  composed_partial_eval := @composedFn_partialFnAt_eq
  avg_min_entropy_chain := @gr14_lemma12_avgMinEntropy_chain
  strong_to_avg_strong := @gr14_lemma14_strong_to_avgStrong
  strong_to_avg_strong_dyadic := @gr14_lemma14_dyadic
  expander_smoothing_sq := @gw97_expander_smoothing_sq
  gw97_core_extractor := @gw97_core_strong_extractor
  gw97_padded_extractor := @gw97_padded_strong_extractor
  cor20_seed_match := @gr14_seedH_eq_m
  cor20_base_extractor := @gr14_cor20_baseExt_isStrongExtractor
  pcse_hybrid_lemma16 := @gr14_lemma16_pcse_hybrid
  unicast_lb_rat_thm17 := @gr14_theorem17_pcse_unicast_lb_rat
  unicast_lb_log_thm17 := @gr14_theorem17_pcse_unicast_lb_log
  colex_symmDiff_equiv := @colexLt_iff_symmDiff_max_mem
  colex_prefix_inv := @colex_prefix_invariance
  bns_subset_prg_lemma18 := @gr14_lemma18_bns_subset_prg
  conservative_unicast_prg_lemma19 := @gr14_lemma19_conservative_unicast_prg
  nextbit_to_distAdvFin := @nextBitPRG_implies_distAdvFin_le
  nextbit_to_robpFools := @nextBitPRG_implies_robpFools
  cor20_nextbit_space_prg := @gr14_cor20_nextbit_space_prg
  cor20_strict_stretch := @gr14_cor20_strict_stretch
  cor20_robp_distinguisher_prg := @gr14_cor20_robp_distinguisher_prg
  cor20_deterministic_logspace_sim := @gr14_deterministic_logspace_sim
  bns92_oblivious_bp_lb := @bns_bp_timespace_lower_bound
  bns92_t_pass_prg := @bns92_prg_fools_t_pass_bp
  bns92_nontrivial_stretch := @bns92_prg_nontrivial_stretch_exists
  bns92_nisan_distAdv := @bns92_prg_fools_t_pass_bp_in_nisan_distAdv
  bns92_cks_bridge := @bns92_cks_alternation_timespace_bridge
  nisan92_explicit_prg := @nisanPRG_explicit_param
  nz96_poly_stretch_prg := @nzPRG_poly_stretch
  nisan92_det_space_sim := @nisan_deterministic_space_sim
  inw94_explicit_robp := @inw94_fools_robp_explicit
  inw94_seed_sq := @inwSeedBits_le_sq
  bcp83_space_nc2_chain := @bcp83_rl_bpl_pl_in_nc2

/-! ## Section 2: `Type 0` Clocked `BinaryMachine` Witness & Peano-Free Four-Barrier Bridge -/

-- Extract the `k`-th bit window (`[]`, `[false]`, or `[true]`) using `core_headBit`/`core_tailW`.
private def wordBitWindow :
    Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

-- Decode a 4-bit index `acc ∈ [0, 15]` into `(a₀, xs)` and evaluate the first bit of the
-- `2`-party composed function `composedExt gr14ConcreteExtStep 2 a₀ xs`.
private def composed2x1Code (acc : Nat) : Bool :=
  let a0 : Bool := decide ((acc / 8) % 2 = 1)
  let a1 : Bool := decide ((acc / 4) % 2 = 1)
  let x0 : Bool := decide ((acc / 2) % 2 = 1)
  let x1 : Bool := decide (acc % 2 = 1)
  firstBit (by decide : 0 < 2)
    (composedExt gr14ConcreteExtStep 2
      (fun i => if i.val = 0 then a0 else a1)
      (fun j _ => if j.val = 0 then x0 else x1))

-- Bounded 4-bit decision tree compiled via pure `CorePolyTimeFn` combinators (`core_iteBool`).
private def composed2x1Tree (idx rem acc : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => composed2x1Code acc
  | r + 1 =>
      if wordBitBool idx w then composed2x1Tree (idx + 1) r (2 * acc + 1) w
      else composed2x1Tree (idx + 1) r (2 * acc) w

private theorem core_composed2x1Tree (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [composed2x1Tree idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [composed2x1Code acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [composed2x1Tree]
          cases wordBitBool idx w <;> rfl

/-- Constructive `Type 0` Boolean decider evaluating
`firstBit (composedExt gr14ConcreteExtStep 2 a₀ xs)` on 4-bit binary words
`[a₀ 0, a₀ 1, xs 0 0, xs 1 0]`. -/
def gr14Composed2x1_Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  composed2x1Tree 0 4 0 w

private theorem gr14Composed2x1_Word_eq_bits (a0 a1 x0 x1 : Bool) :
    gr14Composed2x1_Word [a0, a1, x0, x1] =
      firstBit (by decide : 0 < 2)
        (composedExt gr14ConcreteExtStep 2
          (fun i => if i.val = 0 then a0 else a1)
          (fun j _ => if j.val = 0 then x0 else x1)) := by
  revert a0 a1 x0 x1
  decide

/-- Exact semantic agreement between `gr14Composed2x1_Word` on 4-bit words and
`firstBit (composedExt gr14ConcreteExtStep 2 a₀ xs)` across all `16` two-party inputs. -/
theorem gr14Composed2x1_Word_eq_composedExt (a₀ : Fin 2 → Bool) (xs : Fin 2 → Fin 1 → Bool) :
    gr14Composed2x1_Word
      [a₀ ⟨0, by decide⟩, a₀ ⟨1, by decide⟩, xs ⟨0, by decide⟩ ⟨0, by decide⟩,
        xs ⟨1, by decide⟩ ⟨0, by decide⟩] =
      firstBit (by decide : 0 < 2) (composedExt gr14ConcreteExtStep 2 a₀ xs) := by
  have ha : a₀ = fun i => if i.val = 0 then a₀ ⟨0, by decide⟩ else a₀ ⟨1, by decide⟩ := by
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  have hxs : xs = fun j _ =>
      if j.val = 0 then xs ⟨0, by decide⟩ ⟨0, by decide⟩ else xs ⟨1, by decide⟩ ⟨0, by decide⟩ := by
    funext j u
    match j, u with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩ => rfl
  rw [gr14Composed2x1_Word_eq_bits, ← ha, ← hxs]

/-- `gr14Composed2x1_Word` lies in `CorePolyTimeFn`, `BMPolyTimeFn` (via
`HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn`), and `PolyTimeFn`. -/
theorem gr14Composed2x1_Word_clocked_polytime :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [gr14Composed2x1_Word w]) ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [gr14Composed2x1_Word w]) ∧
    PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [gr14Composed2x1_Word w]) := by
  have hcore : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [gr14Composed2x1_Word w]) :=
    core_composed2x1Tree 0 4 0
  have hbm : PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [gr14Composed2x1_Word w]) :=
    (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp hcore
  exact ⟨hcore, hbm, hcore.toPolyTimeFn⟩

/-- **Unconditional `GR14` + `Type 0` Clocked Witness + Peano-Free Four-Barrier Bridge:**
Unites `GR14LogspacePRGAndBNS92AtlasPackage`, the clocked `Type 0` `BMPolyTimeFn` witness for
`composedExt gr14ConcreteExtStep 2`, all four Peano-free barrier theorems (Natural Proofs,
Algebrization, Indirect-Diagonalization Time-Space Ceiling, and Williams/Pich Bounded Arithmetic),
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`, and
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` without requiring
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem gr14_type0_and_peano_free_barriers_bridge :
    GR14LogspacePRGAndBNS92AtlasPackage ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [gr14Composed2x1_Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [gr14Composed2x1_Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [gr14Composed2x1_Word w]) ∧
      (∀ (a₀ : Fin 2 → Bool) (xs : Fin 2 → Fin 1 → Bool),
        gr14Composed2x1_Word
          [a₀ ⟨0, by decide⟩, a₀ ⟨1, by decide⟩, xs ⟨0, by decide⟩ ⟨0, by decide⟩,
            xs ⟨1, by decide⟩ ⟨0, by decide⟩] =
          firstBit (by decide : 0 < 2) (composedExt gr14ConcreteExtStep 2 a₀ xs))) ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound ∧
    type_of% @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier ∧
    type_of% @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨gr14_logspace_prg_grand_atlas,
   ⟨gr14Composed2x1_Word_clocked_polytime.1, gr14Composed2x1_Word_clocked_polytime.2.1,
    gr14Composed2x1_Word_clocked_polytime.2.2, gr14Composed2x1_Word_eq_composedExt⟩,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound,
   @PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier,
   @PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 3: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`gr14_grand_barrier_and_escape_capstone`):**
Combines the unconditional `GR14` + inline `GW97` space-PRG grand atlas (`GR14`, `BNS92`,
`Nisan92`/`NZ96`, `INW94`, and `BCP83`) with `bns92_grand_barrier_bridge` and the repository's
four-barrier and escape-route synthesis (`four_barrier_and_escape_route_synthesis`).
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this
single final capstone theorem. -/
theorem gr14_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    GR14LogspacePRGAndBNS92AtlasPackage ∧
    type_of% @PNP.MultipartyNOFAndPRGBNS92Atlas.bns92_grand_barrier_bridge ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨gr14_logspace_prg_grand_atlas,
   @PNP.MultipartyNOFAndPRGBNS92Atlas.bns92_grand_barrier_bridge,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.GR14LogspacePRGAndBNS92Atlas
