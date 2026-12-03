/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.Depth3TC0AndPRFFrontier
import PNP.HardnessVsRandomnessNW
import PNP.SpaceBoundedPRGNisanZuckermanAtlas
import PNP.MZ13RegularPTFAndInvarianceCore
import PNP.MZ13DecisionTreeRegularityCore
import PNP.MZ13PRGForPTFTheorem

/-!
# Meka–Zuckerman (`2013`) PTF Pseudorandomness Atlas (`PNP.PTFPseudorandomnessMZ13Atlas`)

This capstone module unifies the 4-module formalization of Raghu Meka and David Zuckerman
(*Pseudorandom Generators for Polynomial Threshold Functions*, *SIAM J. Comput.*
42(3):1275–1301, 2013, `doi:10.1137/100811623`; preliminary *STOC 2010*,
`doi:10.1145/1806689.1806749`) across `PNP.MZ13RegularPTFAndInvarianceCore`,
`PNP.MZ13DecisionTreeRegularityCore`, and `PNP.MZ13PRGForPTFTheorem`, and builds explicit
verified bridges into five published `PNP` modules:

1. **`PNP.ThresholdAndNaturalProofsFrontier` (`LTFGate` ↔ `Halfspace` Bridge):**
   - Translates arbitrary integer-weighted Boolean `{0, 1}` threshold gates
     `ThresholdAndNaturalProofsFrontier.LTFGate n` into `{-1, +1}` `Halfspace n` via
     `ltfGateToHalfspace` (`ltfGateToHalfspace_eval_eq`).
   - Proves **`mz13_prg_fools_ltfGate`**: the oblivious generator
     `mzPRG n (mzHalfspaceHashBits ε) 5` `ε`-fools **every** `LTFGate n` regardless of its `L¹`
     weight sum `g.weightSum` (even exponentially large weights!).
   - Contrasts this weight-independent depth-1 pseudorandomness with the weight-sensitive depth-2
     `MAJ ∘ LTF` lower bound `ip2_depth2_tc0_exp_lower_bound` (`ltf_depth1_prg_vs_depth2_weight_barrier`).
2. **`PNP.Depth3TC0AndPRFFrontier` (Depth-1 Unconditional PRG vs. Depth-3 `TC^0` Natural-Proofs
   Barrier):**
   - Unites unconditional depth-1 `LTFGate` fooling (`mz13_prg_fools_ltfGate`) and bounded-independence
     sharpness (`twoWise_fails_to_fool_halfspaces`, `threeWise_fails_to_fool_degree2_ptf`) with
     the depth-3 `TC^0` Razborov–Rudich natural-proofs barrier
     (`Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_under_prf`) and the discrepancy
     barrier (`ThresholdAndNaturalProofsFrontier.discrepancy_razborov_rudich_barrier`) in
     `depth1_ptf_prg_vs_depth3_tc0_prf_barrier`.
3. **`PNP.HardnessVsRandomnessNW` (`DistinguishesWithInvAdv` Bridge):**
   - Proves the exact real-valued bridge `distinguishGap_eq_abs_probEventR_sub` relating
     `HardnessVsRandomnessNW.distinguishGap` to `|probEventR (mapDist G U_d) D - probEventR U_m D|`
     for arbitrary Boolean distinguishers `D : (Fin m → Bool) → Bool`.
   - Proves **`mz13_prg_not_distinguished_nw_halfspace`**, **`mz13_prg_not_distinguished_nw_ltfGate`**,
     and **`mz13_prg_not_distinguished_nw_regular_ptf`**, certifying that no `Halfspace n`, no
     `LTFGate n`, and no suitably regular degree-`d` `PTF n d` distinguishes `mzPRG` in the
     Nisan–Wigderson `DistinguishesWithInvAdv` interface.
4. **`PNP.NisanZuckermanExtractorCore` & `PNP.SpaceBoundedPRGNisanZuckermanAtlas` (Shared
   Finite-Distribution & Finite-Field `k`-Wise Uniformity + ROBP vs. PTF PRG Contrast):**
   - Packages the shared `NisanZuckermanExtractorCore.Dist` (`FinDist`) and algebraic `k`-wise
     polynomial uniformity foundation (`kWisePolyHash_uniform_on_tuples` over `ZMod p` alongside
     `kWisePolyF_uniform_on_tuples` over `GaloisField 2 m`) together with the space-bounded ROBP
     generator (`nzPRG_poly_stretch`, `robpFools_not_distinguishesWithInvAdv`) vs. the PTF/halfspace
     generator (`mz13_prg_fools_halfspaces`, `mz13_prg_not_distinguished_nw_halfspace`) in
     `nisan_zuckerman_robp_vs_meka_zuckerman_ptf_prg`.
5. **Unified Capstone (`ptf_pseudorandomness_mz13_atlas`):**
   - Aggregates all four pillars (`mz13_invariance_and_anticonc_pillar`,
     `mz13_regularity_and_decision_tree_pillar`, `mz13_prg_and_sharpness_pillar`, and
     `mz13_published_bridges_pillar`) into one verified statement.

## Scope & Honest Technical Notes
- **Seed length (`mzPRG`):** Our explicit bit-string generator `mzPRG n t k` uses `L = 2^t`
  independent `k`-wise independent `GaloisField 2 (mzBitWidth n)` bucket seeds together with a
  pairwise-independent `GF(2)` linear bucket hash, giving exact seed length
  `mzSeedLen n t k = (t + k * 2^t) * max 1 (Nat.clog 2 n)`. For arbitrary halfspaces (`k = 5`,
  `t = mzHalfspaceHashBits ε`), the seed length is `O_ε(log n)` (explicitly polynomial in `1/ε`
  times `max 1 (Nat.clog 2 n)`). Meka and Zuckerman (2013) further compress the `L` independent
  bucket seeds via Nisan's space-bounded PRG to obtain `O(log n · log(1/ε) + log^2(1/ε))` for
  halfspaces; that secondary Nisan-compression step is noted explicitly rather than asserted as
  achieved by `mzPRG` directly.
- **Anti-concentration (`d = 1` vs. general degree `d`):**
  - For linear threshold functions (`d = 1`), EVERY ingredient is proved completely unconditionally
    with zero measure theory and zero external axioms: both regular-form anti-concentration
    (`regular_linForm_anticonc`, proved via quantized binomial Lindeberg comparison and Sperner's
    central binomial bound) and non-regular head anti-concentration (`littlewood_offord_anticonc`,
    proved via Erdős–Littlewood–Offord and Sperner's antichain theorem).
  - For general degree `d ≥ 2`, smooth-test Lindeberg invariance
    (`lindeberg_block_poly_degree_d`, `mz13_prg_fools_regular_poly_smooth`), Bonami fourth-moment
    hypercontractivity (`bonami_fourth_moment_le`), and the DSTW regularity-tree potential drop
    (`poly_dstw_regularity_tree`) are proved unconditionally; sharp PTF fooling
    (`mz13_prg_fools_regular_ptfs` and `mz13_prg_fools_regular_ptfs_carbery_wright`) takes an
    explicit uniform anti-concentration modulus (Carbery–Wright hypothesis) on `f.p`.
- **Subsequent refinements out of scope:** Daniel Kane's later improvements achieving optimal
  `O_d(log(n / ε))` seed length and `2^{O(d)}` degree dependence for degree-`d` PTFs are outside
  the scope of this Meka–Zuckerman (`2013`) formalization.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PTFPseudorandomnessMZ13Atlas

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.Depth3TC0AndPRFFrontier
open PNP.HardnessVsRandomnessNW
open PNP.SpaceBoundedPRGNisanZuckermanAtlas
open PNP.MZ13RegularPTFAndInvarianceCore
open PNP.MZ13DecisionTreeRegularityCore
open PNP.MZ13PRGForPTFTheorem

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: `ThresholdAndNaturalProofsFrontier.LTFGate` ↔ `Halfspace` Bridge -/

section LTFGateBridge

private theorem intSum_cast_eq_list_sum {α : Type} (l : List α) (f : α → Int) :
    ((intSum l f : Int) : ℝ) = (l.map (fun a => (f a : ℝ))).sum := by
  induction l with
  | nil => simp [intSum]
  | cons a as ih =>
      simp only [intSum_cons, Int.cast_add, List.map_cons, List.sum_cons, ih]

private theorem intSum_finRange_cast {n : Nat} (f : Fin n → Int) :
    ((intSum (List.finRange n) f : Int) : ℝ) = ∑ i : Fin n, (f i : ℝ) := by
  rw [intSum_cast_eq_list_sum, ← Fin.sum_univ_def]

/-- Translates a `{0, 1}`-encoded integer linear threshold gate
`g : ThresholdAndNaturalProofsFrontier.LTFGate n` into an equivalent `{-1, +1}`-encoded
`Halfspace n` via `(if b then 1 else 0) = (1 + pm b) / 2`. -/
def ltfGateToHalfspace {n : Nat} (g : LTFGate n) : Halfspace n where
  w i := (g.weights i : ℝ)
  θ := 2 * (g.threshold : ℝ) - ∑ i : Fin n, (g.weights i : ℝ)

/-- Exact extensional equivalence between `ltfGateToHalfspace g` and `g : LTFGate n` on every
Boolean input `x : Fin n → Bool`. -/
theorem ltfGateToHalfspace_eval_eq {n : Nat} (g : LTFGate n) (x : Fin n → Bool) :
    (ltfGateToHalfspace g).eval x = g.eval x := by
  unfold Halfspace.eval Halfspace.linForm ltfGateToHalfspace LTFGate.eval LTFGate.weightedSum
  dsimp only
  have hsum : 2 * ((intSum (List.finRange n) (fun i => if x i then g.weights i else 0) : Int) : ℝ) =
      (∑ i : Fin n, (g.weights i : ℝ)) + ∑ i : Fin n, (g.weights i : ℝ) * pm (x i) := by
    rw [intSum_finRange_cast, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i
    · simp [pm]
    · simp [pm]; ring
  have hiff : (2 * (g.threshold : ℝ) - ∑ i : Fin n, (g.weights i : ℝ) ≤
        ∑ i : Fin n, (g.weights i : ℝ) * pm (x i)) ↔
      (g.threshold ≤ intSum (List.finRange n) (fun i => if x i then g.weights i else 0)) := by
    have hcast : (g.threshold ≤ intSum (List.finRange n) (fun i => if x i then g.weights i else 0)) ↔
        ((g.threshold : ℝ) ≤ ((intSum (List.finRange n) (fun i => if x i then g.weights i else 0) : Int) : ℝ)) := by
      exact_mod_cast Iff.rfl
    rw [hcast]
    constructor <;> intro h <;> linarith
  by_cases hc : g.threshold ≤ intSum (List.finRange n) (fun i => if x i then g.weights i else 0)
  · rw [decide_eq_true (hiff.mpr hc), decide_eq_true hc]
  · rw [decide_eq_false (mt hiff.mp hc), decide_eq_false hc]

/-- **Unconditional Weight-Independent PRG Fooling for Published `LTFGate`s
(`mz13_prg_fools_ltfGate`):**
For EVERY `n : Nat`, EVERY `0 < ε ≤ 1`, and EVERY integer-weighted threshold gate
`g : ThresholdAndNaturalProofsFrontier.LTFGate n` (with arbitrary `g.weightSum`), the single
oblivious generator `mzPRG n (mzHalfspaceHashBits ε) 5` `ε`-fools `g.eval`. -/
theorem mz13_prg_fools_ltfGate (n : Nat) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (g : LTFGate n) :
    let t := mzHalfspaceHashBits ε
    |probEventR (mzDist n t 5) g.eval - probEventR (unifDist (Fin n → Bool)) g.eval| ≤ ε := by
  have heq : (ltfGateToHalfspace g).eval = g.eval := funext (ltfGateToHalfspace_eval_eq g)
  rw [← heq]
  exact mz13_prg_fools_halfspaces n hε0 hε1 (ltfGateToHalfspace g)

/-- **Depth-1 Weight-Independent PRG vs. Depth-2 Weight-Sensitive `IP_2` Lower Bound:**
Contrasts `mz13_prg_fools_ltfGate` (which fools EVERY single `LTFGate n` independently of its
`L¹` weight sum `g.weightSum`) against `ip2_depth2_tc0_exp_lower_bound` (where depth-2
`MAJ ∘ LTF` lower bounds for `IP_2` scale explicitly with `2 * W + 1`). -/
theorem ltf_depth1_prg_vs_depth2_weight_barrier :
    (∀ (n : Nat) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ g : LTFGate n,
      |probEventR (mzDist n (mzHalfspaceHashBits ε) 5) g.eval -
        probEventR (unifDist (Fin n → Bool)) g.eval| ≤ ε) ∧
    (∀ (n W : Nat) (C : Depth2MAJLTFCircuit (2 * n)),
      (∀ g ∈ C.gates, g.weightSum ≤ W) →
      (∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, ∀ y ∈ ConstructiveKarpLipton.wordsOfLen n,
        C.eval (x ++ y) = ip2 x y) →
      2 ^ n ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 ∧
      2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) :=
  ⟨fun n {_} hε0 hε1 g => mz13_prg_fools_ltfGate n hε0 hε1 g, ip2_depth2_tc0_exp_lower_bound⟩

end LTFGateBridge

/-! ## Section 2: Depth-1 Unconditional PRG vs. Depth-3 `TC^0` Natural-Proofs Barrier -/

section Depth3TC0Contrast

/-- **Depth-1 Unconditional PTF Pseudorandomness vs. Depth-3 `TC^0` Natural-Proofs Barrier:**
Unites:
1. Unconditional oblivious PRG fooling of ALL depth-1 `LTFGate`s (`mz13_prg_fools_ltfGate`),
2. Bounded-independence sharpness (`twoWise_fails_to_fool_halfspaces`,
   `threeWise_fails_to_fool_degree2_ptf`),
3. The depth-3 `TC^0` Razborov–Rudich natural-proofs barrier under `TC0Depth3PRF`
   (`no_natural_proof_against_depth3_tc0_under_prf`), and
4. The discrepancy natural-proofs barrier (`discrepancy_razborov_rudich_barrier`). -/
theorem depth1_ptf_prg_vs_depth3_tc0_prf_barrier :
    (∀ (n : Nat) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ g : LTFGate n,
      |probEventR (mzDist n (mzHalfspaceHashBits ε) 5) g.eval -
        probEventR (unifDist (Fin n → Bool)) g.eval| ≤ ε) ∧
    (∃ D : FinDist (Fin 3 → Bool), KWiseIndep D 2 ∧
      |probEventR D (majorityHalfspace 3).eval -
        probEventR (unifDist (Fin 3 → Bool)) (majorityHalfspace 3).eval| = 1 / 4) ∧
    (∃ D : FinDist (Fin 4 → Bool), KWiseIndep D 3 ∧
      |probEventR D deg2Counterexample4.eval -
        probEventR (unifDist (Fin 4 → Bool)) deg2Counterexample4.eval| = 1 / 4) ∧
    (∀ {A k : Nat} {invDenom : Nat → Nat}, TC0Depth3PRF A k invDenom →
      ∀ (P : NaturalProofsBarrier.TruthTableProperty),
      ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
         NaturalProofsBarrier.LargeDensity P invDenom ∧
         UsefulAgainstDepth3TC0 P A k)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      NaturalProofsBarrier.LargeDensity highDiscrepancyProp (fun _ => 2) ∧
      NaturalProofsBarrier.UsefulAgainstBitSize highDiscrepancyProp (fun m => m + m / 4)) :=
  ⟨fun n {_} hε0 hε1 g => mz13_prg_fools_ltfGate n hε0 hε1 g,
   twoWise_fails_to_fool_halfspaces,
   threeWise_fails_to_fool_degree2_ptf,
   fun F P => (no_natural_proof_against_depth3_tc0_under_prf F P).1,
   fun S hS => let h := discrepancy_razborov_rudich_barrier S hS; ⟨h.1, h.2.1⟩⟩

end Depth3TC0Contrast

/-! ## Section 3: `HardnessVsRandomnessNW.DistinguishesWithInvAdv` Bridge -/

section NWDistinguisherBridge

private theorem list_filter_allFinVecs_card_mz (n : Nat) (P : (Fin n → Bool) → Bool) :
    ((HardnessVsRandomnessNW.allFinVecs n).filter P).length =
      ∑ v : Fin n → Bool, if P v = true then 1 else 0 := by
  classical
  have hnd : ((HardnessVsRandomnessNW.allFinVecs n).filter P).Nodup :=
    (HardnessVsRandomnessNW.allFinVecs_nodup n).filter P
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : ((HardnessVsRandomnessNW.allFinVecs n).filter P).toFinset =
      Finset.univ.filter (fun v : Fin n → Bool => P v = true) := by
    ext v
    simp [HardnessVsRandomnessNW.mem_allFinVecs]
  rw [hset, Finset.card_filter]

private theorem probEvent_unif_finVec_mz {n : Nat} (P : (Fin n → Bool) → Bool) :
    probEvent (unifDist (Fin n → Bool)) P =
      (((HardnessVsRandomnessNW.allFinVecs n).filter P).length : ℚ) / (2 : ℚ) ^ n := by
  unfold probEvent
  have hcard : (Fintype.card (Fin n → Bool) : ℚ) = (2 : ℚ) ^ n := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  simp only [unifDist_apply, hcard, list_filter_allFinVecs_card_mz, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

/-- **Exact Bridge Between `HardnessVsRandomnessNW.distinguishGap` and `probEventR` Advantage:**
For any generator `G : (Fin d → Bool) → (Fin m → Bool)` and any Boolean distinguisher
`D : (Fin m → Bool) → Bool`:
`(distinguishGap d m G D : ℝ) / (2^d * 2^m) = |probEventR (mapDist G U_d) D - probEventR U_m D|`. -/
theorem distinguishGap_eq_abs_probEventR_sub {d m : Nat}
    (G : (Fin d → Bool) → (Fin m → Bool)) (D : (Fin m → Bool) → Bool) :
    (HardnessVsRandomnessNW.distinguishGap d m G D : ℝ) / ((2 : ℝ) ^ d * (2 : ℝ) ^ m) =
      |probEventR (mapDist G (unifDist (Fin d → Bool))) D -
        probEventR (unifDist (Fin m → Bool)) D| := by
  have hg : probEvent (mapDist G (unifDist (Fin d → Bool))) D =
      (HardnessVsRandomnessNW.genAcceptCount d m G D : ℚ) / (2 : ℚ) ^ d := by
    rw [probEvent_mapDist]
    exact probEvent_unif_finVec_mz (fun z => D (G z))
  have hu : probEvent (unifDist (Fin m → Bool)) D =
      (HardnessVsRandomnessNW.acceptCount m D : ℚ) / (2 : ℚ) ^ m :=
    probEvent_unif_finVec_mz D
  have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hgap : (HardnessVsRandomnessNW.distinguishGap d m G D : ℝ) =
      |(HardnessVsRandomnessNW.genAcceptCount d m G D : ℝ) * (2 : ℝ) ^ m -
        (HardnessVsRandomnessNW.acceptCount m D : ℝ) * (2 : ℝ) ^ d| := by
    dsimp only [HardnessVsRandomnessNW.distinguishGap]
    split_ifs with hle
    · have hle_r : (HardnessVsRandomnessNW.acceptCount m D : ℝ) * (2 : ℝ) ^ d ≤
          (HardnessVsRandomnessNW.genAcceptCount d m G D : ℝ) * (2 : ℝ) ^ m := by
        exact_mod_cast hle
      rw [Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr hle_r)]
      push_cast; rfl
    · have hgt : HardnessVsRandomnessNW.genAcceptCount d m G D * 2 ^ m ≤
          HardnessVsRandomnessNW.acceptCount m D * 2 ^ d := Nat.le_of_not_ge hle
      have hgt_r : (HardnessVsRandomnessNW.genAcceptCount d m G D : ℝ) * (2 : ℝ) ^ m ≤
          (HardnessVsRandomnessNW.acceptCount m D : ℝ) * (2 : ℝ) ^ d := by
        exact_mod_cast hgt
      rw [Nat.cast_sub hgt, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt_r)]
      push_cast; rfl
  unfold probEventR
  rw [hg, hu, hgap]
  push_cast
  have hsub : (HardnessVsRandomnessNW.genAcceptCount d m G D : ℝ) / (2 : ℝ) ^ d -
      (HardnessVsRandomnessNW.acceptCount m D : ℝ) / (2 : ℝ) ^ m =
      ((HardnessVsRandomnessNW.genAcceptCount d m G D : ℝ) * (2 : ℝ) ^ m -
        (HardnessVsRandomnessNW.acceptCount m D : ℝ) * (2 : ℝ) ^ d) /
      ((2 : ℝ) ^ d * (2 : ℝ) ^ m) := by
    field_simp [h2d, h2m]
  rw [hsub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ d * (2 : ℝ) ^ m)]

/-- Generic conversion: if `|probEventR (mapDist G U_d) D - probEventR U_m D| ≤ ε` and
`ε * invEps < 1`, then `¬ DistinguishesWithInvAdv d m G D invEps`. -/
theorem not_distinguishesWithInvAdv_of_probEventR_le {d m invEps : Nat} {ε : ℝ}
    {G : (Fin d → Bool) → (Fin m → Bool)} {D : (Fin m → Bool) → Bool}
    (hfool : |probEventR (mapDist G (unifDist (Fin d → Bool))) D -
      probEventR (unifDist (Fin m → Bool)) D| ≤ ε)
    (hinv : ε * (invEps : ℝ) < 1) :
    ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv d m G D invEps := by
  intro hdist
  dsimp only [HardnessVsRandomnessNW.DistinguishesWithInvAdv] at hdist
  have hdist_r : (2 : ℝ) ^ d * (2 : ℝ) ^ m ≤
      (invEps : ℝ) * (HardnessVsRandomnessNW.distinguishGap d m G D : ℝ) := by
    exact_mod_cast hdist
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d * (2 : ℝ) ^ m := by positivity
  have hdiv : (1 : ℝ) ≤ (invEps : ℝ) *
      ((HardnessVsRandomnessNW.distinguishGap d m G D : ℝ) / ((2 : ℝ) ^ d * (2 : ℝ) ^ m)) := by
    calc
      (1 : ℝ) = ((2 : ℝ) ^ d * (2 : ℝ) ^ m) / ((2 : ℝ) ^ d * (2 : ℝ) ^ m) :=
        (div_self (ne_of_gt hpos)).symm
      _ ≤ ((invEps : ℝ) * (HardnessVsRandomnessNW.distinguishGap d m G D : ℝ)) /
            ((2 : ℝ) ^ d * (2 : ℝ) ^ m) := div_le_div_of_nonneg_right hdist_r (le_of_lt hpos)
      _ = (invEps : ℝ) * ((HardnessVsRandomnessNW.distinguishGap d m G D : ℝ) /
            ((2 : ℝ) ^ d * (2 : ℝ) ^ m)) := by ring
  rw [distinguishGap_eq_abs_probEventR_sub G D] at hdiv
  have hle : (invEps : ℝ) *
      |probEventR (mapDist G (unifDist (Fin d → Bool))) D -
        probEventR (unifDist (Fin m → Bool)) D| ≤ (invEps : ℝ) * ε :=
    mul_le_mul_of_nonneg_left hfool (Nat.cast_nonneg invEps)
  linarith

/-- **No Halfspace Distinguishes `mzPRG` (`mz13_prg_not_distinguished_nw_halfspace`):**
For every `n : Nat` and `1 ≤ invEps`, setting `ε = 1 / (2 * invEps)` and
`t = mzHalfspaceHashBits ε`, no `h : Halfspace n` distinguishes `mzPRG n t 5` with inverse
advantage `invEps`. -/
theorem mz13_prg_not_distinguished_nw_halfspace (n invEps : Nat) (hinv : 1 ≤ invEps)
    (h : Halfspace n) :
    let ε : ℝ := 1 / (2 * (invEps : ℝ))
    let t : Nat := mzHalfspaceHashBits ε
    ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv
        (mzSeedLen n t 5) n (mzPRG n t 5) h.eval invEps := by
  have hinv_pos : (0 : ℝ) < (invEps : ℝ) := by exact_mod_cast hinv
  have hinv_ge1 : (1 : ℝ) ≤ (invEps : ℝ) := by exact_mod_cast hinv
  let ε : ℝ := 1 / (2 * (invEps : ℝ))
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    linarith
  have hprod : ε * (invEps : ℝ) < 1 := by
    dsimp only [ε]
    have hne : (invEps : ℝ) ≠ 0 := ne_of_gt hinv_pos
    have : 1 / (2 * (invEps : ℝ)) * (invEps : ℝ) = 1 / 2 := by field_simp
    linarith
  exact not_distinguishesWithInvAdv_of_probEventR_le
    (mz13_prg_fools_halfspaces n hε0 hε1 h) hprod

/-- **No Published `LTFGate` Distinguishes `mzPRG` (`mz13_prg_not_distinguished_nw_ltfGate`):**
For every `n : Nat` and `1 ≤ invEps`, no `g : ThresholdAndNaturalProofsFrontier.LTFGate n`
distinguishes `mzPRG n (mzHalfspaceHashBits (1 / (2 * invEps))) 5` with inverse advantage
`invEps`. -/
theorem mz13_prg_not_distinguished_nw_ltfGate (n invEps : Nat) (hinv : 1 ≤ invEps)
    (g : LTFGate n) :
    let ε : ℝ := 1 / (2 * (invEps : ℝ))
    let t : Nat := mzHalfspaceHashBits ε
    ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv
        (mzSeedLen n t 5) n (mzPRG n t 5) g.eval invEps := by
  have heq : (ltfGateToHalfspace g).eval = g.eval := funext (ltfGateToHalfspace_eval_eq g)
  rw [← heq]
  exact mz13_prg_not_distinguished_nw_halfspace n invEps hinv (ltfGateToHalfspace g)

/-- **No Suitably Regular Degree-`d` PTF Distinguishes `mzPRG`
(`mz13_prg_not_distinguished_nw_regular_ptf`):**
Under the hypotheses of `mz13_prg_fools_regular_ptfs` with combined error `< 1 / invEps`, no
`τ`-regular degree-`d` PTF distinguishes `mzPRG n t k` with inverse advantage `invEps`. -/
theorem mz13_prg_not_distinguished_nw_regular_ptf {n d t k invEps : Nat} (hk : 4 * d ≤ k)
    (f : PTF n d) {τ δ errA : ℝ} (hreg : IsRegularPoly f.p τ) (hδ : 0 < δ)
    (ha1 : letI := Classical.decPred (fun x : Fin n → Bool =>
        f.θ - δ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ)
      probEventR (unifDist (Fin n → Bool))
        (fun x => decide (f.θ - δ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ)) ≤ errA)
    (ha2 : letI := Classical.decPred (fun x : Fin n → Bool =>
        f.θ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ + δ)
      probEventR (unifDist (Fin n → Bool))
        (fun x => decide (f.θ ≤ f.p.eval x ∧ f.p.eval x ≤ f.θ + δ)) ≤ errA)
    (hsmall : ((70 / δ ^ 4) * (9 : ℝ) ^ d * ((d : ℝ) * τ ^ 2 + (d : ℝ) ^ 2 / (2 : ℝ) ^ t) *
        f.p.variance ^ 2 + errA) * (invEps : ℝ) < 1) :
    ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv
        (mzSeedLen n t k) n (mzPRG n t k) f.eval invEps :=
  not_distinguishesWithInvAdv_of_probEventR_le
    (mz13_prg_fools_regular_ptfs hk f hreg hδ ha1 ha2) hsmall

end NWDistinguisherBridge

/-! ## Section 4: `NisanZuckermanExtractorCore` & `SpaceBoundedPRGNisanZuckermanAtlas` Contrast -/

section SpaceVsPTFPRGBridge

/-- **Unified Space-Bounded (ROBP) vs. PTF/Halfspace PRG Contrast
(`nisan_zuckerman_robp_vs_meka_zuckerman_ptf_prg`):**
Packages the shared finite `ℚ`-distribution (`NisanZuckermanExtractorCore.Dist`) and finite-field
`k`-wise polynomial uniformity foundation (`kWisePolyHash_uniform_on_tuples` over `ZMod p` and
`kWisePolyF_uniform_on_tuples` over `GaloisField 2 m`) alongside both unconditional PRG families:
- Nisan–Zuckerman (`1996`) polynomial-stretch ROBP PRG (`nzPRG_poly_stretch`,
  `robpFools_not_distinguishesWithInvAdv`), and
- Meka–Zuckerman (`2013`) hash-partition + `k`-wise PTF/halfspace PRG (`mz13_prg_fools_halfspaces`,
  `mz13_prg_not_distinguished_nw_halfspace`). -/
theorem nisan_zuckerman_robp_vs_meka_zuckerman_ptf_prg :
    (∀ {p k s : Nat} [Fact p.Prime], s ≤ k → ∀ (u : Fin s → ZMod p), Function.Injective u →
      mapDist (fun a : Fin k → ZMod p => fun i : Fin s => polyEvalZMod a (u i))
        (unifDist (Fin k → ZMod p)) = unifDist (Fin s → ZMod p)) ∧
    (∀ {m k s : Nat} [DecidableEq (GaloisField 2 m)], 1 ≤ m → s ≤ k →
      ∀ (u : Fin s → GaloisField 2 m), Function.Injective u →
      mapDist (fun a : Fin k → GaloisField 2 m => fun i : Fin s => polyEvalF a (u i))
        (unifDist (Fin k → GaloisField 2 m)) = unifDist (Fin s → GaloisField 2 m)) ∧
    (∀ c : Nat, 1 ≤ c →
      ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
        NisanZuckermanRLVsSpacePRG.nzPRGSeedLen c S ≤ C * S ∧
        NisanZuckermanBlockSourcePRG.robpFools (2 ^ S) (S ^ c)
          (NisanZuckermanRLVsSpacePRG.nzPRG c S) ((1 : ℚ) / (S : ℚ) ^ c)) ∧
    (∀ (n invEps : Nat), 1 ≤ invEps → ∀ h : Halfspace n,
      let ε : ℝ := 1 / (2 * (invEps : ℝ))
      let t : Nat := mzHalfspaceHashBits ε
      |probEventR (mzDist n t 5) h.eval - probEventR (unifDist (Fin n → Bool)) h.eval| ≤ ε ∧
      ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv
          (mzSeedLen n t 5) n (mzPRG n t 5) h.eval invEps) :=
  ⟨fun hs u hu => kWisePolyHash_uniform_on_tuples hs u hu,
   fun _ hs u hu => kWisePolyF_uniform_on_tuples hs u hu,
   NisanZuckermanRLVsSpacePRG.nzPRG_poly_stretch,
   fun n invEps hinv h => by
     have hinv_pos : (0 : ℝ) < (invEps : ℝ) := by exact_mod_cast hinv
     have hinv_ge1 : (1 : ℝ) ≤ (invEps : ℝ) := by exact_mod_cast hinv
     let ε : ℝ := 1 / (2 * (invEps : ℝ))
     have hε0 : 0 < ε := by dsimp only [ε]; positivity
     have hε1 : ε ≤ 1 := by
       dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
     exact ⟨mz13_prg_fools_halfspaces n hε0 hε1 h,
       mz13_prg_not_distinguished_nw_halfspace n invEps hinv h⟩⟩

end SpaceVsPTFPRGBridge

/-! ## Section 5: Four Pillars & Unified Capstone Atlas (`ptf_pseudorandomness_mz13_atlas`) -/

section CapstoneAtlas

/-- **Pillar 1 — Regular PTFs, Bonami Fourth-Moment Hypercontractivity, Bounded-Independence
Lindeberg Invariance, & Unconditional Linear Anti-Concentration
(`mz13_invariance_and_anticonc_pillar`):**
Bundles M1's core analytic results: `bonami_fourth_moment_le`, `lindeberg_block_linForm`,
`lindeberg_block_poly_degree_d`, and `regular_linForm_anticonc`. -/
theorem mz13_invariance_and_anticonc_pillar :
    (∀ {n d : Nat} (p : MultilinearPoly n d),
      expectR (unifDist (Fin n → Bool)) (fun x => (p.eval x) ^ 4) ≤
        (9 : ℝ) ^ d * (expectR (unifDist (Fin n → Bool)) (fun x => (p.eval x) ^ 2)) ^ 2) ∧
    (∀ {n L : Nat} (h : Fin n → Fin L) (buckets : Fin L → FinDist (Fin n → Bool)),
      (∀ b : Fin L, KWiseIndep (buckets b) 4) → ∀ (w : Fin n → ℝ) (ψ : SmoothTestFn),
      |expectR (blockDist h buckets) (fun x => ψ.f (∑ i : Fin n, w i * pm (x i))) -
        expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (∑ i : Fin n, w i * pm (x i)))| ≤
        6 * ψ.C₄ * ∑ b : Fin L, (∑ i ∈ Finset.univ.filter (fun i => h i = b), (w i) ^ 2) ^ 2) ∧
    (∀ {n d L : Nat} (h : Fin n → Fin L) (buckets : Fin L → FinDist (Fin n → Bool)),
      (∀ b : Fin L, KWiseIndep (buckets b) (4 * d)) →
      ∀ (p : MultilinearPoly n d) (ψ : SmoothTestFn),
      |expectR (blockDist h buckets) (fun x => ψ.f (p.eval x)) -
        expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (p.eval x))| ≤
        2 * ψ.C₄ * (9 : ℝ) ^ d *
          ∑ b : Fin L, (∑ i ∈ Finset.univ.filter (fun i => h i = b), p.influence i) ^ 2) ∧
    (∀ {n : Nat} (w : Fin n → ℝ), (∑ i : Fin n, (w i) ^ 2 = 1) →
      ∀ {τ : ℝ}, (∀ i : Fin n, (w i) ^ 2 ≤ τ ^ 2) → ∀ (a : ℝ) {δ : ℝ}, 0 < δ →
      letI := Classical.decPred (fun x : Fin n → Bool =>
        a ≤ ∑ i : Fin n, w i * pm (x i) ∧ ∑ i : Fin n, w i * pm (x i) ≤ a + δ)
      probEventR (unifDist (Fin n → Bool))
        (fun x => decide (a ≤ ∑ i : Fin n, w i * pm (x i) ∧ ∑ i : Fin n, w i * pm (x i) ≤ a + δ)) ≤
        5 * δ + (280 / δ ^ 4) * τ ^ 2) :=
  ⟨fun {_ _} p => bonami_fourth_moment_le p,
   fun {_ _} h buckets h4 w ψ => lindeberg_block_linForm h buckets h4 w ψ,
   fun {_ _ _} h buckets h4d p ψ => lindeberg_block_poly_degree_d h buckets h4d p ψ,
   fun {_} w hnorm {_} hreg a {_} hδ => regular_linForm_anticonc w hnorm hreg a hδ⟩

/-- **Pillar 2 — Erdős–Littlewood–Offord, Halfspace Critical-Index Dichotomy, & Degree-`d` DSTW
Regularity-Tree Decomposition (`mz13_regularity_and_decision_tree_pillar`):**
Bundles M2's structural regularity theorems: `littlewood_offord_anticonc`,
`halfspace_critical_index_regularity_dichotomy`, and `poly_dstw_regularity_tree`. -/
theorem mz13_regularity_and_decision_tree_pillar :
    (∀ {r : Nat}, 1 ≤ r → ∀ (v : Fin r → ℝ) {B : ℝ}, 0 < B →
      (∀ j : Fin r, B ≤ |v j|) → ∀ (θ : ℝ),
      letI := Classical.decPred (fun x : Fin r → Bool => |∑ j : Fin r, v j * pm (x j) - θ| ≤ B / 2)
      probEventR (unifDist (Fin r → Bool))
        (fun x => decide (|∑ j : Fin r, v j * pm (x j) - θ| ≤ B / 2)) ≤ 1 / Real.sqrt r) ∧
    (∀ {n : Nat} (h : Halfspace n) {τ ε : ℝ}, 0 < τ → τ ≤ 1 / 2 → 0 < ε →
      (criticalIndexOf h.w τ < criticalCutoff τ ε ∧
        ∀ a : Fin n → Bool,
          IsRegularHalfspace (restrictHalfspace h (heavyCoords h.w (criticalIndexOf h.w τ)) a) τ) ∨
      (criticalCutoff τ ε ≤ criticalIndexOf h.w τ ∧
        ∀ D : FinDist (Fin n → Bool),
          HeadUnifTailSecondMoment D (heavyCoords h.w (criticalCutoff τ ε)) h.w →
          |probEventR D h.eval - probEventR (unifDist (Fin n → Bool)) h.eval| ≤ ε)) ∧
    (∀ {n d : Nat}, 1 ≤ d → ∀ (p : MultilinearPoly n d), 0 < p.variance →
      ∀ {τ η ε : ℝ}, 0 < τ → τ ^ 2 ≤ (d : ℝ) → 0 < η → 0 < ε →
      let s := Nat.clog 2 (max 1 (Nat.ceil ((d : ℝ) / (η * ε))))
      let D := s * Nat.ceil ((d : ℝ) / τ ^ 2)
      let T := buildRegTree τ D p
      letI := Classical.decPred (fun q : MultilinearPoly n d =>
        ¬ IsRegularPoly q τ ∧ η * p.variance ≤ q.variance)
      T.depth ≤ D ∧
      T.leafExpect p (fun q => if ¬ IsRegularPoly q τ ∧ η * p.variance ≤ q.variance then (1 : ℝ) else 0) ≤
        ε) :=
  ⟨fun {_} hr v {_} hB hv θ => littlewood_offord_anticonc hr v hB hv θ,
   fun {_} h {_ _} hτ0 hτ1 hε =>
     Or.imp (fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩) (fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩)
       (halfspace_critical_index_regularity_dichotomy h hτ0 hτ1 hε),
   fun {_ _} hd p hvar {_ _ _} hτ0 hτd hη hε => poly_dstw_regularity_tree hd p hvar hτ0 hτd hη hε⟩

/-- **Pillar 3 — Explicit Meka–Zuckerman PRG Fooling Theorems & Concrete Sharpness
(`mz13_prg_and_sharpness_pillar`):**
Bundles M3's main theorems: unconditional halfspace fooling (`mz13_prg_fools_halfspaces`),
regular halfspace fooling (`mz13_prg_fools_regular_halfspaces`), degree-`d` regular polynomial
smooth-test fooling (`mz13_prg_fools_regular_poly_smooth`), `MAJ_n` regularity & fooling, and
concrete `2`-wise / `3`-wise sharpness counterexamples. -/
theorem mz13_prg_and_sharpness_pillar :
    (∀ (n : Nat) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ h : Halfspace n,
      |probEventR (mzDist n (mzHalfspaceHashBits ε) 5) h.eval -
        probEventR (unifDist (Fin n → Bool)) h.eval| ≤ ε) ∧
    (∀ {n t k : Nat}, 4 ≤ k → ∀ (h : Halfspace n) {τ δ : ℝ},
      IsRegularHalfspace h τ → 0 < δ →
      |probEventR (mzDist n t k) h.eval - probEventR (unifDist (Fin n → Bool)) h.eval| ≤
        5 * δ + (490 / δ ^ 4) * τ ^ 2 + (210 / δ ^ 4) / (2 : ℝ) ^ t) ∧
    (∀ {n d t k : Nat}, 4 * d ≤ k → ∀ (p : MultilinearPoly n d) {τ : ℝ},
      IsRegularPoly p τ → ∀ ψ : SmoothTestFn,
      |expectR (mzDist n t k) (fun x => ψ.f (p.eval x)) -
        expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (p.eval x))| ≤
        2 * ψ.C₄ * (9 : ℝ) ^ d * ((d : ℝ) * τ ^ 2 + (d : ℝ) ^ 2 / (2 : ℝ) ^ t) * p.variance ^ 2) ∧
    (∀ {n : Nat}, 1 ≤ n → IsRegularHalfspace (majorityHalfspace n) (1 / Real.sqrt n)) ∧
    (∃ D : FinDist (Fin 3 → Bool), KWiseIndep D 2 ∧
      |probEventR D (majorityHalfspace 3).eval -
        probEventR (unifDist (Fin 3 → Bool)) (majorityHalfspace 3).eval| = 1 / 4) ∧
    (∃ D : FinDist (Fin 3 → Bool), KWiseIndep D 2 ∧
      |probEventR D deg2Counterexample3.eval -
        probEventR (unifDist (Fin 3 → Bool)) deg2Counterexample3.eval| = 1 / 4) ∧
    (∃ D : FinDist (Fin 4 → Bool), KWiseIndep D 3 ∧
      |probEventR D deg2Counterexample4.eval -
        probEventR (unifDist (Fin 4 → Bool)) deg2Counterexample4.eval| = 1 / 4) :=
  ⟨fun n {_} hε0 hε1 h => mz13_prg_fools_halfspaces n hε0 hε1 h,
   fun {_ _ _} hk h {_ _} hreg hδ => mz13_prg_fools_regular_halfspaces hk h hreg hδ,
   fun {_ _ _ _} hk p {_} hreg ψ => mz13_prg_fools_regular_poly_smooth hk p hreg ψ,
   fun {_} hn => majorityHalfspace_isRegular hn,
   twoWise_fails_to_fool_halfspaces,
   twoWise_fails_to_fool_degree2_ptf,
   threeWise_fails_to_fool_degree2_ptf⟩

/-- **Pillar 4 — Published `PNP` Bridges (`mz13_published_bridges_pillar`):**
Bundles the verified bridges into `ThresholdAndNaturalProofsFrontier`, `Depth3TC0AndPRFFrontier`,
`HardnessVsRandomnessNW`, `NisanZuckermanExtractorCore`, and `SpaceBoundedPRGNisanZuckermanAtlas`. -/
theorem mz13_published_bridges_pillar :
    (∀ (n : Nat) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ g : LTFGate n,
      |probEventR (mzDist n (mzHalfspaceHashBits ε) 5) g.eval -
        probEventR (unifDist (Fin n → Bool)) g.eval| ≤ ε) ∧
    (∀ (n invEps : Nat), 1 ≤ invEps → ∀ g : LTFGate n,
      let ε : ℝ := 1 / (2 * (invEps : ℝ))
      let t : Nat := mzHalfspaceHashBits ε
      ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv
          (mzSeedLen n t 5) n (mzPRG n t 5) g.eval invEps) ∧
    (∀ {A k : Nat} {invDenom : Nat → Nat}, TC0Depth3PRF A k invDenom →
      ∀ (P : NaturalProofsBarrier.TruthTableProperty),
      ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
         NaturalProofsBarrier.LargeDensity P invDenom ∧
         UsefulAgainstDepth3TC0 P A k)) ∧
    (∀ c : Nat, 1 ≤ c →
      ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
        NisanZuckermanRLVsSpacePRG.nzPRGSeedLen c S ≤ C * S ∧
        NisanZuckermanBlockSourcePRG.robpFools (2 ^ S) (S ^ c)
          (NisanZuckermanRLVsSpacePRG.nzPRG c S) ((1 : ℚ) / (S : ℚ) ^ c)) :=
  ⟨fun n {_} hε0 hε1 g => mz13_prg_fools_ltfGate n hε0 hε1 g,
   mz13_prg_not_distinguished_nw_ltfGate,
   fun F P => (no_natural_proof_against_depth3_tc0_under_prf F P).1,
   NisanZuckermanRLVsSpacePRG.nzPRG_poly_stretch⟩

/-- **Grand Unified Capstone — Meka–Zuckerman (`2013`) PTF Pseudorandomness Atlas
(`ptf_pseudorandomness_mz13_atlas`):**
Conjoins all four pillars:
1. Bounded-independence Lindeberg invariance, Bonami fourth-moment hypercontractivity, and
   unconditional regular linear anti-concentration (`M1`),
2. Erdős–Littlewood–Offord anti-concentration, Servedio/Meka–Zuckerman critical-index halfspace
   regularity dichotomy, and degree-`d` DSTW regularity-tree potential decay (`M2`),
3. Explicit hash-partition + `GaloisField 2 m` `k`-wise PRG `mzPRG` unconditionally fooling all
   halfspaces and smooth/regular degree-`d` PTFs, plus `MAJ_n` non-vacuity and `2`-wise/`3`-wise
   sharpness (`M3`),
4. Verified bridges to `LTFGate`, `HardnessVsRandomnessNW.DistinguishesWithInvAdv`,
   `Depth3TC0AndPRFFrontier` natural-proofs barriers, and `SpaceBoundedPRGNisanZuckermanAtlas`
   ROBP PRGs (`M4`). -/
theorem ptf_pseudorandomness_mz13_atlas :
    (∀ {n d : Nat} (p : MultilinearPoly n d),
      expectR (unifDist (Fin n → Bool)) (fun x => (p.eval x) ^ 4) ≤
        (9 : ℝ) ^ d * (expectR (unifDist (Fin n → Bool)) (fun x => (p.eval x) ^ 2)) ^ 2) ∧
    (∀ {n : Nat} (h : Halfspace n) {τ ε : ℝ}, 0 < τ → τ ≤ 1 / 2 → 0 < ε →
      (criticalIndexOf h.w τ < criticalCutoff τ ε ∧
        ∀ a : Fin n → Bool,
          IsRegularHalfspace (restrictHalfspace h (heavyCoords h.w (criticalIndexOf h.w τ)) a) τ) ∨
      (criticalCutoff τ ε ≤ criticalIndexOf h.w τ ∧
        ∀ D : FinDist (Fin n → Bool),
          HeadUnifTailSecondMoment D (heavyCoords h.w (criticalCutoff τ ε)) h.w →
          |probEventR D h.eval - probEventR (unifDist (Fin n → Bool)) h.eval| ≤ ε)) ∧
    (∀ (n : Nat) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ h : Halfspace n,
      |probEventR (mzDist n (mzHalfspaceHashBits ε) 5) h.eval -
        probEventR (unifDist (Fin n → Bool)) h.eval| ≤ ε) ∧
    (∀ {n d t k : Nat}, 4 * d ≤ k → ∀ (p : MultilinearPoly n d) {τ : ℝ},
      IsRegularPoly p τ → ∀ ψ : SmoothTestFn,
      |expectR (mzDist n t k) (fun x => ψ.f (p.eval x)) -
        expectR (unifDist (Fin n → Bool)) (fun x => ψ.f (p.eval x))| ≤
        2 * ψ.C₄ * (9 : ℝ) ^ d * ((d : ℝ) * τ ^ 2 + (d : ℝ) ^ 2 / (2 : ℝ) ^ t) * p.variance ^ 2) ∧
    (∀ (n invEps : Nat), 1 ≤ invEps → ∀ g : LTFGate n,
      let ε : ℝ := 1 / (2 * (invEps : ℝ))
      let t : Nat := mzHalfspaceHashBits ε
      |probEventR (mzDist n t 5) g.eval - probEventR (unifDist (Fin n → Bool)) g.eval| ≤ ε ∧
      ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv
          (mzSeedLen n t 5) n (mzPRG n t 5) g.eval invEps) ∧
    (∃ D : FinDist (Fin 3 → Bool), KWiseIndep D 2 ∧
      |probEventR D (majorityHalfspace 3).eval -
        probEventR (unifDist (Fin 3 → Bool)) (majorityHalfspace 3).eval| = 1 / 4) ∧
    (∃ D : FinDist (Fin 4 → Bool), KWiseIndep D 3 ∧
      |probEventR D deg2Counterexample4.eval -
        probEventR (unifDist (Fin 4 → Bool)) deg2Counterexample4.eval| = 1 / 4) ∧
    (∀ {A k : Nat} {invDenom : Nat → Nat}, TC0Depth3PRF A k invDenom →
      ∀ (P : NaturalProofsBarrier.TruthTableProperty),
      ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
         NaturalProofsBarrier.LargeDensity P invDenom ∧
         UsefulAgainstDepth3TC0 P A k)) ∧
    (∀ c : Nat, 1 ≤ c →
      ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧ ∀ S : Nat, S₀ ≤ S →
        NisanZuckermanRLVsSpacePRG.nzPRGSeedLen c S ≤ C * S ∧
        NisanZuckermanBlockSourcePRG.robpFools (2 ^ S) (S ^ c)
          (NisanZuckermanRLVsSpacePRG.nzPRG c S) ((1 : ℚ) / (S : ℚ) ^ c)) :=
  ⟨mz13_invariance_and_anticonc_pillar.1,
   mz13_regularity_and_decision_tree_pillar.2.1,
   mz13_prg_and_sharpness_pillar.1,
   mz13_prg_and_sharpness_pillar.2.2.1,
   fun n invEps hinv g => by
     have hinv_pos : (0 : ℝ) < (invEps : ℝ) := by exact_mod_cast hinv
     have hinv_ge1 : (1 : ℝ) ≤ (invEps : ℝ) := by exact_mod_cast hinv
     let ε : ℝ := 1 / (2 * (invEps : ℝ))
     have hε0 : 0 < ε := by dsimp only [ε]; positivity
     have hε1 : ε ≤ 1 := by
       dsimp only [ε]; rw [div_le_one (by positivity)]; linarith
     exact ⟨mz13_prg_fools_ltfGate n hε0 hε1 g,
       mz13_prg_not_distinguished_nw_ltfGate n invEps hinv g⟩,
   twoWise_fails_to_fool_halfspaces,
   threeWise_fails_to_fool_degree2_ptf,
   mz13_published_bridges_pillar.2.2.1,
   mz13_published_bridges_pillar.2.2.2⟩

end CapstoneAtlas

end PNP.PTFPseudorandomnessMZ13Atlas
