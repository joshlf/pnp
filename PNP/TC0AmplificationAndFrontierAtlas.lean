/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TC0SizeHierarchyAndBarrierBridge

/-!
# Grand Atlas: Allender–Koucký `TC⁰`/`ACC⁰` Lower-Bound Amplification & the `NC¹` / `VTC⁰` Frontier

This capstone module synthesizes the six-module formalization of **Eric Allender & Michal Koucký
(*CCC 2008*, pp. 25–30; *J. ACM* 57(3):Article 14, 2010)** (*"Amplifying Lower Bounds by Means of
Self-Reducibility"*), **David A. Mix Barrington (*JCSS* 38(1):150–164, 1989)** (`S_5` word problem
`NC¹`-completeness), **Russell Impagliazzo, Ramamohan Paturi, & Michael E. Saks (*SICOMP*
26(3):693–707, 1997)** (depth-decaying threshold lower-bound profiles), and **Ján Pich (*APAL*
166(3):391–404, 2015; *JCSS* 81(1):193–210, 2015)** (`VTC⁰` unprovability of circuit lower bounds
under `TC⁰`-PRFs) into a unified Complexity, Proof-Complexity, and Bounded-Arithmetic Atlas:

1. **Pillar 1 — Barrington `S_5` `NC¹`-Completeness & Exact `k`-Level Block Self-Reducibility:**
   - Choice-free `S_5` (`Perm5`) 5-cycle commutator `[barA, barB] = barSigma` inside `A_5` with
     explicit conjugators (`barrington_five_cycle_commutator`), proving `wordProblemS5Word ∈
     InAlogtime ∩ InNC1`, `NC¹`-completeness under both `ProjReduces` and `NC1Reduces`
     (`wordProblemS5_is_nc1_complete`), and mutual projection equivalence with `bfvpWord`
     (`s5_equiv_bfvp_proj_nc1`).
   - Exact `k`-level block self-reducibility of `wordProblemS5` (`wordProblemS5_k_level_compose`),
     2-bit `UnaryBoolFn` formula-context summaries (`bfvpCtx_k_level_compose`), balanced tree
     evaluation (`evalTreeBits_block_compose`), and multi-output threshold circuit composition
     (`composeBlockTree_depth`, `composeBlockTree_size`, `composeBlockTree_eval`).
2. **Pillar 2 — Allender–Koucký `n^{1 + 1/t}` `TC⁰` (Gates & Wires) Lower-Bound Amplification:**
   - Polynomial-to-near-linear downward self-reduction (`allender_koucky_poly_to_near_linear_tc0`):
     if `wordProblemS5Word` or `bfvpWord` lies in `InTC0` (or `InTC0Wires`), then for **every**
     integer root index `t ≥ 1` (`ε = 1 / t > 0`), both languages admit constant-depth threshold
     circuits of size `O(n^{1 + 1/t})` (`InNearLinearTC0 t` / `InNearLinearTC0Wires t`).
   - Separation trigger (`allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1`): any single fixed
     `t ≥ 1` depth-independent `n^{1 + 1/t}` `TC⁰` gate or wire lower bound against
     `wordProblemS5Word` or `bfvpWord` separates `InTC0` (resp. `InTC0Wires`) from `InNC1`.
3. **Pillar 3 — Allender–Koucký `ACC⁰[m]` Amplification & Unconditional `ACC⁰[m] ⊆ NC¹ ∩ TC⁰`:**
   - Unconditional wire-canonicalizing compilations `InACC0 m ⊆ InTC0Wires ⊆ InTC0` (`maxAbsWeight
     ≤ 1`) and `InACC0 m ⊆ InLogDepthCircuit ⊆ InNC1` for **every** modulus `m : Nat` (prime,
     composite, `0`, or `1`), upgrading `allender_koucky_acc0_amplification` to the full two-sided
     strict separation `InACC0 m ⊊ InNC1` (`allender_koucky_strict_acc0_below_nc1`) and exact
     collapse equivalence `allender_koucky_implies_acc0_eq_nc1_iff_near_linear`.
4. **Pillar 4 — Exact Quantifier Sharpness (`∀ d ∃ ε(d)` vs. `∃ ε ∀ d`) & Fixed-Point Blocking:**
   - Separates depth-dependent super-linear profiles (`DepthDependentSuperlinearLB`, modeled by
     `ipsLinearDecayProfile` `n^{1 + 1/d}` and `ipsExpDecayProfile` `n^{1 + 2^{-d}}`) from
     depth-independent super-linear profiles (`DepthIndependentSuperlinearLB`), and proves why the
     depth blow-up `d ↦ k * d` (`k ≥ c * t`) makes `n^{1 + 1/(kd)} ≤ n^{1 + 1/t}` a non-contradictory
     fixed point (`allender_koucky_depth_blowup_blocked_by_decaying_eps`).
5. **Pillar 5 — 7-Way Collapse Equivalences, `ALOGTIME = NC¹` Tower, `CVP`, & the `VTC⁰` Horizon:**
   - Equates `NC¹ ⊆ TC⁰` across 7 equivalent conditions (`allender_koucky_implies_tc0_eq_nc1_iff_near_linear`),
     embeds `ALOGTIME = NC¹` into the 7-tier uniform complexity tower (`alogtime_seven_tier_complexity_tower`),
     connects `cvpWord ≤_{proj, NC¹} wordProblemS5Word ↔ P ⊆ NC¹` and `KRWConjecture`
     (`cvp_reduces_to_wordProblemS5_iff_p_eq_nc1`, `krw_implies_cvp_not_reduces_to_wordProblemS5`),
     and proves that any `DepthIndependentTC0LB` for `S_5` or `BFVP` blocks all `VTC⁰` witnessed
     circuit lower bounds (`near_linear_tc0_lb_blocks_vtc0_witnessed_lb`), complementing Pich's
     `TC⁰`-PRF unprovability horizon and `AC⁰[m]-Frege ≤_p TC⁰-Frege ≤_p Frege`
     (`allender_koucky_pich_vtc0_unprovability_bridge`).

## Attribution & Prior Art

Builds on Allender–Koucký (*CCC 2008* / *JACM* 2010), Barrington (*JCSS* 1989), Impagliazzo–Paturi–Saks
(*SICOMP* 1997), Buss (*STOC 1987*), Ruzzo (*JCSS* 1981), Cook–Nguyen (2010), and Pich (*APAL* 2015;
*JCSS* 2015), connecting `PNP.AllenderKouckySelfReducibilityCore`,
`PNP.AllenderKouckyTC0CompositionCore`, `PNP.AllenderKouckyTC0Amplification`,
`PNP.TC0SizeHierarchyCore`, `PNP.TC0SizeHierarchyAndBarrierBridge`, `PNP.AlogtimeAndBFVPCore`,
`PNP.BussFormulaPebblingCore`, `PNP.BFVPNC1Completeness`, `PNP.FormulaEvalAndNC1Atlas`,
`PNP.ThresholdAndNaturalProofsFrontier`, `PNP.Depth3TC0AndPRFFrontier`,
`PNP.PichVTC0AndVNC1Unprovability`, `PNP.BoundedArithUnprovabilityHorizonAtlas`,
`PNP.CompositeModularFregeAndV0m`, and `PNP.CookNguyenSevenTierLatticeAtlas`. Constructively
credits related Lean 4 prior art on `TC⁰` circuits and monoid branching programs in
`cslib-community/cslib-frontier` (`Computability/Circuit/Boolean/TC0/*`,
`Computability/BranchingProgram/MonoidProgram.lean`).

Standard open questions (`TC⁰ ≠ NC¹`, `ACC⁰[6] ≠ NC¹`, `P ≠ NC¹`, `KRWConjecture`, `TC⁰`-PRF
security) remain completely open; no unresolved separation is claimed or assumed. All proofs rely
solely on Lean's standard axioms (`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.TC0AmplificationAndFrontierAtlas

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (InPPoly)
open PNP.ParisWilkieAC0FregeIndependence (NumTerm SigmaB0Form singleLen updateEnv satSigmaB0)
open PNP.SecondOrderBoundedArith (InNC1 InUniformAC0 InUniformTC0 InUniformNC1 InBM_P
  VTC0Proof VNC1Proof V1Proof BFVSpec bfvForm circuitEncLenTerm circuitWellFormedForm
  isPow2TableForm pow2Table)
open PNP.VLVNLSecondOrder (InL InNL InNC2 InNC2Circuit)
open PNP.AlogtimeAndBFVP (InAlogtime InUniformAlogtime InLogDepthCircuit ProjReduces NC1Reduces
  UnaryBoolFn evalTreeBits bfvpWord cvpWord)
open PNP.MultiplexorAndKRWToPNotInNC1 (KRWConjecture)
open PNP.FormulaEvalAndNC1Atlas (alogtime_seven_tier_complexity_tower)
open PNP.NaturalProofsBarrier (LargeDensity)
open PNP.ThresholdAndNaturalProofsFrontier (InTC0)
open PNP.Depth3TC0AndPRFFrontier (tc0CompiledPolyBound)
open PNP.VTC0AndVNC1KPTWitnessing (SecondOrderKPTProof ttBitAtWord circuitLBTTBodyS2)
open PNP.PichVTC0AndVNC1Unprovability (TC0PRF TC0PRFSecure witnessedCircuitLBMatrix)
open PNP.BussFregePHP (PSimulates pkFregeSystem)
open PNP.ModularFregeCore (ac0ModPFregeSystem)
open PNP.TC0Frege (tc0PKFregeSystem)
open PNP.AllenderKouckySelfReducibility
open PNP.AllenderKouckyTC0Amplification
open PNP.TC0SizeHierarchyAndBarrierBridge

/-! ## Section 1: Five Named Frontier Pillars -/

/-- **Pillar 1 (`BarringtonS5AndSelfReducibilityPillar`):**
Barrington's (*JCSS* 1989) `S_5` 5-cycle commutator identity, unconditional `NC¹`-completeness of
`wordProblemS5Word` (and mutual projection/`NC¹` equivalence with `bfvpWord`), exact `k`-level
block self-reducibility of `wordProblemS5`, `composeUnaryFns`, and `evalTreeBits`, and exact
additive-depth / multiplicative-size multi-output `TC0MultiCircuit` tree composition. -/
def BarringtonS5AndSelfReducibilityPillar : Prop :=
  -- (1a) Barrington 5-cycle commutator in `A_5 ≤ S_5`
  (barA * barB * barA⁻¹ * barB⁻¹ = barSigma ∧
   barSigma ≠ Perm5.id ∧
   barA.isFiveCycle ∧ barB.isFiveCycle ∧ barSigma.isFiveCycle ∧
   barUa * barSigma * barUa⁻¹ = barA ∧
   barUb * barSigma * barUb⁻¹ = barB ∧
   barUai * barSigma * barUai⁻¹ = barA⁻¹ ∧
   barUbi * barSigma * barUbi⁻¹ = barB⁻¹ ∧
   barUsi * barSigma * barUsi⁻¹ = barSigma⁻¹) ∧
  -- (1b) `wordProblemS5Word` is `NC¹`-complete and projection-equivalent to `bfvpWord`
  (InAlogtime wordProblemS5Word ∧
   InNC1 wordProblemS5Word ∧
   (∀ L : Word → Bool, InAlogtime L → ProjReduces L wordProblemS5Word) ∧
   (∀ L : Word → Bool, InNC1 L → ProjReduces L wordProblemS5Word) ∧
   (∀ L : Word → Bool, InNC1 L ↔ ProjReduces L wordProblemS5Word) ∧
   (∀ L : Word → Bool, InNC1 L ↔ NC1Reduces L wordProblemS5Word)) ∧
  (ProjReduces wordProblemS5Word bfvpWord ∧
   ProjReduces bfvpWord wordProblemS5Word ∧
   NC1Reduces wordProblemS5Word bfvpWord ∧
   NC1Reduces bfvpWord wordProblemS5Word) ∧
  -- (1c) Exact `k`-level block self-reducibility of `S_5` words, `UnaryBoolFn` chains, & trees
  (∀ (m : Nat) (evalBlock : List Perm5 → Perm5),
    (∀ qs : List Perm5, qs.length = m → evalBlock qs = wordProblemS5 qs) →
    ∀ (k : Nat) (ps : List Perm5), ps.length = m ^ k →
      evalS5BlockTree m evalBlock k ps = wordProblemS5 ps) ∧
  (∀ (m : Nat) (evalBlock : List UnaryBoolFn → UnaryBoolFn),
    (∀ gs : List UnaryBoolFn, gs.length = m → evalBlock gs = composeUnaryFns gs) →
    ∀ (k : Nat) (fs : List UnaryBoolFn), fs.length = m ^ k →
      evalUnaryBlockTree m evalBlock k fs = composeUnaryFns fs) ∧
  (∀ (a b off leafBase : Nat) (w leafVals : Word),
    (∀ j < 2 ^ a, lookup leafVals (leafBase + j) =
      evalTreeBits b w (treeSubtreeOffset a b off j)) →
    evalTreeBits a (evalTopTreeLayout a b off leafBase w leafVals) 0 =
      evalTreeBits (a + b) w off) ∧
  -- (1d) Exact layered multi-output `TC0MultiCircuit` tree composition bounds & semantics
  (∀ (totalVars r m : Nat), 1 ≤ m → ∀ (C_blk : TC0MultiCircuit),
    C_blk.WellFormed → C_blk.varCount = r * m → C_blk.outputs.length = r →
    ∀ (k : Nat) (baseInp : Nat → WireSrc),
      (∀ p < r * m ^ (k + 1), (baseInp p).valid totalVars 0) →
      (composeBlockTreeTC0 totalVars r m C_blk baseInp k).depth ≤ (k + 1) * C_blk.depth ∧
      (composeBlockTreeTC0 totalVars r m C_blk baseInp k).size ≤
        (k + 1) * m ^ k * (C_blk.varCount + C_blk.size) ∧
      ∀ x : Word,
        (composeBlockTreeTC0 totalVars r m C_blk baseInp k).eval x =
          evalReduceLayers r m C_blk.eval (k + 1)
            (evalWireSrcWord x [] (r * m ^ (k + 1)) baseInp))

/-- Proof of Pillar 1 (`BarringtonS5AndSelfReducibilityPillar`). -/
theorem barrington_s5_and_block_self_reducibility_pillar :
    BarringtonS5AndSelfReducibilityPillar :=
  ⟨barrington_five_cycle_commutator,
   wordProblemS5_is_nc1_complete,
   s5_equiv_bfvp_proj_nc1,
   wordProblemS5_k_level_compose,
   bfvpCtx_k_level_compose,
   evalTreeBits_block_compose,
   fun totalVars r m hm C_blk hwf hvc hout k baseInp hbase =>
     ⟨composeBlockTree_depth totalVars r m hm C_blk hwf hvc hout k baseInp hbase,
      composeBlockTree_size totalVars r m hm C_blk hwf hvc hout k baseInp hbase,
      composeBlockTree_eval totalVars r m hm C_blk hwf hvc hout k baseInp hbase⟩⟩

/-- **Pillar 2 (`AllenderKouckyTC0AmplificationPillar`):**
Allender & Koucký's (*CCC 2008* / *JACM* 2010) polynomial-to-`O(n^{1 + 1/t})` downward
amplification and super-polynomial separation trigger (`InTC0 ⊊ InNC1` and `InTC0Wires ⊊ InNC1`)
for both gate count and wire count. -/
def AllenderKouckyTC0AmplificationPillar : Prop :=
  -- (2a) Polynomial-size `TC⁰` (gates or wires) amplifies to `O(n^{1 + 1/t})` for EVERY `t ≥ 1`
  (((InTC0 wordProblemS5Word ∨ InTC0 bfvpWord) →
      ∀ t : Nat, 1 ≤ t →
        InNearLinearTC0 t wordProblemS5Word ∧ InNearLinearTC0 t bfvpWord) ∧
   ((InTC0Wires wordProblemS5Word ∨ InTC0Wires bfvpWord) →
      ∀ t : Nat, 1 ≤ t →
        InNearLinearTC0Wires t wordProblemS5Word ∧ InNearLinearTC0Wires t bfvpWord)) ∧
  -- (2b) Any fixed `t ≥ 1` depth-independent `n^{1 + 1/t}` lower bound yields `TC⁰ ⊊ NC¹`
  (((∃ t : Nat, 1 ≤ t ∧ (¬ InNearLinearTC0 t wordProblemS5Word ∨ ¬ InNearLinearTC0 t bfvpWord)) →
      ¬ InTC0 wordProblemS5Word ∧ ¬ InTC0 bfvpWord ∧
      (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0 L)) ∧
   ((∃ t : Nat, 1 ≤ t ∧
       (¬ InNearLinearTC0Wires t wordProblemS5Word ∨ ¬ InNearLinearTC0Wires t bfvpWord)) →
      ¬ InTC0Wires wordProblemS5Word ∧ ¬ InTC0Wires bfvpWord ∧
      (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0Wires L)))

/-- Proof of Pillar 2 (`AllenderKouckyTC0AmplificationPillar`). -/
theorem allender_koucky_tc0_amplification_pillar : AllenderKouckyTC0AmplificationPillar :=
  ⟨allender_koucky_poly_to_near_linear_tc0,
   allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1⟩

/-- **Pillar 3 (`AllenderKouckyACC0AmplificationPillar`):**
Allender–Koucký `O(n^{1 + 1/t})` amplification for modular circuits `InACC0 m`, unconditional
inclusions `InACC0 m ⊆ InLogDepthCircuit ⊆ InNC1` and `InACC0 m ⊆ InTC0Wires ⊆ InTC0` across every
modulus `m : Nat`, two-sided strict separation `InACC0 m ⊊ InNC1` from near-linear lower bounds,
and exact `ACC⁰[m] = NC¹` collapse equivalence. -/
def AllenderKouckyACC0AmplificationPillar : Prop :=
  ∀ m : Nat,
    -- (3a) Unconditional inclusions into `NC¹` (and log-depth fan-in-2 circuits) and `TC⁰`
    (∀ L : Word → Bool,
      InACC0 m L → InLogDepthCircuit L ∧ InNC1 L ∧ InTC0Wires L ∧ InTC0 L) ∧
    -- (3b) Polynomial-to-`O(n^{1 + 1/t})` amplification & two-sided strict `InACC0 m ⊊ InNC1`
    ((InACC0 m wordProblemS5Word ∨ InACC0 m bfvpWord) →
      ∀ t : Nat, 1 ≤ t →
        InNearLinearACC0 m t wordProblemS5Word ∧ InNearLinearACC0 m t bfvpWord) ∧
    ((∃ t : Nat, 1 ≤ t ∧
        (¬ InNearLinearACC0 m t wordProblemS5Word ∨ ¬ InNearLinearACC0 m t bfvpWord)) →
      (∀ L : Word → Bool, InACC0 m L → InNC1 L) ∧
      (∃ L : Word → Bool, InNC1 L ∧ ¬ InACC0 m L)) ∧
    -- (3c) Exact two-sided `InACC0 m = InNC1` collapse equivalence
    (((∀ L : Word → Bool, InACC0 m L ↔ InNC1 L) ↔ InACC0 m bfvpWord) ∧
     (InACC0 m bfvpWord ↔ InACC0 m wordProblemS5Word) ∧
     (InACC0 m wordProblemS5Word ↔
       ∀ t : Nat, 1 ≤ t → InNearLinearACC0 m t bfvpWord ∧ InNearLinearACC0 m t wordProblemS5Word))

/-- Proof of Pillar 3 (`AllenderKouckyACC0AmplificationPillar`). -/
theorem allender_koucky_acc0_amplification_pillar : AllenderKouckyACC0AmplificationPillar :=
  fun m =>
    ⟨fun _ hL =>
      ⟨inACC0_implies_inLogDepthCircuit hL, inACC0_implies_inNC1 hL,
       inACC0_implies_inTC0Wires hL, inACC0_implies_inTC0 hL⟩,
     (allender_koucky_acc0_amplification m).1,
     (allender_koucky_strict_acc0_below_nc1 m).2,
     allender_koucky_implies_acc0_eq_nc1_iff_near_linear m⟩

/-- **Pillar 4 (`QuantifierSharpnessAndFixedPointPillar`):**
Strict separation between depth-dependent (`∀ d ≥ 1, ∃ t ≥ 1`, Impagliazzo–Paturi–Saks *SICOMP*
1997) and depth-independent (`∃ t ≥ 1, ∀ d ≥ 1`, Allender–Koucký) super-linear lower-bound
profiles, explicit fixed-point absorption under `d ↦ k * d`, and circuit quantifier equivalences. -/
def QuantifierSharpnessAndFixedPointPillar : Prop :=
  -- (4a) Strict gap between `DepthIndependentSuperlinearLB` and `DepthDependentSuperlinearLB`
  ((∀ f : Nat → Nat → Nat,
      DepthIndependentSuperlinearLB f → DepthDependentSuperlinearLB f) ∧
   (DepthDependentSuperlinearLB ipsLinearDecayProfile ∧
      ¬ DepthIndependentSuperlinearLB ipsLinearDecayProfile) ∧
   (DepthDependentSuperlinearLB ipsExpDecayProfile ∧
      ¬ DepthIndependentSuperlinearLB ipsExpDecayProfile)) ∧
  -- (4b) Why `d ↦ k * d` (`k ≥ c * t`) blocks amplification when `ε(d)` decays with depth `d`
  ((∀ d n : Nat,
      ipsLinearDecayProfile d n ≤ (n + 2) ^ 2 ∧
      ipsExpDecayProfile d n ≤ (n + 2) ^ 2) ∧
   (∀ (c d t k : Nat), 1 ≤ c → 1 ≤ d → 1 ≤ t → c * t ≤ k → ∀ n : Nat,
      ipsLinearDecayProfile (k * d) n ≤ (n + 2) * natCeilRoot t (n + 2) ∧
      ipsExpDecayProfile (k * d) n ≤ (n + 2) * natCeilRoot t (n + 2))) ∧
  -- (4c) Circuit-level `DepthIndependentTC0LB` ↔ `∃ t ≥ 1, ¬ InNearLinearTC0 t`
  (∀ L : Word → Bool,
    (DepthIndependentTC0LB L ↔ ∃ t : Nat, 1 ≤ t ∧ ¬ InNearLinearTC0 t L) ∧
    (DepthIndependentTC0WiresLB L ↔ ∃ t : Nat, 1 ≤ t ∧ ¬ InNearLinearTC0Wires t L))

/-- Proof of Pillar 4 (`QuantifierSharpnessAndFixedPointPillar`). -/
theorem quantifier_sharpness_and_fixed_point_pillar : QuantifierSharpnessAndFixedPointPillar :=
  ⟨depth_dependent_eps_vs_depth_independent_eps_gap,
   ⟨allender_koucky_depth_blowup_blocked_by_decaying_eps.1,
    allender_koucky_depth_blowup_blocked_by_decaying_eps.2.2.2⟩,
   fun L =>
     ⟨depthIndependentTC0LB_iff_exists_not_nearLinear L,
      depthIndependentTC0WiresLB_iff_exists_not_nearLinear L⟩⟩

/-- **Pillar 5 (`CollapseAndVTC0HorizonPillar`):**
7-way `TC⁰` collapse equivalence (plus wire counterpart), the 7-tier `ALOGTIME = NC¹` complexity
tower, `CVP ≤ S_5 ↔ P ⊆ NC¹` & `KRWConjecture` barrier, and the unified `VTC⁰` witnessed-LB /
Pich `TC⁰`-PRF unprovability & `AC⁰[m]`-Frege simulation bridge. -/
def CollapseAndVTC0HorizonPillar : Prop :=
  -- (5a) 7-way `InTC0` collapse equivalence & 5-way `InTC0Wires` collapse equivalence
  (((∀ L : Word → Bool, InNC1 L → InTC0 L) ↔ InTC0 bfvpWord) ∧
   (InTC0 bfvpWord ↔ InTC0 wordProblemS5Word) ∧
   (InTC0 wordProblemS5Word ↔
     ∀ t : Nat, 1 ≤ t → InNearLinearTC0 t bfvpWord ∧ InNearLinearTC0 t wordProblemS5Word) ∧
   ((∀ t : Nat, 1 ≤ t → InNearLinearTC0 t bfvpWord ∧ InNearLinearTC0 t wordProblemS5Word) ↔
     ∃ t : Nat, 1 ≤ t ∧ (InNearLinearTC0 t bfvpWord ∨ InNearLinearTC0 t wordProblemS5Word)) ∧
   ((∃ t : Nat, 1 ≤ t ∧ (InNearLinearTC0 t bfvpWord ∨ InNearLinearTC0 t wordProblemS5Word)) ↔
     ¬ DepthIndependentTC0LB bfvpWord) ∧
   (¬ DepthIndependentTC0LB bfvpWord ↔ ¬ DepthIndependentTC0LB wordProblemS5Word)) ∧
  (((∀ L : Word → Bool, InNC1 L → InTC0Wires L) ↔ InTC0Wires bfvpWord) ∧
   (InTC0Wires bfvpWord ↔ InTC0Wires wordProblemS5Word) ∧
   (InTC0Wires wordProblemS5Word ↔
     ∀ t : Nat, 1 ≤ t →
       InNearLinearTC0Wires t bfvpWord ∧ InNearLinearTC0Wires t wordProblemS5Word) ∧
   ((∀ t : Nat, 1 ≤ t →
       InNearLinearTC0Wires t bfvpWord ∧ InNearLinearTC0Wires t wordProblemS5Word) ↔
     ¬ DepthIndependentTC0WiresLB wordProblemS5Word)) ∧
  -- (5b) Seven-tier uniform complexity tower with `ALOGTIME = NC¹`
  ((∀ L, InUniformAC0 L → InUniformTC0 L) ∧
   (InUniformTC0 PNP.AC0ParityLowerBound.parityWord ∧
     ¬ InUniformAC0 PNP.AC0ParityLowerBound.parityWord) ∧
   (∀ L, InUniformTC0 L → InUniformAlogtime L) ∧
   (∀ L, InUniformAlogtime L ↔ InUniformNC1 L) ∧
   (∀ L, InUniformAlogtime L → InL L) ∧
   (∀ L, InL L → InNL L) ∧
   (∀ L, InNL L ↔ InNL (fun x => !L x)) ∧
   (∀ L, InNL L → InNC2 L) ∧
   (∀ L, InNL L → InNC2Circuit L) ∧
   (∀ L, InNC2 L → InBM_P L)) ∧
  -- (5c) `CVP ≤ S_5 ↔ P ⊆ NC¹` & `KRWConjecture` non-reducibility
  ((ProjReduces cvpWord wordProblemS5Word ↔ NC1Reduces cvpWord wordProblemS5Word) ∧
   (NC1Reduces cvpWord wordProblemS5Word ↔ ProjReduces cvpWord bfvpWord) ∧
   (ProjReduces cvpWord bfvpWord ↔ ∀ L : Word → Bool, InBM_P L → InNC1 L) ∧
   ((∀ L : Word → Bool, InBM_P L → InNC1 L) ↔ ∀ L : Word → Bool, InPPoly L → InNC1 L)) ∧
  (KRWConjecture →
    ¬ NC1Reduces cvpWord wordProblemS5Word ∧
    ¬ ProjReduces cvpWord wordProblemS5Word ∧
    ¬ (∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
        Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VNC1Proof [] [] [.bExStr 1 lenTerm φ]))) ∧
  -- (5d) `VTC⁰` witnessed-LB barrier, `VTC⁰ ⊢ BFV` collapse, Pich's `TC⁰`-PRF horizon, & Frege
  (((DepthIndependentTC0LB wordProblemS5Word ∨ DepthIndependentTC0LB bfvpWord) →
      (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0 L) ∧
      (∀ fBit : SigmaB0Form,
        IsEmpty (VTC0Proof [] [] [.bExStr 1 (.len 0) (witnessedCircuitLBMatrix fBit)]))) ∧
   ((∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
       Nonempty (VNC1Proof [] [] [.bExStr 1 lenTerm φ]) →
       Nonempty (VTC0Proof [] [] [.bExStr 1 lenTerm φ])) →
     ∀ L : Word → Bool, InUniformNC1 L → InUniformTC0 L ∧ InTC0 L) ∧
   ((∀ (spec : BFVSpec) (Y : Nat), spec.hasStrVar Y = false →
       Nonempty (VTC0Proof [] [] [.bExStr Y spec.lenTerm (bfvForm spec Y)])) →
     ∀ L : Word → Bool, InUniformNC1 L → InUniformTC0 L ∧ InTC0 L) ∧
   (∀ {d A k : Nat} {invDenom : Nat → Nat} (F : TC0PRF d A k),
     TC0PRFSecure F invDenom →
     ∀ {tVar mVar cVar xVar wVar : Nat},
       tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
       mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
       cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
       ∀ {nTerm pow2Term sTerm : NumTerm},
         nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
         sTerm.hasStrVar tVar = false →
         nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false →
         sTerm.hasStrVar mVar = false →
         nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
         sTerm.hasStrVar cVar = false →
         nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false →
         sTerm.hasStrVar xVar = false →
         nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
         sTerm.hasStrVar wVar = false →
         ∀ (premForm : SigmaB0Form), premForm.hasStrVar cVar = false →
         ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
           (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
           (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
           (∀ n ≥ n₀, tc0CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
           ∀ (P : Word → Bool), InUniformTC0 P → LargeDensity (fun _ T => P T) invDenom →
             (∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
               satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
                 premForm = true) →
             IsEmpty (SecondOrderKPTProof .vtc0
               [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
                (cVar, circuitEncLenTerm nTerm sTerm)]
               [isPow2TableForm mVar nTerm pow2Term
                  (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
                premForm,
                circuitWellFormedForm cVar nTerm sTerm
                  (max (max nTerm.maxVar sTerm.maxVar)
                    (ttBitAtWord tVar mVar xVar nTerm pow2Term
                      (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
               [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm])) ∧
   (∀ (m d : Nat) (hm : 0 < m),
     PSimulates (tc0PKFregeSystem (3 * d + 6)) (ac0ModPFregeSystem m d hm) ∧
     PSimulates pkFregeSystem (ac0ModPFregeSystem m d hm)))

/-- Proof of Pillar 5 (`CollapseAndVTC0HorizonPillar`). -/
theorem collapse_and_vtc0_horizon_pillar : CollapseAndVTC0HorizonPillar :=
  ⟨allender_koucky_implies_tc0_eq_nc1_iff_near_linear,
   allender_koucky_implies_tc0Wires_eq_nc1_iff_near_linear,
   alogtime_seven_tier_complexity_tower,
   cvp_reduces_to_wordProblemS5_iff_p_eq_nc1,
   krw_implies_cvp_not_reduces_to_wordProblemS5,
   allender_koucky_pich_vtc0_unprovability_bridge⟩

/-! ## Section 2: Exact Separation Equivalences & Grand Frontier Atlas -/

/-- **Exact Separation Trigger Equivalences (`tc0_amplification_separation_equivalences`):**
Equates depth-independent `n^{1 + 1/t}` `TC⁰` gate and wire lower bounds on `wordProblemS5Word` and
`bfvpWord` directly with the non-collapse separations `∃ L, InNC1 L ∧ ¬ InTC0 L` and
`∃ L, InNC1 L ∧ ¬ InTC0Wires L`, together with the one-way implication from gate hardness to wire
hardness (`DepthIndependentTC0LB → DepthIndependentTC0WiresLB`). -/
theorem tc0_amplification_separation_equivalences :
    (DepthIndependentTC0LB wordProblemS5Word ↔ DepthIndependentTC0LB bfvpWord) ∧
    (DepthIndependentTC0LB bfvpWord ↔ (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0 L)) ∧
    (DepthIndependentTC0WiresLB wordProblemS5Word ↔
      (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0Wires L)) ∧
    (DepthIndependentTC0LB wordProblemS5Word → DepthIndependentTC0WiresLB wordProblemS5Word) := by
  have hG := allender_koucky_implies_tc0_eq_nc1_iff_near_linear
  have hW := allender_koucky_implies_tc0Wires_eq_nc1_iff_near_linear
  have hnot_all_tc0 :
      DepthIndependentTC0LB bfvpWord ↔ ¬ (∀ L : Word → Bool, InNC1 L → InTC0 L) := by
    have hiff : (∀ L : Word → Bool, InNC1 L → InTC0 L) ↔ ¬ DepthIndependentTC0LB bfvpWord :=
      hG.1.trans (hG.2.1.trans (hG.2.2.1.trans (hG.2.2.2.1.trans hG.2.2.2.2.1)))
    exact ⟨fun h hall => hiff.mp hall h, fun hn => by
      by_contra hnot
      exact hn (hiff.mpr hnot)⟩
  have hnot_all_wires :
      DepthIndependentTC0WiresLB wordProblemS5Word ↔
        ¬ (∀ L : Word → Bool, InNC1 L → InTC0Wires L) := by
    have hiff :
        (∀ L : Word → Bool, InNC1 L → InTC0Wires L) ↔
          ¬ DepthIndependentTC0WiresLB wordProblemS5Word :=
      hW.1.trans (hW.2.1.trans (hW.2.2.1.trans hW.2.2.2))
    exact ⟨fun h hall => hiff.mp hall h, fun hn => by
      by_contra hnot
      exact hn (hiff.mpr hnot)⟩
  refine ⟨⟨fun hs5 => by
      by_contra hn_bf
      exact (hG.2.2.2.2.2.mp hn_bf) hs5,
     fun hbf => by
      by_contra hn_s5
      exact (hG.2.2.2.2.2.mpr hn_s5) hbf⟩,
    hnot_all_tc0.trans ⟨fun hn => by
      by_contra hno
      exact hn fun L hL => by
        by_contra hnotL
        exact hno ⟨L, hL, hnotL⟩,
     fun ⟨L, hL, hnotL⟩ hall => hnotL (hall L hL)⟩,
    hnot_all_wires.trans ⟨fun hn => by
      by_contra hno
      exact hn fun L hL => by
        by_contra hnotL
        exact hno ⟨L, hL, hnotL⟩,
     fun ⟨L, hL, hnotL⟩ hall => hnotL (hall L hL)⟩,
    fun hs5 => by
      have hbf : DepthIndependentTC0LB bfvpWord := by
        by_contra hn_bf
        exact (hG.2.2.2.2.2.mp hn_bf) hs5
      have hn_tc0 := hnot_all_tc0.mp hbf
      exact hnot_all_wires.mpr fun hallW =>
        hn_tc0 fun L hL => inTC0Wires_implies_inTC0 (hallW L hL)⟩

/-- **Grand `TC⁰` Lower-Bound Amplification & `NC¹` Frontier Atlas
(`tc0_amplification_and_nc1_frontier_atlas`):**
Synthesizes all five pillars of the Allender–Koucký (`CCC 2008` / `JACM 2010`), Barrington
(`JCSS 1989`), Impagliazzo–Paturi–Saks (`SICOMP 1997`), and Pich (`APAL 2015` / `JCSS 2015`)
formalization into a single theorem:
1. `BarringtonS5AndSelfReducibilityPillar`: Barrington's `S_5` commutator, `NC¹`-completeness of
   `wordProblemS5Word`, and exact `k`-level block self-reducibility of `S_5` words, `UnaryBoolFn`
   chains, balanced trees, and `TC0MultiCircuit` compositions;
2. `AllenderKouckyTC0AmplificationPillar`: `O(n^{1 + 1/t})` downward amplification and
   super-polynomial `TC⁰ ⊊ NC¹` separation trigger for both gates and wires;
3. `AllenderKouckyACC0AmplificationPillar`: unconditional `InACC0 m ⊆ InLogDepthCircuit ⊆ InNC1`
   and `InACC0 m ⊆ InTC0Wires ⊆ InTC0`, `O(n^{1 + 1/t})` amplification, and two-sided `ACC⁰[m] ⊊ NC¹`;
4. `QuantifierSharpnessAndFixedPointPillar`: strict separation between `∀ d ∃ ε(d)` and `∃ ε ∀ d`,
   and fixed-point absorption under `d ↦ k * d`;
5. `CollapseAndVTC0HorizonPillar`: 7-way `TC⁰ = NC¹` collapse equivalence, `ALOGTIME = NC¹`
   7-tier tower, `CVP ≤ S_5 ↔ P ⊆ NC¹` & `KRWConjecture`, and `VTC⁰` witnessed-LB / Pich `TC⁰`-PRF
   unprovability & `AC⁰[m]`-Frege simulation bridge. -/
theorem tc0_amplification_and_nc1_frontier_atlas :
    BarringtonS5AndSelfReducibilityPillar ∧
    AllenderKouckyTC0AmplificationPillar ∧
    AllenderKouckyACC0AmplificationPillar ∧
    QuantifierSharpnessAndFixedPointPillar ∧
    CollapseAndVTC0HorizonPillar :=
  ⟨barrington_s5_and_block_self_reducibility_pillar,
   allender_koucky_tc0_amplification_pillar,
   allender_koucky_acc0_amplification_pillar,
   quantifier_sharpness_and_fixed_point_pillar,
   collapse_and_vtc0_horizon_pillar⟩

end PNP.TC0AmplificationAndFrontierAtlas
