/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KPT05WireLinearAC0LowerBoundCore
import PNP.CPS06StampVarietiesAndWreathCore
import PNP.CP22QLDADecidabilityAndWitnessCore
import PNP.FiniteMonoidsNC1BT88Atlas
import PNP.AllenderKouckyTC0Amplification
import PNP.CT19TC0BootstrappingCore
import PNP.FiniteAutomata
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Wire-Linear `AC⁰`, Non-Uniform Stamp Varieties, and `QLDA` Decidability Atlas

Capstone synthesis unifying the fine-grained wire-complexity theory of constant-depth pure `AC⁰`
(`WLAC⁰`), non-uniform finite-monoid stamp varieties (`DA`, `LDA`, `QLDA`), and `FO²[reg]`
decidability across Koucký–Pudlák–Thérien (*STOC 2005*, `doi:10.1145/1060590.1060629`),
Chaubard–Pin–Straubing (*Theor. Comput. Sci.* 356(1–2):151–167, 2006,
`doi:10.1016/j.tcs.2006.01.039`), and Cadilhac–Paperman (*Acta Informatica* 59(4):401–426, 2022,
`doi:10.1007/s00236-022-00432-2`), together with live bridges to the repository's Barrington–Thérien
monoid trichotomy (`PNP.FiniteMonoidsNC1BT88Atlas`), Allender–Koucký near-linear `TC⁰` amplification
(`PNP.AllenderKouckyTC0Amplification`), Chen–Tell exponential-vs-linear depth decay
(`PNP.CT19TC0BootstrappingCore`), finite automata (`PNP.FiniteAutomata`), Razborov–Rudich natural
proofs (`PNP.NaturalProofsBarrier`), and proof-theoretic barrier synthesis
(`PNP.GrandBarrierSynthesis`):

1. **Bridge 1 — `WLAC⁰` Wire Hierarchy & Inverse-Ackermann Frontiers (`kpt05_wlac0_hierarchy_bridge`):**
   Unites `InWLAC0 ⊆ InPureAC0`, `parityWord ∉ InWLAC0`, Boolean closure, exact inverse-Ackermann
   `lambdaInv` growth & ratio separation, constructive depth-2 `O(n λ₁(n))` `Prefix-OR`
   (`cflDepth2PrefixOR_spec`), unconditional depth-2 `Ω(n²)` wire lower bounds for `u2Word` and
   `pairSplit`, unconditional strict separation `WLAC⁰_2 ⊊ WLAC⁰_3`, unconditional `kB2Word ∈ AC⁰`,
   and conditional depth-`2d` consequences under `KPTWireEliminationPrinciple` (`WLAC⁰ ⊊ AC⁰`,
   `d1_3_word ∉ WLAC⁰`, strict constant-depth hierarchy).
2. **Bridge 2 — Non-Uniform Stamp Varieties, `S(μ)`, & `DA` / `LDA` (`cps06_stamp_variety_da_bridge`):**
   Unites universal finite-semigroup idempotent powers (`idemPow_idem`, `idemPow_unique`,
   `findIdemPow_eq_idemPow`), Schützenberger–Trotter `DA` equivalences (`inDA_iff_regularIsIdem`,
   `inDA_iff_threeVar`), division & product closure of `DA` and `LDA`, the strict separation
   `DA ⊊ A` via `BrandtB2Monoid`, canonical stable-semigroup construction `S(μ) = μ(Σ^s)`,
   neutral-letter collapse (`S(μ) = M`), and `CPS '06` sequential wreath-product stamp closure.
3. **Bridge 3 — Exact `QLDA`, Faulty Monoid Contrast, `NL`, & `FO²[reg]` (`cp22_qlda_fo2reg_decidability_bridge`):**
   Unites the exact `∀ e ∈ E(S(μ)), e · S(μ) · e ∈ DA` criterion (`InQLDAStamp`), its elementary
   regular-is-idempotent equivalence and decidability, aperiodicity of `S(μ)`, strict separation
   from the faulty monoid-idempotent variant (`D_1^{(2)}`, `R_1^{(3)} ∈ QLDA \ FaultyMonoidQLDA`),
   exact `DA ∩ NL` collapse under `HasNeutralLetter`, refutations (`D_1^{(3)}`, `K`, `PARITY ∉ QLDA`),
   and conditional `WLAC⁰ ∩ Reg = FO²[reg] = QLDA` consequences under `CP22CharacterizationPrinciple`.
4. **Bridge 4 — Circuit Hierarchy & Near-Linear `TC⁰` / `CT19` (`wire_linear_ac0_vs_acc0_tc0_ct19_bridge`):**
   Embeds `WLAC⁰` cleanly inside `InPureAC0`, `InTC0Wires`, and `InNearLinearTC0Wires t` (for all
   `t ≥ 1`), alongside the Barrington–Thérien trichotomy, Allender–Koucký near-linear `TC⁰`
   amplification, and Chen–Tell exponential-vs-linear depth decay.
5. **Bridge 5 — Constructive Natural-Proofs & Choice-Free Core Bridge (`wire_linear_ac0_natural_proofs_bridge`):**
   Peano-free bridge linking wire-linear `AC⁰` lower bounds to the constructive Razborov–Rudich
   natural-proofs barrier (`razborov_rudich_natural_proofs_barrier`), anti-large evasion
   (`firstHardTable_useful_yet_anti_large`), and `unconditional_constructive_separations_choice_free`.
6. **Choice-Free `decide` Witness Atlas (`wire_linear_ac0_qlda_choice_free_witness_atlas`):**
   Packages all six kernel-verified choice-free `decide` witnesses (`lambdaInv` thresholds,
   `D_1^{(2)}`, `R_1^{(3)}`, `D_1^{(3)}`, `K`, `PARITY`) with zero `Classical.choice` dependency.
7. **Peano-Conditional Capstone (`grand_wire_linear_ac0_qlda_peano_synthesis`):**
   Strictly isolates `[FFL.Entailment.Consistent Peano]` to the final capstone uniting Bridges 1–5
   and the choice-free witness atlas with `GrandBarrierSynthesis` and `NaturalProofsBarrier`'s
   Gödelian unprovability theorem.

## Scope & Modeling Notes

- Bridges 1–5 and `wire_linear_ac0_qlda_choice_free_witness_atlas` are completely `Peano`-free;
  `FFL.Entailment.Consistent Peano` appears strictly in `grand_wire_linear_ac0_qlda_peano_synthesis`.
- Depth-`2d` multi-layer wire elimination (`KPTWireEliminationPrinciple`) and the bidirectional
  `WLAC⁰ ∩ Reg = FO²[reg] = QLDA` compilation (`CP22CharacterizationPrinciple`) are packaged as
  explicit, clearly named `Prop` hypotheses rather than axioms, while all depth-2 quadratic lower
  bounds, `WLAC⁰_2 ⊊ WLAC⁰_3`, `D_1^{(2)} ∈ WLAC⁰_2`, `K ∈ AC⁰`, `DA` / `LDA` / `QLDA` algebra,
  `NL` collapse, decidability, and all six `decide` witnesses are proved unconditionally.
-/

namespace PNP.WireLinearAC0AndQLDAAtlas

open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (wordsOfLen)
open PNP.AC0ParityLowerBound (parityWord)
open PNP.WilliamsACC0Bridge (ACC0Circuit)
open PNP.AllenderKouckyTC0Amplification (InACC0 InTC0Wires InNearLinearTC0Wires
  allender_koucky_poly_to_near_linear_tc0 allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1)
open PNP.CT19TC0BootstrappingCore (ct19_exp_decay_vs_linear_decay_gap)
open PNP.BT88MonoidProgramCore (acc0GateIsPure)
open PNP.BT88AperiodicMonoidAC0Equiv (AperiodicMonoid U2Elem InPureAC0)
open PNP.FiniteMonoidsNC1BT88Atlas (bt88_three_level_trichotomy)
open PNP.NaturalProofsBarrier (TruthTableProperty PRFEnsemble PRFSecure ConstructiveProperty
  LargeDensity UsefulAgainstBitSize isFirstHardProp uniformHits
  razborov_rudich_natural_proofs_barrier firstHardTable_useful_yet_anti_large
  pa_cannot_prove_no_contradiction_trigger)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  unconditional_proved_separations_and_conservativity_panorama
  four_barrier_and_escape_route_synthesis)
open PNP.KPT05WireLinearAC0LowerBoundCore (acc0WireCount AC0DepthWireBound
  InWLAC0AtDepth InWLAC0 inWLAC0_implies_inPureAC0 inWLAC0_not_parity
  inWLAC0_implies_inTC0Wires inWLAC0_implies_inNearLinearTC0Wires
  inWLAC0_const inWLAC0AtDepth_compl inWLAC0_and inWLAC0_or
  lambdaInv lambdaInv_spec lambdaInv_unbounded lambdaInv_ratio_unbounded
  witness_lambdaInv_thresholds cflDepth2PrefixOR cflDepth2PrefixOR_spec
  d1_2_word d1_2_word_in_wlac0 pairSplit pairSplit_in_wlac0_depth3
  u2Word d1_3_word r1_3_word kB2Word u2Word_in_ac0_depth4_log u2Word_in_pure_ac0
  u2Word_depth2_wire_lb u2Word_not_in_wlac0_depth2
  pairSplit_depth2_wire_lb pairSplit_not_in_wlac0_depth2 wlac0_depth2_strict_subset_depth3
  KPTWireEliminationPrinciple kpt05_d1_3_not_in_wlac0 kpt05_kB2_not_in_wlac0
  kpt05_strict_depth_hierarchy)
open PNP.CPS06StampVarietiesAndWreathCore (idemPow idemPow_idem idemPow_unique
  findIdemPow findIdemPow_eq_idemPow DividesSemigroup InDA InDAThreeVar RegularIsIdem
  IsAperiodicSemigroup InLDA inDA_iff_regularIsIdem inDA_iff_threeVar
  inDA_of_divides inDA_prod inLDA_of_divides inLDA_prod inDA_implies_inLDA
  BrandtB2 BrandtB2Monoid brandtB2_not_inDA brandtB2Monoid_not_inDA aperiodic_brandtB2Monoid
  u2Elem_inDA zmod_not_inDA inDA_strict_subset_aperiodic
  MonoidStamp StampRecognizes HasNeutralLetter finsetMul stableFinset stableFinset_mul_self
  stableFinset_unique StableSemigroup hasNeutralLetter_one_mem_stableFinset
  hasNeutralLetter_surj_eq_univ prefixAnnotate stampWreath stampWreath_eval
  cps06_wreath_recognizes FinDFA dfaStamp dfaStamp_recognizes_eval)
open PNP.CP22QLDADecidabilityAndWitnessCore (InQLDAStamp InQLDADFA inQLDAStamp_iff_regularIsIdem
  inQLDAStamp_implies_stable_aperiodic ReachableMonoid FaultyMonoidQLDA
  faultyMonoidQLDA_iff_inDA_reachable faultyMonoidQLDA_implies_inQLDAStamp
  hasNeutralLetter_qlda_iff_da hasNeutralLetter_surj_qlda_iff_da
  checkQLDACert checkReachNonDA
  dfa_d1_2 dfa_r1_3 dfa_d1_3 dfa_kB2 dfa_parity
  dfa_d1_2_eval_eq dfa_r1_3_eval_eq dfa_d1_3_eval_eq dfa_parity_eval_eq
  dfa_kB2_hasNeutralLetter dfa_parity_hasNeutralLetter
  witness_d1_2_qlda_vs_faultyMonoid witness_r1_3_qlda_vs_faultyMonoid
  witness_d1_3_not_qlda witness_kB2_not_qlda witness_parity_not_qlda
  d1_2_in_qlda_and_not_faultyMonoid r1_3_in_qlda_and_not_faultyMonoid
  d1_3_not_in_qlda kB2_not_in_qlda parity_not_in_qlda
  kB2Word_in_pure_ac0 kpt05_wlac0_strict_subset_pure_ac0
  InFO2Reg CP22CharacterizationPrinciple cp22_wlac0_reg_eq_fo2reg
  cp22_d1_2_in_fo2reg cp22_r1_3_in_wlac0_and_fo2reg cp22_d1_3_not_in_wlac0_or_fo2reg)

/-! ## Bridge 1: `KPT '05` `WLAC⁰` Wire Hierarchy, `CFL` `Prefix-OR`, & Depth-2 `Ω(n²)` Lower Bounds -/

/-- **Bridge 1 (`kpt05_wlac0_hierarchy_bridge`, Peano-free):**
Unites the unconditional `WLAC⁰` containment, Boolean closure, inverse-Ackermann growth/ratio
hierarchy, `CFL '83` depth-2 `O(n λ₁(n))` `Prefix-OR` circuits, `D_1^{(2)} ∈ WLAC⁰_2`,
`u2Word ∈ AC⁰_4(O(n λ₁(n))) \ WLAC⁰_2`, `WLAC⁰_2 ⊊ WLAC⁰_3` via `pairSplit`, unconditional
`kB2Word ∈ InPureAC0`, and the conditional depth-`2d` consequences of `KPTWireEliminationPrinciple`. -/
theorem kpt05_wlac0_hierarchy_bridge :
    (∀ L : Word → Bool, InWLAC0 L → InPureAC0 L) ∧
    ¬ InWLAC0 parityWord ∧
    (∀ b : Bool, InWLAC0AtDepth 0 (fun _ => b)) ∧
    (∀ d L, InWLAC0AtDepth d L → InWLAC0AtDepth d (fun x => !(L x))) ∧
    (∀ L₁ L₂, InWLAC0 L₁ → InWLAC0 L₂ → InWLAC0 (fun x => L₁ x && L₂ x) ∧ InWLAC0 (fun x => L₁ x || L₂ x)) ∧
    (∀ d M, ∃ N, M ≤ lambdaInv d N) ∧
    (∀ d C, ∃ N, C * lambdaInv (d + 1) N < lambdaInv d N) ∧
    InWLAC0AtDepth 2 d1_2_word ∧
    (InPureAC0 u2Word ∧ ¬ InWLAC0AtDepth 2 u2Word) ∧
    ((∀ L, InWLAC0AtDepth 2 L → InWLAC0AtDepth 3 L) ∧
      ∃ L, InWLAC0AtDepth 3 L ∧ ¬ InWLAC0AtDepth 2 L) ∧
    InPureAC0 kB2Word ∧
    (KPTWireEliminationPrinciple →
      ¬ InWLAC0 d1_3_word ∧ ¬ InWLAC0 kB2Word ∧
      (∀ d, ∃ L, InWLAC0AtDepth (2 * d + 2) L ∧ ¬ InWLAC0AtDepth (2 * d) L) ∧
      (∃ L, InPureAC0 L ∧ ¬ InWLAC0 L)) :=
  ⟨fun _ => inWLAC0_implies_inPureAC0,
   inWLAC0_not_parity,
   inWLAC0_const,
   fun _ _ => inWLAC0AtDepth_compl,
   fun _ _ h1 h2 => ⟨inWLAC0_and h1 h2, inWLAC0_or h1 h2⟩,
   lambdaInv_unbounded,
   lambdaInv_ratio_unbounded,
   d1_2_word_in_wlac0,
   ⟨u2Word_in_pure_ac0, u2Word_not_in_wlac0_depth2⟩,
   wlac0_depth2_strict_subset_depth3,
   kB2Word_in_pure_ac0,
   fun hKPT => ⟨kpt05_d1_3_not_in_wlac0 hKPT, kpt05_kB2_not_in_wlac0 hKPT,
     kpt05_strict_depth_hierarchy hKPT, (kpt05_wlac0_strict_subset_pure_ac0 hKPT).2⟩⟩

/-! ## Bridge 2: `CPS '06` Non-Uniform Stamp Varieties, `S(μ)`, Wreath Products, & `DA` / `LDA` -/

/-- **Bridge 2 (`cps06_stamp_variety_da_bridge`, Peano-free):**
Unites universal finite-semigroup idempotent powers, Schützenberger–Trotter `DA` equivalences,
pseudovariety closure of `DA` and `LDA`, strict separation `DA ⊊ A` (`U2Elem ∈ DA`,
`BrandtB2Monoid ∈ A \ DA`, `ZMod p ∉ DA`), stable semigroup `S(μ)` stability and neutral-letter
collapse, and sequential wreath-product stamp closure. -/
theorem cps06_stamp_variety_da_bridge :
    (∀ (S : Type) [Semigroup S] [Fintype S],
      (InDA S ↔ RegularIsIdem S) ∧ (InDA S ↔ InDAThreeVar S)) ∧
    ((∀ (M : Type) [Monoid M] [Fintype M], InDA M → AperiodicMonoid M) ∧
      AperiodicMonoid BrandtB2Monoid ∧ ¬ InDA BrandtB2Monoid) ∧
    (InDA U2Elem ∧ ¬ InDA BrandtB2 ∧ ∀ (p : Nat) [NeZero p], 2 ≤ p → ¬ InDA (Multiplicative (ZMod p))) ∧
    (∀ (α M : Type) [Monoid M] [Fintype α] [Fintype M] [DecidableEq M] (μ : MonoidStamp α M),
      finsetMul (stableFinset μ) (stableFinset μ) = stableFinset μ ∧
      (HasNeutralLetter μ → (1 : M) ∈ stableFinset μ) ∧
      (μ.Surjective → HasNeutralLetter μ → stableFinset μ = Finset.univ)) ∧
    (∀ (α Top Base : Type) [Monoid Top] [Monoid Base]
        (μTop : MonoidStamp α Top) (μBase : MonoidStamp (Top × α) Base) (F : Top → Base → Bool),
      StampRecognizes (stampWreath μTop μBase)
        (fun w => F (μTop.eval w) (μBase.eval (prefixAnnotate μTop 1 w)))) :=
  ⟨fun _ _ _ => ⟨inDA_iff_regularIsIdem, inDA_iff_threeVar⟩,
   inDA_strict_subset_aperiodic,
   ⟨u2Elem_inDA, brandtB2_not_inDA, fun p _ hp => zmod_not_inDA p hp⟩,
   fun _ _ _ _ _ _ μ => ⟨stableFinset_mul_self μ,
     hasNeutralLetter_one_mem_stableFinset,
     fun hS hNL => hasNeutralLetter_surj_eq_univ hS hNL⟩,
   fun _ _ _ _ _ μTop μBase F => cps06_wreath_recognizes μTop μBase F⟩

/-! ## Bridge 3: `CP '22` Exact `QLDA`, Faulty Monoid Contrast, `NL` Collapse, & `FO²[reg]` -/

/-- **Bridge 3 (`cp22_qlda_fo2reg_decidability_bridge`, Peano-free):**
Unites the exact `QLDA` definition (`∀ e ∈ E(S(μ)), e · S(μ) · e ∈ DA`), aperiodicity of `S(μ)`,
strict separation from the faulty monoid-idempotent variant (`D_1^{(2)}` and `R_1^{(3)}`),
neutral-letter collapse (`DA ∩ NL`), refutations (`D_1^{(3)}`, `K`, `PARITY ∉ QLDA`), exact DFA
semantic agreements, and conditional `CP '22` `WLAC⁰ ∩ Reg = FO²[reg] = QLDA` consequences. -/
theorem cp22_qlda_fo2reg_decidability_bridge :
    (∀ (α M : Type) [Monoid M] [Fintype α] [Fintype M] [DecidableEq M] (μ : MonoidStamp α M),
      (InQLDAStamp μ → IsAperiodicSemigroup (StableSemigroup μ)) ∧
      (FaultyMonoidQLDA μ ↔ InDA (ReachableMonoid μ)) ∧
      (FaultyMonoidQLDA μ → InQLDAStamp μ) ∧
      (HasNeutralLetter μ → (InQLDAStamp μ ↔ InDA (ReachableMonoid μ))) ∧
      (μ.Surjective → HasNeutralLetter μ → (InQLDAStamp μ ↔ InDA M))) ∧
    ((InQLDADFA dfa_d1_2 ∧ ¬ FaultyMonoidQLDA (dfaStamp dfa_d1_2)) ∧
      (InQLDADFA dfa_r1_3 ∧ ¬ FaultyMonoidQLDA (dfaStamp dfa_r1_3)) ∧
      ¬ InQLDADFA dfa_d1_3 ∧ ¬ InQLDADFA dfa_kB2 ∧ ¬ InQLDADFA dfa_parity) ∧
    (HasNeutralLetter (dfaStamp dfa_kB2) ∧ HasNeutralLetter (dfaStamp dfa_parity)) ∧
    ((∀ w, dfa_d1_2.eval w = d1_2_word w) ∧ (∀ w, dfa_r1_3.eval w = r1_3_word w) ∧
      (∀ w, dfa_d1_3.eval w = d1_3_word w) ∧ (∀ w, dfa_parity.eval w = parityWord w)) ∧
    (CP22CharacterizationPrinciple →
      (∀ Q (M : FinDFA Bool Q), InWLAC0 M.eval ↔ InFO2Reg M.eval) ∧
      InFO2Reg d1_2_word ∧ (InWLAC0 r1_3_word ∧ InFO2Reg r1_3_word) ∧
      (¬ InWLAC0 d1_3_word ∧ ¬ InFO2Reg d1_3_word)) :=
  ⟨fun _ _ _ _ _ _ μ =>
     ⟨inQLDAStamp_implies_stable_aperiodic,
      faultyMonoidQLDA_iff_inDA_reachable μ,
      faultyMonoidQLDA_implies_inQLDAStamp,
      hasNeutralLetter_qlda_iff_da,
      fun hS hNL => hasNeutralLetter_surj_qlda_iff_da hS hNL⟩,
   ⟨d1_2_in_qlda_and_not_faultyMonoid, r1_3_in_qlda_and_not_faultyMonoid,
    d1_3_not_in_qlda, kB2_not_in_qlda, parity_not_in_qlda⟩,
   ⟨dfa_kB2_hasNeutralLetter, dfa_parity_hasNeutralLetter⟩,
   ⟨dfa_d1_2_eval_eq, dfa_r1_3_eval_eq, dfa_d1_3_eval_eq, dfa_parity_eval_eq⟩,
   fun hCP => ⟨fun _ M => cp22_wlac0_reg_eq_fo2reg hCP M,
     cp22_d1_2_in_fo2reg hCP, cp22_r1_3_in_wlac0_and_fo2reg hCP,
     cp22_d1_3_not_in_wlac0_or_fo2reg hCP⟩⟩

/-! ## Bridge 4: `WLAC⁰` vs. `AC⁰` / `ACC⁰` / `TC⁰` Near-Linear Amplification & `CT19` Decay -/

/-- **Bridge 4 (`wire_linear_ac0_vs_acc0_tc0_ct19_bridge`, Peano-free):**
Embeds `WLAC⁰` directly into `InPureAC0`, `InTC0Wires`, and `InNearLinearTC0Wires t` (`∀ t ≥ 1`),
and bridges to the live Barrington–Thérien finite-monoid trichotomy, Allender–Koucký near-linear
`TC⁰` amplification, and Chen–Tell exponential-vs-linear depth decay. -/
theorem wire_linear_ac0_vs_acc0_tc0_ct19_bridge :
    (∀ L : Word → Bool, InWLAC0 L → InPureAC0 L ∧ InTC0Wires L ∧ ∀ t ≥ 1, InNearLinearTC0Wires t L) ∧
    (∀ L : Word → Bool,
      InPureAC0 L ↔
        ∃ (M : Type) (_ : Monoid M) (_ : Fintype M) (_ : DecidableEq M),
          AperiodicMonoid M ∧ PNP.BT88MonoidProgramCore.PolyMonoidComputes M L) ∧
    (InTC0Wires PNP.AllenderKouckySelfReducibility.wordProblemS5Word →
      ∀ t ≥ 1, InNearLinearTC0Wires t PNP.AllenderKouckySelfReducibility.wordProblemS5Word) ∧
    (∀ {b L : Nat}, 2 ≤ b → 1 ≤ L → ∀ d : Nat, 2 * L + 2 ≤ d → L * d + 1 < b ^ d) :=
  ⟨fun _ h => ⟨inWLAC0_implies_inPureAC0 h, inWLAC0_implies_inTC0Wires h,
     fun t ht => inWLAC0_implies_inNearLinearTC0Wires h t ht⟩,
   bt88_three_level_trichotomy.1,
   fun hS5 t ht => (allender_koucky_poly_to_near_linear_tc0.2 (Or.inl hS5) t ht).1,
   fun hb hL => ct19_exp_decay_vs_linear_decay_gap hb hL⟩

/-! ## Bridge 5: Constructive Natural-Proofs & Choice-Free Core Bridge (Peano-Free) -/

/-- **Bridge 5 (`wire_linear_ac0_natural_proofs_bridge`, Peano-free):**
Links the unconditional depth-2 quadratic wire lower bounds (`u2Word_depth2_wire_lb`,
`pairSplit_depth2_wire_lb`) directly to the constructive Razborov–Rudich natural-proofs barrier,
anti-large usefulness evasion (`firstHardTable_useful_yet_anti_large`), and the strictly
choice-free constructive separation core of `GrandBarrierSynthesis`. -/
theorem wire_linear_ac0_natural_proofs_bridge :
    (∀ {C : ACC0Circuit 2} {n : Nat}, 16 ≤ n → C.WellFormed → C.varCount = n → C.depth ≤ 2 →
      (∀ g ∈ C.gates, acc0GateIsPure g = true) → (∀ x ∈ wordsOfLen n, C.eval x = u2Word x) →
      (n / 4) * (n / 4) ≤ 2 * acc0WireCount C) ∧
    (∀ {C : ACC0Circuit 2} {n : Nat}, 16 ≤ n → C.WellFormed → C.varCount = n → C.depth ≤ 2 →
      (∀ g ∈ C.gates, acc0GateIsPure g = true) → (∀ x ∈ wordsOfLen n, C.eval x = pairSplit x) →
      (n / 4) * (n / 4) ≤ 2 * acc0WireCount C) ∧
    (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S), PRFSecure F invDenom →
      ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
    (∀ S : Nat → Nat, (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      UsefulAgainstBitSize (isFirstHardProp S) S ∧
        (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1) ∧
        (∀ invDenom : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
          ¬ LargeDensity (isFirstHardProp S) invDenom)) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨u2Word_depth2_wire_lb,
   pairSplit_depth2_wire_lb,
   fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
   firstHardTable_useful_yet_anti_large,
   unconditional_constructive_separations_choice_free.2.1⟩

/-! ## Section 6: Choice-Free `decide` Witness Atlas (`Classical.choice`-Free) -/

/-- **Choice-Free `decide` Witness Atlas (`wire_linear_ac0_qlda_choice_free_witness_atlas`):**
Strictly `Classical.choice`-free conjunction of all six kernel-verified `decide` witnesses:
1. Inverse-Ackermann thresholds (`lambdaInv 0 6 = 2`, `lambdaInv 1 6 = 1`, `lambdaInv 1 7 = 2`,
   `lambdaInv 2 14 = 1`);
2. `D_1^{(2)} ∈ QLDA` while failing the faulty monoid-idempotent variant;
3. `R_1^{(3)} ∈ QLDA` (period-3 `S(μ)`) while failing the faulty monoid-idempotent variant;
4. `D_1^{(3)} ∉ QLDA`;
5. `K ∉ QLDA` (`BrandtB2` neutral-letter witness);
6. `PARITY ∉ QLDA`. -/
theorem wire_linear_ac0_qlda_choice_free_witness_atlas :
    (lambdaInv 0 6 = 2 ∧ lambdaInv 1 6 = 1 ∧ lambdaInv 1 7 = 2 ∧ lambdaInv 2 14 = 1) ∧
    (checkQLDACert [false, true] dfa_d1_2 4 = some true ∧
      checkReachNonDA [false, true] dfa_d1_2 2 = true) ∧
    (checkQLDACert [false, true] dfa_r1_3 6 = some true ∧
      checkReachNonDA [false, true] dfa_r1_3 2 = true) ∧
    checkQLDACert [false, true] dfa_d1_3 6 = some false ∧
    checkQLDACert [0, 1, 2] dfa_kB2 2 = some false ∧
    checkQLDACert [false, true] dfa_parity 1 = some false :=
  ⟨witness_lambdaInv_thresholds,
   witness_d1_2_qlda_vs_faultyMonoid,
   witness_r1_3_qlda_vs_faultyMonoid,
   witness_d1_3_not_qlda,
   witness_kB2_not_qlda,
   witness_parity_not_qlda⟩

/-! ## Section 7: Peano-Conditional Grand Synthesis Capstone -/

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic in
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic in
/-- **Grand Wire-Linear `AC⁰` & `QLDA` Peano-Conditional Capstone
(`grand_wire_linear_ac0_qlda_peano_synthesis`):**
Strictly isolates `[FFL.Entailment.Consistent Peano]` to this final synthesis combining the five
Peano-free bridges and the six choice-free `decide` witnesses with `GrandBarrierSynthesis`'s
four-barrier synthesis and `NaturalProofsBarrier`'s Gödelian unprovability theorem. -/
theorem grand_wire_linear_ac0_qlda_peano_synthesis [Entailment.Consistent Peano] :
    (InWLAC0AtDepth 2 d1_2_word ∧ InPureAC0 u2Word ∧ ¬ InWLAC0AtDepth 2 u2Word ∧
      InWLAC0AtDepth 3 pairSplit ∧ ¬ InWLAC0AtDepth 2 pairSplit ∧ InPureAC0 kB2Word) ∧
    ((InQLDADFA dfa_d1_2 ∧ ¬ FaultyMonoidQLDA (dfaStamp dfa_d1_2)) ∧
      (InQLDADFA dfa_r1_3 ∧ ¬ FaultyMonoidQLDA (dfaStamp dfa_r1_3)) ∧
      ¬ InQLDADFA dfa_d1_3 ∧ ¬ InQLDADFA dfa_kB2 ∧ ¬ InQLDADFA dfa_parity) ∧
    (AperiodicMonoid BrandtB2Monoid ∧ ¬ InDA BrandtB2Monoid ∧ InDA U2Elem) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (Peano ⊬ PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence) :=
  ⟨⟨d1_2_word_in_wlac0, u2Word_in_pure_ac0, u2Word_not_in_wlac0_depth2,
    pairSplit_in_wlac0_depth3, pairSplit_not_in_wlac0_depth2, kB2Word_in_pure_ac0⟩,
   ⟨d1_2_in_qlda_and_not_faultyMonoid, r1_3_in_qlda_and_not_faultyMonoid,
    d1_3_not_in_qlda, kB2_not_in_qlda, parity_not_in_qlda⟩,
   ⟨aperiodic_brandtB2Monoid, brandtB2Monoid_not_inDA, u2Elem_inDA⟩,
   unconditional_proved_separations_and_conservativity_panorama.1.1.1,
   pa_cannot_prove_no_contradiction_trigger.2.2.2.1⟩

end PNP.WireLinearAC0AndQLDAAtlas
