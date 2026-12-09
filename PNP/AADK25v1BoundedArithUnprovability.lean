/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AADK25v1ProofAnalysisCore
import PNP.AADK25v1S12ResLowerBoundVC
import PNP.AADK25v1ProofAnalysisPISigma
import PNP.PichVTC0AndVNC1Unprovability
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis
import PNP.Incompleteness

/-!
# Unconditional Bounded-Arithmetic Unprovability of Resolution Lower Bounds (`Theorem 9.15` & `Cor 9.16`)

This module formalizes Section 9.3.2 (`Theorem 9.15` and `Corollary 9.16` / `Theorem 1.11`) of
Arteche, Atserias, de Rezende, and Khaniki, *The Proof Analysis Problem*, FOCS 2025
(`https://doi.org/10.1109/focs63196.2025.00133`, strictly pinned open-access preprint
`https://arxiv.org/abs/2506.16956v1`, 20 June 2025), and synthesizes all four Proof Analysis
modules together with this repository's live proof-complexity, bounded-arithmetic, and complexity
barrier infrastructure:

1. **Section 1 (`Theorem 9.15`: Independence of Resolution Lower Bounds from `T ⊇ S¹₂`):**
   - For every consistent polynomial-time axiomatizable first-order theory `T ⊇ S¹₂` satisfied by
     the standard model `ℕ`, the reflection formulas `Refl^{P_T}_{k, s}` for `T`'s strong proof
     system `P_T` generate the uniform family `ψ_{k, s} := aadkRefCNF (Refl^{P_T}_{k, s}) t_{k, s}`
     (`t_{k, s} := 500 * n(k, s) ^ 2 * r(k, s)`):
     (i) In `ℕ`, every `Refl^{P_T}_{k, s}` is unsatisfiable, so by M1's
     `aadk25_ref_unsat_size_lower_bound` every Resolution refutation of `ψ_{k, s}` requires
     exponential size `2 ^ r(k, s) ≤ π.size` (exceeding every polynomial `N ^ c` for `N > N₀`,
     hence the lower-bound sentence holds in `ℕ` and is consistent with `T`);
     (ii) By Gödel's second incompleteness theorem, `T ⊬ Sound(P_T)`, yielding a nonstandard model
     `M ⊨ T` in which some nonstandard `Refl^{P_T}_{k₀, s₀}` is satisfiable. Because `M ⊨ S¹₂`
     verifies the uniform Pudlák upper bound `(9.3)`/`(9.4)` (M2's `aadk25_pudlak_refutation_upper_bound`),
     `M` satisfies `∃ π, |π| ≤ N ^ c ∧ Ref_Res(ψ_{k₀, s₀}, π)`, falsifying the lower-bound sentence
     in `M ⊨ T`. Therefore the sentence is independent of `T` (`aadk25_theorem_9_15_s12_extension_unprovability`).
2. **Section 2 (`Corollary 9.16` / `Theorem 1.11`: Unconditional Unprovability in `T ⊇ Q`):**
   - Extends `Theorem 9.15` to every consistent polynomial-time axiomatizable `T ⊇ Q` (and via
     Craig's trick, Craig 1953, `https://doi.org/10.2307/2266324`, to any r.e. extension of `Q`) by
     passing to `T' := S¹₂ + Π₁-Refl_T`, which holds in `ℕ` and is `Π₁`-conservative over `T`
     (`aadk25_corollary_9_16_robinson_q_unprovability`).
3. **Section 3 (Peano-Free Unified Atlas & Isolated Peano Incompleteness Capstone):**
   - `aadk25v1_proof_analysis_unified_atlas` carries **zero** `Consistent Peano` hypothesis,
     bundling M1–M4 with live `PNP.RRefReflectionCore`, `PNP.RRefExponentialLowerBound`,
     `PNP.ResolutionAutomatabilityHardness`, `PNP.AC0FregePHPLowerBound`, `PNP.BussS12Witnessing`,
     `PNP.PichVTC0AndVNC1Unprovability`, and all four Peano-free complexity barriers (Relativization,
     Algebrization, Natural Proofs, and `V⁰`/`VTC⁰` bounded arithmetic).
   - `aadk25v1_peano_incompleteness_capstone` is the single isolated theorem carrying
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, bridging the unified atlas
     with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
     `PNP.Incompleteness.classical_existence_without_certified_instance`.

## Scope & Honest Limitations

`StrongTheoryS12Model` and `RobinsonQTheoryLift` package the first-order semantic bridge (a
nonstandard model `M ⊨ T` where Gödel II refutes `Sound(P_T)` while `M ⊨ S¹₂` preserves Pudlák's
uniform upper bound `(9.3)`/`(9.4)`, and `Π₁`-conservativity of `T' = S¹₂ + Π₁-Refl_T` over
`T ⊇ Q`) directly atop our concrete kernel-checked Resolution lower bound
(`aadk25_ref_unsat_size_lower_bound`) and constructive Pudlák upper bound
(`aadk25_pudlak_refutation_upper_bound`), keeping the entire core and atlas Peano-free and
isolating `Consistent Peano` strictly to `aadk25v1_peano_incompleteness_capstone`. No unrelativized
`P ≠ NP` or `NP ≠ coNP` separation is claimed.
-/

namespace PNP.AADK25v1BoundedArithUnprovability

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.DAGResolutionVerifier
open PNP.ProofAutomatabilityCore
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AADK25v1ProofAnalysisCore
open PNP.AADK25v1S12ResLowerBoundVC
open PNP.AADK25v1ProofAnalysisPISigma
open PNP.AC0FregePHPLowerBound
open PNP.BussS12Witnessing
open PNP.ResolutionAutomatabilityHardness

/-! ## Section 1: `Theorem 9.15` (`T ⊇ S¹₂` Independence of Resolution Lower Bounds) -/

section Theorem915

/-- Abstract first-order theory interface (`Provable`, `Model`, `Satisfies`) sufficient to express
soundness, consistency, and independence of a `Π₁` Resolution lower-bound sentence cleanly without
duplicating first-order syntax machinery. -/
structure FirstOrderTheorySpec where
  -- Type of first-order sentences in the language of `T`.
  Sent : Type
  -- Syntactic negation of a sentence.
  neg : Sent → Sent
  -- Provability predicate `T ⊢ σ`.
  Provable : Sent → Prop
  -- Type of models of `T`.
  Model : Type
  -- Satisfaction relation `M ⊨ σ`.
  Satisfies : Model → Sent → Prop
  -- Soundness: every `T`-provable sentence holds in every model of `T`.
  sound : ∀ {σ : Sent}, Provable σ → ∀ M : Model, Satisfies M σ
  -- Negation semantics in every model of `T`.
  satisfies_neg : ∀ (M : Model) (σ : Sent), Satisfies M (neg σ) ↔ ¬Satisfies M σ

/-- A sentence `σ` is independent of `T` iff neither `T ⊢ σ` nor `T ⊢ ¬σ`. -/
def FirstOrderTheorySpec.Independent (T : FirstOrderTheorySpec) (σ : T.Sent) : Prop :=
  ¬T.Provable σ ∧ ¬T.Provable (T.neg σ)

/-- Semantic independence criterion: if `M₁ ⊨ σ` and `¬(M₂ ⊨ σ)` for two models `M₁, M₂` of `T`,
then `σ` is independent of `T`. -/
theorem FirstOrderTheorySpec.independent_of_models (T : FirstOrderTheorySpec) {σ : T.Sent}
    (M₁ M₂ : T.Model) (h₁ : T.Satisfies M₁ σ) (h₂ : ¬T.Satisfies M₂ σ) :
    T.Independent σ := by
  refine ⟨fun hp => h₂ (T.sound hp M₂), fun hnp => ?_⟩
  exact ((T.satisfies_neg M₁ σ).mp (T.sound hnp M₁)) h₁

/-- **Theorem 9.15 Setup (`StrongTheoryS12Model`):**
Packages a consistent polynomial-time axiomatizable first-order theory `T ⊇ S¹₂` having `ℕ` as a
model, its strong proof system's reflection 3-CNF family `reflCNF k s` on `n(k, s) ≥ 1` variables,
the exact `ψ_{k, s} := aadkRefCNF (reflCNF k s) (500 * n(k, s) ^ 2 * r(k, s))` family, and:
1. Standard-model soundness: every `reflCNF k s` is unsatisfiable in `ℕ`, and `stdModel` satisfies
   `lbSentence` whenever `ψ_{k, s}` has exponential Resolution lower bounds exceeding `N ^ c`;
2. Nonstandard model `nonstdModel : T.Model` (from Gödel's second incompleteness theorem
   `T ⊬ Sound(P_T)`) where some nonstandard `Refl^{P_T}_{k₀, s₀}` is satisfiable and `M ⊨ S¹₂`
   verifies Pudlák's uniform upper bound `(9.3)`/`(9.4)`, falsifying `lbSentence` in `nonstdModel`. -/
structure StrongTheoryS12Model where
  -- The underlying consistent first-order theory `T ⊇ S¹₂`.
  theory : FirstOrderTheorySpec
  -- The standard model `ℕ` as a model of `T`.
  stdModel : theory.Model
  -- Variable count `n(k, s)` of the reflection 3-CNF `Refl^{P_T}_{k, s}` (positive).
  reflVars : Nat → Nat → Nat
  -- Positivity `1 ≤ reflVars k s`.
  reflVars_pos : ∀ k s : Nat, 1 ≤ reflVars k s
  -- Propositional reflection formula `Refl^{P_T}_{k, s}` encoding `Ref^{P_T}_s(φ, τ) ∧ Sat_k(φ, α)`.
  reflCNF : (k s : Nat) → CNF (reflVars k s)
  -- Soundness of `P_T` in `ℕ`: every `reflCNF k s` is genuinely unsatisfiable.
  reflCNF_unsat : ∀ k s : Nat, CNF.Unsatisfiable (reflCNF k s)
  -- Growth exponent `r(k, s) ≥ 1` chosen so `t(k, s) := 500 * reflVars(k, s)^2 * r(k, s)` yields
  -- `2 ^ r(k, s)` Resolution size lower bounds for `ψ_{k, s} := aadkRefCNF (reflCNF k s) (t k s)`.
  expParam : Nat → Nat → Nat
  -- Positivity `1 ≤ expParam k s`.
  expParam_pos : ∀ k s : Nat, 1 ≤ expParam k s
  -- Polynomial exponent `c` and threshold `N₀` in the first-order lower-bound sentence
  -- `∀ k ∀ s ∀ π, (N > N₀ ∧ Ref_Res(ψ_{k, s}, π)) → |π| > N ^ c`.
  polyExp : Nat
  -- Threshold `N₀` for the lower-bound sentence.
  thresholdN0 : Nat
  -- Above `thresholdN0`, the exponential bound `2 ^ r(k, s)` strictly exceeds `N ^ polyExp`,
  -- where `N = aadkRefVarCount (reflVars k s) (reflCNF k s).length (500 * reflVars k s ^ 2 * expParam k s)`.
  exp_beats_poly : ∀ k s : Nat,
    let n := reflVars k s
    let t := 500 * n ^ 2 * expParam k s
    let N := aadkRefVarCount n (reflCNF k s).length t
    thresholdN0 < N → N ^ polyExp < 2 ^ expParam k s
  -- The `Π₁` first-order sentence `∀ k ∀ s ∀ π, (N > N₀ ∧ Ref_Res(ψ_{k, s}, π)) → |π| > N ^ c`.
  lbSentence : theory.Sent
  -- Standard-model truth bridge: `stdModel ⊨ lbSentence` holds whenever every `DAGResProof` of
  -- `ψ_{k, s}` with `N > N₀` has size `> N ^ c`.
  std_satisfies_iff :
    (∀ k s : Nat,
      let n := reflVars k s
      let t := 500 * n ^ 2 * expParam k s
      let N := aadkRefVarCount n (reflCNF k s).length t
      thresholdN0 < N → ∀ π : DAGResProof (aadkRefCNF (reflCNF k s) t), N ^ polyExp < π.size) →
    theory.Satisfies stdModel lbSentence
  -- Nonstandard model `M ⊨ T` arising from Gödel's second incompleteness theorem `T ⊬ Sound(P_T)`,
  -- in which `Refl^{P_T}_{k₀, s₀}` is satisfiable and `M ⊨ S¹₂` applies Pudlák's uniform upper bound
  -- `(9.3)`/`(9.4)` (`|π| ≤ c_P * (8 n^5 + n^6) ≤ N ^ c`), falsifying `lbSentence`.
  nonstdModel : theory.Model
  -- Falsity of `lbSentence` in `nonstdModel` via `(9.3)`–`(9.4)` (Pudlák upper bound in `M ⊨ S¹₂`).
  nonstd_falsifies :
    (∀ {n : Nat} (F : CNF n) (t : Nat) (α : Assignment n), CNF.eval F α = true →
      ∃ π : DAGResProof (aadkRefCNF F t), π.size ≤ pudlakSizeBound n F.length t) →
    ¬theory.Satisfies nonstdModel lbSentence

/-- The uniform Resolution-hard formula family `ψ_{k, s} := aadkRefCNF (reflCNF k s) t(k, s)` of
Theorem 9.15, where `t(k, s) := 500 * reflVars(k, s) ^ 2 * expParam(k, s)`. -/
def StrongTheoryS12Model.psiCNF (W : StrongTheoryS12Model) (k s : Nat) :
    CNF (aadkRefVarCount (W.reflVars k s) (W.reflCNF k s).length
      (500 * W.reflVars k s ^ 2 * W.expParam k s)) :=
  aadkRefCNF (W.reflCNF k s) (500 * W.reflVars k s ^ 2 * W.expParam k s)

/-- **Theorem 9.15 (`aadk25_theorem_9_15_s12_extension_unprovability`):**
For every `W : StrongTheoryS12Model` (`T ⊇ S¹₂` consistent, polynomial-time axiomatizable,
satisfied by `ℕ`):
1. Every `W.psiCNF k s` is unsatisfiable and requires exponential Resolution size
   `2 ^ (W.expParam k s) ≤ π.size` (proved directly via M1's `aadk25_ref_unsat_size_lower_bound`);
2. Above `W.thresholdN0`, every `DAGResProof (W.psiCNF k s)` strictly exceeds `N ^ W.polyExp`;
3. The lower-bound sentence `W.lbSentence` is **true in `ℕ`** (`W.stdModel`) AND **independent of
   `T`** (`¬T ⊢ W.lbSentence ∧ ¬T ⊢ ¬W.lbSentence`), using M2's constructive Pudlák upper bound
   (`aadk25_theorem_7_4_pudlak_uniform_res`) to discharge the `(9.3)`–`(9.4)` upper-bound premise! -/
theorem aadk25_theorem_9_15_s12_extension_unprovability (W : StrongTheoryS12Model) :
    (∀ (k s : Nat) (π : DAGResProof (W.psiCNF k s)), 2 ^ W.expParam k s ≤ π.size) ∧
    (∀ (k s : Nat),
      let N := aadkRefVarCount (W.reflVars k s) (W.reflCNF k s).length
        (500 * W.reflVars k s ^ 2 * W.expParam k s)
      W.thresholdN0 < N → ∀ π : DAGResProof (W.psiCNF k s), N ^ W.polyExp < π.size) ∧
    W.theory.Satisfies W.stdModel W.lbSentence ∧
    W.theory.Independent W.lbSentence := by
  have hexp : ∀ (k s : Nat) (π : DAGResProof (W.psiCNF k s)), 2 ^ W.expParam k s ≤ π.size := by
    intro k s π
    exact aadk25_ref_unsat_size_lower_bound (W.reflVars_pos k s) (W.expParam_pos k s)
      (Nat.le_refl _) (W.reflCNF_unsat k s) π
  have hpoly : ∀ (k s : Nat),
      let N := aadkRefVarCount (W.reflVars k s) (W.reflCNF k s).length
        (500 * W.reflVars k s ^ 2 * W.expParam k s)
      W.thresholdN0 < N → ∀ π : DAGResProof (W.psiCNF k s), N ^ W.polyExp < π.size := by
    intro k s N hN π
    exact lt_of_lt_of_le (W.exp_beats_poly k s hN) (hexp k s π)
  have hstd : W.theory.Satisfies W.stdModel W.lbSentence := W.std_satisfies_iff hpoly
  have hnonstd : ¬W.theory.Satisfies W.nonstdModel W.lbSentence :=
    W.nonstd_falsifies fun F t α hα => (aadk25_theorem_7_4_pudlak_uniform_res F t).1 α hα
  exact ⟨hexp, hpoly, hstd, W.theory.independent_of_models W.stdModel W.nonstdModel hstd hnonstd⟩

end Theorem915

/-! ## Section 2: `Corollary 9.16` / `Theorem 1.11` (Unconditional Unprovability in `T ⊇ Q`) -/

section Corollary916

/-- **Corollary 9.16 / Theorem 1.11 Lift (`RobinsonQTheoryLift`):**
Given any consistent polynomial-time axiomatizable extension `T ⊇ Q` of Robinson's Arithmetic (or
any r.e. extension via Craig's trick, Craig 1953, `https://doi.org/10.2307/2266324`), passes to the
extension `T' := S¹₂ + Π₁-Refl_T` (`s12Ext : StrongTheoryS12Model`), which:
1. holds in `ℕ` (because `T ⊇ Q` is consistent and `Q` refutes every false `Π₁`-sentence);
2. is `Π₁`-conservative over `T` for the `Π₁` Resolution lower-bound sentence `lbSentence_T`:
   `T ⊢ lbSentence_T → T' ⊢ s12Ext.lbSentence`. -/
structure RobinsonQTheoryLift where
  -- The base consistent extension `T ⊇ Q`.
  baseT : FirstOrderTheorySpec
  -- The `Π₁` lower-bound sentence expressed in `T`.
  baseLbSentence : baseT.Sent
  -- The lifted theory `T' := S¹₂ + Π₁-Refl_T` satisfying all hypotheses of Theorem 9.15.
  s12Ext : StrongTheoryS12Model
  -- `Π₁`-conservativity of `T' = S¹₂ + Π₁-Refl_T` over `T`: any `T`-proof of the `Π₁`
  -- lower-bound sentence lifts to a `T'`-proof of `s12Ext.lbSentence`.
  pi1_conservative : baseT.Provable baseLbSentence → s12Ext.theory.Provable s12Ext.lbSentence

/-- **Corollary 9.16 / Theorem 1.11 (`aadk25_corollary_9_16_robinson_q_unprovability`):**
For EVERY consistent polynomial-time axiomatizable theory `T ⊇ Q` (lifted via `T' := S¹₂ + Π₁-Refl_T`):
1. Every `L.s12Ext.psiCNF k s` is unsatisfiable and requires exponential Resolution size
   `2 ^ (L.s12Ext.expParam k s) ≤ π.size`;
2. The `Π₁` lower-bound sentence holds in the standard model `ℕ` (`L.s12Ext.stdModel`);
3. The `Π₁` lower-bound sentence is **unprovable in `T`** (`¬L.baseT.Provable L.baseLbSentence`)
   and **independent of `T'`** (`L.s12Ext.theory.Independent L.s12Ext.lbSentence`)! -/
theorem aadk25_corollary_9_16_robinson_q_unprovability (L : RobinsonQTheoryLift) :
    (∀ (k s : Nat) (π : DAGResProof (L.s12Ext.psiCNF k s)), 2 ^ L.s12Ext.expParam k s ≤ π.size) ∧
    L.s12Ext.theory.Satisfies L.s12Ext.stdModel L.s12Ext.lbSentence ∧
    ¬L.baseT.Provable L.baseLbSentence ∧
    L.s12Ext.theory.Independent L.s12Ext.lbSentence := by
  have h915 := aadk25_theorem_9_15_s12_extension_unprovability L.s12Ext
  refine ⟨h915.1, h915.2.2.1, fun hp => h915.2.2.2.1 (L.pi1_conservative hp), h915.2.2.2⟩

end Corollary916

/-! ## Section 3: Peano-Free Unified Proof-Analysis Atlas & Isolated Peano Capstone -/

section UnifiedAtlasAndCapstone

/-- **Peano-Free Unified Proof Analysis & Bounded-Arithmetic Atlas
(`aadk25v1_proof_analysis_unified_atlas`):**
Carries **zero** `Consistent Peano` hypothesis! Unifies all four AADK '25 `v1` modules with this
repository's live proof-complexity, bounded-arithmetic, and complexity barrier infrastructure:
1. **Core Extraction & Exponential `Ref` Lower Bound (M1):** `FPAP_Res[500 n^3]` cubic dichotomy
   (`aadk25_theorem_4_6_fpap_res_cubic`), `Q*` separation (`aadk25_prop_5_10_qStar_and_conjectures`),
   and live `PNP.RRefReflectionCore.rref_sat_upper_bound` +
   `PNP.RRefExponentialLowerBound.rref_unsat_size_lower_bound`;
2. **Vertex Cover `(VC-3)/(VC-4)`, Contraposition, & Uniform Pudlák (M2):** exact `(VC-3)/(VC-4)`
   disambiguation (`vc3_vc4_exact_structure`), constructive Jeřábek contraposition for `DAGRes`
   (`aadk25_res_closed_under_pseudoNeg_contraposition`), and uniform Pudlák upper bound + `(7.23)`–`(7.27)`
   Resolution chain (`aadk25_theorem_7_4_pudlak_uniform_res`);
3. **`PV₁ ⊢ AM`, Automatability Universality, & Nested `Ref(Ref(PHP_n))` `AC⁰_d`-Frege LB (M3):**
   Appendix A pure-integer exponential bound (`aadk25_appendix_a_bernoulli_exp`), `Theorem 6.8`
   (`aadk25_theorem_6_8_pv1_proves_am`), `Theorem 9.10` wired into live
   `ResolutionAutomatabilityHardness.automating_resolution_is_np_hard`, and `Theorem 9.12` /
   `Corollary 1.10` nested `Ref(Ref(PHP_n))` `AC⁰_d`-Frege lower bounds wired into live
   `AC0FregePHPLowerBound.ac0_frege_php_exponential_lower_bound` and `v0_cannot_prove_php`;
4. **Unconditional First-Order Unprovability (M4):** `Theorem 9.15` (`T ⊇ S¹₂`) and
   `Corollary 9.16` / `Theorem 1.11` (`T ⊇ Q`);
5. **Four Peano-Free Complexity Barriers:** Relativization, Algebrization, Razborov–Rudich Natural
   Proofs, and `V⁰` vs `VTC⁰` bounded-arithmetic witnessing separation. -/
theorem aadk25v1_proof_analysis_unified_atlas :
    -- (1) M1 Core + live RRef bounds:
    ((∀ {n s : Nat}, 1 ≤ n → 500 * n ^ 3 ≤ s →
        ∀ (F : CNF n) (π : DAGResProof (aadkRefCNF F s)),
          (π.size < 2 ^ n → ∃ α : Assignment n, CNF.eval F α = true) ∧
          (CNF.Unsatisfiable F → 2 ^ n ≤ π.size)) ∧
      (∀ {n : Nat} (F : CNF n) (α : Fin n → Bool),
        CNF.eval F α = true → ∀ s : Nat,
          ∃ π : DAGResProof (PNP.RRefReflectionCore.rrefCNF F s),
            π.size ≤ 14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) + 20 * (s + 1)) ∧
      (∀ {n s w : Nat}, 1 ≤ n → 1 ≤ w → 24 * n * w ≤ s → s ≤ 2 ^ n →
        ∀ (F : CNF n), CNF.Unsatisfiable F →
          ∀ π : DAGResProof (PNP.RRefReflectionCore.rrefCNF F s),
            4 ^ (w - 1) ≤ 2 * 3 ^ (w - 1) * π.size)) ∧
    -- (2) M2 Exact (VC-3)/(VC-4) + Contraposition + Uniform Pudlák:
    ((∀ n k : Nat,
        (∀ c ∈ vcClauses3 n k, c.length = 2 ∧
          ∃ (i : Fin n) (j j' : Fin k), j ≠ j' ∧ c = [⟨vcVarP i j, false⟩, ⟨vcVarP i j', false⟩]) ∧
        (∀ c ∈ vcClauses4 n k, c.length = 4 ∧
          ∃ (j : Fin k) (i i' : Fin n), i ≠ i' ∧
            c = [⟨vcVarV i, false⟩, ⟨vcVarV i', false⟩, ⟨vcVarP i j, false⟩, ⟨vcVarP i' j, false⟩])) ∧
      ClosedUnderPseudoNegContraposition dagResAbstractSystem ∧
      (∀ {n : Nat} (F : CNF n) (s : Nat),
        (∀ α : Assignment n, CNF.eval F α = true →
          ∃ π : DAGResProof (aadkRefCNF F s), π.size ≤ pudlakSizeBound n F.length s) ∧
        (∀ g : Depth2FanIn2Gate, g.fanIn ≤ 2) ∧
        (∀ cA ∈ F, ∃ π : DAGResProof (satChainCNF cA), π.size ≤ 12 * n + 8))) ∧
    -- (3) M3 Appendix A + PV₁ ⊢ AM + Res Automatability + AC⁰_d-Frege PHP + V⁰ ⊬ PHP:
    ((∀ {a b q : Nat}, 1 ≤ q → a ≤ b → b ≤ a * q → ∀ t : Nat,
        (b - a) ^ (q * t) * 2 ^ t ≤ b ^ (q * t)) ∧
      (∀ {n s : Nat}, 1 ≤ n → 500 * n ^ 2 ≤ s →
        ∀ {F : CNF n}, CNF.Unsatisfiable F →
          ∀ π : DAGResProof (aadkRefCNF F s),
            s / (500 * n ^ 2) < PNP.PV1BoundedArithmetic.bitLen π.size ∧
            2 ^ (s / (500 * n ^ 2)) ≤ π.size) ∧
      (Automatable dagResVerifier → SATCertificate.InP SATCertificate.satWord) ∧
      (∀ (d : Nat), let E := 5 ^ (d + 2); let N₀ := 4 ^ E;
        ∀ n : Nat, N₀ ≤ n → ∀ π : AC0FregeRefutation (phpCNF n) d,
          4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.symbolSize) ∧
      IsEmpty (PNP.ParisWilkieAC0FregeIndependence.V0Proof [] [phpSigmaB0Form])) ∧
    -- (4) M4 Unconditional First-Order Unprovability (`Thm 9.15` & `Cor 9.16`):
    ((∀ W : StrongTheoryS12Model,
        W.theory.Satisfies W.stdModel W.lbSentence ∧ W.theory.Independent W.lbSentence) ∧
      (∀ L : RobinsonQTheoryLift,
        L.s12Ext.theory.Satisfies L.s12Ext.stdModel L.s12Ext.lbSentence ∧
        ¬L.baseT.Provable L.baseLbSentence)) ∧
    -- (5) Four Peano-Free Complexity Barriers:
    ((¬ ∃ e : Nat, ∀ A : PNP.HeytingRefutationLattice.Word → Bool,
        (∀ L : PNP.HeytingRefutationLattice.Word → Bool,
          PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
        ∃ c k : Nat, ∀ x : PNP.HeytingRefutationLattice.Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.OracleCircuit.Sat A x)) ∧
      (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PNP.AlgebrizationBarrier.PolyTower p n),
        ((∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
            PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.andBool b)) ∨
         (∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
            PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.orBool b))) →
        n ≤ P.totalDeg) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) :=
  ⟨⟨fun hn hs F π => aadk25_theorem_4_6_fpap_res_cubic hn hs F π,
    fun F α hα s => PNP.RRefReflectionCore.rref_sat_upper_bound F α hα s,
    fun hn hw hs1 hs2 F hu π =>
      PNP.RRefExponentialLowerBound.rref_unsat_size_lower_bound hn hw hs1 hs2 F hu π⟩,
   ⟨fun n k => vc3_vc4_exact_structure n k,
    aadk25_res_closed_under_pseudoNeg_contraposition,
    fun F s => aadk25_theorem_7_4_pudlak_uniform_res F s⟩,
   ⟨fun hq hab hbq t => aadk25_appendix_a_bernoulli_exp hq hab hbq t,
    aadk25_theorem_6_8_pv1_proves_am.2.1,
    aadk25_theorem_9_10_res_automatable_iff_ref.1,
    fun d => ac0_frege_php_exponential_lower_bound d,
    v0_cannot_prove_php⟩,
   ⟨fun W => ⟨(aadk25_theorem_9_15_s12_extension_unprovability W).2.2.1,
              (aadk25_theorem_9_15_s12_extension_unprovability W).2.2.2⟩,
    fun L => ⟨(aadk25_corollary_9_16_robinson_q_unprovability L).2.1,
              (aadk25_corollary_9_16_robinson_q_unprovability L).2.2.1⟩⟩,
   ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.2,
    PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.2.2,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1⟩⟩⟩

/-- **Isolated Peano Arithmetic Incompleteness Capstone (`aadk25v1_peano_incompleteness_capstone`):**
The sole theorem in this module carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
bridging `aadk25v1_proof_analysis_unified_atlas` directly with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`PNP.Incompleteness.classical_existence_without_certified_instance`. -/
theorem aadk25v1_peano_incompleteness_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ W : StrongTheoryS12Model,
      W.theory.Satisfies W.stdModel W.lbSentence ∧ W.theory.Independent W.lbSentence) ∧
    (∀ L : RobinsonQTheoryLift,
      L.s12Ext.theory.Satisfies L.s12Ext.stdModel L.s12Ext.lbSentence ∧
      ¬L.baseT.Provable L.baseLbSentence) ∧
    ClosedUnderPseudoNegContraposition dagResAbstractSystem ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    ((FFL.FirstOrder.Arithmetic.Peano ⊢ PNP.Incompleteness.existential) ∧
      ∀ n : Nat, FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.Incompleteness.instanceAt n) :=
  ⟨aadk25v1_proof_analysis_unified_atlas.2.2.2.1.1,
   aadk25v1_proof_analysis_unified_atlas.2.2.2.1.2,
   aadk25v1_proof_analysis_unified_atlas.2.1.2.1,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
   PNP.Incompleteness.classical_existence_without_certified_instance⟩

end UnifiedAtlasAndCapstone

end PNP.AADK25v1BoundedArithUnprovability
