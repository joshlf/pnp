/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KM69DecidabilityAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Karp–Miller (1969) Coverability Tree Grand Atlas

This module integrates the complete Karp–Miller coverability-tree stack from Richard M. Karp
and Raymond E. Miller, *Parallel program schemata*, *Journal of Computer and System Sciences*
3(2):147–195 (May 1969), `doi:10.1016/s0022-0000(69)80011-5`, across five live bridges to
existing repository modules:

1. **Core Karp–Miller Stack (`KarpMiller69CorePackage`):**
   - Concrete `k`-dimensional Vector Addition Systems (`KMVAS k`), firing semantics, reachability,
     coverability, per-place boundedness, global boundedness, and termination.
   - Extended `ℕ_ω = ℕ ∪ {ω}` markings (`NatOmega`, `OmegaVec k`), acceleration (`accelerate`),
     and Dickson's Lemma on `ℕ_ω^k` (`omegaVec_wqo`).
   - Unconditional termination of the Karp–Miller coverability tree (`km69_coverability_tree_terminates`),
     Karp–Miller Theorem 4.1 `ω`-pump realizability (`km69_omega_pump_realizability`), exact
     coverability (`km69_coverability_iff_tree_covers`), exact per-place & global boundedness
     (`km69_place_boundedness_iff_no_omega`, `km69_bounded_iff_no_omega`), exact termination
     (`km69_terminates_iff_no_omega_and_no_cycle`), and four kernel-checked sharpness witnesses
     (`pumpVAS2D`, `evenCounter1D`, `tokenRing2D`, `drainingNet2D`).
2. **Bridge 1 — Finite Automata (`PNP.FiniteAutomata`):**
   - Compiles any globally bounded VAS `(W, v₀)` and goal predicate into an explicit finite-state
     `DFA` (`boundedVasDFA`) proving regularity of bounded-VAS firing languages
     (`boundedVas_language_regular`), paired with `PNP.FiniteAutomata.list_language_regular` and
     contrasted against the unbounded 2D pump `pumpVAS2D`.
3. **Bridge 2 — Peano Proof Checking (`PNP.ComputablePeanoProof`):**
   - Contrasts unconditional VAS decidability (`decideCoverable`, `decidePlaceBounded`,
     `decideBounded`, `decideTerminates`) against primitive-recursive Peano proof checking
     (`primrecPred_proof_peano`, `checkProofPeanoNat_thirteen_iff`): adding zero-tests to a VAS
     yields Turing-complete Minsky counter machines whose halting/reachability matches PA
     provability, whereas zero-test-free VAS coverability, boundedness, and termination remain
     unconditionally decidable via `kmTree`.
4. **Bridge 3 — CKS Alternation & Savitch (`PNP.CKSAPTimeEqPSPACETheorem`):**
   - Encodes any VAS reachability/coverability goal as a nondeterministic configuration-graph
     machine `vasGoalATM : ATM (Fin k → ℕ)` and applies `accepts_iff_savitch` live to place every
     bounded VAS inside CKS's midpoint-splitting alternating machine at depth
     `w * (w + 2) + w + 1` where `w = Nat.size |U| ≤ k * Nat.size (B + 1) + 1`, contrasting with
     Karp–Miller's worst-case non-primitive-recursive tree growth.
5. **Bridge 4 — Self-Reducible `PSPACE` (`PNP.SelfReduciblePSPACE`):**
   - Connects the `(B + 1)^k` state-space ceiling and `O(k · log(B + 1))` bit-width of bounded
     VAS reachability (`bounded_vas_state_space_bound`) with prenex `QBF` local self-reducibility
     (`passesQBFLocalTests_iff_correct`) and uniform `QBF`-collapsing oracle non-uniformity
     (`no_uniform_qbf_collapsing_solver`).
6. **Bridge 5 — Master Barrier Atlas (`PNP.GrandBarrierSynthesis`):**
   - Integrates `KarpMiller69CorePackage` and all bridges with
     `unconditional_constructive_separations_choice_free` and
     `four_barrier_and_escape_route_synthesis` into `CoverabilityTreeKarpMiller69AtlasPackage`.

## Scope, Complexity, and Axiom Notes

- **Worst-case tree size vs. Rackoff (1978):** Karp & Miller's coverability tree can grow
  non-primitive-recursively (Ackermannian in dimension `k`; McAloon 1984; Mayr & Meyer 1981),
  in contrast to Rackoff's (1978) `EXPSPACE` short-witness algorithm for coverability and
  boundedness. At the same time, Karp–Miller directly decides per-coordinate place-boundedness,
  global boundedness, coverability, and termination (and computes the complete downward closure
  of `Reachable`) in a single finite tree pass.
- **Exact reachability:** As witnessed by `evenCounter1D` (`omega_cover_does_not_imply_exact_reach`),
  the coverability tree does not decide exact VAS reachability (decided later by Mayr 1981 and
  Kosaraju 1982; Leroux 2011; Ackermann-complete by Czerwiński–Orlikowski 2021 and Leroux 2021).
- **Axioms:** Unconditional termination (`omegaVec_wqo`, `kmChild_wf`, `kmTree`) uses
  `Classical.choice` via Dickson's Lemma / well-foundedness extraction; concrete tree execution
  traces (`pumpVAS2D`, `evenCounter1D`, `tokenRing2D`, `drainingNet2D`) are verified via the
  computable fueled builder `kmTreeFuel` directly in the kernel.
-/

namespace PNP.CoverabilityTreeKarpMiller69Atlas

open PNP.KM69OmegaMarkingAndVASCore
open PNP.KM69CoverabilityTreeCore
open PNP.KM69DecidabilityAndSharpnessTheorem
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem

/-! ## Section 1: Bundled Core Karp–Miller (1969) Package -/

/-- Master bundle of the unconditional Karp–Miller (1969) theorems across Modules 1–3:
Dickson's Lemma on `ℕ_ω^k`, unconditional coverability-tree termination, Theorem 4.1 `ω`-pump
realizability, exact coverability, exact per-place & global boundedness, exact termination,
Boolean decision procedures, and the four kernel-checked sharpness witnesses. -/
structure KarpMiller69CorePackage : Prop where
  dickson_omegaVec :
    ∀ k : ℕ, WellQuasiOrdered (fun (a b : OmegaVec k) => a ≤ b)
  tree_terminates :
    ∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ),
      (¬ ∃ s : ℕ → OmegaVec k × List (OmegaVec k), ∀ n, KMChild W (s n) (s (n + 1))) ∧
      ∃ fuel : ℕ, kmTreeFuel fuel W (embed v₀) [] = some (kmTree W v₀)
  omega_pump_realizability :
    ∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) {m : OmegaVec k},
      m ∈ (kmTree W v₀).nodes → ∀ N : ℕ,
        ∃ v : Fin k → ℕ, Reachable W v₀ v ∧
          (∀ i a, m i = NatOmega.fin a → v i = a) ∧
          (∀ i, m i = NatOmega.omega → N ≤ v i)
  exact_coverability :
    ∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ t : Fin k → ℕ),
      Covers W v₀ t ↔ ∃ m ∈ (kmTree W v₀).nodes, embed t ≤ m
  exact_place_boundedness :
    ∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) (i : Fin k),
      PlaceBounded W v₀ i ↔ ∀ m ∈ (kmTree W v₀).nodes, m i ≠ NatOmega.omega
  exact_global_boundedness :
    ∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ),
      IsBounded W v₀ ↔ ∀ m ∈ (kmTree W v₀).nodes, ∀ i : Fin k, m i ≠ NatOmega.omega
  exact_termination :
    ∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ),
      Terminates W v₀ ↔
        (kmTree W v₀).hasAnyOmega = false ∧ (kmTree W v₀).hasCycle = false
  deciders_sound :
    (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ t : Fin k → ℕ),
      decideCoverable W v₀ t = true ↔ Covers W v₀ t) ∧
    (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) (i : Fin k),
      decidePlaceBounded W v₀ i = true ↔ PlaceBounded W v₀ i) ∧
    (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ),
      decideBounded W v₀ = true ↔ IsBounded W v₀) ∧
    (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ),
      decideTerminates W v₀ = true ↔ Terminates W v₀)
  sharpness_witnesses :
    ((kmTree pumpVAS2D.W pumpVAS2D.v₀).size = 3 ∧
      PlaceBounded pumpVAS2D.W pumpVAS2D.v₀ 0 ∧
      ¬ PlaceBounded pumpVAS2D.W pumpVAS2D.v₀ 1 ∧
      ¬ IsBounded pumpVAS2D.W pumpVAS2D.v₀) ∧
    ((kmTree evenCounter1D.W evenCounter1D.v₀).size = 3 ∧
      Covers evenCounter1D.W evenCounter1D.v₀ ![1] ∧
      ¬ Reachable evenCounter1D.W evenCounter1D.v₀ ![1]) ∧
    ((kmTree tokenRing2D.W tokenRing2D.v₀).size = 3 ∧
      IsBounded tokenRing2D.W tokenRing2D.v₀ ∧
      ¬ Terminates tokenRing2D.W tokenRing2D.v₀) ∧
    ((kmTree drainingNet2D.W drainingNet2D.v₀).size = 3 ∧
      IsBounded drainingNet2D.W drainingNet2D.v₀ ∧
      Terminates drainingNet2D.W drainingNet2D.v₀)

/-- Unconditional witness of `KarpMiller69CorePackage`. -/
theorem karp_miller_69_core_package : KarpMiller69CorePackage where
  dickson_omegaVec := omegaVec_wqo
  tree_terminates := km69_coverability_tree_terminates
  omega_pump_realizability := fun W v₀ _ hm N => km69_omega_pump_realizability W v₀ hm N
  exact_coverability := km69_coverability_iff_tree_covers
  exact_place_boundedness := km69_place_boundedness_iff_no_omega
  exact_global_boundedness := km69_bounded_iff_no_omega
  exact_termination := km69_terminates_iff_no_omega_and_no_cycle
  deciders_sound :=
    ⟨decideCoverable_eq_true_iff, decidePlaceBounded_eq_true_iff,
      decideBounded_eq_true_iff, decideTerminates_eq_true_iff⟩
  sharpness_witnesses := km69_tree_non_elementary_vs_exact_reachability

/-! ## Section 2: Bridge 1 — Bounded VAS as Finite-State DFA (`PNP.FiniteAutomata`) -/

/-- State type of the reachability DFA of a VAS `(W, v₀)`: either a reachable marking or a
dead sink `none` entered upon attempting a disabled transition. -/
abbrev VASState {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) : Type :=
  Option {v : Fin k → ℕ // Reachable W v₀ v}

/-- One transition step of the reachability DFA over transition-index alphabet `Fin W.length`. -/
def vasDFAStep {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    VASState W v₀ → Fin W.length → VASState W v₀
  | none, _ => none
  | some ⟨u, hu⟩, idx =>
    if hen : Enabled u (W.get idx) then
      some ⟨applyTrans u (W.get idx), hu.step (List.get_mem W idx) hen⟩
    else
      none

/-- Reachability DFA of `(W, v₀)` accepting every valid firing index word landing in `goal`. -/
def boundedVasDFA {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ)
    (goal : (Fin k → ℕ) → Prop) : DFA (Fin W.length) (VASState W v₀) where
  step := vasDFAStep W v₀
  start := some ⟨v₀, Reachable.refl W v₀⟩
  accept := {s | ∃ v hv, s = some ⟨v, hv⟩ ∧ goal v}

/-- Once `boundedVasDFA` enters the dead sink `none`, evaluating any suffix stays in `none`. -/
private theorem boundedVasDFA_evalFrom_none {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ)
    (goal : (Fin k → ℕ) → Prop) (xs : List (Fin W.length)) :
    (boundedVasDFA W v₀ goal).evalFrom none xs = none := by
  induction xs with
  | nil => rfl
  | cons idx rest ih => exact ih

/-- Exact correspondence between `boundedVasDFA.evalFrom` and `Fires W`. -/
theorem boundedVasDFA_evalFrom_iff {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ)
    (goal : (Fin k → ℕ) → Prop) :
    ∀ (xs : List (Fin W.length)) (u : Fin k → ℕ) (hu : Reachable W v₀ u)
      (v : Fin k → ℕ) (hv : Reachable W v₀ v),
      (boundedVasDFA W v₀ goal).evalFrom (some ⟨u, hu⟩) xs = some ⟨v, hv⟩ ↔
        Fires W u (xs.map (fun idx => W.get idx)) v := by
  intro xs
  induction xs with
  | nil =>
    intro u hu v hv
    constructor
    · intro h
      simp only [DFA.evalFrom, List.foldl_nil, Option.some.injEq, Subtype.mk.injEq] at h
      subst h
      exact Fires.nil u
    · intro hf
      cases hf
      rfl
  | cons idx rest ih =>
    intro u hu v hv
    simp only [DFA.evalFrom, List.foldl_cons, List.map_cons]
    change (boundedVasDFA W v₀ goal).evalFrom (vasDFAStep W v₀ (some ⟨u, hu⟩) idx) rest =
        some ⟨v, hv⟩ ↔ _
    unfold vasDFAStep
    by_cases hen : Enabled u (W.get idx)
    · simp only [hen, ↓reduceDIte]
      rw [ih (applyTrans u (W.get idx)) (hu.step (List.get_mem W idx) hen) v hv]
      constructor
      · intro hrest
        exact Fires.cons (List.get_mem W idx) hen hrest
      · intro hf
        cases hf with
        | cons _ _ hrest => exact hrest
    · simp only [hen, ↓reduceDIte]
      rw [boundedVasDFA_evalFrom_none]
      constructor
      · intro h; cases h
      · intro hf
        cases hf with
        | cons _ hen' _ => exact False.elim (hen hen')

/-- Exact language accepted by `boundedVasDFA W v₀ goal`. -/
theorem boundedVasDFA_accepts_iff {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ)
    (goal : (Fin k → ℕ) → Prop) (xs : List (Fin W.length)) :
    xs ∈ (boundedVasDFA W v₀ goal).accepts ↔
      ∃ v, Fires W v₀ (xs.map (fun idx => W.get idx)) v ∧ goal v := by
  change (∃ v hv, (boundedVasDFA W v₀ goal).evalFrom (some ⟨v₀, Reachable.refl W v₀⟩) xs =
      some ⟨v, hv⟩ ∧ goal v) ↔ _
  constructor
  · rintro ⟨v, hv, heval, hgoal⟩
    exact ⟨v, (boundedVasDFA_evalFrom_iff W v₀ goal xs v₀ _ v hv).mp heval, hgoal⟩
  · rintro ⟨v, hf, hgoal⟩
    have hv : Reachable W v₀ v := ⟨xs.map (fun idx => W.get idx), hf⟩
    exact ⟨v, hv, (boundedVasDFA_evalFrom_iff W v₀ goal xs v₀ _ v hv).mpr hf, hgoal⟩

/-- **Bridge 1 (`boundedVas_language_regular` — Bounded VAS ↔ Regular DFA):**
Whenever `(kmTree W v₀).hasAnyOmega = false` (equivalently `IsBounded W v₀`), the state space
`VASState W v₀` is finite and the firing language reaching any goal predicate `goal` is regular
(`Language.IsRegular`), contrasting with unbounded `pumpVAS2D` and pairing with
`PNP.FiniteAutomata.list_language_regular`. -/
theorem boundedVas_language_regular {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ)
    (hno_om : (kmTree W v₀).hasAnyOmega = false) (goal : (Fin k → ℕ) → Prop) :
    Language.IsRegular
      ({xs : List (Fin W.length) |
        ∃ v, Fires W v₀ (xs.map (fun idx => W.get idx)) v ∧ goal v} : Language (Fin W.length)) := by
  have hbd : IsBounded W v₀ := (km69_bounded_iff_hasAnyOmega_false W v₀).mpr hno_om
  have hfin : {v : Fin k → ℕ | Reachable W v₀ v}.Finite :=
    (isBounded_iff_finite_reachable W v₀).mp hbd
  let _ : Fintype {v : Fin k → ℕ // Reachable W v₀ v} := hfin.fintype
  refine ⟨VASState W v₀, inferInstance, boundedVasDFA W v₀ goal, ?_⟩
  ext xs
  exact boundedVasDFA_accepts_iff W v₀ goal xs

/-- Bridge 1 summary pairing bounded-VAS regularity, `PNP.FiniteAutomata.compile` regularity,
and the unbounded `pumpVAS2D` separation (infinite state space, finite 3-node `kmTree`). -/
theorem bridge1_finite_automata_vs_unbounded_vas :
    (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ),
      (kmTree W v₀).hasAnyOmega = false →
      ∀ goal : (Fin k → ℕ) → Prop,
        Language.IsRegular
          ({xs : List (Fin W.length) |
            ∃ v, Fires W v₀ (xs.map (fun idx => W.get idx)) v ∧ goal v} :
            Language (Fin W.length))) ∧
    (∀ (words : List (List Bool)),
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      ∀ input, input ∈ (PNP.FiniteAutomata.compile words).accepts ↔ input ∈ words) ∧
    (¬ {v : Fin 2 → ℕ | Reachable pumpVAS2D.W pumpVAS2D.v₀ v}.Finite ∧
      (kmTree pumpVAS2D.W pumpVAS2D.v₀).size = 3) := by
  refine ⟨fun W v₀ hno goal => boundedVas_language_regular W v₀ hno goal,
    fun words => ⟨PNP.FiniteAutomata.list_language_regular words,
      PNP.FiniteAutomata.compile_accepts words⟩, ?_, pumpVAS2D_witness.1⟩
  intro hfin
  exact pumpVAS2D_witness.2.2.2.1 ((isBounded_iff_finite_reachable _ _).mpr hfin)

/-! ## Section 3: Bridge 2 — Decidable VAS vs. Peano Proof Checking (`PNP.ComputablePeanoProof`) -/

/-- **Bridge 2 (`bridge2_vas_decidability_vs_peano_proof_checking`):**
Pairs Karp–Miller's unconditional coverability / boundedness / termination deciders over
`kmTree` with `PNP.ComputablePeanoProof`'s primitive-recursive Peano proof checker
(`primrecPred_proof_peano`, `checkProofPeanoNat_iff`, `primrecPred_badCode`), contrasting
zero-test-free VAS decidability with Peano arithmetic proof checking and undecidable
zero-test counter-machine / PA provability. -/
theorem bridge2_vas_decidability_vs_peano_proof_checking :
    ((∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ t : Fin k → ℕ),
        decideCoverable W v₀ t = true ↔ Covers W v₀ t) ∧
      (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) (i : Fin k),
        decidePlaceBounded W v₀ i = true ↔ PlaceBounded W v₀ i) ∧
      (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ),
        decideBounded W v₀ = true ↔ IsBounded W v₀) ∧
      (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ),
        decideTerminates W v₀ = true ↔ Terminates W v₀)) ∧
    (PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano) ∧
      PrimrecPred PNP.FiniteObstruction.badCode ∧
      ∀ m : Nat,
        PNP.ComputablePeanoProof.checkProofPeanoNat m 13 = true ↔
          PNP.FiniteObstruction.badCode m) :=
  ⟨⟨decideCoverable_eq_true_iff, decidePlaceBounded_eq_true_iff,
      decideBounded_eq_true_iff, decideTerminates_eq_true_iff⟩,
   ⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
      PNP.ComputablePeanoProof.primrecPred_badCode,
      PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff⟩⟩

/-! ## Section 4: Bridge 3 — Bounded VAS inside CKS Savitch `ATIME(O(log² |U|))` -/

/-- Configuration-graph nondeterministic alternating machine (`ATM (Fin k → ℕ)`) whose
accepting configurations satisfy `goal` and whose existential successors fire enabled
transitions in `W`. -/
def vasGoalATM {k : ℕ} (W : List (Fin k → ℤ)) (goal : (Fin k → ℕ) → Prop)
    [DecidablePred goal] : ATM (Fin k → ℕ) where
  mode v := if goal v then .acc else .exist
  next v := W.filterMap (fun w => if Enabled v w then some (applyTrans v w) else none)

/-- `vasGoalATM W goal` has no universal states (`ATM.IsNondet`). -/
theorem vasGoalATM_isNondet {k : ℕ} (W : List (Fin k → ℤ)) (goal : (Fin k → ℕ) → Prop)
    [DecidablePred goal] :
    (vasGoalATM W goal).IsNondet := by
  intro v h
  simp only [vasGoalATM] at h
  split_ifs at h

/-- Every configuration reachable in `vasGoalATM W goal` from `v₀` is VAS-reachable. -/
theorem vasGoalATM_reach_implies_reachable {k : ℕ} (W : List (Fin k → ℤ))
    (goal : (Fin k → ℕ) → Prop) [DecidablePred goal] {n : ℕ} {u v : Fin k → ℕ}
    (hr : (vasGoalATM W goal).Reach n u v) :
    ∃ seq, Fires W u seq v := by
  induction hr with
  | refl c => exact ⟨[], Fires.nil c⟩
  | @step c d e n _ hd _ ih =>
    simp only [vasGoalATM, List.mem_filterMap] at hd
    rcases hd with ⟨w, hw, hsome⟩
    split_ifs at hsome with hen
    simp only [Option.some.injEq] at hsome
    subst hsome
    rcases ih with ⟨seq, hseq⟩
    exact ⟨w :: seq, Fires.cons hw hen hseq⟩

/-- Acceptance of `vasGoalATM W goal` from `v₀` is exact VAS reachability of a `goal` marking. -/
theorem vasGoalATM_accepts_iff {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ)
    (goal : (Fin k → ℕ) → Prop) [DecidablePred goal] :
    (vasGoalATM W goal).Accepts v₀ ↔ ∃ v, Reachable W v₀ v ∧ goal v := by
  constructor
  · intro hacc
    induction hacc with
    | acc hmode =>
      simp only [vasGoalATM] at hmode
      split_ifs at hmode with hg
      exact ⟨_, Reachable.refl W _, hg⟩
    | @exist c d _ hd _ ih =>
      simp only [vasGoalATM, List.mem_filterMap] at hd
      rcases hd with ⟨w, hw, hsome⟩
      split_ifs at hsome with hen
      simp only [Option.some.injEq] at hsome
      subst hsome
      rcases ih with ⟨v, ⟨seq, hseq⟩, hgv⟩
      exact ⟨v, ⟨w :: seq, Fires.cons hw hen hseq⟩, hgv⟩
    | univ hmode _ =>
      exact False.elim (vasGoalATM_isNondet W goal _ hmode)
  · rintro ⟨v, ⟨seq, hseq⟩, hgv⟩
    induction hseq with
    | nil u =>
      exact ATM.Accepts.acc (by simp [vasGoalATM, hgv])
    | @cons u' _ w' _ hw hen _ ih =>
      by_cases hg : goal u'
      · exact ATM.Accepts.acc (by simp [vasGoalATM, hg])
      · refine ATM.Accepts.exist (by simp [vasGoalATM, hg]) ?_ (ih hgv)
        simp only [vasGoalATM, List.mem_filterMap]
        exact ⟨w', hw, by simp [hen]⟩

/-- Cardinality ceiling for a uniformly `B`-bounded VAS: the finite set of reachable markings
has at most `(B + 1) ^ k` elements. -/
theorem bounded_vas_card_le_pow {k : ℕ} {W : List (Fin k → ℤ)} {v₀ : Fin k → ℕ} {B : ℕ}
    (hB : ∀ v, Reachable W v₀ v → ∀ i : Fin k, v i ≤ B)
    (U : Finset (Fin k → ℕ)) (hU : ∀ v ∈ U, Reachable W v₀ v) :
    U.card ≤ (B + 1) ^ k := by
  let f : (Fin k → ℕ) → (Fin k → Fin (B + 1)) :=
    fun v i => if h : v i ≤ B then ⟨v i, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.zero_lt_succ B⟩
  have hinj : Set.InjOn f (U : Set (Fin k → ℕ)) := by
    intro u hu v hv hEq
    funext i
    have huB : u i ≤ B := hB u (hU u hu) i
    have hvB : v i ≤ B := hB v (hU v hv) i
    have hi := congrArg Fin.val (congrFun hEq i)
    simp only [f, huB, hvB, ↓reduceDIte] at hi
    exact hi
  calc
    U.card = (U.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin k → Fin (B + 1)) := Finset.card_le_univ _
    _ = (B + 1) ^ k := by simp [Fintype.card_pi, Fintype.card_fin]

/-- **Bridge 3 (`bridge3_bounded_vas_savitch_cks` — Bounded VAS in CKS `ATIME(O(log² |U|))`):**
For every bounded VAS `(W, v₀)` (equivalently `(kmTree W v₀).hasAnyOmega = false`), any
decidable goal predicate `goal` (including exact reachability `· = t` and coverability `t ≤ ·`)
is decided by CKS's Savitch midpoint-splitting alternating machine `savitchATM` over
`w = Nat.size U.card`-bit codes at alternating depth `w * (w + 2) + w + 1`, with
`w ≤ k * Nat.size (B + 1) + 1` for every uniform coordinate ceiling `B`. -/
theorem bridge3_bounded_vas_savitch_cks {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ)
    (hno_om : (kmTree W v₀).hasAnyOmega = false) (goal : (Fin k → ℕ) → Prop)
    [DecidablePred goal] :
    ∃ (U : Finset (Fin k → ℕ)),
      (∀ v, v ∈ U ↔ Reachable W v₀ v) ∧
      ((∃ v, Reachable W v₀ v ∧ goal v) ↔
        (savitchATM (encEdge (vasGoalATM W goal) U) (encGoal (vasGoalATM W goal) U)
            (Nat.size U.card)).eval
          (Nat.size U.card * (Nat.size U.card + 2) + Nat.size U.card + 1)
          (.target (encode U (Nat.size U.card) v₀) (Nat.size U.card) []) = true) ∧
      (∀ B : ℕ, (∀ v, Reachable W v₀ v → ∀ i : Fin k, v i ≤ B) →
        U.card ≤ (B + 1) ^ k ∧ Nat.size U.card ≤ k * Nat.size (B + 1) + 1) := by
  have hbd : IsBounded W v₀ := (km69_bounded_iff_hasAnyOmega_false W v₀).mpr hno_om
  have hfin : {v : Fin k → ℕ | Reachable W v₀ v}.Finite :=
    (isBounded_iff_finite_reachable W v₀).mp hbd
  let U : Finset (Fin k → ℕ) := hfin.toFinset
  have hmemU : ∀ v, v ∈ U ↔ Reachable W v₀ v := fun v => hfin.mem_toFinset
  have hreachU : ∀ n d, (vasGoalATM W goal).Reach n v₀ d → d ∈ U := by
    intro n d hr
    exact (hmemU d).mpr (vasGoalATM_reach_implies_reachable W goal hr)
  refine ⟨U, hmemU, ?_, ?_⟩
  · rw [← vasGoalATM_accepts_iff W v₀ goal]
    exact accepts_iff_savitch (vasGoalATM W goal) (vasGoalATM_isNondet W goal) U v₀ hreachU
      (Nat.size U.card) (card_le_two_pow_size U)
  · intro B hB
    have hcard : U.card ≤ (B + 1) ^ k :=
      bounded_vas_card_le_pow hB U (fun v hv => (hmemU v).mp hv)
    exact ⟨hcard, le_trans (Nat.size_le_size hcard) (size_pow_le (B + 1) k)⟩

/-! ## Section 5: Bridge 4 — Bounded VAS `PSPACE` vs. Self-Reducible `QBF` (`PNP.SelfReduciblePSPACE`) -/

/-- **Bridge 4 (`bridge4_bounded_vas_pspace_vs_qbf`):**
Combines the `(B + 1)^k` / `O(k · log(B + 1))` Savitch alternating-depth characterization of
bounded VAS reachability (from Bridge 3) and CKS `Σ_k ⊆ APTIME ⊆ PSPACE` (`sigma_in_dspace`)
with `PNP.SelfReduciblePSPACE`'s exact local Bellman self-reducibility of prenex `QBF`
(`passesQBFLocalTests_iff_correct`) and uniform `QBF`-collapsing oracle non-uniformity
(`no_uniform_qbf_collapsing_solver`). -/
theorem bridge4_bounded_vas_pspace_vs_qbf :
    (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ t : Fin k → ℕ) (B : ℕ),
      (∀ v, Reachable W v₀ v → ∀ i : Fin k, v i ≤ B) →
      ∃ U : Finset (Fin k → ℕ),
        (∀ v, v ∈ U ↔ Reachable W v₀ v) ∧
        U.card ≤ (B + 1) ^ k ∧
        Nat.size U.card ≤ k * Nat.size (B + 1) + 1 ∧
        (Covers W v₀ t ↔
          (savitchATM (encEdge (vasGoalATM W (fun v => t ≤ v)) U)
              (encGoal (vasGoalATM W (fun v => t ≤ v)) U) (Nat.size U.card)).eval
            (Nat.size U.card * (Nat.size U.card + 2) + Nat.size U.card + 1)
            (.target (encode U (Nat.size U.card) v₀) (Nat.size U.card) []) = true)) ∧
    (∀ (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate),
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      dfsEval (sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔ QPred m V k ex []) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  refine ⟨?_, PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    fun m V k ex => (sigma_in_dspace m V k ex).1,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩
  intro k W v₀ t B hB
  have hbd : IsBounded W v₀ := (isBounded_iff_uniform_bound W v₀).mpr ⟨B, hB⟩
  have hno_om : (kmTree W v₀).hasAnyOmega = false :=
    (km69_bounded_iff_hasAnyOmega_false W v₀).mp hbd
  obtain ⟨U, hmemU, hsav, hcard⟩ :=
    bridge3_bounded_vas_savitch_cks W v₀ hno_om (fun v => t ≤ v)
  obtain ⟨hle1, hle2⟩ := hcard B hB
  exact ⟨U, hmemU, hle1, hle2, hsav⟩

/-! ## Section 6: Bridge 5 — Master Atlas Integration (`PNP.GrandBarrierSynthesis`) -/

/-- Master atlas package uniting the complete Karp–Miller (1969) coverability-tree core with
all five live cross-module bridges (`FiniteAutomata`, `ComputablePeanoProof`,
`CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, and `GrandBarrierSynthesis`). -/
structure CoverabilityTreeKarpMiller69AtlasPackage : Prop where
  core : KarpMiller69CorePackage
  bridge_finite_automata :
    (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ),
      (kmTree W v₀).hasAnyOmega = false →
      ∀ goal : (Fin k → ℕ) → Prop,
        Language.IsRegular
          ({xs : List (Fin W.length) |
            ∃ v, Fires W v₀ (xs.map (fun idx => W.get idx)) v ∧ goal v} :
            Language (Fin W.length))) ∧
    (∀ (words : List (List Bool)),
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      ∀ input, input ∈ (PNP.FiniteAutomata.compile words).accepts ↔ input ∈ words) ∧
    (¬ {v : Fin 2 → ℕ | Reachable pumpVAS2D.W pumpVAS2D.v₀ v}.Finite ∧
      (kmTree pumpVAS2D.W pumpVAS2D.v₀).size = 3)
  bridge_peano_proof :
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) ∧
    PrimrecPred PNP.FiniteObstruction.badCode ∧
    ∀ m : Nat,
      PNP.ComputablePeanoProof.checkProofPeanoNat m 13 = true ↔
        PNP.FiniteObstruction.badCode m
  bridge_cks_savitch :
    ∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ),
      (kmTree W v₀).hasAnyOmega = false →
      ∀ (goal : (Fin k → ℕ) → Prop) [DecidablePred goal],
        ∃ (U : Finset (Fin k → ℕ)),
          (∀ v, v ∈ U ↔ Reachable W v₀ v) ∧
          ((∃ v, Reachable W v₀ v ∧ goal v) ↔
            (savitchATM (encEdge (vasGoalATM W goal) U) (encGoal (vasGoalATM W goal) U)
                (Nat.size U.card)).eval
              (Nat.size U.card * (Nat.size U.card + 2) + Nat.size U.card + 1)
              (.target (encode U (Nat.size U.card) v₀) (Nat.size U.card) []) = true) ∧
          (∀ B : ℕ, (∀ v, Reachable W v₀ v → ∀ i : Fin k, v i ≤ B) →
            U.card ≤ (B + 1) ^ k ∧ Nat.size U.card ≤ k * Nat.size (B + 1) + 1)
  bridge_qbf_pspace :
    (∀ (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate),
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x))
  bridge_grand_barrier_constructive :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang

/-- **Master Unconditional Atlas Theorem (`coverability_tree_karp_miller_69_grand_atlas`):**
Instantiates `CoverabilityTreeKarpMiller69AtlasPackage` unconditionally with zero custom
axioms. -/
theorem coverability_tree_karp_miller_69_grand_atlas :
    CoverabilityTreeKarpMiller69AtlasPackage where
  core := karp_miller_69_core_package
  bridge_finite_automata := bridge1_finite_automata_vs_unbounded_vas
  bridge_peano_proof := bridge2_vas_decidability_vs_peano_proof_checking.2
  bridge_cks_savitch := fun W v₀ hno goal _ =>
    bridge3_bounded_vas_savitch_cks W v₀ hno goal
  bridge_qbf_pspace :=
    ⟨bridge4_bounded_vas_pspace_vs_qbf.2.1, bridge4_bounded_vas_pspace_vs_qbf.2.2.2⟩
  bridge_grand_barrier_constructive :=
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
      PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Parameterized Grand Barrier Pairing
(`coverability_tree_karp_miller_69_with_four_barriers`):**
Pairs the unconditional Karp–Miller (1969) atlas with the full four-barrier synthesis of
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` under
`Entailment.Consistent Peano`. -/
theorem coverability_tree_karp_miller_69_with_four_barriers
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    CoverabilityTreeKarpMiller69AtlasPackage ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨coverability_tree_karp_miller_69_grand_atlas,
    (PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis).1.1.1,
    (PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis).1.1.2.2.2.2.2.2⟩

end PNP.CoverabilityTreeKarpMiller69Atlas
