/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Minsky61PostTagUndecidabilityTheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Minsky (1961): Two-Counter Machine Universality and Post `2`-Tag Undecidability Atlas

This capstone atlas assembles the four-module formalization of Marvin L. Minsky,
*"Recursive Unsolvability of Post's Problem of 'Tag' and other Topics in Theory of Turing
Machines"*, *The Annals of Mathematics* **74**(3):437–455 (1961), `doi:10.2307/1970290`,
along the dependency chain
`Minsky61CounterMachineCore` → `Minsky61TwoCounterUniversalCore` →
`Minsky61PostTagUndecidabilityTheorem` → `CounterMachineTagMinsky61Atlas`, and connects it
via five verified bridges to existing arithmetized proof, finite-automata, `PSPACE`,
alternating-machine, and barrier-synthesis modules in the repository.

## Honest Prior-Art Disclosure and Scope Notes

- **Mathlib and repository prior art:** This development builds directly on Mathlib's
  computability library (`Mathlib.Computability.PartrecCode`, `Mathlib.Computability.RE`,
  `Mathlib.Computability.Halting`, `Mathlib.Computability.Primrec`; Mario Carneiro) for
  `Nat.Partrec.Code`, `Primrec`, `ComputablePred`, `REPred`, and halting-problem
  undecidability, and sits alongside existing register-machine and arithmetized proof
  infrastructure in `PNP.RegisterMachineBlock` and `PNP.ComputablePeanoProof`.
- **Other proof assistants:** Counter-machine universality and Post `2`-Tag undecidability
  have well-known mechanizations in other proof-assistant ecosystems, notably the Coq
  Library of Undecidability Proofs (Forster, Larchey-Wendling, Kirst, et al., mechanizing
  Minsky machines, `2`-counter reductions, and Post `2`-Tag systems) as well as Isabelle/HOL
  and Lean computability libraries.
- **Scope notes:**
  - *Deletion number `2` sharpening:* Minsky (1961) proved recursive unsolvability of Post's
    Tag problem via `2`-counter universality (originally using larger deletion numbers and
    subsequently sharpened with Cocke in 1964 to deletion number `d = 2`). Here
    `compile2CMTo2Tag` mechanizes the sharp `d = 2` reduction directly via a stride-`27`
    parity-doubling encoding.
  - *Concrete machine models:* `MinskyMachine k`, `BinaryTM`, `TagSystem d`, and
    `PolyTagSystem Σ d` are concrete, executable deterministic step systems connected by
    configuration-level lockstep simulation (`det_lockstep_halts_iff`).
  - *Threshold sharpness:* Both threshold drops (`2`-counter → `1`-counter via constructive
    `decideOneCounterHalts`, and `2`-Tag → `1`-Tag via finite fixed-point erasure closure
    `eraseIter`) are proved decidable alongside concrete kernel-verified `rfl` traces.

## Pillars and Five Cross-Module Bridges

1. **Counter Machine & Gödel `k → 2` Core (`PNP.Minsky61CounterMachineCore`):**
   Deterministic lockstep simulation, `MinskyMachine k`, `Minsky2CM`, computable
   `nthPrime` / `godelEncode` / `godelDecode`, `compileKTo2` (`minsky_k_to_2_simulation`),
   and structured `k`-counter arithmetic combinators.
2. **Two-Counter Universality & TM Equivalence (`PNP.Minsky61TwoCounterUniversalCore`):**
   Concrete `BinaryTM` (`ℤ → Bool` doubly-infinite tape), bidirectional lockstep simulations
   (`btm_to_two_counter_simulation`, `two_counter_to_btm_simulation`), `Nat.Partrec.Code`
   compiler (`compileCodeTo2CM`), universal `Minsky2CM` (`exists_universal_two_counter`),
   and `TwoCounterHalting ∈ RE \ co-RE` (`twoCounterHalting_undecidable`).
3. **Post `2`-Tag Undecidability & Sharpness (`PNP.Minsky61PostTagUndecidabilityTheorem`):**
   Constructive `compile2CMTo2Tag` (`minsky2CM_to_2tag_simulation`), universal `2`-Tag
   system (`exists_universal_two_tag`, `universal_two_tag_undecidable`),
   `TwoTagHalting ∈ RE \ co-RE` (`minsky61_post_two_tag_undecidable`), constructive
   decidability of finite-alphabet `1`-Tag (`oneTag_halts_decidable`) and `1`-counter
   machines (`oneCounter_halts_decidable`), and `rfl`-verified concrete traces.
4. **Five Verified Cross-Module Bridges (Sections 1–5 below):**
   - **Section 1 (`PNP.ComputablePeanoProof`):** Primitive-recursive `Peano` proof checking
     (`primrecPred_proof_peano`, `primrecPred_badCode`) vs. non-reducibility of
     `TwoCounterHalting` and `TwoTagHalting` to `badCode`.
   - **Section 2 (`PNP.FiniteAutomata`):** Decidable finite-state acceptance (`compile_accepts`,
     `decideWord_iff`) and `1`-counter / `1`-Tag decidability vs. `2`-counter / `2`-Tag
     undecidability.
   - **Section 3 (`PNP.SelfReduciblePSPACE`):** Decidable `PSPACE` oracle `bstarQBF` and
     non-uniformity barrier `no_uniform_qbf_collapsing_solver` vs. non-reducibility of
     `TwoCounterHalting` and `TwoTagHalting` to `bstarQBF`.
   - **Section 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Complement-closed `APTIME = PSPACE`
     and linear-depth `TQBF` evaluation vs. non-complement-closed `REPred` witnessed by both
     `TwoCounterHalting` and `TwoTagHalting`.
   - **Section 5 (`PNP.GrandBarrierSynthesis`):** Four-barrier synthesis and white-box
     non-extensionality juxtaposed with minimal-resource Turing-completeness (`2` counters
     and deletion-number-`2` Tag systems).
-/

namespace PNP.Minsky61

open Encodable
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Section 1: Bridge to `PNP.ComputablePeanoProof` -/

/-- No computable many-one reduction maps `TwoCounterHalting` into the primitive-recursive
`Peano` contradiction-proof predicate `PNP.FiniteObstruction.badCode`. -/
theorem twoCounterHalting_not_reducible_badCode :
    ¬ ∃ f : Minsky2CM → ℕ, Computable f ∧
      ∀ M, TwoCounterHalting M ↔ PNP.FiniteObstruction.badCode (f M) := by
  rintro ⟨f, hf, hiff⟩
  obtain ⟨d, hd⟩ := PNP.ComputablePeanoProof.primrecPred_badCode.computablePred
  apply twoCounterHalting_undecidable.2.2
  refine ⟨Classical.decPred TwoCounterHalting, (hd.comp hf).of_eq fun M => ?_⟩
  simp only [decide_eq_decide]
  exact (hiff M).symm

/-- No computable many-one reduction maps `TwoTagHalting` into `PNP.FiniteObstruction.badCode`. -/
theorem twoTagHalting_not_reducible_badCode :
    ¬ ∃ f : TagSystem 2 × List ℕ → ℕ, Computable f ∧
      ∀ p, TwoTagHalting p ↔ PNP.FiniteObstruction.badCode (f p) := by
  rintro ⟨f, hf, hiff⟩
  obtain ⟨d, hd⟩ := PNP.ComputablePeanoProof.primrecPred_badCode.computablePred
  apply minsky61_post_two_tag_undecidable.2.2
  refine ⟨Classical.decPred TwoTagHalting, (hd.comp hf).of_eq fun p => ?_⟩
  simp only [decide_eq_decide]
  exact (hiff p).symm

/-- **Bridge 1 (`PNP.ComputablePeanoProof`):** Primitive-recursive `Peano` proof checking
and `badCode` decidability contrast with the non-reducibility of both `TwoCounterHalting`
and `TwoTagHalting` to `badCode`, while `1`-counter halting remains constructively decidable. -/
theorem bridge_computablePeanoProof :
    ComputablePred (fun p : ℕ × ℕ => Proof (V := Nat) Peano p.1 p.2) ∧
    ComputablePred PNP.FiniteObstruction.badCode ∧
    (¬ ∃ f : Minsky2CM → ℕ, Computable f ∧
      ∀ M, TwoCounterHalting M ↔ PNP.FiniteObstruction.badCode (f M)) ∧
    (¬ ∃ f : TagSystem 2 × List ℕ → ℕ, Computable f ∧
      ∀ p, TwoTagHalting p ↔ PNP.FiniteObstruction.badCode (f p)) ∧
    (∀ (M : MinskyMachine 1) (cfg : MinskyConfig 1),
      decideOneCounterHalts M cfg = true ↔ MinskyHaltsFrom M cfg) :=
  ⟨PNP.ComputablePeanoProof.primrecPred_proof_peano.computablePred,
   PNP.ComputablePeanoProof.primrecPred_badCode.computablePred,
   twoCounterHalting_not_reducible_badCode,
   twoTagHalting_not_reducible_badCode,
   decideOneCounterHalts_iff⟩

/-! ## Section 2: Bridge to `PNP.FiniteAutomata` -/

/-- **Bridge 2 (`PNP.FiniteAutomata`):** Sharp computational phase transition across
automaton memory: finite-state compiled DFAs (`compile_accepts`, `list_language_regular`),
`1`-counter machines (`oneCounter_halts_decidable`), and finite-alphabet `1`-Tag systems
(`oneTag_halts_decidable`) all have decidable acceptance/halting, whereas adding a second
counter (`TwoCounterHalting`) or increasing deletion number to `2` (`TwoTagHalting`) yields
full Turing universality and undecidable halting. -/
theorem bridge_finiteAutomata :
    (∀ words : List (List Bool),
      Language.IsRegular ({ input | input ∈ words } : Language Bool)) ∧
    (∀ (words : List (List Bool)) (w : List Bool),
      w ∈ (PNP.FiniteAutomata.compile words).accepts ↔ w ∈ words) ∧
    (∀ (M : MinskyMachine 1), Nonempty (DecidablePred (MinskyHaltsFrom M))) ∧
    (∀ (T : PolyTagSystem Bool 1), Nonempty (DecidablePred (PolyTagHaltsFrom T))) ∧
    (¬ ComputablePred TwoCounterHalting ∧ ¬ ComputablePred TwoTagHalting) :=
  ⟨fun words => PNP.FiniteAutomata.list_language_regular words,
   fun words w => PNP.FiniteAutomata.compile_accepts words w,
   fun M => ⟨oneCounter_halts_decidable M⟩,
   fun T => ⟨oneTag_halts_decidable T⟩,
   ⟨twoCounterHalting_undecidable.2.2, minsky61_post_two_tag_undecidable.2.2⟩⟩

/-! ## Section 3: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- The canonical `PSPACE` oracle `PNP.SelfReduciblePSPACE.bstarQBF` is a computable
predicate on binary words (`ComputablePred`). -/
theorem bstarQBF_computablePred :
    ComputablePred (fun w : List Bool => PNP.SelfReduciblePSPACE.bstarQBF w = true) :=
  (Primrec.eq.comp PNP.SelfReduciblePSPACE.bstarQBF_primrec (Primrec.const true)).computablePred

/-- Neither `TwoCounterHalting` nor `TwoTagHalting` computably many-one reduces to `bstarQBF`. -/
theorem counter_and_tag_not_reducible_bstarQBF :
    (¬ ∃ f : Minsky2CM → List Bool, Computable f ∧
      ∀ M, TwoCounterHalting M ↔ PNP.SelfReduciblePSPACE.bstarQBF (f M) = true) ∧
    (¬ ∃ f : TagSystem 2 × List ℕ → List Bool, Computable f ∧
      ∀ p, TwoTagHalting p ↔ PNP.SelfReduciblePSPACE.bstarQBF (f p) = true) := by
  obtain ⟨d, hd⟩ := bstarQBF_computablePred
  constructor
  · rintro ⟨f, hf, hiff⟩
    apply twoCounterHalting_undecidable.2.2
    refine ⟨Classical.decPred TwoCounterHalting, (hd.comp hf).of_eq fun M => ?_⟩
    simp only [decide_eq_decide]
    exact (hiff M).symm
  · rintro ⟨f, hf, hiff⟩
    apply minsky61_post_two_tag_undecidable.2.2
    refine ⟨Classical.decPred TwoTagHalting, (hd.comp hf).of_eq fun p => ?_⟩
    simp only [decide_eq_decide]
    exact (hiff p).symm

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Juxtaposes decidable `PSPACE` (`bstarQBF` is
`ComputablePred`) and the relativized non-uniformity barrier
`no_uniform_qbf_collapsing_solver` against the non-reducibility of unbounded `2`-counter
and `2`-Tag halting to `bstarQBF`. -/
theorem bridge_selfReduciblePSPACE :
    ComputablePred (fun w : List Bool => PNP.SelfReduciblePSPACE.bstarQBF w = true) ∧
    (¬ ∃ f : Minsky2CM → List Bool, Computable f ∧
      ∀ M, TwoCounterHalting M ↔ PNP.SelfReduciblePSPACE.bstarQBF (f M) = true) ∧
    (¬ ∃ f : TagSystem 2 × List ℕ → List Bool, Computable f ∧
      ∀ p, TwoTagHalting p ↔ PNP.SelfReduciblePSPACE.bstarQBF (f p) = true) ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool,
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨bstarQBF_computablePred,
   counter_and_tag_not_reducible_bstarQBF.1,
   counter_and_tag_not_reducible_bstarQBF.2,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 4: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 4 (`PNP.CKSAPTimeEqPSPACETheorem`):** Contrasts resource-bounded alternating
and polynomial-space computation—where `PSPACE ⊆ NPSPACE`, `APTIME` is closed under
complement, and `TQBF` is evaluated in linear depth—with unbounded `2`-counter and `2`-Tag
computation where `REPred` is strictly not closed under complement (witnessed by both
`TwoCounterHalting` and `TwoTagHalting`). -/
theorem bridge_cksAPTimeEqPSPACE :
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM ⟨qs, f⟩
        qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (REPred TwoCounterHalting ∧ ¬ REPred TwoCounterHaltingᶜ) ∧
    (REPred TwoTagHalting ∧ ¬ REPred TwoTagHaltingᶜ) :=
  ⟨⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩,
   fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
   ⟨twoCounterHalting_undecidable.1, twoCounterHalting_undecidable.2.1⟩,
   ⟨minsky61_post_two_tag_undecidable.1, minsky61_post_two_tag_undecidable.2.1⟩⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Connects the four-barrier complexity
synthesis (including white-box non-extensionality of `compileTableauWord`) with Minsky's
minimal-architecture universality: even `2` natural-number counters or a single fixed
`2`-Tag system suffice for full Turing universality and undecidable halting. -/
theorem bridge_grandBarrierSynthesis [Entailment.Consistent Peano] :
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat)
          (w : PNP.GrandBarrierSynthesis.Word), w.length = m →
        BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) ∧
    (∃ U : Minsky2CM, ∀ c : Nat.Partrec.Code,
      MinskyHaltsFrom U (mkCfg2 0 (2 ^ encode c) 0) ↔ (c.eval 0).Dom) ∧
    (∃ T_U : TagSystem 2, ¬ ComputablePred (fun w : List ℕ => TagHaltsFrom T_U w)) :=
  ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.2,
   exists_universal_two_counter,
   universal_two_tag_undecidable⟩

/-! ## Section 6: Grand Atlas Synthesis -/

/-- **Capstone Minsky (1961) Counter-Machine & Post `2`-Tag Grand Atlas Synthesis:**
Bundles all core pillars (`k → 2` counter compression, `BinaryTM` / `Minsky2CM` / `Nat.Partrec`
universality, constructive `2`-counter → `2`-Tag compilation, universal `2`-Tag and
`TwoTagHalting` undecidability, `1`-Tag and `1`-counter decidability sharpness contrasts,
and kernel-verified concrete traces) together with all five verified cross-module bridges. -/
theorem minsky61_counter_tag_grand_atlas_synthesis [Entailment.Consistent Peano] :
    -- Pillar 1: `k`-counter to `2`-counter Gödel prime-exponent simulation
    (∀ (k : ℕ) (M : MinskyMachine k) (c : MinskyConfig k),
      MinskyHaltsFrom M c ↔ MinskyHaltsFrom (compileKTo2 M) (encodeKTo2Cfg M c)) ∧
    -- Pillar 2: `BinaryTM` ↔ `Minsky2CM` ↔ `Nat.Partrec` universality & `TwoCounterHalting`
    ((∀ f : ℕ →. ℕ, (Minsky2ComputableFn f ↔ BTMComputableFn f) ∧
        (Minsky2ComputableFn f ↔ Nat.Partrec f)) ∧
      (REPred TwoCounterHalting ∧ ¬ REPred TwoCounterHaltingᶜ ∧
        ¬ ComputablePred TwoCounterHalting)) ∧
    -- Pillar 3: `2`-Counter → `2`-Tag simulation, universal `2`-Tag, `TwoTagHalting`
    ((∀ M : Minsky2CM, ∀ c : MinskyConfig 2,
        MinskyHaltsFrom M c ↔ TagHaltsFrom (compile2CMTo2Tag M) (encodeTagCfg M c)) ∧
      (∃ T_U : TagSystem 2, ¬ ComputablePred (fun w : List ℕ => TagHaltsFrom T_U w)) ∧
      (REPred TwoTagHalting ∧ ¬ REPred TwoTagHaltingᶜ ∧ ¬ ComputablePred TwoTagHalting)) ∧
    -- Pillar 4: Sharpness contrasts (`1`-Tag & `1`-counter decidability) + concrete traces
    ((∀ (T : PolyTagSystem Bool 1) (w : List Bool),
        PolyTagHaltsFrom T w ↔ ∀ a ∈ w, a ∈ eraseIter T (Fintype.card Bool)) ∧
      (∀ (M : MinskyMachine 1) (cfg : MinskyConfig 1),
        decideOneCounterHalts M cfg = true ↔ MinskyHaltsFrom M cfg) ∧
      (TagHaltsIn sampleHalting2Tag 3 [0, 1, 2, 1] [1] ∧
        ¬ TagHaltsFrom sampleLoop2Tag [0, 0])) ∧
    -- Pillar 5: Five verified cross-module bridges
    (ComputablePred PNP.FiniteObstruction.badCode ∧
      (∀ words : List (List Bool),
        Language.IsRegular ({ input | input ∈ words } : Language Bool)) ∧
      ComputablePred (fun w : List Bool => PNP.SelfReduciblePSPACE.bstarQBF w = true) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (∃ p₁ p₂ : BinaryMachine.Program,
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat)
            (w : PNP.GrandBarrierSynthesis.Word), w.length = m →
          BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          SATCertificate.compileTableauWord p₁ x m T ≠
            SATCertificate.compileTableauWord p₂ x m T))) :=
  ⟨fun _ M c => (minsky_k_to_2_simulation M c).1,
   ⟨minsky61_tm_iff_two_counter.1, twoCounterHalting_undecidable⟩,
   ⟨minsky2CM_to_2tag_simulation, universal_two_tag_undecidable,
    minsky61_post_two_tag_undecidable⟩,
   ⟨fun T w => oneTag_halts_iff_erasing T w,
    decideOneCounterHalts_iff,
    ⟨sampleHalting2Tag_trace, sampleLoop2Tag_never_halts.2⟩⟩,
   ⟨bridge_computablePeanoProof.2.1,
    bridge_finiteAutomata.1,
    bridge_selfReduciblePSPACE.1,
    bridge_cksAPTimeEqPSPACE.1.2,
    bridge_grandBarrierSynthesis.1⟩⟩

end PNP.Minsky61
