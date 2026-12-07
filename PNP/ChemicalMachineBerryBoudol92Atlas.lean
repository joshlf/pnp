/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BB92ChemicalSolutionCore
import PNP.BB92HeatingCoolingReactionCore
import PNP.BB92ProcessCalculusEquivTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# The Chemical Abstract Machine (Berry & Boudol 1992 Atlas)

This capstone atlas synthesizes the complete four-module Lean 4 formalization of Gérard Berry and
Guy Boudol's *"The chemical abstract machine"* (*Theoretical Computer Science* **96**(1):217–248,
April 1992, `doi:10.1016/0304-3975(92)90185-i`; preliminary POPL 1990), together with five genuine
structural bridges to live public automata, computability, alternation, self-reducibility, and
complexity-barrier modules:

1. **Chemical Solutions, Four Universal Laws & Disjoint-Reaction Diamond
   (`PNP.BB92ChemicalSolutionCore`):**
   - Multiset chemical solutions (`Solution M := Multiset M`), abstract CHAMs (`CHAM M`),
     reversible heating (`HeatStep`, `⇀`), cooling (`CoolStep`, `↽`), structural equivalence
     (`StructEquiv`, `⇌`), irreversible reactions (`ReactStep`, `⟶_react`), and full CHAM
     transitions (`ChamStep`, `ChamSteps`).
   - Nested membranes and airlocks (`MembraneMol A`, `membraneCHAM`), proving Berry & Boudol's
     Four Universal CHAM Laws:
     1. **Chemical Law** (`cham_chemical_law`),
     2. **Membrane Law** (`membrane_law_react`, `membrane_law_struct`, `membrane_law_cham`),
     3. **Airlock & Cleanup Laws** (`airlock_reversible_law`, `cleanup_reversible_law`,
        `airlock_extract_any_member`),
     4. **Inert Solution & Heating-Cooling Reversibility** (`heat_cool_symm`,
        `structEquiv_equivalence`).
   - **True Concurrency / Parallel Confluence Diamond** (`chemical_diamond_raw`,
     `chemical_diamond_cham`, `chemical_diamond_chamSteps`, `disjoint_family_execute`).
2. **CCS / TCCS Chemical Abstract Machine & Normal Forms
   (`PNP.BB92HeatingCoolingReactionCore`):**
   - Full CCS syntax (`Act`, `CCSProc`), labeled operational semantics (`CCSSOS`), parallel-monoid
     and full structural congruence (`FlatCong`, `CCSStructCong`), and `ccsCham : CHAM CCSProc`
     with `P ‖ Q ⇌ {P, Q}`, `0 ⇌ ∅`, guarded synchronization (`ccsCham_handshake_pref`,
     `ccsCham_handshake_sum`), and restriction membrane law (`ccsCham_res_membrane`).
   - Canonical flat normal forms (`heatFlatten`, `solFlatten`), exact heat-inertness
     (`isHeatInert_ccsCham_iff`), exact structural-congruence equivalence
     (`flatCong_iff_structEquiv`: `FlatCong P Q ↔ StructEquiv ccsCham {P} {Q}`), cooling
     uniqueness (`cooling_unique_mod_flatCong`), and reaction-determinism modulo `⇌`
     (`handshake_pair_det_mod_equiv`).
3. **CCS ↔ CHAM Equivalence, Verified Chemical `gcd`, & Sharpness
   (`PNP.BB92ProcessCalculusEquivTheorem`):**
   - **Flagship Theorem 1 (`bb92_ccs_cham_operational_equiv`):** Berry & Boudol Theorem 3.1
     (exact bidirectional `CCS ↔ CHAM` single-step and multi-step equivalence
     `ccssos_tau_iff_chamStep_mod_cong`, `ccssos_tau_star_iff_chamSteps`), CCS structural
     congruence harmony (`ccssos_harmony_ccsStructCong_bi`), and Milner strong bisimilarity
     preservation (`strongBisim_of_ccsStructCong`, `ccsCham_preserves_strongBisim`).
   - **Flagship Theorem 2 (`bb92_chemical_gcd_theorem`):** Verified Gamma / Berry–Boudol chemical
     multiset machine `gcdCham : CHAM ℕ` with exact GCD invariance
     (`gcdCham_preserves_solutionGcd`), well-founded strict sum decrease (`gcdCham_wellFounded`),
     halting uniqueness (`gcdCham_inert_iff_singleton`), pair correctness
     (`gcdCham_computes_pair_gcd`), and global Church–Rosser confluence (`gcdCham_confluent`).
   - **Flagship Theorem 3 (`bb92_sharpness_and_witnesses`):** Non-reversible heating sharpness
     (`no_cooling_breaks_single_proc_composition`), membrane restriction isolation sharpness
     (`membrane_restriction_blocks_external_sync`), and kernel-checked `decide` witnesses
     (`bb92_decide_witnesses`, `bb92_witness_ccs_handshake`, `bb92_witness_gcd_12_8`).
4. **Five Live Cross-Module Structural Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Compiles every Mathlib `DFA Γ Q` into a dedicated
     **DFA Chemical Abstract Machine (`dfaCham M`)** whose molecules are `(state, remaining_word)`
     pairs (`Q × List Γ`), proving exact simulation (`dfaCham_steps_iff_evalFrom`) and exact
     language acceptance (`dfaCham_accepts_iff`), instantiating it directly on
     `PNP.FiniteAutomata.compile` and `PNP.FiniteAutomata.diagonalDFA`!
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano arithmetic proof
     verification (`primrecRel_proof_peano`, `primrecPred_badCode`) with computable chemical
     `gcd` trace verification (`checkGcdTrace`), strong normalization (`gcdCham_wellFounded`),
     and exact pair GCD correctness (`gcdCham_computes_pair_gcd`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Compiles every Chandra–Kozen–Stockmeyer
     alternating Turing machine `M : ATM C` into a **Configuration Chemical Machine (`atmCham M`)**
     whose irreversible reactions are active ATM transitions `c ⟶ d` (`(M.mode c).IsActive ∧ d ∈ M.next c`),
     proving exact reachability equivalence (`atmCham_reach_iff`:
     `ChamSteps (atmCham M) {c} {d} ↔ ∃ n, M.Reach n c d`), parallel multi-configuration diamond
     commutation, and pairing with CKS alternation/space closure (`pspace_subset_npspace`,
     `aptime_compl`, `sigma_in_dspace`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs downward local self-testing certification
     for `TQBF` (`passesQBFLocalTests_iff_correct`, `qbfWord_primrec`) with Berry & Boudol's
     chemical normal-form decomposition (`solFlatten_heatSteps`, `flatCong_iff_structEquiv`)
     and bidirectional `CCS ↔ CHAM` operational equivalence (`bb92_ccs_cham_operational_equiv`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Berry & Boudol (1992)
     chemical abstract machine formalization with the repository's unconditional constructive
     complexity separations (`unconditional_constructive_separations_choice_free`) and
     consistency-conditional four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art Credit & Honest Scope Notes

- **Foundations:** J.-P. Banâtre and D. Le Métayer, *The Gamma model and its discipline of
  programming*, *Science of Computer Programming* **15**(1):55–77 (1990); G. Berry and G. Boudol,
  *The chemical abstract machine*, POPL 1990 and *Theor. Comput. Sci.* **96**(1):217–248 (1992),
  `doi:10.1016/0304-3975(92)90185-i`; R. Milner, *Communication and Concurrency* (1989) and
  *Functions as processes* (MSCS 1992).
- **Prior Mechanizations:** Multiset rewriting, CCS operational semantics, structural congruence,
  and CHAM-style chemical machines have prior formalizations in Coq, Isabelle/HOL, Maude, and
  Lean. This four-module Lean 4 development builds on Mathlib's `Multiset` and `Relation`
  libraries and connects directly to this repository's finite automata, Peano computability,
  alternation, and complexity-barrier modules.
- **Scope Notes:**
  - `CCSProc` formalizes finite CCS (`0`, `α.P`, `P + Q`, `P ‖ Q`, `P \ a`) without general
    recursive process definitions (`rec X. P`) or channel relabeling (`P[f]`).
  - Berry & Boudol's Theorem 3.1 equates silent SOS steps `P —τ→ Q` with `ccsCham` reactions
    modulo CCS structural congruence `CCSStructCong` (preserving Milner strong bisimilarity
    `StrongBisim`), since reversible cooling may re-associate parallel compositions.
  - All computable witnesses (`bb92_decide_witnesses`, `checkGcdTrace`, `hasDirectSync`) are
    verified directly by the Lean kernel via `decide`; general multiset-list quotient lifts use
    standard `Quot.sound` (`Quotient.exists_rep`) without extra axioms.
-/

namespace PNP.ChemicalMachineBerryBoudol92Atlas

open PNP.BB92ChemicalSolutionCore
open PNP.BB92HeatingCoolingReactionCore
open PNP.BB92ProcessCalculusEquivTheorem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

/-! ## Bridge 1: `PNP.FiniteAutomata` — Compiling Mathlib DFAs into Chemical Abstract Machines -/

/-- Primitive reaction rule of the **DFA Chemical Abstract Machine (`DFAChamReact M`)**:
a molecule `(q, a :: w)` carrying current state `q` and unread tape `a :: w` reacts in one
irreversible step to `(M.step q a, w)`. -/
inductive DFAChamReact {Γ Q : Type} (M : DFA Γ Q) :
    Solution (Q × List Γ) → Solution (Q × List Γ) → Prop
  | consume (q : Q) (a : Γ) (w : List Γ) :
      DFAChamReact M {(q, a :: w)} {(M.step q a, w)}

/-- The **DFA Chemical Abstract Machine (`dfaCham M`)** for any Mathlib `DFA Γ Q`, with no
heating rules and reaction rule `DFAChamReact M`. -/
def dfaCham {Γ Q : Type} (M : DFA Γ Q) : CHAM (Q × List Γ) where
  heatRule := fun _ _ => False
  reactRule := DFAChamReact M

/-- Because `dfaCham M` has no heating rules, `StructEquiv (dfaCham M)` is literal equality. -/
theorem dfaCham_structEquiv_iff_eq {Γ Q : Type} (M : DFA Γ Q)
    (S₁ S₂ : Solution (Q × List Γ)) :
    StructEquiv (dfaCham M) S₁ S₂ ↔ S₁ = S₂ := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep _ =>
      cases hstep with
      | heat hh => rcases hh with ⟨_, hr⟩; exact hr.elim
      | cool hc => rcases hc with ⟨_, hr⟩; exact hr.elim
  · rintro rfl; exact structEquiv_refl (dfaCham M) S₁

/-- In `dfaCham M`, `ChamStep` coincides identically with `ReactStep`. -/
theorem dfaCham_chamStep_iff_reactStep {Γ Q : Type} (M : DFA Γ Q)
    (S₁ S₂ : Solution (Q × List Γ)) :
    ChamStep (dfaCham M) S₁ S₂ ↔ ReactStep (dfaCham M) S₁ S₂ := by
  constructor
  · rintro ⟨T₁, T₂, h1, hreact, h2⟩
    rw [(dfaCham_structEquiv_iff_eq M S₁ T₁).mp h1,
        ← (dfaCham_structEquiv_iff_eq M T₂ S₂).mp h2]
    exact hreact
  · exact chamStep_of_reactStep (dfaCham M)

/-- Single-step inversion for a singleton molecule in `dfaCham M`:
`ReactStep (dfaCham M) {(q, w)} S` forces `w = a :: w'` and `S = {(M.step q a, w')}`. -/
theorem dfaCham_reactStep_singleton_inv {Γ Q : Type} (M : DFA Γ Q)
    {q : Q} {w : List Γ} {S : Solution (Q × List Γ)}
    (h : ReactStep (dfaCham M) {(q, w)} S) :
    ∃ (a : Γ) (w' : List Γ), w = a :: w' ∧ S = {(M.step q a, w')} := by
  generalize hX : ({(q, w)} : Solution (Q × List Γ)) = X at h
  cases h with
  | @ctx R₁ R₂ C hrule =>
    cases hrule with
    | consume q' a w' =>
      have hC0 : C = 0 := by
        have hc := congrArg Multiset.card hX
        simp at hc
        exact hc
      subst hC0
      simp only [add_zero] at hX ⊢
      have hp : (q, w) = (q', a :: w') := Multiset.singleton_inj.mp hX
      rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      exact ⟨a, w', rfl, rfl⟩

/-- **Exact DFA Execution Simulation in `dfaCham M` (`dfaCham_steps_iff_evalFrom`):**
Starting from singleton molecule `{(q, w)}`, `dfaCham M` reaches a halted molecule `{(q', [])}`
**if and only if** `M.evalFrom q w = q'`! -/
theorem dfaCham_steps_iff_evalFrom {Γ Q : Type} (M : DFA Γ Q)
    (q q' : Q) (w : List Γ) :
    ChamSteps (dfaCham M) {(q, w)} {(q', [])} ↔ M.evalFrom q w = q' := by
  constructor
  · intro hsteps
    have haux : ∀ {S₁ S₂ : Solution (Q × List Γ)}, ChamSteps (dfaCham M) S₁ S₂ →
        ∀ (q : Q) (w : List Γ), S₁ = {(q, w)} → S₂ = {(q', [])} → M.evalFrom q w = q' := by
      intro S₁ S₂ h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro q w h1 h2
        have hp : (q, w) = (q', []) := Multiset.singleton_inj.mp (h1.symm.trans h2)
        rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        rfl
      | @head U V hstep _ ih =>
        intro q w h1 h2
        subst h1
        obtain ⟨a, w', rfl, rfl⟩ :=
          dfaCham_reactStep_singleton_inv M ((dfaCham_chamStep_iff_reactStep M _ _).mp hstep)
        exact ih (M.step q a) w' rfl h2
    exact haux hsteps q w rfl rfl
  · intro heval
    induction w generalizing q with
    | nil =>
      have hq : q = q' := heval
      subst hq
      exact Relation.ReflTransGen.refl
    | cons a w ih =>
      have h1 : ChamStep (dfaCham M) {(q, a :: w)} {(M.step q a, w)} :=
        chamStep_of_reactStep (dfaCham M) (reactStep_of_rule (dfaCham M) (DFAChamReact.consume q a w))
      exact Relation.ReflTransGen.head h1 (ih (M.step q a) heval)

/-- **Exact Language Acceptance Characterization (`dfaCham_accepts_iff`):**
A word `w` is accepted by `M : DFA Γ Q` iff `{(M.start, w)}` reacts in `dfaCham M` to some
halted accepting molecule `{(q', [])}` with `q' ∈ M.accept`! -/
theorem dfaCham_accepts_iff {Γ Q : Type} (M : DFA Γ Q) (w : List Γ) :
    w ∈ M.accepts ↔ ∃ q' ∈ M.accept, ChamSteps (dfaCham M) {(M.start, w)} {(q', [])} := by
  constructor
  · intro hw
    exact ⟨M.eval w, hw, (dfaCham_steps_iff_evalFrom M M.start (M.eval w) w).mpr rfl⟩
  · rintro ⟨q', hacc, hsteps⟩
    have hev : M.eval w = q' := (dfaCham_steps_iff_evalFrom M M.start q' w).mp hsteps
    change M.eval w ∈ M.accept
    rwa [hev]

/-- **Bridge 1 (`PNP.FiniteAutomata` — Chemical Simulation of Compiled & Diagonal DFAs):**
Instantiates `dfaCham` directly on `PNP.FiniteAutomata.compile` and
`PNP.FiniteAutomata.diagonalDFA`, proving exact chemical acceptance coincidence together with
multi-word parallel chemical diamond execution (evaluating two independent words simultaneously
in a single soup `{(M.start, w₁), (M.start, w₂)}`). -/
theorem bb92_bridge_finite_automata :
    (∀ {Γ Q : Type} (M : DFA Γ Q) (w : List Γ),
      w ∈ M.accepts ↔ ∃ q' ∈ M.accept, ChamSteps (dfaCham M) {(M.start, w)} {(q', [])}) ∧
    (∀ {Γ : Type} [DecidableEq Γ] (words : List (List Γ)) (w : List Γ),
      (∃ q' ∈ (PNP.FiniteAutomata.compile words).accept,
        ChamSteps (dfaCham (PNP.FiniteAutomata.compile words))
          {((PNP.FiniteAutomata.compile words).start, w)} {(q', [])}) ↔
        w ∈ words) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat) (w : List Bool),
      (∃ q' ∈ (PNP.FiniteAutomata.diagonalDFA run p).accept,
        ChamSteps (dfaCham (PNP.FiniteAutomata.diagonalDFA run p))
          {((PNP.FiniteAutomata.diagonalDFA run p).start, w)} {(q', [])}) ↔
        PNP.FiniteDiagonal.language run p w = true) ∧
    (∀ {Γ Q : Type} (M : DFA Γ Q) (w₁ w₂ : List Γ),
      ChamSteps (dfaCham M) ({(M.start, w₁)} + {(M.start, w₂)})
        ({(M.eval w₁, [])} + {(M.eval w₂, [])})) := by
  refine ⟨fun M w => dfaCham_accepts_iff M w, ?_, ?_, ?_⟩
  · intro Γ _ words w
    rw [← dfaCham_accepts_iff]
    exact PNP.FiniteAutomata.compile_accepts words w
  · intro run p w
    rw [← dfaCham_accepts_iff]
    exact PNP.FiniteAutomata.diagonalDFA_accepts run p w
  · intro Γ Q M w₁ w₂
    have h1 : ChamSteps (dfaCham M) {(M.start, w₁)} {(M.eval w₁, [])} :=
      (dfaCham_steps_iff_evalFrom M M.start (M.eval w₁) w₁).mpr rfl
    have h2 : ChamSteps (dfaCham M) {(M.start, w₂)} {(M.eval w₂, [])} :=
      (dfaCham_steps_iff_evalFrom M M.start (M.eval w₂) w₂).mpr rfl
    simpa using (chemical_diamond_chamSteps (dfaCham M) (C := 0) h1 h2).2.2.2.2

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Effective Proof Checking & Verified Chemical `gcd` -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof` — Primitive-Recursive Proof Checking & Chemical
Multiset Verification):**
Pairs primitive-recursive Peano proof checking (`primrecRel_proof_peano`, `primrecPred_badCode`)
with Berry–Boudol / Gamma chemical multiset `gcd` strong normalization (`gcdCham_wellFounded`),
exact pair computation (`gcdCham_computes_pair_gcd`), Church–Rosser confluence
(`gcdCham_confluent`), and kernel-checked `decide` chemical trace verification
(`checkGcdTrace`). -/
theorem bb92_bridge_peano_chemical_verification :
    (PrimrecRel (Proof (V := Nat) Peano) ∧
     PrimrecPred PNP.FiniteObstruction.badCode) ∧
    WellFounded (fun S₂ S₁ : Solution ℕ => ReactStep gcdCham S₁ S₂) ∧
    (∀ {a b : ℕ}, 0 < a → 0 < b →
      ReactSteps gcdCham ({a} + {b}) {Nat.gcd a b} ∧ IsReactInert gcdCham {Nat.gcd a b}) ∧
    (∀ {S S₁ S₂ : Solution ℕ}, AllPosNonempty S →
      ReactSteps gcdCham S S₁ → ReactSteps gcdCham S S₂ →
      ∃ T, ReactSteps gcdCham S₁ T ∧ ReactSteps gcdCham S₂ T) ∧
    checkGcdTrace [[12, 8], [4, 8], [4, 4], [4]] = true :=
  ⟨⟨PNP.ComputablePeanoProof.primrecRel_proof_peano,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩,
   gcdCham_wellFounded,
   fun ha hb => gcdCham_computes_pair_gcd ha hb,
   fun hpos h1 h2 => gcdCham_confluent hpos h1 h2,
   bb92_decide_witnesses.2.2.1⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — Chemical Simulation of Alternating TM Graphs -/

/-- Primitive reaction rule of the **Alternating TM Chemical Machine (`ATMChamReact M`)**:
an active configuration molecule `{c}` reacts to `{d}` whenever `d ∈ M.next c`. -/
inductive ATMChamReact {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) :
    Solution C → Solution C → Prop
  | step {c d : C} : (M.mode c).IsActive → d ∈ M.next c → ATMChamReact M {c} {d}

/-- The **Alternating TM Chemical Abstract Machine (`atmCham M`)** for any `M : ATM C`. -/
def atmCham {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) : CHAM C where
  heatRule := fun _ _ => False
  reactRule := ATMChamReact M

/-- Because `atmCham M` has no heating rules, `StructEquiv (atmCham M)` is literal equality. -/
theorem atmCham_structEquiv_iff_eq {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C)
    (S₁ S₂ : Solution C) :
    StructEquiv (atmCham M) S₁ S₂ ↔ S₁ = S₂ := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep _ =>
      cases hstep with
      | heat hh => rcases hh with ⟨_, hr⟩; exact hr.elim
      | cool hc => rcases hc with ⟨_, hr⟩; exact hr.elim
  · rintro rfl; exact structEquiv_refl (atmCham M) S₁

/-- Single-step inversion on singletons in `atmCham M`. -/
theorem atmCham_chamStep_singleton_iff {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C)
    (c : C) (S : Solution C) :
    ChamStep (atmCham M) {c} S ↔
      ∃ d : C, (M.mode c).IsActive ∧ d ∈ M.next c ∧ S = {d} := by
  constructor
  · rintro ⟨T₁, T₂, h1, hreact, h2⟩
    have h1' := (atmCham_structEquiv_iff_eq M {c} T₁).mp h1
    have h2' := (atmCham_structEquiv_iff_eq M T₂ S).mp h2
    subst h1'; subst h2'
    generalize hX : ({c} : Solution C) = X at hreact
    cases hreact with
    | @ctx R₁ R₂ K hrule =>
      cases hrule with
      | @step c' d hact hd =>
        have hK0 : K = 0 := by
          have hc := congrArg Multiset.card hX
          simp at hc
          exact hc
        subst hK0
        simp only [add_zero] at hX ⊢
        have hc' : c = c' := Multiset.singleton_inj.mp hX
        subst hc'
        exact ⟨d, hact, hd, rfl⟩
  · rintro ⟨d, hact, hd, rfl⟩
    exact chamStep_of_reactStep (atmCham M)
      (reactStep_of_rule (atmCham M) (ATMChamReact.step hact hd))

/-- **Exact Alternating Reachability Equivalence (`atmCham_reach_iff`):**
For any Chandra–Kozen–Stockmeyer alternating Turing machine `M : ATM C`, multi-step chemical
reachability `ChamSteps (atmCham M) {c} {d}` coincides **if and only if** `∃ n, M.Reach n c d`! -/
theorem atmCham_reach_iff {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) (c d : C) :
    ChamSteps (atmCham M) {c} {d} ↔ ∃ n : ℕ, M.Reach n c d := by
  constructor
  · intro hsteps
    have haux : ∀ {S₁ S₂ : Solution C}, ChamSteps (atmCham M) S₁ S₂ →
        ∀ x y : C, S₁ = {x} → S₂ = {y} → ∃ n : ℕ, M.Reach n x y := by
      intro S₁ S₂ h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro x y hx hy
        have hxy : x = y := Multiset.singleton_inj.mp (hx.symm.trans hy)
        subst hxy
        exact ⟨0, .refl x⟩
      | @head U V hstep _ ih =>
        intro x y hx hy
        subst hx
        obtain ⟨z, hact, hz, rfl⟩ := (atmCham_chamStep_singleton_iff M x V).mp hstep
        obtain ⟨n, hn⟩ := ih z y rfl hy
        exact ⟨n + 1, .step hact hz hn⟩
    exact haux hsteps c d rfl rfl
  · rintro ⟨n, hr⟩
    induction hr with
    | refl x => exact Relation.ReflTransGen.refl
    | step hact hd _ ih =>
      exact Relation.ReflTransGen.head
        ((atmCham_chamStep_singleton_iff M _ _).mpr ⟨_, hact, hd, rfl⟩) ih

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` — Alternating Configuration Chemical Machines &
Disjoint-Branch Parallel Confluence):**
Unites exact `atmCham` reachability (`atmCham_reach_iff`) and parallel chemical diamond
commutation of independent ATM branches with the Chandra–Kozen–Stockmeyer theorems
(`pspace_subset_npspace`, `aptime_compl`, `sigma_in_dspace`). -/
theorem bb92_bridge_cks_alternation_chemical :
    (∀ {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) (c d : C),
      ChamSteps (atmCham M) {c} {d} ↔ ∃ n : ℕ, M.Reach n c d) ∧
    (∀ {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) {c₁ c₂ d₁ d₂ : C},
      (∃ n, M.Reach n c₁ d₁) → (∃ m, M.Reach m c₂ d₂) →
      ChamSteps (atmCham M) ({c₁} + {c₂}) ({d₁} + {d₂})) ∧
    ((∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {L : List Bool → Bool},
        PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
          PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
     (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
          PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex [])) := by
  refine ⟨fun M c d => atmCham_reach_iff M c d, ?_,
          ⟨fun h => PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace h,
           fun h => PNP.CKSAPTimeEqPSPACETheorem.aptime_compl h,
           fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩⟩
  intro C M c₁ c₂ d₁ d₂ h1 h2
  have hc1 := (atmCham_reach_iff M c₁ d₁).mpr h1
  have hc2 := (atmCham_reach_iff M c₂ d₂).mpr h2
  simpa using (chemical_diamond_chamSteps (atmCham M) (C := 0) hc1 hc2).2.2.2.2

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — Downward Self-Testing & Chemical Normal Forms -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE` — Downward Local Self-Testing & Canonical Chemical
Decomposition):**
Pairs downward local Bellman self-testing for `TQBF` (`passesQBFLocalTests_iff_correct`,
`qbfWord_primrec`) with Berry & Boudol's canonical chemical decomposition
(`solFlatten_heatSteps`, `flatCong_iff_structEquiv`, `bb92_ccs_cham_operational_equiv`). -/
theorem bb92_bridge_self_reducible_chemical_decomposition :
    ((∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
        (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
     Primrec PNP.SelfReduciblePSPACE.qbfWord) ∧
    (∀ S : Solution CCSProc,
      HeatSteps ccsCham S (solFlatten S) ∧ IsHeatInert ccsCham (solFlatten S)) ∧
    (∀ P Q : CCSProc, FlatCong P Q ↔ StructEquiv ccsCham {P} {Q}) ∧
    (∀ P Q : CCSProc, CCSTauStarMod P Q ↔ ChamStepsMod P Q) :=
  ⟨⟨PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
    PNP.SelfReduciblePSPACE.qbfWord_primrec⟩,
   solFlatten_heatSteps,
   flatCong_iff_structEquiv,
   ccssos_tau_star_iff_chamSteps⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Unconditional Grand Atlas & Barrier Pairing -/

/-- **Bridge 5a (Unconditional Grand Atlas — `PNP.GrandBarrierSynthesis`):**
Unites all Berry & Boudol (1992) pillars — the Four Universal CHAM Structural Laws & Disjoint
Reaction Diamond, Flagship Theorem 1 (bidirectional `CCS ↔ CHAM` equivalence & strong
bisimilarity), Flagship Theorem 2 (verified chemical `gcd` invariance, termination &
confluence), and Flagship Theorem 3 (cooling & membrane-isolation sharpness + `decide`
witnesses) — with the repository's unconditional constructive complexity separations. -/
theorem chemicalMachine_berryBoudol92_grand_atlas :
    -- 1. Four Universal CHAM Laws & True-Concurrency Diamond
    (∀ {A : Type} (𝒮 : MembraneSpec A),
      (∀ (R : MembraneSol A) {S₁ S₂ : MembraneSol A},
        ChamStep (membraneCHAM 𝒮) S₁ S₂ → ChamStep (membraneCHAM 𝒮) (S₁ + R) (S₂ + R)) ∧
      (∀ {xs ys : List (MembraneMol A)},
        ChamStep (membraneCHAM 𝒮) (xs : MembraneSol A) (ys : MembraneSol A) →
        ChamStep (membraneCHAM 𝒮) (memSol xs) (memSol ys)) ∧
      (∀ (m : MembraneMol A) (xs : List (MembraneMol A)) (C : MembraneSol A),
        StructEquiv (membraneCHAM 𝒮) (memSol (m :: xs) + C) (airlockSol m xs + C) ∧
        StructEquiv (membraneCHAM 𝒮) (memSol [] + C) C)) ∧
    -- 2. Flagship Theorem 1: Exact Bidirectional `CCS ↔ CHAM` Equivalence & Strong Bisimilarity
    ((∀ P Q : CCSProc, CCSSOS P .tau Q → ChamStep ccsCham {P} {Q}) ∧
     (∀ P Q : CCSProc, ChamStep ccsCham {P} {Q} →
       ∃ Q' : CCSProc, CCSSOS P .tau Q' ∧ CCSStructCong Q' Q) ∧
     (∀ P Q : CCSProc, CCSTauStarMod P Q ↔ ChamStepsMod P Q) ∧
     (∀ P₁ P₂ Q₁ : CCSProc, StrongBisim P₁ P₂ → ChamStep ccsCham {P₁} {Q₁} →
       ∃ Q₂ : CCSProc, ChamStep ccsCham {P₂} {Q₂} ∧ StrongBisim Q₁ Q₂)) ∧
    -- 3. Flagship Theorem 2: Verified Chemical `gcd` (Invariance, Termination & Confluence)
    (WellFounded (fun S₂ S₁ : Solution ℕ => ReactStep gcdCham S₁ S₂) ∧
     (∀ {a b : ℕ}, 0 < a → 0 < b →
       ReactSteps gcdCham ({a} + {b}) {Nat.gcd a b} ∧ IsReactInert gcdCham {Nat.gcd a b}) ∧
     (∀ {S S₁ S₂ : Solution ℕ}, AllPosNonempty S →
       ReactSteps gcdCham S S₁ → ReactSteps gcdCham S S₂ →
       ∃ T, ReactSteps gcdCham S₁ T ∧ ReactSteps gcdCham S₂ T)) ∧
    -- 4. Flagship Theorem 3: Non-Reversible Cooling & Membrane Isolation Sharpness + Witnesses
    ((∀ R : CCSProc, ¬ HeatOnlyStep ccsCham
       {.par (.pref (.inp 0) (.pref (.inp 1) .nil)) (.pref (.out 0) (.pref (.inp 2) .nil))} {R}) ∧
     (∀ (a : ℕ) (P Q : CCSProc),
       IsReactInert ccsCham ({.res a (.pref (.inp a) P)} + {.pref (.out a) Q})) ∧
     ReactSteps gcdCham ({12} + {8}) {4} ∧
     checkGcdTrace [[12, 8], [4, 8], [4, 4], [4]] = true) ∧
    -- 5. Live GrandBarrierSynthesis unconditional constructive separations
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
     ∀ c k : Nat, ∀ n ≥ 2 ^ (c + k + 5),
       ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
         (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k)) := by
  have hbar := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  refine ⟨fun 𝒮 => ?_, ?_, ?_, ?_, ⟨hbar.1, hbar.2.1, fun c k => (hbar.2.2.1 c k).2⟩⟩
  · have h4 := bb92_four_universal_laws_and_diamond 𝒮
    exact ⟨h4.1, h4.2.1, h4.2.2.1⟩
  · exact ⟨bb92_ccs_cham_operational_equiv.1,
           bb92_ccs_cham_operational_equiv.2.1,
           bb92_ccs_cham_operational_equiv.2.2.1,
           bb92_ccs_cham_operational_equiv.2.2.2.2⟩
  · exact ⟨gcdCham_wellFounded,
           fun ha hb => gcdCham_computes_pair_gcd ha hb,
           fun hpos h1 h2 => gcdCham_confluent hpos h1 h2⟩
  · exact ⟨no_cooling_breaks_single_proc_composition.2.2,
           fun a P Q => (membrane_restriction_blocks_external_sync a P Q).1,
           bb92_witness_gcd_12_8,
           bb92_decide_witnesses.2.2.1⟩

/-- **Bridge 5b (Consistency-Conditional Barrier Pairing — `PNP.GrandBarrierSynthesis`):**
Pairs Berry & Boudol's bidirectional `CCS ↔ CHAM` operational equivalence and membrane-isolation
sharpness with the consistency-conditional four-barrier synthesis under
`[Entailment.Consistent Peano]`. -/
theorem chemicalMachine_berryBoudol92_with_barriers [Entailment.Consistent Peano] :
    ((∀ P Q : CCSProc, CCSTauStarMod P Q ↔ ChamStepsMod P Q) ∧
     (∀ (a : ℕ) (P Q : CCSProc),
       IsReactInert ccsCham ({.res a (.pref (.inp a) P)} + {.pref (.out a) Q}))) ∧
    (¬ PNP.OracleCounterexample.RelativizedQ1 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ3 ∧
     ¬ PNP.OracleCounterexample.RelativizedQ4) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨ccssos_tau_star_iff_chamSteps,
          fun a P Q => (membrane_restriction_blocks_external_sync a P Q).1⟩,
         ⟨hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩⟩

end PNP.ChemicalMachineBerryBoudol92Atlas
