/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MPW92PiCalculusSyntaxCore
import PNP.MPW92ReductionAndStructCongCore
import PNP.MPW92MobilityAndEncodingTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# The Monadic `π`-Calculus of Mobile Processes (Milner, Parrow, & Walker 1992 Atlas)

This capstone atlas synthesizes the complete four-module Lean 4 formalization of Robin Milner,
Joachim Parrow, and David Walker, *"A calculus of mobile processes, I"*, *Information and
Computation* **100**(1):1–40 (September 1992), `doi:10.1016/0890-5401(92)90008-4`, together with
Milner's reduction semantics and *Functions as Processes* encodings (Milner 1992/1999; Sangiorgi &
Walker 2001), and integrates them via five live cross-module bridges across the repository:

1. **De Bruijn Syntax, Capture-Avoiding Substitution, & Structural Congruence
   (`PNP.MPW92PiCalculusSyntaxCore`):**
   - Concrete monadic `π`-calculus syntax `PiProc` (`zero`, `out`, `inp`, `tau`, `par`, `nu`,
     `rep`) in de Bruijn representation, eliminating `α`-conversion boilerplate and encoding
     Milner's scope-extrusion freshness side-condition structurally via `shift`.
   - Complete renaming and substitution algebra (`ren_id`, `ren_comp`, `ren_subst`, `subst_ren`,
     `subst_comp`, `subst0_shift`, `ren_subst0`, `subst0_zero_lift_shift`, `subst0_swap01_comm`),
     exact computable free-name membership (`mem_freeNames_iff`, `freeIn_ren_iff`,
     `ren_eq_of_freeIn`), and full structural congruence `StructCong` (`P ≡ Q`) with abelian
     monoid laws, **scope extrusion** `(ν0) P | Q ≡ (ν0)(P | shift Q)`, restriction swap,
     garbage collection `nu zero ≡ zero`, and replication unfolding `!P ≡ P | !P`, proved to
     preserve free names (`structCong_freeIn`) and be closed under arbitrary renaming and
     substitution (`structCong_ren`, `structCong_subst`, `structCong_subst0`).
2. **Reduction Semantics, Early LTS, & Flagship Theorem 1 — The Harmony Lemma
   (`PNP.MPW92ReductionAndStructCongCore`):**
   - Reduction semantics `PiRed` (`P → Q`) and multi-step `PiRedStar` (`P →* Q`), proved to obey
     **Free-Name Non-Expansion** (`piRed_freeIn`, `piRedStar_freeIn`), **Equivariance / Renaming
     Invariance** (`piRed_ren`, `piRedStar_ren`), and **Channel Mobility**
     (`scope_extrusion_mobility`: `(ν0)(x+1̄⟨0⟩.P) | x(0).Q → (ν0)(P | Q)`).
   - Early Labeled Transition System `PiLTS` (`Act` = `freeOut`, `boundOut`, `inp`, `tau`) with
     `OPEN`, `CLOSE_L`/`CLOSE_R`, `COM_L`/`COM_R`, `RES_FREE`/`RES_BOUND`, and replication rules,
     proved equivariant (`piLTS_ren`) with exact `shiftAt d` transition inversion
     (`piLTS_ren_shiftAt_inv`) and full **Structural Congruence Simulation** (`structCong_sim_lts`).
   - **Flagship Theorem 1 (`harmony_lemma`, `lts_tau_to_red`, `red_to_lts_tau`,
     `harmony_lemma_star`):** exact equivalence between silent early LTS transitions modulo
     structural congruence and reduction semantics:
     `(∃ Q', PiLTS P .tau Q' ∧ StructCong Q' Q) ↔ PiRed P Q`.
3. **Barbed Equivalence, Dynamic Mobility, Milner Encodings, & Secrecy Sharpness
   (`PNP.MPW92MobilityAndEncodingTheorem`):**
   - Observable output barbs `HasBarb` (`hasBarb_iff_struct`, `structCong_barb`), **Reduction-Closed
     Barbed Bisimilarity** `BarbedBisim` (reflexive, symmetric, transitive, containing `StructCong`
     via `structCong_barbedBisim`), and **Strong Early Bisimilarity** `StrongBisim`
     (`strongBisim_implies_barbedBisim` via the Harmony Lemma).
   - **Flagship Theorem 2 (Dynamic Link-Passing Mobility & Milner Encodings):**
     * Canonical link-passing protocol (`linkPassing_mobility`): private channel extrusion +
       private payload delivery + public reply barb;
     * Milner's encoding of Booleans and conditional branching (`encodeBool`, `encodeIf`,
       `encodeIf_true_reduces`, `encodeIf_false_reduces`, `encodeBool_context_not_barbedBisim`);
     * Milner's call-by-name `λ`-calculus translation (`SimpleLam`, `encodeLam`,
       `encodeLam_beta_env`, `encodeLam_id_app_reduces`);
     * Mobile register cells and replicated multi-client servers (`regCell_read_reduces`,
       `replicated_server_one_client`, `replicated_server_two_clients`).
   - **Flagship Theorem 3 (Sharpness — Private-Channel Secrecy & Scope-Extrusion Necessity):**
     * **Private-Channel Isolation / Secrecy (`nu_hides_barb`, `nu_private_sender_no_lts`,
       `nu_blocks_external_comm`, `nu_blocks_external_listener`):** a restricted channel cannot
       communicate with an external observer unless explicitly extruded;
     * **Non-Extruding Restriction Failure (`staticPiRed_scope_extrusion_deadlock`):** omitting
       scope extrusion yields a static-topology CCS-style calculus `StaticPiRed` in which
       `(ν0)(x+1̄⟨0⟩.P) | x(0).Q` is completely deadlocked, strictly separating mobile channel
       passing from static-topology concurrency;
     * **Kernel-Verified Concrete Traces (`mpw92_concrete_witnesses`):** six `decide`-verified
       executable reduction witnesses via `checkStep` / `checkStep_sound`.
4. **Five Live Cross-Module Atlas Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Contrasts static finite-state DFA recognition
     (`compile_accepts`, `decideWord_iff`, `list_language_regular`) against dynamic-topology
     link-passing mobility (`linkPassing_mobility`, `staticPiRed_scope_extrusion_deadlock`) and
     encodes Boolean words into lists of Milner Boolean processes (`encodeBoolProcWord_inj`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs Milner's monadic `π`-calculus encoding of
     `β`-reduction (`encodeLam_beta_env`, `encodeLam_id_app_reduces`) and replicated servers
     (`replicated_server_two_clients`) with primitive-recursive Peano proof checking
     (`checkProofPeanoNat_primrec`, `primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs the bi-directional Harmony Lemma
     (`harmony_lemma`, `harmony_lemma_star`) and barbed equivalence (`structCong_barbedBisim`,
     `strongBisim_implies_barbedBisim`) with the Chandra–Kozen–Stockmeyer `APTIME = PSPACE`
     alternation theorems (`aptime_pspace_simulations`, `qbfATM_eval`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Contrasts local operational transitions certifying
     global reduction equivalence (Harmony Lemma + private-channel isolation
     `nu_blocks_external_comm`) against downward local-test self-reducibility of `TQBF`
     (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete monadic `π`-calculus
     development with the repository's unconditional constructive separation core
     (`mpw92_grand_atlas_synthesis`) and consistency-conditional four-barrier synthesis
     (`mpw92_four_barrier_bridge`).

## Prior Art & Honest Scope Disclosure

- **Mathematical Foundations & Mechanized Prior Art:** The `π`-calculus was founded by Robin
  Milner, Joachim Parrow, and David Walker (*"A calculus of mobile processes, I & II"*,
  *Information and Computation* **100**(1):1–77, 1992; Part I `doi:10.1016/0890-5401(92)90008-4`)
  and further developed in Milner (*"Functions as Processes"*, 1992; *Communicating and Mobile
  Systems: The `π`-Calculus*, 1999) and Davide Sangiorgi & David Walker (*The `π`-Calculus: A
  Theory of Mobile Processes*, 2001). Significant prior mechanizations exist in Isabelle/HOL
  (Jesper Bengtson & Joachim Parrow's Nominal `π`-calculus formalization), Coq (Daniel
  Hirschkoff's de Bruijn `π`-calculus and subsequent developments), Abella, and Lean. The present
  four-module Lean 4 formalization provides a self-contained, zero-axiom-extension de Bruijn
  development of the monadic `π`-calculus integrated directly with the repository's automata,
  computability, and complexity modules.
- **Scope Notes:**
  - The formalization targets the **monadic synchronous `π`-calculus** with `zero`, `out`, `inp`,
    `tau`, `par`, `nu`, and replication `rep` (without guarded summation `+` or name matching
    `[x = y]P`, which are orthogonal extensions; Boolean choice and `λ`-calculus are encoded
    directly via Milner's monadic channel-passing protocols).
  - Full polyadic sort-checked `π`-calculus, asynchronous `π`-calculus, weak barbed congruence
    closure under all arbitrary contexts, and behavioral full abstraction of `encodeLam` are
    beyond this four-module core and left for future extensions.

## References

- R. Milner, J. Parrow, and D. Walker, *A calculus of mobile processes, I*, *Information and
  Computation* **100**(1):1–40, September 1992, `doi:10.1016/0890-5401(92)90008-4`.
- R. Milner, J. Parrow, and D. Walker, *A calculus of mobile processes, II*, *Information and
  Computation* **100**(1):41–77, September 1992.
- R. Milner, *Communicating and Mobile Systems: The `π`-Calculus*, Cambridge University Press,
  1999.
- D. Sangiorgi and D. Walker, *The `π`-Calculus: A Theory of Mobile Processes*, Cambridge
  University Press, 2001.
- J. Bengtson and J. Parrow, *Formalising the pi-calculus using nominal logic*, *Logical Methods
  in Computer Science* **5**(2), 2009.
-/

namespace PNP.PiCalculusMobileMPW92Atlas

open PNP.MPW92PiCalculusSyntaxCore
open PNP.MPW92ReductionAndStructCongCore
open PNP.MPW92MobilityAndEncodingTheorem
open PNP.FiniteAutomata (compile compile_accepts decideWord decideWord_iff list_language_regular)
open PNP.ComputablePeanoProof (checkProofPeanoNat checkProofPeanoNat_primrec
  checkProofBlueprint checkProofBlueprint_eval_nat primrecRel_proof_peano)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE aptime_pspace_simulations
  qbfATM qbfATM_eval)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Static DFAs vs. Mobile Channel Passing) -/

/-- Encodes a bitstring `List Bool` as a list of Milner monadic `π`-calculus Boolean processes
located at channel `b`. -/
def encodeBoolProcWord (b : Name) (w : List Bool) : List PiProc :=
  w.map (fun bit => encodeBool bit b)

/-- `encodeBoolProcWord b` is injective because `encodeBool true b` and `encodeBool false b`
are syntactically distinct (and behaviorally separated by `encodeBool_context_not_barbedBisim`). -/
theorem encodeBoolProcWord_inj (b : Name) {w₁ w₂ : List Bool}
    (h : encodeBoolProcWord b w₁ = encodeBoolProcWord b w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp [encodeBoolProcWord] at h
  | cons x₁ t₁ ih =>
    cases w₂ with
    | nil => simp [encodeBoolProcWord] at h
    | cons x₂ t₂ =>
      simp only [encodeBoolProcWord, List.map_cons, List.cons.injEq] at h
      have hx : x₁ = x₂ := by
        cases x₁ <;> cases x₂
        · rfl
        · exact absurd h.1 (by simp [encodeBool])
        · exact absurd h.1 (by simp [encodeBool])
        · rfl
      rw [hx, ih h.2]

/-- **Bridge 1 (`bridge_finite_automata_vs_mobile_picalculus`):**
Contrasts static finite-state automata recognition (`FiniteAutomata.compile_accepts`,
`decideWord_iff`, `list_language_regular`) against dynamic-topology channel-passing mobility
(`linkPassing_mobility`, `staticPiRed_scope_extrusion_deadlock`) and injective Boolean-process
word encoding (`encodeBoolProcWord_inj`, `encodeBool_context_not_barbedBisim`). -/
theorem bridge_finite_automata_vs_mobile_picalculus :
    (∀ (b : Name) {w₁ w₂ : List Bool},
      encodeBoolProcWord b w₁ = encodeBoolProcWord b w₂ → w₁ = w₂) ∧
    (∀ a r v : Name,
      PiRedStar (linkPassingSystem a r v) (.out r v .zero) ∧
      WeakBarb (linkPassingSystem a r v) r) ∧
    (∀ (x : Name) (P Q : PiProc),
      (∀ R, ¬ StaticPiRed (.par (.nu (.out (x + 1) 0 P)) (.inp x Q)) R) ∧
      PiRed (.par (.nu (.out (x + 1) 0 P)) (.inp x Q)) (.nu (.par P Q))) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      (compile words).accepts input ↔ input ∈ words) ∧
    (∀ (words : List (List Bool)) (input : List Bool),
      decideWord words input = true ↔ input ∈ words) ∧
    (∀ (words : List (List Bool)),
      ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = {w | w ∈ words}) :=
  ⟨fun b _ _ h => encodeBoolProcWord_inj b h,
   linkPassing_mobility,
   staticPiRed_scope_extrusion_deadlock,
   compile_accepts,
   decideWord_iff,
   list_language_regular⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` (Milner Encodings & PA Proof Checking) -/

/-- **Bridge 2 (`bridge_computable_peano_vs_milner_encodings`):**
Pairs Milner's operational simulation of `λ`-calculus `β`-reduction (`encodeLam_beta_env`,
`encodeLam_id_app_reduces`), Boolean conditionals (`encodeIf_true_reduces`,
`encodeIf_false_reduces`, `encodeBool_context_not_barbedBisim`), and replicated multi-client
servers (`replicated_server_two_clients`) with primitive-recursive Peano proof verification
(`checkProofPeanoNat_primrec`, `primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`). -/
theorem bridge_computable_peano_vs_milner_encodings :
    (∀ M N : SimpleLam,
      PiRedStar (encodeLam (.app (.lam M) N))
        (.nu (.nu (.par (ren betaBodyRen (encodeLam M))
          (.par .zero (.rep (.inp 0 (ren appArgRen (encodeLam N))))))))) ∧
    (∀ N : SimpleLam,
      PiRedStar (encodeLam (.app (.lam (.var 0)) N))
        (.nu (.nu (.par .zero (.par (shift (shift (encodeLam N)))
          (.rep (.inp 0 (ren appArgRen (encodeLam N))))))))) ∧
    (∀ x y : Name,
      ¬ BarbedBisim
        (encodeIf (encodeBool true) (.out x y .zero) .zero)
        (encodeIf (encodeBool false) (.out x y .zero) .zero)) ∧
    (∀ c v o₁ o₂ : Name,
      PiRedStar
        (.par (.rep (regCell c v))
          (.par (privateReplyClient c o₁) (privateReplyClient c o₂)))
        (.par (.rep (regCell c v))
          (.par (.out o₁ v .zero) (.out o₂ v .zero)))) ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    (∀ d φ : Nat,
      checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔ Proof Peano d φ) :=
  ⟨encodeLam_beta_env,
   encodeLam_id_app_reduces,
   encodeBool_context_not_barbedBisim,
   replicated_server_two_clients,
   checkProofPeanoNat_primrec,
   primrecRel_proof_peano,
   checkProofBlueprint_eval_nat⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Harmony Lemma & Alternation) -/

/-- **Bridge 3 (`bridge_cks_aptime_pspace_picalculus`):**
Pairs the monadic `π`-calculus Harmony Lemma (`harmony_lemma`, `harmony_lemma_star`), structural
congruence simulation (`structCong_sim_lts`), and behavioral equivalence hierarchy
(`structCong_barbedBisim`, `strongBisim_implies_barbedBisim`) with the Chandra–Kozen–Stockmeyer
`APTIME = PSPACE` alternation hierarchy (`aptime_pspace_simulations`, `qbfATM_eval`). -/
theorem bridge_cks_aptime_pspace_picalculus :
    (∀ P Q : PiProc, (∃ Q', PiLTS P .tau Q' ∧ StructCong Q' Q) ↔ PiRed P Q) ∧
    (∀ P Q : PiProc, PiTauStar P Q ↔ ∃ P', StructCong P P' ∧ PiRedStar P' Q) ∧
    (∀ {P Q : PiProc}, StructCong P Q → BarbedBisim P Q) ∧
    (∀ {P Q : PiProc}, StrongBisim P Q → BarbedBisim P Q) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) :=
  ⟨harmony_lemma,
   harmony_lemma_star,
   fun h => structCong_barbedBisim h,
   fun h => strongBisim_implies_barbedBisim h,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2,
   qbfATM_eval⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Local Transitions vs. Local QBF Tests) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_picalculus_secrecy`):**
Contrasts two structural local-to-global soundness certificates:
1. In the monadic `π`-calculus, free-name non-expansion (`piRed_freeIn`), private-channel
   isolation (`nu_hides_barb`, `nu_blocks_external_comm`), and the Harmony Lemma (`lts_tau_to_red`,
   `red_to_lts_tau`) certify global secrecy and operational equivalence from local LTS rules;
2. In `PSPACE`-complete `TQBF` self-reducibility, passing all local downward self-reduction tests
   (`qbfLocalTest`) certifies global evaluation correctness (`passesQBFLocalTests_iff_correct`,
   `decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_picalculus_secrecy :
    (∀ {P Q : PiProc}, PiRed P Q → ∀ k, freeIn k Q = true → freeIn k P = true) ∧
    (∀ (v : Name) (P : PiProc) (x : Name), ¬ HasBarb (.nu (.out 0 v P)) x) ∧
    (∀ (v : Name) (P Q R : PiProc),
      PiRed (.par (.nu (.out 0 v P)) Q) R →
      ∃ Q', PiRed Q Q' ∧ StructCong (.par (.nu (.out 0 v P)) Q') R) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨fun h => piRed_freeIn h,
   nu_hides_barb,
   nu_blocks_external_comm,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`mpw92_grand_atlas_synthesis`):**
Unites every flagship theorem of the Milner–Parrow–Walker (1992) monadic `π`-calculus
formalization — structural congruence invariants, Flagship Theorem 1 (Harmony Lemma),
barbed and strong bisimilarity, Flagship Theorem 2 (dynamic link-passing mobility, Milner
Boolean and `λ`-calculus encodings, replicated multi-client servers), Flagship Theorem 3
(private-channel secrecy, static-scope deadlock separation, and six kernel-verified concrete
traces) — with the repository's unconditional constructive separation core
(`unconditional_constructive_separations_choice_free`). -/
theorem mpw92_grand_atlas_synthesis :
    -- (1) Structural Congruence Free-Name & Renaming Invariance:
    ((∀ {P Q : PiProc}, StructCong P Q → ∀ k, freeIn k P = freeIn k Q) ∧
      (∀ {P Q : PiProc}, StructCong P Q → ∀ ρ, StructCong (ren ρ P) (ren ρ Q))) ∧
    -- (2) Flagship Theorem 1 (Harmony Lemma & Free-Name Non-Expansion):
    ((∀ P Q : PiProc, (∃ Q', PiLTS P .tau Q' ∧ StructCong Q' Q) ↔ PiRed P Q) ∧
      (∀ {P Q : PiProc}, PiRed P Q → ∀ ρ, PiRed (ren ρ P) (ren ρ Q))) ∧
    -- (3) Barbed Equivalence & Strong Bisimilarity Hierarchy:
    ((∀ {P Q : PiProc}, StructCong P Q → BarbedBisim P Q) ∧
      (∀ {P Q : PiProc}, StrongBisim P Q → BarbedBisim P Q)) ∧
    -- (4) Flagship Theorem 2 (Link-Passing Mobility, Booleans, `λ`-Encoding, Replicated Server):
    ((∀ a r v : Name,
        PiRedStar (linkPassingSystem a r v) (.out r v .zero) ∧
        WeakBarb (linkPassingSystem a r v) r) ∧
      (∀ N : SimpleLam,
        PiRedStar (encodeLam (.app (.lam (.var 0)) N))
          (.nu (.nu (.par .zero (.par (shift (shift (encodeLam N)))
            (.rep (.inp 0 (ren appArgRen (encodeLam N))))))))) ∧
      (∀ x y : Name,
        ¬ BarbedBisim
          (encodeIf (encodeBool true) (.out x y .zero) .zero)
          (encodeIf (encodeBool false) (.out x y .zero) .zero))) ∧
    -- (5) Flagship Theorem 3 (Secrecy Sharpness, Static-Scope Deadlock, & Concrete Witnesses):
    ((∀ (v x : Name) (P Q₀ R : PiProc),
        ¬ PiRed (.par (.nu (.out 0 v P)) (.inp x Q₀)) R) ∧
      (∀ (x : Name) (P Q : PiProc),
        (∀ R, ¬ StaticPiRed (.par (.nu (.out (x + 1) 0 P)) (.inp x Q)) R) ∧
        PiRed (.par (.nu (.out (x + 1) 0 P)) (.inp x Q)) (.nu (.par P Q))) ∧
      (checkStep .commDirect
          (.par (.out 0 1 .zero) (.inp 0 (.out 0 3 .zero)))
          (.par .zero (.out 1 2 .zero)) = true ∧
        checkStep .scopeExtrudeComm
          (.par (.nu (.out 1 0 (.inp 0 .zero))) (.inp 0 (.out 0 6 .zero)))
          (.nu (.par (.inp 0 .zero) (.out 0 6 .zero))) = true)) ∧
    -- (6) Bridge to `PNP.GrandBarrierSynthesis` constructive core (`diagonalHardLang ∉ P/poly`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨fun h => structCong_freeIn h, fun h => structCong_ren h⟩,
   ⟨harmony_lemma, fun h => piRed_ren h⟩,
   ⟨fun h => structCong_barbedBisim h, fun h => strongBisim_implies_barbedBisim h⟩,
   ⟨linkPassing_mobility, encodeLam_id_app_reduces, encodeBool_context_not_barbedBisim⟩,
   ⟨nu_blocks_external_listener, staticPiRed_scope_extrusion_deadlock,
    ⟨trace_basic_comm, trace_scope_extrusion_transfer⟩⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`mpw92_four_barrier_bridge`):**
Pairs the monadic `π`-calculus Harmony Lemma, link-passing mobility, and static-scope deadlock
separation with the repository's consistency-conditional four-barrier complexity synthesis
(`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem mpw92_four_barrier_bridge [Entailment.Consistent Peano] :
    (∀ P Q : PiProc, (∃ Q', PiLTS P .tau Q' ∧ StructCong Q' Q) ↔ PiRed P Q) ∧
    (∀ a r v : Name, WeakBarb (linkPassingSystem a r v) r) ∧
    (∀ (v : Name) (P : PiProc) (x : Name), ¬ HasBarb (.nu (.out 0 v P)) x) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨harmony_lemma,
   fun a r v => (linkPassing_mobility a r v).2,
   nu_hides_barb,
   four_barrier_and_escape_route_synthesis.1.1.1,
   four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩

end PNP.PiCalculusMobileMPW92Atlas
