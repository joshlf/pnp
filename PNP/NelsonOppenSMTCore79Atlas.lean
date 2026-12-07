/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NO79DisjointTheoryAndPurifyCore
import PNP.NO79StablyInfiniteAmalgamCore
import PNP.NO79CombinationSoundnessCompleteTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Cooperating Decision Procedures & SMT Theory Combination (Nelson–Oppen 1979 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Greg Nelson and Derek C.
Oppen, *"Simplification by Cooperating Decision Procedures"*, *ACM Transactions on Programming
Languages and Systems* **1**(2):245–257 (October 1979), `doi:10.1145/357073.357079`, together
with Derek C. Oppen (1980), Cesare Tinelli and Mehdi T. Harandi (1996), and Aaron R. Bradley and
Zohar Manna (2007), and five live cross-module structural bridges across the repository:

1. **Disjoint-Signature First-Order Semantics & Purification
   (`PNP.NO79DisjointTheoryAndPurifyCore`):**
   - Concrete first-order signatures `Sig`, disjoint signature union `Sig.union`, quantifier-free
     terms/literals/conjunctions (`QFTerm`, `QFLit`, `QFConj`), structures `Interp`, isomorphism
     transport `Interp.transport`, and isomorphism-closed theories `Theory` with disjoint union
     `Theory.union`.
   - Constructive purification algorithm `purify` introducing fresh bridge variables strictly
     above `conjVars Φ` and proving **Purification Equisatisfiability (`purify_equisat`)**,
     forward valuation extension (`purify_forward_model`), and backward restriction
     (`purify_backward_model`).
2. **Stably Infinite Theories, Variable Arrangements, & Amalgamation
   (`PNP.NO79StablyInfiniteAmalgamCore`):**
   - `StablyInfinite T` (`Nonempty (D ≃ ℕ)` model for every `T`-satisfiable conjunction, proven
     equivalent to `ℕ`-carrier models via `stablyInfinite_iff_nat_model`), `Theory.free_stablyInfinite`,
     and `Theory.ofModel_nat_stablyInfinite`.
   - Variable arrangements `Arrangement V`, conjunction encoding `Arrangement.toConj`, and
     computable Bell-number enumeration `allArrangements` via restricted growth strings (`rgs`)
     with completeness theorem `allArrangements_complete`.
   - **Flagship Theorem 1 — Stably-Infinite Amalgamation (`stably_infinite_amalgamation`):**
     explicit finite-permutation gluing (`perm_of_nodup_lists_fixing`, `equiv_nat_aligning_vals`)
     of two `ℕ`-models along any shared-variable arrangement `A`, plus closure of stable
     infiniteness under disjoint union (`stablyInfinite_union`).
3. **Combination Soundness, Completeness, Convex Propagation, & Sharpness
   (`PNP.NO79CombinationSoundnessCompleteTheorem`):**
   - **Flagship Theorem 2 — Non-Deterministic Nelson–Oppen Soundness & Completeness
     (`nelson_oppen_nondet_iff`, `nelson_oppen_purified_iff`, `nelsonOppenDecide_iff`):**
     total, terminating, sound, and complete combined decision procedure from component deciders.
   - **Flagship Theorem 3 — Deterministic Convex Equality Propagation
     (`Convex`, `convex_sat_arrangement_of_entailed`, `convexPropDecide_iff`):**
     when both `T₁` and `T₂` are stably infinite and convex, deterministic equality propagation
     via Floyd–Warshall transitive closure terminates in at most `|V|` rounds (strictly decreasing
     equivalence-class count `numClasses_lt_of_strict_merge`) without arrangement guessing and is
     exact (sound and complete).
   - **Flagship Theorem 4 — Sharpness Counterexamples & Kernel-Checked `rfl` Witnesses:**
     (a) `non_stably_infinite_combination_failure` (`T_atMost2` vs `T_atLeast3`),
     (b) `non_convex_propagation_failure` (`T_in12` vs `T_euf`), and
     (c) `nelson_oppen_concrete_decide_witnesses` / `nelson_oppen_concrete_finset_witnesses`
     (exact `rfl` executions of EUF congruence closure, pure equality, and non-convex divergence).
4. **Five Live Cross-Module Structural Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Encodes arrangements on `V` as canonical Boolean
     adjacency words (`encodeArrangementWord`) and compiles each theory's satisfiable arrangement
     set into an exact DFA (`arrangementDFA`), proving that `(T₁ ∪ T₂)`-satisfiability of
     `Φ₁ ∧ Φ₂` holds if and only if the two arrangement DFAs have **nonempty language
     intersection** (`bridge_finite_automata_arrangement_dfa`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs constructive Nelson–Oppen theory-combination
     decidability (`nelsonOppenDecide_iff`, `convexPropDecide_iff`, `purify_equisat`) with
     primitive-recursive proof verification in Peano Arithmetic (`checkProofPeanoNat_primrec`,
     `primrecRel_proof_peano`, `checkProofBlueprint_eval_nat`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Contrasts non-deterministic arrangement
     guessing (`nelson_oppen_nondet_iff`) against deterministic `≤ |V|`-round convex equality
     propagation (`convexPropDecide_iff`) and its non-convex separation witness
     (`non_convex_propagation_failure`) alongside the Chandra–Kozen–Stockmeyer `APTIME = PSPACE`
     hierarchy (`aptime_pspace_simulations`, `qbfATM_eval`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Pairs two local-to-global modular consistency
     principles: Nelson–Oppen stably-infinite amalgamation (`stably_infinite_amalgamation_sat`)
     and `TQBF` local downward self-reducibility (`passesQBFLocalTests_iff_correct`,
     `decodeQBF_encodeQBF`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Grand Atlas Synthesis uniting all four
     Nelson–Oppen (1979) flagship theorems with the repository's unconditional constructive
     complexity separation core (`unconditional_constructive_separations_choice_free`) and
     consistency-conditional four-barrier synthesis (`four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Disclosure

- **Mechanized Prior Art:** First-order signatures, purification, stably-infinite amalgamation,
  Nelson–Oppen combination, and convexity have well-established prior mechanizations across proof
  assistants (including Coq, Isabelle/HOL, and Lean SMT verification frameworks). The present
  four-module development provides a self-contained Lean 4 formalization of the Nelson–Oppen
  (1979) / Oppen (1980) / Tinelli–Harandi (1996) theory-combination stack integrated directly
  with the repository's automata, arithmetic proof-checking, and complexity modules.
- **Scope Notes:**
  - `StablyInfinite T` requires a countably infinite (`Nonempty (D ≃ ℕ)`) model for every
    `T`-satisfiable quantifier-free conjunction. For countable first-order signatures, downward
    Löwenheim–Skolem ensures equivalence with admitting an arbitrary infinite model; uncountable
    cardinal-indexed amalgamation is outside the present elementary scope.
  - Extensions to non-disjoint (shared-symbol) combinations (Ghilardi 2004), shiny/polite
    theories (Ranise–Ringeissen–Zarba 2005), and delayed theory combination inside CDCL(T) are
    natural follow-ups beyond the classical Nelson–Oppen (1979) disjoint-signature theorem.

## References

- G. Nelson and D. C. Oppen, *Simplification by cooperating decision procedures*, *ACM
  Transactions on Programming Languages and Systems* **1**(2):245–257, October 1979,
  `doi:10.1145/357073.357079`.
- D. C. Oppen, *Complexity, convexity and combinations of theories*, *Theoretical Computer
  Science* **12**(3):291–302, 1980.
- C. Tinelli and M. T. Harandi, *A new correctness proof of the Nelson–Oppen combination
  procedure*, *FroCoS 1996*, Applied Logic Series **3**, Kluwer, 103–120, 1996.
- Z. Manna and C. G. Zarba, *Combining decision procedures*, *Formal Methods at the Crossroads*,
  LNCS **2757**, Springer, 381–422, 2003.
- A. R. Bradley and Z. Manna, *The Calculus of Computation: Decision Procedures with Applications
  to Verification*, Springer, 2007.
- C. Barrett, R. Sebastiani, S. A. Seshia, and C. Tinelli, *Satisfiability Modulo Theories*,
  *Handbook of Satisfiability*, IOS Press, 825–885, 2009.
-/

namespace PNP.NelsonOppenSMTCore79Atlas

open PNP.NO79DisjointTheoryAndPurifyCore
open PNP.NO79StablyInfiniteAmalgamCore
open PNP.NO79CombinationSoundnessCompleteTheorem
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

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Arrangement DFAs & Language Intersection) -/

/-- Encode a variable arrangement `A : Arrangement V` as its canonical Boolean adjacency word
over `sortedVars V × sortedVars V` (length `|V|²`). -/
def encodeArrangementWord (V : Finset Var) (A : Arrangement V) : List Bool :=
  (sortedVars V).flatMap fun x => (sortedVars V).map (A.rel x)

/-- Injectivity of `encodeArrangementWord` on `V × V`: two arrangements on `V` have the same
Boolean adjacency word if and only if they agree on all pairs in `V × V`. -/
theorem encodeArrangementWord_eq_iff (V : Finset Var) (A₁ A₂ : Arrangement V) :
    encodeArrangementWord V A₁ = encodeArrangementWord V A₂ ↔
    ∀ x ∈ V, ∀ y ∈ V, A₁.rel x y = A₂.rel x y := by
  have hflatMap_inj : ∀ {α β : Type} (l : List α) (f g : α → List β) (k : ℕ),
      (∀ a ∈ l, (f a).length = k) → (∀ a ∈ l, (g a).length = k) →
      l.flatMap f = l.flatMap g → ∀ a ∈ l, f a = g a := by
    intro α β l
    induction l with
    | nil => intro _ _ _ _ _ _ _ h; cases h
    | cons a as ih =>
      intro f g k hf hg heq
      simp only [List.flatMap_cons] at heq
      have hlen : (f a).length = (g a).length :=
        (hf a List.mem_cons_self).trans (hg a List.mem_cons_self).symm
      have hpair := List.append_inj heq hlen
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hpair.1
      · exact ih f g k
          (fun x hx => hf x (List.mem_cons_of_mem a hx))
          (fun x hx => hg x (List.mem_cons_of_mem a hx))
          hpair.2 u hu'
  constructor
  · intro heq x hx y hy
    have hrow := hflatMap_inj (sortedVars V)
      (fun a => (sortedVars V).map (A₁.rel a))
      (fun a => (sortedVars V).map (A₂.rel a))
      (sortedVars V).length
      (fun _ _ => List.length_map _)
      (fun _ _ => List.length_map _)
      heq x (mem_sortedVars.mpr hx)
    have hmap_eq : ∀ {α β : Type} (l : List α) (f g : α → β),
        l.map f = l.map g → ∀ u ∈ l, f u = g u := by
      intro α β l
      induction l with
      | nil => intro _ _ _ _ h; cases h
      | cons a as ih =>
        intro f g h u hu
        simp only [List.map_cons, List.cons.injEq] at h
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact h.1
        · exact ih f g h.2 u hu'
    exact hmap_eq (sortedVars V) (A₁.rel x) (A₂.rel x) hrow y (mem_sortedVars.mpr hy)
  · intro hagree
    simp only [encodeArrangementWord]
    apply List.flatMap_congr
    intro x hx
    apply List.map_congr_left
    intro y hy
    exact hagree x (mem_sortedVars.mp hx) y (mem_sortedVars.mp hy)

/-- Finite list of Boolean adjacency words for all canonical arrangements on `V` accepted by
decision procedure `dec` together with `Φ`. -/
def satArrangementWords {S : Sig} (dec : QFConj S → Bool) (Φ : QFConj S) (V : Finset Var) :
    List (List Bool) :=
  ((allArrangements V).filter (fun A => dec (Φ ++ A.toConj S))).map (encodeArrangementWord V)

/-- Exact DFA compiled via `PNP.FiniteAutomata.compile` accepting precisely the Boolean
adjacency words of arrangements on `V` satisfiable with `Φ`. -/
def arrangementDFA {S : Sig} (dec : QFConj S → Bool) (Φ : QFConj S) (V : Finset Var) :
    DFA Bool (PNP.FiniteAutomata.ListState (satArrangementWords dec Φ V)) :=
  compile (satArrangementWords dec Φ V)

/-- **Bridge 1 (`bridge_finite_automata_arrangement_dfa`):**
Compiles each component theory's satisfiable shared-variable arrangements into an exact DFA via
`PNP.FiniteAutomata.compile`, proving that for signature-disjoint stably infinite theories
`T₁, T₂` with sound and complete deciders `dec₁, dec₂`, `Φ₁ ∧ Φ₂` is `(T₁ ∪ T₂)`-satisfiable if
and only if the two arrangement DFAs have **nonempty language intersection**
(`∃ w, w ∈ (arrangementDFA dec₁ Φ₁ V).accepts ∧ w ∈ (arrangementDFA dec₂ Φ₂ V).accepts`). -/
theorem bridge_finite_automata_arrangement_dfa {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂}
    (hSI₁ : StablyInfinite T₁) (hSI₂ : StablyInfinite T₂)
    (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool)
    (hdec₁ : ∀ Ψ, dec₁ Ψ = true ↔ Sat T₁ Ψ)
    (hdec₂ : ∀ Ψ, dec₂ Ψ = true ↔ Sat T₂ Ψ)
    (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var)
    (hshared : sharedVars Φ₁ Φ₂ ⊆ V) :
    (Sat (T₁.union T₂) (liftLeftConj Φ₁ ++ liftRightConj Φ₂) ↔
      ∃ w : List Bool,
        w ∈ (arrangementDFA dec₁ Φ₁ V).accepts ∧
        w ∈ (arrangementDFA dec₂ Φ₂ V).accepts) ∧
    (∀ w, decideWord (satArrangementWords dec₁ Φ₁ V) w = true ↔
      w ∈ satArrangementWords dec₁ Φ₁ V) ∧
    (∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q),
      D.accepts = {w | w ∈ satArrangementWords dec₁ Φ₁ V}) := by
  refine ⟨?_, decideWord_iff _, list_language_regular _⟩
  rw [nelson_oppen_nondet_iff hSI₁ hSI₂ Φ₁ Φ₂ V hshared]
  constructor
  · rintro ⟨A, hsat₁, hsat₂⟩
    obtain ⟨A', hmem, hagree⟩ := allArrangements_complete A
    refine ⟨encodeArrangementWord V A', ?_, ?_⟩
    · rw [arrangementDFA, compile_accepts]
      simp only [satArrangementWords, List.mem_map, List.mem_filter]
      refine ⟨A', ⟨hmem, ?_⟩, rfl⟩
      rw [hdec₁, Arrangement.toConj_congr S₁ A' A hagree]
      exact hsat₁
    · rw [arrangementDFA, compile_accepts]
      simp only [satArrangementWords, List.mem_map, List.mem_filter]
      refine ⟨A', ⟨hmem, ?_⟩, rfl⟩
      rw [hdec₂, Arrangement.toConj_congr S₂ A' A hagree]
      exact hsat₂
  · rintro ⟨w, hw₁, hw₂⟩
    rw [arrangementDFA, compile_accepts] at hw₁ hw₂
    simp only [satArrangementWords, List.mem_map, List.mem_filter] at hw₁ hw₂
    obtain ⟨A₁, ⟨_, hok₁⟩, rfl⟩ := hw₁
    obtain ⟨A₂, ⟨_, hok₂⟩, heqw⟩ := hw₂
    have hagree : ∀ x ∈ V, ∀ y ∈ V, A₁.rel x y = A₂.rel x y :=
      (encodeArrangementWord_eq_iff V A₁ A₂).mp heqw.symm
    refine ⟨A₁, (hdec₁ _).mp hok₁, ?_⟩
    rw [Arrangement.toConj_congr S₂ A₁ A₂ hagree]
    exact (hdec₂ _).mp hok₂

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` (Decidable SMT Combination vs. PA) -/

/-- **Bridge 2 (`bridge_computable_peano_vs_nelson_oppen`):**
Pairs constructive Nelson–Oppen theory combination — purification equisatisfiability
(`purify_equisat`), non-deterministic combined decidability (`nelsonOppenDecide_iff`), and
deterministic convex equality propagation (`convexPropDecide_iff`) — with primitive-recursive
proof checking in Peano Arithmetic (`checkProofPeanoNat_primrec`, `primrecRel_proof_peano`,
`checkProofBlueprint_eval_nat`), contrasting decidable quantifier-free theory combination with
full first-order arithmetic proof verification. -/
theorem bridge_computable_peano_vs_nelson_oppen :
    (∀ {S₁ S₂ : Sig} (T₁ : Theory S₁) (T₂ : Theory S₂) (Φ : QFConj (S₁.union S₂)),
      Sat (T₁.union T₂) Φ ↔
      Sat (T₁.union T₂) (liftLeftConj (purify Φ).1 ++ liftRightConj (purify Φ).2)) ∧
    (∀ {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂},
      StablyInfinite T₁ → StablyInfinite T₂ →
      ∀ (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool),
        (∀ Ψ, dec₁ Ψ = true ↔ Sat T₁ Ψ) →
        (∀ Ψ, dec₂ Ψ = true ↔ Sat T₂ Ψ) →
        ∀ Φ, nelsonOppenDecide dec₁ dec₂ Φ = true ↔ Sat (T₁.union T₂) Φ) ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecRel (Proof (V := Nat) Peano) ∧
    (∀ d φ : Nat,
      checkProofBlueprint.resultDef.val.Evalb ![1, (⟪d, φ⟫ : Nat)] ↔ Proof Peano d φ) :=
  ⟨fun T₁ T₂ Φ => purify_equisat T₁ T₂ Φ,
   fun hSI₁ hSI₂ dec₁ dec₂ h1 h2 Φ => nelsonOppenDecide_iff hSI₁ hSI₂ dec₁ dec₂ h1 h2 Φ,
   checkProofPeanoNat_primrec,
   primrecRel_proof_peano,
   checkProofBlueprint_eval_nat⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Nondet vs. Convex & CKS Hierarchy) -/

/-- **Bridge 3 (`bridge_cks_aptime_pspace_nelson_oppen`):**
Pairs the algorithmic dichotomy inside Nelson–Oppen theory combination — non-deterministic
arrangement guessing (`nelson_oppen_nondet_iff`), deterministic `≤ |V|`-round convex equality
propagation (`convexPropDecide_iff`), and the sharpness witness separating non-convex theories
from deterministic propagation (`non_convex_propagation_failure`) — with the
Chandra–Kozen–Stockmeyer `APTIME = PSPACE` simulation hierarchy (`aptime_pspace_simulations`,
`qbfATM_eval`). -/
theorem bridge_cks_aptime_pspace_nelson_oppen :
    (∀ {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂},
      StablyInfinite T₁ → StablyInfinite T₂ → Convex T₁ → Convex T₂ →
      ∀ (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool),
        (∀ Ψ, dec₁ Ψ = true ↔ Sat T₁ Ψ) →
        (∀ Ψ, dec₂ Ψ = true ↔ Sat T₂ Ψ) →
        ∀ Φ, convexPropDecide dec₁ dec₂ Φ = true ↔ Sat (T₁.union T₂) Φ) ∧
    (StablyInfinite T_in12 ∧ StablyInfinite T_euf ∧ ¬ Convex T_in12 ∧
      ¬ Sat (T_in12.union T_euf) (liftLeftConj nonConvexPhi1 ++ liftRightConj nonConvexPhi2)) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) :=
  ⟨fun hSI₁ hSI₂ hC₁ hC₂ dec₁ dec₂ h1 h2 Φ =>
      convexPropDecide_iff hSI₁ hSI₂ hC₁ hC₂ dec₁ dec₂ h1 h2 Φ,
   ⟨non_convex_propagation_failure.1,
    non_convex_propagation_failure.2.1,
    non_convex_propagation_failure.2.2.1,
    non_convex_propagation_failure.2.2.2.2⟩,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2,
   qbfATM_eval⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Modular Local-to-Global Consistency) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_modular_consistency`):**
Pairs two local-to-global consistency certification principles:
1. In Nelson–Oppen theory combination, local consistency of purified pure fragments `Φ₁ ∧ A` and
   `Φ₂ ∧ A` over a shared-variable arrangement `A` certifies global `(T₁ ∪ T₂)`-satisfiability
   (`stably_infinite_amalgamation_sat`, `nelson_oppen_purified_iff`);
2. In `PSPACE`-complete `TQBF` self-reducibility, passing all local downward self-reduction
   consistency tests (`qbfLocalTest`) certifies global correctness (`passesQBFLocalTests_iff_correct`,
   `decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_modular_consistency :
    (∀ {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂},
      StablyInfinite T₁ → StablyInfinite T₂ →
      ∀ (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var),
        sharedVars Φ₁ Φ₂ ⊆ V →
        ∀ (A : Arrangement V),
          Sat T₁ (Φ₁ ++ A.toConj S₁) → Sat T₂ (Φ₂ ++ A.toConj S₂) →
          Sat (T₁.union T₂) (liftLeftConj Φ₁ ++ liftRightConj Φ₂)) ∧
    (∀ {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂},
      StablyInfinite T₁ → StablyInfinite T₂ →
      ∀ (Φ : QFConj (S₁.union S₂)),
        Sat (T₁.union T₂) Φ ↔
        ∃ A : Arrangement (sharedVars (purify Φ).1 (purify Φ).2),
          Sat T₁ ((purify Φ).1 ++ A.toConj S₁) ∧ Sat T₂ ((purify Φ).2 ++ A.toConj S₂)) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨fun hSI₁ hSI₂ Φ₁ Φ₂ V hsub A h1 h2 =>
      stably_infinite_amalgamation_sat hSI₁ hSI₂ Φ₁ Φ₂ V hsub A h1 h2,
   fun hSI₁ hSI₂ Φ => nelson_oppen_purified_iff hSI₁ hSI₂ Φ,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`nelson_oppen_1979_grand_atlas_synthesis`):**
Unites every flagship theorem of the Nelson–Oppen (1979) formalization —
(1) constructive purification equisatisfiability (`purify_equisat`),
(2) stably-infinite amalgamation and closure under disjoint union
    (`stably_infinite_amalgamation_sat`, `stablyInfinite_union`),
(3) non-deterministic combined decidability (`nelsonOppenDecide_iff`) and deterministic
    `≤ |V|`-round convex equality propagation (`convexPropDecide_iff`),
(4) both sharpness counterexamples (`non_stably_infinite_combination_failure`,
    `non_convex_propagation_failure`) and kernel-checked `rfl` combination witnesses
    (`nelson_oppen_concrete_decide_witnesses`) —
with the repository's unconditional constructive complexity separation core
(`unconditional_constructive_separations_choice_free`). -/
theorem nelson_oppen_1979_grand_atlas_synthesis :
    -- (1) Constructive Purification Equisatisfiability:
    (∀ {S₁ S₂ : Sig} (T₁ : Theory S₁) (T₂ : Theory S₂) (Φ : QFConj (S₁.union S₂)),
      Sat (T₁.union T₂) Φ ↔
      Sat (T₁.union T₂) (liftLeftConj (purify Φ).1 ++ liftRightConj (purify Φ).2)) ∧
    -- (2) Flagship Theorem 1: Stably-Infinite Amalgamation & Closure:
    ((∀ {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂},
        StablyInfinite T₁ → StablyInfinite T₂ →
        ∀ (Φ₁ : QFConj S₁) (Φ₂ : QFConj S₂) (V : Finset Var),
          sharedVars Φ₁ Φ₂ ⊆ V →
          ∀ (A : Arrangement V),
            Sat T₁ (Φ₁ ++ A.toConj S₁) → Sat T₂ (Φ₂ ++ A.toConj S₂) →
            Sat (T₁.union T₂) (liftLeftConj Φ₁ ++ liftRightConj Φ₂)) ∧
      (∀ {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂},
        StablyInfinite T₁ → StablyInfinite T₂ → StablyInfinite (T₁.union T₂))) ∧
    -- (3) Flagship Theorems 2 & 3: Nondeterministic & Deterministic Convex Combination:
    ((∀ {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂},
        StablyInfinite T₁ → StablyInfinite T₂ →
        ∀ (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool),
          (∀ Ψ, dec₁ Ψ = true ↔ Sat T₁ Ψ) →
          (∀ Ψ, dec₂ Ψ = true ↔ Sat T₂ Ψ) →
          ∀ Φ, nelsonOppenDecide dec₁ dec₂ Φ = true ↔ Sat (T₁.union T₂) Φ) ∧
      (∀ {S₁ S₂ : Sig} {T₁ : Theory S₁} {T₂ : Theory S₂},
        StablyInfinite T₁ → StablyInfinite T₂ → Convex T₁ → Convex T₂ →
        ∀ (dec₁ : QFConj S₁ → Bool) (dec₂ : QFConj S₂ → Bool),
          (∀ Ψ, dec₁ Ψ = true ↔ Sat T₁ Ψ) →
          (∀ Ψ, dec₂ Ψ = true ↔ Sat T₂ Ψ) →
          ∀ Φ, convexPropDecide dec₁ dec₂ Φ = true ↔ Sat (T₁.union T₂) Φ)) ∧
    -- (4) Flagship Theorem 4: Sharpness Counterexamples & Concrete `rfl` Witnesses:
    ((¬ StablyInfinite T_atMost2 ∧ StablyInfinite T_atLeast3) ∧
      (StablyInfinite T_in12 ∧ ¬ Convex T_in12 ∧
        ¬ Sat (T_in12.union T_euf) (liftLeftConj nonConvexPhi1 ++ liftRightConj nonConvexPhi2)) ∧
      (convexPropListDecide decIn12 decUnaryF nonConvexPhi1 nonConvexPhi2 [0, 1, 2] = true ∧
        nelsonOppenListDecide decIn12 decUnaryF nonConvexPhi1 nonConvexPhi2 [0, 1, 2] = false)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` constructive core (`diagonalHardLang ∉ P/poly`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fun T₁ T₂ Φ => purify_equisat T₁ T₂ Φ,
   ⟨fun hSI₁ hSI₂ Φ₁ Φ₂ V hsub A h1 h2 =>
      stably_infinite_amalgamation_sat hSI₁ hSI₂ Φ₁ Φ₂ V hsub A h1 h2,
    fun hSI₁ hSI₂ => stablyInfinite_union hSI₁ hSI₂⟩,
   ⟨fun hSI₁ hSI₂ dec₁ dec₂ h1 h2 Φ => nelsonOppenDecide_iff hSI₁ hSI₂ dec₁ dec₂ h1 h2 Φ,
    fun hSI₁ hSI₂ hC₁ hC₂ dec₁ dec₂ h1 h2 Φ =>
      convexPropDecide_iff hSI₁ hSI₂ hC₁ hC₂ dec₁ dec₂ h1 h2 Φ⟩,
   ⟨⟨non_stably_infinite_combination_failure.1, non_stably_infinite_combination_failure.2.1⟩,
    ⟨non_convex_propagation_failure.1, non_convex_propagation_failure.2.2.1,
      non_convex_propagation_failure.2.2.2.2⟩,
    ⟨nelson_oppen_concrete_decide_witnesses.2.2.2.2.1,
      nelson_oppen_concrete_decide_witnesses.2.2.2.2.2⟩⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`nelson_oppen_1979_four_barrier_bridge`):**
Pairs the Nelson–Oppen (1979) stably-infinite combination and sharpness witnesses with the full
four-barrier complexity synthesis (`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem nelson_oppen_1979_four_barrier_bridge [Entailment.Consistent Peano] :
    StablyInfinite (T_in12.union T_euf) ∧
    (¬ StablyInfinite T_atMost2 ∧ ¬ Convex T_in12) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨stablyInfinite_union T_in12_stablyInfinite T_euf_stablyInfinite,
   ⟨T_atMost2_not_stablyInfinite, T_in12_not_convex⟩,
   four_barrier_and_escape_route_synthesis.1.1.1,
   four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩

end PNP.NelsonOppenSMTCore79Atlas
