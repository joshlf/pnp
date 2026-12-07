/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import PNP.Buchi62OmegaAutomataCore
import PNP.Buchi62RamseyComplementationCore
import PNP.Buchi62S1SDecidabilityTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Büchi (`1962`) `ω`-Automata & `S1S` Decidability Capstone Atlas (`OmegaAutomataBuchi62Atlas`)

This capstone module unifies the formalization of J. Richard Büchi, *On a Decision Method in
Restricted Second Order Arithmetic* (1962, `doi:10.1016/s0049-237x(09)70564-6`; reprinted in
*The Collected Works of J. Richard Büchi*, `doi:10.1007/978-1-4613-8928-6_23`) across
`PNP.Buchi62OmegaAutomataCore`, `PNP.Buchi62RamseyComplementationCore`, and
`PNP.Buchi62S1SDecidabilityTheorem`, and builds five explicit verified bridges into published
repository modules:

1. **Bridge 1 — Finite-Word Automata & Deterministic Limit Closure (`PNP.FiniteAutomata`):**
   - Lifts compiled finite-list regular languages (`PNP.FiniteAutomata.list_language_regular`) and
     the finite-diagonal regular languages (`PNP.FiniteAutomata.diagonal_language_regular`) into
     `ω`-regular and `NBW`-recognizable building blocks `U · V^ω`
     (`listLang_appendOmega_omegaPower_isNBWRecognizable`,
     `diagonal_omegaPower_isNBWRecognizable`).
   - Connects any finite-state `DFA` to its deterministic Büchi limit language (`dfaLimitLang`),
     showing every finite-state `DFA` limit (in particular for `PNP.FiniteAutomata.compile`) is
     `DBW`-recognizable (`dfaLimitLang_isDBWRecognizable`, `compile_limitLang_isDBWRecognizable`),
     whereas `L_finA = (0 + 1)* 1^ω` is not the Büchi limit of any finite-state `DFA`
     (`not_exists_dfa_limitLang_eq_L_finA`).
2. **Bridge 2 — Decidable `S1S` vs. Peano Arithmetic Proof Checking (`PNP.ComputablePeanoProof`):**
   - Contrasts the complete computable truth decision procedure `decideS1S` for monadic
     second-order logic over `(ℕ, <)` (`buchi62_s1s_decidable`) with the primitive-recursive proof
     predicate for first-order Peano Arithmetic `(ℕ, +, ×)` (`primrecRel_proof_peano`,
     `checkProofPeanoNat_iff`, `checkProofBlueprint_eval_nat`).
3. **Bridge 3 — Savitch `NL ⊆ ATIME(O(log² n)) ⊆ PSPACE` Emptiness Bridge
   (`PNP.CKSAPTimeEqPSPACETheorem`):**
   - Compiles the lasso-cycle search of any `n`-state `NBW` `A` into a concrete nondeterministic
     configuration-graph `ATM` `nbwLassoATM A` over `Option (Fin n × Option (Fin n))` (cardinality
     `1 + n * (n + 1)`), proving `(nbwLassoATM A).Accepts none ↔ A.lang.Nonempty`
     (`nbwLassoATM_accepts_iff`).
   - Applies `PNP.CKSAPTimeEqPSPACETheorem.accepts_iff_savitch` directly to prove that `NBW`
     non-emptiness is decided by Savitch's midpoint-splitting alternating machine `savitchATM` at
     depth `W * (W + 2) + W + 1` with `W = Nat.size (1 + n * (n + 1)) = O(log n)`
     (`buchi62_nbw_nonempty_savitch`).
4. **Bridge 4 — `NBW` Complementation/Inclusion vs. `QBF` & `PSPACE` Barriers
   (`PNP.SelfReduciblePSPACE`):**
   - Pairs the decidable complementation, inclusion, and equivalence procedures for `NBW`
     (`nbwComplement_lang`, `decideNBWSubset_iff`, `decideNBWEquiv_iff`) with the `QBF` / `PSPACE`
     arithmetical-certificate equivalences and uniform oracle-collapse refutation
     (`inP_qbfWord_iff_qbfExists`, `ordinaryPSPACE_Q1_iff_pa_cert`,
     `no_uniform_qbf_collapsing_solver`).
5. **Bridge 5 — Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`):**
   - Packages the complete Büchi (`1962`) infinite-word automata suite together with the
     unconditional separations and four-barrier framework (`buchi62_omega_automata_grand_atlas`,
     `buchi62_vs_grand_barriers_under_consistency`).

## Prior Art & Honest Scope Disclosure

- **Prior Mechanizations:** Büchi automata on infinite words, Ramsey-based complementation, and
  `ω`-regular closure have been mechanized in other proof assistants, including the Isabelle/HOL
  Archive of Formal Proofs entries `Buchi_Complementation` (Julian Brunner) and `Omega_Automata`,
  as well as Coq `ω`-regular developments. This development provides a self-contained Lean 4
  formalization integrated with the repository's automata, arithmetic, and complexity-theory
  libraries.
- **State & Time Complexity Scope:** The constructive Ramsey complementation `nbwComplement` uses
  the reachable Büchi transition-profile monoid (`|BuchiProfile n| = 2 ^ (2 * n * n)`), yielding a
  clean `2 ^ O(n²)` state bound rather than asymptotically optimal `2 ^ O(n log n)` constructions
  (Safra, Piterman, Schewe). Likewise, `decideS1S` inherits the classic non-elementary tower
  blowup in quantifier-alternation depth (Meyer 1975).
-/

namespace PNP.OmegaAutomataBuchi62Atlas

open PNP.Buchi62OmegaAutomataCore
open PNP.Buchi62RamseyComplementationCore
open PNP.Buchi62S1SDecidabilityTheorem
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` & Deterministic Büchi Limit Closure -/

/-- The finite-word language of an explicit list `words` paired with an `ω`-power of a second
explicit list `loopWords` is `ω`-regular and `NBW`-recognizable. -/
theorem listLang_appendOmega_omegaPower_isNBWRecognizable {α : Type} [DecidableEq α]
    (words loopWords : List (List α)) :
    IsOmegaRegular (langAppendOmega ({ u | u ∈ words } : Language α)
      (omegaPowerLang ({ v | v ∈ loopWords } : Language α))) ∧
    IsNBWRecognizable (langAppendOmega ({ u | u ∈ words } : Language α)
      (omegaPowerLang ({ v | v ∈ loopWords } : Language α))) := by
  have hU : Language.IsRegular ({ u | u ∈ words } : Language α) :=
    PNP.FiniteAutomata.list_language_regular words
  have hV : Language.IsRegular ({ v | v ∈ loopWords } : Language α) :=
    PNP.FiniteAutomata.list_language_regular loopWords
  have hnbw : IsNBWRecognizable (langAppendOmega ({ u | u ∈ words } : Language α)
      (omegaPowerLang ({ v | v ∈ loopWords } : Language α))) :=
    isNBWRecognizable_appendOmega_omegaPower hU hV
  exact ⟨(buchi62_nbw_iff_omega_regular _).mp hnbw, hnbw⟩

/-- Lifting `PNP.FiniteAutomata.diagonal_language_regular`: for any `run` and parameter `p`, the
`ω`-language `L_diag · L_diag^ω` formed from `FiniteDiagonal.language run p` is both `ω`-regular
and `NBW`-recognizable. -/
theorem diagonal_omegaPower_isNBWRecognizable (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    let Ldiag : Language Bool := { input | PNP.FiniteDiagonal.language run p input = true }
    IsOmegaRegular (langAppendOmega Ldiag (omegaPowerLang Ldiag)) ∧
    IsNBWRecognizable (langAppendOmega Ldiag (omegaPowerLang Ldiag)) := by
  intro Ldiag
  have hreg : Language.IsRegular Ldiag := PNP.FiniteAutomata.diagonal_language_regular run p
  have hnbw : IsNBWRecognizable (langAppendOmega Ldiag (omegaPowerLang Ldiag)) :=
    isNBWRecognizable_appendOmega_omegaPower hreg hreg
  exact ⟨(buchi62_nbw_iff_omega_regular _).mp hnbw, hnbw⟩

/-- The Büchi limit `ω`-language of a finite-state `DFA`: infinite words having infinitely many
prefixes accepted by `D`. -/
def dfaLimitLang {α σ : Type} (D : DFA α σ) : OmegaLang α :=
  { w | InfOften (fun k => D.eval (takeOmega k w) ∈ D.accept) }

/-- Compiles any finite-state `DFA α σ` into a concrete `DBW α` over `Fin (Fintype.card σ)`
recognizing its Büchi limit language `dfaLimitLang D`. -/
noncomputable def dfaToDBW {α σ : Type} [Fintype σ] [Nonempty σ] (D : DFA α σ) : DBW α :=
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let D' := DFA.reindex e D
  { states := Fintype.card σ
    nonempty := Fintype.card_pos
    start := D'.start
    step := D'.step
    accept := fun q => @decide (q ∈ D'.accept) (Classical.propDecidable _) }

/-- Along any `ω`-word `w`, `(dfaToDBW D).run w k` tracks `Fintype.equivFin σ (D.eval (takeOmega k w))`. -/
theorem dfaToDBW_run {α σ : Type} [Fintype σ] [Nonempty σ] (D : DFA α σ) (w : OmegaWord α)
    (k : ℕ) :
    (dfaToDBW D).run w k = Fintype.equivFin σ (D.eval (takeOmega k w)) := by
  induction k with
  | zero =>
    simp [dfaToDBW, DBW.run, DFA.reindex, takeOmega_zero, DFA.eval_nil]
  | succ k ih =>
    rw [DBW.run, ih, takeOmega_succ, DFA.eval_append_singleton]
    simp [dfaToDBW, DFA.reindex]

/-- Every finite-state `DFA`'s Büchi limit language is `DBW`-recognizable (hence `NBW`-recognizable). -/
theorem dfaLimitLang_isDBWRecognizable {α σ : Type} [Fintype σ] [Nonempty σ] (D : DFA α σ) :
    IsDBWRecognizable (dfaLimitLang D) := by
  refine ⟨dfaToDBW D, ?_⟩
  ext w
  simp only [DBW.mem_lang, DBW.Accepts, dfaLimitLang, Set.mem_ofPred_eq]
  refine forall_congr' fun N => exists_congr fun k => and_congr_right fun _ => ?_
  dsimp only
  rw [dfaToDBW_run]
  change @decide _ (Classical.propDecidable _) = true ↔ D.eval (takeOmega k w) ∈ D.accept
  rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
  simp [DFA.reindex]

/-- In particular, the Büchi limit of `PNP.FiniteAutomata.compile words` is `DBW`-recognizable. -/
theorem compile_limitLang_isDBWRecognizable {α : Type} [DecidableEq α] (words : List (List α)) :
    IsDBWRecognizable (dfaLimitLang (PNP.FiniteAutomata.compile words)) := by
  have hne : Nonempty (PNP.FiniteAutomata.ListState words) :=
    ⟨(PNP.FiniteAutomata.compile words).start⟩
  exact dfaLimitLang_isDBWRecognizable (PNP.FiniteAutomata.compile words)

/-- Landweber/Büchi corollary: `L_finA = (0 + 1)* 1^ω` is not the Büchi limit language of any
finite-state `DFA`. -/
theorem not_exists_dfa_limitLang_eq_L_finA :
    ¬ ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (D : DFA Bool σ), dfaLimitLang D = L_finA := by
  rintro ⟨σ, _, _, D, hEq⟩
  have hdbw : IsDBWRecognizable L_finA := by
    rw [← hEq]
    exact dfaLimitLang_isDBWRecognizable D
  exact not_dbw_eventuallyTrue hdbw

/-! ## Section 2: Bridge 2 — Decidable `S1S` vs. Peano Arithmetic (`PNP.ComputablePeanoProof`) -/

/-- **Bridge 2 (`s1s_decidable_vs_peano_proof_checking`):** Contrasts the complete computable truth
decision procedure `decideS1S` for monadic second-order arithmetic over `(ℕ, <)` (`S1S`) against
the primitive-recursive proof-checking predicate for first-order Peano Arithmetic `(ℕ, +, ×)`
from `PNP.ComputablePeanoProof`. -/
theorem s1s_decidable_vs_peano_proof_checking :
    -- (1) Full monadic second-order truth over `(ℕ, <)` is decidable by `decideS1S`:
    (∀ φ : S1SSentence, decideS1S φ = true ↔ φ.Valid) ∧
    -- (2) First-order Peano Arithmetic `(ℕ, +, ×)` has a primitive-recursive proof relation:
    (∀ d φ : Nat, PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
        FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) :=
  ⟨buchi62_s1s_decidable,
    PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
    PNP.ComputablePeanoProof.primrecRel_proof_peano⟩

/-! ## Section 3: Bridge 3 — Savitch `NL ⊆ ATIME(O(log² n))` Emptiness Bridge
(`PNP.CKSAPTimeEqPSPACETheorem`) -/

/-- Configuration type for the nondeterministic lasso-search `ATM` of an `n`-state `NBW`:
- `none`: root configuration choosing a start state `s`;
- `some (q, none)`: prefix-search state currently at `q`, looking for an accepting anchor;
- `some (q', some a)`: cycle-search state currently at `q'`, trying to return to anchor `a`. -/
abbrev NBWLassoCfg (n : ℕ) := Option (Fin n × Option (Fin n))

/-- Exact cardinality of `NBWLassoCfg n`: `1 + n * (n + 1)`. -/
theorem card_nbwLassoCfg (n : ℕ) :
    Fintype.card (NBWLassoCfg n) = 1 + n * (n + 1) := by
  simp only [NBWLassoCfg, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Concrete nondeterministic configuration-graph `ATM` deciding `A.lang.Nonempty` by searching
for a reachable accepting state `a` with a nonempty cycle `a →+ a`. -/
def nbwLassoATM {α : Type} [FinAlpha α] (A : NBW α) : ATM (NBWLassoCfg A.states) where
  mode
    | none => .exist
    | some (_, none) => .exist
    | some (q', some a) => if q' = a then .acc else .exist
  next
    | none =>
        ((List.finRange A.states).filter (fun s => A.start s)).map fun s => some (s, none)
    | some (q, none) =>
        let succs := (List.finRange A.states).filter (nbwHasEdge A q)
        let prefixMoves := succs.map fun q' => some (q', none)
        let anchorMoves := if A.accept q then succs.map fun q' => some (q', some q) else []
        prefixMoves ++ anchorMoves
    | some (q', some a) =>
        if q' = a then []
        else ((List.finRange A.states).filter (nbwHasEdge A q')).map fun q'' => some (q'', some a)

/-- `nbwLassoATM A` is purely nondeterministic (no universal states). -/
theorem nbwLassoATM_isNondet {α : Type} [FinAlpha α] (A : NBW α) :
    (nbwLassoATM A).IsNondet := by
  intro c
  rcases c with _ | ⟨q, _ | a⟩
  · simp [nbwLassoATM]
  · simp [nbwLassoATM]
  · dsimp only [nbwLassoATM]
    split_ifs <;> simp

/-- Cycle-phase characterization: `nbwLassoATM A` accepts `some (q', some a)` iff `nbwCanReach A q' a`. -/
private theorem nbwLassoATM_accepts_cycle_iff {α : Type} [FinAlpha α] (A : NBW α)
    (q' a : Fin A.states) :
    (nbwLassoATM A).Accepts (some (q', some a)) ↔ nbwCanReach A q' a := by
  constructor
  · intro hacc
    generalize hc : (some (q', some a) : NBWLassoCfg A.states) = c at hacc
    induction hacc generalizing q' with
    | acc hm =>
      subst hc
      by_cases heq : q' = a
      · subst heq; exact ⟨[], rfl⟩
      · simp [nbwLassoATM, heq] at hm
    | exist hm hd _ ih =>
      subst hc
      by_cases heq : q' = a
      · simp [nbwLassoATM, heq] at hm
      · simp only [nbwLassoATM, heq, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_finRange,
          true_and, nbwHasEdge_iff] at hd
        obtain ⟨q'', ⟨ch, hstep⟩, rfl⟩ := hd
        obtain ⟨u, hrun⟩ := ih q'' rfl
        exact ⟨ch :: u, q'', hstep, hrun⟩
    | univ hm _ =>
      subst hc
      exact False.elim (nbwLassoATM_isNondet A _ hm)
  · rintro ⟨u, hrun⟩
    induction u generalizing q' with
    | nil =>
      subst hrun
      exact .acc (by simp [nbwLassoATM])
    | cons ch u ih =>
      obtain ⟨q'', hstep, hrun'⟩ := hrun
      by_cases heq : q' = a
      · subst heq; exact .acc (by simp [nbwLassoATM])
      · refine .exist (by simp [nbwLassoATM, heq]) ?_ (ih q'' hrun')
        simp only [nbwLassoATM, heq, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_finRange,
          true_and, nbwHasEdge_iff]
        exact ⟨q'', ⟨ch, hstep⟩, rfl⟩

/-- Prefix-phase characterization: `nbwLassoATM A` accepts `some (q, none)` iff some accepting
state `a` satisfies `nbwCanReach A q a` and `nbwCanReachPos A a a`. -/
private theorem nbwLassoATM_accepts_prefix_iff {α : Type} [FinAlpha α] (A : NBW α)
    (q : Fin A.states) :
    (nbwLassoATM A).Accepts (some (q, none)) ↔
      ∃ a : Fin A.states, A.accept a = true ∧ nbwCanReach A q a ∧ nbwCanReachPos A a a := by
  constructor
  · intro hacc
    generalize hc : (some (q, none) : NBWLassoCfg A.states) = c at hacc
    induction hacc generalizing q with
    | acc hm =>
      subst hc; simp [nbwLassoATM] at hm
    | exist hm hd hnext ih =>
      subst hc
      simp only [nbwLassoATM, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, nbwHasEdge_iff] at hd
      rcases hd with ⟨q', ⟨ch, hstep⟩, rfl⟩ | hanchor
      · obtain ⟨a, ha, ⟨u, hru⟩, hpos⟩ := ih q' rfl
        exact ⟨a, ha, ⟨ch :: u, q', hstep, hru⟩, hpos⟩
      · by_cases hq : A.accept q = true
        · simp only [hq, ↓reduceIte, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
            nbwHasEdge_iff] at hanchor
          obtain ⟨q', ⟨ch, hstep⟩, rfl⟩ := hanchor
          obtain ⟨u, hru⟩ := (nbwLassoATM_accepts_cycle_iff A q' q).mp hnext
          exact ⟨q, hq, ⟨[], rfl⟩, ⟨ch :: u, List.cons_ne_nil _ _, q', hstep, hru⟩⟩
        · simp [hq] at hanchor
    | univ hm _ =>
      subst hc; exact False.elim (nbwLassoATM_isNondet A _ hm)
  · rintro ⟨a, ha, ⟨u, hru⟩, ⟨v, hv, hrv⟩⟩
    induction u generalizing q with
    | nil =>
      subst hru
      cases v with
      | nil => exact False.elim (hv rfl)
      | cons ch v =>
        obtain ⟨q', hstep, hrv'⟩ := hrv
        refine .exist (by rfl) ?_ ((nbwLassoATM_accepts_cycle_iff A q' q).mpr ⟨v, hrv'⟩)
        simp only [nbwLassoATM, ha, ↓reduceIte, List.mem_append, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, nbwHasEdge_iff]
        right
        exact ⟨q', ⟨ch, hstep⟩, rfl⟩
    | cons ch u ih =>
      obtain ⟨q', hstep, hru'⟩ := hru
      refine .exist (by rfl) ?_ (ih q' hru')
      simp only [nbwLassoATM, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
        true_and, nbwHasEdge_iff]
      left
      exact ⟨q', ⟨ch, hstep⟩, rfl⟩

/-- `nbwLassoATM A` accepts its root configuration `none` iff `A.lang.Nonempty`. -/
theorem nbwLassoATM_accepts_iff {α : Type} [FinAlpha α] (A : NBW α) :
    (nbwLassoATM A).Accepts none ↔ A.lang.Nonempty := by
  rw [nbw_nonempty_iff_lasso_graph]
  constructor
  · intro hacc
    cases hacc with
    | acc hm => simp [nbwLassoATM] at hm
    | univ hm _ => simp [nbwLassoATM] at hm
    | exist _ hd hnext =>
      simp only [nbwLassoATM, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hd
      obtain ⟨s, hs, rfl⟩ := hd
      obtain ⟨a, ha, hreach, hpos⟩ := (nbwLassoATM_accepts_prefix_iff A s).mp hnext
      exact ⟨s, a, hs, ha, hreach, hpos⟩
  · rintro ⟨s, a, hs, ha, hreach, hpos⟩
    refine .exist (by rfl) ?_ ((nbwLassoATM_accepts_prefix_iff A s).mpr ⟨a, ha, hreach, hpos⟩)
    simp only [nbwLassoATM, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    exact ⟨s, hs, rfl⟩

/-- **Bridge 3 (`buchi62_nbw_nonempty_savitch`):** `NBW` non-emptiness reduces directly to
Savitch's midpoint-splitting alternating machine (`PNP.CKSAPTimeEqPSPACETheorem.savitchATM`)
over configuration codes of width `W = Nat.size (1 + A.states * (A.states + 1)) = O(log |Q|)`
at alternating depth `W * (W + 2) + W + 1 = O((log |Q|)²)`. -/
theorem buchi62_nbw_nonempty_savitch {α : Type} [FinAlpha α] (A : NBW α) :
    let U : Finset (NBWLassoCfg A.states) := Finset.univ
    let W : ℕ := Nat.size (1 + A.states * (A.states + 1))
    (A.lang.Nonempty ↔
      (savitchATM (encEdge (nbwLassoATM A) U) (encGoal (nbwLassoATM A) U) W).eval
        (W * (W + 2) + W + 1) (.target (encode U W none) W []) = true) ∧
    U.card = 1 + A.states * (A.states + 1) := by
  intro U W
  have hcard : U.card = 1 + A.states * (A.states + 1) := by
    simp only [U, Finset.card_univ, card_nbwLassoCfg]
  have hW : U.card ≤ 2 ^ W := by
    rw [hcard]
    exact (Nat.lt_size_self _).le
  refine ⟨?_, hcard⟩
  rw [← nbwLassoATM_accepts_iff A]
  exact accepts_iff_savitch (nbwLassoATM A) (nbwLassoATM_isNondet A) U none
    (fun _ _ _ => Finset.mem_univ _) W hW

/-! ## Section 4: Bridge 4 — `NBW` Inclusion/Equivalence vs. `QBF` (`PNP.SelfReduciblePSPACE`) -/

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic in
/-- **Bridge 4 (`buchi62_nbw_vs_self_reducible_pspace`):** Contrasts the decidable Boolean
algebra and inclusion/equivalence problem for `NBW` (`decideNBWSubset`, `decideNBWEquiv`,
`nbwComplement_lang`) against the `QBF` / `PSPACE` arithmetical-certificate equivalences and
uniform oracle-collapse refutation of `PNP.SelfReduciblePSPACE`. -/
theorem buchi62_nbw_vs_self_reducible_pspace :
    -- (1) Decidable `NBW` complementation, inclusion, and equivalence over any `[FinAlpha α]`:
    (∀ {α : Type} [FinAlpha α] (A B : NBW α),
      (nbwComplement A).lang = (A.lang)ᶜ ∧
      (decideNBWSubset A B = true ↔ A.lang ⊆ B.lang) ∧
      (decideNBWEquiv A B = true ↔ A.lang = B.lang)) ∧
    -- (2) `PSPACE` / `QBF` arithmetical-certificate characterization (`PNP.SelfReduciblePSPACE`):
    (PNP.SATCertificate.InP PNP.SelfReduciblePSPACE.qbfWord ↔
      PNP.SelfReduciblePSPACE.qbfExists.Evalb (M := Nat) ![]) ∧
    (PNP.SelfReduciblePSPACE.OrdinaryPSPACE_Q1 ↔
      ((Peano ⊢ PNP.SelfReduciblePSPACE.qbfExists) →
        ∃ w : Nat, Peano ⊢
          PNP.SelfReduciblePSPACE.qbfCert/[(↑w : ClosedTerm ℒₒᵣ)])) ∧
    -- (3) Uniform `QBF`-collapsing oracle refutation:
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun A B => ⟨nbwComplement_lang A, decideNBWSubset_iff A B, decideNBWEquiv_iff A B⟩,
    PNP.SelfReduciblePSPACE.inP_qbfWord_iff_qbfExists,
    PNP.SelfReduciblePSPACE.ordinaryPSPACE_Q1_iff_pa_cert,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 5: Bridge 5 — Grand Atlas Synthesis (`PNP.GrandBarrierSynthesis`) -/

/-- **Capstone 1 (`buchi62_omega_automata_grand_atlas`):** Unconditional grand synthesis of the
Büchi (`1962`) infinite-word automata & `S1S` decidability formalization together with its
cross-module bridges (`PNP.FiniteAutomata`, `PNP.ComputablePeanoProof`,
`PNP.CKSAPTimeEqPSPACETheorem`, `PNP.SelfReduciblePSPACE`, and the unconditional constructive
separations of `PNP.GrandBarrierSynthesis`). -/
theorem buchi62_omega_automata_grand_atlas :
    -- (1) `NBW = ω-Reg` equivalence:
    (∀ {α : Type} (L : OmegaLang α), IsNBWRecognizable L ↔ IsOmegaRegular L) ∧
    -- (2) Infinite Ramsey theorem for pairs & full Boolean algebra closure of `NBW`:
    (∀ {C : Type} [Fintype C] (c : ℕ → ℕ → C),
      ∃ (col : C) (k : ℕ → ℕ), StrictMono k ∧ ∀ i j, i < j → c (k i) (k j) = col) ∧
    (∀ {α : Type} [Fintype α] {L₁ L₂ : OmegaLang α},
      IsNBWRecognizable L₁ → IsNBWRecognizable L₂ →
        IsNBWRecognizable (L₁ ∪ L₂) ∧ IsNBWRecognizable (L₁ ∩ L₂) ∧
        IsNBWRecognizable L₁ᶜ ∧ IsNBWRecognizable (L₁ \ L₂)) ∧
    -- (3) Lasso / ultimate periodicity & decidable emptiness, inclusion, equivalence:
    (∀ {α : Type} [FinAlpha α] (A B : NBW α),
      (A.lang.Nonempty ↔ ∃ (u v : List α) (hv : v ≠ []), (u ++ω omegaPow v hv) ∈ A.lang) ∧
      (decideNBWEmpty A = true ↔ A.lang = ∅) ∧
      (decideNBWSubset A B = true ↔ A.lang ⊆ B.lang) ∧
      (decideNBWEquiv A B = true ↔ A.lang = B.lang)) ∧
    -- (4) Complete decidability of `S1S` over `(ℕ, <)`:
    (∀ φ : S1SSentence, decideS1S φ = true ↔ φ.Valid) ∧
    -- (5) Strict separation `DBW ⊊ NBW` and non-regularity of `{ squaresWord }`:
    ((∀ L : OmegaLang Bool, IsDBWRecognizable L → IsNBWRecognizable L) ∧
      (∃ L : OmegaLang Bool, IsNBWRecognizable L ∧ ¬ IsDBWRecognizable L) ∧
      ¬ IsOmegaRegular ({ squaresWord } : OmegaLang Bool)) ∧
    -- (6) Savitch `O(log² |Q|)` alternating-depth emptiness bridge (`PNP.CKSAPTimeEqPSPACETheorem`):
    (∀ {α : Type} [FinAlpha α] (A : NBW α),
      let U : Finset (NBWLassoCfg A.states) := Finset.univ
      let W : ℕ := Nat.size (1 + A.states * (A.states + 1))
      A.lang.Nonempty ↔
        (savitchATM (encEdge (nbwLassoATM A) U) (encGoal (nbwLassoATM A) U) W).eval
          (W * (W + 2) + W + 1) (.target (encode U W none) W []) = true) ∧
    -- (7) Bridge into `PNP.FiniteAutomata` (non-`DFA`-limit separation):
    (¬ ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (D : DFA Bool σ), dfaLimitLang D = L_finA) ∧
    -- (8) Bridge into `PNP.ComputablePeanoProof` (`PrimrecRel` for Peano proofs):
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) :=
  ⟨fun L => buchi62_nbw_iff_omega_regular L,
    fun c => buchi62_infinite_ramsey_pairs c,
    fun h₁ h₂ => buchi62_nbw_boolean_closure h₁ h₂,
    fun A B => buchi62_nbw_emptiness_and_lasso A B,
    buchi62_s1s_decidable,
    ⟨buchi62_dbw_strictly_weaker_than_nbw.1, buchi62_dbw_strictly_weaker_than_nbw.2,
      not_omegaRegular_singleton_squares⟩,
    fun A => (buchi62_nbw_nonempty_savitch A).1,
    not_exists_dfa_limitLang_eq_L_finA,
    PNP.ComputablePeanoProof.primrecRel_proof_peano⟩

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic in
/-- **Capstone 2 (`buchi62_vs_grand_barriers_under_consistency`):** Under consistency of Peano
Arithmetic, pairs decidable `S1S` (`(ℕ, <)`) and `NBW` closure with the unprovability witness
`Peano ⊬ counterexampleWordwiseEqBstar` and the full four-barrier synthesis of
`PNP.GrandBarrierSynthesis`. -/
theorem buchi62_vs_grand_barriers_under_consistency
    [Entailment.Consistent Peano] :
    (∀ φ : S1SSentence, decideS1S φ = true ↔ φ.Valid) ∧
    (Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨buchi62_s1s_decidable, hbar.1.1.2.2.2.2.2.2, hbar.2.1.2⟩

end PNP.OmegaAutomataBuchi62Atlas
