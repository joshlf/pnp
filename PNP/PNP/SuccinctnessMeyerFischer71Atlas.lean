/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.DFA
import Mathlib.Computability.NFA
import Mathlib.Computability.RE
import Mathlib.Computability.RegularExpressions
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.ComputablePeanoProof
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.MF71AutomataSuccinctnessCore
import PNP.MF71ExponentialAndUnboundedTheorem
import PNP.MF71GrammarAndNonRecursiveCore
import PNP.SelfReduciblePSPACE

/-!
# Meyer–Fischer (`1971`) Descriptional Complexity Atlas

This atlas integrates the formalization of A. R. Meyer and M. J. Fischer, *Economy of description
by automata, grammars, and formal systems*, 12th Annual Symposium on Switching and Automata Theory
(SWAT / FOCS 1971), pp. 188–191, `doi:10.1109/swat.1971.11`, with five live repository modules:

1. **`PNP.FiniteAutomata`:** connects `FiniteAutomata.wordDFA` directly to the exponential
   `pow2CFG k` language `{true^{2^k}}` (`4k + 3` CFG size vs. `≥ 2^k + 2` DFA states) and to
   complemented valid halting-history recognition for `nonValCompCFG M x`.
2. **`PNP.ComputablePeanoProof`:** instantiates the axiomatic witness-bound non-recursive tradeoff
   to Peano arithmetic proof lengths (`checkProofPeanoNat_iff` and `checkProofPeanoNat_primrec`),
   yielding a Gödel–Meyer–Fischer proof-length speedup theorem (`mf71_peano_proof_length_nonrecursive`)
   for any computable sentence family with undecidable `Peano`-provability.
3. **`PNP.CKSAPTimeEqPSPACETheorem`:** proves `¬ PolyBounded (fun n => 2 ^ n)` and contrasts the
   exact `2^n` NFA/reversal blowups and non-recursive `CFG → DFA` tradeoffs against the
   polynomial-bounded alternating-time / space simulations (`aptime_pspace_simulations`).
4. **`PNP.SelfReduciblePSPACE`:** co-states the uniform non-recursive description tradeoffs
   alongside bottom-up QBF evaluation (`qbfWordFast_eq_qbfWord`) and oracle-collapsing non-uniform
   barriers (`no_uniform_qbf_collapsing_solver`).
5. **`PNP.GrandBarrierSynthesis`:** packages the unified Meyer–Fischer hierarchy and Peano
   proof-length bridge alongside `unconditional_constructive_separations_choice_free` in the master
   capstone `succinctness_meyer_fischer_71_grand_atlas`.

## Prior Art and Scope

- **Foundational literature credited:**
  - A. R. Meyer & M. J. Fischer (SWAT/FOCS 1971, `doi:10.1109/swat.1971.11`): exact `2^n`
    `NFA → DFA` succinctness, non-recursive `CFG → DFA` tradeoff on `REG`, and axiomatic
    descriptional-complexity tradeoffs for formal systems and grammars.
  - F. R. Moore (1971): independent exact `2^n` NFA-to-DFA state-complexity construction.
  - L. G. Valiant (1976): non-recursive tradeoffs for deterministic pushdown automata and
    unambiguous grammars.
  - J. Hartmanis (1980): systematic exposition of non-recursive tradeoffs between formal systems,
    grammars, and automata.
  - E. Leiss (1981): ternary `n`-state DFA witness achieving exact `2^n` reversal blowup.
- **Repository & proof-assistant ecosystem credited:**
  - `PNP.FiniteAutomata` for the live single-word `wordDFA` and finite-list DFA compilation.
  - Mathlib (`Mathlib.Computability.{DFA,NFA,RegularExpressions,ContextFreeGrammar,Halting,RE}` and
    `TuringMachine.*`) for automata, grammars, partial recursive codes, and TM compilations.
  - Extensive prior mechanizations of finite automata, Myhill–Nerode, and context-free grammars
    exist in Isabelle/HOL, Coq, and Lean/Mathlib; this development builds directly on Mathlib's
    definitions and makes no claim of historical priority over prior mechanizations.
- **Scope and honesty note:**
  - Flagship Theorem 1 (`mf71_nonrecursive_cfg_vs_dfa_tradeoff`) uses a concrete universal
    single-tape Turing machine compiled from `Nat.Partrec.Code` via Mathlib's `ToPartrec`,
    `PartrecToTM2`, `TM2to1`, and `TM1to0` pipeline, and proves the non-recursive `CFG → DFA`
    tradeoff on a fixed finite alphabet `HistSym mΓ mQ` with zero axioms beyond Lean's standard
    `[propext, Classical.choice, Quot.sound]`.
  - Flagship Theorem 3 (`mf71_axiomatic_nonrecursive_tradeoff`) and `mf71_cfg_vs_decidable_univ_system_nonrecursive`
    capture sub-CFL systems such as `DPDA` and unambiguous `CFG` abstractly via their computable
    size-bounded enumeration and decidable universality hypotheses rather than constructing a
    concrete pushdown automaton interpreter.
  - `mf71_peano_proof_length_nonrecursive` is parameterized cleanly by the undecidability
    hypothesis `¬ ComputablePred (fun e => ∃ d, Proof Peano d (ψ e))` on the target sentence
    family `ψ`, connecting directly to the live primitive-recursive `Peano` proof checker in
    `PNP.ComputablePeanoProof`.
-/

namespace PNP.SuccinctnessMeyerFischer71Atlas

open scoped Computability
open PNP.MF71AutomataSuccinctnessCore
open PNP.MF71GrammarAndNonRecursiveCore
open PNP.MF71ExponentialAndUnboundedTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` — `wordDFA` Meets Exponential & Non-Recursive CFGs -/

/-- `PNP.FiniteAutomata.wordDFA` recognizes the exact language of `pow2CFG k`, giving a concrete
live DFA paired with the `4 * k + 3` grammar size and `2 ^ k + 2` state lower bound. -/
theorem bridge_finiteAutomata_pow2CFG (k : ℕ) :
    (PNP.FiniteAutomata.wordDFA (List.replicate (2 ^ k) true)).accepts = (pow2CFG k).language ∧
    cfgSize (pow2CFG k) = 4 * k + 3 ∧
    2 ^ k + 2 ≤ dfaSize (PNP.FiniteAutomata.wordDFA (List.replicate (2 ^ k) true)) := by
  have hacc : (PNP.FiniteAutomata.wordDFA (List.replicate (2 ^ k) true)).accepts =
      (pow2CFG k).language := by
    rw [pow2CFG_language]
    ext w
    change w ∈ (PNP.FiniteAutomata.wordDFA (List.replicate (2 ^ k) true)).accepts ↔
      w = List.replicate (2 ^ k) true
    exact PNP.FiniteAutomata.wordDFA_accepts (List.replicate (2 ^ k) true) w
  exact ⟨hacc, pow2CFG_size k, (pow2CFG_succinctness k).2.2 _ _ hacc⟩

/-- On any halting input `(M, x)` at step `t`, the complement of `PNP.FiniteAutomata.wordDFA`
on the valid computation history `validHistOf M x t` recognizes `(nonValCompCFG M x).language`
and requires at least `t + 3` states. -/
theorem bridge_finiteAutomata_nonValCompCFG {mΓ mQ : ℕ} (M : FinTM0 mΓ mQ)
    (x : List (Fin (mΓ + 1))) {t : ℕ} (ht : haltsAt M x t) :
    (dfaCompl (PNP.FiniteAutomata.wordDFA (validHistOf M x t))).accepts =
      (nonValCompCFG M x).language ∧
    t + 3 ≤ dfaSize (dfaCompl (PNP.FiniteAutomata.wordDFA (validHistOf M x t))) := by
  have hacc : (dfaCompl (PNP.FiniteAutomata.wordDFA (validHistOf M x t))).accepts =
      (nonValCompCFG M x).language := by
    rw [nonValCompCFG_language_of_haltsAt M x ht]
    ext w
    change w ∈ (dfaCompl (PNP.FiniteAutomata.wordDFA (validHistOf M x t))).accepts ↔
      w ∈ (Set.univ \ {validHistOf M x t} : Set _)
    simp [dfaCompl_accepts, PNP.FiniteAutomata.wordDFA_accepts, Set.mem_sdiff]
  have hlb := cosingleton_dfa_lower_bound HistSym.sep0 HistSym.sep1 (fun h => by cases h)
    (validHistOf M x t) (dfaCompl (PNP.FiniteAutomata.wordDFA (validHistOf M x t)))
    (hacc.trans (nonValCompCFG_language_of_haltsAt M x ht))
  have hgt := validHistOf_length_gt M x t
  exact ⟨hacc, by omega⟩

/-! ## Bridge 2: `PNP.ComputablePeanoProof` — Gödel–Meyer–Fischer Proof-Length Speedup -/

/-- **Gödel–Meyer–Fischer Proof-Length Non-Recursive Speedup over Live `Peano`:**
For any computable family `ψ : ℕ → ℕ` of Peano sentence codes whose `Peano`-provability
(`∃ d : ℕ, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d (ψ e)`)
is undecidable, NO total computable function `f : ℕ → ℕ` bounds the shortest `Peano` proof code
`d` in terms of `e`. -/
theorem mf71_peano_proof_length_nonrecursive
    (ψ : ℕ → ℕ) (hψ : Computable ψ)
    (hUndec : ¬ ComputablePred (fun e : ℕ =>
      ∃ d : ℕ, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano d (ψ e))) :
    ∀ f : ℕ → ℕ, Computable f →
      ∃ e : ℕ,
        (∃ d : ℕ, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano d (ψ e)) ∧
        ∀ d : ℕ, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano d (ψ e) → f e < d := by
  let W : ℕ → ℕ → Prop := fun e d =>
    FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano d (ψ e)
  have hW : ComputablePred (fun p : ℕ × ℕ => W p.1 p.2) := by
    classical
    have hcomp : Computable (fun p : ℕ × ℕ =>
        PNP.ComputablePeanoProof.checkProofPeanoNat p.2 (ψ p.1)) :=
      PNP.ComputablePeanoProof.checkProofPeanoNat_primrec.to_comp.comp
        Computable.snd (hψ.comp Computable.fst)
    refine ⟨inferInstance, hcomp.of_eq fun p => ?_⟩
    cases hchk : PNP.ComputablePeanoProof.checkProofPeanoNat p.2 (ψ p.1) with
    | true =>
      have hp : W p.1 p.2 := (PNP.ComputablePeanoProof.checkProofPeanoNat_iff p.2 (ψ p.1)).mp hchk
      exact (decide_eq_true hp).symm
    | false =>
      have hnp : ¬ W p.1 p.2 := fun hp => by
        have ht := (PNP.ComputablePeanoProof.checkProofPeanoNat_iff p.2 (ψ p.1)).mpr hp
        rw [hchk] at ht; cases ht
      exact (decide_eq_false hnp).symm
  exact mf71_axiomatic_witness_bound_nonrecursive W hW hUndec

/-- Direct sentence-code specialization of `mf71_peano_proof_length_nonrecursive` (`ψ = id`):
if `Peano`-provability on sentence Gödel codes is undecidable, no computable function bounds
minimal `Peano` proof codes in terms of the sentence code `φ`. -/
theorem mf71_peano_proof_length_nonrecursive_id
    (hUndec : ¬ ComputablePred (fun φ : ℕ =>
      ∃ d : ℕ, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
        FFL.FirstOrder.Arithmetic.Peano d φ)) :
    ∀ f : ℕ → ℕ, Computable f →
      ∃ φ : ℕ,
        (∃ d : ℕ, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano d φ) ∧
        ∀ d : ℕ, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano d φ → f φ < d :=
  mf71_peano_proof_length_nonrecursive id Computable.id hUndec

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` — Exponential Blowup Escapes `PolyBounded` -/

/-- Auxiliary growth bound: for every `m ≥ 5`, `m * m < 2 ^ m`. -/
theorem sq_lt_two_pow_of_ge_five : ∀ m : ℕ, 5 ≤ m → m * m < 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h5 : m < 5
    · have hm4 : m = 4 := by omega
      subst hm4; decide
    · have hih := ih (by omega)
      have h2m : 2 * m + 1 < m * m := by nlinarith
      have hstep : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      omega

/-- The exact `2 ^ n` NFA-to-DFA and DFA-reversal state blowup is NOT polynomially bounded in the
sense of `PNP.CKSAPTimeEqPSPACETheorem.PolyBounded`. -/
theorem exp_not_polyBounded :
    ¬ PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n : ℕ => 2 ^ n) := by
  rintro ⟨k, hk⟩
  let m : ℕ := max 5 (k + 2)
  have hm5 : 5 ≤ m := le_max_left 5 (k + 2)
  have hmk : k + 2 ≤ m := le_max_right 5 (k + 2)
  let n : ℕ := 2 ^ m
  have hbound := hk n
  have hsq : m * m < n := sq_lt_two_pow_of_ge_five m hm5
  have hmk_lt : m * k + 1 < n := by
    have h1 : m * k + 1 < m * m := by nlinarith
    omega
  have hnk : n ^ k = 2 ^ (m * k) := by
    dsimp only [n]
    rw [← Nat.pow_mul]
  have hk_le : k ≤ 2 ^ (m * k) := by
    have h1 : k ≤ m * k := by
      cases k with
      | zero => simp
      | succ k' =>
        have hpos : 1 ≤ m := by omega
        simpa using Nat.mul_le_mul_right (k' + 1) hpos
    have h2 : m * k < 2 ^ (m * k) := Nat.lt_two_pow_self
    omega
  have hsum_le : n ^ k + k ≤ 2 ^ (m * k + 1) := by
    rw [hnk, Nat.pow_succ]
    omega
  have hpow_lt : 2 ^ (m * k + 1) < 2 ^ n := Nat.pow_lt_pow_right (by omega) hmk_lt
  exact lt_irrefl (2 ^ n) (lt_of_le_of_lt (hbound.trans hsum_le) hpow_lt)

/-- Bridge contrasting Meyer–Fischer's non-polynomial (`2^n` and non-recursive) tradeoffs against
the polynomial-bounded `APTIME = PSPACE` simulations in `PNP.CKSAPTimeEqPSPACETheorem`. -/
theorem bridge_cks_polyBounded_contrast :
    ¬ PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n : ℕ => 2 ^ n) ∧
    (∀ L : List Bool → Bool,
      (PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L → PNP.CKSAPTimeEqPSPACETheorem.APSPACE L) ∧
      (PNP.CKSAPTimeEqPSPACETheorem.APTIME L → PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) := by
  refine ⟨exp_not_polyBounded, fun L => ?_⟩
  exact ⟨PNP.CKSAPTimeEqPSPACETheorem.pspace_subset_npspace,
    PNP.CKSAPTimeEqPSPACETheorem.npspace_subset_apspace,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_compl⟩

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` — QBF Evaluation & Oracle Non-Uniformity Contrast -/

/-- Bridge co-stating the uniform non-recursive `CFG → DFA` tradeoff alongside the exact bottom-up
QBF evaluator identity `PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord`. -/
theorem bridge_selfReduciblePSPACE_co_statement :
    (∀ xs : List Bool,
      PNP.SelfReduciblePSPACE.qbfWordFast xs = PNP.SelfReduciblePSPACE.qbfWord xs) ∧
    (∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α),
      ∀ f : ℕ → ℕ, Computable f →
        ∃ G : ContextFreeGrammar α,
          G.language.IsRegular ∧
          ∀ (Q : Type) [Fintype Q] (D : DFA α Q),
            D.accepts = G.language → f (cfgSize G) < dfaSize D) :=
  ⟨PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord, mf71_nonrecursive_cfg_vs_dfa_tradeoff⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Master Meyer–Fischer (`1971`) Grand Atlas -/

/-- **Master Capstone (`succinctness_meyer_fischer_71_grand_atlas`):**
Unites the complete Meyer–Fischer (1971) succinctness hierarchy (exact `2^n` NFA→DFA, exact `2^n`
DFA reversal, `2^{O(n)}` regex→DFA, exponential `pow2CFG` vs `PNP.FiniteAutomata.wordDFA`,
non-recursive `CFG → DFA` on `REG`, non-recursive `Nat.Partrec.Code` halting time, and
Gödel–Meyer–Fischer `Peano` proof-length speedup) with `exp_not_polyBounded` and the constructive
circuit-separation core `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`. -/
theorem succinctness_meyer_fischer_71_grand_atlas :
    -- (1) Exact `2^n` NFA→DFA & reversal blowups escaping `PolyBounded`:
    ((∀ n : ℕ, (hn : 1 ≤ n) →
        nfaSize (shiftRegisterNFA n hn) = n ∧
        (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q),
          D.accepts = (shiftRegisterNFA n hn).accepts → 2 ^ n ≤ dfaSize D) ∧
        (∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q),
          D.accepts = (shiftRegisterNFA n hn).accepts ∧ dfaSize D = 2 ^ n)) ∧
     (∀ n : ℕ, (hn : 2 ≤ n) →
        dfaSize (leissRevDFA n hn) = n ∧
        (∀ (Q : Type) [Fintype Q] (D : DFA RevSym Q),
          D.accepts = langReverse (leissRevDFA n hn).accepts → 2 ^ n ≤ dfaSize D) ∧
        (∃ (Q : Type) (_ : Fintype Q) (D : DFA RevSym Q),
          D.accepts = langReverse (leissRevDFA n hn).accepts ∧ dfaSize D = 2 ^ n)) ∧
     ¬ PNP.CKSAPTimeEqPSPACETheorem.PolyBounded (fun n : ℕ => 2 ^ n)) ∧
    -- (2) Live `PNP.FiniteAutomata.wordDFA` bridge to exponential `pow2CFG`:
    (∀ k : ℕ,
      (PNP.FiniteAutomata.wordDFA (List.replicate (2 ^ k) true)).accepts = (pow2CFG k).language ∧
      cfgSize (pow2CFG k) = 4 * k + 3 ∧
      2 ^ k + 2 ≤ dfaSize (PNP.FiniteAutomata.wordDFA (List.replicate (2 ^ k) true))) ∧
    -- (3) Flagship Theorem 1 (non-recursive `CFG → DFA` tradeoff on `REG`) & halting-time tradeoff:
    ((∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α),
        ∀ f : ℕ → ℕ, Computable f →
          ∃ G : ContextFreeGrammar α,
            G.language.IsRegular ∧
            ∀ (Q : Type) [Fintype Q] (D : DFA α Q),
              D.accepts = G.language → f (cfgSize G) < dfaSize D) ∧
     (∀ f : ℕ → ℕ, Computable f →
        ∃ c : Nat.Partrec.Code,
          (c.eval 0).Dom ∧
          ∀ s : ℕ, (Nat.Partrec.Code.evaln s c 0).isSome = true → f (Encodable.encode c) < s)) ∧
    -- (4) Live `PNP.ComputablePeanoProof` Gödel–Meyer–Fischer proof-length speedup:
    (∀ (ψ : ℕ → ℕ), Computable ψ →
      (¬ ComputablePred (fun e : ℕ =>
        ∃ d : ℕ, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
          FFL.FirstOrder.Arithmetic.Peano d (ψ e))) →
      ∀ f : ℕ → ℕ, Computable f →
        ∃ e : ℕ,
          (∃ d : ℕ, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
            FFL.FirstOrder.Arithmetic.Peano d (ψ e)) ∧
          ∀ d : ℕ, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
            FFL.FirstOrder.Arithmetic.Peano d (ψ e) → f e < d) ∧
    -- (5) Live `PNP.GrandBarrierSynthesis` constructive separation anchor:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨fun n hn => mf71_nfa_dfa_exact_2_pow_n n hn,
    fun n hn => mf71_dfa_reversal_exact_2_pow_n n hn,
    exp_not_polyBounded⟩,
   bridge_finiteAutomata_pow2CFG,
   ⟨mf71_nonrecursive_cfg_vs_dfa_tradeoff, mf71_partrec_halting_time_nonrecursive⟩,
   mf71_peano_proof_length_nonrecursive,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end PNP.SuccinctnessMeyerFischer71Atlas
