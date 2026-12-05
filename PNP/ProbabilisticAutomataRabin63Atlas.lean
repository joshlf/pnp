/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Sum
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.Rabin63IsolatedCutPointCore
import PNP.Rabin63NonRegularAndStabilityTheorem
import PNP.Rabin63ProbAutomataCore
import PNP.SATTimeSpaceTradeoff
import PNP.SelfReduciblePSPACE

/-!
# Grand Atlas: Probabilistic Finite Automata (Rabin 1963)

This atlas unites the complete formalization of Michael O. Rabin, *"Probabilistic automata"*,
*Information and Control* **6**(3):230–245 (September 1963),
`doi:10.1016/s0019-9958(63)90290-0`, across three core modules and five live cross-module bridges
in `PNP`:

## Core Pillars (`Rabin63ProbAutomataCore`, `Rabin63IsolatedCutPointCore`,
`Rabin63NonRegularAndStabilityTheorem`)

1. **Probabilistic Finite Automata & Total-Variation Coupling (`PNP.Rabin63ProbAutomataCore`):**
   - Concrete `PFA n α` over `n` states (`Fin n`) with initial probability distribution in
     `Δ_{n-1}`, row-stochastic transition matrices, multi-symbol transition homomorphism
     `transWord`, state distributions `dist`, and acceptance probabilities `acceptProb ∈ [0, 1]`.
   - `L₁` non-expansiveness (`l1Dist_vecMatMul_le`, `l1Dist_distFrom_le`) and the exact
     total-variation suffix coupling inequality
     `|A.acceptProb (u ++ v) - A.acceptProb (w ++ v)| ≤ (1 / 2) * l1Dist (A.dist u) (A.dist w)`.
   - Exact `{0, 1}`-stochastic embedding `dfaToPFA` showing every regular language is accepted
     with `(1 / 2)`-isolated cut-point `λ = 1 / 2`, plus closure under complement
     (`complementPFA`), convex combination (`convexCombPFA`), and Kronecker product (`productPFA`).
2. **Simplex `L₁`-Packing & Reduction Theorem (`PNP.Rabin63IsolatedCutPointCore`):**
   - Self-contained discrete integer-simplex packing (`simplexGrid_card`, `choose_add_div_le`,
     `rabin63_simplex_l1_packing`): any `c`-separated subset of `Δ_{n-1}` has cardinality at most
     `(1 + 2 / c)^{n - 1}`.
   - Myhill–Nerode `4 * δ` separation (`rabin63_mn_inequiv_l1_sep`) and Rabin's Reduction Theorem
     (`rabin63_isolated_cutpoint_regular`): every `δ`-isolated `n`-state `PFA` language `T(A, λ)`
     is regular with explicit DFA state bounds `(1 + 1 / (2 * δ))^{n - 1} ≤ (1 + |F| / δ)^{n - 1}`.
3. **Non-Regularity, Uncountability, Stability & Witnesses
   (`PNP.Rabin63NonRegularAndStabilityTheorem`):**
   - **Flagship Theorem 1 (`rabin63_isolated_cutpoint_iff_bounded_dfa`):** Full quantitative
     characterization of `REG` via isolated cut-point `PFA`s.
   - **Flagship Theorem 2 (`rabin63_nonregular_cutpoint_separation`):** Concrete 2-state
     `binaryFracPFA` with exact reversed dyadic expansion, density in `[0, 1]`, uncountability
     versus countable `REG`, explicit 2-state lacunary non-regular witness, and explicit 4-state
     rational-weight, rational-cut-point (`λ = 1 / 2`) non-regular witness (`0^m 1^n`, `m > n`).
   - **Flagship Theorem 3 (`rabin63_stability_and_witnesses`):** Dobrushin `L₁` contraction,
     uniform-in-word-length Stability Theorem (`cutPointLang A' lam = cutPointLang A lam` for
     `γ`-actual automata under entrywise perturbation `< 2 * δ * γ`), non-scrambling sharpness
     counterexample (`idPFA` vs. `perturbedIdPFA`), and kernel-checked concrete witnesses.

## Five Live Cross-Module Bridges

1. **`PNP.FiniteAutomata`:** Directly lifts `PNP.FiniteAutomata.compile words` and
   `PNP.FiniteDiagonal.language` into `{0, 1}`-stochastic `(1 / 2)`-isolated `PFA`s at `λ = 1 / 2`.
2. **`PNP.CKSAPTimeEqPSPACETheorem`:** Compiles every `δ`-isolated `PFA n Bool` (via Rabin's
   Reduction Theorem and `TapeATM`) into `DTIME (n + 1)`, `DSPACE 1` (`O(1)` work space),
   `ALOGSPACE`, `PSPACE`, and `APTIME`, contrasted with CKS `APTIME = PSPACE`, `TQBF`, and the
   non-isolated non-regular `PFA` separations.
3. **`PNP.SelfReduciblePSPACE`:** Contrasts bounded-error isolated `PFA`s (`DSPACE(1) ⊆ PSPACE`
   with explicit finite DFA reduction) against self-reducible `TQBF`
   (`passesQBFLocalTests_iff_correct`, `inP_qbfWord_iff_qbfExists`,
   `universal_one_sided_spoofing_barrier`).
4. **`PNP.SATTimeSpaceTradeoff`:** Connects Rabin's explicit simplex-packing state-vs.-isolation
   tradeoff `(1 + 1 / (2 * δ))^{n - 1} ≤ (1 + |F| / δ)^{n - 1}` (bounded `DSPACE(1)` for fixed
   `δ > 0` vs. non-regular collapse as `δ → 0`) with waypoint splitting and the Fortnow–Lipton
   indirect-diagonalization ceiling (`steps_split_waypoints`, `indirect_diag_ceiling_barrier`,
   `indirect_diag_barrier_model`).
5. **`PNP.GrandBarrierSynthesis`:** Unites isolated-gap finite-state derandomization and
   unconditional non-regularity separations with the formal complexity-barrier panorama.

## Prior Art & Honest Scope Notes

This formalization should be read alongside existing Lean 4 finite-automata infrastructure:
- `Mathlib.Computability.DFA`, `Mathlib.Computability.NFA`, and `Mathlib.Computability.MyhillNerode`
  already formalize one-way deterministic and nondeterministic finite automata and Myhill–Nerode
  equivalence.
- `PNP.FiniteAutomata` already provides a concrete executable finite-word-list-to-DFA compiler
  and regularity of `FiniteDiagonal.language`.

**Scope notes:**
- `binaryFracPFA` uncountability uses classical real numbers `ℝ` (`Cardinal.Real.Ioo_countable_iff`),
  while Rabin's isolated-cut-point reduction bound `(1 + 1 / (2 * δ))^{n - 1}`, the explicit
  rational-cut-point (`λ = 1 / 2`) non-regular witness `rationalNonRegPFA`, the Dobrushin
  stability bound, and all concrete evaluations are fully explicit and checked directly inside
  the Lean kernel.
- Downstream extensions of Rabin (1963) — such as Paz's (1971) probabilistic-automata monograph,
  Freivalds's (1981) bounded-error two-way probabilistic finite automata recognizing non-regular
  languages, and Condon–Lipton's (1989) interactive-proof / probabilistic space-bounded automata —
  lie outside the one-way `PFA` scope formalized here.
-/

namespace PNP.ProbabilisticAutomataRabin63Atlas

open PNP.CKSAlternatingTMCore
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.FiniteAutomata
open PNP.GrandBarrierSynthesis
open PNP.Rabin63IsolatedCutPointCore
open PNP.Rabin63NonRegularAndStabilityTheorem
open PNP.Rabin63ProbAutomataCore
open PNP.SATTimeSpaceTradeoff
open PNP.SelfReduciblePSPACE

/-! ## Bridge 1: `PNP.FiniteAutomata` (`compile` & `FiniteDiagonal` as `1/2`-Isolated `PFA`s) -/

/-- Lifts `PNP.FiniteAutomata.compile words` to a `{0, 1}`-stochastic `PFA` over
`Fin (Fintype.card (ListState words))`. -/
noncomputable def compiledListToPFA {α : Type} [DecidableEq α] (words : List (List α)) :
    PFA (Fintype.card (ListState words)) α :=
  dfaToPFA (reindexDFA (compile words))

/-- **Live Bridge 1 (`bridge_finiteAutomata_pfa`):**
Every finite word list compiled by `PNP.FiniteAutomata.compile` lifts to a `{0, 1}`-stochastic
`(1 / 2)`-isolated `PFA` at cut-point `λ = 1 / 2` accepting `w` with probability `1` iff
`w ∈ words` (and `0` otherwise); moreover `PNP.FiniteDiagonal.language` lifts to a `(1 / 2)`-
isolated `PFA` for every run and parameter `p`, and every `δ`-isolated `PFA` language is regular. -/
theorem bridge_finiteAutomata_pfa {α : Type} [DecidableEq α] (words : List (List α)) :
    IsIsolatedCutPoint (compiledListToPFA words) (1 / 2) (1 / 2) ∧
    (∀ w : List α,
      (compiledListToPFA words).acceptProb w = if w ∈ words then 1 else 0) ∧
    (cutPointLang (compiledListToPFA words) (1 / 2) = { w : List α | w ∈ words }) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : ℕ),
      ∃ (n : ℕ) (A : PFA n Bool),
        IsIsolatedCutPoint A (1 / 2) (1 / 2) ∧
        cutPointLang A (1 / 2) =
          { x : List Bool | PNP.FiniteDiagonal.language run p x = true }) := by
  have hacc_eq : (reindexDFA (compile words)).accepts = { w : List α | w ∈ words } := by
    rw [reindexDFA_accepts]
    ext w
    exact compile_accepts words w
  refine ⟨dfaToPFA_isolated_half (reindexDFA (compile words)), ?_, ?_, ?_⟩
  · intro w
    classical
    unfold compiledListToPFA
    rw [dfaToPFA_acceptProb]
    have hmem : w ∈ (reindexDFA (compile words)).accepts ↔ w ∈ words := by
      rw [hacc_eq]; rfl
    by_cases hw : w ∈ words
    · simp [hmem, hw]
    · simp [hmem, hw]
  · unfold compiledListToPFA
    rw [dfaToPFA_cutPointLang (reindexDFA (compile words)) (by norm_num) (by norm_num), hacc_eq]
  · intro run p
    have hreg : Language.IsRegular
        ({ x : List Bool | PNP.FiniteDiagonal.language run p x = true } : Language Bool) :=
      PNP.FiniteAutomata.diagonal_language_regular run p
    exact regular_has_isolated_pfa hreg

/-! ## Bridge 2: `PNP.CKSAPTimeEqPSPACETheorem` (Isolated `PFA` in `DSPACE(1)` vs. `APTIME = PSPACE`) -/

/-- Compiles any binary `Mathlib.Computability.DFA Bool Q` (with decidable acceptance) into a
deterministic `TapeATM (Q ⊕ Bool) Unit` that scans its read-only input in `|x| + 1` steps using
strictly `1` cell of work space. -/
noncomputable def mathlibDFAToTapeATM {Q : Type} (D : DFA Bool Q) :
    TapeATM (Q ⊕ Bool) Unit where
  mode
    | .inl _ => .exist
    | .inr true => .acc
    | .inr false => .rej
  start := .inl D.start
  blank := ()
  delta
    | .inl q, some b, () => [(.inl (D.step q b), (), .right, .stay)]
    | .inl q, none, () =>
        by classical exact [(.inr (decide (q ∈ D.accept)), (), .stay, .stay)]
    | .inr _, _, _ => []

/-- `mathlibDFAToTapeATM D` is deterministic. -/
theorem mathlibDFAToTapeATM_isDet {Q : Type} (D : DFA Bool Q) :
    (mathlibDFAToTapeATM D).IsDet := by
  refine ⟨fun q => ?_, fun q a b => ?_⟩
  · cases q with
    | inl _ => simp [mathlibDFAToTapeATM]
    | inr b => cases b <;> simp [mathlibDFAToTapeATM]
  · cases q with
    | inl _ => cases a <;> simp [mathlibDFAToTapeATM]
    | inr _ => simp [mathlibDFAToTapeATM]

private theorem mathlibDFAToTapeATM_space_reach {Q : Type} (D : DFA Bool Q) (x : List Bool) :
    ∀ {n : ℕ} {c d : TCfg (Q ⊕ Bool) Unit},
      c.whead = 0 → c.tape.length ≤ 1 →
      ((mathlibDFAToTapeATM D).toATM x).Reach n c d →
      d.whead = 0 ∧ d.tape.length ≤ 1 := by
  intro n c d hw ht hreach
  induction hreach with
  | refl _ => exact ⟨hw, ht⟩
  | @step c e _ _ _ hd _ ih =>
      simp only [TapeATM.toATM, List.mem_map] at hd
      obtain ⟨tr, htr, rfl⟩ := hd
      have htr' : tr.2.2.2 = .stay := by
        cases hq : c.state with
        | inl q =>
            cases ha : x[c.ihead]? <;> simp [mathlibDFAToTapeATM, hq, ha] at htr
            · rcases htr with rfl; rfl
            · rcases htr with rfl; rfl
        | inr b => simp [mathlibDFAToTapeATM, hq] at htr
      have hw' : ((mathlibDFAToTapeATM D).applyTr x.length c tr).whead = 0 := by
        simp [TapeATM.applyTr, htr', CKSAlternatingTMCore.Dir.move, hw]
      have ht' : ((mathlibDFAToTapeATM D).applyTr x.length c tr).tape.length ≤ 1 := by
        simp only [TapeATM.applyTr, writeAt_length, hw]
        omega
      exact ih hw' ht'

/-- `mathlibDFAToTapeATM D` uses strictly `1` cell of work space (`O(1)` space) on every input. -/
theorem mathlibDFAToTapeATM_spaceBound {Q : Type} (D : DFA Bool Q) (x : List Bool) :
    ((mathlibDFAToTapeATM D).toATM x).SpaceBound TCfg.size 1 (mathlibDFAToTapeATM D).init := by
  intro n d hreach
  have h0 : (mathlibDFAToTapeATM D).init.whead = 0 := rfl
  have h1 : (mathlibDFAToTapeATM D).init.tape.length ≤ 1 := by simp [TapeATM.init]
  obtain ⟨hw, ht⟩ := mathlibDFAToTapeATM_space_reach D x h0 h1 hreach
  simp only [TCfg.size, hw]
  omega

private theorem mathlibDFAToTapeATM_eval_suffix {Q : Type} (D : DFA Bool Q) :
    ∀ (v u : List Bool) (q : Q) (tape : List Unit),
      let c : TCfg (Q ⊕ Bool) Unit := ⟨.inl q, u.length, 0, tape⟩
      ((mathlibDFAToTapeATM D).toATM (u ++ v)).HaltsIn (v.length + 1) c ∧
      ((mathlibDFAToTapeATM D).toATM (u ++ v)).eval (v.length + 1) c =
        by classical exact decide (D.evalFrom q v ∈ D.accept)
  | [], u, q, tape => by
      classical
      dsimp only
      have hnext : ((mathlibDFAToTapeATM D).toATM (u ++ [])).next ⟨.inl q, u.length, 0, tape⟩ =
          [⟨.inr (decide (q ∈ D.accept)), min (u ++ []).length u.length, 0,
            writeAt () tape 0 ()⟩] := by
        simp [TapeATM.toATM, mathlibDFAToTapeATM, TapeATM.applyTr,
          CKSAlternatingTMCore.Dir.move]
      have hmode : ((mathlibDFAToTapeATM D).toATM (u ++ [])).mode
          ⟨.inl q, u.length, 0, tape⟩ = .exist := rfl
      constructor
      · refine Or.inr (Or.inr fun d hd => ?_)
        rw [hnext, List.mem_singleton] at hd
        subst hd
        by_cases hq : q ∈ D.accept
        · exact Or.inl (by simp [TapeATM.toATM, mathlibDFAToTapeATM, hq])
        · exact Or.inr (by simp [TapeATM.toATM, mathlibDFAToTapeATM, hq])
      · simp only [ATM.eval, hmode, hnext, List.any_cons, List.any_nil, Bool.or_false,
          List.length_nil, DFA.evalFrom_nil]
        by_cases hq : q ∈ D.accept <;> simp [TapeATM.toATM, mathlibDFAToTapeATM, hq]
  | b :: v, u, q, tape => by
      classical
      dsimp only
      have hnext : ((mathlibDFAToTapeATM D).toATM (u ++ b :: v)).next ⟨.inl q, u.length, 0, tape⟩ =
          [⟨.inl (D.step q b), u.length + 1, 0, writeAt () tape 0 ()⟩] := by
        simp [TapeATM.toATM, mathlibDFAToTapeATM, TapeATM.applyTr,
          CKSAlternatingTMCore.Dir.move]
      have hmode : ((mathlibDFAToTapeATM D).toATM (u ++ b :: v)).mode
          ⟨.inl q, u.length, 0, tape⟩ = .exist := rfl
      have hrew : u ++ b :: v = (u ++ [b]) ++ v := by simp [List.append_assoc]
      have hlen : (u ++ [b]).length = u.length + 1 := by simp
      have ih := mathlibDFAToTapeATM_eval_suffix D v (u ++ [b]) (D.step q b)
        (writeAt () tape 0 ())
      dsimp only at ih
      rw [← hrew, hlen] at ih
      constructor
      · refine Or.inr (Or.inr fun d hd => ?_)
        rw [hnext, List.mem_singleton] at hd
        subst hd
        exact ih.1
      · change ((mathlibDFAToTapeATM D).toATM (u ++ b :: v)).eval ((v.length + 1) + 1)
            ⟨.inl q, u.length, 0, tape⟩ = _
        simp only [ATM.eval, hmode, hnext, List.any_cons, List.any_nil, Bool.or_false,
          DFA.evalFrom_cons]
        exact ih.2

/-- `mathlibDFAToTapeATM D` decides `fun x => decide (x ∈ D.accepts)` in linear time `|x| + 1`. -/
theorem mathlibDFAToTapeATM_decidesInTime {Q : Type} (D : DFA Bool Q) :
    (mathlibDFAToTapeATM D).DecidesInTime (fun n => n + 1)
      (fun x => by classical exact decide (x ∈ D.accepts)) := by
  classical
  intro x
  simpa [TapeATM.init, DFA.mem_accepts, DFA.eval, mathlibDFAToTapeATM] using
    mathlibDFAToTapeATM_eval_suffix D x [] D.start []

/-- `mathlibDFAToTapeATM D` decides `fun x => decide (x ∈ D.accepts)` in constant work space `1`. -/
theorem mathlibDFAToTapeATM_decidesInSpace {Q : Type} (D : DFA Bool Q) :
    (mathlibDFAToTapeATM D).DecidesInSpace (fun _ => 1)
      (fun x => by classical exact decide (x ∈ D.accepts)) := by
  classical
  intro x
  have hT := mathlibDFAToTapeATM_decidesInTime D x
  exact ⟨⟨x.length + 1, hT.1⟩, mathlibDFAToTapeATM_spaceBound D x,
    (mathlibDFAToTapeATM_decidesInTime D).accepts_iff x⟩

/-- **Live Bridge 2 (`bridge_cks_isolated_pfa_vs_nonregular`):**
Every `δ`-isolated `PFA n Bool` collapses via Rabin's Reduction Theorem into `DTIME (n + 1)`,
`DSPACE 1` (`O(1)` work space), `ALOGSPACE`, `PSPACE`, and `APTIME` — contrasted directly
against CKS `APTIME = PSPACE`, `TQBF ∈ ATIME(n)`, and the non-regular non-isolated cut-point
languages of `binaryFracPFA` and `rationalNonRegPFA`. -/
theorem bridge_cks_isolated_pfa_vs_nonregular {n : ℕ} (A : PFA n Bool) {lam δ : ℝ}
    (hiso : IsIsolatedCutPoint A lam δ) :
    let L : List Bool → Bool := fun x => by classical exact decide (x ∈ cutPointLang A lam)
    DTIME (fun m => m + 1) L ∧
    DSPACE (fun _ => 1) L ∧
    ALOGSPACE L ∧
    PSPACE L ∧
    APTIME L ∧
    type_of% @aptime_pspace_simulations ∧
    type_of% @qbfATM_eval ∧
    ¬ (cutPointLang binaryFracPFA lacunaryCutPoint).IsRegular ∧
    ¬ (cutPointLang rationalNonRegPFA (1 / 2)).IsRegular := by
  classical
  intro L
  obtain ⟨Q, hfin, D, hacc, _⟩ := rabin63_isolated_cutpoint_regular A hiso
  let _ : Fintype Q := hfin
  have hLeq : L = fun x => decide (x ∈ D.accepts) := by
    funext x
    simp only [L, hacc]
  rw [hLeq]
  have hDTIME : DTIME (fun m => m + 1) (fun x => decide (x ∈ D.accepts)) :=
    ⟨Q ⊕ Bool, Unit, inferInstance, inferInstance,
      mathlibDFAToTapeATM D, mathlibDFAToTapeATM_isDet D, mathlibDFAToTapeATM_decidesInTime D⟩
  have hDSPACE : DSPACE (fun _ => 1) (fun x => decide (x ∈ D.accepts)) :=
    ⟨Q ⊕ Bool, Unit, inferInstance, inferInstance,
      mathlibDFAToTapeATM D, mathlibDFAToTapeATM_isDet D, mathlibDFAToTapeATM_decidesInSpace D⟩
  have hALOG : ALOGSPACE (fun x => decide (x ∈ D.accepts)) := by
    refine ⟨1, Q ⊕ Bool, Unit, inferInstance, inferInstance, mathlibDFAToTapeATM D, fun x => ?_⟩
    obtain ⟨hH, hS, hA⟩ := mathlibDFAToTapeATM_decidesInSpace D x
    refine ⟨hH, spaceBound_mono (by dsimp only; omega) hS, hA⟩
  have hPSPACE : PSPACE (fun x => decide (x ∈ D.accepts)) :=
    ⟨fun _ => 1, ⟨1, fun _ => by dsimp only; omega⟩, hDSPACE⟩
  have hAPTIME : APTIME (fun x => decide (x ∈ D.accepts)) :=
    ⟨fun m => m + 1, ⟨1, fun m => by simp⟩, dtime_subset_atime hDTIME⟩
  exact ⟨hDTIME, hDSPACE, hALOG, hPSPACE, hAPTIME, @aptime_pspace_simulations, @qbfATM_eval,
    binaryFracPFA_lacunary_nonregular.2.2, rationalNonRegPFA_nonregular.2⟩

/-! ## Bridge 3: `PNP.SelfReduciblePSPACE` (Isolated `PFA` in `DSPACE(1) ⊆ PSPACE` vs. `TQBF`) -/

/-- **Live Bridge 3 (`bridge_selfReduciblePSPACE_pfa`):**
Contrasts bounded-error `δ`-isolated probabilistic finite automata (which collapse unconditionally
to `DSPACE(1) ⊆ PSPACE` with explicit finite DFA state bound `(1 + 1 / (2 * δ))^{n - 1}`)
against self-reducible `PSPACE` (`PNP.SelfReduciblePSPACE.qbfWord`), where Bellman local tests
characterize exact evaluation and universal quantifier prefixes trigger the one-sided
coalition-spoofing barrier. -/
theorem bridge_selfReduciblePSPACE_pfa :
    (∀ {n : ℕ} (A : PFA n Bool) {lam δ : ℝ},
      IsIsolatedCutPoint A lam δ →
      PSPACE (fun x => by classical exact decide (x ∈ cutPointLang A lam)) ∧
      (cutPointLang A lam).IsRegular) ∧
    type_of% @passesQBFLocalTests_iff_correct ∧
    type_of% @inP_qbfWord_iff_qbfExists ∧
    type_of% @universal_one_sided_spoofing_barrier := by
  refine ⟨fun {_} A {_ _} hiso => ?_, @passesQBFLocalTests_iff_correct,
    @inP_qbfWord_iff_qbfExists, @universal_one_sided_spoofing_barrier⟩
  have hcks := bridge_cks_isolated_pfa_vs_nonregular A hiso
  exact ⟨hcks.2.2.2.1, rabin63_isolated_cutpoint_isRegular A hiso⟩

/-! ## Bridge 4: `PNP.SATTimeSpaceTradeoff` (State-vs.-Isolation-Gap Tradeoff & Ceilings) -/

/-- **Live Bridge 4 (`bridge_satTimeSpaceTradeoff_pfa`):**
Connects Rabin's explicit simplex-packing state-vs.-isolation-gap tradeoff
`|Q| ≤ (1 + 1 / (2 * δ))^{n - 1} ≤ (1 + |F| / δ)^{n - 1}` (constant work space `DSPACE(1)` and
linear time `DTIME(m + 1)` whenever `δ > 0`, contrasted with non-regularity as `δ → 0` witnessed
by `binaryFracPFA` and `rationalNonRegPFA`) with space-bounded waypoint splitting and the
Fortnow–Lipton indirect-diagonalization ceiling in `PNP.SATTimeSpaceTradeoff`. -/
theorem bridge_satTimeSpaceTradeoff_pfa :
    (∀ {n : ℕ} (A : PFA n Bool) {lam δ : ℝ},
      IsIsolatedCutPoint A lam δ →
      (∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q),
        D.accepts = cutPointLang A lam ∧
        (Fintype.card Q : ℝ) ≤ (1 + 1 / (2 * δ)) ^ (n - 1) ∧
        (Fintype.card Q : ℝ) ≤ (1 + (A.accept.card : ℝ) / δ) ^ (n - 1)) ∧
      DSPACE (fun _ => 1) (fun x => by classical exact decide (x ∈ cutPointLang A lam)) ∧
      DTIME (fun m => m + 1) (fun x => by classical exact decide (x ∈ cutPointLang A lam))) ∧
    ¬ ((fun lam : ℝ => cutPointLang binaryFracPFA lam) '' Set.Ioo (0 : ℝ) 1).Countable ∧
    type_of% @steps_split_waypoints ∧
    type_of% @indirect_diag_ceiling_barrier ∧
    type_of% @indirect_diag_barrier_model := by
  refine ⟨fun {_} A {_ _} hiso => ?_, binaryFracPFA_cutPointLang_uncountable,
    @steps_split_waypoints, @indirect_diag_ceiling_barrier, @indirect_diag_barrier_model⟩
  obtain ⟨Q, hfin, D, hacc, hb1, _, hb3⟩ := rabin63_isolated_cutpoint_regular A hiso
  have hcks := bridge_cks_isolated_pfa_vs_nonregular A hiso
  exact ⟨⟨Q, hfin, D, hacc, hb1, hb3⟩, hcks.2.1, hcks.1⟩

/-! ## Bridge 5 & Master Atlas Capstone (`PNP.GrandBarrierSynthesis`) -/

/-- Master theorem bundle uniting all three Rabin (1963) probabilistic-automata core modules with
all five live cross-module bridges across `PNP`. -/
structure ProbabilisticAutomataRabin63AtlasPackage : Prop where
  -- Pillar 1: Stochastic-matrix semantics, total-variation coupling, DFA embedding, and closure.
  stochastic_closure : type_of% @stochastic_mul
  dist_in_simplex : type_of% @PFA.dist_stoch
  acceptProb_unit_interval : type_of% @PFA.acceptProb_bounds
  l1_contraction : type_of% @l1Dist_vecMatMul_le
  tv_suffix_coupling : type_of% @abs_acceptProb_append_sub_le
  dfa_embedding_isolated : type_of% @dfaToPFA_isolated_half
  closure_complement : type_of% @complementPFA_acceptProb
  closure_convex : type_of% @convexCombPFA_acceptProb
  closure_product : type_of% @productPFA_acceptProb
  -- Pillar 2: Simplex L₁-packing and Rabin's Reduction Theorem (Theorem 3).
  simplex_l1_packing : type_of% @rabin63_simplex_l1_packing
  mn_l1_separation : type_of% @rabin63_mn_inequiv_l1_sep
  reduction_theorem : type_of% @rabin63_isolated_cutpoint_regular
  -- Pillar 3: Three flagship theorems and kernel-verified concrete witnesses.
  flagship_isolated_iff_reg : type_of% @rabin63_isolated_cutpoint_iff_bounded_dfa
  flagship_nonregular_sep : type_of% @rabin63_nonregular_cutpoint_separation
  flagship_stability_witnesses : type_of% @rabin63_stability_and_witnesses
  stability_dobrushin_general : type_of% @rabin63_stability_theorem
  -- Pillar 4: Five live cross-module bridges in `PNP`.
  bridge_finite_automata : type_of% @bridge_finiteAutomata_pfa
  bridge_cks_pspace : type_of% @bridge_cks_isolated_pfa_vs_nonregular
  bridge_self_reducible_qbf : type_of% @bridge_selfReduciblePSPACE_pfa
  bridge_time_space_tradeoff : type_of% @bridge_satTimeSpaceTradeoff_pfa
  bridge_grand_barriers_constructive :
    type_of% @unconditional_constructive_separations_choice_free
  bridge_grand_barriers_seven_way : type_of% @seven_way_not_inP_satWord_equivalence
  bridge_grand_barriers_four_way : type_of% @four_barrier_and_escape_route_synthesis

/-- **Grand Atlas Capstone (`probabilistic_automata_rabin63_atlas`):**
Every field of `ProbabilisticAutomataRabin63AtlasPackage` holds unconditionally. -/
theorem probabilistic_automata_rabin63_atlas : ProbabilisticAutomataRabin63AtlasPackage where
  stochastic_closure := @stochastic_mul
  dist_in_simplex := @PFA.dist_stoch
  acceptProb_unit_interval := @PFA.acceptProb_bounds
  l1_contraction := @l1Dist_vecMatMul_le
  tv_suffix_coupling := @abs_acceptProb_append_sub_le
  dfa_embedding_isolated := @dfaToPFA_isolated_half
  closure_complement := @complementPFA_acceptProb
  closure_convex := @convexCombPFA_acceptProb
  closure_product := @productPFA_acceptProb
  simplex_l1_packing := @rabin63_simplex_l1_packing
  mn_l1_separation := @rabin63_mn_inequiv_l1_sep
  reduction_theorem := @rabin63_isolated_cutpoint_regular
  flagship_isolated_iff_reg := @rabin63_isolated_cutpoint_iff_bounded_dfa
  flagship_nonregular_sep := @rabin63_nonregular_cutpoint_separation
  flagship_stability_witnesses := @rabin63_stability_and_witnesses
  stability_dobrushin_general := @rabin63_stability_theorem
  bridge_finite_automata := @bridge_finiteAutomata_pfa
  bridge_cks_pspace := @bridge_cks_isolated_pfa_vs_nonregular
  bridge_self_reducible_qbf := @bridge_selfReduciblePSPACE_pfa
  bridge_time_space_tradeoff := @bridge_satTimeSpaceTradeoff_pfa
  bridge_grand_barriers_constructive := @unconditional_constructive_separations_choice_free
  bridge_grand_barriers_seven_way := @seven_way_not_inP_satWord_equivalence
  bridge_grand_barriers_four_way := @four_barrier_and_escape_route_synthesis

/-- Concrete instantiation of the `PNP.FiniteAutomata` and `PNP.CKSAPTimeEqPSPACETheorem` bridges
on the concrete 2-state `(1 / 6)`-isolated `(1 / 4)`-actual witness `isolatedWitnessPFA`:
certified to lie in `DSPACE(1)` and `DTIME(m + 1)`. -/
theorem rabin63_isolatedWitness_in_const_space :
    DSPACE (fun _ => 1)
      (fun x => by classical exact decide (x ∈ cutPointLang isolatedWitnessPFA (1 / 2))) ∧
    DTIME (fun m => m + 1)
      (fun x => by classical exact decide (x ∈ cutPointLang isolatedWitnessPFA (1 / 2))) := by
  have hcks := bridge_cks_isolated_pfa_vs_nonregular isolatedWitnessPFA isolatedWitnessPFA_verified.1
  exact ⟨hcks.2.1, hcks.1⟩

end PNP.ProbabilisticAutomataRabin63Atlas
