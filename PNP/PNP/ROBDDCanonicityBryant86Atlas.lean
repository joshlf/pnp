/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Defs
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OBDDCore
import PNP.Bryant86OrderingSeparationTheorem
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.SATTimeSpaceTradeoff
import PNP.SelfReduciblePSPACE

/-!
# Grand Atlas: Bryant (`1986`) ROBDD Canonicity, Memoized `APPLY`/`#SAT`, and Ordering Lower Bounds

This atlas unifies the formalization of Randal E. Bryant, *"Graph-Based Algorithms for Boolean
Function Manipulation"* (*IEEE Transactions on Computers* C-35(8):677–691, August 1986,
`doi:10.1109/tc.1986.1676819`) together with Bryant's order-independent exponential lower bound
theory (1991) across three core modules and five live cross-module bridges in `PNP`.

## Core Pillars (`Bryant86OBDDCore`, `Bryant86CanonicityAndApplyCore`, `Bryant86OrderingSeparationTheorem`)

1. **Concrete OBDDs, Strict `π`-Ordering & Bottom-Up Reduction (`PNP.Bryant86OBDDCore`):**
   - Finite DAG representation `OBDD n` (`BDDNode.sink b`, `BDDNode.branch var lo hi`), explicit
     variable-ordering wrapper `OBDDWithOrder n`, strict `π`-ordering invariant `WellOrdered π G`,
     and exact fuel-bounded semantics `evalOBDD G x`.
   - Bryant's Elimination Rule (`NoRedundant`), Merging / Isomorphism Rule (`NoDuplicate`),
     reachability (`AllReachable`), full reducedness (`IsReduced π G`), executable decidable
     checker `isReducedBool`, reachability compaction `pruneUnreachable`, hash-consing constructor
     `mkNode`, and bottom-up `reduceOBDD` proving `reduceOBDD_eval`, `reduceOBDD_isReduced`, and
     `reduceOBDD_size_le`.
2. **Canonicity, Exact Level-Width & Memoized Symbolic Algorithms (`PNP.Bryant86CanonicityAndApplyCore`):**
   - **Flagship Theorem 1 (`bryant86_robdd_canonicity`):** Two reduced OBDDs under the same ordering
     `π` compute the same Boolean function iff there exists a unique rooted labeled DAG isomorphism
     `φ : Fin G₁.size ≃ Fin G₂.size` (`IsGraphIso G₁ G₂ φ`), yielding `O(1)` shared-table
     equivalence (`robdd_shared_equiv_iff_root_eq`), tautology (`robdd_tautology_iff`),
     unsatisfiability (`robdd_unsat_iff`), and satisfiability (`robdd_sat_iff`).
   - **Exact Level-Width & Cofactor Lower Bounds:** `bryant86_level_width_eq_subfunctions` shows
     that the number of ROBDD vertices testing `π k` equals the exact number of distinct prefix
     cofactors at cut `k` depending essentially on `π k`, yielding
     `robdd_size_eq_sinks_add_sum_essential`, `obdd_size_ge_fooling_set`, and
     `robdd_size_ge_distinct_cofactors`.
   - **Flagship Theorem 2 (`bryant86_apply_poly_size`, `bddRestrict_linear_size`,
     `bryant86_satCount_eq_card`):** Constructive memoized `bddApply` (`≤ |G₁|·|G₂|` nodes &
     cache misses, `≤ 2·|G₁|·|G₂| + 1` calls), `bddRestrict` (`O(|G|)` nodes & calls), and exact
     `#SAT` model counter `bddSatCount` (`O(|G|)` calls).
3. **Exponential Ordering Sensitivity, Order-Independent Lower Bounds & Witnesses
   (`PNP.Bryant86OrderingSeparationTheorem`):**
   - **Flagship Theorem 3 (`bryant86_ordering_separation`):** `innerProd n` has a linear-size
     (`≤ 2 * n + 2`) reduced ROBDD under `interleavedOrder n` (`bryant86_good_order_linear`) yet
     requires `≥ 2 ^ n` vertices under `separatedOrder n` (`bryant86_bad_order_exponential`).
   - **Flagship Theorem 4 (`bryant91_hwb_choose_lb`, `bryant91_hwb_div_lb`, `bryant91_hwb_exp_lb`,
     `bryant86_order_independent_exp_lb`):** Under every ordering `π : Equiv.Perm (Fin n)`, every
     OBDD for Bryant's verbatim Hidden Weighted Bit `hwb n` satisfies
     `Nat.choose (n / 5) (n / 10) ≤ G.size` and `2 ^ (n / 6) ≤ G.size`, and every OBDD for
     `shiftedHWB n` satisfies `2 ^ (n / 5) ≤ G.size`.
   - Kernel-verified `decide` witnesses for `n = 2, 3, 4` (`witness_reduce_and_satcount_n2`,
     `witness_apply_and_restrict_n2`, `witness_ordering_sep_n2`, `witness_ordering_sep_n3`,
     `witness_ordering_sep_n4`).

## Five Live Cross-Module Bridges

1. **`PNP.FiniteAutomata` (Myhill–Nerode DFA State Complexity ↔ ROBDD Cofactor Lower Bounds):**
   Defines the fixed-length binary language `fixedLenLang π f` of an `n`-variable Boolean function
   read in order `π` and proves the direct Myhill–Nerode state-complexity lower bound
   `(allCofactors π f k).card ≤ Fintype.card Q` for every `DFA Bool Q` recognizing `fixedLenLang π f`
   (`dfa_state_count_ge_distinct_cofactors`), immediately lifting both Bryant's `2 ^ n`
   `innerProd` lower bound and the order-independent `2 ^ (n / 5)` `shiftedHWB` lower bound to
   fixed-length finite automata alongside `PNP.FiniteAutomata.compile` and `diagonalDFA`.
2. **`PNP.CKSAPTimeEqPSPACETheorem` (Symbolic OBDD Existential Quantification vs. `APTIME = PSPACE`):**
   Constructs `bddExists π G v := bddOr π (bddRestrict G v false) (bddRestrict G v true)` with
   exact semantics and quadratic size bound `≤ G.size ^ 2` (`bddExists_spec`), contrasting
   polynomial single-variable quantifier elimination on ROBDDs against general multi-block
   quantifier alternation `sigmaATM` (`sigma_in_dspace`, `aptime_pspace_simulations`).
3. **`PNP.SelfReduciblePSPACE` (`O(1)` ROBDD Equivalence / `O(|G|)` `#SAT` vs. `TQBF^A`):**
   Contrasts Bryant's constant-time canonical equivalence and linear-time `#SAT` on reduced OBDDs
   against the uniform-oracle impossibility for `TQBF^A` across `QBFCollapsingOracle`
   (`no_uniform_qbf_collapsing_solver_unbounded_fuel`).
4. **`PNP.SATTimeSpaceTradeoff` (Read-Once Branching Program Lower Bounds vs. Indirect-Diag Ceiling):**
   Contrasts the unconditional `2 ^ (n / 5)` / `2 ^ (n / 6)` read-once ordered branching program
   lower bounds against the finite-exponent ceiling barrier for time-space indirect diagonalization
   (`indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`).
5. **`PNP.GrandBarrierSynthesis` (Read-Once ROBDD Lower Bounds vs. General Circuit Complexity):**
   Unites the read-once ordered branching program separations (where single-pass variable access
   gives unconditional exponential lower bounds for explicit functions) with general Boolean
   circuit lower bounds and the Razborov–Rudich natural proofs barrier
   (`unconditional_constructive_separations_choice_free`, `seven_way_not_inP_satWord_equivalence`,
   `four_barrier_and_escape_route_synthesis`).

## Prior Art & Honest Scope Notes

This formalization builds on and credits an extensive classical and mechanized literature:
- **Classical theory:** Randal E. Bryant (1986, `doi:10.1109/tc.1986.1676819`) introduced ROBDDs,
  proved canonicity, and gave the memoized `APPLY`, `RESTRICT`, `COMPOSE`, and `#SAT` algorithms;
  Bryant (1991, *IEEE Trans. Computers* 40(2):205–213) introduced the Hidden Weighted Bit function
  `HWB_n` and proved exponential order-independent lower bounds for `HWB_n` and integer
  multiplication; Ingo Wegener (*Branching Programs and Binary Decision Diagrams*, SIAM 2000)
  systematized OBDD, FBDD, and read-once branching program complexity theory.
- **Mechanized prior art:** Within this repository, `PNP.OBDDProofSystemCore` already formalizes
  OBDD propositional proof systems (`OBDD(∧)`, `OBDD(∧, ∃)`, `OBDD(∧, ∃, reorder)`), adjacent-rank
  reordering, and Tseitin/parity refutations. Externally, the Isabelle/HOL Archive of Formal Proofs
  contains `ROBDD` (J. Michaelis, M. Haslbeck, P. Lammich, L. Hupel, 2016) verifying an imperative
  ROBDD implementation, and Coq/Lean libraries (including Verma–Goubault-Larrecq–Prasad–Arun-Kumar
  2000 and symbolic BDD packages) also formalize BDD operations and canonicity.

**Scope boundary:** This formalization treats concrete list-backed DAG OBDDs with pure functional
memoization tables; hash-table `O(1)` average-case lookup performance in imperative memory is
modeled at the algorithmic level by proving exact `O(|G₁| · |G₂|)` and `O(|G|)` bounds on
output-table size, cache misses, and total recursive calls. Integer multiplication's order-
independent `2 ^ (n / 8)` ROBDD lower bound (Bryant 1991, Theorem 1) and unrestricted read-once
branching programs (FBDDs, where variable orders may vary per path) are distinct extensions beyond
the fixed-order OBDD lower bounds (`hwb`, `shiftedHWB`) proved here.
-/

namespace PNP.ROBDDCanonicityBryant86Atlas

open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.Bryant86OrderingSeparationTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` — Myhill–Nerode State Complexity ↔ ROBDD Cofactors -/

/-- Decodes a length-`n` binary word `w` into an assignment `Fin n → Bool` under variable ordering
`π` (symbol `k` gives the value of variable `π k`). -/
def wordToAssign {n : Nat} (π : Equiv.Perm (Fin n)) (w : List Bool) : Fin n → Bool :=
  fun j => w[(π.symm j).val]?.getD false

/-- Fixed-length binary language of an `n`-variable Boolean function `f` read in variable order `π`:
a word `w : List Bool` is accepted iff `w.length = n` and `f (wordToAssign π w) = true`. -/
def fixedLenLang {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) : Language Bool :=
  {w | w.length = n ∧ f (wordToAssign π w) = true}

/-- Encodes a prefix assignment `α : Fin k → Bool` as a length-`k` bitstring. -/
def prefixWord (k : Nat) (α : Fin k → Bool) : List Bool :=
  List.ofFn α

/-- Encodes the suffix bits of `x : Fin n → Bool` at ranks `k, ..., n - 1` under `π`. -/
def suffixWord {n : Nat} (π : Equiv.Perm (Fin n)) (k : Nat) (x : Fin n → Bool) : List Bool :=
  List.ofFn fun i : Fin (n - k) => x (π ⟨k + i.val, by omega⟩)

/-- Concatenating `prefixWord k α` and `suffixWord π k x` decodes via `wordToAssign π` to exact
prefix patching `patchPrefix π k α x`. -/
theorem wordToAssign_prefix_append_suffix {n : Nat} (π : Equiv.Perm (Fin n)) {k : Nat}
    (hk : k ≤ n) (α : Fin k → Bool) (x : Fin n → Bool) :
    wordToAssign π (prefixWord k α ++ suffixWord π k x) = patchPrefix π k α x := by
  funext j
  unfold wordToAssign prefixWord suffixWord patchPrefix
  by_cases hj : (π.symm j).val < k
  · have hlen : (List.ofFn α).length = k := List.length_ofFn
    have hlt : (π.symm j).val < (List.ofFn α).length := by omega
    rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
    simp [hj]
  · have hlen : (List.ofFn α).length = k := List.length_ofFn
    have hge : (List.ofFn α).length ≤ (π.symm j).val := by omega
    rw [List.getElem?_append_right hge, hlen]
    have hsub_lt : (π.symm j).val - k <
        (List.ofFn fun i : Fin (n - k) => x (π ⟨k + i.val, by omega⟩)).length := by
      rw [List.length_ofFn]; omega
    rw [List.getElem?_eq_getElem hsub_lt]
    simp only [hj, ↓reduceDIte, List.getElem_ofFn, Option.getD_some]
    congr 1
    have hfin : (⟨k + ((π.symm j).val - k), by omega⟩ : Fin n) = π.symm j :=
      Fin.ext (by dsimp only; omega)
    rw [hfin, Equiv.apply_symm_apply]

/-- **Myhill–Nerode State-Complexity Lower Bound (`dfa_state_count_ge_distinct_cofactors`):**
Every finite automaton `D : DFA Bool Q` recognizing `fixedLenLang π f` has at least
`(allCofactors π f k).card` states for every cut `k ≤ n`, directly unifying ROBDD cofactor width
and DFA state complexity. -/
theorem dfa_state_count_ge_distinct_cofactors {n : Nat} {Q : Type} [Fintype Q]
    (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) (D : DFA Bool Q)
    (hacc : D.accepts = fixedLenLang π f) {k : Nat} (hk : k ≤ n) :
    (allCofactors π f k).card ≤ Fintype.card Q := by
  classical
  have hmem_iff : ∀ w : List Bool, w ∈ D.accepts ↔ w.length = n ∧ f (wordToAssign π w) = true := by
    intro w; rw [hacc]; rfl
  have hex_state : ∀ g ∈ allCofactors π f k, ∃ q : Q,
      ∃ α : Fin k → Bool, cofactor π f k α = g ∧ D.eval (prefixWord k α) = q := by
    intro g hg
    unfold allCofactors at hg
    rw [Finset.mem_image] at hg
    obtain ⟨α, _, rfl⟩ := hg
    exact ⟨D.eval (prefixWord k α), α, rfl, rfl⟩
  choose stateOf hstateOf using hex_state
  have hinj : ∀ g₁ (hg₁ : g₁ ∈ allCofactors π f k) g₂ (hg₂ : g₂ ∈ allCofactors π f k),
      stateOf g₁ hg₁ = stateOf g₂ hg₂ → g₁ = g₂ := by
    intro g₁ hg₁ g₂ hg₂ heq
    obtain ⟨α₁, hα₁, hs₁⟩ := hstateOf g₁ hg₁
    obtain ⟨α₂, hα₂, hs₂⟩ := hstateOf g₂ hg₂
    have hdeq : D.eval (prefixWord k α₁) = D.eval (prefixWord k α₂) :=
      hs₁.trans (heq.trans hs₂.symm)
    rw [← hα₁, ← hα₂]
    funext x
    apply Bool.eq_iff_iff.mpr
    let suf := suffixWord π k x
    have hlen1 : (prefixWord k α₁ ++ suf).length = n := by
      simp [prefixWord, suf, suffixWord]; omega
    have hlen2 : (prefixWord k α₂ ++ suf).length = n := by
      simp [prefixWord, suf, suffixWord]; omega
    have hstep1 : (prefixWord k α₁ ++ suf) ∈ D.accepts ↔
        (prefixWord k α₂ ++ suf) ∈ D.accepts := by
      change D.eval (prefixWord k α₁ ++ suf) ∈ D.accept ↔
        D.eval (prefixWord k α₂ ++ suf) ∈ D.accept
      simp only [DFA.eval, DFA.evalFrom_of_append]
      change D.evalFrom (D.eval (prefixWord k α₁)) suf ∈ D.accept ↔
        D.evalFrom (D.eval (prefixWord k α₂)) suf ∈ D.accept
      rw [hdeq]
    rw [hmem_iff, hmem_iff] at hstep1
    have h1 := wordToAssign_prefix_append_suffix π hk α₁ x
    have h2 := wordToAssign_prefix_append_suffix π hk α₂ x
    dsimp only [suf] at hlen1 hlen2 hstep1
    rw [hlen1, hlen2, h1, h2] at hstep1
    simpa [cofactor] using hstep1
  calc (allCofactors π f k).card
      = (allCofactors π f k).attach.card := (Finset.card_attach).symm
    _ = ((allCofactors π f k).attach.image (fun x => stateOf x.1 x.2)).card := by
        symm
        apply Finset.card_image_of_injOn
        intro x _ y _ heq
        exact Subtype.ext (hinj x.1 x.2 y.1 y.2 heq)
    _ ≤ (Finset.univ : Finset Q).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card Q := Finset.card_univ

/-- **Bridge 1 (`PNP.FiniteAutomata`):** Unifies ROBDD cofactor lower bounds with Myhill–Nerode DFA
state complexity: for every `n`, every `DFA` recognizing `innerProd n` under `separatedOrder n`
requires at least `2 ^ n` states (matching the `2 ^ n` ROBDD lower bound vs. the `2 * n + 2`
interleaved-order ROBDD), while `PNP.FiniteAutomata.compile` and `diagonalDFA` concretely compile
finite word lists and `FiniteDiagonal.language`. -/
theorem bridge1_finiteAutomata_myhill_nerode_robdd (n : Nat)
    (words : List (List Bool)) (run : PNP.FiniteDiagonal.Runs) (p : Nat) :
    (∀ {Q : Type} [Fintype Q] (D : DFA Bool Q),
      D.accepts = fixedLenLang (separatedOrder n) (innerProd n) → 2 ^ n ≤ Fintype.card Q) ∧
    (∃ G : OBDD (2 * n),
      IsReduced (interleavedOrder n) G ∧
      (∀ z, evalOBDD G z = innerProd n z) ∧ G.size ≤ 2 * n + 2) ∧
    ((∀ input, input ∈ (PNP.FiniteAutomata.compile words).accepts ↔ input ∈ words) ∧
      (∀ input, input ∈ (PNP.FiniteAutomata.diagonalDFA run p).accepts ↔
        PNP.FiniteDiagonal.language run p input = true)) := by
  refine ⟨?_, (bryant86_ordering_separation n).1,
    PNP.FiniteAutomata.compile_accepts words, PNP.FiniteAutomata.diagonalDFA_accepts run p⟩
  intro Q _ D hacc
  classical
  have hlb := dfa_state_count_ge_distinct_cofactors (separatedOrder n) (innerProd n) D hacc
    (k := n) (by omega)
  have hcof : 2 ^ n ≤ (allCofactors (separatedOrder n) (innerProd n) n).card := by
    have hinj : Function.Injective (cofactor (separatedOrder n) (innerProd n) n) := by
      intro α β heq
      by_contra hne
      have hex : ∃ i : Fin n, α i ≠ β i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      let z : Fin (2 * n) → Bool := fun j => decide (j.val = n + i.val)
      have hv := congrFun heq z
      unfold cofactor at hv
      have hα : innerProd n (patchPrefix (separatedOrder n) n α z) = α i := by
        apply Bool.eq_iff_iff.mpr
        rw [innerProd_eq_true_iff]
        constructor
        · rintro ⟨j, hxj, hyj⟩
          have hy_val : patchPrefix (separatedOrder n) n α z ⟨n + j.val, by omega⟩ =
              decide (n + j.val = n + i.val) := by
            simp [patchPrefix, separatedOrder, show ¬ (n + j.val < n) by omega, z]
          rw [hy_val, decide_eq_true_eq] at hyj
          have hji : j = i := Fin.ext (by omega)
          subst hji
          simpa [patchPrefix, separatedOrder, j.isLt] using hxj
        · intro hαi
          exact ⟨i, by simpa [patchPrefix, separatedOrder, i.isLt] using hαi,
            by simp [patchPrefix, separatedOrder, show ¬ (n + i.val < n) by omega, z]⟩
      have hβ : innerProd n (patchPrefix (separatedOrder n) n β z) = β i := by
        apply Bool.eq_iff_iff.mpr
        rw [innerProd_eq_true_iff]
        constructor
        · rintro ⟨j, hxj, hyj⟩
          have hy_val : patchPrefix (separatedOrder n) n β z ⟨n + j.val, by omega⟩ =
              decide (n + j.val = n + i.val) := by
            simp [patchPrefix, separatedOrder, show ¬ (n + j.val < n) by omega, z]
          rw [hy_val, decide_eq_true_eq] at hyj
          have hji : j = i := Fin.ext (by omega)
          subst hji
          simpa [patchPrefix, separatedOrder, j.isLt] using hxj
        · intro hβi
          exact ⟨i, by simpa [patchPrefix, separatedOrder, i.isLt] using hβi,
            by simp [patchPrefix, separatedOrder, show ¬ (n + i.val < n) by omega, z]⟩
      rw [hα, hβ] at hv
      exact hi hv
    unfold allCofactors
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
  exact Nat.le_trans hcof hlb

/-! ## Bridge 2: `PNP.CKSAPTimeEqPSPACETheorem` — Symbolic `bddExists` vs. `APTIME = PSPACE` -/

/-- Symbolic existential quantification `∃ v, G` on OBDDs via `bddOr` of `bddRestrict` cofactors. -/
def bddExists {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (v : Fin n) : OBDD n :=
  bddOr π (bddRestrict G v false) (bddRestrict G v true)

/-- Exact semantics, reducedness, and quadratic size bound `≤ G.size ^ 2` for `bddExists`. -/
theorem bddExists_spec {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) (v : Fin n) :
    IsReduced π (bddExists π G v) ∧
    (bddExists π G v).size ≤ G.size ^ 2 ∧
    (∀ x, evalOBDD (bddExists π G v) x =
      (evalOBDD G (Function.update x v false) || evalOBDD G (Function.update x v true))) := by
  have h0 := bddRestrict_isReduced hwo v false
  have h1 := bddRestrict_isReduced hwo v true
  have hs0 := (bddRestrict_linear_size hwo v false).1
  have hs1 := (bddRestrict_linear_size hwo v true).1
  refine ⟨bddApply_isReduced (· || ·) π _ _ h0.wellOrdered h1.wellOrdered, ?_, ?_⟩
  · have happ := (bryant86_apply_poly_size (· || ·) π _ _ h0.wellOrdered h1.wellOrdered).1
    calc (bddExists π G v).size
        ≤ (bddRestrict G v false).size * (bddRestrict G v true).size := happ
      _ ≤ G.size * G.size := Nat.mul_le_mul hs0 hs1
      _ = G.size ^ 2 := (sq G.size).symm
  · intro x
    unfold bddExists bddOr
    rw [bddApply_eval (· || ·) π _ _ h0.wellOrdered h1.wellOrdered x,
        bddRestrict_eval hwo v false x, bddRestrict_eval hwo v true x]

/-- **Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs quadratic-size single-variable symbolic
quantifier elimination on ROBDDs (`bddExists_spec`) with CKS bounded-alternation quantifier-block
evaluation (`sigma_in_dspace`, `aptime_pspace_simulations` proving `APTIME = PSPACE`). -/
theorem bridge2_cks_alternation_and_bddExists :
    (∀ {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}, WellOrdered π G → ∀ v : Fin n,
      IsReduced π (bddExists π G v) ∧ (bddExists π G v).size ≤ G.size ^ 2 ∧
      (∀ x, evalOBDD (bddExists π G v) x =
        (evalOBDD G (Function.update x v false) || evalOBDD G (Function.update x v true)))) ∧
    (∀ (m : Nat) (V : List (List Bool) → Bool) (k : Nat) (ex : Bool),
      (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
          (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) := by
  have h := PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations
  exact ⟨fun hwo v => bddExists_spec hwo v, PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace,
    ⟨h.2.1, h.2.2⟩⟩

/-! ## Bridge 3: `PNP.SelfReduciblePSPACE` — `O(1)` ROBDD Equivalence & `O(|G|)` `#SAT` vs. `TQBF^A` -/

/-- **Bridge 3 (`PNP.SelfReduciblePSPACE`):** Contrasts Bryant's canonical `O(1)` equivalence /
tautology / satisfiability decision (`bryant86_robdd_canonicity`, `robdd_tautology_iff`,
`robdd_unsat_iff`) and `O(|G|)` exact `#SAT` model counting (`bryant86_satCount_eq_card`,
`bddSatCount_linear_steps`) on compiled ROBDDs against the unconditional non-uniformity of
oracle `TQBF^A` across `QBFCollapsingOracle` (`no_uniform_qbf_collapsing_solver_unbounded_fuel`). -/
theorem bridge3_robdd_canonicity_sharpSAT_vs_qbf_nonuniformity :
    (∀ {n : Nat} {π : Equiv.Perm (Fin n)} {G₁ G₂ : OBDD n},
      IsReduced π G₁ → IsReduced π G₂ →
      (evalOBDD G₁ = evalOBDD G₂ ↔ ∃! φ : Fin G₁.size ≃ Fin G₂.size, IsGraphIso G₁ G₂ φ)) ∧
    (∀ {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n},
      WellOrdered π G →
      bddSatCount π G =
        (Finset.univ.filter (fun x : Fin n → Bool => evalOBDD G x = true)).card ∧
      (bddSatCountState π G).1.visits ≤ 2 * G.size + 1) ∧
    (¬ ∃ e : Nat,
      (∃ c₀ k₀ : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e
          PNP.SelfReduciblePSPACE.bstarQBF x (c₀ * (x.length + 1) ^ k₀) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat
          PNP.SelfReduciblePSPACE.bstarQBF x)) ∧
      (∀ A : List Bool → Bool,
        PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
        ∀ x : List Bool, ∃ t : Nat, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x t = some b ∧
          (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x))) :=
  ⟨fun h₁ h₂ => bryant86_robdd_canonicity h₁ h₂,
   fun hwo => ⟨bryant86_satCount_eq_card hwo, (bddSatCount_linear_steps hwo).2⟩,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver_unbounded_fuel⟩

/-! ## Bridge 4: `PNP.SATTimeSpaceTradeoff` — Read-Once OBDD Lower Bounds vs. Indirect-Diag Ceiling -/

/-- **Bridge 4 (`PNP.SATTimeSpaceTradeoff`):** Contrasts Bryant's unconditional order-independent
exponential ROBDD lower bounds (`2 ^ (n / 5)` for `shiftedHWB n` and `2 ^ (n / 6)` for verbatim
`hwb n`) with the finite-exponent ceiling barrier for time-space indirect diagonalization
(`indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`). -/
theorem bridge4_read_once_exp_lb_vs_indirect_diag_ceiling :
    (∀ (n : Nat) (π : Equiv.Perm (Fin n)) (G : OBDD n),
      WellOrdered π G → (∀ x, evalOBDD G x = shiftedHWB n x) → 2 ^ (n / 5) ≤ G.size) ∧
    (∀ (n : Nat) (π : Equiv.Perm (Fin n)) (G : OBDD n),
      WellOrdered π G → (∀ x, evalOBDD G x = hwb n x) → 2 ^ (n / 6) ≤ G.size) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧ ¬ (c ^ 2 < c + 1)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨bryant86_order_independent_exp_lb,
   bryant91_hwb_exp_lb,
   fun D c ε a₀ hD hc hε ha =>
     let h := PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
     ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Read-Once ROBDDs vs. General Circuits & Barriers -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Synthesizes Bryant's read-once ordered branching
program theory (canonicity, `O(|G₁|·|G₂|)` `APPLY`, exact level-width characterization,
exponential `2 ^ n` ordering separation, and `2 ^ (n / 5)` order-independent lower bound) with
the repository's general-circuit lower-bound core and `¬ InP satWord` equivalence panorama. -/
theorem bridge5_robdd_vs_general_circuits_synthesis :
    ((∀ (n : Nat),
        (∃ G : OBDD (2 * n), IsReduced (interleavedOrder n) G ∧
          (∀ z, evalOBDD G z = innerProd n z) ∧ G.size ≤ 2 * n + 2) ∧
        (∀ G : OBDD (2 * n), WellOrdered (separatedOrder n) G →
          (∀ z, evalOBDD G z = innerProd n z) → 2 ^ n ≤ G.size)) ∧
      (∀ (n : Nat) (π : Equiv.Perm (Fin n)) (G : OBDD n),
        WellOrdered π G → (∀ x, evalOBDD G x = shiftedHWB n x) → 2 ^ (n / 5) ≤ G.size) ∧
      (∀ {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n)) (G₁ G₂ : OBDD n),
        WellOrdered π G₁ → WellOrdered π G₂ →
        (bddApply op π G₁ G₂).size ≤ G₁.size * G₂.size ∧
        (bddApplyState op π G₁ G₂).1.visits ≤ 2 * (G₁.size * G₂.size) + 1)) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬ PNP.SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  ⟨⟨bryant86_ordering_separation,
    bryant86_order_independent_exp_lb,
    fun op π G₁ G₂ h₁ h₂ =>
      let h := bryant86_apply_poly_size op π G₁ G₂ h₁ h₂
      ⟨h.1, h.2.2⟩⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩

/-- Consistency-parameterized capstone pairing Bryant's ROBDD canonicity, exact level-width
characterization, and order-independent exponential lower bound directly with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (contrasting read-once
branching program lower bounds against the Razborov–Rudich natural proofs barrier for general
circuits). -/
theorem bryant86_grand_atlas_capstone [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}, IsReduced π G → ∀ k : Fin n,
        (levelNodes π G k).card = (essentialCofactors π (evalOBDD G) k).card) ∧
      (∀ (n : Nat) (π : Equiv.Perm (Fin n)) (G : OBDD n),
        WellOrdered π G → (∀ x, evalOBDD G x = hwb n x) →
        Nat.choose (n / 5) (n / 10) ≤ G.size ∧ 2 ^ (n / 6) ≤ G.size)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 := by
  have hG := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun hred k => bryant86_level_width_eq_subfunctions hred k,
      fun n π G hwo hev => ⟨bryant91_hwb_choose_lb n π G hwo hev,
        bryant91_hwb_exp_lb n π G hwo hev⟩⟩,
    hG.2.1.1, hG.2.2.1.2.2⟩

end PNP.ROBDDCanonicityBryant86Atlas
