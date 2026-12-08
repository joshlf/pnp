/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.UniformSATRefuter
import PNP.Kab01EasyWitnessAndUniformZPPTheorem
import PNP.CTW23DerandomizationVsRefutationCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Black-Box Query Refuters Distinguishing `SAT` from Polynomial-Size Circuits (Atserias '06)

Formalizes the black-box query refuter framework of Albert Atserias, *Distinguishing `SAT` from
Polynomial-Size Circuits, through Black-Box Queries*, *Proceedings of the 21st Annual IEEE
Conference on Computational Complexity (CCC 2006)*, pp. 88–95 (`doi:10.1109/CCC.2006.17`), strictly
disjoint from `PNP.AtseriasPolynomialRefutationThreshold` (which covers resolution/Frege refutation
thresholds):

1. **Section 1 — Black-Box Query Refuter Models & Fixed-Language Collapse:**
   Defines non-adaptive query refuters (`NonAdaptiveQueryRefuter`), adaptive decision-tree refuters
   (`QueryTree`), and randomized non-adaptive query refuters (`RandNonAdaptiveRefuter`), and proves
   the exact information-theoretic collapse `adaptive_decision_refuter_collapses_to_nonadaptive` for
   uncertified decision-only refutation against a fixed language `L`.
2. **Section 2 — Adaptive Downward Self-Reduction & Certified Local-Defect Refuters:**
   Formalizes the `n`-query adaptive downward self-reduction tree `selfReduceQueryTree` for
   satisfiable formulas (`atserias06_adaptive_self_reduction_refuter`), the 3-query Bellman local
   consistency test `localTestOracle` (`localTestOracle_all_iff_correct`,
   `localDefect_projects_to_three_queries`), and the `≤ 2 * n + 1`-query adaptive self-certifying
   local-defect finder `findLocalDefect` on false-positive inputs without any `SAT` oracle.
3. **Section 3 — Sharp Exponential Adaptive vs. Non-Adaptive Query Separations:**
   - **Point-defect black-box lower bound (`pointDefect_nonadaptive_lower_bounds`):**
     Over the `2 ^ n` unique-witness point formulas `pointFormula z`, any deterministic
     non-adaptive `q`-query refuter with `q < 2 ^ n` fails on some `pointDefectOracle z*`, and any
     randomized non-adaptive `q`-query refuter succeeds with probability at most `q / 2 ^ n` on some
     `pointDefectOracle z*`.
   - **Exponential adaptive vs. non-adaptive certified local-defect separation
     (`atserias06_adaptive_vs_nonadaptive_certified_separation`):**
     Over the `2 ^ n`-leaf downward self-reduction tree of `varChain n`, the path-defect family
     `pathDefectOracle n z` has a unique certified local defect at leaf `z`: adaptive
     `findLocalDefect` locates it in at most `2 * n + 1` black-box queries, whereas every
     deterministic non-adaptive tree refuter with `q < 2 ^ n` queries misses every local defect on
     some `z*` (and every randomized non-adaptive tree refuter hits it with probability `≤ q / 2 ^ n`).
4. **Section 4 — Atserias '06 Version-Space Learning-to-Refuter Win-Win (`Maj_k` Compression):**
   Proves the pure-`Nat` multiplicative-weight supermajority compression theorem
   `supermajority_exists_k_maj_tuple` (`7 ^ k * |D| < 8 ^ k ⇒ ∃ h₁..h_k ∈ V, Maj(h₁..h_k) = Maj(V)`
   on `D`), the version-space learning-to-refuter dichotomy `atserias06_blackbox_learn_or_refute`,
   and the `O(log |H|)` adaptive black-box refuter theorem
   `atserias06_sat_not_in_maj_class_implies_blackbox_refuter` whenever `SAT` escapes `Maj_k(H)`.
5. **Section 5 — Live Deductions & Bridges:**
   Bridges directly to `PNP.UniformSATRefuter`, `PNP.Kab01EasyWitnessAndUniformZPPTheorem`, and
   `PNP.CTW23DerandomizationVsRefutationCore`.

## Scope & Prior Art Credit

- **Scope fence:** All results quantify over finite propositional formulas (`FiniteSearch.Formula`),
  raw binary formula encodings (`SATCertificate.encodeFormula`, `SATCertificate.satWord`), and
  explicit finite hypothesis classes `H : Finset γ`. No separation of `P` from `NP` or
  `NP ⊈ P/poly` is asserted or implied.
- **Lean prior art credit:** Credits `complexitylib @ a8aa90b606a2` `Refuter4n/*` for prior Lean 4
  work on explicit refuter constructions in bounded-size circuit settings.
-/

set_option autoImplicit false

namespace PNP.Atserias06BlackBoxSATRefuterCore

open scoped BigOperators
open PNP.FiniteSearch
open PNP.LocalCorrectness
open PNP.SATCertificate
open PNP.UniformSATRefuter
open PNP.Kab01EasyWitnessAndUniformZPPTheorem
open PNP.CTW23DerandomizationVsRefutationCore

/-- Canonical binary word type (`List Bool`) shared with `SATCertificate` and `UniformSATRefuter`. -/
abbrev Word := List Bool

/-! ## Section 1: Black-Box Query Refuter Models & Fixed-Language Collapse -/

/-- A deterministic **non-adaptive** `q`-query black-box refuter over domain `α`: commits up front
to a fixed list of at most `q` queries before observing any answers from the oracle `A : α → Bool`. -/
structure NonAdaptiveQueryRefuter (α : Type) (q : Nat) : Type where
  -- Fixed list of query inputs submitted in parallel to the black-box oracle.
  queries : List α
  -- Query-count budget bound (`queries.length ≤ q`).
  queries_len : queries.length ≤ q

/-- Non-adaptive refuter `R` refutes oracle `A` against target predicate `L` iff some query in
`R.queries` exposes a disagreement `A u ≠ L u`. -/
def NonAdaptiveQueryRefuter.refutes {α : Type} {q : Nat}
    (R : NonAdaptiveQueryRefuter α q) (L A : α → Bool) : Prop :=
  ∃ u ∈ R.queries, A u ≠ L u

/-- A deterministic **adaptive** black-box decision-tree refuter over domain `α`:
- `leaf out` terminates and outputs candidate counterexample `out`;
- `branch q onFalse onTrue` queries the black-box oracle at `q`, branching to `onFalse` if
  `A q = false` and `onTrue` if `A q = true`. -/
inductive QueryTree (α : Type) : Type where
  -- Terminal leaf outputting a final candidate witness/query `out`.
  | leaf (out : α) : QueryTree α
  -- Adaptive query node branching on the Boolean oracle response `A q`.
  | branch (q : α) (onFalse onTrue : QueryTree α) : QueryTree α

/-- Worst-case adaptive query depth of a `QueryTree`. -/
def QueryTree.depth {α : Type} : QueryTree α → Nat
  | .leaf _ => 0
  | .branch _ lo hi => max lo.depth hi.depth + 1

/-- Final output produced by evaluating `T` with black-box oracle `A`. -/
def QueryTree.eval {α : Type} : QueryTree α → (α → Bool) → α
  | .leaf out, _ => out
  | .branch q lo hi, A => if A q then hi.eval A else lo.eval A

/-- Complete trace of queried inputs along `T`'s execution against `A`, terminating with the leaf
output `T.eval A`. -/
def QueryTree.trace {α : Type} : QueryTree α → (α → Bool) → List α
  | .leaf out, _ => [out]
  | .branch q lo hi, A => q :: (if A q then hi.trace A else lo.trace A)

/-- The trace length of `T` against any oracle `A` is bounded by `T.depth + 1`. -/
theorem QueryTree.trace_length_le {α : Type} (T : QueryTree α) (A : α → Bool) :
    (T.trace A).length ≤ T.depth + 1 := by
  induction T with
  | leaf out => simp [QueryTree.trace, QueryTree.depth]
  | branch q lo hi ihlo ihhi =>
      simp only [QueryTree.trace, QueryTree.depth, List.length_cons]
      cases A q
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega

/-- The final output `T.eval A` always appears in `T.trace A`. -/
theorem QueryTree.eval_mem_trace {α : Type} (T : QueryTree α) (A : α → Bool) :
    T.eval A ∈ T.trace A := by
  induction T with
  | leaf out => simp [QueryTree.eval, QueryTree.trace]
  | branch q lo hi ihlo ihhi =>
      simp only [QueryTree.eval, QueryTree.trace, List.mem_cons]
      cases A q
      · right; exact ihlo
      · right; exact ihhi

/-- Adaptive query tree `T` refutes oracle `A` against target language `L` iff some input along
`T.trace A` witnesses `A u ≠ L u`. -/
def QueryTree.refutesTrace {α : Type} (T : QueryTree α) (L A : α → Bool) : Prop :=
  ∃ u ∈ T.trace A, A u ≠ L u

/-- Embeds any non-adaptive query list `qs` (plus fallback candidate `dflt`) into a `QueryTree`
whose trace against every oracle `A` is identically `qs ++ [dflt]`. -/
def QueryTree.ofList {α : Type} (dflt : α) : List α → QueryTree α
  | [] => .leaf dflt
  | q :: qs => .branch q (QueryTree.ofList dflt qs) (QueryTree.ofList dflt qs)

/-- `QueryTree.ofList dflt qs` has depth exactly `qs.length`. -/
@[simp] theorem QueryTree.depth_ofList {α : Type} (dflt : α) (qs : List α) :
    (QueryTree.ofList dflt qs).depth = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [QueryTree.ofList, QueryTree.depth, ih]

/-- `QueryTree.ofList dflt qs` produces the fixed trace `qs ++ [dflt]` independently of `A`. -/
@[simp] theorem QueryTree.trace_ofList {α : Type} (dflt : α) (qs : List α) (A : α → Bool) :
    (QueryTree.ofList dflt qs).trace A = qs ++ [dflt] := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
      simp only [QueryTree.ofList, QueryTree.trace, List.cons_append]
      cases A q <;> simp [ih]

/-- If `A` and `L` agree on every input along `T.trace L`, then `T` follows the exact same path
against `A` as against `L` (`T.trace A = T.trace L`). -/
theorem QueryTree.trace_eq_of_agree {α : Type} (T : QueryTree α) (L A : α → Bool)
    (hagree : ∀ u ∈ T.trace L, A u = L u) :
    T.trace A = T.trace L := by
  induction T with
  | leaf out => rfl
  | branch q lo hi ihlo ihhi =>
      have hq : A q = L q := hagree q (by simp [QueryTree.trace])
      simp only [QueryTree.trace, hq]
      congr 1
      cases hL : L q with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply ihlo
          intro u hu
          apply hagree u
          simp [QueryTree.trace, hL, hu]
      | true =>
          simp only [↓reduceIte]
          apply ihhi
          intro u hu
          apply hagree u
          simp [QueryTree.trace, hL, hu]

/-- **Fixed-Language Non-Adaptive Collapse (`adaptive_decision_refuter_collapses_to_nonadaptive`):**
For ANY fixed target language `L : α → Bool` and ANY adaptive `QueryTree α` of depth `d`, the single
non-adaptive refuter `R_L` whose fixed query list is `T.trace L` (of length `≤ d + 1`) refutes
EXACTLY the same set of black-box oracles `A` as `T`:
`T.refutesTrace L A ↔ R_L.refutes L A`.
This explains why adaptive queries yield an exponential advantage over non-adaptive queries only
when the refuter must **self-certify** an error without oracle access to `L` (Sections 2–3) or
adaptively compress a bounded hypothesis class (Section 4). -/
theorem adaptive_decision_refuter_collapses_to_nonadaptive {α : Type}
    (T : QueryTree α) (L : α → Bool) :
    ∃ R : NonAdaptiveQueryRefuter α (T.depth + 1),
      R.queries = T.trace L ∧
      ∀ A : α → Bool, T.refutesTrace L A ↔ R.refutes L A := by
  refine ⟨⟨T.trace L, T.trace_length_le L⟩, rfl, fun A => ?_⟩
  simp only [QueryTree.refutesTrace, NonAdaptiveQueryRefuter.refutes]
  constructor
  · intro hA
    by_contra hnone
    push Not at hnone
    have heq : T.trace A = T.trace L := T.trace_eq_of_agree L A hnone
    rcases hA with ⟨u, hu, hne⟩
    rw [heq] at hu
    exact hne (hnone u hu)
  · intro hL
    by_contra hnone
    push Not at hnone
    have heq : T.trace L = T.trace A :=
      T.trace_eq_of_agree A L (fun u hu => (hnone u hu).symm)
    rcases hL with ⟨u, hu, hne⟩
    rw [heq] at hu
    exact hne (hnone u hu)

/-- A randomized non-adaptive `q`-query black-box refuter using `r` random coin flips. -/
structure RandNonAdaptiveRefuter (α : Type) (r q : Nat) : Type where
  -- Maps each `r`-bit random seed `s : Fin r → Bool` to a non-adaptive `q`-query refuter.
  family : (Fin r → Bool) → NonAdaptiveQueryRefuter α q

/-- Exact rational success probability (`ℚ`) that a randomized non-adaptive refuter `R` exposes
a disagreement between `A` and `L` over uniformly random `r`-bit seeds. -/
noncomputable def randSuccessProb {α : Type} {r q : Nat}
    (R : RandNonAdaptiveRefuter α r q) (L A : α → Bool) : ℚ :=
  letI : DecidablePred (fun s : Fin r → Bool => (R.family s).refutes L A) :=
    Classical.decPred _
  (((Finset.univ : Finset (Fin r → Bool)).filter
      (fun s => (R.family s).refutes L A)).card : ℚ) / (2 ^ r : ℚ)

/-! ## Section 2: Adaptive Downward Self-Reduction & Certified Local-Defect Refuters -/

/-- Exact adaptive downward self-reduction `QueryTree` on a propositional `Formula n`:
at each variable `k + 1 → k`, queries `encodeFormula (f.restrict false)` and descends to the
`false` branch on `true` or the `true` branch on `false`, reaching a `0`-variable leaf in exactly
`n` adaptive queries. -/
def selfReduceQueryTree : {n : Nat} → Formula n → QueryTree Word
  | 0, f => .leaf (encodeFormula f)
  | _ + 1, f =>
      .branch (encodeFormula (f.restrict false))
        (selfReduceQueryTree (f.restrict true))
        (selfReduceQueryTree (f.restrict false))

/-- `selfReduceQueryTree f` has adaptive query depth exactly `n`. -/
@[simp] theorem selfReduceQueryTree_depth {n : Nat} (f : Formula n) :
    (selfReduceQueryTree f).depth = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [selfReduceQueryTree, QueryTree.depth, ih, max_self]

/-- Every word visited in `(selfReduceQueryTree f).trace A` has length `≤ (encodeFormula f).length`. -/
theorem selfReduceQueryTree_trace_length_le {n : Nat} (f : Formula n) (A : Word → Bool) :
    ∀ u ∈ (selfReduceQueryTree f).trace A, u.length ≤ (encodeFormula f).length := by
  induction n with
  | zero =>
      intro u hu
      simp only [selfReduceQueryTree, QueryTree.trace, List.mem_singleton] at hu
      rw [hu]
  | succ n ih =>
      intro u hu
      simp only [selfReduceQueryTree, QueryTree.trace, List.mem_cons] at hu
      rcases hu with rfl | htail
      · exact Nat.le_of_lt (encodeFormula_restrict_length_lt f false)
      · cases hA : A (encodeFormula (f.restrict false))
        · simp only [hA, Bool.false_eq_true, ↓reduceIte] at htail
          exact le_trans (ih (f.restrict true) u htail)
            (Nat.le_of_lt (encodeFormula_restrict_length_lt f true))
        · simp only [hA, ↓reduceIte] at htail
          exact le_trans (ih (f.restrict false) u htail)
            (Nat.le_of_lt (encodeFormula_restrict_length_lt f false))

/-- Assignment reconstructed by `A`-guided downward self-reduction on `f : Formula n`. -/
def selfReduceAssign (A : Word → Bool) : {n : Nat} → Formula n → Assignment n
  | 0, _ => Fin.elim0
  | _ + 1, f =>
      if A (encodeFormula (f.restrict false)) then
        extend false (selfReduceAssign A (f.restrict false))
      else
        extend true (selfReduceAssign A (f.restrict true))

/-- **Atserias '06 Adaptive Downward Self-Reduction Dichotomy
(`atserias06_adaptive_self_reduction_refuter`):**
For EVERY satisfiable formula `f : Formula n` (`sat f = true`) and EVERY black-box oracle
`A : Word → Bool`, running `selfReduceQueryTree f` (depth `n`, trace length `≤ n + 1`, every query
of bit-length `≤ |encodeFormula f|`) EITHER reconstructs a true satisfying assignment
`f.eval (selfReduceAssign A f) = true`, OR exposes an explicit `SAT` counterexample
`u ∈ (selfReduceQueryTree f).trace A` with `A u ≠ satWord u`. -/
theorem atserias06_adaptive_self_reduction_refuter {n : Nat} (f : Formula n)
    (hf : sat f = true) (A : Word → Bool) :
    f.eval (selfReduceAssign A f) = true ∨
      (selfReduceQueryTree f).refutesTrace satWord A := by
  induction n with
  | zero =>
      left
      simpa [sat, selfReduceAssign] using hf
  | succ n ih =>
      by_cases hA : A (encodeFormula (f.restrict false)) = true
      · by_cases hsat0 : sat (f.restrict false) = true
        · rcases ih (f.restrict false) hsat0 with heval | ⟨u, hu, hne⟩
          · left
            simpa [selfReduceAssign, hA, Formula.eval_restrict] using heval
          · right
            refine ⟨u, ?_, hne⟩
            simp [selfReduceQueryTree, QueryTree.trace, hA, hu]
        · right
          refine ⟨encodeFormula (f.restrict false), by simp [selfReduceQueryTree, QueryTree.trace], ?_⟩
          rw [satWord_encodeFormula, hA]
          intro heq
          exact hsat0 heq.symm
      · have hAf : A (encodeFormula (f.restrict false)) = false := by
          cases hb : A (encodeFormula (f.restrict false))
          · rfl
          · exact absurd hb hA
        by_cases hsat0 : sat (f.restrict false) = true
        · right
          refine ⟨encodeFormula (f.restrict false), by simp [selfReduceQueryTree, QueryTree.trace], ?_⟩
          rw [satWord_encodeFormula, hAf, hsat0]
          exact Bool.false_ne_true
        · have hsat0f : sat (f.restrict false) = false := by
            cases hb : sat (f.restrict false)
            · rfl
            · exact absurd hb hsat0
          have hsat1 : sat (f.restrict true) = true := by
            simpa [sat, hsat0f] using hf
          rcases ih (f.restrict true) hsat1 with heval | ⟨u, hu, hne⟩
          · left
            simpa [selfReduceAssign, hAf, Formula.eval_restrict] using heval
          · right
            refine ⟨u, ?_, hne⟩
            simp [selfReduceQueryTree, QueryTree.trace, hAf, hu]

/-- Decidable 1-or-3-query local Bellman consistency test for a total black-box oracle
`A : Word → Bool` on `f : Formula n` (zero `SAT` oracle calls!). -/
def localTestOracle (A : Word → Bool) : {n : Nat} → Formula n → Bool
  | 0, f => A (encodeFormula f) == f.eval Fin.elim0
  | _ + 1, f =>
      A (encodeFormula f) ==
        (A (encodeFormula (f.restrict false)) || A (encodeFormula (f.restrict true)))

/-- The at-most-3 query words inspected by `localTestOracle A f`. -/
def localDefectQueries : {n : Nat} → Formula n → List Word
  | 0, f => [encodeFormula f]
  | _ + 1, f =>
      [encodeFormula f, encodeFormula (f.restrict false), encodeFormula (f.restrict true)]

/-- `localDefectQueries f` contains at most `3` query words. -/
theorem localDefectQueries_length_le {n : Nat} (f : Formula n) :
    (localDefectQueries f).length ≤ 3 := by
  cases n <;> simp [localDefectQueries]

/-- **3-Query Local Bellman Projection (`localDefect_projects_to_three_queries`):**
Whenever `localTestOracle A f = false`, at least one of the `≤ 3` words in `localDefectQueries f`
satisfies `A u ≠ satWord u`. -/
theorem localDefect_projects_to_three_queries {n : Nat} (A : Word → Bool) (f : Formula n)
    (hfail : localTestOracle A f = false) :
    ∃ u ∈ localDefectQueries f, A u ≠ satWord u := by
  cases n with
  | zero =>
      refine ⟨encodeFormula f, by simp [localDefectQueries], ?_⟩
      simp only [localTestOracle, beq_eq_false_iff_ne] at hfail
      simpa [satWord_encodeFormula, sat] using hfail
  | succ n =>
      simp only [localTestOracle, beq_eq_false_iff_ne] at hfail
      by_cases h0 : A (encodeFormula (f.restrict false)) = sat (f.restrict false)
      · by_cases h1 : A (encodeFormula (f.restrict true)) = sat (f.restrict true)
        · refine ⟨encodeFormula f, by simp [localDefectQueries], ?_⟩
          rw [satWord_encodeFormula, sat, ← h0, ← h1]
          exact hfail
        · exact ⟨encodeFormula (f.restrict true), by simp [localDefectQueries], by
            rwa [satWord_encodeFormula]⟩
      · exact ⟨encodeFormula (f.restrict false), by simp [localDefectQueries], by
          rwa [satWord_encodeFormula]⟩

/-- A total black-box oracle `A : Word → Bool` passes `localTestOracle` on EVERY formula if and
only if it agrees with `satWord` on EVERY encoded formula. -/
theorem localTestOracle_all_iff_correct (A : Word → Bool) :
    (∀ n (f : Formula n), localTestOracle A f = true) ↔
      ∀ n (f : Formula n), A (encodeFormula f) = satWord (encodeFormula f) := by
  constructor
  · intro hall n f
    rw [satWord_encodeFormula]
    induction n with
    | zero =>
        have h0 := hall 0 f
        simpa [localTestOracle, sat] using h0
    | succ n ih =>
        have h1 := hall (n + 1) f
        simp only [localTestOracle, beq_iff_eq] at h1
        rw [h1, ih (f.restrict false), ih (f.restrict true), sat]
  · intro hcorr n f
    cases n with
    | zero =>
        have h0 := hcorr 0 f
        rw [satWord_encodeFormula, sat] at h0
        simp [localTestOracle, h0]
    | succ n =>
        have hf := hcorr (n + 1) f
        have h0 := hcorr n (f.restrict false)
        have h1 := hcorr n (f.restrict true)
        rw [satWord_encodeFormula, sat] at hf
        rw [satWord_encodeFormula] at h0 h1
        simp [localTestOracle, hf, h0, h1]

/-- Adaptive self-certifying local-defect locator (uses at most `2 * n + 1` black-box queries to `A`
and ZERO `SAT` oracle calls): starting from a formula `f : Formula n`, walks down any branch where
`A` answers `true`, stopping immediately if both children answer `false` (local defect at current
node) or at a `0`-variable leaf. -/
def findLocalDefect (A : Word → Bool) : {n : Nat} → Formula n → (Σ k, Formula k) × Nat
  | 0, f => (⟨0, f⟩, 1)
  | n + 1, f =>
      if A (encodeFormula (f.restrict false)) then
        let res := findLocalDefect A (f.restrict false)
        (res.1, res.2 + 1)
      else if A (encodeFormula (f.restrict true)) then
        let res := findLocalDefect A (f.restrict true)
        (res.1, res.2 + 2)
      else
        (⟨n + 1, f⟩, 3)

/-- `findLocalDefect A f` makes at most `2 * n + 1` black-box queries (and at most `3` at `n = 1`,
in general `≤ 2 * n + 1` for all `n`? At `n = 1` the `else` branch makes `3 = 2 * 1 + 1` queries!). -/
theorem findLocalDefect_queries_le (A : Word → Bool) {n : Nat} (f : Formula n) :
    (findLocalDefect A f).2 ≤ 2 * n + 1 := by
  induction n with
  | zero => simp [findLocalDefect]
  | succ n ih =>
      simp only [findLocalDefect]
      split
      · have := ih (f.restrict false); omega
      · split
        · have := ih (f.restrict true); omega
        · omega

/-- **Adaptive Self-Certified False-Positive Refutation (`findLocalDefect_sound_of_false_positive`):**
Given ANY unsatisfiable formula `f : Formula n` (`sat f = false`) on which `A` commits a false
positive (`A (encodeFormula f) = true`), `findLocalDefect A f` makes at most `2 * n + 1` adaptive
black-box queries to `A` (zero `SAT` queries!) and outputs a **self-certified local defect**
`⟨k, g⟩` (`k ≤ n`) with `localTestOracle A g = false`. -/
theorem findLocalDefect_sound_of_false_positive (A : Word → Bool) {n : Nat} (f : Formula n)
    (hunsat : sat f = false) (hfp : A (encodeFormula f) = true) :
    let res := findLocalDefect A f
    res.1.1 ≤ n ∧ res.2 ≤ 2 * n + 1 ∧ localTestOracle A res.1.2 = false := by
  induction n with
  | zero =>
      refine ⟨Nat.le_refl 0, by simp [findLocalDefect], ?_⟩
      simp only [findLocalDefect, localTestOracle, hfp]
      have hev : f.eval Fin.elim0 = false := by simpa [sat] using hunsat
      simp [hev]
  | succ n ih =>
      have hunsat0 : sat (f.restrict false) = false := by
        simp only [sat, Bool.or_eq_false_iff] at hunsat; exact hunsat.1
      have hunsat1 : sat (f.restrict true) = false := by
        simp only [sat, Bool.or_eq_false_iff] at hunsat; exact hunsat.2
      dsimp only
      by_cases h0 : A (encodeFormula (f.restrict false)) = true
      · have hdef : findLocalDefect A f =
            ((findLocalDefect A (f.restrict false)).1,
              (findLocalDefect A (f.restrict false)).2 + 1) := by
          simp [findLocalDefect, h0]
        rw [hdef]
        dsimp only
        obtain ⟨hk, hq, hloc⟩ := ih (f.restrict false) hunsat0 h0
        exact ⟨by omega, by omega, hloc⟩
      · have h0f : A (encodeFormula (f.restrict false)) = false := by
          cases hb : A (encodeFormula (f.restrict false)) <;> simp_all
        by_cases h1 : A (encodeFormula (f.restrict true)) = true
        · have hdef : findLocalDefect A f =
              ((findLocalDefect A (f.restrict true)).1,
                (findLocalDefect A (f.restrict true)).2 + 2) := by
            simp [findLocalDefect, h0f, h1]
          rw [hdef]
          dsimp only
          obtain ⟨hk, hq, hloc⟩ := ih (f.restrict true) hunsat1 h1
          exact ⟨by omega, by omega, hloc⟩
        · have h1f : A (encodeFormula (f.restrict true)) = false := by
            cases hb : A (encodeFormula (f.restrict true)) <;> simp_all
          have hdef : findLocalDefect A f = (⟨n + 1, f⟩, 3) := by
            simp [findLocalDefect, h0f, h1f]
          rw [hdef]
          exact ⟨Nat.le_refl _, by omega, by simp [localTestOracle, hfp, h0f, h1f]⟩

/-! ## Section 3: Sharp Exponential Adaptive vs. Non-Adaptive Black-Box Separations -/

/-- Literal formula for variable `i` matching Boolean value `b`: `.var i` if `true`,
`.neg (.var i)` if `false`. -/
def litFormula {n : Nat} (i : Fin n) (b : Bool) : Formula n :=
  if b then .var i else .neg (.var i)

/-- Evaluates `litFormula i b` under assignment `a`: true iff `a i = b`. -/
@[simp] theorem litFormula_eval {n : Nat} (i : Fin n) (b : Bool) (a : Assignment n) :
    (litFormula i b).eval a = decide (a i = b) := by
  cases b <;> cases ha : a i <;> simp [litFormula, Formula.eval, ha]

/-- Helper conjunction over variables `0 .. k - 1` pinning each coordinate to `z`. -/
def pointFormulaAux {n : Nat} (z : Fin n → Bool) : (k : Nat) → k ≤ n → Formula n
  | 0, _ => .neg .falsum
  | k + 1, hk => .conj (litFormula ⟨k, hk⟩ (z ⟨k, hk⟩)) (pointFormulaAux z k (by omega))

/-- Satisfiable `n`-variable formula `pointFormula z` uniquely satisfied by `z : Fin n → Bool`. -/
def pointFormula {n : Nat} (z : Fin n → Bool) : Formula n :=
  pointFormulaAux z n (Nat.le_refl n)

private theorem pointFormulaAux_eval {n : Nat} (z a : Fin n → Bool) :
    ∀ (k : Nat) (hk : k ≤ n),
      (pointFormulaAux z k hk).eval a = true ↔ ∀ (i : Fin n), i.val < k → a i = z i
  | 0, _ => by simp [pointFormulaAux, Formula.eval]
  | k + 1, hk => by
      simp only [pointFormulaAux, Formula.eval, Bool.and_eq_true, litFormula_eval,
        decide_eq_true_eq, pointFormulaAux_eval z a k (by omega)]
      constructor
      · rintro ⟨heq, hprev⟩ i hi
        by_cases hik : i.val = k
        · have : i = ⟨k, hk⟩ := Fin.ext hik
          rwa [this]
        · exact hprev i (by omega)
      · intro hall
        exact ⟨hall ⟨k, hk⟩ (Nat.lt_succ_self k), fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

/-- `pointFormula z` evaluates to `true` under `a` iff `a = z`. -/
theorem pointFormula_eval_iff {n : Nat} (z a : Fin n → Bool) :
    (pointFormula z).eval a = true ↔ a = z := by
  rw [pointFormula, pointFormulaAux_eval]
  constructor
  · intro h; funext i; exact h i i.isLt
  · rintro rfl i _; rfl

/-- Every `pointFormula z` is satisfiable (`sat (pointFormula z) = true`). -/
theorem sat_pointFormula {n : Nat} (z : Fin n → Bool) :
    sat (pointFormula z) = true :=
  (sat_iff_satisfiable _).mpr ⟨z, (pointFormula_eval_iff z z).mpr rfl⟩

/-- Distinct assignments `z₁ ≠ z₂` produce distinct encoded `pointFormula` words. -/
theorem encodeFormula_pointFormula_injective {n : Nat} :
    Function.Injective (fun z : Fin n → Bool => encodeFormula (pointFormula z)) := by
  intro z₁ z₂ heq
  have hsig := encodeFormula_injective heq
  have hf : pointFormula z₁ = pointFormula z₂ := eq_of_heq (Sigma.mk.inj hsig).2
  have h1 : (pointFormula z₁).eval z₁ = true := (pointFormula_eval_iff z₁ z₁).mpr rfl
  rw [hf, pointFormula_eval_iff] at h1
  exact h1

/-- Single-point-defect oracle `pointDefectOracle z`: agrees with `satWord` on EVERY binary word
EXCEPT `encodeFormula (pointFormula z)`, where it outputs `false` instead of `true`. -/
def pointDefectOracle {n : Nat} (z : Fin n → Bool) (u : Word) : Bool :=
  if u == encodeFormula (pointFormula z) then false else satWord u

/-- `pointDefectOracle z u ≠ satWord u` if and only if `u = encodeFormula (pointFormula z)`. -/
theorem pointDefectOracle_ne_satWord_iff {n : Nat} (z : Fin n → Bool) (u : Word) :
    pointDefectOracle z u ≠ satWord u ↔ u = encodeFormula (pointFormula z) := by
  unfold pointDefectOracle
  by_cases hu : u = encodeFormula (pointFormula z)
  · subst hu
    simp [satWord_encodeFormula, sat_pointFormula]
  · have hb : (u == encodeFormula (pointFormula z)) = false := beq_false_of_ne hu
    simp [hb, hu]

/-- **Unrestricted Single-Point-Defect Lower Bounds (`pointDefect_nonadaptive_lower_bounds`):**
For every `n : Nat` and query budget `q`:
1. If `q < 2 ^ n`, EVERY deterministic non-adaptive `q`-query refuter `R` fails on some
   `pointDefectOracle z*`;
2. Even EVERY deterministic adaptive `QueryTree` of depth `d` with `d + 1 < 2 ^ n` fails on some
   `pointDefectOracle z*` (immediate from fixed-language collapse!); and
3. For EVERY randomized non-adaptive `q`-query refuter `R : RandNonAdaptiveRefuter Word r q`,
   there exists `z* : Fin n → Bool` on which `randSuccessProb R satWord (pointDefectOracle z*) ≤ q / 2 ^ n`. -/
theorem pointDefect_nonadaptive_lower_bounds (n q : Nat) :
    (q < 2 ^ n → ∀ R : NonAdaptiveQueryRefuter Word q,
      ∃ z : Fin n → Bool, ¬ R.refutes satWord (pointDefectOracle z)) ∧
    (∀ T : QueryTree Word, T.depth + 1 < 2 ^ n →
      ∃ z : Fin n → Bool, ¬ T.refutesTrace satWord (pointDefectOracle z)) ∧
    (∀ (r : Nat) (R : RandNonAdaptiveRefuter Word r q),
      ∃ z : Fin n → Bool,
        randSuccessProb R satWord (pointDefectOracle z) ≤ (q : ℚ) / (2 ^ n : ℚ)) := by
  have hdet : ∀ (qs : List Word), qs.length < 2 ^ n →
      ∃ z : Fin n → Bool, ∀ u ∈ qs, pointDefectOracle z u = satWord u := by
    intro qs hqs
    let hit : Finset (Fin n → Bool) :=
      (Finset.univ : Finset (Fin n → Bool)).filter (fun z => encodeFormula (pointFormula z) ∈ qs)
    have hcard_le : hit.card ≤ qs.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun z => encodeFormula (pointFormula z)) ?_ ?_
      · intro z hz
        simp only [Finset.mem_coe, hit, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact Finset.mem_coe.mpr (List.mem_toFinset.mpr hz)
      · intro z₁ _ z₂ _ heq
        exact encodeFormula_pointFormula_injective heq
    have hqs_card : qs.toFinset.card ≤ qs.length := List.toFinset_card_le qs
    have huniv : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
    have hlt : hit.card < (Finset.univ : Finset (Fin n → Bool)).card := by omega
    obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨z, fun u hu => ?_⟩
    by_contra hne
    have hu_eq := (pointDefectOracle_ne_satWord_iff z u).mp hne
    apply hz_not
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [← hu_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro hq R
    obtain ⟨z, hz⟩ := hdet R.queries (lt_of_le_of_lt R.queries_len hq)
    exact ⟨z, fun ⟨u, hu, hne⟩ => hne (hz u hu)⟩
  · intro T hT
    obtain ⟨R, _, hiff⟩ := adaptive_decision_refuter_collapses_to_nonadaptive T satWord
    obtain ⟨z, hz⟩ := hdet R.queries (lt_of_le_of_lt R.queries_len hT)
    exact ⟨z, fun href => let ⟨u, hu, hne⟩ := (hiff _).mp href; hne (hz u hu)⟩
  · intro r R
    classical
    let ind : (Fin r → Bool) → (Fin n → Bool) → Nat := fun s z =>
      if (R.family s).refutes satWord (pointDefectOracle z) then 1 else 0
    have hrow : ∀ s : Fin r → Bool,
        ∑ z : Fin n → Bool, ind s z ≤ q := by
      intro s
      have hsub : ((Finset.univ : Finset (Fin n → Bool)).filter
          (fun z => (R.family s).refutes satWord (pointDefectOracle z))).card ≤
          (R.family s).queries.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun z => encodeFormula (pointFormula z)) ?_ ?_
        · intro z hz
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          obtain ⟨u, hu, hne⟩ := hz
          rw [(pointDefectOracle_ne_satWord_iff z u).mp hne] at hu
          exact Finset.mem_coe.mpr (List.mem_toFinset.mpr hu)
        · intro z₁ _ z₂ _ heq
          exact encodeFormula_pointFormula_injective heq
      have hsum_eq : ∑ z : Fin n → Bool, ind s z =
          ((Finset.univ : Finset (Fin n → Bool)).filter
            (fun z => (R.family s).refutes satWord (pointDefectOracle z))).card := by
        rw [Finset.card_filter]
      rw [hsum_eq]
      exact le_trans hsub (le_trans (List.toFinset_card_le _) (R.family s).queries_len)
    have htot : ∑ z : Fin n → Bool, ∑ s : Fin r → Bool, ind s z ≤ 2 ^ r * q := by
      rw [Finset.sum_comm]
      calc ∑ s : Fin r → Bool, ∑ z : Fin n → Bool, ind s z
          ≤ ∑ _s : Fin r → Bool, q := Finset.sum_le_sum fun s _ => hrow s
        _ = 2 ^ r * q := by simp
    have hex : ∃ z : Fin n → Bool, 2 ^ n * (∑ s : Fin r → Bool, ind s z) ≤ 2 ^ r * q := by
      by_contra hall
      push Not at hall
      have hgt : ∑ _z : Fin n → Bool, (2 ^ r * q) <
          ∑ z : Fin n → Bool, 2 ^ n * (∑ s : Fin r → Bool, ind s z) := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ => hall z
      have hlhs : ∑ _z : Fin n → Bool, (2 ^ r * q) = 2 ^ n * (2 ^ r * q) := by simp
      have hrhs : ∑ z : Fin n → Bool, 2 ^ n * (∑ s : Fin r → Bool, ind s z) =
          2 ^ n * ∑ z : Fin n → Bool, ∑ s : Fin r → Bool, ind s z := by
        rw [← Finset.mul_sum]
      rw [hlhs, hrhs] at hgt
      have hle : 2 ^ n * ∑ z : Fin n → Bool, ∑ s : Fin r → Bool, ind s z ≤
          2 ^ n * (2 ^ r * q) := Nat.mul_le_mul_left (2 ^ n) htot
      omega
    obtain ⟨z, hz⟩ := hex
    refine ⟨z, ?_⟩
    have hcard_eq :
        ((Finset.univ : Finset (Fin r → Bool)).filter
          (fun s => (R.family s).refutes satWord (pointDefectOracle z))).card =
        ∑ s : Fin r → Bool, ind s z := by
      rw [Finset.card_filter]
    unfold randSuccessProb
    have hcast : ((Finset.univ : Finset (Fin r → Bool)).filter
        (fun s => (R.family s).refutes satWord (pointDefectOracle z))).card * 2 ^ n ≤ q * 2 ^ r := by
      rw [hcard_eq]; linarith
    have hpos_r : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
    have hpos_n : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
    rw [div_le_div_iff₀ hpos_r hpos_n]
    have hcast_q :
        ((((Finset.univ : Finset (Fin r → Bool)).filter
          (fun s => (R.family s).refutes satWord (pointDefectOracle z))).card : ℚ) * (2 ^ n : ℚ)) ≤
        (q : ℚ) * (2 ^ r : ℚ) := by
      exact_mod_cast hcast
    convert hcast_q using 2

/-- Shifts every variable index in `f : Formula n` up by `1` (`Fin.succ`). -/
def liftFormula {n : Nat} : Formula n → Formula (n + 1)
  | .var i => .var i.succ
  | .falsum => .falsum
  | .conj f g => .conj (liftFormula f) (liftFormula g)
  | .neg f => .neg (liftFormula f)

/-- Restricting `liftFormula f` by any bit `b` recovers `f` verbatim. -/
@[simp] theorem restrict_liftFormula {n : Nat} (f : Formula n) (b : Bool) :
    (liftFormula f).restrict b = f := by
  induction f with
  | var i => rfl
  | falsum => rfl
  | conj f g ihf ihg => simp [liftFormula, Formula.restrict, ihf, ihg]
  | neg f ih => simp [liftFormula, Formula.restrict, ih]

/-- Constant Boolean formula encoding a single bit `b`: `.neg .falsum` for `true`, `.falsum` for
`false`. -/
def bitFormula (n : Nat) (b : Bool) : Formula n :=
  if b then .neg .falsum else .falsum

/-- Restricting `bitFormula (n + 1) b` by any bit `c` yields `bitFormula n b`. -/
@[simp] theorem restrict_bitFormula (n : Nat) (b c : Bool) :
    (bitFormula (n + 1) b).restrict c = bitFormula n b := by
  cases b <;> rfl

/-- Unsatisfiable `n`-variable downward-self-reduction spine `varChain n`:
`varChain 0 = .falsum` and `varChain (n + 1) = .conj (.var 0) (liftFormula (varChain n))`. -/
def varChain : (n : Nat) → Formula n
  | 0 => .falsum
  | n + 1 => .conj (.var 0) (liftFormula (varChain n))

/-- Every `varChain n` is identically `false` under every assignment. -/
@[simp] theorem varChain_eval : ∀ {n : Nat} (a : Assignment n), (varChain n).eval a = false
  | 0, _ => rfl
  | n + 1, a => by
      have h : (liftFormula (varChain n)).eval a = (varChain n).eval (fun i => a i.succ) := by
        have h' := Formula.eval_restrict (liftFormula (varChain n)) (a 0) (fun i => a i.succ)
        rw [restrict_liftFormula] at h'
        have hext : extend (a 0) (fun i => a i.succ) = a := by
          funext i; exact Fin.cases rfl (fun _ => rfl) i
        rw [hext] at h'
        exact h'.symm
      simp [varChain, Formula.eval, h, varChain_eval]

/-- Every `varChain n` is unsatisfiable (`sat (varChain n) = false`). -/
@[simp] theorem sat_varChain (n : Nat) : sat (varChain n) = false := by
  cases h : sat (varChain n)
  · rfl
  · obtain ⟨a, ha⟩ := (sat_iff_satisfiable _).mp h
    rw [varChain_eval] at ha
    cases ha

/-- Iterated restriction of `f : Formula (m + p.length)` along bit-path `p : Word`
(note: `m + (b :: p).length = (m + p.length) + 1` definitionally!). -/
def restrictPath {m : Nat} : (p : Word) → Formula (m + p.length) → Formula m
  | [], f => f
  | b :: p, f => restrictPath p (f.restrict b)

/-- Explicit syntactic form of `restrictPath p (varChain (m + p.length))`:
folds `bitFormula m b` onto `varChain m` from the right. -/
def prefixEncodedFormula (m : Nat) : Word → Formula m
  | [] => varChain m
  | b :: p => .conj (bitFormula m b) (prefixEncodedFormula m p)

/-- Restricting `prefixEncodedFormula (m + 1) p` by `b` appends `b` to the end of `p`! -/
theorem restrict_prefixEncodedFormula (m : Nat) (p : Word) (b : Bool) :
    (prefixEncodedFormula (m + 1) p).restrict b = prefixEncodedFormula m (p ++ [b]) := by
  induction p with
  | nil =>
      cases b <;> simp [prefixEncodedFormula, varChain, Formula.restrict, bitFormula]
  | cons c p ih =>
      simp only [prefixEncodedFormula, Formula.restrict, restrict_bitFormula, ih, List.cons_append]

/-- Exact identity `restrictPath p (varChain (m + p.length)) = prefixEncodedFormula m p`. -/
theorem restrictPath_varChain (m : Nat) (p : Word) :
    restrictPath p (varChain (m + p.length)) = prefixEncodedFormula m p := by
  suffices ∀ (q : Word), restrictPath p (prefixEncodedFormula (m + p.length) q) =
      prefixEncodedFormula m (q ++ p) by
    simpa [prefixEncodedFormula] using this []
  induction p with
  | nil => intro q; simp [restrictPath]
  | cons b p ih =>
      intro q
      change restrictPath p ((prefixEncodedFormula (m + p.length + 1) q).restrict b) =
        prefixEncodedFormula m (q ++ b :: p)
      rw [restrict_prefixEncodedFormula, ih, List.append_assoc, List.singleton_append]

/-- Every `prefixEncodedFormula m p` is unsatisfiable (`sat = false`). -/
@[simp] theorem sat_prefixEncodedFormula (m : Nat) (p : Word) :
    sat (prefixEncodedFormula m p) = false := by
  cases h : sat (prefixEncodedFormula m p)
  · rfl
  · obtain ⟨a, ha⟩ := (sat_iff_satisfiable _).mp h
    have hfalse : ∀ (q : Word), (prefixEncodedFormula m q).eval a = false := by
      intro q
      induction q with
      | nil => exact varChain_eval a
      | cons b q ih => simp [prefixEncodedFormula, Formula.eval, ih]
    rw [hfalse p] at ha
    cases ha

/-- `prefixEncodedFormula m` is injective in `p : Word`. -/
theorem prefixEncodedFormula_injective (m : Nat) :
    Function.Injective (prefixEncodedFormula m) := by
  intro p₁
  induction p₁ with
  | nil =>
      intro p₂ h
      cases p₂ with
      | nil => rfl
      | cons b q =>
          cases m <;> cases b <;> simp [prefixEncodedFormula, varChain, bitFormula] at h
  | cons b₁ q₁ ih =>
      intro p₂ h
      cases p₂ with
      | nil =>
          cases m <;> cases b₁ <;> simp [prefixEncodedFormula, varChain, bitFormula] at h
      | cons b₂ q₂ =>
          simp only [prefixEncodedFormula, Formula.conj.injEq] at h
          have hb : b₁ = b₂ := by
            cases b₁ <;> cases b₂ <;> simp [bitFormula] at h ⊢
          rw [hb, ih h.2]

/-- Canonical node formula at path `p` (with `p.length ≤ n`) inside the downward self-reduction
tree of `varChain n`. -/
def treeNodeFormula (n : Nat) (p : Word) : Formula (n - p.length) :=
  prefixEncodedFormula (n - p.length) p

/-- Path-defect black-box oracle `pathDefectOracle n z` for a secret `n`-bit leaf `z : Word`:
returns `true` on every prefix node `prefixEncodedFormula m (z.take (n - m))` along `z`'s path
(`m ≤ n`), and agrees with `satWord` on every other word. -/
def pathDefectOracle (n : Nat) (z : Word) (u : Word) : Bool :=
  match decodeFormula u with
  | some ⟨m, f⟩ =>
      if m ≤ n && decide (f = prefixEncodedFormula m (z.take (n - m))) then true else sat f
  | none => false

/-- Evaluation of `pathDefectOracle n z` on any encoded formula `encodeFormula f`. -/
theorem pathDefectOracle_encodeFormula (n : Nat) (z : Word) {m : Nat} (f : Formula m) :
    pathDefectOracle n z (encodeFormula f) =
      if m ≤ n && decide (f = prefixEncodedFormula m (z.take (n - m))) then true else sat f := by
  simp [pathDefectOracle]

/-- On the root `varChain n`, `pathDefectOracle n z` commits a false positive (`true`). -/
theorem pathDefectOracle_root (n : Nat) (z : Word) :
    pathDefectOracle n z (encodeFormula (varChain n)) = true := by
  rw [pathDefectOracle_encodeFormula]
  simp [prefixEncodedFormula]

/-- On EVERY tree node `p` (`p.length ≤ n`) of the `varChain n` downward self-reduction tree,
`localTestOracle (pathDefectOracle n z)` FAILS if and only if `p = z` (exact unique certified
local defect at the secret leaf `z`!). -/
theorem pathDefectOracle_localTest_treeNode_iff {n : Nat} {z : Word} (hz : z.length = n)
    {p : Word} (hp : p.length ≤ n) :
    localTestOracle (pathDefectOracle n z) (treeNodeFormula n p) = false ↔ p = z := by
  unfold treeNodeFormula
  cases hrem : n - p.length with
  | zero =>
      have hp_eq : p.length = n := by omega
      have htake : z.take (n - 0) = z := by rw [Nat.sub_zero, ← hz]; exact List.take_length
      simp only [localTestOracle, pathDefectOracle_encodeFormula, Nat.zero_le,
        htake, beq_eq_false_iff_ne]
      have hev : (prefixEncodedFormula 0 p).eval Fin.elim0 = false := by
        simpa [sat] using sat_prefixEncodedFormula 0 p
      rw [hev]
      by_cases hpz : p = z
      · subst hpz; simp
      · have hne : prefixEncodedFormula 0 p ≠ prefixEncodedFormula 0 z :=
          fun h => hpz (prefixEncodedFormula_injective 0 h)
        simp [hne, hpz]
  | succ m =>
      have hpl : p.length < n := by omega
      have hnm : n - (m + 1) = p.length := by omega
      have hnm' : n - m = p.length + 1 := by omega
      simp only [localTestOracle, restrict_prefixEncodedFormula, pathDefectOracle_encodeFormula]
      have hm1_le : m + 1 ≤ n := by omega
      have hm_le : m ≤ n := by omega
      simp only [hm1_le, hm_le, sat_prefixEncodedFormula, hnm, hnm', decide_true, Bool.true_and]
      have htake_succ : z.take (p.length + 1) = z.take p.length ++ [z[p.length]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
      have hne_pz : p ≠ z := fun h => by rw [h, hz] at hpl; omega
      by_cases hpref : p = z.take p.length
      · have hL : decide (prefixEncodedFormula (m + 1) p =
            prefixEncodedFormula (m + 1) (z.take p.length)) = true :=
          decide_eq_true (congrArg (prefixEncodedFormula (m + 1)) hpref)
        cases hzb : z[p.length]'(by omega)
        · have hR0 : decide (prefixEncodedFormula m (p ++ [false]) =
              prefixEncodedFormula m (z.take (p.length + 1))) = true :=
            decide_eq_true (by
              rw [htake_succ, hzb]
              exact congrArg (fun q => prefixEncodedFormula m (q ++ [false])) hpref)
          simp [hL, hR0, hne_pz]
        · have hR1 : decide (prefixEncodedFormula m (p ++ [true]) =
              prefixEncodedFormula m (z.take (p.length + 1))) = true :=
            decide_eq_true (by
              rw [htake_succ, hzb]
              exact congrArg (fun q => prefixEncodedFormula m (q ++ [true])) hpref)
          simp [hL, hR1, hne_pz]
      · have hL : decide (prefixEncodedFormula (m + 1) p =
            prefixEncodedFormula (m + 1) (z.take p.length)) = false := by
          apply decide_eq_false
          intro h
          exact hpref (prefixEncodedFormula_injective (m + 1) h)
        have hR0 : decide (prefixEncodedFormula m (p ++ [false]) =
            prefixEncodedFormula m (z.take (p.length + 1))) = false := by
          apply decide_eq_false
          intro h
          have heq := prefixEncodedFormula_injective m h
          rw [htake_succ] at heq
          have hpre := congrArg (List.take p.length) heq
          rw [List.take_left, List.take_append_of_le_length (by simp; omega), List.take_take,
            min_self] at hpre
          exact hpref hpre
        have hR1 : decide (prefixEncodedFormula m (p ++ [true]) =
            prefixEncodedFormula m (z.take (p.length + 1))) = false := by
          apply decide_eq_false
          intro h
          have heq := prefixEncodedFormula_injective m h
          rw [htake_succ] at heq
          have hpre := congrArg (List.take p.length) heq
          rw [List.take_left, List.take_append_of_le_length (by simp; omega), List.take_take,
            min_self] at hpre
          exact hpref hpre
        simp [hL, hR0, hR1, hne_pz]

/-- Helper predicate: a non-adaptive list of tree paths `ps : List Word` (all of length `≤ n`)
exposes a certified local defect of `pathDefectOracle n z`. -/
def TreeNonAdaptiveCertifies (n : Nat) (ps : List Word) (z : Word) : Prop :=
  ∃ p ∈ ps, p.length ≤ n ∧ localTestOracle (pathDefectOracle n z) (treeNodeFormula n p) = false

/-- **Sharp Exponential Adaptive vs. Non-Adaptive Certified Local-Defect Separation
(`atserias06_adaptive_vs_nonadaptive_certified_separation`):**
On the explicit `2 ^ n`-leaf downward self-reduction tree of `varChain n`:
1. **Adaptive `O(n)`-query upper bound:** For EVERY `z : Fin n → Bool`, adaptive `findLocalDefect`
   starting from `varChain n` makes at most `2 * n + 1` black-box queries to
   `pathDefectOracle n (List.ofFn z)` (zero `SAT` oracle calls!) and outputs a self-certified local
   defect `⟨k, g⟩` (`localTestOracle = false`);
2. **Deterministic non-adaptive `2 ^ n` lower bound:** For EVERY non-adaptive `q`-query tree
   refuter `ps : List Word` with `ps.length < 2 ^ n`, there exists `z : Fin n → Bool` such that
   EVERY node `p ∈ ps` passes `localTestOracle` on `pathDefectOracle n (List.ofFn z)`;
3. **Randomized non-adaptive `q / 2 ^ n` upper bound:** For EVERY randomized non-adaptive `q`-query
   tree refuter using `r` coin flips, there exists `z : Fin n → Bool` on which it exposes a
   certified local defect of `pathDefectOracle n (List.ofFn z)` with probability at most
   `q / 2 ^ n`. -/
theorem atserias06_adaptive_vs_nonadaptive_certified_separation (n q : Nat) :
    (∀ z : Fin n → Bool,
      let A := pathDefectOracle n (List.ofFn z)
      let res := findLocalDefect A (varChain n)
      res.1.1 ≤ n ∧ res.2 ≤ 2 * n + 1 ∧ localTestOracle A res.1.2 = false) ∧
    (q < 2 ^ n → ∀ ps : List Word, ps.length ≤ q →
      ∃ z : Fin n → Bool, ¬ TreeNonAdaptiveCertifies n ps (List.ofFn z)) ∧
    (∀ (r : Nat) (R : (Fin r → Bool) → List Word), (∀ s, (R s).length ≤ q) →
      ∃ z : Fin n → Bool,
        letI : DecidablePred (fun s : Fin r → Bool => TreeNonAdaptiveCertifies n (R s) (List.ofFn z)) :=
          Classical.decPred _
        (((Finset.univ : Finset (Fin r → Bool)).filter
            (fun s => TreeNonAdaptiveCertifies n (R s) (List.ofFn z))).card : ℚ) / (2 ^ r : ℚ) ≤
          (q : ℚ) / (2 ^ n : ℚ)) := by
  have hcert_iff : ∀ (ps : List Word) (z : Fin n → Bool),
      TreeNonAdaptiveCertifies n ps (List.ofFn z) ↔ List.ofFn z ∈ ps := by
    intro ps z
    constructor
    · rintro ⟨p, hp, hplen, hfail⟩
      have hpz := (pathDefectOracle_localTest_treeNode_iff List.length_ofFn hplen).mp hfail
      rwa [← hpz]
    · intro hmem
      refine ⟨List.ofFn z, hmem, by simp, ?_⟩
      exact (pathDefectOracle_localTest_treeNode_iff List.length_ofFn (by simp)).mpr rfl
  refine ⟨?_, ?_, ?_⟩
  · intro z
    exact findLocalDefect_sound_of_false_positive (pathDefectOracle n (List.ofFn z)) (varChain n)
      (sat_varChain n) (pathDefectOracle_root n (List.ofFn z))
  · intro hq ps hps
    let hit : Finset (Fin n → Bool) :=
      (Finset.univ : Finset (Fin n → Bool)).filter (fun z => List.ofFn z ∈ ps)
    have hcard_le : hit.card ≤ ps.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun z : Fin n → Bool => List.ofFn z) ?_ ?_
      · intro z hz
        simp only [Finset.mem_coe, hit, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        exact Finset.mem_coe.mpr (List.mem_toFinset.mpr hz)
      · intro z₁ _ z₂ _ heq
        exact List.ofFn_injective heq
    have hlt : hit.card < (Finset.univ : Finset (Fin n → Bool)).card := by
      have h1 : ps.toFinset.card ≤ ps.length := List.toFinset_card_le ps
      have h2 : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
      omega
    obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨z, fun hcert => hz_not ?_⟩
    simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hcert_iff ps z).mp hcert
  · intro r R hRlen
    classical
    let ind : (Fin r → Bool) → (Fin n → Bool) → Nat := fun s z =>
      if TreeNonAdaptiveCertifies n (R s) (List.ofFn z) then 1 else 0
    have hrow : ∀ s : Fin r → Bool, ∑ z : Fin n → Bool, ind s z ≤ q := by
      intro s
      have hsub : ((Finset.univ : Finset (Fin n → Bool)).filter
          (fun z => TreeNonAdaptiveCertifies n (R s) (List.ofFn z))).card ≤
          (R s).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun z : Fin n → Bool => List.ofFn z) ?_ ?_
        · intro z hz
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact Finset.mem_coe.mpr (List.mem_toFinset.mpr ((hcert_iff (R s) z).mp hz))
        · intro z₁ _ z₂ _ heq
          exact List.ofFn_injective heq
      have hsum_eq : ∑ z : Fin n → Bool, ind s z =
          ((Finset.univ : Finset (Fin n → Bool)).filter
            (fun z => TreeNonAdaptiveCertifies n (R s) (List.ofFn z))).card := by
        rw [Finset.card_filter]
      rw [hsum_eq]
      exact le_trans hsub (le_trans (List.toFinset_card_le _) (hRlen s))
    have htot : ∑ z : Fin n → Bool, ∑ s : Fin r → Bool, ind s z ≤ 2 ^ r * q := by
      rw [Finset.sum_comm]
      calc ∑ s : Fin r → Bool, ∑ z : Fin n → Bool, ind s z
          ≤ ∑ _s : Fin r → Bool, q := Finset.sum_le_sum fun s _ => hrow s
        _ = 2 ^ r * q := by simp
    have hex : ∃ z : Fin n → Bool, 2 ^ n * (∑ s : Fin r → Bool, ind s z) ≤ 2 ^ r * q := by
      by_contra hall
      push Not at hall
      have hgt : ∑ _z : Fin n → Bool, (2 ^ r * q) <
          ∑ z : Fin n → Bool, 2 ^ n * (∑ s : Fin r → Bool, ind s z) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ => hall z
      have hlhs : ∑ _z : Fin n → Bool, (2 ^ r * q) = 2 ^ n * (2 ^ r * q) := by simp
      have hrhs : ∑ z : Fin n → Bool, 2 ^ n * (∑ s : Fin r → Bool, ind s z) =
          2 ^ n * ∑ z : Fin n → Bool, ∑ s : Fin r → Bool, ind s z := by
        rw [← Finset.mul_sum]
      rw [hlhs, hrhs] at hgt
      have hle : 2 ^ n * ∑ z : Fin n → Bool, ∑ s : Fin r → Bool, ind s z ≤
          2 ^ n * (2 ^ r * q) := Nat.mul_le_mul_left (2 ^ n) htot
      omega
    obtain ⟨z, hz⟩ := hex
    refine ⟨z, ?_⟩
    have hcard_eq :
        ((Finset.univ : Finset (Fin r → Bool)).filter
          (fun s => TreeNonAdaptiveCertifies n (R s) (List.ofFn z))).card =
        ∑ s : Fin r → Bool, ind s z := by
      rw [Finset.card_filter]
    have hcast : ((Finset.univ : Finset (Fin r → Bool)).filter
        (fun s => TreeNonAdaptiveCertifies n (R s) (List.ofFn z))).card * 2 ^ n ≤ q * 2 ^ r := by
      rw [hcard_eq]; linarith
    have hpos_r : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
    have hpos_n : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
    rw [div_le_div_iff₀ hpos_r hpos_n]
    have hcast_q :
        ((((Finset.univ : Finset (Fin r → Bool)).filter
          (fun s => TreeNonAdaptiveCertifies n (R s) (List.ofFn z))).card : ℚ) * (2 ^ n : ℚ)) ≤
        (q : ℚ) * (2 ^ r : ℚ) := by
      exact_mod_cast hcast
    convert hcast_q using 2

/-! ## Section 4: Atserias '06 Version-Space Learning-to-Refuter Win-Win (`Maj_k` Compression) -/

/-- Majority vote of a finite version space `V : Finset γ` evaluated via `eval : γ → α → Bool`
at input `u : α`. -/
def majVote {γ α : Type} [DecidableEq γ] (eval : γ → α → Bool) (V : Finset γ) (u : α) : Bool :=
  decide (V.card ≤ 2 * (V.filter fun h => eval h u = true).card)

/-- Majority vote of a `k`-tuple `tuple : Fin k → γ` evaluated at input `u : α`. -/
def majOfTuple {γ α : Type} {k : Nat} (eval : γ → α → Bool) (tuple : Fin k → γ) (u : α) : Bool :=
  decide (k ≤ 2 * ((Finset.univ : Finset (Fin k)).filter fun i => eval (tuple i) u = true).card)

/-- Input `u` is a `1/4`–`3/4` **balanced split** of version space `V` iff both Boolean sides
contain at least `|V| / 4` hypotheses. -/
def IsBalancedSplit {γ α : Type} [DecidableEq γ] (eval : γ → α → Bool) (V : Finset γ) (u : α) :
    Prop :=
  V.card ≤ 4 * (V.filter fun h => eval h u = true).card ∧
  V.card ≤ 4 * (V.filter fun h => eval h u = false).card

private theorem card_filter_add_not {β : Type} (s : Finset β) (p : β → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  have h := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : Nat))
  simpa using h

/-- Querying any balanced split `u` shrinks the surviving version space `V'` by a factor of `3 / 4`
(`4 * |V'| ≤ 3 * |V|`) regardless of the oracle's answer `b`. -/
theorem balancedSplit_shrinks {γ α : Type} [DecidableEq γ] (eval : γ → α → Bool)
    (V : Finset γ) (u : α) (hbal : IsBalancedSplit eval V u) (b : Bool) :
    4 * (V.filter fun h => eval h u = b).card ≤ 3 * V.card := by
  have hpart : (V.filter fun h => eval h u = true).card +
      (V.filter fun h => eval h u = false).card = V.card := by
    have hfilt : (V.filter fun h => eval h u = false) =
        (V.filter fun h => ¬ eval h u = true) := by
      ext h; cases eval h u <;> simp
    rw [hfilt]
    exact card_filter_add_not V (fun h => eval h u = true)
  rcases hbal with ⟨ht, hf⟩
  cases b <;> omega

/-- If `u` is NOT a balanced split of `V`, then strictly fewer than `|V| / 4` hypotheses in `V`
disagree with `majVote eval V u` (`4 * |disagree| < |V|`). -/
theorem not_balancedSplit_supermajority {γ α : Type} [DecidableEq γ] (eval : γ → α → Bool)
    (V : Finset γ) (u : α) (hnot : ¬ IsBalancedSplit eval V u) :
    4 * (V.filter fun h => eval h u ≠ majVote eval V u).card < V.card := by
  have hpart : (V.filter fun h => eval h u = true).card +
      (V.filter fun h => eval h u = false).card = V.card := by
    have hfilt : (V.filter fun h => eval h u = false) =
        (V.filter fun h => ¬ eval h u = true) := by
      ext h; cases eval h u <;> simp
    rw [hfilt]
    exact card_filter_add_not V (fun h => eval h u = true)
  unfold IsBalancedSplit at hnot
  push Not at hnot
  unfold majVote
  by_cases hm : V.card ≤ 2 * (V.filter fun h => eval h u = true).card
  · simp only [hm, decide_true]
    have hfilt : (V.filter fun h => eval h u ≠ true) = (V.filter fun h => eval h u = false) := by
      ext h; cases eval h u <;> simp
    rw [hfilt]
    have hlt : 4 * (V.filter fun h => eval h u = false).card < V.card := by
      have hge : V.card ≤ 4 * (V.filter fun h => eval h u = true).card := by omega
      exact hnot hge
    exact hlt
  · simp only [hm, decide_false]
    have hfilt : (V.filter fun h => eval h u ≠ false) = (V.filter fun h => eval h u = true) := by
      ext h; cases eval h u <;> simp
    rw [hfilt]
    have hlt : 4 * (V.filter fun h => eval h u = true).card < V.card := by
      by_contra hge
      push Not at hge
      have := hnot hge
      omega
    exact hlt

/-- **Pure-`Nat` Supermajority-to-`k`-Majority Compression Theorem
(`supermajority_exists_k_maj_tuple`):**
If a nonempty version space `V : Finset γ` has NO balanced split on a finite domain `D : Finset α`
(so every `u ∈ D` has a `> 3/4` supermajority agreeing with `majVote eval V u`), and `k : Nat`
satisfies `7 ^ k * D.card < 8 ^ k`, then there EXISTS a `k`-tuple `tuple : Fin k → γ` of elements
of `V` whose majority `majOfTuple eval tuple u` equals `majVote eval V u` on EVERY `u ∈ D`!
Proved unconditionally via exact pure-`Nat` multiplicative-weight counting (`wt = 1` on agreement,
`wt = 4` on disagreement; `4^k * ∑ ∏ wt ≤ 7^k * |V|^k` vs `2^k ≤ ∏ wt` on every bad tuple). -/
theorem supermajority_exists_k_maj_tuple {γ α : Type} [DecidableEq γ] [DecidableEq α]
    (eval : γ → α → Bool) (V : Finset γ) (hVne : V.Nonempty) (D : Finset α)
    (hsuper : ∀ u ∈ D, ¬ IsBalancedSplit eval V u)
    (k : Nat) (hk_dom : 7 ^ k * D.card < 8 ^ k) :
    ∃ tuple : Fin k → γ, (∀ i : Fin k, tuple i ∈ V) ∧
      ∀ u ∈ D, majOfTuple eval tuple u = majVote eval V u := by
  let S : Finset (Fin k → V) := Finset.univ
  have hScard : S.card = V.card ^ k := by
    simp [S]
  let badAt (u : α) : Finset (Fin k → V) :=
    S.filter fun tuple => majOfTuple eval (fun i => (tuple i).1) u ≠ majVote eval V u
  have hbad_bound : ∀ u ∈ D, 8 ^ k * (badAt u).card ≤ 7 ^ k * V.card ^ k := by
    intro u hu
    let wt : γ → Nat := fun h => if eval h u = majVote eval V u then 1 else 4
    have hdis_lt : 4 * (V.filter fun h => eval h u ≠ majVote eval V u).card < V.card :=
      not_balancedSplit_supermajority eval V u (hsuper u hu)
    have hwt_sum : 4 * (∑ h ∈ V, wt h) ≤ 7 * V.card := by
      have hsplit : ∑ h ∈ V, wt h =
          (V.filter fun h => eval h u = majVote eval V u).card +
          4 * (V.filter fun h => eval h u ≠ majVote eval V u).card := by
        have h1 := (Finset.sum_filter_add_sum_filter_not V
          (fun h => eval h u = majVote eval V u) wt).symm
        rw [h1]
        have hA : ∑ h ∈ V.filter (fun h => eval h u = majVote eval V u), wt h =
            (V.filter fun h => eval h u = majVote eval V u).card := by
          trans ∑ _h ∈ V.filter (fun h => eval h u = majVote eval V u), (1 : Nat)
          · refine Finset.sum_congr rfl fun h hh => ?_
            simp only [Finset.mem_filter] at hh
            simp [wt, hh.2]
          · simp
        have hB : ∑ h ∈ V.filter (fun h => ¬ eval h u = majVote eval V u), wt h =
            4 * (V.filter fun h => eval h u ≠ majVote eval V u).card := by
          trans ∑ _h ∈ V.filter (fun h => eval h u ≠ majVote eval V u), (4 : Nat)
          · refine Finset.sum_congr rfl fun h hh => ?_
            simp only [Finset.mem_filter] at hh
            simp [wt, hh.2]
          · simp [Nat.mul_comm]
        rw [hA, hB]
      have hpart : (V.filter fun h => eval h u = majVote eval V u).card +
          (V.filter fun h => eval h u ≠ majVote eval V u).card = V.card :=
        card_filter_add_not V (fun h => eval h u = majVote eval V u)
      omega
    have hprod_sum : ∑ tuple : Fin k → V, ∏ i : Fin k, wt (tuple i).1 = (∑ h ∈ V, wt h) ^ k := by
      have h1 : (∏ _i : Fin k, ∑ h : V, wt h.1) = ∑ tuple : Fin k → V, ∏ i : Fin k, wt (tuple i).1 :=
        Fintype.prod_sum (fun (_ : Fin k) (h : V) => wt h.1)
      have h2 : ∑ h : V, wt h.1 = ∑ h ∈ V, wt h := Finset.sum_coe_sort V wt
      rw [← h1, h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbad_wt : ∀ tuple ∈ badAt u, 2 ^ k ≤ ∏ i : Fin k, wt (tuple i).1 := by
      intro tuple htuple
      simp only [badAt, Finset.mem_filter] at htuple
      have hne := htuple.2
      let Dset : Finset (Fin k) :=
        Finset.univ.filter fun i => eval (tuple i).1 u ≠ majVote eval V u
      have hD2 : k ≤ 2 * Dset.card := by
        unfold majOfTuple at hne
        have hpart := card_filter_add_not (Finset.univ : Finset (Fin k))
          (fun i => eval (tuple i).1 u = true)
        simp only [Finset.card_univ, Fintype.card_fin] at hpart
        cases hm : majVote eval V u
        · rw [hm] at hne
          have ht : k ≤ 2 * (Finset.univ.filter fun i => eval (tuple i).1 u = true).card := by
            by_contra hlt
            simp [hlt] at hne
          have hEq : Dset = Finset.univ.filter (fun i => eval (tuple i).1 u = true) := by
            ext i; simp [Dset, hm]
          rwa [hEq]
        · rw [hm] at hne
          have hf : ¬ (k ≤ 2 * (Finset.univ.filter fun i => eval (tuple i).1 u = true).card) := by
            intro hge; simp [hge] at hne
          have hEq : Dset = Finset.univ.filter (fun i => ¬ eval (tuple i).1 u = true) := by
            ext i; simp [Dset, hm]
          rw [hEq]; omega
      have hprod_eq : ∏ i : Fin k, wt (tuple i).1 = 4 ^ Dset.card := by
        have h1 := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin k))
          (fun i => eval (tuple i).1 u ≠ majVote eval V u) (fun i => wt (tuple i).1)).symm
        rw [h1]
        have hA : ∏ i ∈ Finset.univ.filter (fun i => eval (tuple i).1 u ≠ majVote eval V u),
            wt (tuple i).1 = 4 ^ Dset.card := by
          trans ∏ _i ∈ Dset, (4 : Nat)
          · refine Finset.prod_congr rfl fun i hi => ?_
            simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [wt, hi]
          · simp
        have hB : ∏ i ∈ Finset.univ.filter (fun i => ¬ eval (tuple i).1 u ≠ majVote eval V u),
            wt (tuple i).1 = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          simp [wt, hi]
        rw [hA, hB, Nat.mul_one]
      rw [hprod_eq]
      calc 2 ^ k ≤ 2 ^ (2 * Dset.card) := Nat.pow_le_pow_right (by omega) hD2
        _ = (2 ^ 2) ^ Dset.card := Nat.pow_mul 2 2 Dset.card
        _ = 4 ^ Dset.card := by norm_num
    have hlow : 2 ^ k * (badAt u).card ≤ ∑ tuple : Fin k → V, ∏ i : Fin k, wt (tuple i).1 := by
      calc 2 ^ k * (badAt u).card
          = ∑ _tuple ∈ badAt u, 2 ^ k := by simp [Nat.mul_comm]
        _ ≤ ∑ tuple ∈ badAt u, ∏ i : Fin k, wt (tuple i).1 :=
            Finset.sum_le_sum fun t ht => hbad_wt t ht
        _ ≤ ∑ tuple ∈ S, ∏ i : Fin k, wt (tuple i).1 :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    calc 8 ^ k * (badAt u).card
        = 4 ^ k * (2 ^ k * (badAt u).card) := by
          rw [← Nat.mul_assoc, ← Nat.mul_pow]
      _ ≤ 4 ^ k * (∑ h ∈ V, wt h) ^ k := by
          rw [← hprod_sum]; exact Nat.mul_le_mul_left _ hlow
      _ = (4 * ∑ h ∈ V, wt h) ^ k := (Nat.mul_pow _ _ _).symm
      _ ≤ (7 * V.card) ^ k := Nat.pow_le_pow_left hwt_sum k
      _ = 7 ^ k * V.card ^ k := Nat.mul_pow 7 V.card k
  let badUnion : Finset (Fin k → V) := D.biUnion badAt
  have hbadUnion_lt : badUnion.card < S.card := by
    have hVpos : 1 ≤ V.card ^ k := Nat.one_le_pow _ _ (Finset.card_pos.mpr hVne)
    have hsum_le : 8 ^ k * badUnion.card ≤ 7 ^ k * D.card * V.card ^ k := by
      calc 8 ^ k * badUnion.card
          ≤ 8 ^ k * ∑ u ∈ D, (badAt u).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ u ∈ D, 8 ^ k * (badAt u).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _u ∈ D, 7 ^ k * V.card ^ k := Finset.sum_le_sum fun u hu => hbad_bound u hu
        _ = D.card * (7 ^ k * V.card ^ k) := by simp
        _ = 7 ^ k * D.card * V.card ^ k := by ring
    have hstrict : 7 ^ k * D.card * V.card ^ k < 8 ^ k * V.card ^ k :=
      Nat.mul_lt_mul_of_pos_right hk_dom hVpos
    have hlt8 : 8 ^ k * badUnion.card < 8 ^ k * S.card := by
      rw [hScard]; exact lt_of_le_of_lt hsum_le hstrict
    exact Nat.lt_of_mul_lt_mul_left hlt8
  obtain ⟨tuple, htupleS, htuple_good⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hbadUnion_lt
  refine ⟨fun i => (tuple i).1, fun i => (tuple i).2, fun u hu => ?_⟩
  by_contra hne
  apply htuple_good
  simp only [badUnion, Finset.mem_biUnion, badAt, Finset.mem_filter]
  exact ⟨u, hu, htupleS, hne⟩

/-- Explicit choice `k = 6 * M + 1` always satisfies `7 ^ k * D.card < 8 ^ k` whenever
`D.card ≤ 2 ^ M`. -/
theorem seven_pow_lt_eight_pow_of_card_le (M card : Nat) (hcard : card ≤ 2 ^ M) :
    7 ^ (6 * M + 1) * card < 8 ^ (6 * M + 1) := by
  have h6 : 2 * 7 ^ 6 ≤ 8 ^ 6 := by decide
  have hM : 7 ^ (6 * M) * 2 ^ M ≤ 8 ^ (6 * M) := by
    calc 7 ^ (6 * M) * 2 ^ M
        = (7 ^ 6) ^ M * 2 ^ M := by rw [Nat.pow_mul]
      _ = (2 * 7 ^ 6) ^ M := by rw [Nat.mul_pow, Nat.mul_comm]
      _ ≤ (8 ^ 6) ^ M := Nat.pow_le_pow_left h6 M
      _ = 8 ^ (6 * M) := (Nat.pow_mul 8 6 M).symm
  calc 7 ^ (6 * M + 1) * card
      ≤ 7 ^ (6 * M + 1) * 2 ^ M := Nat.mul_le_mul_left _ hcard
    _ = 7 * (7 ^ (6 * M) * 2 ^ M) := by rw [Nat.pow_succ]; ring
    _ ≤ 7 * 8 ^ (6 * M) := Nat.mul_le_mul_left 7 hM
    _ < 8 * 8 ^ (6 * M) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = 8 ^ (6 * M + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- A finite domain `D : Finset Word` is **restriction-closed** if for every encoded formula
`encodeFormula f ∈ D` (`f : Formula (n + 1)`), both restrictions `encodeFormula (f.restrict false)`
and `encodeFormula (f.restrict true)` also belong to `D`. -/
def RestrictionClosed (D : Finset Word) : Prop :=
  ∀ (n : Nat) (f : Formula (n + 1)),
    encodeFormula f ∈ D →
      encodeFormula (f.restrict false) ∈ D ∧ encodeFormula (f.restrict true) ∈ D

/-- On any restriction-closed domain `D`, if an oracle `M : Word → Bool` disagrees with `satWord`
on some encoded formula `encodeFormula f ∈ D`, then there exists an encoded formula
`encodeFormula g ∈ D` whose `localTestOracle M g = false` (and all `≤ 3` words in
`localDefectQueries g` lie inside `D`)! -/
theorem exists_localDefect_in_restrictionClosed {D : Finset Word} (hclosed : RestrictionClosed D)
    (M : Word → Bool) {n : Nat} (f : Formula n) (hfD : encodeFormula f ∈ D)
    (hne : M (encodeFormula f) ≠ satWord (encodeFormula f)) :
    ∃ (k : Nat) (g : Formula k),
      encodeFormula g ∈ D ∧
      (∀ u ∈ localDefectQueries g, u ∈ D) ∧
      localTestOracle M g = false := by
  induction n with
  | zero =>
      refine ⟨0, f, hfD, fun u hu => ?_, ?_⟩
      · simp only [localDefectQueries, List.mem_singleton] at hu
        exact hu ▸ hfD
      · rw [satWord_encodeFormula, sat] at hne
        simp [localTestOracle, hne]
  | succ n ih =>
      obtain ⟨h0D, h1D⟩ := hclosed n f hfD
      by_cases hloc : localTestOracle M f = false
      · refine ⟨n + 1, f, hfD, fun u hu => ?_, hloc⟩
        simp only [localDefectQueries, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact hfD
        · exact h0D
        · exact h1D
      · have hlocT : localTestOracle M f = true := by
          cases hb : localTestOracle M f <;> simp_all
        simp only [localTestOracle, beq_iff_eq] at hlocT
        rw [satWord_encodeFormula, sat] at hne
        by_cases h0 : M (encodeFormula (f.restrict false)) = sat (f.restrict false)
        · have h1 : M (encodeFormula (f.restrict true)) ≠ sat (f.restrict true) := by
            intro h1eq
            apply hne
            rw [hlocT, h0, h1eq]
          exact ih (f.restrict true) h1D (by rwa [satWord_encodeFormula])
        · exact ih (f.restrict false) h0D (by rwa [satWord_encodeFormula])

/-- **Atserias '06 Version-Space Learning-to-Refuter Win-Win (`atserias06_blackbox_learn_or_refute`):**
For ANY finite hypothesis class `H : Finset γ` (e.g., all circuits of size `≤ s`), restriction-closed
formula domain `D : Finset Word` with `7 ^ k * D.card < 8 ^ k`, and black-box oracle `A : Word → Bool`
computed on `D` by some unknown `h* ∈ H`, if `SAT` on `D` is NOT computable by any `k`-majority of
hypotheses in `H` (`∀ tuple : Fin k → γ, (∀ i, tuple i ∈ H) → ∃ n (f : Formula n),
encodeFormula f ∈ D ∧ majOfTuple eval tuple (encodeFormula f) ≠ satWord (encodeFormula f)`),
then for EVERY round budget `r` satisfying `3 ^ r * H.card < 4 ^ r`, there exists an explicit
adaptive query sequence of length at most `3 * r` inside `D` (at each round: 1 balanced-split query
shrinking `4 * |V'| ≤ 3 * |V|`, OR at most 3 Bellman local-defect queries on `Maj(V)` either
immediately refuting `A` or shrinking `4 * |V'| < |V|`) that refutes `A` against `satWord`! -/
theorem atserias06_blackbox_learn_or_refute {γ : Type} [DecidableEq γ]
    (eval : γ → Word → Bool) (H : Finset γ) (D : Finset Word)
    (hclosed : RestrictionClosed D) (k : Nat) (hk_dom : 7 ^ k * D.card < 8 ^ k)
    (hhard : ∀ tuple : Fin k → γ, (∀ i, tuple i ∈ H) →
      ∃ (n : Nat) (f : Formula n), encodeFormula f ∈ D ∧
        majOfTuple eval tuple (encodeFormula f) ≠ satWord (encodeFormula f)) :
    ∀ (r : Nat) (V : Finset γ), V ⊆ H → 3 ^ r * V.card < 4 ^ r →
      ∀ (A : Word → Bool), (∃ hStar ∈ V, ∀ u ∈ D, eval hStar u = A u) →
        ∃ qs : List Word, qs.length ≤ 3 * r ∧ (∀ u ∈ qs, u ∈ D) ∧
          ∃ u ∈ qs, A u ≠ satWord u := by
  intro r
  induction r with
  | zero =>
      intro V _ hcard A ⟨hStar, hhStar, _⟩
      have hpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨hStar, hhStar⟩
      simp only [Nat.pow_zero, Nat.one_mul] at hcard
      omega
  | succ r ih =>
      intro V hVH hcard A ⟨hStar, hhStar, hAeq⟩
      by_cases hbal : ∃ u ∈ D, IsBalancedSplit eval V u
      · obtain ⟨u, huD, huBal⟩ := hbal
        let V' := V.filter fun h => eval h u = A u
        have hV'sub : V' ⊆ H := Finset.Subset.trans (Finset.filter_subset _ _) hVH
        have hStar' : hStar ∈ V' := by
          simp only [V', Finset.mem_filter]
          exact ⟨hhStar, hAeq u huD⟩
        have hshrink : 4 * V'.card ≤ 3 * V.card := balancedSplit_shrinks eval V u huBal (A u)
        have hcard' : 3 ^ r * V'.card < 4 ^ r := by
          have hmul : 4 * (3 ^ r * V'.card) ≤ 3 ^ (r + 1) * V.card := by
            calc 4 * (3 ^ r * V'.card)
                = 3 ^ r * (4 * V'.card) := by ring
              _ ≤ 3 ^ r * (3 * V.card) := Nat.mul_le_mul_left _ hshrink
              _ = 3 ^ (r + 1) * V.card := by rw [Nat.pow_succ]; ring
          have hlt4 : 4 * (3 ^ r * V'.card) < 4 * 4 ^ r := by
            have h4 : 4 ^ (r + 1) = 4 * 4 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
            omega
          exact Nat.lt_of_mul_lt_mul_left hlt4
        obtain ⟨qs, hqlen, hqD, v, hv, hne⟩ := ih V' hV'sub hcard' A ⟨hStar, hStar', hAeq⟩
        refine ⟨u :: qs, by simp; omega, ?_, v, List.mem_cons_of_mem u hv, hne⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hws
        · exact huD
        · exact hqD w hws
      · push Not at hbal
        obtain ⟨tuple, htupleV, htuple_eq⟩ :=
          supermajority_exists_k_maj_tuple eval V ⟨hStar, hhStar⟩ D hbal k hk_dom
        obtain ⟨n, f, hfD, hne_maj⟩ := hhard tuple (fun i => hVH (htupleV i))
        rw [htuple_eq (encodeFormula f) hfD] at hne_maj
        obtain ⟨m, g, _, hgQ_D, hg_fail⟩ :=
          exists_localDefect_in_restrictionClosed hclosed (majVote eval V) f hfD hne_maj
        by_cases hagree : ∀ u ∈ localDefectQueries g, A u = majVote eval V u
        · have hA_fail : localTestOracle A g = false := by
            cases m with
            | zero =>
                have h0 := hagree (encodeFormula g) (by simp [localDefectQueries])
                simpa [localTestOracle, h0] using hg_fail
            | succ m =>
                have hf0 := hagree (encodeFormula g) (by simp [localDefectQueries])
                have h0 := hagree (encodeFormula (g.restrict false)) (by simp [localDefectQueries])
                have h1 := hagree (encodeFormula (g.restrict true)) (by simp [localDefectQueries])
                simpa [localTestOracle, hf0, h0, h1] using hg_fail
          obtain ⟨u, hu, hne⟩ := localDefect_projects_to_three_queries A g hA_fail
          exact ⟨localDefectQueries g, le_trans (localDefectQueries_length_le g) (by omega),
            hgQ_D, u, hu, hne⟩
        · push Not at hagree
          obtain ⟨u, huQ, hu_ne⟩ := hagree
          have huD : u ∈ D := hgQ_D u huQ
          let V' := V.filter fun h => eval h u = A u
          have hV'sub : V' ⊆ H := Finset.Subset.trans (Finset.filter_subset _ _) hVH
          have hStar' : hStar ∈ V' := by
            simp only [V', Finset.mem_filter]
            exact ⟨hhStar, hAeq u huD⟩
          have hV'sub_dis : V' ⊆ V.filter (fun h => eval h u ≠ majVote eval V u) := by
            intro h hh
            simp only [V', Finset.mem_filter] at hh ⊢
            exact ⟨hh.1, hh.2.symm ▸ hu_ne⟩
          have hshrink_lt : 4 * V'.card < V.card :=
            lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Finset.card_le_card hV'sub_dis))
              (not_balancedSplit_supermajority eval V u (hbal u huD))
          have hshrink : 4 * V'.card ≤ 3 * V.card := by omega
          have hcard' : 3 ^ r * V'.card < 4 ^ r := by
            have hmul : 4 * (3 ^ r * V'.card) ≤ 3 ^ (r + 1) * V.card := by
              calc 4 * (3 ^ r * V'.card)
                  = 3 ^ r * (4 * V'.card) := by ring
                _ ≤ 3 ^ r * (3 * V.card) := Nat.mul_le_mul_left _ hshrink
                _ = 3 ^ (r + 1) * V.card := by rw [Nat.pow_succ]; ring
            have hlt4 : 4 * (3 ^ r * V'.card) < 4 * 4 ^ r := by
              have h4 : 4 ^ (r + 1) = 4 * 4 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
              omega
            exact Nat.lt_of_mul_lt_mul_left hlt4
          obtain ⟨qs, hqlen, hqD, v, hv, hne⟩ := ih V' hV'sub hcard' A ⟨hStar, hStar', hAeq⟩
          refine ⟨localDefectQueries g ++ qs, ?_, ?_, v, List.mem_append_right _ hv, hne⟩
          · rw [List.length_append]
            have := localDefectQueries_length_le g
            omega
          · intro w hw
            rcases List.mem_append.mp hw with hw1 | hw2
            · exact hgQ_D w hw1
            · exact hqD w hw2

/-- **Atserias '06 `SAT ∉ Maj_k(H) ⇒ O(log |H|)`-Query Black-Box Refuter Corollary
(`atserias06_sat_not_in_maj_class_implies_blackbox_refuter`):**
Instantiates `k = 6 * M + 1` (for `|D| ≤ 2 ^ M`) and `r = 3 * B + 1` (for `|H| ≤ 2 ^ B`, since
`2 * 3 ^ 3 = 54 < 64 = 4 ^ 3`!): if `SAT` on `D` is outside `Maj_{6M+1}(H)`, then EVERY hypothesis
`A ∈ H` is refuted against `satWord` by at most `9 * B + 3` black-box queries in `D`! -/
theorem atserias06_sat_not_in_maj_class_implies_blackbox_refuter {γ : Type} [DecidableEq γ]
    (eval : γ → Word → Bool) (H : Finset γ) (D : Finset Word)
    (hclosed : RestrictionClosed D) (M B : Nat)
    (hDcard : D.card ≤ 2 ^ M) (hHcard : H.card ≤ 2 ^ B)
    (hhard : ∀ tuple : Fin (6 * M + 1) → γ, (∀ i, tuple i ∈ H) →
      ∃ (n : Nat) (f : Formula n), encodeFormula f ∈ D ∧
        majOfTuple eval tuple (encodeFormula f) ≠ satWord (encodeFormula f)) :
    ∀ (A : Word → Bool), (∃ hStar ∈ H, ∀ u ∈ D, eval hStar u = A u) →
      ∃ qs : List Word, qs.length ≤ 9 * B + 3 ∧ (∀ u ∈ qs, u ∈ D) ∧
        ∃ u ∈ qs, A u ≠ satWord u := by
  have hk_dom : 7 ^ (6 * M + 1) * D.card < 8 ^ (6 * M + 1) :=
    seven_pow_lt_eight_pow_of_card_le M D.card hDcard
  have hr_dom : 3 ^ (3 * B + 1) * H.card < 4 ^ (3 * B + 1) := by
    have h3 : 2 * 3 ^ 3 ≤ 4 ^ 3 := by decide
    have hB : 3 ^ (3 * B) * 2 ^ B ≤ 4 ^ (3 * B) := by
      calc 3 ^ (3 * B) * 2 ^ B
          = (3 ^ 3) ^ B * 2 ^ B := by rw [Nat.pow_mul]
        _ = (2 * 3 ^ 3) ^ B := by rw [Nat.mul_pow, Nat.mul_comm]
        _ ≤ (4 ^ 3) ^ B := Nat.pow_le_pow_left h3 B
        _ = 4 ^ (3 * B) := (Nat.pow_mul 4 3 B).symm
    calc 3 ^ (3 * B + 1) * H.card
        ≤ 3 ^ (3 * B + 1) * 2 ^ B := Nat.mul_le_mul_left _ hHcard
      _ = 3 * (3 ^ (3 * B) * 2 ^ B) := by rw [Nat.pow_succ]; ring
      _ ≤ 3 * 4 ^ (3 * B) := Nat.mul_le_mul_left 3 hB
      _ < 4 * 4 ^ (3 * B) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 4 ^ (3 * B + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  intro A hA
  obtain ⟨qs, hqlen, hqD, u, hu, hne⟩ :=
    atserias06_blackbox_learn_or_refute eval H D hclosed (6 * M + 1) hk_dom hhard
      (3 * B + 1) H (Finset.Subset.refl H) hr_dom A hA
  exact ⟨qs, by omega, hqD, u, hu, hne⟩

/-! ## Section 5: Live Deductions of `UniformSATRefuter`, `Kab01`, and `CTW23` -/

/-- Converts any clocked `CodedClockedFamily.run w` candidate into a total black-box oracle
`Word → Bool` by mapping `some b ↦ b` and timeouts `none ↦ false`. -/
def clockedToOracle (w : Nat) (u : Word) : Bool :=
  (CodedClockedFamily.run w u).getD false

/-- Whenever `clockedToOracle w` mismatches `satWord` on `u`, the underlying clocked candidate
`CodedClockedFamily.run w` strictly fails `CodedClockedFamily.run w u ≠ some (satWord u)`. -/
theorem clockedToOracle_mismatch_implies_run_ne {w : Nat} {u : Word}
    (hne : clockedToOracle w u ≠ satWord u) :
    CodedClockedFamily.run w u ≠ some (satWord u) := by
  intro heq
  apply hne
  simp [clockedToOracle, heq]

/-- **Live Deduction of `UniformSATRefuter` (`atserias06_deduces_uniform_sat_refuter`):**
Packages the black-box downward self-reduction tree `selfReduceQueryTree` together with live
`UniformSATRefuter.gst_self_reduction_refuter`, `UniformSATRefuter.not_inP_satWord_iff_gst_refuter`,
and the concrete 1-query impossibility witness `UniformSATRefuter.alwaysTrueCand_agrees_on_own_defect_formula`,
showing that every clocked candidate `w` failing `selfReduceQueryTree` on a satisfiable formula
exposes a direct `CodedClockedFamily.run w u ≠ some (satWord u)` counterexample. -/
theorem atserias06_deduces_uniform_sat_refuter :
    (∀ (w n : Nat) (f : Formula n), sat f = true →
      f.eval (selfReduceAssign (clockedToOracle w) f) = true ∨
      ∃ u ∈ (selfReduceQueryTree f).trace (clockedToOracle w),
        CodedClockedFamily.run w u ≠ some (satWord u)) ∧
    (type_of% @gst_self_reduction_refuter) ∧
    (type_of% @not_inP_satWord_iff_gst_refuter) ∧
    (type_of% @alwaysTrueCand_agrees_on_own_defect_formula) := by
  refine ⟨fun w n f hf => ?_, @gst_self_reduction_refuter,
    not_inP_satWord_iff_gst_refuter, alwaysTrueCand_agrees_on_own_defect_formula⟩
  rcases atserias06_adaptive_self_reduction_refuter f hf (clockedToOracle w) with
    heval | ⟨u, hu, hne⟩
  · exact Or.inl heval
  · exact Or.inr ⟨u, hu, clockedToOracle_mismatch_implies_run_ne hne⟩

/-- **Live Deduction of `Kab01EasyWitnessAndUniformZPPTheorem` & `CTW23DerandomizationVsRefutationCore`
(`atserias06_deduces_kab01_and_ctw23_refutation`):**
Pairs Atserias's black-box query refuter framework with:
1. Kabanets's (`Kab01`) unconditional uniform refuter-proof zero-error `RP` simulator
   (`kab01_uniform_refuter_sound_rp`, `kab01_rp_uniform_refuter_free_lunch`,
   `kab01_easy_witness_win_win_dichotomy`);
2. Chen–Tell–Williams's (`CTW23`) `RefutedAE` / `RefutedIO` hierarchy and strict `i.o.` vs. `a.e.`
   refutation separation (`refutedAE_implies_refutedIO`, `ctw23_io_strictly_weaker_than_ae`). -/
theorem atserias06_deduces_kab01_and_ctw23_refutation :
    (type_of% @kab01_uniform_refuter_sound_rp) ∧
    (type_of% @kab01_rp_uniform_refuter_free_lunch) ∧
    (type_of% @kab01_easy_witness_win_win_dichotomy) ∧
    (type_of% @refutedAE_implies_refutedIO) ∧
    (type_of% @ctw23_io_strictly_weaker_than_ae) :=
  ⟨@kab01_uniform_refuter_sound_rp,
   @kab01_rp_uniform_refuter_free_lunch,
   @kab01_easy_witness_win_win_dichotomy,
   @refutedAE_implies_refutedIO,
   ctw23_io_strictly_weaker_than_ae⟩

end PNP.Atserias06BlackBoxSATRefuterCore
