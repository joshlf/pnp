/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ForrelationQuantumQueryCore
import PNP.RazTalAC0FourierTailCore
import PNP.OracleComplexityClasses

/-!
# Oracle Separation of `BQP` and `PH` (`PNP.RazTalOracleSeparationTheorem`)

This module completes the full unconditional proof of the Raz–Tal (*STOC 2019* / *J. ACM* 2022)
oracle separation `∃ A L, InBQPA A L ∧ ¬ InPHA A L`:

1. **Relativized Polynomial Hierarchy (`InSigmaPA`, `InPiPA`, `InPHA`) over Physical
   `OracleTapeMachine.evalCode`:**
   Defines alternating bounded-witness polynomial-time oracle predicates `evalAlternating` over
   the physical two-tape oracle Turing machine `PNP.OracleTapeMachine.evalCode` with
   self-delimiting witness pairing `PNP.OracleComplexityClasses.pairWord`. Directly proves live
   embeddings `inPA_imp_inSigmaPA_zero`, `inNPA_imp_inSigmaPA_one`, `inPA_imp_inPHA`, and
   `inNPA_imp_inPHA` from `PNP.OracleComplexityClasses.InPA` and `InNPA`.
2. **Charged Query-Locality & Furst–Saxe–Sipser / Yao `PH^A → AC⁰` Compilation:**
   Uses `OracleTapeMachine.machine_resources` to prove exact query-length locality
   (`evalCode_eq_of_oracle_agree_lt`, `evalAlternating_eq_of_oracle_agree_lt`), defines exact
   single-slice oracle patching `patchOracle A_bg n slice`, compiles fueled two-tape machine
   execution into bounded-depth decision trees (`compileRunDT`), and compiles arbitrary
   `Σ_k^{P, A}` computations on fixed input `x` into `AC0Formula (2 * 2^n)` (`compileAlternating`)
   of depth `≤ k`, bottom width `≤ c_t * (2^k * (|x| + b + 1) + 1)^d_t`, and gate count
   `≤ (2^(b + 1))^k` (`ph_oracle_machine_to_ac0`).
3. **Asymptotic Margin Lemma (`exists_large_stage_for_ph_machine`):**
   Establishes `exists_pow_lt_two_pow` purely in `Nat` and proves that for every fixed `PH`
   machine specification `(k, e, c_t, d_t, c_w, d_w)` and length barrier `n₀`, there exists a
   stage length `n ≥ max n₀ 2` where both the `AC⁰` switching-lemma condition
   `4 * (32 * r)^k ≤ 2 * 2^n` and the Forrelation promise-counterexample margin hold.
4. **Stage-by-Stage Diagonalization (`razTalOracle`, `razTalLang`):**
   Enumerates all `PH` specifications `PHSpec` via `Encodable.decode`, iteratively constructs
   query-isolated oracle stages `(B_m, A_m)` using `exists_forrelation_promise_counterexample`
   against `compileAlternating` and `zeroForrSlice` at non-stage lengths `n ≥ 2`, passes to the
   well-defined limit oracle `razTalOracle`, verifies that every slice `n ≥ 2` satisfies the
   Forrelation promise (`Φ ≥ ε(n)/8` or `|Φ| ≤ ε(n)/16`), and proves
   `razTalLang_not_inPHA : ¬ InPHA razTalOracle razTalLang`.
5. **Non-Vacuous Uniform Elementary-Gate `BQP^A` Upper Bound & Main Theorem:**
   Defines `ElemQuantumGate` (`{X, CNOT, CCNOT, H, cH0}` plus diagonal oracle phase queries) and
   `ElemQuantumCircuit` (initialized to `|x⟩ ⊗ |0^{a(|x|)}⟩`, measuring a single output qubit
   `outQubit`, with actual resource counts `numQubits`, `numQueries`, and `gateCount = gates.length`),
   defines `InBQPA` over `Primrec`-uniform length-indexed families `C : Nat → ElemQuantumCircuit`,
   proves three non-vacuity theorems (`inBQPA_nonvacuous_unary`, `inBQPA_nonvacuous`, and the
   non-uniform Shannon counting bound `elemQuantumCircuit_nonuniform_nonvacuous`), proves
   `razTalLang_inBQPA` via explicit parallel Forrelation + reversible unary-thermometer threshold
   circuits `razTalElemCircuit` (`O(n^4)` queries, `O(n^8)` qubits and elementary gates), and
   concludes `raz_tal_oracle_separation_bqp_not_in_ph : ∃ A L, InBQPA A L ∧ ¬ InPHA A L`.

## Scope Notes

- `InBQPA` is formalized via length-indexed, `Primrec`-uniform families of well-formed elementary
  quantum query circuits (`ElemQuantumCircuit`) over the finite universal real-orthogonal gate set
  `{X, CNOT, CCNOT, H, cH0}` plus diagonal oracle phase queries, initialized to
  `|x⟩ ⊗ |0^{a(|x|)}⟩` and measuring a single designated output qubit `outQubit`. Every resource
  metric (`numQubits`, `numQueries`, `gateCount`) is computed directly from the circuit syntax.
  Uniformity uses oracle-independent primitive recursion (`Primrec`, slightly broader than
  `P`-uniformity on oracle-independent unary languages while remaining strictly countable and
  oracle-blind, so `inBQPA_nonvacuous_unary` holds for every oracle `A`); the concrete witness
  `razTalElemCircuit` is constructed by explicit nested polynomial loops (`O(n^8)` gates/qubits,
  `O(n^4)` queries).
- `InPHA` is formalized directly over physical two-tape oracle Turing machines
  (`PNP.OracleTapeMachine.evalCode`), so `PNP.OracleComplexityClasses.InPA` and `InNPA` embed
  literally at levels `0` and `1`.

## References

- Ran Raz and Avishay Tal (2022), *Oracle Separation of `BQP` and `PH`*, J. ACM 69(4):1–21
  (`doi:10.1145/3530258`); preliminary version in STOC 2019, pp. 13–23
  (`doi:10.1145/3313276.3316315`).
- Merrick Furst, James B. Saxe, and Michael Sipser (1984), *Parity, Circuits, and the
  Polynomial-Time Hierarchy*, Math. Systems Theory 17(1):13–27
  (`doi:10.1007/BF01744431`).
- Andrew Chi-Chih Yao (1985), *Separating the Polynomial-Time Hierarchy by Oracles*, FOCS 1985,
  pp. 1–10 (`doi:10.1109/SFCS.1985.49`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RazTalOracleSeparationTheorem

open scoped BigOperators
open PNP.OracleCircuit (Word)
open PNP.OracleTapeMachine (Config Program decodeProgram initial machine run evaluate evalCode
  weight machine_resources)
open PNP.OracleComplexityClasses (pairWord pairWord_length InPA InNPA inPA_iff_evalCode_eq)
open PNP.ForrelationQuantumQueryCore
open PNP.RazTalAC0FourierTailCore

/-! ## Section 1: Relativized `PH^A` over Physical `OracleTapeMachine.evalCode` -/

/-- Alternating bounded-witness polynomial-time oracle predicate: `k` alternating quantifiers
(`isExist = true` starts with `∃`, `isExist = false` starts with `∀`) over witnesses of length
`≤ b`, packed with `pairWord` into a physical `OracleTapeMachine.evalCode` predicate clocked by
`c_t * (acc.length + 1) ^ d_t`. -/
def evalAlternating (A : Word → Bool) (e c_t d_t b : Nat) : Bool → Nat → Word → Prop
  | _, 0, acc => evalCode e A acc (c_t * (acc.length + 1) ^ d_t) = some true
  | true, k + 1, acc =>
      ∃ w : Word, w.length ≤ b ∧ evalAlternating A e c_t d_t b false k (pairWord acc w)
  | false, k + 1, acc =>
      ∀ w : Word, w.length ≤ b → evalAlternating A e c_t d_t b true k (pairWord acc w)

/-- Relativized `k`-th existential level `Σ_k^{P, A}` of the polynomial hierarchy over physical
`OracleTapeMachine.evalCode`. -/
def InSigmaPA (k : Nat) (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ e c_t d_t c_w d_w : Nat, ∀ x : Word,
    L x = true ↔ evalAlternating A e c_t d_t (c_w * (x.length + 1) ^ d_w) true k x

/-- Relativized `k`-th universal level `Π_k^{P, A}` of the polynomial hierarchy over physical
`OracleTapeMachine.evalCode`. -/
def InPiPA (k : Nat) (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ e c_t d_t c_w d_w : Nat, ∀ x : Word,
    L x = true ↔ evalAlternating A e c_t d_t (c_w * (x.length + 1) ^ d_w) false k x

/-- Relativized polynomial-time hierarchy `PH^A = ⋃_k Σ_k^{P, A}` over physical
`OracleTapeMachine.evalCode`. -/
def InPHA (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ k : Nat, InSigmaPA k A L

/-- Every language in `PNP.OracleComplexityClasses.InPA A` lies in `InSigmaPA 0 A`. -/
theorem inPA_imp_inSigmaPA_zero {A L : Word → Bool} (h : InPA A L) : InSigmaPA 0 A L := by
  obtain ⟨e, c, k, hdec⟩ := (inPA_iff_evalCode_eq A L).mp h
  refine ⟨e, c, k, 0, 0, fun x => ?_⟩
  simp only [evalAlternating, hdec x, Option.some.injEq]

/-- Every language in `PNP.OracleComplexityClasses.InNPA A` lies in `InSigmaPA 1 A`. -/
theorem inNPA_imp_inSigmaPA_one {A L : Word → Bool} (h : InNPA A L) : InSigmaPA 1 A L := by
  obtain ⟨e_V, c_V, k_V, c_w, k_w, hdec⟩ := h
  refine ⟨e_V, c_V, k_V, c_w, k_w, fun x => ?_⟩
  simpa only [evalAlternating] using hdec x

/-- Live embedding `InPA A L → InPHA A L`. -/
theorem inPA_imp_inPHA {A L : Word → Bool} (h : InPA A L) : InPHA A L :=
  ⟨0, inPA_imp_inSigmaPA_zero h⟩

/-- Live embedding `InNPA A L → InPHA A L`. -/
theorem inNPA_imp_inPHA {A L : Word → Bool} (h : InNPA A L) : InPHA A L :=
  ⟨1, inNPA_imp_inSigmaPA_one h⟩

/-! ## Section 2: Charged Query-Locality & Furst–Saxe–Sipser `PH^A → AC⁰` Compilation -/

/-- Exact query-length locality of `OracleTapeMachine.run`: two oracles agreeing on all words of
length `< weight s.2.2 + t` produce identical configurations after `t` transitions from `s`. -/
theorem run_eq_of_oracle_agree_lt (p : Program) (A₁ A₂ : Word → Bool) :
    ∀ (t : Nat) (s : Config),
      (∀ q : Word, q.length < weight s.2.2 + t → A₁ q = A₂ q) →
      run p A₁ t s = run p A₂ t s
  | 0, _, _ => rfl
  | t + 1, s, hagree => by
      have hr := machine_resources p s
      simp only [run]
      cases hm : machine p s with
      | halt _ => rfl
      | step d =>
          simp only [hm] at hr
          apply run_eq_of_oracle_agree_lt p A₁ A₂ t d
          intro q hq
          exact hagree q (by omega)
      | query q next =>
          dsimp only
          simp only [hm] at hr
          have hqA : A₁ q = A₂ q := hagree q (by omega)
          rw [hqA]
          apply run_eq_of_oracle_agree_lt p A₁ A₂ t (next (A₂ q))
          intro q' hq'
          rw [hr.2 (A₂ q)] at hq'
          exact hagree q' (by omega)

/-- Starting from `initial xs` (blank query tape), `evalCode e A xs fuel` depends only on oracle
answers at words of length `< fuel`. -/
theorem evalCode_eq_of_oracle_agree_lt (e : Nat) (A₁ A₂ : Word → Bool) (xs : Word) (fuel : Nat)
    (hagree : ∀ q : Word, q.length < fuel → A₁ q = A₂ q) :
    evalCode e A₁ xs fuel = evalCode e A₂ xs fuel := by
  unfold evalCode evaluate
  congr 1
  apply run_eq_of_oracle_agree_lt
  intro q hq
  have hw0 : weight (initial xs).2.2 = 0 := rfl
  rw [hw0, Nat.zero_add] at hq
  exact hagree q hq

/-- Upper bound on the maximum fuel (and hence maximum query length) used anywhere in an
alternating `k`-quantifier `PH` tree starting from `acc` with witness length bound `b`. -/
def altMaxFuel (c_t d_t b k accLen : Nat) : Nat :=
  c_t * (2 ^ k * (accLen + b + 1) + 1) ^ d_t

/-- Step inequality for packed witness length: `2^k * ((pairWord acc w).length + b + 1)` is at
most `2^(k + 1) * (acc.length + b + 1)` whenever `w.length ≤ b`. -/
theorem altMaxFuel_step_le {c_t d_t b k : Nat} {acc w : Word} (hw : w.length ≤ b) :
    altMaxFuel c_t d_t b k (pairWord acc w).length ≤ altMaxFuel c_t d_t b (k + 1) acc.length := by
  unfold altMaxFuel
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [pairWord_length, pow_succ']
  have h1 : 2 * acc.length + w.length + 1 + b + 1 ≤ 2 * (acc.length + b + 1) := by omega
  have h2 : 2 ^ k * (2 * acc.length + w.length + 1 + b + 1) ≤
      2 ^ k * (2 * (acc.length + b + 1)) := Nat.mul_le_mul_left _ h1
  have h3 : 2 ^ k * (2 * (acc.length + b + 1)) = 2 * 2 ^ k * (acc.length + b + 1) := by ring
  omega

/-- Exact query-length locality of `evalAlternating`: two oracles agreeing on all words of length
`< altMaxFuel c_t d_t b k acc.length` give identical truth values for `evalAlternating`. -/
theorem evalAlternating_eq_of_oracle_agree_lt (e c_t d_t b : Nat) (A₁ A₂ : Word → Bool) :
    ∀ (isExist : Bool) (k : Nat) (acc : Word),
      (∀ q : Word, q.length < altMaxFuel c_t d_t b k acc.length → A₁ q = A₂ q) →
      (evalAlternating A₁ e c_t d_t b isExist k acc ↔
        evalAlternating A₂ e c_t d_t b isExist k acc)
  | _, 0, acc, hagree => by
      simp only [evalAlternating]
      have hfuel_le : c_t * (acc.length + 1) ^ d_t ≤ altMaxFuel c_t d_t b 0 acc.length := by
        unfold altMaxFuel
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        simp; omega
      rw [evalCode_eq_of_oracle_agree_lt e A₁ A₂ acc _ fun q hq =>
        hagree q (Nat.lt_of_lt_of_le hq hfuel_le)]
  | true, k + 1, acc, hagree => by
      simp only [evalAlternating]
      constructor <;> rintro ⟨w, hw, hsub⟩ <;> refine ⟨w, hw, ?_⟩
      · exact (evalAlternating_eq_of_oracle_agree_lt e c_t d_t b A₁ A₂ false k (pairWord acc w)
          fun q hq => hagree q (Nat.lt_of_lt_of_le hq (altMaxFuel_step_le hw))).mp hsub
      · exact (evalAlternating_eq_of_oracle_agree_lt e c_t d_t b A₁ A₂ false k (pairWord acc w)
          fun q hq => hagree q (Nat.lt_of_lt_of_le hq (altMaxFuel_step_le hw))).mpr hsub
  | false, k + 1, acc, hagree => by
      simp only [evalAlternating]
      constructor <;> intro hall w hw
      · exact (evalAlternating_eq_of_oracle_agree_lt e c_t d_t b A₁ A₂ true k (pairWord acc w)
          fun q hq => hagree q (Nat.lt_of_lt_of_le hq (altMaxFuel_step_le hw))).mp (hall w hw)
      · exact (evalAlternating_eq_of_oracle_agree_lt e c_t d_t b A₁ A₂ true k (pairWord acc w)
          fun q hq => hagree q (Nat.lt_of_lt_of_le hq (altMaxFuel_step_le hw))).mpr (hall w hw)

/-- Decode a binary query word `q` of exact length `n + 1` back into its `ForrCoord n` pair
`(c, x)`, returning `none` for any word whose length is not `n + 1`. -/
def decodeForrQueryWord (n : Nat) : Word → Option (ForrCoord n)
  | [] => none
  | c :: rest =>
      if h : rest.length = n then
        some (c, fun i : Fin n => rest[i.1]'(h.symm ▸ i.2))
      else none

/-- Left-inverse law: `decodeForrQueryWord n (forrQueryWord n p) = some p`. -/
@[simp] theorem decodeForrQueryWord_forrQueryWord (n : Nat) (p : ForrCoord n) :
    decodeForrQueryWord n (forrQueryWord n p) = some p := by
  rcases p with ⟨c, x⟩
  simp only [forrQueryWord, decodeForrQueryWord]
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  rw [dite_eq_left hlen]
  congr 1
  exact Prod.ext rfl (funext fun i => by simp)

/-- Right-inverse law: if `decodeForrQueryWord n q = some p`, then `forrQueryWord n p = q`. -/
theorem forrQueryWord_eq_of_decode {n : Nat} {q : Word} {p : ForrCoord n}
    (h : decodeForrQueryWord n q = some p) : forrQueryWord n p = q := by
  cases q with
  | nil => simp [decodeForrQueryWord] at h
  | cons c rest =>
      simp only [decodeForrQueryWord] at h
      by_cases hlen : rest.length = n
      · rw [dite_eq_left hlen] at h
        have hp := Option.some.inj h
        subst hp
        unfold forrQueryWord
        congr 1
        apply List.ext_getElem
        · simp [hlen]
        · intro i h1 h2; simp
      · rw [dite_eq_right hlen] at h; cases h

/-- Words of length `≠ n + 1` decode to `none` under `decodeForrQueryWord n`. -/
theorem decodeForrQueryWord_eq_none_of_length_ne {n : Nat} {q : Word} (h : q.length ≠ n + 1) :
    decodeForrQueryWord n q = none := by
  cases q with
  | nil => rfl
  | cons c rest =>
      unfold decodeForrQueryWord
      have hne : rest.length ≠ n := by simp at h; omega
      exact dite_eq_right hne

/-- Patch slice `n` of background oracle `A_bg` with Boolean slice `slice : ForrCoord n → Bool`,
leaving all words of length `≠ n + 1` untouched. -/
def patchOracle (A_bg : Word → Bool) (n : Nat) (slice : ForrCoord n → Bool) (q : Word) : Bool :=
  match decodeForrQueryWord n q with
  | some p => slice p
  | none => A_bg q

/-- Extracting slice `n` from `patchOracle A_bg n slice` recovers `slice` identically. -/
@[simp] theorem oracleSlice_patchOracle (A_bg : Word → Bool) (n : Nat)
    (slice : ForrCoord n → Bool) :
    oracleSlice (patchOracle A_bg n slice) n = slice := by
  funext p; simp [oracleSlice, patchOracle]

/-- `patchOracle A_bg n slice` agrees with `A_bg` on every word of length `≠ n + 1`. -/
theorem patchOracle_eq_of_length_ne (A_bg : Word → Bool) (n : Nat)
    (slice : ForrCoord n → Bool) {q : Word} (h : q.length ≠ n + 1) :
    patchOracle A_bg n slice q = A_bg q := by
  simp [patchOracle, decodeForrQueryWord_eq_none_of_length_ne h]

/-- Compile `t` steps of `OracleTapeMachine.run p (patchOracle A_bg n slice) t s` into an exact
`DecisionTree (2 * 2 ^ n)` branching only on oracle queries of length `n + 1`. -/
noncomputable def compileRunDT (p : Program) (A_bg : Word → Bool) (n : Nat) :
    Nat → Config → DecisionTree (2 * 2 ^ n)
  | 0, s => .leaf (OracleFuel.output (machine p) s == some true)
  | t + 1, s =>
      match machine p s with
      | .halt _ => .leaf (OracleFuel.output (machine p) s == some true)
      | .step d => compileRunDT p A_bg n t d
      | .query q next =>
          match decodeForrQueryWord n q with
          | some coord =>
              .branch (forrCoordEquiv n coord)
                (compileRunDT p A_bg n t (next false))
                (compileRunDT p A_bg n t (next true))
          | none => compileRunDT p A_bg n t (next (A_bg q))

/-- Depth of `compileRunDT p A_bg n t s` is at most `t`. -/
theorem compileRunDT_depth_le (p : Program) (A_bg : Word → Bool) (n : Nat) :
    ∀ (t : Nat) (s : Config), (compileRunDT p A_bg n t s).depth ≤ t
  | 0, _ => Nat.le_refl 0
  | t + 1, s => by
      simp only [compileRunDT]
      cases machine p s with
      | halt _ => exact Nat.zero_le _
      | step d => exact (compileRunDT_depth_le p A_bg n t d).trans (Nat.le_succ t)
      | query q next =>
          dsimp only
          cases decodeForrQueryWord n q with
          | none =>
              dsimp only
              exact (compileRunDT_depth_le p A_bg n t _).trans (Nat.le_succ t)
          | some coord =>
              dsimp only
              simp only [DecisionTree.depth]
              have h0 := compileRunDT_depth_le p A_bg n t (next false)
              have h1 := compileRunDT_depth_le p A_bg n t (next true)
              omega

/-- Exact semantic correctness of `compileRunDT`: evaluating the compiled decision tree on the
`forrCoordEquiv n`-reindexed `slice` matches `OracleFuel.output (machine p) (run ...)` identically. -/
theorem compileRunDT_eval (p : Program) (A_bg : Word → Bool) (n : Nat)
    (slice : ForrCoord n → Bool) :
    ∀ (t : Nat) (s : Config),
      (compileRunDT p A_bg n t s).eval (fun i => slice ((forrCoordEquiv n).symm i)) =
        (OracleFuel.output (machine p) (run p (patchOracle A_bg n slice) t s) == some true)
  | 0, _ => rfl
  | t + 1, s => by
      simp only [compileRunDT, run]
      cases hm : machine p s with
      | halt _ => rfl
      | step d => exact compileRunDT_eval p A_bg n slice t d
      | query q next =>
          dsimp only
          cases hdec : decodeForrQueryWord n q with
          | none =>
              dsimp only
              have hpa : patchOracle A_bg n slice q = A_bg q := by
                simp [patchOracle, hdec]
              rw [hpa]
              exact compileRunDT_eval p A_bg n slice t (next (A_bg q))
          | some coord =>
              dsimp only
              have hpa : patchOracle A_bg n slice q = slice coord := by
                simp [patchOracle, hdec]
              simp only [DecisionTree.eval, Equiv.symm_apply_apply, hpa]
              cases hsc : slice coord
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact compileRunDT_eval p A_bg n slice t (next false)
              · simp only [↓reduceIte]
                exact compileRunDT_eval p A_bg n slice t (next true)

/-- List of all binary words of exact length `m`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | m + 1 => (allWordsOfLen m).map (false :: ·) ++ (allWordsOfLen m).map (true :: ·)

/-- Exact length `(allWordsOfLen m).length = 2 ^ m`. -/
theorem allWordsOfLen_length (m : Nat) : (allWordsOfLen m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [allWordsOfLen, List.length_append, List.length_map, ih, pow_succ]
      omega

/-- Exact membership characterization: `w ∈ allWordsOfLen m ↔ w.length = m`. -/
theorem mem_allWordsOfLen {m : Nat} {w : Word} : w ∈ allWordsOfLen m ↔ w.length = m := by
  induction m generalizing w with
  | zero =>
      simp [allWordsOfLen]
  | succ m ih =>
      cases w with
      | nil => simp [allWordsOfLen]
      | cons b rest =>
          cases b <;> simp [allWordsOfLen, ih]

/-- List of all binary words of length at most `b`. -/
def allWordsLe (b : Nat) : List Word :=
  (List.range (b + 1)).flatMap allWordsOfLen

/-- Exact membership characterization: `w ∈ allWordsLe b ↔ w.length ≤ b`. -/
theorem mem_allWordsLe {b : Nat} {w : Word} : w ∈ allWordsLe b ↔ w.length ≤ b := by
  unfold allWordsLe
  simp only [List.mem_flatMap, List.mem_range, mem_allWordsOfLen]
  constructor
  · rintro ⟨m, hm, rfl⟩; omega
  · intro hle; exact ⟨w.length, by omega, rfl⟩

/-- Length bound `(allWordsLe b).length + 1 = 2 ^ (b + 1)`. -/
theorem allWordsLe_length_add_one (b : Nat) : (allWordsLe b).length + 1 = 2 ^ (b + 1) := by
  induction b with
  | zero => rfl
  | succ b ih =>
      have hsplit : allWordsLe (b + 1) = allWordsLe b ++ allWordsOfLen (b + 1) := by
        unfold allWordsLe
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hsplit, List.length_append, allWordsOfLen_length, pow_succ]
      omega

/-- **Furst–Saxe–Sipser / Yao Compiler (`compileAlternating`):**
Compiles a `k`-alternating polynomial-time oracle computation `evalAlternating` on fixed input
`acc` over `patchOracle A_bg n slice` into an exact unbounded fan-in `AC0Formula (2 * 2^n)`. -/
noncomputable def compileAlternating (e : Nat) (A_bg : Word → Bool) (n c_t d_t b : Nat) :
    Bool → Nat → Word → AC0Formula (2 * 2 ^ n)
  | _, 0, acc =>
      .dt (compileRunDT (decodeProgram e) A_bg n (c_t * (acc.length + 1) ^ d_t) (initial acc))
  | true, k + 1, acc =>
      .or ((allWordsLe b).map fun w =>
        compileAlternating e A_bg n c_t d_t b false k (pairWord acc w))
  | false, k + 1, acc =>
      .and ((allWordsLe b).map fun w =>
        compileAlternating e A_bg n c_t d_t b true k (pairWord acc w))

/-- **Furst–Saxe–Sipser / Yao `PH^A → AC⁰` Soundness & Size Bounds (`ph_oracle_machine_to_ac0`):**
For every `e, c_t, d_t, b, isExist, k, acc`, the compiled formula
`C := compileAlternating e A_bg n c_t d_t b isExist k acc` satisfies:
1. `C.depth ≤ k`,
2. `C.bottomWidth ≤ altMaxFuel c_t d_t b k acc.length`,
3. `C.gateCount ≤ (2 ^ (b + 1)) ^ k`, and
4. for every `slice : ForrCoord n → Bool`,
   `evalAC0OnForr C slice = true ↔ evalAlternating (patchOracle A_bg n slice) e c_t d_t b isExist k acc`. -/
theorem ph_oracle_machine_to_ac0 (e : Nat) (A_bg : Word → Bool) (n c_t d_t b : Nat) :
    ∀ (isExist : Bool) (k : Nat) (acc : Word),
      let C := compileAlternating e A_bg n c_t d_t b isExist k acc
      C.depth ≤ k ∧
      C.bottomWidth ≤ altMaxFuel c_t d_t b k acc.length ∧
      C.gateCount ≤ (2 ^ (b + 1)) ^ k ∧
      (∀ slice : ForrCoord n → Bool,
        evalAC0OnForr C slice = true ↔
          evalAlternating (patchOracle A_bg n slice) e c_t d_t b isExist k acc)
  | _, 0, acc => by
      dsimp only [compileAlternating]
      refine ⟨by simp, ?_, by simp, fun slice => ?_⟩
      · simp only [AC0Formula.bottomWidth_dt]
        have h1 := compileRunDT_depth_le (decodeProgram e) A_bg n
          (c_t * (acc.length + 1) ^ d_t) (initial acc)
        have h2 : c_t * (acc.length + 1) ^ d_t ≤ altMaxFuel c_t d_t b 0 acc.length := by
          unfold altMaxFuel
          apply Nat.mul_le_mul_left
          apply Nat.pow_le_pow_left
          simp; omega
        exact h1.trans h2
      · unfold evalAC0OnForr
        simp only [AC0Formula.eval_dt, evalAlternating, evalCode, evaluate]
        rw [compileRunDT_eval]
        simp
  | true, k + 1, acc => by
      dsimp only [compileAlternating]
      have hchild : ∀ w ∈ allWordsLe b,
          let Cw := compileAlternating e A_bg n c_t d_t b false k (pairWord acc w)
          Cw.depth ≤ k ∧
          Cw.bottomWidth ≤ altMaxFuel c_t d_t b (k + 1) acc.length ∧
          Cw.gateCount ≤ (2 ^ (b + 1)) ^ k ∧
          (∀ slice : ForrCoord n → Bool,
            evalAC0OnForr Cw slice = true ↔
              evalAlternating (patchOracle A_bg n slice) e c_t d_t b false k (pairWord acc w)) := by
        intro w hw
        have ih := ph_oracle_machine_to_ac0 e A_bg n c_t d_t b false k (pairWord acc w)
        exact ⟨ih.1, ih.2.1.trans (altMaxFuel_step_le (mem_allWordsLe.mp hw)), ih.2.2.1, ih.2.2.2⟩
      refine ⟨?_, ?_, ?_, fun slice => ?_⟩
      · rw [AC0Formula.depth, List.map_map]
        have hfold : ((allWordsLe b).map (AC0Formula.depth ∘ fun w =>
            compileAlternating e A_bg n c_t d_t b false k (pairWord acc w))).foldr max 0 ≤ k := by
          apply foldr_max_le; intro a ha
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
          exact (hchild w hw).1
        omega
      · rw [AC0Formula.bottomWidth, List.map_map]
        apply foldr_max_le; intro a ha
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
        exact (hchild w hw).2.1
      · rw [AC0Formula.gateCount, List.map_map]
        have hsum : ((allWordsLe b).map (AC0Formula.gateCount ∘ fun w =>
            compileAlternating e A_bg n c_t d_t b false k (pairWord acc w))).sum ≤
            (allWordsLe b).length * (2 ^ (b + 1)) ^ k := by
          have h1 := list_sum_le_sum (xs := allWordsLe b)
            (f := AC0Formula.gateCount ∘ fun w =>
              compileAlternating e A_bg n c_t d_t b false k (pairWord acc w))
            (g := fun _ => (2 ^ (b + 1)) ^ k)
            (fun w hw => (hchild w hw).2.2.1)
          simpa [List.sum_replicate] using h1
        have hlen := allWordsLe_length_add_one b
        have hpow_pos : 1 ≤ (2 ^ (b + 1)) ^ k := Nat.one_le_pow k _ (by positivity)
        have hmul : 1 + (allWordsLe b).length * (2 ^ (b + 1)) ^ k ≤ (2 ^ (b + 1)) ^ (k + 1) := by
          calc
            1 + (allWordsLe b).length * (2 ^ (b + 1)) ^ k
                ≤ (2 ^ (b + 1)) ^ k + (allWordsLe b).length * (2 ^ (b + 1)) ^ k :=
                  Nat.add_le_add_right hpow_pos _
            _ = ((allWordsLe b).length + 1) * (2 ^ (b + 1)) ^ k := by ring
            _ = 2 ^ (b + 1) * (2 ^ (b + 1)) ^ k := by rw [hlen]
            _ = (2 ^ (b + 1)) ^ (k + 1) := (pow_succ' (2 ^ (b + 1)) k).symm
        omega
      · unfold evalAC0OnForr
        simp only [AC0Formula.eval_or, List.any_map, List.any_eq_true, Function.comp_apply,
          evalAlternating]
        constructor
        · rintro ⟨w, hw, hev⟩
          exact ⟨w, mem_allWordsLe.mp hw, ((hchild w hw).2.2.2 slice).mp hev⟩
        · rintro ⟨w, hw, hev⟩
          have hwmem : w ∈ allWordsLe b := mem_allWordsLe.mpr hw
          exact ⟨w, hwmem, ((hchild w hwmem).2.2.2 slice).mpr hev⟩
  | false, k + 1, acc => by
      dsimp only [compileAlternating]
      have hchild : ∀ w ∈ allWordsLe b,
          let Cw := compileAlternating e A_bg n c_t d_t b true k (pairWord acc w)
          Cw.depth ≤ k ∧
          Cw.bottomWidth ≤ altMaxFuel c_t d_t b (k + 1) acc.length ∧
          Cw.gateCount ≤ (2 ^ (b + 1)) ^ k ∧
          (∀ slice : ForrCoord n → Bool,
            evalAC0OnForr Cw slice = true ↔
              evalAlternating (patchOracle A_bg n slice) e c_t d_t b true k (pairWord acc w)) := by
        intro w hw
        have ih := ph_oracle_machine_to_ac0 e A_bg n c_t d_t b true k (pairWord acc w)
        exact ⟨ih.1, ih.2.1.trans (altMaxFuel_step_le (mem_allWordsLe.mp hw)), ih.2.2.1, ih.2.2.2⟩
      refine ⟨?_, ?_, ?_, fun slice => ?_⟩
      · rw [AC0Formula.depth, List.map_map]
        have hfold : ((allWordsLe b).map (AC0Formula.depth ∘ fun w =>
            compileAlternating e A_bg n c_t d_t b true k (pairWord acc w))).foldr max 0 ≤ k := by
          apply foldr_max_le; intro a ha
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
          exact (hchild w hw).1
        omega
      · rw [AC0Formula.bottomWidth, List.map_map]
        apply foldr_max_le; intro a ha
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
        exact (hchild w hw).2.1
      · rw [AC0Formula.gateCount, List.map_map]
        have hsum : ((allWordsLe b).map (AC0Formula.gateCount ∘ fun w =>
            compileAlternating e A_bg n c_t d_t b true k (pairWord acc w))).sum ≤
            (allWordsLe b).length * (2 ^ (b + 1)) ^ k := by
          have h1 := list_sum_le_sum (xs := allWordsLe b)
            (f := AC0Formula.gateCount ∘ fun w =>
              compileAlternating e A_bg n c_t d_t b true k (pairWord acc w))
            (g := fun _ => (2 ^ (b + 1)) ^ k)
            (fun w hw => (hchild w hw).2.2.1)
          simpa [List.sum_replicate] using h1
        have hlen := allWordsLe_length_add_one b
        have hpow_pos : 1 ≤ (2 ^ (b + 1)) ^ k := Nat.one_le_pow k _ (by positivity)
        have hmul : 1 + (allWordsLe b).length * (2 ^ (b + 1)) ^ k ≤ (2 ^ (b + 1)) ^ (k + 1) := by
          calc
            1 + (allWordsLe b).length * (2 ^ (b + 1)) ^ k
                ≤ (2 ^ (b + 1)) ^ k + (allWordsLe b).length * (2 ^ (b + 1)) ^ k :=
                  Nat.add_le_add_right hpow_pos _
            _ = ((allWordsLe b).length + 1) * (2 ^ (b + 1)) ^ k := by ring
            _ = 2 ^ (b + 1) * (2 ^ (b + 1)) ^ k := by rw [hlen]
            _ = (2 ^ (b + 1)) ^ (k + 1) := (pow_succ' (2 ^ (b + 1)) k).symm
        omega
      · unfold evalAC0OnForr
        simp only [AC0Formula.eval_and, List.all_map, List.all_eq_true, Function.comp_apply,
          evalAlternating]
        constructor
        · intro hall w hw
          have hwmem : w ∈ allWordsLe b := mem_allWordsLe.mpr hw
          exact ((hchild w hwmem).2.2.2 slice).mp (hall w hwmem)
        · intro hall w hw
          exact ((hchild w hw).2.2.2 slice).mpr (hall w (mem_allWordsLe.mp hw))

/-! ## Section 3: Quantitative Asymptotic Margin Lemma -/

/-- Elementary `Nat` domination: `k * k < 2 ^ k` for all `k ≥ 5`. -/
theorem sq_lt_two_pow_of_ge_five : ∀ k : Nat, 5 ≤ k → k * k < 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases h5 : k = 4
      · subst h5; norm_num
      · have hk5 : 5 ≤ k := by omega
        have hprev := ih hk5
        have hstep : (k + 1) * (k + 1) < 2 * (k * k) := by nlinarith
        rw [pow_succ']
        omega

/-- Elementary polynomial-vs-exponential domination in `Nat`: for every `C, D, n₀ : Nat`, there
exists `n ≥ n₀` with `C * (n + 1) ^ D < 2 ^ n`. -/
theorem exists_pow_lt_two_pow (C D n₀ : Nat) :
    ∃ n : Nat, n₀ ≤ n ∧ C * (n + 1) ^ D < 2 ^ n := by
  let s : Nat := max (n₀ + 5) (C + 2 * D + 2)
  have hs5 : 5 ≤ s := by omega
  have hs_n0 : n₀ ≤ s := by omega
  have hs_C : C + D + 1 ≤ s := by omega
  have hs_D : D + 1 < s := by omega
  refine ⟨2 ^ s, ?_, ?_⟩
  · exact hs_n0.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  · have hC : C < 2 ^ C := Nat.lt_two_pow_self
    have hn1 : 2 ^ s + 1 ≤ 2 ^ (s + 1) := by
      have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by omega)
      rw [pow_succ']; omega
    have hexp : C + D * (s + 1) < 2 ^ s := by
      have hlin : C + D * (s + 1) ≤ (D + 1) * s := by
        have : C + D * (s + 1) = (C + D) + D * s := by ring
        have : (D + 1) * s = s + D * s := by ring
        omega
      have hmul : (D + 1) * s ≤ s * s := Nat.mul_le_mul_right s (Nat.le_of_lt hs_D)
      have hsq : s * s < 2 ^ s := sq_lt_two_pow_of_ge_five s hs5
      omega
    calc
      C * (2 ^ s + 1) ^ D < 2 ^ C * (2 ^ s + 1) ^ D :=
            Nat.mul_lt_mul_of_pos_right hC (Nat.pow_pos (by omega))
      _ ≤ 2 ^ C * (2 ^ (s + 1)) ^ D :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn1 D)
      _ = 2 ^ (C + D * (s + 1)) := by rw [← pow_mul, ← pow_add, Nat.mul_comm (s + 1) D]
      _ < 2 ^ (2 ^ s) := Nat.pow_lt_pow_right (by omega) hexp

/-- Numeric specification of a `PH` machine `(k, e, c_t, d_t, c_w, d_w)`. -/
abbrev PHSpec := Nat × Nat × Nat × Nat × Nat × Nat

/-- Quantifier depth `k` of a `PHSpec`. -/
def PHSpec.depth (spec : PHSpec) : Nat := spec.1

/-- Machine code `e` of a `PHSpec`. -/
def PHSpec.code (spec : PHSpec) : Nat := spec.2.1

/-- Time coefficient `c_t` of a `PHSpec`. -/
def PHSpec.timeCoeff (spec : PHSpec) : Nat := spec.2.2.1

/-- Time exponent `d_t` of a `PHSpec`. -/
def PHSpec.timeExp (spec : PHSpec) : Nat := spec.2.2.2.1

/-- Witness-length coefficient `c_w` of a `PHSpec`. -/
def PHSpec.witCoeff (spec : PHSpec) : Nat := spec.2.2.2.2.1

/-- Witness-length exponent `d_w` of a `PHSpec`. -/
def PHSpec.witExp (spec : PHSpec) : Nat := spec.2.2.2.2.2

/-- Witness length bound `b(n) = c_w * (n + 1) ^ d_w` at input length `n`. -/
def PHSpec.witBound (spec : PHSpec) (n : Nat) : Nat :=
  spec.witCoeff * (n + 1) ^ spec.witExp

/-- Maximum fuel / query length `w(n)` of `spec` on an input of length `n`. -/
def PHSpec.maxFuel (spec : PHSpec) (n : Nat) : Nat :=
  altMaxFuel spec.timeCoeff spec.timeExp (spec.witBound n) spec.depth n

/-- Gate-count upper bound `S(n) = (2 ^ (b(n) + 1)) ^ k` of the compiled `AC⁰` formula for `spec`. -/
def PHSpec.gateBound (spec : PHSpec) (n : Nat) : Nat :=
  (2 ^ (spec.witBound n + 1)) ^ spec.depth

/-- Polynomial upper bound on `switchingDepthParam k w S (2 * 2^n)` for any `PHSpec`. -/
private theorem switchingDepthParam_poly_bound (spec : PHSpec) :
    ∃ C_r D_r : Nat, 1 ≤ C_r ∧ ∀ n : Nat,
      switchingDepthParam spec.depth (spec.maxFuel n) (spec.gateBound n) (2 * 2 ^ n) ≤
        C_r * (n + 1) ^ D_r := by
  let k := spec.depth
  let c_t := spec.timeCoeff
  let d_t := spec.timeExp
  let c_w := spec.witCoeff
  let d_w := spec.witExp
  -- First bound `maxFuel n ≤ C_w * (n + 1) ^ D_w`.
  let C_inner : Nat := 2 ^ k * (c_w + 2) + 1
  let D_inner : Nat := max d_w 1
  have hinner : ∀ n : Nat,
      2 ^ k * (n + spec.witBound n + 1) + 1 ≤ C_inner * (n + 1) ^ D_inner := by
    intro n
    have hpow1 : n + 1 ≤ (n + 1) ^ D_inner := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (Nat.le_max_right d_w 1)
      simpa using this
    have hpow2 : (n + 1) ^ d_w ≤ (n + 1) ^ D_inner :=
      Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (Nat.le_max_left d_w 1)
    have hpos : 1 ≤ (n + 1) ^ D_inner := Nat.one_le_pow _ _ (by omega)
    have hwb : spec.witBound n ≤ c_w * (n + 1) ^ D_inner := Nat.mul_le_mul_left c_w hpow2
    have hsum : n + spec.witBound n + 1 ≤ (c_w + 1) * (n + 1) ^ D_inner := by
      have : (c_w + 1) * (n + 1) ^ D_inner = c_w * (n + 1) ^ D_inner + (n + 1) ^ D_inner := by ring
      omega
    have hmul : 2 ^ k * (n + spec.witBound n + 1) ≤
        2 ^ k * ((c_w + 1) * (n + 1) ^ D_inner) := Nat.mul_le_mul_left _ hsum
    have hCeq : C_inner * (n + 1) ^ D_inner =
        2 ^ k * ((c_w + 1) * (n + 1) ^ D_inner) + (2 ^ k + 1) * (n + 1) ^ D_inner := by
      dsimp only [C_inner]; ring
    have hge1 : 1 ≤ (2 ^ k + 1) * (n + 1) ^ D_inner := Nat.mul_pos (Nat.succ_pos _) hpos
    omega
  let C_fuel : Nat := c_t * C_inner ^ d_t + 1
  let D_fuel : Nat := D_inner * d_t
  have hfuel : ∀ n : Nat, max (spec.maxFuel n) 1 ≤ C_fuel * (n + 1) ^ D_fuel := by
    intro n
    have h1 : spec.maxFuel n ≤ c_t * C_inner ^ d_t * (n + 1) ^ D_fuel := by
      unfold PHSpec.maxFuel altMaxFuel
      calc
        c_t * (2 ^ k * (n + spec.witBound n + 1) + 1) ^ d_t
            ≤ c_t * (C_inner * (n + 1) ^ D_inner) ^ d_t :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hinner n) d_t)
        _ = c_t * C_inner ^ d_t * (n + 1) ^ D_fuel := by
              rw [Nat.mul_pow, ← pow_mul]; ring
    have hpos : 1 ≤ (n + 1) ^ D_fuel := Nat.one_le_pow _ _ (by omega)
    have hCeq : C_fuel * (n + 1) ^ D_fuel =
        c_t * C_inner ^ d_t * (n + 1) ^ D_fuel + (n + 1) ^ D_fuel := by
      dsimp only [C_fuel]; ring
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  -- Next bound `Nat.log 2 (k * S(n) * (2 * 2^n)^2 + 1) + 1 ≤ k + k*(b(n)+1) + 2n + 3`.
  have hlog : ∀ n : Nat,
      Nat.log 2 (k * spec.gateBound n * (2 * 2 ^ n) ^ 2 + 1) + 1 ≤
        k + k * (spec.witBound n + 1) + 2 * n + 3 := by
    intro n
    have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
    have hS : spec.gateBound n = 2 ^ ((spec.witBound n + 1) * k) := by
      unfold PHSpec.gateBound; rw [← pow_mul]
    have hm2 : (2 * 2 ^ n) ^ 2 = 2 ^ (2 * n + 2) := by
      rw [Nat.mul_pow, ← pow_mul, show 2 ^ 2 = 4 from rfl,
        pow_add, show 2 ^ 2 = 4 from rfl, Nat.mul_comm n 2]; ring
    have hlt : k * spec.gateBound n * (2 * 2 ^ n) ^ 2 + 1 <
        2 ^ (k + k * (spec.witBound n + 1) + 2 * n + 3) := by
      have hprod_le : k * spec.gateBound n * (2 * 2 ^ n) ^ 2 ≤
          2 ^ k * 2 ^ ((spec.witBound n + 1) * k) * 2 ^ (2 * n + 2) := by
        rw [hS, hm2]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_lt hk_lt))
      have hpow_eq :
          2 ^ k * 2 ^ ((spec.witBound n + 1) * k) * 2 ^ (2 * n + 2) =
            2 ^ (k + k * (spec.witBound n + 1) + 2 * n + 2) := by
        rw [← pow_add, ← pow_add]
        congr 1; ring
      have hpos : 2 ≤ 2 ^ (k + k * (spec.witBound n + 1) + 2 * n + 2) := by
        have h1 : 2 ^ 1 ≤ 2 ^ (k + k * (spec.witBound n + 1) + 2 * n + 2) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hsucc : 2 ^ (k + k * (spec.witBound n + 1) + 2 * n + 3) =
          2 ^ (k + k * (spec.witBound n + 1) + 2 * n + 2) +
            2 ^ (k + k * (spec.witBound n + 1) + 2 * n + 2) := by
        rw [show k + k * (spec.witBound n + 1) + 2 * n + 3 =
          (k + k * (spec.witBound n + 1) + 2 * n + 2) + 1 by omega, pow_succ]; omega
      have h1 := hprod_le.trans_eq hpow_eq
      omega
    have hlog_lt := Nat.log_lt_of_lt_pow
      (by omega : k * spec.gateBound n * (2 * 2 ^ n) ^ 2 + 1 ≠ 0) hlt
    omega
  let D_r : Nat := max D_fuel D_inner
  let C_log : Nat := k * c_w + 2 * k + 5
  let C_r : Nat := C_fuel + C_log + 1
  refine ⟨C_r, D_r, by omega, fun n => ?_⟩
  have h1 : max (spec.maxFuel n) 1 ≤ C_fuel * (n + 1) ^ D_r :=
    (hfuel n).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (Nat.le_max_left _ _)))
  have h2 : Nat.log 2 (k * spec.gateBound n * (2 * 2 ^ n) ^ 2 + 1) + 1 ≤
      C_log * (n + 1) ^ D_r := by
    have hpow1 : n + 1 ≤ (n + 1) ^ D_r := by
      have hDr1 : 1 ≤ D_r := (Nat.le_max_right d_w 1).trans (Nat.le_max_right _ _)
      have := Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) hDr1
      simpa using this
    have hpoww : (n + 1) ^ d_w ≤ (n + 1) ^ D_r :=
      Nat.pow_le_pow_right (by omega : 1 ≤ n + 1)
        ((Nat.le_max_left d_w 1).trans (Nat.le_max_right _ _))
    have hpos : 1 ≤ (n + 1) ^ D_r := Nat.one_le_pow _ _ (by omega)
    have hwb : spec.witBound n ≤ c_w * (n + 1) ^ D_r := Nat.mul_le_mul_left c_w hpoww
    have hkwb : k * (spec.witBound n + 1) ≤ (k * c_w + k) * (n + 1) ^ D_r := by
      have : k * (spec.witBound n + 1) ≤ k * (c_w * (n + 1) ^ D_r + (n + 1) ^ D_r) :=
        Nat.mul_le_mul_left k (by omega)
      have heq : k * (c_w * (n + 1) ^ D_r + (n + 1) ^ D_r) =
          (k * c_w + k) * (n + 1) ^ D_r := by ring
      omega
    have hrest : k + 2 * n + 3 ≤ (k + 5) * (n + 1) ^ D_r := by
      have hk_le : k ≤ k * (n + 1) ^ D_r := Nat.le_mul_of_pos_right k hpos
      have h2n_le : 2 * n + 3 ≤ 5 * (n + 1) ^ D_r := by omega
      have : (k + 5) * (n + 1) ^ D_r = k * (n + 1) ^ D_r + 5 * (n + 1) ^ D_r := by ring
      omega
    have hCeq : C_log * (n + 1) ^ D_r =
        (k * c_w + k) * (n + 1) ^ D_r + (k + 5) * (n + 1) ^ D_r := by
      dsimp only [C_log]; ring
    exact (hlog n).trans (by omega)
  unfold switchingDepthParam
  dsimp only [k] at h2
  have hCsum : C_r * (n + 1) ^ D_r =
      C_fuel * (n + 1) ^ D_r + C_log * (n + 1) ^ D_r + (n + 1) ^ D_r := by
    dsimp only [C_r]; ring
  exact Nat.max_le.mpr ⟨by omega, by omega⟩

/-- **Asymptotic Margin Lemma (`exists_large_stage_for_ph_machine`):**
For every `PHSpec` and every length barrier `n₀`, there exists a stage length `n ≥ max n₀ 2`
where both the switching-lemma admissibility condition
`4 * (32 * r)^k ≤ 2 * 2^n` and the Forrelation promise-counterexample margin hold. -/
theorem exists_large_stage_for_ph_machine (spec : PHSpec) (n₀ : Nat) :
    ∃ n : Nat, max n₀ 2 ≤ n ∧
      4 * (32 * switchingDepthParam spec.depth (spec.maxFuel n)
        (spec.gateBound n) (2 * 2 ^ n)) ^ spec.depth ≤ 2 * 2 ^ n ∧
      8 * rtEps n * ac0L1Level2Bound spec.depth (spec.maxFuel n) (spec.gateBound n) (2 * 2 ^ n) /
          Real.sqrt (2 ^ n : ℝ) +
        1 / (8 * Real.sqrt (2 ^ n : ℝ)) +
        256 / ((2 ^ n : ℝ) * rtEps n ^ 2) < rtEps n / 8 := by
  obtain ⟨C_r, D_r, hCr1, hr_bd⟩ := switchingDepthParam_poly_bound spec
  let k := spec.depth
  -- Polynomial bound on `L₂(n)` in `Nat`:
  -- `ac0L1Level2Bound ≤ 8 * (32 * C_r)^(2k) * C_r^2 * (n + 1)^(D_r * (2k + 2))`.
  let C_L : Nat := 8 * (32 * C_r) ^ (2 * k) * C_r ^ 2
  let D_L : Nat := D_r * (2 * k + 2)
  -- Master polynomial dominating all four requirements simultaneously:
  -- (a) `4 * (32 * C_r)^k * (n + 1)^(D_r * k) ≤ 2^n`
  -- (b) `(192 * C_L)^2 * (n + 1)^(2 * D_L) < 2^n`
  -- (c) `(1536)^2 * (n + 1)^4 < 2^n`
  -- (d) `6144 * 512^3 * (n + 1)^6 < 2^n`
  let C_big : Nat :=
    4 * (32 * C_r) ^ k + (192 * C_L) ^ 2 + 1536 ^ 2 + 6144 * 512 ^ 3 + 1
  let D_big : Nat := max (max (D_r * k) (2 * D_L)) 6
  obtain ⟨n, hn_ge, hdom⟩ := exists_pow_lt_two_pow C_big D_big (max n₀ 2)
  have hn2 : 2 ≤ n := (Nat.le_max_right n₀ 2).trans hn_ge
  have hn1 : 1 ≤ n := by omega
  let r := switchingDepthParam k (spec.maxFuel n) (spec.gateBound n) (2 * 2 ^ n)
  have hr_le : r ≤ C_r * (n + 1) ^ D_r := hr_bd n
  have hpos_pow : ∀ d : Nat, d ≤ D_big → (n + 1) ^ d ≤ (n + 1) ^ D_big := fun d hd =>
    Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) hd
  -- Condition (a): `4 * (32 * r)^k ≤ 2 * 2^n`.
  have hcond_a : 4 * (32 * r) ^ k ≤ 2 * 2 ^ n := by
    have h1 : 4 * (32 * r) ^ k ≤ 4 * (32 * C_r) ^ k * (n + 1) ^ (D_r * k) := by
      calc
        4 * (32 * r) ^ k ≤ 4 * (32 * (C_r * (n + 1) ^ D_r)) ^ k :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 32 hr_le) k)
        _ = 4 * (32 * C_r) ^ k * (n + 1) ^ (D_r * k) := by
              rw [show 32 * (C_r * (n + 1) ^ D_r) = (32 * C_r) * (n + 1) ^ D_r by ring,
                Nat.mul_pow, ← pow_mul]; ring
    have h2 : 4 * (32 * C_r) ^ k * (n + 1) ^ (D_r * k) ≤ C_big * (n + 1) ^ D_big := by
      have hp := hpos_pow (D_r * k) ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _))
      have hC : 4 * (32 * C_r) ^ k ≤ C_big := by dsimp only [C_big]; omega
      exact Nat.mul_le_mul hC hp
    have := h1.trans (h2.trans (Nat.le_of_lt hdom))
    omega
  -- Bound `ac0L1Level2Bound ≤ C_L * (n + 1)^D_L` in `ℝ`.
  have hL2_le : ac0L1Level2Bound k (spec.maxFuel n) (spec.gateBound n) (2 * 2 ^ n) ≤
      (C_L : ℝ) * ((n + 1 : Nat) : ℝ) ^ D_L := by
    have hr_real : (r : ℝ) ≤ (C_r : ℝ) * ((n + 1 : Nat) : ℝ) ^ D_r := by exact_mod_cast hr_le
    have hr1_ge : (1 : ℝ) ≤ (C_r : ℝ) * ((n + 1 : Nat) : ℝ) ^ D_r := by
      have h1 : 1 ≤ C_r * (n + 1) ^ D_r := Nat.mul_pos hCr1 (Nat.one_le_pow _ _ (by omega))
      exact_mod_cast h1
    have hsq1 : (r : ℝ) ^ 2 + 1 ≤ 2 * ((C_r : ℝ) * ((n + 1 : Nat) : ℝ) ^ D_r) ^ 2 := by
      have hsq : (r : ℝ) ^ 2 ≤ ((C_r : ℝ) * ((n + 1 : Nat) : ℝ) ^ D_r) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg r) hr_real 2
      have h1sq : (1 : ℝ) ≤ ((C_r : ℝ) * ((n + 1 : Nat) : ℝ) ^ D_r) ^ 2 := by nlinarith
      linarith
    have h32 : (32 * (r : ℝ)) ^ (2 * k) ≤
        ((32 * (C_r : ℝ)) * ((n + 1 : Nat) : ℝ) ^ D_r) ^ (2 * k) := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hL2_eq : ac0L1Level2Bound k (spec.maxFuel n) (spec.gateBound n) (2 * 2 ^ n) =
        4 * (32 * (r : ℝ)) ^ (2 * k) * ((r : ℝ) ^ 2 + 1) := rfl
    rw [hL2_eq]
    calc
      4 * (32 * (r : ℝ)) ^ (2 * k) * ((r : ℝ) ^ 2 + 1)
          ≤ 4 * ((32 * (C_r : ℝ)) * ((n + 1 : Nat) : ℝ) ^ D_r) ^ (2 * k) *
              (2 * ((C_r : ℝ) * ((n + 1 : Nat) : ℝ) ^ D_r) ^ 2) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left h32 (by norm_num)) hsq1
              (by positivity) (by positivity)
      _ = (C_L : ℝ) * ((n + 1 : Nat) : ℝ) ^ D_L := by
            dsimp only [C_L, D_L]
            push_cast
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
            have hexp : D_r * (2 * k + 2) = D_r * (2 * k) + D_r * 2 := by ring
            rw [hexp, pow_add]; ring
  -- Three strict margin terms each `< rtEps n / 24`.
  have hNpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 ^ n : ℝ) := Real.sqrt_pos.mpr hNpos
  have heps_pos : 0 < rtEps n := rtEps_pos hn1
  have hterm1 :
      8 * rtEps n * ac0L1Level2Bound k (spec.maxFuel n) (spec.gateBound n) (2 * 2 ^ n) /
          Real.sqrt (2 ^ n : ℝ) < rtEps n / 24 := by
    have hnat1 : (192 * C_L) ^ 2 * (n + 1) ^ (2 * D_L) < 2 ^ n := by
      have hp := hpos_pow (2 * D_L) ((Nat.le_max_right _ _).trans (Nat.le_max_left _ _))
      have hC : (192 * C_L) ^ 2 ≤ C_big := by dsimp only [C_big]; omega
      exact (Nat.mul_le_mul hC hp).trans_lt hdom
    have hreal1 : (192 * ((C_L : ℝ) * ((n + 1 : Nat) : ℝ) ^ D_L)) ^ 2 < (2 ^ n : ℝ) := by
      have hcast : (((192 * C_L) ^ 2 * (n + 1) ^ (2 * D_L) : Nat) : ℝ) < ((2 ^ n : Nat) : ℝ) :=
        Nat.cast_lt.mpr hnat1
      push_cast at hcast
      have heq : (192 * ((C_L : ℝ) * ((n + 1 : Nat) : ℝ) ^ D_L)) ^ 2 =
          (192 * (C_L : ℝ)) ^ 2 * ((n + 1 : Nat) : ℝ) ^ (2 * D_L) := by
        rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm D_L 2]; ring
      rw [heq]; exact_mod_cast hcast
    have hlt_sqrt : 192 * ac0L1Level2Bound k (spec.maxFuel n) (spec.gateBound n) (2 * 2 ^ n) <
        Real.sqrt (2 ^ n : ℝ) := by
      have h1 : 192 * ac0L1Level2Bound k (spec.maxFuel n) (spec.gateBound n) (2 * 2 ^ n) ≤
          192 * ((C_L : ℝ) * ((n + 1 : Nat) : ℝ) ^ D_L) := by linarith
      have h2 : 192 * ((C_L : ℝ) * ((n + 1 : Nat) : ℝ) ^ D_L) < Real.sqrt (2 ^ n : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 192 * ((C_L : ℝ) * ((n + 1 : Nat) : ℝ) ^ D_L))]
        exact Real.sqrt_lt_sqrt (by positivity) hreal1
      linarith
    rw [div_lt_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 24)]
    have : 8 * rtEps n * ac0L1Level2Bound k (spec.maxFuel n) (spec.gateBound n) (2 * 2 ^ n) * 24 =
        rtEps n * (192 * ac0L1Level2Bound k (spec.maxFuel n) (spec.gateBound n) (2 * 2 ^ n)) := by
      ring
    rw [this]
    exact mul_lt_mul_of_pos_left hlt_sqrt heps_pos
  have hterm2 : 1 / (8 * Real.sqrt (2 ^ n : ℝ)) < rtEps n / 24 := by
    have hnat2 : 1536 ^ 2 * (n + 1) ^ 4 < 2 ^ n := by
      have hp := hpos_pow 4 (by omega)
      have hC : 1536 ^ 2 ≤ C_big := by dsimp only [C_big]; omega
      exact (Nat.mul_le_mul hC hp).trans_lt hdom
    have hreal2 : (1536 * (n : ℝ) ^ 2) ^ 2 < (2 ^ n : ℝ) := by
      have hn_le : (n : ℝ) ^ 4 ≤ ((n + 1 : Nat) : ℝ) ^ 4 := by
        apply pow_le_pow_left₀ (Nat.cast_nonneg n)
        exact_mod_cast Nat.le_succ n
      have hcast : ((1536 ^ 2 * (n + 1) ^ 4 : Nat) : ℝ) < ((2 ^ n : Nat) : ℝ) :=
        Nat.cast_lt.mpr hnat2
      push_cast at hcast
      have heq : (1536 * (n : ℝ) ^ 2) ^ 2 = 1536 ^ 2 * (n : ℝ) ^ 4 := by ring
      rw [heq]
      have h1 : 1536 ^ 2 * (n : ℝ) ^ 4 ≤ 1536 ^ 2 * ((n : ℝ) + 1) ^ 4 := by
        have : ((n + 1 : Nat) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
        rw [← this]; nlinarith
      linarith
    have hlt_sqrt : 1536 * (n : ℝ) ^ 2 < Real.sqrt (2 ^ n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1536 * (n : ℝ) ^ 2)]
      exact Real.sqrt_lt_sqrt (by positivity) hreal2
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 24)]
    unfold rtEps
    have hinv : 1 * 24 < (512 * (n : ℝ) ^ 2)⁻¹ * (8 * Real.sqrt (2 ^ n : ℝ)) := by
      have hden : (0 : ℝ) < 512 * (n : ℝ) ^ 2 := by positivity
      rw [← div_eq_inv_mul, lt_div_iff₀ hden]
      linarith
    exact hinv
  have hterm3 : 256 / ((2 ^ n : ℝ) * rtEps n ^ 2) < rtEps n / 24 := by
    have hnat3 : 6144 * 512 ^ 3 * (n + 1) ^ 6 < 2 ^ n := by
      have hp := hpos_pow 6 (Nat.le_max_right _ _)
      have hC : 6144 * 512 ^ 3 ≤ C_big := by dsimp only [C_big]; omega
      exact (Nat.mul_le_mul hC hp).trans_lt hdom
    have hreal3 : 6144 * (512 * (n : ℝ) ^ 2) ^ 3 < (2 ^ n : ℝ) := by
      have hn_le : (n : ℝ) ^ 6 ≤ ((n + 1 : Nat) : ℝ) ^ 6 := by
        apply pow_le_pow_left₀ (Nat.cast_nonneg n)
        exact_mod_cast Nat.le_succ n
      have hcast : ((6144 * 512 ^ 3 * (n + 1) ^ 6 : Nat) : ℝ) < ((2 ^ n : Nat) : ℝ) :=
        Nat.cast_lt.mpr hnat3
      push_cast at hcast
      have heq : 6144 * (512 * (n : ℝ) ^ 2) ^ 3 = 6144 * 512 ^ 3 * (n : ℝ) ^ 6 := by ring
      rw [heq]
      have h1 : (n : ℝ) ^ 6 ≤ ((n : ℝ) + 1) ^ 6 := by
        have hcast1 : ((n + 1 : Nat) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
        rw [← hcast1]; exact hn_le
      nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 24)]
    have hmul_eq : rtEps n * ((2 ^ n : ℝ) * rtEps n ^ 2) = (2 ^ n : ℝ) * rtEps n ^ 3 := by ring
    rw [hmul_eq]
    unfold rtEps
    rw [inv_pow, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
    linarith
  exact ⟨n, hn_ge, hcond_a, by linarith⟩

/-! ## Section 4: Stage-by-Stage Diagonalization (`razTalOracle`, `razTalLang`) -/

/-- Default background oracle `zeroForrOracle`: places `zeroForrSlice n` on every slice `n ≥ 2`
(giving exact Forrelation `0`) and `false` on words of length `< 3`. -/
def zeroForrOracle (q : Word) : Bool :=
  if h : 3 ≤ q.length then
    match decodeForrQueryWord (q.length - 1) q with
    | some p => zeroForrSlice (q.length - 1) (by omega) p
    | none => false
  else false

/-- Every slice `n ≥ 2` of `zeroForrOracle` is identically `zeroForrSlice n`. -/
theorem oracleSlice_zeroForrOracle {n : Nat} (hn : 2 ≤ n) :
    oracleSlice zeroForrOracle n = zeroForrSlice n hn := by
  funext p
  unfold oracleSlice zeroForrOracle
  have hlen : (forrQueryWord n p).length = n + 1 := forrQueryWord_length n p
  have hge3 : 3 ≤ (forrQueryWord n p).length := by omega
  rw [dite_eq_left hge3]
  have haux : ∀ (q : Word) (m : Nat) (hm : m = q.length - 1) (hm2 : 2 ≤ m) (h3 : 3 ≤ q.length)
      (p' : ForrCoord m),
      decodeForrQueryWord m q = some p' →
        (match decodeForrQueryWord (q.length - 1) q with
          | some r => zeroForrSlice (q.length - 1) (by omega) r
          | none => false) = zeroForrSlice m hm2 p' := by
    intro q m hm hm2 h3 p' hdp
    subst hm; rw [hdp]
  exact haux (forrQueryWord n p) n (by omega) hn hge3 p (decodeForrQueryWord_forrQueryWord n p)

/-- Every slice `n ≥ 2` of `zeroForrOracle` has exact Forrelation `0`. -/
theorem forrelationSlice_zeroForrOracle {n : Nat} (hn : 2 ≤ n) :
    forrelationSlice n (oracleSlice zeroForrOracle n) = 0 := by
  rw [oracleSlice_zeroForrOracle hn]
  exact forrelationSlice_zeroForrSlice n hn

/-- Decode natural stage index `m` into a `PHSpec` (defaulting to `(0, 0, 0, 0, 0, 0)`). -/
def specOf (m : Nat) : PHSpec :=
  (Encodable.decode (α := PHSpec) m).getD (0, 0, 0, 0, 0, 0)

/-- Every `PHSpec` appears in the enumeration `specOf`. -/
theorem specOf_encode (spec : PHSpec) : specOf (Encodable.encode spec) = spec := by
  unfold specOf
  rw [Encodable.encodek]
  rfl

/-- Chosen stage length for `spec` above barrier `bound`. -/
noncomputable def chosenStageLen (spec : PHSpec) (bound : Nat) : Nat :=
  Classical.choose (exists_large_stage_for_ph_machine spec bound)

/-- Exact properties of `chosenStageLen spec bound`. -/
theorem chosenStageLen_spec (spec : PHSpec) (bound : Nat) :
    let n := chosenStageLen spec bound
    max bound 2 ≤ n ∧
      4 * (32 * switchingDepthParam spec.depth (spec.maxFuel n)
        (spec.gateBound n) (2 * 2 ^ n)) ^ spec.depth ≤ 2 * 2 ^ n ∧
      8 * rtEps n * ac0L1Level2Bound spec.depth (spec.maxFuel n) (spec.gateBound n) (2 * 2 ^ n) /
          Real.sqrt (2 ^ n : ℝ) +
        1 / (8 * Real.sqrt (2 ^ n : ℝ)) +
        256 / ((2 ^ n : ℝ) * rtEps n ^ 2) < rtEps n / 8 :=
  Classical.choose_spec (exists_large_stage_for_ph_machine spec bound)

/-- Chosen promise-satisfying counterexample slice defeating `spec` on unary input `1^n` over
background oracle `A_prev`, where `n = chosenStageLen spec bound`. -/
noncomputable def chosenStageSlice (spec : PHSpec) (bound : Nat) (A_prev : Word → Bool) :
    ForrCoord (chosenStageLen spec bound) → Bool :=
  let n := chosenStageLen spec bound
  let hst := chosenStageLen_spec spec bound
  let hn2 : 2 ≤ n := (Nat.le_max_right bound 2).trans hst.1
  let C := compileAlternating spec.code A_prev n spec.timeCoeff spec.timeExp
    (spec.witBound n) true spec.depth (List.replicate n true)
  let hC := ph_oracle_machine_to_ac0 spec.code A_prev n spec.timeCoeff spec.timeExp
    (spec.witBound n) true spec.depth (List.replicate n true)
  have hbw : C.bottomWidth ≤ spec.maxFuel n := by
    simpa only [List.length_replicate, PHSpec.maxFuel] using hC.2.1
  Classical.choose (exists_forrelation_promise_counterexample hn2 C hC.1 hbw hC.2.2.1
    hst.2.1 hst.2.2)

/-- Exact defeat and promise property of `chosenStageSlice spec bound A_prev`. -/
theorem chosenStageSlice_spec (spec : PHSpec) (bound : Nat) (A_prev : Word → Bool) :
    let n := chosenStageLen spec bound
    let slice := chosenStageSlice spec bound A_prev
    let C := compileAlternating spec.code A_prev n spec.timeCoeff spec.timeExp
      (spec.witBound n) true spec.depth (List.replicate n true)
    (rtEps n / 8 ≤ forrelationSlice n slice ∧ evalAC0OnForr C slice = false) ∨
    (|forrelationSlice n slice| ≤ rtEps n / 16 ∧ evalAC0OnForr C slice = true) := by
  let n := chosenStageLen spec bound
  let hst := chosenStageLen_spec spec bound
  let hn2 : 2 ≤ n := (Nat.le_max_right bound 2).trans hst.1
  let C := compileAlternating spec.code A_prev n spec.timeCoeff spec.timeExp
    (spec.witBound n) true spec.depth (List.replicate n true)
  let hC := ph_oracle_machine_to_ac0 spec.code A_prev n spec.timeCoeff spec.timeExp
    (spec.witBound n) true spec.depth (List.replicate n true)
  have hbw : C.bottomWidth ≤ spec.maxFuel n := by
    simpa only [List.length_replicate, PHSpec.maxFuel] using hC.2.1
  exact Classical.choose_spec (exists_forrelation_promise_counterexample hn2 C hC.1 hbw hC.2.2.1
    hst.2.1 hst.2.2)

/-- Recursive stage state `(bound_m, oracle_m)`: all slices of length `< bound_m` are frozen, and
stage `m + 1` defeats `specOf m` at length `n_m ≥ bound_m` while advancing the barrier strictly
past `max (n_m + 2) (maxFuel (specOf m) n_m + 1)`. -/
noncomputable def stageState : Nat → Nat × (Word → Bool)
  | 0 => (2, zeroForrOracle)
  | m + 1 =>
      let prev := stageState m
      let spec := specOf m
      let n := chosenStageLen spec prev.1
      let slice := chosenStageSlice spec prev.1 prev.2
      (max (n + 2) (spec.maxFuel n + 1), patchOracle prev.2 n slice)

/-- Stage barriers are strictly increasing by at least `2` at each step. -/
theorem stageState_bound_lt (m : Nat) : (stageState m).1 + 2 ≤ (stageState (m + 1)).1 := by
  simp only [stageState]
  have h1 := (chosenStageLen_spec (specOf m) (stageState m).1).1
  have h2 : (stageState m).1 ≤ chosenStageLen (specOf m) (stageState m).1 :=
    (Nat.le_max_left _ 2).trans h1
  have h3 : chosenStageLen (specOf m) (stageState m).1 + 2 ≤
      max (chosenStageLen (specOf m) (stageState m).1 + 2)
        ((specOf m).maxFuel (chosenStageLen (specOf m) (stageState m).1) + 1) :=
    Nat.le_max_left _ _
  omega

/-- Stage barrier lower bound: `2 * m + 2 ≤ (stageState m).1` for every `m`. -/
theorem stageState_bound_ge (m : Nat) : 2 * m + 2 ≤ (stageState m).1 := by
  induction m with
  | zero => simp [stageState]
  | succ m ih =>
      have h := stageState_bound_lt m
      omega

/-- Stage `m + 1` agrees with stage `m` on every word of length `< (stageState m).1`. -/
theorem stageState_oracle_step_agree (m : Nat) {q : Word} (hq : q.length < (stageState m).1) :
    (stageState (m + 1)).2 q = (stageState m).2 q := by
  simp only [stageState]
  have hle : (stageState m).1 ≤ chosenStageLen (specOf m) (stageState m).1 :=
    (Nat.le_max_left _ 2).trans (chosenStageLen_spec (specOf m) (stageState m).1).1
  exact patchOracle_eq_of_length_ne _ _ _ (by omega)

/-- Monotonicity of stage barriers: `m ≤ k → (stageState m).1 ≤ (stageState k).1`. -/
theorem stageState_bound_mono {m k : Nat} (hmk : m ≤ k) :
    (stageState m).1 ≤ (stageState k).1 := by
  induction k with
  | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; exact Nat.le_refl _
  | succ k ih =>
      by_cases heq : m = k + 1
      · subst heq; exact Nat.le_refl _
      · exact (ih (by omega)).trans (by have := stageState_bound_lt k; omega)

/-- Monotonicity of stage agreement: for every `m ≤ k` and every word `q` with
`q.length < (stageState m).1`, `(stageState k).2 q = (stageState m).2 q`. -/
theorem stageState_oracle_mono {m k : Nat} (hmk : m ≤ k) {q : Word}
    (hq : q.length < (stageState m).1) :
    (stageState k).2 q = (stageState m).2 q := by
  induction k with
  | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; rfl
  | succ k ih =>
      by_cases heq : m = k + 1
      · subst heq; rfl
      · have hle : m ≤ k := by omega
        have hbm : (stageState m).1 ≤ (stageState k).1 := stageState_bound_mono hle
        rw [stageState_oracle_step_agree k (Nat.lt_of_lt_of_le hq hbm), ih hle]

/-- Every slice `n ≥ 2` of every finite stage oracle `(stageState m).2` satisfies the Raz–Tal
Forrelation promise (`Φ ≥ ε(n)/8` or `|Φ| ≤ ε(n)/16`). -/
theorem stageState_promise (m : Nat) :
    ∀ n : Nat, 2 ≤ n →
      rtEps n / 8 ≤ forrelationSlice n (oracleSlice (stageState m).2 n) ∨
      |forrelationSlice n (oracleSlice (stageState m).2 n)| ≤ rtEps n / 16 := by
  induction m with
  | zero =>
      intro n hn
      right
      simp only [stageState]
      rw [forrelationSlice_zeroForrOracle hn, abs_zero]
      have := rtEps_pos (by omega : 1 ≤ n)
      linarith
  | succ m ih =>
      intro n hn
      simp only [stageState]
      let n_m := chosenStageLen (specOf m) (stageState m).1
      by_cases hEq : n = n_m
      · subst hEq
        rw [oracleSlice_patchOracle]
        rcases chosenStageSlice_spec (specOf m) (stageState m).1 (stageState m).2 with
          ⟨hYes, _⟩ | ⟨hNo, _⟩
        · exact Or.inl hYes
        · exact Or.inr hNo
      · have hslice_eq :
            oracleSlice (patchOracle (stageState m).2 n_m
              (chosenStageSlice (specOf m) (stageState m).1 (stageState m).2)) n =
            oracleSlice (stageState m).2 n := by
          funext p
          unfold oracleSlice
          exact patchOracle_eq_of_length_ne _ _ _ (by rw [forrQueryWord_length]; omega)
        rw [hslice_eq]
        exact ih n hn

/-- **The Raz–Tal Separating Oracle (`razTalOracle`):**
Limit oracle obtained by evaluating `(stageState (q.length + 1)).2 q`, where word `q` is already
permanently frozen. -/
noncomputable def razTalOracle (q : Word) : Bool :=
  (stageState (q.length + 1)).2 q

/-- Limit agreement theorem: `razTalOracle` agrees with `(stageState m).2` on every word of
length `< (stageState m).1`. -/
theorem razTalOracle_agree_stage (m : Nat) {q : Word} (hq : q.length < (stageState m).1) :
    razTalOracle q = (stageState m).2 q := by
  unfold razTalOracle
  have hq_frozen : q.length < (stageState (q.length + 1)).1 := by
    have := stageState_bound_ge (q.length + 1); omega
  rcases Nat.le_total m (q.length + 1) with hle | hle
  · exact stageState_oracle_mono hle hq
  · exact (stageState_oracle_mono hle hq_frozen).symm

/-- Every slice `n ≥ 2` of `razTalOracle` satisfies the Raz–Tal Forrelation promise
(`Φ ≥ ε(n)/8` or `|Φ| ≤ ε(n)/16`). -/
theorem razTalOracle_promise {n : Nat} (hn : 2 ≤ n) :
    rtEps n / 8 ≤ forrelationSlice n (oracleSlice razTalOracle n) ∨
    |forrelationSlice n (oracleSlice razTalOracle n)| ≤ rtEps n / 16 := by
  have hslice_eq : oracleSlice razTalOracle n = oracleSlice (stageState (n + 1)).2 n := by
    funext p
    unfold oracleSlice
    apply razTalOracle_agree_stage (n + 1)
    rw [forrQueryWord_length]
    have := stageState_bound_ge (n + 1); omega
  rw [hslice_eq]
  exact stageState_promise (n + 1) n hn

open scoped Classical in
/-- **The Raz–Tal Unary Forrelation Language (`razTalLang`):**
Accepts `x` iff `x = 1^n` with `n ≥ 2` and `Φ(oracleSlice razTalOracle n) ≥ ε(n) / 8`. -/
noncomputable def razTalLang (x : Word) : Bool :=
  decide (x = List.replicate x.length true ∧ 2 ≤ x.length ∧
    rtEps x.length / 8 ≤ forrelationSlice x.length (oracleSlice razTalOracle x.length))

/-- **No `PH` Oracle Machine Decides `razTalLang` Relative to `razTalOracle`:**
`¬ InPHA razTalOracle razTalLang`. -/
theorem razTalLang_not_inPHA : ¬ InPHA razTalOracle razTalLang := by
  rintro ⟨k, e, c_t, d_t, c_w, d_w, hdec⟩
  let spec : PHSpec := (k, e, c_t, d_t, c_w, d_w)
  let m : Nat := Encodable.encode spec
  have hspec_eq : specOf m = spec := specOf_encode spec
  let bound : Nat := (stageState m).1
  let A_prev : Word → Bool := (stageState m).2
  let n : Nat := chosenStageLen spec bound
  let slice : ForrCoord n → Bool := chosenStageSlice spec bound A_prev
  let x : Word := List.replicate n true
  have hn_spec := chosenStageLen_spec spec bound
  have hn2 : 2 ≤ n := (Nat.le_max_right bound 2).trans hn_spec.1
  have hn1 : 1 ≤ n := by omega
  have hx_len : x.length = n := List.length_replicate
  -- Show stage `m + 1` has oracle `patchOracle A_prev n slice` and barrier `≥ max (n+2) (maxFuel+1)`.
  have hst_next : stageState (m + 1) =
      (max (n + 2) (spec.maxFuel n + 1), patchOracle A_prev n slice) := by
    have haux : ∀ s : PHSpec, specOf m = s →
        stageState (m + 1) =
          (max (chosenStageLen s bound + 2) (s.maxFuel (chosenStageLen s bound) + 1),
            patchOracle A_prev (chosenStageLen s bound) (chosenStageSlice s bound A_prev)) := by
      intro s hs
      unfold stageState
      dsimp only [bound, A_prev]
      rw [hs]
    exact haux spec hspec_eq
  have hbound_n : n + 1 < (stageState (m + 1)).1 := by
    rw [hst_next]; dsimp only; omega
  have hbound_fuel : spec.maxFuel n < (stageState (m + 1)).1 := by
    rw [hst_next]; dsimp only; omega
  -- `razTalOracle` agrees with `patchOracle A_prev n slice` on slice `n` AND on all queries `< maxFuel`.
  have hslice_eq : oracleSlice razTalOracle n = slice := by
    funext p
    unfold oracleSlice
    have hq_lt : (forrQueryWord n p).length < (stageState (m + 1)).1 := by
      rw [forrQueryWord_length]; exact hbound_n
    rw [razTalOracle_agree_stage (m + 1) hq_lt, hst_next]
    exact congrFun (oracleSlice_patchOracle A_prev n slice) p
  have hagree_fuel : ∀ q : Word,
      q.length < altMaxFuel c_t d_t (c_w * (x.length + 1) ^ d_w) k x.length →
      razTalOracle q = patchOracle A_prev n slice q := by
    intro q hq
    have hq_lt : q.length < (stageState (m + 1)).1 := by
      rw [hx_len] at hq
      have hmf : altMaxFuel c_t d_t (c_w * (n + 1) ^ d_w) k n = spec.maxFuel n := rfl
      rw [hmf] at hq
      exact Nat.lt_trans hq hbound_fuel
    rw [razTalOracle_agree_stage (m + 1) hq_lt, hst_next]
  -- Evaluate `hdec x` and compare against the compiled `AC⁰` formula `C`.
  let C := compileAlternating e A_prev n c_t d_t (spec.witBound n) true k x
  have hC_sem : evalAC0OnForr C slice = true ↔
      evalAlternating (patchOracle A_prev n slice) e c_t d_t (spec.witBound n) true k x :=
    (ph_oracle_machine_to_ac0 e A_prev n c_t d_t (spec.witBound n) true k x).2.2.2 slice
  have hdec_x : razTalLang x = true ↔ evalAC0OnForr C slice = true := by
    have h1 := hdec x
    have h2 := evalAlternating_eq_of_oracle_agree_lt e c_t d_t (c_w * (x.length + 1) ^ d_w)
      razTalOracle (patchOracle A_prev n slice) true k x hagree_fuel
    have hwb : c_w * (x.length + 1) ^ d_w = spec.witBound n := by
      rw [hx_len]; rfl
    rw [hwb] at h1 h2
    exact h1.trans (h2.trans hC_sem.symm)
  -- Compare with `chosenStageSlice_spec`.
  have hdefeat := chosenStageSlice_spec spec bound A_prev
  rcases hdefeat with ⟨hYes, hCfalse⟩ | ⟨hNo, hCtrue⟩
  · have hLtrue : razTalLang x = true := by
      unfold razTalLang
      rw [decide_eq_true_eq]
      refine ⟨by simp [x], by omega, ?_⟩
      rw [hx_len, hslice_eq]
      exact hYes
    have hCtrue' : evalAC0OnForr C slice = true := hdec_x.mp hLtrue
    exact Bool.false_ne_true (hCfalse.symm.trans hCtrue')
  · have hLtrue : razTalLang x = true := hdec_x.mpr hCtrue
    unfold razTalLang at hLtrue
    rw [decide_eq_true_eq] at hLtrue
    have hΦ_ge : rtEps n / 8 ≤ forrelationSlice n slice := by
      have hL := hLtrue.2.2
      generalize hlen : x.length = L at hL
      rw [hx_len] at hlen; subst hlen
      rw [hslice_eq] at hL; exact hL
    have hΦ_le : forrelationSlice n slice ≤ rtEps n / 16 := (abs_le.mp hNo).2
    have heps_pos : 0 < rtEps n := rtEps_pos hn1
    linarith

/-- Immediate corollary: `razTalLang ∉ P^{razTalOracle}`. -/
theorem razTalLang_not_inPA : ¬ InPA razTalOracle razTalLang :=
  fun h => razTalLang_not_inPHA (inPA_imp_inPHA h)

/-- Immediate corollary: `razTalLang ∉ NP^{razTalOracle}`. -/
theorem razTalLang_not_inNPA : ¬ InNPA razTalOracle razTalLang :=
  fun h => razTalLang_not_inPHA (inNPA_imp_inPHA h)

/-! ## Section 5: Uniform Elementary-Gate `BQP^A`, Non-Vacuity, and Main Separation Theorem -/

/-- Elementary quantum gate or diagonal oracle phase query acting on qubit indices in `Nat`.
The non-oracle gates `{X, CNOT, CCNOT, H, cH0}` form a finite universal real-orthogonal gate
basis; out-of-range or colliding wire indices act as the identity, while `WellFormed` enforces
strict in-bounds and distinct-wire indices. -/
inductive ElemQuantumGate : Type where
  -- Pauli-`X` bit flip on qubit `t`.
  | x (t : Nat)
  -- Controlled-NOT flipping `t` when `c = true`.
  | cnot (c t : Nat)
  -- Toffoli (CCNOT) flipping `t` when `c₁ = true` and `c₂ = true`.
  | ccnot (c₁ c₂ t : Nat)
  -- Single-qubit Hadamard `H` on qubit `t`.
  | hadamard (t : Nat)
  -- Controlled-Hadamard applying `H` to `t` when `c = false`.
  | ch0 (c t : Nat)
  -- Diagonal oracle phase query `|z⟩ ↦ (-1)^{A(z(w₀), …, z(w_{m-1}))} |z⟩` on `wires`.
  | oracleQuery (wires : List Nat)
  deriving DecidableEq

/-- Indicator returning `true` iff an elementary quantum gate is an oracle phase query. -/
def ElemQuantumGate.isQuery : ElemQuantumGate → Bool
  | .oracleQuery _ => true
  | _ => false

/-- Indicator returning `true` iff an elementary quantum gate is classical reversible
(`X`, `CNOT`, or `CCNOT`). -/
def ElemQuantumGate.isClassical : ElemQuantumGate → Bool
  | .x _ | .cnot _ _ | .ccnot _ _ _ => true
  | _ => false

/-- Well-formedness of an `ElemQuantumGate` on `q` qubits: all wire indices lie in `0..q-1`,
controlled gates have control(s) distinct from target, and oracle queries read at most `q`
wires. -/
def ElemQuantumGate.WellFormed (q : Nat) : ElemQuantumGate → Prop
  | .x t => t < q
  | .cnot c t => c < q ∧ t < q ∧ c ≠ t
  | .ccnot c₁ c₂ t => c₁ < q ∧ c₂ < q ∧ t < q ∧ c₁ ≠ t ∧ c₂ ≠ t
  | .hadamard t => t < q
  | .ch0 c t => c < q ∧ t < q ∧ c ≠ t
  | .oracleQuery wires => wires.length ≤ q ∧ ∀ w ∈ wires, w < q

/-- Elementary quantum query circuit on `n` input qubits (initialized to `|x⟩`) and `numAncillas`
clean `|0⟩`-initialized ancillas (total `n + numAncillas` qubits), measuring computational-basis
qubit `outQubit` after executing `gates` in order. -/
structure ElemQuantumCircuit : Type where
  -- Number of clean `|0⟩`-initialized ancilla qubits beyond the `n` input qubits.
  numAncillas : Nat
  -- Index of the designated measured output qubit.
  outQubit : Nat
  -- Ordered list of elementary gates and oracle phase queries.
  gates : List ElemQuantumGate
  deriving DecidableEq

/-- Total qubit count `n + C.numAncillas` of `C` on inputs of length `n`. -/
def ElemQuantumCircuit.numQubits (C : ElemQuantumCircuit) (n : Nat) : Nat := n + C.numAncillas

/-- Actual elementary gate count `C.gates.length` of `C`. -/
def ElemQuantumCircuit.gateCount (C : ElemQuantumCircuit) : Nat := C.gates.length

/-- Actual oracle query count of `C`. -/
def ElemQuantumCircuit.numQueries (C : ElemQuantumCircuit) : Nat :=
  C.gates.countP ElemQuantumGate.isQuery

/-- Well-formedness of an `ElemQuantumCircuit` on input length `n`. -/
def ElemQuantumCircuit.WellFormed (C : ElemQuantumCircuit) (n : Nat) : Prop :=
  C.outQubit < n + C.numAncillas ∧ ∀ g ∈ C.gates, g.WellFormed (n + C.numAncillas)

/-! ### `Primcodable` Encoding for Uniform Elementary Quantum Circuits -/

/-- Sum-and-product representation of `ElemQuantumGate` used for `Primcodable`. -/
abbrev ElemQuantumGateRep : Type :=
  Nat ⊕ (Nat × Nat) ⊕ (Nat × Nat × Nat) ⊕ Nat ⊕ (Nat × Nat) ⊕ List Nat

/-- Equivalence between `ElemQuantumGate` and `ElemQuantumGateRep`. -/
def elemQuantumGateEquiv : ElemQuantumGate ≃ ElemQuantumGateRep where
  toFun
    | .x t => Sum.inl t
    | .cnot c t => Sum.inr (Sum.inl (c, t))
    | .ccnot c₁ c₂ t => Sum.inr (Sum.inr (Sum.inl (c₁, c₂, t)))
    | .hadamard t => Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))
    | .ch0 c t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, t)))))
    | .oracleQuery ws => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ws))))
  invFun
    | Sum.inl t => .x t
    | Sum.inr (Sum.inl (c, t)) => .cnot c t
    | Sum.inr (Sum.inr (Sum.inl (c₁, c₂, t))) => .ccnot c₁ c₂ t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => .hadamard t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, t))))) => .ch0 c t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ws)))) => .oracleQuery ws
  left_inv g := by cases g <;> rfl
  right_inv r := by rcases r with t | (⟨c, t⟩ | (⟨c₁, c₂, t⟩ | (t | (⟨c, t⟩ | ws)))) <;> rfl

/-- `Primcodable` instance on `ElemQuantumGate`. -/
instance instPrimcodableElemQuantumGate : Primcodable ElemQuantumGate :=
  Primcodable.ofEquiv ElemQuantumGateRep elemQuantumGateEquiv

/-- Product representation of `ElemQuantumCircuit` used for `Primcodable`. -/
abbrev ElemQuantumCircuitRep : Type := Nat × Nat × List ElemQuantumGate

/-- Equivalence between `ElemQuantumCircuit` and `ElemQuantumCircuitRep`. -/
def elemQuantumCircuitEquiv : ElemQuantumCircuit ≃ ElemQuantumCircuitRep where
  toFun C := (C.numAncillas, C.outQubit, C.gates)
  invFun r := ⟨r.1, r.2.1, r.2.2⟩
  left_inv C := by cases C; rfl
  right_inv r := by rcases r with ⟨_, _, _⟩; rfl

/-- `Primcodable` instance on `ElemQuantumCircuit`. -/
instance instPrimcodableElemQuantumCircuit : Primcodable ElemQuantumCircuit :=
  Primcodable.ofEquiv ElemQuantumCircuitRep elemQuantumCircuitEquiv

/-- `ElemQuantumGate.x` is primitive recursive. -/
private theorem primrec_elemGate_x : Primrec ElemQuantumGate.x :=
  (Primrec.of_equiv_symm (e := elemQuantumGateEquiv)).comp Primrec.sumInl

/-- `ElemQuantumGate.cnot` is primitive recursive. -/
private theorem primrec_elemGate_cnot : Primrec₂ ElemQuantumGate.cnot :=
  (Primrec.of_equiv_symm (e := elemQuantumGateEquiv)).comp (Primrec.sumInr.comp Primrec.sumInl)

/-- `ElemQuantumGate.ccnot` is primitive recursive on `Nat × Nat × Nat`. -/
private theorem primrec_elemGate_ccnot :
    Primrec (fun p : Nat × Nat × Nat => ElemQuantumGate.ccnot p.1 p.2.1 p.2.2) :=
  (Primrec.of_equiv_symm (e := elemQuantumGateEquiv)).comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl))

/-- `ElemQuantumGate.hadamard` is primitive recursive. -/
private theorem primrec_elemGate_hadamard : Primrec ElemQuantumGate.hadamard :=
  (Primrec.of_equiv_symm (e := elemQuantumGateEquiv)).comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl)))

/-- `ElemQuantumGate.ch0` is primitive recursive. -/
private theorem primrec_elemGate_ch0 : Primrec₂ ElemQuantumGate.ch0 :=
  (Primrec.of_equiv_symm (e := elemQuantumGateEquiv)).comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp
      (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl))))

/-- `ElemQuantumGate.oracleQuery` is primitive recursive. -/
private theorem primrec_elemGate_oracleQuery : Primrec ElemQuantumGate.oracleQuery :=
  (Primrec.of_equiv_symm (e := elemQuantumGateEquiv)).comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp
      (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInr))))

/-- `ElemQuantumCircuit.mk` is primitive recursive on `ElemQuantumCircuitRep`. -/
private theorem primrec_elemCircuit_mk :
    Primrec (fun r : ElemQuantumCircuitRep => ElemQuantumCircuit.mk r.1 r.2.1 r.2.2) :=
  Primrec.of_equiv_symm (e := elemQuantumCircuitEquiv)

/-! ### Exact Orthogonal Quantum Semantics of `ElemQuantumCircuit` -/

/-- Flip bit `t` of a `q`-bit vector `z`. -/
def flipBit {q : Nat} (z : BitVecN q) (t : Fin q) : BitVecN q :=
  Function.update z t (!(z t))

/-- `flipBit` is an involution on `BitVecN q`. -/
@[simp] theorem flipBit_invol {q : Nat} (z : BitVecN q) (t : Fin q) :
    flipBit (flipBit z t) t = z := by
  funext i; by_cases hi : i = t
  · subst hi; simp [flipBit]
  · simp [flipBit, hi]

/-- Classical reversible basis action of an `ElemQuantumGate` on `BitVecN q`. -/
def execClassicalGate (q : Nat) (g : ElemQuantumGate) (z : BitVecN q) : BitVecN q :=
  match g with
  | .x t => if ht : t < q then flipBit z ⟨t, ht⟩ else z
  | .cnot c t =>
      if h : c < q ∧ t < q ∧ c ≠ t then
        if z ⟨c, h.1⟩ then flipBit z ⟨t, h.2.1⟩ else z
      else z
  | .ccnot c₁ c₂ t =>
      if h : c₁ < q ∧ c₂ < q ∧ t < q ∧ c₁ ≠ t ∧ c₂ ≠ t then
        if z ⟨c₁, h.1⟩ && z ⟨c₂, h.2.1⟩ then flipBit z ⟨t, h.2.2.1⟩ else z
      else z
  | _ => z

/-- Every `execClassicalGate` is an involution on `BitVecN q`. -/
theorem execClassicalGate_invol (q : Nat) (g : ElemQuantumGate) (z : BitVecN q) :
    execClassicalGate q g (execClassicalGate q g z) = z := by
  cases g with
  | x t =>
      simp only [execClassicalGate]
      by_cases ht : t < q <;> simp [ht]
  | cnot c t =>
      by_cases h : c < q ∧ t < q ∧ c ≠ t
      · rcases h with ⟨hcq, htq, hne_nat⟩
        have hstep : ∀ w : BitVecN q, execClassicalGate q (ElemQuantumGate.cnot c t) w =
            if w ⟨c, hcq⟩ then flipBit w ⟨t, htq⟩ else w := fun w => by
          simp [execClassicalGate, hcq, htq, hne_nat]
        rw [hstep, hstep]
        have hne : (⟨c, hcq⟩ : Fin q) ≠ ⟨t, htq⟩ := fun heq => hne_nat (Fin.mk.inj heq)
        cases hc : z ⟨c, hcq⟩
        · simp [hc]
        · have hc' : flipBit z ⟨t, htq⟩ ⟨c, hcq⟩ = true := by simp [flipBit, hne, hc]
          simp [hc, hc']
      · simp [execClassicalGate, h]
  | ccnot c₁ c₂ t =>
      by_cases h : c₁ < q ∧ c₂ < q ∧ t < q ∧ c₁ ≠ t ∧ c₂ ≠ t
      · rcases h with ⟨h1, h2, htq, hne1_n, hne2_n⟩
        have hstep : ∀ w : BitVecN q, execClassicalGate q (ElemQuantumGate.ccnot c₁ c₂ t) w =
            if w ⟨c₁, h1⟩ && w ⟨c₂, h2⟩ then flipBit w ⟨t, htq⟩ else w := fun w => by
          simp [execClassicalGate, h1, h2, htq, hne1_n, hne2_n]
        rw [hstep, hstep]
        have hne1 : (⟨c₁, h1⟩ : Fin q) ≠ ⟨t, htq⟩ := fun heq => hne1_n (Fin.mk.inj heq)
        have hne2 : (⟨c₂, h2⟩ : Fin q) ≠ ⟨t, htq⟩ := fun heq => hne2_n (Fin.mk.inj heq)
        cases hc : z ⟨c₁, h1⟩ && z ⟨c₂, h2⟩
        · simp [hc]
        · have hc' : (flipBit z ⟨t, htq⟩ ⟨c₁, h1⟩ && flipBit z ⟨t, htq⟩ ⟨c₂, h2⟩) = true := by
            simp [flipBit, hne1, hne2, hc]
          simp [hc, hc']
      · simp [execClassicalGate, h]
  | hadamard _ | ch0 _ _ | oracleQuery _ => rfl

/-- Left-to-right composition of classical reversible gate actions on `BitVecN q`. -/
def execClassicalList (q : Nat) : List ElemQuantumGate → BitVecN q → BitVecN q
  | [], z => z
  | g :: gs, z => execClassicalList q gs (execClassicalGate q g z)

/-- `execClassicalList` distributes over list concatenation. -/
theorem execClassicalList_append (q : Nat) (gs₁ gs₂ : List ElemQuantumGate) (z : BitVecN q) :
    execClassicalList q (gs₁ ++ gs₂) z = execClassicalList q gs₂ (execClassicalList q gs₁ z) := by
  induction gs₁ generalizing z with
  | nil => rfl
  | cons g gs₁ ih => exact ih (execClassicalGate q g z)

/-- Single-qubit Hadamard `H` acting on qubit `t` of a `q`-qubit real state vector. -/
noncomputable def applyHadamard1 {q : Nat} (t : Fin q) (ψ : BitVecN q → ℝ) (z : BitVecN q) : ℝ :=
  (Real.sqrt 2)⁻¹ *
    (ψ (Function.update z t false) + boolSign (z t) * ψ (Function.update z t true))

/-- Single-qubit Hadamard preserves squared Euclidean norm on `BitVecN q`. -/
theorem applyHadamard1_norm_sq {q : Nat} (t : Fin q) (ψ : BitVecN q → ℝ) :
    ∑ z : BitVecN q, applyHadamard1 t ψ z ^ 2 = ∑ z : BitVecN q, ψ z ^ 2 := by
  let e : BitVecN q ≃ (Bool × ({i : Fin q // i ≠ t} → Bool)) :=
    { toFun := fun z => (z t, fun i => z i.1)
      invFun := fun p i => if h : i = t then p.1 else p.2 ⟨i, h⟩
      left_inv := fun z => by funext i; dsimp only; split_ifs with h; exact h ▸ rfl; rfl
      right_inv := fun p => Prod.ext (by simp) (funext fun i => by simp [i.2]) }
  rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  congr 1; funext rest
  simp only [Fintype.sum_bool, applyHadamard1]
  have hval : ∀ b : Bool, e.symm (b, rest) t = b := fun b => by simp [e]
  have hupd : ∀ b b' : Bool, Function.update (e.symm (b, rest)) t b' = e.symm (b', rest) := by
    intro b b'; funext i; simp only [Function.update, e, Equiv.coe_fn_symm_mk]
    split_ifs with hi
    · subst hi; rfl
    · rfl
  rw [hval true, hval false, hupd true false, hupd true true, hupd false false, hupd false true]
  simp only [boolSign, ↓reduceIte, Bool.false_eq_true]
  have h2 : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  calc
    ((Real.sqrt 2)⁻¹ * (ψ (e.symm (false, rest)) + -1 * ψ (e.symm (true, rest)))) ^ 2 +
        ((Real.sqrt 2)⁻¹ * (ψ (e.symm (false, rest)) + 1 * ψ (e.symm (true, rest)))) ^ 2
        = ((Real.sqrt 2)⁻¹) ^ 2 *
            (2 * (ψ (e.symm (true, rest)) ^ 2 + ψ (e.symm (false, rest)) ^ 2)) := by ring
    _ = ψ (e.symm (true, rest)) ^ 2 + ψ (e.symm (false, rest)) ^ 2 := by rw [h2]; ring

/-- Controlled-Hadamard applying `H` to `t` when `c = false` and identity when `c = true`. -/
noncomputable def applyCH0 {q : Nat} (c t : Fin q) (ψ : BitVecN q → ℝ) (z : BitVecN q) : ℝ :=
  if z c then ψ z else applyHadamard1 t ψ z

/-- Controlled-Hadamard (`c ≠ t`) preserves squared Euclidean norm on `BitVecN q`. -/
theorem applyCH0_norm_sq {q : Nat} {c t : Fin q} (hct : c ≠ t) (ψ : BitVecN q → ℝ) :
    ∑ z : BitVecN q, applyCH0 c t ψ z ^ 2 = ∑ z : BitVecN q, ψ z ^ 2 := by
  let ψ0 : BitVecN q → ℝ := fun z => if z c then 0 else ψ z
  let ψ1 : BitVecN q → ℝ := fun z => if z c then ψ z else 0
  have hterm : ∀ z : BitVecN q, applyCH0 c t ψ z ^ 2 = applyHadamard1 t ψ0 z ^ 2 + ψ1 z ^ 2 := by
    intro z
    have hc0 : Function.update z t false c = z c := Function.update_of_ne hct _ _
    have hc1 : Function.update z t true c = z c := Function.update_of_ne hct _ _
    cases hzc : z c
    · simp only [applyCH0, hzc, Bool.false_eq_true, ↓reduceIte, ψ1, zero_pow two_ne_zero, add_zero]
      congr 1; simp only [applyHadamard1, ψ0, hc0, hc1, hzc, Bool.false_eq_true, ↓reduceIte]
    · simp only [applyCH0, hzc, ↓reduceIte, ψ1]
      have h0 : applyHadamard1 t ψ0 z = 0 := by simp [applyHadamard1, ψ0, hc0, hc1, hzc]
      rw [h0]; ring
  simp_rw [hterm]; rw [Finset.sum_add_distrib, applyHadamard1_norm_sq, ← Finset.sum_add_distrib]
  congr 1; funext z; cases hzc : z c <;> simp [ψ0, ψ1, hzc]

/-- Exact real-orthogonal action of a single `ElemQuantumGate` on a `q`-qubit state vector. -/
noncomputable def applyElemGate (q : Nat) (A : Word → Bool) (g : ElemQuantumGate)
    (ψ : BitVecN q → ℝ) : BitVecN q → ℝ :=
  match g with
  | .x _ | .cnot _ _ | .ccnot _ _ _ => fun z => ψ (execClassicalGate q g z)
  | .hadamard t => if ht : t < q then applyHadamard1 ⟨t, ht⟩ ψ else ψ
  | .ch0 c t => if h : c < q ∧ t < q ∧ c ≠ t then applyCH0 ⟨c, h.1⟩ ⟨t, h.2.1⟩ ψ else ψ
  | .oracleQuery wires =>
      phaseOracleApply
        (fun z => A (wires.map fun w => if hw : w < q then z ⟨w, hw⟩ else false)) ψ

/-- Every `ElemQuantumGate` preserves squared Euclidean norm. -/
theorem applyElemGate_norm_sq (q : Nat) (A : Word → Bool) (g : ElemQuantumGate)
    (ψ : BitVecN q → ℝ) :
    ∑ z : BitVecN q, applyElemGate q A g ψ z ^ 2 = ∑ z : BitVecN q, ψ z ^ 2 := by
  have hcl : ∀ (g₀ : ElemQuantumGate),
      (∑ z : BitVecN q, ψ (execClassicalGate q g₀ z) ^ 2) = ∑ z : BitVecN q, ψ z ^ 2 := fun g₀ =>
    Equiv.sum_comp
      ⟨execClassicalGate q g₀, execClassicalGate q g₀, execClassicalGate_invol q g₀,
        execClassicalGate_invol q g₀⟩ (fun z => ψ z ^ 2)
  cases g with
  | x t => exact hcl (.x t)
  | cnot c t => exact hcl (.cnot c t)
  | ccnot c₁ c₂ t => exact hcl (.ccnot c₁ c₂ t)
  | hadamard t =>
      simp only [applyElemGate]; split_ifs with ht
      · exact applyHadamard1_norm_sq ⟨t, ht⟩ ψ
      · rfl
  | ch0 c t =>
      simp only [applyElemGate]; split_ifs with h
      · exact applyCH0_norm_sq (fun heq => h.2.2 (Fin.mk.inj heq)) ψ
      · rfl
  | oracleQuery wires => exact phaseOracle_norm_sq _ ψ

/-- Left-to-right quantum state evolution under a list of `ElemQuantumGate`s. -/
noncomputable def applyElemGates (q : Nat) (A : Word → Bool) :
    List ElemQuantumGate → (BitVecN q → ℝ) → (BitVecN q → ℝ)
  | [], ψ => ψ
  | g :: gs, ψ => applyElemGates q A gs (applyElemGate q A g ψ)

/-- `applyElemGates` distributes over list concatenation. -/
theorem applyElemGates_append (q : Nat) (A : Word → Bool)
    (gs₁ gs₂ : List ElemQuantumGate) (ψ : BitVecN q → ℝ) :
    applyElemGates q A (gs₁ ++ gs₂) ψ =
      applyElemGates q A gs₂ (applyElemGates q A gs₁ ψ) := by
  induction gs₁ generalizing ψ with
  | nil => rfl
  | cons g gs₁ ih => exact ih (applyElemGate q A g ψ)

/-- Every list of `ElemQuantumGate`s preserves squared Euclidean norm. -/
theorem applyElemGates_norm_sq (q : Nat) (A : Word → Bool)
    (gs : List ElemQuantumGate) (ψ : BitVecN q → ℝ) :
    ∑ z : BitVecN q, applyElemGates q A gs ψ z ^ 2 = ∑ z : BitVecN q, ψ z ^ 2 := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih => rw [applyElemGates, ih, applyElemGate_norm_sq]

/-- Pullback of any computational-basis measurement event through a purely classical reversible
gate list `gs`. -/
theorem applyElemGates_classical_sum (q : Nat) (A : Word → Bool)
    (gs : List ElemQuantumGate) (hcl : ∀ g ∈ gs, g.isClassical = true) :
    ∀ (P : BitVecN q → Bool) (ψ : BitVecN q → ℝ),
      (∑ z : BitVecN q, if P z then applyElemGates q A gs ψ z ^ 2 else 0) =
        ∑ z : BitVecN q, if P (execClassicalList q gs z) then ψ z ^ 2 else 0 := by
  induction gs with
  | nil => intro P ψ; rfl
  | cons g gs ih =>
      intro P ψ
      have hg : g.isClassical = true := hcl g (List.mem_cons_self ..)
      have hgs : ∀ g' ∈ gs, g'.isClassical = true :=
        fun g' hg' => hcl g' (List.mem_cons_of_mem _ hg')
      rw [applyElemGates, ih hgs P (applyElemGate q A g ψ)]
      have happ : applyElemGate q A g ψ = fun z => ψ (execClassicalGate q g z) := by
        cases g <;> simp [ElemQuantumGate.isClassical] at hg <;> rfl
      rw [happ]
      let e : BitVecN q ≃ BitVecN q :=
        ⟨execClassicalGate q g, execClassicalGate q g,
          execClassicalGate_invol q g, execClassicalGate_invol q g⟩
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl; intro w _
      dsimp only [e, Equiv.coe_fn_mk, execClassicalList]
      rw [execClassicalGate_invol]
      rfl

/-- Initial computational basis state `|x⟩ ⊗ |0^a⟩` on `x.length + a` qubits. -/
def initWordKet (x : Word) (a : Nat) (z : BitVecN (x.length + a)) : ℝ :=
  if (∀ i : Fin x.length, z ⟨i.1, by omega⟩ = x[i.1]'i.2) ∧
     (∀ j : Fin a, z ⟨x.length + j.1, by omega⟩ = false) then 1 else 0

/-- Canonical computational basis vector `x ++ 0^a` in `BitVecN (x.length + a)`. -/
def initWordVec (x : Word) (a : Nat) : BitVecN (x.length + a) :=
  fun i => if h : i.1 < x.length then x[i.1]'h else false

/-- `initWordKet x a` is the indicator of `initWordVec x a`. -/
theorem initWordKet_eq_ite (x : Word) (a : Nat) (z : BitVecN (x.length + a)) :
    initWordKet x a z = if z = initWordVec x a then 1 else 0 := by
  unfold initWordKet
  have hiff :
      ((∀ i : Fin x.length, z ⟨i.1, by omega⟩ = x[i.1]'i.2) ∧
       (∀ j : Fin a, z ⟨x.length + j.1, by omega⟩ = false)) ↔ z = initWordVec x a := by
    constructor
    · rintro ⟨hx, ha⟩; funext i; unfold initWordVec
      split_ifs with hi
      · exact hx ⟨i.1, hi⟩
      · have hidx : (⟨x.length + (i.1 - x.length), by omega⟩ : Fin (x.length + a)) = i := by
          ext; dsimp only; omega
        simpa [hidx] using ha ⟨i.1 - x.length, by omega⟩
    · rintro rfl
      exact ⟨fun i => by simp [initWordVec, i.isLt],
        fun j => by simp only [initWordVec]; exact dite_eq_right (by omega)⟩
  by_cases hz : z = initWordVec x a
  · rw [ite_eq_left (hiff.mpr hz), ite_eq_left hz]
  · rw [ite_eq_right (mt hiff.mp hz), ite_eq_right hz]

/-- `initWordKet x a` has exact unit norm. -/
theorem initWordKet_norm_sq (x : Word) (a : Nat) :
    ∑ z : BitVecN (x.length + a), initWordKet x a z ^ 2 = 1 := by
  simp_rw [initWordKet_eq_ite]; simp

/-- Final quantum state vector of `C : ElemQuantumCircuit` on input word `x` relative to `A`. -/
noncomputable def runElemCircuit (C : ElemQuantumCircuit) (A : Word → Bool) (x : Word) :
    BitVecN (x.length + C.numAncillas) → ℝ :=
  applyElemGates (x.length + C.numAncillas) A C.gates (initWordKet x C.numAncillas)

/-- The final state of every `ElemQuantumCircuit` has exact unit norm. -/
theorem runElemCircuit_norm_sq (C : ElemQuantumCircuit) (A : Word → Bool) (x : Word) :
    ∑ z : BitVecN (x.length + C.numAncillas), runElemCircuit C A x z ^ 2 = 1 := by
  unfold runElemCircuit; rw [applyElemGates_norm_sq, initWordKet_norm_sq]

/-- Acceptance probability of `C : ElemQuantumCircuit` on input `x` relative to oracle `A`:
probability of measuring `true` on the designated output qubit `C.outQubit`. -/
noncomputable def elemAcceptProb (C : ElemQuantumCircuit) (A : Word → Bool) (x : Word) : ℝ :=
  if ho : C.outQubit < x.length + C.numAncillas then
    ∑ z : BitVecN (x.length + C.numAncillas),
      if z ⟨C.outQubit, ho⟩ then runElemCircuit C A x z ^ 2 else 0
  else 0

/-- Every `ElemQuantumCircuit` has acceptance probability in `[0, 1]`. -/
theorem elemAcceptProb_bounds (C : ElemQuantumCircuit) (A : Word → Bool) (x : Word) :
    0 ≤ elemAcceptProb C A x ∧ elemAcceptProb C A x ≤ 1 := by
  unfold elemAcceptProb; split_ifs with ho
  · refine ⟨Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity, ?_⟩
    calc
      (∑ z : BitVecN (x.length + C.numAncillas),
          if z ⟨C.outQubit, ho⟩ then runElemCircuit C A x z ^ 2 else 0)
          ≤ ∑ z : BitVecN (x.length + C.numAncillas), runElemCircuit C A x z ^ 2 :=
        Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact sq_nonneg _]
      _ = 1 := runElemCircuit_norm_sq C A x
  · norm_num

/-! ### Non-Vacuous Uniform `InBQPA` Definition & Three Non-Vacuity Theorems -/

/-- Relativized bounded-error quantum polynomial time (`BQP^A`): `L` is decided with two-sided
error `≤ 1/3` by a primitive-recursively uniform (`Primrec`) length-indexed family of well-formed
elementary quantum query circuits `C : Nat → ElemQuantumCircuit` over the finite universal real
gate set `{X, CNOT, CCNOT, H, cH0}` plus diagonal oracle phase queries, initialized to
`|x⟩ ⊗ |0^{a(|x|)}⟩` and measuring a single output qubit `outQubit`, with polynomially bounded
qubit count, query count, and actual gate-list length `gates.length`. -/
def InBQPA (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (c_q d_q c_qry d_qry c_g d_g : Nat) (C : Nat → ElemQuantumCircuit),
    Primrec C ∧
    (∀ n : Nat,
      (C n).WellFormed n ∧
      (C n).numQubits n ≤ c_q * (n + 1) ^ d_q ∧
      (C n).numQueries ≤ c_qry * (n + 1) ^ d_qry ∧
      (C n).gateCount ≤ c_g * (n + 1) ^ d_g) ∧
    (∀ x : Word,
      (L x = true → (2 / 3 : ℝ) ≤ elemAcceptProb (C x.length) A x) ∧
      (L x = false → elemAcceptProb (C x.length) A x ≤ 1 / 3))

/-- **Uniform Unary Diagonalization Non-Vacuity (`inBQPA_nonvacuous_unary`):**
For every oracle `A : Word → Bool`, there exists a **unary** language `L` that is NOT in
`InBQPA A`. In particular, uniform `InBQPA` circuits cannot cheat by hardcoding unary slices
`L(1^n)`. -/
theorem inBQPA_nonvacuous_unary (A : Word → Bool) :
    ∃ L : Word → Bool,
      (∀ x : Word, L x = true → x = List.replicate x.length true) ∧ ¬ InBQPA A L := by
  classical
  let diagL : Word → Bool := fun x =>
    if x = List.replicate x.length true then
      let code := Denumerable.ofNat Nat.Partrec.Code x.length
      if ∃ m : Nat, m ∈ code.eval x.length ∧
          ∃ C : ElemQuantumCircuit, Encodable.decode m = some C ∧
            (1 / 2 : ℝ) ≤ elemAcceptProb C A x then
        false
      else true
    else false
  refine ⟨diagL, ?_, ?_⟩
  · intro x hx; dsimp only [diagL] at hx
    by_cases h1 : x = List.replicate x.length true
    · exact h1
    · rw [ite_eq_right h1] at hx; cases hx
  · rintro ⟨_, _, _, _, _, _, C, hprim, _, hdec⟩
    have hpart : Nat.Partrec (fun n => Part.some (Encodable.encode (C n))) :=
      Nat.Partrec.of_primrec (Primrec.nat_iff.mp (Primrec.encode_iff.mpr hprim))
    obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp hpart
    let e : Nat := Encodable.encode code
    let x : Word := List.replicate e true
    have hx_len : x.length = e := List.length_replicate
    have hx_rep : x = List.replicate x.length true := by simp [x]
    have hof : Denumerable.ofNat Nat.Partrec.Code x.length = code := by
      rw [hx_len]; exact Denumerable.ofNat_encode code
    have heval : code.eval x.length = Part.some (Encodable.encode (C x.length)) :=
      congrFun hcode x.length
    have hex_iff :
        (∃ m : Nat, m ∈ (Denumerable.ofNat Nat.Partrec.Code x.length).eval x.length ∧
          ∃ C' : ElemQuantumCircuit, Encodable.decode m = some C' ∧
            (1 / 2 : ℝ) ≤ elemAcceptProb C' A x) ↔
          (1 / 2 : ℝ) ≤ elemAcceptProb (C x.length) A x := by
      rw [hof, heval]
      constructor
      · rintro ⟨m, hm, C', hdm, hge⟩
        have hm' : m = Encodable.encode (C x.length) := Part.mem_some_iff.mp hm
        subst hm'; rw [Encodable.encodek] at hdm
        exact (Option.some.inj hdm) ▸ hge
      · intro hge
        exact ⟨Encodable.encode (C x.length), Part.mem_some _, C x.length,
          Encodable.encodek _, hge⟩
    by_cases hhalf : (1 / 2 : ℝ) ≤ elemAcceptProb (C x.length) A x
    · have hLfalse : diagL x = false := by
        dsimp only [diagL]; rw [ite_eq_left hx_rep, ite_eq_left (hex_iff.mpr hhalf)]
      linarith [(hdec x).2 hLfalse]
    · have hLtrue : diagL x = true := by
        dsimp only [diagL]; rw [ite_eq_left hx_rep, ite_eq_right (mt hex_iff.mp hhalf)]
      linarith [(hdec x).1 hLtrue]

/-- **Mandatory Non-Vacuity Theorem (`inBQPA_nonvacuous`):**
For every oracle `A : Word → Bool`, there exists a language `L : Word → Bool` with
`¬ InBQPA A L`. -/
theorem inBQPA_nonvacuous (A : Word → Bool) : ∃ L : Word → Bool, ¬ InBQPA A L :=
  let ⟨L, _, hnot⟩ := inBQPA_nonvacuous_unary A; ⟨L, hnot⟩

/-- Finite code space bounding all well-formed `ElemQuantumGate`s on at most `Q` qubits. -/
private abbrev BoundedGateCode (Q : Nat) : Type :=
  Fin 6 × (Fin (Q + 3) → Option (Fin (Q + 1)))

/-- Finite code space bounding all well-formed `ElemQuantumCircuit`s with `≤ Q` qubits and
`≤ G` elementary gates. -/
private abbrev BoundedCircuitCode (Q G : Nat) : Type :=
  Fin (Q + 1) × Fin (Q + 1) × (Fin G → Option (BoundedGateCode Q))

/-- Encode a wire list (length `≤ Q + 3`, entries `< Q + 1`) into a finite vector. -/
private def encodeWireTuple (Q : Nat) (ws : List Nat) : Fin (Q + 3) → Option (Fin (Q + 1)) :=
  fun i => if hi : i.1 < ws.length then
    if hw : ws[i.1]'hi < Q + 1 then some ⟨ws[i.1]'hi, hw⟩ else none
  else none

/-- `encodeWireTuple Q` is injective on lists of length `≤ Q + 3` with entries `< Q + 1`. -/
private theorem encodeWireTuple_inj {Q : Nat} {ws₁ ws₂ : List Nat}
    (hl₁ : ws₁.length ≤ Q + 3) (hb₁ : ∀ w ∈ ws₁, w < Q + 1)
    (hl₂ : ws₂.length ≤ Q + 3) (hb₂ : ∀ w ∈ ws₂, w < Q + 1)
    (heq : encodeWireTuple Q ws₁ = encodeWireTuple Q ws₂) : ws₁ = ws₂ := by
  have hlen : ws₁.length = ws₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := congrFun heq ⟨ws₁.length, by omega⟩
      have hw2 := hb₂ _ (List.getElem_mem hlt)
      simp [encodeWireTuple, hlt, hw2] at h1
    · have h1 := congrFun heq ⟨ws₂.length, by omega⟩
      have hw1 := hb₁ _ (List.getElem_mem hgt)
      simp [encodeWireTuple, hgt, hw1] at h1
  apply List.ext_getElem hlen; intro i h1 h2
  have hc := congrFun heq ⟨i, by omega⟩
  have hw1 := hb₁ _ (List.getElem_mem h1)
  have hw2 := hb₂ _ (List.getElem_mem h2)
  simp only [encodeWireTuple, h1, h2, hw1, hw2, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq] at hc
  exact hc

/-- Encode a single `ElemQuantumGate` into `BoundedGateCode Q`. -/
private def encodeBoundedGate (Q : Nat) : ElemQuantumGate → BoundedGateCode Q
  | .x t => (⟨0, by omega⟩, encodeWireTuple Q [t])
  | .cnot c t => (⟨1, by omega⟩, encodeWireTuple Q [c, t])
  | .ccnot c₁ c₂ t => (⟨2, by omega⟩, encodeWireTuple Q [c₁, c₂, t])
  | .hadamard t => (⟨3, by omega⟩, encodeWireTuple Q [t])
  | .ch0 c t => (⟨4, by omega⟩, encodeWireTuple Q [c, t])
  | .oracleQuery ws => (⟨5, by omega⟩, encodeWireTuple Q ws)

/-- `encodeBoundedGate Q` is injective on gates well-formed for `q ≤ Q`. -/
private theorem encodeBoundedGate_inj {q Q : Nat} (hq : q ≤ Q) {g₁ g₂ : ElemQuantumGate}
    (h1 : g₁.WellFormed q) (h2 : g₂.WellFormed q)
    (heq : encodeBoundedGate Q g₁ = encodeBoundedGate Q g₂) : g₁ = g₂ := by
  have htag := congrArg Prod.fst heq
  have hvec := congrArg Prod.snd heq
  cases g₁ <;> cases g₂ <;> simp [encodeBoundedGate] at htag hvec <;>
    simp only [ElemQuantumGate.WellFormed] at h1 h2
  · have hl := encodeWireTuple_inj (by simp) (by intro w hw; simp at hw; omega)
      (by simp) (by intro w hw; simp at hw; omega) hvec
    simp only [List.cons.injEq, and_true] at hl; rw [hl]
  · have hl := encodeWireTuple_inj (by simp) (by intro w hw; simp at hw; omega)
      (by simp) (by intro w hw; simp at hw; omega) hvec
    simp only [List.cons.injEq, and_true] at hl; rw [hl.1, hl.2]
  · have hl := encodeWireTuple_inj (by simp) (by intro w hw; simp at hw; omega)
      (by simp) (by intro w hw; simp at hw; omega) hvec
    simp only [List.cons.injEq, and_true] at hl; rw [hl.1, hl.2.1, hl.2.2]
  · have hl := encodeWireTuple_inj (by simp) (by intro w hw; simp at hw; omega)
      (by simp) (by intro w hw; simp at hw; omega) hvec
    simp only [List.cons.injEq, and_true] at hl; rw [hl]
  · have hl := encodeWireTuple_inj (by simp) (by intro w hw; simp at hw; omega)
      (by simp) (by intro w hw; simp at hw; omega) hvec
    simp only [List.cons.injEq, and_true] at hl; rw [hl.1, hl.2]
  · exact congrArg ElemQuantumGate.oracleQuery (encodeWireTuple_inj
      (by have := h1.1; omega) (fun w hw => Nat.lt_of_lt_of_le (h1.2 w hw) (by omega))
      (by have := h2.1; omega) (fun w hw => Nat.lt_of_lt_of_le (h2.2 w hw) (by omega)) hvec)

/-- **Non-Uniform Shannon Counting Non-Vacuity (`elemQuantumCircuit_nonuniform_nonvacuous`):**
Even without any uniformity restriction, polynomial-size well-formed `ElemQuantumCircuit`s over
the finite elementary gate basis cannot decide every Boolean function `BitVecN n → Bool` at
sufficiently large input length `n`. -/
theorem elemQuantumCircuit_nonuniform_nonvacuous (A : Word → Bool) (c_q d_q c_g d_g : Nat) :
    ∃ (n : Nat) (f : BitVecN n → Bool),
      ∀ C : ElemQuantumCircuit,
        C.WellFormed n →
        C.numQubits n ≤ c_q * (n + 1) ^ d_q →
        C.gateCount ≤ c_g * (n + 1) ^ d_g →
        ¬ (∀ x : BitVecN n,
            (f x = true → (2 / 3 : ℝ) ≤ elemAcceptProb C A (List.ofFn x)) ∧
            (f x = false → elemAcceptProb C A (List.ofFn x) ≤ 1 / 3)) := by
  classical
  let Cpow : Nat := 2 * (c_q + 2) + (c_g + 1) * (3 + (c_q + 2) * (c_q + 4))
  let Dpow : Nat := d_g + 2 * d_q + 2
  obtain ⟨n, _, hdom⟩ := exists_pow_lt_two_pow Cpow Dpow 1
  let Q : Nat := c_q * (n + 1) ^ d_q
  let G : Nat := c_g * (n + 1) ^ d_g
  have hlin_pow : ∀ m : Nat, m ≤ 2 ^ m := fun m => by
    induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ']; have := Nat.one_le_two_pow (n := m); omega
  have hcode_card : Fintype.card (BoundedCircuitCode Q G) < 2 ^ (2 ^ n) := by
    have hgate : 1 + Fintype.card (BoundedGateCode Q) ≤ 2 ^ (3 + (Q + 2) * (Q + 3)) := by
      have hc : Fintype.card (BoundedGateCode Q) = 6 * (Q + 2) ^ (Q + 3) := by simp [BoundedGateCode]
      have hb : (Q + 2) ^ (Q + 3) ≤ 2 ^ ((Q + 2) * (Q + 3)) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (hlin_pow (Q + 2)) (Q + 3)
      have hpos : 1 ≤ 2 ^ ((Q + 2) * (Q + 3)) := Nat.one_le_two_pow
      have h8 : 8 * 2 ^ ((Q + 2) * (Q + 3)) = 2 ^ (3 + (Q + 2) * (Q + 3)) := by rw [pow_add]; norm_num
      omega
    have hc : Fintype.card (BoundedCircuitCode Q G) =
        (Q + 1) * (Q + 1) * (1 + Fintype.card (BoundedGateCode Q)) ^ G := by
      simp [BoundedCircuitCode, add_comm, mul_assoc]
    have hmul : Fintype.card (BoundedCircuitCode Q G) ≤
        2 ^ (2 * (Q + 1) + G * (3 + (Q + 2) * (Q + 3))) := by
      rw [hc]
      have h1 := hlin_pow (Q + 1)
      have h2 : (1 + Fintype.card (BoundedGateCode Q)) ^ G ≤ 2 ^ (G * (3 + (Q + 2) * (Q + 3))) := by
        simpa [← pow_mul, mul_comm] using Nat.pow_le_pow_left hgate G
      calc (Q + 1) * (Q + 1) * (1 + Fintype.card (BoundedGateCode Q)) ^ G
          ≤ 2 ^ (Q + 1) * 2 ^ (Q + 1) * 2 ^ (G * (3 + (Q + 2) * (Q + 3))) :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h2
        _ = 2 ^ (2 * (Q + 1) + G * (3 + (Q + 2) * (Q + 3))) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
    have hexp : 2 * (Q + 1) + G * (3 + (Q + 2) * (Q + 3)) ≤ Cpow * (n + 1) ^ Dpow := by
      have hp1 : 1 ≤ (n + 1) ^ d_q := Nat.one_le_pow d_q _ (by omega)
      have hsq : 1 ≤ (n + 1) ^ (2 * d_q) := Nat.one_le_pow (2 * d_q) _ (by omega)
      have hQ2 : Q + 2 ≤ (c_q + 2) * (n + 1) ^ d_q := by dsimp only [Q]; nlinarith
      have hQ3 : Q + 3 ≤ (c_q + 4) * (n + 1) ^ d_q := by dsimp only [Q]; nlinarith
      have hG : G ≤ (c_g + 1) * (n + 1) ^ d_g := Nat.mul_le_mul_right _ (Nat.le_succ c_g)
      have hp2 : (n + 1) ^ d_q ≤ (n + 1) ^ Dpow := Nat.pow_le_pow_right (by omega) (by dsimp only [Dpow]; omega)
      have hp3 : (n + 1) ^ (d_g + 2 * d_q) ≤ (n + 1) ^ Dpow :=
        Nat.pow_le_pow_right (by omega) (by dsimp only [Dpow]; omega)
      have hprod : (Q + 2) * (Q + 3) ≤ ((c_q + 2) * (c_q + 4)) * (n + 1) ^ (2 * d_q) := by
        calc (Q + 2) * (Q + 3)
            ≤ ((c_q + 2) * (n + 1) ^ d_q) * ((c_q + 4) * (n + 1) ^ d_q) := Nat.mul_le_mul hQ2 hQ3
          _ = ((c_q + 2) * (c_q + 4)) * (n + 1) ^ (2 * d_q) := by rw [two_mul, pow_add]; ring
      have ht1 : 2 * (Q + 1) ≤ 2 * (c_q + 2) * (n + 1) ^ Dpow := by
        have := Nat.mul_le_mul_left (2 * (c_q + 2)) hp2; nlinarith
      have ht2 : G * (3 + (Q + 2) * (Q + 3)) ≤
          ((c_g + 1) * (3 + (c_q + 2) * (c_q + 4))) * (n + 1) ^ Dpow := by
        have hin : 3 + (Q + 2) * (Q + 3) ≤ (3 + (c_q + 2) * (c_q + 4)) * (n + 1) ^ (2 * d_q) := by nlinarith
        exact (Nat.mul_le_mul hG hin).trans (by
          rw [show ((c_g + 1) * (n + 1) ^ d_g) * ((3 + (c_q + 2) * (c_q + 4)) * (n + 1) ^ (2 * d_q)) =
            ((c_g + 1) * (3 + (c_q + 2) * (c_q + 4))) * (n + 1) ^ (d_g + 2 * d_q) by rw [pow_add]; ring]
          exact Nat.mul_le_mul_left _ hp3)
      dsimp only [Cpow]; linarith
    exact lt_of_le_of_lt (hmul.trans (Nat.pow_le_pow_right (by norm_num) hexp))
      (Nat.pow_lt_pow_right (by norm_num) hdom)
  let encodeCirc : (C : ElemQuantumCircuit) →
      C.WellFormed n → C.numQubits n ≤ Q → C.gateCount ≤ G → BoundedCircuitCode Q G :=
    fun C hwf hq _ =>
      (⟨C.numAncillas, by unfold ElemQuantumCircuit.numQubits at hq; omega⟩,
       ⟨C.outQubit, by have := hwf.1; unfold ElemQuantumCircuit.numQubits at hq; omega⟩,
       fun i => if hi : i.1 < C.gates.length then some (encodeBoundedGate Q (C.gates[i.1]'hi)) else none)
  let decodeAndEval (code : BoundedCircuitCode Q G) : BitVecN n → Bool :=
    if hex : ∃ (C : ElemQuantumCircuit) (hwf : C.WellFormed n)
        (hq : C.numQubits n ≤ Q) (hg : C.gateCount ≤ G), encodeCirc C hwf hq hg = code then
      fun x => decide ((1 / 2 : ℝ) ≤ elemAcceptProb (Classical.choose hex) A (List.ofFn x))
    else fun _ => false
  have hcard_fn : Fintype.card (BoundedCircuitCode Q G) < Fintype.card (BitVecN n → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, card_bitVecN]; exact hcode_card
  have hnot_surj : ¬ Function.Surjective decodeAndEval := fun hs =>
    not_le.mpr hcard_fn (Fintype.card_le_of_surjective decodeAndEval hs)
  unfold Function.Surjective at hnot_surj; push Not at hnot_surj
  obtain ⟨f, hf⟩ := hnot_surj
  refine ⟨n, f, fun C hwf hq hg hdec => ?_⟩
  let code := encodeCirc C hwf hq hg
  have hex : ∃ (C' : ElemQuantumCircuit) (hwf' : C'.WellFormed n)
      (hq' : C'.numQubits n ≤ Q) (hg' : C'.gateCount ≤ G), encodeCirc C' hwf' hq' hg' = code :=
    ⟨C, hwf, hq, hg, rfl⟩
  have hC_eq : Classical.choose hex = C := by
    obtain ⟨hwf', hq', hg', heq'⟩ := Classical.choose_spec hex
    set C' := Classical.choose hex
    have ha : C'.numAncillas = C.numAncillas := congrArg (fun r => r.1.1) heq'
    have ho : C'.outQubit = C.outQubit := congrArg (fun r => r.2.1.1) heq'
    have hfn := congrArg (fun r => r.2.2) heq'
    have hlen : C'.gates.length = C.gates.length := by
      by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hc := congrFun hfn ⟨C'.gates.length, by unfold ElemQuantumCircuit.gateCount at hg; omega⟩
        dsimp only [code, encodeCirc] at hc; rw [dite_eq_right (Nat.lt_irrefl _), dite_eq_left hlt] at hc; cases hc
      · have hc := congrFun hfn ⟨C.gates.length, by unfold ElemQuantumCircuit.gateCount at hg'; omega⟩
        dsimp only [code, encodeCirc] at hc; rw [dite_eq_left hgt, dite_eq_right (Nat.lt_irrefl _)] at hc; cases hc
    have hgs : C'.gates = C.gates := by
      apply List.ext_getElem hlen; intro i h1 h2
      have hc := congrFun hfn ⟨i, by unfold ElemQuantumCircuit.gateCount at hg'; omega⟩
      dsimp only [code, encodeCirc] at hc; rw [dite_eq_left h1, dite_eq_left h2] at hc
      exact encodeBoundedGate_inj (q := n + C'.numAncillas)
        (by unfold ElemQuantumCircuit.numQubits at hq'; exact hq')
        (hwf'.2 _ (List.getElem_mem h1)) (by rw [ha]; exact hwf.2 _ (List.getElem_mem h2))
        (Option.some.inj hc)
    exact (show ∀ {A B : ElemQuantumCircuit}, A.numAncillas = B.numAncillas →
      A.outQubit = B.outQubit → A.gates = B.gates → A = B by
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl rfl rfl; rfl) ha ho hgs
  apply hf code; funext x; dsimp only [decodeAndEval]; rw [dite_eq_left hex, hC_eq]
  cases hfx : f x
  · rw [decide_eq_false_iff_not]; linarith [(hdec x).2 hfx]
  · rw [decide_eq_true_eq]; linarith [(hdec x).1 hfx]

/-! ### Explicit Uniform Elementary Forrelation + Reversible Thermometer Circuit -/

/-- Repetition count `R(n) = 4 * (32768 * n^2)^2` for Chebyshev amplification of the 1-query
quantum Forrelation circuit across gap `ε(n)/64 = (32768 * n^2)⁻¹`. -/
def forrAmpReps (n : Nat) : Nat := 4 * (32768 * n ^ 2) ^ 2

/-- Exact natural-number acceptance threshold `T(n) = 2147483648 * n^4 + 393216 * n^2`,
which equals `R(n) * (1/2 + 3 ε(n) / 64)` identically for every `n ≥ 1`. -/
def forrAmpThreshNat (n : Nat) : Nat := 2147483648 * n ^ 4 + 393216 * n ^ 2

/-- `Nat.ceil (R(n) * (1/2 + 3 ε(n) / 64)) = forrAmpThreshNat n` for every `n ≥ 1`. -/
theorem natCeil_forrAmpThresh_eq {n : Nat} (hn : 1 ≤ n) :
    Nat.ceil ((forrAmpReps n : ℝ) * (1 / 2 + 3 * rtEps n / 64)) = forrAmpThreshNat n := by
  have heq : (forrAmpThreshNat n : ℝ) = (forrAmpReps n : ℝ) * (1 / 2 + 3 * rtEps n / 64) := by
    unfold forrAmpThreshNat forrAmpReps rtEps; push_cast
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]; ring
  rw [← heq, Nat.ceil_natCast]

/-- For every `n ≥ 1`, `forrAmpThreshNat n ≤ forrAmpReps n`. -/
theorem forrAmpThreshNat_le_reps {n : Nat} (hn : 1 ≤ n) : forrAmpThreshNat n ≤ forrAmpReps n := by
  unfold forrAmpThreshNat forrAmpReps
  have h1 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by omega)
  nlinarith

/-- Extract the `k`-bit contiguous subvector starting at offset `base` from `z : BitVecN q`. -/
def extractBits {q : Nat} (z : BitVecN q) (base k : Nat) (hk : base + k ≤ q) : BitVecN k :=
  fun i => z ⟨base + i.1, by omega⟩

/-- Overwrite the `k` contiguous bits `[base, base + k)` of `z : BitVecN q` with `u : BitVecN k`. -/
def patchBits {q : Nat} (z : BitVecN q) (base k : Nat) (u : BitVecN k) : BitVecN q :=
  fun i => if h : base ≤ i.1 ∧ i.1 < base + k then u ⟨i.1 - base, by omega⟩ else z i

/-- Patching `z` with its own extracted bits leaves `z` unchanged. -/
theorem patchBits_extractBits {q : Nat} (z : BitVecN q) (base k : Nat) (hk : base + k ≤ q) :
    patchBits z base k (extractBits z base k hk) = z := by
  funext i; unfold patchBits extractBits; split_ifs with h
  · congr 1; ext; dsimp only; omega
  · rfl

/-- Extracting from a patched vector recovers the patched bits. -/
theorem extractBits_patchBits {q : Nat} (z : BitVecN q) (base k : Nat) (hk : base + k ≤ q)
    (u : BitVecN k) : extractBits (patchBits z base k u) base k hk = u := by
  funext i; unfold extractBits patchBits
  have hi : base ≤ base + i.1 ∧ base + i.1 < base + k := ⟨by omega, by have := i.isLt; omega⟩
  rw [dite_eq_left hi]; congr 1; ext; dsimp only; omega

/-- Range of single-qubit Hadamards on qubits `base, base + 1, …, base + k - 1`. -/
def hadamardRangeGates (base k : Nat) : List ElemQuantumGate :=
  (List.range k).map fun i => ElemQuantumGate.hadamard (base + i)

/-- Exact action of `hadamardRangeGates base k`: applies `H_k` to `[base, base + k)`. -/
theorem applyElemGates_hadamardRangeGates (q : Nat) (A : Word → Bool) (base : Nat) :
    ∀ (k : Nat) (hk : base + k ≤ q) (ψ : BitVecN q → ℝ) (z : BitVecN q),
      applyElemGates q A (hadamardRangeGates base k) ψ z =
        hadamardApply k (fun u => ψ (patchBits z base k u)) (extractBits z base k hk)
  | 0, hk, ψ, z => by
      have h0 : patchBits z base 0 (zeroBitVec 0) = z := by
        funext i; unfold patchBits; exact dite_eq_right (by omega)
      simp only [hadamardRangeGates, List.range_zero, List.map_nil, applyElemGates,
        hadamardApply, hadamard, pow_zero, Real.sqrt_one, inv_one, one_mul]
      have huniv : (Finset.univ : Finset (BitVecN 0)) = {zeroBitVec 0} := by
        ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      rw [huniv, Finset.sum_singleton, chiSign_zero_right, one_mul, h0]
  | k + 1, hk, ψ, z => by
      have hsplit : hadamardRangeGates base (k + 1) =
          hadamardRangeGates base k ++ [ElemQuantumGate.hadamard (base + k)] := by
        unfold hadamardRangeGates; rw [List.range_succ, List.map_append, List.map_singleton]
      rw [hsplit, applyElemGates_append]
      have hlt : base + k < q := by omega
      have hgate : applyElemGates q A [ElemQuantumGate.hadamard (base + k)]
          (applyElemGates q A (hadamardRangeGates base k) ψ) z =
          applyHadamard1 ⟨base + k, hlt⟩ (applyElemGates q A (hadamardRangeGates base k) ψ) z := by
        simp [applyElemGates, applyElemGate, hlt]
      rw [hgate]; unfold applyHadamard1
      rw [applyElemGates_hadamardRangeGates q A base k (by omega) ψ
            (Function.update z ⟨base + k, hlt⟩ false),
          applyElemGates_hadamardRangeGates q A base k (by omega) ψ
            (Function.update z ⟨base + k, hlt⟩ true)]
      have hext : ∀ b : Bool,
          extractBits (Function.update z ⟨base + k, hlt⟩ b) base k (by omega) =
            extractBits z base k (by omega) := fun b => by
        funext i; unfold extractBits
        have hne : (⟨base + i.1, by have := i.isLt; omega⟩ : Fin q) ≠ ⟨base + k, hlt⟩ :=
          fun heq => by have := Fin.mk.inj heq; have := i.isLt; omega
        exact Function.update_of_ne hne b z
      rw [hext false, hext true]
      let e : BitVecN (k + 1) ≃ (Bool × BitVecN k) :=
        { toFun := fun u => (u ⟨k, Nat.lt_succ_self k⟩, fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          invFun := fun p i => if h : i.1 < k then p.2 ⟨i.1, h⟩ else p.1
          left_inv := fun u => by
            funext i; dsimp only; split_ifs with h
            · rfl
            · congr 1; ext; dsimp only; omega
          right_inv := fun p => Prod.ext (by simp) (funext fun i => by simp [i.isLt]) }
      unfold hadamardApply hadamard
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]; simp only [Fintype.sum_bool]
      have hsqrt : (Real.sqrt (2 ^ (k + 1) : ℝ))⁻¹ =
          (Real.sqrt 2)⁻¹ * (Real.sqrt (2 ^ k : ℝ))⁻¹ := by
        rw [pow_succ', Real.sqrt_mul (by norm_num), mul_inv]
      have hchi : ∀ (b : Bool) (u : BitVecN k),
          chiSign (extractBits z base (k + 1) hk) (e.symm (b, u)) =
            (if b then boolSign (z ⟨base + k, hlt⟩) else 1) *
              chiSign (extractBits z base k (by omega)) u := by
        intro b u; unfold chiSign; rw [Fin.prod_univ_castSucc]
        have hlast : (if extractBits z base (k + 1) hk (Fin.last k) &&
            e.symm (b, u) (Fin.last k) then (-1 : ℝ) else 1) =
            if b then boolSign (z ⟨base + k, hlt⟩) else 1 := by
          simp only [extractBits, Fin.last, e, Equiv.coe_fn_symm_mk, Nat.lt_irrefl, ↓reduceDIte]
          cases b <;> cases z ⟨base + k, hlt⟩ <;> simp [boolSign]
        have hinit : ∏ i : Fin k,
            (if extractBits z base (k + 1) hk i.castSucc && e.symm (b, u) i.castSucc
              then (-1 : ℝ) else 1) =
            ∏ i : Fin k, (if extractBits z base k (by omega) i && u i then (-1 : ℝ) else 1) :=
          Finset.prod_congr rfl fun i _ => by simp [extractBits, e, i.isLt]
        rw [hlast, hinit, mul_comm]
      have hpat : ∀ (b : Bool) (u : BitVecN k),
          patchBits z base (k + 1) (e.symm (b, u)) =
            patchBits (Function.update z ⟨base + k, hlt⟩ b) base k u := by
        intro b u; funext i; unfold patchBits
        by_cases h1 : base ≤ i.1 ∧ i.1 < base + k
        · rw [dite_eq_left (by omega), dite_eq_left h1]
          simp [e, show i.1 - base < k by omega]
        · rw [dite_eq_right h1]
          by_cases h2 : i.1 = base + k
          · have hi : i = ⟨base + k, hlt⟩ := Fin.ext h2
            subst hi; rw [dite_eq_left (by omega), Function.update_self]
            simp [e, show ¬ (base + k - base < k) by omega]
          · have hne : i ≠ ⟨base + k, hlt⟩ := fun heq => h2 (congrArg Fin.val heq)
            rw [dite_eq_right (by omega), Function.update_of_ne hne]
      simp_rw [hchi, hpat, hsqrt]
      simp only [↓reduceIte, Bool.false_eq_true, one_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; ring

/-- Range of controlled-Hadamards (`ctrl = false`) on qubits `base, …, base + k - 1`. -/
def ch0RangeGates (ctrl base k : Nat) : List ElemQuantumGate :=
  (List.range k).map fun i => ElemQuantumGate.ch0 ctrl (base + i)

/-- Exact action of `ch0RangeGates ctrl base k` when `ctrl < base` and `base + k ≤ q`. -/
theorem applyElemGates_ch0RangeGates (q : Nat) (A : Word → Bool) (ctrl base : Nat)
    (hcb : ctrl < base) :
    ∀ (k : Nat) (hk : base + k ≤ q) (ψ : BitVecN q → ℝ) (z : BitVecN q),
      applyElemGates q A (ch0RangeGates ctrl base k) ψ z =
        if z ⟨ctrl, by omega⟩ then ψ z
        else hadamardApply k (fun u => ψ (patchBits z base k u)) (extractBits z base k hk) := by
  intro k hk ψ z
  have haux : ∀ (m : Nat) (hm : base + m ≤ q) (φ : BitVecN q → ℝ) (w : BitVecN q),
      applyElemGates q A (ch0RangeGates ctrl base m) φ w =
        if w ⟨ctrl, by omega⟩ then φ w
        else applyElemGates q A (hadamardRangeGates base m) φ w := by
    intro m; induction m with
    | zero => intro _ φ w; simp [ch0RangeGates, hadamardRangeGates, applyElemGates]
    | succ m ih =>
        intro hm φ w
        have h1 : ch0RangeGates ctrl base (m + 1) =
            ch0RangeGates ctrl base m ++ [ElemQuantumGate.ch0 ctrl (base + m)] := by
          unfold ch0RangeGates; rw [List.range_succ, List.map_append, List.map_singleton]
        have h2 : hadamardRangeGates base (m + 1) =
            hadamardRangeGates base m ++ [ElemQuantumGate.hadamard (base + m)] := by
          unfold hadamardRangeGates; rw [List.range_succ, List.map_append, List.map_singleton]
        rw [h1, h2, applyElemGates_append, applyElemGates_append]
        have hlt : base + m < q := by omega
        have hct : (⟨ctrl, by omega⟩ : Fin q) ≠ ⟨base + m, hlt⟩ :=
          fun heq => by have := Fin.mk.inj heq; omega
        have hg1 : applyElemGates q A [ElemQuantumGate.ch0 ctrl (base + m)]
            (applyElemGates q A (ch0RangeGates ctrl base m) φ) w =
            applyCH0 ⟨ctrl, by omega⟩ ⟨base + m, hlt⟩
              (applyElemGates q A (ch0RangeGates ctrl base m) φ) w := by
          simp [applyElemGates, applyElemGate, show ctrl < q by omega, hlt,
            show ctrl ≠ base + m by omega]
        have hg2 : applyElemGates q A [ElemQuantumGate.hadamard (base + m)]
            (applyElemGates q A (hadamardRangeGates base m) φ) w =
            applyHadamard1 ⟨base + m, hlt⟩
              (applyElemGates q A (hadamardRangeGates base m) φ) w := by
          simp [applyElemGates, applyElemGate, hlt]
        rw [hg1, hg2]; unfold applyCH0
        cases hwc : w ⟨ctrl, by omega⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, applyHadamard1]
          have hcf : Function.update w ⟨base + m, hlt⟩ false ⟨ctrl, by omega⟩ = false := by
            rw [Function.update_of_ne hct, hwc]
          have hct' : Function.update w ⟨base + m, hlt⟩ true ⟨ctrl, by omega⟩ = false := by
            rw [Function.update_of_ne hct, hwc]
          rw [ih (by omega) φ (Function.update w ⟨base + m, hlt⟩ false),
              ih (by omega) φ (Function.update w ⟨base + m, hlt⟩ true), hcf, hct']
          simp
        · simp only [↓reduceIte]; rw [ih (by omega) φ w, hwc]; simp
  rw [haux k hk ψ z]; split_ifs
  · rfl
  · exact applyElemGates_hadamardRangeGates q A base k hk ψ z

/-- Extract a single `(n + 1)`-qubit Forrelation block `(c, y) : ForrCoord n` starting at `base`. -/
def extractBlock {q : Nat} (z : BitVecN q) (base n : Nat) (hbn : base + (n + 1) ≤ q) :
    ForrCoord n := (z ⟨base, by omega⟩, extractBits z (base + 1) n (by omega))

/-- Overwrite the `(n + 1)`-qubit Forrelation block starting at `base` with `p : ForrCoord n`. -/
def patchBlock {q : Nat} (z : BitVecN q) (base n : Nat) (hbn : base + (n + 1) ≤ q)
    (p : ForrCoord n) : BitVecN q :=
  Function.update (patchBits z (base + 1) n p.2) ⟨base, by omega⟩ p.1

/-- Elementary `2n + 3`-gate, `1`-query quantum Forrelation block on `[base, base + n]`. -/
def forrBlockGates (base n : Nat) : List ElemQuantumGate :=
  [ElemQuantumGate.hadamard base] ++
  hadamardRangeGates (base + 1) n ++
  [ElemQuantumGate.oracleQuery ((List.range (n + 1)).map (base + ·))] ++
  ch0RangeGates base (base + 1) n ++
  [ElemQuantumGate.hadamard base]

/-- Exact action of `forrBlockGates base n` on factored states. -/
theorem applyElemGates_forrBlockGates (q : Nat) (A : Word → Bool) (base n : Nat)
    (hbn : base + (n + 1) ≤ q) (rest : BitVecN q → ℝ)
    (hrest : ∀ (z : BitVecN q) (p : ForrCoord n), rest (patchBlock z base n hbn p) = rest z) :
    ∀ z : BitVecN q,
      applyElemGates q A (forrBlockGates base n)
        (fun w => zeroKetControl n (extractBlock w base n hbn) * rest w) z =
        forrelation1QueryState n (oracleSlice A n) (extractBlock z base n hbn) * rest z := by
  have hlt0 : base < q := by omega
  have hrest_upd0 : ∀ (w : BitVecN q) (b : Bool),
      rest (Function.update w ⟨base, hlt0⟩ b) = rest w := fun w b => by
    have : Function.update w ⟨base, hlt0⟩ b =
        patchBlock w base n hbn (b, extractBits w (base + 1) n (by omega)) := by
      unfold patchBlock; rw [patchBits_extractBits]
    rw [this, hrest]
  have hrest_pat : ∀ (w : BitVecN q) (u : BitVecN n),
      rest (patchBits w (base + 1) n u) = rest w := fun w u => by
    have : patchBits w (base + 1) n u = patchBlock w base n hbn (w ⟨base, hlt0⟩, u) := by
      unfold patchBlock; funext i; by_cases hi : i = ⟨base, hlt0⟩
      · subst hi; simp [patchBits]
      · simp [Function.update_of_ne hi]
    rw [this, hrest]
  have hstep_H1 : ∀ (f : ForrCoord n → ℝ) (w : BitVecN q),
      applyElemGates q A [ElemQuantumGate.hadamard base]
        (fun v => f (extractBlock v base n hbn) * rest v) w =
        applyH1Control n f (extractBlock w base n hbn) * rest w := by
    intro f w; simp only [applyElemGates, applyElemGate, hlt0, ↓reduceDIte, applyHadamard1]
    have hext : ∀ b : Bool,
        extractBlock (Function.update w ⟨base, hlt0⟩ b) base n hbn =
          (b, extractBits w (base + 1) n (by omega)) := fun b =>
      Prod.ext (by simp [extractBlock]) (funext fun i => by
        unfold extractBlock extractBits
        have hne : (⟨base + 1 + i.1, by have := i.isLt; omega⟩ : Fin q) ≠ ⟨base, hlt0⟩ :=
          fun h => by have := Fin.mk.inj h; omega
        exact Function.update_of_ne hne b w)
    rw [hext false, hext true, hrest_upd0 w false, hrest_upd0 w true]
    unfold extractBlock applyH1Control; cases w ⟨base, hlt0⟩ <;> simp [boolSign] <;> ring
  have hstep_Hn : ∀ (f : ForrCoord n → ℝ) (w : BitVecN q),
      applyElemGates q A (hadamardRangeGates (base + 1) n)
        (fun v => f (extractBlock v base n hbn) * rest v) w =
        applyHnData n f (extractBlock w base n hbn) * rest w := by
    intro f w; rw [applyElemGates_hadamardRangeGates q A (base + 1) n (by omega)]
    unfold applyHnData hadamardApply extractBlock; rw [Finset.sum_mul]
    congr 1; funext u
    have hc : patchBits w (base + 1) n u ⟨base, hlt0⟩ = w ⟨base, hlt0⟩ := by
      unfold patchBits; exact dite_eq_right (by dsimp only; omega)
    dsimp only
    rw [hc, extractBits_patchBits w (base + 1) n (by omega) u, hrest_pat w u]; ring
  have hstep_Q : ∀ (f : ForrCoord n → ℝ) (w : BitVecN q),
      applyElemGates q A [ElemQuantumGate.oracleQuery ((List.range (n + 1)).map (base + ·))]
        (fun v => f (extractBlock v base n hbn) * rest v) w =
        phaseOracleApply (oracleSlice A n) f (extractBlock w base n hbn) * rest w := by
    intro f w; simp only [applyElemGates, applyElemGate, phaseOracleApply, oracleSlice]
    have hword : ((List.range (n + 1)).map (base + ·)).map
        (fun idx => if hw : idx < q then w ⟨idx, hw⟩ else false) =
        forrQueryWord n (extractBlock w base n hbn) := by
      apply List.ext_getElem (by simp [forrQueryWord]); intro i h1 _
      simp only [List.length_map, List.length_range] at h1
      rw [List.getElem_map, List.getElem_map, List.getElem_range, dite_eq_left (by omega)]
      cases i with
      | zero => simp [forrQueryWord, extractBlock]
      | succ j =>
          simp only [forrQueryWord, List.getElem_cons_succ, List.getElem_ofFn, extractBlock,
            extractBits]
          congr 1; ext; dsimp only; omega
    rw [hword]; ring
  have hstep_cH : ∀ (f : ForrCoord n → ℝ) (w : BitVecN q),
      applyElemGates q A (ch0RangeGates base (base + 1) n)
        (fun v => f (extractBlock v base n hbn) * rest v) w =
        applyControlledHn n f (extractBlock w base n hbn) * rest w := by
    intro f w; rw [applyElemGates_ch0RangeGates q A base (base + 1) (by omega) n (by omega)]
    cases hwc : w ⟨base, hlt0⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold applyControlledHn extractBlock hadamardApply; rw [hwc, Finset.sum_mul]
      congr 1; funext u
      have hc : patchBits w (base + 1) n u ⟨base, hlt0⟩ = false := by
        unfold patchBits; rw [dite_eq_right (by dsimp only; omega)]; exact hwc
      dsimp only
      rw [hc, extractBits_patchBits w (base + 1) n (by omega) u, hrest_pat w u]; ring
    · simp only [↓reduceIte, applyControlledHn, extractBlock, hwc]
  intro z; unfold forrBlockGates forrelation1QueryState
  rw [applyElemGates_append, applyElemGates_append, applyElemGates_append, applyElemGates_append,
    funext (hstep_H1 _), funext (hstep_Hn _), funext (hstep_Q _), funext (hstep_cH _)]
  exact hstep_H1 _ z

/-- Parallel `R`-copy quantum Forrelation gate sequence acting on `[n, n + R * (n + 1))`. -/
def allForrBlockGates (n R : Nat) : List ElemQuantumGate :=
  (List.range R).flatMap fun r => forrBlockGates (n + r * (n + 1)) n

/-- Exact quantum state produced by running `allForrBlockGates x.length R` on `initWordKet x a`. -/
theorem applyElemGates_allForrBlockGates (x : Word) (a R : Nat) (A : Word → Bool)
    (hR : R * (x.length + 1) ≤ a) :
    ∀ z : BitVecN (x.length + a),
      applyElemGates (x.length + a) A (allForrBlockGates x.length R) (initWordKet x a) z =
        if (∀ i : Fin x.length, z ⟨i.1, by omega⟩ = x[i.1]'i.2) ∧
           (∀ j : Fin (x.length + a), x.length + R * (x.length + 1) ≤ j.1 → z j = false) then
          ∏ r : Fin R,
            forrelation1QueryState x.length (oracleSlice A x.length)
              (extractBlock z (x.length + r.1 * (x.length + 1)) x.length
                (by have := r.isLt; nlinarith))
        else 0 := by
  have haux : ∀ (k : Nat) (hk : k ≤ R) (z : BitVecN (x.length + a)),
      applyElemGates (x.length + a) A (allForrBlockGates x.length k) (initWordKet x a) z =
        (∏ r : Fin k,
          forrelation1QueryState x.length (oracleSlice A x.length)
            (extractBlock z (x.length + r.1 * (x.length + 1)) x.length
              (by have := r.isLt; nlinarith))) *
        (if (∀ i : Fin x.length, z ⟨i.1, by omega⟩ = x[i.1]'i.2) ∧
            (∀ j : Fin (x.length + a), x.length + k * (x.length + 1) ≤ j.1 → z j = false) then 1
         else 0) := by
    intro k; induction k with
    | zero =>
        intro _ z
        simp only [allForrBlockGates, List.range_zero, List.flatMap_nil, applyElemGates,
          Finset.univ_eq_empty, Finset.prod_empty, one_mul, Nat.zero_mul, Nat.add_zero, initWordKet]
        have hiff :
            ((∀ i : Fin x.length, z ⟨i.1, by omega⟩ = x[i.1]'i.2) ∧
             (∀ j : Fin a, z ⟨x.length + j.1, by omega⟩ = false)) ↔
            ((∀ i : Fin x.length, z ⟨i.1, by omega⟩ = x[i.1]'i.2) ∧
             (∀ j : Fin (x.length + a), x.length ≤ j.1 → z j = false)) := by
          refine ⟨fun ⟨hx, ha⟩ => ⟨hx, fun j hj => ?_⟩,
            fun ⟨hx, hq⟩ => ⟨hx, fun j => hq ⟨x.length + j.1, by omega⟩ (by dsimp only; omega)⟩⟩
          have hidx : (⟨x.length + (j.1 - x.length), by omega⟩ : Fin (x.length + a)) = j := by
            ext; dsimp only; omega
          simpa [hidx] using ha ⟨j.1 - x.length, by omega⟩
        simp only [hiff]
    | succ k ih =>
        intro hk z
        have hmul : (k + 1) * (x.length + 1) = k * (x.length + 1) + 1 + x.length := by ring
        have hsplit : allForrBlockGates x.length (k + 1) =
            allForrBlockGates x.length k ++ forrBlockGates (x.length + k * (x.length + 1)) x.length := by
          unfold allForrBlockGates; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        rw [hsplit, applyElemGates_append]
        have hbn : x.length + k * (x.length + 1) + (x.length + 1) ≤ x.length + a := by nlinarith
        let rest : BitVecN (x.length + a) → ℝ := fun w =>
          (∏ r : Fin k,
            forrelation1QueryState x.length (oracleSlice A x.length)
              (extractBlock w (x.length + r.1 * (x.length + 1)) x.length (by have := r.isLt; nlinarith))) *
          (if (∀ i : Fin x.length, w ⟨i.1, by omega⟩ = x[i.1]'i.2) ∧
              (∀ j : Fin (x.length + a), x.length + (k + 1) * (x.length + 1) ≤ j.1 → w j = false)
           then 1 else 0)
        have hfact : applyElemGates (x.length + a) A (allForrBlockGates x.length k) (initWordKet x a) =
            fun w => zeroKetControl x.length
              (extractBlock w (x.length + k * (x.length + 1)) x.length hbn) * rest w := by
          funext w; rw [ih (Nat.le_of_succ_le hk) w]
          have hzk : zeroKetControl x.length
              (extractBlock w (x.length + k * (x.length + 1)) x.length hbn) =
              if ∀ j : Fin (x.length + a), x.length + k * (x.length + 1) ≤ j.1 →
                j.1 < x.length + (k + 1) * (x.length + 1) → w j = false then 1 else 0 := by
            unfold zeroKetControl zeroKet extractBlock extractBits
            cases hwc : w ⟨x.length + k * (x.length + 1), by omega⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hiff : (fun i : Fin x.length =>
                  w ⟨x.length + k * (x.length + 1) + 1 + i.1, by omega⟩) = zeroBitVec x.length ↔
                  ∀ j : Fin (x.length + a), x.length + k * (x.length + 1) ≤ j.1 →
                    j.1 < x.length + (k + 1) * (x.length + 1) → w j = false := by
                refine ⟨fun hz j hj1 hj2 => ?_, fun hall => funext fun i =>
                  hall ⟨x.length + k * (x.length + 1) + 1 + i.1, by have := i.isLt; omega⟩
                    (by dsimp only; omega) (by dsimp only; have := i.isLt; omega)⟩
                by_cases h0 : j.1 = x.length + k * (x.length + 1)
                · rw [show j = ⟨x.length + k * (x.length + 1), by omega⟩ from Fin.ext h0, hwc]
                · have h1 := congrFun hz ⟨j.1 - (x.length + k * (x.length + 1) + 1), by omega⟩
                  have hidx : (⟨x.length + k * (x.length + 1) + 1 +
                      (j.1 - (x.length + k * (x.length + 1) + 1)), by omega⟩ : Fin (x.length + a)) = j := by
                    ext; dsimp only; omega
                  simpa [hidx, zeroBitVec] using h1
              simp only [hiff]
            · rw [ite_eq_right (fun hall => by
                have := hall ⟨x.length + k * (x.length + 1), by omega⟩ (le_refl _) (by dsimp only; omega)
                rw [hwc] at this; cases this)]
          have hsp : (∀ j : Fin (x.length + a), x.length + k * (x.length + 1) ≤ j.1 → w j = false) ↔
              ((∀ j : Fin (x.length + a), x.length + k * (x.length + 1) ≤ j.1 →
                  j.1 < x.length + (k + 1) * (x.length + 1) → w j = false) ∧
               (∀ j : Fin (x.length + a), x.length + (k + 1) * (x.length + 1) ≤ j.1 → w j = false)) :=
            ⟨fun h => ⟨fun j hj _ => h j hj, fun j hj => h j (by omega)⟩,
             fun ⟨h1, h2⟩ j hj => if hlt : j.1 < x.length + (k + 1) * (x.length + 1) then h1 j hj hlt
               else h2 j (by omega)⟩
          rw [hzk]; dsimp only [rest]; simp only [hsp]
          have hmul_ite : ∀ (v : ℝ) (P Q S : Prop)
              [Decidable (P ∧ Q ∧ S)] [Decidable Q] [Decidable (P ∧ S)],
              v * (if P ∧ Q ∧ S then 1 else 0) =
                (if Q then 1 else 0) * (v * if P ∧ S then 1 else 0) := by
            intro v P Q S _ _ _; by_cases hP : P <;> by_cases hQ : Q <;> by_cases hS : S <;>
              simp [hP, hQ, hS]
          exact hmul_ite _ _ _ _
        have hrest_inv : ∀ (w : BitVecN (x.length + a)) (p : ForrCoord x.length),
            rest (patchBlock w (x.length + k * (x.length + 1)) x.length hbn p) = rest w := by
          intro w p
          have hout : ∀ (j : Fin (x.length + a)),
              (j.1 < x.length + k * (x.length + 1) ∨ x.length + (k + 1) * (x.length + 1) ≤ j.1) →
              patchBlock w (x.length + k * (x.length + 1)) x.length hbn p j = w j := fun j hj => by
            unfold patchBlock
            rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]
            unfold patchBits; exact dite_eq_right (by omega)
          dsimp only [rest]; congr 1
          · apply Finset.prod_congr rfl; intro r _; congr 1; unfold extractBlock
            refine Prod.ext (hout _ (Or.inl (by dsimp only; have := r.isLt; nlinarith)))
              (funext fun i => hout _ (Or.inl (by dsimp only; have := r.isLt; have := i.isLt; nlinarith)))
          · have hx_eq : (∀ i : Fin x.length,
                patchBlock w (x.length + k * (x.length + 1)) x.length hbn p ⟨i.1, by omega⟩ = x[i.1]'i.2) ↔
                (∀ i : Fin x.length, w ⟨i.1, by omega⟩ = x[i.1]'i.2) :=
              forall_congr' fun i => by rw [hout _ (Or.inl (by dsimp only; have := i.isLt; omega))]
            have ht_eq : (∀ j : Fin (x.length + a), x.length + (k + 1) * (x.length + 1) ≤ j.1 →
                patchBlock w (x.length + k * (x.length + 1)) x.length hbn p j = false) ↔
                (∀ j : Fin (x.length + a), x.length + (k + 1) * (x.length + 1) ≤ j.1 → w j = false) :=
              forall_congr' fun j => imp_congr_right fun hj => by rw [hout j (Or.inr hj)]
            simp only [hx_eq, ht_eq]
        rw [hfact, applyElemGates_forrBlockGates (x.length + a) A
          (x.length + k * (x.length + 1)) x.length hbn rest hrest_inv z]
        dsimp only [rest]; rw [Fin.prod_univ_castSucc, ← mul_assoc, mul_comm (forrelation1QueryState _ _ _)]
        rfl
  intro z; rw [haux R (le_refl R) z]; split_ifs <;> ring

/-! ### Classical Reversible Post-Processing: Unary Check `x = 1^n` & Thermometer Threshold -/

/-- Helper: executing `x t` flips bit `t`. -/
private theorem execClassicalGate_x {q t : Nat} (ht : t < q) (z : BitVecN q) :
    execClassicalGate q (ElemQuantumGate.x t) z = flipBit z ⟨t, ht⟩ := by
  simp only [execClassicalGate]; exact dite_eq_left ht

/-- Helper: executing `cnot c t` onto a clean `0` target `t` copies `z c`. -/
private theorem execClassicalGate_cnot_clean {q c t : Nat}
    (hc : c < q) (ht : t < q) (hne : c ≠ t) (z : BitVecN q) (hz0 : z ⟨t, ht⟩ = false) :
    execClassicalGate q (ElemQuantumGate.cnot c t) z = Function.update z ⟨t, ht⟩ (z ⟨c, hc⟩) := by
  funext i; simp only [execClassicalGate]; rw [dite_eq_left ⟨hc, ht, hne⟩]
  by_cases hi : i = ⟨t, ht⟩
  · subst hi; cases z ⟨c, hc⟩ <;> simp [flipBit, hz0]
  · cases z ⟨c, hc⟩ <;> simp [flipBit, hi]

/-- Helper: executing `ccnot c₁ c₂ t` onto a clean `0` target `t` writes `z c₁ && z c₂`. -/
private theorem execClassicalGate_ccnot_clean {q c₁ c₂ t : Nat}
    (h1 : c₁ < q) (h2 : c₂ < q) (ht : t < q) (hne1 : c₁ ≠ t) (hne2 : c₂ ≠ t)
    (z : BitVecN q) (hz0 : z ⟨t, ht⟩ = false) :
    execClassicalGate q (ElemQuantumGate.ccnot c₁ c₂ t) z =
      Function.update z ⟨t, ht⟩ (z ⟨c₁, h1⟩ && z ⟨c₂, h2⟩) := by
  funext i; simp only [execClassicalGate]; rw [dite_eq_left ⟨h1, h2, ht, hne1, hne2⟩]
  by_cases hi : i = ⟨t, ht⟩
  · subst hi; cases z ⟨c₁, h1⟩ && z ⟨c₂, h2⟩ <;> simp [flipBit, hz0]
  · cases z ⟨c₁, h1⟩ && z ⟨c₂, h2⟩ <;> simp [flipBit, hi]

/-- Classical reversible `AND`-chain checking `x = 1^n` (`n ≥ 2`) into `[postBase, postBase + n)`. -/
def allOnesGates (postBase n : Nat) : List ElemQuantumGate :=
  ElemQuantumGate.cnot 0 postBase ::
    (List.range (n - 1)).map fun i =>
      ElemQuantumGate.ccnot (postBase + i) (i + 1) (postBase + i + 1)

/-- Correctness of `allOnesGates`. -/
theorem execClassicalList_allOnesGates (q postBase n : Nat) (hn : 2 ≤ n)
    (hpb : n ≤ postBase) (hq : postBase + n ≤ q) (z : BitVecN q)
    (hzero : ∀ (i : Nat) (hi : i < n), z ⟨postBase + i, by omega⟩ = false) :
    (∀ j : Fin q, (j.1 < postBase ∨ postBase + n ≤ j.1) →
      execClassicalList q (allOnesGates postBase n) z j = z j) ∧
    (execClassicalList q (allOnesGates postBase n) z ⟨postBase + (n - 1), by omega⟩ = true ↔
      ∀ i : Fin n, z ⟨i.1, by omega⟩ = true) := by
  have haux : ∀ (k : Nat) (hk : k ≤ n - 1),
      let gs := ElemQuantumGate.cnot 0 postBase ::
        (List.range k).map fun i =>
          ElemQuantumGate.ccnot (postBase + i) (i + 1) (postBase + i + 1)
      (∀ j : Fin q, (j.1 < postBase ∨ postBase + k + 1 ≤ j.1) →
        execClassicalList q gs z j = z j) ∧
      (execClassicalList q gs z ⟨postBase + k, by omega⟩ = true ↔
        ∀ (i : Nat) (hi : i ≤ k), z ⟨i, by omega⟩ = true) := by
    intro k; induction k with
    | zero =>
        intro _; dsimp only
        have hz0 : z ⟨postBase, by omega⟩ = false := by simpa using hzero 0 (by omega)
        simp only [List.range_zero, List.map_nil, execClassicalList]
        rw [execClassicalGate_cnot_clean (by omega) (by omega) (by omega) z hz0]
        refine ⟨fun j hj => Function.update_of_ne (fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega) _ _, ?_⟩
        simp only [Nat.add_zero, Function.update_self]
        refine ⟨fun h i hi => ?_, fun h => h 0 (le_refl 0)⟩
        have hi0 : i = 0 := by omega
        subst hi0; exact h
    | succ k ih =>
        intro hk; obtain ⟨hpres, hbit⟩ := ih (by omega)
        let gs_prev := ElemQuantumGate.cnot 0 postBase ::
          (List.range k).map fun i =>
            ElemQuantumGate.ccnot (postBase + i) (i + 1) (postBase + i + 1)
        have hsplit : ElemQuantumGate.cnot 0 postBase ::
            (List.range (k + 1)).map (fun i =>
              ElemQuantumGate.ccnot (postBase + i) (i + 1) (postBase + i + 1)) =
            gs_prev ++ [ElemQuantumGate.ccnot (postBase + k) (k + 1) (postBase + k + 1)] := by
          simp [gs_prev, List.range_succ]
        dsimp only; rw [hsplit, execClassicalList_append]
        let w := execClassicalList q gs_prev z
        have hwk1 : w ⟨k + 1, by omega⟩ = z ⟨k + 1, by omega⟩ :=
          hpres ⟨k + 1, by omega⟩ (Or.inl (by dsimp only; omega))
        have hw0 : w ⟨postBase + k + 1, by omega⟩ = false := by
          dsimp only [w]
          rw [hpres ⟨postBase + k + 1, by omega⟩ (Or.inr (le_refl _))]
          simpa [Nat.add_assoc] using hzero (k + 1) (by omega)
        rw [execClassicalList, execClassicalList,
          execClassicalGate_ccnot_clean (by omega) (by omega) (by omega) (by omega) (by omega) w hw0]
        refine ⟨fun j hj => by
          rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]
          exact hpres j (by omega), ?_⟩
        have hidx : (⟨postBase + (k + 1), by omega⟩ : Fin q) = ⟨postBase + k + 1, by omega⟩ := by
          ext; dsimp only; omega
        rw [hidx, Function.update_self, hwk1, Bool.and_eq_true, hbit]
        refine ⟨fun ⟨h1, h2⟩ i hi => ?_, fun h => ⟨fun i hi => h i (by omega), h (k + 1) (le_refl _)⟩⟩
        by_cases hik : i ≤ k
        · exact h1 i hik
        · have heq : i = k + 1 := by omega
          subst heq; exact h2
  obtain ⟨hpres, hbit⟩ := haux (n - 1) (le_refl _)
  refine ⟨fun j hj => hpres j (by omega), ?_⟩
  unfold allOnesGates; rw [hbit]
  exact ⟨fun h i => h i.1 (by have := i.isLt; omega), fun h i hi => h ⟨i, by omega⟩⟩

/-- Classical reversible gates copying negated Forrelation control bits into `[hitBase, hitBase + R)`. -/
def negCtrlGates (n hitBase R : Nat) : List ElemQuantumGate :=
  (List.range R).flatMap fun r =>
    [ElemQuantumGate.x (hitBase + r), ElemQuantumGate.cnot (n + r * (n + 1)) (hitBase + r)]

/-- Correctness of `negCtrlGates`. -/
theorem execClassicalList_negCtrlGates (q n hitBase R : Nat)
    (hctrl : n + R * (n + 1) ≤ hitBase) (hq : hitBase + R ≤ q) (z : BitVecN q)
    (hzero : ∀ (r : Nat) (hr : r < R), z ⟨hitBase + r, by omega⟩ = false) :
    (∀ j : Fin q, (j.1 < hitBase ∨ hitBase + R ≤ j.1) →
      execClassicalList q (negCtrlGates n hitBase R) z j = z j) ∧
    (∀ (r : Nat) (hr : r < R),
      execClassicalList q (negCtrlGates n hitBase R) z ⟨hitBase + r, by omega⟩ =
        !(z ⟨n + r * (n + 1), by nlinarith⟩)) := by
  have haux : ∀ (k : Nat) (hk : k ≤ R),
      (∀ j : Fin q, (j.1 < hitBase ∨ hitBase + k ≤ j.1) →
        execClassicalList q (negCtrlGates n hitBase k) z j = z j) ∧
      (∀ (r : Nat) (hr : r < k),
        execClassicalList q (negCtrlGates n hitBase k) z ⟨hitBase + r, by omega⟩ =
          !(z ⟨n + r * (n + 1), by nlinarith⟩)) := by
    intro k; induction k with
    | zero => intro _; exact ⟨fun _ _ => rfl, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
    | succ k ih =>
        intro hk; obtain ⟨hpres, hhit⟩ := ih (by omega)
        have hsplit : negCtrlGates n hitBase (k + 1) =
            negCtrlGates n hitBase k ++
              [ElemQuantumGate.x (hitBase + k),
               ElemQuantumGate.cnot (n + k * (n + 1)) (hitBase + k)] := by
          unfold negCtrlGates; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        rw [hsplit, execClassicalList_append]
        let w := execClassicalList q (negCtrlGates n hitBase k) z
        have hct_lt : n + k * (n + 1) < hitBase := by nlinarith
        have hwc : w ⟨n + k * (n + 1), by omega⟩ = z ⟨n + k * (n + 1), by omega⟩ :=
          hpres ⟨n + k * (n + 1), by omega⟩ (Or.inl hct_lt)
        have hwt : w ⟨hitBase + k, by omega⟩ = false := by
          dsimp only [w]
          rw [hpres ⟨hitBase + k, by omega⟩ (Or.inr (le_refl _))]; exact hzero k (by omega)
        have hstep : execClassicalList q
            [ElemQuantumGate.x (hitBase + k),
             ElemQuantumGate.cnot (n + k * (n + 1)) (hitBase + k)] w =
            Function.update w ⟨hitBase + k, by omega⟩ (!(z ⟨n + k * (n + 1), by omega⟩)) := by
          simp only [execClassicalList]
          rw [execClassicalGate_x (by omega)]
          simp only [execClassicalGate]
          rw [dite_eq_left ⟨by omega, by omega, by omega⟩]
          have hne : (⟨n + k * (n + 1), by omega⟩ : Fin q) ≠ ⟨hitBase + k, by omega⟩ :=
            fun h => by have := Fin.mk.inj h; omega
          have hfc : flipBit w ⟨hitBase + k, by omega⟩ ⟨n + k * (n + 1), by omega⟩ =
              z ⟨n + k * (n + 1), by omega⟩ := by rw [flipBit, Function.update_of_ne hne, hwc]
          rw [hfc]
          funext i; by_cases hi : i = ⟨hitBase + k, by omega⟩
          · subst hi; cases z ⟨n + k * (n + 1), by omega⟩ <;> simp [flipBit, hwt]
          · cases z ⟨n + k * (n + 1), by omega⟩ <;> simp [flipBit, hi]
        rw [hstep]
        refine ⟨fun j hj => by
          rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]
          exact hpres j (by omega), fun r hr => ?_⟩
        by_cases hrk : r < k
        · rw [Function.update_of_ne (fun h => by have := Fin.mk.inj h; omega)]
          exact hhit r hrk
        · have hr_eq : r = k := by omega
          subst hr_eq; simp
  exact haux R (le_refl R)

/-- Reversible 6-gate `OR` gadget writing `a || b` into clean `0` ancilla `out`. -/
def orGadget (a b out : Nat) : List ElemQuantumGate :=
  [ElemQuantumGate.x a, ElemQuantumGate.x b, ElemQuantumGate.ccnot a b out,
   ElemQuantumGate.x out, ElemQuantumGate.x a, ElemQuantumGate.x b]

/-- Exact semantics of `orGadget`. -/
theorem execClassicalList_orGadget (q a b out : Nat)
    (ha : a < q) (hb : b < q) (ho : out < q)
    (hab : a ≠ b) (hao : a ≠ out) (hbo : b ≠ out) (z : BitVecN q)
    (hzero : z ⟨out, ho⟩ = false) :
    execClassicalList q (orGadget a b out) z =
      Function.update z ⟨out, ho⟩ (z ⟨a, ha⟩ || z ⟨b, hb⟩) := by
  have hne_ab : (⟨a, ha⟩ : Fin q) ≠ ⟨b, hb⟩ := fun h => hab (Fin.mk.inj h)
  have hne_ao : (⟨a, ha⟩ : Fin q) ≠ ⟨out, ho⟩ := fun h => hao (Fin.mk.inj h)
  have hne_bo : (⟨b, hb⟩ : Fin q) ≠ ⟨out, ho⟩ := fun h => hbo (Fin.mk.inj h)
  simp only [orGadget, execClassicalList, execClassicalGate_x ha, execClassicalGate_x hb,
    execClassicalGate_x ho]
  have h0 : flipBit (flipBit z ⟨a, ha⟩) ⟨b, hb⟩ ⟨out, ho⟩ = false := by
    simp [flipBit, hne_ao.symm, hne_bo.symm, hzero]
  rw [execClassicalGate_ccnot_clean ha hb ho hao hbo _ h0]
  funext i
  by_cases hi_o : i = ⟨out, ho⟩
  · subst hi_o; cases hza : z ⟨a, ha⟩ <;> cases hzb : z ⟨b, hb⟩ <;>
      simp [flipBit, hne_ab, hne_ab.symm, hne_ao.symm, hne_bo.symm, hza, hzb]
  · rw [Function.update_of_ne hi_o]
    by_cases hi_a : i = ⟨a, ha⟩
    · subst hi_a; cases hza : z ⟨a, ha⟩ <;> cases z ⟨b, hb⟩ <;>
        simp [flipBit, hne_ab, hne_ao, hza]
    · by_cases hi_b : i = ⟨b, hb⟩
      · subst hi_b; cases z ⟨a, ha⟩ <;> cases hzb : z ⟨b, hb⟩ <;>
          simp [flipBit, hne_ab.symm, hne_bo, hzb]
      · simp [flipBit, hi_a, hi_b, hi_o]

/-- One row `r` of the reversible unary thermometer counter. -/
def threshRowGates (hitBase dpBase tmpBase T r : Nat) : List ElemQuantumGate :=
  ElemQuantumGate.x (dpBase + (r + 1) * (T + 1)) ::
    (List.range T).flatMap fun j =>
      ElemQuantumGate.ccnot (dpBase + r * (T + 1) + j) (hitBase + r) (tmpBase + r * T + j) ::
        orGadget (dpBase + r * (T + 1) + (j + 1)) (tmpBase + r * T + j)
          (dpBase + (r + 1) * (T + 1) + (j + 1))

/-- Full reversible unary thermometer counter computing `dp[R][T] = (T ≤ #{k < R | hit k})`. -/
def threshGates (hitBase dpBase tmpBase R T : Nat) : List ElemQuantumGate :=
  ElemQuantumGate.x dpBase ::
    (List.range R).flatMap fun r => threshRowGates hitBase dpBase tmpBase T r

/-- Single-column step of `threshRowGates`: executes `ccnot a b t` followed by `orGadget d t o`. -/
private theorem execClassicalList_threshStep {q a b t d o : Nat}
    (ha : a < q) (hb : b < q) (ht : t < q) (hd : d < q) (ho : o < q)
    (hat : a ≠ t) (hbt : b ≠ t) (hdt : d ≠ t) (hdo : d ≠ o) (hto : t ≠ o)
    (u : BitVecN q) (hut : u ⟨t, ht⟩ = false) (huo : u ⟨o, ho⟩ = false) :
    execClassicalList q (ElemQuantumGate.ccnot a b t :: orGadget d t o) u =
      Function.update (Function.update u ⟨t, ht⟩ (u ⟨a, ha⟩ && u ⟨b, hb⟩))
        ⟨o, ho⟩ (u ⟨d, hd⟩ || (u ⟨a, ha⟩ && u ⟨b, hb⟩)) := by
  rw [execClassicalList, execClassicalGate_ccnot_clean ha hb ht hat hbt u hut]
  have hu1_o : Function.update u ⟨t, ht⟩ (u ⟨a, ha⟩ && u ⟨b, hb⟩) ⟨o, ho⟩ = false := by
    rw [Function.update_of_ne (fun h => hto (Fin.mk.inj h).symm)]; exact huo
  rw [execClassicalList_orGadget q d t o hd ht ho hdt hdo hto _ hu1_o,
    Function.update_of_ne (fun h => hdt (Fin.mk.inj h)), Function.update_self]

/-- Exact correctness of a single thermometer row `threshRowGates`. -/
private theorem execClassicalList_threshRowGates (q hitBase dpBase tmpBase R T r : Nat)
    (hr : r < R) (h1 : hitBase + R ≤ dpBase) (h2 : dpBase + (R + 1) * (T + 1) ≤ tmpBase)
    (hq : tmpBase + R * T ≤ q) (z w : BitVecN q) (cnt : Nat)
    (hw_out : ∀ j : Fin q, (j.1 < dpBase ∨ tmpBase + R * T ≤ j.1) → w j = z j)
    (hw_cur : ∀ (t : Nat) (ht : t ≤ T), w ⟨dpBase + r * (T + 1) + t, by nlinarith⟩ = true ↔ t ≤ cnt)
    (hw_dphi : ∀ j : Fin q, dpBase + (r + 1) * (T + 1) ≤ j.1 → j.1 < tmpBase → w j = false)
    (hw_tmphi : ∀ j : Fin q, tmpBase + r * T ≤ j.1 → j.1 < tmpBase + R * T → w j = false) :
    let w' := execClassicalList q (threshRowGates hitBase dpBase tmpBase T r) w
    let cnt' := cnt + if z ⟨hitBase + r, by omega⟩ = true then 1 else 0
    (∀ j : Fin q, (j.1 < dpBase ∨ tmpBase + R * T ≤ j.1) → w' j = z j) ∧
    (∀ (t : Nat) (ht : t ≤ T), w' ⟨dpBase + (r + 1) * (T + 1) + t, by nlinarith⟩ = true ↔ t ≤ cnt') ∧
    (∀ j : Fin q, dpBase + (r + 2) * (T + 1) ≤ j.1 → j.1 < tmpBase → w' j = false) ∧
    (∀ j : Fin q, tmpBase + (r + 1) * T ≤ j.1 → j.1 < tmpBase + R * T → w' j = false) := by
  let cnt' := cnt + if z ⟨hitBase + r, by omega⟩ = true then 1 else 0
  have hcol : ∀ (m : Nat) (hm : m ≤ T),
      let gs := ElemQuantumGate.x (dpBase + (r + 1) * (T + 1)) ::
        (List.range m).flatMap fun j =>
          ElemQuantumGate.ccnot (dpBase + r * (T + 1) + j) (hitBase + r) (tmpBase + r * T + j) ::
          orGadget (dpBase + r * (T + 1) + (j + 1)) (tmpBase + r * T + j)
            (dpBase + (r + 1) * (T + 1) + (j + 1))
      let u := execClassicalList q gs w
      (∀ j : Fin q, (j.1 < dpBase ∨ tmpBase + R * T ≤ j.1) → u j = z j) ∧
      (∀ (t : Nat) (ht : t ≤ T),
        u ⟨dpBase + r * (T + 1) + t, by nlinarith⟩ = w ⟨dpBase + r * (T + 1) + t, by nlinarith⟩) ∧
      (∀ (t : Nat) (ht : t ≤ m), u ⟨dpBase + (r + 1) * (T + 1) + t, by nlinarith⟩ = true ↔ t ≤ cnt') ∧
      (∀ (t : Nat), m < t → (ht : t ≤ T) → u ⟨dpBase + (r + 1) * (T + 1) + t, by nlinarith⟩ = false) ∧
      (∀ (t : Nat), m ≤ t → (ht : t < T) → u ⟨tmpBase + r * T + t, by nlinarith⟩ = false) ∧
      (∀ j : Fin q, dpBase + (r + 2) * (T + 1) ≤ j.1 → j.1 < tmpBase → u j = false) ∧
      (∀ j : Fin q, tmpBase + (r + 1) * T ≤ j.1 → j.1 < tmpBase + R * T → u j = false) := by
    intro m; induction m with
    | zero =>
        intro _; dsimp only; simp only [List.range_zero, List.flatMap_nil, execClassicalList]
        rw [execClassicalGate_x (by nlinarith)]
        have hfl : ∀ j : Fin q, j.1 ≠ dpBase + (r + 1) * (T + 1) →
            flipBit w ⟨dpBase + (r + 1) * (T + 1), by nlinarith⟩ j = w j := fun j hj => by
          rw [flipBit, Function.update_of_ne (fun h => hj (congrArg Fin.val h))]
        refine ⟨fun j hj => by rw [hfl j (by rcases hj with hl | hr' <;> nlinarith)]; exact hw_out j hj,
          fun t ht => hfl _ (by dsimp only; nlinarith),
          fun t ht => by
            have ht0 : t = 0 := by omega
            subst ht0; simp [flipBit, hw_dphi ⟨dpBase + (r + 1) * (T + 1), by nlinarith⟩
              (le_refl _) (by dsimp only; nlinarith)],
          fun t ht1 ht2 => by
            rw [hfl _ (by dsimp only; omega)]; exact hw_dphi _ (by dsimp only; omega) (by dsimp only; nlinarith),
          fun t _ ht2 => by
            rw [hfl _ (by dsimp only; nlinarith)]
            exact hw_tmphi _ (by dsimp only; omega) (by dsimp only; nlinarith),
          fun j hj1 hj2 => by rw [hfl j (by nlinarith)]; exact hw_dphi j (by nlinarith) hj2,
          fun j hj1 hj2 => by rw [hfl j (by nlinarith)]; exact hw_tmphi j (by nlinarith) hj2⟩
    | succ m ihm =>
        intro hm
        obtain ⟨hu_out, hu_cur, hu_done, hu_rem, hu_tmp, hu_dphi, hu_tmphi⟩ := ihm (by omega)
        let gs_m := ElemQuantumGate.x (dpBase + (r + 1) * (T + 1)) ::
          (List.range m).flatMap fun j =>
            ElemQuantumGate.ccnot (dpBase + r * (T + 1) + j) (hitBase + r) (tmpBase + r * T + j) ::
            orGadget (dpBase + r * (T + 1) + (j + 1)) (tmpBase + r * T + j)
              (dpBase + (r + 1) * (T + 1) + (j + 1))
        let aI := dpBase + r * (T + 1) + m
        let bI := hitBase + r
        let tI := tmpBase + r * T + m
        let dI := dpBase + r * (T + 1) + (m + 1)
        let oI := dpBase + (r + 1) * (T + 1) + (m + 1)
        have hsp : ElemQuantumGate.x (dpBase + (r + 1) * (T + 1)) ::
            (List.range (m + 1)).flatMap (fun j =>
              ElemQuantumGate.ccnot (dpBase + r * (T + 1) + j) (hitBase + r) (tmpBase + r * T + j) ::
              orGadget (dpBase + r * (T + 1) + (j + 1)) (tmpBase + r * T + j)
                (dpBase + (r + 1) * (T + 1) + (j + 1))) =
            gs_m ++ (ElemQuantumGate.ccnot aI bI tI :: orGadget dI tI oI) := by
          simp only [gs_m, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.cons_append]; rfl
        dsimp only; rw [hsp, execClassicalList_append]
        generalize hu_def : execClassicalList q gs_m w = u
        rw [hu_def] at hu_out hu_cur hu_done hu_rem hu_tmp hu_dphi hu_tmphi
        have hstep_dp : (r + 1) * (T + 1) = r * (T + 1) + (T + 1) := by ring
        have hstep_dp2 : (r + 2) * (T + 1) = (r + 1) * (T + 1) + (T + 1) := by ring
        have hstep_tmp : (r + 1) * T = r * T + T := by ring
        have hdp_bound : dpBase + (r + 1) * (T + 1) + (T + 1) ≤ tmpBase := by
          have : (r + 2) * (T + 1) ≤ (R + 1) * (T + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        have htmp_bound : tmpBase + (r + 1) * T ≤ tmpBase + R * T :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        have ha_lt : aI < q := by dsimp only [aI]; omega
        have hb_lt : bI < q := by dsimp only [bI]; omega
        have ht_lt : tI < q := by dsimp only [tI]; omega
        have hd_lt : dI < q := by dsimp only [dI]; omega
        have ho_lt : oI < q := by dsimp only [oI]; omega
        rw [execClassicalList_threshStep ha_lt hb_lt ht_lt hd_lt ho_lt
          (by dsimp only [aI, tI]; omega) (by dsimp only [bI, tI]; omega)
          (by dsimp only [dI, tI]; omega) (by dsimp only [dI, oI]; omega)
          (by dsimp only [tI, oI]; omega) u
          (hu_tmp m (le_refl m) (by omega)) (hu_rem (m + 1) (by omega) hm)]
        have hkeep : ∀ j : Fin q, j.1 ≠ oI → j.1 ≠ tI →
            Function.update (Function.update u ⟨tI, ht_lt⟩ (u ⟨aI, ha_lt⟩ && u ⟨bI, hb_lt⟩))
              ⟨oI, ho_lt⟩ (u ⟨dI, hd_lt⟩ || (u ⟨aI, ha_lt⟩ && u ⟨bI, hb_lt⟩)) j = u j := fun j hjo hjt => by
          rw [Function.update_of_ne (fun h => hjo (congrArg Fin.val h)),
            Function.update_of_ne (fun h => hjt (congrArg Fin.val h))]
        refine ⟨fun j hj => by rw [hkeep j (by dsimp only [oI]; omega) (by dsimp only [tI]; omega)]; exact hu_out j hj,
          fun t ht => by rw [hkeep _ (by dsimp only [oI]; omega) (by dsimp only [tI]; omega)]; exact hu_cur t ht,
          fun t ht => ?_,
          fun t ht1 ht2 => by
            rw [hkeep _ (by dsimp only [oI]; omega) (by dsimp only [tI]; omega)]; exact hu_rem t (by omega) ht2,
          fun t ht1 ht2 => by
            rw [hkeep _ (by dsimp only [oI]; omega) (by dsimp only [tI]; omega)]; exact hu_tmp t (by omega) ht2,
          fun j hj1 hj2 => by
            rw [hkeep j (by dsimp only [oI]; omega) (by dsimp only [tI]; omega)]; exact hu_dphi j hj1 hj2,
          fun j hj1 hj2 => by
            rw [hkeep j (by dsimp only [oI]; omega) (by dsimp only [tI]; omega)]; exact hu_tmphi j hj1 hj2⟩
        by_cases htm : t ≤ m
        · rw [hkeep _ (by dsimp only [oI]; omega) (by dsimp only [tI]; omega)]; exact hu_done t htm
        · have ht_eq : t = m + 1 := by omega
          subst ht_eq
          rw [Function.update_self, hu_cur (m + 1) hm, hu_cur m (by omega),
            hu_out ⟨hitBase + r, hb_lt⟩ (Or.inl (by dsimp only; omega)),
            Bool.or_eq_true, Bool.and_eq_true, hw_cur (m + 1) hm, hw_cur m (by omega)]
          dsimp only [cnt']; cases z ⟨hitBase + r, hb_lt⟩ <;> simp; omega
  obtain ⟨h_out, _, h_done, _, _, h_dphi, h_tmphi⟩ := hcol T (le_refl T)
  exact ⟨h_out, h_done, h_dphi, h_tmphi⟩

/-- Exact correctness of `threshGates` over `Fin R` control indices. -/
theorem execClassicalList_threshGates (q hitBase dpBase tmpBase R T : Nat)
    (h1 : hitBase + R ≤ dpBase) (h2 : dpBase + (R + 1) * (T + 1) ≤ tmpBase)
    (hq : tmpBase + R * T ≤ q) (z : BitVecN q)
    (hzero : ∀ j : Fin q, dpBase ≤ j.1 → j.1 < tmpBase + R * T → z j = false) :
    (∀ j : Fin q, (j.1 < dpBase ∨ tmpBase + R * T ≤ j.1) →
      execClassicalList q (threshGates hitBase dpBase tmpBase R T) z j = z j) ∧
    (execClassicalList q (threshGates hitBase dpBase tmpBase R T) z
        ⟨dpBase + R * (T + 1) + T, by nlinarith⟩ = true ↔
      T ≤ (Finset.univ.filter fun k : Fin R =>
        z ⟨hitBase + k.1, by have := k.isLt; omega⟩ = true).card) := by
  let countUpTo (r : Nat) : Nat :=
    ((Finset.range r).filter fun k =>
      if hk : k < R then z ⟨hitBase + k, by omega⟩ = true else False).card
  have houter : ∀ (r : Nat) (hr : r ≤ R),
      let gs := ElemQuantumGate.x dpBase ::
        (List.range r).flatMap fun k => threshRowGates hitBase dpBase tmpBase T k
      let w := execClassicalList q gs z
      (∀ j : Fin q, (j.1 < dpBase ∨ tmpBase + R * T ≤ j.1) → w j = z j) ∧
      (∀ (t : Nat) (ht : t ≤ T), w ⟨dpBase + r * (T + 1) + t, by nlinarith⟩ = true ↔ t ≤ countUpTo r) ∧
      (∀ j : Fin q, dpBase + (r + 1) * (T + 1) ≤ j.1 → j.1 < tmpBase → w j = false) ∧
      (∀ j : Fin q, tmpBase + r * T ≤ j.1 → j.1 < tmpBase + R * T → w j = false) := by
    intro r; induction r with
    | zero =>
        intro _; dsimp only; simp only [List.range_zero, List.flatMap_nil, execClassicalList]
        rw [execClassicalGate_x (by nlinarith)]
        have hfl : ∀ j : Fin q, j.1 ≠ dpBase → flipBit z ⟨dpBase, by nlinarith⟩ j = z j := fun j hj => by
          rw [flipBit, Function.update_of_ne (fun h => hj (congrArg Fin.val h))]
        refine ⟨fun j hj => hfl j (by rcases hj with hl | hr' <;> nlinarith), fun t ht => ?_,
          fun j hj1 hj2 => by rw [hfl j (by nlinarith)]; exact hzero j (by omega) (by nlinarith),
          fun j hj1 hj2 => by rw [hfl j (by nlinarith)]; exact hzero j (by nlinarith) hj2⟩
        rw [show countUpTo 0 = 0 by simp [countUpTo]]; by_cases ht0 : t = 0
        · subst ht0; simp [flipBit, hzero ⟨dpBase, by nlinarith⟩ (le_refl _) (by dsimp only; nlinarith)]
        · rw [hfl _ (by dsimp only; omega), hzero _ (by dsimp only; omega) (by dsimp only; nlinarith)]
          simp; omega
    | succ r ih =>
        intro hr; obtain ⟨hw_out, hw_cur, hw_dphi, hw_tmphi⟩ := ih (by omega)
        let gs_prev := ElemQuantumGate.x dpBase ::
          (List.range r).flatMap fun k => threshRowGates hitBase dpBase tmpBase T k
        have hsplit : ElemQuantumGate.x dpBase ::
            (List.range (r + 1)).flatMap (fun k => threshRowGates hitBase dpBase tmpBase T k) =
            gs_prev ++ threshRowGates hitBase dpBase tmpBase T r := by simp [gs_prev, List.range_succ]
        dsimp only; rw [hsplit, execClassicalList_append]
        have hcnt_step : countUpTo (r + 1) =
            countUpTo r + if z ⟨hitBase + r, by omega⟩ = true then 1 else 0 := by
          dsimp only [countUpTo]; rw [Finset.range_add_one, Finset.filter_insert]
          have hnm : r ∉ (Finset.range r).filter
              (fun k => if hk : k < R then z ⟨hitBase + k, by omega⟩ = true else False) := by simp
          simp only [show r < R by omega, ↓reduceDIte]
          split_ifs with hh
          · rw [Finset.card_insert_of_notMem hnm]
          · simp
        rw [hcnt_step]
        exact execClassicalList_threshRowGates q hitBase dpBase tmpBase R T r (by omega) h1 h2 hq
          z (execClassicalList q gs_prev z) (countUpTo r) hw_out hw_cur hw_dphi hw_tmphi
  obtain ⟨h_out, h_done, _, _⟩ := houter R (le_refl R)
  refine ⟨h_out, ?_⟩
  have hcard : countUpTo R = (Finset.univ.filter fun k : Fin R =>
      z ⟨hitBase + k.1, by have := k.isLt; omega⟩ = true).card := by
    dsimp only [countUpTo]
    by_cases hR0 : R = 0
    · subst hR0; simp
    · symm; apply Finset.card_nbij' (fun k : Fin R => k.1)
        (fun k => if hk : k < R then ⟨k, hk⟩ else ⟨0, by omega⟩)
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, Finset.mem_range,
          k.isLt, ↓reduceDIte, true_and] at hk ⊢; exact hk
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
        have hlt : k < R := hk.1; simp only [hlt, ↓reduceDIte] at hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hk' : (if h : k < R then (⟨k, h⟩ : Fin R) else ⟨0, by omega⟩).1 = k := by rw [dite_eq_left hlt]
        simpa [hk'] using hk.2
      · intro k _; simp [k.isLt]
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk; simp [hk.1]
  rw [← hcard]; exact h_done T (le_refl T)

/-- Explicit uniform elementary quantum query circuit for `razTalLang` at input length `n`. -/
def razTalElemCircuit (n : Nat) : ElemQuantumCircuit :=
  if n < 2 then
    { numAncillas := 1, outQubit := n, gates := [] }
  else
    let R := forrAmpReps n
    let T := forrAmpThreshNat n
    let postBase := n + R * (n + 1)
    let hitBase := postBase + n
    let dpBase := hitBase + R
    let tmpBase := dpBase + (R + 1) * (T + 1)
    let outQ := tmpBase + R * T
    let numAnc := R * (n + 1) + n + R + (R + 1) * (T + 1) + R * T + 1
    let gates :=
      allForrBlockGates n R ++ allOnesGates postBase n ++ negCtrlGates n hitBase R ++
      threshGates hitBase dpBase tmpBase R T ++
      [ElemQuantumGate.ccnot (postBase + (n - 1)) (dpBase + R * (T + 1) + T) outQ]
    { numAncillas := numAnc, outQubit := outQ, gates := gates }

/-! ### `Primrec` Uniformity, Well-Formedness, Resource Bounds & Exact Acceptance -/

/-- `forrAmpReps` is primitive recursive. -/
private theorem primrec_forrAmpReps : Primrec forrAmpReps := by
  unfold forrAmpReps
  have hsq : Primrec (fun n : Nat => n ^ 2) := by
    simpa [sq] using Primrec.nat_mul.comp Primrec.id Primrec.id
  have h1 := Primrec.nat_mul.comp (Primrec.const 32768) hsq
  exact Primrec.nat_mul.comp (Primrec.const 4)
    (by simpa [sq] using Primrec.nat_mul.comp h1 h1)

/-- `forrAmpThreshNat` is primitive recursive. -/
private theorem primrec_forrAmpThreshNat : Primrec forrAmpThreshNat := by
  unfold forrAmpThreshNat
  have hsq : Primrec (fun n : Nat => n ^ 2) := by
    simpa [sq] using Primrec.nat_mul.comp Primrec.id Primrec.id
  have h4 : Primrec (fun n : Nat => n ^ 4) := by
    have : (fun n : Nat => n ^ 4) = fun n => n ^ 2 * n ^ 2 := by funext n; ring
    rw [this]; exact Primrec.nat_mul.comp hsq hsq
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2147483648) h4)
    (Primrec.nat_mul.comp (Primrec.const 393216) hsq)

/-- `forrBlockGates` is primitive recursive. -/
private theorem primrec_forrBlockGates : Primrec₂ forrBlockGates := by
  change Primrec (fun p : Nat × Nat => forrBlockGates p.1 p.2)
  unfold forrBlockGates hadamardRangeGates ch0RangeGates
  have h1 : Primrec (fun p : Nat × Nat => [ElemQuantumGate.hadamard p.1]) :=
    Primrec.list_cons.comp (primrec_elemGate_hadamard.comp Primrec.fst) (Primrec.const [])
  have h2 : Primrec (fun p : Nat × Nat =>
      (List.range p.2).map fun i => ElemQuantumGate.hadamard (p.1 + 1 + i)) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.snd)
      (show Primrec₂ (fun (p : Nat × Nat) (i : Nat) => ElemQuantumGate.hadamard (p.1 + 1 + i)) from
        primrec_elemGate_hadamard.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1)) Primrec.snd))
  have hws : Primrec (fun p : Nat × Nat => (List.range (p.2 + 1)).map (p.1 + ·)) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
      (show Primrec₂ (fun (p : Nat × Nat) (i : Nat) => p.1 + i) from
        Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have h3 : Primrec (fun p : Nat × Nat =>
      [ElemQuantumGate.oracleQuery ((List.range (p.2 + 1)).map (p.1 + ·))]) :=
    Primrec.list_cons.comp (primrec_elemGate_oracleQuery.comp hws) (Primrec.const [])
  have h4 : Primrec (fun p : Nat × Nat =>
      (List.range p.2).map fun i => ElemQuantumGate.ch0 p.1 (p.1 + 1 + i)) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.snd)
      (show Primrec₂ (fun (p : Nat × Nat) (i : Nat) => ElemQuantumGate.ch0 p.1 (p.1 + 1 + i)) from
        primrec_elemGate_ch0.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1)) Primrec.snd))
  exact Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp h1 h2) h3) h4) h1

/-- `orGadget` is primitive recursive on `Nat × Nat × Nat`. -/
private theorem primrec_orGadget :
    Primrec (fun p : Nat × Nat × Nat => orGadget p.1 p.2.1 p.2.2) := by
  unfold orGadget
  have ha : Primrec (fun p : Nat × Nat × Nat => p.1) := Primrec.fst
  have hb : Primrec (fun p : Nat × Nat × Nat => p.2.1) := Primrec.fst.comp Primrec.snd
  have ho : Primrec (fun p : Nat × Nat × Nat => p.2.2) := Primrec.snd.comp Primrec.snd
  exact Primrec.list_cons.comp (primrec_elemGate_x.comp ha)
    (Primrec.list_cons.comp (primrec_elemGate_x.comp hb)
      (Primrec.list_cons.comp (primrec_elemGate_ccnot.comp Primrec.id)
        (Primrec.list_cons.comp (primrec_elemGate_x.comp ho)
          (Primrec.list_cons.comp (primrec_elemGate_x.comp ha)
            (Primrec.list_cons.comp (primrec_elemGate_x.comp hb) (Primrec.const []))))))

/-- `razTalElemCircuit` is primitive recursive (`Primrec`), witnessing oracle-independent
uniformity of the Raz–Tal quantum circuit family. -/
theorem razTalElemCircuit_primrec : Primrec razTalElemCircuit := by
  have hR := primrec_forrAmpReps; have hT := primrec_forrAmpThreshNat
  have hpost := Primrec.nat_add.comp Primrec.id
    (Primrec.nat_mul.comp hR (Primrec.nat_add.comp Primrec.id (Primrec.const 1)))
  have hhit := Primrec.nat_add.comp hpost Primrec.id
  have hdp := Primrec.nat_add.comp hhit hR
  have htmp := Primrec.nat_add.comp hdp
    (Primrec.nat_mul.comp (Primrec.nat_add.comp hR (Primrec.const 1))
      (Primrec.nat_add.comp hT (Primrec.const 1)))
  have hout := Primrec.nat_add.comp htmp (Primrec.nat_mul.comp hR hT)
  have hanc := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp hR (Primrec.nat_add.comp Primrec.id (Primrec.const 1)))
      Primrec.id) hR)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp hR (Primrec.const 1))
      (Primrec.nat_add.comp hT (Primrec.const 1)))) (Primrec.nat_mul.comp hR hT)) (Primrec.const 1)
  have hblocks : Primrec (fun n : Nat => allForrBlockGates n (forrAmpReps n)) :=
    Primrec.list_flatMap (Primrec.list_range.comp hR)
      (show Primrec₂ (fun (n r : Nat) => forrBlockGates (n + r * (n + 1)) n) from
        primrec_forrBlockGates.comp
          (Primrec.nat_add.comp Primrec.fst
            (Primrec.nat_mul.comp Primrec.snd (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))))
          Primrec.fst)
  have hones : Primrec (fun n : Nat => allOnesGates (n + forrAmpReps n * (n + 1)) n) :=
    Primrec.list_cons.comp (primrec_elemGate_cnot.comp (Primrec.const 0) hpost)
      (Primrec.list_map
        (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))
        (show Primrec₂ (fun (n i : Nat) =>
            ElemQuantumGate.ccnot (n + forrAmpReps n * (n + 1) + i) (i + 1)
              (n + forrAmpReps n * (n + 1) + i + 1)) from
          primrec_elemGate_ccnot.comp
            ((Primrec.nat_add.comp (hpost.comp Primrec.fst) Primrec.snd).pair
              ((Primrec.nat_add.comp Primrec.snd (Primrec.const 1)).pair
                (Primrec.nat_add.comp (Primrec.nat_add.comp (hpost.comp Primrec.fst) Primrec.snd)
                  (Primrec.const 1))))))
  have hneg : Primrec (fun n : Nat =>
      negCtrlGates n (n + forrAmpReps n * (n + 1) + n) (forrAmpReps n)) :=
    Primrec.list_flatMap (Primrec.list_range.comp hR)
      (show Primrec₂ (fun (n r : Nat) =>
          [ElemQuantumGate.x (n + forrAmpReps n * (n + 1) + n + r),
           ElemQuantumGate.cnot (n + r * (n + 1)) (n + forrAmpReps n * (n + 1) + n + r)]) from
        Primrec.list_cons.comp
          (primrec_elemGate_x.comp (Primrec.nat_add.comp (hhit.comp Primrec.fst) Primrec.snd))
          (Primrec.list_cons.comp
            (primrec_elemGate_cnot.comp
              (Primrec.nat_add.comp Primrec.fst (Primrec.nat_mul.comp Primrec.snd
                (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))))
              (Primrec.nat_add.comp (hhit.comp Primrec.fst) Primrec.snd)) (Primrec.const [])))
  have hrow : Primrec₂ (fun (n r : Nat) =>
      threshRowGates (n + forrAmpReps n * (n + 1) + n)
        (n + forrAmpReps n * (n + 1) + n + forrAmpReps n)
        (n + forrAmpReps n * (n + 1) + n + forrAmpReps n +
          (forrAmpReps n + 1) * (forrAmpThreshNat n + 1))
        (forrAmpThreshNat n) r) := by
    change Primrec (fun nr : Nat × Nat => threshRowGates _ _ _ _ nr.2); unfold threshRowGates
    have hTnr := hT.comp (Primrec.fst : Primrec (fun nr : Nat × Nat => nr.1))
    have hT1nr := Primrec.nat_add.comp hTnr (Primrec.const 1)
    have hdpn := hdp.comp (Primrec.fst : Primrec (fun nr : Nat × Nat => nr.1))
    have hhitn := hhit.comp (Primrec.fst : Primrec (fun nr : Nat × Nat => nr.1))
    have htmpn := htmp.comp (Primrec.fst : Primrec (fun nr : Nat × Nat => nr.1))
    have hhead := primrec_elemGate_x.comp
      (Primrec.nat_add.comp hdpn
        (Primrec.nat_mul.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) hT1nr))
    have hf1 : Primrec (fun p : (Nat × Nat) × Nat => p.1) := Primrec.fst
    have hj : Primrec (fun p : (Nat × Nat) × Nat => p.2) := Primrec.snd
    have hr' : Primrec (fun p : (Nat × Nat) × Nat => p.1.2) := Primrec.snd.comp hf1
    have ha := Primrec.nat_add.comp
      (Primrec.nat_add.comp (hdpn.comp hf1) (Primrec.nat_mul.comp hr' (hT1nr.comp hf1))) hj
    have hb := Primrec.nat_add.comp (hhitn.comp hf1) hr'
    have ht := Primrec.nat_add.comp
      (Primrec.nat_add.comp (htmpn.comp hf1) (Primrec.nat_mul.comp hr' (hTnr.comp hf1))) hj
    have hd := Primrec.nat_add.comp
      (Primrec.nat_add.comp (hdpn.comp hf1) (Primrec.nat_mul.comp hr' (hT1nr.comp hf1)))
      (Primrec.nat_add.comp hj (Primrec.const 1))
    have ho := Primrec.nat_add.comp
      (Primrec.nat_add.comp (hdpn.comp hf1)
        (Primrec.nat_mul.comp (Primrec.nat_add.comp hr' (Primrec.const 1)) (hT1nr.comp hf1)))
      (Primrec.nat_add.comp hj (Primrec.const 1))
    exact Primrec.list_cons.comp hhead
      (Primrec.list_flatMap (Primrec.list_range.comp hTnr)
        (show Primrec₂ _ from Primrec.list_cons.comp (primrec_elemGate_ccnot.comp (ha.pair (hb.pair ht)))
          (primrec_orGadget.comp (hd.pair (ht.pair ho)))))
  have hthresh := Primrec.list_cons.comp (primrec_elemGate_x.comp hdp)
    (Primrec.list_flatMap (Primrec.list_range.comp hR) hrow)
  have hfinal := Primrec.list_cons.comp (primrec_elemGate_ccnot.comp
    ((Primrec.nat_add.comp hpost (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))).pair
      ((Primrec.nat_add.comp (Primrec.nat_add.comp hdp
        (Primrec.nat_mul.comp hR (Primrec.nat_add.comp hT (Primrec.const 1)))) hT).pair hout)))
    (Primrec.const [])
  have hgates := Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp hblocks hones) hneg) hthresh) hfinal
  exact Primrec.ite (PrimrecRel.comp Primrec.nat_lt Primrec.id (Primrec.const 2))
    (primrec_elemCircuit_mk.comp ((Primrec.const 1).pair (Primrec.id.pair (Primrec.const []))))
    (primrec_elemCircuit_mk.comp (hanc.pair (hout.pair hgates)))

/-- Every circuit `razTalElemCircuit n` is well-formed on input length `n`. -/
theorem razTalElemCircuit_wellFormed (n : Nat) : (razTalElemCircuit n).WellFormed n := by
  unfold razTalElemCircuit ElemQuantumCircuit.WellFormed; split_ifs with hn
  · dsimp only; exact ⟨by omega, fun _ hg => by cases hg⟩
  · have hn2 : 2 ≤ n := by omega
    set R := forrAmpReps n; set T := forrAmpThreshNat n
    set postBase := n + R * (n + 1); set hitBase := postBase + n; set dpBase := hitBase + R
    set tmpBase := dpBase + (R + 1) * (T + 1); set outQ := tmpBase + R * T
    set q := n + (R * (n + 1) + n + R + (R + 1) * (T + 1) + R * T + 1)
    have hq_eq : q = outQ + 1 := by dsimp only [q, outQ, tmpBase, dpBase, hitBase, postBase]; omega
    have hle0 : n ≤ postBase := by dsimp only [postBase]; omega
    have hle1 : postBase + n ≤ hitBase := by dsimp only [hitBase]; omega
    have hle2 : hitBase + R ≤ dpBase := by dsimp only [dpBase]; omega
    have hle3 : dpBase + (R + 1) * (T + 1) ≤ tmpBase := by dsimp only [tmpBase]; omega
    have hle4 : tmpBase + R * T ≤ outQ := by dsimp only [outQ]; omega
    refine ⟨by dsimp only; omega, fun g hg => ?_⟩
    dsimp only at hg ⊢; simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with ((((hg | hg) | hg) | hg) | rfl)
    · unfold allForrBlockGates at hg; rw [List.mem_flatMap] at hg
      obtain ⟨r, hr, hgb⟩ := hg; rw [List.mem_range] at hr
      have hr_lt : n + r * (n + 1) + (n + 1) ≤ postBase := by dsimp only [postBase]; nlinarith
      unfold forrBlockGates hadamardRangeGates ch0RangeGates at hgb
      simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hgb
      rcases hgb with ((((rfl | ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl⟩) | rfl)
      · exact show n + r * (n + 1) < q by omega
      · exact show n + r * (n + 1) + 1 + i < q by omega
      · refine ⟨by simp; omega, fun w hw => ?_⟩
        rw [List.mem_map] at hw; obtain ⟨i, hi, rfl⟩ := hw; rw [List.mem_range] at hi; omega
      · exact ⟨by omega, by omega, by omega⟩
      · exact show n + r * (n + 1) < q by omega
    · unfold allOnesGates at hg; simp only [List.mem_cons, List.mem_map, List.mem_range] at hg
      rcases hg with rfl | ⟨i, hi, rfl⟩
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · unfold negCtrlGates at hg; rw [List.mem_flatMap] at hg
      obtain ⟨r, hr, hgr⟩ := hg; rw [List.mem_range] at hr
      have hr_lt : n + r * (n + 1) < postBase := by dsimp only [postBase]; nlinarith
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hgr
      rcases hgr with rfl | rfl
      · exact show hitBase + r < q by omega
      · exact ⟨by omega, by omega, by omega⟩
    · unfold threshGates at hg; simp only [List.mem_cons, List.mem_flatMap, List.mem_range] at hg
      rcases hg with rfl | ⟨r, hr, hgr⟩
      · exact show dpBase < q by omega
      · have hdp_r : dpBase + (r + 1) * (T + 1) + (T + 1) ≤ tmpBase := by nlinarith
        have hdp_r0 : dpBase + r * (T + 1) + (T + 1) ≤ dpBase + (r + 1) * (T + 1) := by nlinarith
        unfold threshRowGates at hgr; simp only [List.mem_cons, List.mem_flatMap, List.mem_range] at hgr
        rcases hgr with rfl | ⟨j, hj, hgj⟩
        · exact show dpBase + (r + 1) * (T + 1) < q by omega
        · have htmp_rj : tmpBase + r * T + j < outQ := by nlinarith
          simp only [List.mem_cons, orGadget, List.not_mem_nil, or_false] at hgj
          rcases hgj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first
            | (exact ⟨by omega, by omega, by omega, by omega, by omega⟩)
            | (dsimp only [ElemQuantumGate.WellFormed]; omega)
    · have hdp_R : dpBase + R * (T + 1) + T < tmpBase := by nlinarith
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Helper: `countP p (l.flatMap f) = l.length * c` when each `f x` has exact count `c`. -/
private theorem list_countP_flatMap_const {α β : Type} (p : β → Bool) (f : α → List β) (c : Nat)
    (hf : ∀ x, (f x).countP p = c) (l : List α) : (l.flatMap f).countP p = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.countP_append, hf x, ih]; ring

/-- Helper: `(l.flatMap f).length = l.length * c` when each `f x` has exact length `c`. -/
private theorem list_length_flatMap_const {α β : Type} (f : α → List β) (c : Nat)
    (hf : ∀ x, (f x).length = c) (l : List α) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, hf x, ih]; ring

/-- Polynomial qubit, query, and elementary gate bounds for `razTalElemCircuit n`. -/
theorem razTalElemCircuit_bounds (n : Nat) :
    let C_R : Nat := 4 * 32768 ^ 2
    (razTalElemCircuit n).numQubits n ≤ 16 * C_R ^ 2 * (n + 1) ^ 8 ∧
    (razTalElemCircuit n).numQueries ≤ C_R * (n + 1) ^ 4 ∧
    (razTalElemCircuit n).gateCount ≤ 16 * C_R ^ 2 * (n + 1) ^ 8 := by
  dsimp only; let C_R : Nat := 4 * 32768 ^ 2
  have hCR_sq : 1 ≤ C_R ^ 2 := by dsimp only [C_R]; norm_num
  unfold razTalElemCircuit; split_ifs with hn
  · have hp8 : 1 ≤ (n + 1) ^ 8 := Nat.one_le_pow 8 _ (by omega)
    exact ⟨by unfold ElemQuantumCircuit.numQubits; dsimp only; nlinarith,
      by unfold ElemQuantumCircuit.numQueries; simp, by unfold ElemQuantumCircuit.gateCount; simp⟩
  · have hn2 : 2 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    set R := forrAmpReps n; set T := forrAmpThreshNat n
    have hR_le : R ≤ C_R * (n + 1) ^ 4 := by
      dsimp only [R, forrAmpReps]
      rw [show 4 * (32768 * n ^ 2) ^ 2 = C_R * n ^ 4 by dsimp only [C_R]; ring]
      exact Nat.mul_le_mul_left C_R (Nat.pow_le_pow_left (Nat.le_succ n) 4)
    have hR_pos : 1 ≤ R := by
      dsimp only [R, forrAmpReps]
      have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn1
      have h2 : 1 ≤ (32768 * n ^ 2) ^ 2 := Nat.one_le_pow 2 _ (by omega); omega
    have hT_le : T ≤ R := forrAmpThreshNat_le_reps hn1
    have hn_le_R : n + 1 ≤ R := by
      have : n + 1 ≤ n ^ 2 := by nlinarith
      dsimp only [R, forrAmpReps]; nlinarith
    have hR_sq : R * R ≤ C_R ^ 2 * (n + 1) ^ 8 := by
      simpa [show (C_R * (n + 1) ^ 4) * (C_R * (n + 1) ^ 4) = C_R ^ 2 * (n + 1) ^ 8 by ring] using
        Nat.mul_le_mul hR_le hR_le
    have hRn : R * (n + 1) ≤ R * R := Nat.mul_le_mul_left R hn_le_R
    have hRT : R * T ≤ R * R := Nat.mul_le_mul_left R hT_le
    have hRT1 : (R + 1) * (T + 1) ≤ 4 * (R * R) := by nlinarith
    refine ⟨?_, ?_, ?_⟩
    · unfold ElemQuantumCircuit.numQubits; dsimp only
      change n + (R * (n + 1) + n + R + (R + 1) * (T + 1) + R * T + 1) ≤ 16 * C_R ^ 2 * (n + 1) ^ 8; nlinarith
    · unfold ElemQuantumCircuit.numQueries; dsimp only
      have hq_zero : ∀ gs : List ElemQuantumGate,
          (∀ g ∈ gs, g.isQuery = false) → gs.countP ElemQuantumGate.isQuery = 0 := fun gs h => by
        rw [List.countP_eq_zero]; intro g hg; rw [h g hg]; exact Bool.false_ne_true
      have hq_blocks : (allForrBlockGates n R).countP ElemQuantumGate.isQuery = R := by
        unfold allForrBlockGates
        rw [list_countP_flatMap_const _ _ 1 (fun r => by
          unfold forrBlockGates hadamardRangeGates ch0RangeGates
          simp only [List.countP_append, List.countP_cons, List.countP_nil, ElemQuantumGate.isQuery]
          rw [hq_zero _ (fun g hg => by rw [List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; rfl),
            hq_zero _ (fun g hg => by rw [List.mem_map] at hg; rcases hg with ⟨_, _, rfl⟩; rfl)]; simp),
          List.length_range, mul_one]
      have hq1 : (allOnesGates (n + R * (n + 1)) n).countP ElemQuantumGate.isQuery = 0 :=
        hq_zero _ fun g hg => by
          unfold allOnesGates at hg; simp only [List.mem_cons, List.mem_map] at hg
          rcases hg with rfl | ⟨_, _, rfl⟩ <;> rfl
      have hq2 : (negCtrlGates n (n + R * (n + 1) + n) R).countP ElemQuantumGate.isQuery = 0 :=
        hq_zero _ fun g hg => by
          unfold negCtrlGates at hg; rw [List.mem_flatMap] at hg; rcases hg with ⟨_, _, h⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl
      have hq3 : (threshGates (n + R * (n + 1) + n) (n + R * (n + 1) + n + R)
          (n + R * (n + 1) + n + R + (R + 1) * (T + 1)) R T).countP ElemQuantumGate.isQuery = 0 :=
        hq_zero _ fun g hg => by
          unfold threshGates at hg; simp only [List.mem_cons, List.mem_flatMap] at hg
          rcases hg with rfl | ⟨_, _, h⟩; · rfl
          · unfold threshRowGates at h; simp only [List.mem_cons, List.mem_flatMap] at h
            rcases h with rfl | ⟨_, _, h'⟩; · rfl
            · simp only [List.mem_cons, orGadget, List.not_mem_nil, or_false] at h'
              rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      simp only [List.countP_append, hq_blocks, hq1, hq2, hq3, List.countP_cons, List.countP_nil,
        ElemQuantumGate.isQuery, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hR_le
    · unfold ElemQuantumCircuit.gateCount; dsimp only
      have hl_b : (allForrBlockGates n R).length = R * (2 * n + 3) := by
        unfold allForrBlockGates
        rw [list_length_flatMap_const _ (2 * n + 3) (fun _ => by
          unfold forrBlockGates hadamardRangeGates ch0RangeGates; simp; omega), List.length_range]
      have hl_1 : (allOnesGates (n + R * (n + 1)) n).length = n := by unfold allOnesGates; simp; omega
      have hl_n : (negCtrlGates n (n + R * (n + 1) + n) R).length = R * 2 := by
        unfold negCtrlGates; rw [list_length_flatMap_const _ 2 (fun _ => rfl), List.length_range]
      have hl_t : (threshGates (n + R * (n + 1) + n) (n + R * (n + 1) + n + R)
          (n + R * (n + 1) + n + R + (R + 1) * (T + 1)) R T).length = 1 + R * (1 + T * 7) := by
        unfold threshGates
        rw [List.length_cons, list_length_flatMap_const _ (1 + T * 7) (fun _ => by
          unfold threshRowGates
          rw [List.length_cons, list_length_flatMap_const _ 7 (fun _ => rfl), List.length_range]; omega),
          List.length_range]; omega
      simp only [List.length_append, List.length_singleton, hl_b, hl_1, hl_n, hl_t]
      change R * (2 * n + 3) + n + R * 2 + (1 + R * (1 + T * 7)) + 1 ≤ 16 * C_R ^ 2 * (n + 1) ^ 8; nlinarith

/-- Exact acceptance probability of `razTalElemCircuit x.length` on any input word `x`. -/
theorem razTalElemCircuit_acceptProb (A : Word → Bool) (x : Word) :
    elemAcceptProb (razTalElemCircuit x.length) A x =
      if x = List.replicate x.length true ∧ 2 ≤ x.length then
        ∑ s : Fin (forrAmpReps x.length) → Bool,
          if forrAmpThreshNat x.length ≤ trueCount s then
            binomWeight (forrAmpReps x.length)
              ((1 + forrelationSlice x.length (oracleSlice A x.length)) / 2) s
          else 0
      else 0 := by
  let n := x.length
  by_cases hn2 : 2 ≤ n
  · have hnot_lt : ¬ n < 2 := by omega
    let R := forrAmpReps n; let T := forrAmpThreshNat n
    let postBase := n + R * (n + 1); let hitBase := postBase + n; let dpBase := hitBase + R
    let tmpBase := dpBase + (R + 1) * (T + 1); let outQ := tmpBase + R * T
    let numAnc := R * (n + 1) + n + R + (R + 1) * (T + 1) + R * T + 1; let q := n + numAnc
    have hq_eq : q = outQ + 1 := by dsimp only [q, numAnc, outQ, tmpBase, dpBase, hitBase, postBase]; omega
    let gs_post := allOnesGates postBase n ++ negCtrlGates n hitBase R ++
      threshGates hitBase dpBase tmpBase R T ++
      [ElemQuantumGate.ccnot (postBase + (n - 1)) (dpBase + R * (T + 1) + T) outQ]
    have hcirc : razTalElemCircuit n =
        { numAncillas := numAnc, outQubit := outQ, gates := allForrBlockGates n R ++ gs_post } := by
      unfold razTalElemCircuit; rw [ite_eq_right hnot_lt]
      simp [gs_post, List.append_assoc, R, T, postBase, hitBase, dpBase, tmpBase, outQ, numAnc]
    have hpost_cl : ∀ g ∈ gs_post, g.isClassical = true := by
      intro g hg; dsimp only [gs_post] at hg; simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with (((hg | hg) | hg) | rfl)
      · unfold allOnesGates at hg; simp only [List.mem_cons, List.mem_map] at hg
        rcases hg with rfl | ⟨_, _, rfl⟩ <;> rfl
      · unfold negCtrlGates at hg; rw [List.mem_flatMap] at hg; rcases hg with ⟨_, _, h⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> rfl
      · unfold threshGates at hg; simp only [List.mem_cons, List.mem_flatMap] at hg
        rcases hg with rfl | ⟨_, _, h⟩; · rfl
        · unfold threshRowGates at h; simp only [List.mem_cons, List.mem_flatMap] at h
          rcases h with rfl | ⟨_, _, h'⟩; · rfl
          · simp only [List.mem_cons, orGadget, List.not_mem_nil, or_false] at h'
            rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · rfl
    let ψ_mid := applyElemGates q A (allForrBlockGates n R) (initWordKet x numAnc)
    have hprob_pull : elemAcceptProb (razTalElemCircuit n) A x =
        ∑ z : BitVecN q, if execClassicalList q gs_post z ⟨outQ, by omega⟩ then ψ_mid z ^ 2 else 0 := by
      rw [hcirc]; unfold elemAcceptProb runElemCircuit; dsimp only
      rw [dite_eq_left (by omega), applyElemGates_append]
      exact applyElemGates_classical_sum q A gs_post hpost_cl (fun z => z ⟨outQ, by omega⟩) ψ_mid
    rw [hprob_pull]
    have hpost_sem : ∀ z : BitVecN q, (∀ j : Fin q, postBase ≤ j.1 → z j = false) →
        (execClassicalList q gs_post z ⟨outQ, by omega⟩ = true ↔
          (∀ i : Fin n, z ⟨i.1, by omega⟩ = true) ∧
          T ≤ (Finset.univ.filter fun r : Fin R =>
            z ⟨n + r.1 * (n + 1), by have := r.isLt; dsimp only [q, numAnc]; nlinarith⟩ = false).card) := by
      intro z hz0; dsimp only [gs_post]
      rw [execClassicalList_append, execClassicalList_append, execClassicalList_append]
      set z1 := execClassicalList q (allOnesGates postBase n) z with hz1_def
      obtain ⟨hz1_p, hz1_b⟩ := execClassicalList_allOnesGates q postBase n hn2
        (by dsimp only [postBase]; omega) (by dsimp only [q, numAnc, postBase]; omega) z
        (fun i hi => hz0 ⟨postBase + i, by dsimp only [q, numAnc, postBase]; omega⟩ (by dsimp only; omega))
      rw [← hz1_def] at hz1_p hz1_b
      set z2 := execClassicalList q (negCtrlGates n hitBase R) z1 with hz2_def
      obtain ⟨hz2_p, hz2_h⟩ := execClassicalList_negCtrlGates q n hitBase R
        (by dsimp only [hitBase, postBase]; omega) (by dsimp only [q, numAnc, hitBase, postBase]; omega) z1
        (fun r hr => by
          rw [hz1_p ⟨hitBase + r, by dsimp only [q, numAnc, hitBase, postBase]; omega⟩
            (Or.inr (by dsimp only [hitBase]; omega))]
          exact hz0 ⟨hitBase + r, by dsimp only [q, numAnc, hitBase, postBase]; omega⟩
            (by dsimp only [hitBase]; omega))
      rw [← hz2_def] at hz2_p hz2_h
      set z3 := execClassicalList q (threshGates hitBase dpBase tmpBase R T) z2 with hz3_def
      obtain ⟨hz3_p, hz3_b⟩ := execClassicalList_threshGates q hitBase dpBase tmpBase R T
        (by dsimp only [dpBase]; omega) (by dsimp only [tmpBase]; omega) (by omega) z2
        (fun j hj1 _ => by
          rw [hz2_p j (Or.inr (by dsimp only [dpBase] at hj1; omega)),
            hz1_p j (Or.inr (by dsimp only [dpBase, hitBase] at hj1; omega))]
          exact hz0 j (by dsimp only [dpBase, hitBase] at hj1; omega))
      rw [← hz3_def] at hz3_p hz3_b
      have hz3_and : z3 ⟨postBase + (n - 1), by dsimp only [q, numAnc, postBase]; omega⟩ =
          z1 ⟨postBase + (n - 1), by dsimp only [q, numAnc, postBase]; omega⟩ := by
        rw [hz3_p _ (Or.inl (by dsimp only [dpBase, hitBase]; omega)),
          hz2_p _ (Or.inl (by dsimp only [hitBase]; omega))]
      have hz3_out0 : z3 ⟨outQ, by omega⟩ = false := by
        rw [hz3_p _ (Or.inr (by dsimp only [outQ]; omega)),
          hz2_p _ (Or.inr (by dsimp only [outQ, tmpBase, dpBase]; omega)),
          hz1_p _ (Or.inr (by dsimp only [outQ, tmpBase, dpBase, hitBase]; omega))]
        exact hz0 ⟨outQ, by omega⟩ (by dsimp only [outQ, tmpBase, dpBase, hitBase]; omega)
      have hdp_lt_out : dpBase + R * (T + 1) + T < outQ := by dsimp only [outQ, tmpBase]; nlinarith
      rw [execClassicalList, execClassicalList,
        execClassicalGate_ccnot_clean (by dsimp only [q, numAnc, postBase]; omega)
          (by omega) (by omega) (by dsimp only [outQ, tmpBase, dpBase, hitBase]; omega) (by omega) z3 hz3_out0,
        Function.update_self, Bool.and_eq_true, hz3_and, hz1_b, hz3_b]
      have hcnt_eq : (Finset.univ.filter fun r : Fin R =>
          z2 ⟨hitBase + r.1, by have := r.isLt; dsimp only [q, numAnc, hitBase, postBase]; omega⟩ = true).card =
          (Finset.univ.filter fun r : Fin R =>
            z ⟨n + r.1 * (n + 1), by have := r.isLt; dsimp only [q, numAnc]; nlinarith⟩ = false).card := by
        congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hr_lt : n + r.1 * (n + 1) < postBase := by dsimp only [postBase]; have := r.isLt; nlinarith
        rw [hz2_h r.1 r.isLt, hz1_p ⟨n + r.1 * (n + 1), by omega⟩ (Or.inl hr_lt), Bool.not_eq_true']
      rw [hcnt_eq]
    by_cases hx1 : x = List.replicate n true
    · rw [ite_eq_left ⟨hx1, hn2⟩]
      have hx_true : ∀ i : Fin n, x[i.1]'i.2 = true := fun i => by
        have := congrArg (fun l : Word => l[i.1]?) hx1; simp [List.getElem?_eq_getElem i.2] at this; exact this
      let embedV (v : Fin R → ForrCoord n) : BitVecN q := fun j =>
        if hj1 : j.1 < n then true
        else if hj2 : j.1 < postBase then
          let off := j.1 - n
          let r : Fin R := ⟨off / (n + 1), Nat.div_lt_of_lt_mul (by
            rw [mul_comm]; dsimp only [off, postBase] at *; omega)⟩
          if hrem : off % (n + 1) = 0 then (v r).1
          else (v r).2 ⟨off % (n + 1) - 1, by have := Nat.mod_lt off (by omega : 0 < n + 1); omega⟩
        else false
      have hembed_in : ∀ (v : Fin R → ForrCoord n) (i : Fin n),
          embedV v ⟨i.1, by omega⟩ = x[i.1]'i.2 := fun v i => by
        dsimp only [embedV]; rw [dite_eq_left i.isLt, hx_true i]
      have hembed_post : ∀ (v : Fin R → ForrCoord n) (j : Fin q),
          postBase ≤ j.1 → embedV v j = false := fun v j hj => by
        dsimp only [embedV]; rw [dite_eq_right (by dsimp only [postBase] at hj; omega), dite_eq_right (by omega)]
      have hembed_block : ∀ (v : Fin R → ForrCoord n) (r : Fin R),
          extractBlock (embedV v) (n + r.1 * (n + 1)) n
            (by have := r.isLt; dsimp only [q, numAnc]; nlinarith) = v r := by
        intro v r; unfold extractBlock; apply Prod.ext
        · dsimp only [embedV]
          rw [dite_eq_right (by omega), dite_eq_left (by dsimp only [postBase]; have := r.isLt; nlinarith)]
          have hsub : n + r.1 * (n + 1) - n = r.1 * (n + 1) := by omega
          rw [dite_eq_left (by rw [hsub]; exact Nat.mul_mod_left r.1 (n + 1))]
          congr 2; ext; dsimp only; rw [hsub]; exact Nat.mul_div_cancel r.1 (Nat.succ_pos n)
        · funext i; unfold extractBits; dsimp only [embedV]
          rw [dite_eq_right (by omega),
            dite_eq_left (by dsimp only [postBase]; have := r.isLt; have := i.isLt; nlinarith)]
          have hsub : n + r.1 * (n + 1) + 1 + i.1 - n = (i.1 + 1) + (n + 1) * r.1 := by ring_nf; omega
          have hdiv : (n + r.1 * (n + 1) + 1 + i.1 - n) / (n + 1) = r.1 := by
            rw [hsub, Nat.add_mul_div_left _ _ (Nat.succ_pos n), Nat.div_eq_of_lt (by have := i.isLt; omega), zero_add]
          have hmod : (n + r.1 * (n + 1) + 1 + i.1 - n) % (n + 1) = i.1 + 1 := by
            rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
          rw [dite_eq_right (by omega)]
          have hr_eq : (⟨(n + r.1 * (n + 1) + 1 + i.1 - n) / (n + 1),
              Nat.div_lt_of_lt_mul (by have := r.isLt; have := i.isLt; nlinarith)⟩ : Fin R) = r := Fin.ext hdiv
          have hi_eq : (⟨(n + r.1 * (n + 1) + 1 + i.1 - n) % (n + 1) - 1,
              by have := Nat.mod_lt (n + r.1 * (n + 1) + 1 + i.1 - n) (Nat.succ_pos n); omega⟩ : Fin n) = i :=
            Fin.ext (by dsimp only; omega)
          rw [hr_eq, hi_eq]
      have hembed_inj : Function.Injective embedV := fun v₁ v₂ h =>
        funext fun r => by rw [← hembed_block v₁ r, ← hembed_block v₂ r, h]
      have hmid_eq := applyElemGates_allForrBlockGates x numAnc R A (by dsimp only [numAnc, n]; omega)
      have hsub : (∑ z : BitVecN q, if execClassicalList q gs_post z ⟨outQ, by omega⟩ then ψ_mid z ^ 2 else 0) =
          ∑ z ∈ Finset.univ.image embedV,
            if execClassicalList q gs_post z ⟨outQ, by omega⟩ then ψ_mid z ^ 2 else 0 := by
        symm; apply Finset.sum_subset (Finset.subset_univ _); intro z _ hznot
        by_cases hmatch : (∀ i : Fin n, z ⟨i.1, by omega⟩ = x[i.1]'i.2) ∧ (∀ j : Fin q, postBase ≤ j.1 → z j = false)
        · exfalso; apply hznot; rw [Finset.mem_image]
          refine ⟨fun r => extractBlock z (n + r.1 * (n + 1)) n (by have := r.isLt; dsimp only [q, numAnc]; nlinarith),
            Finset.mem_univ _, funext fun j => ?_⟩
          dsimp only [embedV]
          by_cases hj1 : j.1 < n
          · rw [dite_eq_left hj1]; have := hmatch.1 ⟨j.1, hj1⟩; rw [hx_true ⟨j.1, hj1⟩] at this; exact this.symm
          · rw [dite_eq_right hj1]; by_cases hj2 : j.1 < postBase
            · rw [dite_eq_left hj2]
              have hdm : n + (j.1 - n) / (n + 1) * (n + 1) + (j.1 - n) % (n + 1) = j.1 := by
                have := Nat.div_add_mod (j.1 - n) (n + 1); rw [mul_comm] at this; omega
              by_cases hrem : (j.1 - n) % (n + 1) = 0
              · rw [dite_eq_left hrem]; exact congrArg z (Fin.ext (by dsimp only; omega))
              · rw [dite_eq_right hrem]; exact congrArg z (Fin.ext (by dsimp only; omega))
            · rw [dite_eq_right hj2]; exact (hmatch.2 j (by omega)).symm
        · have hzero : ψ_mid z = 0 := by dsimp only [ψ_mid]; rw [hmid_eq z, ite_eq_right hmatch]
          simp [hzero]
      rw [hsub, Finset.sum_image (fun _ _ _ _ h => hembed_inj h)]
      have hsum_v :
          (∑ v : Fin R → ForrCoord n,
              if execClassicalList q gs_post (embedV v) ⟨outQ, by omega⟩ then ψ_mid (embedV v) ^ 2 else 0) =
            ∑ v : Fin R → ForrCoord n,
              if T ≤ (Finset.univ.filter fun r : Fin R => (v r).1 = false).card then
                ∏ r : Fin R, forrelation1QueryState n (oracleSlice A n) (v r) ^ 2 else 0 := by
        congr 1; funext v
        have hpsi : ψ_mid (embedV v) = ∏ r : Fin R, forrelation1QueryState n (oracleSlice A n) (v r) := by
          dsimp only [ψ_mid]; rw [hmid_eq (embedV v), ite_eq_left ⟨hembed_in v, hembed_post v⟩]
          exact Finset.prod_congr rfl fun r _ => by rw [hembed_block v r]
        have hcond : execClassicalList q gs_post (embedV v) ⟨outQ, by omega⟩ = true ↔
            T ≤ (Finset.univ.filter fun r : Fin R => (v r).1 = false).card := by
          rw [hpost_sem (embedV v) (hembed_post v)]
          have hall1 : ∀ i : Fin n, embedV v ⟨i.1, by omega⟩ = true := fun i => by rw [hembed_in v i, hx_true i]
          have hcard_eq : (Finset.univ.filter fun r : Fin R =>
                embedV v ⟨n + r.1 * (n + 1), by have := r.isLt; dsimp only [q, numAnc]; nlinarith⟩ = false).card =
              (Finset.univ.filter fun r : Fin R => (v r).1 = false).card := by
            congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [extractBlock] using congrArg (· = false) (congrArg Prod.fst (hembed_block v r))
          rw [hcard_eq]; exact ⟨fun h => h.2, fun h => ⟨hall1, h⟩⟩
        rw [hpsi, Finset.prod_pow]; simp only [hcond]
      rw [hsum_v]
      let e : (Fin R → ForrCoord n) ≃ ((Fin R → Bool) × (Fin R → BitVecN n)) :=
        { toFun := fun v => (fun r => !(v r).1, fun r => (v r).2)
          invFun := fun p r => (!(p.1 r), p.2 r)
          left_inv := fun v => by funext r; cases hvr : v r; simp [hvr]
          right_inv := fun p => Prod.ext (funext fun r => by simp) rfl }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      congr 1; funext s
      have hcard : ∀ ys : Fin R → BitVecN n,
          (Finset.univ.filter fun r : Fin R => (e.symm (s, ys) r).1 = false).card = trueCount s :=
        fun _ => by unfold trueCount; congr 1; ext r; simp [e]
      simp_rw [hcard]; split_ifs with hth
      · simp only [e, Equiv.coe_fn_symm_mk]
        rw [← Fintype.prod_sum (fun (r : Fin R) (y : BitVecN n) =>
            forrelation1QueryState n (oracleSlice A n) (!(s r), y) ^ 2)]
        unfold binomWeight; apply Finset.prod_congr rfl; intro r _
        cases s r
        · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          have hrej := forrelation1QueryRejectProb_eq n (oracleSlice A n)
          unfold forrelation1QueryRejectProb at hrej; rw [hrej]; ring
        · simp only [Bool.not_true, ↓reduceIte]; exact forrelation1QueryAcceptProb_eq n (oracleSlice A n)
      · simp
    · rw [ite_eq_right (fun h => hx1 h.1)]
      apply Finset.sum_eq_zero; intro z _
      by_cases hmatch : (∀ i : Fin n, z ⟨i.1, by omega⟩ = x[i.1]'i.2) ∧ (∀ j : Fin q, postBase ≤ j.1 → z j = false)
      · have hnot_all : ¬ (∀ i : Fin n, z ⟨i.1, by omega⟩ = true) := fun hall => hx1 <| by
          apply List.ext_getElem (by simp [n]); intro i h1 _
          rw [List.getElem_replicate, ← hmatch.1 ⟨i, h1⟩]; exact hall ⟨i, h1⟩
        have ho_f : execClassicalList q gs_post z ⟨outQ, by omega⟩ = false := by
          cases ho : execClassicalList q gs_post z ⟨outQ, by omega⟩
          · rfl
          · exact absurd ((hpost_sem z hmatch.2).mp ho).1 hnot_all
        simp [ho_f]
      · have hzero : ψ_mid z = 0 := by
          dsimp only [ψ_mid]; rw [applyElemGates_allForrBlockGates x numAnc R A (by dsimp only [numAnc, n]; omega) z,
            ite_eq_right hmatch]
        simp [hzero]
  · have hlt : n < 2 := by omega
    rw [ite_eq_right (fun h => hn2 h.2), show razTalElemCircuit n = { numAncillas := 1, outQubit := n, gates := [] } by
      unfold razTalElemCircuit; exact ite_eq_left hlt]
    unfold elemAcceptProb runElemCircuit; dsimp only; rw [dite_eq_left (Nat.lt_add_one n)]; simp only [applyElemGates]
    apply Finset.sum_eq_zero; intro z _
    by_cases hz : z ⟨n, Nat.lt_add_one n⟩ = true
    · rw [ite_eq_left hz, initWordKet, ite_eq_right (by
        rintro ⟨_, ha⟩; have := ha ⟨0, Nat.zero_lt_one⟩; simp only [Nat.add_zero] at this; rw [hz] at this; cases this)]
      norm_num
    · rw [ite_eq_right hz]

/-- **Amplified Quantum Forrelation Upper Bound (`razTalLang_inBQPA`):**
`razTalLang` is decided in uniform elementary-gate `InBQPA razTalOracle` with `O(n^4)` oracle
queries, `O(n^8)` qubits, and `O(n^8)` elementary gates. -/
theorem razTalLang_inBQPA : InBQPA razTalOracle razTalLang := by
  let C_R : Nat := 4 * 32768 ^ 2
  refine ⟨16 * C_R ^ 2, 8, C_R, 4, 16 * C_R ^ 2, 8, razTalElemCircuit,
    razTalElemCircuit_primrec, fun n => ?_, fun x => ?_⟩
  · obtain ⟨hq, hqry, hg⟩ := razTalElemCircuit_bounds n
    exact ⟨razTalElemCircuit_wellFormed n, hq, hqry, hg⟩
  · let n := x.length
    by_cases hvalid : x = List.replicate n true ∧ 2 ≤ n
    · have hn2 : 2 ≤ n := hvalid.2
      have hn1 : 1 ≤ n := by omega
      have hprob_eq : elemAcceptProb (razTalElemCircuit n) razTalOracle x =
          ∑ s : Fin (forrAmpReps n) → Bool,
            if Nat.ceil ((forrAmpReps n : ℝ) * (1 / 2 + 3 * rtEps n / 64)) ≤ trueCount s then
              binomWeight (forrAmpReps n)
                ((1 + forrelationSlice n (oracleSlice razTalOracle n)) / 2) s
            else 0 := by
        rw [razTalElemCircuit_acceptProb razTalOracle x, ite_eq_left hvalid,
          natCeil_forrAmpThresh_eq hn1]
      let p : ℝ := (1 + forrelationSlice n (oracleSlice razTalOracle n)) / 2
      let θ : ℝ := 1 / 2 + 3 * rtEps n / 64
      let d : ℝ := rtEps n / 64
      have heps_pos : 0 < rtEps n := rtEps_pos hn1
      have hd_pos : 0 < d := by dsimp only [d]; positivity
      have hΦ_abs := abs_le.mp (abs_forrelationSlice_le_one n (oracleSlice razTalOracle n))
      have hp0 : 0 ≤ p := by dsimp only [p]; linarith
      have hp1 : p ≤ 1 := by dsimp only [p]; linarith
      have hRd2 : 4 ≤ (forrAmpReps n : ℝ) * d ^ 2 := by
        dsimp only [forrAmpReps, d]; unfold rtEps; push_cast
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have heq : (4 : ℝ) * (32768 * (n : ℝ) ^ 2) ^ 2 *
            ((512 * (n : ℝ) ^ 2)⁻¹ / 64) ^ 2 = 4 := by field_simp [hn0]; ring
        linarith
      have hRd : 2 ≤ (forrAmpReps n : ℝ) * d := by
        dsimp only [forrAmpReps, d]; unfold rtEps; push_cast
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have heq : (4 : ℝ) * (32768 * (n : ℝ) ^ 2) ^ 2 *
            ((512 * (n : ℝ) ^ 2)⁻¹ / 64) = 4 * 32768 * (n : ℝ) ^ 2 := by field_simp [hn0]; ring
        rw [heq]
        have hn1' : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 n hn1
        linarith
      have hcheb := chebyshev_amplification (R := forrAmpReps n) (θ := θ) (d := d) (p := p)
        hd_pos hp0 hp1 hRd2 hRd
      refine ⟨fun hLtrue => ?_, fun hLfalse => ?_⟩
      · unfold razTalLang at hLtrue; rw [decide_eq_true_eq] at hLtrue
        rw [hprob_eq]; exact hcheb.1 (by dsimp only [θ, d, p]; linarith [hLtrue.2.2])
      · have hnot : ¬ (rtEps n / 8 ≤ forrelationSlice n (oracleSlice razTalOracle n)) := by
          intro hge
          have hLt : razTalLang x = true := by
            unfold razTalLang; rw [decide_eq_true_eq]; exact ⟨hvalid.1, hvalid.2, hge⟩
          exact Bool.false_ne_true (hLfalse.symm.trans hLt)
        have hNo : |forrelationSlice n (oracleSlice razTalOracle n)| ≤ rtEps n / 16 :=
          (razTalOracle_promise hn2).resolve_left hnot
        rw [hprob_eq]; exact hcheb.2 (by dsimp only [θ, d, p]; linarith [(abs_le.mp hNo).2])
    · have hprob0 : elemAcceptProb (razTalElemCircuit n) razTalOracle x = 0 := by
        rw [razTalElemCircuit_acceptProb razTalOracle x, ite_eq_right hvalid]
      have hLfalse : razTalLang x = false := by
        unfold razTalLang; rw [decide_eq_false_iff_not]; intro h; exact hvalid ⟨h.1, h.2.1⟩
      exact ⟨fun h => absurd (hLfalse.symm.trans h) Bool.false_ne_true,
        fun _ => by rw [hprob0]; norm_num⟩

/-- **Raz–Tal Oracle Separation Theorem (`BQP^A ⊄ PH^A`):**
There exists a concrete oracle `A : Word → Bool` (`razTalOracle`) and unary language
`L : Word → Bool` (`razTalLang`) such that `L ∈ BQP^A` (`InBQPA A L`) and `L ∉ PH^A`
(`¬ InPHA A L`). -/
theorem raz_tal_oracle_separation_bqp_not_in_ph :
    ∃ (A : Word → Bool) (L : Word → Bool), InBQPA A L ∧ ¬ InPHA A L :=
  ⟨razTalOracle, razTalLang, razTalLang_inBQPA, razTalLang_not_inPHA⟩

/-- Extended separation witness including explicit non-membership in `P^A`, `NP^A`, and `PH^A`. -/
theorem raz_tal_oracle_separation_full :
    ∃ (A : Word → Bool) (L : Word → Bool),
      InBQPA A L ∧ ¬ InPHA A L ∧ ¬ InPA A L ∧ ¬ InNPA A L :=
  ⟨razTalOracle, razTalLang, razTalLang_inBQPA, razTalLang_not_inPHA,
    razTalLang_not_inPA, razTalLang_not_inNPA⟩

end PNP.RazTalOracleSeparationTheorem
