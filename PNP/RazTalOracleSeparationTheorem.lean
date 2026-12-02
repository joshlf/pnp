/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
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
5. **Relativized `BQP^A` Upper Bound & Main Theorem:**
   Defines `InBQPA` over orthogonal quantum query circuit families (`QuantumQueryAlg`), proves
   `razTalLang_inBQPA` via parallel amplification `amplifiedForrelationAlg` and
   `chebyshev_amplification` (`O(n^4)` queries, `O(n^5)` qubits and gates), and concludes
   `raz_tal_oracle_separation_bqp_not_in_ph : ∃ A L, InBQPA A L ∧ ¬ InPHA A L`.

## Scope Notes

- `InBQPA` is formalized via polynomial-qubit, polynomial-query, polynomial-gate orthogonal
  quantum query circuits (`QuantumQueryAlg`), and the witness circuit family `razTalDeciderAlg`
  is explicitly uniform (parallel repetitions of `forrelation1QueryAlg n` on unary inputs `1^n`
  with `n ≥ 2`, and a `0`-query constant-reject circuit otherwise).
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

/-! ## Section 5: Relativized `BQP^A` Upper Bound & Main Separation Theorem -/

/-- Relativized bounded-error quantum polynomial time (`BQP^A`): `L` is decided with two-sided
error `≤ 1/3` by a family of orthogonal quantum query circuits (`QuantumQueryAlg`) with
polynomially bounded qubit count, query count, and elementary gate count. -/
def InBQPA (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (c_q d_q c_qry d_qry c_g d_g : Nat)
    (S : Word → Type) (_ : ∀ x, Fintype (S x))
    (alg : ∀ x : Word, QuantumQueryAlg (S x)),
    ∀ x : Word,
      (alg x).numQubits ≤ c_q * (x.length + 1) ^ d_q ∧
      (alg x).numQueries ≤ c_qry * (x.length + 1) ^ d_qry ∧
      (alg x).gateCount ≤ c_g * (x.length + 1) ^ d_g ∧
      (L x = true → (2 / 3 : ℝ) ≤ algAcceptProb (alg x) A) ∧
      (L x = false → algAcceptProb (alg x) A ≤ 1 / 3)

/-- Trivial `0`-qubit, `0`-query, `0`-gate constant-reject `QuantumQueryAlg Unit`. -/
def constRejectQuantumAlg : QuantumQueryAlg Unit where
  numQubits := 0
  card_eq := by simp
  numQueries := 0
  gateCount := 0
  initState := fun _ => 1
  init_norm_sq := by simp
  layer := fun _ => ⟨id, fun _ => rfl⟩
  queryWord := fun q => Fin.elim0 q
  accept := fun _ => false

/-- `constRejectQuantumAlg` accepts with exact probability `0` on every oracle `A`. -/
theorem constRejectQuantumAlg_acceptProb (A : Word → Bool) :
    algAcceptProb constRejectQuantumAlg A = 0 := by
  simp [algAcceptProb, constRejectQuantumAlg]

/-- Repetition count `R(n) = 4 * (32768 * n^2)^2` for Chebyshev amplification of the 1-query
quantum Forrelation circuit across gap `ε(n)/64 = (32768 * n^2)⁻¹`. -/
def forrAmpReps (n : Nat) : Nat :=
  4 * (32768 * n ^ 2) ^ 2

/-- Acceptance threshold `⌈R(n) * (1/2 + 3 ε(n) / 64)⌉` for `forrAmpReps n` parallel trials. -/
noncomputable def forrAmpThresh (n : Nat) : Nat :=
  Nat.ceil ((forrAmpReps n : ℝ) * (1 / 2 + 3 * rtEps n / 64))

/-- Boolean validity predicate for Raz–Tal unary inputs `1^n` with `n ≥ 2`. -/
def isValidForrInput (x : Word) : Bool :=
  decide (x = List.replicate x.length true ∧ 2 ≤ x.length)

/-- State space of the uniform Raz–Tal quantum decider indexed by length `n` and validity flag `b`. -/
abbrev razTalDeciderSpaceAux (n : Nat) : Bool → Type
  | true => Fin (forrAmpReps n) → ForrCoord n
  | false => Unit

/-- `Fintype` instance on `razTalDeciderSpaceAux n b`. -/
abbrev instFintypeRazTalDeciderSpaceAux (n : Nat) :
    (b : Bool) → Fintype (razTalDeciderSpaceAux n b)
  | true => Pi.instFintype
  | false => PUnit.fintype

attribute [instance] instFintypeRazTalDeciderSpaceAux

/-- Explicit uniform quantum circuit family indexed by `(n, b)`: parallel `forrAmpReps n`-copy
amplification of `forrelation1QueryAlg n` when `b = true`, and `constRejectQuantumAlg` when
`b = false`. -/
noncomputable def razTalDeciderAlgAux (n : Nat) :
    (b : Bool) → QuantumQueryAlg (razTalDeciderSpaceAux n b)
  | true => amplifiedForrelationAlg n (forrAmpReps n) (forrAmpThresh n)
  | false => constRejectQuantumAlg

/-- State space of the uniform Raz–Tal quantum decider on input `x`. -/
abbrev razTalDeciderSpace (x : Word) : Type :=
  razTalDeciderSpaceAux x.length (isValidForrInput x)

/-- `Fintype` instance on `razTalDeciderSpace x`. -/
abbrev instFintypeRazTalDeciderSpace (x : Word) : Fintype (razTalDeciderSpace x) :=
  instFintypeRazTalDeciderSpaceAux x.length (isValidForrInput x)

attribute [instance] instFintypeRazTalDeciderSpace

/-- Explicit uniform quantum circuit family deciding `razTalLang` relative to `razTalOracle`:
parallel `forrAmpReps n`-copy amplification of `forrelation1QueryAlg n` on valid unary inputs
`1^n` (`n ≥ 2`), and `constRejectQuantumAlg` otherwise. -/
noncomputable def razTalDeciderAlg (x : Word) : QuantumQueryAlg (razTalDeciderSpace x) :=
  razTalDeciderAlgAux x.length (isValidForrInput x)

/-- Resource and acceptance-probability reduction of `razTalDeciderAlg` on valid unary inputs. -/
private theorem razTalDeciderAlg_of_valid {x : Word} (hvalid : isValidForrInput x = true) :
    (razTalDeciderAlg x).numQubits = forrAmpReps x.length * (x.length + 1) ∧
    (razTalDeciderAlg x).numQueries = forrAmpReps x.length ∧
    (razTalDeciderAlg x).gateCount = forrAmpReps x.length * (2 * x.length + 2) ∧
    algAcceptProb (razTalDeciderAlg x) razTalOracle =
      algAcceptProb
        (amplifiedForrelationAlg x.length (forrAmpReps x.length) (forrAmpThresh x.length))
        razTalOracle := by
  have haux : ∀ (b : Bool), b = true →
      (razTalDeciderAlgAux x.length b).numQubits = forrAmpReps x.length * (x.length + 1) ∧
      (razTalDeciderAlgAux x.length b).numQueries = forrAmpReps x.length ∧
      (razTalDeciderAlgAux x.length b).gateCount = forrAmpReps x.length * (2 * x.length + 2) ∧
      algAcceptProb (razTalDeciderAlgAux x.length b) razTalOracle =
        algAcceptProb
          (amplifiedForrelationAlg x.length (forrAmpReps x.length) (forrAmpThresh x.length))
          razTalOracle := by
    rintro (_ | _) hb
    · cases hb
    · exact ⟨rfl, rfl, rfl, rfl⟩
  exact haux (isValidForrInput x) hvalid

/-- Resource and acceptance-probability reduction of `razTalDeciderAlg` on invalid inputs. -/
private theorem razTalDeciderAlg_of_invalid {x : Word} (hinvalid : isValidForrInput x = false) :
    (razTalDeciderAlg x).numQubits = 0 ∧
    (razTalDeciderAlg x).numQueries = 0 ∧
    (razTalDeciderAlg x).gateCount = 0 ∧
    algAcceptProb (razTalDeciderAlg x) razTalOracle = 0 := by
  have haux : ∀ (b : Bool), b = false →
      (razTalDeciderAlgAux x.length b).numQubits = 0 ∧
      (razTalDeciderAlgAux x.length b).numQueries = 0 ∧
      (razTalDeciderAlgAux x.length b).gateCount = 0 ∧
      algAcceptProb (razTalDeciderAlgAux x.length b) razTalOracle = 0 := by
    rintro (_ | _) hb
    · exact ⟨rfl, rfl, rfl, constRejectQuantumAlg_acceptProb razTalOracle⟩
    · cases hb
  exact haux (isValidForrInput x) hinvalid

/-- **Amplified Quantum Forrelation Upper Bound (`razTalLang_inBQPA`):**
`razTalLang` is decided in `InBQPA razTalOracle` with `O(n^4)` oracle queries, `O(n^5)` qubits,
and `O(n^5)` elementary gates. -/
theorem razTalLang_inBQPA : InBQPA razTalOracle razTalLang := by
  let C_R : Nat := 4 * 32768 ^ 2
  refine ⟨C_R, 5, C_R, 4, 2 * C_R, 5,
    razTalDeciderSpace, instFintypeRazTalDeciderSpace, razTalDeciderAlg, fun x => ?_⟩
  let n := x.length
  by_cases hvalid : x = List.replicate n true ∧ 2 ≤ n
  · have hvalid_b : isValidForrInput x = true := by
      unfold isValidForrInput; rw [decide_eq_true_eq]; exact hvalid
    obtain ⟨hq, hqry, hg, hacc⟩ := razTalDeciderAlg_of_valid hvalid_b
    have hn2 : 2 ≤ n := hvalid.2
    have hn1 : 1 ≤ n := by omega
    have hR_le : forrAmpReps n ≤ C_R * (n + 1) ^ 4 := by
      unfold forrAmpReps
      have h1 : 4 * (32768 * n ^ 2) ^ 2 = C_R * n ^ 4 := by dsimp only [C_R]; ring
      rw [h1]
      exact Nat.mul_le_mul_left C_R (Nat.pow_le_pow_left (Nat.le_succ n) 4)
    have hR_pos : 1 ≤ forrAmpReps n := by
      unfold forrAmpReps
      have h2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
      have h3 : 1 ≤ (32768 * n ^ 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      omega
    have hqubits : (razTalDeciderAlg x).numQubits ≤ C_R * (n + 1) ^ 5 := by
      rw [hq, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right (n + 1) hR_le
    have hqueries : (razTalDeciderAlg x).numQueries ≤ C_R * (n + 1) ^ 4 := by
      rw [hqry]; exact hR_le
    have hgates : (razTalDeciderAlg x).gateCount ≤ 2 * C_R * (n + 1) ^ 5 := by
      rw [hg]
      change forrAmpReps n * (2 * n + 2) ≤ 2 * C_R * (n + 1) ^ 5
      rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_succ]
      have h1 : forrAmpReps n * (2 * (n + 1)) ≤ C_R * (n + 1) ^ 4 * (2 * (n + 1)) :=
        Nat.mul_le_mul_right _ hR_le
      have h2 : C_R * (n + 1) ^ 4 * (2 * (n + 1)) = 2 * C_R * ((n + 1) ^ 4 * (n + 1)) := by ring
      omega
    have hprob_eq : algAcceptProb (razTalDeciderAlg x) razTalOracle =
        ∑ s : Fin (forrAmpReps n) → Bool,
          if forrAmpThresh n ≤ trueCount s then
            binomWeight (forrAmpReps n)
              ((1 + forrelationSlice n (oracleSlice razTalOracle n)) / 2) s
          else 0 := by
      rw [hacc]
      exact amplifiedForrelationAlg_acceptProb n (forrAmpReps n) (forrAmpThresh n) hR_pos
        razTalOracle
    -- Apply `chebyshev_amplification` with `θ = 1/2 + 3 ε / 64`, `d = ε / 64`.
    let p : ℝ := (1 + forrelationSlice n (oracleSlice razTalOracle n)) / 2
    let θ : ℝ := 1 / 2 + 3 * rtEps n / 64
    let d : ℝ := rtEps n / 64
    have heps_pos : 0 < rtEps n := rtEps_pos hn1
    have hd_pos : 0 < d := by dsimp only [d]; positivity
    have hΦ_abs := abs_le.mp (abs_forrelationSlice_le_one n (oracleSlice razTalOracle n))
    have hp0 : 0 ≤ p := by dsimp only [p]; linarith
    have hp1 : p ≤ 1 := by dsimp only [p]; linarith
    have hRd2 : 4 ≤ (forrAmpReps n : ℝ) * d ^ 2 := by
      dsimp only [forrAmpReps, d]
      unfold rtEps
      push_cast
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (4 : ℝ) * (32768 * (n : ℝ) ^ 2) ^ 2 * ((512 * (n : ℝ) ^ 2)⁻¹ / 64) ^ 2 = 4 := by
        field_simp [hn0]; ring
      linarith
    have hRd : 2 ≤ (forrAmpReps n : ℝ) * d := by
      dsimp only [forrAmpReps, d]
      unfold rtEps
      push_cast
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heq : (4 : ℝ) * (32768 * (n : ℝ) ^ 2) ^ 2 * ((512 * (n : ℝ) ^ 2)⁻¹ / 64) =
          4 * 32768 * (n : ℝ) ^ 2 := by
        field_simp [hn0]; ring
      rw [heq]
      have hn1' : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 n (by omega)
      linarith
    have hcheb := chebyshev_amplification (R := forrAmpReps n) (θ := θ) (d := d) (p := p)
      hd_pos hp0 hp1 hRd2 hRd
    refine ⟨hqubits, hqueries, hgates, fun hLtrue => ?_, fun hLfalse => ?_⟩
    · unfold razTalLang at hLtrue
      rw [decide_eq_true_eq] at hLtrue
      have hpyes : θ + d ≤ p := by
        dsimp only [θ, d, p]; linarith [hLtrue.2.2]
      rw [hprob_eq]
      exact hcheb.1 hpyes
    · have hnot : ¬ (rtEps n / 8 ≤ forrelationSlice n (oracleSlice razTalOracle n)) := by
        intro hge
        have hLtrue : razTalLang x = true := by
          unfold razTalLang; rw [decide_eq_true_eq]; exact ⟨hvalid.1, hvalid.2, hge⟩
        exact Bool.false_ne_true (hLfalse.symm.trans hLtrue)
      have hprom := razTalOracle_promise hn2
      have hNo : |forrelationSlice n (oracleSlice razTalOracle n)| ≤ rtEps n / 16 := by
        rcases hprom with hYes | hNo
        · exact absurd hYes hnot
        · exact hNo
      have hpno : p ≤ θ - d := by
        dsimp only [θ, d, p]; linarith [(abs_le.mp hNo).2]
      rw [hprob_eq]
      exact hcheb.2 hpno
  · -- Malformed or short input (`x ≠ 1^n` or `n < 2`): `razTalLang x = false` and `algAcceptProb = 0`.
    have hinvalid_b : isValidForrInput x = false := by
      unfold isValidForrInput; rw [decide_eq_false_iff_not]; exact hvalid
    obtain ⟨hq0, hqry0, hg0, hprob0⟩ := razTalDeciderAlg_of_invalid hinvalid_b
    have hLfalse : razTalLang x = false := by
      unfold razTalLang
      rw [decide_eq_false_iff_not]
      intro h; exact hvalid ⟨h.1, h.2.1⟩
    refine ⟨by rw [hq0]; exact Nat.zero_le _, by rw [hqry0]; exact Nat.zero_le _,
      by rw [hg0]; exact Nat.zero_le _,
      fun h => absurd (hLfalse.symm.trans h) Bool.false_ne_true,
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
