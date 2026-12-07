/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import PNP.FT01FullDerandNotionsAndImplicationsCore

/-!
# Non-Black-Box Derandomization Oracle Separation (Fortnow 2001)

This module constructs the landmark relativized oracle separation of Lance Fortnow, *"Comparing
Notions of Full Derandomization"* (*16th IEEE Conference on Computational Complexity (CCC '01)*,
pp. 28–34, 2001, `doi:10.1109/ccc.2001.933869`), together with a companion relativized contrast
demonstrating non-triviality of all full-derandomization hypotheses.

## Main Contents

1. **First-Differing-Query Determinism and Truncated Query Invariance (`Section 1`):**
   - `evalGatesTrace_first_diff` and `OracleWordProg.first_diff`: whenever two oracles produce
     distinct executions of a circuit or `OracleWordProg`, there is an earliest query index `i`
     where both executions ask the exact same query `q` and receive opposite oracle bits.
   - `truncQueries` and `run_eq_of_agree_truncQueries`: agreeing with `A₁` on the first `B`
     queries of length `≤ B` suffices to force `p.run A₂ x = p.run A₁ x` whenever
     `p.steps A₂ x ≤ B`.
2. **Keyed Band-2 Oracle Circuits and Finite Truth-Table Circuits (`Section 2`):**
   - `band2KeyedCircuit n K k`: single-oracle-gate circuit of size `3 * n + 2 * K + 4` querying
     `A (true :: List.ofFn k ++ List.ofFn x)`.
   - `exists_pure_circuit_for_fn`: Shannon-expansion construction producing an explicit pure Boolean
     circuit for every finite function `BinVec n → Bool` (used to cover finite input-length
     prefixes `n < N₀` in `InSIZEPolyA`).
3. **Slack-Gated `CAPP` Stage Step and Key-Sensitivity Counting (`Section 3`):**
   - `baseOracle` and `stepOracle`: well-founded length-recursive oracle step combining Band-1
     `1/12`-threshold `CAPP` queries (with slack gate `M_t * |Δ acceptCount| < 2 ^ m`) and a
     single-key Band-2 table at length `L_t = 1 + K_t + n_t`.
   - `stepOracle_bad_keys_le`: strong induction on query length proving that for every query `q`,
     at most `M_t ^ (Nat.log 2 q.length) * q.length ^ 2` keys `k : BinVec K_t` can cause
     `stepOracle` to disagree with `A_prev` on `q`.
   - `stepOracle_capp_drift`: exact rational drift invariant tracking cumulative `1 / M_t` error.
4. **Landmark Fortnow (2001) Separation Oracle `A_ft01` (`Section 4`):**
   - Countable stage construction `stageState` over all `(e, c, n)` with `n ≥ 3`, `e ≤ n`, `c ≤ n`,
     key width `K_t = (n + 1) ^ 6 + 2 * t`, and geometric slack `M_t = 24 * 2 ^ (t + 2)`.
   - Stabilized limit oracle `ft01Oracle` simultaneously satisfying:
     - `CAPPInP ft01Oracle`,
     - `PromiseBPPeqPromiseP ft01Oracle`, `BPPEqP ft01Oracle`, `RPEqP ft01Oracle`,
       `MAEqNP ft01Oracle`,
     - `∀ L, InEA ft01Oracle L → InSIZEPolyA ft01Oracle L` (`E^A ⊆ SIZE^A(poly)`),
     - `¬ HasBlackBoxHSG ft01Oracle` and `¬ HasBlackBoxPRG ft01Oracle`.
5. **Companion Failure Oracle `B_fail` (`Section 5`):**
   - Sparse-length diagonalization oracle `failDerandOracle` with a unary `RP^B ⊆ BPP^B` language
     outside `P^B`, establishing `¬ RPEqP B`, `¬ BPPEqP B`, `¬ PromiseRPeqPromiseP B`,
     `¬ PromiseBPPeqPromiseP B`, `¬ CAPPInP B`, `¬ HasBlackBoxHSG B`, and `¬ HasBlackBoxPRG B`.
-/

namespace PNP.FT01

open scoped BigOperators

/-! ## Section 1: First-Differing-Query Determinism and Truncated Query Invariance -/

/-- Exact first-differing-query witness between two query lists `qs₁` and `qs₂` under oracles
`A₁` and `A₂`. -/
def HasFirstDiff (A₁ A₂ : Oracle) (qs₁ qs₂ : List Word) : Prop :=
  ∃ i : Nat, ∃ h₁ : i < qs₁.length, ∃ h₂ : i < qs₂.length,
    qs₁[i]'h₁ = qs₂[i]'h₂ ∧ A₁ (qs₁[i]'h₁) ≠ A₂ (qs₁[i]'h₁)

/-- `HasFirstDiff` is preserved under appending an identical prefix to both query traces. -/
private theorem hasFirstDiff_append_left {A₁ A₂ : Oracle} (pref qs₁ qs₂ : List Word)
    (h : HasFirstDiff A₁ A₂ qs₁ qs₂) :
    HasFirstDiff A₁ A₂ (pref ++ qs₁) (pref ++ qs₂) := by
  obtain ⟨i, h₁, h₂, heq, hne⟩ := h
  refine ⟨pref.length + i, by simp; omega, by simp; omega, ?_, ?_⟩
  · simp [List.getElem_append_right, heq]
  · simp [List.getElem_append_right, hne]

/-- `HasFirstDiff` is preserved under appending arbitrary suffixes to both query traces. -/
private theorem hasFirstDiff_append_right {A₁ A₂ : Oracle} (qs₁ qs₂ suf₁ suf₂ : List Word)
    (h : HasFirstDiff A₁ A₂ qs₁ qs₂) :
    HasFirstDiff A₁ A₂ (qs₁ ++ suf₁) (qs₂ ++ suf₂) := by
  obtain ⟨i, h₁, h₂, heq, hne⟩ := h
  refine ⟨i, by simp; omega, by simp; omega, ?_, ?_⟩
  · simp [List.getElem_append_left, h₁, h₂, heq]
  · simp [List.getElem_append_left, h₁, hne]

/-- First-differing-query lemma for circuit gate evaluation `evalGatesTrace`. -/
theorem evalGatesTrace_first_diff (A₁ A₂ : Oracle) (m : Nat) (x : BinVec m)
    (gs : List OracleGate) (vals : List Bool)
    (hne : evalGatesTrace A₁ m x gs vals ≠ evalGatesTrace A₂ m x gs vals) :
    HasFirstDiff A₁ A₂
      (evalGatesTrace A₁ m x gs vals).2 (evalGatesTrace A₂ m x gs vals).2 := by
  induction gs generalizing vals with
  | nil => exact absurd rfl hne
  | cons g gs ih =>
    simp only [evalGatesTrace] at hne ⊢
    by_cases hv : evalGate A₁ m x vals g = evalGate A₂ m x vals g
    · rw [hv] at hne ⊢
      have htail_ne : evalGatesTrace A₁ m x gs (vals ++ [evalGate A₂ m x vals g]) ≠
          evalGatesTrace A₂ m x gs (vals ++ [evalGate A₂ m x vals g]) := by
        intro heq
        apply hne
        rw [heq]
      exact hasFirstDiff_append_left (gateQuery vals g) _ _
        (ih (vals ++ [evalGate A₂ m x vals g]) htail_ne)
    · cases g with
      | const _ | input _ | not _ | and _ _ | or _ _ => exact absurd rfl hv
      | oracle ws =>
        simp only [gateQuery, List.singleton_append]
        exact ⟨0, by simp, by simp, rfl, hv⟩

/-- First-differing-query lemma for `OracleBoolCircuit.eval`. -/
theorem OracleBoolCircuit.first_diff (A₁ A₂ : Oracle) (C : OracleBoolCircuit)
    (x : BinVec C.numInputs)
    (hne : C.eval A₁ x ≠ C.eval A₂ x) :
    HasFirstDiff A₁ A₂ (C.queries A₁ x) (C.queries A₂ x) := by
  apply evalGatesTrace_first_diff A₁ A₂ C.numInputs x C.gates []
  intro heq
  apply hne
  unfold OracleBoolCircuit.eval
  rw [heq]

/-- First-differing-query helper for `runPrgAvgLoop`. -/
private theorem runPrgAvgLoop_first_diff (A₁ A₂ : Oracle) (gen : OracleWordProg)
    (ihg : ∀ y, gen.run A₁ y ≠ gen.run A₂ y →
      HasFirstDiff A₁ A₂ (gen.run A₁ y).queries (gen.run A₂ y).queries)
    (C : OracleBoolCircuit) (s k : Nat)
    (hne : runPrgAvgLoop A₁ (gen.run A₁) C s k ≠ runPrgAvgLoop A₂ (gen.run A₂) C s k) :
    HasFirstDiff A₁ A₂
      (runPrgAvgLoop A₁ (gen.run A₁) C s k).2.2 (runPrgAvgLoop A₂ (gen.run A₂) C s k).2.2 := by
  induction k with
  | zero => exact absurd rfl hne
  | succ k ih =>
    simp only [runPrgAvgLoop] at hne ⊢
    by_cases hprev : runPrgAvgLoop A₁ (gen.run A₁) C s k =
        runPrgAvgLoop A₂ (gen.run A₂) C s k
    · rw [hprev] at hne ⊢
      set arg := pairWord (List.replicate s true) (natToBin k)
      by_cases hgen : gen.run A₁ arg = gen.run A₂ arg
      · rw [hgen] at hne ⊢
        set v := wordToBinVec C.numInputs (gen.run A₂ arg).out
        have hcne : evalGatesTrace A₁ C.numInputs v C.gates [] ≠
            evalGatesTrace A₂ C.numInputs v C.gates [] := by
          intro heq
          apply hne
          have hev : C.eval A₁ v = C.eval A₂ v := by
            unfold OracleBoolCircuit.eval; rw [heq]
          have hqs : C.queries A₁ v = C.queries A₂ v := by
            unfold OracleBoolCircuit.queries; rw [heq]
          rw [hev, hqs]
        exact hasFirstDiff_append_left
          ((runPrgAvgLoop A₂ (gen.run A₂) C s k).2.2 ++ (gen.run A₂ arg).queries) _ _
          (evalGatesTrace_first_diff A₁ A₂ C.numInputs v C.gates [] hcne)
      · rw [List.append_assoc, List.append_assoc]
        exact hasFirstDiff_append_left (runPrgAvgLoop A₂ (gen.run A₂) C s k).2.2 _ _
          (hasFirstDiff_append_right _ _ _ _ (ihg arg hgen))
    · rw [List.append_assoc, List.append_assoc]
      exact hasFirstDiff_append_right _ _ _ _ (ih hprev)

/-- First-differing-query helper for `runHsgSearchLoop`. -/
private theorem runHsgSearchLoop_first_diff (A₁ A₂ : Oracle) (gen : OracleWordProg)
    (ihg : ∀ y, gen.run A₁ y ≠ gen.run A₂ y →
      HasFirstDiff A₁ A₂ (gen.run A₁ y).queries (gen.run A₂ y).queries)
    (C : OracleBoolCircuit) (s k : Nat)
    (hne : runHsgSearchLoop A₁ (gen.run A₁) C s k ≠ runHsgSearchLoop A₂ (gen.run A₂) C s k) :
    HasFirstDiff A₁ A₂
      (runHsgSearchLoop A₁ (gen.run A₁) C s k).2.2 (runHsgSearchLoop A₂ (gen.run A₂) C s k).2.2 := by
  induction k with
  | zero => exact absurd rfl hne
  | succ k ih =>
    simp only [runHsgSearchLoop] at hne ⊢
    by_cases hprev : runHsgSearchLoop A₁ (gen.run A₁) C s k =
        runHsgSearchLoop A₂ (gen.run A₂) C s k
    · rw [hprev] at hne ⊢
      set arg := pairWord (List.replicate s true) (natToBin k)
      by_cases hgen : gen.run A₁ arg = gen.run A₂ arg
      · rw [hgen] at hne ⊢
        set v := wordToBinVec C.numInputs (gen.run A₂ arg).out
        have hcne : evalGatesTrace A₁ C.numInputs v C.gates [] ≠
            evalGatesTrace A₂ C.numInputs v C.gates [] := by
          intro heq
          apply hne
          have hev : C.eval A₁ v = C.eval A₂ v := by
            unfold OracleBoolCircuit.eval; rw [heq]
          have hqs : C.queries A₁ v = C.queries A₂ v := by
            unfold OracleBoolCircuit.queries; rw [heq]
          rw [hev, hqs]
        exact hasFirstDiff_append_left
          ((runHsgSearchLoop A₂ (gen.run A₂) C s k).2.2 ++ (gen.run A₂ arg).queries) _ _
          (evalGatesTrace_first_diff A₁ A₂ C.numInputs v C.gates [] hcne)
      · rw [List.append_assoc, List.append_assoc]
        exact hasFirstDiff_append_left (runHsgSearchLoop A₂ (gen.run A₂) C s k).2.2 _ _
          (hasFirstDiff_append_right _ _ _ _ (ihg arg hgen))
    · rw [List.append_assoc, List.append_assoc]
      exact hasFirstDiff_append_right _ _ _ _ (ih hprev)

/-- First-differing-query helper for `runPrgRangeLoop`. -/
private theorem runPrgRangeLoop_first_diff (A₁ A₂ : Oracle) (gen : OracleWordProg)
    (ihg : ∀ y, gen.run A₁ y ≠ gen.run A₂ y →
      HasFirstDiff A₁ A₂ (gen.run A₁ y).queries (gen.run A₂ y).queries)
    (y : Word) (s k : Nat)
    (hne : runPrgRangeLoop (gen.run A₁) y s k ≠ runPrgRangeLoop (gen.run A₂) y s k) :
    HasFirstDiff A₁ A₂
      (runPrgRangeLoop (gen.run A₁) y s k).2.2 (runPrgRangeLoop (gen.run A₂) y s k).2.2 := by
  induction k with
  | zero => exact absurd rfl hne
  | succ k ih =>
    simp only [runPrgRangeLoop] at hne ⊢
    by_cases hprev : runPrgRangeLoop (gen.run A₁) y s k = runPrgRangeLoop (gen.run A₂) y s k
    · rw [hprev] at hne ⊢
      set arg := pairWord (List.replicate s true) (natToBin k)
      have hgen : gen.run A₁ arg ≠ gen.run A₂ arg := by
        intro heq; apply hne; rw [heq]
      exact hasFirstDiff_append_left (runPrgRangeLoop (gen.run A₂) y s k).2.2 _ _ (ihg arg hgen)
    · exact hasFirstDiff_append_right _ _ _ _ (ih hprev)

/-- First-differing-query helper for `runCappBand12Loop`. -/
private theorem runCappBand12Loop_first_diff (A₁ A₂ : Oracle) (C : OracleBoolCircuit) (k : Nat)
    (hne : runCappBand12Loop A₁ C k ≠ runCappBand12Loop A₂ C k) :
    HasFirstDiff A₁ A₂ (runCappBand12Loop A₁ C k).2.2 (runCappBand12Loop A₂ C k).2.2 := by
  induction k with
  | zero => exact absurd rfl hne
  | succ k ih =>
    simp only [runCappBand12Loop] at hne ⊢
    by_cases hprev : runCappBand12Loop A₁ C k = runCappBand12Loop A₂ C k
    · rw [hprev] at hne ⊢
      have hcur : A₁ (cappQuery C (k + 1)) ≠ A₂ (cappQuery C (k + 1)) := by
        intro heq; apply hne; rw [heq]
      exact hasFirstDiff_append_left (runCappBand12Loop A₂ C k).2.2 _ _
        ⟨0, by simp, by simp, rfl, hcur⟩
    · exact hasFirstDiff_append_right _ _ _ _ (ih hprev)

/-- Universal first-differing-query lemma for `OracleWordProg`: if `p.run A₁ x ≠ p.run A₂ x`,
there is an index `i` where both runs emit the exact same query `q` and receive opposite oracle
answers `A₁ q ≠ A₂ q`. -/
theorem OracleWordProg.first_diff (A₁ A₂ : Oracle) (p : OracleWordProg) :
    ∀ x : Word, p.run A₁ x ≠ p.run A₂ x →
      HasFirstDiff A₁ A₂ (p.run A₁ x).queries (p.run A₂ x).queries := by
  induction p with
  | const w => intro _ hne; exact absurd rfl hne
  | id => intro _ hne; exact absurd rfl hne
  | append p q ihp ihq =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    by_cases hp : p.run A₁ x = p.run A₂ x
    · rw [hp] at hne ⊢
      have hq : q.run A₁ x ≠ q.run A₂ x := fun h => hne (by rw [h])
      exact hasFirstDiff_append_left _ _ _ (ihq x hq)
    · exact hasFirstDiff_append_right _ _ _ _ (ihp x hp)
  | slice off len p ihp =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    exact ihp x (fun h => hne (by rw [h]))
  | bitNot p ihp =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    exact ihp x (fun h => hne (by rw [h]))
  | bitAnd p q ihp ihq =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    by_cases hp : p.run A₁ x = p.run A₂ x
    · rw [hp] at hne ⊢
      exact hasFirstDiff_append_left _ _ _ (ihq x (fun h => hne (by rw [h])))
    · exact hasFirstDiff_append_right _ _ _ _ (ihp x hp)
  | bitOr p q ihp ihq =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    by_cases hp : p.run A₁ x = p.run A₂ x
    · rw [hp] at hne ⊢
      exact hasFirstDiff_append_left _ _ _ (ihq x (fun h => hne (by rw [h])))
    · exact hasFirstDiff_append_right _ _ _ _ (ihp x hp)
  | ifHead c t e ihc iht ihe =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    by_cases hc : c.run A₁ x = c.run A₂ x
    · rw [hc] at hne ⊢
      cases hcond : (c.run A₂ x).out.headD false with
      | true =>
        simp only [hcond, ↓reduceIte] at hne ⊢
        exact hasFirstDiff_append_left _ _ _ (iht x (fun h => hne (by rw [h])))
      | false =>
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        exact hasFirstDiff_append_left _ _ _ (ihe x (fun h => hne (by rw [h])))
    · cases h1 : (c.run A₁ x).out.headD false <;> cases h2 : (c.run A₂ x).out.headD false <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact hasFirstDiff_append_right _ _ _ _ (ihc x hc)
  | comp f g ihf ihg =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    by_cases hg : g.run A₁ x = g.run A₂ x
    · rw [hg] at hne ⊢
      exact hasFirstDiff_append_left _ _ _ (ihf (g.run A₂ x).out (fun h => hne (by rw [h])))
    · exact hasFirstDiff_append_right _ _ _ _ (ihg x hg)
  | pair p q ihp ihq =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    by_cases hp : p.run A₁ x = p.run A₂ x
    · rw [hp] at hne ⊢
      exact hasFirstDiff_append_left _ _ _ (ihq x (fun h => hne (by rw [h])))
    · exact hasFirstDiff_append_right _ _ _ _ (ihp x hp)
  | unpairFst p ihp =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    exact ihp x (fun h => hne (by rw [h]))
  | unpairSnd p ihp =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    exact ihp x (fun h => hne (by rw [h]))
  | query p ihp =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    by_cases hp : p.run A₁ x = p.run A₂ x
    · rw [hp] at hne ⊢
      have hq : A₁ (p.run A₂ x).out ≠ A₂ (p.run A₂ x).out := fun h => hne (by rw [h])
      exact hasFirstDiff_append_left _ _ _ ⟨0, by simp, by simp, rfl, hq⟩
    · exact hasFirstDiff_append_right _ _ _ _ (ihp x hp)
  | evalCircuitAt cProg inProg ihc ihi =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    by_cases hc : cProg.run A₁ x = cProg.run A₂ x
    · rw [hc] at hne ⊢
      by_cases hi : inProg.run A₁ x = inProg.run A₂ x
      · rw [hi] at hne ⊢
        cases hdec : decodeCircuit (cProg.run A₂ x).out with
        | none => rw [hdec] at hne; exact absurd rfl hne
        | some C =>
          rw [hdec] at hne; dsimp only at hne ⊢
          set v := wordToBinVec C.numInputs (inProg.run A₂ x).out
          have hge : evalGatesTrace A₁ C.numInputs v C.gates [] ≠
              evalGatesTrace A₂ C.numInputs v C.gates [] := by
            intro heq; apply hne
            have h1 : C.eval A₁ v = C.eval A₂ v := by unfold OracleBoolCircuit.eval; rw [heq]
            have h2 : C.queries A₁ v = C.queries A₂ v := by unfold OracleBoolCircuit.queries; rw [heq]
            rw [h1, h2]
          exact hasFirstDiff_append_left _ _ _
            (evalGatesTrace_first_diff A₁ A₂ C.numInputs v C.gates [] hge)
      · cases decodeCircuit (cProg.run A₂ x).out <;>
        · dsimp only
          first
          | (rw [List.append_assoc, List.append_assoc]
             exact hasFirstDiff_append_left _ _ _ (hasFirstDiff_append_right _ _ _ _ (ihi x hi)))
          | exact hasFirstDiff_append_left _ _ _ (ihi x hi)
    · cases decodeCircuit (cProg.run A₁ x).out <;> cases decodeCircuit (cProg.run A₂ x).out <;>
      · dsimp only
        try rw [List.append_assoc]
        try rw [List.append_assoc]
        exact hasFirstDiff_append_right _ _ _ _ (ihc x hc)
  | cappBand12 =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    cases hdec : decodeCircuit x with
    | none => rw [hdec] at hne; exact absurd rfl hne
    | some C =>
      rw [hdec] at hne; dsimp only at hne ⊢
      exact runCappBand12Loop_first_diff A₁ A₂ C 12 (fun h => hne (by rw [h]))
  | prgAvgCirc gen seedPoly ihg =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    cases hdec : decodeCircuit x with
    | none => rw [hdec] at hne; exact absurd rfl hne
    | some C =>
      rw [hdec] at hne; dsimp only at hne ⊢
      exact runPrgAvgLoop_first_diff A₁ A₂ gen ihg C C.size (max 1 (seedPoly.eval C.size))
        (fun h => hne (by rw [h]))
  | hsgSearch gen circGen seedPoly ihg ihc =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    by_cases hc : circGen.run A₁ x = circGen.run A₂ x
    · rw [hc] at hne ⊢
      cases hdec : decodeCircuit (circGen.run A₂ x).out with
      | none => rw [hdec] at hne; exact absurd rfl hne
      | some C =>
        rw [hdec] at hne; dsimp only at hne ⊢
        exact hasFirstDiff_append_left _ _ _
          (runHsgSearchLoop_first_diff A₁ A₂ gen ihg C C.size (max 1 (seedPoly.eval C.size))
            (fun h => hne (by rw [h])))
    · cases decodeCircuit (circGen.run A₁ x).out <;> cases decodeCircuit (circGen.run A₂ x).out <;>
      · dsimp only
        first
        | exact hasFirstDiff_append_right _ _ _ _ (ihc x hc)
        | exact ihc x hc
        | (rw [← List.append_nil (circGen.run A₁ x).queries]
           exact hasFirstDiff_append_right _ _ _ _ (ihc x hc))
        | (rw [← List.append_nil (circGen.run A₂ x).queries]
           exact hasFirstDiff_append_right _ _ _ _ (ihc x hc))
  | prgRangeDiag gen seedPoly ihg =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    exact runPrgRangeLoop_first_diff A₁ A₂ gen ihg x
      (2 ^ (x.length / (seedPoly.deg + 2))) (seedPoly.eval (2 ^ (x.length / (seedPoly.deg + 2))))
      (fun h => hne (by rw [h]))
  | ratGtHalf p ihp =>
    intro x hne; simp only [OracleWordProg.run] at hne ⊢
    exact ihp x (fun h => hne (by rw [h]))
  | mkOracleIdCirc => intro _ hne; exact absurd rfl hne

/-- First `bound` queries of `p` on `(A, x)` filtered to bit-length `≤ bound`. -/
def truncQueries (A : Oracle) (p : OracleWordProg) (bound : Nat) (x : Word) : List Word :=
  ((p.queries A x).take bound).filter (fun q => decide (q.length ≤ bound))

/-- Number of truncated queries is bounded by `bound`. -/
theorem truncQueries_length_le (A : Oracle) (p : OracleWordProg) (bound : Nat) (x : Word) :
    (truncQueries A p bound x).length ≤ bound := by
  unfold truncQueries
  exact (List.length_filter_le _ _).trans (by simp)

/-- Every query in `truncQueries A p bound x` has length `≤ bound`. -/
theorem truncQueries_mem_length_le {A : Oracle} {p : OracleWordProg} {bound : Nat} {x q : Word}
    (hq : q ∈ truncQueries A p bound x) : q.length ≤ bound := by
  unfold truncQueries at hq
  simp only [List.mem_filter, decide_eq_true_eq] at hq
  exact hq.2

/-- Truncated-query agreement invariance: if `A₂` agrees with `A₁` on `truncQueries A₁ p bound x`
and `p.steps A₂ x ≤ bound`, then `p.run A₂ x = p.run A₁ x`. -/
theorem run_eq_of_agree_truncQueries (A₁ A₂ : Oracle) (p : OracleWordProg) (bound : Nat) (x : Word)
    (hsteps : p.steps A₂ x ≤ bound)
    (hagree : ∀ q ∈ truncQueries A₁ p bound x, A₂ q = A₁ q) :
    p.run A₂ x = p.run A₁ x := by
  by_contra hne
  obtain ⟨i, h₁, h₂, heq, hqne⟩ := p.first_diff A₁ A₂ x (Ne.symm hne)
  set q := (p.run A₁ x).queries[i]'h₁
  have hlen_i : i < bound := by
    have h2' := p.queries_length_le_steps A₂ x
    unfold OracleWordProg.queries at h2'
    unfold OracleWordProg.steps at h2' hsteps
    omega
  have hq_len : q.length ≤ bound := by
    have hmem2 : (p.run A₂ x).queries[i]'h₂ ∈ p.queries A₂ x := List.getElem_mem h₂
    have hl2 := p.query_len_le_steps A₂ x hmem2
    rw [← heq] at hl2
    omega
  have hq_mem : q ∈ truncQueries A₁ p bound x := by
    unfold truncQueries OracleWordProg.queries
    refine List.mem_filter.mpr ⟨?_, decide_eq_true hq_len⟩
    have hlt_take : i < ((p.run A₁ x).queries.take bound).length := by simp; omega
    have hget : ((p.run A₁ x).queries.take bound)[i]'hlt_take = q := by
      simp [q]
    rw [← hget]
    exact List.getElem_mem hlt_take
  exact hqne (hagree q hq_mem).symm

/-! ## Section 2: Keyed Band-2 Oracle Circuits and Finite Truth-Table Circuits -/

/-- Append lemma for `evalGatesTrace`. -/
private theorem evalGatesTrace_append (A : Oracle) (m : Nat) (x : BinVec m)
    (gs₁ gs₂ : List OracleGate) (vals : List Bool) :
    evalGatesTrace A m x (gs₁ ++ gs₂) vals =
      let p := evalGatesTrace A m x gs₁ vals
      let q := evalGatesTrace A m x gs₂ p.1
      (q.1, p.2 ++ q.2) := by
  induction gs₁ generalizing vals with
  | nil => simp [evalGatesTrace]
  | cons g gs₁ ih =>
    simp [evalGatesTrace, ih, List.append_assoc]

/-- Append lemma for `gatesSize`. -/
private theorem gatesSize_append (gs₁ gs₂ : List OracleGate) :
    gatesSize (gs₁ ++ gs₂) = gatesSize gs₁ + gatesSize gs₂ := by
  induction gs₁ with
  | nil => simp [gatesSize]
  | cons g gs ih => simp [gatesSize, ih]; omega

/-- Single-oracle-gate circuit on `n` inputs with hardwired key `k : BinVec K`, querying
`A (true :: List.ofFn k ++ List.ofFn x)`. -/
def band2KeyedCircuit (n K : Nat) (k : BinVec K) : OracleBoolCircuit where
  numInputs := n
  gates :=
    [.const true] ++
    (List.ofFn k).map OracleGate.const ++
    (List.range n).map OracleGate.input ++
    [.oracle (List.range (1 + K + n))]
  outWire := 1 + K + n

/-- Helper evaluating a list of constant gates `.const b`. -/
private theorem evalGatesTrace_consts (A : Oracle) (m : Nat) (x : BinVec m)
    (bs : List Bool) (pref : List Bool) :
    evalGatesTrace A m x (bs.map OracleGate.const) pref = (pref ++ bs, []) := by
  induction bs generalizing pref with
  | nil => simp [evalGatesTrace]
  | cons b bs ih =>
    simp only [List.map_cons, evalGatesTrace, gateQuery, evalGate, List.nil_append]
    rw [ih (pref ++ [b]), List.append_assoc]
    simp

/-- Helper evaluating `(List.range r).map OracleGate.input`. -/
private theorem evalGatesTrace_range_inputs (A : Oracle) (m : Nat) (x : BinVec m) :
    ∀ (r : Nat) (hr : r ≤ m) (pref : List Bool),
      evalGatesTrace A m x ((List.range r).map OracleGate.input) pref =
        (pref ++ List.ofFn (fun i : Fin r => x ⟨i.val, by omega⟩), []) := by
  intro r
  induction r with
  | zero => intro _ pref; simp [evalGatesTrace]
  | succ r ih =>
    intro hr pref
    rw [List.range_succ, List.map_append, List.map_singleton, evalGatesTrace_append,
      ih (by omega) pref]
    simp only [evalGatesTrace, gateQuery, evalGate, show r < m by omega, ↓reduceDIte,
      List.append_nil]
    apply Prod.ext
    · dsimp only
      rw [List.append_assoc]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi _
        by_cases hir : i < r
        · have hlen : i < (List.ofFn fun j : Fin r => x ⟨j.val, by omega⟩).length := by simp [hir]
          rw [List.getElem_append_left hlen]
          simp only [List.getElem_ofFn]
        · have hieq : i = r := by simp at hi; omega
          subst i
          have hlen : (List.ofFn fun j : Fin r => x ⟨j.val, by omega⟩).length ≤ r := by simp
          rw [List.getElem_append_right hlen]
          simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero, List.getElem_ofFn]
    · rfl

/-- Exact evaluation of `band2KeyedCircuit n K k`: returns `A (true :: List.ofFn k ++ List.ofFn x)`. -/
theorem band2KeyedCircuit_eval (A : Oracle) (n K : Nat) (k : BinVec K) (x : BinVec n) :
    (band2KeyedCircuit n K k).eval A x = A (true :: List.ofFn k ++ List.ofFn x) := by
  unfold OracleBoolCircuit.eval band2KeyedCircuit
  dsimp only
  rw [evalGatesTrace_append, evalGatesTrace_append, evalGatesTrace_append]
  have h0 : evalGatesTrace A n x [.const true] [] = ([true], []) := rfl
  rw [h0]
  dsimp only
  rw [evalGatesTrace_consts, evalGatesTrace_range_inputs A n x n le_rfl]
  simp only [evalGatesTrace, evalGate, List.cons_append, List.nil_append]
  set w : Word := true :: (List.ofFn k ++ List.ofFn x)
  have hwlen : w.length = 1 + K + n := by simp [w]; omega
  have hmap : (List.range (1 + K + n)).map (fun i => w.getD i false) = w := by
    apply List.ext_getElem
    · simp [hwlen]
    · intro i hi _
      have hi' : i < w.length := by simp at hi; omega
      simp [List.getD, hi']
  rw [hmap]
  change (w ++ [A w]).getD (1 + K + n) false = A w
  rw [List.getD, List.getElem?_append_right (le_of_eq hwlen)]
  simp [hwlen]

/-- Exact size of `band2KeyedCircuit n K k`: `3 * n + 2 * K + 4`. -/
theorem band2KeyedCircuit_size (n K : Nat) (k : BinVec K) :
    (band2KeyedCircuit n K k).size = 3 * n + 2 * K + 4 := by
  have hconst : ∀ bs : List Bool, gatesSize (bs.map OracleGate.const) = bs.length := by
    intro bs; induction bs with
    | nil => simp [gatesSize]
    | cons _ bs ih => simp [gatesSize, OracleGate.size, ih]; omega
  have hin : ∀ r : Nat, gatesSize ((List.range r).map OracleGate.input) = r := by
    intro r; induction r with
    | zero => simp [gatesSize]
    | succ r ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, gatesSize_append, ih]
      simp [gatesSize, OracleGate.size]
  simp only [OracleBoolCircuit.size, band2KeyedCircuit, gatesSize_append, hconst, hin,
    gatesSize, OracleGate.size, List.length_ofFn, List.length_range, Nat.add_zero]
  omega

/-- Shift all wire indices inside a gate by `wOff` and all input indices by `inOff`. -/
private def shiftGate (wOff inOff : Nat) : OracleGate → OracleGate
  | .const b => .const b
  | .input i => .input (i + inOff)
  | .not w => .not (w + wOff)
  | .and w₁ w₂ => .and (w₁ + wOff) (w₂ + wOff)
  | .or w₁ w₂ => .or (w₁ + wOff) (w₂ + wOff)
  | .oracle ws => .oracle (ws.map (· + wOff))

/-- Shifting wire indices by `pref.length` and input indices by `1` preserves evaluation on
`Fin.cons b x`. -/
private theorem evalGatesTrace_shift_succ (A : Oracle) (n : Nat) (b : Bool) (x : BinVec n)
    (gs : List OracleGate) (pref vals : List Bool) :
    (evalGatesTrace A (n + 1) (Fin.cons b x) (gs.map (shiftGate pref.length 1))
      (pref ++ vals)).1 =
    pref ++ (evalGatesTrace A n x gs vals).1 := by
  induction gs generalizing vals with
  | nil => simp [evalGatesTrace]
  | cons g gs ih =>
    simp only [List.map_cons, evalGatesTrace]
    have hgate : evalGate A (n + 1) (Fin.cons b x) (pref ++ vals)
        (shiftGate pref.length 1 g) = evalGate A n x vals g := by
      cases g with
      | const c => rfl
      | input i =>
        simp only [shiftGate, evalGate]
        by_cases hi : i < n
        · have hi1 : i + 1 < n + 1 := by omega
          simp only [hi, hi1, ↓reduceDIte]
          have hfin : (⟨i + 1, hi1⟩ : Fin (n + 1)) = (⟨i, hi⟩ : Fin n).succ := rfl
          rw [hfin, Fin.cons_succ]
        · have hi1 : ¬ (i + 1 < n + 1) := by omega
          simp [hi, hi1]
      | not w =>
        simp only [shiftGate, evalGate, List.getD]
        rw [List.getElem?_append_right (by omega)]
        simp
      | and w₁ w₂ =>
        simp only [shiftGate, evalGate, List.getD]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        simp
      | or w₁ w₂ =>
        simp only [shiftGate, evalGate, List.getD]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        simp
      | oracle ws =>
        simp only [shiftGate, evalGate, List.map_map]
        congr 1
        apply List.map_congr_left
        intro w _
        simp only [Function.comp_apply, List.getD]
        rw [List.getElem?_append_right (by omega)]
        simp
    rw [hgate, List.append_assoc]
    exact ih (vals ++ [evalGate A n x vals g])

/-- Exact length of the wire-value vector returned by `evalGatesTrace`. -/
private theorem evalGatesTrace_fst_length (A : Oracle) (m : Nat) (x : BinVec m)
    (gs : List OracleGate) (vals : List Bool) :
    (evalGatesTrace A m x gs vals).1.length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalGatesTrace]
  | cons g gs ih =>
    simp only [evalGatesTrace, ih, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Helper reading a wire value from `a ++ b ++ c`. -/
private theorem getD_append_mid (a b c : List Bool) {i : Nat} (hi : i < b.length) :
    (a ++ b ++ c).getD (a.length + i) false = b.getD i false := by
  rw [List.getD, List.getD, List.append_assoc, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi]

/-- Helper decomposing `x : BinVec (n + 1)` as `Fin.cons (x 0) (fun i => x i.succ)`. -/
private theorem fin_cons_head_tail {n : Nat} (x : BinVec (n + 1)) :
    Fin.cons (x 0) (fun i : Fin n => x i.succ) = x := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

/-- Every language `L` restricted to length `n` is computed by an explicit pure Boolean
`OracleBoolCircuit` (with zero oracle gates) constructed by Shannon expansion. -/
theorem exists_pure_circuit_for_lang_aux :
    ∀ (n : Nat) (L : Language),
      ∃ (gs : List OracleGate) (outW : Nat), outW < gs.length ∧
        ∀ (A : Oracle) (x : BinVec n),
          (evalGatesTrace A n x gs []).1.getD outW false = L (List.ofFn x)
  | 0, L => by
    refine ⟨[.const (L [])], 0, by simp, fun A x => ?_⟩
    simp [evalGatesTrace, evalGate, List.ofFn_zero]
  | n + 1, L => by
    obtain ⟨gs₀, out₀, ho₀, h₀⟩ := exists_pure_circuit_for_lang_aux n (fun w => L (false :: w))
    obtain ⟨gs₁, out₁, ho₁, h₁⟩ := exists_pure_circuit_for_lang_aux n (fun w => L (true :: w))
    let off₁ := 2 + gs₀.length
    let wAnd₀ := off₁ + gs₁.length
    let wAnd₁ := wAnd₀ + 1
    let wOr := wAnd₀ + 2
    let gs : List OracleGate :=
      [.input 0, .not 0] ++
      gs₀.map (shiftGate 2 1) ++
      gs₁.map (shiftGate off₁ 1) ++
      [.and 1 (2 + out₀), .and 0 (off₁ + out₁), .or wAnd₀ wAnd₁]
    refine ⟨gs, wOr, by simp [gs, wOr, wAnd₀, off₁]; omega, fun A x => ?_⟩
    let b := x 0
    let tl : BinVec n := fun i => x i.succ
    have hx_eq : x = Fin.cons b tl := (fin_cons_head_tail x).symm
    have hofFn : List.ofFn x = b :: List.ofFn tl := by
      rw [hx_eq]
      simp [List.ofFn_succ]
    rw [hofFn, hx_eq]
    simp only [gs]
    rw [evalGatesTrace_append, evalGatesTrace_append, evalGatesTrace_append]
    have hinit : (evalGatesTrace A (n + 1) (Fin.cons b tl) [.input 0, .not 0] []).1 = [b, !b] := by
      simp [evalGatesTrace, evalGate, List.getD]
    dsimp only
    rw [hinit]
    have hsh₀ := evalGatesTrace_shift_succ A n b tl gs₀ [b, !b] []
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.append_nil] at hsh₀
    rw [hsh₀]
    set v₀ := (evalGatesTrace A n tl gs₀ []).1
    have hv₀_len : v₀.length = gs₀.length := by
      simpa using evalGatesTrace_fst_length A n tl gs₀ []
    have hpref₁_len : ([b, !b] ++ v₀).length = off₁ := by
      simp [off₁, hv₀_len]; omega
    have hsh₁ := evalGatesTrace_shift_succ A n b tl gs₁ ([b, !b] ++ v₀) []
    rw [hpref₁_len, List.append_nil] at hsh₁
    rw [hsh₁]
    set v₁ := (evalGatesTrace A n tl gs₁ []).1
    have hv₁_len : v₁.length = gs₁.length := by
      simpa using evalGatesTrace_fst_length A n tl gs₁ []
    set pref := [b, !b] ++ v₀ ++ v₁
    have hpref_len : pref.length = wAnd₀ := by
      simp [pref, wAnd₀, off₁, hv₀_len, hv₁_len]; omega
    have hget0 : pref.getD 0 false = b := by simp [pref, List.getD]
    have hget1 : pref.getD 1 false = !b := by simp [pref, List.getD]
    have hget_out0 : pref.getD (2 + out₀) false = L (false :: List.ofFn tl) := by
      have hm := getD_append_mid [b, !b] v₀ v₁ (i := out₀) (by omega)
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hm
      rw [show pref = [b, !b] ++ v₀ ++ v₁ from rfl, hm]
      exact h₀ A tl
    have hget_out1 : pref.getD (off₁ + out₁) false = L (true :: List.ofFn tl) := by
      have hm := getD_append_mid ([b, !b] ++ v₀) v₁ [] (i := out₁) (by omega)
      simp only [List.append_nil, hpref₁_len] at hm
      rw [show pref = [b, !b] ++ v₀ ++ v₁ from rfl, hm]
      exact h₁ A tl
    simp only [evalGatesTrace, evalGate]
    rw [hget1, hget_out0]
    have hstep1_0 : (pref ++ [!b && L (false :: List.ofFn tl)]).getD 0 false = b := by
      rw [List.getD, List.getElem?_append_left (by omega)]
      exact hget0
    have hstep1_o1 :
        (pref ++ [!b && L (false :: List.ofFn tl)]).getD (off₁ + out₁) false =
          L (true :: List.ofFn tl) := by
      rw [List.getD, List.getElem?_append_left (by simp [hpref_len, wAnd₀, off₁]; omega)]
      exact hget_out1
    rw [hstep1_0, hstep1_o1]
    have hstep2_a0 :
        (pref ++ [!b && L (false :: List.ofFn tl)] ++ [b && L (true :: List.ofFn tl)]).getD
          wAnd₀ false = (!b && L (false :: List.ofFn tl)) := by
      have hm := getD_append_mid pref [!b && L (false :: List.ofFn tl)]
        [b && L (true :: List.ofFn tl)] (i := 0) (by simp)
      simp only [hpref_len, Nat.add_zero, List.getD_cons_zero] at hm
      exact hm
    have hstep2_a1 :
        (pref ++ [!b && L (false :: List.ofFn tl)] ++ [b && L (true :: List.ofFn tl)]).getD
          wAnd₁ false = (b && L (true :: List.ofFn tl)) := by
      have hlen2 : (pref ++ [!b && L (false :: List.ofFn tl)]).length = wAnd₁ := by
        simp [hpref_len, wAnd₁]
      have hm := getD_append_mid (pref ++ [!b && L (false :: List.ofFn tl)])
        [b && L (true :: List.ofFn tl)] [] (i := 0) (by simp)
      simpa [hlen2] using hm
    rw [hstep2_a0, hstep2_a1]
    have hlen3 :
        (pref ++ [!b && L (false :: List.ofFn tl)] ++ [b && L (true :: List.ofFn tl)]).length =
          wOr := by
      simp [hpref_len, wOr]
    have hfinal := getD_append_mid
      (pref ++ [!b && L (false :: List.ofFn tl)] ++ [b && L (true :: List.ofFn tl)])
      [(!b && L (false :: List.ofFn tl)) || (b && L (true :: List.ofFn tl))] []
      (i := 0) (by simp)
    simp only [hlen3, Nat.add_zero, List.append_nil, List.getD_cons_zero] at hfinal
    rw [hfinal]
    cases b <;> simp

/-- Every language `L` has an `OracleBoolCircuit` on `n` inputs computing `L` on `BinVec n`. -/
theorem exists_pure_circuit_for_lang (n : Nat) (L : Language) :
    ∃ C : OracleBoolCircuit, C.numInputs = n ∧
      ∀ (A : Oracle) (x : BinVec C.numInputs), C.eval A x = L (List.ofFn x) := by
  obtain ⟨gs, outW, _, h⟩ := exists_pure_circuit_for_lang_aux n L
  exact ⟨⟨n, gs, outW⟩, rfl, h⟩

/-! ## Section 3: Slack-Gated `CAPP` Stage Step and Key-Sensitivity Counting -/

/-- Base oracle `A_0`: answers Band-1 (`false :: ...`) `CAPP` queries by exact `1/12` threshold
via strong recursion on `w.length`, and answers `false` on all Band-2 (`true :: ...`) words. -/
def baseOracle : Oracle :=
  WellFounded.fix (InvImage.wf List.length Nat.lt_wfRel.wf) fun w rec =>
    match decodeCAPPQuery w with
    | some (C, j) =>
      let A_lt : Oracle := fun u => if hu : u.length < w.length then rec u hu else false
      decide (j * 2 ^ C.numInputs ≤ 12 * acceptCount A_lt C)
    | none => false

/-- Exact Band-1 evaluation equation for `baseOracle`. -/
theorem baseOracle_cappQuery (C : OracleBoolCircuit) (j : Nat) :
    baseOracle (cappQuery C j) = decide (j * 2 ^ C.numInputs ≤ 12 * acceptCount baseOracle C) := by
  conv_lhs => unfold baseOracle; rw [WellFounded.fix_eq]
  simp only [decodeCAPPQuery_cappQuery]
  have hlt_max : C.maxQueryLen < (cappQuery C j).length :=
    lt_trans C.maxQueryLen_lt_size
      (lt_of_le_of_lt (Nat.le_self_pow (by decide) C.size) (size_sq_lt_cappQuery_length C j))
  refine congrArg (fun c => decide (j * 2 ^ C.numInputs ≤ 12 * c)) ?_
  apply acceptCount_congr_le
  intro q hq
  have hqlt : q.length < (cappQuery C j).length := lt_of_le_of_lt hq hlt_max
  simp only [hqlt, ↓reduceDIte]
  rfl

/-- Single-stage slack-gated oracle update `stepOracle A_prev L_t K_t n_t k f M_t`:
- Preserves `A_prev` identically on all words of length `< L_t`.
- At length `L_t`, on Band-2 words `true :: rest` matching key `k : BinVec K_t`, writes
  `f (wordToBinVec n_t (rest.drop K_t))`; preserves `A_prev` on all other Band-2 words.
- On Band-1 words `w` of length `≥ L_t` with `decodeCAPPQuery w = some (C, j)`, retains `A_prev w`
  whenever `M_t * |acceptCount A_new C - acceptCount A_prev C| < 2 ^ C.numInputs`, and otherwise
  re-syncs to `decide (j * 2 ^ C.numInputs ≤ 12 * acceptCount A_new C)`. -/
def stepOracle (A_prev : Oracle) (L_t K_t n_t : Nat) (k : BinVec K_t)
    (f : BinVec n_t → Bool) (M_t : Nat) : Oracle :=
  WellFounded.fix (InvImage.wf List.length Nat.lt_wfRel.wf) fun w rec =>
    if w.length < L_t then
      A_prev w
    else
      match w with
      | true :: rest =>
        if (true :: rest).length = L_t ∧ wordToBinVec K_t rest = k then
          f (wordToBinVec n_t (rest.drop K_t))
        else
          A_prev (true :: rest)
      | false :: rest =>
        match decodeCAPPQuery (false :: rest) with
        | some (C, j) =>
          let A_lt : Oracle := fun u => if hu : u.length < (false :: rest).length then rec u hu else false
          let cNew := acceptCount A_lt C
          let cOld := acceptCount A_prev C
          if M_t * Int.natAbs ((cNew : Int) - (cOld : Int)) < 2 ^ C.numInputs then
            A_prev (false :: rest)
          else
            decide (j * 2 ^ C.numInputs ≤ 12 * cNew)
        | none => A_prev (false :: rest)
      | [] => A_prev []

/-- `stepOracle` preserves `A_prev` on all words of length strictly below `L_t`. -/
theorem stepOracle_eq_of_lt (A_prev : Oracle) (L_t K_t n_t : Nat) (k : BinVec K_t)
    (f : BinVec n_t → Bool) (M_t : Nat) {w : Word} (hw : w.length < L_t) :
    stepOracle A_prev L_t K_t n_t k f M_t w = A_prev w := by
  unfold stepOracle
  rw [WellFounded.fix_eq]
  simp only [hw, ↓reduceIte]

/-- Unfolding equation for `stepOracle` on any Band-2 word `true :: rest` of length `≥ L_t`. -/
theorem stepOracle_band2 (A_prev : Oracle) (L_t K_t n_t : Nat) (k : BinVec K_t)
    (f : BinVec n_t → Bool) (M_t : Nat) (rest : Word) (hge : L_t ≤ (true :: rest).length) :
    stepOracle A_prev L_t K_t n_t k f M_t (true :: rest) =
      if (true :: rest).length = L_t ∧ wordToBinVec K_t rest = k then
        f (wordToBinVec n_t (rest.drop K_t))
      else
        A_prev (true :: rest) := by
  unfold stepOracle
  rw [WellFounded.fix_eq]
  have hnot : ¬ ((true :: rest).length < L_t) := by omega
  simp only [hnot, ↓reduceIte]

/-- Exact Band-2 readback on the chosen key `k` when `L_t = 1 + K_t + n_t`. -/
theorem stepOracle_band2_hit (A_prev : Oracle) (K_t n_t : Nat) (k : BinVec K_t)
    (f : BinVec n_t → Bool) (M_t : Nat) (x : BinVec n_t) :
    stepOracle A_prev (1 + K_t + n_t) K_t n_t k f M_t (true :: List.ofFn k ++ List.ofFn x) =
      f x := by
  have hlen : (true :: (List.ofFn k ++ List.ofFn x)).length = 1 + K_t + n_t := by
    simp; omega
  change stepOracle A_prev (1 + K_t + n_t) K_t n_t k f M_t
    (true :: (List.ofFn k ++ List.ofFn x)) = f x
  rw [stepOracle_band2 A_prev (1 + K_t + n_t) K_t n_t k f M_t _ (le_of_eq hlen.symm)]
  have hkey : wordToBinVec K_t (List.ofFn k ++ List.ofFn x) = k := by
    funext i
    simp only [wordToBinVec, List.getD]
    rw [List.getElem?_append_left (by simp)]
    simp [i.isLt]
  have hdrop : (List.ofFn k ++ List.ofFn x).drop K_t = List.ofFn x := by
    rw [List.drop_append_of_le_length (by simp)]
    simp
  simp only [hlen, hkey, and_self, ↓reduceIte, hdrop, wordToBinVec_ofFn]

/-- Unfolding equation for `stepOracle` on any Band-1 word `w` with `decodeCAPPQuery w = some (C, j)`
and `L_t ≤ w.length`. -/
theorem stepOracle_band1_capp (A_prev : Oracle) (L_t K_t n_t : Nat) (k : BinVec K_t)
    (f : BinVec n_t → Bool) (M_t : Nat) {w : Word} {C : OracleBoolCircuit} {j : Nat}
    (hdec : decodeCAPPQuery w = some (C, j)) (hge : L_t ≤ w.length) :
    let A_new := stepOracle A_prev L_t K_t n_t k f M_t
    A_new w =
      if M_t * Int.natAbs ((acceptCount A_new C : Int) - (acceptCount A_prev C : Int)) <
          2 ^ C.numInputs then
        A_prev w
      else
        decide (j * 2 ^ C.numInputs ≤ 12 * acceptCount A_new C) := by
  dsimp only
  have hhead : ∃ rest, w = false :: rest := by
    cases w with
    | nil => simp [decodeCAPPQuery] at hdec
    | cons b rest =>
      cases b with
      | true => simp [decodeCAPPQuery] at hdec
      | false => exact ⟨rest, rfl⟩
  obtain ⟨rest, rfl⟩ := hhead
  have hsq := decodeCAPPQuery_size_sq_lt hdec
  have hlt_max : C.maxQueryLen < (false :: rest).length :=
    lt_trans C.maxQueryLen_lt_size (lt_of_le_of_lt (Nat.le_self_pow (by decide) C.size) hsq)
  have hnot : ¬ ((false :: rest).length < L_t) := by omega
  conv_lhs => unfold stepOracle; rw [WellFounded.fix_eq]
  simp only [hnot, ↓reduceIte, hdec]
  refine congrArg
    (fun c : Nat =>
      if M_t * Int.natAbs ((c : Int) - (acceptCount A_prev C : Int)) < 2 ^ C.numInputs then
        A_prev (false :: rest)
      else
        decide (j * 2 ^ C.numInputs ≤ 12 * c)) ?_
  apply acceptCount_congr_le
  intro q hq
  have hqlt : q.length < (false :: rest).length := lt_of_le_of_lt hq hlt_max
  simp only [hqlt, ↓reduceDIte]
  rfl

/-- Unfolding equation for `stepOracle` on a non-`CAPP` `false :: rest` word: preserves `A_prev`. -/
theorem stepOracle_band1_none (A_prev : Oracle) (L_t K_t n_t : Nat) (k : BinVec K_t)
    (f : BinVec n_t → Bool) (M_t : Nat) (rest : Word)
    (hdec : decodeCAPPQuery (false :: rest) = none) :
    stepOracle A_prev L_t K_t n_t k f M_t (false :: rest) = A_prev (false :: rest) := by
  unfold stepOracle
  rw [WellFounded.fix_eq]
  split_ifs
  · rfl
  · simp [hdec]

/-- Elementary cardinality difference bound: `|(filter p).card - (filter q).card| ≤ (filter (p ≠ q)).card`. -/
private theorem natAbs_card_filter_sub_le {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α → Bool) :
    Int.natAbs (((Finset.univ.filter fun x => p x = true).card : Int) -
      ((Finset.univ.filter fun x => q x = true).card : Int)) ≤
    (Finset.univ.filter fun x => p x ≠ q x).card := by
  let S₁ := Finset.univ.filter (fun x : α => p x = true)
  let S₂ := Finset.univ.filter (fun x : α => q x = true)
  let D := Finset.univ.filter (fun x : α => p x ≠ q x)
  have h1 : S₁.card ≤ S₂.card + D.card := by
    have hsub : S₁ ⊆ S₂ ∪ D := by
      intro x hx
      simp only [S₁, S₂, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      cases hq : q x
      · exact Or.inr (by rw [hx]; decide)
      · exact Or.inl rfl
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le S₂ D)
  have h2 : S₂.card ≤ S₁.card + D.card := by
    have hsub : S₂ ⊆ S₁ ∪ D := by
      intro x hx
      simp only [S₁, S₂, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      cases hp : p x
      · exact Or.inr (by rw [hx]; decide)
      · exact Or.inl rfl
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ D)
  change Int.natAbs ((S₁.card : Int) - (S₂.card : Int)) ≤ D.card
  omega

/-- Key-sensitivity counting theorem for `stepOracle`: for every query word `q : Word`, the number
of keys `k : BinVec K_t` causing `stepOracle` to disagree with `A_prev` on `q` is at most
`M_t ^ (Nat.log 2 q.length) * q.length ^ 2` (and `0` when `q.length < L_t`). -/
theorem stepOracle_bad_keys_le (A_prev : Oracle) {L_t K_t n_t M_t : Nat}
    (hL : 1 ≤ L_t) (hM : 1 ≤ M_t) (f : BinVec n_t → Bool) :
    ∀ (L : Nat) (q : Word), q.length = L →
      ((Finset.univ : Finset (BinVec K_t)).filter fun k =>
        stepOracle A_prev L_t K_t n_t k f M_t q ≠ A_prev q).card ≤
      M_t ^ (Nat.log 2 L) * L ^ 2 := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro q hqlen
    by_cases hlt : L < L_t
    · have hempty : ((Finset.univ : Finset (BinVec K_t)).filter fun k =>
          stepOracle A_prev L_t K_t n_t k f M_t q ≠ A_prev q) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          Classical.not_not]
        exact stepOracle_eq_of_lt A_prev L_t K_t n_t k f M_t (by omega)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · have hLge : L_t ≤ L := by omega
      have hL1 : 1 ≤ L := by omega
      cases q with
      | nil => simp at hqlen; omega
      | cons b rest =>
        cases b with
        | true =>
          by_cases heqL : L = L_t
          · let k0 : BinVec K_t := wordToBinVec K_t rest
            have hsub : ((Finset.univ : Finset (BinVec K_t)).filter fun k =>
                stepOracle A_prev L_t K_t n_t k f M_t (true :: rest) ≠ A_prev (true :: rest)) ⊆
                {k0} := by
              intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hk ⊢
              rw [stepOracle_band2 A_prev L_t K_t n_t k f M_t rest (by omega)] at hk
              by_contra hne
              have hcond : ¬ ((true :: rest).length = L_t ∧ wordToBinVec K_t rest = k) := by
                rintro ⟨_, heq⟩
                exact hne heq.symm
              simp only [hcond, ↓reduceIte] at hk
              exact hk rfl
            have hle1 : ((Finset.univ : Finset (BinVec K_t)).filter fun k =>
                stepOracle A_prev L_t K_t n_t k f M_t (true :: rest) ≠ A_prev (true :: rest)).card ≤
                1 := by
              exact (Finset.card_le_card hsub).trans (by simp)
            have hrhs : 1 ≤ M_t ^ (Nat.log 2 L) * L ^ 2 := by
              have h1 : 1 ≤ M_t ^ (Nat.log 2 L) := Nat.one_le_pow _ _ (by omega)
              have h2 : 1 ≤ L ^ 2 := by nlinarith
              nlinarith
            omega
          · have hempty : ((Finset.univ : Finset (BinVec K_t)).filter fun k =>
                stepOracle A_prev L_t K_t n_t k f M_t (true :: rest) ≠ A_prev (true :: rest)) = ∅ := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, Classical.not_not]
              rw [stepOracle_band2 A_prev L_t K_t n_t k f M_t rest (by omega)]
              have hcond : ¬ ((true :: rest).length = L_t ∧ wordToBinVec K_t rest = k) := by
                rintro ⟨h1, _⟩; omega
              simp only [hcond, ↓reduceIte]
            rw [hempty, Finset.card_empty]
            exact Nat.zero_le _
        | false =>
          cases hdec : decodeCAPPQuery (false :: rest) with
          | none =>
            have hempty : ((Finset.univ : Finset (BinVec K_t)).filter fun k =>
                stepOracle A_prev L_t K_t n_t k f M_t (false :: rest) ≠ A_prev (false :: rest)) = ∅ := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, Classical.not_not]
              exact stepOracle_band1_none A_prev L_t K_t n_t k f M_t rest hdec
            rw [hempty, Finset.card_empty]
            exact Nat.zero_le _
          | some cj =>
            rcases cj with ⟨C, j⟩
            have hsq : C.size ^ 2 < L := by
              have h := decodeCAPPQuery_size_sq_lt hdec
              omega
            by_cases hsz1 : C.size ≤ 1
            · -- `C.maxQueryLen = 0 < L_t`, so `C` never queries at length `≥ L_t`.
              have hmax0 : C.maxQueryLen = 0 := by
                have := C.maxQueryLen_lt_size; omega
              have hempty : ((Finset.univ : Finset (BinVec K_t)).filter fun k =>
                  stepOracle A_prev L_t K_t n_t k f M_t (false :: rest) ≠
                    A_prev (false :: rest)) = ∅ := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false, Classical.not_not]
                rw [stepOracle_band1_capp A_prev L_t K_t n_t k f M_t hdec (by omega)]
                have heq_cnt : acceptCount (stepOracle A_prev L_t K_t n_t k f M_t) C =
                    acceptCount A_prev C := by
                  apply acceptCount_congr_le
                  intro u hu
                  exact stepOracle_eq_of_lt A_prev L_t K_t n_t k f M_t (by omega)
                rw [heq_cnt]
                have hpos : 0 < 2 ^ C.numInputs := Nat.pos_of_ne_zero (by positivity)
                simp [hpos]
              rw [hempty, Finset.card_empty]
              exact Nat.zero_le _
            · -- Main Markov double-counting step (`2 ≤ C.size` and `C.size ^ 2 < L`).
              have hsz2 : 2 ≤ C.size := by omega
              set Bad : Finset (BinVec K_t) :=
                (Finset.univ : Finset (BinVec K_t)).filter fun k =>
                  stepOracle A_prev L_t K_t n_t k f M_t (false :: rest) ≠ A_prev (false :: rest)
              -- For every `k ∈ Bad`, `2 ^ C.numInputs ≤ M_t * #{z | C.eval A_k z ≠ C.eval A_prev z}`.
              have hbad_each : ∀ k ∈ Bad,
                  2 ^ C.numInputs ≤ M_t *
                    ((Finset.univ : Finset (BinVec C.numInputs)).filter fun z =>
                      C.eval (stepOracle A_prev L_t K_t n_t k f M_t) z ≠ C.eval A_prev z).card := by
                intro k hk
                simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hk
                rw [stepOracle_band1_capp A_prev L_t K_t n_t k f M_t hdec (by omega)] at hk
                have hge_diff : 2 ^ C.numInputs ≤
                    M_t * Int.natAbs ((acceptCount (stepOracle A_prev L_t K_t n_t k f M_t) C : Int) -
                      (acceptCount A_prev C : Int)) := by
                  by_contra hlt_d
                  have hlt_d' : M_t * Int.natAbs
                      ((acceptCount (stepOracle A_prev L_t K_t n_t k f M_t) C : Int) -
                        (acceptCount A_prev C : Int)) < 2 ^ C.numInputs := by omega
                  simp only [hlt_d', ↓reduceIte] at hk
                  exact hk rfl
                have hdiff_le : Int.natAbs
                    ((acceptCount (stepOracle A_prev L_t K_t n_t k f M_t) C : Int) -
                      (acceptCount A_prev C : Int)) ≤
                    ((Finset.univ : Finset (BinVec C.numInputs)).filter fun z =>
                      C.eval (stepOracle A_prev L_t K_t n_t k f M_t) z ≠ C.eval A_prev z).card :=
                  natAbs_card_filter_sub_le
                    (C.eval (stepOracle A_prev L_t K_t n_t k f M_t)) (C.eval A_prev)
                exact le_trans hge_diff (Nat.mul_le_mul_left M_t hdiff_le)
              -- Sum over `k ∈ Bad ⊆ univ`, swap sums over `k` and `z`.
              have hsum1 : Bad.card * 2 ^ C.numInputs ≤
                  M_t * ∑ k : BinVec K_t,
                    ((Finset.univ : Finset (BinVec C.numInputs)).filter fun z =>
                      C.eval (stepOracle A_prev L_t K_t n_t k f M_t) z ≠ C.eval A_prev z).card := by
                calc Bad.card * 2 ^ C.numInputs
                    = ∑ _k ∈ Bad, 2 ^ C.numInputs := by simp
                  _ ≤ ∑ k ∈ Bad, M_t *
                      ((Finset.univ : Finset (BinVec C.numInputs)).filter fun z =>
                        C.eval (stepOracle A_prev L_t K_t n_t k f M_t) z ≠ C.eval A_prev z).card :=
                      Finset.sum_le_sum hbad_each
                  _ ≤ ∑ k : BinVec K_t, M_t *
                      ((Finset.univ : Finset (BinVec C.numInputs)).filter fun z =>
                        C.eval (stepOracle A_prev L_t K_t n_t k f M_t) z ≠ C.eval A_prev z).card :=
                      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
                  _ = M_t * ∑ k : BinVec K_t,
                      ((Finset.univ : Finset (BinVec C.numInputs)).filter fun z =>
                        C.eval (stepOracle A_prev L_t K_t n_t k f M_t) z ≠ C.eval A_prev z).card :=
                      (Finset.mul_sum ..).symm
              have hswap :
                  (∑ k : BinVec K_t,
                    ((Finset.univ : Finset (BinVec C.numInputs)).filter fun z =>
                      C.eval (stepOracle A_prev L_t K_t n_t k f M_t) z ≠ C.eval A_prev z).card) =
                  (∑ z : BinVec C.numInputs,
                    ((Finset.univ : Finset (BinVec K_t)).filter fun k =>
                      C.eval (stepOracle A_prev L_t K_t n_t k f M_t) z ≠ C.eval A_prev z).card) := by
                simp_rw [Finset.card_filter]
                exact Finset.sum_comm
              -- Bound inner sum for each fixed `z : BinVec C.numInputs` via `eval_congr_queries` + IH.
              have hper_z : ∀ z : BinVec C.numInputs,
                  ((Finset.univ : Finset (BinVec K_t)).filter fun k =>
                    C.eval (stepOracle A_prev L_t K_t n_t k f M_t) z ≠ C.eval A_prev z).card ≤
                  M_t ^ (Nat.log 2 C.size) * C.size ^ 3 := by
                intro z
                have hsub_z :
                    ((Finset.univ : Finset (BinVec K_t)).filter fun k =>
                      C.eval (stepOracle A_prev L_t K_t n_t k f M_t) z ≠ C.eval A_prev z) ⊆
                    (C.queries A_prev z).toFinset.biUnion fun u =>
                      (Finset.univ : Finset (BinVec K_t)).filter fun k =>
                        stepOracle A_prev L_t K_t n_t k f M_t u ≠ A_prev u := by
                  intro k hk
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
                    List.mem_toFinset] at hk ⊢
                  by_contra hall
                  push Not at hall
                  exact hk (C.eval_congr_queries A_prev (stepOracle A_prev L_t K_t n_t k f M_t)
                    z hall).1
                have hbi := (Finset.card_le_card hsub_z).trans Finset.card_biUnion_le
                have hterm : ∀ u ∈ (C.queries A_prev z).toFinset,
                    ((Finset.univ : Finset (BinVec K_t)).filter fun k =>
                      stepOracle A_prev L_t K_t n_t k f M_t u ≠ A_prev u).card ≤
                    M_t ^ (Nat.log 2 C.size) * C.size ^ 2 := by
                  intro u hu
                  have humem : u ∈ C.queries A_prev z := List.mem_toFinset.mp hu
                  have hulen_lt_sz : u.length < C.size :=
                    lt_of_le_of_lt (C.query_len_le_maxQueryLen A_prev z humem) C.maxQueryLen_lt_size
                  have hulen_lt_L : u.length < L :=
                    lt_of_lt_of_le hulen_lt_sz (le_trans (Nat.le_self_pow (by decide) C.size) (Nat.le_of_lt hsq))
                  have hih := ih u.length hulen_lt_L u rfl
                  have hlog : Nat.log 2 u.length ≤ Nat.log 2 C.size :=
                    Nat.log_mono_right (Nat.le_of_lt hulen_lt_sz)
                  have hmpow : M_t ^ (Nat.log 2 u.length) ≤ M_t ^ (Nat.log 2 C.size) :=
                    Nat.pow_le_pow_right hM hlog
                  have husq : u.length ^ 2 ≤ C.size ^ 2 :=
                    Nat.pow_le_pow_left (Nat.le_of_lt hulen_lt_sz) 2
                  exact le_trans hih (Nat.mul_le_mul hmpow husq)
                have hcard_qs : (C.queries A_prev z).toFinset.card ≤ C.size := by
                  have h1 := List.toFinset_card_le (C.queries A_prev z)
                  have h2 := C.queries_length_le A_prev z
                  have h3 := C.gates_length_lt_size
                  omega
                calc ((Finset.univ : Finset (BinVec K_t)).filter fun k =>
                      C.eval (stepOracle A_prev L_t K_t n_t k f M_t) z ≠ C.eval A_prev z).card
                    ≤ ∑ u ∈ (C.queries A_prev z).toFinset,
                        ((Finset.univ : Finset (BinVec K_t)).filter fun k =>
                          stepOracle A_prev L_t K_t n_t k f M_t u ≠ A_prev u).card := hbi
                  _ ≤ ∑ _u ∈ (C.queries A_prev z).toFinset,
                        (M_t ^ (Nat.log 2 C.size) * C.size ^ 2) := Finset.sum_le_sum hterm
                  _ = (C.queries A_prev z).toFinset.card *
                        (M_t ^ (Nat.log 2 C.size) * C.size ^ 2) := by simp
                  _ ≤ C.size * (M_t ^ (Nat.log 2 C.size) * C.size ^ 2) :=
                      Nat.mul_le_mul_right _ hcard_qs
                  _ = M_t ^ (Nat.log 2 C.size) * C.size ^ 3 := by ring
              have hsum2 : Bad.card * 2 ^ C.numInputs ≤
                  2 ^ C.numInputs * (M_t ^ (Nat.log 2 C.size + 1) * C.size ^ 3) := by
                rw [hswap] at hsum1
                have htot : (∑ z : BinVec C.numInputs,
                    ((Finset.univ : Finset (BinVec K_t)).filter fun k =>
                      C.eval (stepOracle A_prev L_t K_t n_t k f M_t) z ≠ C.eval A_prev z).card) ≤
                    2 ^ C.numInputs * (M_t ^ (Nat.log 2 C.size) * C.size ^ 3) := by
                  calc _ ≤ ∑ _z : BinVec C.numInputs, (M_t ^ (Nat.log 2 C.size) * C.size ^ 3) :=
                        Finset.sum_le_sum (fun z _ => hper_z z)
                    _ = 2 ^ C.numInputs * (M_t ^ (Nat.log 2 C.size) * C.size ^ 3) := by
                        simp [BinVec]
                calc Bad.card * 2 ^ C.numInputs
                    ≤ M_t * (2 ^ C.numInputs * (M_t ^ (Nat.log 2 C.size) * C.size ^ 3)) :=
                      le_trans hsum1 (Nat.mul_le_mul_left M_t htot)
                  _ = 2 ^ C.numInputs * (M_t ^ (Nat.log 2 C.size + 1) * C.size ^ 3) := by
                      rw [pow_succ]; ring
              have hbad_le : Bad.card ≤ M_t ^ (Nat.log 2 C.size + 1) * C.size ^ 3 := by
                have hpos : 0 < 2 ^ C.numInputs := Nat.pos_of_ne_zero (by positivity)
                rw [mul_comm] at hsum2
                exact Nat.le_of_mul_le_mul_left hsum2 hpos
              -- Finally `Nat.log 2 C.size + 1 ≤ Nat.log 2 L` and `C.size ^ 3 ≤ L ^ 2`.
              have hlog_step : Nat.log 2 C.size + 1 ≤ Nat.log 2 L := by
                apply Nat.le_log_of_pow_le (by decide)
                have h1 : 1 ≤ Nat.log 2 C.size := Nat.le_log_of_pow_le (by decide) (by omega)
                have h2 : 2 ^ (Nat.log 2 C.size) ≤ C.size := Nat.pow_log_le_self 2 (by omega)
                have h3 : 2 ≤ 2 ^ (Nat.log 2 C.size) := by
                  calc 2 = 2 ^ 1 := by norm_num
                    _ ≤ 2 ^ (Nat.log 2 C.size) := Nat.pow_le_pow_right (by decide) h1
                have h4 : 2 ^ (Nat.log 2 C.size + 1) ≤ C.size ^ 2 := by
                  calc 2 ^ (Nat.log 2 C.size + 1)
                      = 2 * 2 ^ (Nat.log 2 C.size) := by rw [pow_succ']
                    _ ≤ 2 ^ (Nat.log 2 C.size) * 2 ^ (Nat.log 2 C.size) :=
                        Nat.mul_le_mul_right _ h3
                    _ ≤ C.size * C.size := Nat.mul_le_mul h2 h2
                    _ = C.size ^ 2 := (sq C.size).symm
                omega
              have hcube : C.size ^ 3 ≤ L ^ 2 := by
                have h4 : C.size ^ 3 ≤ (C.size ^ 2) ^ 2 := by nlinarith
                have h5 : (C.size ^ 2) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hsq) 2
                omega
              exact le_trans hbad_le
                (Nat.mul_le_mul (Nat.pow_le_pow_right hM hlog_step) hcube)

/-- Rational `CAPP` drift invariant for a single oracle `A` on `cappQuery C j` with error `err`. -/
def CappAccurateAt (A : Oracle) (C : OracleBoolCircuit) (j : Nat) (err : ℚ) : Prop :=
  ∃ p : ℚ, A (cappQuery C j) = decide ((j : ℚ) / 12 ≤ p) ∧ |acceptProb A C - p| ≤ err

/-- `baseOracle` satisfies `CappAccurateAt` with zero drift (`err = 0`) on every `(C, j)`. -/
theorem baseOracle_cappAccurate (C : OracleBoolCircuit) (j : Nat) :
    CappAccurateAt baseOracle C j 0 := by
  refine ⟨acceptProb baseOracle C, ?_, by simp⟩
  rw [baseOracle_cappQuery, decide_eq_decide]
  unfold acceptProb
  have hpos : (0 : ℚ) < (2 ^ C.numInputs : ℚ) := by positivity
  rw [div_le_div_iff₀ (by positivity) hpos, mul_comm (acceptCount baseOracle C : ℚ) 12]
  exact_mod_cast Iff.rfl

/-- `stepOracle` increases `CappAccurateAt` drift by at most `1 / M_t`. -/
theorem stepOracle_cappAccurate (A_prev : Oracle) {L_t K_t n_t M_t : Nat} (hM : 0 < M_t)
    (k : BinVec K_t) (f : BinVec n_t → Bool) (C : OracleBoolCircuit) (j : Nat) {err : ℚ}
    (herr : 0 ≤ err) (hprev : CappAccurateAt A_prev C j err) :
    CappAccurateAt (stepOracle A_prev L_t K_t n_t k f M_t) C j (err + 1 / (M_t : ℚ)) := by
  set A_new := stepOracle A_prev L_t K_t n_t k f M_t
  by_cases hlt : (cappQuery C j).length < L_t
  · obtain ⟨p, hp_eq, hp_err⟩ := hprev
    refine ⟨p, ?_, ?_⟩
    · change stepOracle A_prev L_t K_t n_t k f M_t (cappQuery C j) = _
      rw [stepOracle_eq_of_lt A_prev L_t K_t n_t k f M_t hlt, hp_eq]
    · have hmax_lt : C.maxQueryLen < L_t := by
        have h1 := C.maxQueryLen_lt_size
        have h2 := Nat.le_self_pow (by decide : 2 ≠ 0) C.size
        have h3 := size_sq_lt_cappQuery_length C j
        omega
      have hprob_eq : acceptProb A_new C = acceptProb A_prev C := by
        apply acceptProb_congr_le
        intro q hq
        exact stepOracle_eq_of_lt A_prev L_t K_t n_t k f M_t (by omega)
      rw [hprob_eq]
      have hpos : (0 : ℚ) ≤ 1 / (M_t : ℚ) := by positivity
      linarith
  · have hge : L_t ≤ (cappQuery C j).length := by omega
    have hstep := stepOracle_band1_capp A_prev L_t K_t n_t k f M_t
      (decodeCAPPQuery_cappQuery C j) hge
    dsimp only at hstep
    by_cases hsmall : M_t * Int.natAbs ((acceptCount A_new C : Int) - (acceptCount A_prev C : Int)) <
        2 ^ C.numInputs
    · obtain ⟨p, hp_eq, hp_err⟩ := hprev
      refine ⟨p, ?_, ?_⟩
      · change stepOracle A_prev L_t K_t n_t k f M_t (cappQuery C j) = _
        rw [hstep]
        have hsmall' : M_t * Int.natAbs
            ((acceptCount (stepOracle A_prev L_t K_t n_t k f M_t) C : Int) -
              (acceptCount A_prev C : Int)) < 2 ^ C.numInputs := hsmall
        simp only [hsmall', ↓reduceIte, hp_eq]
      · have hdiff_lt : |acceptProb A_new C - acceptProb A_prev C| ≤ 1 / (M_t : ℚ) := by
          unfold acceptProb
          rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℚ) < (2 ^ C.numInputs : ℚ))]
          have hMpos : (0 : ℚ) < (M_t : ℚ) := by exact_mod_cast hM
          have h2pos : (0 : ℚ) < (2 ^ C.numInputs : ℚ) := by positivity
          rw [div_le_div_iff₀ h2pos hMpos, one_mul]
          have hq : (M_t : ℚ) * (Int.natAbs ((acceptCount A_new C : Int) - (acceptCount A_prev C : Int)) : ℚ) ≤
              (2 ^ C.numInputs : ℚ) := by
            exact_mod_cast Nat.le_of_lt hsmall
          have habs_eq : |(acceptCount A_new C : ℚ) - (acceptCount A_prev C : ℚ)| =
              (Int.natAbs ((acceptCount A_new C : Int) - (acceptCount A_prev C : Int)) : ℚ) := by
            have hcast : (((acceptCount A_new C : Int) - (acceptCount A_prev C : Int) : Int) : ℚ) =
                (acceptCount A_new C : ℚ) - (acceptCount A_prev C : ℚ) := by push_cast; rfl
            rw [← hcast, ← Int.cast_abs, Int.abs_eq_natAbs]
            simp
          rw [habs_eq, mul_comm]
          exact hq
        calc |acceptProb A_new C - p|
            = |(acceptProb A_new C - acceptProb A_prev C) + (acceptProb A_prev C - p)| := by ring_nf
          _ ≤ |acceptProb A_new C - acceptProb A_prev C| + |acceptProb A_prev C - p| :=
              abs_add_le _ _
          _ ≤ 1 / (M_t : ℚ) + err := add_le_add hdiff_lt hp_err
          _ = err + 1 / (M_t : ℚ) := add_comm _ _
    · refine ⟨acceptProb A_new C, ?_, ?_⟩
      · change stepOracle A_prev L_t K_t n_t k f M_t (cappQuery C j) = _
        rw [hstep]
        have hsmall' : ¬ (M_t * Int.natAbs
            ((acceptCount (stepOracle A_prev L_t K_t n_t k f M_t) C : Int) -
              (acceptCount A_prev C : Int)) < 2 ^ C.numInputs) := hsmall
        simp only [hsmall', ↓reduceIte, decide_eq_decide]
        unfold acceptProb
        have hpos : (0 : ℚ) < (2 ^ C.numInputs : ℚ) := by positivity
        rw [div_le_div_iff₀ (by positivity) hpos, mul_comm (acceptCount A_new C : ℚ) 12]
        exact_mod_cast Iff.rfl
      · simp only [sub_self, abs_zero]
        have hpos : (0 : ℚ) ≤ 1 / (M_t : ℚ) := by positivity
        linarith

/-! ## Section 4: Landmark Fortnow (2001) Separation Oracle `ft01Oracle` -/

/-- Starting stage index of input-length block `k` (representing `n = k + 3`), where block `k`
enumerates all `(k + 4) ^ 2` pairs `(e, c)` with `e ≤ k + 3` and `c ≤ k + 3`. -/
def blockStart : Nat → Nat
  | 0 => 0
  | k + 1 => blockStart k + (k + 4) ^ 2

/-- Strict monotonicity of `blockStart`. -/
theorem blockStart_lt_succ (k : Nat) : blockStart k < blockStart (k + 1) := by
  simp only [blockStart]
  have hpos : 0 < (k + 4) ^ 2 := by positivity
  omega

/-- Cubic upper bound `blockStart k ≤ k * (k + 3) ^ 2`. -/
theorem blockStart_le (k : Nat) : blockStart k ≤ k * (k + 3) ^ 2 := by
  induction k with
  | zero => simp [blockStart]
  | succ k ih =>
    simp only [blockStart]
    nlinarith

/-- Find the unique block `k` containing stage index `t` (with `blockStart k ≤ t < blockStart (k + 1)`). -/
def findBlockAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, t =>
    if t < blockStart (fuel + 1) then findBlockAux fuel t else fuel + 1

/-- Block index `stageBlock t` satisfies `blockStart (stageBlock t) ≤ t < blockStart (stageBlock t + 1)`. -/
def stageBlock (t : Nat) : Nat := findBlockAux t t

/-- Lower bound `k ≤ blockStart k`. -/
theorem id_le_blockStart (k : Nat) : k ≤ blockStart k := by
  induction k with
  | zero => simp [blockStart]
  | succ k ih => simp only [blockStart]; nlinarith

/-- Helper specification for `findBlockAux`. -/
private theorem findBlockAux_spec :
    ∀ (fuel t : Nat), t < blockStart (fuel + 1) →
      blockStart (findBlockAux fuel t) ≤ t ∧ t < blockStart (findBlockAux fuel t + 1)
  | 0, t, ht => ⟨by simp [findBlockAux, blockStart], ht⟩
  | fuel + 1, t, ht => by
    unfold findBlockAux
    by_cases h : t < blockStart (fuel + 1)
    · simp only [h, ↓reduceIte]
      exact findBlockAux_spec fuel t h
    · simp only [h, ↓reduceIte]
      exact ⟨by omega, ht⟩

/-- Exact block-containment specification for `stageBlock t`. -/
theorem stageBlock_spec (t : Nat) :
    blockStart (stageBlock t) ≤ t ∧ t < blockStart (stageBlock t + 1) := by
  apply findBlockAux_spec t t
  have h1 := id_le_blockStart (t + 1)
  omega

/-- Monotonicity of `stageBlock`: if `t₁ ≤ t₂`, then `stageBlock t₁ ≤ stageBlock t₂`. -/
theorem stageBlock_mono {t₁ t₂ : Nat} (h : t₁ ≤ t₂) : stageBlock t₁ ≤ stageBlock t₂ := by
  have hs₁ := stageBlock_spec t₁
  have hs₂ := stageBlock_spec t₂
  by_contra hgt
  have hlt : stageBlock t₂ + 1 ≤ stageBlock t₁ := by omega
  have hmono : ∀ a b, a ≤ b → blockStart a ≤ blockStart b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans ih (Nat.le_of_lt (blockStart_lt_succ m))
  have hb := hmono _ _ hlt
  omega

/-- Stage triple `(e, c, n)` scheduled at stage `t`: `n = stageBlock t + 3 ≥ 3`, `e ≤ n`, `c ≤ n`. -/
def stageTriple (t : Nat) : Nat × Nat × Nat :=
  let k := stageBlock t
  let n := k + 3
  let off := t - blockStart k
  (off / (n + 1), off % (n + 1), n)

/-- Every `(e, c, n)` with `n ≥ 3`, `e ≤ n`, `c ≤ n` is scheduled at an explicit stage `t`. -/
theorem stageTriple_surj {e c n : Nat} (hn : 3 ≤ n) (he : e ≤ n) (hc : c ≤ n) :
    ∃ t : Nat, stageTriple t = (e, c, n) := by
  let k := n - 3
  have hk : k + 3 = n := by omega
  let t := blockStart k + (e * (n + 1) + c)
  have hlo : blockStart k ≤ t := Nat.le_add_right _ _
  have hhi : t < blockStart (k + 1) := by
    simp only [t, blockStart]
    have h1 : e * (n + 1) + c < (n + 1) ^ 2 := by nlinarith
    have h2 : k + 4 = n + 1 := by omega
    rw [h2]; omega
  have hblk : stageBlock t = k := by
    have hs := stageBlock_spec t
    have hmono : ∀ a b, a < b → blockStart a < blockStart b := by
      intro a b hab
      induction hab with
      | refl => exact blockStart_lt_succ a
      | @step m _ ih => exact lt_trans ih (blockStart_lt_succ m)
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : stageBlock t + 1 ≤ k := by omega
      have hb : blockStart (stageBlock t + 1) ≤ blockStart k := by
        rcases Nat.eq_or_lt_of_le this with hEq | hLt
        · rw [hEq]
        · exact Nat.le_of_lt (hmono _ _ hLt)
      omega
    · have : k + 1 ≤ stageBlock t := by omega
      have hb : blockStart (k + 1) ≤ blockStart (stageBlock t) := by
        rcases Nat.eq_or_lt_of_le this with hEq | hLt
        · rw [hEq]
        · exact Nat.le_of_lt (hmono _ _ hLt)
      omega
  refine ⟨t, ?_⟩
  simp only [stageTriple, hblk, hk, t, Nat.add_sub_cancel_left]
  have hdiv : (e * (n + 1) + c) / (n + 1) = e := by
    rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (e * (n + 1) + c) % (n + 1) = c := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  simp [hdiv, hmod]

/-- Bounds on `(e, c, n) := stageTriple t`: `3 ≤ n`, `e ≤ n`, `c ≤ n`, and `t < (n + 1) ^ 3`. -/
theorem stageTriple_bounds (t : Nat) :
    let (e, c, n) := stageTriple t
    3 ≤ n ∧ e ≤ n ∧ c ≤ n ∧ t < (n + 1) ^ 3 := by
  have hs := stageBlock_spec t
  have hle := blockStart_le (stageBlock t + 1)
  simp only [stageTriple]
  set k := stageBlock t
  set n := k + 3
  have hoff : t - blockStart k < (n + 1) ^ 2 := by
    have h1 : blockStart (k + 1) = blockStart k + (n + 1) ^ 2 := by
      simp only [blockStart, n]
    omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith))
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  · have h1 : blockStart (k + 1) ≤ (k + 1) * (k + 4) ^ 2 := hle
    have h2 : (k + 1) * (k + 4) ^ 2 ≤ (n + 1) ^ 3 := by
      have : k + 4 = n + 1 := by omega
      rw [this]; nlinarith
    omega

/-- Input length `stageN t` scheduled at stage `t`. -/
def stageN (t : Nat) : Nat := (stageTriple t).2.2

/-- Key width `stageK t := (stageN t + 1) ^ 6 + 2 * t`. -/
def stageK (t : Nat) : Nat := (stageN t + 1) ^ 6 + 2 * t

/-- Unique Band-2 word length `stageL t := 1 + stageK t + stageN t`. -/
def stageL (t : Nat) : Nat := 1 + stageK t + stageN t

/-- Geometric slack factor `stageM t := 24 * 2 ^ (t + 2)` (`∑ 1/stageM t = 1/48`). -/
def stageM (t : Nat) : Nat := 24 * 2 ^ (t + 2)

/-- `stageN` is monotone non-decreasing. -/
theorem stageN_mono {t₁ t₂ : Nat} (h : t₁ ≤ t₂) : stageN t₁ ≤ stageN t₂ := by
  unfold stageN stageTriple
  have := stageBlock_mono h
  dsimp only; omega

/-- `stageL` is strictly increasing and satisfies `t + 1 ≤ stageL t`. -/
theorem stageL_strict_mono {t₁ t₂ : Nat} (h : t₁ < t₂) : stageL t₁ < stageL t₂ := by
  unfold stageL stageK
  have hn := stageN_mono (Nat.le_of_lt h)
  have hpow : (stageN t₁ + 1) ^ 6 ≤ (stageN t₂ + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  omega

/-- Lower bound `t + 1 ≤ stageL t`. -/
theorem stageL_ge_succ (t : Nat) : t + 1 ≤ stageL t := by
  unfold stageL stageK
  omega

/-- Key existence theorem at stage `t`: for any finite query set `Q` of size
`≤ (n + 1) ^ 3 * 2 ^ n * 2 ^ (n * (n + 1))` with max query length `≤ 2 ^ (n * (n + 1))`,
there exists a key `k : BinVec (stageK t)` preserving `A_prev` on EVERY query `q ∈ Q`. -/
theorem exists_good_key_at_stage (A_prev : Oracle) (t : Nat)
    (f : BinVec (stageN t) → Bool) (Q : Finset Word)
    (hQcard : Q.card ≤ (stageN t + 1) ^ 3 * 2 ^ (stageN t) * 2 ^ (stageN t * (stageN t + 1)))
    (hQlen : ∀ q ∈ Q, q.length ≤ 2 ^ (stageN t * (stageN t + 1))) :
    ∃ k : BinVec (stageK t), ∀ q ∈ Q,
      stepOracle A_prev (stageL t) (stageK t) (stageN t) k f (stageM t) q = A_prev q := by
  let n := stageN t
  have hb := stageTriple_bounds t
  have hn3 : 3 ≤ n := hb.1
  have ht_lt : t < (n + 1) ^ 3 := hb.2.2.2
  -- Bound the union of bad keys over all `q ∈ Q`.
  let BadAll : Finset (BinVec (stageK t)) :=
    Q.biUnion fun q =>
      (Finset.univ : Finset (BinVec (stageK t))).filter fun k =>
        stepOracle A_prev (stageL t) (stageK t) (stageN t) k f (stageM t) q ≠ A_prev q
  have hcard_lt : BadAll.card < (Finset.univ : Finset (BinVec (stageK t))).card := by
    have hbi : BadAll.card ≤ ∑ q ∈ Q,
        ((Finset.univ : Finset (BinVec (stageK t))).filter fun k =>
          stepOracle A_prev (stageL t) (stageK t) n k f (stageM t) q ≠ A_prev q).card :=
      Finset.card_biUnion_le
    have hM_le : stageM t ≤ 2 ^ ((n + 1) ^ 3 + 7) := by
      unfold stageM
      have h24 : 24 ≤ 2 ^ 5 := by decide
      calc 24 * 2 ^ (t + 2) ≤ 2 ^ 5 * 2 ^ (t + 2) := Nat.mul_le_mul_right _ h24
        _ = 2 ^ (t + 7) := by rw [← pow_add]; ring_nf
        _ ≤ 2 ^ ((n + 1) ^ 3 + 7) := Nat.pow_le_pow_right (by decide) (by omega)
    have hper_q : ∀ q ∈ Q,
        ((Finset.univ : Finset (BinVec (stageK t))).filter fun k =>
          stepOracle A_prev (stageL t) (stageK t) n k f (stageM t) q ≠ A_prev q).card ≤
        2 ^ (((n + 1) ^ 3 + 9) * (n * (n + 1))) := by
      intro q hq
      have h1 := stepOracle_bad_keys_le A_prev (L_t := stageL t) (K_t := stageK t)
        (n_t := n) (M_t := stageM t) (by unfold stageL; omega)
        (by unfold stageM; exact Nat.succ_le_of_lt (by positivity)) f
        q.length q rfl
      have hql := hQlen q hq
      have hlog : Nat.log 2 q.length ≤ n * (n + 1) := by
        calc Nat.log 2 q.length ≤ Nat.log 2 (2 ^ (n * (n + 1))) := Nat.log_mono_right hql
          _ = n * (n + 1) := Nat.log_pow (by decide) _
      have hmp : (stageM t) ^ (Nat.log 2 q.length) ≤
          2 ^ (((n + 1) ^ 3 + 7) * (n * (n + 1))) := by
        calc (stageM t) ^ (Nat.log 2 q.length)
            ≤ (2 ^ ((n + 1) ^ 3 + 7)) ^ (Nat.log 2 q.length) := Nat.pow_le_pow_left hM_le _
          _ ≤ (2 ^ ((n + 1) ^ 3 + 7)) ^ (n * (n + 1)) :=
              Nat.pow_le_pow_right (by positivity) hlog
          _ = 2 ^ (((n + 1) ^ 3 + 7) * (n * (n + 1))) := (pow_mul 2 _ _).symm
      have hqsq : q.length ^ 2 ≤ 2 ^ (2 * (n * (n + 1))) := by
        calc q.length ^ 2 ≤ (2 ^ (n * (n + 1))) ^ 2 := Nat.pow_le_pow_left hql 2
          _ = 2 ^ (2 * (n * (n + 1))) := by rw [← pow_mul, mul_comm]
      calc ((Finset.univ : Finset (BinVec (stageK t))).filter fun k =>
            stepOracle A_prev (stageL t) (stageK t) n k f (stageM t) q ≠ A_prev q).card
          ≤ (stageM t) ^ (Nat.log 2 q.length) * q.length ^ 2 := h1
        _ ≤ 2 ^ (((n + 1) ^ 3 + 7) * (n * (n + 1))) * 2 ^ (2 * (n * (n + 1))) :=
            Nat.mul_le_mul hmp hqsq
        _ = 2 ^ (((n + 1) ^ 3 + 9) * (n * (n + 1))) := by
            rw [← pow_add]; congr 1; ring
    have hbad_tot : BadAll.card ≤
        Q.card * 2 ^ (((n + 1) ^ 3 + 9) * (n * (n + 1))) := by
      calc BadAll.card
          ≤ ∑ _q ∈ Q, 2 ^ (((n + 1) ^ 3 + 9) * (n * (n + 1))) :=
            le_trans hbi (Finset.sum_le_sum hper_q)
        _ = Q.card * 2 ^ (((n + 1) ^ 3 + 9) * (n * (n + 1))) := by simp
    have hn3_pow : (n + 1) ^ 3 ≤ 2 ^ (3 * (n + 1)) := by
      have hlin : n + 1 ≤ 2 ^ (n + 1) := nat_le_two_pow (n + 1)
      calc (n + 1) ^ 3 ≤ (2 ^ (n + 1)) ^ 3 := Nat.pow_le_pow_left hlin 3
        _ = 2 ^ (3 * (n + 1)) := by rw [← pow_mul, mul_comm]
    have hQ_pow : Q.card ≤ 2 ^ (3 * (n + 1) + n + n * (n + 1)) := by
      calc Q.card ≤ (n + 1) ^ 3 * 2 ^ n * 2 ^ (n * (n + 1)) := hQcard
        _ ≤ 2 ^ (3 * (n + 1)) * 2 ^ n * 2 ^ (n * (n + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn3_pow)
        _ = 2 ^ (3 * (n + 1) + n + n * (n + 1)) := by rw [← pow_add, ← pow_add]
    have hexp_lt :
        3 * (n + 1) + n + n * (n + 1) + ((n + 1) ^ 3 + 9) * (n * (n + 1)) < stageK t := by
      have h9 : 9 ≤ (n + 1) ^ 3 := by
        have h4 : 4 ≤ n + 1 := by omega
        calc 9 ≤ 4 ^ 3 := by decide
          _ ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left h4 3
      have hterm1 : ((n + 1) ^ 3 + 9) * (n * (n + 1)) ≤ 2 * (n + 1) ^ 5 := by
        have hnn : n * (n + 1) ≤ (n + 1) ^ 2 := by nlinarith
        calc ((n + 1) ^ 3 + 9) * (n * (n + 1))
            ≤ ((n + 1) ^ 3 + (n + 1) ^ 3) * (n + 1) ^ 2 :=
              Nat.mul_le_mul (by omega) hnn
          _ = 2 * (n + 1) ^ 5 := by ring
      have hterm2 : 3 * (n + 1) + n + n * (n + 1) < (n + 1) ^ 5 := by
        have h1 : (n + 1) ^ 2 ≥ 16 := by nlinarith
        have h2 : (n + 1) ^ 3 ≥ 64 := by nlinarith
        have h3 : (n + 1) ^ 5 ≥ 16 * (n + 1) ^ 3 := by nlinarith
        nlinarith
      have hpow6 : 3 * (n + 1) ^ 5 < (n + 1) ^ 6 := by
        have hpos : 0 < (n + 1) ^ 5 := by positivity
        calc 3 * (n + 1) ^ 5 < (n + 1) * (n + 1) ^ 5 := Nat.mul_lt_mul_of_pos_right (by omega) hpos
          _ = (n + 1) ^ 6 := by ring
      have hK_eq : stageK t = (n + 1) ^ 6 + 2 * t := rfl
      omega
    have huniv : (Finset.univ : Finset (BinVec (stageK t))).card = 2 ^ stageK t := by
      simp [BinVec]
    rw [huniv]
    calc BadAll.card
        ≤ 2 ^ (3 * (n + 1) + n + n * (n + 1)) * 2 ^ (((n + 1) ^ 3 + 9) * (n * (n + 1))) :=
          le_trans hbad_tot (Nat.mul_le_mul_right _ hQ_pow)
      _ = 2 ^ (3 * (n + 1) + n + n * (n + 1) + ((n + 1) ^ 3 + 9) * (n * (n + 1))) :=
          (pow_add 2 _ _).symm
      _ < 2 ^ stageK t := Nat.pow_lt_pow_right (by decide) hexp_lt
  obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨k, fun q hq => ?_⟩
  by_contra hne
  apply hk_not
  exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩

/-- Bundled stage state: the current oracle `A_t`, accumulated frozen query set `Q_t`, and
invariants on `|Q_t|` and max query length in `Q_t`. -/
structure StageState (t : Nat) where
  -- Oracle after completing stages `0 .. t - 1`.
  oracle : Oracle
  -- Accumulated truncated queries from stages `0 .. t - 1`.
  queries : Finset Word
  -- Cardinality invariant on `queries`.
  card_le : queries.card ≤ t * 2 ^ (stageN t) * 2 ^ (stageN t * (stageN t + 1))
  -- Length invariant on every query in `queries`.
  len_le : ∀ q ∈ queries, q.length ≤ 2 ^ (stageN t * (stageN t + 1))

/-- Query batch collected at stage `t` for `(e, c, n) := stageTriple t`. -/
def stageNewQueries (A : Oracle) (t : Nat) : Finset Word :=
  let (e, c, n) := stageTriple t
  let p := decodeProg e
  (Finset.univ : Finset (BinVec n)).biUnion fun x =>
    (truncQueries A p (2 ^ (c * (n + 1))) (List.ofFn x)).toFinset

/-- Cardinality bound on `stageNewQueries A t`. -/
theorem stageNewQueries_card_le (A : Oracle) (t : Nat) :
    (stageNewQueries A t).card ≤ 2 ^ (stageN t) * 2 ^ (stageN t * (stageN t + 1)) := by
  have hb := stageTriple_bounds t
  unfold stageNewQueries stageN
  rcases hst : stageTriple t with ⟨e, c, n⟩
  rw [hst] at hb
  dsimp only at hb ⊢
  have hc : c ≤ n := hb.2.2.1
  calc _ ≤ ∑ x : BinVec n,
        (truncQueries A (decodeProg e) (2 ^ (c * (n + 1))) (List.ofFn x)).toFinset.card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _x : BinVec n, 2 ^ (n * (n + 1)) := by
        apply Finset.sum_le_sum
        intro x _
        have h1 := List.toFinset_card_le (truncQueries A (decodeProg e) (2 ^ (c * (n + 1))) (List.ofFn x))
        have h2 := truncQueries_length_le A (decodeProg e) (2 ^ (c * (n + 1))) (List.ofFn x)
        have h3 : 2 ^ (c * (n + 1)) ≤ 2 ^ (n * (n + 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hc)
        omega
    _ = 2 ^ n * 2 ^ (n * (n + 1)) := by simp [BinVec]

/-- Length bound on every query in `stageNewQueries A t`. -/
theorem stageNewQueries_len_le (A : Oracle) (t : Nat) {q : Word} (hq : q ∈ stageNewQueries A t) :
    q.length ≤ 2 ^ (stageN t * (stageN t + 1)) := by
  have hb := stageTriple_bounds t
  unfold stageNewQueries at hq
  unfold stageN
  rcases hst : stageTriple t with ⟨e, c, n⟩
  rw [hst] at hb hq
  dsimp only at hb hq ⊢
  obtain ⟨x, _, hqx⟩ := Finset.mem_biUnion.mp hq
  have hmem := List.mem_toFinset.mp hqx
  have hl := truncQueries_mem_length_le hmem
  have h3 : 2 ^ (c * (n + 1)) ≤ 2 ^ (n * (n + 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hb.2.2.1)
  exact le_trans hl h3

/-- Target Band-2 function at stage `t`: `p.accepts A_t (List.ofFn x)`. -/
def stageTargetFn (A : Oracle) (t : Nat) : BinVec (stageN t) → Bool :=
  fun x => (decodeProg (stageTriple t).1).accepts A (List.ofFn x)

/-- Recursive stage construction `(StageState t, chosen key k_t)` for all `t : Nat`. -/
noncomputable def buildStage : (t : Nat) → StageState t
  | 0 => ⟨baseOracle, ∅, by simp, fun _ h => by simp at h⟩
  | t + 1 =>
    let st := buildStage t
    let Qnew := st.queries ∪ stageNewQueries st.oracle t
    have hQcard : Qnew.card ≤ (stageN t + 1) ^ 3 * 2 ^ (stageN t) * 2 ^ (stageN t * (stageN t + 1)) := by
      have hb := stageTriple_bounds t
      have ht1 : t + 1 ≤ (stageN t + 1) ^ 3 := hb.2.2.2
      have h1 := Finset.card_union_le st.queries (stageNewQueries st.oracle t)
      have h2 := st.card_le
      have h3 := stageNewQueries_card_le st.oracle t
      have hadd : t * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) +
          2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) =
          (t + 1) * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) := by ring
      have hmul : (t + 1) * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) ≤
          (stageN t + 1) ^ 3 * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht1)
      calc Qnew.card ≤ st.queries.card + (stageNewQueries st.oracle t).card := h1
        _ ≤ t * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) +
              2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) := Nat.add_le_add h2 h3
        _ = (t + 1) * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) := hadd
        _ ≤ (stageN t + 1) ^ 3 * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) := hmul
    have hQlen : ∀ q ∈ Qnew, q.length ≤ 2 ^ (stageN t * (stageN t + 1)) := by
      intro q hq
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact st.len_le q h1
      · exact stageNewQueries_len_le st.oracle t h2
    let f := stageTargetFn st.oracle t
    let k := Classical.choose (exists_good_key_at_stage st.oracle t f Qnew hQcard hQlen)
    let A_next := stepOracle st.oracle (stageL t) (stageK t) (stageN t) k f (stageM t)
    have hn_mono : stageN t ≤ stageN (t + 1) := stageN_mono (Nat.le_succ t)
    have hpow1 : 2 ^ stageN t ≤ 2 ^ stageN (t + 1) := Nat.pow_le_pow_right (by decide) hn_mono
    have hpow2 : 2 ^ (stageN t * (stageN t + 1)) ≤ 2 ^ (stageN (t + 1) * (stageN (t + 1) + 1)) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    { oracle := A_next
      queries := Qnew
      card_le := by
        have h1 := Finset.card_union_le st.queries (stageNewQueries st.oracle t)
        have h2 := st.card_le
        have h3 := stageNewQueries_card_le st.oracle t
        have hsum : Qnew.card ≤ (t + 1) * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) := by
          have hadd : t * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) +
              2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) =
              (t + 1) * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) := by ring
          calc Qnew.card ≤ st.queries.card + (stageNewQueries st.oracle t).card := h1
            _ ≤ t * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) +
                  2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) := Nat.add_le_add h2 h3
            _ = (t + 1) * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) := hadd
        exact le_trans hsum (Nat.mul_le_mul (Nat.mul_le_mul_left (t + 1) hpow1) hpow2)
      len_le := fun q hq => le_trans (hQlen q hq) hpow2 }

/-- Chosen secret key at stage `t` in `buildStage`. -/
noncomputable def stageKey (t : Nat) : BinVec (stageK t) :=
  let st := buildStage t
  let Qnew := st.queries ∪ stageNewQueries st.oracle t
  have hQcard : Qnew.card ≤ (stageN t + 1) ^ 3 * 2 ^ (stageN t) * 2 ^ (stageN t * (stageN t + 1)) := by
    have hb := stageTriple_bounds t
    have ht1 : t + 1 ≤ (stageN t + 1) ^ 3 := hb.2.2.2
    have h1 := Finset.card_union_le st.queries (stageNewQueries st.oracle t)
    have h2 := st.card_le
    have h3 := stageNewQueries_card_le st.oracle t
    have hadd : t * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) +
        2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) =
        (t + 1) * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) := by ring
    have hmul : (t + 1) * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) ≤
        (stageN t + 1) ^ 3 * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht1)
    calc Qnew.card ≤ st.queries.card + (stageNewQueries st.oracle t).card := h1
      _ ≤ t * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) +
            2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) := Nat.add_le_add h2 h3
      _ = (t + 1) * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) := hadd
      _ ≤ (stageN t + 1) ^ 3 * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) := hmul
  have hQlen : ∀ q ∈ Qnew, q.length ≤ 2 ^ (stageN t * (stageN t + 1)) := by
    intro q hq
    rcases Finset.mem_union.mp hq with h1 | h2
    · exact st.len_le q h1
    · exact stageNewQueries_len_le st.oracle t h2
  Classical.choose (exists_good_key_at_stage st.oracle t (stageTargetFn st.oracle t) Qnew hQcard hQlen)

/-- Unfolding equation for `(buildStage (t + 1)).oracle`. -/
theorem buildStage_succ_oracle (t : Nat) :
    (buildStage (t + 1)).oracle =
      stepOracle (buildStage t).oracle (stageL t) (stageK t) (stageN t)
        (stageKey t) (stageTargetFn (buildStage t).oracle t) (stageM t) := rfl

/-- Monotonicity of accumulated query sets `(buildStage t).queries`. -/
theorem buildStage_queries_subset {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    (buildStage t₁).queries ⊆ (buildStage t₂).queries := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | @step m _ ih =>
    exact Finset.Subset.trans ih Finset.subset_union_left

/-- Every new query from stage `t` lies in `(buildStage (t + 1)).queries`. -/
theorem stageNewQueries_subset_succ (t : Nat) :
    stageNewQueries (buildStage t).oracle t ⊆ (buildStage (t + 1)).queries :=
  Finset.subset_union_right

/-- Agreement of `(buildStage (t + 1)).oracle` with `(buildStage t).oracle` on all queries in
`(buildStage (t + 1)).queries`. -/
theorem buildStage_succ_agree_queries (t : Nat) {q : Word}
    (hq : q ∈ (buildStage (t + 1)).queries) :
    (buildStage (t + 1)).oracle q = (buildStage t).oracle q := by
  rw [buildStage_succ_oracle]
  have hspec := Classical.choose_spec (exists_good_key_at_stage (buildStage t).oracle t
    (stageTargetFn (buildStage t).oracle t)
    ((buildStage t).queries ∪ stageNewQueries (buildStage t).oracle t)
    (by
      have hb := stageTriple_bounds t
      have ht1 : t + 1 ≤ (stageN t + 1) ^ 3 := hb.2.2.2
      have h1 := Finset.card_union_le (buildStage t).queries (stageNewQueries (buildStage t).oracle t)
      have h2 := (buildStage t).card_le
      have h3 := stageNewQueries_card_le (buildStage t).oracle t
      have hadd : t * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) +
          2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) =
          (t + 1) * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) := by ring
      have hmul : (t + 1) * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) ≤
          (stageN t + 1) ^ 3 * 2 ^ stageN t * 2 ^ (stageN t * (stageN t + 1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht1)
      omega)
    (fun u hu => by
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact (buildStage t).len_le u h1
      · exact stageNewQueries_len_le (buildStage t).oracle t h2))
  exact hspec q hq

/-- Agreement across arbitrary later stages `t' ≥ t` on every query in `stageNewQueries (buildStage t).oracle t`. -/
theorem buildStage_agree_newQueries {t t' : Nat} (hle : t ≤ t') {q : Word}
    (hq : q ∈ stageNewQueries (buildStage t).oracle t) :
    (buildStage t').oracle q = (buildStage t).oracle q := by
  induction hle with
  | refl => rfl
  | @step m hm ih =>
    have hmem : q ∈ (buildStage (m + 1)).queries :=
      buildStage_queries_subset (Nat.succ_le_succ hm) (stageNewQueries_subset_succ t hq)
    rw [buildStage_succ_agree_queries m hmem, ih]

/-- **Fortnow (2001) Separation Oracle (`ft01Oracle`):** Stabilized limit of `(buildStage t).oracle`. -/
noncomputable def ft01Oracle (w : Word) : Bool :=
  (buildStage (w.length + 1)).oracle w

/-- Stabilization theorem: for all `t` with `w.length < stageL t` (in particular all `t ≥ w.length + 1`),
`(buildStage t).oracle w = ft01Oracle w`. -/
theorem buildStage_eq_ft01Oracle_of_ge {w : Word} {t : Nat} (ht : w.length + 1 ≤ t) :
    (buildStage t).oracle w = ft01Oracle w := by
  induction ht with
  | refl => rfl
  | @step m hm ih =>
    rw [buildStage_succ_oracle]
    have hlt : w.length < stageL m :=
      lt_of_lt_of_le (Nat.lt_of_succ_le hm) (le_trans (Nat.le_succ m) (stageL_ge_succ m))
    rw [stepOracle_eq_of_lt _ _ _ _ _ _ _ hlt, ih]

/-- Stabilization theorem above a stage length: if `w.length < stageL t`, then
`(buildStage t).oracle w = ft01Oracle w`. -/
theorem buildStage_eq_ft01Oracle_of_lt_stageL {w : Word} {t : Nat} (hw : w.length < stageL t) :
    (buildStage t).oracle w = ft01Oracle w := by
  have hstep : ∀ s, t ≤ s → (buildStage s).oracle w = (buildStage t).oracle w := by
    intro s hs
    induction hs with
    | refl => rfl
    | @step m hm ih =>
      rw [buildStage_succ_oracle]
      have hlt : w.length < stageL m := by
        rcases Nat.eq_or_lt_of_le hm with rfl | hltm
        · exact hw
        · exact lt_trans hw (stageL_strict_mono hltm)
      rw [stepOracle_eq_of_lt _ _ _ _ _ _ _ hlt, ih]
  have hm := hstep (max t (w.length + 1)) (le_max_left _ _)
  have hm2 := buildStage_eq_ft01Oracle_of_ge (w := w) (t := max t (w.length + 1)) (le_max_right _ _)
  exact hm.symm.trans hm2

/-- Geometric sum helper: `(1 - (1/2)^t) / 48 + 1 / (24 * 2^(t+2)) = (1 - (1/2)^(t+1)) / 48`. -/
private theorem geo_drift_step (t : Nat) :
    (1 - ((1 : ℚ) / 2) ^ t) / 48 + 1 / (stageM t : ℚ) =
      (1 - ((1 : ℚ) / 2) ^ (t + 1)) / 48 := by
  unfold stageM
  push_cast
  have hpow : ((2 : ℚ) ^ (t + 2)) = 4 * (2 : ℚ) ^ t := by ring
  rw [hpow, pow_succ, one_div_pow]
  have hne : (2 : ℚ) ^ t ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- Inductive `CAPP` accuracy invariant across all stages `t`: drift stays strictly below `1 / 48`. -/
theorem buildStage_cappAccurate (C : OracleBoolCircuit) (j : Nat) :
    ∀ t : Nat, CappAccurateAt (buildStage t).oracle C j ((1 - ((1 : ℚ) / 2) ^ t) / 48)
  | 0 => by
    have h0 := baseOracle_cappAccurate C j
    simpa [buildStage] using h0
  | t + 1 => by
    rw [buildStage_succ_oracle, ← geo_drift_step t]
    have herr : (0 : ℚ) ≤ (1 - ((1 : ℚ) / 2) ^ t) / 48 := by
      have hle : ((1 : ℚ) / 2) ^ t ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    exact stepOracle_cappAccurate (buildStage t).oracle
      (by unfold stageM; positivity) (stageKey t) (stageTargetFn (buildStage t).oracle t) C j
      herr (buildStage_cappAccurate C j t)

/-- Exact `CAPP` accuracy for `ft01Oracle` on every `(C, j)` with error `< 1 / 24`. -/
theorem ft01Oracle_cappAccurate (C : OracleBoolCircuit) (j : Nat) :
    ∃ p : ℚ, ft01Oracle (cappQuery C j) = decide ((j : ℚ) / 12 ≤ p) ∧
      |acceptProb ft01Oracle C - p| < (1 : ℚ) / 24 := by
  set t := (cappQuery C j).length + 1
  obtain ⟨p, hp_eq, hp_err⟩ := buildStage_cappAccurate C j t
  have hprob : acceptProb ft01Oracle C = acceptProb (buildStage t).oracle C := by
    apply acceptProb_congr_le
    intro q hq
    have hqlt : q.length + 1 ≤ t := by
      have h1 := C.maxQueryLen_lt_size
      have h2 := Nat.le_self_pow (by decide : 2 ≠ 0) C.size
      have h3 := size_sq_lt_cappQuery_length C j
      omega
    exact (buildStage_eq_ft01Oracle_of_ge hqlt).symm
  refine ⟨p, ?_, ?_⟩
  · rw [← buildStage_eq_ft01Oracle_of_ge (w := cappQuery C j) (t := t) le_rfl, hp_eq]
  · rw [hprob]
    have hpos : (0 : ℚ) < ((1 : ℚ) / 2) ^ t := by positivity
    linarith

/-- Helper: counting 12 threshold bits `b_j = decide (j/12 ≤ p_j)` where `|p - p_j| < 1/24`
yields `|(cnt : ℚ) / 12 - p| < 1 / 6`. -/
private theorem capp12_count_approx (A : Oracle) (C : OracleBoolCircuit)
    (hacc : ∀ j ∈ Finset.Icc 1 12,
      ∃ p : ℚ, A (cappQuery C j) = decide ((j : ℚ) / 12 ≤ p) ∧ |acceptProb A C - p| < (1 : ℚ) / 24) :
    |((runCappBand12Loop A C 12).1 : ℚ) / 12 - acceptProb A C| < (1 : ℚ) / 6 := by
  -- Express `(runCappBand12Loop A C 12).1` as `((Finset.Icc 1 12).filter (fun j => A (cappQuery C j) = true)).card`.
  have hloop_card : ∀ k : Nat, (runCappBand12Loop A C k).1 =
      ((Finset.Icc 1 k).filter (fun j => A (cappQuery C j) = true)).card := by
    intro k
    induction k with
    | zero => simp [runCappBand12Loop]
    | succ k ih =>
      simp only [runCappBand12Loop, ih]
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.filter_insert]
      cases hA : A (cappQuery C (k + 1)) with
      | true => simp [Finset.card_insert_of_notMem, hnot]
      | false => simp
  rw [hloop_card 12]
  set p := acceptProb A C
  have hp0 : 0 ≤ p := acceptProb_nonneg A C
  have hp1 : p ≤ 1 := acceptProb_le_one A C
  set S := (Finset.Icc 1 12).filter (fun j => A (cappQuery C j) = true)
  -- Lower bound: every `j ∈ {1 .. 12}` with `(j : ℚ) ≤ 12 * p - 1/2` belongs to `S`.
  have hlo : ∀ j : Nat, 1 ≤ j → j ≤ 12 → (j : ℚ) ≤ 12 * p - 1 / 2 → j ∈ S := by
    intro j hj1 hj12 hjle
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj12⟩, ?_⟩
    obtain ⟨pj, hpj_eq, hpj_err⟩ := hacc j (Finset.mem_Icc.mpr ⟨hj1, hj12⟩)
    rw [hpj_eq, decide_eq_true_eq]
    have habs := abs_lt.mp hpj_err
    linarith
  -- Upper bound: every `j ∈ S` satisfies `(j : ℚ) < 12 * p + 1/2`.
  have hhi : ∀ j ∈ S, (j : ℚ) < 12 * p + 1 / 2 := by
    intro j hj
    have hjIcc := (Finset.mem_filter.mp hj).1
    have hjA := (Finset.mem_filter.mp hj).2
    obtain ⟨pj, hpj_eq, hpj_err⟩ := hacc j hjIcc
    rw [hpj_eq, decide_eq_true_eq] at hjA
    have habs := abs_lt.mp hpj_err
    linarith
  -- Deduce `12 * p - 3/2 < (S.card : ℚ) < 12 * p + 1/2`.
  have hcard_lt : (S.card : ℚ) < 12 * p + 1 / 2 := by
    by_cases hS0 : S.card = 0
    · rw [hS0]; push_cast; linarith
    · have hne : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hS0)
      let m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      have hsub : S ⊆ Finset.Icc 1 m := by
        intro j hj
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
        exact Finset.mem_Icc.mpr ⟨h1, Finset.le_max' S j hj⟩
      have hcle : S.card ≤ m := by
        have hc := Finset.card_le_card hsub
        simpa using hc
      have hqle : (S.card : ℚ) ≤ (m : ℚ) := by exact_mod_cast hcle
      linarith [hhi m hm_mem]
  have hcard_gt : 12 * p - 3 / 2 < (S.card : ℚ) := by
    by_cases hsmall : 12 * p < 3 / 2
    · have h0 : (0 : ℚ) ≤ (S.card : ℚ) := Nat.cast_nonneg _
      linarith
    · -- Let `a` be the largest integer `≤ 12` with `(a : ℚ) ≤ 12 * p - 1 / 2`.
      let T : Finset Nat := (Finset.Icc (1 : Nat) 12).filter (fun j : Nat => (j : ℚ) ≤ 12 * p - 1 / 2)
      have hTsub : T ⊆ S := by
        intro j hj
        have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
        exact hlo j h1.1 h1.2 (Finset.mem_filter.mp hj).2
      have hTcard : T.card ≤ S.card := Finset.card_le_card hTsub
      -- Show `12 * p - 3 / 2 < (T.card : ℚ)` by checking `T.card + 1 ∉ T` (or `T.card = 12`).
      by_cases h12 : T.card = 12
      · have hq : (12 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast (h12 ▸ hTcard)
        linarith
      · have hTle11 : T.card ≤ 11 := by
          have : T.card ≤ (Finset.Icc 1 12).card := Finset.card_filter_le _ _
          simp at this; omega
        have hnext_not : T.card + 1 ∉ T := by
          intro hmem
          have hsub_all : Finset.Icc 1 (T.card + 1) ⊆ T := by
            intro j hj
            have hj1 := (Finset.mem_Icc.mp hj).1
            have hj2 := (Finset.mem_Icc.mp hj).2
            have hm_le := (Finset.mem_filter.mp hmem).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, by omega⟩, ?_⟩
            have hq : (j : ℚ) ≤ (T.card + 1 : ℚ) := by exact_mod_cast hj2
            push_cast at hm_le
            linarith
          have hc := Finset.card_le_card hsub_all
          simp at hc
        have hnot_le : ¬ ((T.card + 1 : ℚ) ≤ 12 * p - 1 / 2) := by
          intro hle
          apply hnext_not
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          exact_mod_cast hle
        have hqT : (T.card : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hTcard
        linarith
  rw [abs_lt]
  constructor <;> linarith

/-- **Landmark Property 1 (`ft01Oracle_cappInP`):** `CAPPInP ft01Oracle` holds unconditionally via
the fixed 12-query Band-1 evaluator `.cappBand12`. -/
theorem ft01Oracle_cappInP : CAPPInP ft01Oracle := by
  refine ⟨.cappBand12, ⟨700, 2⟩, ?_, ?_⟩
  · intro C
    have hloop_steps : ∀ k : Nat, k ≤ 12 →
        (runCappBand12Loop ft01Oracle C k).2.1 ≤
          k * (4 * 12 + 2 * (encodeCircuit C).length + (encodeCircuit C).length ^ 2 + 5) := by
      intro k hk
      induction k with
      | zero => simp [runCappBand12Loop]
      | succ k ih =>
        simp only [runCappBand12Loop]
        have hprev := ih (by omega)
        have hql := cappQuery_length_le C (k + 1)
        rcases hlp : runCappBand12Loop ft01Oracle C k with ⟨acc, st, qs⟩
        rw [hlp] at hprev
        dsimp only at hprev ⊢
        nlinarith
    have hcnt_le : (runCappBand12Loop ft01Oracle C 12).1 ≤ 12 := by
      have haux : ∀ k, (runCappBand12Loop ft01Oracle C k).1 ≤ k := by
        intro k; induction k with
        | zero => simp [runCappBand12Loop]
        | succ k ih =>
          simp only [runCappBand12Loop]
          rcases hlp : runCappBand12Loop ft01Oracle C k with ⟨acc, st, qs⟩
          rw [hlp] at ih; dsimp only at ih ⊢
          cases ft01Oracle (cappQuery C (k + 1)) <;> simp <;> omega
      exact haux 12
    have hout_le : (encodeRatPair (runCappBand12Loop ft01Oracle C 12).1 12).length ≤ 37 := by
      unfold encodeRatPair
      have h1 := natToBin_length_le (runCappBand12Loop ft01Oracle C 12).1
      have h2 := natToBin_length_le 12
      simp only [pairWord_length]
      omega
    have hst := hloop_steps 12 le_rfl
    simp only [OracleWordProg.steps, OracleWordProg.run, decodeCircuit_encodeCircuit, PolyBound.eval]
    rcases hlp : runCappBand12Loop ft01Oracle C 12 with ⟨cnt, st, qs⟩
    rw [hlp] at hst hout_le
    dsimp only at hst hout_le ⊢
    nlinarith
  · intro C
    refine ⟨(runCappBand12Loop ft01Oracle C 12).1, 12, ?_, by decide, ?_⟩
    · simp [OracleWordProg.eval, OracleWordProg.run]
    · exact capp12_count_approx ft01Oracle C (fun j _ => ft01Oracle_cappAccurate C j)

/-- **Landmark Property 2 (`ft01Oracle_exp_subset_size_poly`):** Every language in `E^{ft01Oracle}`
has polynomial-size `ft01Oracle`-oracle circuits (`InSIZEPolyA ft01Oracle L`). -/
theorem ft01Oracle_exp_subset_size_poly :
    ∀ L : Language, InEA ft01Oracle L → InSIZEPolyA ft01Oracle L := by
  intro L ⟨p, c, hpc⟩
  let e := encodeProg p
  let N₀ := max 3 (max e c)
  -- For `n < N₀`, collect pure truth-table circuits and take their max size `M₀`.
  have hsmall_ex : ∀ n : Nat, ∃ C : OracleBoolCircuit, C.numInputs = n ∧
      ∀ x : BinVec C.numInputs, C.eval ft01Oracle x = L (List.ofFn x) := fun n => by
    obtain ⟨C, hCn, hCev⟩ := exists_pure_circuit_for_lang n L
    exact ⟨C, hCn, fun x => hCev ft01Oracle x⟩
  let smallCirc (n : Nat) : OracleBoolCircuit := Classical.choose (hsmall_ex n)
  let M₀ : Nat := (Finset.range N₀).sup (fun n => (smallCirc n).size)
  let sizePoly : PolyBound := PolyBound.add ⟨15, 6⟩ (PolyBound.const M₀)
  refine ⟨sizePoly, fun n => ?_⟩
  by_cases hn : n < N₀
  · refine ⟨smallCirc n, (Classical.choose_spec (hsmall_ex n)).1, ?_,
      (Classical.choose_spec (hsmall_ex n)).2⟩
    have h1 : (smallCirc n).size ≤ M₀ :=
      Finset.le_sup (f := fun m => (smallCirc m).size) (Finset.mem_range.mpr hn)
    have h2 := (PolyBound.mk 15 6).eval_add_le (PolyBound.const M₀) n
    simp only [PolyBound.eval_const] at h2
    dsimp only [sizePoly]
    omega
  · have hn3 : 3 ≤ n := by omega
    have he : e ≤ n := by omega
    have hc : c ≤ n := by omega
    obtain ⟨t, ht⟩ := stageTriple_surj hn3 he hc
    have hnt : stageN t = n := by simp [stageN, ht]
    have htp : decodeProg (stageTriple t).1 = p := by simp [ht, e]
    let C := band2KeyedCircuit n (stageK t) (stageKey t)
    refine ⟨C, rfl, ?_, ?_⟩
    · -- Size bound: `3 * n + 2 * stageK t + 5 ≤ 15 * (n + 1) ^ 6 ≤ sizePoly.eval n`.
      have hb := stageTriple_bounds t
      rw [ht] at hb
      have ht_lt : t < (n + 1) ^ 3 := hb.2.2.2
      have hK_le : stageK t ≤ 3 * (n + 1) ^ 6 := by
        unfold stageK
        rw [hnt]
        have h36 : (n + 1) ^ 3 ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
        omega
      have hCsz : C.size ≤ 15 * (n + 1) ^ 6 := by
        rw [band2KeyedCircuit_size]
        have h16 : n + 1 ≤ (n + 1) ^ 6 := Nat.le_self_pow (by decide) (n + 1)
        omega
      have h2 := (PolyBound.mk 15 6).eval_add_le (PolyBound.const M₀) n
      have h15 : (PolyBound.mk 15 6).eval n = 15 * (n + 1) ^ 6 := rfl
      dsimp only [sizePoly]
      omega
    · -- Exact evaluation: `C.eval ft01Oracle x = L (List.ofFn x)`.
      change ∀ x : BinVec n,
        (band2KeyedCircuit n (stageK t) (stageKey t)).eval ft01Oracle x = L (List.ofFn x)
      intro x
      rw [band2KeyedCircuit_eval]
      set w : Word := true :: List.ofFn (stageKey t) ++ List.ofFn x
      have hwlen : w.length = stageL t := by
        simp [w, stageL, hnt]; omega
      have hlt_next : w.length < stageL (t + 1) := by
        rw [hwlen]; exact stageL_strict_mono (Nat.lt_succ_self t)
      rw [← buildStage_eq_ft01Oracle_of_lt_stageL hlt_next, buildStage_succ_oracle]
      -- Match `stageL t = 1 + stageK t + stageN t` and `hnt : stageN t = n`.
      have hhit : stepOracle (buildStage t).oracle (stageL t) (stageK t) (stageN t)
          (stageKey t) (stageTargetFn (buildStage t).oracle t) (stageM t) w =
          p.accepts (buildStage t).oracle (List.ofFn x) := by
        have hcast : ∀ (m : Nat) (hm : stageN t = m) (y : BinVec m),
            stepOracle (buildStage t).oracle (1 + stageK t + stageN t) (stageK t) (stageN t)
              (stageKey t) (stageTargetFn (buildStage t).oracle t) (stageM t)
              (true :: List.ofFn (stageKey t) ++ List.ofFn y) =
            p.accepts (buildStage t).oracle (List.ofFn y) := by
          intro m hm y
          subst hm
          rw [stepOracle_band2_hit]
          simp [stageTargetFn, htp]
        exact hcast n hnt x
      rw [hhit]
      -- Show `p.run ft01Oracle (List.ofFn x) = p.run (buildStage t).oracle (List.ofFn x)`
      -- via `run_eq_of_agree_truncQueries`!
      have hsteps : p.steps ft01Oracle (List.ofFn x) ≤ 2 ^ (c * (n + 1)) := by
        have hs := (hpc (List.ofFn x)).1
        simpa using hs
      have hagree : ∀ q ∈ truncQueries (buildStage t).oracle p (2 ^ (c * (n + 1))) (List.ofFn x),
          ft01Oracle q = (buildStage t).oracle q := by
        intro q hq
        have hq_mem : q ∈ stageNewQueries (buildStage t).oracle t := by
          unfold stageNewQueries
          have hmem_aux : ∀ (m : Nat) (hm : stageTriple t = (e, c, m)) (y : BinVec m),
              q ∈ truncQueries (buildStage t).oracle p (2 ^ (c * (m + 1))) (List.ofFn y) →
              q ∈ (let (e', c', n') := stageTriple t;
                (Finset.univ : Finset (BinVec n')).biUnion fun z =>
                  (truncQueries (buildStage t).oracle (decodeProg e')
                    (2 ^ (c' * (n' + 1))) (List.ofFn z)).toFinset) := by
            intro m hm y hy
            rw [hm]
            refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ _, List.mem_toFinset.mpr ?_⟩
            simpa [e] using hy
          exact hmem_aux n ht x hq
        have hstab := buildStage_eq_ft01Oracle_of_ge (w := q) (t := max t (q.length + 1))
          (le_max_right _ _)
        rw [← hstab]
        exact buildStage_agree_newQueries (le_max_left _ _) hq_mem
      have hrun := run_eq_of_agree_truncQueries (buildStage t).oracle ft01Oracle p
        (2 ^ (c * (n + 1))) (List.ofFn x) hsteps hagree
      have hacc : p.accepts ft01Oracle (List.ofFn x) = p.accepts (buildStage t).oracle (List.ofFn x) := by
        unfold OracleWordProg.accepts OracleWordProg.eval
        rw [hrun]
      rw [← hacc, (hpc (List.ofFn x)).2]

/-- **Landmark Property 3 (`ft01Oracle_not_hsg`):** No black-box hitting-set generator exists
relative to `ft01Oracle` (immediate corollary of `ft01Oracle_exp_subset_size_poly` and
`hsg_implies_exp_not_size_poly`). -/
theorem ft01Oracle_not_hsg : ¬ HasBlackBoxHSG ft01Oracle := by
  intro hhsg
  obtain ⟨L, hE, hnotSize⟩ := hsg_implies_exp_not_size_poly ft01Oracle hhsg
  exact hnotSize (ft01Oracle_exp_subset_size_poly L hE)

/-- **Landmark Property 4 (`ft01Oracle_not_prg`):** No black-box pseudorandom generator exists
relative to `ft01Oracle`. -/
theorem ft01Oracle_not_prg : ¬ HasBlackBoxPRG ft01Oracle :=
  fun hprg => ft01Oracle_not_hsg (prg_implies_hsg ft01Oracle hprg)

/-- **Fortnow (2001) Landmark Non-Black-Box Oracle Separation:**
There exists a single concrete well-founded oracle `A` (`ft01Oracle`) relative to which ALL FIVE
non-black-box derandomization consequences hold (`CAPPInP A`, `PromiseBPPeqPromiseP A`,
`BPPEqP A`, `RPEqP A`, `MAEqNP A`), while `E^A ⊆ SIZE^A(poly)` and NEITHER black-box HSGs NOR
black-box PRGs exist (`¬ HasBlackBoxHSG A ∧ ¬ HasBlackBoxPRG A`). -/
theorem ft01_non_black_box_oracle_separation :
    ∃ A : Oracle,
      CAPPInP A ∧
      PromiseBPPeqPromiseP A ∧
      BPPEqP A ∧
      RPEqP A ∧
      MAEqNP A ∧
      (∀ L : Language, InEA A L → InSIZEPolyA A L) ∧
      ¬ HasBlackBoxHSG A ∧
      ¬ HasBlackBoxPRG A := by
  have hcapp := ft01Oracle_cappInP
  have hpbpp := capp_implies_promiseBPP_eq_promiseP ft01Oracle hcapp
  obtain ⟨hbpp, hrp, hma⟩ := promiseBPP_eq_promiseP_implies_bpp_rp_ma ft01Oracle hpbpp
  exact ⟨ft01Oracle, hcapp, hpbpp, hbpp, hrp, hma,
    ft01Oracle_exp_subset_size_poly, ft01Oracle_not_hsg, ft01Oracle_not_prg⟩

/-! ## Section 5: Companion Relativized Contrast (`failDerandOracle`: `RP^B ≠ P^B`) -/

/-- Decode stage index `r` into a candidate deterministic `P`-machine `(prog, timePoly)`. -/
def decodeDetCandidate (r : Nat) : OracleWordProg × PolyBound :=
  let p := Nat.unpair r
  (decodeProg p.1, decodePolyNat p.2)

/-- Surjectivity of `decodeDetCandidate`: every `(prog, timePoly)` appears at an explicit index. -/
theorem decodeDetCandidate_surj (prog : OracleWordProg) (t : PolyBound) :
    ∃ r : Nat, decodeDetCandidate r = (prog, t) :=
  ⟨Nat.pair (encodeProg prog) (encodePolyNat t), by simp [decodeDetCandidate]⟩

/-- Stage state for the Baker–Gill–Solovay `RP^B ≠ P^B` failure oracle: maintains a strictly
increasing sequence of diagonalization lengths `len_r` and a partial oracle `B_r` which is
identically `false` on all words of length `≥ len_r`. -/
structure FailStageState where
  -- Oracle after stages `0 .. r - 1` (identically `false` on lengths `≥ cutoff`).
  oracle : Oracle
  -- Strict upper bound on all lengths touched or queried in stages `0 .. r - 1`.
  cutoff : Nat
  -- Guarantee that `oracle` vanishes at and above `cutoff`.
  zero_above : ∀ w : Word, cutoff ≤ w.length → oracle w = false
  -- Promise invariant at every length `n`: either all of `{0,1}^n` is `false`, or `≥ 2/3` is `true`.
  gap_inv : ∀ n : Nat,
    (∀ y : BinVec n, oracle (List.ofFn y) = false) ∨
    2 * 2 ^ n ≤ 3 * (Finset.univ.filter fun y : BinVec n => oracle (List.ofFn y) = true).card

/-- Choose a stage length `n ≥ cutoff` large enough that `3 * t.eval n ≤ 2 ^ n`. -/
noncomputable def pickFailLen (cutoff : Nat) (t : PolyBound) : Nat :=
  let N := Classical.choose (exists_poly_lt_two_pow (PolyBound.mul (PolyBound.const 3) t))
  max cutoff (max 2 N)

/-- Properties of `pickFailLen`. -/
theorem pickFailLen_spec (cutoff : Nat) (t : PolyBound) :
    cutoff ≤ pickFailLen cutoff t ∧ 3 * t.eval (pickFailLen cutoff t) < 2 ^ (pickFailLen cutoff t) := by
  unfold pickFailLen
  have hN := Classical.choose_spec
    (exists_poly_lt_two_pow (PolyBound.mul (PolyBound.const 3) t))
  set N := Classical.choose (exists_poly_lt_two_pow (PolyBound.mul (PolyBound.const 3) t))
  refine ⟨le_max_left _ _, ?_⟩
  have hlt := hN (max cutoff (max 2 N)) (le_trans (le_max_right 2 N) (le_max_right _ _))
  simpa [PolyBound.eval_mul, PolyBound.eval_const] using hlt

/-- Recursive stage construction for `failDerandOracle`. -/
noncomputable def buildFailStage : Nat → FailStageState
  | 0 => ⟨fun _ => false, 1, fun _ _ => rfl, fun _ => Or.inl (fun _ => rfl)⟩
  | r + 1 =>
    let st := buildFailStage r
    let (prog, t) := decodeDetCandidate r
    let n := pickFailLen st.cutoff t
    let x := List.replicate n true
    let run := prog.run st.oracle x
    let nextCut := max (n + 1) (t.eval n + 1)
    if run.out.headD false = true then
      -- `prog` accepted `1^n` on `st.oracle`: leave length `n` identically `false`!
      { oracle := st.oracle
        cutoff := nextCut
        zero_above := fun w hw => st.zero_above w (by
          have h1 := (pickFailLen_spec st.cutoff t).1
          dsimp only [nextCut, n] at hw ⊢; omega)
        gap_inv := st.gap_inv }
    else
      -- `prog` rejected `1^n`: set all length-`n` words NOT in `run.queries.take (t.eval n)` to `true`!
      let avoided := (run.queries.take (t.eval n)).toFinset
      let B_next : Oracle := fun w =>
        if w.length = n then decide (w ∉ avoided) else st.oracle w
      { oracle := B_next
        cutoff := nextCut
        zero_above := fun w hw => by
          have h1 := (pickFailLen_spec st.cutoff t).1
          have hne : w.length ≠ n := by dsimp only [nextCut, n] at hw ⊢; omega
          simp only [B_next, hne, ↓reduceIte]
          exact st.zero_above w (by dsimp only [nextCut, n] at hw ⊢; omega)
        gap_inv := fun m => by
          by_cases hm : m = n
          · subst hm
            right
            have hsub : (Finset.univ.filter fun y : BinVec n => List.ofFn y ∉ avoided) ⊆
                (Finset.univ.filter fun y : BinVec n => B_next (List.ofFn y) = true) := by
              intro y hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
              simp [B_next, hy]
            have hbad_le : (Finset.univ.filter fun y : BinVec n => List.ofFn y ∈ avoided).card ≤
                t.eval n := by
              have hinj : ∀ y₁ ∈ (Finset.univ.filter fun y : BinVec n => List.ofFn y ∈ avoided),
                  ∀ y₂ ∈ (Finset.univ.filter fun y : BinVec n => List.ofFn y ∈ avoided),
                  List.ofFn y₁ = List.ofFn y₂ → y₁ = y₂ := fun _ _ _ _ h => List.ofFn_injective h
              have hcard_img := Finset.card_le_card_of_injOn (f := List.ofFn)
                (fun y hy => (Finset.mem_filter.mp hy).2) hinj
              have h1 := List.toFinset_card_le (run.queries.take (t.eval n))
              have h2 : (run.queries.take (t.eval n)).length ≤ t.eval n := by simp
              exact le_trans hcard_img (le_trans h1 h2)
            have hpart :
                (Finset.univ.filter fun y : BinVec n => List.ofFn y ∉ avoided).card +
                (Finset.univ.filter fun y : BinVec n => List.ofFn y ∈ avoided).card = 2 ^ n := by
              have h := Finset.card_filter_add_card_filter_not
                (s := (Finset.univ : Finset (BinVec n)))
                (p := fun y : BinVec n => List.ofFn y ∈ avoided)
              simpa [BinVec, add_comm] using h
            have hlt3 : 3 * t.eval n < 2 ^ n := (pickFailLen_spec st.cutoff t).2
            have hcle := Finset.card_le_card hsub
            omega
          · have heq : ∀ y : BinVec m, B_next (List.ofFn y) = st.oracle (List.ofFn y) := by
              intro y; simp [B_next, hm]
            simpa [heq] using st.gap_inv m }

/-- Strict monotonicity of `(buildFailStage r).cutoff`. -/
theorem buildFailStage_cutoff_lt_succ (r : Nat) :
    (buildFailStage r).cutoff < (buildFailStage (r + 1)).cutoff := by
  have h1 := (pickFailLen_spec (buildFailStage r).cutoff (decodeDetCandidate r).2).1
  rw [buildFailStage]
  dsimp only
  split_ifs <;> dsimp only <;> omega

/-- Lower bound `r + 1 ≤ (buildFailStage r).cutoff`. -/
theorem buildFailStage_cutoff_ge (r : Nat) : r + 1 ≤ (buildFailStage r).cutoff := by
  induction r with
  | zero => simp [buildFailStage]
  | succ r ih =>
    have hlt := buildFailStage_cutoff_lt_succ r
    omega

/-- Stage `r + 1` agrees with stage `r` on all words of length `< (buildFailStage r).cutoff`. -/
theorem buildFailStage_succ_eq_of_lt (r : Nat) {w : Word}
    (hw : w.length < (buildFailStage r).cutoff) :
    (buildFailStage (r + 1)).oracle w = (buildFailStage r).oracle w := by
  have h1 := (pickFailLen_spec (buildFailStage r).cutoff (decodeDetCandidate r).2).1
  have hne : w.length ≠ pickFailLen (buildFailStage r).cutoff (decodeDetCandidate r).2 := by omega
  rw [buildFailStage]
  dsimp only
  split_ifs <;> simp [hne]

/-- **Companion Failure Oracle (`failDerandOracle`):** Stabilized limit of `buildFailStage`. -/
noncomputable def failDerandOracle (w : Word) : Bool :=
  (buildFailStage (w.length + 1)).oracle w

/-- Stabilization of `buildFailStage` below `(buildFailStage r).cutoff`. -/
theorem buildFailStage_eq_failDerandOracle_of_lt {r : Nat} {w : Word}
    (hw : w.length < (buildFailStage r).cutoff) :
    (buildFailStage r).oracle w = failDerandOracle w := by
  have hstep : ∀ s, r ≤ s → (buildFailStage s).oracle w = (buildFailStage r).oracle w := by
    intro s hs
    induction hs with
    | refl => rfl
    | @step m hm ih =>
      have hcut : (buildFailStage r).cutoff ≤ (buildFailStage m).cutoff := by
        clear ih hw
        induction hm with
        | refl => exact le_rfl
        | @step k _ ihk => exact le_trans ihk (Nat.le_of_lt (buildFailStage_cutoff_lt_succ k))
      rw [buildFailStage_succ_eq_of_lt m (by omega), ih]
  have h1 := hstep (max r (w.length + 1)) (le_max_left _ _)
  have h2_gen : ∀ s, w.length + 1 ≤ s →
      (buildFailStage s).oracle w = (buildFailStage (w.length + 1)).oracle w := by
    intro s hs
    induction hs with
    | refl => rfl
    | @step m hm ih =>
      have hcut := buildFailStage_cutoff_ge m
      have hlt : w.length < (buildFailStage m).cutoff :=
        lt_of_lt_of_le (Nat.lt_of_succ_le hm) (le_trans (Nat.le_succ m) hcut)
      rw [buildFailStage_succ_eq_of_lt m hlt, ih]
  have h2 := h2_gen (max r (w.length + 1)) (le_max_right _ _)
  unfold failDerandOracle
  exact h1.symm.trans h2

/-- Unary witness language `failUnaryLang` over `failDerandOracle`: accepts `x` iff some string
of length `x.length` lies in `failDerandOracle`. -/
noncomputable def failUnaryLang : Language :=
  fun x => by classical exact decide (∃ y : BinVec x.length, failDerandOracle (List.ofFn y) = true)

/-- Exact acceptance count of `oracleIdCircuit n` under any oracle `A`. -/
private theorem acceptCount_oracleIdCircuit (A : Oracle) (n : Nat) :
    acceptCount A (oracleIdCircuit n) =
      (Finset.univ.filter fun y : BinVec n => A (List.ofFn y) = true).card := by
  unfold acceptCount
  refine Finset.card_bij (fun y _ => y) ?_ ?_ ?_
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (oracleIdCircuit_eval A n y).symm.trans (Finset.mem_filter.mp hy).2⟩
  · intro _ _ _ _ h; exact h
  · intro y hy
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (oracleIdCircuit_eval A n y).trans (Finset.mem_filter.mp hy).2⟩, rfl⟩

/-- `failUnaryLang` lies in `RP^{failDerandOracle}` (via `.mkOracleIdCirc`). -/
theorem failUnaryLang_in_RP : InRPA failDerandOracle failUnaryLang := by
  refine ⟨.mkOracleIdCirc, ⟨12, 2⟩, ?_, ?_⟩
  · intro x
    simp only [OracleWordProg.steps, OracleWordProg.run, PolyBound.eval]
    have hlen := encodeCircuit_oracleIdCircuit_length_le x.length
    have hpos : 1 ≤ (x.length + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
    nlinarith
  · intro x
    refine ⟨oracleIdCircuit x.length, rfl, ?_, ?_⟩
    · intro htrue
      have hgap := (buildFailStage (x.length + 1)).gap_inv x.length
      have hstab : ∀ y : BinVec x.length,
          (buildFailStage (x.length + 1)).oracle (List.ofFn y) = failDerandOracle (List.ofFn y) := by
        intro y
        have hcut := buildFailStage_cutoff_ge (x.length + 1)
        exact buildFailStage_eq_failDerandOracle_of_lt (by simp; omega)
      simp only [hstab] at hgap
      rcases hgap with hall | hcard
      · exfalso
        simp only [failUnaryLang, decide_eq_true_eq] at htrue
        obtain ⟨y, hy⟩ := htrue
        rw [hall y] at hy; cases hy
      · unfold acceptProb
        rw [acceptCount_oracleIdCircuit]
        have hpos : (0 : ℚ) < (2 ^ (oracleIdCircuit x.length).numInputs : ℚ) := by positivity
        rw [div_le_div_iff₀ (by positivity) hpos]
        have hq : 2 * (2 ^ x.length : ℚ) ≤
            ((Finset.univ.filter fun y : BinVec x.length =>
              failDerandOracle (List.ofFn y) = true).card : ℚ) * 3 := by
          rw [mul_comm _ (3 : ℚ)]
          exact_mod_cast hcard
        have hnum : (oracleIdCircuit x.length).numInputs = x.length := rfl
        rw [hnum]
        linarith
    · intro hfalse
      have hall : ∀ y : BinVec x.length, failDerandOracle (List.ofFn y) = false := by
        intro y
        by_contra hne
        have ht : failDerandOracle (List.ofFn y) = true := by cases h : failDerandOracle (List.ofFn y) <;> simp_all
        have : failUnaryLang x = true := by simp [failUnaryLang]; exact ⟨y, ht⟩
        rw [hfalse] at this; cases this
      unfold acceptProb
      rw [acceptCount_oracleIdCircuit]
      have hzero : (Finset.univ.filter fun y : BinVec x.length =>
          failDerandOracle (List.ofFn y) = true) = ∅ := by
        ext y; simp [hall]
      rw [hzero, Finset.card_empty]
      simp

/-- `failUnaryLang` does NOT lie in `P^{failDerandOracle}`. -/
theorem failUnaryLang_not_in_P : ¬ InPA failDerandOracle failUnaryLang := by
  rintro ⟨prog, t, hpt⟩
  obtain ⟨r, hr⟩ := decodeDetCandidate_surj prog t
  set st := buildFailStage r
  set n := pickFailLen st.cutoff t
  set x := List.replicate n true
  have hxlen : x.length = n := List.length_replicate
  have hsteps : prog.steps failDerandOracle x ≤ t.eval n := by
    simpa [hxlen] using (hpt x).1
  have hacc : prog.accepts failDerandOracle x = failUnaryLang x := (hpt x).2
  -- Show `(buildFailStage (r + 1)).oracle` agrees with `failDerandOracle` on all words of length `≤ t.eval n`.
  have hcut_next : max (n + 1) (t.eval n + 1) = (buildFailStage (r + 1)).cutoff := by
    rw [buildFailStage]
    dsimp only
    rw [hr]
    dsimp only
    split_ifs <;> rfl
  have hnext_agree : ∀ q : Word, q.length ≤ t.eval n →
      failDerandOracle q = (buildFailStage (r + 1)).oracle q := by
    intro q hq
    exact (buildFailStage_eq_failDerandOracle_of_lt (r := r + 1) (by omega)).symm
  -- Analyze the stage `r` branch (`prog.run st.oracle x`).
  by_cases hbranch : (prog.run st.oracle x).out.headD false = true
  · -- Branch 1: `st.oracle` and `(buildFailStage (r + 1)).oracle` are identical; length `n` is all `false`.
    have hor_eq : (buildFailStage (r + 1)).oracle = st.oracle := by
      have hb' : (prog.run (buildFailStage r).oracle
          (List.replicate (pickFailLen (buildFailStage r).cutoff t) true)).out.headD false = true :=
        hbranch
      rw [buildFailStage]
      dsimp only
      rw [hr]
      dsimp only
      simp only [hb', ↓reduceIte]
      rfl
    have hrun_eq : prog.run failDerandOracle x = prog.run st.oracle x := by
      apply run_eq_of_agree_truncQueries st.oracle failDerandOracle prog (t.eval n) x hsteps
      intro q hq
      rw [hnext_agree q (truncQueries_mem_length_le hq), hor_eq]
    have hprog_true : prog.accepts failDerandOracle x = true := by
      unfold OracleWordProg.accepts OracleWordProg.eval
      rw [hrun_eq]; exact hbranch
    have hlang_false : failUnaryLang x = false := by
      simp only [failUnaryLang, decide_eq_false_iff_not, not_exists]
      intro y
      have hyl : (List.ofFn y).length = n := by simp [hxlen]
      have h1 : failDerandOracle (List.ofFn y) = (buildFailStage (r + 1)).oracle (List.ofFn y) :=
        (buildFailStage_eq_failDerandOracle_of_lt (r := r + 1) (by omega)).symm
      rw [h1, hor_eq, st.zero_above (List.ofFn y) (by
        have := (pickFailLen_spec st.cutoff t).1; omega)]
      decide
    rw [hprog_true, hlang_false] at hacc
    cases hacc
  · -- Branch 2: `prog` rejected on `st.oracle`; length `n` gets `true` off `avoided`.
    have hor_eq : (buildFailStage (r + 1)).oracle =
        fun w => if w.length = n then
          decide (w ∉ ((prog.run st.oracle x).queries.take (t.eval n)).toFinset)
        else st.oracle w := by
      have hb' : (prog.run (buildFailStage r).oracle
          (List.replicate (pickFailLen (buildFailStage r).cutoff t) true)).out.headD false = false := by
        cases h : (prog.run st.oracle x).out.headD false
        · rfl
        · exact absurd h hbranch
      rw [buildFailStage]
      dsimp only
      rw [hr]
      dsimp only
      simp only [hb', Bool.false_eq_true, ↓reduceIte]
      rfl
    have hrun_eq : prog.run failDerandOracle x = prog.run st.oracle x := by
      apply run_eq_of_agree_truncQueries st.oracle failDerandOracle prog (t.eval n) x hsteps
      intro q hq
      rw [hnext_agree q (truncQueries_mem_length_le hq), hor_eq]
      by_cases hqn : q.length = n
      · simp only [hqn, ↓reduceIte]
        have hq_in : q ∈ ((prog.run st.oracle x).queries.take (t.eval n)).toFinset := by
          unfold truncQueries OracleWordProg.queries at hq
          exact List.mem_toFinset.mpr (List.mem_filter.mp hq).1
        simp only [hq_in, not_true_eq_false, decide_false]
        exact (st.zero_above q (by have := (pickFailLen_spec st.cutoff t).1; omega)).symm
      · simp [hqn]
    have hprog_false : prog.accepts failDerandOracle x = false := by
      unfold OracleWordProg.accepts OracleWordProg.eval
      rw [hrun_eq]
      cases h : (prog.run st.oracle x).out.headD false <;> simp_all
    -- Exhibit a `y : BinVec n` with `failDerandOracle (List.ofFn y) = true`.
    have hgap := (buildFailStage (r + 1)).gap_inv n
    have hex_y : ∃ y : BinVec n, failDerandOracle (List.ofFn y) = true := by
      -- Since `3 * t.eval n < 2 ^ n`, `(avoided).card < 2 ^ n`, so some `y` avoids `avoided`.
      let avoided := ((prog.run st.oracle x).queries.take (t.eval n)).toFinset
      have hbad_lt : (Finset.univ.filter fun y : BinVec n => List.ofFn y ∈ avoided).card <
          (Finset.univ : Finset (BinVec n)).card := by
        have h1 : (Finset.univ.filter fun y : BinVec n => List.ofFn y ∈ avoided).card ≤ t.eval n := by
          have hinj : ∀ y₁ ∈ (Finset.univ.filter fun y : BinVec n => List.ofFn y ∈ avoided),
              ∀ y₂ ∈ (Finset.univ.filter fun y : BinVec n => List.ofFn y ∈ avoided),
              List.ofFn y₁ = List.ofFn y₂ → y₁ = y₂ := fun _ _ _ _ h => List.ofFn_injective h
          have hci := Finset.card_le_card_of_injOn (f := List.ofFn)
            (fun y hy => (Finset.mem_filter.mp hy).2) hinj
          have h2 := List.toFinset_card_le ((prog.run st.oracle x).queries.take (t.eval n))
          have h3 : ((prog.run st.oracle x).queries.take (t.eval n)).length ≤ t.eval n := by simp
          exact le_trans hci (le_trans h2 h3)
        have hlt3 : 3 * t.eval n < 2 ^ n := (pickFailLen_spec st.cutoff t).2
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        omega
      obtain ⟨y, _, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy_not
      refine ⟨y, ?_⟩
      have h1 : failDerandOracle (List.ofFn y) = (buildFailStage (r + 1)).oracle (List.ofFn y) :=
        (buildFailStage_eq_failDerandOracle_of_lt (r := r + 1) (by simp; omega)).symm
      rw [h1, hor_eq]
      simp [avoided, hy_not]
    have hlang_true : failUnaryLang x = true := by
      simp only [failUnaryLang, decide_eq_true_eq]
      obtain ⟨y, hy⟩ := hex_y
      exact ⟨fun i => y (Fin.cast hxlen i), by
        have hcast : List.ofFn (fun i : Fin x.length => y (Fin.cast hxlen i)) = List.ofFn y := by
          apply List.ext_getElem
          · simp [hxlen]
          · intro i _ _; simp
        rw [hcast]; exact hy⟩
    rw [hprog_false, hlang_true] at hacc
    cases hacc

/-- **Companion Relativized Contrast (`ft01_relativized_derandomization_failure`):**
There exists a concrete oracle `B` (`failDerandOracle`) relative to which ALL SEVEN full
derandomization hypotheses fail simultaneously (`¬ RPEqP B`, `¬ BPPEqP B`,
`¬ PromiseRPeqPromiseP B`, `¬ PromiseBPPeqPromiseP B`, `¬ CAPPInP B`, `¬ HasBlackBoxHSG B`,
`¬ HasBlackBoxPRG B`), demonstrating non-triviality across oracles. -/
theorem ft01_relativized_derandomization_failure :
    ∃ B : Oracle,
      ¬ RPEqP B ∧
      ¬ BPPEqP B ∧
      ¬ PromiseRPeqPromiseP B ∧
      ¬ PromiseBPPeqPromiseP B ∧
      ¬ CAPPInP B ∧
      ¬ HasBlackBoxHSG B ∧
      ¬ HasBlackBoxPRG B := by
  have hnotRP : ¬ RPEqP failDerandOracle :=
    fun hrp => failUnaryLang_not_in_P (hrp failUnaryLang failUnaryLang_in_RP)
  have hnotBPP : ¬ BPPEqP failDerandOracle :=
    fun hbpp => hnotRP (bpp_eq_p_implies_rp_eq_p failDerandOracle hbpp)
  have hnotPRP : ¬ PromiseRPeqPromiseP failDerandOracle :=
    fun hprp => hnotRP (promiseRP_eq_promiseP_implies_rp_eq_p failDerandOracle hprp)
  have hnotPBPP : ¬ PromiseBPPeqPromiseP failDerandOracle :=
    fun hpbpp => hnotBPP (promiseBPP_eq_promiseP_implies_bpp_eq_p failDerandOracle hpbpp)
  have hnotCAPP : ¬ CAPPInP failDerandOracle :=
    fun hcapp => hnotPBPP (capp_implies_promiseBPP_eq_promiseP failDerandOracle hcapp)
  have hnotHSG : ¬ HasBlackBoxHSG failDerandOracle :=
    fun hhsg => hnotPRP (hsg_implies_promiseRP_eq_promiseP failDerandOracle hhsg)
  have hnotPRG : ¬ HasBlackBoxPRG failDerandOracle :=
    fun hprg => hnotHSG (prg_implies_hsg failDerandOracle hprg)
  exact ⟨failDerandOracle, hnotRP, hnotBPP, hnotPRP, hnotPBPP, hnotCAPP, hnotHSG, hnotPRG⟩

end PNP.FT01
